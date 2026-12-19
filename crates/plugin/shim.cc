#include <nix/expr/primops.hh>
#include <nix/expr/eval-inline.hh>
#include <nlohmann/json.hpp>
#include <memory>

extern "C" char * naktam_compile(const char *, const char *);
extern "C" void naktam_free(char *);

using namespace nix;
using json = nlohmann::json;

static void naktam(EvalState &s, const PosIdx pos, Value **args, Value &result) {
    auto attr = [&](Value &v, std::string_view k) -> Value & {
        s.forceAttrs(v, pos, "in builtins.naktam");
        auto a = v.attrs()->get(s.symbols.create(k));
        if (!a) throw Error("naktam: missing attribute '%s'", k);
        return *a->value;
    };
    Value contents;
    s.callFunction(s.getBuiltin("readFile"), attr(*args[0], "src"), contents, pos);
    std::string source(s.forceString(contents, pos, "reading Naktam source"));
    if (source.find('\0') != std::string::npos) throw Error("NUL in Naktam source");
    auto &inputs = attr(*args[0], "inputs");
    s.forceAttrs(inputs, pos, "reading Naktam inputs");
    std::vector<std::string> keys;
    for (auto &a : *inputs.attrs()) keys.emplace_back(s.symbols[a.name]);
    std::sort(keys.begin(), keys.end());
    json modules = json::object();
    if (auto a = args[0]->attrs()->get(s.symbols.create("modules"))) {
        s.forceAttrs(*a->value, pos, "reading Naktam modules");
        for (auto &m : *a->value->attrs()) {
            Value body;
            s.callFunction(s.getBuiltin("readFile"), *m.value, body, pos);
            modules[std::string(s.symbols[m.name])] = std::string(s.forceString(body, pos, "reading Naktam module"));
        }
    }
    json spec = {{"inputs", keys}, {"modules", modules}};
    std::unique_ptr<char, decltype(&naktam_free)> response(
        naktam_compile(source.c_str(), spec.dump().c_str()), naktam_free);
    auto graph = json::parse(response.get());
    if (graph.contains("error")) throw Error("naktam: %s", graph.at("error").get<std::string>());
    // Keep all Nix values rooted while later nodes are allocated.
    auto nodes = s.buildList(graph.at("nodes").size());
    auto resolve = [&](const json &r) -> Value & {
        if (r.contains("Input")) return attr(inputs, r.at("Input").get<std::string>());
        return *nodes[r.at("Node").get<size_t>()];
    };
    for (auto &key : keys) {
        auto &input = attr(inputs, key);
        if (s.forceStringNoCtx(attr(input, "type"), pos, "checking package") != "derivation")
            throw Error("naktam: '%s' is not a derivation", key);
        NixStringContext ctx;
        s.forceString(attr(input, "outPath"), ctx, pos, "checking package output");
        if (ctx.empty()) throw Error("naktam: missing output context for '%s'", key);
    }
    auto render = [&](Value &v, const json &parts) {
        std::string text;
        NixStringContext ctx;
        for (auto &p : parts) {
            if (p.contains("Literal")) text += p.at("Literal").get<std::string>();
            else text += s.forceString(attr(resolve(p.at("Output")), "outPath"), ctx, pos, "reading output");
        }
        v.mkString(text, ctx, s.mem);
    };
    size_t i = 0;
    for (auto &d : graph.at("nodes")) {
        auto spec = s.buildBindings(4 + d.at("env").size());
        for (auto &[key, value] : d.at("env").items())
            render(spec.alloc(key), value);
        for (auto k : {"name", "system"}) spec.alloc(k).mkString(d.at(k).get<std::string>(), s.mem);
        render(spec.alloc("builder"), d.at("builder"));
        auto argv = s.buildList(d.at("args").size());
        size_t j = 0;
        for (auto &arg : d.at("args")) {
            auto v = s.allocValue();
            argv[j++] = v;
            render(*v, arg);
        }
        spec.alloc("args").mkList(argv);
        auto v = s.allocValue();
        v->mkAttrs(spec);
        auto drv = s.allocValue();
        nodes[i++] = drv;
        s.callFunction(s.getBuiltin("derivation"), *v, *drv, pos);
        s.forceString(attr(*drv, "drvPath"), pos, "registering Naktam derivation");
    }
    auto exports = s.buildBindings(graph.at("outputs").size());
    for (auto &[name, ref] : graph.at("outputs").items())
        exports.insert(s.symbols.create(name), &resolve(ref));
    result.mkAttrs(exports);
}
static RegisterPrimOp registration({.name="__naktam", .args={"spec"}, .impl=naktam});
