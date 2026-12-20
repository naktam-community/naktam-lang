// Linux backend for Std.Action. No package, compiler or archive knowledge.
#include <cerrno>
#include <charconv>
#include <cstdio>
#include <cstdlib>
#include <filesystem>
#include <fnmatch.h>
#include <fstream>
#include <iostream>
#include <sstream>
#include <stdexcept>
#include <string>
#include <system_error>
#include <sys/wait.h>
#include <unistd.h>
#include <utility>
#include <vector>

namespace fs = std::filesystem;
using std::string;
using std::vector;
using std::runtime_error;

struct Action {
    string op;
    vector<string> args;
    vector<std::pair<string, string>> env;
};
using Stage = vector<Action>;

// Validate the whole stream before starting a single action. Only tags, never
// argument data, can introduce an instruction or a barrier.
static vector<Stage> decode(int argc, char **argv) {
    if (argc < 2 || string(argv[1]) != "naktam-actions-v1")
        throw runtime_error("unsupported action protocol");
    vector<Stage> stages;
    Action a;
    bool batch = false;
    for (int i = 2; i < argc; ++i) {
        string op = argv[i];
        if (op == "arg" && i + 1 < argc) {
            a.args.emplace_back(argv[++i]);
            continue;
        }
        if (op == "set" && i + 2 < argc) {
            string key = argv[++i];
            if (key.empty() || key.find('=') != string::npos) throw runtime_error("invalid environment key");
            a.env.emplace_back(key, argv[++i]);
            continue;
        }
        auto n = a.args.size();
        if (!a.env.empty() && op != "exec") throw runtime_error("unconsumed process environment");
        if (op == "batch" && !n && !batch) {
            batch = true;
            stages.emplace_back();
        } else if (op == "join" && !n && batch && !stages.back().empty()) {
            batch = false;
        } else {
            if (op == "exec") {
                if (!n || a.args[0].empty()) throw runtime_error("missing command");
            } else if (op == "rewrite") {
                if (n < 2 || n % 2) throw runtime_error("invalid rewrite");
                for (size_t k = 2; k < n; k += 2)
                    if (a.args[k].empty()) throw runtime_error("empty rewrite pattern");
            } else if (op == "directory") {
                if (n != 3) throw runtime_error("invalid directory action");
            } else if (op == "install" || op == "publish" || op == "library" ||
                       op == "write" || op == "copy" || op == "alias" || op == "symlink") {
                if (n != 2) throw runtime_error("invalid arguments for " + op);
            } else {
                throw runtime_error("invalid action: " + op);
            }
            if (!batch) stages.emplace_back();
            a.op = op;
            stages.back().push_back(std::move(a));
            a = {};
        }
    }
    if (batch || !a.args.empty() || !a.env.empty()) throw runtime_error("unfinished action plan");
    return stages;
}

// Work and output paths are relative to distinct roots. Reject traversal and
// existing symlink components, including the final component when writing.
static fs::path rooted(fs::path root, const fs::path &rel) {
    if (rel.empty() || rel.is_absolute()) throw runtime_error("not a relative path: " + rel.string());
    for (auto &part : rel) {
        if (part == "..") throw runtime_error("parent path: " + rel.string());
        if (part == ".") continue;
        root /= part;
        if (fs::is_symlink(root)) throw runtime_error("symlink in path: " + root.string());
    }
    return root;
}

static void mode(const fs::path &file, bool executable) {
    fs::permissions(file, static_cast<fs::perms>(executable ? 0755 : 0644));
}

static void write_file(const fs::path &dest, const string &content, bool preserve = false) {
    fs::create_directories(dest.parent_path());
    std::ofstream file;
    file.exceptions(std::ios::failbit | std::ios::badbit);
    file.open(dest, std::ios::binary);
    file << content;
    file.close();
    if (!preserve) mode(dest, false);
}

static void file_action(const Action &a) {
    const auto &v = a.args;
    auto out = [](const string &rel) {
        auto root = std::getenv("out");
        if (!root || !*root) throw runtime_error("missing output root");
        return rooted(root, rel);
    };
    if (a.op == "write") return write_file(out(v[0]), v[1]);
    const bool link = a.op == "symlink" || a.op == "alias";
    auto src = link ? out(v[0]) : rooted(".", v[0]);
    auto dest = a.op == "rewrite" || a.op == "copy" ? rooted(".", v[1]) : out(v[1]);
    if (a.op == "rewrite") {
        std::ifstream file(src, std::ios::binary);
        if (!file || !fs::is_regular_file(src)) throw runtime_error("cannot read " + src.string());
        string text(fs::file_size(src), '\0');
        if (!file.read(text.data(), text.size())) throw runtime_error("short read: " + src.string());
        for (size_t i = 2; i < v.size(); i += 2) {
            const auto &before = v[i], &after = v[i + 1];
            auto at = text.find(before);
            if (at == string::npos) throw runtime_error("missing pattern in " + src.string() + ": " + before);
            do {
                text.replace(at, before.size(), after);
                at = text.find(before, at + after.size());
            } while (at != string::npos);
        }
        return write_file(dest, text, src == dest);
    }
    if (a.op == "directory") {
        fs::create_directories(dest);
        for (const auto &entry : fs::directory_iterator(src)) {
            auto name = entry.path().filename();
            if (!fs::is_regular_file(entry.symlink_status()) || fnmatch(v[2].c_str(), name.c_str(), 0) == 0) continue;
            fs::copy_file(entry.path(), dest / name);
            mode(dest / name, false);
        }
        return;
    }
    fs::create_directories(dest.parent_path());
    if (a.op == "alias") fs::create_hard_link(src, dest);
    else if (a.op == "symlink") fs::create_symlink(src.lexically_relative(dest.parent_path()), dest);
    else {
        fs::copy_file(src, dest, fs::copy_options::overwrite_existing);
        mode(dest, a.op == "publish" || a.op == "library");
    }
}

static void set(const string &name, const string &value) {
    if (setenv(name.c_str(), value.c_str(), 1)) throw std::system_error(errno, std::generic_category(), name);
}

// execv, not a shell or execvp's implicit shell fallback for non-executables.
static void execute(const Action &a) {
    if (a.op != "exec") return file_action(a);
    for (const auto &[key, value] : a.env) set(key, value);
    vector<char *> argv;
    for (auto &arg : a.args) argv.push_back(const_cast<char *>(arg.c_str()));
    argv.push_back(nullptr);
    const auto &exe = a.args[0];
    if (exe.find('/') != string::npos) {
        execv(exe.c_str(), argv.data());
    } else {
        std::istringstream dirs(getenv("PATH") ? getenv("PATH") : "");
        string dir;
        int error = ENOENT;
        while (std::getline(dirs, dir, ':')) {
            if (dir.empty()) continue;
            execv((dir + "/" + exe).c_str(), argv.data());
            if (errno == EACCES) error = EACCES;
            else if (errno != ENOENT && errno != ENOTDIR)
                throw std::system_error(errno, std::generic_category(), exe);
        }
        throw std::system_error(error, std::generic_category(), exe);
    }
    throw std::system_error(errno, std::generic_category(), exe);
}

// This process owns all workers. Stop admitting jobs on the first failure,
// then reap every outstanding child before reporting that failure.
static int stage(const Stage &jobs, size_t limit) {
    if (jobs.size() == 1 && jobs.front().op != "exec") {
        file_action(jobs.front());
        return 0;
    }
    size_t next = 0, active = 0;
    int failure = 0;
    while (active || (!failure && next < jobs.size())) {
        while (!failure && next < jobs.size() && active < limit) {
            const auto &job = jobs[next++];
            auto pid = fork();
            if (pid < 0) {
                perror("fork");
                failure = 1;
                break;
            }
            if (!pid) {
                try { execute(job); _exit(0); }
                catch (const std::exception &e) {
                    std::cerr << "naktam-run: " << job.op << ": " << e.what() << '\n';
                    _exit(1);
                }
            }
            ++active;
        }
        if (!active) break;
        int status;
        while (waitpid(-1, &status, 0) < 0)
            if (errno != EINTR) throw std::system_error(errno, std::generic_category(), "waitpid");
        --active;
        if (status && !failure) failure = WIFSIGNALED(status) ? 128 + WTERMSIG(status) : WEXITSTATUS(status);
    }
    return failure;
}

int main(int argc, char **argv) try {
    auto plan = decode(argc, argv);
    // The bootstrap writes only the toolchain settings alongside the runner.
    // Never inherit a bootstrap build directory, output name or job count.
    auto config = fs::canonical("/proc/self/exe").parent_path() / "environment";
    std::ifstream env(config);
    if (!env) throw runtime_error("cannot read " + config.string());
    for (string line; std::getline(env, line); ) {
        auto sep = line.find('=');
        if (sep == string::npos) throw runtime_error("invalid toolchain setting");
        set(line.substr(0, sep), line.substr(sep + 1));
    }
    if (env.bad()) throw runtime_error("unreadable toolchain settings");
    size_t cores = 1;
    if (const char *raw = getenv("NIX_BUILD_CORES")) {
        auto end = raw + std::char_traits<char>::length(raw);
        auto parsed = std::from_chars(raw, end, cores);
        if (parsed.ec != std::errc() || parsed.ptr != end || !cores) cores = 1;
    }
    for (const auto &jobs : plan)
        if (int rc = stage(jobs, cores)) return rc;
    return 0;
} catch (const std::exception &e) {
    std::cerr << "naktam-run: " << e.what() << '\n';
    return 1;
}
