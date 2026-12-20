#include "posix.hh"
#include <cerrno>
#include <charconv>
#include <cstdlib>
#include <filesystem>
#include <fnmatch.h>
#include <fstream>
#include <iostream>
#include <sstream>
#include <sys/wait.h>
#include <unistd.h>

namespace fs = std::filesystem;
using std::runtime_error;
using std::string;

static string rooted(fs::path root, const fs::path &rel) {
    if (rel.empty() || rel.is_absolute()) throw runtime_error("not a relative path: " + rel.string());
    for (auto &part : rel) {
        if (part == "..") throw runtime_error("parent path: " + rel.string());
        if (part == ".") continue;
        root /= part;
        if (fs::is_symlink(root)) throw runtime_error("symlink in path: " + root.string());
    }
    return root.string();
}

string child(const string &dir, const string &name) { return rooted(dir, name); }
string work(const char *rel) { return rooted(".", rel); }
string output(const char *rel) {
    auto root = std::getenv("out");
    if (!root || !*root) throw runtime_error("missing output root");
    return rooted(root, rel);
}

Bytes read_bytes(const string &src) {
    if (!fs::is_regular_file(src)) throw runtime_error("cannot read " + src);
    std::ifstream file(src, std::ios::binary);
    Bytes text(fs::file_size(src), '\0');
    if (!file.read(text.data(), text.size())) throw runtime_error("short read: " + src);
    return text;
}

Bytes replace_all(Bytes text, const Bytes &before, const Bytes &after) {
    if (before.empty()) throw runtime_error("empty pattern");
    auto at = text.find(before);
    if (at == string::npos) throw runtime_error("missing pattern: " + before);
    do {
        text.replace(at, before.size(), after);
        at = text.find(before, at + after.size());
    } while (at != string::npos);
    return text;
}

void permissions(const string &file, unsigned mode) { fs::permissions(file, static_cast<fs::perms>(mode)); }
void mkdirs(const string &dir) { fs::create_directories(dir); }

void write_bytes(const string &dest, const Bytes &content) {
    fs::create_directories(fs::path(dest).parent_path());
    bool existing = fs::exists(dest);
    std::ofstream file;
    file.exceptions(std::ios::failbit | std::ios::badbit);
    file.open(dest, std::ios::binary);
    file << content;
    file.close();
    if (!existing) permissions(dest, 0644);
}

void relative_link(const string &src, const string &dest) {
    auto parent = fs::path(dest).parent_path();
    fs::create_directories(parent);
    fs::create_symlink(fs::path(src).lexically_relative(parent), dest);
}
void hard_link(const string &src, const string &dest) {
    fs::create_directories(fs::path(dest).parent_path());
    fs::create_hard_link(src, dest);
}
std::vector<string> files(const string &dir) {
    std::vector<string> names;
    for (const auto &e : fs::directory_iterator(dir))
        if (fs::is_regular_file(e.symlink_status())) names.push_back(e.path().filename().string());
    return names;
}
bool matches(const char *pattern, const string &name) { return fnmatch(pattern, name.c_str(), 0) == 0; }

// Each pool owns its children. Nested pools in a worker run serially, so
// subprograms cannot multiply the job limit. Drain siblings before failing.
static unsigned limit = 1;
void Pool::reap() {
    int status;
    while (waitpid(-1, &status, 0) < 0)
        if (errno != EINTR) throw std::system_error(errno, std::generic_category(), "waitpid");
    --active;
    if (status && !failure) failure = WIFSIGNALED(status) ? 128 + WTERMSIG(status) : WEXITSTATUS(status);
}
void Pool::join() {
    while (active) reap();
    if (failure) _exit(failure);
}
bool Pool::start() {
    if (active == limit) reap();
    if (failure) join();
    auto pid = fork();
    if (pid < 0) {
        perror("fork");
        failure = 1;
        join();
    }
    if (!pid) { limit = 1; return true; }
    ++active;
    return false;
}
[[noreturn]] void finish() { _exit(0); }

// execv rather than execvp: no shell fallback for unrecognized executables.
void run(std::initializer_list<const char *> args, std::initializer_list<Binding> env) {
    Pool child;
    if (!child.start()) return child.join();
    for (auto [key, value] : env)
        if (setenv(key, value, 1)) throw std::system_error(errno, std::generic_category(), key);
    std::vector<char *> argv;
    for (auto arg : args) argv.push_back(const_cast<char *>(arg));
    argv.push_back(nullptr);
    const string exe = argv[0];
    if (exe.empty()) throw runtime_error("missing command");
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

int main(int argc, char **argv) try {
    if (argc != arity()) throw runtime_error("wrong number of build arguments");
    if (const char *raw = getenv("NIX_BUILD_CORES")) {
        auto end = raw + std::char_traits<char>::length(raw);
        auto parsed = std::from_chars(raw, end, limit);
        if (parsed.ec != std::errc() || parsed.ptr != end || !limit) limit = 1;
    }
    build(argv);
    return 0;
} catch (const std::exception &e) {
    std::cerr << "naktam-io: " << e.what() << '\n';
    return 1;
}
