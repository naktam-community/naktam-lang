#pragma once
#include <initializer_list>
#include <string>
#include <vector>

// ABI for the Linux code emitted by Std.IO. No opcodes or recipe parser.
using Bytes = std::string;
Bytes child(const Bytes &, const Bytes &);
Bytes work(const char *);
Bytes output(const char *);
Bytes read_bytes(const Bytes &);
Bytes replace_all(Bytes, const Bytes &, const Bytes &);
void write_bytes(const Bytes &, const Bytes &);
void permissions(const Bytes &, unsigned);
void mkdirs(const Bytes &);
void relative_link(const Bytes &, const Bytes &);
void hard_link(const Bytes &, const Bytes &);
std::vector<Bytes> files(const Bytes &);
bool matches(const char *, const Bytes &);

struct Binding { const char *key, *value; };
void run(std::initializer_list<const char *>, std::initializer_list<Binding>);

struct Pool {
    bool start();
    void join();
private:
    void reap();
    unsigned active = 0;
    int failure = 0;
};
[[noreturn]] void finish();
void build(char **);
int arity();
