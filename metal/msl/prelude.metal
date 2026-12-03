// What every model sees before its own code: the state type for WS_W words (defined by the
// host before this file) and the integer helpers whose semantics MSL leaves undefined
#include <metal_stdlib>
using namespace metal;

typedef array<ulong, WS_W> State;

// two's-complement wrapping arithmetic: signed overflow is undefined in MSL, as in C++, so
// signed operations go through ulong
inline long ws_wadd(long a, long b) { return as_type<long>(as_type<ulong>(a) + as_type<ulong>(b)); }
inline long ws_wsub(long a, long b) { return as_type<long>(as_type<ulong>(a) - as_type<ulong>(b)); }
inline long ws_wmul(long a, long b) { return as_type<long>(as_type<ulong>(a) * as_type<ulong>(b)); }
inline long ws_wneg(long a) { return as_type<long>(0ul - as_type<ulong>(a)); }
inline ulong ws_wadd(ulong a, ulong b) { return a + b; }
inline ulong ws_wsub(ulong a, ulong b) { return a - b; }
inline ulong ws_wmul(ulong a, ulong b) { return a * b; }
inline int ws_wadd(int a, int b) { return as_type<int>(as_type<uint>(a) + as_type<uint>(b)); }
inline int ws_wsub(int a, int b) { return as_type<int>(as_type<uint>(a) - as_type<uint>(b)); }
inline int ws_wmul(int a, int b) { return as_type<int>(as_type<uint>(a) * as_type<uint>(b)); }
inline uint ws_wadd(uint a, uint b) { return a + b; }
inline uint ws_wsub(uint a, uint b) { return a - b; }
inline uint ws_wmul(uint a, uint b) { return a * b; }

// Rust's wrapping_shl masks the shift amount to the type's width
inline ulong ws_wshl(ulong a, uint n) { return a << (n & 63u); }
inline long ws_wshl(long a, uint n) { return as_type<long>(as_type<ulong>(a) << (n & 63u)); }
inline uint ws_wshl(uint a, uint n) { return a << (n & 31u); }
inline int ws_wshl(int a, uint n) { return as_type<int>(as_type<uint>(a) << (n & 31u)); }

// Euclidean division and remainder for a nonzero divisor, as Rust's div_euclid/rem_euclid
inline long ws_rem_euclid(long a, long b) {
    long r = a % b;
    return r < 0 ? (b < 0 ? r - b : r + b) : r;
}
inline long ws_div_euclid(long a, long b) {
    long q = a / b;
    if (a % b < 0) {
        return b > 0 ? q - 1 : q + 1;
    }
    return q;
}
inline ulong ws_rem_euclid(ulong a, ulong b) { return a % b; }
inline ulong ws_div_euclid(ulong a, ulong b) { return a / b; }
inline int ws_rem_euclid(int a, int b) { return int(ws_rem_euclid(long(a), long(b))); }
inline int ws_div_euclid(int a, int b) { return int(ws_div_euclid(long(a), long(b))); }
inline uint ws_rem_euclid(uint a, uint b) { return a % b; }
inline uint ws_div_euclid(uint a, uint b) { return a / b; }

inline uint ws_count_ones(ulong x) { return uint(popcount(x)); }
inline uint ws_count_ones(long x) { return uint(popcount(as_type<ulong>(x))); }
inline uint ws_count_ones(uint x) { return popcount(x); }
inline uint ws_trailing_zeros(ulong x) { return uint(ctz(x)); }
inline uint ws_trailing_zeros(uint x) { return ctz(x); }
inline uint ws_leading_zeros(ulong x) { return uint(clz(x)); }
inline uint ws_leading_zeros(uint x) { return clz(x); }

inline State ws_load(device const ulong* p) {
    State s;
    for (uint i = 0; i < WS_W; i++) {
        s[i] = p[i];
    }
    return s;
}

inline void ws_store(device ulong* p, thread const State& s) {
    for (uint i = 0; i < WS_W; i++) {
        p[i] = s[i];
    }
}
