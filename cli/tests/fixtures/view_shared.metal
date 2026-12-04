// lowered from the generated Rust model by warpspec-lir

constant ulong m_W = 1ul;
constant ulong m_SLOTS = 16ul;
constant ulong m_MASK_WORDS = 1ul;
constant bool m_CHECK_DEADLOCK = false;
constant bool m_SYMMETRY = false;
constant uint m_BUILT = 0u;
constant uint m_CONSTRAINED = 1u;
constant uint m_DISABLED = 2u;
constant uint m_OVERFLOW = 3u;
constant ulong m_INIT_GENERATED = 1ul;
constant bool m_INIT_ERROR = false;
constant bool m_VIEW = true;
constant uint m_INV_EVAL_ERROR = 1073741824u;
constant uint m_INV_OVERFLOW = 536870912u;

inline array<ulong, 1> m_enabled(thread const array<ulong, 1>& s);
inline uint m_build(thread const array<ulong, 1>& s, thread array<ulong, 1>& t, uint k);
template <typename S> inline uint m_successors(thread const array<ulong, 1>& s, thread S& ws_sink);
inline uint m_invariants_hold(thread const array<ulong, 1>& s);
inline uint m_invariant_failed(thread const array<ulong, 1>& s, uint k);
inline ulong m_fmix(ulong x);
inline ulong m_fingerprint(thread const array<ulong, 1>& s);

inline array<ulong, 1> m_enabled(thread const array<ulong, 1>& s) {
    array<ulong, 1> m = ws_fill<ulong, 1>(0ul);
    {
        ulong v3 = ((s[0ul] >> 0) & 31ul);
        long v4 = ws_wadd(long(v3), 0l);
        bool v5 = (v4 == 0l);
        m[0ul] = (m[0ul] | (ulong(v5) << 0));
    }
    {
        ulong v3_1 = ((s[0ul] >> 0) & 31ul);
        long v4_1 = ws_wadd(long(v3_1), 0l);
        bool v5_1 = (v4_1 == 0l);
        m[0ul] = (m[0ul] | (ulong(v5_1) << 1));
    }
    {
        ulong v3_2 = ((s[0ul] >> 0) & 31ul);
        long v4_2 = ws_wadd(long(v3_2), 0l);
        bool v5_2 = (v4_2 == 0l);
        m[0ul] = (m[0ul] | (ulong(v5_2) << 2));
    }
    {
        ulong v3_3 = ((s[0ul] >> 0) & 31ul);
        long v4_3 = ws_wadd(long(v3_3), 0l);
        bool v5_3 = (v4_3 == 0l);
        m[0ul] = (m[0ul] | (ulong(v5_3) << 3));
    }
    {
        ulong v3_4 = ((s[0ul] >> 0) & 31ul);
        long v4_4 = ws_wadd(long(v3_4), 0l);
        bool v5_4 = (v4_4 == 0l);
        m[0ul] = (m[0ul] | (ulong(v5_4) << 4));
    }
    {
        ulong v3_5 = ((s[0ul] >> 0) & 31ul);
        long v4_5 = ws_wadd(long(v3_5), 0l);
        bool v5_5 = (v4_5 == 0l);
        m[0ul] = (m[0ul] | (ulong(v5_5) << 5));
    }
    {
        ulong v3_6 = ((s[0ul] >> 0) & 31ul);
        long v4_6 = ws_wadd(long(v3_6), 0l);
        bool v5_6 = (v4_6 == 0l);
        m[0ul] = (m[0ul] | (ulong(v5_6) << 6));
    }
    {
        ulong v3_7 = ((s[0ul] >> 0) & 31ul);
        long v4_7 = ws_wadd(long(v3_7), 0l);
        bool v5_7 = (v4_7 == 0l);
        m[0ul] = (m[0ul] | (ulong(v5_7) << 7));
    }
    {
        ulong v3_8 = ((s[0ul] >> 0) & 31ul);
        long v4_8 = ws_wadd(long(v3_8), 0l);
        bool v5_8 = (v4_8 == 0l);
        m[0ul] = (m[0ul] | (ulong(v5_8) << 8));
    }
    {
        ulong v3_9 = ((s[0ul] >> 0) & 31ul);
        long v4_9 = ws_wadd(long(v3_9), 0l);
        bool v5_9 = (v4_9 == 0l);
        m[0ul] = (m[0ul] | (ulong(v5_9) << 9));
    }
    {
        ulong v3_10 = ((s[0ul] >> 0) & 31ul);
        long v4_10 = ws_wadd(long(v3_10), 0l);
        bool v5_10 = (v4_10 == 0l);
        m[0ul] = (m[0ul] | (ulong(v5_10) << 10));
    }
    {
        ulong v3_11 = ((s[0ul] >> 0) & 31ul);
        long v4_11 = ws_wadd(long(v3_11), 0l);
        bool v5_11 = (v4_11 == 0l);
        m[0ul] = (m[0ul] | (ulong(v5_11) << 11));
    }
    {
        ulong v3_12 = ((s[0ul] >> 0) & 31ul);
        long v4_12 = ws_wadd(long(v3_12), 0l);
        bool v5_12 = (v4_12 == 0l);
        m[0ul] = (m[0ul] | (ulong(v5_12) << 12));
    }
    {
        ulong v3_13 = ((s[0ul] >> 0) & 31ul);
        long v4_13 = ws_wadd(long(v3_13), 0l);
        bool v5_13 = (v4_13 == 0l);
        m[0ul] = (m[0ul] | (ulong(v5_13) << 13));
    }
    {
        ulong v3_14 = ((s[0ul] >> 0) & 31ul);
        long v4_14 = ws_wadd(long(v3_14), 0l);
        bool v5_14 = (v4_14 == 0l);
        m[0ul] = (m[0ul] | (ulong(v5_14) << 14));
    }
    {
        ulong v3_15 = ((s[0ul] >> 0) & 31ul);
        long v4_15 = ws_wadd(long(v3_15), 0l);
        bool v5_15 = (v4_15 == 0l);
        m[0ul] = (m[0ul] | (ulong(v5_15) << 15));
    }
    return m;
}

inline uint m_build(thread const array<ulong, 1>& s, thread array<ulong, 1>& t, uint k) {
    switch (k) {
    case 0u:
        {
            {
                t[0ul] = ((t[0ul] & (~31ul)) | (1ul << 0));
                return ((1u << 2) | m_BUILT);
            }
        }
    case 1u:
        {
            {
                t[0ul] = ((t[0ul] & (~31ul)) | (2ul << 0));
                return ((1u << 2) | m_BUILT);
            }
        }
    case 2u:
        {
            {
                t[0ul] = ((t[0ul] & (~31ul)) | (3ul << 0));
                return ((1u << 2) | m_BUILT);
            }
        }
    case 3u:
        {
            {
                t[0ul] = ((t[0ul] & (~31ul)) | (4ul << 0));
                return ((1u << 2) | m_BUILT);
            }
        }
    case 4u:
        {
            {
                t[0ul] = ((t[0ul] & (~31ul)) | (5ul << 0));
                return ((1u << 2) | m_BUILT);
            }
        }
    case 5u:
        {
            {
                t[0ul] = ((t[0ul] & (~31ul)) | (6ul << 0));
                return ((1u << 2) | m_BUILT);
            }
        }
    case 6u:
        {
            {
                t[0ul] = ((t[0ul] & (~31ul)) | (7ul << 0));
                return ((1u << 2) | m_BUILT);
            }
        }
    case 7u:
        {
            {
                t[0ul] = ((t[0ul] & (~31ul)) | (8ul << 0));
                return ((1u << 2) | m_BUILT);
            }
        }
    case 8u:
        {
            {
                t[0ul] = ((t[0ul] & (~31ul)) | (9ul << 0));
                return ((1u << 2) | m_BUILT);
            }
        }
    case 9u:
        {
            {
                t[0ul] = ((t[0ul] & (~31ul)) | (10ul << 0));
                return ((1u << 2) | m_BUILT);
            }
        }
    case 10u:
        {
            {
                t[0ul] = ((t[0ul] & (~31ul)) | (11ul << 0));
                return ((1u << 2) | m_BUILT);
            }
        }
    case 11u:
        {
            {
                t[0ul] = ((t[0ul] & (~31ul)) | (12ul << 0));
                return ((1u << 2) | m_BUILT);
            }
        }
    case 12u:
        {
            {
                t[0ul] = ((t[0ul] & (~31ul)) | (13ul << 0));
                return ((1u << 2) | m_BUILT);
            }
        }
    case 13u:
        {
            {
                t[0ul] = ((t[0ul] & (~31ul)) | (14ul << 0));
                return ((1u << 2) | m_BUILT);
            }
        }
    case 14u:
        {
            {
                t[0ul] = ((t[0ul] & (~31ul)) | (15ul << 0));
                return ((1u << 2) | m_BUILT);
            }
        }
    case 15u:
        {
            {
                t[0ul] = ((t[0ul] & (~31ul)) | (16ul << 0));
                return ((1u << 2) | m_BUILT);
            }
        }
    default:
        {
            return m_OVERFLOW;
        }
    }
}

template <typename S> inline uint m_successors(thread const array<ulong, 1>& s, thread S& ws_sink) {
    array<ulong, 1> m = m_enabled(s);
    uint n = 0u;
    ulong w = 0ul;
    while ((w < m_MASK_WORDS)) {
        ulong b = m[w];
        while ((b != 0ul)) {
            uint k = ((uint(w) * 64u) + ws_trailing_zeros(b));
            b = (b & (b - 1ul));
            array<ulong, 1> t = s;
            uint r = m_build(s, t, k);
            uint c = (r & 3u);
            if ((c != m_DISABLED)) {
                uint j = (r >> 2);
                while ((j > 0u)) {
                    j = (j - 1u);
                    n = (n + 1u);
                    ws_sink.generated();
                    if ((c == m_BUILT)) {
                        ws_sink.emit(t);
                    } else {
                        if ((c == m_OVERFLOW)) {
                            ws_sink.overflow();
                        }
                    }
                }
            }
        }
        w = (w + 1ul);
    }
    return n;
}

inline uint m_invariants_hold(thread const array<ulong, 1>& s) {
    ulong v6 = ((s[0ul] >> 0) & 31ul);
    long v7 = ws_wadd(long(v6), 0l);
    bool v8 = (v7 <= 1l);
    if ((!v8)) {
        return 1u;
    }
    return 0u;
}

inline uint m_invariant_failed(thread const array<ulong, 1>& s, uint k) {
    ulong v6 = ((s[0ul] >> 0) & 31ul);
    long v7 = ws_wadd(long(v6), 0l);
    bool v8 = (v7 <= 1l);
    if ((k == 1u)) {
        if ((!v8)) {
            return 1u;
        }
    }
    return 0u;
}

inline ulong m_fmix(ulong x) {
    x = (x ^ (x >> 30));
    x = (x * 13787848793156543929ul);
    x = (x ^ (x >> 27));
    x = (x * 10723151780598845931ul);
    return (x ^ (x >> 31));
}

inline ulong m_fingerprint(thread const array<ulong, 1>& s) {
    ulong v0 = ((s[0ul] >> 0) & 31ul);
    long v1 = ws_wadd(long(v0), 0l);
    bool v2 = (0l < v1);
    array<ulong, 1> view = ws_fill<ulong, 1>(0ul);
    view[0ul] = (view[0ul] | (ulong(v2) << 0));
    return m_fmix((11400714819323198485ul ^ view[0ul]));
}

constant bool CHECK_DEADLOCK = m_CHECK_DEADLOCK;
constant uint PRUNED_PROPERTY = 0u;
constant uint PRUNED_TRUNCATED = 0u;
template <typename S> inline uint successors(thread const State& s, thread S& sink) { return m_successors(s, sink); }
inline uint invariants_hold(thread const State& s) { return m_invariants_hold(s); }
inline ulong fingerprint(thread const State& s) { return m_fingerprint(s); }

template <typename F> inline uint traced_successors(thread const State& s, thread F& f) {
    auto m = m_enabled(s);
    uint n = 0u;
    for (ulong w = 0ul; w < m_MASK_WORDS; w++) {
        ulong b = m[w];
        while (b != 0ul) {
            uint k = uint(w) * 64u + ws_trailing_zeros(b);
            b &= b - 1ul;
            array<ulong, 1> from = ws_fill<ulong, 1>(0ul);
            State t = s;
            uint r = m_build(s, t, k);
            if ((r & 3u) != m_DISABLED) {
                n += r >> 2;
            }
            if ((r & 3u) == m_BUILT) {
                for (uint j = r >> 2; j > 0u; j--) {
                    f.emit(k, t);
                }
            }
            if ((r & 3u) == m_OVERFLOW && (r >> 2) > 0u) {
                f.overflow(k);
            }
        }
    }
    return n;
}
