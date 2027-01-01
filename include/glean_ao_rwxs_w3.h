#ifndef GLEAN_AO_RWXS_W3_H
#define GLEAN_AO_RWXS_W3_H

/*
 * glean_ao_rwxs_w3.h — Wave 3 Colony Wiring Header for glean
 *
 * Strictly additive, standalone freestanding C11 + 0-import wasm32 header
 * (-nostdlib -fno-builtin) wiring two formally certified Wave 3 modules:
 *   - W3-02: Non-Abelian Pass-Commutation Commutator-Surprise, Gauge Conjugation
 *            Invariance, Exact Discrete Hall-Witt / Bianchi Conservation, and
 *            Zero-Memory Non-Abelian N5 Pass Rewind over SL(2, Z / 2^64 Z).
 *   - W3-07: Zero-LUT SWAR 2-Adic Valuation v_2 / Ultrametric Ball Geometry,
 *            6-Step Branchless Quadratic-Doubling Hensel-Newton 64-Bit Modular
 *            Inverse, Exact Division-Free Odd Quotient, and Coupled 6-Step
 *            Quadratic Polynomial Hensel Lift Solver.
 *   - Joint W3-02 x W3-07 Bridge: Exact GL(2, Z / 2^64 Z) Reversible Pass
 *            Inversion (for any odd determinant via W3-07 Hensel) and Pass-
 *            Commutation Curvature Receipt Certification.
 *
 * Pure-Softspace Guarantees:
 *   - Dependencies strictly limited to <stdint.h>, <stddef.h>, <stdbool.h>
 *   - Zero heap, zero hot LUTs, zero div/mod, zero FMA, zero libm, zero UB
 *   - Bidirectional fail-closed 64 B HWM1 framing + 32 B anti-replay FSM
 *     + 16 KiB L1d HWM1 pass-basin state table
 */

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#if defined(__cplusplus)
#define GLEAN_W3_STATIC_ASSERT(c, m) static_assert((c), m)
#else
#define GLEAN_W3_STATIC_ASSERT(c, m) _Static_assert((c), m)
#endif

/* ============================================================================
 * 0. Bidirectional Fail-Closed 64 B HWM1 Wire Framing & 16 KiB L1d State Table
 * ============================================================================ */

#define GLEAN_W3_HWM1_MAGIC   0x314D5748u /* "HWM1" LE */
#define GLEAN_W3_KIND_CMD     0x43334C47u /* "GL3C" LE */
#define GLEAN_W3_KIND_RESP    0x52334C47u /* "GL3R" LE */
#define GLEAN_W3_PROTO_VER    0x00030001u
#define GLEAN_W3_KEY0         UINT64_C(0x474C45414E573330)
#define GLEAN_W3_KEY1         UINT64_C(0x9E3779B97F4A7C15)

typedef struct {
    uint32_t magic;
    uint32_t kind;
    uint32_t version;
    uint32_t flags;
    uint64_t epoch;
    uint64_t seq_nonce;
    uint64_t payload0;
    uint64_t payload1;
    uint32_t mac32;
    uint32_t reserved;
    uint64_t mac64;
} GleanW3Hwm64;
GLEAN_W3_STATIC_ASSERT(sizeof(GleanW3Hwm64) == 64u, "GleanW3Hwm64 must be exact 64 B");

typedef struct {
    uint64_t last_epoch;
    uint64_t last_nonce;
    uint64_t accepted;
    uint64_t rejected;
} GleanW3HwmState;
GLEAN_W3_STATIC_ASSERT(sizeof(GleanW3HwmState) == 32u, "GleanW3HwmState must be exact 32 B");

typedef struct {
    uint8_t sector[16384];
} GleanW3Hwm1StateTable16K;
GLEAN_W3_STATIC_ASSERT(sizeof(GleanW3Hwm1StateTable16K) == 16384u,
                       "GleanW3Hwm1StateTable16K must be exact 16 KiB L1d");

static inline uint64_t glean_w3_rotl64(uint64_t x, uint32_t r) {
    uint32_t s = r & 63u;
    return (s != 0u) ? ((x << s) | (x >> (64u - s))) : x;
}

static inline uint64_t glean_w3_splitmix64(uint64_t x) {
    x += UINT64_C(0x9E3779B97F4A7C15);
    x = (x ^ (x >> 30u)) * UINT64_C(0xBF58476D1CE4E5B9);
    x = (x ^ (x >> 27u)) * UINT64_C(0x94D049BB133111EB);
    return x ^ (x >> 31u);
}

static inline uint32_t glean_w3_ct_eq64(uint64_t a, uint64_t b) {
    uint64_t d = a ^ b;
    d |= (d >> 32u);
    d |= (d >> 16u);
    d |= (d >> 8u);
    d |= (d >> 4u);
    d |= (d >> 2u);
    d |= (d >> 1u);
    return (uint32_t)((~d) & 1ULL);
}

static inline uint32_t glean_w3_ct_eq32(uint32_t a, uint32_t b) {
    uint32_t d = a ^ b;
    d |= (d >> 16u);
    d |= (d >> 8u);
    d |= (d >> 4u);
    d |= (d >> 2u);
    d |= (d >> 1u);
    return (~d) & 1u;
}

static inline uint64_t glean_w3_siparx64(uint64_t m0, uint64_t m1, uint64_t m2,
                                         uint64_t m3, uint64_t m4, uint64_t m5,
                                         uint64_t k0, uint64_t k1) {
    uint64_t v0 = UINT64_C(0x736f6d6570736575) ^ k0;
    uint64_t v1 = UINT64_C(0x646f72616e646f6d) ^ k1;
    uint64_t v2 = UINT64_C(0x6c7967656e657261) ^ k0;
    uint64_t v3 = UINT64_C(0x7465646279746573) ^ k1;
    uint64_t ms[6];
    ms[0] = m0;
    ms[1] = m1;
    ms[2] = m2;
    ms[3] = m3;
    ms[4] = m4;
    ms[5] = m5;
    for (uint32_t i = 0u; i < 6u; ++i) {
        v3 ^= ms[i];
        for (uint32_t r = 0u; r < 2u; ++r) {
            v0 += v1; v1 = glean_w3_rotl64(v1, 13u); v1 ^= v0; v0 = glean_w3_rotl64(v0, 32u);
            v2 += v3; v3 = glean_w3_rotl64(v3, 16u); v3 ^= v2;
            v0 += v3; v3 = glean_w3_rotl64(v3, 21u); v3 ^= v0;
            v2 += v1; v1 = glean_w3_rotl64(v1, 17u); v1 ^= v2; v2 = glean_w3_rotl64(v2, 32u);
        }
        v0 ^= ms[i];
    }
    v2 ^= 0xFFULL;
    for (uint32_t r = 0u; r < 4u; ++r) {
        v0 += v1; v1 = glean_w3_rotl64(v1, 13u); v1 ^= v0; v0 = glean_w3_rotl64(v0, 32u);
        v2 += v3; v3 = glean_w3_rotl64(v3, 16u); v3 ^= v2;
        v0 += v3; v3 = glean_w3_rotl64(v3, 21u); v3 ^= v0;
        v2 += v1; v1 = glean_w3_rotl64(v1, 17u); v1 ^= v2; v2 = glean_w3_rotl64(v2, 32u);
    }
    return (v0 ^ v1) ^ (v2 ^ v3);
}

static inline void glean_w3_hwm1_state_init(GleanW3HwmState *st) {
    if (st == NULL) return;
    st->last_epoch = 0ULL;
    st->last_nonce = 0ULL;
    st->accepted   = 0ULL;
    st->rejected   = 0ULL;
}

static inline void glean_w3_hwm1_table_touch(GleanW3Hwm1StateTable16K *tbl, uint32_t idx,
                                             uint8_t trit, uint8_t heat, uint8_t flux) {
    if (tbl == NULL) return;
    tbl->sector[idx & 16383u] = (uint8_t)(((trit & 3u) << 6u) | ((heat & 7u) << 3u) | (flux & 7u));
}

static inline uint8_t glean_w3_hwm1_table_read(const GleanW3Hwm1StateTable16K *tbl, uint32_t idx) {
    if (tbl == NULL) return 0u;
    return tbl->sector[idx & 16383u];
}

static inline void glean_w3_hwm1_seal(GleanW3Hwm64 *f, uint32_t kind, uint32_t flags,
                                      uint64_t epoch, uint64_t nonce,
                                      uint64_t p0, uint64_t p1,
                                      uint64_t k0, uint64_t k1) {
    if (f == NULL) return;
    f->magic     = GLEAN_W3_HWM1_MAGIC;
    f->kind      = kind;
    f->version   = GLEAN_W3_PROTO_VER;
    f->flags     = flags;
    f->epoch     = epoch;
    f->seq_nonce = nonce;
    f->payload0  = p0;
    f->payload1  = p1;
    f->reserved  = 0u;
    uint64_t h0  = ((uint64_t)f->magic) | ((uint64_t)f->kind << 32u);
    uint64_t h1  = ((uint64_t)f->version) | ((uint64_t)f->flags << 32u);
    uint64_t m64 = glean_w3_siparx64(h0, h1, epoch, nonce, p0, p1, k0, k1);
    f->mac32     = (uint32_t)((m64 ^ (m64 >> 32u)) & 0xFFFFFFFFULL);
    f->mac64     = m64;
}

static inline uint32_t glean_w3_hwm1_verify(GleanW3HwmState *st, const GleanW3Hwm64 *f,
                                            uint32_t expected_kind,
                                            uint64_t k0, uint64_t k1) {
    if (st == NULL || f == NULL) return 0u;
    uint32_t hdr_ok = glean_w3_ct_eq32(f->magic, GLEAN_W3_HWM1_MAGIC) &
                      glean_w3_ct_eq32(f->kind, expected_kind) &
                      glean_w3_ct_eq32(f->version, GLEAN_W3_PROTO_VER) &
                      glean_w3_ct_eq32(f->reserved, 0u);
    uint32_t replay_ok = (uint32_t)((f->epoch > st->last_epoch) ||
                                    ((f->epoch == st->last_epoch) && (f->seq_nonce > st->last_nonce)));
    uint64_t h0  = ((uint64_t)f->magic) | ((uint64_t)f->kind << 32u);
    uint64_t h1  = ((uint64_t)f->version) | ((uint64_t)f->flags << 32u);
    uint64_t m64 = glean_w3_siparx64(h0, h1, f->epoch, f->seq_nonce,
                                     f->payload0, f->payload1, k0, k1);
    uint32_t m32 = (uint32_t)((m64 ^ (m64 >> 32u)) & 0xFFFFFFFFULL);
    uint32_t mac_ok = glean_w3_ct_eq64(m64, f->mac64) & glean_w3_ct_eq32(m32, f->mac32);
    uint32_t ok = hdr_ok & replay_ok & mac_ok;
    if (ok != 0u) {
        st->last_epoch = f->epoch;
        st->last_nonce = f->seq_nonce;
        st->accepted  += 1ULL;
        return 1u;
    }
    st->rejected += 1ULL;
    return 0u;
}

static inline void glean_w3_hwm1_seal_cmd(GleanW3Hwm64 *f, uint32_t flags,
                                          uint64_t epoch, uint64_t nonce,
                                          uint64_t p0, uint64_t p1) {
    glean_w3_hwm1_seal(f, GLEAN_W3_KIND_CMD, flags, epoch, nonce, p0, p1,
                       GLEAN_W3_KEY0, GLEAN_W3_KEY1);
}

static inline void glean_w3_hwm1_seal_resp(GleanW3Hwm64 *f, uint32_t flags,
                                           uint64_t epoch, uint64_t nonce,
                                           uint64_t p0, uint64_t p1) {
    glean_w3_hwm1_seal(f, GLEAN_W3_KIND_RESP, flags, epoch, nonce, p0, p1,
                       GLEAN_W3_KEY0, GLEAN_W3_KEY1);
}

/* ============================================================================
 * 1. W3-02: Non-Abelian Pass-Commutation & Hall-Witt Curvature in SL(2, Z/2^64Z)
 * ============================================================================ */

typedef struct {
    uint64_t a;
    uint64_t b;
    uint64_t c;
    uint64_t d;
} GleanW3Mat2;
GLEAN_W3_STATIC_ASSERT(sizeof(GleanW3Mat2) == 32u, "GleanW3Mat2 must be exact 32 B");

static inline GleanW3Mat2 glean_w3_sl2_identity(void) {
    GleanW3Mat2 id = { 1ULL, 0ULL, 0ULL, 1ULL };
    return id;
}

static inline GleanW3Mat2 glean_w3_sl2_shear_upper(uint64_t k) {
    GleanW3Mat2 m = { 1ULL, k, 0ULL, 1ULL };
    return m;
}

static inline GleanW3Mat2 glean_w3_sl2_shear_lower(uint64_t k) {
    GleanW3Mat2 m = { 1ULL, 0ULL, k, 1ULL };
    return m;
}

static inline bool glean_w3_sl2_eq(GleanW3Mat2 x, GleanW3Mat2 y) {
    uint64_t diff = (x.a ^ y.a) | (x.b ^ y.b) | (x.c ^ y.c) | (x.d ^ y.d);
    return (diff == 0ULL);
}

static inline bool glean_w3_sl2_is_identity(GleanW3Mat2 x) {
    uint64_t diff = (x.a ^ 1ULL) | x.b | x.c | (x.d ^ 1ULL);
    return (diff == 0ULL);
}

static inline uint64_t glean_w3_sl2_det(GleanW3Mat2 x) {
    return (x.a * x.d) - (x.b * x.c);
}

static inline uint64_t glean_w3_sl2_trace(GleanW3Mat2 x) {
    return x.a + x.d;
}

static inline GleanW3Mat2 glean_w3_sl2_mul(GleanW3Mat2 x, GleanW3Mat2 y) {
    GleanW3Mat2 r;
    r.a = (x.a * y.a) + (x.b * y.c);
    r.b = (x.a * y.b) + (x.b * y.d);
    r.c = (x.c * y.a) + (x.d * y.c);
    r.d = (x.c * y.b) + (x.d * y.d);
    return r;
}

static inline GleanW3Mat2 glean_w3_sl2_inv(GleanW3Mat2 x) {
    GleanW3Mat2 r;
    r.a = x.d;
    r.b = 0ULL - x.b;
    r.c = 0ULL - x.c;
    r.d = x.a;
    return r;
}

static inline GleanW3Mat2 glean_w3_sl2_from_shears(uint64_t k0, uint64_t m0,
                                                   uint64_t k1, uint64_t m1) {
    GleanW3Mat2 u0 = glean_w3_sl2_shear_upper(k0);
    GleanW3Mat2 l0 = glean_w3_sl2_shear_lower(m0);
    GleanW3Mat2 u1 = glean_w3_sl2_shear_upper(k1);
    GleanW3Mat2 l1 = glean_w3_sl2_shear_lower(m1);
    return glean_w3_sl2_mul(glean_w3_sl2_mul(u0, l0), glean_w3_sl2_mul(u1, l1));
}

/* Pass-commutation surprise [P, Q] = P * Q * P^-1 * Q^-1: P * Q == [P, Q] * Q * P */
static inline GleanW3Mat2 glean_w3_sl2_pass_commutator(GleanW3Mat2 p, GleanW3Mat2 q) {
    GleanW3Mat2 pq   = glean_w3_sl2_mul(p, q);
    GleanW3Mat2 ipiq = glean_w3_sl2_mul(glean_w3_sl2_inv(p), glean_w3_sl2_inv(q));
    return glean_w3_sl2_mul(pq, ipiq);
}

static inline GleanW3Mat2 glean_w3_sl2_comm_right(GleanW3Mat2 x, GleanW3Mat2 y) {
    GleanW3Mat2 ixiy = glean_w3_sl2_mul(glean_w3_sl2_inv(x), glean_w3_sl2_inv(y));
    GleanW3Mat2 xy   = glean_w3_sl2_mul(x, y);
    return glean_w3_sl2_mul(ixiy, xy);
}

static inline GleanW3Mat2 glean_w3_sl2_conj(GleanW3Mat2 x, GleanW3Mat2 y) {
    return glean_w3_sl2_mul(glean_w3_sl2_mul(glean_w3_sl2_inv(y), x), y);
}

static inline GleanW3Mat2 glean_w3_sl2_conj_left(GleanW3Mat2 x, GleanW3Mat2 y) {
    return glean_w3_sl2_mul(glean_w3_sl2_mul(y, x), glean_w3_sl2_inv(y));
}

static inline GleanW3Mat2 glean_w3_sl2_hall_witt_product(GleanW3Mat2 a,
                                                         GleanW3Mat2 b,
                                                         GleanW3Mat2 c) {
    GleanW3Mat2 t1 = glean_w3_sl2_conj(
        glean_w3_sl2_comm_right(glean_w3_sl2_comm_right(a, glean_w3_sl2_inv(b)), c), b);
    GleanW3Mat2 t2 = glean_w3_sl2_conj(
        glean_w3_sl2_comm_right(glean_w3_sl2_comm_right(b, glean_w3_sl2_inv(c)), a), c);
    GleanW3Mat2 t3 = glean_w3_sl2_conj(
        glean_w3_sl2_comm_right(glean_w3_sl2_comm_right(c, glean_w3_sl2_inv(a)), b), a);
    return glean_w3_sl2_mul(glean_w3_sl2_mul(t1, t2), t3);
}

static inline GleanW3Mat2 glean_w3_sl2_hall_witt_left_product(GleanW3Mat2 a,
                                                              GleanW3Mat2 b,
                                                              GleanW3Mat2 c) {
    GleanW3Mat2 t1 = glean_w3_sl2_conj_left(
        glean_w3_sl2_pass_commutator(a, glean_w3_sl2_pass_commutator(glean_w3_sl2_inv(b), c)), b);
    GleanW3Mat2 t2 = glean_w3_sl2_conj_left(
        glean_w3_sl2_pass_commutator(b, glean_w3_sl2_pass_commutator(glean_w3_sl2_inv(c), a)), c);
    GleanW3Mat2 t3 = glean_w3_sl2_conj_left(
        glean_w3_sl2_pass_commutator(c, glean_w3_sl2_pass_commutator(glean_w3_sl2_inv(a), b)), a);
    return glean_w3_sl2_mul(glean_w3_sl2_mul(t1, t2), t3);
}

static inline GleanW3Mat2 glean_w3_sl2_n5_pass_apply(GleanW3Mat2 state,
                                                     const GleanW3Mat2 *passes,
                                                     size_t count) {
    if (passes == NULL) return state;
    GleanW3Mat2 cur = state;
    for (size_t i = 0u; i < count; ++i) {
        cur = glean_w3_sl2_mul(passes[i], cur);
    }
    return cur;
}

static inline GleanW3Mat2 glean_w3_sl2_n5_pass_rewind(GleanW3Mat2 state,
                                                      const GleanW3Mat2 *passes,
                                                      size_t count) {
    if (passes == NULL) return state;
    GleanW3Mat2 cur = state;
    size_t i = count;
    while (i > 0u) {
        --i;
        cur = glean_w3_sl2_mul(glean_w3_sl2_inv(passes[i]), cur);
    }
    return cur;
}

/* ============================================================================
 * 2. W3-07: Zero-LUT 2-Adic Ultrametric Geometry & 6-Step Hensel Inverse
 * ============================================================================ */

static inline uint32_t glean_w3_popcnt64(uint64_t x) {
    x = x - ((x >> 1u) & UINT64_C(0x5555555555555555));
    x = (x & UINT64_C(0x3333333333333333)) + ((x >> 2u) & UINT64_C(0x3333333333333333));
    x = (x + (x >> 4u)) & UINT64_C(0x0F0F0F0F0F0F0F0F);
    return (uint32_t)((x * UINT64_C(0x0101010101010101)) >> 56u);
}

static inline uint32_t glean_w3_ctz64(uint64_t x) {
    uint64_t lsb = x & (0ULL - x);
    return glean_w3_popcnt64(lsb - 1ULL);
}

static inline uint32_t glean_w3_v2_u64(uint64_t x) {
    return glean_w3_ctz64(x);
}

static inline bool glean_w3_div_pow2_u64(uint32_t k, uint64_t x) {
    if (k == 0u) return true;
    if (k >= 64u) return (x == 0ULL);
    uint64_t mask = (1ULL << k) - 1ULL;
    return ((x & mask) == 0ULL);
}

static inline bool glean_w3_in_ball_u64(uint64_t center, uint32_t r, uint64_t point) {
    return glean_w3_div_pow2_u64(r, point - center);
}

static inline uint32_t glean_w3_ultrametric_val_diff_u64(uint64_t x, uint64_t y) {
    return glean_w3_ctz64(x - y);
}

static inline bool glean_w3_ball_contained_u64(uint64_t x, uint32_t r1,
                                               uint64_t y, uint32_t r2) {
    return (r1 <= r2) && glean_w3_in_ball_u64(x, r1, y);
}

static inline bool glean_w3_balls_intersect_u64(uint64_t x, uint32_t r1,
                                                uint64_t y, uint32_t r2) {
    uint32_t r_min = (r1 <= r2) ? r1 : r2;
    return glean_w3_div_pow2_u64(r_min, x - y);
}

/* Single quadratic-doubling Hensel-Newton step: w' = w * (2 - a * w) */
static inline uint64_t glean_w3_hensel_step_u64(uint64_t a, uint64_t w) {
    return w * (2ULL - (a * w));
}

/* 6-step branchless exact 64-bit inverse mod 2^64 for ANY odd `a`: 2^1 -> ... -> 2^64 */
static inline uint64_t glean_w3_hensel_inv64_odd(uint64_t a) {
    uint64_t w = 1ULL;
    w = glean_w3_hensel_step_u64(a, w);
    w = glean_w3_hensel_step_u64(a, w);
    w = glean_w3_hensel_step_u64(a, w);
    w = glean_w3_hensel_step_u64(a, w);
    w = glean_w3_hensel_step_u64(a, w);
    w = glean_w3_hensel_step_u64(a, w);
    return w;
}

static inline uint64_t glean_w3_hensel_inv64(uint64_t a, bool *out_ok) {
    if ((a & 1ULL) == 0ULL) {
        if (out_ok != NULL) *out_ok = false;
        return 0ULL;
    }
    uint64_t inv = glean_w3_hensel_inv64_odd(a);
    if (out_ok != NULL) *out_ok = ((a * inv) == 1ULL);
    return inv;
}

static inline uint64_t glean_w3_hensel_div_exact_u64(uint64_t num, uint64_t odd_den) {
    return num * glean_w3_hensel_inv64_odd(odd_den);
}

static inline uint64_t glean_w3_quad_eval_u64(uint64_t c2, uint64_t c1,
                                              uint64_t c0, uint64_t x) {
    return ((c2 * x) + c1) * x + c0;
}

static inline uint64_t glean_w3_quad_deriv_u64(uint64_t c2, uint64_t c1, uint64_t x) {
    return ((c2 << 1u) * x) + c1;
}

static inline bool glean_w3_quad_hensel_solve64(uint64_t c2, uint64_t c1, uint64_t c0,
                                                uint64_t x0,
                                                uint64_t *out_root,
                                                uint64_t *out_dinv) {
    uint64_t f0 = glean_w3_quad_eval_u64(c2, c1, c0, x0);
    uint64_t d0 = glean_w3_quad_deriv_u64(c2, c1, x0);
    if (((f0 & 1ULL) != 0ULL) || ((d0 & 1ULL) == 0ULL)) return false;

    uint64_t x   = x0;
    uint64_t inv = 1ULL;
    for (uint32_t step = 0u; step < 6u; ++step) {
        uint64_t fx = glean_w3_quad_eval_u64(c2, c1, c0, x);
        x = x - (fx * inv);
        uint64_t fp = glean_w3_quad_deriv_u64(c2, c1, x);
        inv = glean_w3_hensel_step_u64(fp, inv);
    }

    uint64_t fres  = glean_w3_quad_eval_u64(c2, c1, c0, x);
    uint64_t fpres = glean_w3_quad_deriv_u64(c2, c1, x);
    if ((fres != 0ULL) || ((fpres * inv) != 1ULL)) return false;
    if (out_root != NULL) *out_root = x;
    if (out_dinv != NULL) *out_dinv = inv;
    return true;
}

/* ============================================================================
 * 3. Joint W3-02 x W3-07 Bridge: GL(2, Z / 2^64 Z) Hensel Pass Inversion
 * ============================================================================ */

/* Exact fail-closed inverse in GL(2, Z / 2^64 Z) via 6-step W3-07 Hensel det^-1 */
static inline bool glean_w3_gl2_inv(GleanW3Mat2 m, GleanW3Mat2 *out_inv) {
    if (out_inv == NULL) return false;
    uint64_t det = glean_w3_sl2_det(m);
    bool inv_ok = false;
    uint64_t det_inv = glean_w3_hensel_inv64(det, &inv_ok);
    if (!inv_ok) return false;
    out_inv->a = m.d * det_inv;
    out_inv->b = (0ULL - m.b) * det_inv;
    out_inv->c = (0ULL - m.c) * det_inv;
    out_inv->d = m.a * det_inv;
    return glean_w3_sl2_is_identity(glean_w3_sl2_mul(m, *out_inv));
}

typedef struct {
    uint64_t curvature_digest;
    uint64_t det_inv;
    uint32_t hall_witt_ok;
    uint32_t non_abelian;
    uint32_t v2_trace_diff;
    uint32_t table_slot_val;
} GleanW3PassCert;

static inline bool glean_w3_pass_certify_triple(GleanW3Hwm1StateTable16K *tbl,
                                                uint32_t pass_slot,
                                                GleanW3Mat2 p, GleanW3Mat2 q, GleanW3Mat2 r,
                                                uint64_t odd_scale,
                                                GleanW3PassCert *out) {
    if (tbl == NULL || out == NULL) return false;
    if (glean_w3_sl2_det(p) != 1ULL || glean_w3_sl2_det(q) != 1ULL || glean_w3_sl2_det(r) != 1ULL) {
        return false;
    }
    bool inv_ok = false;
    uint64_t s_inv = glean_w3_hensel_inv64(odd_scale, &inv_ok);
    if (!inv_ok) return false;

    GleanW3Mat2 comm = glean_w3_sl2_pass_commutator(p, q);
    GleanW3Mat2 hw   = glean_w3_sl2_hall_witt_product(p, q, r);
    bool hw_ok       = glean_w3_sl2_is_identity(hw);
    bool non_ab      = !glean_w3_sl2_is_identity(comm);
    uint32_t v2_tr   = glean_w3_v2_u64(glean_w3_sl2_trace(comm) - 2ULL);

    uint64_t dig = glean_w3_splitmix64(comm.a ^ s_inv);
    dig = glean_w3_splitmix64(dig ^ comm.b ^ comm.c ^ comm.d);

    uint8_t trit = hw_ok ? (non_ab ? 1u : 0u) : 2u;
    uint8_t heat = (uint8_t)((v2_tr > 7u) ? 7u : v2_tr);
    uint8_t flux = (uint8_t)(s_inv & 7u);
    glean_w3_hwm1_table_touch(tbl, pass_slot, trit, heat, flux);

    out->curvature_digest = dig;
    out->det_inv          = s_inv;
    out->hall_witt_ok     = hw_ok ? 1u : 0u;
    out->non_abelian      = non_ab ? 1u : 0u;
    out->v2_trace_diff    = v2_tr;
    out->table_slot_val   = (uint32_t)glean_w3_hwm1_table_read(tbl, pass_slot);
    return hw_ok;
}

#endif /* GLEAN_AO_RWXS_W3_H */
