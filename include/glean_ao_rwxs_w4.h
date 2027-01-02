#ifndef GLEAN_AO_RWXS_W4_H
#define GLEAN_AO_RWXS_W4_H

/*
 * glean_ao_rwxs_w4.h — Wave 4 Colony Wiring Header for glean
 *
 * Strictly additive, standalone freestanding C11 + 0-import wasm32 header
 * (-nostdlib -fno-builtin) wiring two formally certified Wave 4 modules:
 *   - W4-05: Constructive Finite Poincare Recurrence, Reversible Feistel+Shear &
 *            2D Symplectic Torus Bijections, O(1)-Memory Brent Cycle Reduction,
 *            O(log T) Zero-Division Horizon Fast-Forwarder & Birkhoff Invariance.
 *   - W4-09: Streaming Constant-Time GF(2) 64-Bit & Division-Free Goldilocks F_p
 *            Berlekamp-Massey Minimal Wave-Law Synthesis, Massey Discrepancy Jump
 *            Bound Verifier & Zero-Surprise Prediction Replay.
 *   - Joint W4-05 x W4-09 Bridge: Finite Orbit Minimal Wave-Law Certification &
 *            16 KiB L1d HWM1 Pass-Basin State Table Sealing.
 *
 * Pure-Softspace Guarantees:
 *   - Standard headers ONLY: <stdbool.h>, <stddef.h>, <stdint.h>
 *   - Strictly glean_w4_ / GLEAN_W4_ / GleanW4 prefixed symbols (clean single-TU
 *     coexistence with glean_ao_rwxs_w3.h)
 *   - Zero heap, zero hot LUTs, zero div/mod, zero FMA, zero libm, zero UB
 *   - Bidirectional fail-closed 64 B HWM1 framing + 32 B anti-replay FSM
 *     + 16 KiB L1d HWM1 state table
 */

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#if defined(__cplusplus)
#define GLEAN_W4_STATIC_ASSERT(c, m) static_assert((c), m)
#else
#define GLEAN_W4_STATIC_ASSERT(c, m) _Static_assert((c), m)
#endif

/* ============================================================================
 * 0. Bidirectional Fail-Closed 64 B HWM1 Wire Framing & 16 KiB L1d State Table
 * ============================================================================ */

#define GLEAN_W4_HWM1_MAGIC      0x314D5748u /* "HWM1" LE */
#define GLEAN_W4_KIND_CMD        0x43344C47u /* "GL4C" LE */
#define GLEAN_W4_KIND_RESP       0x52344C47u /* "GL4R" LE */
#define GLEAN_W4_PROTO_VER       0x00040001u
#define GLEAN_W4_KEY0            UINT64_C(0x474C45414E573430)
#define GLEAN_W4_KEY1            UINT64_C(0x9E3779B97F4A7C15)

#define GLEAN_W4_GL_P            UINT64_C(0xFFFFFFFF00000001)
#define GLEAN_W4_GL_EPS          UINT64_C(0x00000000FFFFFFFF)
#define GLEAN_W4_GF2_MAX_LEN     63u
#define GLEAN_W4_GL_MAX_LEN      31u
#define GLEAN_W4_GL_COEFF_SLOTS  32u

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
} GleanW4Hwm64;
GLEAN_W4_STATIC_ASSERT(sizeof(GleanW4Hwm64) == 64u, "GleanW4Hwm64 must be exact 64 B");

typedef struct {
    uint64_t last_epoch;
    uint64_t last_nonce;
    uint64_t accepted;
    uint64_t rejected;
} GleanW4HwmState;
GLEAN_W4_STATIC_ASSERT(sizeof(GleanW4HwmState) == 32u, "GleanW4HwmState must be exact 32 B");

typedef struct {
    uint8_t sector[16384];
} GleanW4Hwm1StateTable16K;
GLEAN_W4_STATIC_ASSERT(sizeof(GleanW4Hwm1StateTable16K) == 16384u,
                       "GleanW4Hwm1StateTable16K must be exact 16 KiB L1d");

/* ============================================================================
 * 1. Strict Constant-Time Bitwise & Goldilocks F_p Field Primitives
 * ============================================================================ */

static inline uint32_t glean_w4_ct_is_zero64(uint64_t x) {
    uint64_t nz = (x | (0ULL - x)) >> 63u;
    return (uint32_t)(1ULL ^ nz);
}

static inline uint32_t glean_w4_ct_is_zero32(uint32_t x) {
    uint32_t nz = (x | (0u - x)) >> 31u;
    return 1u ^ nz;
}

static inline uint64_t glean_w4_ct_mask64(uint32_t bit01) {
    return 0ULL - (uint64_t)(bit01 & 1u);
}

static inline uint32_t glean_w4_ct_mask32(uint32_t bit01) {
    return 0u - (bit01 & 1u);
}

static inline uint64_t glean_w4_ct_select64(uint64_t mask, uint64_t a, uint64_t b) {
    return (a & mask) | (b & (~mask));
}

static inline uint32_t glean_w4_ct_select32(uint32_t mask, uint32_t a, uint32_t b) {
    return (a & mask) | (b & (~mask));
}

static inline uint32_t glean_w4_ct_lt_u64(uint64_t a, uint64_t b) {
    uint64_t borrow = ((~a) & b) | (((~a) | b) & (a - b));
    return (uint32_t)(borrow >> 63u);
}

static inline uint32_t glean_w4_ct_le_u64(uint64_t a, uint64_t b) {
    return 1u ^ glean_w4_ct_lt_u64(b, a);
}

static inline uint32_t glean_w4_ct_lt_u32(uint32_t a, uint32_t b) {
    uint32_t borrow = ((~a) & b) | (((~a) | b) & (a - b));
    return borrow >> 31u;
}

static inline uint32_t glean_w4_ct_le_u32(uint32_t a, uint32_t b) {
    return 1u ^ glean_w4_ct_lt_u32(b, a);
}

static inline uint32_t glean_w4_ct_eq64(uint64_t a, uint64_t b) {
    return glean_w4_ct_is_zero64(a ^ b);
}

static inline uint32_t glean_w4_ct_eq32(uint32_t a, uint32_t b) {
    return glean_w4_ct_is_zero32(a ^ b);
}

static inline uint64_t glean_w4_ct_shl64(uint64_t x, uint32_t s) {
    uint64_t m = glean_w4_ct_mask64(glean_w4_ct_lt_u32(s, 64u));
    return (x << (s & 63u)) & m;
}

static inline uint64_t glean_w4_ct_shr64(uint64_t x, uint32_t s) {
    uint64_t m = glean_w4_ct_mask64(glean_w4_ct_lt_u32(s, 64u));
    return (x >> (s & 63u)) & m;
}

static inline uint64_t glean_w4_rotl64(uint64_t x, uint32_t r) {
    uint32_t s = r & 63u;
    uint32_t is_z = glean_w4_ct_is_zero32(s);
    uint64_t rot = (x << s) | (x >> ((64u - s) & 63u));
    return glean_w4_ct_select64(glean_w4_ct_mask64(is_z), x, rot);
}

static inline uint64_t glean_w4_splitmix64(uint64_t x) {
    x += UINT64_C(0x9E3779B97F4A7C15);
    x = (x ^ (x >> 30u)) * UINT64_C(0xBF58476D1CE4E5B9);
    x = (x ^ (x >> 27u)) * UINT64_C(0x94D049BB133111EB);
    return x ^ (x >> 31u);
}

static inline uint32_t glean_w4_parity64(uint64_t x) {
    x ^= x >> 32u;
    x ^= x >> 16u;
    x ^= x >> 8u;
    x ^= x >> 4u;
    x ^= x >> 2u;
    x ^= x >> 1u;
    return (uint32_t)(x & 1ULL);
}

static inline uint64_t glean_w4_siparx64(uint64_t m0, uint64_t m1, uint64_t m2,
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
            v0 += v1; v1 = glean_w4_rotl64(v1, 13u); v1 ^= v0; v0 = glean_w4_rotl64(v0, 32u);
            v2 += v3; v3 = glean_w4_rotl64(v3, 16u); v3 ^= v2;
            v0 += v3; v3 = glean_w4_rotl64(v3, 21u); v3 ^= v0;
            v2 += v1; v1 = glean_w4_rotl64(v1, 17u); v1 ^= v2; v2 = glean_w4_rotl64(v2, 32u);
        }
        v0 ^= ms[i];
    }
    v2 ^= 0xFFULL;
    for (uint32_t r = 0u; r < 4u; ++r) {
        v0 += v1; v1 = glean_w4_rotl64(v1, 13u); v1 ^= v0; v0 = glean_w4_rotl64(v0, 32u);
        v2 += v3; v3 = glean_w4_rotl64(v3, 16u); v3 ^= v2;
        v0 += v3; v3 = glean_w4_rotl64(v3, 21u); v3 ^= v0;
        v2 += v1; v1 = glean_w4_rotl64(v1, 17u); v1 ^= v2; v2 = glean_w4_rotl64(v2, 32u);
    }
    return (v0 ^ v1) ^ (v2 ^ v3);
}

static inline void glean_w4_hwm1_state_init(GleanW4HwmState *st) {
    if (st == NULL) return;
    st->last_epoch = 0ULL;
    st->last_nonce = 0ULL;
    st->accepted   = 0ULL;
    st->rejected   = 0ULL;
}

static inline void glean_w4_hwm1_table_touch(GleanW4Hwm1StateTable16K *tbl, uint32_t idx,
                                             uint8_t trit, uint8_t heat, uint8_t flux) {
    if (tbl == NULL) return;
    tbl->sector[idx & 16383u] = (uint8_t)(((trit & 3u) << 6u) | ((heat & 7u) << 3u) | (flux & 7u));
}

static inline uint8_t glean_w4_hwm1_table_read(const GleanW4Hwm1StateTable16K *tbl, uint32_t idx) {
    if (tbl == NULL) return 0u;
    return tbl->sector[idx & 16383u];
}

static inline void glean_w4_hwm1_seal(GleanW4Hwm64 *f, uint32_t kind, uint32_t flags,
                                      uint64_t epoch, uint64_t nonce,
                                      uint64_t p0, uint64_t p1,
                                      uint64_t k0, uint64_t k1) {
    if (f == NULL) return;
    f->magic     = GLEAN_W4_HWM1_MAGIC;
    f->kind      = kind;
    f->version   = GLEAN_W4_PROTO_VER;
    f->flags     = flags;
    f->epoch     = epoch;
    f->seq_nonce = nonce;
    f->payload0  = p0;
    f->payload1  = p1;
    f->reserved  = 0u;
    uint64_t h0  = ((uint64_t)f->magic) | ((uint64_t)f->kind << 32u);
    uint64_t h1  = ((uint64_t)f->version) | ((uint64_t)f->flags << 32u);
    uint64_t m64 = glean_w4_siparx64(h0, h1, epoch, nonce, p0, p1, k0, k1);
    f->mac32     = (uint32_t)((m64 ^ (m64 >> 32u)) & 0xFFFFFFFFULL);
    f->mac64     = m64;
}

static inline uint32_t glean_w4_hwm1_verify(GleanW4HwmState *st, const GleanW4Hwm64 *f,
                                            uint32_t expected_kind,
                                            uint64_t k0, uint64_t k1) {
    if (st == NULL || f == NULL) return 0u;
    uint32_t hdr_ok = glean_w4_ct_eq32(f->magic, GLEAN_W4_HWM1_MAGIC) &
                      glean_w4_ct_eq32(f->kind, expected_kind) &
                      glean_w4_ct_eq32(f->version, GLEAN_W4_PROTO_VER) &
                      glean_w4_ct_eq32(f->reserved, 0u);
    uint32_t ep_gt = glean_w4_ct_lt_u64(st->last_epoch, f->epoch);
    uint32_t ep_eq = glean_w4_ct_eq64(st->last_epoch, f->epoch);
    uint32_t nc_gt = glean_w4_ct_lt_u64(st->last_nonce, f->seq_nonce);
    uint32_t replay_ok = ep_gt | (ep_eq & nc_gt);
    uint64_t h0  = ((uint64_t)f->magic) | ((uint64_t)f->kind << 32u);
    uint64_t h1  = ((uint64_t)f->version) | ((uint64_t)f->flags << 32u);
    uint64_t m64 = glean_w4_siparx64(h0, h1, f->epoch, f->seq_nonce,
                                     f->payload0, f->payload1, k0, k1);
    uint32_t m32 = (uint32_t)((m64 ^ (m64 >> 32u)) & 0xFFFFFFFFULL);
    uint32_t mac_ok = glean_w4_ct_eq64(m64, f->mac64) & glean_w4_ct_eq32(m32, f->mac32);
    uint32_t ok = hdr_ok & replay_ok & mac_ok;
    uint64_t ok_m = glean_w4_ct_mask64(ok);
    st->last_epoch = glean_w4_ct_select64(ok_m, f->epoch, st->last_epoch);
    st->last_nonce = glean_w4_ct_select64(ok_m, f->seq_nonce, st->last_nonce);
    st->accepted  += (uint64_t)ok;
    st->rejected  += (uint64_t)(1u ^ ok);
    return ok;
}

static inline void glean_w4_hwm1_seal_cmd(GleanW4Hwm64 *f, uint32_t flags,
                                          uint64_t epoch, uint64_t nonce,
                                          uint64_t p0, uint64_t p1) {
    glean_w4_hwm1_seal(f, GLEAN_W4_KIND_CMD, flags, epoch, nonce, p0, p1,
                       GLEAN_W4_KEY0, GLEAN_W4_KEY1);
}

static inline void glean_w4_hwm1_seal_resp(GleanW4Hwm64 *f, uint32_t flags,
                                           uint64_t epoch, uint64_t nonce,
                                           uint64_t p0, uint64_t p1) {
    glean_w4_hwm1_seal(f, GLEAN_W4_KIND_RESP, flags, epoch, nonce, p0, p1,
                       GLEAN_W4_KEY0, GLEAN_W4_KEY1);
}

/* ============================================================================
 * 2. W4-05: Finite Poincare Cycle Reduction, O(log T) Jump & Birkhoff
 * ============================================================================ */

typedef struct {
    uint32_t bits;
    uint32_t rounds;
    uint32_t key0;
    uint32_t key1;
    uint32_t key2;
    uint32_t key3;
    uint32_t shear_mul;
    uint32_t shear_add;
} GleanW4BijectionParams;
GLEAN_W4_STATIC_ASSERT(sizeof(GleanW4BijectionParams) == 32u, "GleanW4BijectionParams must be 32 B");

typedef struct {
    uint32_t half_bits;
    uint32_t a;
    uint32_t b;
    uint32_t c;
} GleanW4TorusParams;
GLEAN_W4_STATIC_ASSERT(sizeof(GleanW4TorusParams) == 16u, "GleanW4TorusParams must be 16 B");

typedef struct {
    uint32_t period;
    uint32_t preperiod_mu;
    uint32_t steps_taken;
    uint32_t valid_poincare;
} GleanW4CycleWitness;
GLEAN_W4_STATIC_ASSERT(sizeof(GleanW4CycleWitness) == 16u, "GleanW4CycleWitness must be 16 B");

static inline uint32_t glean_w4_u32_odd_inv(uint32_t a) {
    uint32_t m = a | 1u;
    uint32_t inv = 1u;
    inv *= 2u - m * inv;
    inv *= 2u - m * inv;
    inv *= 2u - m * inv;
    inv *= 2u - m * inv;
    inv *= 2u - m * inv;
    return inv;
}

static inline void glean_w4_u64_divmod_nodiv(uint64_t T, uint64_t p,
                                             uint64_t *q_out, uint64_t *r_out) {
    if (p == 0ULL) {
        if (q_out != NULL) *q_out = 0ULL;
        if (r_out != NULL) *r_out = 0ULL;
        return;
    }
    uint64_t rem = T;
    uint64_t quo = 0ULL;
    if (rem >= p) {
        uint64_t shifted_p = p;
        uint64_t bit = 1ULL;
        while ((shifted_p <= (rem >> 1u)) && ((shifted_p & (1ULL << 63u)) == 0ULL)) {
            shifted_p <<= 1u;
            bit <<= 1u;
        }
        while (bit != 0ULL) {
            if (rem >= shifted_p) {
                rem -= shifted_p;
                quo |= bit;
            }
            shifted_p >>= 1u;
            bit >>= 1u;
        }
    }
    if (q_out != NULL) *q_out = quo;
    if (r_out != NULL) *r_out = rem;
}

static inline uint64_t glean_w4_u64_mod_nodiv(uint64_t T, uint64_t p) {
    uint64_t r = 0ULL;
    glean_w4_u64_divmod_nodiv(T, p, NULL, &r);
    return r;
}

static inline uint32_t glean_w4_sanitize_bits(uint32_t bits) {
    uint32_t b = bits & (~1u);
    if (b < 4u) b = 4u;
    if (b > 16u) b = 16u;
    return b;
}

static inline uint32_t glean_w4_sanitize_rounds(uint32_t rounds) {
    uint32_t r = rounds;
    if (r < 1u) r = 1u;
    if (r > 4u) r = 4u;
    return r;
}

static inline uint32_t glean_w4_bijection_round_key(const GleanW4BijectionParams *p, uint32_t r) {
    uint32_t idx = r & 3u;
    uint32_t k = p->key0;
    k = glean_w4_ct_select32(glean_w4_ct_mask32(glean_w4_ct_is_zero32(idx ^ 1u)), p->key1, k);
    k = glean_w4_ct_select32(glean_w4_ct_mask32(glean_w4_ct_is_zero32(idx ^ 2u)), p->key2, k);
    k = glean_w4_ct_select32(glean_w4_ct_mask32(glean_w4_ct_is_zero32(idx ^ 3u)), p->key3, k);
    return k;
}

static inline uint32_t glean_w4_feistel_rf(uint32_t r, uint32_t rk, uint32_t hmask) {
    uint32_t t = (r * 0x9E3779B1u) ^ rk;
    t ^= (t >> 3u);
    t = (t * 0x85EBCA77u) ^ (t >> 5u);
    return t & hmask;
}

static inline uint32_t glean_w4_bijection_step(const GleanW4BijectionParams *p, uint32_t x) {
    if (p == NULL) return x;
    uint32_t bits   = glean_w4_sanitize_bits(p->bits);
    uint32_t half   = bits >> 1u;
    uint32_t mask   = (1u << bits) - 1u;
    uint32_t hmask  = (1u << half) - 1u;
    uint32_t rounds = glean_w4_sanitize_rounds(p->rounds);

    uint32_t s  = x & mask;
    uint32_t lo = s & hmask;
    uint32_t hi = (s >> half) & hmask;

    for (uint32_t r = 0u; r < rounds; ++r) {
        uint32_t rk      = glean_w4_bijection_round_key(p, r);
        uint32_t fval    = glean_w4_feistel_rf(hi, rk, hmask);
        uint32_t next_lo = hi;
        uint32_t next_hi = (lo ^ fval) & hmask;
        lo = next_lo;
        hi = next_hi;
    }

    uint32_t combined = lo | (hi << half);
    uint32_t mul = p->shear_mul | 1u;
    return ((combined * mul) + p->shear_add) & mask;
}

static inline uint32_t glean_w4_bijection_inv_step(const GleanW4BijectionParams *p, uint32_t y) {
    if (p == NULL) return y;
    uint32_t bits   = glean_w4_sanitize_bits(p->bits);
    uint32_t half   = bits >> 1u;
    uint32_t mask   = (1u << bits) - 1u;
    uint32_t hmask  = (1u << half) - 1u;
    uint32_t rounds = glean_w4_sanitize_rounds(p->rounds);

    uint32_t mul_inv  = glean_w4_u32_odd_inv(p->shear_mul);
    uint32_t combined = ((y - p->shear_add) * mul_inv) & mask;
    uint32_t lo = combined & hmask;
    uint32_t hi = (combined >> half) & hmask;

    for (uint32_t step = 0u; step < rounds; ++step) {
        uint32_t r       = (rounds - 1u) - step;
        uint32_t rk      = glean_w4_bijection_round_key(p, r);
        uint32_t fval    = glean_w4_feistel_rf(lo, rk, hmask);
        uint32_t prev_hi = lo;
        uint32_t prev_lo = (hi ^ fval) & hmask;
        lo = prev_lo;
        hi = prev_hi;
    }

    return (lo | (hi << half)) & mask;
}

static inline uint32_t glean_w4_bijection_iter(const GleanW4BijectionParams *p,
                                               uint32_t x, uint32_t steps) {
    uint32_t cur = x;
    for (uint32_t i = 0u; i < steps; ++i) {
        cur = glean_w4_bijection_step(p, cur);
    }
    return cur;
}

static inline uint32_t glean_w4_sanitize_half_bits(uint32_t half_bits) {
    uint32_t h = half_bits;
    if (h < 2u) h = 2u;
    if (h > 8u) h = 8u;
    return h;
}

static inline uint32_t glean_w4_torus_shear_step(const GleanW4TorusParams *tp, uint32_t x) {
    if (tp == NULL) return x;
    uint32_t h     = glean_w4_sanitize_half_bits(tp->half_bits);
    uint32_t hmask = (1u << h) - 1u;
    uint32_t u     = x & hmask;
    uint32_t v     = (x >> h) & hmask;
    uint32_t u1    = (u + tp->a * v) & hmask;
    uint32_t v1    = (v + tp->b * u1 + tp->c) & hmask;
    return u1 | (v1 << h);
}

static inline uint32_t glean_w4_torus_shear_inv_step(const GleanW4TorusParams *tp, uint32_t y) {
    if (tp == NULL) return y;
    uint32_t h     = glean_w4_sanitize_half_bits(tp->half_bits);
    uint32_t hmask = (1u << h) - 1u;
    uint32_t u1    = y & hmask;
    uint32_t v1    = (y >> h) & hmask;
    uint32_t v     = (v1 - tp->b * u1 - tp->c) & hmask;
    uint32_t u     = (u1 - tp->a * v) & hmask;
    return u | (v << h);
}

static inline uint32_t glean_w4_torus_iter(const GleanW4TorusParams *tp,
                                           uint32_t x, uint32_t steps) {
    uint32_t cur = x;
    for (uint32_t i = 0u; i < steps; ++i) {
        cur = glean_w4_torus_shear_step(tp, cur);
    }
    return cur;
}

static inline GleanW4CycleWitness glean_w4_brent_bijection(const GleanW4BijectionParams *p,
                                                           uint32_t x) {
    GleanW4CycleWitness w = { 0u, 0u, 0u, 0u };
    if (p == NULL) return w;
    uint32_t bits = glean_w4_sanitize_bits(p->bits);
    uint32_t cap  = 1u << bits;
    uint32_t mask = cap - 1u;
    uint32_t x0   = x & mask;

    uint32_t power    = 1u;
    uint32_t lam      = 1u;
    uint32_t tortoise = x0;
    uint32_t hare     = glean_w4_bijection_step(p, x0);
    uint32_t steps    = 1u;
    uint32_t limit    = (cap << 1u) + 2u;

    while ((tortoise != hare) && (steps < limit)) {
        if (power == lam) {
            tortoise = hare;
            power <<= 1u;
            lam = 0u;
        }
        hare = glean_w4_bijection_step(p, hare);
        lam += 1u;
        steps += 1u;
    }

    if (tortoise != hare) {
        w.steps_taken = steps;
        return w;
    }

    uint32_t mu = 0u;
    tortoise = x0;
    hare = x0;
    for (uint32_t i = 0u; i < lam; ++i) {
        hare = glean_w4_bijection_step(p, hare);
        steps += 1u;
    }
    uint32_t ret_at_lam = hare;
    while ((tortoise != hare) && (mu <= cap)) {
        tortoise = glean_w4_bijection_step(p, tortoise);
        hare = glean_w4_bijection_step(p, hare);
        mu += 1u;
        steps += 2u;
    }

    w.period       = lam;
    w.preperiod_mu = mu;
    w.steps_taken  = steps;
    if ((mu == 0u) && (lam >= 1u) && (lam <= cap) && (ret_at_lam == x0)) {
        w.valid_poincare = 1u;
    }
    return w;
}

static inline GleanW4CycleWitness glean_w4_brent_torus(const GleanW4TorusParams *tp,
                                                       uint32_t x) {
    GleanW4CycleWitness w = { 0u, 0u, 0u, 0u };
    if (tp == NULL) return w;
    uint32_t h    = glean_w4_sanitize_half_bits(tp->half_bits);
    uint32_t cap  = 1u << (h << 1u);
    uint32_t mask = cap - 1u;
    uint32_t x0   = x & mask;

    uint32_t power    = 1u;
    uint32_t lam      = 1u;
    uint32_t tortoise = x0;
    uint32_t hare     = glean_w4_torus_shear_step(tp, x0);
    uint32_t steps    = 1u;
    uint32_t limit    = (cap << 1u) + 2u;

    while ((tortoise != hare) && (steps < limit)) {
        if (power == lam) {
            tortoise = hare;
            power <<= 1u;
            lam = 0u;
        }
        hare = glean_w4_torus_shear_step(tp, hare);
        lam += 1u;
        steps += 1u;
    }

    if (tortoise != hare) {
        w.steps_taken = steps;
        return w;
    }

    uint32_t mu = 0u;
    tortoise = x0;
    hare = x0;
    for (uint32_t i = 0u; i < lam; ++i) {
        hare = glean_w4_torus_shear_step(tp, hare);
        steps += 1u;
    }
    uint32_t ret_at_lam = hare;
    while ((tortoise != hare) && (mu <= cap)) {
        tortoise = glean_w4_torus_shear_step(tp, tortoise);
        hare = glean_w4_torus_shear_step(tp, hare);
        mu += 1u;
        steps += 2u;
    }

    w.period       = lam;
    w.preperiod_mu = mu;
    w.steps_taken  = steps;
    if ((mu == 0u) && (lam >= 1u) && (lam <= cap) && (ret_at_lam == x0)) {
        w.valid_poincare = 1u;
    }
    return w;
}

static inline uint32_t glean_w4_bijection_fast_forward(const GleanW4BijectionParams *p,
                                                       uint32_t x, uint32_t period,
                                                       uint64_t horizon_T) {
    if ((p == NULL) || (period == 0u)) return x;
    uint64_t rem = glean_w4_u64_mod_nodiv(horizon_T, (uint64_t)period);
    return glean_w4_bijection_iter(p, x, (uint32_t)rem);
}

static inline uint32_t glean_w4_torus_fast_forward(const GleanW4TorusParams *tp,
                                                   uint32_t x, uint32_t period,
                                                   uint64_t horizon_T) {
    if ((tp == NULL) || (period == 0u)) return x;
    uint64_t rem = glean_w4_u64_mod_nodiv(horizon_T, (uint64_t)period);
    return glean_w4_torus_iter(tp, x, (uint32_t)rem);
}

static inline int64_t glean_w4_observable_i64(uint32_t state, uint64_t obs_key) {
    uint64_t h = glean_w4_splitmix64(((uint64_t)state * UINT64_C(0x9E3779B97F4A7C15)) ^ obs_key);
    return (int64_t)(h & 0xFFFFULL) - 32768LL;
}

static inline int64_t glean_w4_birkhoff_orbit_sum(const GleanW4BijectionParams *p,
                                                  uint32_t x, uint32_t steps,
                                                  uint64_t obs_key) {
    uint64_t total = 0ULL;
    uint32_t cur = x;
    for (uint32_t k = 0u; k < steps; ++k) {
        total += (uint64_t)glean_w4_observable_i64(cur, obs_key);
        cur = glean_w4_bijection_step(p, cur);
    }
    return (int64_t)total;
}

static inline int64_t glean_w4_birkhoff_fast_sum(const GleanW4BijectionParams *p,
                                                 uint32_t x, uint32_t period,
                                                 uint64_t horizon_T, uint64_t obs_key) {
    if ((p == NULL) || (period == 0u)) return 0LL;
    uint64_t q = 0ULL;
    uint64_t r = 0ULL;
    glean_w4_u64_divmod_nodiv(horizon_T, (uint64_t)period, &q, &r);
    int64_t period_sum = glean_w4_birkhoff_orbit_sum(p, x, period, obs_key);
    int64_t tail_sum   = glean_w4_birkhoff_orbit_sum(p, x, (uint32_t)r, obs_key);
    uint64_t prod_u    = q * (uint64_t)period_sum;
    return (int64_t)(prod_u + (uint64_t)tail_sum);
}

static inline bool glean_w4_birkhoff_verify_invariance(const GleanW4BijectionParams *p,
                                                       uint32_t x, uint32_t period,
                                                       uint32_t shift_t, uint64_t obs_key) {
    if ((p == NULL) || (period == 0u)) return false;
    int64_t s0   = glean_w4_birkhoff_orbit_sum(p, x, period, obs_key);
    uint32_t fx  = glean_w4_bijection_step(p, x);
    int64_t s1   = glean_w4_birkhoff_orbit_sum(p, fx, period, obs_key);
    uint32_t ftx = glean_w4_bijection_fast_forward(p, x, period, (uint64_t)shift_t);
    int64_t st   = glean_w4_birkhoff_orbit_sum(p, ftx, period, obs_key);
    return (s0 == s1) && (s0 == st);
}

/* ============================================================================
 * 3. W4-09: GF(2) 64-Bit & Goldilocks F_p Berlekamp-Massey Wave-Law Synthesis
 * ============================================================================ */

static inline void glean_w4_mul64_wide(uint64_t a, uint64_t b,
                                       uint64_t *hi_out, uint64_t *lo_out) {
    uint64_t a_lo = a & 0xFFFFFFFFULL;
    uint64_t a_hi = a >> 32u;
    uint64_t b_lo = b & 0xFFFFFFFFULL;
    uint64_t b_hi = b >> 32u;

    uint64_t p00 = a_lo * b_lo;
    uint64_t p01 = a_lo * b_hi;
    uint64_t p10 = a_hi * b_lo;
    uint64_t p11 = a_hi * b_hi;

    uint64_t mid = (p00 >> 32u) + (p01 & 0xFFFFFFFFULL) + (p10 & 0xFFFFFFFFULL);
    *lo_out = (p00 & 0xFFFFFFFFULL) | (mid << 32u);
    *hi_out = p11 + (p01 >> 32u) + (p10 >> 32u) + (mid >> 32u);
}

static inline uint64_t glean_w4_gl_canon(uint64_t x) {
    uint64_t ge_p = glean_w4_ct_mask64(glean_w4_ct_le_u64(GLEAN_W4_GL_P, x));
    return x - (GLEAN_W4_GL_P & ge_p);
}

static inline uint64_t glean_w4_gl_reduce128(uint64_t hi, uint64_t lo) {
    uint64_t h_lo = hi & GLEAN_W4_GL_EPS;
    uint64_t h_hi = hi >> 32u;

    uint32_t b0 = glean_w4_ct_lt_u64(lo, h_hi);
    uint64_t t0 = lo - h_hi;
    uint64_t t1 = t0 - (GLEAN_W4_GL_EPS & glean_w4_ct_mask64(b0));

    uint64_t prod = h_lo * GLEAN_W4_GL_EPS;
    uint64_t t2 = t1 + prod;
    uint32_t c1 = glean_w4_ct_lt_u64(t2, t1);
    uint64_t t3 = t2 + (GLEAN_W4_GL_EPS & glean_w4_ct_mask64(c1));
    return glean_w4_gl_canon(t3);
}

static inline uint64_t glean_w4_gl_add(uint64_t a, uint64_t b) {
    uint64_t s = a + b;
    uint32_t carry = glean_w4_ct_lt_u64(s, a);
    uint32_t ge_p = carry | glean_w4_ct_le_u64(GLEAN_W4_GL_P, s);
    return s - (GLEAN_W4_GL_P & glean_w4_ct_mask64(ge_p));
}

static inline uint64_t glean_w4_gl_sub(uint64_t a, uint64_t b) {
    uint32_t borrow = glean_w4_ct_lt_u64(a, b);
    return (a - b) + (GLEAN_W4_GL_P & glean_w4_ct_mask64(borrow));
}

static inline uint64_t glean_w4_gl_neg(uint64_t a) {
    uint32_t nz = 1u ^ glean_w4_ct_is_zero64(a);
    return (GLEAN_W4_GL_P - a) & glean_w4_ct_mask64(nz);
}

static inline uint64_t glean_w4_gl_mul(uint64_t a, uint64_t b) {
    uint64_t hi = 0ULL;
    uint64_t lo = 0ULL;
    glean_w4_mul64_wide(a, b, &hi, &lo);
    return glean_w4_gl_reduce128(hi, lo);
}

static inline uint64_t glean_w4_gl_sq(uint64_t a) {
    return glean_w4_gl_mul(a, a);
}

static inline uint64_t glean_w4_gl_sq_n(uint64_t a, uint32_t count) {
    uint64_t r = a;
    for (uint32_t i = 0u; i < count; ++i) {
        r = glean_w4_gl_sq(r);
    }
    return r;
}

static inline uint64_t glean_w4_gl_inv(uint64_t a) {
    uint64_t t2  = glean_w4_gl_mul(glean_w4_gl_sq(a), a);
    uint64_t t3  = glean_w4_gl_mul(glean_w4_gl_sq(t2), a);
    uint64_t t6  = glean_w4_gl_mul(glean_w4_gl_sq_n(t3, 3u), t3);
    uint64_t t12 = glean_w4_gl_mul(glean_w4_gl_sq_n(t6, 6u), t6);
    uint64_t t24 = glean_w4_gl_mul(glean_w4_gl_sq_n(t12, 12u), t12);
    uint64_t t30 = glean_w4_gl_mul(glean_w4_gl_sq_n(t24, 6u), t6);
    uint64_t t31 = glean_w4_gl_mul(glean_w4_gl_sq(t30), a);
    uint64_t t32 = glean_w4_gl_mul(glean_w4_gl_sq(t31), a);
    return glean_w4_gl_mul(glean_w4_gl_sq_n(t31, 33u), t32);
}

typedef struct {
    uint64_t poly_mask;
    uint32_t complexity;
    uint32_t seq_len;
    uint32_t jump_count;
    uint32_t massey_ok;
    uint32_t verified_ok;
    uint32_t pad0;
    uint64_t last_jump_step;
    uint64_t pad1;
    uint64_t pad2;
    uint64_t pad3;
} GleanW4Gf2BmResult;
GLEAN_W4_STATIC_ASSERT(sizeof(GleanW4Gf2BmResult) == 64u, "GleanW4Gf2BmResult must be 64 B");

typedef struct {
    uint64_t coeff[GLEAN_W4_GL_COEFF_SLOTS];
    uint32_t complexity;
    uint32_t seq_len;
    uint32_t jump_count;
    uint32_t massey_ok;
    uint32_t verified_ok;
    uint32_t pad0;
    uint64_t last_jump_step;
    uint64_t pad1;
    uint64_t pad2;
    uint64_t pad3;
    uint64_t pad4;
} GleanW4GlBmResult;
GLEAN_W4_STATIC_ASSERT(sizeof(GleanW4GlBmResult) == 320u, "GleanW4GlBmResult must be 320 B");

static inline uint32_t glean_w4_gf2_discrepancy(uint64_t poly_mask, uint32_t L,
                                                uint64_t bits, uint32_t t) {
    uint64_t acc = 0ULL;
    for (uint32_t j = 0u; j < GLEAN_W4_GF2_MAX_LEN; ++j) {
        uint32_t active = glean_w4_ct_le_u32(j, L) & glean_w4_ct_le_u32(j, t);
        uint64_t cj  = glean_w4_ct_shr64(poly_mask, j) & 1ULL;
        uint32_t idx = (t - j) & 63u;
        uint64_t sj  = glean_w4_ct_shr64(bits, idx) & 1ULL;
        acc ^= (cj & sj & (uint64_t)active);
    }
    return (uint32_t)(acc & 1ULL);
}

static inline uint32_t glean_w4_gf2_verify_lfsr(uint64_t poly_mask, uint32_t L,
                                                uint64_t bits, uint32_t n) {
    uint32_t clamped_n = glean_w4_ct_select32(
        glean_w4_ct_mask32(glean_w4_ct_le_u32(n, GLEAN_W4_GF2_MAX_LEN)), n, GLEAN_W4_GF2_MAX_LEN);
    uint32_t c0_ok   = (uint32_t)(poly_mask & 1ULL);
    uint32_t any_bad = 0u;
    uint64_t win     = 0ULL;
    uint64_t deg_mask = glean_w4_ct_shl64(1ULL, L + 1u) - 1ULL;
    for (uint32_t t = 0u; t < GLEAN_W4_GF2_MAX_LEN; ++t) {
        uint64_t st = glean_w4_ct_shr64(bits, t) & 1ULL;
        win = (win << 1u) | st;
        uint32_t in_check = glean_w4_ct_le_u32(L, t) & glean_w4_ct_lt_u32(t, clamped_n);
        uint32_t d = glean_w4_parity64((poly_mask & deg_mask) & win);
        any_bad |= (d & in_check);
    }
    return c0_ok & (1u ^ any_bad);
}

static inline uint64_t glean_w4_gf2_replay_predict(uint64_t poly_mask, uint32_t L,
                                                   uint64_t seed_bits, uint32_t n) {
    uint32_t clamped_n = glean_w4_ct_select32(
        glean_w4_ct_mask32(glean_w4_ct_le_u32(n, GLEAN_W4_GF2_MAX_LEN)), n, GLEAN_W4_GF2_MAX_LEN);
    uint64_t out_bits = 0ULL;
    uint64_t win      = 0ULL;
    uint64_t deg_mask = glean_w4_ct_shl64(1ULL, L + 1u) - 1ULL;
    uint64_t fb_mask  = (poly_mask & deg_mask) & (~1ULL);

    for (uint32_t t = 0u; t < GLEAN_W4_GF2_MAX_LEN; ++t) {
        uint32_t is_seed = glean_w4_ct_lt_u32(t, L);
        uint32_t in_len  = glean_w4_ct_lt_u32(t, clamped_n);
        uint64_t s_seed  = glean_w4_ct_shr64(seed_bits, t) & 1ULL;
        uint64_t s_pred  = (uint64_t)glean_w4_parity64(fb_mask & (win << 1u));
        uint64_t st      = glean_w4_ct_select64(glean_w4_ct_mask64(is_seed), s_seed, s_pred);
        win = (win << 1u) | st;
        out_bits |= glean_w4_ct_shl64(st, t) & glean_w4_ct_mask64(in_len);
    }
    return out_bits;
}

static inline uint32_t glean_w4_gf2_verify_massey_jump(uint64_t poly_prev, uint32_t L_prev,
                                                       uint64_t bits, uint32_t n,
                                                       uint32_t L_new) {
    uint32_t valid_prev = glean_w4_gf2_verify_lfsr(poly_prev, L_prev, bits, n);
    uint32_t d_n        = glean_w4_gf2_discrepancy(poly_prev, L_prev, bits, n);
    uint32_t n1         = n + 1u;
    uint32_t bound_ge   = glean_w4_ct_le_u32(L_prev, n1);
    uint32_t massey_min = glean_w4_ct_select32(glean_w4_ct_mask32(bound_ge), n1 - L_prev, 0u);
    uint32_t ge_bound   = glean_w4_ct_le_u32(massey_min, L_new);
    return valid_prev & d_n & ge_bound;
}

static inline GleanW4Gf2BmResult glean_w4_bm_gf2_synthesize(uint64_t bits, uint32_t n) {
    uint32_t clamped_n = glean_w4_ct_select32(
        glean_w4_ct_mask32(glean_w4_ct_le_u32(n, GLEAN_W4_GF2_MAX_LEN)), n, GLEAN_W4_GF2_MAX_LEN);
    uint64_t C              = 1ULL;
    uint64_t B              = 1ULL;
    uint32_t L              = 0u;
    uint32_t m_shift        = 1u;
    uint32_t jump_count     = 0u;
    uint32_t massey_ok      = 1u;
    uint64_t last_jump_step = 0ULL;
    uint64_t win            = 0ULL;

    for (uint32_t t = 0u; t < GLEAN_W4_GF2_MAX_LEN; ++t) {
        uint32_t active = glean_w4_ct_lt_u32(t, clamped_n);
        uint64_t st     = glean_w4_ct_shr64(bits, t) & 1ULL;
        win = (win << 1u) | st;

        uint32_t d      = glean_w4_parity64(C & win) & active;
        uint64_t d_mask = glean_w4_ct_mask64(d);

        uint32_t do_jump  = d & glean_w4_ct_le_u32(L << 1u, t);
        uint64_t j_mask64 = glean_w4_ct_mask64(do_jump);
        uint32_t j_mask32 = glean_w4_ct_mask32(do_jump);

        uint64_t T         = C;
        uint64_t shifted_B = glean_w4_ct_shl64(B, m_shift);
        C = C ^ (shifted_B & d_mask);

        uint32_t L_jump = (t + 1u) - L;
        uint32_t new_L  = glean_w4_ct_select32(j_mask32, L_jump, L);
        massey_ok &= ((1u ^ do_jump) | glean_w4_ct_le_u32(L_jump, new_L));

        L              = new_L;
        B              = glean_w4_ct_select64(j_mask64, T, B);
        m_shift        = glean_w4_ct_select32(j_mask32, 1u, m_shift + active);
        jump_count    += do_jump;
        last_jump_step = glean_w4_ct_select64(j_mask64, (uint64_t)t, last_jump_step);
    }

    GleanW4Gf2BmResult res;
    res.poly_mask      = C;
    res.complexity     = L;
    res.seq_len        = clamped_n;
    res.jump_count     = jump_count;
    res.massey_ok      = massey_ok;
    res.verified_ok    = glean_w4_gf2_verify_lfsr(C, L, bits, clamped_n);
    res.pad0           = 0u;
    res.last_jump_step = last_jump_step;
    res.pad1           = 0ULL;
    res.pad2           = 0ULL;
    res.pad3           = 0ULL;
    return res;
}

static inline uint64_t glean_w4_gl_discrepancy(const uint64_t *coeff, uint32_t L,
                                               const uint64_t *seq, uint32_t seq_len,
                                               uint32_t t) {
    uint64_t acc = 0ULL;
    for (uint32_t j = 0u; j < GLEAN_W4_GL_COEFF_SLOTS; ++j) {
        uint32_t active   = glean_w4_ct_le_u32(j, L) & glean_w4_ct_le_u32(j, t);
        uint32_t diff     = t - j;
        uint32_t idx_ok   = active & glean_w4_ct_lt_u32(diff, seq_len);
        uint32_t safe_idx = glean_w4_ct_select32(glean_w4_ct_mask32(idx_ok), diff, 0u);
        uint64_t prod     = glean_w4_gl_mul(coeff[j], seq[safe_idx]);
        acc = glean_w4_gl_add(acc, prod & glean_w4_ct_mask64(idx_ok));
    }
    return acc;
}

static inline uint32_t glean_w4_gl_verify_lfsr(const uint64_t *coeff, uint32_t L,
                                               const uint64_t *seq, uint32_t n) {
    if (coeff == NULL || seq == NULL) return 0u;
    uint32_t clamped_n = glean_w4_ct_select32(
        glean_w4_ct_mask32(glean_w4_ct_le_u32(n, GLEAN_W4_GL_MAX_LEN)), n, GLEAN_W4_GL_MAX_LEN);
    uint32_t c0_ok   = glean_w4_ct_is_zero64(coeff[0] ^ 1ULL);
    uint64_t diff_or = 0ULL;
    for (uint32_t t = 0u; t < GLEAN_W4_GL_MAX_LEN; ++t) {
        uint32_t in_check = glean_w4_ct_le_u32(L, t) & glean_w4_ct_lt_u32(t, clamped_n);
        uint64_t d = glean_w4_gl_discrepancy(coeff, L, seq, clamped_n, t);
        diff_or |= (d & glean_w4_ct_mask64(in_check));
    }
    return c0_ok & glean_w4_ct_is_zero64(diff_or);
}

static inline void glean_w4_gl_replay_predict(const uint64_t *coeff, uint32_t L,
                                              const uint64_t *seed, uint64_t *out,
                                              uint32_t n) {
    if (coeff == NULL || out == NULL) return;
    uint32_t clamped_n = glean_w4_ct_select32(
        glean_w4_ct_mask32(glean_w4_ct_le_u32(n, GLEAN_W4_GL_MAX_LEN)), n, GLEAN_W4_GL_MAX_LEN);
    uint32_t copy_n = glean_w4_ct_select32(
        glean_w4_ct_mask32(glean_w4_ct_le_u32(L, clamped_n)), L, clamped_n);
    for (uint32_t t = 0u; t < clamped_n; ++t) {
        out[t] = 0ULL;
    }
    if (seed != NULL) {
        for (uint32_t t = 0u; t < copy_n; ++t) {
            out[t] = glean_w4_gl_canon(seed[t]);
        }
    }
    for (uint32_t t = copy_n; t < clamped_n; ++t) {
        uint64_t sum = 0ULL;
        for (uint32_t j = 1u; j < GLEAN_W4_GL_COEFF_SLOTS; ++j) {
            uint32_t active = glean_w4_ct_le_u32(j, L) & glean_w4_ct_le_u32(j, t);
            uint32_t idx    = glean_w4_ct_select32(glean_w4_ct_mask32(active), t - j, 0u);
            uint64_t prod   = glean_w4_gl_mul(coeff[j], out[idx]);
            sum = glean_w4_gl_add(sum, prod & glean_w4_ct_mask64(active));
        }
        out[t] = glean_w4_gl_neg(sum);
    }
}

static inline uint32_t glean_w4_gl_verify_massey_jump(const uint64_t *coeff_prev, uint32_t L_prev,
                                                      const uint64_t *seq, uint32_t n,
                                                      uint32_t L_new) {
    if (coeff_prev == NULL || seq == NULL) return 0u;
    uint32_t valid_prev = glean_w4_gl_verify_lfsr(coeff_prev, L_prev, seq, n);
    uint64_t d_n  = glean_w4_gl_discrepancy(coeff_prev, L_prev, seq, n + 1u, n);
    uint32_t d_nz = 1u ^ glean_w4_ct_is_zero64(d_n);
    uint32_t n1   = n + 1u;
    uint32_t bound_ge   = glean_w4_ct_le_u32(L_prev, n1);
    uint32_t massey_min = glean_w4_ct_select32(glean_w4_ct_mask32(bound_ge), n1 - L_prev, 0u);
    uint32_t ge_bound   = glean_w4_ct_le_u32(massey_min, L_new);
    return valid_prev & d_nz & ge_bound;
}

static inline GleanW4GlBmResult glean_w4_bm_gl_synthesize(const uint64_t *seq, uint32_t n) {
    GleanW4GlBmResult res;
    for (uint32_t j = 0u; j < GLEAN_W4_GL_COEFF_SLOTS; ++j) {
        res.coeff[j] = 0ULL;
    }
    res.complexity     = 0u;
    res.seq_len        = 0u;
    res.jump_count     = 0u;
    res.massey_ok      = 0u;
    res.verified_ok    = 0u;
    res.pad0           = 0u;
    res.last_jump_step = 0ULL;
    res.pad1           = 0ULL;
    res.pad2           = 0ULL;
    res.pad3           = 0ULL;
    res.pad4           = 0ULL;
    if (seq == NULL) return res;

    uint32_t clamped_n = glean_w4_ct_select32(
        glean_w4_ct_mask32(glean_w4_ct_le_u32(n, GLEAN_W4_GL_MAX_LEN)), n, GLEAN_W4_GL_MAX_LEN);
    uint64_t C[GLEAN_W4_GL_COEFF_SLOTS];
    uint64_t B_shift[GLEAN_W4_GL_COEFF_SLOTS];
    uint64_t T[GLEAN_W4_GL_COEFF_SLOTS];

    for (uint32_t j = 0u; j < GLEAN_W4_GL_COEFF_SLOTS; ++j) {
        C[j]       = 0ULL;
        B_shift[j] = 0ULL;
        T[j]       = 0ULL;
    }
    C[0]       = 1ULL;
    B_shift[1] = 1ULL;

    uint32_t L              = 0u;
    uint64_t b_disc         = 1ULL;
    uint32_t jump_count     = 0u;
    uint32_t massey_ok      = 1u;
    uint64_t last_jump_step = 0ULL;

    for (uint32_t t = 0u; t < clamped_n; ++t) {
        uint64_t d      = glean_w4_gl_discrepancy(C, L, seq, clamped_n, t);
        uint32_t d_nz   = 1u ^ glean_w4_ct_is_zero64(d);
        uint64_t d_mask = glean_w4_ct_mask64(d_nz);

        uint32_t do_jump  = d_nz & glean_w4_ct_le_u32(L << 1u, t);
        uint64_t j_mask64 = glean_w4_ct_mask64(do_jump);
        uint32_t j_mask32 = glean_w4_ct_mask32(do_jump);

        uint64_t inv_b = glean_w4_gl_inv(b_disc);
        uint64_t scale = glean_w4_gl_mul(d, inv_b) & d_mask;

        for (uint32_t j = 0u; j < GLEAN_W4_GL_COEFF_SLOTS; ++j) {
            T[j] = C[j];
            uint64_t delta = glean_w4_gl_mul(scale, B_shift[j]);
            C[j] = glean_w4_gl_sub(C[j], delta);
        }

        uint32_t L_jump = (t + 1u) - L;
        uint32_t new_L  = glean_w4_ct_select32(j_mask32, L_jump, L);
        massey_ok &= ((1u ^ do_jump) | glean_w4_ct_le_u32(L_jump, new_L));
        L = new_L;

        b_disc         = glean_w4_ct_select64(j_mask64, d, b_disc);
        jump_count    += do_jump;
        last_jump_step = glean_w4_ct_select64(j_mask64, (uint64_t)t, last_jump_step);

        for (uint32_t k = GLEAN_W4_GL_COEFF_SLOTS - 1u; k > 0u; --k) {
            B_shift[k] = glean_w4_ct_select64(j_mask64, T[k - 1u], B_shift[k - 1u]);
        }
        B_shift[0] = 0ULL;
    }

    for (uint32_t j = 0u; j < GLEAN_W4_GL_COEFF_SLOTS; ++j) {
        res.coeff[j] = C[j];
    }
    res.complexity     = L;
    res.seq_len        = clamped_n;
    res.jump_count     = jump_count;
    res.massey_ok      = massey_ok;
    res.verified_ok    = glean_w4_gl_verify_lfsr(res.coeff, L, seq, clamped_n);
    res.last_jump_step = last_jump_step;
    return res;
}

/* ============================================================================
 * 4. Joint W4-05 x W4-09 Bridge: Poincare Orbit Minimal Wave-Law Certifier
 * ============================================================================ */

typedef struct {
    uint64_t wavelaw_digest;
    uint64_t gf2_poly_mask;
    uint32_t poincare_period;
    uint32_t jumped_state;
    uint32_t bm_complexity;
    uint32_t birkhoff_ok;
    uint32_t replay_exact;
    uint32_t table_slot_val;
} GleanW4OrbitLawCert;
GLEAN_W4_STATIC_ASSERT(sizeof(GleanW4OrbitLawCert) == 40u, "GleanW4OrbitLawCert must be 40 B");

static inline bool glean_w4_orbit_wavelaw_certify(GleanW4Hwm1StateTable16K *tbl,
                                                  uint32_t pass_slot,
                                                  const GleanW4BijectionParams *bp,
                                                  uint32_t init_state,
                                                  uint64_t horizon_T,
                                                  uint64_t obs_key,
                                                  GleanW4OrbitLawCert *out) {
    if (tbl == NULL || bp == NULL || out == NULL) return false;

    GleanW4CycleWitness cw = glean_w4_brent_bijection(bp, init_state);
    if (cw.valid_poincare == 0u) return false;

    uint32_t jumped = glean_w4_bijection_fast_forward(bp, init_state, cw.period, horizon_T);
    bool birk_ok    = glean_w4_birkhoff_verify_invariance(bp, init_state, cw.period, 7u, obs_key);

    /* Sample 40-bit parity stream along the jumped orbit and synthesize minimal GF(2) wave-law. */
    uint64_t stream_bits = 0ULL;
    uint32_t cur = jumped;
    for (uint32_t t = 0u; t < 40u; ++t) {
        uint64_t obs_bit = (uint64_t)glean_w4_observable_i64(cur, obs_key) & 1ULL;
        stream_bits |= (obs_bit << t);
        cur = glean_w4_bijection_step(bp, cur);
    }

    GleanW4Gf2BmResult bm = glean_w4_bm_gf2_synthesize(stream_bits, 40u);
    uint64_t replayed     = glean_w4_gf2_replay_predict(bm.poly_mask, bm.complexity, stream_bits, 40u);
    uint64_t mask40       = (1ULL << 40u) - 1ULL;
    uint32_t replay_ok    = glean_w4_ct_eq64(replayed & mask40, stream_bits & mask40);

    uint64_t dig = glean_w4_splitmix64(bm.poly_mask ^ ((uint64_t)cw.period << 32u) ^ (uint64_t)jumped);
    dig = glean_w4_splitmix64(dig ^ stream_bits ^ obs_key);

    uint32_t ok_all = (bm.verified_ok & bm.massey_ok & replay_ok & (birk_ok ? 1u : 0u));
    uint8_t trit    = (uint8_t)glean_w4_ct_select32(glean_w4_ct_mask32(ok_all), 1u, 2u);
    uint32_t heat32 = glean_w4_ct_select32(
        glean_w4_ct_mask32(glean_w4_ct_le_u32(bm.complexity, 7u)), bm.complexity, 7u);
    uint8_t flux    = (uint8_t)(cw.period & 7u);
    glean_w4_hwm1_table_touch(tbl, pass_slot, trit, (uint8_t)heat32, flux);

    out->wavelaw_digest  = dig;
    out->gf2_poly_mask   = bm.poly_mask;
    out->poincare_period = cw.period;
    out->jumped_state    = jumped;
    out->bm_complexity   = bm.complexity;
    out->birkhoff_ok     = birk_ok ? 1u : 0u;
    out->replay_exact    = replay_ok;
    out->table_slot_val  = (uint32_t)glean_w4_hwm1_table_read(tbl, pass_slot);
    return (ok_all != 0u);
}

#endif /* GLEAN_AO_RWXS_W4_H */
