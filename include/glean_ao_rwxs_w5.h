#ifndef GLEAN_AO_RWXS_W5_H
#define GLEAN_AO_RWXS_W5_H

/*
 * glean_ao_rwxs_w5.h — Wave 5 (OmegaStar) Colony Wiring Header for glean
 *
 * Strictly additive, standalone freestanding C11/C++17 + 0-import wasm32 header
 * (-nostdlib -fno-builtin) wiring two formally certified Wave 5 modules:
 *   - W5-03: Ultradiscrete KdV Box-Ball Solitons (Takahashi-Satsuma),
 *            64/128-Cell Carrier & Capacity-C Evolution, Exact Time-Reversal
 *            Involution (R o T o R = T^-1), Combinatorial Yang-Baxter R-Matrix,
 *            Young-Diagram Spectrum (Carrier Energy E_k & 10-Pair Elimination),
 *            and 2-Soliton / 3-Soliton Elastic Phase-Shift Conservation.
 *   - W5-08: Exact Integer Farkas Lemma (Ineq/Eq/Gordan), Primal/Dual LP
 *            Feasibility, Complementary Slackness Global Optimality, Primal Ray
 *            & Division-Free Fourier-Motzkin 2-Variable Elimination.
 *   - Joint W5-03 x W5-08 Bridge: Reversible Soliton Pass-Conservation & LP
 *            Certificate Sealing into a 16 KiB L1d State Table.
 *
 * Pure-Softspace Guarantees:
 *   - Standard headers ONLY: <stdbool.h>, <stddef.h>, <stdint.h>
 *   - Strictly glean_w5_ / GLEAN_W5_ / GleanW5 prefixed symbols (clean single-TU
 *     coexistence with glean_ao_rwxs_w3.h and glean_ao_rwxs_w4.h)
 *   - C11/C++17-safe GLEAN_W5_STATIC_ASSERT macro (zero bare _Static_assert)
 *   - Zero __int128, zero hot LUTs, zero div/mod, zero heap, zero libm, zero FMA, zero UB
 *   - Bidirectional fail-closed 64 B HWM1 framing + 32 B anti-replay FSM + 128 B N5 WAL
 *     + 16 KiB L1d state table
 */

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#if defined(__cplusplus)
#define GLEAN_W5_STATIC_ASSERT(c, m) static_assert((c), m)
#else
#define GLEAN_W5_STATIC_ASSERT(c, m) _Static_assert((c), m)
#endif

/* ============================================================================
 * 0. Constants, Bidirectional Fail-Closed 64 B HWM1 Framing, N5 WAL & 16 KiB L1d
 * ============================================================================ */

#define GLEAN_W5_HWM1_MAGIC       0x314D5748U /* "HWM1" LE */
#define GLEAN_W5_KIND_CMD         0x43354C47U /* "GL5C" LE */
#define GLEAN_W5_KIND_RESP        0x52354C47U /* "GL5R" LE */
#define GLEAN_W5_PROTO_VER        0x00050001U /* Wave 5 v1 */
#define GLEAN_W5_KEY0             UINT64_C(0x474C45414E573530)
#define GLEAN_W5_KEY1             UINT64_C(0x9E3779B97F4A7C15)

/* W5-03 Box-Ball Soliton bounds */
#define GLEAN_W5_BBS_CELLS_64     64U
#define GLEAN_W5_BBS_CELLS_128    128U
#define GLEAN_W5_BBS_MAX_SPEC     16U

/* W5-08 Farkas / LP Duality bounds & flags */
#define GLEAN_W5_LP_MAX_DIM       16U
#define GLEAN_W5_LP_MAT_ENTRIES   256U
#define GLEAN_W5_LP_MAX_ABS_VAL   32767
#define GLEAN_W5_FM_MAX_ABS_VAL   1024

#define GLEAN_W5_LP_PRIMAL_FEAS   (1U << 0U)
#define GLEAN_W5_LP_DUAL_FEAS     (1U << 1U)
#define GLEAN_W5_LP_ADJOINT_OK    (1U << 2U)
#define GLEAN_W5_LP_GAP_DECOMP_OK (1U << 3U)
#define GLEAN_W5_LP_WEAK_DUAL_OK  (1U << 4U)
#define GLEAN_W5_LP_COMP_SLACK_OK (1U << 5U)
#define GLEAN_W5_LP_GLOBAL_OPT_OK (1U << 6U)

#define GLEAN_W5_FARKAS_INEQ_OK   (1U << 0U)
#define GLEAN_W5_FARKAS_EQ_OK     (1U << 1U)
#define GLEAN_W5_GORDAN_OK        (1U << 2U)
#define GLEAN_W5_PRIMAL_RAY_OK    (1U << 3U)

/* 16 KiB L1d State Table bounds */
#define GLEAN_W5_L1D_SLOTS        256U
#define GLEAN_W5_L1D_SLOT_MASK    255U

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
} GleanW5Hwm64;
GLEAN_W5_STATIC_ASSERT(sizeof(GleanW5Hwm64) == 64U, "GleanW5Hwm64 must be exact 64 B POD");

typedef struct {
    uint64_t last_epoch;
    uint64_t last_nonce;
    uint64_t accepted;
    uint64_t rejected;
} GleanW5HwmState;
GLEAN_W5_STATIC_ASSERT(sizeof(GleanW5HwmState) == 32U, "GleanW5HwmState must be exact 32 B POD");

typedef struct {
    uint64_t words[16];
} GleanW5Wal128;
GLEAN_W5_STATIC_ASSERT(sizeof(GleanW5Wal128) == 128U, "GleanW5Wal128 must be exact 128 B POD");

typedef struct {
    uint64_t digest;
    uint64_t spectrum_sig;
    int64_t  lp_primal_obj;
    int64_t  lp_duality_gap;
    uint32_t soliton_mass;
    uint32_t soliton_count;
    uint32_t lp_flags;
    uint32_t bridge_flags;
    uint64_t tag_lo;
    uint64_t tag_hi;
} GleanW5L1dSlot64;
GLEAN_W5_STATIC_ASSERT(sizeof(GleanW5L1dSlot64) == 64U, "GleanW5L1dSlot64 must be exact 64 B POD");

typedef struct {
    GleanW5L1dSlot64 slots[GLEAN_W5_L1D_SLOTS];
} GleanW5L1dStateTable16K;
GLEAN_W5_STATIC_ASSERT(sizeof(GleanW5L1dStateTable16K) == 16384U,
                       "GleanW5L1dStateTable16K must be exact 16 KiB L1d POD");

/* ============================================================================
 * 1. Branchless UB-Free Constant-Time Bitwise, SWAR & HWM1 Primitives
 * ============================================================================ */

static inline uint32_t glean_w5_ct_is_zero64(uint64_t x) {
    uint64_t nz = (x | (0ULL - x)) >> 63U;
    return (uint32_t)(1ULL ^ nz);
}

static inline uint32_t glean_w5_ct_is_zero32(uint32_t x) {
    uint32_t nz = (x | (0U - x)) >> 31U;
    return 1U ^ nz;
}

static inline uint32_t glean_w5_ct_is_pos32(uint32_t x) {
    return (x | (0U - x)) >> 31U;
}

static inline uint32_t glean_w5_ct_is_neg64(int64_t x) {
    return (uint32_t)(((uint64_t)x) >> 63U);
}

static inline uint64_t glean_w5_ct_mask64(uint32_t bit01) {
    return 0ULL - (uint64_t)(bit01 & 1U);
}

static inline uint32_t glean_w5_ct_mask32(uint32_t bit01) {
    return 0U - (bit01 & 1U);
}

static inline uint64_t glean_w5_ct_select64(uint64_t mask, uint64_t a, uint64_t b) {
    return (a & mask) | (b & (~mask));
}

static inline uint32_t glean_w5_ct_select32(uint32_t bit01, uint32_t a, uint32_t b) {
    uint32_t mask = 0U - (bit01 & 1U);
    return (a & mask) | (b & (~mask));
}

static inline uint32_t glean_w5_ct_lt32(uint32_t a, uint32_t b) {
    return (uint32_t)(((uint64_t)a - (uint64_t)b) >> 63U);
}

static inline uint32_t glean_w5_ct_lt_u64(uint64_t a, uint64_t b) {
    uint64_t borrow = ((~a) & b) | (((~a) | b) & (a - b));
    return (uint32_t)(borrow >> 63U);
}

static inline uint32_t glean_w5_ct_eq64(uint64_t a, uint64_t b) {
    return glean_w5_ct_is_zero64(a ^ b);
}

static inline uint32_t glean_w5_ct_eq32(uint32_t a, uint32_t b) {
    return glean_w5_ct_is_zero32(a ^ b);
}

static inline uint32_t glean_w5_ct_min32(uint32_t a, uint32_t b) {
    return glean_w5_ct_select32(glean_w5_ct_lt32(a, b), a, b);
}

static inline uint32_t glean_w5_ct_sat_sub32(uint32_t a, uint32_t b) {
    return glean_w5_ct_select32(glean_w5_ct_lt32(a, b), 0U, a - b);
}

static inline int64_t glean_w5_i64_add(int64_t a, int64_t b) {
    return (int64_t)((uint64_t)a + (uint64_t)b);
}

static inline int64_t glean_w5_i64_sub(int64_t a, int64_t b) {
    return (int64_t)((uint64_t)a - (uint64_t)b);
}

static inline int64_t glean_w5_i64_mul(int64_t a, int64_t b) {
    return (int64_t)((uint64_t)a * (uint64_t)b);
}

static inline uint64_t glean_w5_rotl64(uint64_t x, uint32_t r) {
    uint32_t s = r & 63U;
    uint32_t is_z = glean_w5_ct_is_zero32(s);
    uint64_t rot = (x << s) | (x >> ((64U - s) & 63U));
    return glean_w5_ct_select64(glean_w5_ct_mask64(is_z), x, rot);
}

static inline uint64_t glean_w5_splitmix64(uint64_t x) {
    x += UINT64_C(0x9E3779B97F4A7C15);
    x = (x ^ (x >> 30U)) * UINT64_C(0xBF58476D1CE4E5B9);
    x = (x ^ (x >> 27U)) * UINT64_C(0x94D049BB133111EB);
    return x ^ (x >> 31U);
}

static inline uint32_t glean_w5_popcount8(uint32_t x) {
    x &= 0xFFU;
    x = (x & 0x55U) + ((x >> 1U) & 0x55U);
    x = (x & 0x33U) + ((x >> 2U) & 0x33U);
    return (x + (x >> 4U)) & 0x0FU;
}

static inline uint32_t glean_w5_popcount64(uint64_t x) {
    x = x - ((x >> 1U) & UINT64_C(0x5555555555555555));
    x = (x & UINT64_C(0x3333333333333333)) + ((x >> 2U) & UINT64_C(0x3333333333333333));
    x = (x + (x >> 4U)) & UINT64_C(0x0F0F0F0F0F0F0F0F);
    return (uint32_t)((x * UINT64_C(0x0101010101010101)) >> 56U);
}

static inline uint64_t glean_w5_bitrev64(uint64_t x) {
    x = ((x >> 1U)  & UINT64_C(0x5555555555555555)) | ((x & UINT64_C(0x5555555555555555)) << 1U);
    x = ((x >> 2U)  & UINT64_C(0x3333333333333333)) | ((x & UINT64_C(0x3333333333333333)) << 2U);
    x = ((x >> 4U)  & UINT64_C(0x0F0F0F0F0F0F0F0F)) | ((x & UINT64_C(0x0F0F0F0F0F0F0F0F)) << 4U);
    x = ((x >> 8U)  & UINT64_C(0x00FF00FF00FF00FF)) | ((x & UINT64_C(0x00FF00FF00FF00FF)) << 8U);
    x = ((x >> 16U) & UINT64_C(0x0000FFFF0000FFFF)) | ((x & UINT64_C(0x0000FFFF0000FFFF)) << 16U);
    return (x >> 32U) | (x << 32U);
}

static inline uint64_t glean_w5_siparx64(uint64_t m0, uint64_t m1, uint64_t m2,
                                         uint64_t m3, uint64_t m4, uint64_t m5,
                                         uint64_t k0, uint64_t k1) {
    uint64_t v0 = UINT64_C(0x736f6d6570736575) ^ k0;
    uint64_t v1 = UINT64_C(0x646f72616e646f6d) ^ k1;
    uint64_t v2 = UINT64_C(0x6c7967656e657261) ^ k0;
    uint64_t v3 = UINT64_C(0x7465646279746573) ^ k1;
    uint64_t ms[6];
    ms[0] = m0; ms[1] = m1; ms[2] = m2;
    ms[3] = m3; ms[4] = m4; ms[5] = m5;
    for (uint32_t i = 0U; i < 6U; ++i) {
        v3 ^= ms[i];
        for (uint32_t r = 0U; r < 2U; ++r) {
            v0 += v1; v1 = glean_w5_rotl64(v1, 13U); v1 ^= v0; v0 = glean_w5_rotl64(v0, 32U);
            v2 += v3; v3 = glean_w5_rotl64(v3, 16U); v3 ^= v2;
            v0 += v3; v3 = glean_w5_rotl64(v3, 21U); v3 ^= v0;
            v2 += v1; v1 = glean_w5_rotl64(v1, 17U); v1 ^= v2; v2 = glean_w5_rotl64(v2, 32U);
        }
        v0 ^= ms[i];
    }
    v2 ^= 0xFFULL;
    for (uint32_t r = 0U; r < 4U; ++r) {
        v0 += v1; v1 = glean_w5_rotl64(v1, 13U); v1 ^= v0; v0 = glean_w5_rotl64(v0, 32U);
        v2 += v3; v3 = glean_w5_rotl64(v3, 16U); v3 ^= v2;
        v0 += v3; v3 = glean_w5_rotl64(v3, 21U); v3 ^= v0;
        v2 += v1; v1 = glean_w5_rotl64(v1, 17U); v1 ^= v2; v2 = glean_w5_rotl64(v2, 32U);
    }
    return (v0 ^ v1) ^ (v2 ^ v3);
}

static inline void glean_w5_hwm1_state_init(GleanW5HwmState *st) {
    if (st == NULL) return;
    st->last_epoch = 0ULL;
    st->last_nonce = 0ULL;
    st->accepted   = 0ULL;
    st->rejected   = 0ULL;
}

static inline void glean_w5_hwm1_seal(GleanW5Hwm64 *f, uint32_t kind, uint32_t flags,
                                      uint64_t epoch, uint64_t nonce,
                                      uint64_t p0, uint64_t p1,
                                      uint64_t k0, uint64_t k1) {
    if (f == NULL) return;
    f->magic     = GLEAN_W5_HWM1_MAGIC;
    f->kind      = kind;
    f->version   = GLEAN_W5_PROTO_VER;
    f->flags     = flags;
    f->epoch     = epoch;
    f->seq_nonce = nonce;
    f->payload0  = p0;
    f->payload1  = p1;
    f->reserved  = 0U;
    uint64_t h0  = ((uint64_t)f->magic) | ((uint64_t)f->kind << 32U);
    uint64_t h1  = ((uint64_t)f->version) | ((uint64_t)f->flags << 32U);
    uint64_t m64 = glean_w5_siparx64(h0, h1, epoch, nonce, p0, p1, k0, k1);
    f->mac32     = (uint32_t)((m64 ^ (m64 >> 32U)) & 0xFFFFFFFFULL);
    f->mac64     = m64;
}

static inline uint32_t glean_w5_hwm1_verify(GleanW5HwmState *st, const GleanW5Hwm64 *f,
                                            uint32_t expected_kind,
                                            uint64_t k0, uint64_t k1) {
    if (st == NULL || f == NULL) return 0U;
    uint32_t hdr_ok = glean_w5_ct_eq32(f->magic, GLEAN_W5_HWM1_MAGIC) &
                      glean_w5_ct_eq32(f->kind, expected_kind) &
                      glean_w5_ct_eq32(f->version, GLEAN_W5_PROTO_VER) &
                      glean_w5_ct_eq32(f->reserved, 0U);
    uint32_t ep_gt = glean_w5_ct_lt_u64(st->last_epoch, f->epoch);
    uint32_t ep_eq = glean_w5_ct_eq64(st->last_epoch, f->epoch);
    uint32_t nc_gt = glean_w5_ct_lt_u64(st->last_nonce, f->seq_nonce);
    uint32_t replay_ok = ep_gt | (ep_eq & nc_gt);
    uint64_t h0  = ((uint64_t)f->magic) | ((uint64_t)f->kind << 32U);
    uint64_t h1  = ((uint64_t)f->version) | ((uint64_t)f->flags << 32U);
    uint64_t m64 = glean_w5_siparx64(h0, h1, f->epoch, f->seq_nonce,
                                     f->payload0, f->payload1, k0, k1);
    uint32_t m32 = (uint32_t)((m64 ^ (m64 >> 32U)) & 0xFFFFFFFFULL);
    uint32_t mac_ok = glean_w5_ct_eq64(m64, f->mac64) & glean_w5_ct_eq32(m32, f->mac32);
    uint32_t ok = hdr_ok & replay_ok & mac_ok;
    uint64_t ok_m = glean_w5_ct_mask64(ok);
    st->last_epoch = glean_w5_ct_select64(ok_m, f->epoch, st->last_epoch);
    st->last_nonce = glean_w5_ct_select64(ok_m, f->seq_nonce, st->last_nonce);
    st->accepted  += (uint64_t)ok;
    st->rejected  += (uint64_t)(1U ^ ok);
    return ok;
}

static inline void glean_w5_hwm1_seal_cmd(GleanW5Hwm64 *f, uint32_t flags,
                                          uint64_t epoch, uint64_t nonce,
                                          uint64_t p0, uint64_t p1) {
    glean_w5_hwm1_seal(f, GLEAN_W5_KIND_CMD, flags, epoch, nonce, p0, p1,
                       GLEAN_W5_KEY0, GLEAN_W5_KEY1);
}

static inline void glean_w5_hwm1_seal_resp(GleanW5Hwm64 *f, uint32_t flags,
                                           uint64_t epoch, uint64_t nonce,
                                           uint64_t p0, uint64_t p1) {
    glean_w5_hwm1_seal(f, GLEAN_W5_KIND_RESP, flags, epoch, nonce, p0, p1,
                       GLEAN_W5_KEY0, GLEAN_W5_KEY1);
}

static inline void glean_w5_n5_wal_apply(GleanW5Wal128 *state, const GleanW5Wal128 *delta) {
    if (state == NULL || delta == NULL) return;
    for (uint32_t i = 0U; i < 16U; ++i) {
        state->words[i] ^= delta->words[i];
    }
}

static inline void glean_w5_n5_wal_rollback(GleanW5Wal128 *state, const GleanW5Wal128 *delta) {
    glean_w5_n5_wal_apply(state, delta);
}

static inline bool glean_w5_n5_wal_equal(const GleanW5Wal128 *a, const GleanW5Wal128 *b) {
    if (a == NULL || b == NULL) return false;
    uint64_t diff = 0ULL;
    for (uint32_t i = 0U; i < 16U; ++i) diff |= (a->words[i] ^ b->words[i]);
    return glean_w5_ct_is_zero64(diff) == 1U;
}

/* ============================================================================
 * 2. W5-03: Ultradiscrete KdV Box-Ball Solitons & Time-Reversal R o T o R = T^-1
 * ============================================================================ */

typedef struct {
    uint64_t lo;
    uint64_t hi;
} GleanW5Tape128;
GLEAN_W5_STATIC_ASSERT(sizeof(GleanW5Tape128) == 16U, "GleanW5Tape128 must be 16 B POD");

typedef struct {
    uint64_t out_tape;
    uint32_t final_carrier;
    uint32_t energy;
} GleanW5Step64Res;
GLEAN_W5_STATIC_ASSERT(sizeof(GleanW5Step64Res) == 16U, "GleanW5Step64Res must be 16 B POD");

typedef struct {
    GleanW5Tape128 out_tape;
    uint32_t       final_carrier;
    uint32_t       energy;
    uint64_t       reserved;
} GleanW5Step128Res;
GLEAN_W5_STATIC_ASSERT(sizeof(GleanW5Step128Res) == 32U, "GleanW5Step128Res must be 32 B POD");

typedef struct {
    uint32_t d2;
    uint32_t d1;
} GleanW5RMatrixOut;
GLEAN_W5_STATIC_ASSERT(sizeof(GleanW5RMatrixOut) == 8U, "GleanW5RMatrixOut must be 8 B POD");

typedef struct {
    uint8_t  lengths[GLEAN_W5_BBS_MAX_SPEC];
    uint8_t  conj[GLEAN_W5_BBS_MAX_SPEC];
    uint32_t count;
    uint32_t total_mass;
    uint32_t max_len;
    uint32_t pad0;
} GleanW5Spectrum16;
GLEAN_W5_STATIC_ASSERT(sizeof(GleanW5Spectrum16) == 48U, "GleanW5Spectrum16 must be 48 B POD");

typedef struct {
    uint32_t pos[GLEAN_W5_BBS_MAX_SPEC];
    uint32_t len[GLEAN_W5_BBS_MAX_SPEC];
    uint32_t count;
    uint32_t pad0;
} GleanW5RunList16;
GLEAN_W5_STATIC_ASSERT(sizeof(GleanW5RunList16) == 136U, "GleanW5RunList16 must be 136 B POD");

static inline uint32_t glean_w5_popcount128(GleanW5Tape128 t) {
    return glean_w5_popcount64(t.lo) + glean_w5_popcount64(t.hi);
}

static inline GleanW5Tape128 glean_w5_tape128_rev(GleanW5Tape128 t) {
    GleanW5Tape128 r;
    r.lo = glean_w5_bitrev64(t.hi);
    r.hi = glean_w5_bitrev64(t.lo);
    return r;
}

static inline uint32_t glean_w5_tape128_eq(GleanW5Tape128 a, GleanW5Tape128 b) {
    return glean_w5_ct_is_zero64((a.lo ^ b.lo) | (a.hi ^ b.hi));
}

static inline uint32_t glean_w5_tape128_get_bit(GleanW5Tape128 t, uint32_t idx) {
    uint32_t is_hi = (idx >> 6U) & 1U;
    uint32_t sh = idx & 63U;
    uint64_t mask = 0ULL - (uint64_t)is_hi;
    uint64_t word = (t.hi & mask) | (t.lo & (~mask));
    return (uint32_t)((word >> sh) & 1ULL);
}

static inline GleanW5Tape128 glean_w5_tape128_set_run(GleanW5Tape128 t,
                                                      uint32_t start, uint32_t len) {
    for (uint32_t k = 0U; k < len; ++k) {
        uint32_t idx = start + k;
        if (idx < GLEAN_W5_BBS_CELLS_128) {
            uint32_t is_hi = (idx >> 6U) & 1U;
            uint32_t sh = idx & 63U;
            uint64_t bit = 1ULL << sh;
            uint64_t mhi = 0ULL - (uint64_t)is_hi;
            t.hi |= (bit & mhi);
            t.lo |= (bit & (~mhi));
        }
    }
    return t;
}

static inline GleanW5Step64Res glean_w5_bbs_scan64(uint64_t in_tape, uint32_t init_carrier) {
    uint64_t out = 0ULL;
    uint32_t c = init_carrier;
    uint32_t energy = 0U;
    for (uint32_t i = 0U; i < GLEAN_W5_BBS_CELLS_64; ++i) {
        uint32_t b = (uint32_t)((in_tape >> i) & 1ULL);
        uint32_t c_pos = glean_w5_ct_is_pos32(c);
        uint32_t drop = (1U ^ b) & c_pos;
        out |= ((uint64_t)drop << i);
        c = c + b - drop;
        energy += b;
    }
    GleanW5Step64Res res;
    res.out_tape = out;
    res.final_carrier = c;
    res.energy = energy;
    return res;
}

static inline GleanW5Step64Res glean_w5_bbs_step64(uint64_t in_tape) {
    return glean_w5_bbs_scan64(in_tape, 0U);
}

static inline GleanW5Step64Res glean_w5_bbs_scan_cap64(uint64_t in_tape, uint32_t cap,
                                                       uint32_t init_carrier) {
    uint64_t out = 0ULL;
    uint32_t c = init_carrier;
    uint32_t energy = 0U;
    for (uint32_t i = 0U; i < GLEAN_W5_BBS_CELLS_64; ++i) {
        uint32_t b = (uint32_t)((in_tape >> i) & 1ULL);
        uint32_t c_lt_cap = glean_w5_ct_lt32(c, cap);
        uint32_t c_pos = glean_w5_ct_is_pos32(c);
        uint32_t pick = b & c_lt_cap;
        uint32_t pass = b & (1U ^ c_lt_cap);
        uint32_t drop = (1U ^ b) & c_pos;
        uint32_t out_bit = pass | drop;
        out |= ((uint64_t)out_bit << i);
        c = c + pick - drop;
        energy += pick;
    }
    GleanW5Step64Res res;
    res.out_tape = out;
    res.final_carrier = c;
    res.energy = energy;
    return res;
}

static inline GleanW5Step64Res glean_w5_bbs_step_cap64(uint64_t in_tape, uint32_t cap) {
    return glean_w5_bbs_scan_cap64(in_tape, cap, 0U);
}

static inline GleanW5Step64Res glean_w5_bbs_inv64(uint64_t in_tape) {
    uint64_t rev = glean_w5_bitrev64(in_tape);
    GleanW5Step64Res s = glean_w5_bbs_step64(rev);
    s.out_tape = glean_w5_bitrev64(s.out_tape);
    return s;
}

static inline GleanW5Step64Res glean_w5_bbs_inv_cap64(uint64_t in_tape, uint32_t cap) {
    uint64_t rev = glean_w5_bitrev64(in_tape);
    GleanW5Step64Res s = glean_w5_bbs_step_cap64(rev, cap);
    s.out_tape = glean_w5_bitrev64(s.out_tape);
    return s;
}

static inline GleanW5Step128Res glean_w5_bbs_step128(GleanW5Tape128 in_tape) {
    GleanW5Step64Res s_lo = glean_w5_bbs_scan64(in_tape.lo, 0U);
    GleanW5Step64Res s_hi = glean_w5_bbs_scan64(in_tape.hi, s_lo.final_carrier);
    GleanW5Step128Res res;
    res.out_tape.lo = s_lo.out_tape;
    res.out_tape.hi = s_hi.out_tape;
    res.final_carrier = s_hi.final_carrier;
    res.energy = s_lo.energy + s_hi.energy;
    res.reserved = 0ULL;
    return res;
}

static inline GleanW5Step128Res glean_w5_bbs_step_cap128(GleanW5Tape128 in_tape, uint32_t cap) {
    GleanW5Step64Res s_lo = glean_w5_bbs_scan_cap64(in_tape.lo, cap, 0U);
    GleanW5Step64Res s_hi = glean_w5_bbs_scan_cap64(in_tape.hi, cap, s_lo.final_carrier);
    GleanW5Step128Res res;
    res.out_tape.lo = s_lo.out_tape;
    res.out_tape.hi = s_hi.out_tape;
    res.final_carrier = s_hi.final_carrier;
    res.energy = s_lo.energy + s_hi.energy;
    res.reserved = 0ULL;
    return res;
}

static inline GleanW5Step128Res glean_w5_bbs_inv128(GleanW5Tape128 in_tape) {
    GleanW5Tape128 rev = glean_w5_tape128_rev(in_tape);
    GleanW5Step128Res s = glean_w5_bbs_step128(rev);
    s.out_tape = glean_w5_tape128_rev(s.out_tape);
    return s;
}

static inline GleanW5Step128Res glean_w5_bbs_inv_cap128(GleanW5Tape128 in_tape, uint32_t cap) {
    GleanW5Tape128 rev = glean_w5_tape128_rev(in_tape);
    GleanW5Step128Res s = glean_w5_bbs_step_cap128(rev, cap);
    s.out_tape = glean_w5_tape128_rev(s.out_tape);
    return s;
}

static inline GleanW5RMatrixOut glean_w5_r_matrix(uint32_t cap1, uint32_t cap2,
                                                  uint32_t c1, uint32_t c2) {
    uint32_t is_lt = glean_w5_ct_lt32(cap1, cap2);
    uint32_t k_ge = glean_w5_ct_min32(glean_w5_ct_sat_sub32(cap1, cap2),
                                      glean_w5_ct_sat_sub32(c1 + c2, cap2));
    uint32_t k_lt = glean_w5_ct_min32(glean_w5_ct_sat_sub32(cap2, cap1),
                                      glean_w5_ct_sat_sub32(c1 + c2, cap1));
    GleanW5RMatrixOut out;
    out.d2 = glean_w5_ct_select32(is_lt, c1 + k_lt, c1 - k_ge);
    out.d1 = glean_w5_ct_select32(is_lt, c2 - k_lt, c2 + k_ge);
    return out;
}

static inline GleanW5Spectrum16 glean_w5_spectrum_energy128(GleanW5Tape128 t) {
    GleanW5Spectrum16 sp;
    for (uint32_t i = 0U; i < GLEAN_W5_BBS_MAX_SPEC; ++i) {
        sp.lengths[i] = 0U;
        sp.conj[i] = 0U;
    }
    sp.count = 0U;
    sp.total_mass = glean_w5_popcount128(t);
    sp.max_len = 0U;
    sp.pad0 = 0U;

    uint32_t prev_e = 0U;
    for (uint32_t k = 1U; k <= GLEAN_W5_BBS_MAX_SPEC; ++k) {
        GleanW5Step128Res r = glean_w5_bbs_step_cap128(t, k);
        uint32_t pk = r.energy - prev_e;
        sp.conj[k - 1U] = (uint8_t)pk;
        prev_e = r.energy;
        if (pk > 0U) sp.max_len = k;
    }
    uint32_t n_sol = (uint32_t)sp.conj[0];
    if (n_sol > GLEAN_W5_BBS_MAX_SPEC) n_sol = GLEAN_W5_BBS_MAX_SPEC;
    sp.count = n_sol;
    for (uint32_t i = 0U; i < n_sol; ++i) {
        uint32_t len = 0U;
        for (uint32_t k = 0U; k < GLEAN_W5_BBS_MAX_SPEC; ++k) {
            len += glean_w5_ct_lt32(i, (uint32_t)sp.conj[k]);
        }
        sp.lengths[i] = (uint8_t)len;
    }
    return sp;
}

static inline GleanW5Spectrum16 glean_w5_spectrum_10elim128(GleanW5Tape128 t) {
    GleanW5Spectrum16 sp;
    for (uint32_t i = 0U; i < GLEAN_W5_BBS_MAX_SPEC; ++i) {
        sp.lengths[i] = 0U;
        sp.conj[i] = 0U;
    }
    sp.count = 0U;
    sp.total_mass = glean_w5_popcount128(t);
    sp.max_len = 0U;
    sp.pad0 = 0U;

    uint8_t buf[GLEAN_W5_BBS_CELLS_128];
    uint32_t len = GLEAN_W5_BBS_CELLS_128;
    for (uint32_t i = 0U; i < GLEAN_W5_BBS_CELLS_128; ++i) {
        buf[i] = (uint8_t)glean_w5_tape128_get_bit(t, i);
    }
    for (uint32_t round = 0U; round < GLEAN_W5_BBS_MAX_SPEC; ++round) {
        uint32_t eliminated = 0U;
        uint32_t write_idx = 0U;
        uint32_t i = 0U;
        while (i < len) {
            if (i + 1U < len && buf[i] == 1U && buf[i + 1U] == 0U) {
                eliminated += 1U;
                i += 2U;
            } else {
                buf[write_idx] = buf[i];
                write_idx += 1U;
                i += 1U;
            }
        }
        len = write_idx;
        sp.conj[round] = (uint8_t)eliminated;
        if (eliminated > 0U) sp.max_len = round + 1U;
    }
    uint32_t n_sol = (uint32_t)sp.conj[0];
    if (n_sol > GLEAN_W5_BBS_MAX_SPEC) n_sol = GLEAN_W5_BBS_MAX_SPEC;
    sp.count = n_sol;
    for (uint32_t i = 0U; i < n_sol; ++i) {
        uint32_t slen = 0U;
        for (uint32_t k = 0U; k < GLEAN_W5_BBS_MAX_SPEC; ++k) {
            slen += glean_w5_ct_lt32(i, (uint32_t)sp.conj[k]);
        }
        sp.lengths[i] = (uint8_t)slen;
    }
    return sp;
}

static inline uint32_t glean_w5_spectrum_eq(const GleanW5Spectrum16 *a,
                                            const GleanW5Spectrum16 *b) {
    if (a == NULL || b == NULL) return 0U;
    uint32_t diff = (a->count ^ b->count) |
                    (a->total_mass ^ b->total_mass) |
                    (a->max_len ^ b->max_len);
    for (uint32_t i = 0U; i < GLEAN_W5_BBS_MAX_SPEC; ++i) {
        diff |= (uint32_t)(a->lengths[i] ^ b->lengths[i]);
        diff |= (uint32_t)(a->conj[i] ^ b->conj[i]);
    }
    return glean_w5_ct_is_zero32(diff);
}

static inline uint64_t glean_w5_spectrum_digest64(const GleanW5Spectrum16 *sp) {
    if (sp == NULL) return 0ULL;
    uint64_t h = UINT64_C(0x474C573553504543);
    h = glean_w5_splitmix64(h ^ ((uint64_t)sp->count | ((uint64_t)sp->total_mass << 32U)));
    for (uint32_t i = 0U; i < GLEAN_W5_BBS_MAX_SPEC; ++i) {
        uint64_t packed = (uint64_t)sp->lengths[i] |
                          ((uint64_t)sp->conj[i] << 8U) |
                          ((uint64_t)i << 16U);
        h = glean_w5_splitmix64(h ^ packed);
    }
    return h;
}

static inline GleanW5RunList16 glean_w5_extract_runs128(GleanW5Tape128 t) {
    GleanW5RunList16 rl;
    for (uint32_t i = 0U; i < GLEAN_W5_BBS_MAX_SPEC; ++i) {
        rl.pos[i] = 0U;
        rl.len[i] = 0U;
    }
    rl.count = 0U;
    rl.pad0 = 0U;
    uint32_t i = 0U;
    while (i < GLEAN_W5_BBS_CELLS_128) {
        if (glean_w5_tape128_get_bit(t, i) == 1U) {
            uint32_t start = i;
            while (i < GLEAN_W5_BBS_CELLS_128 && glean_w5_tape128_get_bit(t, i) == 1U) ++i;
            if (rl.count < GLEAN_W5_BBS_MAX_SPEC) {
                rl.pos[rl.count] = start;
                rl.len[rl.count] = i - start;
                rl.count += 1U;
            }
        } else {
            ++i;
        }
    }
    return rl;
}

static inline bool glean_w5_verify_two_soliton_collision(uint32_t p, uint32_t L1,
                                                         uint32_t g, uint32_t L2,
                                                         uint32_t steps) {
    if (L2 == 0U || L1 <= L2 || g < L1 || steps == 0U) return false;
    uint32_t x1_0 = p;
    uint32_t x2_0 = p + L1 + g;
    uint32_t end_fast = x1_0 + steps * L1 + 2U * L2 + L1;
    if (x2_0 + L2 >= GLEAN_W5_BBS_CELLS_128 || end_fast >= GLEAN_W5_BBS_CELLS_128) return false;

    GleanW5Tape128 w0;
    w0.lo = 0ULL;
    w0.hi = 0ULL;
    w0 = glean_w5_tape128_set_run(w0, x1_0, L1);
    w0 = glean_w5_tape128_set_run(w0, x2_0, L2);

    uint32_t mass0 = L1 + L2;
    GleanW5Spectrum16 sp0_e = glean_w5_spectrum_energy128(w0);
    GleanW5Spectrum16 sp0_g = glean_w5_spectrum_10elim128(w0);
    if (!glean_w5_spectrum_eq(&sp0_e, &sp0_g)) return false;
    if (sp0_e.count != 2U || sp0_e.lengths[0] != (uint8_t)L1 ||
        sp0_e.lengths[1] != (uint8_t)L2 || sp0_e.total_mass != mass0) {
        return false;
    }

    GleanW5Tape128 cur = w0;
    for (uint32_t t = 0U; t < steps; ++t) {
        GleanW5Step128Res nxt = glean_w5_bbs_step128(cur);
        if (nxt.final_carrier != 0U || glean_w5_popcount128(nxt.out_tape) != mass0) return false;
        GleanW5Spectrum16 spt = glean_w5_spectrum_energy128(nxt.out_tape);
        if (!glean_w5_spectrum_eq(&sp0_e, &spt)) return false;
        cur = nxt.out_tape;
    }

    GleanW5RunList16 rl = glean_w5_extract_runs128(cur);
    if (rl.count != 2U || rl.len[0] != L2 || rl.len[1] != L1) return false;
    int64_t delta_slow = (int64_t)rl.pos[0] - (int64_t)(x2_0 + steps * L2);
    int64_t delta_fast = (int64_t)rl.pos[1] - (int64_t)(x1_0 + steps * L1);
    int64_t exp_shift = 2 * (int64_t)L2;
    if (delta_fast != exp_shift || delta_slow != -exp_shift || (delta_fast + delta_slow) != 0) {
        return false;
    }

    GleanW5Tape128 rev_cur = cur;
    for (uint32_t t = 0U; t < steps; ++t) {
        GleanW5Step128Res prv = glean_w5_bbs_inv128(rev_cur);
        if (prv.final_carrier != 0U) return false;
        rev_cur = prv.out_tape;
    }
    return glean_w5_tape128_eq(rev_cur, w0) == 1U;
}

static inline bool glean_w5_verify_three_soliton_collision(uint32_t L1, uint32_t L2,
                                                           uint32_t L3, uint32_t g12,
                                                           uint32_t g23, uint32_t steps) {
    if (L3 == 0U || L2 <= L3 || L1 <= L2 || g12 < L1 || g23 < L2 || steps == 0U) return false;
    uint32_t x1_0 = 0U;
    uint32_t x2_0 = L1 + g12;
    uint32_t x3_0 = x2_0 + L2 + g23;
    uint32_t end_fast = x1_0 + steps * L1 + 2U * L2 + 2U * L3 + L1;
    if (x3_0 + L3 >= GLEAN_W5_BBS_CELLS_128 || end_fast >= GLEAN_W5_BBS_CELLS_128) return false;

    GleanW5Tape128 w0;
    w0.lo = 0ULL;
    w0.hi = 0ULL;
    w0 = glean_w5_tape128_set_run(w0, x1_0, L1);
    w0 = glean_w5_tape128_set_run(w0, x2_0, L2);
    w0 = glean_w5_tape128_set_run(w0, x3_0, L3);

    uint32_t mass0 = L1 + L2 + L3;
    GleanW5Spectrum16 sp0_e = glean_w5_spectrum_energy128(w0);
    GleanW5Spectrum16 sp0_g = glean_w5_spectrum_10elim128(w0);
    if (!glean_w5_spectrum_eq(&sp0_e, &sp0_g)) return false;
    if (sp0_e.count != 3U || sp0_e.lengths[0] != (uint8_t)L1 ||
        sp0_e.lengths[1] != (uint8_t)L2 || sp0_e.lengths[2] != (uint8_t)L3) {
        return false;
    }

    GleanW5Tape128 cur = w0;
    for (uint32_t t = 0U; t < steps; ++t) {
        GleanW5Step128Res nxt = glean_w5_bbs_step128(cur);
        if (nxt.final_carrier != 0U || glean_w5_popcount128(nxt.out_tape) != mass0) return false;
        GleanW5Spectrum16 spt = glean_w5_spectrum_energy128(nxt.out_tape);
        if (!glean_w5_spectrum_eq(&sp0_e, &spt)) return false;
        cur = nxt.out_tape;
    }

    GleanW5RunList16 rl = glean_w5_extract_runs128(cur);
    if (rl.count != 3U || rl.len[0] != L3 || rl.len[1] != L2 || rl.len[2] != L1) return false;
    int64_t d3 = (int64_t)rl.pos[0] - (int64_t)(x3_0 + steps * L3);
    int64_t d2 = (int64_t)rl.pos[1] - (int64_t)(x2_0 + steps * L2);
    int64_t d1 = (int64_t)rl.pos[2] - (int64_t)(x1_0 + steps * L1);
    int64_t exp_d1 = 2 * (int64_t)L2 + 2 * (int64_t)L3;
    int64_t exp_d2 = -2 * (int64_t)L2 + 2 * (int64_t)L3;
    int64_t exp_d3 = -4 * (int64_t)L3;
    if (d1 != exp_d1 || d2 != exp_d2 || d3 != exp_d3 || (d1 + d2 + d3) != 0) return false;

    GleanW5Tape128 rev_cur = cur;
    for (uint32_t t = 0U; t < steps; ++t) {
        GleanW5Step128Res prv = glean_w5_bbs_inv128(rev_cur);
        if (prv.final_carrier != 0U) return false;
        rev_cur = prv.out_tape;
    }
    return glean_w5_tape128_eq(rev_cur, w0) == 1U;
}

/* ============================================================================
 * 3. W5-08: Exact Integer Farkas Lemma, LP Duality & Complementary Slackness
 * ============================================================================ */

typedef struct {
    uint32_t m;
    uint32_t n;
    uint32_t flags;
    uint32_t reserved;
    int32_t  a[GLEAN_W5_LP_MAT_ENTRIES];
    int32_t  b[GLEAN_W5_LP_MAX_DIM];
    int32_t  c[GLEAN_W5_LP_MAX_DIM];
} GleanW5Lp16;
GLEAN_W5_STATIC_ASSERT(sizeof(GleanW5Lp16) == 1168U, "GleanW5Lp16 must be 1168 B POD");

typedef struct {
    int64_t  primal_obj;
    int64_t  dual_obj;
    int64_t  duality_gap;
    int64_t  primal_slack_dot;
    int64_t  dual_slack_dot;
    int64_t  adjoint_lhs;
    int64_t  adjoint_rhs;
    uint32_t cert_flags;
    uint32_t reserved;
} GleanW5DualityCert;
GLEAN_W5_STATIC_ASSERT(sizeof(GleanW5DualityCert) == 64U, "GleanW5DualityCert must be 64 B POD");

typedef struct {
    int64_t  by_dot;
    int64_t  y_sum;
    uint32_t cert_flags;
    uint32_t pos_support_mask;
    uint64_t reserved;
} GleanW5FarkasCert;
GLEAN_W5_STATIC_ASSERT(sizeof(GleanW5FarkasCert) == 32U, "GleanW5FarkasCert must be 32 B POD");

typedef struct {
    int64_t  upper_p;
    int64_t  upper_rhs;
    int64_t  lower_q;
    int64_t  lower_rhs;
    int64_t  contra_val;
    uint32_t fm_infeasible;
    uint32_t has_upper;
    uint32_t has_lower;
    uint32_t elim_pairs;
    uint64_t pad0;
} GleanW5Fm2Cert;
GLEAN_W5_STATIC_ASSERT(sizeof(GleanW5Fm2Cert) == 64U, "GleanW5Fm2Cert must be 64 B POD");

static inline uint32_t glean_w5_lp_mat_idx(uint32_t row, uint32_t col) {
    return ((row & 15U) << 4U) | (col & 15U);
}

static inline bool glean_w5_in_range_i64(int64_t v, int64_t bound) {
    return (v >= -bound) && (v <= bound);
}

static inline void glean_w5_lp_init(GleanW5Lp16 *lp, uint32_t m, uint32_t n) {
    if (lp == NULL) return;
    lp->m = m;
    lp->n = n;
    lp->flags = 0U;
    lp->reserved = 0U;
    for (uint32_t i = 0U; i < GLEAN_W5_LP_MAT_ENTRIES; ++i) lp->a[i] = 0;
    for (uint32_t i = 0U; i < GLEAN_W5_LP_MAX_DIM; ++i) {
        lp->b[i] = 0;
        lp->c[i] = 0;
    }
}

static inline void glean_w5_lp_set_a(GleanW5Lp16 *lp, uint32_t row, uint32_t col, int32_t val) {
    if (lp == NULL || row >= GLEAN_W5_LP_MAX_DIM || col >= GLEAN_W5_LP_MAX_DIM) return;
    lp->a[glean_w5_lp_mat_idx(row, col)] = val;
}

static inline void glean_w5_lp_set_b(GleanW5Lp16 *lp, uint32_t row, int32_t val) {
    if (lp == NULL || row >= GLEAN_W5_LP_MAX_DIM) return;
    lp->b[row] = val;
}

static inline void glean_w5_lp_set_c(GleanW5Lp16 *lp, uint32_t col, int32_t val) {
    if (lp == NULL || col >= GLEAN_W5_LP_MAX_DIM) return;
    lp->c[col] = val;
}

static inline bool glean_w5_lp_valid_dims_and_bounds(const GleanW5Lp16 *lp) {
    if (lp == NULL || lp->m == 0U || lp->n == 0U ||
        lp->m > GLEAN_W5_LP_MAX_DIM || lp->n > GLEAN_W5_LP_MAX_DIM) {
        return false;
    }
    for (uint32_t i = 0U; i < lp->m; ++i) {
        if (!glean_w5_in_range_i64((int64_t)lp->b[i], (int64_t)GLEAN_W5_LP_MAX_ABS_VAL)) {
            return false;
        }
        for (uint32_t j = 0U; j < lp->n; ++j) {
            if (!glean_w5_in_range_i64((int64_t)lp->a[glean_w5_lp_mat_idx(i, j)],
                                       (int64_t)GLEAN_W5_LP_MAX_ABS_VAL)) {
                return false;
            }
        }
    }
    for (uint32_t j = 0U; j < lp->n; ++j) {
        if (!glean_w5_in_range_i64((int64_t)lp->c[j], (int64_t)GLEAN_W5_LP_MAX_ABS_VAL)) {
            return false;
        }
    }
    return true;
}

static inline bool glean_w5_vec_in_bounds(const int64_t *v, uint32_t len, int64_t bound) {
    if (v == NULL || len > GLEAN_W5_LP_MAX_DIM) return false;
    for (uint32_t i = 0U; i < len; ++i) {
        if (!glean_w5_in_range_i64(v[i], bound)) return false;
    }
    return true;
}

static inline int64_t glean_w5_dot_i64(const int64_t *u, const int64_t *v, uint32_t len) {
    if (u == NULL || v == NULL || len > GLEAN_W5_LP_MAX_DIM) return 0;
    int64_t acc = 0;
    for (uint32_t i = 0U; i < len; ++i) {
        acc = glean_w5_i64_add(acc, glean_w5_i64_mul(u[i], v[i]));
    }
    return acc;
}

static inline int64_t glean_w5_dot_i32_i64(const int32_t *u, const int64_t *v, uint32_t len) {
    if (u == NULL || v == NULL || len > GLEAN_W5_LP_MAX_DIM) return 0;
    int64_t acc = 0;
    for (uint32_t i = 0U; i < len; ++i) {
        acc = glean_w5_i64_add(acc, glean_w5_i64_mul((int64_t)u[i], v[i]));
    }
    return acc;
}

static inline void glean_w5_lp_matvec(const GleanW5Lp16 *lp, const int64_t x[GLEAN_W5_LP_MAX_DIM],
                                      int64_t ax_out[GLEAN_W5_LP_MAX_DIM]) {
    if (lp == NULL || x == NULL || ax_out == NULL ||
        lp->m > GLEAN_W5_LP_MAX_DIM || lp->n > GLEAN_W5_LP_MAX_DIM) {
        return;
    }
    for (uint32_t i = 0U; i < GLEAN_W5_LP_MAX_DIM; ++i) ax_out[i] = 0;
    for (uint32_t i = 0U; i < lp->m; ++i) {
        int64_t row_sum = 0;
        for (uint32_t j = 0U; j < lp->n; ++j) {
            row_sum = glean_w5_i64_add(
                row_sum, glean_w5_i64_mul((int64_t)lp->a[glean_w5_lp_mat_idx(i, j)], x[j]));
        }
        ax_out[i] = row_sum;
    }
}

static inline void glean_w5_lp_mattvec(const GleanW5Lp16 *lp, const int64_t y[GLEAN_W5_LP_MAX_DIM],
                                       int64_t aty_out[GLEAN_W5_LP_MAX_DIM]) {
    if (lp == NULL || y == NULL || aty_out == NULL ||
        lp->m > GLEAN_W5_LP_MAX_DIM || lp->n > GLEAN_W5_LP_MAX_DIM) {
        return;
    }
    for (uint32_t j = 0U; j < GLEAN_W5_LP_MAX_DIM; ++j) aty_out[j] = 0;
    for (uint32_t j = 0U; j < lp->n; ++j) {
        int64_t col_sum = 0;
        for (uint32_t i = 0U; i < lp->m; ++i) {
            col_sum = glean_w5_i64_add(
                col_sum, glean_w5_i64_mul((int64_t)lp->a[glean_w5_lp_mat_idx(i, j)], y[i]));
        }
        aty_out[j] = col_sum;
    }
}

static inline GleanW5DualityCert glean_w5_certify_lp_duality(
    const GleanW5Lp16 *lp,
    const int64_t x[GLEAN_W5_LP_MAX_DIM],
    const int64_t y[GLEAN_W5_LP_MAX_DIM]) {
    GleanW5DualityCert cert;
    cert.primal_obj = 0; cert.dual_obj = 0; cert.duality_gap = 0;
    cert.primal_slack_dot = 0; cert.dual_slack_dot = 0;
    cert.adjoint_lhs = 0; cert.adjoint_rhs = 0;
    cert.cert_flags = 0U; cert.reserved = 0U;

    if (!glean_w5_lp_valid_dims_and_bounds(lp) ||
        !glean_w5_vec_in_bounds(x, lp->n, (int64_t)GLEAN_W5_LP_MAX_ABS_VAL) ||
        !glean_w5_vec_in_bounds(y, lp->m, (int64_t)GLEAN_W5_LP_MAX_ABS_VAL)) {
        return cert;
    }
    int64_t ax[GLEAN_W5_LP_MAX_DIM], aty[GLEAN_W5_LP_MAX_DIM];
    int64_t sp[GLEAN_W5_LP_MAX_DIM], sd[GLEAN_W5_LP_MAX_DIM];
    for (uint32_t i = 0U; i < GLEAN_W5_LP_MAX_DIM; ++i) {
        ax[i] = 0; aty[i] = 0; sp[i] = 0; sd[i] = 0;
    }
    glean_w5_lp_matvec(lp, x, ax);
    glean_w5_lp_mattvec(lp, y, aty);

    uint32_t p_bad = 0U;
    for (uint32_t j = 0U; j < lp->n; ++j) p_bad |= glean_w5_ct_is_neg64(x[j]);
    for (uint32_t i = 0U; i < lp->m; ++i) {
        sp[i] = glean_w5_i64_sub((int64_t)lp->b[i], ax[i]);
        p_bad |= glean_w5_ct_is_neg64(sp[i]);
    }
    uint32_t p_feas = glean_w5_ct_is_zero32(p_bad);

    uint32_t d_bad = 0U;
    for (uint32_t i = 0U; i < lp->m; ++i) d_bad |= glean_w5_ct_is_neg64(y[i]);
    for (uint32_t j = 0U; j < lp->n; ++j) {
        sd[j] = glean_w5_i64_sub(aty[j], (int64_t)lp->c[j]);
        d_bad |= glean_w5_ct_is_neg64(sd[j]);
    }
    uint32_t d_feas = glean_w5_ct_is_zero32(d_bad);

    cert.primal_obj       = glean_w5_dot_i32_i64(lp->c, x, lp->n);
    cert.dual_obj         = glean_w5_dot_i32_i64(lp->b, y, lp->m);
    cert.duality_gap      = glean_w5_i64_sub(cert.dual_obj, cert.primal_obj);
    cert.primal_slack_dot = glean_w5_dot_i64(y, sp, lp->m);
    cert.dual_slack_dot   = glean_w5_dot_i64(x, sd, lp->n);
    cert.adjoint_lhs      = glean_w5_dot_i64(y, ax, lp->m);
    cert.adjoint_rhs      = glean_w5_dot_i64(aty, x, lp->n);

    uint32_t adj_ok = (cert.adjoint_lhs == cert.adjoint_rhs) ? 1U : 0U;
    uint32_t decomp_ok = (cert.duality_gap ==
                          glean_w5_i64_add(cert.primal_slack_dot, cert.dual_slack_dot)) ? 1U : 0U;
    uint32_t weak_ok = (p_feas != 0U && d_feas != 0U &&
                        cert.primal_slack_dot >= 0 && cert.dual_slack_dot >= 0 &&
                        cert.duality_gap >= 0 && cert.primal_obj <= cert.dual_obj) ? 1U : 0U;

    uint64_t cs_nz = 0ULL;
    for (uint32_t i = 0U; i < lp->m; ++i) cs_nz |= (uint64_t)glean_w5_i64_mul(y[i], sp[i]);
    for (uint32_t j = 0U; j < lp->n; ++j) cs_nz |= (uint64_t)glean_w5_i64_mul(x[j], sd[j]);
    uint32_t cs_ok = glean_w5_ct_is_zero64(cs_nz);
    uint32_t opt_ok = (weak_ok != 0U && adj_ok != 0U && decomp_ok != 0U &&
                       cs_ok != 0U && cert.duality_gap == 0 &&
                       cert.primal_obj == cert.dual_obj) ? 1U : 0U;

    uint32_t flags = 0U;
    if (p_feas != 0U) flags |= GLEAN_W5_LP_PRIMAL_FEAS;
    if (d_feas != 0U) flags |= GLEAN_W5_LP_DUAL_FEAS;
    if (adj_ok != 0U) flags |= GLEAN_W5_LP_ADJOINT_OK;
    if (decomp_ok != 0U) flags |= GLEAN_W5_LP_GAP_DECOMP_OK;
    if (weak_ok != 0U) flags |= GLEAN_W5_LP_WEAK_DUAL_OK;
    if (cs_ok != 0U) flags |= GLEAN_W5_LP_COMP_SLACK_OK;
    if (opt_ok != 0U) flags |= GLEAN_W5_LP_GLOBAL_OPT_OK;
    cert.cert_flags = flags;
    return cert;
}

static inline bool glean_w5_certify_optimal_pair(const GleanW5Lp16 *lp,
                                                 const int64_t x[GLEAN_W5_LP_MAX_DIM],
                                                 const int64_t y[GLEAN_W5_LP_MAX_DIM],
                                                 GleanW5DualityCert *out) {
    GleanW5DualityCert cert = glean_w5_certify_lp_duality(lp, x, y);
    if (out != NULL) *out = cert;
    return (cert.cert_flags & GLEAN_W5_LP_GLOBAL_OPT_OK) != 0U;
}

static inline bool glean_w5_certify_farkas_ineq(const GleanW5Lp16 *lp,
                                                const int64_t y[GLEAN_W5_LP_MAX_DIM],
                                                GleanW5FarkasCert *out) {
    GleanW5FarkasCert fc;
    fc.by_dot = 0; fc.y_sum = 0; fc.cert_flags = 0U; fc.pos_support_mask = 0U; fc.reserved = 0ULL;
    if (!glean_w5_lp_valid_dims_and_bounds(lp) ||
        !glean_w5_vec_in_bounds(y, lp->m, (int64_t)GLEAN_W5_LP_MAX_ABS_VAL)) {
        if (out != NULL) *out = fc;
        return false;
    }
    int64_t aty[GLEAN_W5_LP_MAX_DIM];
    for (uint32_t j = 0U; j < GLEAN_W5_LP_MAX_DIM; ++j) aty[j] = 0;
    glean_w5_lp_mattvec(lp, y, aty);

    uint32_t bad_y = 0U;
    uint32_t pos_mask = 0U;
    int64_t y_sum = 0;
    for (uint32_t i = 0U; i < lp->m; ++i) {
        bad_y |= glean_w5_ct_is_neg64(y[i]);
        y_sum = glean_w5_i64_add(y_sum, y[i]);
        if (y[i] > 0) pos_mask |= (1U << i);
    }
    uint32_t bad_aty = 0U;
    for (uint32_t j = 0U; j < lp->n; ++j) bad_aty |= glean_w5_ct_is_neg64(aty[j]);
    int64_t by_dot = glean_w5_dot_i32_i64(lp->b, y, lp->m);
    fc.by_dot = by_dot;
    fc.y_sum = y_sum;
    fc.pos_support_mask = pos_mask;
    bool ok = (bad_y == 0U && bad_aty == 0U && by_dot < 0);
    if (ok) fc.cert_flags |= GLEAN_W5_FARKAS_INEQ_OK;
    if (out != NULL) *out = fc;
    return ok;
}

static inline bool glean_w5_certify_farkas_eq(const GleanW5Lp16 *lp,
                                              const int64_t y[GLEAN_W5_LP_MAX_DIM],
                                              GleanW5FarkasCert *out) {
    GleanW5FarkasCert fc;
    fc.by_dot = 0; fc.y_sum = 0; fc.cert_flags = 0U; fc.pos_support_mask = 0U; fc.reserved = 0ULL;
    if (!glean_w5_lp_valid_dims_and_bounds(lp) ||
        !glean_w5_vec_in_bounds(y, lp->m, (int64_t)GLEAN_W5_LP_MAX_ABS_VAL)) {
        if (out != NULL) *out = fc;
        return false;
    }
    int64_t aty[GLEAN_W5_LP_MAX_DIM];
    for (uint32_t j = 0U; j < GLEAN_W5_LP_MAX_DIM; ++j) aty[j] = 0;
    glean_w5_lp_mattvec(lp, y, aty);

    uint32_t bad_aty = 0U;
    for (uint32_t j = 0U; j < lp->n; ++j) bad_aty |= glean_w5_ct_is_neg64(aty[j]);
    int64_t y_sum = 0;
    uint32_t pos_mask = 0U;
    for (uint32_t i = 0U; i < lp->m; ++i) {
        y_sum = glean_w5_i64_add(y_sum, y[i]);
        if (y[i] > 0) pos_mask |= (1U << i);
    }
    int64_t by_dot = glean_w5_dot_i32_i64(lp->b, y, lp->m);
    fc.by_dot = by_dot;
    fc.y_sum = y_sum;
    fc.pos_support_mask = pos_mask;
    bool ok = (bad_aty == 0U && by_dot < 0);
    if (ok) fc.cert_flags |= GLEAN_W5_FARKAS_EQ_OK;
    if (out != NULL) *out = fc;
    return ok;
}

static inline bool glean_w5_certify_gordan(const GleanW5Lp16 *lp,
                                           const int64_t y[GLEAN_W5_LP_MAX_DIM],
                                           GleanW5FarkasCert *out) {
    GleanW5FarkasCert fc;
    fc.by_dot = 0; fc.y_sum = 0; fc.cert_flags = 0U; fc.pos_support_mask = 0U; fc.reserved = 0ULL;
    if (!glean_w5_lp_valid_dims_and_bounds(lp) ||
        !glean_w5_vec_in_bounds(y, lp->m, (int64_t)GLEAN_W5_LP_MAX_ABS_VAL)) {
        if (out != NULL) *out = fc;
        return false;
    }
    int64_t aty[GLEAN_W5_LP_MAX_DIM];
    for (uint32_t j = 0U; j < GLEAN_W5_LP_MAX_DIM; ++j) aty[j] = 0;
    glean_w5_lp_mattvec(lp, y, aty);

    uint32_t bad_y = 0U;
    uint32_t pos_mask = 0U;
    int64_t y_sum = 0;
    for (uint32_t i = 0U; i < lp->m; ++i) {
        bad_y |= glean_w5_ct_is_neg64(y[i]);
        y_sum = glean_w5_i64_add(y_sum, y[i]);
        if (y[i] > 0) pos_mask |= (1U << i);
    }
    uint64_t aty_nz = 0ULL;
    for (uint32_t j = 0U; j < lp->n; ++j) aty_nz |= (uint64_t)aty[j];
    fc.by_dot = glean_w5_dot_i32_i64(lp->b, y, lp->m);
    fc.y_sum = y_sum;
    fc.pos_support_mask = pos_mask;
    bool ok = (bad_y == 0U && aty_nz == 0ULL && pos_mask != 0U);
    if (ok) fc.cert_flags |= GLEAN_W5_GORDAN_OK;
    if (out != NULL) *out = fc;
    return ok;
}

static inline bool glean_w5_certify_fourier_motzkin_2var(const int64_t a0[GLEAN_W5_LP_MAX_DIM],
                                                         const int64_t a1[GLEAN_W5_LP_MAX_DIM],
                                                         const int64_t b[GLEAN_W5_LP_MAX_DIM],
                                                         uint32_t m,
                                                         GleanW5Fm2Cert *out) {
    GleanW5Fm2Cert fm;
    fm.upper_p = 0; fm.upper_rhs = 0; fm.lower_q = 0; fm.lower_rhs = 0;
    fm.contra_val = 0; fm.fm_infeasible = 0U; fm.has_upper = 0U;
    fm.has_lower = 0U; fm.elim_pairs = 0U; fm.pad0 = 0ULL;
    if (a0 == NULL || a1 == NULL || b == NULL || m == 0U || m > GLEAN_W5_LP_MAX_DIM ||
        !glean_w5_vec_in_bounds(a0, m, (int64_t)GLEAN_W5_FM_MAX_ABS_VAL) ||
        !glean_w5_vec_in_bounds(a1, m, (int64_t)GLEAN_W5_FM_MAX_ABS_VAL) ||
        !glean_w5_vec_in_bounds(b, m, (int64_t)GLEAN_W5_FM_MAX_ABS_VAL)) {
        if (out != NULL) *out = fm;
        return false;
    }
    for (uint32_t i = 0U; i < m; ++i) {
        if (a0[i] != 0) continue;
        int64_t ck = a1[i];
        int64_t rk = b[i];
        if (ck == 0) {
            if (rk < 0) { fm.contra_val = rk; fm.fm_infeasible = 1U; }
        } else if (ck > 0) {
            if (fm.has_upper == 0U ||
                glean_w5_i64_mul(rk, fm.upper_p) < glean_w5_i64_mul(fm.upper_rhs, ck)) {
                fm.upper_p = ck; fm.upper_rhs = rk; fm.has_upper = 1U;
            }
        } else {
            if (fm.has_lower == 0U ||
                glean_w5_i64_mul(rk, fm.lower_q) > glean_w5_i64_mul(fm.lower_rhs, ck)) {
                fm.lower_q = ck; fm.lower_rhs = rk; fm.has_lower = 1U;
            }
        }
    }
    for (uint32_t ip = 0U; ip < m; ++ip) {
        if (a0[ip] <= 0) continue;
        for (uint32_t ineg = 0U; ineg < m; ++ineg) {
            if (a0[ineg] >= 0) continue;
            int64_t m_pos = glean_w5_i64_sub(0, a0[ineg]);
            int64_t m_neg = a0[ip];
            int64_t ck = glean_w5_i64_add(glean_w5_i64_mul(m_pos, a1[ip]),
                                          glean_w5_i64_mul(m_neg, a1[ineg]));
            int64_t rk = glean_w5_i64_add(glean_w5_i64_mul(m_pos, b[ip]),
                                          glean_w5_i64_mul(m_neg, b[ineg]));
            fm.elim_pairs += 1U;
            if (ck == 0) {
                if (rk < 0) { fm.contra_val = rk; fm.fm_infeasible = 1U; }
            } else if (ck > 0) {
                if (fm.has_upper == 0U ||
                    glean_w5_i64_mul(rk, fm.upper_p) < glean_w5_i64_mul(fm.upper_rhs, ck)) {
                    fm.upper_p = ck; fm.upper_rhs = rk; fm.has_upper = 1U;
                }
            } else {
                if (fm.has_lower == 0U ||
                    glean_w5_i64_mul(rk, fm.lower_q) > glean_w5_i64_mul(fm.lower_rhs, ck)) {
                    fm.lower_q = ck; fm.lower_rhs = rk; fm.has_lower = 1U;
                }
            }
        }
    }
    if (fm.fm_infeasible == 0U && fm.has_upper != 0U && fm.has_lower != 0U) {
        int64_t neg_q = glean_w5_i64_sub(0, fm.lower_q);
        int64_t contra = glean_w5_i64_add(glean_w5_i64_mul(neg_q, fm.upper_rhs),
                                          glean_w5_i64_mul(fm.upper_p, fm.lower_rhs));
        fm.contra_val = contra;
        if (contra < 0) fm.fm_infeasible = 1U;
    }
    if (out != NULL) *out = fm;
    return true;
}

/* ============================================================================
 * 4. 16 KiB L1d State Table & Joint W5-03 x W5-08 Glean Reversible Pass Bridge
 * ============================================================================ */

typedef struct {
    uint64_t pass_digest;
    uint64_t spectrum_sig;
    int64_t  lp_primal_obj;
    int64_t  lp_duality_gap;
    uint32_t reversible_ok;
    uint32_t spectrum_ok;
    uint32_t lp_opt_ok;
    uint32_t all_ok;
    uint64_t tag_lo;
    uint64_t tag_hi;
} GleanW5PassBridgeCert;
GLEAN_W5_STATIC_ASSERT(sizeof(GleanW5PassBridgeCert) == 64U,
                       "GleanW5PassBridgeCert must be 64 B POD");

static inline void glean_w5_l1d_reset(GleanW5L1dStateTable16K *tbl) {
    if (tbl == NULL) return;
    for (uint32_t i = 0U; i < GLEAN_W5_L1D_SLOTS; ++i) {
        tbl->slots[i].digest         = 0ULL;
        tbl->slots[i].spectrum_sig   = 0ULL;
        tbl->slots[i].lp_primal_obj  = 0;
        tbl->slots[i].lp_duality_gap = 0;
        tbl->slots[i].soliton_mass   = 0U;
        tbl->slots[i].soliton_count  = 0U;
        tbl->slots[i].lp_flags       = 0U;
        tbl->slots[i].bridge_flags   = 0U;
        tbl->slots[i].tag_lo         = 0ULL;
        tbl->slots[i].tag_hi         = 0ULL;
    }
}

static inline bool glean_w5_pass_bridge_certify(GleanW5L1dStateTable16K *tbl,
                                                uint32_t slot_idx,
                                                GleanW5Tape128 tape0,
                                                const GleanW5DualityCert *dc,
                                                GleanW5PassBridgeCert *out) {
    if (tbl == NULL || dc == NULL || out == NULL) return false;
    GleanW5Step128Res fwd = glean_w5_bbs_step128(tape0);
    GleanW5Step128Res bwd = glean_w5_bbs_inv128(fwd.out_tape);
    GleanW5Spectrum16 sp0 = glean_w5_spectrum_energy128(tape0);
    GleanW5Spectrum16 sp1 = glean_w5_spectrum_energy128(fwd.out_tape);

    uint32_t rev_ok  = (fwd.final_carrier == 0U && bwd.final_carrier == 0U &&
                        glean_w5_tape128_eq(bwd.out_tape, tape0) == 1U) ? 1U : 0U;
    uint32_t spec_ok = glean_w5_spectrum_eq(&sp0, &sp1);
    uint32_t lp_ok   = ((dc->cert_flags & GLEAN_W5_LP_GLOBAL_OPT_OK) != 0U) ? 1U : 0U;
    uint32_t all_ok  = rev_ok & spec_ok & lp_ok;

    uint64_t sp_sig = glean_w5_spectrum_digest64(&sp0);
    uint64_t dig = glean_w5_splitmix64(sp_sig ^ fwd.out_tape.lo ^ fwd.out_tape.hi ^
                                       (uint64_t)dc->primal_obj ^ ((uint64_t)all_ok << 32U));

    GleanW5L1dSlot64 *slot = &tbl->slots[slot_idx & GLEAN_W5_L1D_SLOT_MASK];
    slot->digest         ^= dig;
    slot->spectrum_sig    = sp_sig;
    slot->lp_primal_obj   = dc->primal_obj;
    slot->lp_duality_gap  = dc->duality_gap;
    slot->soliton_mass    = sp0.total_mass;
    slot->soliton_count   = sp0.count;
    slot->lp_flags       |= dc->cert_flags;
    slot->bridge_flags   |= (rev_ok | (spec_ok << 1U) | (lp_ok << 2U));
    slot->tag_lo          = glean_w5_splitmix64(slot->digest ^ sp_sig);
    slot->tag_hi          = glean_w5_splitmix64(slot->tag_lo ^ (uint64_t)slot->bridge_flags);

    out->pass_digest    = dig;
    out->spectrum_sig   = sp_sig;
    out->lp_primal_obj  = dc->primal_obj;
    out->lp_duality_gap = dc->duality_gap;
    out->reversible_ok  = rev_ok;
    out->spectrum_ok    = spec_ok;
    out->lp_opt_ok      = lp_ok;
    out->all_ok         = all_ok;
    out->tag_lo         = slot->tag_lo;
    out->tag_hi         = slot->tag_hi;
    return all_ok == 1U;
}

static inline uint64_t glean_w5_l1d_digest(const GleanW5L1dStateTable16K *tbl) {
    if (tbl == NULL) return 0ULL;
    uint64_t acc = UINT64_C(0x474C57355F4C3144);
    for (uint32_t i = 0U; i < GLEAN_W5_L1D_SLOTS; ++i) {
        acc = glean_w5_splitmix64(acc ^ tbl->slots[i].digest ^
                                  tbl->slots[i].tag_lo ^ tbl->slots[i].tag_hi);
    }
    return acc;
}

#endif /* GLEAN_AO_RWXS_W5_H */
