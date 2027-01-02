#define _POSIX_C_SOURCE 200809L
/*
 * test_glean_ao_rwxs_w5.c — Wave 5 (OmegaStar) Verification Harness for glean
 *
 * Verifies single-TU coexistence of W3 + W4 + W5 headers and validates:
 *   - W5-03: Ultradiscrete KdV Box-Ball Solitons, Exact Time-Reversal R o T o R = T^-1,
 *            Yang-Baxter R-Matrix Involution/Braid, Young-Diagram Spectrum Conservation
 *            (Carrier Energy E_k == 10-Pair Elimination), 2-Soliton & 3-Soliton Scattering
 *   - W5-08: Exact Integer Farkas Lemma (Ineq/Eq/Gordan), Complementary Slackness
 *            Global Optimality & Division-Free Fourier-Motzkin 2-Variable Elimination
 *   - Joint W5-03 x W5-08 Glean Pass Bridge + 128 B N5 XOR WAL + 16 KiB L1d State Table
 *
 * Pure-Softspace: 0 LUTs, 0 FMA, 0 libm, 0 heap, 0 div/mod, <= 4 KiB stack/fn,
 * 0 B hot disk, bidirectional fail-closed HWM1-64 + 8/8 destructive NCs.
 */

#include <inttypes.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

/* Prove clean single-TU coexistence across Wave 3, Wave 4, and Wave 5 headers */
#include "glean_ao_rwxs_w3.h"
#include "glean_ao_rwxs_w4.h"
#include "glean_ao_rwxs_w5.h"

#define GLEAN_W5_TASKS 1024U

static GleanW5L1dStateTable16K g_glean_w5_l1d_tbl;

static uint64_t read_proc_write_bytes(void) {
    FILE *fp = fopen("/proc/self/io", "r");
    if (!fp) return 0ULL;
    char line[128];
    uint64_t wb = 0ULL;
    while (fgets(line, (int)sizeof(line), fp) != NULL) {
        if (strncmp(line, "write_bytes:", 12U) == 0) {
            wb = (uint64_t)strtoull(line + 12U, NULL, 10);
            break;
        }
    }
    fclose(fp);
    return wb;
}

static uint64_t now_mono_ns(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return ((uint64_t)ts.tv_sec * UINT64_C(1000000000)) + (uint64_t)ts.tv_nsec;
}

static inline uint64_t rng_next(uint64_t *st) {
    *st += UINT64_C(0x9E3779B97F4A7C15);
    return glean_w5_splitmix64(*st);
}

typedef struct {
    uint32_t w503_ok;
    uint32_t w508_ok;
    uint32_t bridge_ok;
    uint64_t digest64;
} GleanW5TestStats;

static __attribute__((noinline)) void run_w503_task(uint32_t tid,
                                                    uint64_t *rng,
                                                    GleanW5Tape128 *tape_out,
                                                    GleanW5TestStats *st) {
    /* 1. Random 64-cell tape with sufficient zero tail (low 24 bits populated) */
    uint64_t t64 = rng_next(rng) & UINT64_C(0x0000000000FFFFFF);
    GleanW5Step64Res s1 = glean_w5_bbs_step64(t64);
    GleanW5Step64Res r1 = glean_w5_bbs_inv64(s1.out_tape);
    bool rev64_ok = (s1.final_carrier == 0U) && (r1.final_carrier == 0U) &&
                    (r1.out_tape == t64) &&
                    (glean_w5_popcount64(s1.out_tape) == glean_w5_popcount64(t64));

    /* Capacity-C commutativity T_a(T_b(w)) == T_b(T_a(w)) on 64-cell tape */
    uint32_t ca = 1U + (tid & 3U);
    uint32_t cb = 2U + ((tid >> 2U) & 3U);
    GleanW5Step64Res ab = glean_w5_bbs_step_cap64(glean_w5_bbs_step_cap64(t64, cb).out_tape, ca);
    GleanW5Step64Res ba = glean_w5_bbs_step_cap64(glean_w5_bbs_step_cap64(t64, ca).out_tape, cb);
    bool comm_ok = (ab.out_tape == ba.out_tape) && (ab.final_carrier == 0U) && (ba.final_carrier == 0U);

    /* 2. Combinatorial Yang-Baxter R-matrix involution R^2 == id & mass conservation */
    uint32_t cap1 = 2U + (tid & 3U);
    uint32_t cap2 = 1U + ((tid >> 3U) & 3U);
    uint32_t c1 = (uint32_t)(rng_next(rng) & 7U);
    if (c1 > cap1) c1 = cap1;
    uint32_t c2 = (uint32_t)(rng_next(rng) & 7U);
    if (c2 > cap2) c2 = cap2;
    GleanW5RMatrixOut rm1 = glean_w5_r_matrix(cap1, cap2, c1, c2);
    GleanW5RMatrixOut rm2 = glean_w5_r_matrix(cap2, cap1, rm1.d2, rm1.d1);
    bool ybe_ok = ((rm1.d1 + rm1.d2) == (c1 + c2)) && (rm2.d2 == c1) && (rm2.d1 == c2);

    /* 3. 128-cell tape spectrum parity (Carrier E_k == 10-pair elimination) + invariance */
    GleanW5Tape128 tape;
    tape.lo = t64;
    tape.hi = 0ULL;
    GleanW5Step128Res st128 = glean_w5_bbs_step128(tape);
    GleanW5Spectrum16 sp_e0 = glean_w5_spectrum_energy128(tape);
    GleanW5Spectrum16 sp_g0 = glean_w5_spectrum_10elim128(tape);
    GleanW5Spectrum16 sp_e1 = glean_w5_spectrum_energy128(st128.out_tape);
    bool spec_ok = (st128.final_carrier == 0U) &&
                   (glean_w5_spectrum_eq(&sp_e0, &sp_g0) == 1U) &&
                   (glean_w5_spectrum_eq(&sp_e0, &sp_e1) == 1U);

    /* 4. Exact 2-soliton and 3-soliton elastic phase-shift verification */
    uint32_t L2 = 1U + (tid & 1U);
    uint32_t L1 = L2 + 2U + ((tid >> 1U) & 1U);
    bool sc2_ok = glean_w5_verify_two_soliton_collision(2U, L1, L1 + 1U, L2, 6U);
    bool sc3_ok = glean_w5_verify_three_soliton_collision(4U, 2U, 1U, 4U, 2U, 10U);

    if (rev64_ok && comm_ok && ybe_ok && spec_ok && sc2_ok && sc3_ok) {
        st->w503_ok += 1U;
    }
    *tape_out = tape;
    st->digest64 ^= glean_w5_rotl64(s1.out_tape ^ glean_w5_spectrum_digest64(&sp_e0) ^
                                    ((uint64_t)rm1.d1 << 32U),
                                    tid & 63U);
}

static __attribute__((noinline)) void run_w508_task(uint32_t tid,
                                                    uint64_t *rng,
                                                    GleanW5DualityCert *dc_out,
                                                    GleanW5TestStats *st) {
    GleanW5Lp16 lp;
    glean_w5_lp_init(&lp, 3U, 3U);
    glean_w5_lp_set_a(&lp, 0U, 0U, 3); glean_w5_lp_set_a(&lp, 0U, 1U, 1); glean_w5_lp_set_a(&lp, 0U, 2U, 0);
    glean_w5_lp_set_a(&lp, 1U, 0U, 1); glean_w5_lp_set_a(&lp, 1U, 1U, 3); glean_w5_lp_set_a(&lp, 1U, 2U, 1);
    glean_w5_lp_set_a(&lp, 2U, 0U, 0); glean_w5_lp_set_a(&lp, 2U, 1U, 1); glean_w5_lp_set_a(&lp, 2U, 2U, 2);

    int64_t x[GLEAN_W5_LP_MAX_DIM], y[GLEAN_W5_LP_MAX_DIM];
    for (uint32_t i = 0U; i < GLEAN_W5_LP_MAX_DIM; ++i) { x[i] = 0; y[i] = 0; }
    x[0] = 1 + (int64_t)(rng_next(rng) & 7U);
    x[1] = 1 + (int64_t)(rng_next(rng) & 7U);
    x[2] = 0;
    y[0] = 1 + (int64_t)(rng_next(rng) & 7U);
    y[1] = 1 + (int64_t)(rng_next(rng) & 7U);
    y[2] = 0;

    int64_t ax[GLEAN_W5_LP_MAX_DIM], aty[GLEAN_W5_LP_MAX_DIM];
    glean_w5_lp_matvec(&lp, x, ax);
    glean_w5_lp_mattvec(&lp, y, aty);

    glean_w5_lp_set_b(&lp, 0U, (int32_t)ax[0]);
    glean_w5_lp_set_b(&lp, 1U, (int32_t)ax[1]);
    glean_w5_lp_set_b(&lp, 2U, (int32_t)(ax[2] + 4));
    glean_w5_lp_set_c(&lp, 0U, (int32_t)aty[0]);
    glean_w5_lp_set_c(&lp, 1U, (int32_t)aty[1]);
    glean_w5_lp_set_c(&lp, 2U, (int32_t)(aty[2] - 1));

    bool opt_ok = glean_w5_certify_optimal_pair(&lp, x, y, dc_out);

    /* Farkas inequality & equality + Gordan checks */
    GleanW5Lp16 inf_lp;
    glean_w5_lp_init(&inf_lp, 2U, 2U);
    glean_w5_lp_set_a(&inf_lp, 0U, 0U, 2); glean_w5_lp_set_a(&inf_lp, 0U, 1U, 1);
    glean_w5_lp_set_a(&inf_lp, 1U, 0U, -2); glean_w5_lp_set_a(&inf_lp, 1U, 1U, -1);
    glean_w5_lp_set_b(&inf_lp, 0U, 3);
    glean_w5_lp_set_b(&inf_lp, 1U, -5 - (int32_t)(tid & 3U));
    int64_t fy[GLEAN_W5_LP_MAX_DIM];
    for (uint32_t i = 0U; i < GLEAN_W5_LP_MAX_DIM; ++i) fy[i] = 0;
    fy[0] = 1; fy[1] = 1; /* A^T y = [0, 0] >= 0, b^T y = -2 - (tid&3) < 0 */
    GleanW5FarkasCert fc_ineq, fc_gord;
    bool fk_ok = glean_w5_certify_farkas_ineq(&inf_lp, fy, &fc_ineq) &&
                 glean_w5_certify_gordan(&inf_lp, fy, &fc_gord);

    /* Fourier-Motzkin 2-var feasible check */
    int64_t a0[GLEAN_W5_LP_MAX_DIM], a1[GLEAN_W5_LP_MAX_DIM], fb[GLEAN_W5_LP_MAX_DIM];
    for (uint32_t i = 0U; i < GLEAN_W5_LP_MAX_DIM; ++i) { a0[i] = 0; a1[i] = 0; fb[i] = 0; }
    a0[0] = 1;  a1[0] = 1;  fb[0] = 8;
    a0[1] = -1; a1[1] = 1;  fb[1] = 4;
    a0[2] = 0;  a1[2] = -1; fb[2] = 0;
    GleanW5Fm2Cert fm;
    bool fm_ok = glean_w5_certify_fourier_motzkin_2var(a0, a1, fb, 3U, &fm) && (fm.fm_infeasible == 0U);

    if (opt_ok && fk_ok && fm_ok) {
        st->w508_ok += 1U;
    }
    st->digest64 ^= glean_w5_rotl64((uint64_t)dc_out->primal_obj ^
                                    ((uint64_t)dc_out->cert_flags << 32U) ^
                                    (uint64_t)fc_ineq.by_dot,
                                    (tid + 19U) & 63U);
}

static __attribute__((noinline)) uint32_t run_negative_controls(void) {
    uint32_t nc = 0U;

    /* NC1 (W5-03): 1-bit tamper breaks BBS time-reversal R o T o R = T^-1 & spectrum conservation */
    uint64_t w0 = UINT64_C(0x000000000000073B);
    GleanW5Step64Res s1 = glean_w5_bbs_step64(w0);
    GleanW5Step64Res r_bad = glean_w5_bbs_inv64(s1.out_tape ^ 1ULL);
    GleanW5Tape128 t0 = { w0, 0ULL };
    GleanW5Tape128 t_bad = { s1.out_tape ^ 1ULL, 0ULL };
    GleanW5Spectrum16 sp0 = glean_w5_spectrum_energy128(t0);
    GleanW5Spectrum16 sp_bad = glean_w5_spectrum_energy128(t_bad);
    if ((r_bad.out_tape != w0) && (glean_w5_spectrum_eq(&sp0, &sp_bad) == 0U)) {
        nc |= (1U << 0U);
    }

    /* NC2 (W5-03): Invalid collision params (L1 <= L2, gap < L1, too few steps) fail closed */
    bool c_bad1 = glean_w5_verify_two_soliton_collision(0U, 2U, 4U, 2U, 5U); /* L1 == L2 */
    bool c_bad2 = glean_w5_verify_two_soliton_collision(0U, 4U, 2U, 2U, 5U); /* gap < L1 */
    bool c_bad3 = glean_w5_verify_two_soliton_collision(0U, 4U, 5U, 1U, 1U); /* not collided yet */
    bool c_bad4 = glean_w5_verify_three_soliton_collision(3U, 3U, 1U, 4U, 2U, 8U); /* L1 == L2 */
    if (!c_bad1 && !c_bad2 && !c_bad3 && !c_bad4) {
        nc |= (1U << 1U);
    }

    /* NC3 (W5-08): Primal-infeasible x, dual-infeasible y & broken CS all fail closed */
    GleanW5Lp16 lp;
    glean_w5_lp_init(&lp, 2U, 2U);
    glean_w5_lp_set_a(&lp, 0U, 0U, 1); glean_w5_lp_set_a(&lp, 0U, 1U, 1);
    glean_w5_lp_set_a(&lp, 1U, 0U, 1); glean_w5_lp_set_a(&lp, 1U, 1U, 0);
    glean_w5_lp_set_b(&lp, 0U, 4);     glean_w5_lp_set_b(&lp, 1U, 2);
    glean_w5_lp_set_c(&lp, 0U, 3);     glean_w5_lp_set_c(&lp, 1U, 2);
    int64_t x[GLEAN_W5_LP_MAX_DIM], y[GLEAN_W5_LP_MAX_DIM];
    for (uint32_t i = 0U; i < GLEAN_W5_LP_MAX_DIM; ++i) { x[i] = 0; y[i] = 0; }
    x[0] = -1; x[1] = 2; y[0] = 2; y[1] = 1;
    GleanW5DualityCert d_pneg = glean_w5_certify_lp_duality(&lp, x, y);
    x[0] = 2; x[1] = 2; y[0] = 1; y[1] = 0; /* A^T y = [1, 1] < c = [3, 2] */
    GleanW5DualityCert d_dinf = glean_w5_certify_lp_duality(&lp, x, y);
    x[0] = 1; x[1] = 1; y[0] = 2; y[1] = 1; /* feasible but gap > 0 */
    GleanW5DualityCert d_gap  = glean_w5_certify_lp_duality(&lp, x, y);
    if (((d_pneg.cert_flags & GLEAN_W5_LP_PRIMAL_FEAS) == 0U) &&
        ((d_dinf.cert_flags & GLEAN_W5_LP_DUAL_FEAS) == 0U) &&
        ((d_gap.cert_flags & GLEAN_W5_LP_GLOBAL_OPT_OK) == 0U)) {
        nc |= (1U << 2U);
    }

    /* NC4 (W5-08): Bogus Farkas witness (b^T y >= 0 or neg y) fails & infeasible FM2 detected */
    GleanW5FarkasCert fk;
    bool fk_bad1 = glean_w5_certify_farkas_ineq(&lp, y, &fk);
    y[0] = -1; y[1] = 0;
    bool fk_bad2 = glean_w5_certify_farkas_ineq(&lp, y, &fk);
    int64_t a0[GLEAN_W5_LP_MAX_DIM], a1[GLEAN_W5_LP_MAX_DIM], fb[GLEAN_W5_LP_MAX_DIM];
    for (uint32_t i = 0U; i < GLEAN_W5_LP_MAX_DIM; ++i) { a0[i] = 0; a1[i] = 0; fb[i] = 0; }
    a0[0] = 1;  a1[0] = 2;  fb[0] = 1;
    a0[1] = -1; a1[1] = -2; fb[1] = -4; /* sums to 0 <= -3 */
    GleanW5Fm2Cert fm;
    bool fm_ran = glean_w5_certify_fourier_motzkin_2var(a0, a1, fb, 2U, &fm);
    if (!fk_bad1 && !fk_bad2 && fm_ran && (fm.fm_infeasible == 1U) && (fm.contra_val < 0)) {
        nc |= (1U << 3U);
    }

    /* NC5 (N5 WAL): Exact XOR rollback holds & 1-bit delta corruption detected */
    GleanW5Wal128 wal0, wal, delta, delta_bad;
    for (uint32_t i = 0U; i < 16U; ++i) {
        wal0.words[i]  = glean_w5_splitmix64((uint64_t)i + 5ULL);
        delta.words[i] = glean_w5_splitmix64((uint64_t)i + 77ULL);
    }
    wal = wal0;
    glean_w5_n5_wal_apply(&wal, &delta);
    glean_w5_n5_wal_rollback(&wal, &delta);
    bool rb_ok = glean_w5_n5_wal_equal(&wal, &wal0);
    delta_bad = delta;
    delta_bad.words[3] ^= 1ULL;
    glean_w5_n5_wal_apply(&wal, &delta);
    glean_w5_n5_wal_rollback(&wal, &delta_bad);
    bool rb_tamper = !glean_w5_n5_wal_equal(&wal, &wal0);
    if (rb_ok && rb_tamper) {
        nc |= (1U << 4U);
    }

    /* NC6 (HWM1-64): 1-bit payload, MAC32, MAC64, wrong kind & replay all fail closed */
    GleanW5HwmState fst;
    glean_w5_hwm1_state_init(&fst);
    GleanW5Hwm64 f, bp, bm32, bm64;
    glean_w5_hwm1_seal_cmd(&f, 1U, 1ULL, 1ULL, 0xAAAAULL, 0xBBBBULL);
    bp   = f; bp.payload1 ^= 1ULL;
    bm32 = f; bm32.mac32  ^= 1U;
    bm64 = f; bm64.mac64  ^= 1ULL;
    uint32_t v0 = glean_w5_hwm1_verify(&fst, &bp,   GLEAN_W5_KIND_CMD,  GLEAN_W5_KEY0, GLEAN_W5_KEY1);
    uint32_t v1 = glean_w5_hwm1_verify(&fst, &bm32, GLEAN_W5_KIND_CMD,  GLEAN_W5_KEY0, GLEAN_W5_KEY1);
    uint32_t v2 = glean_w5_hwm1_verify(&fst, &bm64, GLEAN_W5_KIND_CMD,  GLEAN_W5_KEY0, GLEAN_W5_KEY1);
    uint32_t v3 = glean_w5_hwm1_verify(&fst, &f,    GLEAN_W5_KIND_RESP, GLEAN_W5_KEY0, GLEAN_W5_KEY1);
    uint32_t v4 = glean_w5_hwm1_verify(&fst, &f,    GLEAN_W5_KIND_CMD,  GLEAN_W5_KEY0, GLEAN_W5_KEY1);
    uint32_t v5 = glean_w5_hwm1_verify(&fst, &f,    GLEAN_W5_KIND_CMD,  GLEAN_W5_KEY0, GLEAN_W5_KEY1);
    if (v0 == 0U && v1 == 0U && v2 == 0U && v3 == 0U && v4 == 1U && v5 == 0U &&
        fst.accepted == 1ULL && fst.rejected == 5ULL) {
        nc |= (1U << 5U);
    }

    /* NC7 (Single-TU W3 + W4 + W5 Coexistence) */
    bool h_ok = false;
    uint64_t h_inv = glean_w3_hensel_inv64(UINT64_C(0x123456789ABCDEF1), &h_ok);
    uint64_t g_inv = glean_w4_gl_inv(UINT64_C(0x123456789ABCDEF1));
    GleanW5RMatrixOut rm = glean_w5_r_matrix(4U, 2U, 3U, 1U);
    if (h_ok && ((h_inv * UINT64_C(0x123456789ABCDEF1)) == 1ULL) &&
        (glean_w4_gl_mul(g_inv, UINT64_C(0x123456789ABCDEF1)) == 1ULL) &&
        ((rm.d1 + rm.d2) == 4U)) {
        nc |= (1U << 6U);
    }

    /* NC8 (Joint Bridge Fail-Closed): Overflowing carrier tape (all 1s) fails reversibility */
    GleanW5Tape128 full_tape = { ~0ULL, ~0ULL };
    GleanW5DualityCert empty_dc;
    GleanW5PassBridgeCert bc;
    memset(&empty_dc, 0, sizeof(empty_dc));
    memset(&bc, 0, sizeof(bc));
    bool b_bad = glean_w5_pass_bridge_certify(&g_glean_w5_l1d_tbl, 0U, full_tape, &empty_dc, &bc);
    if (!b_bad && bc.reversible_ok == 0U && bc.lp_opt_ok == 0U && bc.all_ok == 0U) {
        nc |= (1U << 7U);
    }

    return nc;
}

int main(void) {
    GleanW5HwmState rx, tx;
    glean_w5_hwm1_state_init(&rx);
    glean_w5_hwm1_state_init(&tx);

    GleanW5Hwm64 cmd;
    glean_w5_hwm1_seal_cmd(&cmd, 0x05U, 1ULL, 1ULL, (uint64_t)GLEAN_W5_TASKS, 0ULL);
    uint32_t in_ok = glean_w5_hwm1_verify(&rx, &cmd, GLEAN_W5_KIND_CMD,
                                          GLEAN_W5_KEY0, GLEAN_W5_KEY1);
    if (in_ok == 0U) {
        fprintf(stderr, "FATAL: inbound HWM1-64 failed\n");
        return 1;
    }

    glean_w5_l1d_reset(&g_glean_w5_l1d_tbl);
    GleanW5TestStats st;
    memset(&st, 0, sizeof(st));

    uint64_t wb0 = read_proc_write_bytes();
    uint64_t t0  = now_mono_ns();
    for (uint32_t tid = 0U; tid < GLEAN_W5_TASKS; ++tid) {
        uint64_t rng = UINT64_C(0x474C45414E573503) ^ ((uint64_t)tid * UINT64_C(0x9E3779B97F4A7C15));
        GleanW5Tape128 tape;
        GleanW5DualityCert dc;
        run_w503_task(tid, &rng, &tape, &st);
        run_w508_task(tid, &rng, &dc, &st);

        GleanW5PassBridgeCert bc;
        if (glean_w5_pass_bridge_certify(&g_glean_w5_l1d_tbl, tid, tape, &dc, &bc)) {
            st.bridge_ok += 1U;
        }
        st.digest64 ^= glean_w5_rotl64(bc.pass_digest, (tid + 9U) & 63U);
    }
    st.digest64 ^= glean_w5_l1d_digest(&g_glean_w5_l1d_tbl);

    uint32_t nc_mask = run_negative_controls();
    uint64_t t1  = now_mono_ns();
    uint64_t wb1 = read_proc_write_bytes();
    uint64_t hot_disk = (wb1 >= wb0) ? (wb1 - wb0) : 0ULL;

    GleanW5Hwm64 resp;
    glean_w5_hwm1_seal_resp(&resp, nc_mask, 1ULL, 2ULL, st.digest64, hot_disk);
    uint32_t out_ok = glean_w5_hwm1_verify(&tx, &resp, GLEAN_W5_KIND_RESP,
                                           GLEAN_W5_KEY0, GLEAN_W5_KEY1);
    uint32_t hwm1_bidir = (in_ok == 1U && out_ok == 1U) ? 1U : 0U;

    uint32_t passed = (st.w503_ok == GLEAN_W5_TASKS &&
                       st.w508_ok == GLEAN_W5_TASKS &&
                       st.bridge_ok == GLEAN_W5_TASKS &&
                       nc_mask == 0xFFU &&
                       hwm1_bidir == 1U &&
                       hot_disk == 0ULL) ? 1U : 0U;

    printf("GLEAN_AO_RWXS_W5_PASSED=%u TASKS=%u\n", passed, GLEAN_W5_TASKS);
    printf("GATES w503=%u w508=%u bridge=%u HWM1_BIDIR_OK=%u nc_mask=0x%x NC_PASSED=%u/8\n",
           st.w503_ok, st.w508_ok, st.bridge_ok, hwm1_bidir, nc_mask,
           glean_w5_popcount8(nc_mask));
    printf("HOT_DISK_BYTES=%" PRIu64 " DIGEST64=0x%016" PRIx64 " HWM1_RESP_MAC=%08x:%016" PRIx64 "\n",
           hot_disk, st.digest64, resp.mac32, resp.mac64);
    printf("TIMING_HOT_NS=%" PRIu64 "\n", (t1 - t0));

    return passed ? 0 : 2;
}
