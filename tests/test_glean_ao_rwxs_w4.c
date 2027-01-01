#define _POSIX_C_SOURCE 200809L
/*
 * test_glean_ao_rwxs_w4.c — Wave 4 Verification Harness for glean
 *
 * Verifies single-TU coexistence with glean_ao_rwxs_w3.h and validates:
 *   - W4-05: Finite Poincare cycle reduction, O(log T) horizon jump & Birkhoff invariance
 *   - W4-09: GF(2) 64-bit & Goldilocks F_p Berlekamp-Massey minimal wave-law synthesis
 *   - Joint W4-05 x W4-09 orbit wave-law certifier + 16 KiB L1d HWM1 basin table
 *
 * Pure-Softspace: 0 LUTs, 0 FMA, 0 libm, 0 heap, 0 div/mod, <= 4 KiB stack/fn,
 * 0 B hot disk, bidirectional fail-closed HWM1-64 + 7 destructive NCs.
 */

#include <inttypes.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

/* Prove clean single-TU coexistence with Wave 3 header */
#include "glean_ao_rwxs_w3.h"
#include "glean_ao_rwxs_w4.h"

#define GLEAN_W4_TASKS 1024u

static GleanW4Hwm1StateTable16K g_glean_w4_tbl;

static uint64_t read_proc_write_bytes(void) {
    FILE *fp = fopen("/proc/self/io", "r");
    if (!fp) return 0ULL;
    char line[128];
    uint64_t wb = 0ULL;
    while (fgets(line, (int)sizeof(line), fp) != NULL) {
        if (strncmp(line, "write_bytes:", 12u) == 0) {
            wb = (uint64_t)strtoull(line + 12u, NULL, 10);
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
    return glean_w4_splitmix64(*st);
}

typedef struct {
    uint32_t w405_ok;
    uint32_t w409_ok;
    uint32_t bridge_ok;
    uint64_t digest64;
} GleanW4Stats;

static __attribute__((noinline)) void run_w405_task(uint32_t tid,
                                                    uint64_t *rng,
                                                    GleanW4Stats *st) {
    GleanW4BijectionParams bp;
    bp.bits      = 8u;
    bp.rounds    = 3u;
    bp.key0      = (uint32_t)rng_next(rng);
    bp.key1      = (uint32_t)rng_next(rng);
    bp.key2      = (uint32_t)rng_next(rng);
    bp.key3      = (uint32_t)rng_next(rng);
    bp.shear_mul = ((uint32_t)rng_next(rng)) | 1u;
    bp.shear_add = (uint32_t)rng_next(rng);

    uint32_t x0 = (uint32_t)(rng_next(rng) & 0xFFu);
    bool inv_ok = (glean_w4_bijection_inv_step(&bp, glean_w4_bijection_step(&bp, x0)) == x0);

    GleanW4CycleWitness cw = glean_w4_brent_bijection(&bp, x0);
    bool poinc_ok = (cw.valid_poincare == 1u) && (cw.preperiod_mu == 0u) && (cw.period >= 1u);

    uint64_t q_mult    = 23ULL + (rng_next(rng) & 63ULL);
    uint32_t rem_small = (uint32_t)(rng_next(rng) & 7u);
    uint64_t horizon_T = q_mult * (uint64_t)cw.period + (uint64_t)rem_small;
    uint32_t ff_state  = glean_w4_bijection_fast_forward(&bp, x0, cw.period, horizon_T);
    uint32_t ref_state = glean_w4_bijection_iter(&bp, x0, rem_small);
    bool ff_ok         = (ff_state == ref_state);

    uint64_t obs_key   = rng_next(rng);
    uint32_t small_T   = (uint32_t)(2u * cw.period + rem_small);
    int64_t fast_sum   = glean_w4_birkhoff_fast_sum(&bp, x0, cw.period, (uint64_t)small_T, obs_key);
    int64_t direct_sum = glean_w4_birkhoff_orbit_sum(&bp, x0, small_T, obs_key);
    bool birk_ok       = (fast_sum == direct_sum) &&
                         glean_w4_birkhoff_verify_invariance(&bp, x0, cw.period, 9u, obs_key);

    /* Symplectic 2D torus shear check */
    GleanW4TorusParams tp;
    tp.half_bits = 3u;
    tp.a         = 1u + (uint32_t)(rng_next(rng) & 7u);
    tp.b         = 1u + (uint32_t)(rng_next(rng) & 7u);
    tp.c         = (uint32_t)(rng_next(rng) & 7u);
    uint32_t tx0 = (uint32_t)(rng_next(rng) & 63u);
    bool t_inv   = (glean_w4_torus_shear_inv_step(&tp, glean_w4_torus_shear_step(&tp, tx0)) == tx0);
    GleanW4CycleWitness tw = glean_w4_brent_torus(&tp, tx0);
    bool t_ff    = (tw.valid_poincare == 1u) &&
                   (glean_w4_torus_fast_forward(&tp, tx0, tw.period, 13ULL * (uint64_t)tw.period + 5ULL) ==
                    glean_w4_torus_iter(&tp, tx0, 5u));

    if (inv_ok && poinc_ok && ff_ok && birk_ok && t_inv && t_ff) {
        st->w405_ok += 1u;
    }
    st->digest64 ^= glean_w4_rotl64(((uint64_t)cw.period << 32u) ^ (uint64_t)fast_sum ^ (uint64_t)tw.period,
                                    tid & 63u);
}

static __attribute__((noinline)) void run_w409_and_bridge(uint32_t tid,
                                                          uint64_t *rng,
                                                          GleanW4Stats *st) {
    /* 1. GF(2) Berlekamp-Massey minimal wave-law synthesis & replay */
    uint32_t deg = 4u + (uint32_t)(tid & 3u);
    uint64_t true_poly = 1ULL | (1ULL << deg) | (rng_next(rng) & ((1ULL << deg) - 1ULL));
    uint64_t seed_bits = (rng_next(rng) | 1ULL) & ((1ULL << deg) - 1ULL);
    uint64_t seq_bits  = glean_w4_gf2_replay_predict(true_poly, deg, seed_bits, 48u);
    GleanW4Gf2BmResult g2 = glean_w4_bm_gf2_synthesize(seq_bits, 48u);
    uint64_t rep_bits  = glean_w4_gf2_replay_predict(g2.poly_mask, g2.complexity, seq_bits, 48u);
    uint64_t mask48    = (1ULL << 48u) - 1ULL;
    bool gf2_ok = (g2.verified_ok == 1u) && (g2.massey_ok == 1u) &&
                  (g2.complexity <= deg) &&
                  ((rep_bits & mask48) == (seq_bits & mask48));

    /* 2. Goldilocks F_p Berlekamp-Massey minimal wave-law synthesis & replay */
    uint64_t gl_poly[GLEAN_W4_GL_COEFF_SLOTS];
    uint64_t gl_seed[4];
    uint64_t gl_seq[16];
    uint64_t gl_rep[16];
    for (uint32_t i = 0u; i < GLEAN_W4_GL_COEFF_SLOTS; ++i) gl_poly[i] = 0ULL;
    gl_poly[0] = 1ULL;
    gl_poly[1] = glean_w4_gl_canon(rng_next(rng));
    gl_poly[2] = glean_w4_gl_canon(rng_next(rng));
    gl_poly[3] = glean_w4_gl_canon(rng_next(rng) | 1ULL);
    for (uint32_t i = 0u; i < 3u; ++i) {
        gl_seed[i] = glean_w4_gl_canon(rng_next(rng) | 1ULL);
    }
    gl_seed[3] = 0ULL;
    glean_w4_gl_replay_predict(gl_poly, 3u, gl_seed, gl_seq, 16u);
    GleanW4GlBmResult glr = glean_w4_bm_gl_synthesize(gl_seq, 16u);
    glean_w4_gl_replay_predict(glr.coeff, glr.complexity, gl_seq, gl_rep, 16u);

    uint64_t rep_diff = 0ULL;
    for (uint32_t i = 0u; i < 16u; ++i) {
        rep_diff |= (gl_seq[i] ^ gl_rep[i]);
    }
    bool gl_ok = (glr.verified_ok == 1u) && (glr.massey_ok == 1u) &&
                 (glr.complexity <= 3u) && (rep_diff == 0ULL);

    if (gf2_ok && gl_ok) {
        st->w409_ok += 1u;
    }

    /* 3. Joint W4-05 x W4-09 orbit wave-law certifier */
    GleanW4BijectionParams bp;
    bp.bits      = 6u;
    bp.rounds    = 2u;
    bp.key0      = (uint32_t)rng_next(rng);
    bp.key1      = (uint32_t)rng_next(rng);
    bp.key2      = 0x5A5Au;
    bp.key3      = 0xC3C3u;
    bp.shear_mul = ((uint32_t)rng_next(rng)) | 1u;
    bp.shear_add = (uint32_t)rng_next(rng);

    GleanW4OrbitLawCert cert;
    memset(&cert, 0, sizeof(cert));
    bool b_ok = glean_w4_orbit_wavelaw_certify(&g_glean_w4_tbl, tid, &bp,
                                               (uint32_t)(tid & 63u),
                                               UINT64_C(1000000009) + tid,
                                               rng_next(rng), &cert);
    uint8_t slot_rb = glean_w4_hwm1_table_read(&g_glean_w4_tbl, tid);
    if (b_ok && (cert.birkhoff_ok == 1u) && (cert.replay_exact == 1u) &&
        (cert.table_slot_val == (uint32_t)slot_rb)) {
        st->bridge_ok += 1u;
    }

    st->digest64 ^= glean_w4_rotl64(cert.wavelaw_digest ^ g2.poly_mask ^ glr.coeff[1] ^ (uint64_t)slot_rb,
                                    (tid + 17u) & 63u);
}

static __attribute__((noinline)) uint32_t run_negative_controls(void) {
    uint32_t nc = 0u;

    /* NC1 (W4-05): 1-bit tamper breaks bijection invertibility & wrong period breaks horizon jump */
    GleanW4BijectionParams bp = { 6u, 2u, 0x17u, 0x29u, 0x3Bu, 0x4Du, 9u, 11u };
    uint32_t y = glean_w4_bijection_step(&bp, 5u);
    uint32_t inv_bad = glean_w4_bijection_inv_step(&bp, y ^ 1u);
    GleanW4CycleWitness cw = glean_w4_brent_bijection(&bp, 5u);
    uint32_t wrong_p = (cw.period > 1u) ? (cw.period - 1u) : 2u;
    uint32_t ff_bad  = glean_w4_bijection_fast_forward(&bp, 5u, wrong_p, (uint64_t)cw.period);
    if ((inv_bad != 5u) && (cw.valid_poincare == 1u) && (ff_bad != 5u)) {
        nc |= (1u << 0u);
    }

    /* NC2 (W4-05): Birkhoff invariance rejects zero period & NULL params fail closed */
    bool b_zero = glean_w4_birkhoff_verify_invariance(&bp, 5u, 0u, 3u, 0x1234ULL);
    bool b_null = glean_w4_birkhoff_verify_invariance(NULL, 5u, cw.period, 3u, 0x1234ULL);
    if (!b_zero && !b_null) {
        nc |= (1u << 1u);
    }

    /* NC3 (W4-09 GF(2)): Corrupted connection poly bit breaks LFSR verification & replay */
    uint64_t seq = glean_w4_gf2_replay_predict(0x13ULL, 4u, 0x9ULL, 32u);
    GleanW4Gf2BmResult bm = glean_w4_bm_gf2_synthesize(seq, 32u);
    uint64_t bad_poly = bm.poly_mask ^ 4ULL;
    uint32_t bad_v    = glean_w4_gf2_verify_lfsr(bad_poly, bm.complexity, seq, 32u);
    uint64_t bad_rep  = glean_w4_gf2_replay_predict(bad_poly, bm.complexity, seq, 32u);
    if ((bm.verified_ok == 1u) && (bad_v == 0u) && ((bad_rep & 0xFFFFFFFFULL) != (seq & 0xFFFFFFFFULL))) {
        nc |= (1u << 2u);
    }

    /* NC4 (W4-09 GF(2)): Massey discrepancy jump bound rejects undersized L_new */
    uint32_t m_bad = glean_w4_gf2_verify_massey_jump(1ULL, 0u, 1ULL << 5u, 5u, 5u);
    uint32_t m_ok  = glean_w4_gf2_verify_massey_jump(1ULL, 0u, 1ULL << 5u, 5u, 6u);
    if ((m_bad == 0u) && (m_ok == 1u)) {
        nc |= (1u << 3u);
    }

    /* NC5 (W4-09 Goldilocks): Tampered sequence element fails GL LFSR verify & Massey jump rejects small L */
    uint64_t gl_seq[8] = { 0ULL, 0ULL, 0ULL, 5ULL, 13ULL, 29ULL, 61ULL, 125ULL };
    uint64_t c0[GLEAN_W4_GL_COEFF_SLOTS];
    for (uint32_t i = 0u; i < GLEAN_W4_GL_COEFF_SLOTS; ++i) c0[i] = 0ULL;
    c0[0] = 1ULL;
    GleanW4GlBmResult gres = glean_w4_bm_gl_synthesize(gl_seq, 8u);
    gl_seq[7] = glean_w4_gl_add(gl_seq[7], 1ULL);
    uint32_t gv_bad = glean_w4_gl_verify_lfsr(gres.coeff, gres.complexity, gl_seq, 8u);
    uint32_t gm_bad = glean_w4_gl_verify_massey_jump(c0, 0u, gl_seq, 3u, 3u);
    uint32_t gm_ok  = glean_w4_gl_verify_massey_jump(c0, 0u, gl_seq, 3u, 4u);
    if ((gv_bad == 0u) && (gm_bad == 0u) && (gm_ok == 1u)) {
        nc |= (1u << 4u);
    }

    /* NC6 (HWM1): 1-bit payload tamper, 1-bit MAC32 tamper, wrong kind & replay all fail closed */
    GleanW4HwmState fst;
    glean_w4_hwm1_state_init(&fst);
    GleanW4Hwm64 f, bp_f, bm_f;
    glean_w4_hwm1_seal_cmd(&f, 1u, 1ULL, 1ULL, 555ULL, 666ULL);
    bp_f = f; bp_f.payload1 ^= 1ULL;
    bm_f = f; bm_f.mac32    ^= 1u;
    uint32_t v0 = glean_w4_hwm1_verify(&fst, &bp_f, GLEAN_W4_KIND_CMD, GLEAN_W4_KEY0, GLEAN_W4_KEY1);
    uint32_t v1 = glean_w4_hwm1_verify(&fst, &bm_f, GLEAN_W4_KIND_CMD, GLEAN_W4_KEY0, GLEAN_W4_KEY1);
    uint32_t v2 = glean_w4_hwm1_verify(&fst, &f,    GLEAN_W4_KIND_RESP, GLEAN_W4_KEY0, GLEAN_W4_KEY1);
    uint32_t v3 = glean_w4_hwm1_verify(&fst, &f,    GLEAN_W4_KIND_CMD, GLEAN_W4_KEY0, GLEAN_W4_KEY1);
    uint32_t v4 = glean_w4_hwm1_verify(&fst, &f,    GLEAN_W4_KIND_CMD, GLEAN_W4_KEY0, GLEAN_W4_KEY1);
    if (v0 == 0u && v1 == 0u && v2 == 0u && v3 == 1u && v4 == 0u &&
        fst.accepted == 1ULL && fst.rejected == 4ULL) {
        nc |= (1u << 5u);
    }

    /* NC7 (Single-TU W3 + W4 coexistence): Wave 3 Hensel + SL(2) live alongside Wave 4 Goldilocks inv */
    bool h_ok = false;
    uint64_t h_inv = glean_w3_hensel_inv64(UINT64_C(0x123456789ABCDEF1), &h_ok);
    uint64_t g_inv = glean_w4_gl_inv(UINT64_C(0x123456789ABCDEF1));
    if (h_ok && ((h_inv * UINT64_C(0x123456789ABCDEF1)) == 1ULL) &&
        (glean_w4_gl_mul(g_inv, UINT64_C(0x123456789ABCDEF1)) == 1ULL)) {
        nc |= (1u << 6u);
    }

    return nc;
}

int main(void) {
    GleanW4HwmState rx, tx;
    glean_w4_hwm1_state_init(&rx);
    glean_w4_hwm1_state_init(&tx);

    GleanW4Hwm64 cmd;
    glean_w4_hwm1_seal_cmd(&cmd, 0x09u, 1ULL, 1ULL, (uint64_t)GLEAN_W4_TASKS, 0ULL);
    if (glean_w4_hwm1_verify(&rx, &cmd, GLEAN_W4_KIND_CMD, GLEAN_W4_KEY0, GLEAN_W4_KEY1) == 0u) {
        fprintf(stderr, "FATAL: inbound HWM1-64 failed\n");
        return 1;
    }

    memset(&g_glean_w4_tbl, 0, sizeof(g_glean_w4_tbl));
    GleanW4Stats st;
    memset(&st, 0, sizeof(st));

    uint64_t wb0 = read_proc_write_bytes();
    uint64_t t0  = now_mono_ns();
    for (uint32_t tid = 0u; tid < GLEAN_W4_TASKS; ++tid) {
        uint64_t rng = UINT64_C(0x474C45414E573409) ^ ((uint64_t)tid * UINT64_C(0x9E3779B97F4A7C15));
        run_w405_task(tid, &rng, &st);
        run_w409_and_bridge(tid, &rng, &st);
    }
    uint32_t nc_mask = run_negative_controls();
    uint64_t t1  = now_mono_ns();
    uint64_t wb1 = read_proc_write_bytes();
    uint64_t hot_disk = (wb1 >= wb0) ? (wb1 - wb0) : 0ULL;

    GleanW4Hwm64 resp;
    glean_w4_hwm1_seal_resp(&resp, nc_mask, 1ULL, 2ULL, st.digest64, hot_disk);
    uint32_t resp_ok = glean_w4_hwm1_verify(&tx, &resp, GLEAN_W4_KIND_RESP, GLEAN_W4_KEY0, GLEAN_W4_KEY1);

    uint32_t passed = (st.w405_ok == GLEAN_W4_TASKS &&
                       st.w409_ok == GLEAN_W4_TASKS &&
                       st.bridge_ok == GLEAN_W4_TASKS &&
                       nc_mask == 0x7Fu &&
                       resp_ok == 1u &&
                       hot_disk == 0ULL) ? 1u : 0u;

    printf("GLEAN_AO_RWXS_W4_PASSED=%u TASKS=%u\n", passed, GLEAN_W4_TASKS);
    printf("GATES w405=%u w409=%u bridge=%u hwm1=%u nc_mask=0x%x\n",
           st.w405_ok, st.w409_ok, st.bridge_ok, resp_ok, nc_mask);
    printf("HOT_DISK_BYTES=%" PRIu64 " DIGEST64=0x%016" PRIx64 " HWM1_RESP_MAC=%08x:%016" PRIx64 "\n",
           hot_disk, st.digest64, resp.mac32, resp.mac64);
    printf("TIMING_HOT_NS=%" PRIu64 "\n", (t1 - t0));

    return passed ? 0 : 2;
}
