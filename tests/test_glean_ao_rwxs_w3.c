#define _POSIX_C_SOURCE 200809L
/*
 * test_glean_ao_rwxs_w3.c — Wave 3 Verification Harness for glean
 *
 * Verifies W3-02 (non-abelian pass-commutation Hall-Witt curvature & zero-memory
 * N5 pass rewind in SL(2, Z / 2^64 Z)) and W3-07 (2-adic ultrametric geometry,
 * 6-step Hensel-Newton 64-bit modular inverse, quadratic Hensel solver, and
 * GL(2, Z / 2^64 Z) pass inversion).
 *
 * Pure-Softspace: 0 LUTs, 0 FMA, 0 libm, 0 heap, <= 4 KiB stack/fn, 0 B hot disk,
 * bidirectional fail-closed HWM1-64 + 16 KiB HWM1 state table + 6 destructive NCs.
 */

#include <inttypes.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#include "glean_ao_rwxs_w3.h"

#define GLEAN_W3_TASKS 8192u

static GleanW3Hwm1StateTable16K g_glean_w3_tbl;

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
    return glean_w3_splitmix64(*st);
}

typedef struct {
    uint32_t w302_ok;
    uint32_t w307_ok;
    uint32_t bridge_ok;
    uint64_t digest64;
} GleanW3Stats;

static inline GleanW3Mat2 rng_sl2(uint64_t *rng) {
    uint64_t k0 = rng_next(rng);
    uint64_t m0 = rng_next(rng);
    uint64_t k1 = rng_next(rng);
    uint64_t m1 = rng_next(rng);
    return glean_w3_sl2_from_shears(k0, m0, k1, m1);
}

static __attribute__((noinline)) void run_w302_w307_task(uint32_t tid,
                                                         uint64_t *rng,
                                                         GleanW3Stats *st) {
    /* 1. W3-02 Non-Abelian Pass-Commutation & Hall-Witt Conservation */
    GleanW3Mat2 P = rng_sl2(rng);
    GleanW3Mat2 Q = rng_sl2(rng);
    GleanW3Mat2 R = rng_sl2(rng);
    GleanW3Mat2 G = rng_sl2(rng);

    GleanW3Mat2 pq   = glean_w3_sl2_mul(P, Q);
    GleanW3Mat2 comm = glean_w3_sl2_pass_commutator(P, Q);
    bool fact_ok     = glean_w3_sl2_eq(pq, glean_w3_sl2_mul(comm, glean_w3_sl2_mul(Q, P)));

    GleanW3Mat2 pq_g = glean_w3_sl2_conj(pq, G);
    bool gauge_ok    = (glean_w3_sl2_trace(pq_g) == glean_w3_sl2_trace(pq)) &&
                       (glean_w3_sl2_det(pq_g) == 1ULL);

    bool hw_r = glean_w3_sl2_is_identity(glean_w3_sl2_hall_witt_product(P, Q, R));
    bool hw_l = glean_w3_sl2_is_identity(glean_w3_sl2_hall_witt_left_product(P, Q, R));

    GleanW3Mat2 chain[4];
    chain[0] = P; chain[1] = Q; chain[2] = R; chain[3] = G;
    uint64_t s0_k0 = rng_next(rng);
    uint64_t s0_m1 = rng_next(rng);
    GleanW3Mat2 s0  = glean_w3_sl2_from_shears(s0_k0, 7ULL, 13ULL, s0_m1);
    GleanW3Mat2 fwd = glean_w3_sl2_n5_pass_apply(s0, chain, 4u);
    GleanW3Mat2 rew = glean_w3_sl2_n5_pass_rewind(fwd, chain, 4u);
    if (fact_ok && gauge_ok && hw_r && hw_l && glean_w3_sl2_eq(s0, rew)) {
        st->w302_ok += 1u;
    }

    /* 2. W3-07 2-Adic Ultrametric Geometry & 6-Step Hensel Inverse + Quad Solver */
    uint64_t odd_a = rng_next(rng) | 1ULL;
    bool inv_ok = false;
    uint64_t inv_a = glean_w3_hensel_inv64(odd_a, &inv_ok);
    uint64_t q_val = rng_next(rng);
    bool div_ok = (glean_w3_hensel_div_exact_u64(q_val * odd_a, odd_a) == q_val);

    /* Strong ultrametric triangle inequality: v2(x-z) >= min(v2(x-y), v2(y-z)) */
    uint64_t ux = rng_next(rng);
    uint64_t uy = ux + ((rng_next(rng) | 1ULL) << (tid & 15u));
    uint64_t uz = uy + ((rng_next(rng) | 1ULL) << ((tid + 3u) & 15u));
    uint32_t vxy = glean_w3_ultrametric_val_diff_u64(ux, uy);
    uint32_t vyz = glean_w3_ultrametric_val_diff_u64(uy, uz);
    uint32_t vxz = glean_w3_ultrametric_val_diff_u64(ux, uz);
    uint32_t vmin = (vxy <= vyz) ? vxy : vyz;
    bool ultra_ok = (vxz >= vmin) &&
                    glean_w3_ball_contained_u64(ux, vmin, uz, vmin + 1u) &&
                    glean_w3_balls_intersect_u64(ux, vmin, uy, vmin) &&
                    (glean_w3_v2_u64(0ULL) == 64u);

    /* Quadratic Hensel solve: c2 even/any, c1 odd, c0 even => x0=0 is a simple root mod 2 */
    uint64_t c2 = rng_next(rng);
    uint64_t c1 = rng_next(rng) | 1ULL;
    uint64_t c0 = rng_next(rng) & (~1ULL);
    uint64_t root = 0ULL, dinv = 0ULL;
    bool q_ok = glean_w3_quad_hensel_solve64(c2, c1, c0, 0ULL, &root, &dinv) &&
                (glean_w3_quad_eval_u64(c2, c1, c0, root) == 0ULL) &&
                ((glean_w3_quad_deriv_u64(c2, c1, root) * dinv) == 1ULL);

    if (inv_ok && ((odd_a * inv_a) == 1ULL) && div_ok && ultra_ok && q_ok) {
        st->w307_ok += 1u;
    }

    /* 3. Joint W3-02 x W3-07 GL(2, Z/2^64Z) Pass Inversion & Triple Certification */
    GleanW3Mat2 scaled;
    scaled.a = P.a * odd_a;
    scaled.b = P.b * odd_a;
    scaled.c = P.c;
    scaled.d = P.d;
    GleanW3Mat2 scaled_inv;
    memset(&scaled_inv, 0, sizeof(scaled_inv));
    bool gl2_ok = glean_w3_gl2_inv(scaled, &scaled_inv);

    GleanW3PassCert cert;
    memset(&cert, 0, sizeof(cert));
    bool cert_ok = glean_w3_pass_certify_triple(&g_glean_w3_tbl, tid, P, Q, R, odd_a, &cert);
    uint8_t slot_rb = glean_w3_hwm1_table_read(&g_glean_w3_tbl, tid);
    if (gl2_ok && cert_ok && (cert.hall_witt_ok == 1u) && (cert.det_inv == inv_a) &&
        (cert.table_slot_val == (uint32_t)slot_rb)) {
        st->bridge_ok += 1u;
    }

    st->digest64 ^= glean_w3_rotl64(cert.curvature_digest ^ root ^ scaled_inv.a ^ (uint64_t)slot_rb,
                                    tid & 63u);
}

static __attribute__((noinline)) uint32_t run_negative_controls(void) {
    uint32_t nc = 0u;

    /* NC1 (W3-02): Non-commuting passes yield [P, Q] != I & det != 1 breaks sl2_inv */
    GleanW3Mat2 u = glean_w3_sl2_shear_upper(5ULL);
    GleanW3Mat2 l = glean_w3_sl2_shear_lower(9ULL);
    GleanW3Mat2 c = glean_w3_sl2_pass_commutator(u, l);
    GleanW3Mat2 bad = u;
    bad.d += 4ULL;
    if (!glean_w3_sl2_is_identity(c) && (glean_w3_sl2_det(bad) != 1ULL) &&
        !glean_w3_sl2_is_identity(glean_w3_sl2_mul(bad, glean_w3_sl2_inv(bad)))) {
        nc |= (1u << 0u);
    }

    /* NC2 (W3-02): 1-bit tamper in pass chain breaks exact N5 rewind */
    GleanW3Mat2 chain[2];
    chain[0] = u;
    chain[1] = l;
    GleanW3Mat2 s0  = glean_w3_sl2_from_shears(3ULL, 5ULL, 7ULL, 11ULL);
    GleanW3Mat2 fwd = glean_w3_sl2_n5_pass_apply(s0, chain, 2u);
    fwd.b ^= 1ULL;
    GleanW3Mat2 rew = glean_w3_sl2_n5_pass_rewind(fwd, chain, 2u);
    if (!glean_w3_sl2_eq(s0, rew)) {
        nc |= (1u << 1u);
    }

    /* NC3 (W3-07): Even inputs fail closed in 6-step Hensel modular inverse */
    bool ok0 = true, ok2 = true;
    uint64_t r0 = glean_w3_hensel_inv64(0ULL, &ok0);
    uint64_t r2 = glean_w3_hensel_inv64(42ULL, &ok2);
    if (!ok0 && !ok2 && (r0 == 0ULL) && (r2 == 0ULL)) {
        nc |= (1u << 2u);
    }

    /* NC4 (W3-07 x W3-02): Even-determinant GL(2) matrix rejected fail-closed */
    GleanW3Mat2 even_m = { 2ULL, 0ULL, 0ULL, 1ULL };
    GleanW3Mat2 dummy_inv;
    if (!glean_w3_gl2_inv(even_m, &dummy_inv)) {
        nc |= (1u << 3u);
    }

    /* NC5 (W3-07): Quadratic Hensel solver rejects bad Hensel hypothesis fail-closed */
    uint64_t rr = 0ULL, dd = 0ULL;
    bool q_bad_f = glean_w3_quad_hensel_solve64(2ULL, 3ULL, 1ULL, 0ULL, &rr, &dd); /* f(0)=1 odd */
    bool q_bad_d = glean_w3_quad_hensel_solve64(2ULL, 4ULL, 2ULL, 0ULL, &rr, &dd); /* f'(0)=4 even */
    if (!q_bad_f && !q_bad_d) {
        nc |= (1u << 4u);
    }

    /* NC6 (HWM1): 1-bit payload tamper, 1-bit MAC tamper & replay all fail closed */
    GleanW3HwmState fst;
    glean_w3_hwm1_state_init(&fst);
    GleanW3Hwm64 f, bp, bm;
    glean_w3_hwm1_seal_cmd(&f, 1u, 1ULL, 1ULL, 333ULL, 444ULL);
    bp = f; bp.payload1 ^= 1ULL;
    bm = f; bm.mac32    ^= 1u;
    uint32_t v0 = glean_w3_hwm1_verify(&fst, &bp, GLEAN_W3_KIND_CMD, GLEAN_W3_KEY0, GLEAN_W3_KEY1);
    uint32_t v1 = glean_w3_hwm1_verify(&fst, &bm, GLEAN_W3_KIND_CMD, GLEAN_W3_KEY0, GLEAN_W3_KEY1);
    uint32_t v2 = glean_w3_hwm1_verify(&fst, &f,  GLEAN_W3_KIND_CMD, GLEAN_W3_KEY0, GLEAN_W3_KEY1);
    uint32_t v3 = glean_w3_hwm1_verify(&fst, &f,  GLEAN_W3_KIND_CMD, GLEAN_W3_KEY0, GLEAN_W3_KEY1);
    if (v0 == 0u && v1 == 0u && v2 == 1u && v3 == 0u &&
        fst.accepted == 1ULL && fst.rejected == 3ULL) {
        nc |= (1u << 5u);
    }

    return nc;
}

int main(void) {
    GleanW3HwmState rx, tx;
    glean_w3_hwm1_state_init(&rx);
    glean_w3_hwm1_state_init(&tx);

    GleanW3Hwm64 cmd;
    glean_w3_hwm1_seal_cmd(&cmd, 0x07u, 1ULL, 1ULL, (uint64_t)GLEAN_W3_TASKS, 0ULL);
    if (glean_w3_hwm1_verify(&rx, &cmd, GLEAN_W3_KIND_CMD, GLEAN_W3_KEY0, GLEAN_W3_KEY1) == 0u) {
        fprintf(stderr, "FATAL: inbound HWM1-64 failed\n");
        return 1;
    }

    memset(&g_glean_w3_tbl, 0, sizeof(g_glean_w3_tbl));
    GleanW3Stats st;
    memset(&st, 0, sizeof(st));

    uint64_t wb0 = read_proc_write_bytes();
    uint64_t t0  = now_mono_ns();
    for (uint32_t tid = 0u; tid < GLEAN_W3_TASKS; ++tid) {
        uint64_t rng = UINT64_C(0x474C45414E573307) ^ ((uint64_t)tid * UINT64_C(0x9E3779B97F4A7C15));
        run_w302_w307_task(tid, &rng, &st);
    }
    uint32_t nc_mask = run_negative_controls();
    uint64_t t1  = now_mono_ns();
    uint64_t wb1 = read_proc_write_bytes();
    uint64_t hot_disk = (wb1 >= wb0) ? (wb1 - wb0) : 0ULL;

    GleanW3Hwm64 resp;
    glean_w3_hwm1_seal_resp(&resp, nc_mask, 1ULL, 2ULL, st.digest64, hot_disk);
    uint32_t resp_ok = glean_w3_hwm1_verify(&tx, &resp, GLEAN_W3_KIND_RESP, GLEAN_W3_KEY0, GLEAN_W3_KEY1);

    uint32_t passed = (st.w302_ok == GLEAN_W3_TASKS &&
                       st.w307_ok == GLEAN_W3_TASKS &&
                       st.bridge_ok == GLEAN_W3_TASKS &&
                       nc_mask == 0x3Fu &&
                       resp_ok == 1u &&
                       hot_disk == 0ULL) ? 1u : 0u;

    printf("GLEAN_AO_RWXS_W3_PASSED=%u TASKS=%u\n", passed, GLEAN_W3_TASKS);
    printf("GATES w302=%u w307=%u bridge=%u hwm1=%u nc_mask=0x%x\n",
           st.w302_ok, st.w307_ok, st.bridge_ok, resp_ok, nc_mask);
    printf("HOT_DISK_BYTES=%" PRIu64 " DIGEST64=0x%016" PRIx64 " HWM1_RESP_MAC=%08x:%016" PRIx64 "\n",
           hot_disk, st.digest64, resp.mac32, resp.mac64);
    printf("TIMING_HOT_NS=%" PRIu64 "\n", (t1 - t0));

    return passed ? 0 : 2;
}
