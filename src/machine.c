// machine.c: the machine inside glean.
//
// a program is handed over as it was checked: its worlds, its laws with the way back the kernel made of each, and its journeys.
// a journey is a line of instructions. an instruction names a law, says which way it is done and gives it up to seven numbers.
// the instructions come in through one pbit bank and one qbit page, fifteen to the page's window, and the law each names is
// done on the worlds, which are laid here as glean lays them, and on the nest. after every instruction the machine's own cursor
// steps: its root is what everything stands at, its clock is how many were done, and what it has seen is every root in its turn.
// then the journey is read from its end and every instruction is undone. the root, the clock, what was seen and the page are
// nothing again, and so is every world.
//
// laws are compiled once at load time into a flat L1i-resident register bytecode executed by a computed-goto VM (with portable
// switch fallback), and per-world digests use deferred dirty-cell shadow tracking flushed at standing() checkpoints.
#include "../tools/tool.h"
#include <inttypes.h>
#include <setjmp.h>
#define GLEAN_NEST_HERE
#include "glean/nest.h"
#include "qbit/boundary.h"
#include "pbit/pbit_window.h"
#include "glean_machine.inc"                     // what glean printed of src/machine.glean: the words every law may use, and the cursor's own step

enum { I32, U32, I64, U64 };                     // what a number is, in the order two of them are made one: the later of the two
enum { ADD, SUB, FLIP, TURN };
enum { FIELDS = 8, BLOCK = 15, SEEN = START + FIELDS * BLOCK, DEEP = 64 };
_Static_assert(START + FIELDS * BLOCK < 128, "fifteen instructions of eight words fit the window of the page, and what was seen has a word after them");
#define ROUND UINT64_MAX                         // an instruction that is no law: a round opens or closes

typedef struct World World;
typedef struct Reg Reg;
typedef struct Fn Fn;
typedef struct Node Node;
typedef struct Step Step;
typedef struct VmProg VmProg;

// ---------------------------------------------------------------- compact arena for VM / AST objects

typedef struct ArenaChunk { struct ArenaChunk *next; size_t used, cap; _Alignas(16) unsigned char data[]; } ArenaChunk;
static ArenaChunk *vm_arena;

static void *vm_alloc(size_t n) {
    n = (n + 15u) & ~(size_t)15u;
    if (!n) n = 16;
    if (!vm_arena || vm_arena->used + n > vm_arena->cap) {
        size_t cap = n > 65536u ? n : 65536u;
        ArenaChunk *c = calloc(1, sizeof *c + cap);
        if (!c) die("out of memory");
        c->cap = cap;
        c->next = vm_arena;
        vm_arena = c;
    }
    void *p = vm_arena->data + vm_arena->used;
    vm_arena->used += n;
    return p;
}

static void vm_arena_free(void) {
    ArenaChunk *c = vm_arena;
    while (c) {
        ArenaChunk *next = c->next;
        free(c);
        c = next;
    }
    vm_arena = NULL;
}

static void j_free(J *j) {
    if (!j) return;
    if (j->k == J_STR) free(j->s);
    else if (j->k == J_ARR || j->k == J_OBJ) {
        for (size_t i = 0; i < j->len; i++) {
            free(j->key[i]);
            j_free(j->v[i]);
        }
        free(j->key);
        free(j->v);
    }
    free(j);
}

// ---------------------------------------------------------------- IR & world structures

enum NodeKind {
    NK_NUM, NK_VAR, NK_I32, NK_U32,
    NK_ADD_W, NK_ADD_I, NK_ADD_U,
    NK_SUB_W, NK_SUB_I, NK_SUB_U,
    NK_MUL_W, NK_MUL_I, NK_MUL_U,
    NK_BAND, NK_BXOR, NK_BOR,
    NK_SHL_I, NK_SHL_U, NK_SHL_W,
    NK_SHR_I, NK_SHR_U, NK_SHR_L, NK_SHR_W,
    NK_LT_S, NK_LT_U, NK_LE_S, NK_LE_U,
    NK_GT_S, NK_GT_U, NK_GE_S, NK_GE_U,
    NK_EQ, NK_NE,
    NK_DIV_I, NK_DIV_U, NK_DIV_L, NK_DIV_W,
    NK_MOD_I, NK_MOD_U, NK_MOD_L, NK_MOD_W,
    NK_AND, NK_OR, NK_NOT,
    NK_NEG_W, NK_NEG_I, NK_NEG_U,
    NK_INV_W, NK_INV_U,
    NK_IF, NK_CALL, NK_GIVEN,
    NK_WORD1, NK_WORD2, NK_WORD3,
    NK_LAID1, NK_LAID, NK_NEST, NK_WIRE
};

enum StepKind {
    SK_SKIP, SK_SEQ, SK_ACT, SK_ACT1, SK_SWAP, SK_TRADE,
    SK_WHEN, SK_LET, SK_EACH, SK_ONCE, SK_LEND
};

struct Reg {
    const char *name; World *world;
    unsigned char *base_ptr, *shadow_ptr;        // hoisted direct pointers into world->mem/shadow + off
    uint64_t *addr_hash;                         // L2-bounded precomputed fold(w->key, at) for hot regs
    int bytes, sign, t;                          // how it is kept, and what it is when it is read
    int64_t lo, origin; unsigned __int128 m; int whole, masked; uint64_t mask, ones, origin_raw;
    int dims; uint64_t dim[8]; size_t off, cells;
    int own, shared, lent, nest; uint64_t key;
    int clocked; int64_t before; const J *clock; const J *index;
    uint64_t stand;                              // exact XOR contribution of this register to w->stand
    uint64_t dirty_tiles;                        // 64-bit dirty-tile bitmap (or L1 summary word for fine_dirty)
    uint64_t *tile_h;                            // per-64-element XOR hash cache (cells in 65..262144)
    uint64_t *fine_dirty;                        // L2 64-bit dirty-tile bitmask words (<= 64 words)
    uint32_t fine_ntiles, fine_nwords;           // number of 64-element tiles & L2 bitmask words
    uint8_t fine_all_dirty, fine_has_sparse, tile_h_stale, seen_sparse;
    unsigned tile_shift;                         // tile_sz = 1 << tile_shift (fallback for cells <= 64 or > 262144)
    int shadow_stale;                            // 1 when dense recompute skipped shadow sync
};
struct Fn { const char *name; World *world; const J *args, *text; const Node *body; VmProg *prog; int n, made, making, slots; };
struct World { const char *name; uint64_t key; int closed, nested, has_nonzero_origin; Reg *reg; size_t regs; Fn *fn; size_t fns; unsigned char *mem, *shadow, *shared_mem; size_t bytes, room, shared_bytes, addr_hash_bytes; uint64_t stand; int dirty; };
static inline int reg_readable_flat(const Reg *r) { return r->own || r->shared; }
struct Node { int kind, t, is_u31; const Node *a, *b, *c; uint64_t k; Reg *r; const Node **ix; int n, slot, wire, wires, exact_op; int *into; Fn *fn; void *call; };
struct Step { int kind; const Step **s; int n; const Node *a, *b, *c; Reg *r, *q; const Node **ix, **jx; int slot, act, up, out, strung, wire, wires, wire2, wires2, tz; int64_t z; };
typedef struct { const char *name; World *world; int given; const Step *step, *back; VmProg *fwd_prog, *back_prog; uint64_t *env; int slots; } Law;
typedef struct Jo Jo;
struct Jo { int kind; size_t law; int back, n, slot; const Node **num; const Node *count; Jo *body; size_t len; };
typedef struct { const char *name; Jo *step; size_t len; int slots; } Journey;

enum { MAX_CALL_DEPTH = 1024, MAX_BORROW_DEPTH = 32 };
typedef struct VmFrameNode { struct VmFrameNode *prev; uint64_t regs[]; } VmFrameNode;
typedef struct { size_t base, len, dirty_lo, dirty_hi; uint64_t wrong_before; } BorrowFrame;
static J *prog_json;
static World *worlds; static size_t nworlds;
static Law *laws; static size_t nlaws;
static Journey *journeys; static size_t njourneys;
static struct {
    glean_nest *nest; char token; glean_machine cursor; qr_page page;
    int back, lost, depth, held, call_depth, borrow_depth; uint64_t was[DEEP], window[FIELDS * BLOCK];
    VmFrameNode *frames;
    uint64_t *borrow_pool; size_t borrow_cap, borrow_top;
    BorrowFrame bframes[MAX_BORROW_DEPTH];
    uint64_t *borrow_bases[MAX_BORROW_DEPTH];
    uint64_t count, words, asked, wrong;
    jmp_buf out; char why[512]; const char *law;
} M;

static void vm_frames_free(void) {
    VmFrameNode *f = M.frames;
    while (f) {
        VmFrameNode *prev = f->prev;
        free(f);
        f = prev;
    }
    M.frames = NULL;
    M.call_depth = 0;
}

static void vm_borrow_reset(void) {
    if (M.borrow_pool && M.borrow_top) {
        memset(M.borrow_pool, 0, M.borrow_top * sizeof *M.borrow_pool);
    }
    M.borrow_top = 0;
    M.borrow_depth = 0;
}

static void vm_borrow_free(void) {
    free(M.borrow_pool);
    M.borrow_pool = NULL;
    M.borrow_cap = 0;
    M.borrow_top = 0;
    M.borrow_depth = 0;
}

// ---------------------------------------------------------------- what stops the machine

static _Noreturn void stop(const char *f, ...) {
    va_list a; va_start(a, f); vsnprintf(M.why, sizeof M.why, f, a); va_end(a);
    longjmp(M.out, 1);
}
static inline void ask(int so) { M.asked++; M.wrong += (uint64_t)(!so); }

// ---------------------------------------------------------------- what everything stands at (deferred dirty-cell digest)

static inline uint64_t fold(uint64_t h, uint64_t v) { h = (h ^ v) * UINT64_C(0x9E3779B97F4A7C15); return h ^ (h >> 29); }
static inline uint64_t term(uint64_t key, uint64_t at, uint64_t is, uint64_t orig) { return is != orig ? fold(fold(key, at), is) : 0; }

// a world's places, each folded with where it is laid. resting at canonical in-ring origin everywhere is 0
static uint64_t stand_of(const World *w) {
    uint64_t h = 0;
    for (size_t k = 0; k < w->regs; k++) {
        const Reg *r = &w->reg[k];
        const size_t cells = r->own ? r->cells : 0;
        const uint64_t orig = r->origin_raw;
        for (size_t i = 0; i < cells; i++) {
            uint64_t v = 0;
            const size_t at = r->off + i * (size_t)r->bytes;
            memcpy(&v, w->mem + at, (size_t)r->bytes);
            h ^= term(w->key, at, v, orig);
        }
    }
    return h;
}

static inline void mark_dirty(Reg *r, size_t idx) {
    if (r->fine_ntiles) {
        const uint32_t t = (uint32_t)(idx >> 6);
        const unsigned w = t >> 6;
        r->fine_dirty[w] |= (UINT64_C(1) << (t & 63u));
        r->dirty_tiles |= (UINT64_C(1) << w);
        r->fine_has_sparse = 1;
        r->world->dirty = 1;
        return;
    }
    const unsigned b = (unsigned)(idx >> r->tile_shift);
    r->dirty_tiles |= b < 64u ? (UINT64_C(1) << b) : UINT64_MAX;
    r->world->dirty = 1;
}

static inline void mark_dirty_range(Reg *r, size_t lo, size_t hi) {
    if (lo >= hi) return;
    if (r->fine_ntiles) {
        if (lo == 0u && hi >= r->cells) {
            r->fine_all_dirty = 1;
            r->dirty_tiles = UINT64_MAX;
            r->world->dirty = 1;
            return;
        }
        if (hi > r->cells) hi = r->cells;
        const uint32_t t0 = (uint32_t)(lo >> 6);
        const uint32_t t1 = (uint32_t)((hi - 1u) >> 6);
        const unsigned w0 = t0 >> 6, w1 = t1 >> 6;
        if (w0 == w1) {
            const unsigned span = (t1 - t0) + 1u;
            const uint64_t m = (span >= 64u) ? UINT64_MAX : (((UINT64_C(1) << span) - 1u) << (t0 & 63u));
            r->fine_dirty[w0] |= m;
            r->dirty_tiles |= (UINT64_C(1) << w0);
        } else {
            r->fine_dirty[w0] |= UINT64_MAX << (t0 & 63u);
            for (unsigned w = w0 + 1u; w < w1; w++) r->fine_dirty[w] = UINT64_MAX;
            const unsigned end_b = t1 & 63u;
            r->fine_dirty[w1] |= (end_b == 63u) ? UINT64_MAX : ((UINT64_C(1) << (end_b + 1u)) - 1u);
            const unsigned wspan = (w1 - w0) + 1u;
            const uint64_t wm = (wspan >= 64u) ? UINT64_MAX : (((UINT64_C(1) << wspan) - 1u) << w0);
            r->dirty_tiles |= wm;
        }
        r->fine_has_sparse = 1;
        r->world->dirty = 1;
        return;
    }
    const unsigned b0 = (unsigned)(lo >> r->tile_shift);
    const unsigned b1 = (unsigned)((hi - 1u) >> r->tile_shift);
    if (b0 >= 64u) { r->dirty_tiles = UINT64_MAX; r->world->dirty = 1; return; }
    const uint64_t hi_mask = b1 >= 63u ? UINT64_MAX : ((UINT64_C(1) << (b1 + 1u)) - 1u);
    const uint64_t lo_mask = UINT64_MAX << b0;
    r->dirty_tiles |= hi_mask & lo_mask;
    r->world->dirty = 1;
}

static inline void mark_dirty_tile64(Reg *r, uint32_t t) {
    if (r->fine_ntiles) {
        const unsigned w = t >> 6;
        r->fine_dirty[w] |= (UINT64_C(1) << (t & 63u));
        r->dirty_tiles |= (UINT64_C(1) << w);
        r->fine_has_sparse = 1;
        r->world->dirty = 1;
        return;
    }
    mark_dirty_range(r, (size_t)t << 6, ((size_t)t + 1u) << 6);
}

static inline unsigned popcnt64(uint64_t x) {
#if defined(__GNUC__) || defined(__clang__)
    return (unsigned)__builtin_popcountll(x);
#else
    x -= (x >> 1) & UINT64_C(0x5555555555555555);
    x = (x & UINT64_C(0x3333333333333333)) + ((x >> 2) & UINT64_C(0x3333333333333333));
    return (unsigned)((((x + (x >> 4)) & UINT64_C(0x0F0F0F0F0F0F0F0F)) * UINT64_C(0x0101010101010101)) >> 56);
#endif
}

static GN_NOINLINE uint64_t recompute_reg_stand(const Reg *r, uint64_t wkey) {
    const size_t base = r->off, cells = r->cells;
    const uint64_t *GLEAN_RESTRICT ah = r->addr_hash;
    const uint64_t K = UINT64_C(0x9E3779B97F4A7C15);
    if (r->bytes == 4) {
        const uint32_t *GLEAN_RESTRICT cur = (const uint32_t *)r->base_ptr;
        const uint32_t orig = (uint32_t)r->origin_raw;
        size_t i = 0;
        if (ah) {
            uint64_t h0 = 0, h1 = 0, h2 = 0, h3 = 0;
            for (; i + 4 <= cells; i += 4) {
                const uint32_t v0 = cur[i], v1 = cur[i + 1], v2 = cur[i + 2], v3 = cur[i + 3];
                const uint64_t t0 = (ah[i]     ^ v0) * K;
                const uint64_t t1 = (ah[i + 1] ^ v1) * K;
                const uint64_t t2 = (ah[i + 2] ^ v2) * K;
                const uint64_t t3 = (ah[i + 3] ^ v3) * K;
                h0 ^= (v0 != orig) ? t0 : 0u;
                h1 ^= (v1 != orig) ? t1 : 0u;
                h2 ^= (v2 != orig) ? t2 : 0u;
                h3 ^= (v3 != orig) ? t3 : 0u;
            }
            uint64_t h = (h0 ^ h1) ^ (h2 ^ h3);
            for (; i < cells; i++) { const uint32_t v = cur[i]; if (v != orig) h ^= (ah[i] ^ v) * K; }
            return h ^ (h >> 29);
        }
        uint64_t h0 = 0, h1 = 0, h2 = 0, h3 = 0;
        for (; i + 4 <= cells; i += 4) {
            const uint32_t v0 = cur[i], v1 = cur[i + 1], v2 = cur[i + 2], v3 = cur[i + 3];
            const uint64_t t0 = (fold(wkey, base + i * 4)       ^ v0) * K;
            const uint64_t t1 = (fold(wkey, base + (i + 1) * 4) ^ v1) * K;
            const uint64_t t2 = (fold(wkey, base + (i + 2) * 4) ^ v2) * K;
            const uint64_t t3 = (fold(wkey, base + (i + 3) * 4) ^ v3) * K;
            h0 ^= (v0 != orig) ? t0 : 0u;
            h1 ^= (v1 != orig) ? t1 : 0u;
            h2 ^= (v2 != orig) ? t2 : 0u;
            h3 ^= (v3 != orig) ? t3 : 0u;
        }
        uint64_t h = (h0 ^ h1) ^ (h2 ^ h3);
        for (; i < cells; i++) { const uint32_t v = cur[i]; if (v != orig) h ^= (fold(wkey, base + i * 4) ^ v) * K; }
        return h ^ (h >> 29);
    }
    if (r->bytes == 8) {
        const uint64_t *GLEAN_RESTRICT cur = (const uint64_t *)r->base_ptr;
        const uint64_t orig = r->origin_raw;
        size_t i = 0;
        if (ah) {
            uint64_t h0 = 0, h1 = 0, h2 = 0, h3 = 0;
            for (; i + 4 <= cells; i += 4) {
                const uint64_t v0 = cur[i], v1 = cur[i + 1], v2 = cur[i + 2], v3 = cur[i + 3];
                const uint64_t t0 = (ah[i]     ^ v0) * K;
                const uint64_t t1 = (ah[i + 1] ^ v1) * K;
                const uint64_t t2 = (ah[i + 2] ^ v2) * K;
                const uint64_t t3 = (ah[i + 3] ^ v3) * K;
                h0 ^= (v0 != orig) ? t0 : 0u;
                h1 ^= (v1 != orig) ? t1 : 0u;
                h2 ^= (v2 != orig) ? t2 : 0u;
                h3 ^= (v3 != orig) ? t3 : 0u;
            }
            uint64_t h = (h0 ^ h1) ^ (h2 ^ h3);
            for (; i < cells; i++) { const uint64_t v = cur[i]; if (v != orig) h ^= (ah[i] ^ v) * K; }
            return h ^ (h >> 29);
        }
        uint64_t h0 = 0, h1 = 0, h2 = 0, h3 = 0;
        for (; i + 4 <= cells; i += 4) {
            const uint64_t v0 = cur[i], v1 = cur[i + 1], v2 = cur[i + 2], v3 = cur[i + 3];
            const uint64_t t0 = (fold(wkey, base + i * 8)       ^ v0) * K;
            const uint64_t t1 = (fold(wkey, base + (i + 1) * 8) ^ v1) * K;
            const uint64_t t2 = (fold(wkey, base + (i + 2) * 8) ^ v2) * K;
            const uint64_t t3 = (fold(wkey, base + (i + 3) * 8) ^ v3) * K;
            h0 ^= (v0 != orig) ? t0 : 0u;
            h1 ^= (v1 != orig) ? t1 : 0u;
            h2 ^= (v2 != orig) ? t2 : 0u;
            h3 ^= (v3 != orig) ? t3 : 0u;
        }
        uint64_t h = (h0 ^ h1) ^ (h2 ^ h3);
        for (; i < cells; i++) { const uint64_t v = cur[i]; if (v != orig) h ^= (fold(wkey, base + i * 8) ^ v) * K; }
        return h ^ (h >> 29);
    }
    uint64_t h = 0;
    if (r->bytes == 2) {
        const uint16_t *GLEAN_RESTRICT cur = (const uint16_t *)r->base_ptr;
        const uint16_t orig = (uint16_t)r->origin_raw;
        for (size_t i = 0; i < cells; i++) { const uint16_t v = cur[i]; if (v != orig) h ^= fold(fold(wkey, base + i * 2), v); }
    } else {
        const uint8_t *GLEAN_RESTRICT cur = (const uint8_t *)r->base_ptr;
        const uint8_t orig = (uint8_t)r->origin_raw;
        for (size_t i = 0; i < cells; i++) { const uint8_t v = cur[i]; if (v != orig) h ^= fold(fold(wkey, base + i), v); }
    }
    return h;
}

static inline uint64_t hash_tile64(const Reg *r, uint64_t wkey, uint32_t t) {
    const size_t base = r->off, cells = r->cells;
    const size_t lo = (size_t)t << 6;
    size_t hi = lo + 64u;
    if (hi > cells) hi = cells;
    const uint64_t *GLEAN_RESTRICT ah = r->addr_hash;
    const uint64_t K = UINT64_C(0x9E3779B97F4A7C15);
    if (r->bytes == 4) {
        const uint32_t *GLEAN_RESTRICT cur = (const uint32_t *)r->base_ptr;
        const uint32_t orig = (uint32_t)r->origin_raw;
        size_t i = lo;
        uint64_t h0 = 0, h1 = 0, h2 = 0, h3 = 0;
        if (ah) {
            for (; i + 4 <= hi; i += 4) {
                const uint32_t v0 = cur[i], v1 = cur[i + 1], v2 = cur[i + 2], v3 = cur[i + 3];
                const uint64_t t0 = (ah[i]     ^ v0) * K;
                const uint64_t t1 = (ah[i + 1] ^ v1) * K;
                const uint64_t t2 = (ah[i + 2] ^ v2) * K;
                const uint64_t t3 = (ah[i + 3] ^ v3) * K;
                h0 ^= (v0 != orig) ? t0 : 0u;
                h1 ^= (v1 != orig) ? t1 : 0u;
                h2 ^= (v2 != orig) ? t2 : 0u;
                h3 ^= (v3 != orig) ? t3 : 0u;
            }
            uint64_t h = (h0 ^ h1) ^ (h2 ^ h3);
            for (; i < hi; i++) { const uint32_t v = cur[i]; if (v != orig) h ^= (ah[i] ^ v) * K; }
            return h ^ (h >> 29);
        }
        for (; i + 4 <= hi; i += 4) {
            const uint32_t v0 = cur[i], v1 = cur[i + 1], v2 = cur[i + 2], v3 = cur[i + 3];
            const uint64_t t0 = (fold(wkey, base + i * 4)       ^ v0) * K;
            const uint64_t t1 = (fold(wkey, base + (i + 1) * 4) ^ v1) * K;
            const uint64_t t2 = (fold(wkey, base + (i + 2) * 4) ^ v2) * K;
            const uint64_t t3 = (fold(wkey, base + (i + 3) * 4) ^ v3) * K;
            h0 ^= (v0 != orig) ? t0 : 0u;
            h1 ^= (v1 != orig) ? t1 : 0u;
            h2 ^= (v2 != orig) ? t2 : 0u;
            h3 ^= (v3 != orig) ? t3 : 0u;
        }
        uint64_t h = (h0 ^ h1) ^ (h2 ^ h3);
        for (; i < hi; i++) { const uint32_t v = cur[i]; if (v != orig) h ^= (fold(wkey, base + i * 4) ^ v) * K; }
        return h ^ (h >> 29);
    }
    if (r->bytes == 8) {
        const uint64_t *GLEAN_RESTRICT cur = (const uint64_t *)r->base_ptr;
        const uint64_t orig = r->origin_raw;
        size_t i = lo;
        uint64_t h0 = 0, h1 = 0, h2 = 0, h3 = 0;
        if (ah) {
            for (; i + 4 <= hi; i += 4) {
                const uint64_t v0 = cur[i], v1 = cur[i + 1], v2 = cur[i + 2], v3 = cur[i + 3];
                const uint64_t t0 = (ah[i]     ^ v0) * K;
                const uint64_t t1 = (ah[i + 1] ^ v1) * K;
                const uint64_t t2 = (ah[i + 2] ^ v2) * K;
                const uint64_t t3 = (ah[i + 3] ^ v3) * K;
                h0 ^= (v0 != orig) ? t0 : 0u;
                h1 ^= (v1 != orig) ? t1 : 0u;
                h2 ^= (v2 != orig) ? t2 : 0u;
                h3 ^= (v3 != orig) ? t3 : 0u;
            }
            uint64_t h = (h0 ^ h1) ^ (h2 ^ h3);
            for (; i < hi; i++) { const uint64_t v = cur[i]; if (v != orig) h ^= (ah[i] ^ v) * K; }
            return h ^ (h >> 29);
        }
        for (; i + 4 <= hi; i += 4) {
            const uint64_t v0 = cur[i], v1 = cur[i + 1], v2 = cur[i + 2], v3 = cur[i + 3];
            const uint64_t t0 = (fold(wkey, base + i * 8)       ^ v0) * K;
            const uint64_t t1 = (fold(wkey, base + (i + 1) * 8) ^ v1) * K;
            const uint64_t t2 = (fold(wkey, base + (i + 2) * 8) ^ v2) * K;
            const uint64_t t3 = (fold(wkey, base + (i + 3) * 8) ^ v3) * K;
            h0 ^= (v0 != orig) ? t0 : 0u;
            h1 ^= (v1 != orig) ? t1 : 0u;
            h2 ^= (v2 != orig) ? t2 : 0u;
            h3 ^= (v3 != orig) ? t3 : 0u;
        }
        uint64_t h = (h0 ^ h1) ^ (h2 ^ h3);
        for (; i < hi; i++) { const uint64_t v = cur[i]; if (v != orig) h ^= (fold(wkey, base + i * 8) ^ v) * K; }
        return h ^ (h >> 29);
    }
    uint64_t h = 0;
    if (r->bytes == 2) {
        const uint16_t *GLEAN_RESTRICT cur = (const uint16_t *)r->base_ptr;
        const uint16_t orig = (uint16_t)r->origin_raw;
        for (size_t i = lo; i < hi; i++) { const uint16_t v = cur[i]; if (v != orig) h ^= fold(fold(wkey, base + i * 2), v); }
    } else {
        const uint8_t *GLEAN_RESTRICT cur = (const uint8_t *)r->base_ptr;
        const uint8_t orig = (uint8_t)r->origin_raw;
        for (size_t i = lo; i < hi; i++) { const uint8_t v = cur[i]; if (v != orig) h ^= fold(fold(wkey, base + i), v); }
    }
    return h;
}

static GN_NOINLINE uint64_t recompute_reg_stand_tiles(Reg *r, uint64_t wkey) {
    uint64_t *GLEAN_RESTRICT thp = r->tile_h;
    const size_t base = r->off, cells = r->cells;
    const uint64_t *GLEAN_RESTRICT ah = r->addr_hash;
    const uint64_t K = UINT64_C(0x9E3779B97F4A7C15);
    const uint32_t nt = r->fine_ntiles;
    uint64_t total = 0;
    if (r->bytes == 4 && ah) {
        const uint32_t *GLEAN_RESTRICT cur = (const uint32_t *)r->base_ptr;
        const uint32_t orig = (uint32_t)r->origin_raw;
        for (uint32_t t = 0; t < nt; t++) {
            const size_t lo = (size_t)t << 6;
            const size_t hi = (lo + 64u <= cells) ? (lo + 64u) : cells;
            size_t i = lo;
            uint64_t h0 = 0, h1 = 0, h2 = 0, h3 = 0;
            for (; i + 4 <= hi; i += 4) {
                const uint32_t v0 = cur[i], v1 = cur[i + 1], v2 = cur[i + 2], v3 = cur[i + 3];
                h0 ^= (v0 != orig) ? (ah[i]     ^ v0) * K : 0u;
                h1 ^= (v1 != orig) ? (ah[i + 1] ^ v1) * K : 0u;
                h2 ^= (v2 != orig) ? (ah[i + 2] ^ v2) * K : 0u;
                h3 ^= (v3 != orig) ? (ah[i + 3] ^ v3) * K : 0u;
            }
            uint64_t h = (h0 ^ h1) ^ (h2 ^ h3);
            for (; i < hi; i++) { const uint32_t v = cur[i]; if (v != orig) h ^= (ah[i] ^ v) * K; }
            const uint64_t th = h ^ (h >> 29);
            thp[t] = th; total ^= th;
        }
        return total;
    }
    if (r->bytes == 8 && ah) {
        const uint64_t *GLEAN_RESTRICT cur = (const uint64_t *)r->base_ptr;
        const uint64_t orig = r->origin_raw;
        for (uint32_t t = 0; t < nt; t++) {
            const size_t lo = (size_t)t << 6;
            const size_t hi = (lo + 64u <= cells) ? (lo + 64u) : cells;
            size_t i = lo;
            uint64_t h0 = 0, h1 = 0, h2 = 0, h3 = 0;
            for (; i + 4 <= hi; i += 4) {
                const uint64_t v0 = cur[i], v1 = cur[i + 1], v2 = cur[i + 2], v3 = cur[i + 3];
                h0 ^= (v0 != orig) ? (ah[i]     ^ v0) * K : 0u;
                h1 ^= (v1 != orig) ? (ah[i + 1] ^ v1) * K : 0u;
                h2 ^= (v2 != orig) ? (ah[i + 2] ^ v2) * K : 0u;
                h3 ^= (v3 != orig) ? (ah[i + 3] ^ v3) * K : 0u;
            }
            uint64_t h = (h0 ^ h1) ^ (h2 ^ h3);
            for (; i < hi; i++) { const uint64_t v = cur[i]; if (v != orig) h ^= (ah[i] ^ v) * K; }
            const uint64_t th = h ^ (h >> 29);
            thp[t] = th; total ^= th;
        }
        return total;
    }
    if (r->bytes == 4) {
        const uint32_t *GLEAN_RESTRICT cur = (const uint32_t *)r->base_ptr;
        const uint32_t orig = (uint32_t)r->origin_raw;
        for (uint32_t t = 0; t < nt; t++) {
            const size_t lo = (size_t)t << 6;
            const size_t hi = (lo + 64u <= cells) ? (lo + 64u) : cells;
            size_t i = lo;
            uint64_t h0 = 0, h1 = 0, h2 = 0, h3 = 0;
            for (; i + 4 <= hi; i += 4) {
                const uint32_t v0 = cur[i], v1 = cur[i + 1], v2 = cur[i + 2], v3 = cur[i + 3];
                h0 ^= (v0 != orig) ? (fold(wkey, base + i * 4)       ^ v0) * K : 0u;
                h1 ^= (v1 != orig) ? (fold(wkey, base + (i + 1) * 4) ^ v1) * K : 0u;
                h2 ^= (v2 != orig) ? (fold(wkey, base + (i + 2) * 4) ^ v2) * K : 0u;
                h3 ^= (v3 != orig) ? (fold(wkey, base + (i + 3) * 4) ^ v3) * K : 0u;
            }
            uint64_t h = (h0 ^ h1) ^ (h2 ^ h3);
            for (; i < hi; i++) { const uint32_t v = cur[i]; if (v != orig) h ^= (fold(wkey, base + i * 4) ^ v) * K; }
            const uint64_t th = h ^ (h >> 29);
            thp[t] = th; total ^= th;
        }
        return total;
    }
    if (r->bytes == 8) {
        const uint64_t *GLEAN_RESTRICT cur = (const uint64_t *)r->base_ptr;
        const uint64_t orig = r->origin_raw;
        for (uint32_t t = 0; t < nt; t++) {
            const size_t lo = (size_t)t << 6;
            const size_t hi = (lo + 64u <= cells) ? (lo + 64u) : cells;
            size_t i = lo;
            uint64_t h0 = 0, h1 = 0, h2 = 0, h3 = 0;
            for (; i + 4 <= hi; i += 4) {
                const uint64_t v0 = cur[i], v1 = cur[i + 1], v2 = cur[i + 2], v3 = cur[i + 3];
                h0 ^= (v0 != orig) ? (fold(wkey, base + i * 8)       ^ v0) * K : 0u;
                h1 ^= (v1 != orig) ? (fold(wkey, base + (i + 1) * 8) ^ v1) * K : 0u;
                h2 ^= (v2 != orig) ? (fold(wkey, base + (i + 2) * 8) ^ v2) * K : 0u;
                h3 ^= (v3 != orig) ? (fold(wkey, base + (i + 3) * 8) ^ v3) * K : 0u;
            }
            uint64_t h = (h0 ^ h1) ^ (h2 ^ h3);
            for (; i < hi; i++) { const uint64_t v = cur[i]; if (v != orig) h ^= (fold(wkey, base + i * 8) ^ v) * K; }
            const uint64_t th = h ^ (h >> 29);
            thp[t] = th; total ^= th;
        }
        return total;
    }
    for (uint32_t t = 0; t < nt; t++) {
        const uint64_t th = hash_tile64(r, wkey, t);
        thp[t] = th;
        total ^= th;
    }
    return total;
}

static GN_NOINLINE uint64_t flush_reg_fine_sparse(Reg *r, uint64_t wkey, uint64_t tiles) {
    r->seen_sparse = 1;
    if (r->tile_h_stale) {
        const uint64_t rh = recompute_reg_stand_tiles(r, wkey);
        r->tile_h_stale = 0;
        memset(r->fine_dirty, 0, r->fine_nwords * sizeof(uint64_t));
        r->fine_has_sparse = 0;
        return rh;
    }
    uint64_t rh = r->stand;
    uint64_t *GLEAN_RESTRICT thp = r->tile_h;
    uint64_t sw = tiles;
    while (sw) {
        const unsigned widx = (unsigned)GLEAN_CTZ64(sw);
        sw &= sw - 1u;
        uint64_t dw = r->fine_dirty[widx];
        r->fine_dirty[widx] = 0;
        const uint32_t tbase = (uint32_t)widx << 6;
        while (dw) {
            const unsigned bit = (unsigned)GLEAN_CTZ64(dw);
            dw &= dw - 1u;
            const uint32_t t = tbase | (uint32_t)bit;
            const uint64_t nt = hash_tile64(r, wkey, t);
            rh ^= thp[t] ^ nt;
            thp[t] = nt;
        }
    }
    r->fine_has_sparse = 0;
    return rh;
}

static void flush_world(World *w) {
    uint64_t h = w->stand;
    const uint64_t wkey = w->key;
    for (size_t k = 0; k < w->regs; k++) {
        Reg *r = &w->reg[k];
        uint64_t tiles = r->dirty_tiles;
        if (!tiles) continue;
        h ^= r->stand;
        if (r->fine_all_dirty) {
            uint64_t rh;
            if (!r->seen_sparse) {
                rh = recompute_reg_stand(r, wkey);
                r->tile_h_stale = 1;
            } else {
                rh = recompute_reg_stand_tiles(r, wkey);
                r->tile_h_stale = 0;
            }
            if (r->fine_has_sparse) {
                memset(r->fine_dirty, 0, r->fine_nwords * sizeof(uint64_t));
                r->fine_has_sparse = 0;
            }
            r->fine_all_dirty = 0;
            r->stand = rh;
            h ^= rh;
            r->dirty_tiles = 0;
            continue;
        }
        if (r->fine_ntiles) {
            const uint64_t rh = flush_reg_fine_sparse(r, wkey, tiles);
            r->stand = rh;
            h ^= rh;
            r->dirty_tiles = 0;
            continue;
        }
        const size_t base = r->off, cells = r->cells;
        const size_t tile_sz = (size_t)1u << r->tile_shift;
        const unsigned ntiles = (unsigned)((cells + tile_sz - 1u) >> r->tile_shift);
        const unsigned ndirty = popcnt64(tiles);
        if (cells == 1u) {
            uint64_t v = 0;
            if (r->bytes == 8) v = *(const uint64_t *)r->base_ptr;
            else if (r->bytes == 4) v = *(const uint32_t *)r->base_ptr;
            else if (r->bytes == 2) v = *(const uint16_t *)r->base_ptr;
            else v = *(const uint8_t *)r->base_ptr;
            const uint64_t rh = v != r->origin_raw ? fold(r->addr_hash ? r->addr_hash[0] : fold(wkey, base), v) : 0;
            r->stand = rh;
            h ^= rh;
            r->shadow_stale = 1;
            r->dirty_tiles = 0;
            continue;
        }
        if (r->shadow_stale || ndirty * 2u >= ntiles || cells <= 64u) {
            const uint64_t rh = recompute_reg_stand(r, wkey);
            if (r->shadow_stale && ndirty * 4u < ntiles && cells > 256u) {
                memcpy(r->shadow_ptr, r->base_ptr, cells * (size_t)r->bytes);
                r->shadow_stale = 0;
            } else {
                r->shadow_stale = 1;
            }
            r->stand = rh;
            h ^= rh;
            r->dirty_tiles = 0;
            continue;
        }
        uint64_t rh = r->stand;
        const unsigned char *mem = r->base_ptr;
        unsigned char *sh = r->shadow_ptr;
        const uint64_t *GLEAN_RESTRICT ah = r->addr_hash;
        while (tiles) {
            const unsigned t0 = (unsigned)GLEAN_CTZ64(tiles);
            const uint64_t shifted = tiles >> t0;
            const unsigned run = (~shifted) ? (unsigned)GLEAN_CTZ64(~shifted) : (64u - t0);
            const uint64_t clear_mask = (run >= 64u) ? UINT64_MAX : (((UINT64_C(1) << run) - 1u) << t0);
            tiles &= ~clear_mask;
            const size_t lo = (size_t)t0 * tile_sz;
            if (lo >= cells) continue;
            size_t hi = (size_t)(t0 + run) * tile_sz;
            if (hi > cells) hi = cells;
            if (r->bytes == 4) {
                const uint32_t *GLEAN_RESTRICT cur = (const uint32_t *)mem;
                uint32_t *GLEAN_RESTRICT old = (uint32_t *)sh;
                const uint32_t orig = (uint32_t)r->origin_raw;
                size_t i = lo;
                uint64_t h0 = 0, h1 = 0, h2 = 0, h3 = 0;
                for (; i + 4 <= hi; i += 4) {
                    const uint32_t n0 = cur[i], o0 = old[i];
                    const uint32_t n1 = cur[i + 1], o1 = old[i + 1];
                    const uint32_t n2 = cur[i + 2], o2 = old[i + 2];
                    const uint32_t n3 = cur[i + 3], o3 = old[i + 3];
                    const uint32_t d0 = n0 ^ o0, d1 = n1 ^ o1, d2 = n2 ^ o2, d3 = n3 ^ o3;
                    if (!(d0 | d1 | d2 | d3)) continue;
                    if (d0) { old[i] = n0; const uint64_t a = ah ? ah[i] : fold(wkey, base + i * 4); h0 ^= (o0 != orig ? fold(a, o0) : 0) ^ (n0 != orig ? fold(a, n0) : 0); }
                    if (d1) { old[i + 1] = n1; const uint64_t a = ah ? ah[i + 1] : fold(wkey, base + (i + 1) * 4); h1 ^= (o1 != orig ? fold(a, o1) : 0) ^ (n1 != orig ? fold(a, n1) : 0); }
                    if (d2) { old[i + 2] = n2; const uint64_t a = ah ? ah[i + 2] : fold(wkey, base + (i + 2) * 4); h2 ^= (o2 != orig ? fold(a, o2) : 0) ^ (n2 != orig ? fold(a, n2) : 0); }
                    if (d3) { old[i + 3] = n3; const uint64_t a = ah ? ah[i + 3] : fold(wkey, base + (i + 3) * 4); h3 ^= (o3 != orig ? fold(a, o3) : 0) ^ (n3 != orig ? fold(a, n3) : 0); }
                }
                rh ^= h0 ^ h1 ^ h2 ^ h3;
                for (; i < hi; i++) {
                    const uint32_t nv = cur[i], ov = old[i];
                    if (nv != ov) { old[i] = nv; const uint64_t a = ah ? ah[i] : fold(wkey, base + i * 4); rh ^= (ov != orig ? fold(a, ov) : 0) ^ (nv != orig ? fold(a, nv) : 0); }
                }
            } else if (r->bytes == 8) {
                const uint64_t *GLEAN_RESTRICT cur = (const uint64_t *)mem;
                uint64_t *GLEAN_RESTRICT old = (uint64_t *)sh;
                const uint64_t orig = r->origin_raw;
                size_t i = lo;
                uint64_t h0 = 0, h1 = 0, h2 = 0, h3 = 0;
                for (; i + 4 <= hi; i += 4) {
                    const uint64_t n0 = cur[i], o0 = old[i];
                    const uint64_t n1 = cur[i + 1], o1 = old[i + 1];
                    const uint64_t n2 = cur[i + 2], o2 = old[i + 2];
                    const uint64_t n3 = cur[i + 3], o3 = old[i + 3];
                    const uint64_t d0 = n0 ^ o0, d1 = n1 ^ o1, d2 = n2 ^ o2, d3 = n3 ^ o3;
                    if (!(d0 | d1 | d2 | d3)) continue;
                    if (d0) { old[i] = n0; const uint64_t a = ah ? ah[i] : fold(wkey, base + i * 8); h0 ^= (o0 != orig ? fold(a, o0) : 0) ^ (n0 != orig ? fold(a, n0) : 0); }
                    if (d1) { old[i + 1] = n1; const uint64_t a = ah ? ah[i + 1] : fold(wkey, base + (i + 1) * 8); h1 ^= (o1 != orig ? fold(a, o1) : 0) ^ (n1 != orig ? fold(a, n1) : 0); }
                    if (d2) { old[i + 2] = n2; const uint64_t a = ah ? ah[i + 2] : fold(wkey, base + (i + 2) * 8); h2 ^= (o2 != orig ? fold(a, o2) : 0) ^ (n2 != orig ? fold(a, n2) : 0); }
                    if (d3) { old[i + 3] = n3; const uint64_t a = ah ? ah[i + 3] : fold(wkey, base + (i + 3) * 8); h3 ^= (o3 != orig ? fold(a, o3) : 0) ^ (n3 != orig ? fold(a, n3) : 0); }
                }
                rh ^= h0 ^ h1 ^ h2 ^ h3;
                for (; i < hi; i++) {
                    const uint64_t nv = cur[i], ov = old[i];
                    if (nv != ov) { old[i] = nv; const uint64_t a = ah ? ah[i] : fold(wkey, base + i * 8); rh ^= (ov != orig ? fold(a, ov) : 0) ^ (nv != orig ? fold(a, nv) : 0); }
                }
            } else if (r->bytes == 2) {
                const uint16_t *GLEAN_RESTRICT cur = (const uint16_t *)mem;
                uint16_t *GLEAN_RESTRICT old = (uint16_t *)sh;
                const uint16_t orig = (uint16_t)r->origin_raw;
                for (size_t i = lo; i < hi; i++) {
                    const uint16_t nv = cur[i], ov = old[i];
                    if (nv != ov) { old[i] = nv; const uint64_t a = fold(wkey, base + i * 2); rh ^= (ov != orig ? fold(a, ov) : 0) ^ (nv != orig ? fold(a, nv) : 0); }
                }
            } else {
                const uint8_t *GLEAN_RESTRICT cur = (const uint8_t *)mem;
                uint8_t *GLEAN_RESTRICT old = (uint8_t *)sh;
                const uint8_t orig = (uint8_t)r->origin_raw;
                for (size_t i = lo; i < hi; i++) {
                    const uint8_t nv = cur[i], ov = old[i];
                    if (nv != ov) { old[i] = nv; const uint64_t a = fold(wkey, base + i); rh ^= (ov != orig ? fold(a, ov) : 0) ^ (nv != orig ? fold(a, nv) : 0); }
                }
            }
        }
        r->stand = rh;
        h ^= rh;
        r->dirty_tiles = 0;
    }
    w->stand = h;
    w->dirty = 0;
}

// the same, kept as the laws change it: the nest's root and what every world came to
static uint64_t standing(void) {
    uint64_t h = M.nest ? glean_nest_settle(M.nest) : 0;
    for (size_t k = 0; k < nworlds; k++) {
        if (worlds[k].dirty) flush_world(&worlds[k]);
        h ^= worlds[k].stand;
    }
    return h;
}

// ---------------------------------------------------------------- registers

static inline uint64_t fit(const Reg *r, uint64_t v) {
    switch (r->bytes << 1 | r->sign) {
    case 2: return (uint8_t)v; case 3: return (uint64_t)(int64_t)(int8_t)v;
    case 4: return (uint16_t)v; case 5: return (uint64_t)(int64_t)(int16_t)v;
    case 8: return (uint32_t)v; case 9: return (uint64_t)(int64_t)(int32_t)v;
    default: return v;
    }
}
static inline uint64_t load_cell(const Reg *r, size_t idx) {
    const unsigned char *base = r->base_ptr;
    switch (r->bytes << 1 | r->sign) {
    case 2: return ((const uint8_t *)base)[idx];
    case 3: return (uint64_t)(int64_t)((const int8_t *)base)[idx];
    case 4: return ((const uint16_t *)base)[idx];
    case 5: return (uint64_t)(int64_t)((const int16_t *)base)[idx];
    case 8: return ((const uint32_t *)base)[idx];
    case 9: return (uint64_t)(int64_t)((const int32_t *)base)[idx];
    default: return ((const uint64_t *)base)[idx];
    }
}
static inline void store_cell(Reg *r, size_t idx, uint64_t v) {
    unsigned char *base = r->base_ptr;
    switch (r->bytes) {
    case 1: ((uint8_t *)base)[idx] = (uint8_t)v; break;
    case 2: ((uint16_t *)base)[idx] = (uint16_t)v; break;
    case 4: ((uint32_t *)base)[idx] = (uint32_t)v; break;
    default: ((uint64_t *)base)[idx] = v; break;
    }
    mark_dirty(r, idx);
}
static _Noreturn void past(const Reg *r, uint64_t i, uint64_t n) { stop("%s: %s[%" PRId64 "] is past the %" PRIu64 " that are %s", M.law, r->name, (int64_t)i, n, r->lent ? "borrowed" : "laid"); }
static _Noreturn void nothing(void) { stop("%s: a number is divided by nothing", M.law); }

static inline uint64_t conv(int t, uint64_t v) { return t == I32 ? (uint64_t)(int64_t)(int32_t)v : t == U32 ? (uint32_t)v : v; }
static inline int same(int ta, uint64_t a, int tb, uint64_t b) { const int t = ta > tb ? ta : tb; return conv(t, a) == conv(t, b); }
#define I(x) ((uint64_t)(int64_t)(int32_t)(x))
#define U(x) ((uint64_t)(uint32_t)(x))

// branchless zero-division exact Euclidean quotient & remainder for positive divisor m > 0
static inline int64_t ediv_const(int64_t a, int64_t m, uint64_t mu, int shift, int64_t *rem_out) {
    if (shift >= 0) {
        const uint64_t mask = (UINT64_C(1) << shift) - 1u;
        *rem_out = (int64_t)((uint64_t)a & mask);
        return glean_ashr64(a, (unsigned)shift);
    }
    if (m == 1) { *rem_out = 0; return a; }
    return glean_ediv_barrett(a, (uint64_t)m, mu, rem_out);
}

// Fast bit-exact CPU Q32 helpers: clzll + hardware sqrtsd seed + bounded exact 128-bit certificate (0 or 1 divq vs 7 divqs)
static inline uint64_t vm_isqrt64(uint64_t x) {
    if (x == 0u) return 0u;
    uint64_t r = (uint64_t)GLEAN_SQRTD((double)x);
    if (r > UINT32_MAX) r = UINT32_MAX;
    for (int g = 0; g < 4 && r * r > x; g++) r--;
    for (int g = 0; g < 4 && r < UINT32_MAX && (r + 1u) * (r + 1u) <= x; g++) r++;
    if (r * r > x || (r < UINT32_MAX && (r + 1u) * (r + 1u) <= x))
        return glean_root128((unsigned __int128)x);
    return r;
}

static inline uint64_t vm_root128(unsigned __int128 n) {
    const uint64_t hi = (uint64_t)(n >> 64);
    if (!hi) return vm_isqrt64((uint64_t)n);
    if (hi < (UINT64_C(1) << 40)) {
        const double dn = (double)hi * 18446744073709551616.0 + (double)(uint64_t)n;
        uint64_t r = (uint64_t)GLEAN_SQRTD(dn);
        for (int g = 0; g < 4 && (unsigned __int128)r * r > n; g++) r--;
        for (int g = 0; g < 4 && (unsigned __int128)(r + 1u) * (r + 1u) <= n; g++) r++;
        if ((unsigned __int128)r * r > n || (unsigned __int128)(r + 1u) * (r + 1u) <= n)
            return glean_root128(n);
        return r;
    }
    const int lz = GLEAN_CLZ64(hi);
    const int sh = (lz >> 1) * 2;
    const unsigned __int128 nn = n << sh;
    const uint64_t nh = (uint64_t)(nn >> 64), nl = (uint64_t)nn;
    const double d = GLEAN_SQRTD((double)nh);
    uint64_t r = (d >= 4294967295.9999995) ? UINT64_MAX : (uint64_t)(d * 4294967296.0);
    if (nh < r) {
        const uint64_t q = glean_div128(nh, nl, r);
        r = (uint64_t)(((unsigned __int128)r + q) >> 1);
    }
    r >>= (sh >> 1);
    for (int g = 0; g < 4 && (unsigned __int128)r * r > n; g++) r--;
    for (int g = 0; g < 4 && r < UINT64_MAX && (unsigned __int128)(r + 1u) * (r + 1u) <= n; g++) r++;
    if ((unsigned __int128)r * r > n || (r < UINT64_MAX && (unsigned __int128)(r + 1u) * (r + 1u) <= n))
        return glean_root128(n);
    return r;
}

static inline int64_t vm_sqrtq(int64_t a) {
    return a <= 0 ? 0 : (int64_t)vm_root128((unsigned __int128)(uint64_t)a << 32);
}

static inline int64_t vm_hypq(int64_t a, int64_t b) {
    const uint64_t x = a < 0 ? 0 - (uint64_t)a : (uint64_t)a;
    const uint64_t y = b < 0 ? 0 - (uint64_t)b : (uint64_t)b;
    if ((x | y) >> 62)
        return (int64_t)(vm_root128((unsigned __int128)(x >> 1) * (x >> 1) + (unsigned __int128)(y >> 1) * (y >> 1)) << 1);
    return (int64_t)vm_root128((unsigned __int128)x * x + (unsigned __int128)y * y);
}

static inline int64_t vm_rootq(int64_t a, int64_t b) {
    if (a == 0 || b == 0 || (a < 0) != (b < 0)) return 0;
    const uint64_t ua = a < 0 ? 0 - (uint64_t)a : (uint64_t)a;
    const uint64_t ub = b < 0 ? 0 - (uint64_t)b : (uint64_t)b;
    return (int64_t)vm_root128((unsigned __int128)ua * ub);
}

static inline int64_t vm_divq(int64_t a, int64_t b) {
    if (b == 0) return 0;
    const uint64_t ua = a < 0 ? 0 - (uint64_t)a : (uint64_t)a;
    const uint64_t ub = b < 0 ? 0 - (uint64_t)b : (uint64_t)b;
    const uint64_t most = UINT64_MAX >> 1;
    uint64_t q;
    if ((ua >> 32) >= ub) q = most;
    else if ((ua >> 32) == 0u) q = (ua << 32) / ub;
    else q = glean_div128(ua >> 32, ua << 32, ub);
    if (q > most) q = most;
    return (a < 0) != (b < 0) ? -(int64_t)q : (int64_t)q;
}

static int64_t vm_sqrtq_fn(int64_t a) { return vm_sqrtq(a); }
static int64_t vm_hypq_fn(int64_t a, int64_t b) { return vm_hypq(a, b); }
static int64_t vm_rootq_fn(int64_t a, int64_t b) { return vm_rootq(a, b); }
static int64_t vm_divq_fn(int64_t a, int64_t b) { return vm_divq(a, b); }

enum Exact1Op {
    EX1_SQRTQ = 1, EX1_LOG2Q, EX1_SQRTD,
    EX1_FTOD, EX1_DTOF, EX1_ITOF, EX1_LTOF, EX1_ITOD, EX1_LTOD,
    EX1_FTOI, EX1_FTOL, EX1_DTOI, EX1_DTOL,
    EX1_CLZ32, EX1_CLZ64, EX1_CTZ32, EX1_CTZ64, EX1_POPC32, EX1_POPC64
};
enum Exact2Op {
    EX2_MULQ = 1, EX2_DIVQ, EX2_HYPQ, EX2_ROOTQ,
    EX2_ADDF, EX2_SUBF, EX2_MULF, EX2_DIVF, EX2_REMF, EX2_CMPF,
    EX2_ADDD, EX2_SUBD, EX2_MULD, EX2_DIVD, EX2_REMD, EX2_CMPD,
    EX2_MULHI64, EX2_ROTL32, EX2_ROTR32, EX2_ROTL64, EX2_ROTR64
};
enum Exact3Op {
    EX3_FMAF = 1, EX3_FMAD, EX3_MOD_ADD, EX3_MOD_SUB
};

static int find_word(const char *name, size_t argc, void **fn_out, int *ex_out) {
    *ex_out = 0;
    if (argc == 1) {
        if (!strcmp(name, "sqrtq"))  { *fn_out = (void *)vm_sqrtq_fn;  *ex_out = EX1_SQRTQ;  return 1; }
        if (!strcmp(name, "log2q"))  { *fn_out = (void *)glean_log2q;  *ex_out = EX1_LOG2Q;  return 1; }
        if (!strcmp(name, "sqrtd"))  { *fn_out = (void *)glean_sqrtd;  *ex_out = EX1_SQRTD;  return 1; }
        if (!strcmp(name, "ftod"))   { *fn_out = (void *)glean_ftod;   *ex_out = EX1_FTOD;   return 1; }
        if (!strcmp(name, "dtof"))   { *fn_out = (void *)glean_dtof;   *ex_out = EX1_DTOF;   return 1; }
        if (!strcmp(name, "itof"))   { *fn_out = (void *)glean_itof;   *ex_out = EX1_ITOF;   return 1; }
        if (!strcmp(name, "ltof"))   { *fn_out = (void *)glean_ltof;   *ex_out = EX1_LTOF;   return 1; }
        if (!strcmp(name, "itod"))   { *fn_out = (void *)glean_itod;   *ex_out = EX1_ITOD;   return 1; }
        if (!strcmp(name, "ltod"))   { *fn_out = (void *)glean_ltod;   *ex_out = EX1_LTOD;   return 1; }
        if (!strcmp(name, "ftoi"))   { *fn_out = (void *)glean_ftoi;   *ex_out = EX1_FTOI;   return 1; }
        if (!strcmp(name, "ftol"))   { *fn_out = (void *)glean_ftol;   *ex_out = EX1_FTOL;   return 1; }
        if (!strcmp(name, "dtoi"))   { *fn_out = (void *)glean_dtoi;   *ex_out = EX1_DTOI;   return 1; }
        if (!strcmp(name, "dtol"))   { *fn_out = (void *)glean_dtol;   *ex_out = EX1_DTOL;   return 1; }
        if (!strcmp(name, "clz32"))  { *fn_out = (void *)glean_clz32;  *ex_out = EX1_CLZ32;  return 1; }
        if (!strcmp(name, "clz64"))  { *fn_out = (void *)glean_clz64;  *ex_out = EX1_CLZ64;  return 1; }
        if (!strcmp(name, "ctz32"))  { *fn_out = (void *)glean_ctz32;  *ex_out = EX1_CTZ32;  return 1; }
        if (!strcmp(name, "ctz64"))  { *fn_out = (void *)glean_ctz64;  *ex_out = EX1_CTZ64;  return 1; }
        if (!strcmp(name, "popc32")) { *fn_out = (void *)glean_popc32; *ex_out = EX1_POPC32; return 1; }
        if (!strcmp(name, "popc64")) { *fn_out = (void *)glean_popc64; *ex_out = EX1_POPC64; return 1; }
        return 0;
    }
    if (argc == 2) {
        if (!strcmp(name, "mulq"))    { *fn_out = (void *)glean_mulq;    *ex_out = EX2_MULQ;    return 1; }
        if (!strcmp(name, "divq"))    { *fn_out = (void *)vm_divq_fn;    *ex_out = EX2_DIVQ;    return 1; }
        if (!strcmp(name, "hypq"))    { *fn_out = (void *)vm_hypq_fn;    *ex_out = EX2_HYPQ;    return 1; }
        if (!strcmp(name, "rootq"))   { *fn_out = (void *)vm_rootq_fn;   *ex_out = EX2_ROOTQ;   return 1; }
        if (!strcmp(name, "addf"))    { *fn_out = (void *)glean_addf;    *ex_out = EX2_ADDF;    return 1; }
        if (!strcmp(name, "subf"))    { *fn_out = (void *)glean_subf;    *ex_out = EX2_SUBF;    return 1; }
        if (!strcmp(name, "mulf"))    { *fn_out = (void *)glean_mulf;    *ex_out = EX2_MULF;    return 1; }
        if (!strcmp(name, "divf"))    { *fn_out = (void *)glean_divf;    *ex_out = EX2_DIVF;    return 1; }
        if (!strcmp(name, "remf"))    { *fn_out = (void *)glean_remf;    *ex_out = EX2_REMF;    return 1; }
        if (!strcmp(name, "cmpf"))    { *fn_out = (void *)glean_cmpf;    *ex_out = EX2_CMPF;    return 1; }
        if (!strcmp(name, "addd"))    { *fn_out = (void *)glean_addd;    *ex_out = EX2_ADDD;    return 1; }
        if (!strcmp(name, "subd"))    { *fn_out = (void *)glean_subd;    *ex_out = EX2_SUBD;    return 1; }
        if (!strcmp(name, "muld"))    { *fn_out = (void *)glean_muld;    *ex_out = EX2_MULD;    return 1; }
        if (!strcmp(name, "divd"))    { *fn_out = (void *)glean_divd;    *ex_out = EX2_DIVD;    return 1; }
        if (!strcmp(name, "remd"))    { *fn_out = (void *)glean_remd;    *ex_out = EX2_REMD;    return 1; }
        if (!strcmp(name, "cmpd"))    { *fn_out = (void *)glean_cmpd;    *ex_out = EX2_CMPD;    return 1; }
        if (!strcmp(name, "addl"))    { *fn_out = (void *)glean_addl;    return 1; }
        if (!strcmp(name, "subl"))    { *fn_out = (void *)glean_subl;    return 1; }
        if (!strcmp(name, "mull"))    { *fn_out = (void *)glean_mull;    return 1; }
        if (!strcmp(name, "shll"))    { *fn_out = (void *)glean_shll;    return 1; }
        if (!strcmp(name, "shrl"))    { *fn_out = (void *)glean_shrl;    return 1; }
        if (!strcmp(name, "mulhi64")) { *fn_out = (void *)glean_mulhi64; *ex_out = EX2_MULHI64; return 1; }
        if (!strcmp(name, "rotl32"))  { *fn_out = (void *)glean_rotl32;  *ex_out = EX2_ROTL32;  return 1; }
        if (!strcmp(name, "rotr32"))  { *fn_out = (void *)glean_rotr32;  *ex_out = EX2_ROTR32;  return 1; }
        if (!strcmp(name, "rotl64"))  { *fn_out = (void *)glean_rotl64;  *ex_out = EX2_ROTL64;  return 1; }
        if (!strcmp(name, "rotr64"))  { *fn_out = (void *)glean_rotr64;  *ex_out = EX2_ROTR64;  return 1; }
        return 0;
    }
    if (argc == 3) {
        if (!strcmp(name, "fmaf"))    { *fn_out = (void *)glean_fmaf;    *ex_out = EX3_FMAF;    return 1; }
        if (!strcmp(name, "fmad"))    { *fn_out = (void *)glean_fmad;    *ex_out = EX3_FMAD;    return 1; }
        if (!strcmp(name, "mod_add")) { *fn_out = (void *)glean_mod_add; *ex_out = EX3_MOD_ADD; return 1; }
        if (!strcmp(name, "mod_sub")) { *fn_out = (void *)glean_mod_sub; *ex_out = EX3_MOD_SUB; return 1; }
    }
    return 0;
}

static int is_binop(const char *f) {
    if (!f[0]) return 0;
    if (!f[1]) {
        const char c = f[0];
        return c == '*' || c == '/' || c == '%' || c == '+' || c == '-' || c == '<' || c == '>' || c == '&' || c == '^' || c == '|';
    }
    if (!f[2]) {
        return !strcmp(f, "<<") || !strcmp(f, ">>") || !strcmp(f, "<=") || !strcmp(f, ">=") ||
               !strcmp(f, "==") || !strcmp(f, "!=") || !strcmp(f, "&&") || !strcmp(f, "||");
    }
    return 0;
}

// ---------------------------------------------------------------- IR construction & exact algebraic simplification

typedef struct { const char *name; int slot, t, is_u31; const Node *is; } Name;
typedef struct { Reg *r; int wire, wires; } Lent;
typedef struct { World *world; const char *law; Name name[256]; int names, floor; Lent lent[32]; int lents; int slots, top; } Ctx;

static _Noreturn void refuse(const Ctx *c, const char *f, ...) {
    char why[400]; va_list a; va_start(a, f); vsnprintf(why, sizeof why, f, a); va_end(a);
    die("%s: %s", c->law, why); exit(1);
}
static void push_name(Ctx *c, Name nm) {
    if (c->names >= 256) refuse(c, "too many names are in use at once");
    c->name[c->names++] = nm;
}
static Node *node(int kind, int t) { Node *n = vm_alloc(sizeof *n); n->kind = kind; n->t = t; return n; }
static const Node *num(int t, uint64_t k) { Node *n = node(NK_NUM, t); n->k = k; n->is_u31 = (k <= 0x7fffffffULL); return n; }
static int counted(const Node *n) { return n->kind == NK_NUM; }

static int is_pure(const Node *n) {
    if (!n) return 1;
    switch (n->kind) {
    case NK_NUM: case NK_VAR: return 1;
    case NK_I32: case NK_U32: case NK_NOT: case NK_NEG_W: case NK_NEG_I: case NK_NEG_U: case NK_INV_W: case NK_INV_U:
        return is_pure(n->a);
    case NK_ADD_W: case NK_ADD_I: case NK_ADD_U:
    case NK_SUB_W: case NK_SUB_I: case NK_SUB_U:
    case NK_MUL_W: case NK_MUL_I: case NK_MUL_U:
    case NK_BAND: case NK_BXOR: case NK_BOR:
    case NK_SHL_I: case NK_SHL_U: case NK_SHL_W:
    case NK_SHR_I: case NK_SHR_U: case NK_SHR_L: case NK_SHR_W:
    case NK_LT_S: case NK_LT_U: case NK_LE_S: case NK_LE_U:
    case NK_GT_S: case NK_GT_U: case NK_GE_S: case NK_GE_U:
    case NK_EQ: case NK_NE: case NK_AND: case NK_OR:
        return is_pure(n->a) && is_pure(n->b);
    case NK_IF:
        return is_pure(n->a) && is_pure(n->b) && is_pure(n->c);
    case NK_WORD1:
        return is_pure(n->a);
    case NK_WORD2:
        return is_pure(n->a) && is_pure(n->b);
    case NK_WORD3:
        return is_pure(n->a) && is_pure(n->b) && is_pure(n->c);
    default:
        return 0;
    }
}

static uint64_t eval_const_node(const Node *n) {
    const uint64_t a = n->a ? n->a->k : 0, b = n->b ? n->b->k : 0;
    switch (n->kind) {
    case NK_NUM: return n->k;
    case NK_I32: return I(a); case NK_U32: return U(a);
    case NK_ADD_W: return a + b; case NK_ADD_I: return I(a + b); case NK_ADD_U: return U(a + b);
    case NK_SUB_W: return a - b; case NK_SUB_I: return I(a - b); case NK_SUB_U: return U(a - b);
    case NK_MUL_W: return a * b; case NK_MUL_I: return I(a * b); case NK_MUL_U: return U(a * b);
    case NK_BAND: return a & b; case NK_BXOR: return a ^ b; case NK_BOR: return a | b;
    case NK_SHL_I: return I((uint32_t)a << (b & 31)); case NK_SHL_U: return U((uint32_t)a << (b & 31)); case NK_SHL_W: return a << (b & 63);
    case NK_SHR_I: return I((int32_t)a >> (b & 31)); case NK_SHR_U: return U((uint32_t)a >> (b & 31));
    case NK_SHR_L: return (uint64_t)((int64_t)a >> (b & 63)); case NK_SHR_W: return a >> (b & 63);
    case NK_LT_S: return (uint64_t)((int64_t)a < (int64_t)b); case NK_LT_U: return (uint64_t)(a < b);
    case NK_LE_S: return (uint64_t)((int64_t)a <= (int64_t)b); case NK_LE_U: return (uint64_t)(a <= b);
    case NK_GT_S: return (uint64_t)((int64_t)a > (int64_t)b); case NK_GT_U: return (uint64_t)(a > b);
    case NK_GE_S: return (uint64_t)((int64_t)a >= (int64_t)b); case NK_GE_U: return (uint64_t)(a >= b);
    case NK_EQ: return (uint64_t)(a == b); case NK_NE: return (uint64_t)(a != b);
    case NK_AND: return (uint64_t)(a && b); case NK_OR: return (uint64_t)(a || b); case NK_NOT: return (uint64_t)(!a);
    case NK_NEG_W: return 0 - a; case NK_NEG_I: return I(0 - a); case NK_NEG_U: return U(0 - a);
    case NK_INV_W: return ~a; case NK_INV_U: return (uint32_t)~a;
    default: return 0;
    }
}

static const Node *settled(Node *n) {             // what is made of numbers alone is a number
    if ((n->a && !counted(n->a)) || (n->b && !counted(n->b)) || (n->c && !counted(n->c))) return n;
    n->k = eval_const_node(n);
    n->kind = NK_NUM; n->a = n->b = n->c = NULL;
    n->is_u31 = (n->k <= 0x7fffffffULL);
    return n;
}

static const Node *to(int t, const Node *a) {
    if (a->t == t) return a;
    if (t >= I64) { Node *n = vm_alloc(sizeof *n); *n = *a; n->t = t; return n; }
    Node *n = node(t == I32 ? NK_I32 : NK_U32, t); n->a = a;
    if (a->is_u31) n->is_u31 = 1;
    return settled(n);
}

static const Node *two(const Ctx *c, const char *op, const Node *a, const Node *b) {
    const int shift = !strcmp(op, "<<") || !strcmp(op, ">>"), t = shift ? a->t : a->t > b->t ? a->t : b->t;
    Node *n = node(NK_NUM, t);
    if (!strcmp(op, "&&") || !strcmp(op, "||")) {
        n->kind = op[0] == '&' ? NK_AND : NK_OR; n->t = I32; n->is_u31 = 1; n->a = a; n->b = b;
        if (counted(a)) {
            if (n->kind == NK_AND && !a->k) return num(I32, 0);
            if (n->kind == NK_OR && a->k) return num(I32, 1);
        }
        return settled(n);
    }
    n->a = shift ? a : to(t, a); n->b = shift ? b : to(t, b);
    if (!strcmp(op, "+")) n->kind = t == I32 ? NK_ADD_I : t == U32 ? NK_ADD_U : NK_ADD_W;
    else if (!strcmp(op, "-")) n->kind = t == I32 ? NK_SUB_I : t == U32 ? NK_SUB_U : NK_SUB_W;
    else if (!strcmp(op, "*")) n->kind = t == I32 ? NK_MUL_I : t == U32 ? NK_MUL_U : NK_MUL_W;
    else if (!strcmp(op, "/")) { n->kind = t == I32 ? NK_DIV_I : t == U32 ? NK_DIV_U : t == I64 ? NK_DIV_L : NK_DIV_W; return n; }
    else if (!strcmp(op, "%")) { n->kind = t == I32 ? NK_MOD_I : t == U32 ? NK_MOD_U : t == I64 ? NK_MOD_L : NK_MOD_W; return n; }
    else if (!strcmp(op, "<<")) n->kind = t == I32 ? NK_SHL_I : t == U32 ? NK_SHL_U : NK_SHL_W;
    else if (!strcmp(op, ">>")) n->kind = t == I32 ? NK_SHR_I : t == U32 ? NK_SHR_U : t == I64 ? NK_SHR_L : NK_SHR_W;
    else if (!strcmp(op, "&")) { n->kind = NK_BAND; n->is_u31 = (n->a->is_u31 || n->b->is_u31); }
    else if (!strcmp(op, "^")) n->kind = NK_BXOR;
    else if (!strcmp(op, "|")) n->kind = NK_BOR;
    else {
        const int sign = t == I32 || t == I64; n->t = I32; n->is_u31 = 1;
        if (!strcmp(op, "<")) n->kind = sign ? NK_LT_S : NK_LT_U; else if (!strcmp(op, "<=")) n->kind = sign ? NK_LE_S : NK_LE_U;
        else if (!strcmp(op, ">")) n->kind = sign ? NK_GT_S : NK_GT_U; else if (!strcmp(op, ">=")) n->kind = sign ? NK_GE_S : NK_GE_U;
        else if (!strcmp(op, "==")) n->kind = NK_EQ; else if (!strcmp(op, "!=")) n->kind = NK_NE;
        else refuse(c, "%s is not a word of glean", op);
    }
    if (counted(n->a) && counted(n->b)) return settled(n);
    // Sound 2's-complement algebraic & non-negative-31-bit simplifications (pure operands only)
    const Node *na = n->a, *nb = n->b;
    switch (n->kind) {
    case NK_BAND:
        if (counted(nb) && nb->k == 0 && is_pure(na)) return num(n->t, 0);
        if (counted(na) && na->k == 0 && is_pure(nb)) return num(n->t, 0);
        if (counted(nb) && nb->k == 0xffffffffULL && na->is_u31) return to(n->t, na);
        if (counted(na) && na->k == 0xffffffffULL && nb->is_u31) return to(n->t, nb);
        break;
    case NK_SHR_L: case NK_SHR_W:
        if (counted(nb) && (nb->k & 63u) == 0) return to(n->t, na);
        if (counted(nb) && (nb->k & 63u) >= 32u && na->is_u31 && is_pure(na)) return num(n->t, 0);
        if (na->is_u31) n->is_u31 = 1;
        break;
    case NK_SHL_W:
        if (counted(nb) && (nb->k & 63u) == 0) return to(n->t, na);
        if (counted(na) && na->k == 0 && is_pure(nb)) return num(n->t, 0);
        break;
    case NK_SHL_I: case NK_SHL_U:
        if (counted(nb) && (nb->k & 31u) == 0) return to(n->t, na);
        if (counted(na) && na->k == 0 && is_pure(nb)) return num(n->t, 0);
        break;
    case NK_MUL_W: case NK_MUL_I: case NK_MUL_U:
        if (counted(nb) && nb->k == 0 && is_pure(na)) return num(n->t, 0);
        if (counted(na) && na->k == 0 && is_pure(nb)) return num(n->t, 0);
        if (counted(nb) && nb->k == 1) return na;
        if (counted(na) && na->k == 1) return nb;
        break;
    case NK_ADD_W: case NK_ADD_I: case NK_ADD_U:
        if (counted(nb) && nb->k == 0) return na;
        if (counted(na) && na->k == 0) return nb;
        break;
    case NK_SUB_W: case NK_SUB_I: case NK_SUB_U:
        if (counted(nb) && nb->k == 0) return na;
        break;
    case NK_BOR: case NK_BXOR:
        if (counted(nb) && nb->k == 0) return na;
        if (counted(na) && na->k == 0) return nb;
        break;
    default: break;
    }
    return n;
}

static Reg *reg_of(const Ctx *c, const char *name) {
    for (size_t i = 0; c->world && i < c->world->regs; i++) if (!strcmp(c->world->reg[i].name, name)) return &c->world->reg[i];
    refuse(c, "%s is not a register that is written here", name);
}
static const Node *ex(Ctx *c, const J *j);
static int slot(Ctx *c, int n) { const int at = c->slots; c->slots += n; if (c->slots > c->top) c->top = c->slots; return at; }
static const Node **exs(Ctx *c, const J *l) {
    const Node **v = vm_alloc(sizeof *v * (l->len + 1));
    for (size_t i = 0; i < l->len; i++) v[i] = ex(c, l->v[i]);
    return v;
}
static VmProg *compile_expr_prog(const Node *root, int base_slots);
static const Node *fn_body(Fn *f) {
    if (!f->made) {
        f->made = 1;
        Ctx *c = vm_alloc(sizeof *c);
        c->world = f->world; c->law = f->name;
        if (f->args->len > 16) refuse(c, "a fn takes sixteen numbers and no more");
        for (size_t i = 0; i < f->args->len; i++) push_name(c, (Name){f->args->v[i]->s, (int)i, I64, 0, NULL});
        c->slots = c->top = (int)f->args->len;
        f->n = (int)f->args->len;
        f->body = to(I64, ex(c, f->text));
        f->slots = c->top;
        f->prog = compile_expr_prog(f->body, f->slots);
    }
    return f->body;
}
// a number written down: thirty-two bits where it fits them, as the c has it
static const Node *written(const Ctx *c, const char *text) {
    errno = 0; char *end; const long long v = strtoll(text, &end, 10);
    if (errno || *end) { errno = 0; const unsigned long long u = strtoull(text, &end, 10); if (errno || *end || *text == '-') refuse(c, "%s is past what a number holds", text); return num(U64, u); }
    return num(v > INT32_MIN && v <= INT32_MAX ? I32 : I64, (uint64_t)v);
}
static const Node *ex(Ctx *c, const J *j) {
    const char *kind = j->v[0]->s;
    if (kind[0] == 'n') return written(c, j->v[1]->s);
    if (kind[0] == 'v') {
        for (int i = c->names; i-- > c->floor;) if (!strcmp(c->name[i].name, j->v[1]->s)) {
            if (c->name[i].is) return c->name[i].is;
            Node *n = node(NK_VAR, c->name[i].t); n->slot = c->name[i].slot; n->is_u31 = c->name[i].is_u31; return n;
        }
        refuse(c, "%s is not named here", j->v[1]->s);
    }
    if (kind[0] == 'a') {
        Reg *r = reg_of(c, j->v[1]->s); const J *ix = j->v[2];
        Node *n = node(NK_LAID, r->t); n->r = r; n->ix = exs(c, ix); n->n = (int)ix->len;
        if (r->lent) {
            int k = c->lents; while (k-- > 0 && c->lent[k].r != r) {}
            if (k < 0 || ix->len != 1) refuse(c, "%s is lent, and here it is used without being borrowed", r->name);
            n->kind = NK_WIRE; n->wire = c->lent[k].wire; n->wires = c->lent[k].wires;
        } else if (r->nest) { if (ix->len != 1) refuse(c, "%s is of the nest and has one address", r->name); n->kind = NK_NEST; }
        else { if ((int)ix->len != r->dims) refuse(c, "%s has %d places and is given %zu", r->name, r->dims, ix->len); n->kind = r->dims == 1 ? NK_LAID1 : NK_LAID; }
        return n;
    }
    const char *f = j->v[1]->s; const J *l = j->v[2];
    const int word = (l->len == 1 && (!strcmp(f, "-") || !strcmp(f, "!") || !strcmp(f, "~"))) || (l->len == 3 && !strcmp(f, "?")) || (l->len == 2 && is_binop(f));
    Fn *fn = NULL;
    for (size_t i = 0; !word && c->world && i < c->world->fns; i++) if (!strcmp(c->world->fn[i].name, f)) fn = &c->world->fn[i];
    if (fn && !fn->making) {                     // a fn is said where it is asked. what it is given is worked out once, and a name or a number is read where it stands
        if (fn->args->len != l->len) refuse(c, "%s takes %zu numbers and is given %zu", f, fn->args->len, l->len);
        if (c->names + (int)l->len > 250) refuse(c, "too many names are in use at once");
        const int names = c->names, floor = c->floor, slots = c->slots, first = slot(c, (int)l->len);
        Node *n = node(NK_GIVEN, I64); n->ix = vm_alloc(sizeof *n->ix * (l->len + 1)); n->into = vm_alloc(sizeof *n->into * (l->len + 1));
        Name given[16]; if (l->len > 16) refuse(c, "a fn takes sixteen numbers and no more");
        for (size_t i = 0; i < l->len; i++) {
            const Node *arg = to(I64, ex(c, l->v[i]));
            if (arg->kind == NK_VAR || arg->kind == NK_NUM) given[i] = (Name){fn->args->v[i]->s, 0, I64, arg->is_u31, arg};
            else { given[i] = (Name){fn->args->v[i]->s, first + (int)i, I64, arg->is_u31, NULL}; n->ix[n->n] = arg; n->into[n->n++] = first + (int)i; }
        }
        c->floor = c->names; for (size_t i = 0; i < l->len; i++) push_name(c, given[i]);
        fn->making = 1; n->a = to(I64, ex(c, fn->text)); fn->making = 0;
        c->names = names; c->floor = floor; c->slots = slots;
        return n->n ? n : n->a;
    }
    const Node **v = exs(c, l);
    if (l->len == 1 && (!strcmp(f, "-") || !strcmp(f, "!") || !strcmp(f, "~"))) {
        Node *n = node(NK_NOT, v[0]->t); n->a = v[0];
        if (f[0] == '!') { n->kind = NK_NOT; n->t = I32; n->is_u31 = 1; }
        else if (f[0] == '-') n->kind = n->t == I32 ? NK_NEG_I : n->t == U32 ? NK_NEG_U : NK_NEG_W;
        else n->kind = n->t == U32 ? NK_INV_U : NK_INV_W;
        return settled(n);
    }
    if (l->len == 3 && !strcmp(f, "?")) {
        const int t = v[1]->t > v[2]->t ? v[1]->t : v[2]->t;
        Node *n = node(NK_IF, t); n->a = v[0]; n->b = to(t, v[1]); n->c = to(t, v[2]);
        n->is_u31 = (n->b->is_u31 && n->c->is_u31);
        return counted(v[0]) ? (v[0]->k ? n->b : n->c) : n;
    }
    if (l->len == 2 && is_binop(f)) return two(c, f, v[0], v[1]);
    if (!fn && l->len == 2) {
        int nk_w = -1;
        if (!strcmp(f, "addl")) nk_w = NK_ADD_W;
        else if (!strcmp(f, "subl")) nk_w = NK_SUB_W;
        else if (!strcmp(f, "mull")) nk_w = NK_MUL_W;
        else if (!strcmp(f, "shll")) nk_w = NK_SHL_W;
        else if (!strcmp(f, "shrl")) nk_w = NK_SHR_W;
        if (nk_w >= 0) {
            Node *n = node(nk_w, I64);
            n->a = to(I64, v[0]); n->b = to(I64, v[1]);
            return settled(n);
        }
    }
    void *wfn = NULL; int ex_op = 0;
    if (!fn && find_word(f, l->len, &wfn, &ex_op)) {
        Node *n = node(l->len == 1 ? NK_WORD1 : l->len == 2 ? NK_WORD2 : NK_WORD3, I64); n->call = wfn; n->exact_op = ex_op;
        n->a = to(I64, v[0]); if (l->len > 1) n->b = to(I64, v[1]); if (l->len > 2) n->c = to(I64, v[2]);
        return n;
    }
    if (!fn) refuse(c, "%s is not written in glean. say it under fns", f);
    if (fn->args->len != l->len) refuse(c, "%s takes %zu numbers and is given %zu", f, fn->args->len, l->len);
    fn_body(fn);                                 // a fn that asks itself is asked as a call, with a frame of its own
    Node *n = node(NK_CALL, I64); n->fn = fn; n->n = (int)l->len; n->ix = v;
    for (size_t i = 0; i < l->len; i++) v[i] = to(I64, v[i]);
    return n;
}

static void wires(const Ctx *c, const Reg *r, int *wire, int *n) {
    *wire = *n = 0;
    if (!r->lent) return;
    int k = c->lents; while (k-- > 0 && c->lent[k].r != r) {}
    if (k < 0) refuse(c, "%s is lent, and here it is used without being borrowed", r->name);
    *wire = c->lent[k].wire; *n = c->lent[k].wires;
}
static const Step *st(Ctx *c, const J *j) {
    const char *kind = j->v[0]->s; Step *s = vm_alloc(sizeof *s);
    if (!strcmp(kind, "skip")) { s->kind = SK_SKIP; return s; }
    if (!strcmp(kind, "seq")) {
        s->kind = SK_SEQ; s->n = (int)j->len - 1; s->s = vm_alloc(sizeof *s->s * j->len);
        for (int i = 0; i < s->n; i++) s->s[i] = st(c, j->v[i + 1]);
        return s->n == 1 ? s->s[0] : s;
    }
    if (!strcmp(kind, "act")) {
        const char *o = j->v[1]->s;
        s->kind = SK_ACT; s->act = !strcmp(o, "add") ? ADD : !strcmp(o, "sub") ? SUB : !strcmp(o, "flip") ? FLIP : TURN;
        s->r = reg_of(c, j->v[2]->s); s->ix = exs(c, j->v[3]); s->a = ex(c, j->v[4]); wires(c, s->r, &s->wire, &s->wires);
        if (s->r->shared) refuse(c, "%s is shared and read-only", s->r->name);
        if (!s->r->lent && !s->r->nest && (int)j->v[3]->len != s->r->dims) refuse(c, "%s has %d places and is given %zu", s->r->name, s->r->dims, j->v[3]->len);
        if (s->r->own && s->r->dims == 1 && s->r->whole) s->kind = SK_ACT1;
        return s;
    }
    if (!strcmp(kind, "swap") || !strcmp(kind, "trade")) {
        const int trade = kind[0] == 't';
        s->kind = trade ? SK_TRADE : SK_SWAP;
        s->r = reg_of(c, j->v[1]->s); s->ix = exs(c, j->v[2]); wires(c, s->r, &s->wire, &s->wires);
        if (s->r->shared) refuse(c, "%s is shared and read-only", s->r->name);
        if (trade) { s->a = to(I64, ex(c, j->v[3])); s->b = to(I64, ex(c, j->v[6])); }
        s->q = reg_of(c, j->v[trade ? 4 : 3]->s); s->jx = exs(c, j->v[trade ? 5 : 4]); wires(c, s->q, &s->wire2, &s->wires2);
        if (s->q->shared) refuse(c, "%s is shared and read-only", s->q->name);
        return s;
    }
    s->s = vm_alloc(sizeof *s->s);
    if (!strcmp(kind, "when")) { s->kind = SK_WHEN; s->a = ex(c, j->v[1]); s->s[0] = st(c, j->v[2]); return s; }
    if (!strcmp(kind, "let")) {
        s->kind = SK_LET; s->a = ex(c, j->v[2]);
        const int names = c->names, slots = c->slots; s->slot = slot(c, 1);
        push_name(c, (Name){j->v[1]->s, s->slot, s->a->t, s->a->is_u31, NULL});
        s->s[0] = st(c, j->v[3]); c->names = names; c->slots = slots;
        return s;
    }
    if (!strcmp(kind, "each")) {
        s->kind = SK_EACH; s->up = j->v[1]->k == J_TRUE; s->a = ex(c, j->v[3]);
        const int names = c->names, slots = c->slots; s->slot = slot(c, 1);
        push_name(c, (Name){j->v[2]->s, s->slot, I32, 1, NULL});
        s->s[0] = st(c, j->v[4]); c->names = names; c->slots = slots;
        return s;
    }
    if (!strcmp(kind, "once")) {
        s->kind = SK_ONCE; s->out = j->v[1]->k == J_TRUE; s->r = reg_of(c, j->v[2]->s); s->ix = exs(c, j->v[3]); wires(c, s->r, &s->wire, &s->wires);
        if (s->r->shared) refuse(c, "%s is shared and read-only", s->r->name);
        if (!s->r->clocked) refuse(c, "%s has no clock, so it can not be struck", s->r->name);
        const int names = c->names;
        for (size_t i = 0; i < s->r->index->len && i < j->v[3]->len; i++) push_name(c, (Name){s->r->index->v[i]->s, 0, 0, s->ix[i]->is_u31, s->ix[i]});
        s->b = ex(c, s->r->clock); c->names = names;
        if (s->out) s->b = to(I64, s->b);
        s->z = s->r->before; s->tz = s->z > INT32_MIN && s->z <= INT32_MAX ? I32 : I64;
        s->a = ex(c, j->v[4]); s->s[0] = st(c, j->v[5]);
        return s;
    }
    if (!strcmp(kind, "lend")) {
        if (j->v[2]->i < 0 || j->v[2]->i > (1LL << 28)) refuse(c, "invalid borrow extent");
        if (c->lents == MAX_BORROW_DEPTH) refuse(c, "thirty-two wires are borrowed at once and no more");
        s->kind = SK_LEND; s->r = reg_of(c, j->v[1]->s); s->wires = (int)j->v[2]->i; s->strung = j->v[3]->k == J_TRUE;
        if (s->r->shared) refuse(c, "%s is shared and read-only", s->r->name);
        s->wire = c->lents;
        c->lent[c->lents++] = (Lent){s->r, s->wire, s->wires};
        s->s[0] = st(c, j->v[4]); c->lents--;
        return s;
    }
    refuse(c, "%s is asked of a look, and a look is not written in glean. write what it finds as a law", j->v[1]->s);
}

// ---------------------------------------------------------------- flat L1i-resident register bytecode VM

enum VmOpCode {
    OP_HALT = 0,
    OP_MOV, OP_MOVK, OP_I32, OP_U32,
    OP_ADD_W, OP_ADD_I, OP_ADD_U,
    OP_SUB_W, OP_SUB_I, OP_SUB_U,
    OP_MUL_W, OP_MUL_I, OP_MUL_U,
    OP_BAND, OP_BXOR, OP_BOR,
    OP_SHL_I, OP_SHL_U, OP_SHL_W,
    OP_SHR_I, OP_SHR_U, OP_SHR_L, OP_SHR_W,
    OP_LT_S, OP_LT_U, OP_LE_S, OP_LE_U,
    OP_GT_S, OP_GT_U, OP_GE_S, OP_GE_U,
    OP_EQ, OP_NE,
    OP_DIV_I, OP_DIV_U, OP_DIV_L, OP_DIV_W,
    OP_MOD_I, OP_MOD_U, OP_MOD_L, OP_MOD_W,
    OP_ADD_WK, OP_ADD_IK, OP_ADD_UK,
    OP_SUB_WK, OP_SUB_IK, OP_SUB_UK,
    OP_MUL_WK, OP_MUL_IK, OP_MUL_UK,
    OP_BAND_K, OP_BXOR_K, OP_BOR_K,
    OP_SHL_WK, OP_SHL_IK, OP_SHL_UK,
    OP_SHR_LK, OP_SHR_WK, OP_SHR_IK, OP_SHR_UK,
    OP_LT_SK, OP_LT_UK, OP_LE_SK, OP_GT_SK, OP_GE_SK, OP_EQ_K, OP_NE_K,
    OP_NOT, OP_BOOL, OP_NEG_W, OP_NEG_I, OP_NEG_U, OP_INV_W, OP_INV_U,
    OP_JMP, OP_JZ, OP_JNZ,
    OP_JLE_SK, OP_JLT_SK, OP_JGE_SK, OP_JGT_SK, OP_JNE_K, OP_JEQ_K,
    OP_FOR_UP_INIT, OP_FOR_UP_NEXT, OP_FOR_DN_INIT, OP_FOR_DN_NEXT,
    OP_LD1_U32, OP_LD1_I32, OP_LD1_64, OP_LD1_GEN,
    OP_LD2_I32, OP_LD2_I32K, OP_LD2_64, OP_LD2_64K, OP_LD_GEN, OP_LD_NEST, OP_LD_WIRE, OP_LD_WIREK,
    OP_ACT1_ADD_32, OP_ACT1_SUB_32, OP_ACT1_FLIP_32,
    OP_ACT1_ADD_64, OP_ACT1_SUB_64, OP_ACT1_FLIP_64, OP_ACT1_GEN,
    OP_ACT2_I32, OP_ACT2_I32K, OP_ACT2_64, OP_ACT2_64K, OP_ACT_NEST,
    OP_ACT_WIRE_32, OP_ACT_WIRE_32K, OP_ACT_WIRE_64, OP_ACT_WIRE_64K, OP_ACT_GEN,
    OP_SWAP, OP_TRADE_1D_CONST, OP_TRADE_2D_CONST, OP_TRADE_GEN,
    OP_ONCE_OUT_CHK, OP_ONCE_SET, OP_ONCE_IN_CHK, OP_ONCE_IN_ELSE,
    OP_ASK_NZ, OP_ASK_Z, OP_ASK_TRUE,
    OP_LEND_PUSH, OP_LEND_POP,
    OP_WORD1, OP_WORD2, OP_WORD3, OP_CALL_FN,
    OP_VEC_RR, OP_VEC_CONST, OP_VEC_LCG, OP_VEC_STENCIL3_I32, OP_CHECK_BOUND,
    OP_VEC_RING_RR, OP_VEC_RING_CONST,
    OP_VEC_WIRE_RR, OP_VEC2_RR, OP_VEC2_CONST, OP_VEC2_PLANE_RR, OP_VEC2_PLANE_CONST,
    OP_VEC2_STENCIL5_I32, OP_VEC2_STENCIL5_I64,
    OP_VEC_NEST_RR, OP_VEC_NEST_CONST, OP_VEC_NEST_SUM, OP_VEC_NEST_MULTI,
    OP_VEC_EXACT1, OP_VEC_EXACT2, OP_VEC_EXACT3,
    OP_VEC_TRADE, OP_VEC_MULTI, OP_VEC2_ROW_MULTI, OP_VEC2_PLANE_MULTI,
    OP_RUNGS_SL2, OP_VEC_SL2_STEP, OP_VEC_SL2_JUMP,
    OP_VEC_SL2_ARR, OP_RUNGS_MULTI_O1, OP_VEC_LCG_IND, OP_VEC_ARX_FEISTEL, OP_VEC_REDUCE_2D,
    OP_XSHR_L, OP_XSHRMUL_L, OP_XSHR_W, OP_XSHRMUL_W, OP_SHR_LK_SUB,
    OP_COUNT
};

typedef struct {
    uint8_t op, aux;
    uint16_t dst, src1, src2;
    union { uint64_t imm; int64_t simm; Reg *reg; void *ptr; } u;
} VmOp;
_Static_assert(sizeof(VmOp) == 16, "VmOp must stay 16 bytes for L1i density");

struct VmProg { VmOp *ops; size_t len; int max_regs; };

typedef struct { Reg *r; uint16_t ix[8]; int dims, wire, wires; } PlaceDesc;
typedef struct { PlaceDesc p; int act; uint16_t val_reg; } ActGenDesc;
typedef struct { PlaceDesc a, b; } SwapDesc;
typedef struct {
    Reg *r, *q; int64_t m, n; uint64_t mu_m, mu_n; int shift_m, shift_n;
    uint16_t rx0, rx1, qx0, qx1;
} TradeConstDesc;
typedef struct { PlaceDesc a, b; uint16_t m_reg, n_reg; } TradeGenDesc;
typedef struct { PlaceDesc p; uint16_t now_reg, is_reg; int tz; int64_t z; int64_t jump_off, else_jump_off; } OnceDesc;
typedef struct { uint64_t mul, mask; uint32_t sh; } XshrMulDesc;
typedef struct { Fn *fn; uint16_t argc, args[16]; } CallDesc;
typedef struct { void *fn; uint16_t a, b, c; uint8_t ex_op; } Word3Desc;
typedef struct {
    Reg *r, *q;
    int64_t m, n; uint64_t mu_m, mu_n; int shift_m, shift_n;
    uint16_t m_reg, n_reg, ry_reg, qy_reg;
    uint8_t mode, const_mn, up; // mode: 0=1D/1D, 1=2D-row/2D-row, 2=1D/2D-col
} VecTradeDesc;
typedef struct { Reg *dst, *src; int act, up; } VecRRDesc;
typedef struct { Reg *dst; uint16_t val_reg; int act, up; } VecConstDesc;
typedef struct { Reg *dst, *src; int dst_wire, src_wire, act, up; } VecWireRRDesc;
typedef struct { Reg *dst, *src; uint16_t dy_reg, sy_reg; int act, up; } Vec2RRDesc;
typedef struct { Reg *dst; uint16_t dy_reg, val_reg; int act, up; } Vec2ConstDesc;
typedef struct { Reg *dst, *src; uint16_t end_x_reg, val_reg; int act, up_y, up_x; } Vec2PlaneDesc;
typedef struct { Reg *dst, *src[3]; uint16_t inv[3]; uint8_t ex_op, arity, act, up; } VecExactDesc;
typedef struct { Reg *dst, *src; uint16_t y_reg; uint32_t sh; int act, up, shr_signed; } Vec2Stencil5Desc;
typedef struct { Reg *dst, *src; int64_t lo, m; uint64_t mu, mask; uint16_t val_reg; int is_pow2, act, up; } VecRingDesc;
typedef struct { Reg *dst, *src; uint16_t idx_reg; int act; } VecNestSumDesc;
typedef struct { Reg *dst; uint64_t A, B, M1, C, M2, sh_k, sh_mask; uint16_t sh_slot; int sh_is_const, sh_kind, act, up; } VecLcgDesc;
typedef struct { Reg *dst, *src; uint32_t sh; int act, up; } VecStencil3Desc;
enum { VEC_MULTI_MAX = 8 };
enum { VMK_RR = 0, VMK_CONST = 1, VMK_LCG = 2, VMK_EXACT1 = 3, VMK_EXACT2 = 4 };
typedef struct {
    uint8_t kind, act, ex_op;
    Reg *dst, *src, *src2;
    uint16_t val_reg, inv0, inv1;
    VecLcgDesc lcg;
} VecMultiOp;
typedef struct {
    VecMultiOp ops[VEC_MULTI_MAX];
    Reg *dirty_regs[VEC_MULTI_MAX];
    uint8_t nops, n_dirty, up;
} VecMultiDesc;
typedef struct {
    uint8_t kind, act; // VMK_RR or VMK_CONST
    Reg *dst, *src;
    uint16_t dy_reg, sy_reg, val_reg;
} Vec2MultiOp;
typedef struct {
    Vec2MultiOp ops[VEC_MULTI_MAX];
    Reg *dirty_regs[VEC_MULTI_MAX];
    uint16_t end_x_reg;
    uint8_t nops, n_dirty, up_y, up_x;
} Vec2MultiDesc;
enum { VNM_CONST = 0, VNM_NEST_RR = 1, VNM_FLAT_RR = 2, VNM_REDUCE = 3 };
typedef struct {
    uint8_t kind, act;
    Reg *dst, *src;
    uint16_t val_reg, idx_reg;
} VecNestMultiOp;
typedef struct {
    VecNestMultiOp ops[VEC_MULTI_MAX];
    uint8_t nops, up;
} VecNestMultiDesc;
typedef struct {
    Reg *r0, *r1;
    uint16_t a_reg, b_reg, c_reg, d_reg, ix0_reg, ix1_reg, n_reg;
    uint8_t has_a, has_b, has_c, has_d;
    uint8_t a_neg, b_neg, c_neg, d_neg;
    uint8_t act0, act1, up, is_rungs_mask;
} Sl2Desc;
enum { AMOD_NONE = 0, AMOD_ADD = 1, AMOD_SUB = 2, AMOD_XOR = 3, AMOD_OR = 4 };
typedef struct {
    Reg *r;
    uint64_t mask, k;
    uint8_t mod_op, wrap32; // wrap32: 0=64b, 1=u32 zero-ext, 2=i32 sign-ext
} ArrModDesc;
typedef struct {
    Reg *dst, *src;
    ArrModDesc am, cm; // per-lane array coeff for multiplier a(i) and additive term c(i)
    uint16_t a_inv_reg, c_inv_reg;
    uint8_t has_am, has_cm, has_a_inv, has_c_inv;
    uint8_t a_neg, cm_neg, c_inv_neg, act;
} VecSl2ArrOp;
typedef struct {
    VecSl2ArrOp ops[VEC_MULTI_MAX];
    Reg *dirty_regs[VEC_MULTI_MAX];
    uint8_t nops, n_dirty, up;
} VecSl2ArrDesc;
enum { RMK_SCALAR = 0, RMK_VEC_LCG = 1, RMK_VEC_LCG_IND = 2 };
typedef struct {
    Reg *dst, *idx_reg;
    uint32_t a_lo, a_hi, b, c, m1;
    uint16_t ix_reg, base_reg; // for RMK_VEC_*, ix_reg holds loop end_r
    uint8_t kind, act, cap32, up;
} RungsMultiOp;
typedef struct {
    RungsMultiOp ops[VEC_MULTI_MAX];
    uint8_t nops;
} RungsMultiDesc;
typedef struct {
    Reg *dst, *idx_reg;
    uint32_t a_lo, a_hi, b, c;
    uint16_t sh_reg;
    uint8_t act, up, has_cap32;
} VecLcgIndDesc;

// ARCH-15 / ARCH-17 / R29: 64-lane L1d-blocked constant-time ARX / Rotate-XOR / Feistel-PRNG / Downstream Colony vector micro-IR
#define ARX_MAX_OPS   512
#define ARX_MAX_VREGS 128
#define ARX_MAX_REGS  32
#define ARX_MAX_INVS  32
#define ARX_MAX_STMT  32
#define ARX_MAX_LETS  32
enum {
    ARX_LD_U32 = 0, ARX_LD_I32, ARX_LD_64,
    ARX_LD_U32_M, ARX_LD_I32_M, ARX_LD_64_M,
    ARX_LD_U8, ARX_LD_I8, ARX_LD_U16, ARX_LD_I16,
    ARX_LD_U8_M, ARX_LD_I8_M, ARX_LD_U16_M, ARX_LD_I16_M,
    ARX_LD_OFF_M, ARX_LD_OFF, ARX_LD_S2, ARX_LD_SHR6, ARX_LD_ROW2D,
    ARX_LD_XOR_K, ARX_LD_BFLY,
    ARX_LD_OUTER_I, ARX_LD_OUTER_1D, ARX_LD_2D_AD, ARX_LD_FLAT_AD,
    ARX_LD_AD_MASK, ARX_LD_2D_ADM,
    ARX_LD_I, ARX_LD_INV, ARX_LD_IMM,
    ARX_ADD_W, ARX_SUB_W, ARX_MUL_W,
    ARX_ADD_U, ARX_ADD_I, ARX_SUB_U, ARX_SUB_I, ARX_MUL_U, ARX_MUL_I,
    ARX_BAND, ARX_BXOR, ARX_BOR,
    ARX_SHL_W, ARX_SHR_W, ARX_SHR_L, ARX_SHL_U, ARX_SHL_I, ARX_SHR_U, ARX_SHR_I,
    ARX_NEG_W, ARX_NEG_U, ARX_NEG_I, ARX_INV_W, ARX_INV_U, ARX_I32, ARX_U32, ARX_NOT,
    ARX_LT_S, ARX_LT_U, ARX_LE_S, ARX_LE_U, ARX_GT_S, ARX_GT_U, ARX_GE_S, ARX_GE_U, ARX_EQ, ARX_NE,
    ARX_SELECT, ARX_WHEN_PUSH, ARX_WHEN_BM64, ARX_WHEN_POP,
    ARX_ROTL32, ARX_ROTR32, ARX_ROTL64, ARX_ROTR64, ARX_MULHI64, ARX_MULQ,
    ARX_POPC32, ARX_POPC64, ARX_CLZ32, ARX_CLZ64, ARX_CTZ32, ARX_CTZ64,
    ARX_MOD_ADD, ARX_MOD_SUB,
    ARX_ROTL32_K, ARX_ROTR32_K, ARX_ROTL64_K, ARX_ROTR64_K,
    ARX_SHL_WK, ARX_SHR_WK, ARX_SHL_UK, ARX_SHR_UK,
    ARX_MUL_WK, ARX_ADD_WK, ARX_BXOR_K, ARX_BAND_K, ARX_BOR_K,
    ARX_ACT8_ADD, ARX_ACT8_SUB, ARX_ACT8_XOR,
    ARX_ACT16_ADD, ARX_ACT16_SUB, ARX_ACT16_XOR,
    ARX_ACT32_ADD, ARX_ACT32_SUB, ARX_ACT32_XOR,
    ARX_ACT64_ADD, ARX_ACT64_SUB, ARX_ACT64_XOR,
    ARX_ACT_OFF, ARX_ACT_S2, ARX_ACT_ROW2D, ARX_ACT_XOR_K, ARX_ACT_BFLY,
    ARX_SWAP32, ARX_SWAP64,
    ARX_INPLACE_ROTL32, ARX_INPLACE_ROTR32, ARX_INPLACE_ROTL64, ARX_INPLACE_ROTR64,
    ARX_CTSWAP32, ARX_CTSWAP64,
    ARX_MOD_ADD_INPLACE, ARX_MOD_SUB_INPLACE
};
typedef struct {
    uint8_t op, dst, a, b;
    uint64_t imm;
} ArxOp;
typedef struct {
    ArxOp *ops;
    Reg *arrs[ARX_MAX_REGS];
    Reg *oob_arrs[ARX_MAX_REGS];
    Reg *dirty_regs[ARX_MAX_STMT];
    uint64_t dirty_off[ARX_MAX_STMT];
    uint8_t dirty_kind[ARX_MAX_STMT];
    uint16_t inv_regs[ARX_MAX_INVS];
    uint64_t safe_end;
    uint32_t asked_per_lane;
    uint16_t nops;
    uint8_t narrs, n_oob, n_dirty, n_invs, n_vregs, up, has_when, use_fallback;
} VecArxDesc;
_Static_assert(ARX_MAX_REGS <= ARX_MAX_VREGS, "ARX_MAX_REGS must fit in ARX_MAX_VREGS");

// ARCH-19: Vectorized 2D Dot-Product / Gram-Schmidt / RevAct Reduction Superinstruction (OP_VEC_REDUCE_2D)
enum {
    RED2D_MAT2D_MUL_U64 = 0, RED2D_MAT2D_MUL_U32, RED2D_MAT2D_MULQ,
    RED2D_MAT2D_XOR_U64, RED2D_MAT2D_XOR_U32,
    RED2D_FLAT_MUL_U64, RED2D_FLAT_MUL_U32, RED2D_FLAT_MULQ,
    RED2D_ARX
};
#define RED2D_MAX_FLATS 8
#define RED2D_MAX_ACCS  4
typedef struct {
    Reg *acc, *w, *x;
    uint64_t flat_stride;
    uint16_t d_reg;
    uint8_t kind, act, res_vreg, n_accs;
    // General micro-IR reduction fields (RED2D_ARX, 1..4 accumulators)
    Reg *accs[RED2D_MAX_ACCS];
    uint8_t acts[RED2D_MAX_ACCS];
    uint8_t res_vregs[RED2D_MAX_ACCS];
    ArxOp *ops;
    Reg *arrs[ARX_MAX_REGS];
    Reg *flat_arrs[RED2D_MAX_FLATS];
    uint64_t flat_strides[RED2D_MAX_FLATS];
    uint16_t inv_regs[ARX_MAX_INVS];
    uint64_t safe_M, safe_D;
    uint16_t nops;
    uint8_t narrs, n_invs, n_vregs, n_flats;
} VecReduce2dDesc;

typedef struct {
    VmOp *ops; size_t len, cap;
    int next_reg, max_regs;
} Builder;

static uint16_t alloc_reg(Builder *b) {
    int r = b->next_reg++;
    if (b->next_reg > b->max_regs) b->max_regs = b->next_reg;
    if (r >= 65530) die("vm register limit exceeded");
    return (uint16_t)r;
}

static size_t emit(Builder *b, VmOp op) {
    if (b->len == b->cap) {
        size_t ncap = b->cap ? b->cap * 2u : 64u;
        VmOp *nops = vm_alloc(ncap * sizeof *nops);
        if (b->len) memcpy(nops, b->ops, b->len * sizeof *nops);
        b->ops = nops; b->cap = ncap;
    }
    b->ops[b->len] = op;
    return b->len++;
}

static void patch_jmp(Builder *b, size_t at, size_t target) {
    b->ops[at].u.simm = (int64_t)target - (int64_t)(at + 1);
}

static int node_uses_slot(const Node *n, int slot_id) {
    if (!n) return 0;
    if (n->kind == NK_VAR && n->slot == slot_id) return 1;
    if (node_uses_slot(n->a, slot_id) || node_uses_slot(n->b, slot_id) || node_uses_slot(n->c, slot_id)) return 1;
    for (int i = 0; i < n->n; i++) if (n->ix && node_uses_slot(n->ix[i], slot_id)) return 1;
    return 0;
}

static uint16_t compile_expr(Builder *b, const Node *n, int force_dst);

static uint16_t compile_expr_into(Builder *b, const Node *n, uint16_t dst) {
    uint16_t r = compile_expr(b, n, (int)dst);
    if (r != dst) emit(b, (VmOp){.op = OP_MOV, .dst = dst, .src1 = r});
    return dst;
}

static void compile_place(Builder *b, Reg *r, const Node *const *ix, int wire, int wires_n, PlaceDesc *pd) {
    pd->r = r; pd->wire = wire; pd->wires = wires_n;
    pd->dims = (r->lent || r->nest) ? 1 : r->dims;
    for (int d = 0; d < pd->dims; d++) {
        uint16_t reg = compile_expr(b, ix[d], -1);
        if (reg < (uint16_t)b->next_reg) pd->ix[d] = reg;
        else { uint16_t t = alloc_reg(b); emit(b, (VmOp){.op = OP_MOV, .dst = t, .src1 = reg}); pd->ix[d] = t; }
    }
}

static int imm_op_for(int nk) {
    switch (nk) {
    case NK_ADD_W: return OP_ADD_WK; case NK_ADD_I: return OP_ADD_IK; case NK_ADD_U: return OP_ADD_UK;
    case NK_SUB_W: return OP_SUB_WK; case NK_SUB_I: return OP_SUB_IK; case NK_SUB_U: return OP_SUB_UK;
    case NK_MUL_W: return OP_MUL_WK; case NK_MUL_I: return OP_MUL_IK; case NK_MUL_U: return OP_MUL_UK;
    case NK_BAND: return OP_BAND_K; case NK_BXOR: return OP_BXOR_K; case NK_BOR: return OP_BOR_K;
    case NK_SHL_W: return OP_SHL_WK; case NK_SHL_I: return OP_SHL_IK; case NK_SHL_U: return OP_SHL_UK;
    case NK_SHR_L: return OP_SHR_LK; case NK_SHR_W: return OP_SHR_WK; case NK_SHR_I: return OP_SHR_IK; case NK_SHR_U: return OP_SHR_UK;
    case NK_LT_S: return OP_LT_SK; case NK_LT_U: return OP_LT_UK; case NK_LE_S: return OP_LE_SK;
    case NK_GT_S: return OP_GT_SK; case NK_GE_S: return OP_GE_SK; case NK_EQ: return OP_EQ_K; case NK_NE: return OP_NE_K;
    default: return -1;
    }
}

static uint8_t reg_op_for(int nk) {
    switch (nk) {
    case NK_ADD_W: return OP_ADD_W; case NK_ADD_I: return OP_ADD_I; case NK_ADD_U: return OP_ADD_U;
    case NK_SUB_W: return OP_SUB_W; case NK_SUB_I: return OP_SUB_I; case NK_SUB_U: return OP_SUB_U;
    case NK_MUL_W: return OP_MUL_W; case NK_MUL_I: return OP_MUL_I; case NK_MUL_U: return OP_MUL_U;
    case NK_BAND: return OP_BAND; case NK_BXOR: return OP_BXOR; case NK_BOR: return OP_BOR;
    case NK_SHL_I: return OP_SHL_I; case NK_SHL_U: return OP_SHL_U; case NK_SHL_W: return OP_SHL_W;
    case NK_SHR_I: return OP_SHR_I; case NK_SHR_U: return OP_SHR_U; case NK_SHR_L: return OP_SHR_L; case NK_SHR_W: return OP_SHR_W;
    case NK_LT_S: return OP_LT_S; case NK_LT_U: return OP_LT_U; case NK_LE_S: return OP_LE_S; case NK_LE_U: return OP_LE_U;
    case NK_GT_S: return OP_GT_S; case NK_GT_U: return OP_GT_U; case NK_GE_S: return OP_GE_S; case NK_GE_U: return OP_GE_U;
    case NK_EQ: return OP_EQ; case NK_NE: return OP_NE;
    case NK_DIV_I: return OP_DIV_I; case NK_DIV_U: return OP_DIV_U; case NK_DIV_L: return OP_DIV_L; case NK_DIV_W: return OP_DIV_W;
    case NK_MOD_I: return OP_MOD_I; case NK_MOD_U: return OP_MOD_U; case NK_MOD_L: return OP_MOD_L; case NK_MOD_W: return OP_MOD_W;
    default: die("unknown binary node kind"); return OP_HALT;
    }
}

static int fits_s16_imm(uint64_t k, int16_t *out) {
    const int64_t s = (int64_t)k;
    if (s >= INT16_MIN && s <= INT16_MAX) { *out = (int16_t)s; return 1; }
    return 0;
}

static int compile_jump_if_false(Builder *b, const Node *cond, size_t *jlist, int jcap) {
    if (cond->kind == NK_AND && jcap >= 2) {
        const int n1 = compile_jump_if_false(b, cond->a, jlist, jcap - 1);
        const int n2 = compile_jump_if_false(b, cond->b, jlist + n1, jcap - n1);
        return n1 + n2;
    }
    int16_t imm = 0;
    uint8_t jop = 0;
    const Node *lhs = NULL;
    if (cond->kind == NK_GT_S || cond->kind == NK_GE_S || cond->kind == NK_LT_S ||
        cond->kind == NK_LE_S || cond->kind == NK_EQ || cond->kind == NK_NE) {
        if (counted(cond->b) && fits_s16_imm(cond->b->k, &imm)) {
            lhs = cond->a;
            jop = cond->kind == NK_GT_S ? OP_JLE_SK :
                  cond->kind == NK_GE_S ? OP_JLT_SK :
                  cond->kind == NK_LT_S ? OP_JGE_SK :
                  cond->kind == NK_LE_S ? OP_JGT_SK :
                  cond->kind == NK_EQ   ? OP_JNE_K  : OP_JEQ_K;
        } else if (counted(cond->a) && fits_s16_imm(cond->a->k, &imm)) {
            lhs = cond->b;
            jop = cond->kind == NK_GT_S ? OP_JGE_SK :
                  cond->kind == NK_GE_S ? OP_JGT_SK :
                  cond->kind == NK_LT_S ? OP_JLE_SK :
                  cond->kind == NK_LE_S ? OP_JLT_SK :
                  cond->kind == NK_EQ   ? OP_JNE_K  : OP_JEQ_K;
        }
    }
    if (lhs) {
        const uint16_t r = compile_expr(b, lhs, -1);
        jlist[0] = emit(b, (VmOp){.op = jop, .src1 = r, .src2 = (uint16_t)imm});
        return 1;
    }
    const uint16_t r = compile_expr(b, cond, -1);
    jlist[0] = emit(b, (VmOp){.op = OP_JZ, .src1 = r});
    return 1;
}

static uint16_t compile_expr(Builder *b, const Node *n, int force_dst) {
    if (n->kind == NK_VAR) {
        if (force_dst >= 0 && force_dst != n->slot) {
            emit(b, (VmOp){.op = OP_MOV, .dst = (uint16_t)force_dst, .src1 = (uint16_t)n->slot});
            return (uint16_t)force_dst;
        }
        return (uint16_t)n->slot;
    }
    const int saved = b->next_reg;
    const uint16_t dst = force_dst >= 0 ? (uint16_t)force_dst : alloc_reg(b);
    const int inner_base = b->next_reg;
    switch (n->kind) {
    case NK_NUM:
        emit(b, (VmOp){.op = OP_MOVK, .dst = dst, .u.imm = n->k});
        break;
    case NK_I32: case NK_U32: case NK_NOT: case NK_NEG_W: case NK_NEG_I: case NK_NEG_U: case NK_INV_W: case NK_INV_U: {
        const uint16_t a = compile_expr(b, n->a, -1);
        const uint8_t op = n->kind == NK_I32 ? OP_I32 : n->kind == NK_U32 ? OP_U32 : n->kind == NK_NOT ? OP_NOT :
                           n->kind == NK_NEG_W ? OP_NEG_W : n->kind == NK_NEG_I ? OP_NEG_I : n->kind == NK_NEG_U ? OP_NEG_U :
                           n->kind == NK_INV_W ? OP_INV_W : OP_INV_U;
        emit(b, (VmOp){.op = op, .dst = dst, .src1 = a});
        break;
    }
    case NK_AND: {
        compile_expr_into(b, n->a, dst);
        const size_t jz = emit(b, (VmOp){.op = OP_JZ, .src1 = dst});
        compile_expr_into(b, n->b, dst);
        emit(b, (VmOp){.op = OP_BOOL, .dst = dst, .src1 = dst});
        patch_jmp(b, jz, b->len);
        break;
    }
    case NK_OR: {
        compile_expr_into(b, n->a, dst);
        const size_t jnz = emit(b, (VmOp){.op = OP_JNZ, .src1 = dst});
        compile_expr_into(b, n->b, dst);
        emit(b, (VmOp){.op = OP_BOOL, .dst = dst, .src1 = dst});
        const size_t jend = emit(b, (VmOp){.op = OP_JMP});
        patch_jmp(b, jnz, b->len);
        emit(b, (VmOp){.op = OP_MOVK, .dst = dst, .u.imm = 1});
        patch_jmp(b, jend, b->len);
        break;
    }
    case NK_IF: {
        size_t jlist[16];
        const int nj = compile_jump_if_false(b, n->a, jlist, 16);
        b->next_reg = inner_base;
        compile_expr_into(b, n->b, dst);
        const size_t jend = emit(b, (VmOp){.op = OP_JMP});
        for (int ji = 0; ji < nj; ji++) patch_jmp(b, jlist[ji], b->len);
        b->next_reg = inner_base;
        compile_expr_into(b, n->c, dst);
        patch_jmp(b, jend, b->len);
        break;
    }
    case NK_GIVEN: {
        for (int i = 0; i < n->n; i++) {
            b->next_reg = inner_base;
            compile_expr_into(b, n->ix[i], (uint16_t)n->into[i]);
        }
        b->next_reg = inner_base;
        compile_expr_into(b, n->a, dst);
        break;
    }
    case NK_WORD1: {
        const uint16_t a = compile_expr(b, n->a, -1);
        emit(b, (VmOp){.op = OP_WORD1, .aux = (uint8_t)n->exact_op, .dst = dst, .src1 = a, .u.ptr = n->call});
        break;
    }
    case NK_WORD2: {
        const uint16_t a = compile_expr(b, n->a, -1);
        const uint16_t br = compile_expr(b, n->b, -1);
        emit(b, (VmOp){.op = OP_WORD2, .aux = (uint8_t)n->exact_op, .dst = dst, .src1 = a, .src2 = br, .u.ptr = n->call});
        break;
    }
    case NK_WORD3: {
        Word3Desc *wd = vm_alloc(sizeof *wd);
        wd->fn = n->call;
        wd->ex_op = (uint8_t)n->exact_op;
        wd->a = compile_expr(b, n->a, -1);
        wd->b = compile_expr(b, n->b, -1);
        wd->c = compile_expr(b, n->c, -1);
        emit(b, (VmOp){.op = OP_WORD3, .dst = dst, .u.ptr = wd});
        break;
    }
    case NK_CALL: {
        CallDesc *cd = vm_alloc(sizeof *cd);
        cd->fn = n->fn; cd->argc = (uint16_t)n->n;
        for (int i = 0; i < n->n; i++) cd->args[i] = compile_expr(b, n->ix[i], -1);
        emit(b, (VmOp){.op = OP_CALL_FN, .dst = dst, .u.ptr = cd});
        break;
    }
    case NK_LAID1: {
        const uint16_t ix = compile_expr(b, n->ix[0], -1);
        const Reg *r = n->r;
        const uint8_t op = (r->bytes == 4 && !r->sign) ? OP_LD1_U32 :
                           (r->bytes == 4 && r->sign)  ? OP_LD1_I32 :
                           (r->bytes == 8)             ? OP_LD1_64  : OP_LD1_GEN;
        emit(b, (VmOp){.op = op, .dst = dst, .src1 = ix, .u.reg = n->r});
        break;
    }
    case NK_LAID: {
        if (n->r->dims == 2 && (n->r->bytes == 4 || n->r->bytes == 8) && (n->r->bytes == 8 || n->r->sign)) {
            const uint16_t i0 = compile_expr(b, n->ix[0], -1);
            if (counted(n->ix[1]) && n->ix[1]->k < n->r->dim[1] && n->ix[1]->k <= 65535u) {
                emit(b, (VmOp){.op = n->r->bytes == 4 ? OP_LD2_I32K : OP_LD2_64K, .dst = dst, .src1 = i0, .src2 = (uint16_t)n->ix[1]->k, .u.reg = n->r});
            } else {
                const uint16_t i1 = compile_expr(b, n->ix[1], -1);
                emit(b, (VmOp){.op = n->r->bytes == 4 ? OP_LD2_I32 : OP_LD2_64, .dst = dst, .src1 = i0, .src2 = i1, .u.reg = n->r});
            }
        } else {
            PlaceDesc *pd = vm_alloc(sizeof *pd);
            compile_place(b, n->r, n->ix, 0, 0, pd);
            emit(b, (VmOp){.op = OP_LD_GEN, .dst = dst, .u.ptr = pd});
        }
        break;
    }
    case NK_NEST: {
        const uint16_t ix = compile_expr(b, n->ix[0], -1);
        emit(b, (VmOp){.op = OP_LD_NEST, .dst = dst, .src1 = ix, .u.reg = n->r});
        break;
    }
    case NK_WIRE: {
        if (counted(n->ix[0]) && n->ix[0]->k <= 65535u) {
            emit(b, (VmOp){.op = OP_LD_WIREK, .dst = dst, .src1 = (uint16_t)n->ix[0]->k, .aux = (uint8_t)n->wire, .u.reg = n->r});
        } else {
            const uint16_t ix = compile_expr(b, n->ix[0], -1);
            emit(b, (VmOp){.op = OP_LD_WIRE, .dst = dst, .src1 = ix, .aux = (uint8_t)n->wire, .u.reg = n->r});
        }
        break;
    }
    default: {
        // Superinstructions: SplitMix64 & xorshift-mul (signed NK_SHR_L and unsigned NK_SHR_W)
        if (n->kind == NK_BAND && counted(n->b) && n->a->kind == NK_MUL_W && counted(n->a->b) &&
            n->a->a->kind == NK_BXOR && n->a->a->a->kind == NK_VAR &&
            (n->a->a->b->kind == NK_SHR_L || n->a->a->b->kind == NK_SHR_W) &&
            n->a->a->b->a->kind == NK_VAR && n->a->a->a->slot == n->a->a->b->a->slot && counted(n->a->a->b->b)) {
            XshrMulDesc *xd = vm_alloc(sizeof *xd);
            xd->mul = n->a->b->k; xd->mask = n->b->k; xd->sh = (uint32_t)(n->a->a->b->b->k & 63u);
            emit(b, (VmOp){.op = n->a->a->b->kind == NK_SHR_L ? OP_XSHRMUL_L : OP_XSHRMUL_W,
                           .dst = dst, .src1 = (uint16_t)n->a->a->a->slot, .u.ptr = xd});
            break;
        }
        if (n->kind == NK_MUL_W && (counted(n->b) || counted(n->a))) {
            const Node *xv = counted(n->b) ? n->a : n->b;
            const uint64_t mul = counted(n->b) ? n->b->k : n->a->k;
            if (xv->kind == NK_BXOR) {
                const Node *v0 = NULL, *shn = NULL;
                if (xv->a->kind == NK_VAR && (xv->b->kind == NK_SHR_W || xv->b->kind == NK_SHR_L)) { v0 = xv->a; shn = xv->b; }
                else if (xv->b->kind == NK_VAR && (xv->a->kind == NK_SHR_W || xv->a->kind == NK_SHR_L)) { v0 = xv->b; shn = xv->a; }
                if (v0 && shn->a->kind == NK_VAR && shn->a->slot == v0->slot && counted(shn->b)) {
                    XshrMulDesc *xd = vm_alloc(sizeof *xd);
                    xd->mul = mul; xd->mask = UINT64_MAX; xd->sh = (uint32_t)(shn->b->k & 63u);
                    emit(b, (VmOp){.op = shn->kind == NK_SHR_L ? OP_XSHRMUL_L : OP_XSHRMUL_W,
                                   .dst = dst, .src1 = (uint16_t)v0->slot, .u.ptr = xd});
                    break;
                }
            }
        }
        if (n->kind == NK_BXOR) {
            const Node *v0 = NULL, *shn = NULL;
            if (n->a->kind == NK_VAR && (n->b->kind == NK_SHR_L || n->b->kind == NK_SHR_W)) { v0 = n->a; shn = n->b; }
            else if (n->b->kind == NK_VAR && (n->a->kind == NK_SHR_L || n->a->kind == NK_SHR_W)) { v0 = n->b; shn = n->a; }
            if (v0 && shn->a->kind == NK_VAR && shn->a->slot == v0->slot && counted(shn->b)) {
                emit(b, (VmOp){.op = shn->kind == NK_SHR_L ? OP_XSHR_L : OP_XSHR_W,
                               .dst = dst, .src1 = (uint16_t)v0->slot, .u.imm = shn->b->k & 63u});
                break;
            }
        }
        // Superinstruction: ((int64_t)a >> k) - b (slope/stencil shift-sub)
        if (n->kind == NK_SUB_W && n->a->kind == NK_SHR_L && counted(n->a->b)) {
            const uint16_t a = compile_expr(b, n->a->a, -1);
            const uint16_t br = compile_expr(b, n->b, -1);
            emit(b, (VmOp){.op = OP_SHR_LK_SUB, .aux = (uint8_t)(n->a->b->k & 63u), .dst = dst, .src1 = a, .src2 = br});
            break;
        }
        const int iop = imm_op_for(n->kind);
        if (iop >= 0 && counted(n->b)) {
            const uint16_t a = compile_expr(b, n->a, -1);
            emit(b, (VmOp){.op = (uint8_t)iop, .dst = dst, .src1 = a, .u.imm = n->b->k});
        } else if (iop >= 0 && counted(n->a) && (n->kind == NK_ADD_W || n->kind == NK_ADD_I || n->kind == NK_ADD_U ||
                                                 n->kind == NK_MUL_W || n->kind == NK_MUL_I || n->kind == NK_MUL_U ||
                                                 n->kind == NK_BAND || n->kind == NK_BXOR || n->kind == NK_BOR ||
                                                 n->kind == NK_EQ || n->kind == NK_NE)) {
            const uint16_t br = compile_expr(b, n->b, -1);
            emit(b, (VmOp){.op = (uint8_t)iop, .dst = dst, .src1 = br, .u.imm = n->a->k});
        } else {
            const uint16_t a = compile_expr(b, n->a, -1);
            const uint16_t br = compile_expr(b, n->b, -1);
            emit(b, (VmOp){.op = reg_op_for(n->kind), .dst = dst, .src1 = a, .src2 = br});
        }
        break;
    }
    }
    b->next_reg = force_dst >= 0 ? saved : (int)dst + 1;
    return dst;
}

static int is_var_slot(const Node *n, int slot_id) { return n && n->kind == NK_VAR && n->slot == slot_id; }
static int is_var_plus_k(const Node *n, int slot_id, uint64_t k) {
    if (!n) return 0;
    if (k == 0 && is_var_slot(n, slot_id)) return 1;
    if ((n->kind == NK_ADD_I || n->kind == NK_ADD_U || n->kind == NK_ADD_W)) {
        if (is_var_slot(n->a, slot_id) && counted(n->b) && n->b->k == k) return 1;
        if (is_var_slot(n->b, slot_id) && counted(n->a) && n->a->k == k) return 1;
    }
    return 0;
}
static int is_laid1_at(const Node *n, Reg *r, int slot_id, uint64_t off) {
    return n && n->kind == NK_LAID1 && n->r == r && is_var_plus_k(n->ix[0], slot_id, off);
}

// Match affine-mask-or-shift expression over loop index `slot`: ((((slot * A + B) & M1) | C) << sh) & M2
static int match_lcg_rhs(const Node *e, int slot_id, VecLcgDesc *out) {
    uint64_t M2 = UINT64_MAX, M1 = UINT64_MAX, C = 0, A = 1, B = 0, sh_k = 0, sh_mask = 63;
    uint16_t sh_slot = 0; int sh_is_const = 1, sh_kind = 0;
    const Node *cur = e;
    if (cur->kind == NK_BAND && counted(cur->b)) { M2 = cur->b->k; cur = cur->a; }
    if (cur->kind == NK_SHL_W || cur->kind == NK_SHL_I || cur->kind == NK_SHL_U) {
        sh_kind = cur->kind;
        sh_mask = cur->kind == NK_SHL_W ? 63u : 31u;
        if (counted(cur->b)) { sh_is_const = 1; sh_k = cur->b->k; }
        else if (cur->b->kind == NK_VAR && cur->b->slot != slot_id) { sh_is_const = 0; sh_slot = (uint16_t)cur->b->slot; }
        else return 0;
        cur = cur->a;
    }
    if (cur->kind == NK_BOR && counted(cur->b)) { C = cur->b->k; cur = cur->a; }
    if (cur->kind == NK_BAND && counted(cur->b)) { M1 = cur->b->k; cur = cur->a; }
    if (cur->kind == NK_ADD_W && counted(cur->b)) { B = cur->b->k; cur = cur->a; }
    else if (cur->kind == NK_ADD_W && counted(cur->a)) { B = cur->a->k; cur = cur->b; }
    if (cur->kind == NK_MUL_W && counted(cur->b)) { A = cur->b->k; cur = cur->a; }
    else if (cur->kind == NK_MUL_W && counted(cur->a)) { A = cur->a->k; cur = cur->b; }
    if (!is_var_slot(cur, slot_id)) return 0;
    out->A = A; out->B = B; out->M1 = M1; out->C = C; out->M2 = M2;
    out->sh_k = sh_k; out->sh_mask = sh_mask; out->sh_slot = sh_slot; out->sh_is_const = sh_is_const; out->sh_kind = sh_kind;
    return 1;
}

static void init_div_const(int64_t m, uint64_t *mu_out, int *shift_out) {
    const uint64_t um = (uint64_t)m;
    if (um && !(um & (um - 1u))) {
        *shift_out = __builtin_ctzll(um);
        *mu_out = 0;
    } else {
        *shift_out = -1;
        *mu_out = m >= 2 ? (uint64_t)((((unsigned __int128)1 << 64) - 1u) / um) : 0;
    }
}

static void compile_step(Builder *b, const Step *s);

static int is_laid2_at(const Node *n, Reg *r, int y_slot, uint64_t y_off, int x_slot, uint64_t x_off) {
    return n && n->kind == NK_LAID && n->r == r && n->r->dims == 2 &&
           is_var_plus_k(n->ix[0], y_slot, y_off) && is_var_plus_k(n->ix[1], x_slot, x_off);
}
static int collect_stencil5_terms_k(const Node *n, int add_kind, Reg *src, int y_slot, int x_slot, unsigned *mask, int *count) {
    if (!n) return 0;
    if (n->kind == add_kind) {
        return collect_stencil5_terms_k(n->a, add_kind, src, y_slot, x_slot, mask, count) &&
               collect_stencil5_terms_k(n->b, add_kind, src, y_slot, x_slot, mask, count);
    }
    if (*count >= 4) return 0;
    unsigned bit = 0;
    if (is_laid2_at(n, src, y_slot, 0, x_slot, 1)) bit = 1u;
    else if (is_laid2_at(n, src, y_slot, 2, x_slot, 1)) bit = 2u;
    else if (is_laid2_at(n, src, y_slot, 1, x_slot, 0)) bit = 4u;
    else if (is_laid2_at(n, src, y_slot, 1, x_slot, 2)) bit = 8u;
    else return 0;
    if (*mask & bit) return 0;
    *mask |= bit;
    (*count)++;
    return 1;
}
static int collect_stencil5_terms(const Node *n, Reg *src, int y_slot, int x_slot, unsigned *mask, int *count) {
    return collect_stencil5_terms_k(n, NK_ADD_I, src, y_slot, x_slot, mask, count);
}
static int match_var_plus_1(const Node *n, int *var_slot_out) {
    if (!n || (n->kind != NK_ADD_I && n->kind != NK_ADD_U && n->kind != NK_ADD_W)) return 0;
    if (n->a->kind == NK_VAR && counted(n->b) && n->b->k == 1) { *var_slot_out = n->a->slot; return 1; }
    if (n->b->kind == NK_VAR && counted(n->a) && n->a->k == 1) { *var_slot_out = n->b->slot; return 1; }
    return 0;
}

static int flatten_seq_steps(const Step *s, const Step **out, int *cnt, int max_n) {
    if (!s || s->kind == SK_SKIP) return 1;
    if (s->kind == SK_SEQ) {
        for (int i = 0; i < s->n; i++)
            if (!flatten_seq_steps(s->s[i], out, cnt, max_n)) return 0;
        return 1;
    }
    if (*cnt >= max_n) return 0;
    out[(*cnt)++] = s;
    return 1;
}

static int nodes_same_pure(const Node *x, const Node *y) {
    if (!x || !y || x->kind != y->kind) return 0;
    if (x->kind == NK_NUM) return x->k == y->k;
    if (x->kind == NK_VAR) return x->slot == y->slot;
    return 0;
}

static int sl2_is_add(int k, int bytes) { return k == NK_ADD_W || (bytes == 4 && (k == NK_ADD_I || k == NK_ADD_U)); }
static int sl2_is_sub(int k, int bytes) { return k == NK_SUB_W || (bytes == 4 && (k == NK_SUB_I || k == NK_SUB_U)); }
static int sl2_is_mul(int k, int bytes) { return k == NK_MUL_W || (bytes == 4 && (k == NK_MUL_I || k == NK_MUL_U)); }
static int sl2_is_neg(int k, int bytes) { return k == NK_NEG_W || (bytes == 4 && (k == NK_NEG_I || k == NK_NEG_U)); }

static int sl2_match_laid_term(const Node *t, int bytes, Reg *want_src, int vec_slot, const Node *want_ix,
                               int excl_slot1, int excl_slot2, const Node **a_out, uint8_t *a_neg) {
    if (bytes == 4) { while (t->kind == NK_I32 || t->kind == NK_U32) t = t->a; }
    if (sl2_is_neg(t->kind, bytes)) {
        *a_neg ^= 1u;
        return sl2_match_laid_term(t->a, bytes, want_src, vec_slot, want_ix, excl_slot1, excl_slot2, a_out, a_neg);
    }
    if (t->kind == NK_LAID1 && t->r == want_src && t->r->own && t->r->dims == 1 && t->r->bytes == bytes) {
        const int ix_ok = vec_slot >= 0 ? is_var_slot(t->ix[0], vec_slot) : nodes_same_pure(t->ix[0], want_ix);
        if (ix_ok) { *a_out = NULL; return 1; }
    }
    if (sl2_is_mul(t->kind, bytes)) {
        const Node *la = t->a, *lb = t->b;
        const int a_inv = is_pure(la) && (excl_slot1 < 0 || !node_uses_slot(la, excl_slot1)) && (excl_slot2 < 0 || !node_uses_slot(la, excl_slot2));
        const int b_inv = is_pure(lb) && (excl_slot1 < 0 || !node_uses_slot(lb, excl_slot1)) && (excl_slot2 < 0 || !node_uses_slot(lb, excl_slot2));
        if (b_inv && la->kind == NK_LAID1 && la->r == want_src && la->r->own && la->r->dims == 1 && la->r->bytes == bytes) {
            const int ix_ok = vec_slot >= 0 ? is_var_slot(la->ix[0], vec_slot) : nodes_same_pure(la->ix[0], want_ix);
            if (ix_ok) { *a_out = lb; return 1; }
        }
        if (a_inv && lb->kind == NK_LAID1 && lb->r == want_src && lb->r->own && lb->r->dims == 1 && lb->r->bytes == bytes) {
            const int ix_ok = vec_slot >= 0 ? is_var_slot(lb->ix[0], vec_slot) : nodes_same_pure(lb->ix[0], want_ix);
            if (ix_ok) { *a_out = la; return 1; }
        }
    }
    return 0;
}

static int sl2_match_affine_rhs(const Node *rhs, int bytes, Reg *want_src, int vec_slot, const Node *want_ix,
                                int excl_slot1, int excl_slot2,
                                const Node **a_out, uint8_t *a_neg, const Node **c_out, uint8_t *c_neg) {
    *a_out = NULL; *c_out = NULL; *a_neg = 0; *c_neg = 0;
    const Node *cur = rhs;
    if (bytes == 4) { while (cur->kind == NK_I32 || cur->kind == NK_U32) cur = cur->a; }
    if (sl2_is_add(cur->kind, bytes)) {
        const int a_inv = is_pure(cur->a) && (excl_slot1 < 0 || !node_uses_slot(cur->a, excl_slot1)) && (excl_slot2 < 0 || !node_uses_slot(cur->a, excl_slot2));
        const int b_inv = is_pure(cur->b) && (excl_slot1 < 0 || !node_uses_slot(cur->b, excl_slot1)) && (excl_slot2 < 0 || !node_uses_slot(cur->b, excl_slot2));
        if (b_inv && sl2_match_laid_term(cur->a, bytes, want_src, vec_slot, want_ix, excl_slot1, excl_slot2, a_out, a_neg)) {
            *c_out = cur->b; *c_neg = 0; return 1;
        }
        *a_neg = 0;
        if (a_inv && sl2_match_laid_term(cur->b, bytes, want_src, vec_slot, want_ix, excl_slot1, excl_slot2, a_out, a_neg)) {
            *c_out = cur->a; *c_neg = 0; return 1;
        }
        *a_neg = 0;
    } else if (sl2_is_sub(cur->kind, bytes)) {
        const int a_inv = is_pure(cur->a) && (excl_slot1 < 0 || !node_uses_slot(cur->a, excl_slot1)) && (excl_slot2 < 0 || !node_uses_slot(cur->a, excl_slot2));
        const int b_inv = is_pure(cur->b) && (excl_slot1 < 0 || !node_uses_slot(cur->b, excl_slot1)) && (excl_slot2 < 0 || !node_uses_slot(cur->b, excl_slot2));
        if (b_inv && sl2_match_laid_term(cur->a, bytes, want_src, vec_slot, want_ix, excl_slot1, excl_slot2, a_out, a_neg)) {
            *c_out = cur->b; *c_neg = 1; return 1;
        }
        *a_neg = 1;
        if (a_inv && sl2_match_laid_term(cur->b, bytes, want_src, vec_slot, want_ix, excl_slot1, excl_slot2, a_out, a_neg)) {
            *c_out = cur->a; *c_neg = 0; return 1;
        }
        *a_neg = 0;
    }
    return sl2_match_laid_term(cur, bytes, want_src, vec_slot, want_ix, excl_slot1, excl_slot2, a_out, a_neg);
}

static int match_sl2_pair(const Step *body, int vec_slot, int excl_slot1, int excl_slot2,
                          Reg **r0_out, Reg **r1_out, uint8_t *act0_out, uint8_t *act1_out,
                          const Node **ix0_out, const Node **ix1_out,
                          const Node **a_out, uint8_t *a_neg, const Node **c_out, uint8_t *c_neg,
                          const Node **b_out, uint8_t *b_neg, const Node **d_out, uint8_t *d_neg) {
    if (!body || body->kind != SK_SEQ) return 0;
    const Step *flat[4];
    int nflat = 0;
    if (!flatten_seq_steps(body, flat, &nflat, 4) || nflat != 2) return 0;
    const Step *s0 = flat[0], *s1 = flat[1];
    if (s0->kind != SK_ACT1 || s1->kind != SK_ACT1) return 0;
    Reg *r0 = s0->r, *r1 = s1->r;
    if (!r0->own || !r1->own || r0 == r1 || r0->dims != 1 || r1->dims != 1 || !r0->whole || !r1->whole) return 0;
    if ((r0->bytes != 4 && r0->bytes != 8) || r0->bytes != r1->bytes) return 0;
    if ((s0->act != ADD && s0->act != SUB) || (s1->act != ADD && s1->act != SUB)) return 0;
    const Node *ix0 = s0->ix[0], *ix1 = s1->ix[0];
    if (vec_slot >= 0) {
        if (!is_var_slot(ix0, vec_slot) || !is_var_slot(ix1, vec_slot)) return 0;
    } else {
        if (!is_pure(ix0) || !is_pure(ix1)) return 0;
        if (excl_slot1 >= 0 && (node_uses_slot(ix0, excl_slot1) || node_uses_slot(ix1, excl_slot1))) return 0;
        if (excl_slot2 >= 0 && (node_uses_slot(ix0, excl_slot2) || node_uses_slot(ix1, excl_slot2))) return 0;
    }
    if (!sl2_match_affine_rhs(s0->a, r0->bytes, r1, vec_slot, ix1, excl_slot1, excl_slot2, a_out, a_neg, c_out, c_neg)) return 0;
    if (!sl2_match_affine_rhs(s1->a, r1->bytes, r0, vec_slot, ix0, excl_slot1, excl_slot2, b_out, b_neg, d_out, d_neg)) return 0;
    *r0_out = r0; *r1_out = r1; *act0_out = (uint8_t)s0->act; *act1_out = (uint8_t)s1->act;
    *ix0_out = ix0; *ix1_out = ix1;
    return 1;
}

static int sl2_match_arr_mod(const Node *e, int bytes, int loop_slot, ArrModDesc *out) {
    if (!e) return 0;
    const Node *cur = e;
    uint8_t wrap32 = 0;
    while (cur->kind == NK_I32 || cur->kind == NK_U32) {
        if (!wrap32) wrap32 = (cur->kind == NK_I32) ? 2u : 1u;
        cur = cur->a;
    }
    uint8_t mod_op = AMOD_NONE;
    uint64_t k = 0, mask = UINT64_MAX;
    const int is_add_any = (cur->kind == NK_ADD_W || cur->kind == NK_ADD_U || cur->kind == NK_ADD_I);
    const int is_sub_any = (cur->kind == NK_SUB_W || cur->kind == NK_SUB_U || cur->kind == NK_SUB_I);
    if (is_add_any && counted(cur->b)) {
        if (!wrap32 && cur->kind != NK_ADD_W) wrap32 = (cur->kind == NK_ADD_I) ? 2u : 1u;
        mod_op = AMOD_ADD; k = cur->b->k; cur = cur->a;
    } else if (is_add_any && counted(cur->a)) {
        if (!wrap32 && cur->kind != NK_ADD_W) wrap32 = (cur->kind == NK_ADD_I) ? 2u : 1u;
        mod_op = AMOD_ADD; k = cur->a->k; cur = cur->b;
    } else if (is_sub_any && counted(cur->b)) {
        if (!wrap32 && cur->kind != NK_SUB_W) wrap32 = (cur->kind == NK_SUB_I) ? 2u : 1u;
        mod_op = AMOD_SUB; k = cur->b->k; cur = cur->a;
    } else if (cur->kind == NK_BXOR && counted(cur->b)) { mod_op = AMOD_XOR; k = cur->b->k; cur = cur->a; }
    else if (cur->kind == NK_BXOR && counted(cur->a)) { mod_op = AMOD_XOR; k = cur->a->k; cur = cur->b; }
    else if (cur->kind == NK_BOR && counted(cur->b)) { mod_op = AMOD_OR; k = cur->b->k; cur = cur->a; }
    else if (cur->kind == NK_BOR && counted(cur->a)) { mod_op = AMOD_OR; k = cur->a->k; cur = cur->b; }
    if (bytes == 4) { while (cur->kind == NK_I32 || cur->kind == NK_U32) cur = cur->a; }
    if (cur->kind == NK_BAND && counted(cur->b)) { mask = cur->b->k; cur = cur->a; }
    else if (cur->kind == NK_BAND && counted(cur->a)) { mask = cur->a->k; cur = cur->b; }
    if (bytes == 4) { while (cur->kind == NK_I32 || cur->kind == NK_U32) cur = cur->a; }
    if (cur->kind == NK_LAID1 && reg_readable_flat(cur->r) && cur->r->dims == 1 &&
        (cur->r->bytes == 4 || cur->r->bytes == 8) && is_var_slot(cur->ix[0], loop_slot)) {
        out->r = cur->r; out->mask = mask; out->k = k; out->mod_op = mod_op; out->wrap32 = wrap32;
        return 1;
    }
    return 0;
}

static int sl2_match_arr_mul(const Node *t, int bytes, Reg *dst, int loop_slot,
                             Reg **src_out, int *has_am, ArrModDesc *am, const Node **a_inv, uint8_t *a_neg) {
    if (bytes == 4) { while (t->kind == NK_I32 || t->kind == NK_U32) t = t->a; }
    if (sl2_is_neg(t->kind, bytes)) {
        *a_neg ^= 1u;
        return sl2_match_arr_mul(t->a, bytes, dst, loop_slot, src_out, has_am, am, a_inv, a_neg);
    }
    if (t->kind == NK_LAID1 && t->r != dst && reg_readable_flat(t->r) && t->r->dims == 1 &&
        t->r->bytes == bytes && is_var_slot(t->ix[0], loop_slot)) {
        *src_out = t->r; *has_am = 0; *a_inv = NULL; return 1;
    }
    if (sl2_is_mul(t->kind, bytes)) {
        const Node *la = t->a, *lb = t->b;
        if (la->kind == NK_LAID1 && la->r != dst && reg_readable_flat(la->r) && la->r->dims == 1 &&
            la->r->bytes == bytes && is_var_slot(la->ix[0], loop_slot)) {
            if (sl2_match_arr_mod(lb, bytes, loop_slot, am) && am->r != dst) {
                *src_out = la->r; *has_am = 1; *a_inv = NULL; return 1;
            }
            if (is_pure(lb) && !node_uses_slot(lb, loop_slot)) {
                *src_out = la->r; *has_am = 0; *a_inv = lb; return 1;
            }
        }
        if (lb->kind == NK_LAID1 && lb->r != dst && reg_readable_flat(lb->r) && lb->r->dims == 1 &&
            lb->r->bytes == bytes && is_var_slot(lb->ix[0], loop_slot)) {
            if (sl2_match_arr_mod(la, bytes, loop_slot, am) && am->r != dst) {
                *src_out = lb->r; *has_am = 1; *a_inv = NULL; return 1;
            }
            if (is_pure(la) && !node_uses_slot(la, loop_slot)) {
                *src_out = lb->r; *has_am = 0; *a_inv = la; return 1;
            }
        }
    }
    return 0;
}

static int sl2_match_arr_stmt(const Step *sj, int loop_slot, VecSl2ArrOp *op,
                              const Node **a_inv_out, const Node **c_inv_out) {
    *a_inv_out = NULL; *c_inv_out = NULL;
    memset(op, 0, sizeof *op);
    if (sj->kind != SK_ACT1 || !sj->r->own || sj->r->dims != 1 || !sj->r->whole ||
        (sj->r->bytes != 4 && sj->r->bytes != 8) || (sj->act != ADD && sj->act != SUB) ||
        !is_var_slot(sj->ix[0], loop_slot)) return 0;
    Reg *dst = sj->r;
    const int bytes = dst->bytes;
    op->dst = dst; op->act = (uint8_t)sj->act;
    const Node *cur = sj->a;
    if (bytes == 4) { while (cur->kind == NK_I32 || cur->kind == NK_U32) cur = cur->a; }
    // Peel optional outer invariant constant: (inner + k) or (inner - k)
    if (sl2_is_add(cur->kind, bytes) && is_pure(cur->b) && !node_uses_slot(cur->b, loop_slot)) {
        *c_inv_out = cur->b; op->has_c_inv = 1; op->c_inv_neg = 0; cur = cur->a;
    } else if (sl2_is_add(cur->kind, bytes) && is_pure(cur->a) && !node_uses_slot(cur->a, loop_slot)) {
        *c_inv_out = cur->a; op->has_c_inv = 1; op->c_inv_neg = 0; cur = cur->b;
    } else if (sl2_is_sub(cur->kind, bytes) && is_pure(cur->b) && !node_uses_slot(cur->b, loop_slot)) {
        *c_inv_out = cur->b; op->has_c_inv = 1; op->c_inv_neg = 1; cur = cur->a;
    }
    if (bytes == 4) { while (cur->kind == NK_I32 || cur->kind == NK_U32) cur = cur->a; }
    // Peel optional per-lane array additive term: mul_term (+|-) arr_mod(rc[i])
    int has_am = 0;
    if (sl2_is_add(cur->kind, bytes)) {
        if (sl2_match_arr_mod(cur->b, bytes, loop_slot, &op->cm) && op->cm.r != dst &&
            sl2_match_arr_mul(cur->a, bytes, dst, loop_slot, &op->src, &has_am, &op->am, a_inv_out, &op->a_neg)) {
            op->has_cm = 1; op->cm_neg = 0; op->has_am = (uint8_t)has_am; op->has_a_inv = (*a_inv_out != NULL);
            return 1;
        }
        op->a_neg = 0; *a_inv_out = NULL; has_am = 0;
        if (sl2_match_arr_mod(cur->a, bytes, loop_slot, &op->cm) && op->cm.r != dst &&
            sl2_match_arr_mul(cur->b, bytes, dst, loop_slot, &op->src, &has_am, &op->am, a_inv_out, &op->a_neg)) {
            op->has_cm = 1; op->cm_neg = 0; op->has_am = (uint8_t)has_am; op->has_a_inv = (*a_inv_out != NULL);
            return 1;
        }
        op->a_neg = 0; *a_inv_out = NULL; has_am = 0;
    } else if (sl2_is_sub(cur->kind, bytes)) {
        if (sl2_match_arr_mod(cur->b, bytes, loop_slot, &op->cm) && op->cm.r != dst &&
            sl2_match_arr_mul(cur->a, bytes, dst, loop_slot, &op->src, &has_am, &op->am, a_inv_out, &op->a_neg)) {
            op->has_cm = 1; op->cm_neg = 1; op->has_am = (uint8_t)has_am; op->has_a_inv = (*a_inv_out != NULL);
            return 1;
        }
        op->a_neg = 0; *a_inv_out = NULL; has_am = 0;
    }
    if (sl2_match_arr_mul(cur, bytes, dst, loop_slot, &op->src, &has_am, &op->am, a_inv_out, &op->a_neg)) {
        op->has_am = (uint8_t)has_am; op->has_a_inv = (*a_inv_out != NULL);
        return (op->has_am || op->has_cm || op->has_a_inv || op->has_c_inv || op->a_neg);
    }
    return 0;
}

static int match_rung_shift_expr(const Node *e, int k_slot, int dst_bytes, const Node **base_out, uint8_t *cap32_out) {
    const Node *cur = e;
    uint8_t cap32 = 0;
    if (cur->kind == NK_IF && counted(cur->c) && cur->c->k == 0 &&
        cur->a->kind == NK_LT_S && is_var_slot(cur->a->a, k_slot) && counted(cur->a->b) && cur->a->b->k == 32u) {
        cap32 = 1; cur = cur->b;
    }
    if (dst_bytes == 4 && cur->kind == NK_BAND && counted(cur->b) && cur->b->k == UINT32_MAX) { cur = cur->a; }
    if ((cur->kind == NK_SHL_W || (dst_bytes == 4 && cap32 && (cur->kind == NK_SHL_I || cur->kind == NK_SHL_U))) &&
        is_var_slot(cur->b, k_slot) && is_pure(cur->a) && !node_uses_slot(cur->a, k_slot)) {
        *base_out = cur->a; *cap32_out = cap32;
        return 1;
    }
    return 0;
}

static int match_rotor_rate_node(const Node *e, int idx_slot, uint32_t *a_lo, uint32_t *a_hi, uint32_t *b, uint32_t *c) {
    // Matches (((idx & 0xFFFFFFFF) * a_lo + ((idx >> 32) & 0xFFFFFFFF) * a_hi + b) & 0xFFFFFFFF) | c
    const Node *cur = e;
    uint32_t cv = 0;
    if (cur->kind == NK_BOR && counted(cur->b)) { cv = (uint32_t)cur->b->k; cur = cur->a; }
    if (cur->kind == NK_BAND && counted(cur->b) && cur->b->k == UINT32_MAX) cur = cur->a;
    uint32_t bv = 0;
    if (cur->kind == NK_ADD_W && counted(cur->b)) { bv = (uint32_t)cur->b->k; cur = cur->a; }
    else if (cur->kind == NK_ADD_W && counted(cur->a)) { bv = (uint32_t)cur->a->k; cur = cur->b; }
    if (cur->kind != NK_ADD_W) return 0;
    const Node *t[2] = {cur->a, cur->b};
    int got_lo = 0, got_hi = 0;
    uint32_t alo = 0, ahi = 0;
    for (int i = 0; i < 2; i++) {
        if (t[i]->kind != NK_MUL_W) return 0;
        const Node *x = counted(t[i]->b) ? t[i]->a : counted(t[i]->a) ? t[i]->b : NULL;
        const uint32_t m = counted(t[i]->b) ? (uint32_t)t[i]->b->k : counted(t[i]->a) ? (uint32_t)t[i]->a->k : 0u;
        if (!x || x->kind != NK_BAND || !counted(x->b) || x->b->k != UINT32_MAX) return 0;
        if (is_var_slot(x->a, idx_slot)) { alo = m; got_lo = 1; }
        else if ((x->a->kind == NK_SHR_L || x->a->kind == NK_SHR_W) && is_var_slot(x->a->a, idx_slot) &&
                 counted(x->a->b) && x->a->b->k == 32u) { ahi = m; got_hi = 1; }
        else return 0;
    }
    if (!got_lo || !got_hi) return 0;
    *a_lo = alo; *a_hi = ahi; *b = bv; *c = cv;
    return 1;
}

static void compile_each_scalar(Builder *b, const Step *s, uint16_t end_in);

enum {
    ARX_IX_NONE = 0, ARX_IX_DIRECT, ARX_IX_MASK, ARX_IX_OFF_MASK,
    ARX_IX_OFF, ARX_IX_STRIDE2, ARX_IX_SHR6, ARX_IX_XOR_K, ARX_IX_BFLY
};
enum {
    ARX_AM_DIRECT = 1, ARX_AM_OFF = 2, ARX_AM_STRIDE2 = 4,
    ARX_AM_ROW2D = 8, ARX_AM_MASK = 16, ARX_AM_SHR6 = 32,
    ARX_AM_XORK = 64, ARX_AM_BFLY = 128
};

typedef struct {
    ArxOp ops[ARX_MAX_OPS];
    Reg *arrs[ARX_MAX_REGS];
    Reg *oob_arrs[ARX_MAX_REGS];
    Reg *dirty_regs[ARX_MAX_STMT];
    uint64_t dirty_off[ARX_MAX_STMT];
    uint8_t dirty_kind[ARX_MAX_STMT];
    uint8_t arr_read_modes[ARX_MAX_REGS];
    uint8_t arr_write_modes[ARX_MAX_REGS];
    uint8_t arr_has_off[ARX_MAX_REGS];
    uint8_t arr_off_multi[ARX_MAX_REGS];
    uint64_t arr_off[ARX_MAX_REGS];
    const Node *inv_nodes[ARX_MAX_INVS];
    int let_slot[ARX_MAX_LETS];
    uint8_t let_vreg[ARX_MAX_LETS];
    uint8_t let_ix_kind[ARX_MAX_LETS];
    uint8_t let_ix_i32cap[ARX_MAX_LETS];
    uint64_t let_ix_p0[ARX_MAX_LETS];
    uint64_t let_ix_p1[ARX_MAX_LETS];
    Reg *let_bm_reg[ARX_MAX_LETS];
    uint64_t let_outer_stride[ARX_MAX_LETS];
    Reg *flat_arrs[RED2D_MAX_FLATS];
    uint64_t flat_strides[RED2D_MAX_FLATS];
    uint64_t safe_end, safe_M;
    uint32_t asked_per_lane;
    int loop_slot, outer_slot, nlets, nstmts;
    uint16_t nops;
    uint8_t narrs, n_oob, n_dirty, n_invs, n_flats, vtop, let_vtop, max_vregs;
    uint8_t when_depth, if_depth, has_when, has_complex_oob, has_cond_oob;
} ArxBuilder;

static int arx_reg_ty(const Reg *r) {
    if (r->bytes == 1) return r->sign ? 1 : 0;
    if (r->bytes == 2) return r->sign ? 3 : 2;
    if (r->bytes == 4) return r->sign ? 5 : 4;
    if (r->bytes == 8) return 6;
    return -1;
}

static void arx_note_bound(ArxBuilder *ab, uint64_t lim) {
    if (lim < ab->safe_end) ab->safe_end = lim;
}

static int arx_find_let_idx(const ArxBuilder *ab, int slot_id) {
    for (int i = ab->nlets - 1; i >= 0; i--)
        if (ab->let_slot[i] == slot_id) return i;
    return -1;
}

static int arx_find_let(const ArxBuilder *ab, int slot_id) {
    const int i = arx_find_let_idx(ab, slot_id);
    return i >= 0 ? (int)ab->let_vreg[i] : -1;
}

static const Node *arx_strip_ix_casts(const Node *x, uint8_t *i32cap) {
    while (x && (x->kind == NK_I32 || x->kind == NK_U32)) {
        if (x->kind == NK_I32) *i32cap = 1;
        x = x->a;
    }
    return x;
}

static int arx_match_stride2_even(const ArxBuilder *ab, const Node *x, uint8_t *i32cap) {
    x = arx_strip_ix_casts(x, i32cap);
    if (!x) return 0;
    if (x->kind == NK_VAR) {
        const int li = arx_find_let_idx(ab, x->slot);
        if (li >= 0 && ab->let_ix_kind[li] == ARX_IX_STRIDE2 && ab->let_ix_p0[li] == 0u) {
            *i32cap |= ab->let_ix_i32cap[li];
            return 1;
        }
        return 0;
    }
    if (x->kind == NK_SHL_W || x->kind == NK_SHL_U || x->kind == NK_SHL_I) {
        if (is_var_slot(arx_strip_ix_casts(x->a, i32cap), ab->loop_slot) && counted(x->b) && x->b->k == 1u) {
            if (x->kind != NK_SHL_W) *i32cap = 1;
            return 1;
        }
    }
    if (x->kind == NK_MUL_W || x->kind == NK_MUL_U || x->kind == NK_MUL_I) {
        const Node *a = arx_strip_ix_casts(x->a, i32cap), *b = arx_strip_ix_casts(x->b, i32cap);
        if ((is_var_slot(a, ab->loop_slot) && counted(b) && b->k == 2u) ||
            (is_var_slot(b, ab->loop_slot) && counted(a) && a->k == 2u)) {
            if (x->kind != NK_MUL_W) *i32cap = 1;
            return 1;
        }
    }
    return 0;
}

static int arx_match_idx(const ArxBuilder *ab, const Node *ix, uint64_t *p0, uint64_t *p1, uint8_t *i32cap_out) {
    uint8_t cap = 0;
    *p0 = 0; *p1 = 0; *i32cap_out = 0;
    if (!ix) return ARX_IX_NONE;
    ix = arx_strip_ix_casts(ix, &cap);
    if (!ix) return ARX_IX_NONE;
    if (is_var_slot(ix, ab->loop_slot)) { *i32cap_out = cap; return ARX_IX_DIRECT; }
    if (ix->kind == NK_VAR) {
        const int li = arx_find_let_idx(ab, ix->slot);
        if (li >= 0 && ab->let_ix_kind[li] != ARX_IX_NONE) {
            *p0 = ab->let_ix_p0[li];
            *p1 = ab->let_ix_p1[li];
            *i32cap_out = (uint8_t)(cap | ab->let_ix_i32cap[li]);
            return ab->let_ix_kind[li];
        }
        return ARX_IX_NONE;
    }
    // i & M  OR  (i + C) & M
    if (ix->kind == NK_BAND) {
        const Node *var_side = NULL;
        uint64_t mask = 0;
        if (counted(ix->b)) { var_side = ix->a; mask = ix->b->k; }
        else if (counted(ix->a)) { var_side = ix->b; mask = ix->a->k; }
        if (var_side) {
            uint8_t vcap = cap;
            const Node *vs = arx_strip_ix_casts(var_side, &vcap);
            if (is_var_slot(vs, ab->loop_slot) && (!vcap || mask <= UINT32_C(0x7fffffff))) {
                *p0 = mask; *i32cap_out = vcap;
                return ARX_IX_MASK;
            }
            if (vs && (vs->kind == NK_ADD_W || vs->kind == NK_ADD_U || vs->kind == NK_ADD_I)) {
                uint8_t acap = (uint8_t)(vcap | (vs->kind == NK_ADD_I));
                const Node *aa = arx_strip_ix_casts(vs->a, &acap), *bb = arx_strip_ix_casts(vs->b, &acap);
                uint64_t off = 0;
                int matched = 0;
                if (is_var_slot(aa, ab->loop_slot) && counted(bb)) { off = bb->k; matched = 1; }
                else if (is_var_slot(bb, ab->loop_slot) && counted(aa)) { off = aa->k; matched = 1; }
                if (matched && off <= UINT32_MAX && mask <= UINT32_MAX &&
                    (!acap || mask <= UINT32_C(0x7fffffff))) {
                    *p0 = mask; *p1 = off; *i32cap_out = acap;
                    return ARX_IX_OFF_MASK;
                }
            }
        }
    }
    // 2*i
    if (arx_match_stride2_even(ab, ix, &cap)) {
        *p0 = 0; *i32cap_out = cap;
        return ARX_IX_STRIDE2;
    }
    // 2*i + 1  OR  (2*i) | 1  OR  i + C
    if (ix->kind == NK_BOR) {
        if ((arx_match_stride2_even(ab, ix->a, &cap) && counted(ix->b) && ix->b->k == 1u) ||
            (arx_match_stride2_even(ab, ix->b, &cap) && counted(ix->a) && ix->a->k == 1u)) {
            *p0 = 1; *i32cap_out = cap;
            return ARX_IX_STRIDE2;
        }
    }
    if (ix->kind == NK_ADD_W || ix->kind == NK_ADD_U || ix->kind == NK_ADD_I) {
        uint8_t acap = (uint8_t)(cap | (ix->kind != NK_ADD_W));
        if ((arx_match_stride2_even(ab, ix->a, &acap) && counted(ix->b) && ix->b->k == 1u) ||
            (arx_match_stride2_even(ab, ix->b, &acap) && counted(ix->a) && ix->a->k == 1u)) {
            *p0 = 1; *i32cap_out = acap;
            return ARX_IX_STRIDE2;
        }
        const Node *aa = arx_strip_ix_casts(ix->a, &acap), *bb = arx_strip_ix_casts(ix->b, &acap);
        uint64_t off = 0;
        int matched = 0;
        if (is_var_slot(aa, ab->loop_slot) && counted(bb)) { off = bb->k; matched = 1; }
        else if (is_var_slot(bb, ab->loop_slot) && counted(aa)) { off = aa->k; matched = 1; }
        if (matched && off > 0u && off <= UINT32_C(0x7fffffff)) {
            *p0 = off; *i32cap_out = acap;
            return ARX_IX_OFF;
        }
    }
    // i >> 6
    if ((ix->kind == NK_SHR_W || ix->kind == NK_SHR_U || ix->kind == NK_SHR_L || ix->kind == NK_SHR_I) &&
        counted(ix->b) && ix->b->k == 6u) {
        uint8_t scap = cap;
        if (is_var_slot(arx_strip_ix_casts(ix->a, &scap), ab->loop_slot)) {
            *i32cap_out = scap;
            return ARX_IX_SHR6;
        }
    }
    // i ^ K (bijective XOR permutation)
    if (ix->kind == NK_BXOR) {
        uint8_t xcap = cap;
        const Node *a = arx_strip_ix_casts(ix->a, &xcap), *b = arx_strip_ix_casts(ix->b, &xcap);
        uint64_t kv = 0; int matched = 0;
        if (is_var_slot(a, ab->loop_slot) && counted(b)) { kv = b->k; matched = 1; }
        else if (is_var_slot(b, ab->loop_slot) && counted(a)) { kv = a->k; matched = 1; }
        if (matched && kv > 0u && kv <= UINT32_C(0x7fffffff)) {
            *p0 = kv; *i32cap_out = xcap;
            return ARX_IX_XOR_K;
        }
    }
    // Radix-2 butterfly: lo = ((p >> s) << (s + 1)) + (p & ((1<<s)-1))  |  hi = lo + (1 << s)
    if (ix->kind == NK_ADD_W || ix->kind == NK_ADD_U || ix->kind == NK_ADD_I || ix->kind == NK_BOR) {
        uint8_t bcap = (uint8_t)(cap | (ix->kind == NK_ADD_I));
        const Node *a = arx_strip_ix_casts(ix->a, &bcap), *b = arx_strip_ix_casts(ix->b, &bcap);
        // Check hi = lo_var + (1 << s)
        for (int side = 0; side < 2; side++) {
            const Node *v = (side == 0) ? a : b;
            const Node *c = (side == 0) ? b : a;
            if (v && v->kind == NK_VAR && counted(c)) {
                const int li = arx_find_let_idx(ab, v->slot);
                if (li >= 0 && ab->let_ix_kind[li] == ARX_IX_BFLY && ab->let_ix_p1[li] == 0u &&
                    c->k == (UINT64_C(1) << ab->let_ix_p0[li])) {
                    *p0 = ab->let_ix_p0[li]; *p1 = 1u;
                    *i32cap_out = (uint8_t)(bcap | ab->let_ix_i32cap[li]);
                    return ARX_IX_BFLY;
                }
            }
        }
        // Check lo = ((p >> s) << (s+1)) (+ |) (p & ((1<<s)-1))
        for (int side = 0; side < 2; side++) {
            const Node *hi_part = (side == 0) ? a : b;
            const Node *lo_part = (side == 0) ? b : a;
            if (!hi_part || !lo_part) continue;
            if ((hi_part->kind == NK_SHL_W || hi_part->kind == NK_SHL_U || hi_part->kind == NK_SHL_I) &&
                counted(hi_part->b) && hi_part->b->k >= 2u && hi_part->b->k <= 21u) {
                const uint64_t s = hi_part->b->k - 1u;
                uint8_t hcap = bcap;
                const Node *shr = arx_strip_ix_casts(hi_part->a, &hcap);
                if (shr && (shr->kind == NK_SHR_W || shr->kind == NK_SHR_U || shr->kind == NK_SHR_L || shr->kind == NK_SHR_I) &&
                    counted(shr->b) && shr->b->k == s &&
                    is_var_slot(arx_strip_ix_casts(shr->a, &hcap), ab->loop_slot) &&
                    lo_part->kind == NK_BAND) {
                    const uint64_t mask = (UINT64_C(1) << s) - 1u;
                    const Node *la = arx_strip_ix_casts(lo_part->a, &hcap), *lb = arx_strip_ix_casts(lo_part->b, &hcap);
                    if ((is_var_slot(la, ab->loop_slot) && counted(lb) && lb->k == mask) ||
                        (is_var_slot(lb, ab->loop_slot) && counted(la) && la->k == mask)) {
                        *p0 = s; *p1 = 0u; *i32cap_out = hcap;
                        return ARX_IX_BFLY;
                    }
                }
            }
        }
    }
    return ARX_IX_NONE;
}

static int arx_nodes_same(const Node *x, const Node *y) {
    if (x == y) return 1;
    if (!x || !y || x->kind != y->kind) return 0;
    if (x->kind == NK_NUM) return x->k == y->k;
    if (x->kind == NK_VAR) return x->slot == y->slot;
    if (x->kind == NK_LAID1) return x->r == y->r && arx_nodes_same(x->ix[0], y->ix[0]);
    if (x->kind == NK_WIRE) return x->r == y->r && x->wire == y->wire && arx_nodes_same(x->ix[0], y->ix[0]);
    if (x->kind == NK_GIVEN) {
        if (x->n != y->n) return 0;
        for (int i = 0; i < x->n; i++) if (x->into[i] != y->into[i] || !arx_nodes_same(x->ix[i], y->ix[i])) return 0;
        return arx_nodes_same(x->a, y->a);
    }
    if (x->kind == NK_WORD1 || x->kind == NK_WORD2 || x->kind == NK_WORD3)
        return x->exact_op == y->exact_op && arx_nodes_same(x->a, y->a) && arx_nodes_same(x->b, y->b) && arx_nodes_same(x->c, y->c);
    return arx_nodes_same(x->a, y->a) && arx_nodes_same(x->b, y->b) && arx_nodes_same(x->c, y->c);
}

static int arx_node_uses_local(const ArxBuilder *ab, const Node *n) {
    if (!n) return 0;
    if (n->kind == NK_VAR) return n->slot == ab->loop_slot || (ab->outer_slot >= 0 && n->slot == ab->outer_slot) || arx_find_let(ab, n->slot) >= 0;
    if (n->kind == NK_LAID1 || n->kind == NK_LAID || n->kind == NK_NEST || n->kind == NK_WIRE || n->kind == NK_CALL) return 1;
    if (n->kind == NK_GIVEN) {
        for (int i = 0; i < n->n; i++) if (arx_node_uses_local(ab, n->ix[i])) return 1;
        return arx_node_uses_local(ab, n->a);
    }
    return arx_node_uses_local(ab, n->a) || arx_node_uses_local(ab, n->b) || arx_node_uses_local(ab, n->c);
}

static int arx_alloc_vreg(ArxBuilder *ab) {
    if (ab->vtop >= ARX_MAX_VREGS) return -1;
    const int r = (int)ab->vtop++;
    if (ab->vtop > ab->max_vregs) ab->max_vregs = ab->vtop;
    return r;
}

static int arx_emit(ArxBuilder *ab, uint8_t op, uint8_t dst, uint8_t a, uint8_t b, uint64_t imm) {
    if (ab->nops >= ARX_MAX_OPS) return 0;
    ab->ops[ab->nops++] = (ArxOp){op, dst, a, b, imm};
    return 1;
}

static int arx_add_oob(ArxBuilder *ab, Reg *r) {
    for (int i = 0; i < (int)ab->n_oob; i++) if (ab->oob_arrs[i] == r) return 1;
    if (ab->n_oob >= ARX_MAX_REGS) return 0;
    ab->oob_arrs[ab->n_oob++] = r;
    return 1;
}

static int arx_add_arr_ex(ArxBuilder *ab, Reg *r, int needs_oob, uint8_t mode_bit, int is_write, uint64_t off_val) {
    if (needs_oob) {
        if (ab->when_depth > 0 || ab->if_depth > 0) ab->has_cond_oob = 1;
        else if (!arx_add_oob(ab, r)) return -1;
    }
    int idx = -1;
    for (int i = 0; i < (int)ab->narrs; i++)
        if (ab->arrs[i] == r) { idx = i; break; }
    if (idx < 0) {
        if (ab->narrs >= ARX_MAX_REGS) return -1;
        idx = (int)ab->narrs++;
        ab->arrs[idx] = r;
    }
    if (is_write) ab->arr_write_modes[idx] |= mode_bit;
    else ab->arr_read_modes[idx] |= mode_bit;
    if (mode_bit == ARX_AM_OFF || mode_bit == ARX_AM_XORK || mode_bit == ARX_AM_BFLY) {
        if (!ab->arr_has_off[idx]) { ab->arr_has_off[idx] = 1; ab->arr_off[idx] = off_val; }
        else if (ab->arr_off[idx] != off_val) ab->arr_off_multi[idx] = 1;
    }
    return idx;
}

static int arx_add_arr(ArxBuilder *ab, Reg *r, int needs_oob) {
    if (needs_oob) arx_note_bound(ab, r->dim[0]);
    return arx_add_arr_ex(ab, r, needs_oob, needs_oob ? ARX_AM_DIRECT : ARX_AM_MASK, 0, 0);
}

static int arx_add_dirty_ex(ArxBuilder *ab, Reg *r, uint8_t kind, uint64_t off) {
    for (int i = 0; i < (int)ab->n_dirty; i++)
        if (ab->dirty_regs[i] == r && ab->dirty_kind[i] == kind && ab->dirty_off[i] == off) return 1;
    if (ab->n_dirty >= ARX_MAX_STMT) return 0;
    ab->dirty_regs[ab->n_dirty] = r;
    ab->dirty_kind[ab->n_dirty] = kind;
    ab->dirty_off[ab->n_dirty] = off;
    ab->n_dirty++;
    return 1;
}

static int arx_add_dirty(ArxBuilder *ab, Reg *r) {
    return arx_add_dirty_ex(ab, r, 0, 0);
}

static int arx_add_inv(ArxBuilder *ab, const Node *n) {
    for (int i = 0; i < (int)ab->n_invs; i++) if (nodes_same_pure(ab->inv_nodes[i], n)) return i;
    if (ab->n_invs >= ARX_MAX_INVS) return -1;
    ab->inv_nodes[ab->n_invs] = n;
    return (int)ab->n_invs++;
}

static uint8_t arx_direct_ld_op(int ty) {
    static const uint8_t tbl[7] = { ARX_LD_U8, ARX_LD_I8, ARX_LD_U16, ARX_LD_I16, ARX_LD_U32, ARX_LD_I32, ARX_LD_64 };
    return tbl[ty];
}

static uint8_t arx_mask_ld_op(int ty) {
    static const uint8_t tbl[7] = { ARX_LD_U8_M, ARX_LD_I8_M, ARX_LD_U16_M, ARX_LD_I16_M, ARX_LD_U32_M, ARX_LD_I32_M, ARX_LD_64_M };
    return tbl[ty];
}

static int arx_match_outer_row(const ArxBuilder *ab, const Node *x, uint64_t *stride_out) {
    if (!x || ab->outer_slot < 0) return 0;
    uint8_t dummy = 0;
    x = arx_strip_ix_casts(x, &dummy);
    if (!x) return 0;
    if (x->kind == NK_VAR) {
        const int li = arx_find_let_idx(ab, x->slot);
        if (li >= 0 && ab->let_outer_stride[li] > 0u) { *stride_out = ab->let_outer_stride[li]; return 1; }
        return 0;
    }
    if (x->kind == NK_MUL_W || x->kind == NK_MUL_U || x->kind == NK_MUL_I) {
        const Node *a = arx_strip_ix_casts(x->a, &dummy), *b = arx_strip_ix_casts(x->b, &dummy);
        if (is_var_slot(a, ab->outer_slot) && counted(b) && b->k > 0u && b->k <= UINT32_C(0x7fffffff)) { *stride_out = b->k; return 1; }
        if (is_var_slot(b, ab->outer_slot) && counted(a) && a->k > 0u && a->k <= UINT32_C(0x7fffffff)) { *stride_out = a->k; return 1; }
    }
    if (x->kind == NK_SHL_W || x->kind == NK_SHL_U || x->kind == NK_SHL_I) {
        const Node *a = arx_strip_ix_casts(x->a, &dummy);
        if (is_var_slot(a, ab->outer_slot) && counted(x->b) && x->b->k >= 1u && x->b->k <= 30u) {
            *stride_out = UINT64_C(1) << x->b->k;
            return 1;
        }
    }
    return 0;
}

static int arx_match_flat_ad(const ArxBuilder *ab, const Node *ix, uint64_t *stride_out) {
    if (!ix || ab->outer_slot < 0) return 0;
    uint8_t dummy = 0;
    ix = arx_strip_ix_casts(ix, &dummy);
    if (!ix || (ix->kind != NK_ADD_W && ix->kind != NK_ADD_U && ix->kind != NK_ADD_I)) return 0;
    const Node *a = arx_strip_ix_casts(ix->a, &dummy), *b = arx_strip_ix_casts(ix->b, &dummy);
    if (arx_match_outer_row(ab, a, stride_out) && is_var_slot(b, ab->loop_slot)) return 1;
    if (arx_match_outer_row(ab, b, stride_out) && is_var_slot(a, ab->loop_slot)) return 1;
    return 0;
}

static int arx_add_flat_bound(ArxBuilder *ab, Reg *r, uint64_t stride) {
    for (int i = 0; i < (int)ab->n_flats; i++)
        if (ab->flat_arrs[i] == r && ab->flat_strides[i] == stride) return 1;
    if (ab->n_flats >= RED2D_MAX_FLATS) return 0;
    ab->flat_arrs[ab->n_flats] = r;
    ab->flat_strides[ab->n_flats] = stride;
    ab->n_flats++;
    return 1;
}

static int arx_match_ad_mask(const ArxBuilder *ab, const Node *ix, uint64_t *mask_out) {
    if (!ix || ab->outer_slot < 0) return 0;
    uint8_t icap = 0;
    ix = arx_strip_ix_casts(ix, &icap);
    if (!ix || ix->kind != NK_BAND) return 0;
    const Node *vs = NULL; uint64_t m = 0;
    if (counted(ix->b)) { vs = ix->a; m = ix->b->k; }
    else if (counted(ix->a)) { vs = ix->b; m = ix->a->k; }
    if (!vs) return 0;
    vs = arx_strip_ix_casts(vs, &icap);
    if (!vs || (vs->kind != NK_ADD_W && vs->kind != NK_ADD_U && vs->kind != NK_ADD_I)) return 0;
    if (vs->kind == NK_ADD_I) icap = 1;
    const Node *a = arx_strip_ix_casts(vs->a, &icap), *b = arx_strip_ix_casts(vs->b, &icap);
    if (icap && m > UINT32_C(0x7fffffff)) return 0;
    if ((is_var_slot(a, ab->outer_slot) && is_var_slot(b, ab->loop_slot)) ||
        (is_var_slot(b, ab->outer_slot) && is_var_slot(a, ab->loop_slot))) {
        *mask_out = m;
        return 1;
    }
    return 0;
}

static uint64_t arx_xork_safe_lim(uint64_t dim0, uint64_t kv) {
    if (dim0 == 0u || kv >= dim0) return 0u;
    const unsigned msb = 63u - (unsigned)glean_clz64((int64_t)dim0);
    const uint64_t p = UINT64_C(1) << msb;
    return (kv < p) ? p : 0u;
}

static int arx_compile_expr(ArxBuilder *ab, const Node *n) {
    if (!n) return -1;
    if (counted(n)) {
        const int dst = arx_alloc_vreg(ab);
        if (dst < 0 || !arx_emit(ab, ARX_LD_IMM, (uint8_t)dst, 0, 0, n->k)) return -1;
        return dst;
    }
    if (n->kind == NK_VAR) {
        if (n->slot == ab->loop_slot) {
            const int dst = arx_alloc_vreg(ab);
            if (dst < 0 || !arx_emit(ab, ARX_LD_I, (uint8_t)dst, 0, 0, 0)) return -1;
            return dst;
        }
        if (ab->outer_slot >= 0 && n->slot == ab->outer_slot) {
            const int dst = arx_alloc_vreg(ab);
            if (dst < 0 || !arx_emit(ab, ARX_LD_OUTER_I, (uint8_t)dst, 0, 0, 0)) return -1;
            return dst;
        }
        const int lv = arx_find_let(ab, n->slot);
        if (lv >= 0 && lv != 255) return lv;
        if (lv == 255) return -1; // lazy bm64 let referenced outside when condition
        const int inv = arx_add_inv(ab, n);
        const int dst = arx_alloc_vreg(ab);
        if (inv < 0 || dst < 0 || !arx_emit(ab, ARX_LD_INV, (uint8_t)dst, (uint8_t)inv, 0, 0)) return -1;
        return dst;
    }
    // Hoist any pure loop- and let-invariant subexpression into a single invariant scalar slot
    if (is_pure(n) && !arx_node_uses_local(ab, n)) {
        const int inv = arx_add_inv(ab, n);
        const int dst = arx_alloc_vreg(ab);
        if (inv < 0 || dst < 0 || !arx_emit(ab, ARX_LD_INV, (uint8_t)dst, (uint8_t)inv, 0, 0)) return -1;
        return dst;
    }
    if (n->kind == NK_LAID1) {
        const int ty = arx_reg_ty(n->r);
        if (!reg_readable_flat(n->r) || n->r->dims != 1 || ty < 0) return -1;
        uint64_t p0 = 0, p1 = 0; uint8_t i32cap = 0;
        const int ik = arx_match_idx(ab, n->ix[0], &p0, &p1, &i32cap);
        if (ik == ARX_IX_DIRECT) {
            const int ai = arx_add_arr(ab, n->r, 1);
            const int dst = arx_alloc_vreg(ab);
            if (ai < 0 || dst < 0 || !arx_emit(ab, arx_direct_ld_op(ty), (uint8_t)dst, (uint8_t)ai, 0, 0)) return -1;
            return dst;
        }
        if (ik == ARX_IX_MASK && p0 < n->r->dim[0]) {
            const int ai = arx_add_arr_ex(ab, n->r, 0, ARX_AM_MASK, 0, 0);
            const int dst = arx_alloc_vreg(ab);
            if (ai < 0 || dst < 0 || !arx_emit(ab, arx_mask_ld_op(ty), (uint8_t)dst, (uint8_t)ai, 0, p0)) return -1;
            return dst;
        }
        if (ik == ARX_IX_OFF_MASK && p0 < n->r->dim[0]) {
            const int ai = arx_add_arr_ex(ab, n->r, 0, ARX_AM_MASK, 0, 0);
            const int dst = arx_alloc_vreg(ab);
            const uint64_t packed = ((uint64_t)(uint32_t)p1 << 32) | (uint64_t)(uint32_t)p0;
            if (ai < 0 || dst < 0 || !arx_emit(ab, ARX_LD_OFF_M, (uint8_t)dst, (uint8_t)ai, (uint8_t)ty, packed)) return -1;
            return dst;
        }
        if (ik == ARX_IX_OFF) {
            uint64_t lim = (p0 < n->r->dim[0]) ? (n->r->dim[0] - p0) : 0u;
            if (i32cap && p0 <= UINT32_C(0x7fffffff)) {
                const uint64_t c32 = UINT64_C(0x7fffffff) - p0;
                if (c32 < lim) lim = c32;
            }
            arx_note_bound(ab, lim);
            ab->has_complex_oob = 1;
            const int ai = arx_add_arr_ex(ab, n->r, 0, ARX_AM_OFF, 0, p0);
            const int dst = arx_alloc_vreg(ab);
            if (ai < 0 || dst < 0 || !arx_emit(ab, ARX_LD_OFF, (uint8_t)dst, (uint8_t)ai, (uint8_t)ty, p0)) return -1;
            return dst;
        }
        if (ik == ARX_IX_STRIDE2) {
            uint64_t lim = (p0 == 0u) ? ((n->r->dim[0] + 1u) >> 1) : (n->r->dim[0] >> 1);
            if (i32cap && lim > UINT64_C(0x3fffffff)) lim = UINT64_C(0x3fffffff);
            arx_note_bound(ab, lim);
            ab->has_complex_oob = 1;
            const int ai = arx_add_arr_ex(ab, n->r, 0, ARX_AM_STRIDE2, 0, 0);
            const int dst = arx_alloc_vreg(ab);
            if (ai < 0 || dst < 0 || !arx_emit(ab, ARX_LD_S2, (uint8_t)dst, (uint8_t)ai, (uint8_t)ty, p0)) return -1;
            return dst;
        }
        if (ik == ARX_IX_SHR6) {
            const uint64_t lim = (n->r->dim[0] >= (UINT64_C(1) << 57)) ? UINT64_MAX : (n->r->dim[0] << 6);
            arx_note_bound(ab, lim);
            ab->has_complex_oob = 1;
            const int ai = arx_add_arr_ex(ab, n->r, 0, ARX_AM_SHR6, 0, 0);
            const int dst = arx_alloc_vreg(ab);
            if (ai < 0 || dst < 0 || !arx_emit(ab, ARX_LD_SHR6, (uint8_t)dst, (uint8_t)ai, (uint8_t)ty, 0)) return -1;
            return dst;
        }
        if (ik == ARX_IX_XOR_K) {
            uint64_t lim = arx_xork_safe_lim(n->r->dim[0], p0);
            if (i32cap && lim > UINT64_C(0x7fffffff)) lim = UINT64_C(0x7fffffff);
            arx_note_bound(ab, lim);
            ab->has_complex_oob = 1;
            const int ai = arx_add_arr_ex(ab, n->r, 0, ARX_AM_XORK, 0, p0);
            const int dst = arx_alloc_vreg(ab);
            if (ai < 0 || dst < 0 || !arx_emit(ab, ARX_LD_XOR_K, (uint8_t)dst, (uint8_t)ai, (uint8_t)ty, p0)) return -1;
            return dst;
        }
        if (ik == ARX_IX_BFLY) {
            uint64_t lim = (n->r->dim[0] >> (p0 + 1u)) << p0;
            if (i32cap && lim > UINT64_C(0x3fffffff)) lim = UINT64_C(0x3fffffff);
            arx_note_bound(ab, lim);
            ab->has_complex_oob = 1;
            const int ai = arx_add_arr_ex(ab, n->r, 0, ARX_AM_BFLY, 0, p0);
            const int dst = arx_alloc_vreg(ab);
            const uint64_t packed = (p0 & 31u) | (p1 << 6);
            if (ai < 0 || dst < 0 || !arx_emit(ab, ARX_LD_BFLY, (uint8_t)dst, (uint8_t)ai, (uint8_t)ty, packed)) return -1;
            return dst;
        }
        if (ab->outer_slot >= 0) {
            uint8_t ocap = 0;
            if (is_var_slot(arx_strip_ix_casts(n->ix[0], &ocap), ab->outer_slot)) {
                if (n->r->dim[0] < ab->safe_M) ab->safe_M = n->r->dim[0];
                const int ai = arx_add_arr_ex(ab, n->r, 0, ARX_AM_DIRECT, 0, 0);
                const int dst = arx_alloc_vreg(ab);
                if (ai < 0 || dst < 0 || !arx_emit(ab, ARX_LD_OUTER_1D, (uint8_t)dst, (uint8_t)ai, (uint8_t)ty, 0)) return -1;
                return dst;
            }
            uint64_t admask = 0;
            if (arx_match_ad_mask(ab, n->ix[0], &admask) && admask < n->r->dim[0]) {
                const int ai = arx_add_arr_ex(ab, n->r, 0, ARX_AM_MASK, 0, 0);
                const int dst = arx_alloc_vreg(ab);
                if (ai < 0 || dst < 0 || !arx_emit(ab, ARX_LD_AD_MASK, (uint8_t)dst, (uint8_t)ai, (uint8_t)ty, admask)) return -1;
                return dst;
            }
            uint64_t fstride = 0;
            if (arx_match_flat_ad(ab, n->ix[0], &fstride) && arx_add_flat_bound(ab, n->r, fstride)) {
                const int ai = arx_add_arr_ex(ab, n->r, 0, ARX_AM_ROW2D, 0, 0);
                const int dst = arx_alloc_vreg(ab);
                if (ai < 0 || dst < 0 || !arx_emit(ab, ARX_LD_FLAT_AD, (uint8_t)dst, (uint8_t)ai, (uint8_t)ty, fstride)) return -1;
                return dst;
            }
        }
        return -1;
    }
    if (n->kind == NK_LAID) {
        const int ty = arx_reg_ty(n->r);
        if (!reg_readable_flat(n->r) || n->r->dims != 2 || ty < 0) return -1;
        if (counted(n->ix[0]) && n->ix[0]->k < n->r->dim[0] && is_var_slot(n->ix[1], ab->loop_slot)) {
            arx_note_bound(ab, n->r->dim[1]);
            ab->has_complex_oob = 1;
            const int ai = arx_add_arr_ex(ab, n->r, 0, ARX_AM_ROW2D, 0, 0);
            const int dst = arx_alloc_vreg(ab);
            const uint64_t row_off = n->ix[0]->k * n->r->dim[1];
            if (ai < 0 || dst < 0 || !arx_emit(ab, ARX_LD_ROW2D, (uint8_t)dst, (uint8_t)ai, (uint8_t)ty, row_off)) return -1;
            return dst;
        }
        if (ab->outer_slot >= 0) {
            uint8_t c0 = 0, c1 = 0;
            if (is_var_slot(arx_strip_ix_casts(n->ix[0], &c0), ab->outer_slot)) {
                if (is_var_slot(arx_strip_ix_casts(n->ix[1], &c1), ab->loop_slot)) {
                    if (n->r->dim[0] < ab->safe_M) ab->safe_M = n->r->dim[0];
                    arx_note_bound(ab, n->r->dim[1]);
                    const int ai = arx_add_arr_ex(ab, n->r, 0, ARX_AM_ROW2D, 0, 0);
                    const int dst = arx_alloc_vreg(ab);
                    if (ai < 0 || dst < 0 || !arx_emit(ab, ARX_LD_2D_AD, (uint8_t)dst, (uint8_t)ai, (uint8_t)ty, n->r->dim[1])) return -1;
                    return dst;
                }
                uint64_t mp0 = 0, mp1 = 0;
                if (arx_match_idx(ab, n->ix[1], &mp0, &mp1, &c1) == ARX_IX_MASK &&
                    mp0 < n->r->dim[1] && n->r->dim[1] <= UINT32_MAX && mp0 <= UINT32_MAX) {
                    if (n->r->dim[0] < ab->safe_M) ab->safe_M = n->r->dim[0];
                    const int ai = arx_add_arr_ex(ab, n->r, 0, ARX_AM_ROW2D, 0, 0);
                    const int dst = arx_alloc_vreg(ab);
                    const uint64_t packed = ((uint64_t)(uint32_t)n->r->dim[1] << 32) | (uint64_t)(uint32_t)mp0;
                    if (ai < 0 || dst < 0 || !arx_emit(ab, ARX_LD_2D_ADM, (uint8_t)dst, (uint8_t)ai, (uint8_t)ty, packed)) return -1;
                    return dst;
                }
            }
        }
        return -1;
    }
    if (n->kind == NK_IF) {
        const int vc = arx_compile_expr(ab, n->a);
        if (vc < 0) return -1;
        ab->if_depth++;
        const int vt = arx_compile_expr(ab, n->b);
        const int vf = (vt >= 0) ? arx_compile_expr(ab, n->c) : -1;
        ab->if_depth--;
        const int dst = (vf >= 0) ? arx_alloc_vreg(ab) : -1;
        if (dst < 0 || !arx_emit(ab, ARX_SELECT, (uint8_t)dst, (uint8_t)vt, (uint8_t)vf, (uint64_t)(uint8_t)vc)) return -1;
        return dst;
    }
    if (n->kind == NK_GIVEN) {
        const int saved_nlets = ab->nlets;
        const uint8_t saved_let_vtop = ab->let_vtop;
        for (int i = 0; i < n->n; i++) {
            if (ab->nlets >= ARX_MAX_LETS) return -1;
            uint64_t lp0 = 0, lp1 = 0; uint8_t lcap = 0;
            const int lkind = arx_match_idx(ab, n->ix[i], &lp0, &lp1, &lcap);
            const int vi = arx_compile_expr(ab, n->ix[i]);
            if (vi < 0) return -1;
            ab->let_slot[ab->nlets] = n->into[i];
            ab->let_vreg[ab->nlets] = (uint8_t)vi;
            ab->let_ix_kind[ab->nlets] = (uint8_t)lkind;
            ab->let_ix_i32cap[ab->nlets] = lcap;
            ab->let_ix_p0[ab->nlets] = lp0;
            ab->let_ix_p1[ab->nlets] = lp1;
            ab->let_bm_reg[ab->nlets] = NULL;
            ab->nlets++;
            if ((uint8_t)(vi + 1) > ab->let_vtop) ab->let_vtop = (uint8_t)(vi + 1);
        }
        const int res = arx_compile_expr(ab, n->a);
        ab->nlets = saved_nlets;
        ab->let_vtop = saved_let_vtop;
        return res;
    }
    if (n->kind == NK_WORD1) {
        uint8_t eop = 255;
        switch (n->exact_op) {
        case EX1_POPC32: eop = ARX_POPC32; break;
        case EX1_POPC64: eop = ARX_POPC64; break;
        case EX1_CLZ32:  eop = ARX_CLZ32;  break;
        case EX1_CLZ64:  eop = ARX_CLZ64;  break;
        case EX1_CTZ32:  eop = ARX_CTZ32;  break;
        case EX1_CTZ64:  eop = ARX_CTZ64;  break;
        default: return -1;
        }
        const int va = arx_compile_expr(ab, n->a);
        const int dst = arx_alloc_vreg(ab);
        if (va < 0 || dst < 0 || !arx_emit(ab, eop, (uint8_t)dst, (uint8_t)va, 0, 0)) return -1;
        return dst;
    }
    if (n->kind == NK_WORD2) {
        if (n->exact_op == EX2_ROTL32 || n->exact_op == EX2_ROTR32 ||
            n->exact_op == EX2_ROTL64 || n->exact_op == EX2_ROTR64) {
            const int va = arx_compile_expr(ab, n->a);
            if (va < 0) return -1;
            if (counted(n->b)) {
                const uint8_t kop = (n->exact_op == EX2_ROTL32) ? ARX_ROTL32_K :
                                    (n->exact_op == EX2_ROTR32) ? ARX_ROTR32_K :
                                    (n->exact_op == EX2_ROTL64) ? ARX_ROTL64_K : ARX_ROTR64_K;
                const int dst = arx_alloc_vreg(ab);
                if (dst < 0 || !arx_emit(ab, kop, (uint8_t)dst, (uint8_t)va, 0, n->b->k)) return -1;
                return dst;
            }
            const int vb = arx_compile_expr(ab, n->b);
            const uint8_t vop = (n->exact_op == EX2_ROTL32) ? ARX_ROTL32 :
                                (n->exact_op == EX2_ROTR32) ? ARX_ROTR32 :
                                (n->exact_op == EX2_ROTL64) ? ARX_ROTL64 : ARX_ROTR64;
            const int dst = arx_alloc_vreg(ab);
            if (vb < 0 || dst < 0 || !arx_emit(ab, vop, (uint8_t)dst, (uint8_t)va, (uint8_t)vb, 0)) return -1;
            return dst;
        }
        if (n->exact_op == EX2_MULHI64 || n->exact_op == EX2_MULQ) {
            const int va = arx_compile_expr(ab, n->a);
            const int vb = (va >= 0) ? arx_compile_expr(ab, n->b) : -1;
            const int dst = (vb >= 0) ? arx_alloc_vreg(ab) : -1;
            const uint8_t eop = (n->exact_op == EX2_MULQ) ? ARX_MULQ : ARX_MULHI64;
            if (dst < 0 || !arx_emit(ab, eop, (uint8_t)dst, (uint8_t)va, (uint8_t)vb, 0)) return -1;
            return dst;
        }
        return -1;
    }
    if (n->kind == NK_WORD3) {
        if (n->exact_op == EX3_MOD_ADD || n->exact_op == EX3_MOD_SUB) {
            const int va = arx_compile_expr(ab, n->a);
            const int vb = (va >= 0) ? arx_compile_expr(ab, n->b) : -1;
            const int vc = (vb >= 0) ? arx_compile_expr(ab, n->c) : -1;
            const int dst = (vc >= 0) ? arx_alloc_vreg(ab) : -1;
            const uint8_t eop = (n->exact_op == EX3_MOD_ADD) ? ARX_MOD_ADD : ARX_MOD_SUB;
            if (dst < 0 || !arx_emit(ab, eop, (uint8_t)dst, (uint8_t)va, (uint8_t)vb, (uint64_t)(uint8_t)vc)) return -1;
            return dst;
        }
        return -1;
    }
    uint8_t uop = 255;
    switch (n->kind) {
    case NK_NEG_W: uop = ARX_NEG_W; break; case NK_NEG_U: uop = ARX_NEG_U; break; case NK_NEG_I: uop = ARX_NEG_I; break;
    case NK_INV_W: uop = ARX_INV_W; break; case NK_INV_U: uop = ARX_INV_U; break;
    case NK_I32:   uop = ARX_I32;   break; case NK_U32:   uop = ARX_U32;   break; case NK_NOT: uop = ARX_NOT; break;
    default: break;
    }
    if (uop != 255) {
        const int va = arx_compile_expr(ab, n->a);
        const int dst = arx_alloc_vreg(ab);
        if (va < 0 || dst < 0 || !arx_emit(ab, uop, (uint8_t)dst, (uint8_t)va, 0, 0)) return -1;
        return dst;
    }
    if ((n->kind == NK_ADD_W || n->kind == NK_MUL_W || n->kind == NK_BXOR || n->kind == NK_BAND || n->kind == NK_BOR) &&
        (counted(n->b) || counted(n->a))) {
        const Node *var_side = counted(n->b) ? n->a : n->b;
        const uint64_t imm = counted(n->b) ? n->b->k : n->a->k;
        const int va = arx_compile_expr(ab, var_side);
        const int dst = arx_alloc_vreg(ab);
        const uint8_t kop = (n->kind == NK_ADD_W) ? ARX_ADD_WK : (n->kind == NK_MUL_W) ? ARX_MUL_WK :
                            (n->kind == NK_BXOR)  ? ARX_BXOR_K : (n->kind == NK_BAND)  ? ARX_BAND_K : ARX_BOR_K;
        if (va < 0 || dst < 0 || !arx_emit(ab, kop, (uint8_t)dst, (uint8_t)va, 0, imm)) return -1;
        return dst;
    }
    if ((n->kind == NK_SHL_W || n->kind == NK_SHR_W || n->kind == NK_SHL_U || n->kind == NK_SHR_U) && counted(n->b)) {
        const int va = arx_compile_expr(ab, n->a);
        const int dst = arx_alloc_vreg(ab);
        const uint8_t kop = (n->kind == NK_SHL_W) ? ARX_SHL_WK : (n->kind == NK_SHR_W) ? ARX_SHR_WK :
                            (n->kind == NK_SHL_U) ? ARX_SHL_UK : ARX_SHR_UK;
        if (va < 0 || dst < 0 || !arx_emit(ab, kop, (uint8_t)dst, (uint8_t)va, 0, n->b->k)) return -1;
        return dst;
    }
    uint8_t bop = 255;
    switch (n->kind) {
    case NK_ADD_W: bop = ARX_ADD_W; break; case NK_SUB_W: bop = ARX_SUB_W; break; case NK_MUL_W: bop = ARX_MUL_W; break;
    case NK_ADD_U: bop = ARX_ADD_U; break; case NK_ADD_I: bop = ARX_ADD_I; break;
    case NK_SUB_U: bop = ARX_SUB_U; break; case NK_SUB_I: bop = ARX_SUB_I; break;
    case NK_MUL_U: bop = ARX_MUL_U; break; case NK_MUL_I: bop = ARX_MUL_I; break;
    case NK_BAND:  bop = ARX_BAND;  break; case NK_BXOR:  bop = ARX_BXOR;  break; case NK_BOR:   bop = ARX_BOR;   break;
    case NK_SHL_W: bop = ARX_SHL_W; break; case NK_SHR_W: bop = ARX_SHR_W; break; case NK_SHR_L: bop = ARX_SHR_L; break;
    case NK_SHL_U: bop = ARX_SHL_U; break; case NK_SHL_I: bop = ARX_SHL_I; break;
    case NK_SHR_U: bop = ARX_SHR_U; break; case NK_SHR_I: bop = ARX_SHR_I; break;
    case NK_LT_S:  bop = ARX_LT_S;  break; case NK_LT_U:  bop = ARX_LT_U;  break;
    case NK_LE_S:  bop = ARX_LE_S;  break; case NK_LE_U:  bop = ARX_LE_U;  break;
    case NK_GT_S:  bop = ARX_GT_S;  break; case NK_GT_U:  bop = ARX_GT_U;  break;
    case NK_GE_S:  bop = ARX_GE_S;  break; case NK_GE_U:  bop = ARX_GE_U;  break;
    case NK_EQ:    bop = ARX_EQ;    break; case NK_NE:    bop = ARX_NE;    break;
    default: return -1;
    }
    const int va = arx_compile_expr(ab, n->a);
    if (va < 0) return -1;
    const int vb = arx_compile_expr(ab, n->b);
    const int dst = arx_alloc_vreg(ab);
    if (vb < 0 || dst < 0 || !arx_emit(ab, bop, (uint8_t)dst, (uint8_t)va, (uint8_t)vb, 0)) return -1;
    return dst;
}

static int arx_is_wire0(const Node *n, const Reg *treg, int wire_id) {
    return n && n->kind == NK_WIRE && n->r == treg && n->wire == wire_id && counted(n->ix[0]) && n->ix[0]->k == 0u;
}

static int arx_node_reads_reg(const Node *n, const Reg *r) {
    if (!n) return 0;
    if ((n->kind == NK_LAID1 || n->kind == NK_LAID || n->kind == NK_WIRE || n->kind == NK_NEST) && n->r == r) return 1;
    if (n->kind == NK_GIVEN) {
        for (int i = 0; i < n->n; i++) if (arx_node_reads_reg(n->ix[i], r)) return 1;
        return arx_node_reads_reg(n->a, r);
    }
    return arx_node_reads_reg(n->a, r) || arx_node_reads_reg(n->b, r) || arx_node_reads_reg(n->c, r);
}

static int arx_match_rot_of_laid(const Node *e, Reg *want_r, int loop_slot, int *ex_op_out, uint64_t *rot_k_out) {
    if (!e) return 0;
    const Node *cur = e;
    if (want_r->bytes == 4) { while (cur->kind == NK_I32 || cur->kind == NK_U32) cur = cur->a; }
    if (cur->kind != NK_WORD2 || !counted(cur->b)) return 0;
    if (cur->exact_op != EX2_ROTL32 && cur->exact_op != EX2_ROTR32 &&
        cur->exact_op != EX2_ROTL64 && cur->exact_op != EX2_ROTR64) return 0;
    const Node *arg = cur->a;
    if (want_r->bytes == 4) { while (arg->kind == NK_I32 || arg->kind == NK_U32) arg = arg->a; }
    if (arg->kind != NK_LAID1 || arg->r != want_r || !is_var_slot(arg->ix[0], loop_slot)) return 0;
    *ex_op_out = cur->exact_op;
    *rot_k_out = cur->b->k;
    return 1;
}

static int arx_match_rot_of_wire0(const Node *e, const Reg *treg, int wire_id, int bytes, int *ex_op_out, uint64_t *rot_k_out) {
    if (!e) return 0;
    const Node *cur = e;
    if (bytes == 4) { while (cur->kind == NK_I32 || cur->kind == NK_U32) cur = cur->a; }
    if (cur->kind != NK_WORD2 || !counted(cur->b)) return 0;
    if (cur->exact_op != EX2_ROTL32 && cur->exact_op != EX2_ROTR32 &&
        cur->exact_op != EX2_ROTL64 && cur->exact_op != EX2_ROTR64) return 0;
    const Node *arg = cur->a;
    if (bytes == 4) { while (arg->kind == NK_I32 || arg->kind == NK_U32) arg = arg->a; }
    if (!arx_is_wire0(arg, treg, wire_id)) return 0;
    *ex_op_out = cur->exact_op;
    *rot_k_out = cur->b->k;
    return 1;
}

static int arx_match_ctswap_rhs(const Node *e, int bytes, int loop_slot, const Node **m_out, Reg **a_out, Reg **b_out, int *m_first_out) {
    if (!e) return 0;
    const Node *cur = e;
    if (bytes == 4) { while (cur->kind == NK_I32 || cur->kind == NK_U32) cur = cur->a; }
    if (cur->kind != NK_BAND) return 0;
    for (int side = 0; side < 2; side++) {
        const Node *xm = side == 0 ? cur->a : cur->b;
        const Node *xx = side == 0 ? cur->b : cur->a;
        if (bytes == 4) { while (xx->kind == NK_I32 || xx->kind == NK_U32) xx = xx->a; }
        if (xx->kind == NK_BXOR && xx->a->kind == NK_LAID1 && xx->b->kind == NK_LAID1 &&
            is_var_slot(xx->a->ix[0], loop_slot) && is_var_slot(xx->b->ix[0], loop_slot) &&
            xx->a->r != xx->b->r) {
            *m_out = xm; *a_out = xx->a->r; *b_out = xx->b->r; *m_first_out = (side == 0);
            return 1;
        }
    }
    return 0;
}

static int arx_match_bm64_bit(const ArxBuilder *ab, const Node *e, Reg **bm_reg_out) {
    if (!e) return 0;
    uint8_t dummy = 0;
    e = arx_strip_ix_casts(e, &dummy);
    if (!e) return 0;
    if (e->kind == NK_VAR) {
        const int li = arx_find_let_idx(ab, e->slot);
        if (li >= 0 && ab->let_bm_reg[li]) { *bm_reg_out = ab->let_bm_reg[li]; return 1; }
        return 0;
    }
    if (e->kind != NK_BAND) return 0;
    const Node *sh = NULL;
    if (counted(e->b) && e->b->k == 1u) sh = e->a;
    else if (counted(e->a) && e->a->k == 1u) sh = e->b;
    else return 0;
    sh = arx_strip_ix_casts(sh, &dummy);
    if (!sh || (sh->kind != NK_SHR_W && sh->kind != NK_SHR_L && sh->kind != NK_SHR_U)) return 0;
    const Node *ld = arx_strip_ix_casts(sh->a, &dummy);
    if (!ld || ld->kind != NK_LAID1 || !reg_readable_flat(ld->r) || ld->r->dims != 1 || ld->r->bytes != 8) return 0;
    uint64_t p0 = 0, p1 = 0; uint8_t cap = 0;
    if (arx_match_idx(ab, ld->ix[0], &p0, &p1, &cap) != ARX_IX_SHR6) return 0;
    uint64_t mp0 = 0, mp1 = 0; uint8_t mcap = 0;
    if (arx_match_idx(ab, sh->b, &mp0, &mp1, &mcap) != ARX_IX_MASK || mp0 != 63u) return 0;
    *bm_reg_out = ld->r;
    return 1;
}

static int arx_match_bm64_cond(const ArxBuilder *ab, const Node *c, Reg **bm_reg_out, uint8_t *neg_out) {
    if (!c) return 0;
    if (arx_match_bm64_bit(ab, c, bm_reg_out)) { *neg_out = 0; return 1; }
    if (c->kind == NK_NOT && arx_match_bm64_bit(ab, c->a, bm_reg_out)) { *neg_out = 1; return 1; }
    if (c->kind == NK_NE) {
        if (arx_match_bm64_bit(ab, c->a, bm_reg_out) && counted(c->b) && c->b->k == 0u) { *neg_out = 0; return 1; }
        if (arx_match_bm64_bit(ab, c->b, bm_reg_out) && counted(c->a) && c->a->k == 0u) { *neg_out = 0; return 1; }
        if (arx_match_bm64_bit(ab, c->a, bm_reg_out) && counted(c->b) && c->b->k == 1u) { *neg_out = 1; return 1; }
        if (arx_match_bm64_bit(ab, c->b, bm_reg_out) && counted(c->a) && c->a->k == 1u) { *neg_out = 1; return 1; }
    }
    if (c->kind == NK_EQ) {
        if (arx_match_bm64_bit(ab, c->a, bm_reg_out) && counted(c->b) && c->b->k == 1u) { *neg_out = 0; return 1; }
        if (arx_match_bm64_bit(ab, c->b, bm_reg_out) && counted(c->a) && c->a->k == 1u) { *neg_out = 0; return 1; }
        if (arx_match_bm64_bit(ab, c->a, bm_reg_out) && counted(c->b) && c->b->k == 0u) { *neg_out = 1; return 1; }
        if (arx_match_bm64_bit(ab, c->b, bm_reg_out) && counted(c->a) && c->a->k == 0u) { *neg_out = 1; return 1; }
    }
    return 0;
}

static int arx_step_uses_slot_outside_when_cond(const ArxBuilder *ab, const Step *s, int slot_id) {
    if (!s) return 0;
    if (s->kind == SK_SKIP) return 0;
    if (s->kind == SK_SEQ) {
        for (int i = 0; i < s->n; i++) if (arx_step_uses_slot_outside_when_cond(ab, s->s[i], slot_id)) return 1;
        return 0;
    }
    if (s->kind == SK_WHEN) {
        if (node_uses_slot(s->a, slot_id)) {
            Reg *dummy_r = NULL; uint8_t dummy_neg = 0;
            if (!arx_match_bm64_cond(ab, s->a, &dummy_r, &dummy_neg)) return 1;
        }
        return arx_step_uses_slot_outside_when_cond(ab, s->s[0], slot_id);
    }
    if (s->kind == SK_LET) return node_uses_slot(s->a, slot_id) || arx_step_uses_slot_outside_when_cond(ab, s->s[0], slot_id);
    if (s->kind == SK_LEND) return arx_step_uses_slot_outside_when_cond(ab, s->s[0], slot_id);
    if (s->kind == SK_ACT1 || s->kind == SK_ACT) {
        if (node_uses_slot(s->a, slot_id)) return 1;
        for (int d = 0; d < s->r->dims; d++) if (s->ix && node_uses_slot(s->ix[d], slot_id)) return 1;
        return 0;
    }
    return 1;
}

static int arx_match_ge_sub(const Node *e, Reg *want_r, int loop_slot, const Node **m_out, const Node **f_out, int *is_signed) {
    if (!e || (e->kind != NK_GE_U && e->kind != NK_GE_S)) return 0;
    if (e->a->kind != NK_LAID1 || e->a->r != want_r || !is_var_slot(e->a->ix[0], loop_slot)) return 0;
    if (e->b->kind != NK_SUB_W) return 0;
    *m_out = e->b->a; *f_out = e->b->b; *is_signed = (e->kind == NK_GE_S);
    return 1;
}

static int arx_match_lt_f(const Node *e, Reg *want_r, int loop_slot, const Node *want_f, int want_signed) {
    if (!e || e->kind != (want_signed ? NK_LT_S : NK_LT_U)) return 0;
    if (e->a->kind != NK_LAID1 || e->a->r != want_r || !is_var_slot(e->a->ix[0], loop_slot)) return 0;
    return arx_nodes_same(e->b, want_f);
}

static int arx_is_wire0_nonzero(const Node *c, const Reg *treg, int wire_id) {
    if (!c) return 0;
    if (arx_is_wire0(c, treg, wire_id)) return 1;
    if (c->kind == NK_NE) {
        if (arx_is_wire0(c->a, treg, wire_id) && counted(c->b) && c->b->k == 0u) return 1;
        if (arx_is_wire0(c->b, treg, wire_id) && counted(c->a) && c->a->k == 0u) return 1;
    }
    if (c->kind == NK_EQ) {
        if (arx_is_wire0(c->a, treg, wire_id) && counted(c->b) && c->b->k == 1u) return 1;
        if (arx_is_wire0(c->b, treg, wire_id) && counted(c->a) && c->a->k == 1u) return 1;
    }
    return 0;
}

static int arx_compile_lend(ArxBuilder *ab, const Step *s) {
    if (s->wires != 1 || ab->nstmts >= ARX_MAX_STMT) return 0;
    const Step *flat[6];
    int nflat = 0;
    if (!flatten_seq_steps(s->s[0], flat, &nflat, 6)) return 0;
    // Pattern A: In-Place Rotate-Borrow (forward or back):
    //   t[0] ^= rot(x[i], r);  x[i] <-> t[0];  t[0] ^= rot_inv(x[i], r)
    if (nflat == 3 &&
        flat[0]->kind == SK_ACT && flat[0]->r == s->r && flat[0]->wire == s->wire && flat[0]->act == FLIP &&
        counted(flat[0]->ix[0]) && flat[0]->ix[0]->k == 0u &&
        flat[1]->kind == SK_SWAP &&
        flat[2]->kind == SK_ACT && flat[2]->r == s->r && flat[2]->wire == s->wire && flat[2]->act == FLIP &&
        counted(flat[2]->ix[0]) && flat[2]->ix[0]->k == 0u) {
        Reg *xr = NULL;
        if (flat[1]->r->own && flat[1]->q == s->r && flat[1]->wire2 == s->wire &&
            is_var_slot(flat[1]->ix[0], ab->loop_slot) && counted(flat[1]->jx[0]) && flat[1]->jx[0]->k == 0u) {
            xr = flat[1]->r;
        } else if (flat[1]->q->own && flat[1]->r == s->r && flat[1]->wire == s->wire &&
                   is_var_slot(flat[1]->jx[0], ab->loop_slot) && counted(flat[1]->ix[0]) && flat[1]->ix[0]->k == 0u) {
            xr = flat[1]->q;
        }
        if (xr && s->r->whole && xr->dims == 1 && xr->whole && (xr->bytes == 4 || xr->bytes == 8) && xr->bytes == s->r->bytes) {
            int ex0 = 0, ex2 = 0; uint64_t r0 = 0, r2 = 0;
            if (arx_match_rot_of_laid(flat[0]->a, xr, ab->loop_slot, &ex0, &r0) &&
                arx_match_rot_of_laid(flat[2]->a, xr, ab->loop_slot, &ex2, &r2)) {
                const uint32_t mask = xr->bytes == 4 ? 31u : 63u;
                const int inv_ok = (xr->bytes == 4)
                    ? ((ex0 == EX2_ROTL32 && ex2 == EX2_ROTR32) || (ex0 == EX2_ROTR32 && ex2 == EX2_ROTL32))
                    : ((ex0 == EX2_ROTL64 && ex2 == EX2_ROTR64) || (ex0 == EX2_ROTR64 && ex2 == EX2_ROTL64));
                if (inv_ok && ((uint32_t)r0 & mask) == ((uint32_t)r2 & mask)) {
                    arx_note_bound(ab, xr->dim[0]);
                    const int ai = arx_add_arr_ex(ab, xr, 1, ARX_AM_DIRECT, 1, 0);
                    if (ai < 0 || !arx_add_dirty(ab, xr)) return 0;
                    const uint8_t rop = (ex0 == EX2_ROTL32) ? ARX_INPLACE_ROTL32 :
                                        (ex0 == EX2_ROTR32) ? ARX_INPLACE_ROTR32 :
                                        (ex0 == EX2_ROTL64) ? ARX_INPLACE_ROTL64 : ARX_INPLACE_ROTR64;
                    const uint8_t dyn_ask = (!s->strung && ab->when_depth > 0) ? 1u : 0u;
                    if (!arx_emit(ab, rop, (uint8_t)ai, 0, dyn_ask, r0)) return 0;
                    if (!s->strung && ab->when_depth == 0) ab->asked_per_lane += 1u;
                    ab->nstmts++;
                    return 1;
                }
            }
        }
    }
    // Pattern A2: Order-2 In-Place Rotate-Borrow (forward AND back):
    //   Forward: t[0] ^= rot(x[i], r);  x[i] ^= rot_inv(t[0], r);  x[i] <-> t[0]   ==> x[i] = rot(x[i], r)
    //   Back:    x[i] <-> t[0];  x[i] ^= rot_inv(t[0], r);  t[0] ^= rot(x[i], r)   ==> x[i] = rot_inv(x[i], r)
    if (nflat == 3 && flat[1]->kind == SK_ACT1 && flat[1]->act == FLIP &&
        is_var_slot(flat[1]->ix[0], ab->loop_slot)) {
        const int is_fwd = (flat[0]->kind == SK_ACT && flat[0]->r == s->r && flat[0]->wire == s->wire && flat[0]->act == FLIP &&
                            counted(flat[0]->ix[0]) && flat[0]->ix[0]->k == 0u && flat[2]->kind == SK_SWAP);
        const int is_bwd = (flat[0]->kind == SK_SWAP &&
                            flat[2]->kind == SK_ACT && flat[2]->r == s->r && flat[2]->wire == s->wire && flat[2]->act == FLIP &&
                            counted(flat[2]->ix[0]) && flat[2]->ix[0]->k == 0u);
        if (is_fwd || is_bwd) {
            const Step *sw = is_fwd ? flat[2] : flat[0];
            const Step *ta = is_fwd ? flat[0] : flat[2];
            Reg *xr = NULL;
            if (sw->r->own && sw->q == s->r && sw->wire2 == s->wire &&
                is_var_slot(sw->ix[0], ab->loop_slot) && counted(sw->jx[0]) && sw->jx[0]->k == 0u) {
                xr = sw->r;
            } else if (sw->q->own && sw->r == s->r && sw->wire == s->wire &&
                       is_var_slot(sw->jx[0], ab->loop_slot) && counted(sw->ix[0]) && sw->ix[0]->k == 0u) {
                xr = sw->q;
            }
            if (xr && flat[1]->r == xr && s->r->whole && xr->dims == 1 && xr->whole &&
                (xr->bytes == 4 || xr->bytes == 8) && xr->bytes == s->r->bytes) {
                int ex_t = 0, ex_x = 0; uint64_t rt = 0, rx = 0;
                if (arx_match_rot_of_laid(ta->a, xr, ab->loop_slot, &ex_t, &rt) &&
                    arx_match_rot_of_wire0(flat[1]->a, s->r, s->wire, xr->bytes, &ex_x, &rx)) {
                    const uint32_t mask = xr->bytes == 4 ? 31u : 63u;
                    const int inv_ok = (xr->bytes == 4)
                        ? ((ex_t == EX2_ROTL32 && ex_x == EX2_ROTR32) || (ex_t == EX2_ROTR32 && ex_x == EX2_ROTL32))
                        : ((ex_t == EX2_ROTL64 && ex_x == EX2_ROTR64) || (ex_t == EX2_ROTR64 && ex_x == EX2_ROTL64));
                    if (inv_ok && ((uint32_t)rt & mask) == ((uint32_t)rx & mask)) {
                        const int ex_eff = is_fwd ? ex_t : ex_x;
                        arx_note_bound(ab, xr->dim[0]);
                        const int ai = arx_add_arr_ex(ab, xr, 1, ARX_AM_DIRECT, 1, 0);
                        if (ai < 0 || !arx_add_dirty(ab, xr)) return 0;
                        const uint8_t rop = (ex_eff == EX2_ROTL32) ? ARX_INPLACE_ROTL32 :
                                            (ex_eff == EX2_ROTR32) ? ARX_INPLACE_ROTR32 :
                                            (ex_eff == EX2_ROTL64) ? ARX_INPLACE_ROTL64 : ARX_INPLACE_ROTR64;
                        const uint8_t dyn_ask = (!s->strung && ab->when_depth > 0) ? 1u : 0u;
                        if (!arx_emit(ab, rop, (uint8_t)ai, 0, dyn_ask, rt)) return 0;
                        if (!s->strung && ab->when_depth == 0) ab->asked_per_lane += 1u;
                        ab->nstmts++;
                        return 1;
                    }
                }
            }
        }
    }
    // Pattern B: Branchless CT-Swap-Borrow (forward or back):
    //   t[0] ^= m & (a[i] ^ b[i]);  a[i] ^= t[0];  b[i] ^= t[0];  t[0] ^= m & (a[i] ^ b[i])
    if (nflat == 4 && s->r->origin == 0 && (s->r->whole || s->r->m >= 2) &&
        flat[0]->kind == SK_ACT && flat[0]->r == s->r && flat[0]->wire == s->wire && flat[0]->act == FLIP &&
        counted(flat[0]->ix[0]) && flat[0]->ix[0]->k == 0u &&
        flat[1]->kind == SK_ACT1 && flat[1]->act == FLIP && is_var_slot(flat[1]->ix[0], ab->loop_slot) &&
        arx_is_wire0(flat[1]->a, s->r, s->wire) &&
        flat[2]->kind == SK_ACT1 && flat[2]->act == FLIP && is_var_slot(flat[2]->ix[0], ab->loop_slot) &&
        arx_is_wire0(flat[2]->a, s->r, s->wire) &&
        flat[3]->kind == SK_ACT && flat[3]->r == s->r && flat[3]->wire == s->wire && flat[3]->act == FLIP &&
        counted(flat[3]->ix[0]) && flat[3]->ix[0]->k == 0u) {
        const Node *m0 = NULL, *m3 = NULL;
        Reg *a0 = NULL, *b0 = NULL, *a3 = NULL, *b3 = NULL;
        int mf0 = 1, mf3 = 1;
        if (arx_match_ctswap_rhs(flat[0]->a, s->r->bytes, ab->loop_slot, &m0, &a0, &b0, &mf0) &&
            arx_match_ctswap_rhs(flat[3]->a, s->r->bytes, ab->loop_slot, &m3, &a3, &b3, &mf3) &&
            arx_nodes_same(m0, m3) &&
            !arx_node_reads_reg(m0, a0) && !arx_node_reads_reg(m0, b0) && !arx_node_reads_reg(m0, s->r) &&
            ((a0 == a3 && b0 == b3) || (a0 == b3 && b0 == a3)) &&
            ((flat[1]->r == a0 && flat[2]->r == b0) || (flat[1]->r == b0 && flat[2]->r == a0)) &&
            a0->own && b0->own && s->r->whole && a0->dims == 1 && b0->dims == 1 && a0->whole && b0->whole &&
            (a0->bytes == 4 || a0->bytes == 8) && a0->bytes == b0->bytes && a0->bytes == s->r->bytes) {
            int aa, bb, vm;
            if (mf0) {
                vm = arx_compile_expr(ab, m0);
                if (vm < 0) return 0;
                arx_note_bound(ab, a0->dim[0]);
                arx_note_bound(ab, b0->dim[0]);
                aa = arx_add_arr_ex(ab, a0, 1, ARX_AM_DIRECT, 1, 0);
                bb = arx_add_arr_ex(ab, b0, 1, ARX_AM_DIRECT, 1, 0);
            } else {
                arx_note_bound(ab, a0->dim[0]);
                arx_note_bound(ab, b0->dim[0]);
                aa = arx_add_arr_ex(ab, a0, 1, ARX_AM_DIRECT, 1, 0);
                bb = arx_add_arr_ex(ab, b0, 1, ARX_AM_DIRECT, 1, 0);
                vm = arx_compile_expr(ab, m0);
                if (vm < 0) return 0;
            }
            if (aa < 0 || bb < 0 || !arx_add_dirty(ab, a0) || !arx_add_dirty(ab, b0)) return 0;
            const uint8_t cop = (a0->bytes == 8) ? ARX_CTSWAP64 : ARX_CTSWAP32;
            const uint64_t dyn_ask = (!s->strung && ab->when_depth > 0) ? 1u : 0u;
            if (!arx_emit(ab, cop, (uint8_t)aa, (uint8_t)bb, (uint8_t)vm, dyn_ask)) return 0;
            if (!s->strung && ab->when_depth == 0) ab->asked_per_lane += 1u;
            ab->nstmts++;
            ab->vtop = ab->let_vtop;
            return 1;
        }
    }
    // Pattern C (Rank #5): Zero-Ask `borrow wrap[1]` Modular-Add / Modular-Sub Elision (`deck64_feistel`):
    //   Forward: wrap[0] ^= L[i] >= m - f;  L[i] += f;  when wrap[0] { L[i] -= m };  wrap[0] ^= L[i] < f
    //   Back:    wrap[0] ^= L[i] < f;  when wrap[0] { L[i] += m };  L[i] -= f;  wrap[0] ^= L[i] >= m - f
    if (nflat == 4 && s->r->origin == 0 && (s->r->whole || s->r->m >= 2) &&
        flat[0]->kind == SK_ACT && flat[0]->r == s->r && flat[0]->wire == s->wire && flat[0]->act == FLIP &&
        counted(flat[0]->ix[0]) && flat[0]->ix[0]->k == 0u &&
        flat[3]->kind == SK_ACT && flat[3]->r == s->r && flat[3]->wire == s->wire && flat[3]->act == FLIP &&
        counted(flat[3]->ix[0]) && flat[3]->ix[0]->k == 0u) {
        // Forward
        if (flat[1]->kind == SK_ACT1 && flat[1]->act == ADD && is_var_slot(flat[1]->ix[0], ab->loop_slot) &&
            flat[1]->r->own && flat[1]->r->dims == 1 && flat[1]->r->whole && flat[1]->r->bytes == 8 &&
            flat[2]->kind == SK_WHEN && arx_is_wire0_nonzero(flat[2]->a, s->r, s->wire) &&
            flat[2]->s[0]->kind == SK_ACT1 && flat[2]->s[0]->r == flat[1]->r && flat[2]->s[0]->act == SUB &&
            is_var_slot(flat[2]->s[0]->ix[0], ab->loop_slot)) {
            Reg *lr = flat[1]->r;
            const Node *mn = NULL, *fn = NULL; int is_sig = 0;
            if (arx_match_ge_sub(flat[0]->a, lr, ab->loop_slot, &mn, &fn, &is_sig) &&
                arx_nodes_same(flat[1]->a, fn) && arx_nodes_same(flat[2]->s[0]->a, mn) &&
                arx_match_lt_f(flat[3]->a, lr, ab->loop_slot, fn, is_sig) &&
                !arx_node_reads_reg(mn, lr) && !arx_node_reads_reg(fn, lr) &&
                !arx_node_reads_reg(mn, s->r) && !arx_node_reads_reg(fn, s->r)) {
                arx_note_bound(ab, lr->dim[0]);
                const int ai = arx_add_arr_ex(ab, lr, 1, ARX_AM_DIRECT, 1, 0);
                const int vf = arx_compile_expr(ab, fn);
                const int vm = (vf >= 0) ? arx_compile_expr(ab, mn) : -1;
                if (ai >= 0 && vm >= 0 && arx_add_dirty(ab, lr)) {
                    const uint64_t flg = (uint64_t)(is_sig ? 1u : 0u) | ((!s->strung && ab->when_depth > 0) ? 2u : 0u);
                    if (arx_emit(ab, ARX_MOD_ADD_INPLACE, (uint8_t)ai, (uint8_t)vf, (uint8_t)vm, flg)) {
                        if (!s->strung && ab->when_depth == 0) ab->asked_per_lane += 1u;
                        ab->nstmts++;
                        ab->vtop = ab->let_vtop;
                        return 1;
                    }
                }
            }
        }
        // Back
        if (flat[1]->kind == SK_WHEN && arx_is_wire0_nonzero(flat[1]->a, s->r, s->wire) &&
            flat[1]->s[0]->kind == SK_ACT1 && flat[1]->s[0]->act == ADD && is_var_slot(flat[1]->s[0]->ix[0], ab->loop_slot) &&
            flat[2]->kind == SK_ACT1 && flat[2]->r == flat[1]->s[0]->r && flat[2]->act == SUB &&
            is_var_slot(flat[2]->ix[0], ab->loop_slot) &&
            flat[2]->r->own && flat[2]->r->dims == 1 && flat[2]->r->whole && flat[2]->r->bytes == 8) {
            Reg *lr = flat[2]->r;
            const Node *mn = NULL, *fn = NULL; int is_sig = 0;
            if (arx_match_ge_sub(flat[3]->a, lr, ab->loop_slot, &mn, &fn, &is_sig) &&
                arx_nodes_same(flat[2]->a, fn) && arx_nodes_same(flat[1]->s[0]->a, mn) &&
                arx_match_lt_f(flat[0]->a, lr, ab->loop_slot, fn, is_sig) &&
                !arx_node_reads_reg(mn, lr) && !arx_node_reads_reg(fn, lr) &&
                !arx_node_reads_reg(mn, s->r) && !arx_node_reads_reg(fn, s->r)) {
                arx_note_bound(ab, lr->dim[0]);
                const int ai = arx_add_arr_ex(ab, lr, 1, ARX_AM_DIRECT, 1, 0);
                const int vf = arx_compile_expr(ab, fn);
                const int vm = (vf >= 0) ? arx_compile_expr(ab, mn) : -1;
                if (ai >= 0 && vm >= 0 && arx_add_dirty(ab, lr)) {
                    const uint64_t flg = (uint64_t)(is_sig ? 1u : 0u) | ((!s->strung && ab->when_depth > 0) ? 2u : 0u);
                    if (arx_emit(ab, ARX_MOD_SUB_INPLACE, (uint8_t)ai, (uint8_t)vf, (uint8_t)vm, flg)) {
                        if (!s->strung && ab->when_depth == 0) ab->asked_per_lane += 1u;
                        ab->nstmts++;
                        ab->vtop = ab->let_vtop;
                        return 1;
                    }
                }
            }
        }
    }
    return 0;
}

static int arx_compile_step(ArxBuilder *ab, const Step *s) {
    if (!s) return 0;
    if (s->kind == SK_SKIP) return 1;
    if (s->kind == SK_SEQ) {
        for (int i = 0; i < s->n; i++) if (!arx_compile_step(ab, s->s[i])) return 0;
        return 1;
    }
    if (s->kind == SK_LET) {
        if (ab->nlets >= ARX_MAX_LETS) return 0;
        const uint8_t saved_let_vtop = ab->let_vtop;
        Reg *bm_reg = NULL;
        if (arx_match_bm64_bit(ab, s->a, &bm_reg)) {
            ab->let_slot[ab->nlets] = s->slot;
            ab->let_vreg[ab->nlets] = 255u;
            ab->let_ix_kind[ab->nlets] = ARX_IX_NONE;
            ab->let_ix_i32cap[ab->nlets] = 0;
            ab->let_ix_p0[ab->nlets] = 0;
            ab->let_ix_p1[ab->nlets] = 0;
            ab->let_bm_reg[ab->nlets] = bm_reg;
            ab->nlets++;
            const int only_bm_when = !arx_step_uses_slot_outside_when_cond(ab, s->s[0], s->slot);
            if (only_bm_when) {
                const int ok = arx_compile_step(ab, s->s[0]);
                ab->nlets--;
                return ok;
            }
            ab->nlets--;
        }
        uint64_t lp0 = 0, lp1 = 0; uint8_t lcap = 0;
        const int lkind = arx_match_idx(ab, s->a, &lp0, &lp1, &lcap);
        const int vt = arx_compile_expr(ab, s->a);
        if (vt < 0) return 0;
        ab->let_slot[ab->nlets] = s->slot;
        ab->let_vreg[ab->nlets] = (uint8_t)vt;
        ab->let_ix_kind[ab->nlets] = (uint8_t)lkind;
        ab->let_ix_i32cap[ab->nlets] = lcap;
        ab->let_ix_p0[ab->nlets] = lp0;
        ab->let_ix_p1[ab->nlets] = lp1;
        ab->let_bm_reg[ab->nlets] = bm_reg;
        ab->nlets++;
        if ((uint8_t)(vt + 1) > ab->let_vtop) ab->let_vtop = (uint8_t)(vt + 1);
        ab->vtop = ab->let_vtop;
        const int ok = arx_compile_step(ab, s->s[0]);
        ab->nlets--;
        ab->let_vtop = saved_let_vtop;
        ab->vtop = saved_let_vtop;
        return ok;
    }
    if (s->kind == SK_WHEN) {
        if (ab->when_depth >= 8) return 0;
        Reg *bm_reg = NULL; uint8_t bm_neg = 0;
        uint16_t push_pc = 0;
        if (arx_match_bm64_cond(ab, s->a, &bm_reg, &bm_neg)) {
            const uint64_t lim = (bm_reg->dim[0] >= (UINT64_C(1) << 57)) ? UINT64_MAX : (bm_reg->dim[0] << 6);
            arx_note_bound(ab, lim);
            ab->has_complex_oob = 1;
            const int ai = arx_add_arr_ex(ab, bm_reg, 0, ARX_AM_SHR6, 0, 0);
            push_pc = ab->nops;
            if (ai < 0 || !arx_emit(ab, ARX_WHEN_BM64, 0, (uint8_t)ai, bm_neg, 0)) return 0;
        } else {
            const int vc = arx_compile_expr(ab, s->a);
            if (vc < 0) return 0;
            push_pc = ab->nops;
            if (!arx_emit(ab, ARX_WHEN_PUSH, 0, (uint8_t)vc, 0, 0)) return 0;
            ab->vtop = ab->let_vtop;
        }
        ab->has_when = 1;
        ab->when_depth++;
        const int ok = arx_compile_step(ab, s->s[0]);
        ab->when_depth--;
        if (!ok) return 0;
        const uint16_t pop_pc = ab->nops;
        if (!arx_emit(ab, ARX_WHEN_POP, 0, 0, 0, 0)) return 0;
        ab->ops[push_pc].imm = (uint64_t)pop_pc;
        ab->vtop = ab->let_vtop;
        return 1;
    }
    if (s->kind == SK_LEND) return arx_compile_lend(ab, s);
    if (s->kind == SK_SWAP) {
        if (ab->nstmts >= ARX_MAX_STMT || !s->r->own || !s->q->own || s->r == s->q ||
            s->r->dims != 1 || s->q->dims != 1 || !s->r->whole || !s->q->whole ||
            (s->r->bytes != 4 && s->r->bytes != 8) || s->r->bytes != s->q->bytes ||
            !is_var_slot(s->ix[0], ab->loop_slot) || !is_var_slot(s->jx[0], ab->loop_slot)) return 0;
        arx_note_bound(ab, s->r->dim[0]);
        arx_note_bound(ab, s->q->dim[0]);
        const int ar = arx_add_arr_ex(ab, s->r, 1, ARX_AM_DIRECT, 1, 0);
        const int aq = arx_add_arr_ex(ab, s->q, 1, ARX_AM_DIRECT, 1, 0);
        if (ar < 0 || aq < 0 || !arx_add_dirty(ab, s->r) || !arx_add_dirty(ab, s->q)) return 0;
        if (!arx_emit(ab, s->r->bytes == 8 ? ARX_SWAP64 : ARX_SWAP32, (uint8_t)ar, (uint8_t)aq, 0, 0)) return 0;
        ab->nstmts++;
        return 1;
    }
    if (s->kind == SK_ACT1) {
        const int ty = arx_reg_ty(s->r);
        if (ab->nstmts >= ARX_MAX_STMT || !s->r->own || s->r->dims != 1 || !s->r->whole ||
            ty < 0 || (s->act != ADD && s->act != SUB && s->act != FLIP)) return 0;
        uint64_t p0 = 0, p1 = 0; uint8_t i32cap = 0;
        const int ik = arx_match_idx(ab, s->ix[0], &p0, &p1, &i32cap);
        const uint8_t act_tag = (s->act == ADD) ? 0u : (s->act == SUB) ? 1u : 2u;
        if (ik == ARX_IX_DIRECT) {
            const int vr = arx_compile_expr(ab, s->a);
            if (vr < 0) return 0;
            arx_note_bound(ab, s->r->dim[0]);
            const int ai = arx_add_arr_ex(ab, s->r, 1, ARX_AM_DIRECT, 1, 0);
            if (ai < 0 || !arx_add_dirty(ab, s->r)) return 0;
            uint8_t aop;
            if (s->r->bytes == 8) aop = (s->act == ADD ? ARX_ACT64_ADD : s->act == SUB ? ARX_ACT64_SUB : ARX_ACT64_XOR);
            else if (s->r->bytes == 4) aop = (s->act == ADD ? ARX_ACT32_ADD : s->act == SUB ? ARX_ACT32_SUB : ARX_ACT32_XOR);
            else if (s->r->bytes == 2) aop = (s->act == ADD ? ARX_ACT16_ADD : s->act == SUB ? ARX_ACT16_SUB : ARX_ACT16_XOR);
            else aop = (s->act == ADD ? ARX_ACT8_ADD : s->act == SUB ? ARX_ACT8_SUB : ARX_ACT8_XOR);
            if (!arx_emit(ab, aop, (uint8_t)ai, (uint8_t)vr, 0, 0)) return 0;
            ab->nstmts++;
            ab->vtop = ab->let_vtop;
            return 1;
        }
        if (ik == ARX_IX_OFF) {
            const int vr = arx_compile_expr(ab, s->a);
            if (vr < 0) return 0;
            uint64_t lim = (p0 < s->r->dim[0]) ? (s->r->dim[0] - p0) : 0u;
            if (i32cap && p0 <= UINT32_C(0x7fffffff)) {
                const uint64_t c32 = UINT64_C(0x7fffffff) - p0;
                if (c32 < lim) lim = c32;
            }
            arx_note_bound(ab, lim);
            ab->has_complex_oob = 1;
            const int ai = arx_add_arr_ex(ab, s->r, 0, ARX_AM_OFF, 1, p0);
            if (ai < 0 || !arx_add_dirty_ex(ab, s->r, 1, p0)) return 0;
            if (!arx_emit(ab, ARX_ACT_OFF, (uint8_t)ai, (uint8_t)vr, (uint8_t)((act_tag << 4) | (uint8_t)ty), p0)) return 0;
            ab->nstmts++;
            ab->vtop = ab->let_vtop;
            return 1;
        }
        if (ik == ARX_IX_STRIDE2) {
            const int vr = arx_compile_expr(ab, s->a);
            if (vr < 0) return 0;
            uint64_t lim = (p0 == 0u) ? ((s->r->dim[0] + 1u) >> 1) : (s->r->dim[0] >> 1);
            if (i32cap && lim > UINT64_C(0x3fffffff)) lim = UINT64_C(0x3fffffff);
            arx_note_bound(ab, lim);
            ab->has_complex_oob = 1;
            const int ai = arx_add_arr_ex(ab, s->r, 0, ARX_AM_STRIDE2, 1, 0);
            if (ai < 0 || !arx_add_dirty_ex(ab, s->r, 2, 0)) return 0;
            if (!arx_emit(ab, ARX_ACT_S2, (uint8_t)ai, (uint8_t)vr, (uint8_t)((act_tag << 4) | (uint8_t)ty), p0)) return 0;
            ab->nstmts++;
            ab->vtop = ab->let_vtop;
            return 1;
        }
        if (ik == ARX_IX_XOR_K) {
            const int vr = arx_compile_expr(ab, s->a);
            if (vr < 0) return 0;
            uint64_t lim = arx_xork_safe_lim(s->r->dim[0], p0);
            if (i32cap && lim > UINT64_C(0x7fffffff)) lim = UINT64_C(0x7fffffff);
            arx_note_bound(ab, lim);
            ab->has_complex_oob = 1;
            const int ai = arx_add_arr_ex(ab, s->r, 0, ARX_AM_XORK, 1, p0);
            if (ai < 0 || !arx_add_dirty_ex(ab, s->r, 4, p0)) return 0;
            if (!arx_emit(ab, ARX_ACT_XOR_K, (uint8_t)ai, (uint8_t)vr, (uint8_t)((act_tag << 4) | (uint8_t)ty), p0)) return 0;
            ab->nstmts++;
            ab->vtop = ab->let_vtop;
            return 1;
        }
        if (ik == ARX_IX_BFLY) {
            const int vr = arx_compile_expr(ab, s->a);
            if (vr < 0) return 0;
            uint64_t lim = (s->r->dim[0] >> (p0 + 1u)) << p0;
            if (i32cap && lim > UINT64_C(0x3fffffff)) lim = UINT64_C(0x3fffffff);
            arx_note_bound(ab, lim);
            ab->has_complex_oob = 1;
            const int ai = arx_add_arr_ex(ab, s->r, 0, ARX_AM_BFLY, 1, p0);
            if (ai < 0 || !arx_add_dirty_ex(ab, s->r, 5, p0)) return 0;
            const uint64_t packed = (p0 & 31u) | (p1 << 6);
            if (!arx_emit(ab, ARX_ACT_BFLY, (uint8_t)ai, (uint8_t)vr, (uint8_t)((act_tag << 4) | (uint8_t)ty), packed)) return 0;
            ab->nstmts++;
            ab->vtop = ab->let_vtop;
            return 1;
        }
        return 0;
    }
    if (s->kind == SK_ACT) {
        const int ty = arx_reg_ty(s->r);
        if (ab->nstmts >= ARX_MAX_STMT || !s->r->own || s->r->dims != 2 || !s->r->whole ||
            ty < 0 || (s->act != ADD && s->act != SUB && s->act != FLIP)) return 0;
        if (counted(s->ix[0]) && s->ix[0]->k < s->r->dim[0] && is_var_slot(s->ix[1], ab->loop_slot)) {
            const int vr = arx_compile_expr(ab, s->a);
            if (vr < 0) return 0;
            arx_note_bound(ab, s->r->dim[1]);
            ab->has_complex_oob = 1;
            const int ai = arx_add_arr_ex(ab, s->r, 0, ARX_AM_ROW2D, 1, 0);
            const uint64_t row_off = s->ix[0]->k * s->r->dim[1];
            const uint8_t act_tag = (s->act == ADD) ? 0u : (s->act == SUB) ? 1u : 2u;
            if (ai < 0 || !arx_add_dirty_ex(ab, s->r, 3, row_off)) return 0;
            if (!arx_emit(ab, ARX_ACT_ROW2D, (uint8_t)ai, (uint8_t)vr, (uint8_t)((act_tag << 4) | (uint8_t)ty), row_off)) return 0;
            ab->nstmts++;
            ab->vtop = ab->let_vtop;
            return 1;
        }
        return 0;
    }
    return 0;
}

static GN_NOINLINE int try_compile_vec_arx(Builder *b, const Step *each_s, const Step *body) {
    ArxBuilder ab;
    memset(&ab, 0, sizeof ab);
    ab.loop_slot = each_s->slot;
    ab.outer_slot = -1;
    ab.safe_end = UINT64_MAX;
    ab.safe_M = UINT64_MAX;
    if (!arx_compile_step(&ab, body) || ab.nstmts < 1 || ab.nops < 1) return 0;
    // Enforce loop-carried alias freedom on every written array
    for (int i = 0; i < (int)ab.narrs; i++) {
        const uint8_t wm = ab.arr_write_modes[i];
        if (!wm) continue;
        const uint8_t am = (uint8_t)(wm | ab.arr_read_modes[i]);
        if (wm & (wm - 1u)) return 0; // multiple write modes on same array
        if ((am & ~wm) != 0u) return 0; // mixed read/write modes on same array
        if ((wm == ARX_AM_OFF || wm == ARX_AM_XORK || wm == ARX_AM_BFLY) && ab.arr_off_multi[i]) return 0;
    }
    const int saved = b->next_reg;
    const uint16_t end_r = compile_expr(b, each_s->a, -1);
    VecArxDesc *d = vm_alloc(sizeof *d);
    d->ops = vm_alloc(sizeof *d->ops * (size_t)ab.nops);
    memcpy(d->ops, ab.ops, sizeof *d->ops * (size_t)ab.nops);
    d->nops = ab.nops;
    d->narrs = ab.narrs;
    for (int i = 0; i < (int)ab.narrs; i++) d->arrs[i] = ab.arrs[i];
    d->n_oob = ab.n_oob;
    for (int i = 0; i < (int)ab.n_oob; i++) d->oob_arrs[i] = ab.oob_arrs[i];
    d->n_dirty = ab.n_dirty;
    for (int i = 0; i < (int)ab.n_dirty; i++) {
        d->dirty_regs[i] = ab.dirty_regs[i];
        d->dirty_off[i] = ab.dirty_off[i];
        d->dirty_kind[i] = ab.dirty_kind[i];
    }
    d->n_invs = ab.n_invs;
    for (int i = 0; i < (int)ab.n_invs; i++) d->inv_regs[i] = compile_expr(b, ab.inv_nodes[i], -1);
    d->safe_end = ab.safe_end;
    d->asked_per_lane = ab.asked_per_lane;
    d->n_vregs = ab.max_vregs;
    d->up = (uint8_t)each_s->up;
    d->has_when = ab.has_when;
    d->use_fallback = (uint8_t)(ab.has_when || ab.has_complex_oob || ab.has_cond_oob);
    if (d->use_fallback) {
        const uint16_t ok_r = alloc_reg(b);
        emit(b, (VmOp){.op = OP_VEC_ARX_FEISTEL, .aux = 1, .dst = ok_r, .src1 = end_r, .u.ptr = d});
        const size_t jdone = emit(b, (VmOp){.op = OP_JNZ, .src1 = ok_r});
        compile_each_scalar(b, each_s, end_r);
        patch_jmp(b, jdone, b->len);
    } else {
        emit(b, (VmOp){.op = OP_VEC_ARX_FEISTEL, .aux = 0, .src1 = end_r, .u.ptr = d});
    }
    b->next_reg = saved;
    return 1;
}

static int red2d_node_reads_reg(const Node *n, const Reg *target) {
    if (!n) return 0;
    if ((n->kind == NK_LAID1 || n->kind == NK_LAID || n->kind == NK_NEST) && n->r == target) return 1;
    if (red2d_node_reads_reg(n->a, target) || red2d_node_reads_reg(n->b, target) || red2d_node_reads_reg(n->c, target)) return 1;
    for (int i = 0; i < n->n; i++) if (n->ix && red2d_node_reads_reg(n->ix[i], target)) return 1;
    return 0;
}

static int red2d_match_mat2d(const Node *n, int outer_slot, int inner_slot, Reg **r_out) {
    if (!n || n->kind != NK_LAID || !reg_readable_flat(n->r) || n->r->dims != 2) return 0;
    uint8_t c0 = 0, c1 = 0;
    if (is_var_slot(arx_strip_ix_casts(n->ix[0], &c0), outer_slot) &&
        is_var_slot(arx_strip_ix_casts(n->ix[1], &c1), inner_slot)) {
        *r_out = n->r;
        return 1;
    }
    return 0;
}

static int red2d_match_vec1d(const Node *n, int inner_slot, Reg **r_out) {
    if (!n || n->kind != NK_LAID1 || !reg_readable_flat(n->r) || n->r->dims != 1) return 0;
    uint8_t c0 = 0;
    if (is_var_slot(arx_strip_ix_casts(n->ix[0], &c0), inner_slot)) {
        *r_out = n->r;
        return 1;
    }
    return 0;
}

static int red2d_match_flat(const ArxBuilder *ab, const Node *n, Reg **r_out, uint64_t *stride_out) {
    if (!n || n->kind != NK_LAID1 || !reg_readable_flat(n->r) || n->r->dims != 1) return 0;
    if (arx_match_flat_ad(ab, n->ix[0], stride_out)) {
        *r_out = n->r;
        return 1;
    }
    return 0;
}

static GN_NOINLINE int try_compile_vec_reduce_2d(Builder *b, const Step *each_s, const Step *body) {
    const int outer_slot = each_s->slot;
    // Peel optional pure outer-row `let` bindings (e.g., `let row = a * S` or `let row = shll(a, k)`)
    const Step *cur = body;
    int outer_let_slots[8];
    int n_outer_lets = 0;
    ArxBuilder ab;
    memset(&ab, 0, sizeof ab);
    ab.outer_slot = outer_slot;
    ab.loop_slot = -1;
    ab.safe_M = UINT64_MAX;
    ab.safe_end = UINT64_MAX;
    while (cur && cur->kind == SK_LET) {
        uint64_t st = 0;
        if (n_outer_lets >= 8 || !is_pure(cur->a) || !arx_match_outer_row(&ab, cur->a, &st)) return 0;
        outer_let_slots[n_outer_lets] = cur->slot;
        if (ab.nlets >= ARX_MAX_LETS) return 0;
        ab.let_slot[ab.nlets] = cur->slot;
        ab.let_vreg[ab.nlets] = 255;
        ab.let_ix_kind[ab.nlets] = ARX_IX_NONE;
        ab.let_outer_stride[ab.nlets] = st;
        ab.nlets++;
        n_outer_lets++;
        cur = cur->s[0];
    }
    if (!cur || cur->kind != SK_EACH) return 0;
    const Step *inner_each = cur;
    const int inner_slot = inner_each->slot;
    if (inner_slot == outer_slot) return 0;
    if (!is_pure(inner_each->a) || node_uses_slot(inner_each->a, outer_slot)) return 0;
    for (int i = 0; i < n_outer_lets; i++) if (node_uses_slot(inner_each->a, outer_let_slots[i])) return 0;

    // Peel optional inner `let` bindings wrapping 1..4 independent reduction acts
    const Step *ibody = inner_each->s[0];
    const Step *inner_lets[16];
    int n_inner_lets = 0;
    while (ibody && ibody->kind == SK_LET) {
        if (n_inner_lets >= 16) return 0;
        inner_lets[n_inner_lets++] = ibody;
        ibody = ibody->s[0];
    }
    const Step *act_steps[RED2D_MAX_ACCS];
    int n_acts = 0;
    if (!ibody) return 0;
    if (ibody->kind == SK_ACT1) {
        act_steps[n_acts++] = ibody;
    } else if (ibody->kind == SK_SEQ) {
        if (!flatten_seq_steps(ibody, act_steps, &n_acts, RED2D_MAX_ACCS) || n_acts < 1) return 0;
    } else {
        return 0;
    }
    for (int k = 0; k < n_acts; k++) {
        const Step *as = act_steps[k];
        if (!as || as->kind != SK_ACT1) return 0;
        Reg *ac = as->r;
        if (!ac->own || ac->dims != 1 || !ac->whole || (ac->bytes != 4 && ac->bytes != 8)) return 0;
        if (as->act != ADD && as->act != SUB && as->act != FLIP) return 0;
        uint8_t ocap = 0;
        if (!is_var_slot(arx_strip_ix_casts(as->ix[0], &ocap), outer_slot)) return 0;
    }
    // Alias & commutativity freedom: NO target accumulator may be read anywhere in inner lets or any reduction RHS,
    // and duplicate target accumulators may NOT mix non-commuting ADD/SUB with FLIP.
    for (int k = 0; k < n_acts; k++) {
        Reg *ac = act_steps[k]->r;
        for (int i = 0; i < n_inner_lets; i++) if (red2d_node_reads_reg(inner_lets[i]->a, ac)) return 0;
        for (int j = 0; j < n_acts; j++) {
            if (red2d_node_reads_reg(act_steps[j]->a, ac)) return 0;
            if (j > k && act_steps[j]->r == ac && ((act_steps[j]->act == FLIP) != (act_steps[k]->act == FLIP))) return 0;
        }
        if (ac->dim[0] < ab.safe_M) ab.safe_M = ac->dim[0];
    }
    ab.loop_slot = inner_slot;

    // Tier 1: Zero-micro-IR 4-way unrolled specialized dot-product kernels (single accumulator, no inner lets)
    if (n_acts == 1 && n_inner_lets == 0) {
        const Step *a0 = act_steps[0];
        Reg *acc = a0->r;
        const Node *rhs = a0->a;
        Reg *w = NULL, *x = NULL;
        uint64_t fstride = 0;
        int tier1_kind = -1;
        if (acc->bytes == 8 && (rhs->kind == NK_MUL_W || (rhs->kind == NK_WORD2 && rhs->exact_op == EX2_MULQ))) {
            const int is_mulq = (rhs->kind == NK_WORD2);
            if ((red2d_match_mat2d(rhs->a, outer_slot, inner_slot, &w) && red2d_match_vec1d(rhs->b, inner_slot, &x)) ||
                (red2d_match_mat2d(rhs->b, outer_slot, inner_slot, &w) && red2d_match_vec1d(rhs->a, inner_slot, &x))) {
                if (w->bytes == 8 && x->bytes == 8) tier1_kind = is_mulq ? RED2D_MAT2D_MULQ : RED2D_MAT2D_MUL_U64;
            } else if ((red2d_match_flat(&ab, rhs->a, &w, &fstride) && red2d_match_vec1d(rhs->b, inner_slot, &x)) ||
                       (red2d_match_flat(&ab, rhs->b, &w, &fstride) && red2d_match_vec1d(rhs->a, inner_slot, &x))) {
                if (w->bytes == 8 && x->bytes == 8) tier1_kind = is_mulq ? RED2D_FLAT_MULQ : RED2D_FLAT_MUL_U64;
            }
        } else if (acc->bytes == 4 && (rhs->kind == NK_MUL_U || rhs->kind == NK_MUL_I || rhs->kind == NK_MUL_W)) {
            if ((red2d_match_mat2d(rhs->a, outer_slot, inner_slot, &w) && red2d_match_vec1d(rhs->b, inner_slot, &x)) ||
                (red2d_match_mat2d(rhs->b, outer_slot, inner_slot, &w) && red2d_match_vec1d(rhs->a, inner_slot, &x))) {
                if (w->bytes == 4 && x->bytes == 4) tier1_kind = RED2D_MAT2D_MUL_U32;
            } else if ((red2d_match_flat(&ab, rhs->a, &w, &fstride) && red2d_match_vec1d(rhs->b, inner_slot, &x)) ||
                       (red2d_match_flat(&ab, rhs->b, &w, &fstride) && red2d_match_vec1d(rhs->a, inner_slot, &x))) {
                if (w->bytes == 4 && x->bytes == 4) tier1_kind = RED2D_FLAT_MUL_U32;
            }
        } else if (rhs->kind == NK_BXOR) {
            if ((red2d_match_mat2d(rhs->a, outer_slot, inner_slot, &w) && red2d_match_vec1d(rhs->b, inner_slot, &x)) ||
                (red2d_match_mat2d(rhs->b, outer_slot, inner_slot, &w) && red2d_match_vec1d(rhs->a, inner_slot, &x))) {
                if (acc->bytes == 8 && w->bytes == 8 && x->bytes == 8) tier1_kind = RED2D_MAT2D_XOR_U64;
                else if (acc->bytes == 4 && w->bytes == 4 && x->bytes == 4) tier1_kind = RED2D_MAT2D_XOR_U32;
            }
        }
        if (tier1_kind >= 0) {
            const int saved = b->next_reg;
            const uint16_t m_r = compile_expr(b, each_s->a, -1);
            const uint16_t d_r = compile_expr(b, inner_each->a, -1);
            VecReduce2dDesc *d = vm_alloc(sizeof *d);
            d->acc = acc; d->w = w; d->x = x; d->flat_stride = fstride;
            d->d_reg = d_r; d->kind = (uint8_t)tier1_kind; d->act = (uint8_t)a0->act; d->n_accs = 1;
            d->safe_M = acc->dim[0];
            if (tier1_kind <= RED2D_MAT2D_XOR_U32) {
                if (w->dim[0] < d->safe_M) d->safe_M = w->dim[0];
                d->safe_D = w->dim[1] < x->dim[0] ? w->dim[1] : x->dim[0];
            } else {
                d->safe_D = x->dim[0];
            }
            const uint16_t ok_r = alloc_reg(b);
            emit(b, (VmOp){.op = OP_VEC_REDUCE_2D, .aux = 1, .dst = ok_r, .src1 = m_r, .u.ptr = d});
            const size_t jdone = emit(b, (VmOp){.op = OP_JNZ, .src1 = ok_r});
            compile_each_scalar(b, each_s, m_r);
            patch_jmp(b, jdone, b->len);
            b->next_reg = saved;
            return 1;
        }
    }

    // Tier 2: General micro-IR reduction (RED2D_ARX, 1..4 accumulators) over any pure expr(a, d)
    for (int i = 0; i < n_inner_lets; i++) {
        const Step *ls = inner_lets[i];
        const int lv = arx_compile_expr(&ab, ls->a);
        if (lv < 0 || ab.nlets >= ARX_MAX_LETS) return 0;
        ab.let_slot[ab.nlets] = ls->slot;
        ab.let_vreg[ab.nlets] = (uint8_t)lv;
        ab.let_ix_kind[ab.nlets] = ARX_IX_NONE;
        ab.let_outer_stride[ab.nlets] = 0;
        ab.nlets++;
        if ((uint8_t)(lv + 1) > ab.let_vtop) ab.let_vtop = (uint8_t)(lv + 1);
        ab.vtop = ab.let_vtop;
    }
    uint8_t rvs[RED2D_MAX_ACCS];
    for (int k = 0; k < n_acts; k++) {
        const int rv = arx_compile_expr(&ab, act_steps[k]->a);
        if (rv < 0) return 0;
        rvs[k] = (uint8_t)rv;
        if ((uint8_t)(rv + 1) > ab.let_vtop) ab.let_vtop = (uint8_t)(rv + 1);
        ab.vtop = ab.let_vtop;
    }
    if (ab.nops < 1) return 0;
    const int saved = b->next_reg;
    const uint16_t m_r = compile_expr(b, each_s->a, -1);
    const uint16_t d_r = compile_expr(b, inner_each->a, -1);
    VecReduce2dDesc *d = vm_alloc(sizeof *d);
    d->acc = act_steps[0]->r; d->d_reg = d_r; d->kind = RED2D_ARX; d->act = (uint8_t)act_steps[0]->act;
    d->res_vreg = rvs[0]; d->n_accs = (uint8_t)n_acts;
    for (int k = 0; k < n_acts; k++) {
        d->accs[k] = act_steps[k]->r;
        d->acts[k] = (uint8_t)act_steps[k]->act;
        d->res_vregs[k] = rvs[k];
    }
    d->ops = vm_alloc(sizeof *d->ops * (size_t)ab.nops);
    memcpy(d->ops, ab.ops, sizeof *d->ops * (size_t)ab.nops);
    d->nops = ab.nops;
    d->narrs = ab.narrs;
    for (int i = 0; i < (int)ab.narrs; i++) d->arrs[i] = ab.arrs[i];
    d->n_flats = ab.n_flats;
    for (int i = 0; i < (int)ab.n_flats; i++) { d->flat_arrs[i] = ab.flat_arrs[i]; d->flat_strides[i] = ab.flat_strides[i]; }
    d->n_invs = ab.n_invs;
    for (int i = 0; i < (int)ab.n_invs; i++) d->inv_regs[i] = compile_expr(b, ab.inv_nodes[i], -1);
    d->safe_M = ab.safe_M;
    d->safe_D = ab.safe_end;
    d->n_vregs = ab.max_vregs;
    const uint16_t ok_r = alloc_reg(b);
    emit(b, (VmOp){.op = OP_VEC_REDUCE_2D, .aux = 1, .dst = ok_r, .src1 = m_r, .u.ptr = d});
    const size_t jdone = emit(b, (VmOp){.op = OP_JNZ, .src1 = ok_r});
    compile_each_scalar(b, each_s, m_r);
    patch_jmp(b, jdone, b->len);
    b->next_reg = saved;
    return 1;
}

static int try_compile_vec_each(Builder *b, const Step *each_s, const Step *body) {
    const int loop_slot = each_s->slot;
    // -3.5. O(1) Multi-Axis Binary `rungs` Superinstruction (OP_RUNGS_MULTI_O1):
    //       Handles scalar (`dst[ix] (+|-)= base << j`), vector direct-LCG (`each i < N { dst[i] (+|-)= rate(i) << j }`),
    //       and vector indirect-LCG (`each k < N { dst[k] (+|-)= rate(idx[k]) << j; ... }`) inside `rungs j of delta { ... }`.
    if (counted(each_s->a) && each_s->a->k == 63u && body->kind == SK_WHEN &&
        body->a->kind == NK_BAND && counted(body->a->b) && body->a->b->k == 1u &&
        (body->a->a->kind == NK_SHR_L || body->a->a->kind == NK_SHR_W) &&
        is_var_slot(body->a->a->b, loop_slot) &&
        is_pure(body->a->a->a) && !node_uses_slot(body->a->a->a, loop_slot)) {
        const Step *flat[VEC_MULTI_MAX];
        int nflat = 0;
        if (flatten_seq_steps(body->s[0], flat, &nflat, VEC_MULTI_MAX) && nflat >= 1) {
            RungsMultiOp rops[VEC_MULTI_MAX];
            const Node *ix_nodes[VEC_MULTI_MAX], *base_nodes[VEC_MULTI_MAX];
            int nrops = 0, okr = 1;
            for (int j = 0; j < nflat && okr; j++) {
                const Step *sj = flat[j];
                if (sj->kind == SK_ACT1) {
                    if (nrops >= VEC_MULTI_MAX || !sj->r->own || sj->r->dims != 1 || !sj->r->whole ||
                        (sj->r->bytes != 4 && sj->r->bytes != 8) || (sj->act != ADD && sj->act != SUB) ||
                        !is_pure(sj->ix[0]) || node_uses_slot(sj->ix[0], loop_slot)) { okr = 0; break; }
                    uint8_t cap32 = 0;
                    const Node *bn = NULL;
                    if (!match_rung_shift_expr(sj->a, loop_slot, sj->r->bytes, &bn, &cap32)) { okr = 0; break; }
                    memset(&rops[nrops], 0, sizeof rops[nrops]);
                    rops[nrops].kind = RMK_SCALAR; rops[nrops].dst = sj->r; rops[nrops].act = (uint8_t)sj->act;
                    rops[nrops].cap32 = (sj->r->bytes == 4) ? 1u : cap32;
                    ix_nodes[nrops] = sj->ix[0]; base_nodes[nrops] = bn;
                    nrops++;
                } else if (sj->kind == SK_EACH && is_pure(sj->a) && !node_uses_slot(sj->a, loop_slot)) {
                    const Step *iflat[VEC_MULTI_MAX];
                    int niflat = 0;
                    if (!flatten_seq_steps(sj->s[0], iflat, &niflat, VEC_MULTI_MAX) || niflat < 1) { okr = 0; break; }
                    for (int q = 0; q < niflat; q++) {
                        const Step *sq = iflat[q];
                        if (nrops >= VEC_MULTI_MAX || sq->kind != SK_ACT1 || !sq->r->own || sq->r->dims != 1 ||
                            !sq->r->whole || sq->r->bytes != 4 || (sq->act != ADD && sq->act != SUB) ||
                            !is_var_slot(sq->ix[0], sj->slot)) { okr = 0; break; }
                        // Case A: indirect-index rotor rung(idx_reg[k], loop_slot)
                        if (sq->a->kind == NK_GIVEN && sq->a->n == 1 &&
                            sq->a->ix[0]->kind == NK_LAID1 && sq->a->ix[0]->r != sq->r &&
                            reg_readable_flat(sq->a->ix[0]->r) && sq->a->ix[0]->r->dims == 1 &&
                            sq->a->ix[0]->r->bytes == 8 && is_var_slot(sq->a->ix[0]->ix[0], sj->slot)) {
                            const int idx_slot = sq->a->into[0];
                            const Node *cur = sq->a->a;
                            if (cur->kind == NK_IF && counted(cur->c) && cur->c->k == 0 &&
                                cur->a->kind == NK_LT_S && is_var_slot(cur->a->a, loop_slot) &&
                                counted(cur->a->b) && cur->a->b->k == 32u) cur = cur->b;
                            if (cur->kind == NK_BAND && counted(cur->b) && cur->b->k == UINT32_MAX) cur = cur->a;
                            uint32_t alo = 0, ahi = 0, bv = 0, cv = 0;
                            if (cur->kind == NK_SHL_W && is_var_slot(cur->b, loop_slot) &&
                                match_rotor_rate_node(cur->a, idx_slot, &alo, &ahi, &bv, &cv)) {
                                memset(&rops[nrops], 0, sizeof rops[nrops]);
                                rops[nrops].kind = RMK_VEC_LCG_IND; rops[nrops].dst = sq->r;
                                rops[nrops].idx_reg = sq->a->ix[0]->r;
                                rops[nrops].a_lo = alo; rops[nrops].a_hi = ahi; rops[nrops].b = bv; rops[nrops].c = cv;
                                rops[nrops].act = (uint8_t)sq->act; rops[nrops].cap32 = 1u; rops[nrops].up = (uint8_t)sj->up;
                                ix_nodes[nrops] = sj->a; base_nodes[nrops] = NULL;
                                nrops++;
                                continue;
                            }
                        }
                        // Case B: direct-index LCG rotor rung(i, loop_slot)
                        const Node *cur = sq->a;
                        int has_cap32 = 0;
                        if (cur->kind == NK_IF && counted(cur->c) && cur->c->k == 0 &&
                            cur->a->kind == NK_LT_S && is_var_slot(cur->a->a, loop_slot) &&
                            counted(cur->a->b) && cur->a->b->k == 32u) { has_cap32 = 1; cur = cur->b; }
                        VecLcgDesc lcg;
                        if (match_lcg_rhs(cur, sj->slot, &lcg) && !lcg.sh_is_const &&
                            lcg.sh_slot == (uint16_t)loop_slot && lcg.sh_kind != 0 &&
                            (has_cap32 || lcg.sh_kind == NK_SHL_W) &&
                            (lcg.M2 & UINT32_MAX) == UINT32_MAX) {
                            memset(&rops[nrops], 0, sizeof rops[nrops]);
                            rops[nrops].kind = RMK_VEC_LCG; rops[nrops].dst = sq->r;
                            rops[nrops].a_lo = (uint32_t)lcg.A; rops[nrops].b = (uint32_t)lcg.B;
                            rops[nrops].c = (uint32_t)lcg.C; rops[nrops].m1 = (uint32_t)lcg.M1;
                            rops[nrops].act = (uint8_t)sq->act; rops[nrops].cap32 = 1u; rops[nrops].up = (uint8_t)sj->up;
                            ix_nodes[nrops] = sj->a; base_nodes[nrops] = NULL;
                            nrops++;
                            continue;
                        }
                        okr = 0; break;
                    }
                } else {
                    okr = 0; break;
                }
            }
            for (int a = 0; a < nrops && okr; a++)
                for (int b2 = 0; b2 < nrops; b2++)
                    if (rops[b2].idx_reg && rops[a].dst == rops[b2].idx_reg) okr = 0;
            if (okr && nrops >= 1) {
                const int saved = b->next_reg;
                const uint16_t delta_r = compile_expr(b, body->a->a->a, -1);
                RungsMultiDesc *d = vm_alloc(sizeof *d);
                d->nops = (uint8_t)nrops;
                for (int j = 0; j < nrops; j++) {
                    rops[j].ix_reg = compile_expr(b, ix_nodes[j], -1);
                    rops[j].base_reg = base_nodes[j] ? compile_expr(b, base_nodes[j], -1) : 0;
                    d->ops[j] = rops[j];
                }
                emit(b, (VmOp){.op = OP_RUNGS_MULTI_O1, .src1 = delta_r, .u.ptr = d});
                b->next_reg = saved;
                return 1;
            }
        }
    }
    // -3a. ARCH-13 Koopman SL(2) O(log K) scalar repeat jump (OP_RUNGS_SL2):
    //      each t < K { x[ix0] (+|-)= a*y[ix1] (+|-) c; y[ix1] (+|-)= b*x[ix0] (+|-) d }
    //      OR active-bit rungs j of delta { x[ix0] (+|-)= a*y[ix1] (+|-) c; y[ix1] (+|-)= b*x[ix0] (+|-) d }
    {
        const Step *sl_body = body;
        const Node *rungs_delta = NULL;
        if (counted(each_s->a) && each_s->a->k == 63u && body->kind == SK_WHEN &&
            body->a->kind == NK_BAND && counted(body->a->b) && body->a->b->k == 1u &&
            (body->a->a->kind == NK_SHR_L || body->a->a->kind == NK_SHR_W) &&
            is_var_slot(body->a->a->b, loop_slot) &&
            is_pure(body->a->a->a) && !node_uses_slot(body->a->a->a, loop_slot)) {
            sl_body = body->s[0];
            rungs_delta = body->a->a->a;
        }
        Reg *r0 = NULL, *r1 = NULL; uint8_t act0 = 0, act1 = 0, an = 0, bn = 0, cn = 0, dn = 0;
        const Node *ix0 = NULL, *ix1 = NULL, *an_n = NULL, *bn_n = NULL, *cn_n = NULL, *dn_n = NULL;
        if (match_sl2_pair(sl_body, -1, loop_slot, -1, &r0, &r1, &act0, &act1, &ix0, &ix1,
                           &an_n, &an, &cn_n, &cn, &bn_n, &bn, &dn_n, &dn)) {
            const int saved = b->next_reg;
            const uint16_t k_r = compile_expr(b, rungs_delta ? rungs_delta : each_s->a, -1);
            Sl2Desc *d = vm_alloc(sizeof *d);
            d->r0 = r0; d->r1 = r1; d->act0 = act0; d->act1 = act1; d->up = (uint8_t)each_s->up;
            d->is_rungs_mask = rungs_delta ? 1u : 0u;
            d->ix0_reg = compile_expr(b, ix0, -1);
            d->ix1_reg = compile_expr(b, ix1, -1);
            d->has_a = an_n != NULL; d->a_neg = an; d->a_reg = an_n ? compile_expr(b, an_n, -1) : 0;
            d->has_b = bn_n != NULL; d->b_neg = bn; d->b_reg = bn_n ? compile_expr(b, bn_n, -1) : 0;
            d->has_c = cn_n != NULL; d->c_neg = cn; d->c_reg = cn_n ? compile_expr(b, cn_n, -1) : 0;
            d->has_d = dn_n != NULL; d->d_neg = dn; d->d_reg = dn_n ? compile_expr(b, dn_n, -1) : 0;
            emit(b, (VmOp){.op = OP_RUNGS_SL2, .src1 = k_r, .u.ptr = d});
            b->next_reg = saved;
            return 1;
        }
    }
    // -3b. ARCH-13 / R26 Koopman SL(2) array-wide O(log K) jump (OP_VEC_SL2_JUMP):
    //      Case 1: each t < K { each i < N { x[i] (+|-)= a*y[i] (+|-) c; y[i] (+|-)= b*x[i] (+|-) d } }
    //      Case 2: each i < N { each t < K { x[i] (+|-)= a*y[i] (+|-) c; y[i] (+|-)= b*x[i] (+|-) d } }
    if (body->kind == SK_EACH && is_pure(body->a) && !node_uses_slot(body->a, loop_slot)) {
        Reg *r0 = NULL, *r1 = NULL; uint8_t act0 = 0, act1 = 0, an = 0, bn = 0, cn = 0, dn = 0;
        const Node *ix0 = NULL, *ix1 = NULL, *an_n = NULL, *bn_n = NULL, *cn_n = NULL, *dn_n = NULL;
        int outer_is_lane = 0;
        int matched = match_sl2_pair(body->s[0], body->slot, loop_slot, body->slot, &r0, &r1, &act0, &act1, &ix0, &ix1,
                                     &an_n, &an, &cn_n, &cn, &bn_n, &bn, &dn_n, &dn);
        if (!matched) {
            r0 = r1 = NULL; act0 = act1 = an = bn = cn = dn = 0;
            ix0 = ix1 = an_n = bn_n = cn_n = dn_n = NULL;
            matched = match_sl2_pair(body->s[0], loop_slot, loop_slot, body->slot, &r0, &r1, &act0, &act1, &ix0, &ix1,
                                     &an_n, &an, &cn_n, &cn, &bn_n, &bn, &dn_n, &dn);
            if (matched) outer_is_lane = 1;
        }
        if (matched) {
            const int saved = b->next_reg;
            const uint16_t k_r = compile_expr(b, outer_is_lane ? body->a : each_s->a, -1);
            const uint16_t n_r = compile_expr(b, outer_is_lane ? each_s->a : body->a, -1);
            Sl2Desc *d = vm_alloc(sizeof *d);
            d->r0 = r0; d->r1 = r1; d->act0 = act0; d->act1 = act1;
            d->up = (uint8_t)(outer_is_lane ? each_s->up : body->up);
            d->is_rungs_mask = 0; d->n_reg = n_r;
            d->has_a = an_n != NULL; d->a_neg = an; d->a_reg = an_n ? compile_expr(b, an_n, -1) : 0;
            d->has_b = bn_n != NULL; d->b_neg = bn; d->b_reg = bn_n ? compile_expr(b, bn_n, -1) : 0;
            d->has_c = cn_n != NULL; d->c_neg = cn; d->c_reg = cn_n ? compile_expr(b, cn_n, -1) : 0;
            d->has_d = dn_n != NULL; d->d_neg = dn; d->d_reg = dn_n ? compile_expr(b, dn_n, -1) : 0;
            emit(b, (VmOp){.op = OP_VEC_SL2_JUMP, .src1 = k_r, .u.ptr = d});
            b->next_reg = saved;
            return 1;
        }
    }
    // -3b2. ARCH-19 Vectorized 2D Dot-Product / Gram-Schmidt / RevAct Reduction (OP_VEC_REDUCE_2D):
    //       each a < M { [let row = a*S;] each d < D { [let ...;] acc[a] (+|-|^)= expr(a, d) } }
    if (try_compile_vec_reduce_2d(b, each_s, body)) return 1;
    // -3c. ARCH-13 Vectorized array-wide SL(2) coupled affine shear step (OP_VEC_SL2_STEP):
    //      each i < N { x[i] (+|-)= a*y[i] (+|-) c; y[i] (+|-)= b*x[i] (+|-) d }
    {
        Reg *r0 = NULL, *r1 = NULL; uint8_t act0 = 0, act1 = 0, an = 0, bn = 0, cn = 0, dn = 0;
        const Node *ix0 = NULL, *ix1 = NULL, *an_n = NULL, *bn_n = NULL, *cn_n = NULL, *dn_n = NULL;
        if (match_sl2_pair(body, loop_slot, loop_slot, -1, &r0, &r1, &act0, &act1, &ix0, &ix1,
                           &an_n, &an, &cn_n, &cn, &bn_n, &bn, &dn_n, &dn) &&
            (an_n || bn_n || cn_n || dn_n || an || bn)) {
            const int saved = b->next_reg;
            const uint16_t n_r = compile_expr(b, each_s->a, -1);
            Sl2Desc *d = vm_alloc(sizeof *d);
            d->r0 = r0; d->r1 = r1; d->act0 = act0; d->act1 = act1; d->up = (uint8_t)each_s->up;
            d->is_rungs_mask = 0;
            d->has_a = an_n != NULL; d->a_neg = an; d->a_reg = an_n ? compile_expr(b, an_n, -1) : 0;
            d->has_b = bn_n != NULL; d->b_neg = bn; d->b_reg = bn_n ? compile_expr(b, bn_n, -1) : 0;
            d->has_c = cn_n != NULL; d->c_neg = cn; d->c_reg = cn_n ? compile_expr(b, cn_n, -1) : 0;
            d->has_d = dn_n != NULL; d->d_neg = dn; d->d_reg = dn_n ? compile_expr(b, dn_n, -1) : 0;
            emit(b, (VmOp){.op = OP_VEC_SL2_STEP, .src1 = n_r, .u.ptr = d});
            b->next_reg = saved;
            return 1;
        }
    }
    // -3d. Per-lane shared N4 / array-coefficient SL(2) affine shear fusion (OP_VEC_SL2_ARR):
    //      each i < N { s_0; ...; s_{m-1} } where each s_j is dst[i] (+|-)= src[i] * a(i) (+|-) c(i) (+|-) k
    {
        const Step *flat[VEC_MULTI_MAX];
        int nflat = 0;
        if (flatten_seq_steps(body, flat, &nflat, VEC_MULTI_MAX) && nflat >= 1) {
            VecSl2ArrOp aops[VEC_MULTI_MAX];
            const Node *ainvs[VEC_MULTI_MAX], *cinvs[VEC_MULTI_MAX];
            int oka = 1, any_arr = 0;
            for (int j = 0; j < nflat; j++) {
                if (!sl2_match_arr_stmt(flat[j], loop_slot, &aops[j], &ainvs[j], &cinvs[j])) { oka = 0; break; }
                if (aops[j].has_am || aops[j].has_cm) any_arr = 1;
            }
            if (oka && (any_arr || nflat >= 2)) {
                const int saved = b->next_reg;
                const uint16_t end_r = compile_expr(b, each_s->a, -1);
                VecSl2ArrDesc *d = vm_alloc(sizeof *d);
                d->nops = (uint8_t)nflat; d->n_dirty = 0; d->up = (uint8_t)each_s->up;
                for (int j = 0; j < nflat; j++) {
                    if (ainvs[j]) aops[j].a_inv_reg = compile_expr(b, ainvs[j], -1);
                    if (cinvs[j]) aops[j].c_inv_reg = compile_expr(b, cinvs[j], -1);
                    d->ops[j] = aops[j];
                    int dup = 0;
                    for (int k = 0; k < (int)d->n_dirty; k++) if (d->dirty_regs[k] == aops[j].dst) { dup = 1; break; }
                    if (!dup) d->dirty_regs[d->n_dirty++] = aops[j].dst;
                }
                emit(b, (VmOp){.op = OP_VEC_SL2_ARR, .src1 = end_r, .u.ptr = d});
                b->next_reg = saved;
                return 1;
            }
        }
    }
    // -3e. Vectorized indirect-index 64-bit rotor rung loop (OP_VEC_LCG_IND):
    //      each k < N { dst[k] (+|-|^)= rung(idx_reg[k], j) }
    if (body->kind == SK_ACT1 && body->r->own && body->r->dims == 1 && body->r->whole &&
        body->r->bytes == 4 && (body->act == ADD || body->act == SUB || body->act == FLIP) &&
        is_var_slot(body->ix[0], loop_slot) && body->a->kind == NK_GIVEN && body->a->n == 1 &&
        body->a->ix[0]->kind == NK_LAID1 && body->a->ix[0]->r != body->r &&
        reg_readable_flat(body->a->ix[0]->r) && body->a->ix[0]->r->dims == 1 &&
        body->a->ix[0]->r->bytes == 8 && is_var_slot(body->a->ix[0]->ix[0], loop_slot)) {
        const int idx_slot = body->a->into[0];
        const Node *cur = body->a->a;
        uint8_t has_cap32 = 0;
        const Node *sh_node = NULL;
        if (cur->kind == NK_IF && counted(cur->c) && cur->c->k == 0 &&
            cur->a->kind == NK_LT_S && counted(cur->a->b) && cur->a->b->k == 32u &&
            is_pure(cur->a->a) && !node_uses_slot(cur->a->a, loop_slot)) {
            has_cap32 = 1; sh_node = cur->a->a; cur = cur->b;
        }
        if (cur->kind == NK_BAND && counted(cur->b) && cur->b->k == UINT32_MAX) cur = cur->a;
        if (cur->kind == NK_SHL_W && is_pure(cur->b) && !node_uses_slot(cur->b, loop_slot) &&
            (!has_cap32 || nodes_same_pure(cur->b, sh_node))) {
            uint32_t a_lo = 0, a_hi = 0, bv = 0, cv = 0;
            if (match_rotor_rate_node(cur->a, idx_slot, &a_lo, &a_hi, &bv, &cv)) {
                const int saved = b->next_reg;
                const uint16_t end_r = compile_expr(b, each_s->a, -1);
                const uint16_t sh_r = compile_expr(b, cur->b, -1);
                VecLcgIndDesc *d = vm_alloc(sizeof *d);
                d->dst = body->r; d->idx_reg = body->a->ix[0]->r;
                d->a_lo = a_lo; d->a_hi = a_hi; d->b = bv; d->c = cv;
                d->sh_reg = sh_r; d->act = (uint8_t)body->act; d->up = (uint8_t)each_s->up;
                d->has_cap32 = has_cap32;
                emit(b, (VmOp){.op = OP_VEC_LCG_IND, .src1 = end_r, .u.ptr = d});
                b->next_reg = saved;
                return 1;
            }
        }
    }
    // -2. ARCH-11 Multi-statement fused 1D wave loop compiler (OP_VEC_MULTI):
    //     each k < N { s_0; s_1; ...; s_{m-1} } (2..8 fused 1D acts: RR, CONST, LCG, EXACT1/2)
    //     Preserves exact intra-lane RAW/WAR dependencies (symplectic leapfrog pairs, multi-channel waves, reverse `back`).
    if (body->kind == SK_SEQ) {
        const Step *flat[VEC_MULTI_MAX];
        int nflat = 0;
        if (flatten_seq_steps(body, flat, &nflat, VEC_MULTI_MAX)) {
            if (nflat == 1) return try_compile_vec_each(b, each_s, flat[0]);
            if (nflat >= 2) {
                VecMultiOp mops[VEC_MULTI_MAX];
                const Node *const_nodes[VEC_MULTI_MAX];
                const Node *inv0_nodes[VEC_MULTI_MAX];
                const Node *inv1_nodes[VEC_MULTI_MAX];
                int all_ok = 1;
                for (int j = 0; j < nflat; j++) {
                    const Step *sj = flat[j];
                    const_nodes[j] = inv0_nodes[j] = inv1_nodes[j] = NULL;
                    memset(&mops[j], 0, sizeof mops[j]);
                    if (sj->kind != SK_ACT1 || !sj->r->own || sj->r->dims != 1 || !sj->r->whole ||
                        (sj->r->bytes != 4 && sj->r->bytes != 8) ||
                        (sj->act != ADD && sj->act != SUB && sj->act != FLIP) ||
                        !is_var_slot(sj->ix[0], loop_slot)) {
                        all_ok = 0; break;
                    }
                    Reg *dst = sj->r;
                    const Node *rhs = sj->a;
                    mops[j].dst = dst; mops[j].act = (uint8_t)sj->act;
                    if (rhs->kind == NK_LAID1 && rhs->r != dst && reg_readable_flat(rhs->r) && rhs->r->dims == 1 &&
                        (rhs->r->bytes == 4 || rhs->r->bytes == 8) && is_var_slot(rhs->ix[0], loop_slot)) {
                        mops[j].kind = VMK_RR; mops[j].src = rhs->r;
                    } else if (is_pure(rhs) && !node_uses_slot(rhs, loop_slot)) {
                        mops[j].kind = VMK_CONST; const_nodes[j] = rhs;
                    } else if (match_lcg_rhs(rhs, loop_slot, &mops[j].lcg)) {
                        mops[j].kind = VMK_LCG; mops[j].lcg.dst = dst; mops[j].lcg.act = sj->act; mops[j].lcg.up = each_s->up;
                    } else if (rhs->kind == NK_WORD1 && rhs->exact_op > 0 &&
                               rhs->a->kind == NK_LAID1 && rhs->a->r != dst && reg_readable_flat(rhs->a->r) && rhs->a->r->dims == 1 &&
                               is_var_slot(rhs->a->ix[0], loop_slot)) {
                        mops[j].kind = VMK_EXACT1; mops[j].ex_op = (uint8_t)rhs->exact_op; mops[j].src = rhs->a->r;
                    } else if (rhs->kind == NK_WORD2 && rhs->exact_op > 0) {
                        Reg *s0 = NULL, *s1 = NULL;
                        int ok0 = 0, ok1 = 0;
                        if (rhs->a->kind == NK_LAID1 && rhs->a->r != dst && reg_readable_flat(rhs->a->r) && rhs->a->r->dims == 1 &&
                            is_var_slot(rhs->a->ix[0], loop_slot)) { s0 = rhs->a->r; ok0 = 1; }
                        else if (is_pure(rhs->a) && !node_uses_slot(rhs->a, loop_slot)) { inv0_nodes[j] = rhs->a; ok0 = 1; }
                        if (rhs->b->kind == NK_LAID1 && rhs->b->r != dst && reg_readable_flat(rhs->b->r) && rhs->b->r->dims == 1 &&
                            is_var_slot(rhs->b->ix[0], loop_slot)) { s1 = rhs->b->r; ok1 = 1; }
                        else if (is_pure(rhs->b) && !node_uses_slot(rhs->b, loop_slot)) { inv1_nodes[j] = rhs->b; ok1 = 1; }
                        if (ok0 && ok1 && (s0 || s1)) {
                            mops[j].kind = VMK_EXACT2; mops[j].ex_op = (uint8_t)rhs->exact_op;
                            mops[j].src = s0; mops[j].src2 = s1;
                        } else { all_ok = 0; break; }
                    } else {
                        all_ok = 0; break;
                    }
                }
                if (all_ok) {
                    const int saved = b->next_reg;
                    const uint16_t end_r = compile_expr(b, each_s->a, -1);
                    VecMultiDesc *d = vm_alloc(sizeof *d);
                    d->nops = (uint8_t)nflat; d->n_dirty = 0; d->up = (uint8_t)each_s->up;
                    for (int j = 0; j < nflat; j++) {
                        if (const_nodes[j]) mops[j].val_reg = compile_expr(b, const_nodes[j], -1);
                        if (inv0_nodes[j]) mops[j].inv0 = compile_expr(b, inv0_nodes[j], -1);
                        if (inv1_nodes[j]) mops[j].inv1 = compile_expr(b, inv1_nodes[j], -1);
                        d->ops[j] = mops[j];
                        int dup = 0;
                        for (int k = 0; k < (int)d->n_dirty; k++) if (d->dirty_regs[k] == mops[j].dst) { dup = 1; break; }
                        if (!dup) d->dirty_regs[d->n_dirty++] = mops[j].dst;
                    }
                    emit(b, (VmOp){.op = OP_VEC_MULTI, .src1 = end_r, .u.ptr = d});
                    b->next_reg = saved;
                    return 1;
                }
                // -2b. 2D inner-row multi-statement fusion (OP_VEC2_ROW_MULTI):
                //      each x < W { a[dy0, x] op= ...; b[dy1, x] op= ... }
                Vec2MultiOp m2ops[VEC_MULTI_MAX];
                const Node *dy_nodes[VEC_MULTI_MAX], *sy_nodes[VEC_MULTI_MAX], *c2_nodes[VEC_MULTI_MAX];
                int ok2 = 1;
                for (int j = 0; j < nflat; j++) {
                    const Step *sj = flat[j];
                    dy_nodes[j] = sy_nodes[j] = c2_nodes[j] = NULL;
                    memset(&m2ops[j], 0, sizeof m2ops[j]);
                    if (sj->kind != SK_ACT || !sj->r->own || sj->r->dims != 2 || !sj->r->whole ||
                        (sj->r->bytes != 4 && sj->r->bytes != 8) ||
                        (sj->act != ADD && sj->act != SUB && sj->act != FLIP) ||
                        !is_var_slot(sj->ix[1], loop_slot) ||
                        !is_pure(sj->ix[0]) || node_uses_slot(sj->ix[0], loop_slot)) {
                        ok2 = 0; break;
                    }
                    Reg *dst = sj->r;
                    const Node *rhs = sj->a;
                    m2ops[j].dst = dst; m2ops[j].act = (uint8_t)sj->act;
                    dy_nodes[j] = sj->ix[0];
                    if (rhs->kind == NK_LAID && rhs->r != dst && reg_readable_flat(rhs->r) && rhs->r->dims == 2 &&
                        (rhs->r->bytes == 4 || rhs->r->bytes == 8) &&
                        is_var_slot(rhs->ix[1], loop_slot) &&
                        is_pure(rhs->ix[0]) && !node_uses_slot(rhs->ix[0], loop_slot)) {
                        m2ops[j].kind = VMK_RR; m2ops[j].src = rhs->r; sy_nodes[j] = rhs->ix[0];
                    } else if (is_pure(rhs) && !node_uses_slot(rhs, loop_slot)) {
                        m2ops[j].kind = VMK_CONST; c2_nodes[j] = rhs;
                    } else {
                        ok2 = 0; break;
                    }
                }
                if (ok2) {
                    const int saved = b->next_reg;
                    const uint16_t end_r = compile_expr(b, each_s->a, -1);
                    Vec2MultiDesc *d = vm_alloc(sizeof *d);
                    d->nops = (uint8_t)nflat; d->n_dirty = 0; d->up_x = (uint8_t)each_s->up; d->up_y = 1; d->end_x_reg = 0;
                    for (int j = 0; j < nflat; j++) {
                        m2ops[j].dy_reg = compile_expr(b, dy_nodes[j], -1);
                        if (sy_nodes[j]) m2ops[j].sy_reg = compile_expr(b, sy_nodes[j], -1);
                        if (c2_nodes[j]) m2ops[j].val_reg = compile_expr(b, c2_nodes[j], -1);
                        d->ops[j] = m2ops[j];
                        int dup = 0;
                        for (int k = 0; k < (int)d->n_dirty; k++) if (d->dirty_regs[k] == m2ops[j].dst) { dup = 1; break; }
                        if (!dup) d->dirty_regs[d->n_dirty++] = m2ops[j].dst;
                    }
                    emit(b, (VmOp){.op = OP_VEC2_ROW_MULTI, .src1 = end_r, .u.ptr = d});
                    b->next_reg = saved;
                    return 1;
                }
                // -2c. Multi-statement 8-word nested wave loop fusion (OP_VEC_NEST_MULTI):
                //      each k < N { a_nest[k] op= c | b_nest[k] | flat_or_shared[k]; sum[inv] op= b_nest[k]; ... }
                VecNestMultiOp nmops[VEC_MULTI_MAX];
                const Node *nm_val[VEC_MULTI_MAX], *nm_idx[VEC_MULTI_MAX];
                int okn = 1;
                for (int j = 0; j < nflat; j++) {
                    const Step *sj = flat[j];
                    nm_val[j] = nm_idx[j] = NULL;
                    memset(&nmops[j], 0, sizeof nmops[j]);
                    if ((sj->kind != SK_ACT && sj->kind != SK_ACT1) ||
                        (sj->act != ADD && sj->act != SUB && sj->act != FLIP)) {
                        okn = 0; break;
                    }
                    Reg *dst = sj->r;
                    const Node *rhs = sj->a;
                    nmops[j].dst = dst; nmops[j].act = (uint8_t)sj->act;
                    if (dst->nest && dst->whole && dst->bytes == 8 && is_var_slot(sj->ix[0], loop_slot)) {
                        if (rhs->kind == NK_NEST && rhs->r != dst && rhs->r->origin == 0 && rhs->r->bytes == 8 &&
                            is_var_slot(rhs->ix[0], loop_slot)) {
                            nmops[j].kind = VNM_NEST_RR; nmops[j].src = rhs->r;
                        } else if (rhs->kind == NK_LAID1 && reg_readable_flat(rhs->r) && rhs->r->dims == 1 &&
                                   (rhs->r->bytes == 4 || rhs->r->bytes == 8) && is_var_slot(rhs->ix[0], loop_slot)) {
                            nmops[j].kind = VNM_FLAT_RR; nmops[j].src = rhs->r;
                        } else if (is_pure(rhs) && !node_uses_slot(rhs, loop_slot)) {
                            nmops[j].kind = VNM_CONST; nm_val[j] = rhs;
                        } else {
                            okn = 0; break;
                        }
                    } else if (dst->own && dst->dims == 1 && dst->whole && (dst->bytes == 4 || dst->bytes == 8) &&
                               rhs->kind == NK_NEST && rhs->r->origin == 0 && rhs->r->bytes == 8 &&
                               is_var_slot(rhs->ix[0], loop_slot) &&
                               is_pure(sj->ix[0]) && !node_uses_slot(sj->ix[0], loop_slot)) {
                        nmops[j].kind = VNM_REDUCE; nmops[j].src = rhs->r; nm_idx[j] = sj->ix[0];
                    } else {
                        okn = 0; break;
                    }
                }
                if (okn) {
                    for (int j = 0; j < nflat && okn; j++) if (nmops[j].kind == VNM_REDUCE)
                        for (int k = 0; k < nflat; k++) if (nmops[k].kind == VNM_FLAT_RR && nmops[k].src == nmops[j].dst) okn = 0;
                }
                if (okn) {
                    const int saved = b->next_reg;
                    const uint16_t end_r = compile_expr(b, each_s->a, -1);
                    VecNestMultiDesc *d = vm_alloc(sizeof *d);
                    d->nops = (uint8_t)nflat; d->up = (uint8_t)each_s->up;
                    for (int j = 0; j < nflat; j++) {
                        if (nm_val[j]) nmops[j].val_reg = compile_expr(b, nm_val[j], -1);
                        if (nm_idx[j]) nmops[j].idx_reg = compile_expr(b, nm_idx[j], -1);
                        d->ops[j] = nmops[j];
                    }
                    emit(b, (VmOp){.op = OP_VEC_NEST_MULTI, .src1 = end_r, .u.ptr = d});
                    b->next_reg = saved;
                    return 1;
                }
            }
        }
    }

    // -1. 2D full-plane vector loop fusion (single-op & multi-statement OP_VEC2_PLANE_MULTI):
    //     each y < H { each x < W { s_0; ...; s_{m-1} } }
    if (body->kind == SK_EACH && is_pure(body->a) && !node_uses_slot(body->a, loop_slot)) {
        const Step *inner = body->s[0];
        const int x_slot = body->slot;
        if (inner->kind == SK_SEQ) {
            const Step *flat[VEC_MULTI_MAX];
            int nflat = 0;
            if (flatten_seq_steps(inner, flat, &nflat, VEC_MULTI_MAX) && nflat >= 2) {
                Vec2MultiOp m2ops[VEC_MULTI_MAX];
                const Node *c2_nodes[VEC_MULTI_MAX];
                int ok2 = 1;
                for (int j = 0; j < nflat; j++) {
                    const Step *sj = flat[j];
                    c2_nodes[j] = NULL;
                    memset(&m2ops[j], 0, sizeof m2ops[j]);
                    if (sj->kind != SK_ACT || !sj->r->own || sj->r->dims != 2 || !sj->r->whole ||
                        (sj->r->bytes != 4 && sj->r->bytes != 8) ||
                        (sj->act != ADD && sj->act != SUB && sj->act != FLIP) ||
                        !is_var_slot(sj->ix[0], loop_slot) || !is_var_slot(sj->ix[1], x_slot)) {
                        ok2 = 0; break;
                    }
                    Reg *dst = sj->r;
                    const Node *rhs = sj->a;
                    m2ops[j].dst = dst; m2ops[j].act = (uint8_t)sj->act;
                    if (rhs->kind == NK_LAID && rhs->r != dst && reg_readable_flat(rhs->r) && rhs->r->dims == 2 &&
                        (rhs->r->bytes == 4 || rhs->r->bytes == 8) &&
                        is_var_slot(rhs->ix[0], loop_slot) && is_var_slot(rhs->ix[1], x_slot)) {
                        m2ops[j].kind = VMK_RR; m2ops[j].src = rhs->r;
                    } else if (is_pure(rhs) && !node_uses_slot(rhs, loop_slot) && !node_uses_slot(rhs, x_slot)) {
                        m2ops[j].kind = VMK_CONST; c2_nodes[j] = rhs;
                    } else {
                        ok2 = 0; break;
                    }
                }
                if (ok2) {
                    const int saved = b->next_reg;
                    const uint16_t end_y = compile_expr(b, each_s->a, -1);
                    const uint16_t end_x = compile_expr(b, body->a, -1);
                    Vec2MultiDesc *d = vm_alloc(sizeof *d);
                    d->nops = (uint8_t)nflat; d->n_dirty = 0;
                    d->end_x_reg = end_x; d->up_y = (uint8_t)each_s->up; d->up_x = (uint8_t)body->up;
                    for (int j = 0; j < nflat; j++) {
                        if (c2_nodes[j]) m2ops[j].val_reg = compile_expr(b, c2_nodes[j], -1);
                        d->ops[j] = m2ops[j];
                        int dup = 0;
                        for (int k = 0; k < (int)d->n_dirty; k++) if (d->dirty_regs[k] == m2ops[j].dst) { dup = 1; break; }
                        if (!dup) d->dirty_regs[d->n_dirty++] = m2ops[j].dst;
                    }
                    emit(b, (VmOp){.op = OP_VEC2_PLANE_MULTI, .src1 = end_y, .u.ptr = d});
                    b->next_reg = saved;
                    return 1;
                }
            }
        }
        if (inner->kind == SK_ACT && inner->r->own && inner->r->dims == 2 && inner->r->whole &&
            (inner->r->bytes == 4 || inner->r->bytes == 8) &&
            (inner->act == ADD || inner->act == SUB || inner->act == FLIP) &&
            is_var_slot(inner->ix[0], loop_slot) && is_var_slot(inner->ix[1], x_slot)) {
            Reg *dst = inner->r;
            const Node *rhs = inner->a;
            if (rhs->kind == NK_LAID && rhs->r != dst && reg_readable_flat(rhs->r) && rhs->r->dims == 2 &&
                (rhs->r->bytes == 4 || rhs->r->bytes == 8) &&
                is_var_slot(rhs->ix[0], loop_slot) && is_var_slot(rhs->ix[1], x_slot)) {
                const int saved = b->next_reg;
                const uint16_t end_y = compile_expr(b, each_s->a, -1);
                const uint16_t end_x = compile_expr(b, body->a, -1);
                Vec2PlaneDesc *d = vm_alloc(sizeof *d);
                d->dst = dst; d->src = rhs->r; d->end_x_reg = end_x; d->val_reg = 0;
                d->act = inner->act; d->up_y = each_s->up; d->up_x = body->up;
                emit(b, (VmOp){.op = OP_VEC2_PLANE_RR, .src1 = end_y, .u.ptr = d});
                b->next_reg = saved;
                return 1;
            }
            if (is_pure(rhs) && !node_uses_slot(rhs, loop_slot) && !node_uses_slot(rhs, x_slot)) {
                const int saved = b->next_reg;
                const uint16_t end_y = compile_expr(b, each_s->a, -1);
                const uint16_t end_x = compile_expr(b, body->a, -1);
                const uint16_t val_r = compile_expr(b, rhs, -1);
                Vec2PlaneDesc *d = vm_alloc(sizeof *d);
                d->dst = dst; d->src = NULL; d->end_x_reg = end_x; d->val_reg = val_r;
                d->act = inner->act; d->up_y = each_s->up; d->up_x = body->up;
                emit(b, (VmOp){.op = OP_VEC2_PLANE_CONST, .src1 = end_y, .u.ptr = d});
                b->next_reg = saved;
                return 1;
            }
        }
    }

    // -0.5. Vectorized trade (1D/1D, 2D-row/2D-row, or 1D/2D-col):
    //       each k < N { trade r[k] by m, q[k] by n }
    //       each c < W { trade r[y1, c] by m, q[y2, c] by n }
    //       each k < N { trade r[k] by m, q[k, col] by n }
    if (body->kind == SK_TRADE && body->r->own && body->q->own && body->r != body->q &&
        is_pure(body->a) && !node_uses_slot(body->a, loop_slot) &&
        is_pure(body->b) && !node_uses_slot(body->b, loop_slot)) {
        int mode = -1;
        const Node *ry_n = NULL, *qy_n = NULL;
        if (body->r->dims == 1 && body->q->dims == 1 &&
            is_var_slot(body->ix[0], loop_slot) && is_var_slot(body->jx[0], loop_slot)) {
            mode = 0;
        } else if (body->r->dims == 2 && body->q->dims == 2 &&
                   is_var_slot(body->ix[1], loop_slot) && is_var_slot(body->jx[1], loop_slot) &&
                   is_pure(body->ix[0]) && !node_uses_slot(body->ix[0], loop_slot) &&
                   is_pure(body->jx[0]) && !node_uses_slot(body->jx[0], loop_slot)) {
            mode = 1; ry_n = body->ix[0]; qy_n = body->jx[0];
        } else if (body->r->dims == 1 && body->q->dims == 2 &&
                   is_var_slot(body->ix[0], loop_slot) && is_var_slot(body->jx[0], loop_slot) &&
                   is_pure(body->jx[1]) && !node_uses_slot(body->jx[1], loop_slot)) {
            mode = 2; qy_n = body->jx[1];
        }
        if (mode >= 0) {
            const int saved = b->next_reg;
            const uint16_t end_r = compile_expr(b, each_s->a, -1);
            VecTradeDesc *d = vm_alloc(sizeof *d);
            d->r = body->r; d->q = body->q;
            d->mode = (uint8_t)mode; d->up = (uint8_t)each_s->up;
            d->ry_reg = ry_n ? compile_expr(b, ry_n, -1) : 0;
            d->qy_reg = qy_n ? compile_expr(b, qy_n, -1) : 0;
            if (counted(body->a) && counted(body->b) && (int64_t)body->a->k > 0 && (int64_t)body->b->k > 0) {
                d->const_mn = 1;
                d->m = (int64_t)body->a->k; d->n = (int64_t)body->b->k;
                init_div_const(d->m, &d->mu_m, &d->shift_m);
                init_div_const(d->n, &d->mu_n, &d->shift_n);
            } else {
                d->const_mn = 0;
                d->m_reg = compile_expr(b, body->a, -1);
                d->n_reg = compile_expr(b, body->b, -1);
            }
            emit(b, (VmOp){.op = OP_VEC_TRADE, .src1 = end_r, .u.ptr = d});
            b->next_reg = saved;
            return 1;
        }
    }

    // 0. 8-word (64 B) leaf-block batch nesting sweeps: each x < N { dst_nest[x] op= src_nest[x] | inv_val }
    if (body->kind == SK_ACT && body->r->nest && body->r->whole &&
        (body->act == ADD || body->act == SUB || body->act == FLIP) &&
        is_var_slot(body->ix[0], loop_slot)) {
        Reg *dst = body->r;
        const Node *rhs = body->a;
        if (rhs->kind == NK_NEST && rhs->r != dst && rhs->r->origin == 0 && is_var_slot(rhs->ix[0], loop_slot)) {
            const int saved = b->next_reg;
            const uint16_t end_r = compile_expr(b, each_s->a, -1);
            VecRRDesc *d = vm_alloc(sizeof *d);
            d->dst = dst; d->src = rhs->r; d->act = body->act; d->up = each_s->up;
            emit(b, (VmOp){.op = OP_VEC_NEST_RR, .src1 = end_r, .u.ptr = d});
            b->next_reg = saved;
            return 1;
        }
        if (rhs->kind == NK_LAID1 && reg_readable_flat(rhs->r) && rhs->r->dims == 1 &&
            (rhs->r->bytes == 4 || rhs->r->bytes == 8) && is_var_slot(rhs->ix[0], loop_slot)) {
            const int saved = b->next_reg;
            const uint16_t end_r = compile_expr(b, each_s->a, -1);
            VecRRDesc *d = vm_alloc(sizeof *d);
            d->dst = dst; d->src = rhs->r; d->act = body->act; d->up = each_s->up;
            emit(b, (VmOp){.op = OP_VEC_NEST_RR, .src1 = end_r, .u.ptr = d});
            b->next_reg = saved;
            return 1;
        }
        if (is_pure(rhs) && !node_uses_slot(rhs, loop_slot)) {
            const int saved = b->next_reg;
            const uint16_t end_r = compile_expr(b, each_s->a, -1);
            const uint16_t val_r = compile_expr(b, rhs, -1);
            VecConstDesc *d = vm_alloc(sizeof *d);
            d->dst = dst; d->val_reg = val_r; d->act = body->act; d->up = each_s->up;
            emit(b, (VmOp){.op = OP_VEC_NEST_CONST, .src1 = end_r, .u.ptr = d});
            b->next_reg = saved;
            return 1;
        }
    }

    // 0a. Borrow-wire vector register-to-register: each x < N { wire[x] op= own[x] | wire2[x] }
    if (body->kind == SK_ACT && body->r->lent && body->r->whole &&
        (body->r->bytes == 4 || body->r->bytes == 8) &&
        (body->act == ADD || body->act == SUB || body->act == FLIP) &&
        is_var_slot(body->ix[0], loop_slot)) {
        const Node *rhs = body->a;
        if (rhs->kind == NK_LAID1 && reg_readable_flat(rhs->r) && rhs->r->dims == 1 &&
            (rhs->r->bytes == 4 || rhs->r->bytes == 8) && is_var_slot(rhs->ix[0], loop_slot)) {
            const int saved = b->next_reg;
            const uint16_t end_r = compile_expr(b, each_s->a, -1);
            VecWireRRDesc *d = vm_alloc(sizeof *d);
            d->dst = body->r; d->src = rhs->r; d->dst_wire = body->wire; d->src_wire = -1; d->act = body->act; d->up = each_s->up;
            emit(b, (VmOp){.op = OP_VEC_WIRE_RR, .src1 = end_r, .u.ptr = d});
            b->next_reg = saved;
            return 1;
        }
        if (rhs->kind == NK_WIRE && rhs->wire != body->wire &&
            (rhs->r->bytes == 4 || rhs->r->bytes == 8) && is_var_slot(rhs->ix[0], loop_slot)) {
            const int saved = b->next_reg;
            const uint16_t end_r = compile_expr(b, each_s->a, -1);
            VecWireRRDesc *d = vm_alloc(sizeof *d);
            d->dst = body->r; d->src = rhs->r; d->dst_wire = body->wire; d->src_wire = rhs->wire; d->act = body->act; d->up = each_s->up;
            emit(b, (VmOp){.op = OP_VEC_WIRE_RR, .src1 = end_r, .u.ptr = d});
            b->next_reg = saved;
            return 1;
        }
    }

    // 0c. 2D row vector ops & 5-point i32 Laplacian stencil: each x < W { dst[y, x] op= ... }
    if (body->kind == SK_ACT && body->r->own && body->r->dims == 2 && body->r->whole &&
        (body->r->bytes == 4 || body->r->bytes == 8) &&
        (body->act == ADD || body->act == SUB || body->act == FLIP)) {
        Reg *dst = body->r;
        const Node *rhs = body->a;
        if (is_var_slot(body->ix[1], loop_slot) && is_pure(body->ix[0]) && !node_uses_slot(body->ix[0], loop_slot)) {
            if (rhs->kind == NK_LAID && rhs->r != dst && reg_readable_flat(rhs->r) && rhs->r->dims == 2 &&
                (rhs->r->bytes == 4 || rhs->r->bytes == 8) &&
                is_var_slot(rhs->ix[1], loop_slot) && is_pure(rhs->ix[0]) && !node_uses_slot(rhs->ix[0], loop_slot)) {
                const int saved = b->next_reg;
                const uint16_t end_r = compile_expr(b, each_s->a, -1);
                const uint16_t dy_r = compile_expr(b, body->ix[0], -1);
                const uint16_t sy_r = compile_expr(b, rhs->ix[0], -1);
                Vec2RRDesc *d = vm_alloc(sizeof *d);
                d->dst = dst; d->src = rhs->r; d->dy_reg = dy_r; d->sy_reg = sy_r; d->act = body->act; d->up = each_s->up;
                emit(b, (VmOp){.op = OP_VEC2_RR, .src1 = end_r, .u.ptr = d});
                b->next_reg = saved;
                return 1;
            }
            if (is_pure(rhs) && !node_uses_slot(rhs, loop_slot)) {
                const int saved = b->next_reg;
                const uint16_t end_r = compile_expr(b, each_s->a, -1);
                const uint16_t dy_r = compile_expr(b, body->ix[0], -1);
                const uint16_t val_r = compile_expr(b, rhs, -1);
                Vec2ConstDesc *d = vm_alloc(sizeof *d);
                d->dst = dst; d->dy_reg = dy_r; d->val_reg = val_r; d->act = body->act; d->up = each_s->up;
                emit(b, (VmOp){.op = OP_VEC2_CONST, .src1 = end_r, .u.ptr = d});
                b->next_reg = saved;
                return 1;
            }
        }
        int y_slot = -1;
        if (dst->bytes == 4 && dst->sign && (body->act == ADD || body->act == SUB) &&
            is_var_plus_k(body->ix[1], loop_slot, 1) && match_var_plus_1(body->ix[0], &y_slot) && y_slot != loop_slot &&
            rhs->kind == NK_SHR_I && counted(rhs->b) && rhs->a->kind == NK_SUB_I) {
            const Node *c4 = rhs->a->b;
            const Node *center = NULL;
            if (c4->kind == NK_MUL_I) {
                if (counted(c4->a) && c4->a->k == 4) center = c4->b;
                else if (counted(c4->b) && c4->b->k == 4) center = c4->a;
            } else if (c4->kind == NK_SHL_I && counted(c4->b) && (c4->b->k & 31u) == 2u) {
                center = c4->a;
            }
            if (center && center->kind == NK_LAID && center->r != dst && reg_readable_flat(center->r) &&
                center->r->dims == 2 && center->r->bytes == 4 && center->r->sign &&
                is_laid2_at(center, center->r, y_slot, 1, loop_slot, 1)) {
                unsigned mask = 0; int cnt = 0;
                if (collect_stencil5_terms(rhs->a->a, center->r, y_slot, loop_slot, &mask, &cnt) &&
                    cnt == 4 && mask == 0xFu) {
                    const int saved = b->next_reg;
                    const uint16_t end_r = compile_expr(b, each_s->a, -1);
                    Vec2Stencil5Desc *d = vm_alloc(sizeof *d);
                    d->dst = dst; d->src = center->r; d->y_reg = (uint16_t)y_slot;
                    d->sh = (uint32_t)(rhs->b->k & 31u); d->act = body->act; d->up = each_s->up; d->shr_signed = 1;
                    emit(b, (VmOp){.op = OP_VEC2_STENCIL5_I32, .src1 = end_r, .u.ptr = d});
                    b->next_reg = saved;
                    return 1;
                }
            }
        }
        // 64-bit 2D 5-point Laplacian stencil (i64/u64): dst[y+1, x+1] (+|-)= (N+S+W+E - 4*C) >> sh
        if (dst->bytes == 8 && (body->act == ADD || body->act == SUB) &&
            is_var_plus_k(body->ix[1], loop_slot, 1) && match_var_plus_1(body->ix[0], &y_slot) && y_slot != loop_slot &&
            (rhs->kind == NK_SHR_L || rhs->kind == NK_SHR_W) && counted(rhs->b) && rhs->a->kind == NK_SUB_W) {
            const Node *c4 = rhs->a->b;
            const Node *center = NULL;
            if (c4->kind == NK_MUL_W) {
                if (counted(c4->a) && c4->a->k == 4) center = c4->b;
                else if (counted(c4->b) && c4->b->k == 4) center = c4->a;
            } else if (c4->kind == NK_SHL_W && counted(c4->b) && (c4->b->k & 63u) == 2u) {
                center = c4->a;
            }
            if (center && center->kind == NK_LAID && center->r != dst && reg_readable_flat(center->r) &&
                center->r->dims == 2 && center->r->bytes == 8 &&
                is_laid2_at(center, center->r, y_slot, 1, loop_slot, 1)) {
                unsigned mask = 0; int cnt = 0;
                if (collect_stencil5_terms_k(rhs->a->a, NK_ADD_W, center->r, y_slot, loop_slot, &mask, &cnt) &&
                    cnt == 4 && mask == 0xFu) {
                    const int saved = b->next_reg;
                    const uint16_t end_r = compile_expr(b, each_s->a, -1);
                    Vec2Stencil5Desc *d = vm_alloc(sizeof *d);
                    d->dst = dst; d->src = center->r; d->y_reg = (uint16_t)y_slot;
                    d->sh = (uint32_t)(rhs->b->k & 63u); d->act = body->act; d->up = each_s->up;
                    d->shr_signed = (rhs->kind == NK_SHR_L);
                    emit(b, (VmOp){.op = OP_VEC2_STENCIL5_I64, .src1 = end_r, .u.ptr = d});
                    b->next_reg = saved;
                    return 1;
                }
            }
        }
    }

    // 0e. Ring-wrapped 1D vector waves (custom rings lo ..< hi, pow2 & Barrett non-pow2):
    //     each x < N { dst_ring[x] (+|-|^)= src[x] | inv_val }
    if (body->kind == SK_ACT && body->r->own && body->r->dims == 1 && !body->r->whole &&
        (body->r->bytes == 1 || body->r->bytes == 2 || body->r->bytes == 4) &&
        body->r->m > 0 && body->r->m <= (unsigned __int128)INT32_MAX &&
        body->r->lo >= INT32_MIN && body->r->lo <= INT32_MAX &&
        (body->act == ADD || body->act == SUB || body->act == FLIP) &&
        is_var_slot(body->ix[0], loop_slot)) {
        Reg *dst = body->r;
        const Node *rhs = body->a;
        const int64_t m64 = (int64_t)(uint64_t)dst->m;
        const int is_pow2 = (m64 > 0 && !(m64 & (m64 - 1)));
        const uint64_t mu = (m64 >= 2 && !is_pow2) ? (uint64_t)((((unsigned __int128)1 << 64) - 1u) / (uint64_t)m64) : 0;
        if (rhs->kind == NK_LAID1 && rhs->r != dst && reg_readable_flat(rhs->r) && rhs->r->dims == 1 &&
            is_var_slot(rhs->ix[0], loop_slot)) {
            const int saved = b->next_reg;
            const uint16_t end_r = compile_expr(b, each_s->a, -1);
            VecRingDesc *d = vm_alloc(sizeof *d);
            d->dst = dst; d->src = rhs->r; d->lo = dst->lo; d->m = m64;
            d->mu = mu; d->mask = (uint64_t)(m64 - 1); d->val_reg = 0;
            d->is_pow2 = is_pow2; d->act = body->act; d->up = each_s->up;
            emit(b, (VmOp){.op = OP_VEC_RING_RR, .src1 = end_r, .u.ptr = d});
            b->next_reg = saved;
            return 1;
        }
        if (is_pure(rhs) && !node_uses_slot(rhs, loop_slot)) {
            const int saved = b->next_reg;
            const uint16_t end_r = compile_expr(b, each_s->a, -1);
            const uint16_t val_r = compile_expr(b, rhs, -1);
            VecRingDesc *d = vm_alloc(sizeof *d);
            d->dst = dst; d->src = NULL; d->lo = dst->lo; d->m = m64;
            d->mu = mu; d->mask = (uint64_t)(m64 - 1); d->val_reg = val_r;
            d->is_pow2 = is_pow2; d->act = body->act; d->up = each_s->up;
            emit(b, (VmOp){.op = OP_VEC_RING_CONST, .src1 = end_r, .u.ptr = d});
            b->next_reg = saved;
            return 1;
        }
    }

    if (body->kind != SK_ACT1) return try_compile_vec_arx(b, each_s, body);
    Reg *dst = body->r;
    if (!dst->own || dst->dims != 1 || !dst->whole || (dst->bytes != 4 && dst->bytes != 8)) return try_compile_vec_arx(b, each_s, body);
    if (body->act != ADD && body->act != SUB && body->act != FLIP) return 0;
    const Node *rhs = body->a;

    // 0b. 8-word leaf-block nest reduction: each x < N { dst[inv_idx] (+|-|^)= src_nest[x] }
    if (rhs->kind == NK_NEST && rhs->r->origin == 0 && is_var_slot(rhs->ix[0], loop_slot) &&
        is_pure(body->ix[0]) && !node_uses_slot(body->ix[0], loop_slot)) {
        const int saved = b->next_reg;
        const uint16_t end_r = compile_expr(b, each_s->a, -1);
        const uint16_t idx_r = compile_expr(b, body->ix[0], -1);
        VecNestSumDesc *d = vm_alloc(sizeof *d);
        d->dst = dst; d->src = rhs->r; d->idx_reg = idx_r; d->act = body->act;
        emit(b, (VmOp){.op = OP_VEC_NEST_SUM, .src1 = end_r, .u.ptr = d});
        b->next_reg = saved;
        return 1;
    }

    // 0d. Vector register <- borrow wire: each x < N { dst[x] (+|-|^)= wire[x] }
    if (is_var_slot(body->ix[0], loop_slot) && rhs->kind == NK_WIRE &&
        (rhs->r->bytes == 4 || rhs->r->bytes == 8) && is_var_slot(rhs->ix[0], loop_slot)) {
        const int saved = b->next_reg;
        const uint16_t end_r = compile_expr(b, each_s->a, -1);
        VecWireRRDesc *d = vm_alloc(sizeof *d);
        d->dst = dst; d->src = rhs->r; d->dst_wire = -1; d->src_wire = rhs->wire; d->act = body->act; d->up = each_s->up;
        emit(b, (VmOp){.op = OP_VEC_WIRE_RR, .src1 = end_r, .u.ptr = d});
        b->next_reg = saved;
        return 1;
    }

    // 1. Loop-invariant ternary unswitching: dst[x] op= (cond ? e_t : e_f)
    if (is_var_slot(body->ix[0], loop_slot) && rhs->kind == NK_IF && is_pure(rhs->a) && !node_uses_slot(rhs->a, loop_slot)) {
        const int saved = b->next_reg;
        const uint16_t cond = compile_expr(b, rhs->a, -1);
        const size_t jz = emit(b, (VmOp){.op = OP_JZ, .src1 = cond});
        b->next_reg = saved;
        Step s_t = *body; s_t.a = rhs->b;
        Step e_t = *each_s; const Step *bt[1] = {&s_t}; e_t.s = bt;
        compile_step(b, &e_t);
        const size_t jend = emit(b, (VmOp){.op = OP_JMP});
        patch_jmp(b, jz, b->len);
        b->next_reg = saved;
        if (counted(rhs->c) && rhs->c->k == 0) {
            const uint16_t end_r = compile_expr(b, each_s->a, -1);
            emit(b, (VmOp){.op = OP_CHECK_BOUND, .src1 = end_r, .aux = (uint8_t)each_s->up, .u.reg = dst});
        } else {
            Step s_f = *body; s_f.a = rhs->c;
            Step e_f = *each_s; const Step *bf[1] = {&s_f}; e_f.s = bf;
            compile_step(b, &e_f);
        }
        patch_jmp(b, jend, b->len);
        b->next_reg = saved;
        return 1;
    }

    // 2. Vector register-to-register: each x < N { dst[x] (+|-|^)= src[x] }
    if (is_var_slot(body->ix[0], loop_slot) && rhs->kind == NK_LAID1 && rhs->r != dst &&
        is_var_slot(rhs->ix[0], loop_slot) && reg_readable_flat(rhs->r) && rhs->r->dims == 1 &&
        (rhs->r->bytes == 4 || rhs->r->bytes == 8)) {
        const int saved = b->next_reg;
        const uint16_t end_r = compile_expr(b, each_s->a, -1);
        VecRRDesc *d = vm_alloc(sizeof *d);
        d->dst = dst; d->src = rhs->r; d->act = body->act; d->up = each_s->up;
        emit(b, (VmOp){.op = OP_VEC_RR, .src1 = end_r, .u.ptr = d});
        b->next_reg = saved;
        return 1;
    }

    // 2b. Vector constant / loop-invariant fill-update: each x < N { dst[x] (+|-|^)= inv_val }
    if (is_var_slot(body->ix[0], loop_slot) && is_pure(rhs) && !node_uses_slot(rhs, loop_slot)) {
        const int saved = b->next_reg;
        const uint16_t end_r = compile_expr(b, each_s->a, -1);
        const uint16_t val_r = compile_expr(b, rhs, -1);
        VecConstDesc *d = vm_alloc(sizeof *d);
        d->dst = dst; d->val_reg = val_r; d->act = body->act; d->up = each_s->up;
        emit(b, (VmOp){.op = OP_VEC_CONST, .src1 = end_r, .u.ptr = d});
        b->next_reg = saved;
        return 1;
    }

    // 2c. Vectorized exact-word wave opcodes (ARCH-9):
    //     each x < N { dst[x] (+|-|^)= exact_fn(src[x]) | exact_fn(a, b) | exact_fn(a, b, c) }
    if (is_var_slot(body->ix[0], loop_slot) && rhs->exact_op > 0 &&
        (rhs->kind == NK_WORD1 || rhs->kind == NK_WORD2 || rhs->kind == NK_WORD3)) {
        const int arity = rhs->kind == NK_WORD1 ? 1 : rhs->kind == NK_WORD2 ? 2 : 3;
        const Node *args[3] = {rhs->a, rhs->b, rhs->c};
        Reg *srcs[3] = {NULL, NULL, NULL};
        int ok = 1, any_vec = 0;
        for (int k = 0; k < arity; k++) {
            const Node *ak = args[k];
            if (ak->kind == NK_LAID1 && ak->r != dst && reg_readable_flat(ak->r) && ak->r->dims == 1 &&
                is_var_slot(ak->ix[0], loop_slot)) {
                srcs[k] = ak->r;
                any_vec = 1;
            } else if (is_pure(ak) && !node_uses_slot(ak, loop_slot)) {
                srcs[k] = NULL;
            } else {
                ok = 0;
                break;
            }
        }
        if (ok && any_vec) {
            const int saved = b->next_reg;
            const uint16_t end_r = compile_expr(b, each_s->a, -1);
            VecExactDesc *d = vm_alloc(sizeof *d);
            d->dst = dst; d->ex_op = (uint8_t)rhs->exact_op; d->arity = (uint8_t)arity;
            d->act = (uint8_t)body->act; d->up = (uint8_t)each_s->up;
            for (int k = 0; k < 3; k++) {
                d->src[k] = srcs[k];
                d->inv[k] = (k < arity && !srcs[k]) ? compile_expr(b, args[k], -1) : 0;
            }
            const uint8_t op = arity == 1 ? OP_VEC_EXACT1 : arity == 2 ? OP_VEC_EXACT2 : OP_VEC_EXACT3;
            emit(b, (VmOp){.op = op, .src1 = end_r, .u.ptr = d});
            b->next_reg = saved;
            return 1;
        }
    }

    // 3. Vector affine-mask-or-shift: each x < N { dst[x] (+|-|^)= (((x*A+B)&M1)|C)<<sh & M2 }
    VecLcgDesc lcg;
    if (is_var_slot(body->ix[0], loop_slot) && match_lcg_rhs(rhs, loop_slot, &lcg)) {
        const int saved = b->next_reg;
        const uint16_t end_r = compile_expr(b, each_s->a, -1);
        VecLcgDesc *d = vm_alloc(sizeof *d);
        *d = lcg; d->dst = dst; d->act = body->act; d->up = each_s->up;
        emit(b, (VmOp){.op = OP_VEC_LCG, .src1 = end_r, .u.ptr = d});
        b->next_reg = saved;
        return 1;
    }

    // 4. Vector 3-point i32 stencil: each x < N { dst[x+1] (+|-)= (src[x] - 2*src[x+1] + src[x+2]) >> sh }
    if (dst->bytes == 4 && dst->sign && (body->act == ADD || body->act == SUB) &&
        is_var_plus_k(body->ix[0], loop_slot, 1) &&
        rhs->kind == NK_SHR_I && counted(rhs->b) &&
        rhs->a->kind == NK_ADD_I && rhs->a->a->kind == NK_SUB_I &&
        rhs->a->a->a->kind == NK_LAID1) {
        Reg *src = rhs->a->a->a->r;
        const Node *mid = rhs->a->a->b;
        const Node *hi = rhs->a->b;
        if (src != dst && reg_readable_flat(src) && src->dims == 1 && src->bytes == 4 && src->sign &&
            is_laid1_at(rhs->a->a->a, src, loop_slot, 0) &&
            is_laid1_at(hi, src, loop_slot, 2) &&
            mid->kind == NK_MUL_I &&
            ((counted(mid->a) && mid->a->k == 2 && is_laid1_at(mid->b, src, loop_slot, 1)) ||
             (counted(mid->b) && mid->b->k == 2 && is_laid1_at(mid->a, src, loop_slot, 1)))) {
            const int saved = b->next_reg;
            const uint16_t end_r = compile_expr(b, each_s->a, -1);
            VecStencil3Desc *d = vm_alloc(sizeof *d);
            d->dst = dst; d->src = src; d->sh = (uint32_t)(rhs->b->k & 31u); d->act = body->act; d->up = each_s->up;
            emit(b, (VmOp){.op = OP_VEC_STENCIL3_I32, .src1 = end_r, .u.ptr = d});
            b->next_reg = saved;
            return 1;
        }
    }
    if (try_compile_vec_arx(b, each_s, body)) return 1;
    return 0;
}

static void compile_step(Builder *b, const Step *s);

static void compile_each_scalar(Builder *b, const Step *s, uint16_t end_in) {
    if (s->up) {
        const uint16_t end_hold = alloc_reg(b);
        const size_t init = emit(b, (VmOp){.op = OP_FOR_UP_INIT, .dst = (uint16_t)s->slot, .src1 = end_in, .src2 = end_hold});
        const size_t body_start = b->len;
        const int loop_saved = b->next_reg;
        compile_step(b, s->s[0]);
        b->next_reg = loop_saved;
        const size_t nxt = emit(b, (VmOp){.op = OP_FOR_UP_NEXT, .dst = (uint16_t)s->slot, .src2 = end_hold});
        patch_jmp(b, nxt, body_start);
        patch_jmp(b, init, b->len);
    } else {
        const size_t init = emit(b, (VmOp){.op = OP_FOR_DN_INIT, .dst = (uint16_t)s->slot, .src1 = end_in});
        const size_t body_start = b->len;
        const int loop_saved = b->next_reg;
        compile_step(b, s->s[0]);
        b->next_reg = loop_saved;
        const size_t nxt = emit(b, (VmOp){.op = OP_FOR_DN_NEXT, .dst = (uint16_t)s->slot});
        patch_jmp(b, nxt, body_start);
        patch_jmp(b, init, b->len);
    }
}

static void compile_step(Builder *b, const Step *s) {
    const int saved = b->next_reg;
    switch (s->kind) {
    case SK_SKIP: break;
    case SK_SEQ:
        for (int i = 0; i < s->n; i++) { b->next_reg = saved; compile_step(b, s->s[i]); }
        break;
    case SK_ACT1: {
        const uint16_t ix = compile_expr(b, s->ix[0], -1);
        const uint16_t val = s->act == TURN ? 0 : compile_expr(b, s->a, -1);
        const Reg *r = s->r;
        uint8_t op = OP_ACT1_GEN;
        if (r->bytes == 4 && s->act != TURN)
            op = s->act == ADD ? OP_ACT1_ADD_32 : s->act == SUB ? OP_ACT1_SUB_32 : OP_ACT1_FLIP_32;
        else if (r->bytes == 8 && s->act != TURN)
            op = s->act == ADD ? OP_ACT1_ADD_64 : s->act == SUB ? OP_ACT1_SUB_64 : OP_ACT1_FLIP_64;
        emit(b, (VmOp){.op = op, .aux = (uint8_t)s->act, .src1 = ix, .src2 = val, .u.reg = s->r});
        break;
    }
    case SK_ACT: {
        if (s->r->own && s->r->dims == 2 && s->r->whole && (s->r->bytes == 4 || s->r->bytes == 8)) {
            const uint16_t i0 = compile_expr(b, s->ix[0], -1);
            if (counted(s->ix[1]) && s->ix[1]->k < s->r->dim[1] && s->ix[1]->k <= 65535u) {
                const uint16_t val = s->act == TURN ? 0 : compile_expr(b, s->a, -1);
                emit(b, (VmOp){.op = s->r->bytes == 4 ? OP_ACT2_I32K : OP_ACT2_64K, .aux = (uint8_t)s->act, .dst = val, .src1 = i0, .src2 = (uint16_t)s->ix[1]->k, .u.reg = s->r});
            } else {
                const uint16_t i1 = compile_expr(b, s->ix[1], -1);
                const uint16_t val = s->act == TURN ? 0 : compile_expr(b, s->a, -1);
                emit(b, (VmOp){.op = s->r->bytes == 4 ? OP_ACT2_I32 : OP_ACT2_64, .aux = (uint8_t)s->act, .dst = val, .src1 = i0, .src2 = i1, .u.reg = s->r});
            }
        } else if (s->r->nest && s->r->whole) {
            const uint16_t ix = compile_expr(b, s->ix[0], -1);
            const uint16_t val = s->act == TURN ? 0 : compile_expr(b, s->a, -1);
            emit(b, (VmOp){.op = OP_ACT_NEST, .aux = (uint8_t)s->act, .src1 = ix, .src2 = val, .u.reg = s->r});
        } else if (s->r->lent && s->r->whole && (s->r->bytes == 4 || s->r->bytes == 8) && s->act != TURN) {
            if (counted(s->ix[0]) && s->ix[0]->k <= 65535u) {
                const uint16_t val = compile_expr(b, s->a, -1);
                emit(b, (VmOp){.op = s->r->bytes == 4 ? OP_ACT_WIRE_32K : OP_ACT_WIRE_64K,
                               .aux = (uint8_t)(((unsigned)s->wire << 2) | (unsigned)s->act),
                               .src1 = (uint16_t)s->ix[0]->k, .src2 = val, .u.reg = s->r});
            } else {
                const uint16_t ix = compile_expr(b, s->ix[0], -1);
                const uint16_t val = compile_expr(b, s->a, -1);
                emit(b, (VmOp){.op = s->r->bytes == 4 ? OP_ACT_WIRE_32 : OP_ACT_WIRE_64,
                               .aux = (uint8_t)(((unsigned)s->wire << 2) | (unsigned)s->act),
                               .src1 = ix, .src2 = val, .u.reg = s->r});
            }
        } else {
            ActGenDesc *d = vm_alloc(sizeof *d);
            compile_place(b, s->r, s->ix, s->wire, s->wires, &d->p);
            d->act = s->act;
            d->val_reg = s->act == TURN ? 0 : compile_expr(b, s->a, -1);
            emit(b, (VmOp){.op = OP_ACT_GEN, .u.ptr = d});
        }
        break;
    }
    case SK_SWAP: {
        SwapDesc *d = vm_alloc(sizeof *d);
        compile_place(b, s->r, s->ix, s->wire, s->wires, &d->a);
        compile_place(b, s->q, s->jx, s->wire2, s->wires2, &d->b);
        emit(b, (VmOp){.op = OP_SWAP, .u.ptr = d});
        break;
    }
    case SK_TRADE: {
        if (counted(s->a) && counted(s->b) && (int64_t)s->a->k > 0 && (int64_t)s->b->k > 0 &&
            s->r->own && s->q->own && s->r->dims == s->q->dims && (s->r->dims == 1 || s->r->dims == 2)) {
            TradeConstDesc *d = vm_alloc(sizeof *d);
            d->r = s->r; d->q = s->q;
            d->m = (int64_t)s->a->k; d->n = (int64_t)s->b->k;
            init_div_const(d->m, &d->mu_m, &d->shift_m);
            init_div_const(d->n, &d->mu_n, &d->shift_n);
            d->rx0 = compile_expr(b, s->ix[0], -1);
            if (s->r->dims == 2) d->rx1 = compile_expr(b, s->ix[1], -1);
            d->qx0 = compile_expr(b, s->jx[0], -1);
            if (s->q->dims == 2) d->qx1 = compile_expr(b, s->jx[1], -1);
            emit(b, (VmOp){.op = s->r->dims == 1 ? OP_TRADE_1D_CONST : OP_TRADE_2D_CONST, .u.ptr = d});
        } else {
            TradeGenDesc *d = vm_alloc(sizeof *d);
            d->m_reg = compile_expr(b, s->a, -1);
            d->n_reg = compile_expr(b, s->b, -1);
            compile_place(b, s->r, s->ix, s->wire, s->wires, &d->a);
            compile_place(b, s->q, s->jx, s->wire2, s->wires2, &d->b);
            emit(b, (VmOp){.op = OP_TRADE_GEN, .u.ptr = d});
        }
        break;
    }
    case SK_WHEN: {
        size_t jlist[16];
        const int nj = compile_jump_if_false(b, s->a, jlist, 16);
        b->next_reg = saved;
        compile_step(b, s->s[0]);
        for (int ji = 0; ji < nj; ji++) patch_jmp(b, jlist[ji], b->len);
        break;
    }
    case SK_LET: {
        compile_expr_into(b, s->a, (uint16_t)s->slot);
        b->next_reg = saved;
        compile_step(b, s->s[0]);
        break;
    }
    case SK_EACH: {
        if (try_compile_vec_each(b, s, s->s[0])) break;
        const uint16_t end_in = compile_expr(b, s->a, -1);
        compile_each_scalar(b, s, end_in);
        break;
    }
    case SK_ONCE: {
        OnceDesc *d = vm_alloc(sizeof *d);
        compile_place(b, s->r, s->ix, s->wire, s->wires, &d->p);
        d->now_reg = compile_expr(b, s->b, -1);
        d->is_reg = alloc_reg(b);
        d->z = s->z; d->tz = s->tz;
        const int hold_reg = b->next_reg;
        if (s->out) {
            const size_t chk = emit(b, (VmOp){.op = OP_ONCE_OUT_CHK, .u.ptr = d});
            size_t jlist[16];
            const int nj = compile_jump_if_false(b, s->a, jlist, 16);
            emit(b, (VmOp){.op = OP_ONCE_SET, .aux = 1, .u.ptr = d});
            b->next_reg = hold_reg;
            compile_step(b, s->s[0]);
            d->jump_off = (int64_t)b->len - (int64_t)(chk + 1);
            for (int ji = 0; ji < nj; ji++) patch_jmp(b, jlist[ji], b->len);
        } else {
            const size_t chk = emit(b, (VmOp){.op = OP_ONCE_IN_CHK, .u.ptr = d});
            compile_step(b, s->s[0]);
            b->next_reg = hold_reg;
            OnceDesc *d2 = vm_alloc(sizeof *d2);
            compile_place(b, s->r, s->ix, s->wire, s->wires, &d2->p);
            d2->z = s->z; d2->tz = s->tz;
            emit(b, (VmOp){.op = OP_ONCE_SET, .aux = 0, .u.ptr = d2});
            const uint16_t cond1 = compile_expr(b, s->a, -1);
            emit(b, (VmOp){.op = OP_ASK_NZ, .src1 = cond1});
            const size_t jend = emit(b, (VmOp){.op = OP_JMP});
            d->jump_off = (int64_t)b->len - (int64_t)(chk + 1);
            b->next_reg = hold_reg;
            const size_t echk = emit(b, (VmOp){.op = OP_ONCE_IN_ELSE, .u.ptr = d});
            const uint16_t cond2 = compile_expr(b, s->a, -1);
            emit(b, (VmOp){.op = OP_ASK_Z, .src1 = cond2});
            const size_t jend2 = emit(b, (VmOp){.op = OP_JMP});
            d->else_jump_off = (int64_t)b->len - (int64_t)(echk + 1);
            emit(b, (VmOp){.op = OP_ASK_TRUE});
            patch_jmp(b, jend, b->len);
            patch_jmp(b, jend2, b->len);
        }
        break;
    }
    case SK_LEND: {
        emit(b, (VmOp){.op = OP_LEND_PUSH, .aux = (uint8_t)s->wire, .u.imm = (uint64_t)(uint32_t)s->wires});
        compile_step(b, s->s[0]);
        emit(b, (VmOp){.op = OP_LEND_POP, .aux = (uint8_t)s->wire, .src1 = (uint16_t)s->strung});
        break;
    }
    }
    b->next_reg = saved;
}

static uint64_t ao_r44_peephole_eliminated = 0;

static int ao_r44_is_act1_op(uint8_t op) {
    return op == OP_ACT1_ADD_32 || op == OP_ACT1_SUB_32 || op == OP_ACT1_FLIP_32 ||
           op == OP_ACT1_ADD_64 || op == OP_ACT1_SUB_64 || op == OP_ACT1_FLIP_64;
}

static int ao_r44_act1_cancel(const VmOp *a, const VmOp *b) {
    if (!ao_r44_is_act1_op(a->op) || !ao_r44_is_act1_op(b->op)) return 0;
    if (a->u.reg != b->u.reg || a->src1 != b->src1 || a->src2 != b->src2) return 0;
    if ((a->op == OP_ACT1_ADD_32 && b->op == OP_ACT1_SUB_32) ||
        (a->op == OP_ACT1_SUB_32 && b->op == OP_ACT1_ADD_32) ||
        (a->op == OP_ACT1_FLIP_32 && b->op == OP_ACT1_FLIP_32) ||
        (a->op == OP_ACT1_ADD_64 && b->op == OP_ACT1_SUB_64) ||
        (a->op == OP_ACT1_SUB_64 && b->op == OP_ACT1_ADD_64) ||
        (a->op == OP_ACT1_FLIP_64 && b->op == OP_ACT1_FLIP_64)) return 1;
    return 0;
}

static int ao_r44_is_zero_id_imm(const VmOp *o) {
    if (o->dst != o->src1 || o->u.imm != 0) return 0;
    /* Only full 64-bit ops are true identities with imm == 0;
     * 32-bit *_IK / *_UK ops narrow via I()/U() and modify upper 32 bits! */
    switch (o->op) {
    case OP_ADD_WK:
    case OP_SUB_WK:
    case OP_BXOR_K: case OP_BOR_K:
    case OP_SHL_WK:
    case OP_SHR_LK: case OP_SHR_WK:
        return 1;
    default:
        return 0;
    }
}

static int ao_r44_has_rel_jmp(uint8_t op) {
    switch (op) {
    case OP_JMP: case OP_JZ: case OP_JNZ:
    case OP_JLE_SK: case OP_JLT_SK: case OP_JGE_SK: case OP_JGT_SK:
    case OP_JNE_K: case OP_JEQ_K:
    case OP_FOR_UP_INIT: case OP_FOR_UP_NEXT:
    case OP_FOR_DN_INIT: case OP_FOR_DN_NEXT:
        return 1;
    default:
        return 0;
    }
}

/* R44 Verified EqSat Peephole Pass on flat VmProg (jump-safe & bounds-safe) */
static size_t ao_r44_peephole_vmprog(VmOp *ops, size_t len) {
    if (len < 2u || len > 65536u) return len;
    uint8_t *is_tgt = calloc(len + 1u, 1u);
    uint8_t *dead = calloc(len, 1u);
    size_t *remap = malloc((len + 1u) * sizeof *remap);
    if (!is_tgt || !dead || !remap) {
        free(is_tgt); free(dead); free(remap);
        return len;
    }

    /* Mark every incoming branch target so redex cancellation never crosses a BB boundary */
    for (size_t i = 0; i < len; i++) {
        const VmOp *o = &ops[i];
        if (ao_r44_has_rel_jmp(o->op)) {
            int64_t t = (int64_t)(i + 1u) + o->u.simm;
            if (t >= 0 && (size_t)t <= len) is_tgt[(size_t)t] = 1u;
        } else if (o->op == OP_ONCE_OUT_CHK || o->op == OP_ONCE_IN_CHK) {
            const OnceDesc *d = o->u.ptr;
            int64_t t = (int64_t)(i + 1u) + d->jump_off;
            if (t >= 0 && (size_t)t <= len) is_tgt[(size_t)t] = 1u;
        } else if (o->op == OP_ONCE_IN_ELSE) {
            const OnceDesc *d = o->u.ptr;
            int64_t t = (int64_t)(i + 1u) + d->else_jump_off;
            if (t >= 0 && (size_t)t <= len) is_tgt[(size_t)t] = 1u;
        }
    }

    int changed = 1;
    while (changed) {
        changed = 0;
        size_t prev = (size_t)-1;
        for (size_t i = 0; i < len; i++) {
            /* MUST reset prev at jump targets BEFORE skipping dead[i],
             * otherwise Pass 2+ can fuse/cancel ops across a dead jump target! */
            if (is_tgt[i]) prev = (size_t)-1;
            if (dead[i]) continue;
            VmOp *cur = &ops[i];
            if (cur->op == OP_HALT) { prev = (size_t)-1; continue; }

            /* 1. Single-op algebraic identities (zero bounds/side effects) */
            if ((cur->op == OP_MOV && cur->dst == cur->src1) || ao_r44_is_zero_id_imm(cur)) {
                dead[i] = 1u;
                changed = 1;
                continue;
            }

            /* 2. Adjacent intra-block reversible cancellations & additive fusion */
            if (prev != (size_t)-1 && !is_tgt[i]) {
                VmOp *p = &ops[prev];
                if (p->op == OP_BXOR_K && cur->op == OP_BXOR_K &&
                    p->dst == p->src1 && cur->dst == cur->src1 &&
                    p->dst == cur->dst && p->u.imm == cur->u.imm) {
                    dead[prev] = 1u; dead[i] = 1u;
                    prev = (size_t)-1; changed = 1; continue;
                }
                if (((p->op == OP_NEG_W && cur->op == OP_NEG_W) ||
                     (p->op == OP_INV_W && cur->op == OP_INV_W)) &&
                    p->dst == p->src1 && cur->dst == cur->src1 && p->dst == cur->dst) {
                    dead[prev] = 1u; dead[i] = 1u;
                    prev = (size_t)-1; changed = 1; continue;
                }
                if (p->op == OP_ADD_WK && cur->op == OP_ADD_WK &&
                    p->dst == p->src1 && cur->dst == cur->src1 && p->dst == cur->dst) {
                    p->u.imm += cur->u.imm;
                    dead[i] = 1u;
                    if (p->u.imm == 0) { dead[prev] = 1u; prev = (size_t)-1; }
                    changed = 1; continue;
                }
                /* Bounds-safe reversible ACT1 cancellation when index is proven in-bounds
                 * by an earlier MOVK in the same straight-line block with imm < r->dim[0] */
                if (ao_r44_act1_cancel(p, cur) && !is_tgt[prev]) {
                    const Reg *r = p->u.reg;
                    if (r && r->own && r->whole && r->dims == 1) {
                        int safe_ix = 0;
                        for (size_t k = prev; k > 0; ) {
                            k--;
                            if (is_tgt[k]) break;
                            if (dead[k]) continue;
                            const VmOp *q = &ops[k];
                            if (q->op == OP_MOVK && q->dst == p->src1) {
                                if (q->u.imm < r->dim[0]) safe_ix = 1;
                                break;
                            }
                            if (ao_r44_has_rel_jmp(q->op) ||
                                q->op == OP_ONCE_OUT_CHK || q->op == OP_ONCE_IN_CHK ||
                                q->op == OP_ONCE_IN_ELSE || q->op == OP_HALT) break;
                            if (q->op == OP_LEND_PUSH || q->op == OP_LEND_POP) break;
                            if (q->dst == p->src1) break;
                        }
                        if (safe_ix) {
                            dead[prev] = 1u; dead[i] = 1u;
                            prev = (size_t)-1; changed = 1; continue;
                        }
                    }
                }
            }
            prev = i;
        }
    }

    size_t nlen = 0;
    for (size_t i = 0; i < len; i++) {
        remap[i] = nlen;
        if (!dead[i]) nlen++;
    }
    remap[len] = nlen;

    if (nlen < len) {
        ao_r44_peephole_eliminated += (uint64_t)(len - nlen);
        /* Remap all jump offsets before compacting */
        for (size_t i = 0; i < len; i++) {
            if (dead[i]) continue;
            VmOp *o = &ops[i];
            size_t ni = remap[i];
            if (ao_r44_has_rel_jmp(o->op)) {
                int64_t old_t = (int64_t)(i + 1u) + o->u.simm;
                if (old_t >= 0 && (size_t)old_t <= len) {
                    o->u.simm = (int64_t)remap[(size_t)old_t] - (int64_t)(ni + 1u);
                }
            } else if (o->op == OP_ONCE_OUT_CHK || o->op == OP_ONCE_IN_CHK) {
                OnceDesc *d = o->u.ptr;
                int64_t old_t = (int64_t)(i + 1u) + d->jump_off;
                if (old_t >= 0 && (size_t)old_t <= len) {
                    d->jump_off = (int64_t)remap[(size_t)old_t] - (int64_t)(ni + 1u);
                }
            } else if (o->op == OP_ONCE_IN_ELSE) {
                OnceDesc *d = o->u.ptr;
                int64_t old_t = (int64_t)(i + 1u) + d->else_jump_off;
                if (old_t >= 0 && (size_t)old_t <= len) {
                    d->else_jump_off = (int64_t)remap[(size_t)old_t] - (int64_t)(ni + 1u);
                }
            }
        }
        size_t w = 0;
        for (size_t i = 0; i < len; i++) {
            if (!dead[i]) ops[w++] = ops[i];
        }
    }

    free(is_tgt); free(dead); free(remap);
    return nlen;
}

static VmProg *compile_step_prog(const Step *root, int base_slots) {
    Builder b = {.next_reg = base_slots, .max_regs = base_slots};
    compile_step(&b, root);
    emit(&b, (VmOp){.op = OP_HALT});
    b.len = ao_r44_peephole_vmprog(b.ops, b.len);
    VmProg *p = vm_alloc(sizeof *p);
    p->ops = b.ops; p->len = b.len; p->max_regs = b.max_regs;
    return p;
}

static VmProg *compile_expr_prog(const Node *root, int base_slots) {
    Builder b = {.next_reg = base_slots, .max_regs = base_slots};
    const uint16_t res = compile_expr(&b, root, -1);
    emit(&b, (VmOp){.op = OP_HALT, .dst = res});
    b.len = ao_r44_peephole_vmprog(b.ops, b.len);
    VmProg *p = vm_alloc(sizeof *p);
    p->ops = b.ops; p->len = b.len; p->max_regs = b.max_regs;
    return p;
}

// ---------------------------------------------------------------- VM place helpers & execution loop

typedef struct { Reg *r; size_t idx; uint64_t *w; BorrowFrame *bframe; int is_own; } VmPlace;

static GN_NOINLINE void vm_borrow_grow(size_t need_cap) {
    size_t ncap = M.borrow_cap ? M.borrow_cap * 2u : 4096u;
    while (ncap < need_cap) {
        if (ncap > SIZE_MAX / 2u) stop("%s: borrow scratch overflow", M.law);
        ncap *= 2u;
    }
    if (ncap > SIZE_MAX / sizeof *M.borrow_pool) stop("%s: borrow scratch overflow", M.law);
    uint64_t *np = realloc(M.borrow_pool, ncap * sizeof *np);
    if (!np) stop("out of memory");
    memset(np + M.borrow_cap, 0, (ncap - M.borrow_cap) * sizeof *np);
    for (int k = 0; k < M.borrow_depth; k++) M.borrow_bases[k] = np + M.bframes[k].base;
    M.borrow_pool = np;
    M.borrow_cap = ncap;
}

static inline void vm_borrow_push(uint8_t depth, size_t len) {
    if (len > SIZE_MAX - M.borrow_top) stop("%s: borrow scratch overflow", M.law);
    const size_t need_cap = M.borrow_top + len;
    if (need_cap > M.borrow_cap) vm_borrow_grow(need_cap);
    BorrowFrame *f = &M.bframes[depth];
    f->base = M.borrow_top;
    f->len = len;
    f->dirty_lo = len;
    f->dirty_hi = 0;
    f->wrong_before = M.wrong;
    M.borrow_bases[depth] = M.borrow_pool + f->base;
    M.borrow_top = need_cap;
    M.borrow_depth = (int)depth + 1;
}

static inline void vm_borrow_pop(uint8_t depth, int strung) {
    BorrowFrame *f = &M.bframes[depth];
    uint64_t *p = M.borrow_pool + f->base;
    if (!strung) {
        M.asked += (uint64_t)f->len;
        for (size_t i = f->dirty_lo; i < f->dirty_hi; i++) {
            if (p[i] != 0) { M.wrong++; p[i] = 0; }
        }
    } else if (M.wrong != f->wrong_before && f->dirty_lo < f->dirty_hi) {
        memset(p + f->dirty_lo, 0, (f->dirty_hi - f->dirty_lo) * sizeof *p);
    }
    M.borrow_top = f->base;
    M.borrow_depth = (int)depth;
}

static inline void vm_borrow_touch(BorrowFrame *f, size_t i) {
    if (i < f->dirty_lo) f->dirty_lo = i;
    if (i + 1u > f->dirty_hi) f->dirty_hi = i + 1u;
}

static inline void vm_borrow_touch_range(BorrowFrame *f, size_t lo, size_t hi) {
    if (lo >= hi) return;
    if (lo < f->dirty_lo) f->dirty_lo = lo;
    if (hi > f->dirty_hi) f->dirty_hi = hi;
}

static inline VmPlace resolve_place(const PlaceDesc *pd, uint64_t *regs) {
    Reg *r = pd->r;
    VmPlace at = {r, 0, NULL, NULL, 0};
    if (r->lent) {
        BorrowFrame *f = &M.bframes[pd->wire];
        const uint64_t i = regs[pd->ix[0]];
        if (i >= f->len) past(r, i, f->len);
        at.w = M.borrow_bases[pd->wire] + i;
        at.bframe = f;
        at.idx = (size_t)i;
    } else if (r->nest) {
        at.w = glean_nest_put_direct(M.nest, r->key, regs[pd->ix[0]]);
    } else {
        uint64_t k = 0;
        for (int d = 0; d < pd->dims; d++) {
            const uint64_t i = regs[pd->ix[d]];
            if (i >= r->dim[d]) past(r, i, r->dim[d]);
            k = k * r->dim[d] + i;
        }
        at.idx = (size_t)k; at.is_own = 1;
    }
    return at;
}
static inline uint64_t vp_get(VmPlace at) { return at.is_own ? load_cell(at.r, at.idx) : fit(at.r, *at.w); }
static inline void vp_set(VmPlace at, uint64_t v) {
    if (at.r->shared) stop("%s: %s is shared and read-only", M.law, at.r->name);
    if (at.is_own) store_cell(at.r, at.idx, v);
    else { *at.w = fit(at.r, v); if (at.bframe) vm_borrow_touch(at.bframe, at.idx); }
}

static uint64_t vm_run(const VmProg *prog, uint64_t *regs);

static uint64_t vm_call_fn(const CallDesc *cd, const uint64_t *regs) {
    if (++M.call_depth > MAX_CALL_DEPTH) stop("%s: recursion is too deep", M.law);
    uint64_t frame_buf[64];
    VmFrameNode *heap_node = NULL;
    uint64_t *frame = frame_buf;
    if (cd->fn->prog->max_regs >= 64) {
        heap_node = need(sizeof *heap_node + sizeof *frame * (size_t)(cd->fn->prog->max_regs + 1));
        heap_node->prev = M.frames;
        M.frames = heap_node;
        frame = heap_node->regs;
    }
    for (uint16_t i = 0; i < cd->argc; i++) frame[i] = regs[cd->args[i]];
    const uint64_t res = vm_run(cd->fn->prog, frame);
    if (heap_node) { M.frames = heap_node->prev; free(heap_node); }
    M.call_depth--;
    return res;
}

static GN_NOINLINE void vm_exec_vec_rr(const VecRRDesc *d, int32_t end) {
    if (end <= 0) return;
    const uint64_t uend = (uint64_t)end;
    if (uend > d->dst->dim[0] || uend > d->src->dim[0]) {
        if (d->up) {
            const uint64_t lim = d->dst->dim[0] < d->src->dim[0] ? d->dst->dim[0] : d->src->dim[0];
            if (lim >= d->dst->dim[0]) past(d->dst, lim, d->dst->dim[0]);
            past(d->src, lim, d->src->dim[0]);
        } else {
            const uint64_t bad = uend - 1u;
            if (bad >= d->dst->dim[0]) past(d->dst, bad, d->dst->dim[0]);
            past(d->src, bad, d->src->dim[0]);
        }
    }
    if (d->dst->bytes == 4 && d->src->bytes == 4) {
        uint32_t *GLEAN_RESTRICT dp = (uint32_t *)d->dst->base_ptr;
        const uint32_t *GLEAN_RESTRICT sp = (const uint32_t *)d->src->base_ptr;
        if (d->act == ADD) for (int32_t i = 0; i < end; i++) dp[i] += sp[i];
        else if (d->act == SUB) for (int32_t i = 0; i < end; i++) dp[i] -= sp[i];
        else for (int32_t i = 0; i < end; i++) dp[i] ^= sp[i];
    } else if (d->dst->bytes == 8 && d->src->bytes == 8) {
        uint64_t *GLEAN_RESTRICT dp = (uint64_t *)d->dst->base_ptr;
        const uint64_t *GLEAN_RESTRICT sp = (const uint64_t *)d->src->base_ptr;
        if (d->act == ADD) for (int32_t i = 0; i < end; i++) dp[i] += sp[i];
        else if (d->act == SUB) for (int32_t i = 0; i < end; i++) dp[i] -= sp[i];
        else for (int32_t i = 0; i < end; i++) dp[i] ^= sp[i];
    } else if (d->dst->bytes == 8 && d->src->bytes == 4) {
        uint64_t *GLEAN_RESTRICT dp = (uint64_t *)d->dst->base_ptr;
        if (d->src->sign) {
            const int32_t *GLEAN_RESTRICT sp = (const int32_t *)d->src->base_ptr;
            if (d->act == ADD) for (int32_t i = 0; i < end; i++) dp[i] += (uint64_t)(int64_t)sp[i];
            else if (d->act == SUB) for (int32_t i = 0; i < end; i++) dp[i] -= (uint64_t)(int64_t)sp[i];
            else for (int32_t i = 0; i < end; i++) dp[i] ^= (uint64_t)(int64_t)sp[i];
        } else {
            const uint32_t *GLEAN_RESTRICT sp = (const uint32_t *)d->src->base_ptr;
            if (d->act == ADD) for (int32_t i = 0; i < end; i++) dp[i] += sp[i];
            else if (d->act == SUB) for (int32_t i = 0; i < end; i++) dp[i] -= sp[i];
            else for (int32_t i = 0; i < end; i++) dp[i] ^= sp[i];
        }
    } else {
        uint32_t *GLEAN_RESTRICT dp = (uint32_t *)d->dst->base_ptr;
        const uint64_t *GLEAN_RESTRICT sp = (const uint64_t *)d->src->base_ptr;
        if (d->act == ADD) for (int32_t i = 0; i < end; i++) dp[i] += (uint32_t)sp[i];
        else if (d->act == SUB) for (int32_t i = 0; i < end; i++) dp[i] -= (uint32_t)sp[i];
        else for (int32_t i = 0; i < end; i++) dp[i] ^= (uint32_t)sp[i];
    }
    mark_dirty_range(d->dst, 0, (size_t)end);
}

static GN_NOINLINE void vm_exec_vec_const(const VecConstDesc *d, int32_t end, uint64_t val) {
    if (end <= 0) return;
    if ((uint64_t)end > d->dst->dim[0]) past(d->dst, d->up ? d->dst->dim[0] : (uint64_t)(end - 1), d->dst->dim[0]);
    if ((val & d->dst->ones) == 0) return;
    if (d->dst->bytes == 4) {
        uint32_t *GLEAN_RESTRICT dp = (uint32_t *)d->dst->base_ptr;
        const uint32_t v = (uint32_t)val;
        if (d->act == ADD) for (int32_t i = 0; i < end; i++) dp[i] += v;
        else if (d->act == SUB) for (int32_t i = 0; i < end; i++) dp[i] -= v;
        else for (int32_t i = 0; i < end; i++) dp[i] ^= v;
    } else {
        uint64_t *GLEAN_RESTRICT dp = (uint64_t *)d->dst->base_ptr;
        if (d->act == ADD) for (int32_t i = 0; i < end; i++) dp[i] += val;
        else if (d->act == SUB) for (int32_t i = 0; i < end; i++) dp[i] -= val;
        else for (int32_t i = 0; i < end; i++) dp[i] ^= val;
    }
    mark_dirty_range(d->dst, 0, (size_t)end);
}

static GN_NOINLINE void vm_exec_vec_lcg(const VecLcgDesc *d, int32_t end, uint64_t sh_raw) {
    if (end <= 0) return;
    if ((uint64_t)end > d->dst->dim[0]) past(d->dst, d->up ? d->dst->dim[0] : (uint64_t)(end - 1), d->dst->dim[0]);
    const uint64_t A = d->A, B = d->B, M1 = d->M1, C = d->C, M2 = d->M2;
    const uint64_t sh = sh_raw & d->sh_mask;
    const int pure_affine = (M1 == UINT64_MAX && C == 0 && M2 == UINT64_MAX && sh == 0 && d->sh_kind == 0);
    if (d->dst->bytes == 4) {
        if (sh >= 32u) return;
        uint32_t *GLEAN_RESTRICT dp = (uint32_t *)d->dst->base_ptr;
        const uint32_t a32 = (uint32_t)A, b32 = (uint32_t)B, m1 = (uint32_t)M1, c32 = (uint32_t)C, m2 = (uint32_t)M2;
        const uint32_t sh32 = (uint32_t)sh;
        if (pure_affine) {
            uint32_t acc = b32;
            if (d->act == ADD) for (uint32_t i = 0; i < (uint32_t)end; i++, acc += a32) dp[i] += acc;
            else if (d->act == SUB) for (uint32_t i = 0; i < (uint32_t)end; i++, acc += a32) dp[i] -= acc;
            else for (uint32_t i = 0; i < (uint32_t)end; i++, acc += a32) dp[i] ^= acc;
        } else if (sh32 == 0u && m1 == UINT32_MAX && m2 == UINT32_MAX) {
            uint32_t acc = b32;
            if (d->act == ADD) for (uint32_t i = 0; i < (uint32_t)end; i++, acc += a32) dp[i] += acc | c32;
            else if (d->act == SUB) for (uint32_t i = 0; i < (uint32_t)end; i++, acc += a32) dp[i] -= acc | c32;
            else for (uint32_t i = 0; i < (uint32_t)end; i++, acc += a32) dp[i] ^= acc | c32;
        } else if (d->act == ADD) {
            for (uint32_t i = 0; i < (uint32_t)end; i++) dp[i] += (((((i * a32 + b32) & m1) | c32) << sh32) & m2);
        } else if (d->act == SUB) {
            for (uint32_t i = 0; i < (uint32_t)end; i++) dp[i] -= (((((i * a32 + b32) & m1) | c32) << sh32) & m2);
        } else {
            for (uint32_t i = 0; i < (uint32_t)end; i++) dp[i] ^= (((((i * a32 + b32) & m1) | c32) << sh32) & m2);
        }
    } else {
        uint64_t *GLEAN_RESTRICT dp = (uint64_t *)d->dst->base_ptr;
        if (pure_affine) {
            if (d->act == ADD) for (uint32_t i = 0; i < (uint32_t)end; i++) dp[i] += (uint64_t)i * A + B;
            else if (d->act == SUB) for (uint32_t i = 0; i < (uint32_t)end; i++) dp[i] -= (uint64_t)i * A + B;
            else for (uint32_t i = 0; i < (uint32_t)end; i++) dp[i] ^= (uint64_t)i * A + B;
        } else if (d->sh_kind == NK_SHL_I) {
            if (d->act == ADD) {
                for (uint32_t i = 0; i < (uint32_t)end; i++) dp[i] += I((uint32_t)((((uint64_t)i * A + B) & M1) | C) << sh) & M2;
            } else if (d->act == SUB) {
                for (uint32_t i = 0; i < (uint32_t)end; i++) dp[i] -= I((uint32_t)((((uint64_t)i * A + B) & M1) | C) << sh) & M2;
            } else {
                for (uint32_t i = 0; i < (uint32_t)end; i++) dp[i] ^= I((uint32_t)((((uint64_t)i * A + B) & M1) | C) << sh) & M2;
            }
        } else if (d->sh_kind == NK_SHL_U) {
            if (d->act == ADD) {
                for (uint32_t i = 0; i < (uint32_t)end; i++) dp[i] += U((uint32_t)((((uint64_t)i * A + B) & M1) | C) << sh) & M2;
            } else if (d->act == SUB) {
                for (uint32_t i = 0; i < (uint32_t)end; i++) dp[i] -= U((uint32_t)((((uint64_t)i * A + B) & M1) | C) << sh) & M2;
            } else {
                for (uint32_t i = 0; i < (uint32_t)end; i++) dp[i] ^= U((uint32_t)((((uint64_t)i * A + B) & M1) | C) << sh) & M2;
            }
        } else {
            if (d->act == ADD) {
                for (uint32_t i = 0; i < (uint32_t)end; i++) dp[i] += (((((uint64_t)i * A + B) & M1) | C) << sh) & M2;
            } else if (d->act == SUB) {
                for (uint32_t i = 0; i < (uint32_t)end; i++) dp[i] -= (((((uint64_t)i * A + B) & M1) | C) << sh) & M2;
            } else {
                for (uint32_t i = 0; i < (uint32_t)end; i++) dp[i] ^= (((((uint64_t)i * A + B) & M1) | C) << sh) & M2;
            }
        }
    }
    mark_dirty_range(d->dst, 0, (size_t)end);
}

static GN_NOINLINE void vm_exec_vec_stencil3_i32(const VecStencil3Desc *d, int32_t end) {
    if (end <= 0) return;
    if ((uint64_t)end + 1u > d->dst->dim[0]) past(d->dst, d->up ? d->dst->dim[0] : (uint64_t)end, d->dst->dim[0]);
    if ((uint64_t)end + 2u > d->src->dim[0]) past(d->src, d->up ? d->src->dim[0] : (uint64_t)end + 1u, d->src->dim[0]);
    int32_t *GLEAN_RESTRICT dp = (int32_t *)d->dst->base_ptr;
    const int32_t *GLEAN_RESTRICT sp = (const int32_t *)d->src->base_ptr;
    const uint32_t sh = d->sh;
    if (d->act == ADD) {
        for (int32_t i = 0; i < end; i++) {
            const int32_t lap = (int32_t)((uint32_t)sp[i] - 2u * (uint32_t)sp[i + 1] + (uint32_t)sp[i + 2]);
            dp[i + 1] = (int32_t)((uint32_t)dp[i + 1] + (uint32_t)(lap >> sh));
        }
    } else {
        for (int32_t i = 0; i < end; i++) {
            const int32_t lap = (int32_t)((uint32_t)sp[i] - 2u * (uint32_t)sp[i + 1] + (uint32_t)sp[i + 2]);
            dp[i + 1] = (int32_t)((uint32_t)dp[i + 1] - (uint32_t)(lap >> sh));
        }
    }
    mark_dirty_range(d->dst, 1, (size_t)end + 1u);
}

static GN_NOINLINE void vm_exec_vec_wire_rr(const VecWireRRDesc *d, int32_t end) {
    if (end <= 0) return;
    const uint64_t uend = (uint64_t)end;
    const uint64_t dlim = d->dst_wire >= 0 ? (uint64_t)M.bframes[d->dst_wire].len : d->dst->dim[0];
    const uint64_t slim = d->src_wire >= 0 ? (uint64_t)M.bframes[d->src_wire].len : d->src->dim[0];
    if (uend > dlim || uend > slim) {
        if (d->up) {
            const uint64_t lim = dlim < slim ? dlim : slim;
            if (lim >= dlim) past(d->dst, lim, dlim);
            past(d->src, lim, slim);
        } else {
            const uint64_t bad = uend - 1u;
            if (bad >= dlim) past(d->dst, bad, dlim);
            past(d->src, bad, slim);
        }
    }
    if (d->dst_wire >= 0) {
        uint64_t *GLEAN_RESTRICT dp = M.borrow_bases[d->dst_wire];
        if (d->src_wire >= 0) {
            const uint64_t *GLEAN_RESTRICT sp = M.borrow_bases[d->src_wire];
            if (d->dst->bytes == 8) {
                if (d->act == ADD) for (int32_t i = 0; i < end; i++) dp[i] += sp[i];
                else if (d->act == SUB) for (int32_t i = 0; i < end; i++) dp[i] -= sp[i];
                else for (int32_t i = 0; i < end; i++) dp[i] ^= sp[i];
            } else if (d->dst->sign) {
                if (d->act == ADD) for (int32_t i = 0; i < end; i++) dp[i] = (uint64_t)(int64_t)(int32_t)((uint32_t)dp[i] + (uint32_t)sp[i]);
                else if (d->act == SUB) for (int32_t i = 0; i < end; i++) dp[i] = (uint64_t)(int64_t)(int32_t)((uint32_t)dp[i] - (uint32_t)sp[i]);
                else for (int32_t i = 0; i < end; i++) dp[i] = (uint64_t)(int64_t)(int32_t)((uint32_t)dp[i] ^ (uint32_t)sp[i]);
            } else {
                if (d->act == ADD) for (int32_t i = 0; i < end; i++) dp[i] = (uint32_t)((uint32_t)dp[i] + (uint32_t)sp[i]);
                else if (d->act == SUB) for (int32_t i = 0; i < end; i++) dp[i] = (uint32_t)((uint32_t)dp[i] - (uint32_t)sp[i]);
                else for (int32_t i = 0; i < end; i++) dp[i] = (uint32_t)((uint32_t)dp[i] ^ (uint32_t)sp[i]);
            }
        } else if (d->src->bytes == 8) {
            const uint64_t *GLEAN_RESTRICT sp = (const uint64_t *)d->src->base_ptr;
            if (d->dst->bytes == 8) {
                if (d->act == ADD) for (int32_t i = 0; i < end; i++) dp[i] += sp[i];
                else if (d->act == SUB) for (int32_t i = 0; i < end; i++) dp[i] -= sp[i];
                else for (int32_t i = 0; i < end; i++) dp[i] ^= sp[i];
            } else if (d->dst->sign) {
                if (d->act == ADD) for (int32_t i = 0; i < end; i++) dp[i] = (uint64_t)(int64_t)(int32_t)((uint32_t)dp[i] + (uint32_t)sp[i]);
                else if (d->act == SUB) for (int32_t i = 0; i < end; i++) dp[i] = (uint64_t)(int64_t)(int32_t)((uint32_t)dp[i] - (uint32_t)sp[i]);
                else for (int32_t i = 0; i < end; i++) dp[i] = (uint64_t)(int64_t)(int32_t)((uint32_t)dp[i] ^ (uint32_t)sp[i]);
            } else {
                if (d->act == ADD) for (int32_t i = 0; i < end; i++) dp[i] = (uint32_t)((uint32_t)dp[i] + (uint32_t)sp[i]);
                else if (d->act == SUB) for (int32_t i = 0; i < end; i++) dp[i] = (uint32_t)((uint32_t)dp[i] - (uint32_t)sp[i]);
                else for (int32_t i = 0; i < end; i++) dp[i] = (uint32_t)((uint32_t)dp[i] ^ (uint32_t)sp[i]);
            }
        } else {
            if (d->dst->bytes == 8 && d->src->sign) {
                const int32_t *GLEAN_RESTRICT sp = (const int32_t *)d->src->base_ptr;
                if (d->act == ADD) for (int32_t i = 0; i < end; i++) dp[i] += (uint64_t)(int64_t)sp[i];
                else if (d->act == SUB) for (int32_t i = 0; i < end; i++) dp[i] -= (uint64_t)(int64_t)sp[i];
                else for (int32_t i = 0; i < end; i++) dp[i] ^= (uint64_t)(int64_t)sp[i];
            } else if (d->dst->bytes == 8) {
                const uint32_t *GLEAN_RESTRICT sp = (const uint32_t *)d->src->base_ptr;
                if (d->act == ADD) for (int32_t i = 0; i < end; i++) dp[i] += sp[i];
                else if (d->act == SUB) for (int32_t i = 0; i < end; i++) dp[i] -= sp[i];
                else for (int32_t i = 0; i < end; i++) dp[i] ^= sp[i];
            } else {
                const uint32_t *GLEAN_RESTRICT sp = (const uint32_t *)d->src->base_ptr;
                if (d->dst->sign) {
                    if (d->act == ADD) for (int32_t i = 0; i < end; i++) dp[i] = (uint64_t)(int64_t)(int32_t)((uint32_t)dp[i] + sp[i]);
                    else if (d->act == SUB) for (int32_t i = 0; i < end; i++) dp[i] = (uint64_t)(int64_t)(int32_t)((uint32_t)dp[i] - sp[i]);
                    else for (int32_t i = 0; i < end; i++) dp[i] = (uint64_t)(int64_t)(int32_t)((uint32_t)dp[i] ^ sp[i]);
                } else {
                    if (d->act == ADD) for (int32_t i = 0; i < end; i++) dp[i] = (uint32_t)((uint32_t)dp[i] + sp[i]);
                    else if (d->act == SUB) for (int32_t i = 0; i < end; i++) dp[i] = (uint32_t)((uint32_t)dp[i] - sp[i]);
                    else for (int32_t i = 0; i < end; i++) dp[i] = (uint32_t)((uint32_t)dp[i] ^ sp[i]);
                }
            }
        }
        vm_borrow_touch_range(&M.bframes[d->dst_wire], 0, (size_t)end);
    } else {
        const uint64_t *GLEAN_RESTRICT sp = M.borrow_bases[d->src_wire];
        if (d->dst->bytes == 8) {
            uint64_t *GLEAN_RESTRICT dp = (uint64_t *)d->dst->base_ptr;
            if (d->act == ADD) for (int32_t i = 0; i < end; i++) dp[i] += sp[i];
            else if (d->act == SUB) for (int32_t i = 0; i < end; i++) dp[i] -= sp[i];
            else for (int32_t i = 0; i < end; i++) dp[i] ^= sp[i];
        } else {
            uint32_t *GLEAN_RESTRICT dp = (uint32_t *)d->dst->base_ptr;
            if (d->act == ADD) for (int32_t i = 0; i < end; i++) dp[i] += (uint32_t)sp[i];
            else if (d->act == SUB) for (int32_t i = 0; i < end; i++) dp[i] -= (uint32_t)sp[i];
            else for (int32_t i = 0; i < end; i++) dp[i] ^= (uint32_t)sp[i];
        }
        mark_dirty_range(d->dst, 0, (size_t)end);
    }
}

static GN_NOINLINE void vm_exec_vec2_rr(const Vec2RRDesc *d, int32_t end, uint64_t dy, uint64_t sy) {
    if (end <= 0) return;
    const uint64_t uend = (uint64_t)end;
    if (dy >= d->dst->dim[0]) past(d->dst, dy, d->dst->dim[0]);
    if (sy >= d->src->dim[0]) past(d->src, sy, d->src->dim[0]);
    if (uend > d->dst->dim[1] || uend > d->src->dim[1]) {
        if (d->up) {
            const uint64_t lim = d->dst->dim[1] < d->src->dim[1] ? d->dst->dim[1] : d->src->dim[1];
            if (lim >= d->dst->dim[1]) past(d->dst, lim, d->dst->dim[1]);
            past(d->src, lim, d->src->dim[1]);
        } else {
            const uint64_t bad = uend - 1u;
            if (bad >= d->dst->dim[1]) past(d->dst, bad, d->dst->dim[1]);
            past(d->src, bad, d->src->dim[1]);
        }
    }
    const size_t doff = (size_t)(dy * d->dst->dim[1]);
    const size_t soff = (size_t)(sy * d->src->dim[1]);
    if (d->dst->bytes == 4 && d->src->bytes == 4) {
        uint32_t *GLEAN_RESTRICT dp = (uint32_t *)d->dst->base_ptr + doff;
        const uint32_t *GLEAN_RESTRICT sp = (const uint32_t *)d->src->base_ptr + soff;
        if (d->act == ADD) for (int32_t i = 0; i < end; i++) dp[i] += sp[i];
        else if (d->act == SUB) for (int32_t i = 0; i < end; i++) dp[i] -= sp[i];
        else for (int32_t i = 0; i < end; i++) dp[i] ^= sp[i];
    } else if (d->dst->bytes == 8 && d->src->bytes == 8) {
        uint64_t *GLEAN_RESTRICT dp = (uint64_t *)d->dst->base_ptr + doff;
        const uint64_t *GLEAN_RESTRICT sp = (const uint64_t *)d->src->base_ptr + soff;
        if (d->act == ADD) for (int32_t i = 0; i < end; i++) dp[i] += sp[i];
        else if (d->act == SUB) for (int32_t i = 0; i < end; i++) dp[i] -= sp[i];
        else for (int32_t i = 0; i < end; i++) dp[i] ^= sp[i];
    } else if (d->dst->bytes == 8 && d->src->bytes == 4) {
        uint64_t *GLEAN_RESTRICT dp = (uint64_t *)d->dst->base_ptr + doff;
        if (d->src->sign) {
            const int32_t *GLEAN_RESTRICT sp = (const int32_t *)d->src->base_ptr + soff;
            if (d->act == ADD) for (int32_t i = 0; i < end; i++) dp[i] += (uint64_t)(int64_t)sp[i];
            else if (d->act == SUB) for (int32_t i = 0; i < end; i++) dp[i] -= (uint64_t)(int64_t)sp[i];
            else for (int32_t i = 0; i < end; i++) dp[i] ^= (uint64_t)(int64_t)sp[i];
        } else {
            const uint32_t *GLEAN_RESTRICT sp = (const uint32_t *)d->src->base_ptr + soff;
            if (d->act == ADD) for (int32_t i = 0; i < end; i++) dp[i] += sp[i];
            else if (d->act == SUB) for (int32_t i = 0; i < end; i++) dp[i] -= sp[i];
            else for (int32_t i = 0; i < end; i++) dp[i] ^= sp[i];
        }
    } else {
        uint32_t *GLEAN_RESTRICT dp = (uint32_t *)d->dst->base_ptr + doff;
        const uint64_t *GLEAN_RESTRICT sp = (const uint64_t *)d->src->base_ptr + soff;
        if (d->act == ADD) for (int32_t i = 0; i < end; i++) dp[i] += (uint32_t)sp[i];
        else if (d->act == SUB) for (int32_t i = 0; i < end; i++) dp[i] -= (uint32_t)sp[i];
        else for (int32_t i = 0; i < end; i++) dp[i] ^= (uint32_t)sp[i];
    }
    mark_dirty_range(d->dst, doff, doff + (size_t)end);
}

static GN_NOINLINE void vm_exec_vec2_const(const Vec2ConstDesc *d, int32_t end, uint64_t dy, uint64_t val) {
    if (end <= 0) return;
    if (dy >= d->dst->dim[0]) past(d->dst, dy, d->dst->dim[0]);
    if ((uint64_t)end > d->dst->dim[1]) past(d->dst, d->up ? d->dst->dim[1] : (uint64_t)(end - 1), d->dst->dim[1]);
    if ((val & d->dst->ones) == 0) return;
    const size_t doff = (size_t)(dy * d->dst->dim[1]);
    if (d->dst->bytes == 4) {
        uint32_t *GLEAN_RESTRICT dp = (uint32_t *)d->dst->base_ptr + doff;
        const uint32_t v = (uint32_t)val;
        if (d->act == ADD) for (int32_t i = 0; i < end; i++) dp[i] += v;
        else if (d->act == SUB) for (int32_t i = 0; i < end; i++) dp[i] -= v;
        else for (int32_t i = 0; i < end; i++) dp[i] ^= v;
    } else {
        uint64_t *GLEAN_RESTRICT dp = (uint64_t *)d->dst->base_ptr + doff;
        if (d->act == ADD) for (int32_t i = 0; i < end; i++) dp[i] += val;
        else if (d->act == SUB) for (int32_t i = 0; i < end; i++) dp[i] -= val;
        else for (int32_t i = 0; i < end; i++) dp[i] ^= val;
    }
    mark_dirty_range(d->dst, doff, doff + (size_t)end);
}

static GN_NOINLINE void vm_exec_vec2_stencil5_i32(const Vec2Stencil5Desc *d, int32_t end, uint64_t y0) {
    if (end <= 0) return;
    if (y0 >= d->dst->dim[0] || y0 + 1u >= d->dst->dim[0])
        past(d->dst, y0 >= d->dst->dim[0] ? y0 : y0 + 1u, d->dst->dim[0]);
    if (y0 >= d->src->dim[0] || y0 + 1u >= d->src->dim[0] || y0 + 2u >= d->src->dim[0])
        past(d->src, y0 >= d->src->dim[0] ? y0 : (y0 + 1u >= d->src->dim[0] ? y0 + 1u : y0 + 2u), d->src->dim[0]);
    if ((uint64_t)end + 1u > d->dst->dim[1]) past(d->dst, d->up ? d->dst->dim[1] : (uint64_t)end, d->dst->dim[1]);
    if ((uint64_t)end + 2u > d->src->dim[1]) past(d->src, d->up ? d->src->dim[1] : (uint64_t)end + 1u, d->src->dim[1]);
    const size_t dw = (size_t)d->dst->dim[1], sw = (size_t)d->src->dim[1];
    const size_t drow = (size_t)(y0 + 1u) * dw;
    int32_t *GLEAN_RESTRICT dp = (int32_t *)d->dst->base_ptr + drow;
    const int32_t *GLEAN_RESTRICT s_up  = (const int32_t *)d->src->base_ptr + (size_t)y0 * sw;
    const int32_t *GLEAN_RESTRICT s_mid = (const int32_t *)d->src->base_ptr + (size_t)(y0 + 1u) * sw;
    const int32_t *GLEAN_RESTRICT s_dn  = (const int32_t *)d->src->base_ptr + (size_t)(y0 + 2u) * sw;
    const uint32_t sh = d->sh;
    if (d->act == ADD) {
        for (int32_t x = 0; x < end; x++) {
            const int32_t lap = (int32_t)((uint32_t)s_up[x + 1] + (uint32_t)s_dn[x + 1] +
                                          (uint32_t)s_mid[x] + (uint32_t)s_mid[x + 2] -
                                          4u * (uint32_t)s_mid[x + 1]);
            dp[x + 1] = (int32_t)((uint32_t)dp[x + 1] + (uint32_t)(lap >> sh));
        }
    } else {
        for (int32_t x = 0; x < end; x++) {
            const int32_t lap = (int32_t)((uint32_t)s_up[x + 1] + (uint32_t)s_dn[x + 1] +
                                          (uint32_t)s_mid[x] + (uint32_t)s_mid[x + 2] -
                                          4u * (uint32_t)s_mid[x + 1]);
            dp[x + 1] = (int32_t)((uint32_t)dp[x + 1] - (uint32_t)(lap >> sh));
        }
    }
    mark_dirty_range(d->dst, drow + 1u, drow + 1u + (size_t)end);
}

static inline int64_t barrett_rem_s64(int64_t x, int64_t m, uint64_t mu) {
    if (m <= 1) return 0;
    const uint64_t um = (uint64_t)m;
    const uint64_t ax = x < 0 ? (0u - (uint64_t)x) : (uint64_t)x;
    const uint64_t q = (uint64_t)(((unsigned __int128)ax * mu) >> 64);
    uint64_t r = ax - q * um;
    if (r >= um) r -= um;
    return x < 0 ? -(int64_t)r : (int64_t)r;
}

static inline int64_t ring_load_s64(const Reg *r, size_t i) {
    const unsigned char *p = r->base_ptr;
    if (r->bytes == 4) return r->sign ? (int64_t)((const int32_t *)p)[i] : (int64_t)((const uint32_t *)p)[i];
    if (r->bytes == 2) return r->sign ? (int64_t)((const int16_t *)p)[i] : (int64_t)((const uint16_t *)p)[i];
    if (r->bytes == 1) return r->sign ? (int64_t)((const int8_t *)p)[i]  : (int64_t)((const uint8_t *)p)[i];
    return (int64_t)((const uint64_t *)p)[i];
}
static inline void ring_store_s64(const Reg *r, size_t i, int64_t v) {
    unsigned char *p = r->base_ptr;
    if (r->bytes == 4) ((uint32_t *)p)[i] = (uint32_t)v;
    else if (r->bytes == 2) ((uint16_t *)p)[i] = (uint16_t)v;
    else ((uint8_t *)p)[i] = (uint8_t)v;
}

static GN_NOINLINE void vm_exec_vec_ring_const(const VecRingDesc *d, int32_t end, uint64_t val) {
    if (end <= 0) return;
    Reg *dst = d->dst;
    const uint64_t uend = (uint64_t)end;
    if (uend > dst->dim[0]) past(dst, d->up ? dst->dim[0] : uend - 1u, dst->dim[0]);
    const int64_t lo = d->lo, m = d->m, hi = lo + m;
    if (dst->masked) {
        if ((val & d->mask) == 0) return;
        const uint32_t mask32 = (uint32_t)d->mask, v32 = (uint32_t)val;
        if (dst->bytes == 4) {
            uint32_t *GLEAN_RESTRICT dp = (uint32_t *)dst->base_ptr;
            if (d->act == ADD) for (int32_t i = 0; i < end; i++) dp[i] = (dp[i] + v32) & mask32;
            else if (d->act == SUB) for (int32_t i = 0; i < end; i++) dp[i] = (dp[i] - v32) & mask32;
            else for (int32_t i = 0; i < end; i++) dp[i] = (dp[i] ^ v32) & mask32;
        } else {
            for (size_t i = 0; i < (size_t)end; i++) {
                const uint64_t cur = (uint64_t)ring_load_s64(dst, i);
                const uint64_t nv = (d->act == ADD ? cur + val : d->act == SUB ? cur - val : cur ^ val) & d->mask;
                ring_store_s64(dst, i, (int64_t)nv);
            }
        }
        mark_dirty_range(dst, 0, (size_t)end);
        return;
    }
    if (d->act == FLIP) {
        const uint64_t xr = (uint64_t)glean_rest((int64_t)val, m);
        if (!xr) return;
        if (dst->bytes == 4 && dst->sign) {
            int32_t *GLEAN_RESTRICT dp = (int32_t *)dst->base_ptr;
            for (int32_t i = 0; i < end; i++)
                dp[i] = (int32_t)(lo + (int64_t)((uint64_t)((int64_t)dp[i] - lo) ^ xr));
        } else {
            for (size_t i = 0; i < (size_t)end; i++)
                ring_store_s64(dst, i, lo + (int64_t)((uint64_t)(ring_load_s64(dst, i) - lo) ^ xr));
        }
        mark_dirty_range(dst, 0, (size_t)end);
        return;
    }
    M.asked += uend;
    if ((int64_t)val != (int64_t)(int32_t)val) M.wrong += uend;
    const int64_t step = d->act == SUB ? -(int64_t)(int32_t)val : (int64_t)(int32_t)val;
    if (d->is_pow2) {
        const uint64_t mask = d->mask;
        const uint64_t delta_u = (uint64_t)step;
        if ((delta_u & mask) == 0) return;
        if (dst->bytes == 4 && dst->sign) {
            int32_t *GLEAN_RESTRICT dp = (int32_t *)dst->base_ptr;
            for (int32_t i = 0; i < end; i++)
                dp[i] = (int32_t)(lo + (int64_t)(((uint64_t)((int64_t)dp[i] - lo) + delta_u) & mask));
        } else {
            for (size_t i = 0; i < (size_t)end; i++)
                ring_store_s64(dst, i, lo + (int64_t)(((uint64_t)(ring_load_s64(dst, i) - lo) + delta_u) & mask));
        }
        mark_dirty_range(dst, 0, (size_t)end);
        return;
    }
    const int64_t rem = step % m;
    if (!rem) return;
    if (dst->bytes == 4 && dst->sign) {
        int32_t *GLEAN_RESTRICT dp = (int32_t *)dst->base_ptr;
        for (int32_t i = 0; i < end; i++) {
            int64_t s = (int64_t)dp[i] + rem;
            s -= m & -(int64_t)(s >= hi);
            s += m & -(int64_t)(s < lo);
            dp[i] = (int32_t)s;
        }
    } else {
        for (size_t i = 0; i < (size_t)end; i++) {
            int64_t s = ring_load_s64(dst, i) + rem;
            s -= m & -(int64_t)(s >= hi);
            s += m & -(int64_t)(s < lo);
            ring_store_s64(dst, i, s);
        }
    }
    mark_dirty_range(dst, 0, (size_t)end);
}

static GN_NOINLINE void vm_exec_vec_ring_rr(const VecRingDesc *d, int32_t end) {
    if (end <= 0) return;
    Reg *dst = d->dst; const Reg *src = d->src;
    const uint64_t uend = (uint64_t)end;
    if (uend > dst->dim[0] || uend > src->dim[0]) {
        if (d->up) {
            const uint64_t lim = dst->dim[0] < src->dim[0] ? dst->dim[0] : src->dim[0];
            if (lim >= dst->dim[0]) past(dst, lim, dst->dim[0]);
            past(src, lim, src->dim[0]);
        } else {
            const uint64_t bad = uend - 1u;
            if (bad >= dst->dim[0]) past(dst, bad, dst->dim[0]);
            past(src, bad, src->dim[0]);
        }
    }
    const int64_t lo = d->lo, m = d->m, hi = lo + m;
    const uint64_t mu = d->mu, mask = d->mask;
    if (dst->masked) {
        if (dst->bytes == 4 && src->bytes == 4) {
            uint32_t *GLEAN_RESTRICT dp = (uint32_t *)dst->base_ptr;
            const uint32_t *GLEAN_RESTRICT sp = (const uint32_t *)src->base_ptr;
            const uint32_t mask32 = (uint32_t)mask;
            if (d->act == ADD) for (int32_t i = 0; i < end; i++) dp[i] = (dp[i] + sp[i]) & mask32;
            else if (d->act == SUB) for (int32_t i = 0; i < end; i++) dp[i] = (dp[i] - sp[i]) & mask32;
            else for (int32_t i = 0; i < end; i++) dp[i] = (dp[i] ^ sp[i]) & mask32;
        } else {
            for (size_t i = 0; i < (size_t)end; i++) {
                const uint64_t cur = (uint64_t)ring_load_s64(dst, i), x = (uint64_t)ring_load_s64(src, i);
                ring_store_s64(dst, i, (int64_t)((d->act == ADD ? cur + x : d->act == SUB ? cur - x : cur ^ x) & mask));
            }
        }
        mark_dirty_range(dst, 0, (size_t)end);
        return;
    }
    if (d->act == FLIP) {
        if (d->is_pow2 && dst->bytes == 4 && dst->sign && src->bytes == 4) {
            int32_t *GLEAN_RESTRICT dp = (int32_t *)dst->base_ptr;
            const uint32_t *GLEAN_RESTRICT sp = (const uint32_t *)src->base_ptr;
            for (int32_t i = 0; i < end; i++)
                dp[i] = (int32_t)(lo + (int64_t)(((uint64_t)((int64_t)dp[i] - lo) ^ (uint64_t)sp[i]) & mask));
        } else {
            for (size_t i = 0; i < (size_t)end; i++) {
                const int64_t cur = ring_load_s64(dst, i), x = ring_load_s64(src, i);
                ring_store_s64(dst, i, lo + (int64_t)((uint64_t)(cur - lo) ^ (uint64_t)glean_rest(x, m)));
            }
        }
        mark_dirty_range(dst, 0, (size_t)end);
        return;
    }
    const int src_fits_i32 = (src->bytes < 4 || (src->bytes == 4 && src->sign));
    M.asked += uend;
    if (d->is_pow2 && dst->bytes == 4 && dst->sign && src->bytes == 4 && src->sign) {
        int32_t *GLEAN_RESTRICT dp = (int32_t *)dst->base_ptr;
        const int32_t *GLEAN_RESTRICT sp = (const int32_t *)src->base_ptr;
        if (d->act == ADD) {
            for (int32_t i = 0; i < end; i++)
                dp[i] = (int32_t)(lo + (int64_t)(((uint64_t)((int64_t)dp[i] - lo) + (uint64_t)(int64_t)sp[i]) & mask));
        } else {
            for (int32_t i = 0; i < end; i++)
                dp[i] = (int32_t)(lo + (int64_t)(((uint64_t)((int64_t)dp[i] - lo) - (uint64_t)(int64_t)sp[i]) & mask));
        }
        mark_dirty_range(dst, 0, (size_t)end);
        return;
    }
    if (!d->is_pow2 && dst->bytes == 4 && dst->sign && src->bytes == 4 && src->sign) {
        int32_t *GLEAN_RESTRICT dp = (int32_t *)dst->base_ptr;
        const int32_t *GLEAN_RESTRICT sp = (const int32_t *)src->base_ptr;
        if (d->act == ADD) {
            for (int32_t i = 0; i < end; i++) {
                int64_t s = (int64_t)dp[i] + barrett_rem_s64((int64_t)sp[i], m, mu);
                s -= m & -(int64_t)(s >= hi);
                s += m & -(int64_t)(s < lo);
                dp[i] = (int32_t)s;
            }
        } else {
            for (int32_t i = 0; i < end; i++) {
                int64_t s = (int64_t)dp[i] + barrett_rem_s64(-(int64_t)sp[i], m, mu);
                s -= m & -(int64_t)(s >= hi);
                s += m & -(int64_t)(s < lo);
                dp[i] = (int32_t)s;
            }
        }
        mark_dirty_range(dst, 0, (size_t)end);
        return;
    }
    for (size_t i = 0; i < (size_t)end; i++) {
        const int64_t x = ring_load_s64(src, i);
        if (!src_fits_i32 && x != (int64_t)(int32_t)x) M.wrong++;
        const int64_t step = d->act == SUB ? -(int64_t)(int32_t)x : (int64_t)(int32_t)x;
        const int64_t cur = ring_load_s64(dst, i);
        if (d->is_pow2) {
            ring_store_s64(dst, i, lo + (int64_t)(((uint64_t)(cur - lo) + (uint64_t)step) & mask));
        } else {
            int64_t s = cur + barrett_rem_s64(step, m, mu);
            s -= m & -(int64_t)(s >= hi);
            s += m & -(int64_t)(s < lo);
            ring_store_s64(dst, i, s);
        }
    }
    mark_dirty_range(dst, 0, (size_t)end);
}

static GN_NOINLINE void vm_exec_vec2_stencil5_i64(const Vec2Stencil5Desc *d, int32_t end, uint64_t y0) {
    if (end <= 0) return;
    if (y0 >= d->dst->dim[0] || y0 + 1u >= d->dst->dim[0])
        past(d->dst, y0 >= d->dst->dim[0] ? y0 : y0 + 1u, d->dst->dim[0]);
    if (y0 >= d->src->dim[0] || y0 + 1u >= d->src->dim[0] || y0 + 2u >= d->src->dim[0])
        past(d->src, y0 >= d->src->dim[0] ? y0 : (y0 + 1u >= d->src->dim[0] ? y0 + 1u : y0 + 2u), d->src->dim[0]);
    if ((uint64_t)end + 1u > d->dst->dim[1]) past(d->dst, d->up ? d->dst->dim[1] : (uint64_t)end, d->dst->dim[1]);
    if ((uint64_t)end + 2u > d->src->dim[1]) past(d->src, d->up ? d->src->dim[1] : (uint64_t)end + 1u, d->src->dim[1]);
    const size_t dw = (size_t)d->dst->dim[1], sw = (size_t)d->src->dim[1];
    const size_t drow = (size_t)(y0 + 1u) * dw;
    uint64_t *GLEAN_RESTRICT dp = (uint64_t *)d->dst->base_ptr + drow;
    const uint64_t *GLEAN_RESTRICT s_up  = (const uint64_t *)d->src->base_ptr + (size_t)y0 * sw;
    const uint64_t *GLEAN_RESTRICT s_mid = (const uint64_t *)d->src->base_ptr + (size_t)(y0 + 1u) * sw;
    const uint64_t *GLEAN_RESTRICT s_dn  = (const uint64_t *)d->src->base_ptr + (size_t)(y0 + 2u) * sw;
    const uint32_t sh = d->sh;
    if (d->shr_signed) {
        if (d->act == ADD) {
            for (int32_t x = 0; x < end; x++) {
                const int64_t lap = (int64_t)(s_up[x + 1] + s_dn[x + 1] + s_mid[x] + s_mid[x + 2] - 4u * s_mid[x + 1]);
                dp[x + 1] += (uint64_t)(lap >> sh);
            }
        } else {
            for (int32_t x = 0; x < end; x++) {
                const int64_t lap = (int64_t)(s_up[x + 1] + s_dn[x + 1] + s_mid[x] + s_mid[x + 2] - 4u * s_mid[x + 1]);
                dp[x + 1] -= (uint64_t)(lap >> sh);
            }
        }
    } else {
        if (d->act == ADD) {
            for (int32_t x = 0; x < end; x++) {
                const uint64_t lap = s_up[x + 1] + s_dn[x + 1] + s_mid[x] + s_mid[x + 2] - 4u * s_mid[x + 1];
                dp[x + 1] += lap >> sh;
            }
        } else {
            for (int32_t x = 0; x < end; x++) {
                const uint64_t lap = s_up[x + 1] + s_dn[x + 1] + s_mid[x] + s_mid[x + 2] - 4u * s_mid[x + 1];
                dp[x + 1] -= lap >> sh;
            }
        }
    }
    mark_dirty_range(d->dst, drow + 1u, drow + 1u + (size_t)end);
}

static GN_NOINLINE void vm_exec_vec_nest_rr(const VecRRDesc *d, int32_t end) {
    if (end <= 0) return;
    const Reg *dst = d->dst, *src = d->src;
    const uint64_t uend = (uint64_t)end;
    const uint64_t blocks = uend >> GN_SHIFT;
    const int act = d->act;
    if (!src->nest) {
        if (uend > src->dim[0]) past(src, d->up ? src->dim[0] : uend - 1u, src->dim[0]);
        if (dst->bytes == 8 && src->bytes == 8) {
            const uint64_t *sp = (const uint64_t *)src->base_ptr;
            for (uint64_t blk = 0; blk < blocks; blk++)
                glean_nest_act_block8_direct(M.nest, dst->key, blk, sp + (blk << GN_SHIFT), act);
        } else {
            for (uint64_t blk = 0; blk < blocks; blk++) {
                uint64_t sv[GN_WORDS], any = 0;
                const size_t base = (size_t)(blk << GN_SHIFT);
                for (int j = 0; j < GN_WORDS; j++) {
                    sv[j] = load_cell(src, base + (size_t)j);
                    any |= sv[j] & dst->ones;
                }
                if (!any) continue;
                uint64_t *dp = glean_nest_put_block8_direct(M.nest, dst->key, blk);
                for (int j = 0; j < GN_WORDS; j++) {
                    const uint64_t old = fit(dst, dp[j]), x = sv[j];
                    dp[j] = fit(dst, act == ADD ? old + x : act == SUB ? old - x : old ^ x);
                }
            }
        }
        for (uint64_t i = blocks << GN_SHIFT; i < uend; i++) {
            const uint64_t x = load_cell(src, (size_t)i);
            if ((x & dst->ones) == 0) continue;
            uint64_t *w = glean_nest_put_direct(M.nest, dst->key, i);
            const uint64_t old = fit(dst, *w);
            *w = fit(dst, act == ADD ? old + x : act == SUB ? old - x : old ^ x);
        }
        return;
    }
    if (dst->bytes == 8 && src->bytes == 8) {
        for (uint64_t blk = 0; blk < blocks; blk++) {
            const uint64_t *sp = glean_nest_get_block8_direct(M.nest, src->key, blk);
            if (!sp) continue;
            uint64_t sv[GN_WORDS];
            memcpy(sv, sp, sizeof sv);
            glean_nest_act_block8_direct(M.nest, dst->key, blk, sv, act);
        }
    } else {
        for (uint64_t blk = 0; blk < blocks; blk++) {
            const uint64_t *sp = glean_nest_get_block8_direct(M.nest, src->key, blk);
            if (!sp) continue;
            uint64_t sv[GN_WORDS], any = 0;
            for (int j = 0; j < GN_WORDS; j++) {
                sv[j] = fit(src, sp[j]);
                any |= sv[j] & dst->ones;
            }
            if (!any) continue;
            uint64_t *dp = glean_nest_put_block8_direct(M.nest, dst->key, blk);
            for (int j = 0; j < GN_WORDS; j++) {
                const uint64_t old = fit(dst, dp[j]), x = sv[j];
                dp[j] = fit(dst, act == ADD ? old + x : act == SUB ? old - x : old ^ x);
            }
        }
    }
    for (uint64_t i = blocks << GN_SHIFT; i < uend; i++) {
        const uint64_t x = fit(src, glean_nest_get_direct(M.nest, src->key, i));
        if ((x & dst->ones) == 0) continue;
        uint64_t *w = glean_nest_put_direct(M.nest, dst->key, i);
        const uint64_t old = fit(dst, *w);
        *w = fit(dst, act == ADD ? old + x : act == SUB ? old - x : old ^ x);
    }
}

static GN_NOINLINE void vm_exec_vec_nest_const(const VecConstDesc *d, int32_t end, uint64_t val) {
    if (end <= 0) return;
    const Reg *dst = d->dst;
    if ((val & dst->ones) == 0) return;
    const uint64_t uend = (uint64_t)end;
    const uint64_t blocks = uend >> GN_SHIFT;
    const int act = d->act;
    if (dst->bytes == 8) {
        if (blocks) glean_nest_act_const_blocks_u64_direct(M.nest, dst->key, blocks, val, act);
    } else {
        for (uint64_t blk = 0; blk < blocks; blk++) {
            uint64_t *dp = glean_nest_put_block8_direct(M.nest, dst->key, blk);
            for (int j = 0; j < GN_WORDS; j++) {
                const uint64_t old = fit(dst, dp[j]);
                dp[j] = fit(dst, act == ADD ? old + val : act == SUB ? old - val : old ^ val);
            }
        }
    }
    for (uint64_t i = blocks << GN_SHIFT; i < uend; i++) {
        uint64_t *w = glean_nest_put_direct(M.nest, dst->key, i);
        const uint64_t old = fit(dst, *w);
        *w = fit(dst, act == ADD ? old + val : act == SUB ? old - val : old ^ val);
    }
}

static GN_NOINLINE void vm_exec_vec_nest_sum(const VecNestSumDesc *d, int32_t end, uint64_t idx) {
    if (end <= 0) return;
    Reg *dst = d->dst;
    const Reg *src = d->src;
    if (idx >= dst->dim[0]) past(dst, idx, dst->dim[0]);
    const uint64_t uend = (uint64_t)end;
    const uint64_t blocks = uend >> GN_SHIFT;
    const int act = d->act;
    uint64_t acc = 0;
    if (src->bytes == 8) {
        if (blocks) acc = glean_nest_sum_blocks_u64_direct(M.nest, src->key, blocks, act == FLIP);
    } else {
        for (uint64_t blk = 0; blk < blocks; blk++) {
            const uint64_t *sp = glean_nest_get_block8_direct(M.nest, src->key, blk);
            if (!sp) continue;
            if (act == FLIP) {
                for (int j = 0; j < GN_WORDS; j++) acc ^= fit(src, sp[j]);
            } else {
                for (int j = 0; j < GN_WORDS; j++) acc += fit(src, sp[j]);
            }
        }
    }
    for (uint64_t i = blocks << GN_SHIFT; i < uend; i++) {
        const uint64_t v = fit(src, glean_nest_get_direct(M.nest, src->key, i));
        if (act == FLIP) acc ^= v; else acc += v;
    }
    if ((acc & dst->ones) == 0) return;
    if (dst->bytes == 8) {
        uint64_t *p = (uint64_t *)dst->base_ptr;
        if (act == ADD) p[idx] += acc;
        else if (act == SUB) p[idx] -= acc;
        else p[idx] ^= acc;
    } else {
        uint32_t *p = (uint32_t *)dst->base_ptr;
        if (act == ADD) p[idx] += (uint32_t)acc;
        else if (act == SUB) p[idx] -= (uint32_t)acc;
        else p[idx] ^= (uint32_t)acc;
    }
    mark_dirty(dst, (size_t)idx);
}

static GN_NOINLINE void vm_exec_vec_nest_multi(const VecNestMultiDesc *d, int32_t end, const uint64_t *regs) {
    if (end <= 0) return;
    const uint64_t uend = (uint64_t)end;
    const uint64_t blocks = uend >> GN_SHIFT;
    uint64_t cvals[VEC_MULTI_MAX], idxs[VEC_MULTI_MAX], accs[VEC_MULTI_MAX];
    uint64_t lim = UINT64_MAX;
    for (int j = 0; j < (int)d->nops; j++) {
        const VecNestMultiOp *op = &d->ops[j];
        cvals[j] = op->kind == VNM_CONST ? regs[op->val_reg] : 0u;
        accs[j] = 0u;
        if (op->kind == VNM_REDUCE) {
            idxs[j] = regs[op->idx_reg];
        } else {
            idxs[j] = 0u;
            if (op->kind == VNM_FLAT_RR && op->src->dim[0] < lim) lim = op->src->dim[0];
        }
    }
    if (!d->up && uend > lim) {
        const uint64_t bad = uend - 1u;
        for (int j = 0; j < (int)d->nops; j++) {
            const VecNestMultiOp *op = &d->ops[j];
            if (op->kind == VNM_REDUCE && idxs[j] >= op->dst->dim[0]) past(op->dst, idxs[j], op->dst->dim[0]);
            if (op->kind == VNM_FLAT_RR && bad >= op->src->dim[0]) past(op->src, bad, op->src->dim[0]);
        }
    }
    for (int j = 0; j < (int)d->nops; j++) {
        const VecNestMultiOp *op = &d->ops[j];
        if (op->kind == VNM_REDUCE && idxs[j] >= op->dst->dim[0]) past(op->dst, idxs[j], op->dst->dim[0]);
    }
    if (uend > lim) {
        const uint64_t bad = d->up ? lim : uend - 1u;
        for (int j = 0; j < (int)d->nops; j++) {
            const VecNestMultiOp *op = &d->ops[j];
            if (op->kind == VNM_FLAT_RR && bad >= op->src->dim[0]) past(op->src, bad, op->src->dim[0]);
        }
    }
    for (uint64_t blk = 0; blk < blocks; blk++) {
        for (int j = 0; j < (int)d->nops; j++) {
            const VecNestMultiOp *op = &d->ops[j];
            if (op->kind == VNM_CONST) {
                glean_nest_act_block8_const_direct(M.nest, op->dst->key, blk, cvals[j], op->act);
            } else if (op->kind == VNM_NEST_RR) {
                const uint64_t *sp = glean_nest_get_block8_direct(M.nest, op->src->key, blk);
                if (!sp) continue;
                uint64_t sv[GN_WORDS];
                memcpy(sv, sp, sizeof sv);
                glean_nest_act_block8_direct(M.nest, op->dst->key, blk, sv, op->act);
            } else if (op->kind == VNM_FLAT_RR) {
                const Reg *src = op->src;
                if (src->bytes == 8) {
                    glean_nest_act_block8_direct(M.nest, op->dst->key, blk, (const uint64_t *)src->base_ptr + (blk << GN_SHIFT), op->act);
                } else {
                    uint64_t sv[GN_WORDS];
                    const size_t base = (size_t)(blk << GN_SHIFT);
                    for (int w = 0; w < GN_WORDS; w++) sv[w] = load_cell(src, base + (size_t)w);
                    glean_nest_act_block8_direct(M.nest, op->dst->key, blk, sv, op->act);
                }
            } else {
                const uint64_t *sp = glean_nest_get_block8_direct(M.nest, op->src->key, blk);
                if (!sp) continue;
                if (op->act == FLIP) accs[j] ^= sp[0] ^ sp[1] ^ sp[2] ^ sp[3] ^ sp[4] ^ sp[5] ^ sp[6] ^ sp[7];
                else accs[j] += sp[0] + sp[1] + sp[2] + sp[3] + sp[4] + sp[5] + sp[6] + sp[7];
            }
        }
    }
    for (uint64_t i = blocks << GN_SHIFT; i < uend; i++) {
        for (int j = 0; j < (int)d->nops; j++) {
            const VecNestMultiOp *op = &d->ops[j];
            if (op->kind == VNM_CONST) {
                if (!cvals[j]) continue;
                uint64_t *w = glean_nest_put_direct(M.nest, op->dst->key, i);
                if (op->act == ADD) *w += cvals[j];
                else if (op->act == SUB) *w -= cvals[j];
                else *w ^= cvals[j];
            } else if (op->kind == VNM_NEST_RR) {
                const uint64_t x = glean_nest_get_direct(M.nest, op->src->key, i);
                if (!x) continue;
                uint64_t *w = glean_nest_put_direct(M.nest, op->dst->key, i);
                if (op->act == ADD) *w += x;
                else if (op->act == SUB) *w -= x;
                else *w ^= x;
            } else if (op->kind == VNM_FLAT_RR) {
                const uint64_t x = load_cell(op->src, (size_t)i);
                if (!x) continue;
                uint64_t *w = glean_nest_put_direct(M.nest, op->dst->key, i);
                if (op->act == ADD) *w += x;
                else if (op->act == SUB) *w -= x;
                else *w ^= x;
            } else {
                const uint64_t v = glean_nest_get_direct(M.nest, op->src->key, i);
                if (op->act == FLIP) accs[j] ^= v; else accs[j] += v;
            }
        }
    }
    for (int j = 0; j < (int)d->nops; j++) {
        const VecNestMultiOp *op = &d->ops[j];
        if (op->kind != VNM_REDUCE) continue;
        Reg *dst = op->dst;
        const uint64_t acc = accs[j], idx = idxs[j];
        if ((acc & dst->ones) == 0) continue;
        if (dst->bytes == 8) {
            uint64_t *p = (uint64_t *)dst->base_ptr;
            if (op->act == ADD) p[idx] += acc;
            else if (op->act == SUB) p[idx] -= acc;
            else p[idx] ^= acc;
        } else {
            uint32_t *p = (uint32_t *)dst->base_ptr;
            if (op->act == ADD) p[idx] += (uint32_t)acc;
            else if (op->act == SUB) p[idx] -= (uint32_t)acc;
            else p[idx] ^= (uint32_t)acc;
        }
        mark_dirty(dst, (size_t)idx);
    }
}

static GN_NOINLINE void vm_exec_vec2_plane_rr(const Vec2PlaneDesc *d, int32_t end_y, int32_t end_x) {
    if (end_y <= 0 || end_x <= 0) return;
    const uint64_t uy = (uint64_t)end_y, ux = (uint64_t)end_x;
    Reg *dst = d->dst; const Reg *src = d->src;
    if (!d->up_y && (uy > dst->dim[0] || uy > src->dim[0])) {
        const uint64_t bad = uy - 1u;
        if (bad >= dst->dim[0]) past(dst, bad, dst->dim[0]);
        past(src, bad, src->dim[0]);
    }
    if (ux > dst->dim[1] || ux > src->dim[1]) {
        if (d->up_x) {
            const uint64_t lim = dst->dim[1] < src->dim[1] ? dst->dim[1] : src->dim[1];
            if (lim >= dst->dim[1]) past(dst, lim, dst->dim[1]);
            past(src, lim, src->dim[1]);
        } else {
            const uint64_t bad = ux - 1u;
            if (bad >= dst->dim[1]) past(dst, bad, dst->dim[1]);
            past(src, bad, src->dim[1]);
        }
    }
    if (uy > dst->dim[0] || uy > src->dim[0]) {
        const uint64_t lim = dst->dim[0] < src->dim[0] ? dst->dim[0] : src->dim[0];
        if (lim >= dst->dim[0]) past(dst, lim, dst->dim[0]);
        past(src, lim, src->dim[0]);
    }
    const size_t dw = (size_t)dst->dim[1], sw = (size_t)src->dim[1];
    if (ux == dst->dim[1] && ux == src->dim[1]) {
        const size_t total = (size_t)end_y * (size_t)end_x;
        if (dst->bytes == 4 && src->bytes == 4) {
            uint32_t *GLEAN_RESTRICT dp = (uint32_t *)dst->base_ptr;
            const uint32_t *GLEAN_RESTRICT sp = (const uint32_t *)src->base_ptr;
            if (d->act == ADD) for (size_t i = 0; i < total; i++) dp[i] += sp[i];
            else if (d->act == SUB) for (size_t i = 0; i < total; i++) dp[i] -= sp[i];
            else for (size_t i = 0; i < total; i++) dp[i] ^= sp[i];
        } else if (dst->bytes == 8 && src->bytes == 8) {
            uint64_t *GLEAN_RESTRICT dp = (uint64_t *)dst->base_ptr;
            const uint64_t *GLEAN_RESTRICT sp = (const uint64_t *)src->base_ptr;
            if (d->act == ADD) for (size_t i = 0; i < total; i++) dp[i] += sp[i];
            else if (d->act == SUB) for (size_t i = 0; i < total; i++) dp[i] -= sp[i];
            else for (size_t i = 0; i < total; i++) dp[i] ^= sp[i];
        } else if (dst->bytes == 8 && src->bytes == 4) {
            uint64_t *GLEAN_RESTRICT dp = (uint64_t *)dst->base_ptr;
            if (src->sign) {
                const int32_t *GLEAN_RESTRICT sp = (const int32_t *)src->base_ptr;
                if (d->act == ADD) for (size_t i = 0; i < total; i++) dp[i] += (uint64_t)(int64_t)sp[i];
                else if (d->act == SUB) for (size_t i = 0; i < total; i++) dp[i] -= (uint64_t)(int64_t)sp[i];
                else for (size_t i = 0; i < total; i++) dp[i] ^= (uint64_t)(int64_t)sp[i];
            } else {
                const uint32_t *GLEAN_RESTRICT sp = (const uint32_t *)src->base_ptr;
                if (d->act == ADD) for (size_t i = 0; i < total; i++) dp[i] += sp[i];
                else if (d->act == SUB) for (size_t i = 0; i < total; i++) dp[i] -= sp[i];
                else for (size_t i = 0; i < total; i++) dp[i] ^= sp[i];
            }
        } else {
            uint32_t *GLEAN_RESTRICT dp = (uint32_t *)dst->base_ptr;
            const uint64_t *GLEAN_RESTRICT sp = (const uint64_t *)src->base_ptr;
            if (d->act == ADD) for (size_t i = 0; i < total; i++) dp[i] += (uint32_t)sp[i];
            else if (d->act == SUB) for (size_t i = 0; i < total; i++) dp[i] -= (uint32_t)sp[i];
            else for (size_t i = 0; i < total; i++) dp[i] ^= (uint32_t)sp[i];
        }
        mark_dirty_range(dst, 0, total);
        return;
    }
    for (int32_t y = 0; y < end_y; y++) {
        const size_t doff = (size_t)y * dw, soff = (size_t)y * sw;
        if (dst->bytes == 4 && src->bytes == 4) {
            uint32_t *GLEAN_RESTRICT dp = (uint32_t *)dst->base_ptr + doff;
            const uint32_t *GLEAN_RESTRICT sp = (const uint32_t *)src->base_ptr + soff;
            if (d->act == ADD) for (int32_t x = 0; x < end_x; x++) dp[x] += sp[x];
            else if (d->act == SUB) for (int32_t x = 0; x < end_x; x++) dp[x] -= sp[x];
            else for (int32_t x = 0; x < end_x; x++) dp[x] ^= sp[x];
        } else if (dst->bytes == 8 && src->bytes == 8) {
            uint64_t *GLEAN_RESTRICT dp = (uint64_t *)dst->base_ptr + doff;
            const uint64_t *GLEAN_RESTRICT sp = (const uint64_t *)src->base_ptr + soff;
            if (d->act == ADD) for (int32_t x = 0; x < end_x; x++) dp[x] += sp[x];
            else if (d->act == SUB) for (int32_t x = 0; x < end_x; x++) dp[x] -= sp[x];
            else for (int32_t x = 0; x < end_x; x++) dp[x] ^= sp[x];
        } else if (dst->bytes == 8 && src->bytes == 4) {
            uint64_t *GLEAN_RESTRICT dp = (uint64_t *)dst->base_ptr + doff;
            if (src->sign) {
                const int32_t *GLEAN_RESTRICT sp = (const int32_t *)src->base_ptr + soff;
                if (d->act == ADD) for (int32_t x = 0; x < end_x; x++) dp[x] += (uint64_t)(int64_t)sp[x];
                else if (d->act == SUB) for (int32_t x = 0; x < end_x; x++) dp[x] -= (uint64_t)(int64_t)sp[x];
                else for (int32_t x = 0; x < end_x; x++) dp[x] ^= (uint64_t)(int64_t)sp[x];
            } else {
                const uint32_t *GLEAN_RESTRICT sp = (const uint32_t *)src->base_ptr + soff;
                if (d->act == ADD) for (int32_t x = 0; x < end_x; x++) dp[x] += sp[x];
                else if (d->act == SUB) for (int32_t x = 0; x < end_x; x++) dp[x] -= sp[x];
                else for (int32_t x = 0; x < end_x; x++) dp[x] ^= sp[x];
            }
        } else {
            uint32_t *GLEAN_RESTRICT dp = (uint32_t *)dst->base_ptr + doff;
            const uint64_t *GLEAN_RESTRICT sp = (const uint64_t *)src->base_ptr + soff;
            if (d->act == ADD) for (int32_t x = 0; x < end_x; x++) dp[x] += (uint32_t)sp[x];
            else if (d->act == SUB) for (int32_t x = 0; x < end_x; x++) dp[x] -= (uint32_t)sp[x];
            else for (int32_t x = 0; x < end_x; x++) dp[x] ^= (uint32_t)sp[x];
        }
    }
    mark_dirty_range(dst, 0, (size_t)end_y * dw);
}

static GN_NOINLINE void vm_exec_vec2_plane_const(const Vec2PlaneDesc *d, int32_t end_y, int32_t end_x, uint64_t val) {
    if (end_y <= 0 || end_x <= 0) return;
    const uint64_t uy = (uint64_t)end_y, ux = (uint64_t)end_x;
    Reg *dst = d->dst;
    if (!d->up_y && uy > dst->dim[0]) past(dst, uy - 1u, dst->dim[0]);
    if (ux > dst->dim[1]) past(dst, d->up_x ? dst->dim[1] : ux - 1u, dst->dim[1]);
    if (uy > dst->dim[0]) past(dst, dst->dim[0], dst->dim[0]);
    if ((val & dst->ones) == 0) return;
    const size_t dw = (size_t)dst->dim[1];
    if (ux == dst->dim[1]) {
        const size_t total = (size_t)end_y * (size_t)end_x;
        if (dst->bytes == 4) {
            uint32_t *GLEAN_RESTRICT dp = (uint32_t *)dst->base_ptr;
            const uint32_t v = (uint32_t)val;
            if (d->act == ADD) for (size_t i = 0; i < total; i++) dp[i] += v;
            else if (d->act == SUB) for (size_t i = 0; i < total; i++) dp[i] -= v;
            else for (size_t i = 0; i < total; i++) dp[i] ^= v;
        } else {
            uint64_t *GLEAN_RESTRICT dp = (uint64_t *)dst->base_ptr;
            if (d->act == ADD) for (size_t i = 0; i < total; i++) dp[i] += val;
            else if (d->act == SUB) for (size_t i = 0; i < total; i++) dp[i] -= val;
            else for (size_t i = 0; i < total; i++) dp[i] ^= val;
        }
        mark_dirty_range(dst, 0, total);
        return;
    }
    for (int32_t y = 0; y < end_y; y++) {
        const size_t doff = (size_t)y * dw;
        if (dst->bytes == 4) {
            uint32_t *GLEAN_RESTRICT dp = (uint32_t *)dst->base_ptr + doff;
            const uint32_t v = (uint32_t)val;
            if (d->act == ADD) for (int32_t x = 0; x < end_x; x++) dp[x] += v;
            else if (d->act == SUB) for (int32_t x = 0; x < end_x; x++) dp[x] -= v;
            else for (int32_t x = 0; x < end_x; x++) dp[x] ^= v;
        } else {
            uint64_t *GLEAN_RESTRICT dp = (uint64_t *)dst->base_ptr + doff;
            if (d->act == ADD) for (int32_t x = 0; x < end_x; x++) dp[x] += val;
            else if (d->act == SUB) for (int32_t x = 0; x < end_x; x++) dp[x] -= val;
            else for (int32_t x = 0; x < end_x; x++) dp[x] ^= val;
        }
    }
    mark_dirty_range(dst, 0, (size_t)end_y * dw);
}

static inline void vec_load_s64_chunk(const Reg *r, int32_t base, int32_t n, int64_t *GLEAN_RESTRICT out) {
    const unsigned char *p = r->base_ptr;
    if (r->bytes == 8) {
        const int64_t *GLEAN_RESTRICT sp = (const int64_t *)p + base;
        for (int32_t j = 0; j < n; j++) out[j] = sp[j];
    } else if (r->bytes == 4) {
        if (r->sign) {
            const int32_t *GLEAN_RESTRICT sp = (const int32_t *)p + base;
            for (int32_t j = 0; j < n; j++) out[j] = (int64_t)sp[j];
        } else {
            const uint32_t *GLEAN_RESTRICT sp = (const uint32_t *)p + base;
            for (int32_t j = 0; j < n; j++) out[j] = (int64_t)(uint64_t)sp[j];
        }
    } else if (r->bytes == 2) {
        if (r->sign) {
            const int16_t *GLEAN_RESTRICT sp = (const int16_t *)p + base;
            for (int32_t j = 0; j < n; j++) out[j] = (int64_t)sp[j];
        } else {
            const uint16_t *GLEAN_RESTRICT sp = (const uint16_t *)p + base;
            for (int32_t j = 0; j < n; j++) out[j] = (int64_t)(uint64_t)sp[j];
        }
    } else {
        if (r->sign) {
            const int8_t *GLEAN_RESTRICT sp = (const int8_t *)p + base;
            for (int32_t j = 0; j < n; j++) out[j] = (int64_t)sp[j];
        } else {
            const uint8_t *GLEAN_RESTRICT sp = (const uint8_t *)p + base;
            for (int32_t j = 0; j < n; j++) out[j] = (int64_t)(uint64_t)sp[j];
        }
    }
}

static inline void vec_apply_u64_chunk(Reg *dst, int32_t base, int32_t n, int act, const int64_t *GLEAN_RESTRICT in) {
    if (dst->bytes == 8) {
        uint64_t *GLEAN_RESTRICT dp = (uint64_t *)dst->base_ptr + base;
        if (act == ADD) for (int32_t j = 0; j < n; j++) dp[j] += (uint64_t)in[j];
        else if (act == SUB) for (int32_t j = 0; j < n; j++) dp[j] -= (uint64_t)in[j];
        else for (int32_t j = 0; j < n; j++) dp[j] ^= (uint64_t)in[j];
    } else {
        uint32_t *GLEAN_RESTRICT dp = (uint32_t *)dst->base_ptr + base;
        if (act == ADD) for (int32_t j = 0; j < n; j++) dp[j] += (uint32_t)in[j];
        else if (act == SUB) for (int32_t j = 0; j < n; j++) dp[j] -= (uint32_t)in[j];
        else for (int32_t j = 0; j < n; j++) dp[j] ^= (uint32_t)in[j];
    }
}

static inline void vec_exact_check_bounds(const VecExactDesc *d, int32_t end) {
    const uint64_t uend = (uint64_t)end;
    uint64_t lim = d->dst->dim[0];
    int oob = (uend > lim);
    for (int k = 0; k < (int)d->arity; k++) {
        if (d->src[k] && uend > d->src[k]->dim[0]) {
            oob = 1;
            if (d->src[k]->dim[0] < lim) lim = d->src[k]->dim[0];
        }
    }
    if (!oob) return;
    const uint64_t bad = d->up ? lim : uend - 1u;
    for (int k = 0; k < (int)d->arity; k++)
        if (d->src[k] && bad >= d->src[k]->dim[0]) past(d->src[k], bad, d->src[k]->dim[0]);
    past(d->dst, bad, d->dst->dim[0]);
}

static GN_NOINLINE void vm_exec_vec_exact1(const VecExactDesc *d, int32_t end) {
    if (end <= 0) return;
    vec_exact_check_bounds(d, end);
    const Reg *src = d->src[0];
    int64_t a[64], out[64];
    for (int32_t base = 0; base < end; base += 64) {
        const int32_t n = (end - base) < 64 ? (end - base) : 64;
        vec_load_s64_chunk(src, base, n, a);
        switch (d->ex_op) {
        case EX1_SQRTQ:  for (int32_t j = 0; j < n; j++) out[j] = vm_sqrtq(a[j]);     break;
        case EX1_LOG2Q:  for (int32_t j = 0; j < n; j++) out[j] = glean_log2q(a[j]);  break;
        case EX1_SQRTD:  for (int32_t j = 0; j < n; j++) out[j] = glean_sqrtd(a[j]);  break;
        case EX1_FTOD:   for (int32_t j = 0; j < n; j++) out[j] = glean_ftod(a[j]);   break;
        case EX1_DTOF:   for (int32_t j = 0; j < n; j++) out[j] = glean_dtof(a[j]);   break;
        case EX1_ITOF:   for (int32_t j = 0; j < n; j++) out[j] = glean_itof(a[j]);   break;
        case EX1_LTOF:   for (int32_t j = 0; j < n; j++) out[j] = glean_ltof(a[j]);   break;
        case EX1_ITOD:   for (int32_t j = 0; j < n; j++) out[j] = glean_itod(a[j]);   break;
        case EX1_LTOD:   for (int32_t j = 0; j < n; j++) out[j] = glean_ltod(a[j]);   break;
        case EX1_FTOI:   for (int32_t j = 0; j < n; j++) out[j] = glean_ftoi(a[j]);   break;
        case EX1_FTOL:   for (int32_t j = 0; j < n; j++) out[j] = glean_ftol(a[j]);   break;
        case EX1_DTOI:   for (int32_t j = 0; j < n; j++) out[j] = glean_dtoi(a[j]);   break;
        case EX1_DTOL:   for (int32_t j = 0; j < n; j++) out[j] = glean_dtol(a[j]);   break;
        case EX1_CLZ32:  for (int32_t j = 0; j < n; j++) out[j] = glean_clz32(a[j]);  break;
        case EX1_CLZ64:  for (int32_t j = 0; j < n; j++) out[j] = glean_clz64(a[j]);  break;
        case EX1_CTZ32:  for (int32_t j = 0; j < n; j++) out[j] = glean_ctz32(a[j]);  break;
        case EX1_CTZ64:  for (int32_t j = 0; j < n; j++) out[j] = glean_ctz64(a[j]);  break;
        case EX1_POPC32: for (int32_t j = 0; j < n; j++) out[j] = glean_popc32(a[j]); break;
        default:         for (int32_t j = 0; j < n; j++) out[j] = glean_popc64(a[j]); break;
        }
        vec_apply_u64_chunk(d->dst, base, n, d->act, out);
    }
    mark_dirty_range(d->dst, 0, (size_t)end);
}

static GN_NOINLINE void vm_exec_vec_exact2(const VecExactDesc *d, int32_t end, const uint64_t *regs) {
    if (end <= 0) return;
    vec_exact_check_bounds(d, end);
    const Reg *s0 = d->src[0], *s1 = d->src[1];
    int64_t a[64], b[64], out[64];
    if (!s0) { const int64_t v = (int64_t)regs[d->inv[0]]; for (int j = 0; j < 64; j++) a[j] = v; }
    if (!s1) { const int64_t v = (int64_t)regs[d->inv[1]]; for (int j = 0; j < 64; j++) b[j] = v; }
    for (int32_t base = 0; base < end; base += 64) {
        const int32_t n = (end - base) < 64 ? (end - base) : 64;
        if (s0) vec_load_s64_chunk(s0, base, n, a);
        if (s1) vec_load_s64_chunk(s1, base, n, b);
        switch (d->ex_op) {
        case EX2_MULQ:    for (int32_t j = 0; j < n; j++) out[j] = glean_mulq(a[j], b[j]);    break;
        case EX2_DIVQ:    for (int32_t j = 0; j < n; j++) out[j] = vm_divq(a[j], b[j]);       break;
        case EX2_HYPQ:    for (int32_t j = 0; j < n; j++) out[j] = vm_hypq(a[j], b[j]);       break;
        case EX2_ROOTQ:   for (int32_t j = 0; j < n; j++) out[j] = vm_rootq(a[j], b[j]);      break;
        case EX2_ADDF:    for (int32_t j = 0; j < n; j++) out[j] = glean_addf(a[j], b[j]);    break;
        case EX2_SUBF:    for (int32_t j = 0; j < n; j++) out[j] = glean_subf(a[j], b[j]);    break;
        case EX2_MULF:    for (int32_t j = 0; j < n; j++) out[j] = glean_mulf(a[j], b[j]);    break;
        case EX2_DIVF:    for (int32_t j = 0; j < n; j++) out[j] = glean_divf(a[j], b[j]);    break;
        case EX2_REMF:    for (int32_t j = 0; j < n; j++) out[j] = glean_remf(a[j], b[j]);    break;
        case EX2_CMPF:    for (int32_t j = 0; j < n; j++) out[j] = glean_cmpf(a[j], b[j]);    break;
        case EX2_ADDD:    for (int32_t j = 0; j < n; j++) out[j] = glean_addd(a[j], b[j]);    break;
        case EX2_SUBD:    for (int32_t j = 0; j < n; j++) out[j] = glean_subd(a[j], b[j]);    break;
        case EX2_MULD:    for (int32_t j = 0; j < n; j++) out[j] = glean_muld(a[j], b[j]);    break;
        case EX2_DIVD:    for (int32_t j = 0; j < n; j++) out[j] = glean_divd(a[j], b[j]);    break;
        case EX2_REMD:    for (int32_t j = 0; j < n; j++) out[j] = glean_remd(a[j], b[j]);    break;
        case EX2_CMPD:    for (int32_t j = 0; j < n; j++) out[j] = glean_cmpd(a[j], b[j]);    break;
        case EX2_MULHI64: for (int32_t j = 0; j < n; j++) out[j] = glean_mulhi64(a[j], b[j]); break;
        case EX2_ROTL32:  for (int32_t j = 0; j < n; j++) out[j] = glean_rotl32(a[j], b[j]);  break;
        case EX2_ROTR32:  for (int32_t j = 0; j < n; j++) out[j] = glean_rotr32(a[j], b[j]);  break;
        case EX2_ROTL64:  for (int32_t j = 0; j < n; j++) out[j] = glean_rotl64(a[j], b[j]);  break;
        default:          for (int32_t j = 0; j < n; j++) out[j] = glean_rotr64(a[j], b[j]);  break;
        }
        vec_apply_u64_chunk(d->dst, base, n, d->act, out);
    }
    mark_dirty_range(d->dst, 0, (size_t)end);
}

static GN_NOINLINE void vm_exec_vec_exact3(const VecExactDesc *d, int32_t end, const uint64_t *regs) {
    if (end <= 0) return;
    vec_exact_check_bounds(d, end);
    const Reg *s0 = d->src[0], *s1 = d->src[1], *s2 = d->src[2];
    int64_t a[64], b[64], c[64], out[64];
    if (!s0) { const int64_t v = (int64_t)regs[d->inv[0]]; for (int j = 0; j < 64; j++) a[j] = v; }
    if (!s1) { const int64_t v = (int64_t)regs[d->inv[1]]; for (int j = 0; j < 64; j++) b[j] = v; }
    if (!s2) { const int64_t v = (int64_t)regs[d->inv[2]]; for (int j = 0; j < 64; j++) c[j] = v; }
    for (int32_t base = 0; base < end; base += 64) {
        const int32_t n = (end - base) < 64 ? (end - base) : 64;
        if (s0) vec_load_s64_chunk(s0, base, n, a);
        if (s1) vec_load_s64_chunk(s1, base, n, b);
        if (s2) vec_load_s64_chunk(s2, base, n, c);
        switch (d->ex_op) {
        case EX3_FMAF:    for (int32_t j = 0; j < n; j++) out[j] = glean_fmaf(a[j], b[j], c[j]);    break;
        case EX3_FMAD:    for (int32_t j = 0; j < n; j++) out[j] = glean_fmad(a[j], b[j], c[j]);    break;
        case EX3_MOD_ADD: for (int32_t j = 0; j < n; j++) out[j] = glean_mod_add(a[j], b[j], c[j]); break;
        default:          for (int32_t j = 0; j < n; j++) out[j] = glean_mod_sub(a[j], b[j], c[j]); break;
        }
        vec_apply_u64_chunk(d->dst, base, n, d->act, out);
    }
    mark_dirty_range(d->dst, 0, (size_t)end);
}

static inline void trade_pair_i32_i64(int32_t *rp, int64_t *qp, int64_t m, uint64_t mu_m, int sh_m,
                                      int64_t n, uint64_t mu_n, int sh_n) {
    int64_t rem_a, rem_b, p, qv;
    const int64_t u = ediv_const((int64_t)*rp, m, mu_m, sh_m, &rem_a);
    const int64_t w = ediv_const(*qp, n, mu_n, sh_n, &rem_b);
    const int ok1 = !__builtin_mul_overflow(u, n, &p) && !__builtin_add_overflow(p, rem_b, &p) && (int64_t)(int32_t)p == p;
    const int ok2 = !__builtin_mul_overflow(w, m, &qv) && !__builtin_add_overflow(qv, rem_a, &qv);
    M.wrong += (uint64_t)(!ok1) + (uint64_t)(!ok2);
    *rp = (int32_t)((uint64_t)u * (uint64_t)n + (uint64_t)rem_b);
    *qp = (int64_t)((uint64_t)w * (uint64_t)m + (uint64_t)rem_a);
}

static inline void trade_pair_i64_i64(int64_t *rp, int64_t *qp, int64_t m, uint64_t mu_m, int sh_m,
                                      int64_t n, uint64_t mu_n, int sh_n) {
    int64_t rem_a, rem_b, p, qv;
    const int64_t u = ediv_const(*rp, m, mu_m, sh_m, &rem_a);
    const int64_t w = ediv_const(*qp, n, mu_n, sh_n, &rem_b);
    const int ok1 = !__builtin_mul_overflow(u, n, &p) && !__builtin_add_overflow(p, rem_b, &p);
    const int ok2 = !__builtin_mul_overflow(w, m, &qv) && !__builtin_add_overflow(qv, rem_a, &qv);
    M.wrong += (uint64_t)(!ok1) + (uint64_t)(!ok2);
    *rp = (int64_t)((uint64_t)u * (uint64_t)n + (uint64_t)rem_b);
    *qp = (int64_t)((uint64_t)w * (uint64_t)m + (uint64_t)rem_a);
}

static GN_NOINLINE void vm_exec_vec_trade(const VecTradeDesc *d, int32_t end, const uint64_t *regs) {
    if (end <= 0) return;
    Reg *r = d->r, *q = d->q;
    const uint64_t uend = (uint64_t)end;
    const uint64_t i0 = d->up ? 0u : uend - 1u;
    size_t r_base = 0, q_base = 0, r_stride = 1, q_stride = 1;
    // Check first iteration's place bounds before m/n check (exact scalar OP_TRADE_GEN order)
    if (d->mode == 0) {
        if (i0 >= r->dim[0]) past(r, i0, r->dim[0]);
        if (i0 >= q->dim[0]) past(q, i0, q->dim[0]);
    } else if (d->mode == 1) {
        const uint64_t ry = regs[d->ry_reg], qy = regs[d->qy_reg];
        if (ry >= r->dim[0]) past(r, ry, r->dim[0]);
        if (i0 >= r->dim[1]) past(r, i0, r->dim[1]);
        if (qy >= q->dim[0]) past(q, qy, q->dim[0]);
        if (i0 >= q->dim[1]) past(q, i0, q->dim[1]);
        r_base = (size_t)(ry * r->dim[1]);
        q_base = (size_t)(qy * q->dim[1]);
    } else {
        const uint64_t qcol = regs[d->qy_reg];
        if (i0 >= r->dim[0]) past(r, i0, r->dim[0]);
        if (i0 >= q->dim[0]) past(q, i0, q->dim[0]);
        if (qcol >= q->dim[1]) past(q, qcol, q->dim[1]);
        q_base = (size_t)qcol;
        q_stride = (size_t)q->dim[1];
    }
    int64_t m, n; uint64_t mu_m, mu_n; int sh_m, sh_n;
    if (d->const_mn) {
        m = d->m; n = d->n; mu_m = d->mu_m; mu_n = d->mu_n; sh_m = d->shift_m; sh_n = d->shift_n;
    } else {
        m = (int64_t)regs[d->m_reg]; n = (int64_t)regs[d->n_reg];
        if (m <= 0 || n <= 0) {
            ask(0);
            if (!m || !n) stop("%s: %s and %s trade by nothing", M.law, r->name, q->name);
            stop("%s: %s and %s trade by a negative number", M.law, r->name, q->name);
        }
        init_div_const(m, &mu_m, &sh_m);
        init_div_const(n, &mu_n, &sh_n);
    }
    if (d->mode == 1) {
        if (uend > r->dim[1] || uend > q->dim[1]) {
            const uint64_t bad = r->dim[1] < q->dim[1] ? r->dim[1] : q->dim[1];
            if (bad >= r->dim[1]) past(r, bad, r->dim[1]);
            past(q, bad, q->dim[1]);
        }
    } else {
        if (uend > r->dim[0] || uend > q->dim[0]) {
            const uint64_t bad = r->dim[0] < q->dim[0] ? r->dim[0] : q->dim[0];
            if (bad >= r->dim[0]) past(r, bad, r->dim[0]);
            past(q, bad, q->dim[0]);
        }
    }
    M.asked += 3u * uend;
    if (r_stride == 1u && q_stride == 1u) {
        if (r->bytes == 4 && r->sign && q->bytes == 8 && q->sign) {
            int32_t *GLEAN_RESTRICT rp = (int32_t *)r->base_ptr + r_base;
            int64_t *GLEAN_RESTRICT qp = (int64_t *)q->base_ptr + q_base;
            for (int32_t i = 0; i < end; i++) trade_pair_i32_i64(&rp[i], &qp[i], m, mu_m, sh_m, n, mu_n, sh_n);
        } else if (r->bytes == 8 && r->sign && q->bytes == 8 && q->sign) {
            int64_t *GLEAN_RESTRICT rp = (int64_t *)r->base_ptr + r_base;
            int64_t *GLEAN_RESTRICT qp = (int64_t *)q->base_ptr + q_base;
            for (int32_t i = 0; i < end; i++) trade_pair_i64_i64(&rp[i], &qp[i], m, mu_m, sh_m, n, mu_n, sh_n);
        } else {
            for (size_t i = 0; i < (size_t)end; i++) {
                const size_t ir = r_base + i, iq = q_base + i;
                const int64_t a = (int64_t)load_cell(r, ir), b = (int64_t)load_cell(q, iq);
                int64_t rem_a, rem_b, p, qv;
                const int64_t u = ediv_const(a, m, mu_m, sh_m, &rem_a);
                const int64_t w = ediv_const(b, n, mu_n, sh_n, &rem_b);
                const int ok1 = !__builtin_mul_overflow(u, n, &p) && !__builtin_add_overflow(p, rem_b, &p) && same(r->t, fit(r, (uint64_t)p), I64, (uint64_t)p);
                const int ok2 = !__builtin_mul_overflow(w, m, &qv) && !__builtin_add_overflow(qv, rem_a, &qv) && same(q->t, fit(q, (uint64_t)qv), I64, (uint64_t)qv);
                M.wrong += (uint64_t)(!ok1) + (uint64_t)(!ok2);
                store_cell(r, ir, (uint64_t)u * (uint64_t)n + (uint64_t)rem_b);
                store_cell(q, iq, (uint64_t)w * (uint64_t)m + (uint64_t)rem_a);
            }
            return;
        }
        mark_dirty_range(r, r_base, r_base + (size_t)end);
        mark_dirty_range(q, q_base, q_base + (size_t)end);
        return;
    }
    if (r->bytes == 8 && r->sign && q->bytes == 8 && q->sign) {
        int64_t *GLEAN_RESTRICT rp = (int64_t *)r->base_ptr + r_base;
        int64_t *GLEAN_RESTRICT qp = (int64_t *)q->base_ptr + q_base;
        for (size_t i = 0; i < (size_t)end; i++)
            trade_pair_i64_i64(&rp[i], &qp[i * q_stride], m, mu_m, sh_m, n, mu_n, sh_n);
        mark_dirty_range(r, r_base, r_base + (size_t)end);
        mark_dirty_range(q, q_base, q_base + ((size_t)end - 1u) * q_stride + 1u);
        return;
    }
    for (size_t i = 0; i < (size_t)end; i++) {
        const size_t ir = r_base + i * r_stride, iq = q_base + i * q_stride;
        const int64_t a = (int64_t)load_cell(r, ir), b = (int64_t)load_cell(q, iq);
        int64_t rem_a, rem_b, p, qv;
        const int64_t u = ediv_const(a, m, mu_m, sh_m, &rem_a);
        const int64_t w = ediv_const(b, n, mu_n, sh_n, &rem_b);
        const int ok1 = !__builtin_mul_overflow(u, n, &p) && !__builtin_add_overflow(p, rem_b, &p) && same(r->t, fit(r, (uint64_t)p), I64, (uint64_t)p);
        const int ok2 = !__builtin_mul_overflow(w, m, &qv) && !__builtin_add_overflow(qv, rem_a, &qv) && same(q->t, fit(q, (uint64_t)qv), I64, (uint64_t)qv);
        M.wrong += (uint64_t)(!ok1) + (uint64_t)(!ok2);
        store_cell(r, ir, (uint64_t)u * (uint64_t)n + (uint64_t)rem_b);
        store_cell(q, iq, (uint64_t)w * (uint64_t)m + (uint64_t)rem_a);
    }
}

static inline uint64_t vm_apply_act64(uint64_t a, uint64_t b, uint8_t act) {
    return act == ADD ? a + b : act == SUB ? a - b : a ^ b;
}
static inline uint32_t vm_apply_act32(uint32_t a, uint32_t b, uint8_t act) {
    return act == ADD ? a + b : act == SUB ? a - b : a ^ b;
}

static GN_NOINLINE void vm_exec_vec_symplectic_64(uint64_t *GLEAN_RESTRICT p, uint64_t *GLEAN_RESTRICT q,
                                                  int32_t end, uint8_t a0, uint8_t a1) {
    if (a0 == ADD && a1 == ADD) {
        for (int32_t i = 0; i < end; i++) { uint64_t pv = p[i] + q[i]; p[i] = pv; q[i] += pv; }
    } else if (a0 == SUB && a1 == SUB) {
        for (int32_t i = 0; i < end; i++) { uint64_t pv = p[i] - q[i]; p[i] = pv; q[i] -= pv; }
    } else if (a0 == ADD && a1 == SUB) {
        for (int32_t i = 0; i < end; i++) { uint64_t pv = p[i] + q[i]; p[i] = pv; q[i] -= pv; }
    } else if (a0 == SUB && a1 == ADD) {
        for (int32_t i = 0; i < end; i++) { uint64_t pv = p[i] - q[i]; p[i] = pv; q[i] += pv; }
    } else if (a0 == FLIP && a1 == FLIP) {
        for (int32_t i = 0; i < end; i++) { uint64_t pv = p[i] ^ q[i]; p[i] = pv; q[i] ^= pv; }
    } else {
        for (int32_t i = 0; i < end; i++) {
            const uint64_t pv = vm_apply_act64(p[i], q[i], a0);
            p[i] = pv;
            q[i] = vm_apply_act64(q[i], pv, a1);
        }
    }
}

static GN_NOINLINE void vm_exec_vec_symplectic_32(uint32_t *GLEAN_RESTRICT p, uint32_t *GLEAN_RESTRICT q,
                                                  int32_t end, uint8_t a0, uint8_t a1) {
    if (a0 == ADD && a1 == ADD) {
        for (int32_t i = 0; i < end; i++) { uint32_t pv = p[i] + q[i]; p[i] = pv; q[i] += pv; }
    } else if (a0 == SUB && a1 == SUB) {
        for (int32_t i = 0; i < end; i++) { uint32_t pv = p[i] - q[i]; p[i] = pv; q[i] -= pv; }
    } else if (a0 == ADD && a1 == SUB) {
        for (int32_t i = 0; i < end; i++) { uint32_t pv = p[i] + q[i]; p[i] = pv; q[i] -= pv; }
    } else if (a0 == SUB && a1 == ADD) {
        for (int32_t i = 0; i < end; i++) { uint32_t pv = p[i] - q[i]; p[i] = pv; q[i] += pv; }
    } else if (a0 == FLIP && a1 == FLIP) {
        for (int32_t i = 0; i < end; i++) { uint32_t pv = p[i] ^ q[i]; p[i] = pv; q[i] ^= pv; }
    } else {
        for (int32_t i = 0; i < end; i++) {
            const uint32_t pv = vm_apply_act32(p[i], q[i], a0);
            p[i] = pv;
            q[i] = vm_apply_act32(q[i], pv, a1);
        }
    }
}

static GN_NOINLINE void vm_exec_vec_samedst_64(uint64_t *GLEAN_RESTRICT dp, const uint64_t *s0, const uint64_t *s1,
                                               int32_t end, uint8_t a0, uint8_t a1) {
    if (a0 == FLIP && a1 == FLIP) {
        for (int32_t i = 0; i < end; i++) dp[i] ^= s0[i] ^ s1[i];
    } else if (a0 == ADD && a1 == ADD) {
        for (int32_t i = 0; i < end; i++) dp[i] += s0[i] + s1[i];
    } else if (a0 == SUB && a1 == SUB) {
        for (int32_t i = 0; i < end; i++) dp[i] -= s0[i] + s1[i];
    } else {
        for (int32_t i = 0; i < end; i++) dp[i] = vm_apply_act64(vm_apply_act64(dp[i], s0[i], a0), s1[i], a1);
    }
}

static GN_NOINLINE void vm_exec_vec_samedst_32(uint32_t *GLEAN_RESTRICT dp, const uint32_t *s0, const uint32_t *s1,
                                               int32_t end, uint8_t a0, uint8_t a1) {
    if (a0 == FLIP && a1 == FLIP) {
        for (int32_t i = 0; i < end; i++) dp[i] ^= s0[i] ^ s1[i];
    } else if (a0 == ADD && a1 == ADD) {
        for (int32_t i = 0; i < end; i++) dp[i] += s0[i] + s1[i];
    } else if (a0 == SUB && a1 == SUB) {
        for (int32_t i = 0; i < end; i++) dp[i] -= s0[i] + s1[i];
    } else {
        for (int32_t i = 0; i < end; i++) dp[i] = vm_apply_act32(vm_apply_act32(dp[i], s0[i], a0), s1[i], a1);
    }
}

static inline void vm_multi_rr_chunk(Reg *dst, const Reg *src, int32_t base, int32_t n, uint8_t act) {
    if (dst->bytes == 4 && src->bytes == 4) {
        uint32_t *GLEAN_RESTRICT dp = (uint32_t *)dst->base_ptr + base;
        const uint32_t *GLEAN_RESTRICT sp = (const uint32_t *)src->base_ptr + base;
        if (act == ADD) for (int32_t i = 0; i < n; i++) dp[i] += sp[i];
        else if (act == SUB) for (int32_t i = 0; i < n; i++) dp[i] -= sp[i];
        else for (int32_t i = 0; i < n; i++) dp[i] ^= sp[i];
    } else if (dst->bytes == 8 && src->bytes == 8) {
        uint64_t *GLEAN_RESTRICT dp = (uint64_t *)dst->base_ptr + base;
        const uint64_t *GLEAN_RESTRICT sp = (const uint64_t *)src->base_ptr + base;
        if (act == ADD) for (int32_t i = 0; i < n; i++) dp[i] += sp[i];
        else if (act == SUB) for (int32_t i = 0; i < n; i++) dp[i] -= sp[i];
        else for (int32_t i = 0; i < n; i++) dp[i] ^= sp[i];
    } else if (dst->bytes == 8 && src->bytes == 4) {
        uint64_t *GLEAN_RESTRICT dp = (uint64_t *)dst->base_ptr + base;
        if (src->sign) {
            const int32_t *GLEAN_RESTRICT sp = (const int32_t *)src->base_ptr + base;
            if (act == ADD) for (int32_t i = 0; i < n; i++) dp[i] += (uint64_t)(int64_t)sp[i];
            else if (act == SUB) for (int32_t i = 0; i < n; i++) dp[i] -= (uint64_t)(int64_t)sp[i];
            else for (int32_t i = 0; i < n; i++) dp[i] ^= (uint64_t)(int64_t)sp[i];
        } else {
            const uint32_t *GLEAN_RESTRICT sp = (const uint32_t *)src->base_ptr + base;
            if (act == ADD) for (int32_t i = 0; i < n; i++) dp[i] += sp[i];
            else if (act == SUB) for (int32_t i = 0; i < n; i++) dp[i] -= sp[i];
            else for (int32_t i = 0; i < n; i++) dp[i] ^= sp[i];
        }
    } else {
        uint32_t *GLEAN_RESTRICT dp = (uint32_t *)dst->base_ptr + base;
        const uint64_t *GLEAN_RESTRICT sp = (const uint64_t *)src->base_ptr + base;
        if (act == ADD) for (int32_t i = 0; i < n; i++) dp[i] += (uint32_t)sp[i];
        else if (act == SUB) for (int32_t i = 0; i < n; i++) dp[i] -= (uint32_t)sp[i];
        else for (int32_t i = 0; i < n; i++) dp[i] ^= (uint32_t)sp[i];
    }
}

static inline void vm_multi_const_chunk(Reg *dst, int32_t base, int32_t n, uint8_t act, uint64_t val) {
    if ((val & dst->ones) == 0u) return;
    if (dst->bytes == 4) {
        uint32_t *GLEAN_RESTRICT dp = (uint32_t *)dst->base_ptr + base;
        const uint32_t v = (uint32_t)val;
        if (act == ADD) for (int32_t i = 0; i < n; i++) dp[i] += v;
        else if (act == SUB) for (int32_t i = 0; i < n; i++) dp[i] -= v;
        else for (int32_t i = 0; i < n; i++) dp[i] ^= v;
    } else {
        uint64_t *GLEAN_RESTRICT dp = (uint64_t *)dst->base_ptr + base;
        if (act == ADD) for (int32_t i = 0; i < n; i++) dp[i] += val;
        else if (act == SUB) for (int32_t i = 0; i < n; i++) dp[i] -= val;
        else for (int32_t i = 0; i < n; i++) dp[i] ^= val;
    }
}

static inline void vm_multi_lcg_chunk(const VecLcgDesc *d, int32_t base, int32_t n, uint64_t sh_raw) {
    const uint64_t A = d->A, B = d->B, M1 = d->M1, C = d->C, M2 = d->M2;
    const uint64_t sh = sh_raw & d->sh_mask;
    if (d->dst->bytes == 4) {
        if (sh >= 32u) return;
        uint32_t *GLEAN_RESTRICT dp = (uint32_t *)d->dst->base_ptr + base;
        const uint32_t a32 = (uint32_t)A, b32 = (uint32_t)B, m1 = (uint32_t)M1, c32 = (uint32_t)C, m2 = (uint32_t)M2;
        const uint32_t sh32 = (uint32_t)sh, ub = (uint32_t)base;
        if (d->act == ADD) for (uint32_t i = 0; i < (uint32_t)n; i++) dp[i] += ((((((ub + i) * a32 + b32) & m1) | c32) << sh32) & m2);
        else if (d->act == SUB) for (uint32_t i = 0; i < (uint32_t)n; i++) dp[i] -= ((((((ub + i) * a32 + b32) & m1) | c32) << sh32) & m2);
        else for (uint32_t i = 0; i < (uint32_t)n; i++) dp[i] ^= ((((((ub + i) * a32 + b32) & m1) | c32) << sh32) & m2);
    } else {
        uint64_t *GLEAN_RESTRICT dp = (uint64_t *)d->dst->base_ptr + base;
        for (uint32_t i = 0; i < (uint32_t)n; i++) {
            const uint64_t k = (uint64_t)(base + (int32_t)i);
            const uint64_t core = ((k * A + B) & M1) | C;
            const uint64_t v = (d->sh_kind == NK_SHL_I ? I((uint32_t)core << sh) :
                                d->sh_kind == NK_SHL_U ? U((uint32_t)core << sh) : (core << sh)) & M2;
            if (d->act == ADD) dp[i] += v; else if (d->act == SUB) dp[i] -= v; else dp[i] ^= v;
        }
    }
}

static GN_NOINLINE void vm_exec_vec_multi(const VecMultiDesc *d, int32_t end, const uint64_t *regs) {
    if (end <= 0) return;
    const uint64_t uend = (uint64_t)end;
    uint64_t lim = UINT64_MAX;
    for (int j = 0; j < (int)d->nops; j++) {
        const VecMultiOp *op = &d->ops[j];
        if (op->dst->dim[0] < lim) lim = op->dst->dim[0];
        if (op->src && op->src->dim[0] < lim) lim = op->src->dim[0];
        if (op->src2 && op->src2->dim[0] < lim) lim = op->src2->dim[0];
    }
    if (uend > lim) {
        const uint64_t bad = d->up ? lim : uend - 1u;
        for (int j = 0; j < (int)d->nops; j++) {
            const VecMultiOp *op = &d->ops[j];
            if (op->src && bad >= op->src->dim[0]) past(op->src, bad, op->src->dim[0]);
            if (op->src2 && bad >= op->src2->dim[0]) past(op->src2, bad, op->src2->dim[0]);
            if (bad >= op->dst->dim[0]) past(op->dst, bad, op->dst->dim[0]);
        }
    }
    // Ultra-fast specialized 2-op kernels (symplectic leapfrog pair & same-dst dual-RR fusion)
    if (d->nops == 2u && d->ops[0].kind == VMK_RR && d->ops[1].kind == VMK_RR) {
        const VecMultiOp *o0 = &d->ops[0], *o1 = &d->ops[1];
        if (o0->dst == o1->src && o1->dst == o0->src && o0->dst->bytes == o1->dst->bytes) {
            if (o0->dst->bytes == 8)
                vm_exec_vec_symplectic_64((uint64_t *)o0->dst->base_ptr, (uint64_t *)o1->dst->base_ptr, end, o0->act, o1->act);
            else
                vm_exec_vec_symplectic_32((uint32_t *)o0->dst->base_ptr, (uint32_t *)o1->dst->base_ptr, end, o0->act, o1->act);
            mark_dirty_range(o0->dst, 0, (size_t)end);
            mark_dirty_range(o1->dst, 0, (size_t)end);
            return;
        }
        if (o0->dst == o1->dst && o0->dst->bytes == o0->src->bytes && o0->dst->bytes == o1->src->bytes) {
            if (o0->dst->bytes == 8)
                vm_exec_vec_samedst_64((uint64_t *)o0->dst->base_ptr, (const uint64_t *)o0->src->base_ptr,
                                       (const uint64_t *)o1->src->base_ptr, end, o0->act, o1->act);
            else
                vm_exec_vec_samedst_32((uint32_t *)o0->dst->base_ptr, (const uint32_t *)o0->src->base_ptr,
                                       (const uint32_t *)o1->src->base_ptr, end, o0->act, o1->act);
            mark_dirty_range(o0->dst, 0, (size_t)end);
            return;
        }
    }
    // General 64-element L1d-blocked fused multi-statement execution (exact intra-lane RAW/WAR parity)
    uint64_t cvals[VEC_MULTI_MAX], shvals[VEC_MULTI_MAX];
    int64_t inv0v[VEC_MULTI_MAX], inv1v[VEC_MULTI_MAX];
    for (int j = 0; j < (int)d->nops; j++) {
        const VecMultiOp *op = &d->ops[j];
        cvals[j] = op->kind == VMK_CONST ? regs[op->val_reg] : 0u;
        shvals[j] = op->kind == VMK_LCG ? (op->lcg.sh_is_const ? op->lcg.sh_k : regs[op->lcg.sh_slot]) : 0u;
        inv0v[j] = (op->kind == VMK_EXACT2 && !op->src) ? (int64_t)regs[op->inv0] : 0;
        inv1v[j] = (op->kind == VMK_EXACT2 && !op->src2) ? (int64_t)regs[op->inv1] : 0;
    }
    int64_t ea[64], eb[64], eout[64];
    for (int32_t base = 0; base < end; base += 64) {
        const int32_t n = (end - base) < 64 ? (end - base) : 64;
        for (int j = 0; j < (int)d->nops; j++) {
            const VecMultiOp *op = &d->ops[j];
            if (op->kind == VMK_RR) {
                vm_multi_rr_chunk(op->dst, op->src, base, n, op->act);
            } else if (op->kind == VMK_CONST) {
                vm_multi_const_chunk(op->dst, base, n, op->act, cvals[j]);
            } else if (op->kind == VMK_LCG) {
                vm_multi_lcg_chunk(&op->lcg, base, n, shvals[j]);
            } else if (op->kind == VMK_EXACT1) {
                vec_load_s64_chunk(op->src, base, n, ea);
                switch (op->ex_op) {
                case EX1_SQRTQ:  for (int32_t i = 0; i < n; i++) eout[i] = vm_sqrtq(ea[i]);     break;
                case EX1_LOG2Q:  for (int32_t i = 0; i < n; i++) eout[i] = glean_log2q(ea[i]);  break;
                case EX1_SQRTD:  for (int32_t i = 0; i < n; i++) eout[i] = glean_sqrtd(ea[i]);  break;
                case EX1_FTOD:   for (int32_t i = 0; i < n; i++) eout[i] = glean_ftod(ea[i]);   break;
                case EX1_DTOF:   for (int32_t i = 0; i < n; i++) eout[i] = glean_dtof(ea[i]);   break;
                case EX1_ITOF:   for (int32_t i = 0; i < n; i++) eout[i] = glean_itof(ea[i]);   break;
                case EX1_LTOF:   for (int32_t i = 0; i < n; i++) eout[i] = glean_ltof(ea[i]);   break;
                case EX1_ITOD:   for (int32_t i = 0; i < n; i++) eout[i] = glean_itod(ea[i]);   break;
                case EX1_LTOD:   for (int32_t i = 0; i < n; i++) eout[i] = glean_ltod(ea[i]);   break;
                case EX1_FTOI:   for (int32_t i = 0; i < n; i++) eout[i] = glean_ftoi(ea[i]);   break;
                case EX1_FTOL:   for (int32_t i = 0; i < n; i++) eout[i] = glean_ftol(ea[i]);   break;
                case EX1_DTOI:   for (int32_t i = 0; i < n; i++) eout[i] = glean_dtoi(ea[i]);   break;
                case EX1_DTOL:   for (int32_t i = 0; i < n; i++) eout[i] = glean_dtol(ea[i]);   break;
                case EX1_CLZ32:  for (int32_t i = 0; i < n; i++) eout[i] = glean_clz32(ea[i]);  break;
                case EX1_CLZ64:  for (int32_t i = 0; i < n; i++) eout[i] = glean_clz64(ea[i]);  break;
                case EX1_CTZ32:  for (int32_t i = 0; i < n; i++) eout[i] = glean_ctz32(ea[i]);  break;
                case EX1_CTZ64:  for (int32_t i = 0; i < n; i++) eout[i] = glean_ctz64(ea[i]);  break;
                case EX1_POPC32: for (int32_t i = 0; i < n; i++) eout[i] = glean_popc32(ea[i]); break;
                default:         for (int32_t i = 0; i < n; i++) eout[i] = glean_popc64(ea[i]); break;
                }
                vec_apply_u64_chunk(op->dst, base, n, op->act, eout);
            } else {
                if (op->src) vec_load_s64_chunk(op->src, base, n, ea);
                else { const int64_t v = inv0v[j]; for (int32_t i = 0; i < n; i++) ea[i] = v; }
                if (op->src2) vec_load_s64_chunk(op->src2, base, n, eb);
                else { const int64_t v = inv1v[j]; for (int32_t i = 0; i < n; i++) eb[i] = v; }
                switch (op->ex_op) {
                case EX2_MULQ:    for (int32_t i = 0; i < n; i++) eout[i] = glean_mulq(ea[i], eb[i]);    break;
                case EX2_DIVQ:    for (int32_t i = 0; i < n; i++) eout[i] = vm_divq(ea[i], eb[i]);       break;
                case EX2_HYPQ:    for (int32_t i = 0; i < n; i++) eout[i] = vm_hypq(ea[i], eb[i]);       break;
                case EX2_ROOTQ:   for (int32_t i = 0; i < n; i++) eout[i] = vm_rootq(ea[i], eb[i]);      break;
                case EX2_ADDF:    for (int32_t i = 0; i < n; i++) eout[i] = glean_addf(ea[i], eb[i]);    break;
                case EX2_SUBF:    for (int32_t i = 0; i < n; i++) eout[i] = glean_subf(ea[i], eb[i]);    break;
                case EX2_MULF:    for (int32_t i = 0; i < n; i++) eout[i] = glean_mulf(ea[i], eb[i]);    break;
                case EX2_DIVF:    for (int32_t i = 0; i < n; i++) eout[i] = glean_divf(ea[i], eb[i]);    break;
                case EX2_REMF:    for (int32_t i = 0; i < n; i++) eout[i] = glean_remf(ea[i], eb[i]);    break;
                case EX2_CMPF:    for (int32_t i = 0; i < n; i++) eout[i] = glean_cmpf(ea[i], eb[i]);    break;
                case EX2_ADDD:    for (int32_t i = 0; i < n; i++) eout[i] = glean_addd(ea[i], eb[i]);    break;
                case EX2_SUBD:    for (int32_t i = 0; i < n; i++) eout[i] = glean_subd(ea[i], eb[i]);    break;
                case EX2_MULD:    for (int32_t i = 0; i < n; i++) eout[i] = glean_muld(ea[i], eb[i]);    break;
                case EX2_DIVD:    for (int32_t i = 0; i < n; i++) eout[i] = glean_divd(ea[i], eb[i]);    break;
                case EX2_REMD:    for (int32_t i = 0; i < n; i++) eout[i] = glean_remd(ea[i], eb[i]);    break;
                case EX2_CMPD:    for (int32_t i = 0; i < n; i++) eout[i] = glean_cmpd(ea[i], eb[i]);    break;
                case EX2_MULHI64: for (int32_t i = 0; i < n; i++) eout[i] = glean_mulhi64(ea[i], eb[i]); break;
                case EX2_ROTL32:  for (int32_t i = 0; i < n; i++) eout[i] = glean_rotl32(ea[i], eb[i]);  break;
                case EX2_ROTR32:  for (int32_t i = 0; i < n; i++) eout[i] = glean_rotr32(ea[i], eb[i]);  break;
                case EX2_ROTL64:  for (int32_t i = 0; i < n; i++) eout[i] = glean_rotl64(ea[i], eb[i]);  break;
                default:          for (int32_t i = 0; i < n; i++) eout[i] = glean_rotr64(ea[i], eb[i]);  break;
                }
                vec_apply_u64_chunk(op->dst, base, n, op->act, eout);
            }
        }
    }
    for (int k = 0; k < (int)d->n_dirty; k++)
        mark_dirty_range(d->dirty_regs[k], 0, (size_t)end);
}

static inline void vm_multi_rr_ptr(unsigned char *d_ptr, int d_bytes, const unsigned char *s_ptr, int s_bytes, int s_sign, int32_t n, uint8_t act) {
    if (d_bytes == 4 && s_bytes == 4) {
        uint32_t *GLEAN_RESTRICT dp = (uint32_t *)d_ptr;
        const uint32_t *GLEAN_RESTRICT sp = (const uint32_t *)s_ptr;
        if (act == ADD) for (int32_t i = 0; i < n; i++) dp[i] += sp[i];
        else if (act == SUB) for (int32_t i = 0; i < n; i++) dp[i] -= sp[i];
        else for (int32_t i = 0; i < n; i++) dp[i] ^= sp[i];
    } else if (d_bytes == 8 && s_bytes == 8) {
        uint64_t *GLEAN_RESTRICT dp = (uint64_t *)d_ptr;
        const uint64_t *GLEAN_RESTRICT sp = (const uint64_t *)s_ptr;
        if (act == ADD) for (int32_t i = 0; i < n; i++) dp[i] += sp[i];
        else if (act == SUB) for (int32_t i = 0; i < n; i++) dp[i] -= sp[i];
        else for (int32_t i = 0; i < n; i++) dp[i] ^= sp[i];
    } else if (d_bytes == 8 && s_bytes == 4) {
        uint64_t *GLEAN_RESTRICT dp = (uint64_t *)d_ptr;
        if (s_sign) {
            const int32_t *GLEAN_RESTRICT sp = (const int32_t *)s_ptr;
            if (act == ADD) for (int32_t i = 0; i < n; i++) dp[i] += (uint64_t)(int64_t)sp[i];
            else if (act == SUB) for (int32_t i = 0; i < n; i++) dp[i] -= (uint64_t)(int64_t)sp[i];
            else for (int32_t i = 0; i < n; i++) dp[i] ^= (uint64_t)(int64_t)sp[i];
        } else {
            const uint32_t *GLEAN_RESTRICT sp = (const uint32_t *)s_ptr;
            if (act == ADD) for (int32_t i = 0; i < n; i++) dp[i] += sp[i];
            else if (act == SUB) for (int32_t i = 0; i < n; i++) dp[i] -= sp[i];
            else for (int32_t i = 0; i < n; i++) dp[i] ^= sp[i];
        }
    } else {
        uint32_t *GLEAN_RESTRICT dp = (uint32_t *)d_ptr;
        const uint64_t *GLEAN_RESTRICT sp = (const uint64_t *)s_ptr;
        if (act == ADD) for (int32_t i = 0; i < n; i++) dp[i] += (uint32_t)sp[i];
        else if (act == SUB) for (int32_t i = 0; i < n; i++) dp[i] -= (uint32_t)sp[i];
        else for (int32_t i = 0; i < n; i++) dp[i] ^= (uint32_t)sp[i];
    }
}

static inline void vm_multi_const_ptr(unsigned char *d_ptr, int d_bytes, uint64_t ones, int32_t n, uint8_t act, uint64_t val) {
    if ((val & ones) == 0u) return;
    if (d_bytes == 4) {
        uint32_t *GLEAN_RESTRICT dp = (uint32_t *)d_ptr;
        const uint32_t v = (uint32_t)val;
        if (act == ADD) for (int32_t i = 0; i < n; i++) dp[i] += v;
        else if (act == SUB) for (int32_t i = 0; i < n; i++) dp[i] -= v;
        else for (int32_t i = 0; i < n; i++) dp[i] ^= v;
    } else {
        uint64_t *GLEAN_RESTRICT dp = (uint64_t *)d_ptr;
        if (act == ADD) for (int32_t i = 0; i < n; i++) dp[i] += val;
        else if (act == SUB) for (int32_t i = 0; i < n; i++) dp[i] -= val;
        else for (int32_t i = 0; i < n; i++) dp[i] ^= val;
    }
}

static GN_NOINLINE void vm_exec_vec2_row_multi(const Vec2MultiDesc *d, int32_t end_x, const uint64_t *regs) {
    if (end_x <= 0) return;
    const uint64_t ux = (uint64_t)end_x;
    unsigned char *dptrs[VEC_MULTI_MAX];
    const unsigned char *sptrs[VEC_MULTI_MAX];
    size_t doffs[VEC_MULTI_MAX];
    uint64_t cvals[VEC_MULTI_MAX];
    uint64_t lim_x = UINT64_MAX;
    for (int j = 0; j < (int)d->nops; j++) {
        const Vec2MultiOp *op = &d->ops[j];
        const uint64_t dy = regs[op->dy_reg];
        if (op->kind == VMK_RR) {
            const uint64_t sy = regs[op->sy_reg];
            if (sy >= op->src->dim[0]) past(op->src, sy, op->src->dim[0]);
            if (op->src->dim[1] < lim_x) lim_x = op->src->dim[1];
            sptrs[j] = op->src->base_ptr + (size_t)(sy * op->src->dim[1]) * (size_t)op->src->bytes;
            cvals[j] = 0u;
        } else {
            sptrs[j] = NULL;
            cvals[j] = regs[op->val_reg];
        }
        if (dy >= op->dst->dim[0]) past(op->dst, dy, op->dst->dim[0]);
        if (op->dst->dim[1] < lim_x) lim_x = op->dst->dim[1];
        doffs[j] = (size_t)(dy * op->dst->dim[1]);
        dptrs[j] = op->dst->base_ptr + doffs[j] * (size_t)op->dst->bytes;
    }
    if (ux > lim_x) {
        const uint64_t bad = d->up_x ? lim_x : ux - 1u;
        for (int j = 0; j < (int)d->nops; j++) {
            const Vec2MultiOp *op = &d->ops[j];
            if (op->src && bad >= op->src->dim[1]) past(op->src, bad, op->src->dim[1]);
            if (bad >= op->dst->dim[1]) past(op->dst, bad, op->dst->dim[1]);
        }
    }
    if (d->nops == 2u && d->ops[0].kind == VMK_RR && d->ops[1].kind == VMK_RR) {
        const Vec2MultiOp *o0 = &d->ops[0], *o1 = &d->ops[1];
        if (dptrs[0] == sptrs[1] && dptrs[1] == sptrs[0] && o0->dst->bytes == o1->dst->bytes) {
            if (o0->dst->bytes == 8)
                vm_exec_vec_symplectic_64((uint64_t *)dptrs[0], (uint64_t *)dptrs[1], end_x, o0->act, o1->act);
            else
                vm_exec_vec_symplectic_32((uint32_t *)dptrs[0], (uint32_t *)dptrs[1], end_x, o0->act, o1->act);
            mark_dirty_range(o0->dst, doffs[0], doffs[0] + (size_t)end_x);
            mark_dirty_range(o1->dst, doffs[1], doffs[1] + (size_t)end_x);
            return;
        }
        if (dptrs[0] == dptrs[1] && o0->dst->bytes == o0->src->bytes && o0->dst->bytes == o1->src->bytes) {
            if (o0->dst->bytes == 8)
                vm_exec_vec_samedst_64((uint64_t *)dptrs[0], (const uint64_t *)sptrs[0], (const uint64_t *)sptrs[1], end_x, o0->act, o1->act);
            else
                vm_exec_vec_samedst_32((uint32_t *)dptrs[0], (const uint32_t *)sptrs[0], (const uint32_t *)sptrs[1], end_x, o0->act, o1->act);
            mark_dirty_range(o0->dst, doffs[0], doffs[0] + (size_t)end_x);
            return;
        }
    }
    for (int32_t base = 0; base < end_x; base += 64) {
        const int32_t n = (end_x - base) < 64 ? (end_x - base) : 64;
        for (int j = 0; j < (int)d->nops; j++) {
            const Vec2MultiOp *op = &d->ops[j];
            if (op->kind == VMK_RR) {
                vm_multi_rr_ptr(dptrs[j] + (size_t)base * (size_t)op->dst->bytes, op->dst->bytes,
                                sptrs[j] + (size_t)base * (size_t)op->src->bytes, op->src->bytes, op->src->sign, n, op->act);
            } else {
                vm_multi_const_ptr(dptrs[j] + (size_t)base * (size_t)op->dst->bytes, op->dst->bytes, op->dst->ones, n, op->act, cvals[j]);
            }
        }
    }
    for (int j = 0; j < (int)d->nops; j++)
        mark_dirty_range(d->ops[j].dst, doffs[j], doffs[j] + (size_t)end_x);
}

static GN_NOINLINE void vm_exec_vec2_plane_multi(const Vec2MultiDesc *d, int32_t end_y, int32_t end_x, const uint64_t *regs) {
    if (end_y <= 0 || end_x <= 0) return;
    const uint64_t uy = (uint64_t)end_y, ux = (uint64_t)end_x;
    uint64_t lim_y = UINT64_MAX, lim_x = UINT64_MAX;
    int all_contig = 1;
    for (int j = 0; j < (int)d->nops; j++) {
        const Vec2MultiOp *op = &d->ops[j];
        if (op->dst->dim[0] < lim_y) lim_y = op->dst->dim[0];
        if (op->dst->dim[1] < lim_x) lim_x = op->dst->dim[1];
        if (op->dst->dim[1] != ux) all_contig = 0;
        if (op->src) {
            if (op->src->dim[0] < lim_y) lim_y = op->src->dim[0];
            if (op->src->dim[1] < lim_x) lim_x = op->src->dim[1];
            if (op->src->dim[1] != ux) all_contig = 0;
        }
    }
    if (!d->up_y && uy > lim_y) {
        const uint64_t bad = uy - 1u;
        for (int j = 0; j < (int)d->nops; j++) {
            const Vec2MultiOp *op = &d->ops[j];
            if (op->src && bad >= op->src->dim[0]) past(op->src, bad, op->src->dim[0]);
            if (bad >= op->dst->dim[0]) past(op->dst, bad, op->dst->dim[0]);
        }
    }
    if (ux > lim_x) {
        const uint64_t bad = d->up_x ? lim_x : ux - 1u;
        for (int j = 0; j < (int)d->nops; j++) {
            const Vec2MultiOp *op = &d->ops[j];
            if (op->src && bad >= op->src->dim[1]) past(op->src, bad, op->src->dim[1]);
            if (bad >= op->dst->dim[1]) past(op->dst, bad, op->dst->dim[1]);
        }
    }
    if (uy > lim_y) {
        for (int j = 0; j < (int)d->nops; j++) {
            const Vec2MultiOp *op = &d->ops[j];
            if (op->src && lim_y >= op->src->dim[0]) past(op->src, lim_y, op->src->dim[0]);
            if (lim_y >= op->dst->dim[0]) past(op->dst, lim_y, op->dst->dim[0]);
        }
    }
    uint64_t cvals[VEC_MULTI_MAX];
    for (int j = 0; j < (int)d->nops; j++) cvals[j] = d->ops[j].kind == VMK_CONST ? regs[d->ops[j].val_reg] : 0u;
    if (all_contig) {
        const size_t total = (size_t)end_y * (size_t)end_x;
        if (d->nops == 2u && d->ops[0].kind == VMK_RR && d->ops[1].kind == VMK_RR && total <= (size_t)INT32_MAX) {
            const Vec2MultiOp *o0 = &d->ops[0], *o1 = &d->ops[1];
            if (o0->dst == o1->src && o1->dst == o0->src && o0->dst->bytes == o1->dst->bytes) {
                if (o0->dst->bytes == 8)
                    vm_exec_vec_symplectic_64((uint64_t *)o0->dst->base_ptr, (uint64_t *)o1->dst->base_ptr, (int32_t)total, o0->act, o1->act);
                else
                    vm_exec_vec_symplectic_32((uint32_t *)o0->dst->base_ptr, (uint32_t *)o1->dst->base_ptr, (int32_t)total, o0->act, o1->act);
                mark_dirty_range(o0->dst, 0, total);
                mark_dirty_range(o1->dst, 0, total);
                return;
            }
            if (o0->dst == o1->dst && o0->dst->bytes == o0->src->bytes && o0->dst->bytes == o1->src->bytes) {
                if (o0->dst->bytes == 8)
                    vm_exec_vec_samedst_64((uint64_t *)o0->dst->base_ptr, (const uint64_t *)o0->src->base_ptr,
                                           (const uint64_t *)o1->src->base_ptr, (int32_t)total, o0->act, o1->act);
                else
                    vm_exec_vec_samedst_32((uint32_t *)o0->dst->base_ptr, (const uint32_t *)o0->src->base_ptr,
                                           (const uint32_t *)o1->src->base_ptr, (int32_t)total, o0->act, o1->act);
                mark_dirty_range(o0->dst, 0, total);
                return;
            }
        }
        for (size_t base = 0; base < total; base += 64u) {
            const int32_t n = (total - base) < 64u ? (int32_t)(total - base) : 64;
            for (int j = 0; j < (int)d->nops; j++) {
                const Vec2MultiOp *op = &d->ops[j];
                if (op->kind == VMK_RR) {
                    vm_multi_rr_ptr(op->dst->base_ptr + base * (size_t)op->dst->bytes, op->dst->bytes,
                                    op->src->base_ptr + base * (size_t)op->src->bytes, op->src->bytes, op->src->sign, n, op->act);
                } else {
                    vm_multi_const_ptr(op->dst->base_ptr + base * (size_t)op->dst->bytes, op->dst->bytes, op->dst->ones, n, op->act, cvals[j]);
                }
            }
        }
        for (int k = 0; k < (int)d->n_dirty; k++)
            mark_dirty_range(d->dirty_regs[k], 0, total);
        return;
    }
    for (int32_t y = 0; y < end_y; y++) {
        for (int32_t base = 0; base < end_x; base += 64) {
            const int32_t n = (end_x - base) < 64 ? (end_x - base) : 64;
            for (int j = 0; j < (int)d->nops; j++) {
                const Vec2MultiOp *op = &d->ops[j];
                const size_t doff = (size_t)y * (size_t)op->dst->dim[1] + (size_t)base;
                if (op->kind == VMK_RR) {
                    const size_t soff = (size_t)y * (size_t)op->src->dim[1] + (size_t)base;
                    vm_multi_rr_ptr(op->dst->base_ptr + doff * (size_t)op->dst->bytes, op->dst->bytes,
                                    op->src->base_ptr + soff * (size_t)op->src->bytes, op->src->bytes, op->src->sign, n, op->act);
                } else {
                    vm_multi_const_ptr(op->dst->base_ptr + doff * (size_t)op->dst->bytes, op->dst->bytes, op->dst->ones, n, op->act, cvals[j]);
                }
            }
        }
    }
    for (int k = 0; k < (int)d->n_dirty; k++)
        mark_dirty_range(d->dirty_regs[k], 0, (size_t)end_y * (size_t)d->dirty_regs[k]->dim[1]);
}

// ARCH-13: Exact O(log K) Koopman SL(2) affine matrix power over (Z / 2^w Z)^2 (zero signed UB)
typedef struct { uint64_t m00, m01, t0, m10, m11, t1; } Sl2Mat64;
typedef struct { uint32_t m00, m01, t0, m10, m11, t1; } Sl2Mat32;

static inline Sl2Mat64 sl2_mul64(Sl2Mat64 b, Sl2Mat64 a) {
    return (Sl2Mat64){
        .m00 = b.m00 * a.m00 + b.m01 * a.m10,
        .m01 = b.m00 * a.m01 + b.m01 * a.m11,
        .t0  = b.m00 * a.t0  + b.m01 * a.t1 + b.t0,
        .m10 = b.m10 * a.m00 + b.m11 * a.m10,
        .m11 = b.m10 * a.m01 + b.m11 * a.m11,
        .t1  = b.m10 * a.t0  + b.m11 * a.t1 + b.t1
    };
}
static inline Sl2Mat32 sl2_mul32(Sl2Mat32 b, Sl2Mat32 a) {
    return (Sl2Mat32){
        .m00 = b.m00 * a.m00 + b.m01 * a.m10,
        .m01 = b.m00 * a.m01 + b.m01 * a.m11,
        .t0  = b.m00 * a.t0  + b.m01 * a.t1 + b.t0,
        .m10 = b.m10 * a.m00 + b.m11 * a.m10,
        .m11 = b.m10 * a.m01 + b.m11 * a.m11,
        .t1  = b.m10 * a.t0  + b.m11 * a.t1 + b.t1
    };
}
static Sl2Mat64 vm_sl2_pow_u64(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t k) {
    Sl2Mat64 r = {1u, 0u, 0u, 0u, 1u, 0u};
    Sl2Mat64 p = {1u, a, c, b, 1u + a * b, b * c + d};
    while (k) {
        if (k & 1u) r = sl2_mul64(p, r);
        k >>= 1;
        if (k) p = sl2_mul64(p, p);
    }
    return r;
}
static Sl2Mat32 vm_sl2_pow_u32(uint32_t a, uint32_t b, uint32_t c, uint32_t d, uint64_t k) {
    Sl2Mat32 r = {1u, 0u, 0u, 0u, 1u, 0u};
    Sl2Mat32 p = {1u, a, c, b, 1u + a * b, b * c + d};
    while (k) {
        if (k & 1u) r = sl2_mul32(p, r);
        k >>= 1;
        if (k) p = sl2_mul32(p, p);
    }
    return r;
}
static inline void vm_sl2_eval_params(const Sl2Desc *d, const uint64_t *regs,
                                      uint64_t *ae, uint64_t *be, uint64_t *ce, uint64_t *de) {
    uint64_t a = d->has_a ? regs[d->a_reg] : 1u;
    uint64_t b = d->has_b ? regs[d->b_reg] : 1u;
    uint64_t c = d->has_c ? regs[d->c_reg] : 0u;
    uint64_t dv = d->has_d ? regs[d->d_reg] : 0u;
    if (d->a_neg) a = 0u - a;
    if (d->b_neg) b = 0u - b;
    if (d->c_neg) c = 0u - c;
    if (d->d_neg) dv = 0u - dv;
    if (d->act0 == SUB) { a = 0u - a; c = 0u - c; }
    if (d->act1 == SUB) { b = 0u - b; dv = 0u - dv; }
    *ae = a; *be = b; *ce = c; *de = dv;
}
static GN_NOINLINE void vm_exec_rungs_sl2(const Sl2Desc *d, uint64_t k_raw, const uint64_t *regs) {
    uint64_t k;
    if (d->is_rungs_mask) {
        k = (uint64_t)popcnt64(k_raw & UINT64_C(0x7FFFFFFFFFFFFFFF));
    } else {
        const int32_t end = (int32_t)k_raw;
        if (end <= 0) return;
        k = (uint64_t)end;
    }
    if (!k) return;
    const uint64_t ix0 = regs[d->ix0_reg], ix1 = regs[d->ix1_reg];
    if (ix1 >= d->r1->dim[0]) past(d->r1, ix1, d->r1->dim[0]);
    if (ix0 >= d->r0->dim[0]) past(d->r0, ix0, d->r0->dim[0]);
    uint64_t ae, be, ce, de;
    vm_sl2_eval_params(d, regs, &ae, &be, &ce, &de);
    if (d->r0->bytes == 8) {
        uint64_t *p0 = (uint64_t *)d->r0->base_ptr + ix0;
        uint64_t *p1 = (uint64_t *)d->r1->base_ptr + ix1;
        const Sl2Mat64 m = vm_sl2_pow_u64(ae, be, ce, de, k);
        const uint64_t x0 = *p0, y0 = *p1;
        *p0 = m.m00 * x0 + m.m01 * y0 + m.t0;
        *p1 = m.m10 * x0 + m.m11 * y0 + m.t1;
    } else {
        uint32_t *p0 = (uint32_t *)d->r0->base_ptr + ix0;
        uint32_t *p1 = (uint32_t *)d->r1->base_ptr + ix1;
        const Sl2Mat32 m = vm_sl2_pow_u32((uint32_t)ae, (uint32_t)be, (uint32_t)ce, (uint32_t)de, k);
        const uint32_t x0 = *p0, y0 = *p1;
        *p0 = m.m00 * x0 + m.m01 * y0 + m.t0;
        *p1 = m.m10 * x0 + m.m11 * y0 + m.t1;
    }
    mark_dirty(d->r0, (size_t)ix0);
    mark_dirty(d->r1, (size_t)ix1);
}
static GN_NOINLINE void vm_exec_vec_sl2_step(const Sl2Desc *d, int32_t end, const uint64_t *regs) {
    if (end <= 0) return;
    const uint64_t uend = (uint64_t)end;
    const uint64_t lim = d->r0->dim[0] < d->r1->dim[0] ? d->r0->dim[0] : d->r1->dim[0];
    if (uend > lim) {
        const uint64_t bad = d->up ? lim : uend - 1u;
        if (bad >= d->r1->dim[0]) past(d->r1, bad, d->r1->dim[0]);
        past(d->r0, bad, d->r0->dim[0]);
    }
    uint64_t ae, be, ce, de;
    vm_sl2_eval_params(d, regs, &ae, &be, &ce, &de);
    if (d->r0->bytes == 8) {
        uint64_t *GLEAN_RESTRICT xp = (uint64_t *)d->r0->base_ptr;
        uint64_t *GLEAN_RESTRICT yp = (uint64_t *)d->r1->base_ptr;
        for (int32_t i = 0; i < end; i++) {
            const uint64_t xv = xp[i] + ae * yp[i] + ce;
            xp[i] = xv;
            yp[i] = yp[i] + be * xv + de;
        }
    } else {
        uint32_t *GLEAN_RESTRICT xp = (uint32_t *)d->r0->base_ptr;
        uint32_t *GLEAN_RESTRICT yp = (uint32_t *)d->r1->base_ptr;
        const uint32_t a32 = (uint32_t)ae, b32 = (uint32_t)be, c32 = (uint32_t)ce, d32 = (uint32_t)de;
        for (int32_t i = 0; i < end; i++) {
            const uint32_t xv = xp[i] + a32 * yp[i] + c32;
            xp[i] = xv;
            yp[i] = yp[i] + b32 * xv + d32;
        }
    }
    mark_dirty_range(d->r0, 0, (size_t)end);
    mark_dirty_range(d->r1, 0, (size_t)end);
}

static GN_NOINLINE void vm_exec_vec_sl2_jump(const Sl2Desc *d, int32_t k_steps, int32_t end, const uint64_t *regs) {
    if (k_steps <= 0 || end <= 0) return;
    const uint64_t uend = (uint64_t)end;
    const uint64_t lim = d->r0->dim[0] < d->r1->dim[0] ? d->r0->dim[0] : d->r1->dim[0];
    if (uend > lim) {
        const uint64_t bad = d->up ? lim : uend - 1u;
        if (bad >= d->r1->dim[0]) past(d->r1, bad, d->r1->dim[0]);
        past(d->r0, bad, d->r0->dim[0]);
    }
    uint64_t ae, be, ce, de;
    vm_sl2_eval_params(d, regs, &ae, &be, &ce, &de);
    if (d->r0->bytes == 8) {
        const Sl2Mat64 m = vm_sl2_pow_u64(ae, be, ce, de, (uint64_t)k_steps);
        if (m.m00 == 1u && m.m01 == 0u && m.t0 == 0u && m.m10 == 0u && m.m11 == 1u && m.t1 == 0u) return;
        uint64_t *GLEAN_RESTRICT xp = (uint64_t *)d->r0->base_ptr;
        uint64_t *GLEAN_RESTRICT yp = (uint64_t *)d->r1->base_ptr;
        const uint64_t m00 = m.m00, m01 = m.m01, t0 = m.t0, m10 = m.m10, m11 = m.m11, t1 = m.t1;
        for (int32_t i = 0; i < end; i++) {
            const uint64_t x0 = xp[i], y0 = yp[i];
            xp[i] = m00 * x0 + m01 * y0 + t0;
            yp[i] = m10 * x0 + m11 * y0 + t1;
        }
    } else {
        const Sl2Mat32 m = vm_sl2_pow_u32((uint32_t)ae, (uint32_t)be, (uint32_t)ce, (uint32_t)de, (uint64_t)k_steps);
        if (m.m00 == 1u && m.m01 == 0u && m.t0 == 0u && m.m10 == 0u && m.m11 == 1u && m.t1 == 0u) return;
        uint32_t *GLEAN_RESTRICT xp = (uint32_t *)d->r0->base_ptr;
        uint32_t *GLEAN_RESTRICT yp = (uint32_t *)d->r1->base_ptr;
        const uint32_t m00 = m.m00, m01 = m.m01, t0 = m.t0, m10 = m.m10, m11 = m.m11, t1 = m.t1;
        for (int32_t i = 0; i < end; i++) {
            const uint32_t x0 = xp[i], y0 = yp[i];
            xp[i] = m00 * x0 + m01 * y0 + t0;
            yp[i] = m10 * x0 + m11 * y0 + t1;
        }
    }
    mark_dirty_range(d->r0, 0, (size_t)end);
    mark_dirty_range(d->r1, 0, (size_t)end);
}

static inline uint64_t vm_eval_arr_mod_raw(uint64_t v, const ArrModDesc *m) {
    v &= m->mask;
    if (m->mod_op == AMOD_ADD) v += m->k;
    else if (m->mod_op == AMOD_SUB) v -= m->k;
    else if (m->mod_op == AMOD_XOR) v ^= m->k;
    else if (m->mod_op == AMOD_OR) v |= m->k;
    if (m->wrap32 == 1u) return (uint32_t)v;
    if (m->wrap32 == 2u) return (uint64_t)(int64_t)(int32_t)v;
    return v;
}

static inline uint64_t vm_eval_arr_mod(const ArrModDesc *m, size_t i) {
    const Reg *r = m->r;
    uint64_t v;
    if (r->bytes == 4 && !r->sign) v = ((const uint32_t *)r->base_ptr)[i];
    else if (r->bytes == 8) v = ((const uint64_t *)r->base_ptr)[i];
    else v = load_cell(r, i);
    return vm_eval_arr_mod_raw(v, m);
}

static GN_NOINLINE void vm_exec_vec_sl2_arr(const VecSl2ArrDesc *d, int32_t end, const uint64_t *regs) {
    if (end <= 0) return;
    const uint64_t uend = (uint64_t)end;
    uint64_t lim = UINT64_MAX;
    for (int j = 0; j < (int)d->nops; j++) {
        const VecSl2ArrOp *op = &d->ops[j];
        if (op->dst->dim[0] < lim) lim = op->dst->dim[0];
        if (op->src->dim[0] < lim) lim = op->src->dim[0];
        if (op->has_am && op->am.r->dim[0] < lim) lim = op->am.r->dim[0];
        if (op->has_cm && op->cm.r->dim[0] < lim) lim = op->cm.r->dim[0];
    }
    if (uend > lim) {
        const uint64_t bad = d->up ? lim : uend - 1u;
        for (int j = 0; j < (int)d->nops; j++) {
            const VecSl2ArrOp *op = &d->ops[j];
            if (bad >= op->src->dim[0]) past(op->src, bad, op->src->dim[0]);
            if (op->has_am && bad >= op->am.r->dim[0]) past(op->am.r, bad, op->am.r->dim[0]);
            if (op->has_cm && bad >= op->cm.r->dim[0]) past(op->cm.r, bad, op->cm.r->dim[0]);
            if (bad >= op->dst->dim[0]) past(op->dst, bad, op->dst->dim[0]);
        }
    }
    uint64_t a_inv[VEC_MULTI_MAX], c_inv[VEC_MULTI_MAX];
    for (int j = 0; j < (int)d->nops; j++) {
        const VecSl2ArrOp *op = &d->ops[j];
        uint64_t av = op->has_a_inv ? regs[op->a_inv_reg] : 1u;
        if (op->a_neg) av = 0u - av;
        uint64_t cv = op->has_c_inv ? regs[op->c_inv_reg] : 0u;
        if (op->c_inv_neg) cv = 0u - cv;
        a_inv[j] = av;
        c_inv[j] = cv;
    }
    for (int32_t base = 0; base < end; base += 64) {
        const int32_t n = (end - base) < 64 ? (end - base) : 64;
        for (int j = 0; j < (int)d->nops; j++) {
            const VecSl2ArrOp *op = &d->ops[j];
            const int sub = (op->act == SUB);
            if (op->dst->bytes == 8) {
                uint64_t *GLEAN_RESTRICT dp = (uint64_t *)op->dst->base_ptr + base;
                const uint64_t *GLEAN_RESTRICT sp = (const uint64_t *)op->src->base_ptr + base;
                const uint64_t av0 = a_inv[j], cv0 = c_inv[j];
                if (op->has_am && op->has_cm && !op->a_neg && !op->cm_neg &&
                    op->am.r->bytes == 4 && !op->am.r->sign && op->cm.r->bytes == 4 && !op->cm.r->sign) {
                    const uint32_t *GLEAN_RESTRICT ap = (const uint32_t *)op->am.r->base_ptr + base;
                    const uint32_t *GLEAN_RESTRICT cp = (const uint32_t *)op->cm.r->base_ptr + base;
                    const ArrModDesc am = op->am, cm = op->cm;
                    if (!sub) {
                        for (int32_t i = 0; i < n; i++)
                            dp[i] += sp[i] * vm_eval_arr_mod_raw(ap[i], &am) + vm_eval_arr_mod_raw(cp[i], &cm) + cv0;
                    } else {
                        for (int32_t i = 0; i < n; i++)
                            dp[i] -= sp[i] * vm_eval_arr_mod_raw(ap[i], &am) + vm_eval_arr_mod_raw(cp[i], &cm) + cv0;
                    }
                } else {
                    for (int32_t i = 0; i < n; i++) {
                        const size_t idx = (size_t)(base + i);
                        uint64_t a = op->has_am ? vm_eval_arr_mod(&op->am, idx) : av0;
                        if (op->has_am && op->a_neg) a = 0u - a;
                        uint64_t rhs = sp[i] * a;
                        if (op->has_cm) {
                            const uint64_t cmv = vm_eval_arr_mod(&op->cm, idx);
                            rhs = op->cm_neg ? (rhs - cmv) : (rhs + cmv);
                        }
                        rhs += cv0;
                        dp[i] = sub ? (dp[i] - rhs) : (dp[i] + rhs);
                    }
                }
            } else {
                uint32_t *GLEAN_RESTRICT dp = (uint32_t *)op->dst->base_ptr + base;
                const uint32_t *GLEAN_RESTRICT sp = (const uint32_t *)op->src->base_ptr + base;
                const uint32_t av0 = (uint32_t)a_inv[j], cv0 = (uint32_t)c_inv[j];
                if (op->has_am && op->has_cm && !op->a_neg && !op->cm_neg &&
                    op->am.r->bytes == 4 && !op->am.r->sign && op->cm.r->bytes == 4 && !op->cm.r->sign) {
                    const uint32_t *GLEAN_RESTRICT ap = (const uint32_t *)op->am.r->base_ptr + base;
                    const uint32_t *GLEAN_RESTRICT cp = (const uint32_t *)op->cm.r->base_ptr + base;
                    const ArrModDesc am = op->am, cm = op->cm;
                    if (!sub) {
                        for (int32_t i = 0; i < n; i++)
                            dp[i] += sp[i] * (uint32_t)vm_eval_arr_mod_raw(ap[i], &am) + (uint32_t)vm_eval_arr_mod_raw(cp[i], &cm) + cv0;
                    } else {
                        for (int32_t i = 0; i < n; i++)
                            dp[i] -= sp[i] * (uint32_t)vm_eval_arr_mod_raw(ap[i], &am) + (uint32_t)vm_eval_arr_mod_raw(cp[i], &cm) + cv0;
                    }
                } else {
                    for (int32_t i = 0; i < n; i++) {
                        const size_t idx = (size_t)(base + i);
                        uint32_t a = op->has_am ? (uint32_t)vm_eval_arr_mod(&op->am, idx) : av0;
                        if (op->has_am && op->a_neg) a = 0u - a;
                        uint32_t rhs = sp[i] * a;
                        if (op->has_cm) {
                            const uint32_t cmv = (uint32_t)vm_eval_arr_mod(&op->cm, idx);
                            rhs = op->cm_neg ? (rhs - cmv) : (rhs + cmv);
                        }
                        rhs += cv0;
                        dp[i] = sub ? (dp[i] - rhs) : (dp[i] + rhs);
                    }
                }
            }
        }
    }
    for (int k = 0; k < (int)d->n_dirty; k++)
        mark_dirty_range(d->dirty_regs[k], 0, (size_t)end);
}

static GN_NOINLINE void vm_exec_rungs_multi_o1(const RungsMultiDesc *d, uint64_t delta, const uint64_t *regs) {
    const uint64_t mask63 = delta & UINT64_C(0x7FFFFFFFFFFFFFFF);
    if (!mask63) return;
    const uint64_t mask32 = delta & UINT32_MAX;
    const uint32_t mult32 = (uint32_t)mask32;
    for (int j = 0; j < (int)d->nops; j++) {
        const RungsMultiOp *op = &d->ops[j];
        if (op->kind == RMK_SCALAR) {
            const uint64_t mult = op->cap32 ? mask32 : mask63;
            const uint64_t ix = regs[op->ix_reg];
            if (ix >= op->dst->dim[0]) past(op->dst, ix, op->dst->dim[0]);
            if (!mult) continue;
            const uint64_t dv = regs[op->base_reg] * mult;
            if ((dv & op->dst->ones) == 0u) continue;
            if (op->dst->bytes == 8) {
                uint64_t *p = (uint64_t *)op->dst->base_ptr + ix;
                *p = (op->act == ADD) ? (*p + dv) : (*p - dv);
            } else {
                uint32_t *p = (uint32_t *)op->dst->base_ptr + ix;
                *p = (op->act == ADD) ? (*p + (uint32_t)dv) : (*p - (uint32_t)dv);
            }
            mark_dirty(op->dst, (size_t)ix);
        } else if (op->kind == RMK_VEC_LCG) {
            const int32_t end = (int32_t)regs[op->ix_reg];
            if (end <= 0) continue;
            const uint64_t uend = (uint64_t)end;
            if (uend > op->dst->dim[0]) {
                const uint64_t bad = op->up ? op->dst->dim[0] : uend - 1u;
                past(op->dst, bad, op->dst->dim[0]);
            }
            if (!mult32) continue;
            uint32_t *GLEAN_RESTRICT dp = (uint32_t *)op->dst->base_ptr;
            const uint32_t a = op->a_lo, bv = op->b, cv = op->c, m1 = op->m1;
            uint32_t acc = bv;
            if (m1 == UINT32_MAX) {
                if (op->act == ADD) {
                    for (int32_t i = 0; i < end; i++) { dp[i] += (acc | cv) * mult32; acc += a; }
                } else {
                    for (int32_t i = 0; i < end; i++) { dp[i] -= (acc | cv) * mult32; acc += a; }
                }
            } else {
                if (op->act == ADD) {
                    for (int32_t i = 0; i < end; i++) { dp[i] += ((acc & m1) | cv) * mult32; acc += a; }
                } else {
                    for (int32_t i = 0; i < end; i++) { dp[i] -= ((acc & m1) | cv) * mult32; acc += a; }
                }
            }
            mark_dirty_range(op->dst, 0, (size_t)end);
        } else {
            const int32_t end = (int32_t)regs[op->ix_reg];
            if (end <= 0) continue;
            const uint64_t uend = (uint64_t)end;
            const uint64_t lim = op->dst->dim[0] < op->idx_reg->dim[0] ? op->dst->dim[0] : op->idx_reg->dim[0];
            if (uend > lim) {
                const uint64_t bad = op->up ? lim : uend - 1u;
                if (bad >= op->idx_reg->dim[0]) past(op->idx_reg, bad, op->idx_reg->dim[0]);
                past(op->dst, bad, op->dst->dim[0]);
            }
            if (!mult32) continue;
            uint32_t *GLEAN_RESTRICT dp = (uint32_t *)op->dst->base_ptr;
            const uint64_t *GLEAN_RESTRICT ip = (const uint64_t *)op->idx_reg->base_ptr;
            const uint32_t a_lo = op->a_lo, a_hi = op->a_hi, bv = op->b, cv = op->c;
            if (op->act == ADD) {
                for (int32_t k = 0; k < end; k++) {
                    const uint64_t x = ip[k];
                    const uint32_t r = ((uint32_t)x * a_lo + (uint32_t)(x >> 32) * a_hi + bv) | cv;
                    dp[k] += r * mult32;
                }
            } else {
                for (int32_t k = 0; k < end; k++) {
                    const uint64_t x = ip[k];
                    const uint32_t r = ((uint32_t)x * a_lo + (uint32_t)(x >> 32) * a_hi + bv) | cv;
                    dp[k] -= r * mult32;
                }
            }
            mark_dirty_range(op->dst, 0, (size_t)end);
        }
    }
}

static GN_NOINLINE void vm_exec_vec_lcg_ind(const VecLcgIndDesc *d, int32_t end, uint64_t sh_raw) {
    if (end <= 0) return;
    const uint64_t uend = (uint64_t)end;
    const uint64_t lim = d->dst->dim[0] < d->idx_reg->dim[0] ? d->dst->dim[0] : d->idx_reg->dim[0];
    if (uend > lim) {
        const uint64_t bad = d->up ? lim : uend - 1u;
        if (bad >= d->idx_reg->dim[0]) past(d->idx_reg, bad, d->idx_reg->dim[0]);
        past(d->dst, bad, d->dst->dim[0]);
    }
    if (d->has_cap32 && (int64_t)sh_raw >= 32) return;
    const uint64_t sh = sh_raw & 63u;
    if (sh >= 32u) return;
    uint32_t *GLEAN_RESTRICT dp = (uint32_t *)d->dst->base_ptr;
    const uint64_t *GLEAN_RESTRICT ip = (const uint64_t *)d->idx_reg->base_ptr;
    const uint32_t a_lo = d->a_lo, a_hi = d->a_hi, bv = d->b, cv = d->c, sh32 = (uint32_t)sh;
    if (d->act == ADD) {
        for (int32_t k = 0; k < end; k++) {
            const uint64_t x = ip[k];
            const uint32_t r = (((uint32_t)x * a_lo + (uint32_t)(x >> 32) * a_hi + bv) | cv) << sh32;
            dp[k] += r;
        }
    } else if (d->act == SUB) {
        for (int32_t k = 0; k < end; k++) {
            const uint64_t x = ip[k];
            const uint32_t r = (((uint32_t)x * a_lo + (uint32_t)(x >> 32) * a_hi + bv) | cv) << sh32;
            dp[k] -= r;
        }
    } else {
        for (int32_t k = 0; k < end; k++) {
            const uint64_t x = ip[k];
            const uint32_t r = (((uint32_t)x * a_lo + (uint32_t)(x >> 32) * a_hi + bv) | cv) << sh32;
            dp[k] ^= r;
        }
    }
    mark_dirty_range(d->dst, 0, (size_t)end);
}

static inline uint64_t arx_load_elem(const void *base, size_t idx, uint8_t ty) {
    switch (ty) {
    case 0: return (uint64_t)((const uint8_t *)base)[idx];
    case 1: return (uint64_t)(int64_t)((const int8_t *)base)[idx];
    case 2: return (uint64_t)((const uint16_t *)base)[idx];
    case 3: return (uint64_t)(int64_t)((const int16_t *)base)[idx];
    case 4: return (uint64_t)((const uint32_t *)base)[idx];
    case 5: return (uint64_t)(int64_t)((const int32_t *)base)[idx];
    default: return ((const uint64_t *)base)[idx];
    }
}

static inline void arx_act_elem(void *base, size_t idx, uint8_t act_ty, uint64_t val) {
    const uint8_t act = act_ty >> 4, ty = act_ty & 15u;
    if (ty <= 1u) {
        uint8_t *p = (uint8_t *)base + idx;
        if (act == 0u) *p = (uint8_t)(*p + (uint8_t)val);
        else if (act == 1u) *p = (uint8_t)(*p - (uint8_t)val);
        else *p = (uint8_t)(*p ^ (uint8_t)val);
    } else if (ty <= 3u) {
        uint16_t *p = (uint16_t *)base + idx;
        if (act == 0u) *p = (uint16_t)(*p + (uint16_t)val);
        else if (act == 1u) *p = (uint16_t)(*p - (uint16_t)val);
        else *p = (uint16_t)(*p ^ (uint16_t)val);
    } else if (ty <= 5u) {
        uint32_t *p = (uint32_t *)base + idx;
        if (act == 0u) *p += (uint32_t)val;
        else if (act == 1u) *p -= (uint32_t)val;
        else *p ^= (uint32_t)val;
    } else {
        uint64_t *p = (uint64_t *)base + idx;
        if (act == 0u) *p += val;
        else if (act == 1u) *p -= val;
        else *p ^= val;
    }
}

static GN_NOINLINE int vm_exec_vec_arx_feistel(const VecArxDesc *d, int32_t end, const uint64_t *regs) {
    if (end <= 0) return 1;
    const uint64_t uend = (uint64_t)end;
    if (d->use_fallback) {
        if (uend > d->safe_end) return 0;
    } else {
        uint64_t lim = UINT64_MAX;
        for (int k = 0; k < (int)d->n_oob; k++)
            if (d->oob_arrs[k]->dim[0] < lim) lim = d->oob_arrs[k]->dim[0];
        if (uend > lim) {
            const uint64_t bad = d->up ? lim : uend - 1u;
            for (int k = 0; k < (int)d->n_oob; k++)
                if (bad >= d->oob_arrs[k]->dim[0]) past(d->oob_arrs[k], bad, d->oob_arrs[k]->dim[0]);
        }
    }
    uint64_t invs[ARX_MAX_INVS];
    for (int k = 0; k < (int)d->n_invs; k++) invs[k] = regs[d->inv_regs[k]];
    uint64_t vbuf[ARX_MAX_VREGS][64];
    const ArxOp *ops = d->ops;
    const int nops = (int)d->nops;
    const int has_when = (int)d->has_when;
    for (int32_t base = 0; base < end; base += 64) {
        const int32_t n = (end - base) < 64 ? (end - base) : 64;
        const uint64_t full_mask = (n == 64) ? ~UINT64_C(0) : ((UINT64_C(1) << n) - 1u);
        uint64_t active_mask = full_mask;
        uint64_t pred_stack[8];
        int pred_top = 0;
        uint32_t tile_direct_dirty = 0;
        for (int pc = 0; pc < nops; pc++) {
            const ArxOp *o = &ops[pc];
            uint64_t *GLEAN_RESTRICT vd = vbuf[o->dst];
            const uint64_t *GLEAN_RESTRICT va = vbuf[o->a];
            const uint64_t *GLEAN_RESTRICT vb = vbuf[o->b];
            switch (o->op) {
            case ARX_LD_U32: {
                const uint32_t *GLEAN_RESTRICT sp = (const uint32_t *)d->arrs[o->a]->base_ptr + base;
                for (int32_t l = 0; l < n; l++) vd[l] = (uint64_t)sp[l];
                break;
            }
            case ARX_LD_I32: {
                const int32_t *GLEAN_RESTRICT sp = (const int32_t *)d->arrs[o->a]->base_ptr + base;
                for (int32_t l = 0; l < n; l++) vd[l] = (uint64_t)(int64_t)sp[l];
                break;
            }
            case ARX_LD_64: {
                const uint64_t *GLEAN_RESTRICT sp = (const uint64_t *)d->arrs[o->a]->base_ptr + base;
                for (int32_t l = 0; l < n; l++) vd[l] = sp[l];
                break;
            }
            case ARX_LD_U8: {
                const uint8_t *GLEAN_RESTRICT sp = (const uint8_t *)d->arrs[o->a]->base_ptr + base;
                for (int32_t l = 0; l < n; l++) vd[l] = (uint64_t)sp[l];
                break;
            }
            case ARX_LD_I8: {
                const int8_t *GLEAN_RESTRICT sp = (const int8_t *)d->arrs[o->a]->base_ptr + base;
                for (int32_t l = 0; l < n; l++) vd[l] = (uint64_t)(int64_t)sp[l];
                break;
            }
            case ARX_LD_U16: {
                const uint16_t *GLEAN_RESTRICT sp = (const uint16_t *)d->arrs[o->a]->base_ptr + base;
                for (int32_t l = 0; l < n; l++) vd[l] = (uint64_t)sp[l];
                break;
            }
            case ARX_LD_I16: {
                const int16_t *GLEAN_RESTRICT sp = (const int16_t *)d->arrs[o->a]->base_ptr + base;
                for (int32_t l = 0; l < n; l++) vd[l] = (uint64_t)(int64_t)sp[l];
                break;
            }
            case ARX_LD_U32_M: {
                const uint64_t m = o->imm;
                const uint32_t *GLEAN_RESTRICT sp = (const uint32_t *)d->arrs[o->a]->base_ptr;
                if (m >= 63u && ((m + 1u) & m) == 0u) {
                    const uint32_t *GLEAN_RESTRICT cp = sp + (size_t)((uint64_t)base & m);
                    for (int32_t l = 0; l < n; l++) vd[l] = (uint64_t)cp[l];
                } else {
                    for (int32_t l = 0; l < n; l++) vd[l] = (uint64_t)sp[(size_t)((uint64_t)(base + l) & m)];
                }
                break;
            }
            case ARX_LD_I32_M: {
                const uint64_t m = o->imm;
                const int32_t *GLEAN_RESTRICT sp = (const int32_t *)d->arrs[o->a]->base_ptr;
                if (m >= 63u && ((m + 1u) & m) == 0u) {
                    const int32_t *GLEAN_RESTRICT cp = sp + (size_t)((uint64_t)base & m);
                    for (int32_t l = 0; l < n; l++) vd[l] = (uint64_t)(int64_t)cp[l];
                } else {
                    for (int32_t l = 0; l < n; l++) vd[l] = (uint64_t)(int64_t)sp[(size_t)((uint64_t)(base + l) & m)];
                }
                break;
            }
            case ARX_LD_64_M: {
                const uint64_t m = o->imm;
                const uint64_t *GLEAN_RESTRICT sp = (const uint64_t *)d->arrs[o->a]->base_ptr;
                if (m >= 63u && ((m + 1u) & m) == 0u) {
                    const uint64_t *GLEAN_RESTRICT cp = sp + (size_t)((uint64_t)base & m);
                    for (int32_t l = 0; l < n; l++) vd[l] = cp[l];
                } else {
                    for (int32_t l = 0; l < n; l++) vd[l] = sp[(size_t)((uint64_t)(base + l) & m)];
                }
                break;
            }
            case ARX_LD_U8_M: {
                const uint64_t m = o->imm;
                const uint8_t *GLEAN_RESTRICT sp = (const uint8_t *)d->arrs[o->a]->base_ptr;
                for (int32_t l = 0; l < n; l++) vd[l] = (uint64_t)sp[(size_t)((uint64_t)(base + l) & m)];
                break;
            }
            case ARX_LD_I8_M: {
                const uint64_t m = o->imm;
                const int8_t *GLEAN_RESTRICT sp = (const int8_t *)d->arrs[o->a]->base_ptr;
                for (int32_t l = 0; l < n; l++) vd[l] = (uint64_t)(int64_t)sp[(size_t)((uint64_t)(base + l) & m)];
                break;
            }
            case ARX_LD_U16_M: {
                const uint64_t m = o->imm;
                const uint16_t *GLEAN_RESTRICT sp = (const uint16_t *)d->arrs[o->a]->base_ptr;
                for (int32_t l = 0; l < n; l++) vd[l] = (uint64_t)sp[(size_t)((uint64_t)(base + l) & m)];
                break;
            }
            case ARX_LD_I16_M: {
                const uint64_t m = o->imm;
                const int16_t *GLEAN_RESTRICT sp = (const int16_t *)d->arrs[o->a]->base_ptr;
                for (int32_t l = 0; l < n; l++) vd[l] = (uint64_t)(int64_t)sp[(size_t)((uint64_t)(base + l) & m)];
                break;
            }
            case ARX_LD_OFF_M: {
                const uint64_t m = (uint64_t)(uint32_t)o->imm;
                const uint64_t c = o->imm >> 32;
                const void *bp = d->arrs[o->a]->base_ptr;
                if (o->b == 6u) {
                    const uint64_t *GLEAN_RESTRICT sp = (const uint64_t *)bp;
                    const uint64_t start = ((uint64_t)base + c) & m;
                    if (m >= 63u && ((m + 1u) & m) == 0u && start + (uint64_t)n <= m + 1u) {
                        const uint64_t *GLEAN_RESTRICT cp = sp + (size_t)start;
                        for (int32_t l = 0; l < n; l++) vd[l] = cp[l];
                    } else {
                        for (int32_t l = 0; l < n; l++) vd[l] = sp[(size_t)(((uint64_t)(base + l) + c) & m)];
                    }
                } else {
                    for (int32_t l = 0; l < n; l++)
                        vd[l] = arx_load_elem(bp, (size_t)(((uint64_t)(base + l) + c) & m), o->b);
                }
                break;
            }
            case ARX_LD_OFF: {
                const size_t start = (size_t)base + (size_t)o->imm;
                const void *bp = d->arrs[o->a]->base_ptr;
                if (o->b == 6u) {
                    const uint64_t *GLEAN_RESTRICT sp = (const uint64_t *)bp + start;
                    for (int32_t l = 0; l < n; l++) vd[l] = sp[l];
                } else if (o->b == 4u) {
                    const uint32_t *GLEAN_RESTRICT sp = (const uint32_t *)bp + start;
                    for (int32_t l = 0; l < n; l++) vd[l] = (uint64_t)sp[l];
                } else if (o->b == 5u) {
                    const int32_t *GLEAN_RESTRICT sp = (const int32_t *)bp + start;
                    for (int32_t l = 0; l < n; l++) vd[l] = (uint64_t)(int64_t)sp[l];
                } else {
                    for (int32_t l = 0; l < n; l++) vd[l] = arx_load_elem(bp, start + (size_t)l, o->b);
                }
                break;
            }
            case ARX_LD_S2: {
                const size_t parity = (size_t)o->imm;
                const size_t sbase = (size_t)base * 2u + parity;
                const void *bp = d->arrs[o->a]->base_ptr;
                if (o->b == 6u) {
                    const uint64_t *GLEAN_RESTRICT sp = (const uint64_t *)bp + sbase;
                    for (int32_t l = 0; l < n; l++) vd[l] = sp[(size_t)l * 2u];
                } else if (o->b == 4u) {
                    const uint32_t *GLEAN_RESTRICT sp = (const uint32_t *)bp + sbase;
                    for (int32_t l = 0; l < n; l++) vd[l] = (uint64_t)sp[(size_t)l * 2u];
                } else if (o->b == 5u) {
                    const int32_t *GLEAN_RESTRICT sp = (const int32_t *)bp + sbase;
                    for (int32_t l = 0; l < n; l++) vd[l] = (uint64_t)(int64_t)sp[(size_t)l * 2u];
                } else {
                    for (int32_t l = 0; l < n; l++) vd[l] = arx_load_elem(bp, sbase + (size_t)l * 2u, o->b);
                }
                break;
            }
            case ARX_LD_SHR6: {
                const uint64_t w = arx_load_elem(d->arrs[o->a]->base_ptr, (size_t)((uint32_t)base >> 6), o->b);
                for (int32_t l = 0; l < n; l++) vd[l] = w;
                break;
            }
            case ARX_LD_ROW2D: {
                const size_t start = (size_t)o->imm + (size_t)base;
                const void *bp = d->arrs[o->a]->base_ptr;
                if (o->b == 6u) {
                    const uint64_t *GLEAN_RESTRICT sp = (const uint64_t *)bp + start;
                    for (int32_t l = 0; l < n; l++) vd[l] = sp[l];
                } else if (o->b == 4u) {
                    const uint32_t *GLEAN_RESTRICT sp = (const uint32_t *)bp + start;
                    for (int32_t l = 0; l < n; l++) vd[l] = (uint64_t)sp[l];
                } else if (o->b == 5u) {
                    const int32_t *GLEAN_RESTRICT sp = (const int32_t *)bp + start;
                    for (int32_t l = 0; l < n; l++) vd[l] = (uint64_t)(int64_t)sp[l];
                } else {
                    for (int32_t l = 0; l < n; l++) vd[l] = arx_load_elem(bp, start + (size_t)l, o->b);
                }
                break;
            }
            case ARX_LD_XOR_K: {
                const uint64_t kv = o->imm;
                const void *bp = d->arrs[o->a]->base_ptr;
                if (o->b == 6u) {
                    const uint64_t *GLEAN_RESTRICT sp = (const uint64_t *)bp;
                    for (int32_t l = 0; l < n; l++) vd[l] = sp[(size_t)((uint64_t)(base + l) ^ kv)];
                } else if (o->b == 4u) {
                    const uint32_t *GLEAN_RESTRICT sp = (const uint32_t *)bp;
                    for (int32_t l = 0; l < n; l++) vd[l] = (uint64_t)sp[(size_t)((uint64_t)(base + l) ^ kv)];
                } else if (o->b == 5u) {
                    const int32_t *GLEAN_RESTRICT sp = (const int32_t *)bp;
                    for (int32_t l = 0; l < n; l++) vd[l] = (uint64_t)(int64_t)sp[(size_t)((uint64_t)(base + l) ^ kv)];
                } else {
                    for (int32_t l = 0; l < n; l++) vd[l] = arx_load_elem(bp, (size_t)((uint64_t)(base + l) ^ kv), o->b);
                }
                break;
            }
            case ARX_LD_BFLY: {
                const unsigned s = (unsigned)(o->imm & 31u);
                const size_t half = (size_t)1u << s, lmask = half - 1u, hi_off = (o->imm & 64u) ? half : 0u;
                const void *bp = d->arrs[o->a]->base_ptr;
                if (o->b == 4u) {
                    const uint32_t *GLEAN_RESTRICT sp = (const uint32_t *)bp;
                    for (int32_t l = 0; l < n; l++) {
                        const size_t p = (size_t)(base + l);
                        vd[l] = (uint64_t)sp[(((p >> s) << (s + 1u)) | (p & lmask)) + hi_off];
                    }
                } else if (o->b == 6u) {
                    const uint64_t *GLEAN_RESTRICT sp = (const uint64_t *)bp;
                    for (int32_t l = 0; l < n; l++) {
                        const size_t p = (size_t)(base + l);
                        vd[l] = sp[(((p >> s) << (s + 1u)) | (p & lmask)) + hi_off];
                    }
                } else {
                    for (int32_t l = 0; l < n; l++) {
                        const size_t p = (size_t)(base + l);
                        vd[l] = arx_load_elem(bp, (((p >> s) << (s + 1u)) | (p & lmask)) + hi_off, o->b);
                    }
                }
                break;
            }
            case ARX_LD_I:
                for (int32_t l = 0; l < n; l++) vd[l] = (uint64_t)(int64_t)(base + l);
                break;
            case ARX_LD_INV: {
                const uint64_t iv = invs[o->a];
                for (int32_t l = 0; l < n; l++) vd[l] = iv;
                break;
            }
            case ARX_LD_IMM: {
                const uint64_t iv = o->imm;
                for (int32_t l = 0; l < n; l++) vd[l] = iv;
                break;
            }
            case ARX_ADD_W: for (int32_t l = 0; l < n; l++) vd[l] = va[l] + vb[l]; break;
            case ARX_SUB_W: for (int32_t l = 0; l < n; l++) vd[l] = va[l] - vb[l]; break;
            case ARX_MUL_W: for (int32_t l = 0; l < n; l++) vd[l] = va[l] * vb[l]; break;
            case ARX_ADD_U: for (int32_t l = 0; l < n; l++) vd[l] = (uint64_t)(uint32_t)((uint32_t)va[l] + (uint32_t)vb[l]); break;
            case ARX_ADD_I: for (int32_t l = 0; l < n; l++) vd[l] = (uint64_t)(int64_t)(int32_t)((uint32_t)va[l] + (uint32_t)vb[l]); break;
            case ARX_SUB_U: for (int32_t l = 0; l < n; l++) vd[l] = (uint64_t)(uint32_t)((uint32_t)va[l] - (uint32_t)vb[l]); break;
            case ARX_SUB_I: for (int32_t l = 0; l < n; l++) vd[l] = (uint64_t)(int64_t)(int32_t)((uint32_t)va[l] - (uint32_t)vb[l]); break;
            case ARX_MUL_U: for (int32_t l = 0; l < n; l++) vd[l] = (uint64_t)(uint32_t)((uint32_t)va[l] * (uint32_t)vb[l]); break;
            case ARX_MUL_I: for (int32_t l = 0; l < n; l++) vd[l] = (uint64_t)(int64_t)(int32_t)((uint32_t)va[l] * (uint32_t)vb[l]); break;
            case ARX_BAND:  for (int32_t l = 0; l < n; l++) vd[l] = va[l] & vb[l]; break;
            case ARX_BXOR:  for (int32_t l = 0; l < n; l++) vd[l] = va[l] ^ vb[l]; break;
            case ARX_BOR:   for (int32_t l = 0; l < n; l++) vd[l] = va[l] | vb[l]; break;
            case ARX_SHL_W: for (int32_t l = 0; l < n; l++) vd[l] = va[l] << (vb[l] & 63u); break;
            case ARX_SHR_W: for (int32_t l = 0; l < n; l++) vd[l] = va[l] >> (vb[l] & 63u); break;
            case ARX_SHR_L: for (int32_t l = 0; l < n; l++) vd[l] = (uint64_t)glean_ashr64((int64_t)va[l], (unsigned)(vb[l] & 63u)); break;
            case ARX_SHL_U: for (int32_t l = 0; l < n; l++) vd[l] = (uint64_t)(uint32_t)((uint32_t)va[l] << ((uint32_t)vb[l] & 31u)); break;
            case ARX_SHL_I: for (int32_t l = 0; l < n; l++) vd[l] = (uint64_t)(int64_t)(int32_t)((uint32_t)va[l] << ((uint32_t)vb[l] & 31u)); break;
            case ARX_SHR_U: for (int32_t l = 0; l < n; l++) vd[l] = (uint64_t)((uint32_t)va[l] >> ((uint32_t)vb[l] & 31u)); break;
            case ARX_SHR_I: for (int32_t l = 0; l < n; l++) vd[l] = (uint64_t)glean_ashr64((int64_t)(int32_t)(uint32_t)va[l], (unsigned)((uint32_t)vb[l] & 31u)); break;
            case ARX_NEG_W: for (int32_t l = 0; l < n; l++) vd[l] = 0u - va[l]; break;
            case ARX_NEG_U: for (int32_t l = 0; l < n; l++) vd[l] = (uint64_t)(uint32_t)(0u - (uint32_t)va[l]); break;
            case ARX_NEG_I: for (int32_t l = 0; l < n; l++) vd[l] = (uint64_t)(int64_t)(int32_t)(0u - (uint32_t)va[l]); break;
            case ARX_INV_W: for (int32_t l = 0; l < n; l++) vd[l] = ~va[l]; break;
            case ARX_INV_U: for (int32_t l = 0; l < n; l++) vd[l] = (uint64_t)(uint32_t)(~(uint32_t)va[l]); break;
            case ARX_I32:   for (int32_t l = 0; l < n; l++) vd[l] = (uint64_t)(int64_t)(int32_t)(uint32_t)va[l]; break;
            case ARX_U32:   for (int32_t l = 0; l < n; l++) vd[l] = (uint64_t)(uint32_t)va[l]; break;
            case ARX_NOT:   for (int32_t l = 0; l < n; l++) vd[l] = (uint64_t)(va[l] == 0u); break;
            case ARX_LT_S:  for (int32_t l = 0; l < n; l++) vd[l] = (uint64_t)((int64_t)va[l] < (int64_t)vb[l]); break;
            case ARX_LT_U:  for (int32_t l = 0; l < n; l++) vd[l] = (uint64_t)(va[l] < vb[l]); break;
            case ARX_LE_S:  for (int32_t l = 0; l < n; l++) vd[l] = (uint64_t)((int64_t)va[l] <= (int64_t)vb[l]); break;
            case ARX_LE_U:  for (int32_t l = 0; l < n; l++) vd[l] = (uint64_t)(va[l] <= vb[l]); break;
            case ARX_GT_S:  for (int32_t l = 0; l < n; l++) vd[l] = (uint64_t)((int64_t)va[l] > (int64_t)vb[l]); break;
            case ARX_GT_U:  for (int32_t l = 0; l < n; l++) vd[l] = (uint64_t)(va[l] > vb[l]); break;
            case ARX_GE_S:  for (int32_t l = 0; l < n; l++) vd[l] = (uint64_t)((int64_t)va[l] >= (int64_t)vb[l]); break;
            case ARX_GE_U:  for (int32_t l = 0; l < n; l++) vd[l] = (uint64_t)(va[l] >= vb[l]); break;
            case ARX_EQ:    for (int32_t l = 0; l < n; l++) vd[l] = (uint64_t)(va[l] == vb[l]); break;
            case ARX_NE:    for (int32_t l = 0; l < n; l++) vd[l] = (uint64_t)(va[l] != vb[l]); break;
            case ARX_SELECT: {
                const uint64_t *GLEAN_RESTRICT vc = vbuf[o->imm];
                for (int32_t l = 0; l < n; l++) {
                    const uint64_t m = 0u - (uint64_t)(vc[l] != 0u);
                    vd[l] = vb[l] ^ (m & (va[l] ^ vb[l]));
                }
                break;
            }
            case ARX_WHEN_PUSH: {
                uint64_t cm = 0;
                for (int32_t l = 0; l < n; l++) cm |= (uint64_t)(va[l] != 0u) << l;
                const uint64_t next_mask = active_mask & cm;
                if (!next_mask) { pc = (int)o->imm; continue; }
                pred_stack[pred_top++] = active_mask;
                active_mask = next_mask;
                break;
            }
            case ARX_WHEN_BM64: {
                uint64_t cm = ((const uint64_t *)d->arrs[o->a]->base_ptr)[(size_t)((uint32_t)base >> 6)];
                if (o->b) cm = ~cm;
                const uint64_t next_mask = active_mask & cm;
                if (!next_mask) { pc = (int)o->imm; continue; }
                pred_stack[pred_top++] = active_mask;
                active_mask = next_mask;
                break;
            }
            case ARX_WHEN_POP:
                active_mask = pred_stack[--pred_top];
                break;
            case ARX_ROTL32:
                for (int32_t l = 0; l < n; l++) {
                    const uint32_t x = (uint32_t)va[l], s = (uint32_t)vb[l] & 31u;
                    vd[l] = (uint64_t)((x << s) | (x >> ((32u - s) & 31u)));
                }
                break;
            case ARX_ROTR32:
                for (int32_t l = 0; l < n; l++) {
                    const uint32_t x = (uint32_t)va[l], s = (uint32_t)vb[l] & 31u;
                    vd[l] = (uint64_t)((x >> s) | (x << ((32u - s) & 31u)));
                }
                break;
            case ARX_ROTL64:
                for (int32_t l = 0; l < n; l++) {
                    const uint64_t x = va[l]; const unsigned s = (unsigned)vb[l] & 63u;
                    vd[l] = (x << s) | (x >> ((64u - s) & 63u));
                }
                break;
            case ARX_ROTR64:
                for (int32_t l = 0; l < n; l++) {
                    const uint64_t x = va[l]; const unsigned s = (unsigned)vb[l] & 63u;
                    vd[l] = (x >> s) | (x << ((64u - s) & 63u));
                }
                break;
            case ARX_MULHI64:
                for (int32_t l = 0; l < n; l++)
                    vd[l] = (uint64_t)(((unsigned __int128)va[l] * (unsigned __int128)vb[l]) >> 64);
                break;
            case ARX_MULQ:
                for (int32_t l = 0; l < n; l++)
                    vd[l] = (uint64_t)glean_mulq((int64_t)va[l], (int64_t)vb[l]);
                break;
            case ARX_POPC32: for (int32_t l = 0; l < n; l++) vd[l] = (uint64_t)glean_popc32((int64_t)va[l]); break;
            case ARX_POPC64: for (int32_t l = 0; l < n; l++) vd[l] = (uint64_t)glean_popc64((int64_t)va[l]); break;
            case ARX_CLZ32:  for (int32_t l = 0; l < n; l++) vd[l] = (uint64_t)glean_clz32((int64_t)va[l]); break;
            case ARX_CLZ64:  for (int32_t l = 0; l < n; l++) vd[l] = (uint64_t)glean_clz64((int64_t)va[l]); break;
            case ARX_CTZ32:  for (int32_t l = 0; l < n; l++) vd[l] = (uint64_t)glean_ctz32((int64_t)va[l]); break;
            case ARX_CTZ64:  for (int32_t l = 0; l < n; l++) vd[l] = (uint64_t)glean_ctz64((int64_t)va[l]); break;
            case ARX_MOD_ADD: {
                const uint64_t *GLEAN_RESTRICT vc = vbuf[o->imm];
                for (int32_t l = 0; l < n; l++) vd[l] = (uint64_t)glean_mod_add((int64_t)va[l], (int64_t)vb[l], (int64_t)vc[l]);
                break;
            }
            case ARX_MOD_SUB: {
                const uint64_t *GLEAN_RESTRICT vc = vbuf[o->imm];
                for (int32_t l = 0; l < n; l++) vd[l] = (uint64_t)glean_mod_sub((int64_t)va[l], (int64_t)vb[l], (int64_t)vc[l]);
                break;
            }
            case ARX_ROTL32_K: {
                const uint32_t s = (uint32_t)o->imm & 31u, rs = (32u - s) & 31u;
                for (int32_t l = 0; l < n; l++) { const uint32_t x = (uint32_t)va[l]; vd[l] = (uint64_t)((x << s) | (x >> rs)); }
                break;
            }
            case ARX_ROTR32_K: {
                const uint32_t s = (uint32_t)o->imm & 31u, ls = (32u - s) & 31u;
                for (int32_t l = 0; l < n; l++) { const uint32_t x = (uint32_t)va[l]; vd[l] = (uint64_t)((x >> s) | (x << ls)); }
                break;
            }
            case ARX_ROTL64_K: {
                const unsigned s = (unsigned)o->imm & 63u, rs = (64u - s) & 63u;
                for (int32_t l = 0; l < n; l++) { const uint64_t x = va[l]; vd[l] = (x << s) | (x >> rs); }
                break;
            }
            case ARX_ROTR64_K: {
                const unsigned s = (unsigned)o->imm & 63u, ls = (64u - s) & 63u;
                for (int32_t l = 0; l < n; l++) { const uint64_t x = va[l]; vd[l] = (x >> s) | (x << ls); }
                break;
            }
            case ARX_SHL_WK: { const unsigned s = (unsigned)o->imm & 63u; for (int32_t l = 0; l < n; l++) vd[l] = va[l] << s; break; }
            case ARX_SHR_WK: { const unsigned s = (unsigned)o->imm & 63u; for (int32_t l = 0; l < n; l++) vd[l] = va[l] >> s; break; }
            case ARX_SHL_UK: { const uint32_t s = (uint32_t)o->imm & 31u; for (int32_t l = 0; l < n; l++) vd[l] = (uint64_t)(uint32_t)((uint32_t)va[l] << s); break; }
            case ARX_SHR_UK: { const uint32_t s = (uint32_t)o->imm & 31u; for (int32_t l = 0; l < n; l++) vd[l] = (uint64_t)((uint32_t)va[l] >> s); break; }
            case ARX_MUL_WK: { const uint64_t k = o->imm; for (int32_t l = 0; l < n; l++) vd[l] = va[l] * k; break; }
            case ARX_ADD_WK: { const uint64_t k = o->imm; for (int32_t l = 0; l < n; l++) vd[l] = va[l] + k; break; }
            case ARX_BXOR_K: { const uint64_t k = o->imm; for (int32_t l = 0; l < n; l++) vd[l] = va[l] ^ k; break; }
            case ARX_BAND_K: { const uint64_t k = o->imm; for (int32_t l = 0; l < n; l++) vd[l] = va[l] & k; break; }
            case ARX_BOR_K:  { const uint64_t k = o->imm; for (int32_t l = 0; l < n; l++) vd[l] = va[l] | k; break; }
            case ARX_ACT8_ADD: {
                uint8_t *GLEAN_RESTRICT dp = (uint8_t *)d->arrs[o->dst]->base_ptr + base;
                tile_direct_dirty |= UINT32_C(1) << o->dst;
                if (active_mask == full_mask) { for (int32_t l = 0; l < n; l++) dp[l] = (uint8_t)(dp[l] + (uint8_t)va[l]); }
                else { for (int32_t l = 0; l < n; l++) dp[l] = (uint8_t)(dp[l] + ((uint8_t)va[l] & (uint8_t)(0u - ((active_mask >> l) & 1u)))); }
                break;
            }
            case ARX_ACT8_SUB: {
                uint8_t *GLEAN_RESTRICT dp = (uint8_t *)d->arrs[o->dst]->base_ptr + base;
                tile_direct_dirty |= UINT32_C(1) << o->dst;
                if (active_mask == full_mask) { for (int32_t l = 0; l < n; l++) dp[l] = (uint8_t)(dp[l] - (uint8_t)va[l]); }
                else { for (int32_t l = 0; l < n; l++) dp[l] = (uint8_t)(dp[l] - ((uint8_t)va[l] & (uint8_t)(0u - ((active_mask >> l) & 1u)))); }
                break;
            }
            case ARX_ACT8_XOR: {
                uint8_t *GLEAN_RESTRICT dp = (uint8_t *)d->arrs[o->dst]->base_ptr + base;
                tile_direct_dirty |= UINT32_C(1) << o->dst;
                if (active_mask == full_mask) { for (int32_t l = 0; l < n; l++) dp[l] ^= (uint8_t)va[l]; }
                else { for (int32_t l = 0; l < n; l++) dp[l] ^= (uint8_t)va[l] & (uint8_t)(0u - ((active_mask >> l) & 1u)); }
                break;
            }
            case ARX_ACT16_ADD: {
                uint16_t *GLEAN_RESTRICT dp = (uint16_t *)d->arrs[o->dst]->base_ptr + base;
                tile_direct_dirty |= UINT32_C(1) << o->dst;
                if (active_mask == full_mask) { for (int32_t l = 0; l < n; l++) dp[l] = (uint16_t)(dp[l] + (uint16_t)va[l]); }
                else { for (int32_t l = 0; l < n; l++) dp[l] = (uint16_t)(dp[l] + ((uint16_t)va[l] & (uint16_t)(0u - ((active_mask >> l) & 1u)))); }
                break;
            }
            case ARX_ACT16_SUB: {
                uint16_t *GLEAN_RESTRICT dp = (uint16_t *)d->arrs[o->dst]->base_ptr + base;
                tile_direct_dirty |= UINT32_C(1) << o->dst;
                if (active_mask == full_mask) { for (int32_t l = 0; l < n; l++) dp[l] = (uint16_t)(dp[l] - (uint16_t)va[l]); }
                else { for (int32_t l = 0; l < n; l++) dp[l] = (uint16_t)(dp[l] - ((uint16_t)va[l] & (uint16_t)(0u - ((active_mask >> l) & 1u)))); }
                break;
            }
            case ARX_ACT16_XOR: {
                uint16_t *GLEAN_RESTRICT dp = (uint16_t *)d->arrs[o->dst]->base_ptr + base;
                tile_direct_dirty |= UINT32_C(1) << o->dst;
                if (active_mask == full_mask) { for (int32_t l = 0; l < n; l++) dp[l] ^= (uint16_t)va[l]; }
                else { for (int32_t l = 0; l < n; l++) dp[l] ^= (uint16_t)va[l] & (uint16_t)(0u - ((active_mask >> l) & 1u)); }
                break;
            }
            case ARX_ACT32_ADD: {
                uint32_t *GLEAN_RESTRICT dp = (uint32_t *)d->arrs[o->dst]->base_ptr + base;
                tile_direct_dirty |= UINT32_C(1) << o->dst;
                if (active_mask == full_mask) { for (int32_t l = 0; l < n; l++) dp[l] += (uint32_t)va[l]; }
                else { for (int32_t l = 0; l < n; l++) dp[l] += (uint32_t)va[l] & (0u - (uint32_t)((active_mask >> l) & 1u)); }
                break;
            }
            case ARX_ACT32_SUB: {
                uint32_t *GLEAN_RESTRICT dp = (uint32_t *)d->arrs[o->dst]->base_ptr + base;
                tile_direct_dirty |= UINT32_C(1) << o->dst;
                if (active_mask == full_mask) { for (int32_t l = 0; l < n; l++) dp[l] -= (uint32_t)va[l]; }
                else { for (int32_t l = 0; l < n; l++) dp[l] -= (uint32_t)va[l] & (0u - (uint32_t)((active_mask >> l) & 1u)); }
                break;
            }
            case ARX_ACT32_XOR: {
                uint32_t *GLEAN_RESTRICT dp = (uint32_t *)d->arrs[o->dst]->base_ptr + base;
                tile_direct_dirty |= UINT32_C(1) << o->dst;
                if (active_mask == full_mask) { for (int32_t l = 0; l < n; l++) dp[l] ^= (uint32_t)va[l]; }
                else { for (int32_t l = 0; l < n; l++) dp[l] ^= (uint32_t)va[l] & (0u - (uint32_t)((active_mask >> l) & 1u)); }
                break;
            }
            case ARX_ACT64_ADD: {
                uint64_t *GLEAN_RESTRICT dp = (uint64_t *)d->arrs[o->dst]->base_ptr + base;
                tile_direct_dirty |= UINT32_C(1) << o->dst;
                if (active_mask == full_mask) { for (int32_t l = 0; l < n; l++) dp[l] += va[l]; }
                else { for (int32_t l = 0; l < n; l++) dp[l] += va[l] & (0u - ((active_mask >> l) & 1u)); }
                break;
            }
            case ARX_ACT64_SUB: {
                uint64_t *GLEAN_RESTRICT dp = (uint64_t *)d->arrs[o->dst]->base_ptr + base;
                tile_direct_dirty |= UINT32_C(1) << o->dst;
                if (active_mask == full_mask) { for (int32_t l = 0; l < n; l++) dp[l] -= va[l]; }
                else { for (int32_t l = 0; l < n; l++) dp[l] -= va[l] & (0u - ((active_mask >> l) & 1u)); }
                break;
            }
            case ARX_ACT64_XOR: {
                uint64_t *GLEAN_RESTRICT dp = (uint64_t *)d->arrs[o->dst]->base_ptr + base;
                tile_direct_dirty |= UINT32_C(1) << o->dst;
                if (active_mask == full_mask) { for (int32_t l = 0; l < n; l++) dp[l] ^= va[l]; }
                else { for (int32_t l = 0; l < n; l++) dp[l] ^= va[l] & (0u - ((active_mask >> l) & 1u)); }
                break;
            }
            case ARX_ACT_OFF:
            case ARX_ACT_ROW2D: {
                const size_t start = (size_t)o->imm + (size_t)base;
                void *bp = d->arrs[o->dst]->base_ptr;
                const uint8_t act = o->b >> 4, ty = o->b & 15u;
                if (has_when) mark_dirty_range(d->arrs[o->dst], start, start + (size_t)n);
                if (ty == 6u) {
                    uint64_t *GLEAN_RESTRICT dp = (uint64_t *)bp + start;
                    if (active_mask == full_mask) {
                        if (act == 0u) { for (int32_t l = 0; l < n; l++) dp[l] += va[l]; }
                        else if (act == 1u) { for (int32_t l = 0; l < n; l++) dp[l] -= va[l]; }
                        else { for (int32_t l = 0; l < n; l++) dp[l] ^= va[l]; }
                    } else {
                        if (act == 0u) { for (int32_t l = 0; l < n; l++) dp[l] += va[l] & (0u - ((active_mask >> l) & 1u)); }
                        else if (act == 1u) { for (int32_t l = 0; l < n; l++) dp[l] -= va[l] & (0u - ((active_mask >> l) & 1u)); }
                        else { for (int32_t l = 0; l < n; l++) dp[l] ^= va[l] & (0u - ((active_mask >> l) & 1u)); }
                    }
                } else if (active_mask == full_mask) {
                    for (int32_t l = 0; l < n; l++) arx_act_elem(bp, start + (size_t)l, o->b, va[l]);
                } else {
                    for (int32_t l = 0; l < n; l++)
                        arx_act_elem(bp, start + (size_t)l, o->b, va[l] & (0u - ((active_mask >> l) & 1u)));
                }
                break;
            }
            case ARX_ACT_S2: {
                const size_t sbase = (size_t)base * 2u + (size_t)o->imm;
                void *bp = d->arrs[o->dst]->base_ptr;
                const uint8_t act = o->b >> 4, ty = o->b & 15u;
                if (has_when) {
                    size_t shi = (size_t)(base + n) * 2u;
                    if (shi > d->arrs[o->dst]->dim[0]) shi = d->arrs[o->dst]->dim[0];
                    mark_dirty_range(d->arrs[o->dst], (size_t)base * 2u, shi);
                }
                if (ty == 6u) {
                    uint64_t *GLEAN_RESTRICT dp = (uint64_t *)bp + sbase;
                    if (active_mask == full_mask) {
                        if (act == 0u) { for (int32_t l = 0; l < n; l++) dp[(size_t)l * 2u] += va[l]; }
                        else if (act == 1u) { for (int32_t l = 0; l < n; l++) dp[(size_t)l * 2u] -= va[l]; }
                        else { for (int32_t l = 0; l < n; l++) dp[(size_t)l * 2u] ^= va[l]; }
                    } else {
                        if (act == 0u) { for (int32_t l = 0; l < n; l++) dp[(size_t)l * 2u] += va[l] & (0u - ((active_mask >> l) & 1u)); }
                        else if (act == 1u) { for (int32_t l = 0; l < n; l++) dp[(size_t)l * 2u] -= va[l] & (0u - ((active_mask >> l) & 1u)); }
                        else { for (int32_t l = 0; l < n; l++) dp[(size_t)l * 2u] ^= va[l] & (0u - ((active_mask >> l) & 1u)); }
                    }
                } else if (active_mask == full_mask) {
                    for (int32_t l = 0; l < n; l++) arx_act_elem(bp, sbase + (size_t)l * 2u, o->b, va[l]);
                } else {
                    for (int32_t l = 0; l < n; l++)
                        arx_act_elem(bp, sbase + (size_t)l * 2u, o->b, va[l] & (0u - ((active_mask >> l) & 1u)));
                }
                break;
            }
            case ARX_ACT_XOR_K: {
                const uint64_t kv = o->imm;
                void *bp = d->arrs[o->dst]->base_ptr;
                const uint8_t act = o->b >> 4, ty = o->b & 15u;
                if (has_when) mark_dirty_tile64(d->arrs[o->dst], (uint32_t)(((uint64_t)base ^ kv) >> 6));
                if (ty == 4u || ty == 5u) {
                    uint32_t *GLEAN_RESTRICT dp = (uint32_t *)bp;
                    if (active_mask == full_mask) {
                        if (act == 0u) { for (int32_t l = 0; l < n; l++) dp[(size_t)((uint64_t)(base + l) ^ kv)] += (uint32_t)va[l]; }
                        else if (act == 1u) { for (int32_t l = 0; l < n; l++) dp[(size_t)((uint64_t)(base + l) ^ kv)] -= (uint32_t)va[l]; }
                        else { for (int32_t l = 0; l < n; l++) dp[(size_t)((uint64_t)(base + l) ^ kv)] ^= (uint32_t)va[l]; }
                    } else {
                        for (int32_t l = 0; l < n; l++) {
                            const uint32_t v = (uint32_t)va[l] & (0u - (uint32_t)((active_mask >> l) & 1u));
                            const size_t ix = (size_t)((uint64_t)(base + l) ^ kv);
                            if (act == 0u) dp[ix] += v; else if (act == 1u) dp[ix] -= v; else dp[ix] ^= v;
                        }
                    }
                } else if (ty == 6u) {
                    uint64_t *GLEAN_RESTRICT dp = (uint64_t *)bp;
                    if (active_mask == full_mask) {
                        if (act == 0u) { for (int32_t l = 0; l < n; l++) dp[(size_t)((uint64_t)(base + l) ^ kv)] += va[l]; }
                        else if (act == 1u) { for (int32_t l = 0; l < n; l++) dp[(size_t)((uint64_t)(base + l) ^ kv)] -= va[l]; }
                        else { for (int32_t l = 0; l < n; l++) dp[(size_t)((uint64_t)(base + l) ^ kv)] ^= va[l]; }
                    } else {
                        for (int32_t l = 0; l < n; l++) {
                            const uint64_t v = va[l] & (0u - ((active_mask >> l) & 1u));
                            const size_t ix = (size_t)((uint64_t)(base + l) ^ kv);
                            if (act == 0u) dp[ix] += v; else if (act == 1u) dp[ix] -= v; else dp[ix] ^= v;
                        }
                    }
                } else if (active_mask == full_mask) {
                    for (int32_t l = 0; l < n; l++) arx_act_elem(bp, (size_t)((uint64_t)(base + l) ^ kv), o->b, va[l]);
                } else {
                    for (int32_t l = 0; l < n; l++) arx_act_elem(bp, (size_t)((uint64_t)(base + l) ^ kv), o->b, va[l] & (0u - ((active_mask >> l) & 1u)));
                }
                break;
            }
            case ARX_ACT_BFLY: {
                const unsigned s = (unsigned)(o->imm & 31u);
                const size_t half = (size_t)1u << s, lmask = half - 1u, hi_off = (o->imm & 64u) ? half : 0u;
                void *bp = d->arrs[o->dst]->base_ptr;
                const uint8_t act = o->b >> 4, ty = o->b & 15u;
                if (has_when) {
                    const size_t lo_min = ((size_t)base >> s) << (s + 1u);
                    size_t hi_max = ((((size_t)(base + n - 1)) >> s) << (s + 1u)) + (half << 1);
                    if (hi_max > d->arrs[o->dst]->dim[0]) hi_max = d->arrs[o->dst]->dim[0];
                    mark_dirty_range(d->arrs[o->dst], lo_min, hi_max);
                }
                if (ty == 4u || ty == 5u) {
                    uint32_t *GLEAN_RESTRICT dp = (uint32_t *)bp;
                    if (active_mask == full_mask) {
                        if (act == 0u) { for (int32_t l = 0; l < n; l++) { const size_t p = (size_t)(base + l); dp[(((p >> s) << (s + 1u)) | (p & lmask)) + hi_off] += (uint32_t)va[l]; } }
                        else if (act == 1u) { for (int32_t l = 0; l < n; l++) { const size_t p = (size_t)(base + l); dp[(((p >> s) << (s + 1u)) | (p & lmask)) + hi_off] -= (uint32_t)va[l]; } }
                        else { for (int32_t l = 0; l < n; l++) { const size_t p = (size_t)(base + l); dp[(((p >> s) << (s + 1u)) | (p & lmask)) + hi_off] ^= (uint32_t)va[l]; } }
                    } else {
                        for (int32_t l = 0; l < n; l++) {
                            const size_t p = (size_t)(base + l), ix = (((p >> s) << (s + 1u)) | (p & lmask)) + hi_off;
                            const uint32_t v = (uint32_t)va[l] & (0u - (uint32_t)((active_mask >> l) & 1u));
                            if (act == 0u) dp[ix] += v; else if (act == 1u) dp[ix] -= v; else dp[ix] ^= v;
                        }
                    }
                } else if (active_mask == full_mask) {
                    for (int32_t l = 0; l < n; l++) {
                        const size_t p = (size_t)(base + l);
                        arx_act_elem(bp, (((p >> s) << (s + 1u)) | (p & lmask)) + hi_off, o->b, va[l]);
                    }
                } else {
                    for (int32_t l = 0; l < n; l++) {
                        const size_t p = (size_t)(base + l);
                        arx_act_elem(bp, (((p >> s) << (s + 1u)) | (p & lmask)) + hi_off, o->b, va[l] & (0u - ((active_mask >> l) & 1u)));
                    }
                }
                break;
            }
            case ARX_SWAP32: {
                uint32_t *GLEAN_RESTRICT ap = (uint32_t *)d->arrs[o->dst]->base_ptr + base;
                uint32_t *GLEAN_RESTRICT bp = (uint32_t *)d->arrs[o->a]->base_ptr + base;
                tile_direct_dirty |= (UINT32_C(1) << o->dst) | (UINT32_C(1) << o->a);
                if (active_mask == full_mask) {
                    for (int32_t l = 0; l < n; l++) { const uint32_t t = ap[l]; ap[l] = bp[l]; bp[l] = t; }
                } else {
                    for (int32_t l = 0; l < n; l++) {
                        const uint32_t t = (0u - (uint32_t)((active_mask >> l) & 1u)) & (ap[l] ^ bp[l]);
                        ap[l] ^= t; bp[l] ^= t;
                    }
                }
                break;
            }
            case ARX_SWAP64: {
                uint64_t *GLEAN_RESTRICT ap = (uint64_t *)d->arrs[o->dst]->base_ptr + base;
                uint64_t *GLEAN_RESTRICT bp = (uint64_t *)d->arrs[o->a]->base_ptr + base;
                tile_direct_dirty |= (UINT32_C(1) << o->dst) | (UINT32_C(1) << o->a);
                if (active_mask == full_mask) {
                    for (int32_t l = 0; l < n; l++) { const uint64_t t = ap[l]; ap[l] = bp[l]; bp[l] = t; }
                } else {
                    for (int32_t l = 0; l < n; l++) {
                        const uint64_t t = (0u - ((active_mask >> l) & 1u)) & (ap[l] ^ bp[l]);
                        ap[l] ^= t; bp[l] ^= t;
                    }
                }
                break;
            }
            case ARX_INPLACE_ROTL32: {
                uint32_t *GLEAN_RESTRICT dp = (uint32_t *)d->arrs[o->dst]->base_ptr + base;
                const uint32_t s = (uint32_t)o->imm & 31u, rs = (32u - s) & 31u;
                tile_direct_dirty |= UINT32_C(1) << o->dst;
                if (o->b) M.asked += (uint64_t)glean_popc64((int64_t)active_mask);
                if (active_mask == full_mask) {
                    for (int32_t l = 0; l < n; l++) { const uint32_t x = dp[l]; dp[l] = (x << s) | (x >> rs); }
                } else {
                    for (int32_t l = 0; l < n; l++) {
                        const uint32_t x = dp[l], r = (x << s) | (x >> rs);
                        dp[l] = x ^ ((0u - (uint32_t)((active_mask >> l) & 1u)) & (x ^ r));
                    }
                }
                break;
            }
            case ARX_INPLACE_ROTR32: {
                uint32_t *GLEAN_RESTRICT dp = (uint32_t *)d->arrs[o->dst]->base_ptr + base;
                const uint32_t s = (uint32_t)o->imm & 31u, ls = (32u - s) & 31u;
                tile_direct_dirty |= UINT32_C(1) << o->dst;
                if (o->b) M.asked += (uint64_t)glean_popc64((int64_t)active_mask);
                if (active_mask == full_mask) {
                    for (int32_t l = 0; l < n; l++) { const uint32_t x = dp[l]; dp[l] = (x >> s) | (x << ls); }
                } else {
                    for (int32_t l = 0; l < n; l++) {
                        const uint32_t x = dp[l], r = (x >> s) | (x << ls);
                        dp[l] = x ^ ((0u - (uint32_t)((active_mask >> l) & 1u)) & (x ^ r));
                    }
                }
                break;
            }
            case ARX_INPLACE_ROTL64: {
                uint64_t *GLEAN_RESTRICT dp = (uint64_t *)d->arrs[o->dst]->base_ptr + base;
                const unsigned s = (unsigned)o->imm & 63u, rs = (64u - s) & 63u;
                tile_direct_dirty |= UINT32_C(1) << o->dst;
                if (o->b) M.asked += (uint64_t)glean_popc64((int64_t)active_mask);
                if (active_mask == full_mask) {
                    for (int32_t l = 0; l < n; l++) { const uint64_t x = dp[l]; dp[l] = (x << s) | (x >> rs); }
                } else {
                    for (int32_t l = 0; l < n; l++) {
                        const uint64_t x = dp[l], r = (x << s) | (x >> rs);
                        dp[l] = x ^ ((0u - ((active_mask >> l) & 1u)) & (x ^ r));
                    }
                }
                break;
            }
            case ARX_INPLACE_ROTR64: {
                uint64_t *GLEAN_RESTRICT dp = (uint64_t *)d->arrs[o->dst]->base_ptr + base;
                const unsigned s = (unsigned)o->imm & 63u, ls = (64u - s) & 63u;
                tile_direct_dirty |= UINT32_C(1) << o->dst;
                if (o->b) M.asked += (uint64_t)glean_popc64((int64_t)active_mask);
                if (active_mask == full_mask) {
                    for (int32_t l = 0; l < n; l++) { const uint64_t x = dp[l]; dp[l] = (x >> s) | (x << ls); }
                } else {
                    for (int32_t l = 0; l < n; l++) {
                        const uint64_t x = dp[l], r = (x >> s) | (x << ls);
                        dp[l] = x ^ ((0u - ((active_mask >> l) & 1u)) & (x ^ r));
                    }
                }
                break;
            }
            case ARX_CTSWAP32: {
                uint32_t *GLEAN_RESTRICT ap = (uint32_t *)d->arrs[o->dst]->base_ptr + base;
                uint32_t *GLEAN_RESTRICT bp = (uint32_t *)d->arrs[o->a]->base_ptr + base;
                tile_direct_dirty |= (UINT32_C(1) << o->dst) | (UINT32_C(1) << o->a);
                if (o->imm) M.asked += (uint64_t)glean_popc64((int64_t)active_mask);
                if (active_mask == full_mask) {
                    for (int32_t l = 0; l < n; l++) { const uint32_t t = (uint32_t)vb[l] & (ap[l] ^ bp[l]); ap[l] ^= t; bp[l] ^= t; }
                } else {
                    for (int32_t l = 0; l < n; l++) {
                        const uint32_t t = (uint32_t)vb[l] & (0u - (uint32_t)((active_mask >> l) & 1u)) & (ap[l] ^ bp[l]);
                        ap[l] ^= t; bp[l] ^= t;
                    }
                }
                break;
            }
            case ARX_CTSWAP64: {
                uint64_t *GLEAN_RESTRICT ap = (uint64_t *)d->arrs[o->dst]->base_ptr + base;
                uint64_t *GLEAN_RESTRICT bp = (uint64_t *)d->arrs[o->a]->base_ptr + base;
                tile_direct_dirty |= (UINT32_C(1) << o->dst) | (UINT32_C(1) << o->a);
                if (o->imm) M.asked += (uint64_t)glean_popc64((int64_t)active_mask);
                if (active_mask == full_mask) {
                    for (int32_t l = 0; l < n; l++) { const uint64_t t = vb[l] & (ap[l] ^ bp[l]); ap[l] ^= t; bp[l] ^= t; }
                } else {
                    for (int32_t l = 0; l < n; l++) {
                        const uint64_t t = vb[l] & (0u - ((active_mask >> l) & 1u)) & (ap[l] ^ bp[l]);
                        ap[l] ^= t; bp[l] ^= t;
                    }
                }
                break;
            }
            case ARX_MOD_ADD_INPLACE: {
                uint64_t *GLEAN_RESTRICT dp = (uint64_t *)d->arrs[o->dst]->base_ptr + base;
                const int is_sig = (int)(o->imm & 1u);
                tile_direct_dirty |= UINT32_C(1) << o->dst;
                if (o->imm & 2u) M.asked += (uint64_t)glean_popc64((int64_t)active_mask);
                uint64_t bad = 0;
                if (active_mask == full_mask) {
                    for (int32_t l = 0; l < n; l++) {
                        const uint64_t lv = dp[l], fv = va[l], mv = vb[l];
                        const uint64_t w0 = is_sig ? (uint64_t)((int64_t)lv >= (int64_t)(mv - fv)) : (uint64_t)(lv >= (mv - fv));
                        const uint64_t lv1 = lv + fv - ((0u - w0) & mv);
                        const uint64_t w1 = is_sig ? (uint64_t)((int64_t)lv1 < (int64_t)fv) : (uint64_t)(lv1 < fv);
                        dp[l] = lv1; bad += (w0 ^ w1);
                    }
                } else {
                    for (int32_t l = 0; l < n; l++) {
                        const uint64_t act = (active_mask >> l) & 1u;
                        const uint64_t m = 0u - act;
                        const uint64_t lv = dp[l], fv = va[l], mv = vb[l];
                        const uint64_t w0 = is_sig ? (uint64_t)((int64_t)lv >= (int64_t)(mv - fv)) : (uint64_t)(lv >= (mv - fv));
                        const uint64_t lv1 = lv + fv - ((0u - w0) & mv);
                        const uint64_t w1 = is_sig ? (uint64_t)((int64_t)lv1 < (int64_t)fv) : (uint64_t)(lv1 < fv);
                        dp[l] = lv ^ (m & (lv ^ lv1)); bad += (w0 ^ w1) & act;
                    }
                }
                if (bad) M.wrong += bad;
                break;
            }
            case ARX_MOD_SUB_INPLACE: {
                uint64_t *GLEAN_RESTRICT dp = (uint64_t *)d->arrs[o->dst]->base_ptr + base;
                const int is_sig = (int)(o->imm & 1u);
                tile_direct_dirty |= UINT32_C(1) << o->dst;
                if (o->imm & 2u) M.asked += (uint64_t)glean_popc64((int64_t)active_mask);
                uint64_t bad = 0;
                if (active_mask == full_mask) {
                    for (int32_t l = 0; l < n; l++) {
                        const uint64_t lv = dp[l], fv = va[l], mv = vb[l];
                        const uint64_t w0 = is_sig ? (uint64_t)((int64_t)lv < (int64_t)fv) : (uint64_t)(lv < fv);
                        const uint64_t lv1 = lv + ((0u - w0) & mv) - fv;
                        const uint64_t w1 = is_sig ? (uint64_t)((int64_t)lv1 >= (int64_t)(mv - fv)) : (uint64_t)(lv1 >= (mv - fv));
                        dp[l] = lv1; bad += (w0 ^ w1);
                    }
                } else {
                    for (int32_t l = 0; l < n; l++) {
                        const uint64_t act = (active_mask >> l) & 1u;
                        const uint64_t m = 0u - act;
                        const uint64_t lv = dp[l], fv = va[l], mv = vb[l];
                        const uint64_t w0 = is_sig ? (uint64_t)((int64_t)lv < (int64_t)fv) : (uint64_t)(lv < fv);
                        const uint64_t lv1 = lv + ((0u - w0) & mv) - fv;
                        const uint64_t w1 = is_sig ? (uint64_t)((int64_t)lv1 >= (int64_t)(mv - fv)) : (uint64_t)(lv1 >= (mv - fv));
                        dp[l] = lv ^ (m & (lv ^ lv1)); bad += (w0 ^ w1) & act;
                    }
                }
                if (bad) M.wrong += bad;
                break;
            }
            }
        }
        if (has_when && tile_direct_dirty) {
            const uint32_t tidx = (uint32_t)base >> 6;
            uint32_t dm = tile_direct_dirty;
            while (dm) {
                const unsigned ai = (unsigned)GLEAN_CTZ64((uint64_t)dm);
                dm &= dm - 1u;
                mark_dirty_tile64(d->arrs[ai], tidx);
            }
        }
    }
    if (d->asked_per_lane) M.asked += (uint64_t)end * (uint64_t)d->asked_per_lane;
    if (!has_when) {
        for (int k = 0; k < (int)d->n_dirty; k++) {
            Reg *dr = d->dirty_regs[k];
            const uint8_t dk = d->dirty_kind[k];
            if (dk == 0u) mark_dirty_range(dr, 0, (size_t)end);
            else if (dk == 2u) {
                size_t span = (size_t)end * 2u;
                if (span > dr->dim[0]) span = dr->dim[0];
                mark_dirty_range(dr, 0, span);
            } else if (dk == 5u) {
                const unsigned s = (unsigned)d->dirty_off[k];
                size_t span = ((((size_t)(end - 1) >> s) << (s + 1u)) + ((size_t)2u << s));
                if (span > dr->dim[0]) span = dr->dim[0];
                mark_dirty_range(dr, 0, span);
            } else if (dk == 4u) {
                size_t span = (size_t)(((uint64_t)(end - 1) | d->dirty_off[k]) + 1u);
                if (span > dr->dim[0]) span = dr->dim[0];
                mark_dirty_range(dr, 0, span);
            } else {
                mark_dirty_range(dr, (size_t)d->dirty_off[k], (size_t)d->dirty_off[k] + (size_t)end);
            }
        }
    }
    return 1;
}

static GN_NOINLINE int vm_exec_vec_reduce_2d(const VecReduce2dDesc *d, int32_t M_end, int32_t D_end, const uint64_t *regs) {
    if (M_end <= 0 || D_end <= 0) return 1;
    const uint64_t uM = (uint64_t)M_end, uD = (uint64_t)D_end;
    if (uM > d->safe_M || uD > d->safe_D) return 0;
    const uint8_t kind = d->kind, act = d->act;
    if (kind >= RED2D_FLAT_MUL_U64 && kind <= RED2D_FLAT_MULQ) {
        const unsigned __int128 max_idx = (unsigned __int128)(uM - 1u) * (unsigned __int128)d->flat_stride + (unsigned __int128)(uD - 1u);
        if (max_idx >= (unsigned __int128)d->w->dim[0] || max_idx > (unsigned __int128)INT32_MAX) return 0;
    } else if (kind == RED2D_ARX) {
        for (int i = 0; i < (int)d->n_flats; i++) {
            const unsigned __int128 max_idx = (unsigned __int128)(uM - 1u) * (unsigned __int128)d->flat_strides[i] + (unsigned __int128)(uD - 1u);
            if (max_idx >= (unsigned __int128)d->flat_arrs[i]->dim[0] || max_idx > (unsigned __int128)INT32_MAX) return 0;
        }
    }
    // Tier 1 specialized zero-IR 4-way unrolled inner loops
    if (kind == RED2D_MAT2D_MUL_U64 || kind == RED2D_FLAT_MUL_U64) {
        uint64_t *GLEAN_RESTRICT acc = (uint64_t *)d->acc->base_ptr;
        const uint64_t *GLEAN_RESTRICT w = (const uint64_t *)d->w->base_ptr;
        const uint64_t *GLEAN_RESTRICT x = (const uint64_t *)d->x->base_ptr;
        const size_t stride = (kind == RED2D_MAT2D_MUL_U64) ? (size_t)d->w->dim[1] : (size_t)d->flat_stride;
        for (int32_t a = 0; a < M_end; a++) {
            const uint64_t *GLEAN_RESTRICT row = w + (size_t)a * stride;
            uint64_t s0 = 0, s1 = 0, s2 = 0, s3 = 0;
            int32_t j = 0;
            if (act == FLIP) {
                for (; j + 3 < D_end; j += 4) { s0 ^= row[j] * x[j]; s1 ^= row[j+1] * x[j+1]; s2 ^= row[j+2] * x[j+2]; s3 ^= row[j+3] * x[j+3]; }
                for (; j < D_end; j++) s0 ^= row[j] * x[j];
                acc[a] ^= (s0 ^ s1 ^ s2 ^ s3);
            } else {
                for (; j + 3 < D_end; j += 4) { s0 += row[j] * x[j]; s1 += row[j+1] * x[j+1]; s2 += row[j+2] * x[j+2]; s3 += row[j+3] * x[j+3]; }
                for (; j < D_end; j++) s0 += row[j] * x[j];
                const uint64_t tot = (s0 + s1) + (s2 + s3);
                if (act == ADD) acc[a] += tot; else acc[a] -= tot;
            }
        }
        mark_dirty_range(d->acc, 0, (size_t)M_end);
        return 1;
    }
    if (kind == RED2D_MAT2D_MUL_U32 || kind == RED2D_FLAT_MUL_U32) {
        uint32_t *GLEAN_RESTRICT acc = (uint32_t *)d->acc->base_ptr;
        const uint32_t *GLEAN_RESTRICT w = (const uint32_t *)d->w->base_ptr;
        const uint32_t *GLEAN_RESTRICT x = (const uint32_t *)d->x->base_ptr;
        const size_t stride = (kind == RED2D_MAT2D_MUL_U32) ? (size_t)d->w->dim[1] : (size_t)d->flat_stride;
        for (int32_t a = 0; a < M_end; a++) {
            const uint32_t *GLEAN_RESTRICT row = w + (size_t)a * stride;
            uint32_t s0 = 0, s1 = 0, s2 = 0, s3 = 0;
            int32_t j = 0;
            if (act == FLIP) {
                for (; j + 3 < D_end; j += 4) { s0 ^= row[j] * x[j]; s1 ^= row[j+1] * x[j+1]; s2 ^= row[j+2] * x[j+2]; s3 ^= row[j+3] * x[j+3]; }
                for (; j < D_end; j++) s0 ^= row[j] * x[j];
                acc[a] ^= (s0 ^ s1 ^ s2 ^ s3);
            } else {
                for (; j + 3 < D_end; j += 4) { s0 += row[j] * x[j]; s1 += row[j+1] * x[j+1]; s2 += row[j+2] * x[j+2]; s3 += row[j+3] * x[j+3]; }
                for (; j < D_end; j++) s0 += row[j] * x[j];
                const uint32_t tot = (s0 + s1) + (s2 + s3);
                if (act == ADD) acc[a] += tot; else acc[a] -= tot;
            }
        }
        mark_dirty_range(d->acc, 0, (size_t)M_end);
        return 1;
    }
    if (kind == RED2D_MAT2D_MULQ || kind == RED2D_FLAT_MULQ) {
        uint64_t *GLEAN_RESTRICT acc = (uint64_t *)d->acc->base_ptr;
        const int64_t *GLEAN_RESTRICT w = (const int64_t *)d->w->base_ptr;
        const int64_t *GLEAN_RESTRICT x = (const int64_t *)d->x->base_ptr;
        const size_t stride = (kind == RED2D_MAT2D_MULQ) ? (size_t)d->w->dim[1] : (size_t)d->flat_stride;
        for (int32_t a = 0; a < M_end; a++) {
            const int64_t *GLEAN_RESTRICT row = w + (size_t)a * stride;
            uint64_t s0 = 0, s1 = 0, s2 = 0, s3 = 0;
            int32_t j = 0;
            if (act == FLIP) {
                for (; j + 3 < D_end; j += 4) {
                    s0 ^= (uint64_t)glean_mulq(row[j], x[j]);
                    s1 ^= (uint64_t)glean_mulq(row[j+1], x[j+1]);
                    s2 ^= (uint64_t)glean_mulq(row[j+2], x[j+2]);
                    s3 ^= (uint64_t)glean_mulq(row[j+3], x[j+3]);
                }
                for (; j < D_end; j++) s0 ^= (uint64_t)glean_mulq(row[j], x[j]);
                acc[a] ^= (s0 ^ s1 ^ s2 ^ s3);
            } else {
                for (; j + 3 < D_end; j += 4) {
                    s0 += (uint64_t)glean_mulq(row[j], x[j]);
                    s1 += (uint64_t)glean_mulq(row[j+1], x[j+1]);
                    s2 += (uint64_t)glean_mulq(row[j+2], x[j+2]);
                    s3 += (uint64_t)glean_mulq(row[j+3], x[j+3]);
                }
                for (; j < D_end; j++) s0 += (uint64_t)glean_mulq(row[j], x[j]);
                const uint64_t tot = (s0 + s1) + (s2 + s3);
                if (act == ADD) acc[a] += tot; else acc[a] -= tot;
            }
        }
        mark_dirty_range(d->acc, 0, (size_t)M_end);
        return 1;
    }
    if (kind == RED2D_MAT2D_XOR_U64) {
        uint64_t *GLEAN_RESTRICT acc = (uint64_t *)d->acc->base_ptr;
        const uint64_t *GLEAN_RESTRICT w = (const uint64_t *)d->w->base_ptr;
        const uint64_t *GLEAN_RESTRICT x = (const uint64_t *)d->x->base_ptr;
        const size_t stride = (size_t)d->w->dim[1];
        for (int32_t a = 0; a < M_end; a++) {
            const uint64_t *GLEAN_RESTRICT row = w + (size_t)a * stride;
            uint64_t s0 = 0, s1 = 0, s2 = 0, s3 = 0;
            int32_t j = 0;
            if (act == FLIP) {
                for (; j + 3 < D_end; j += 4) { s0 ^= (row[j] ^ x[j]); s1 ^= (row[j+1] ^ x[j+1]); s2 ^= (row[j+2] ^ x[j+2]); s3 ^= (row[j+3] ^ x[j+3]); }
                for (; j < D_end; j++) s0 ^= (row[j] ^ x[j]);
                acc[a] ^= (s0 ^ s1 ^ s2 ^ s3);
            } else {
                for (; j + 3 < D_end; j += 4) { s0 += (row[j] ^ x[j]); s1 += (row[j+1] ^ x[j+1]); s2 += (row[j+2] ^ x[j+2]); s3 += (row[j+3] ^ x[j+3]); }
                for (; j < D_end; j++) s0 += (row[j] ^ x[j]);
                const uint64_t tot = (s0 + s1) + (s2 + s3);
                if (act == ADD) acc[a] += tot; else acc[a] -= tot;
            }
        }
        mark_dirty_range(d->acc, 0, (size_t)M_end);
        return 1;
    }
    if (kind == RED2D_MAT2D_XOR_U32) {
        uint32_t *GLEAN_RESTRICT acc = (uint32_t *)d->acc->base_ptr;
        const uint32_t *GLEAN_RESTRICT w = (const uint32_t *)d->w->base_ptr;
        const uint32_t *GLEAN_RESTRICT x = (const uint32_t *)d->x->base_ptr;
        const size_t stride = (size_t)d->w->dim[1];
        for (int32_t a = 0; a < M_end; a++) {
            const uint32_t *GLEAN_RESTRICT row = w + (size_t)a * stride;
            uint32_t s0 = 0, s1 = 0, s2 = 0, s3 = 0;
            int32_t j = 0;
            if (act == FLIP) {
                for (; j + 3 < D_end; j += 4) { s0 ^= (row[j] ^ x[j]); s1 ^= (row[j+1] ^ x[j+1]); s2 ^= (row[j+2] ^ x[j+2]); s3 ^= (row[j+3] ^ x[j+3]); }
                for (; j < D_end; j++) s0 ^= (row[j] ^ x[j]);
                acc[a] ^= (s0 ^ s1 ^ s2 ^ s3);
            } else {
                for (; j + 3 < D_end; j += 4) { s0 += (row[j] ^ x[j]); s1 += (row[j+1] ^ x[j+1]); s2 += (row[j+2] ^ x[j+2]); s3 += (row[j+3] ^ x[j+3]); }
                for (; j < D_end; j++) s0 += (row[j] ^ x[j]);
                const uint32_t tot = (s0 + s1) + (s2 + s3);
                if (act == ADD) acc[a] += tot; else acc[a] -= tot;
            }
        }
        mark_dirty_range(d->acc, 0, (size_t)M_end);
        return 1;
    }

    // Tier 2: General L1d-blocked 64-lane micro-IR reduction (RED2D_ARX, 1..4 accumulators)
    uint64_t invs[ARX_MAX_INVS];
    for (int k = 0; k < (int)d->n_invs; k++) invs[k] = regs[d->inv_regs[k]];
    uint64_t vbuf[ARX_MAX_VREGS][64];
    const ArxOp *ops = d->ops;
    const int nops = (int)d->nops;
    const int naccs = (int)d->n_accs;
    for (int32_t a = 0; a < M_end; a++) {
        uint64_t s0[RED2D_MAX_ACCS] = {0}, s1[RED2D_MAX_ACCS] = {0}, s2[RED2D_MAX_ACCS] = {0}, s3[RED2D_MAX_ACCS] = {0};
        for (int32_t base = 0; base < D_end; base += 64) {
            const int32_t n = (D_end - base < 64) ? (D_end - base) : 64;
            for (int pc = 0; pc < nops; pc++) {
                const ArxOp *o = &ops[pc];
                uint64_t *GLEAN_RESTRICT vd = vbuf[o->dst];
                const uint64_t *GLEAN_RESTRICT va = vbuf[o->a];
                const uint64_t *GLEAN_RESTRICT vb = vbuf[o->b];
                switch (o->op) {
                case ARX_LD_U8: { const uint8_t *sp = (const uint8_t *)d->arrs[o->a]->base_ptr + base; for (int32_t l = 0; l < n; l++) vd[l] = sp[l]; break; }
                case ARX_LD_I8: { const int8_t *sp = (const int8_t *)d->arrs[o->a]->base_ptr + base; for (int32_t l = 0; l < n; l++) vd[l] = (uint64_t)(int64_t)sp[l]; break; }
                case ARX_LD_U16: { const uint16_t *sp = (const uint16_t *)d->arrs[o->a]->base_ptr + base; for (int32_t l = 0; l < n; l++) vd[l] = sp[l]; break; }
                case ARX_LD_I16: { const int16_t *sp = (const int16_t *)d->arrs[o->a]->base_ptr + base; for (int32_t l = 0; l < n; l++) vd[l] = (uint64_t)(int64_t)sp[l]; break; }
                case ARX_LD_U32: { const uint32_t *sp = (const uint32_t *)d->arrs[o->a]->base_ptr + base; for (int32_t l = 0; l < n; l++) vd[l] = sp[l]; break; }
                case ARX_LD_I32: { const int32_t *sp = (const int32_t *)d->arrs[o->a]->base_ptr + base; for (int32_t l = 0; l < n; l++) vd[l] = (uint64_t)(int64_t)sp[l]; break; }
                case ARX_LD_64:  { const uint64_t *sp = (const uint64_t *)d->arrs[o->a]->base_ptr + base; for (int32_t l = 0; l < n; l++) vd[l] = sp[l]; break; }
                case ARX_LD_U8_M: { const uint8_t *sp = (const uint8_t *)d->arrs[o->a]->base_ptr; const uint64_t mk = o->imm; for (int32_t l = 0; l < n; l++) vd[l] = sp[(uint64_t)(base + l) & mk]; break; }
                case ARX_LD_I8_M: { const int8_t *sp = (const int8_t *)d->arrs[o->a]->base_ptr; const uint64_t mk = o->imm; for (int32_t l = 0; l < n; l++) vd[l] = (uint64_t)(int64_t)sp[(uint64_t)(base + l) & mk]; break; }
                case ARX_LD_U16_M: { const uint16_t *sp = (const uint16_t *)d->arrs[o->a]->base_ptr; const uint64_t mk = o->imm; for (int32_t l = 0; l < n; l++) vd[l] = sp[(uint64_t)(base + l) & mk]; break; }
                case ARX_LD_I16_M: { const int16_t *sp = (const int16_t *)d->arrs[o->a]->base_ptr; const uint64_t mk = o->imm; for (int32_t l = 0; l < n; l++) vd[l] = (uint64_t)(int64_t)sp[(uint64_t)(base + l) & mk]; break; }
                case ARX_LD_U32_M: { const uint32_t *sp = (const uint32_t *)d->arrs[o->a]->base_ptr; const uint64_t mk = o->imm; for (int32_t l = 0; l < n; l++) vd[l] = sp[(uint64_t)(base + l) & mk]; break; }
                case ARX_LD_I32_M: { const int32_t *sp = (const int32_t *)d->arrs[o->a]->base_ptr; const uint64_t mk = o->imm; for (int32_t l = 0; l < n; l++) vd[l] = (uint64_t)(int64_t)sp[(uint64_t)(base + l) & mk]; break; }
                case ARX_LD_64_M:  { const uint64_t *sp = (const uint64_t *)d->arrs[o->a]->base_ptr; const uint64_t mk = o->imm; for (int32_t l = 0; l < n; l++) vd[l] = sp[(uint64_t)(base + l) & mk]; break; }
                case ARX_LD_OFF_M: {
                    const uint8_t *bp = d->arrs[o->a]->base_ptr;
                    const uint64_t mk = o->imm & UINT32_MAX, off = o->imm >> 32;
                    for (int32_t l = 0; l < n; l++) vd[l] = arx_load_elem(bp, (size_t)(((uint64_t)(base + l) + off) & mk), o->b);
                    break;
                }
                case ARX_LD_OFF: {
                    const uint8_t *bp = d->arrs[o->a]->base_ptr;
                    const size_t start = (size_t)base + (size_t)o->imm;
                    for (int32_t l = 0; l < n; l++) vd[l] = arx_load_elem(bp, start + (size_t)l, o->b);
                    break;
                }
                case ARX_LD_S2: {
                    const uint8_t *bp = d->arrs[o->a]->base_ptr;
                    const size_t par = (size_t)o->imm;
                    for (int32_t l = 0; l < n; l++) vd[l] = arx_load_elem(bp, ((size_t)(base + l) << 1) + par, o->b);
                    break;
                }
                case ARX_LD_SHR6: {
                    const uint64_t v = arx_load_elem(d->arrs[o->a]->base_ptr, (size_t)(base >> 6), o->b);
                    for (int32_t l = 0; l < n; l++) vd[l] = v;
                    break;
                }
                case ARX_LD_ROW2D: {
                    const uint8_t *bp = d->arrs[o->a]->base_ptr;
                    const size_t start = (size_t)o->imm + (size_t)base;
                    for (int32_t l = 0; l < n; l++) vd[l] = arx_load_elem(bp, start + (size_t)l, o->b);
                    break;
                }
                case ARX_LD_XOR_K: {
                    const uint8_t *bp = d->arrs[o->a]->base_ptr;
                    const uint64_t kv = o->imm;
                    for (int32_t l = 0; l < n; l++) vd[l] = arx_load_elem(bp, (size_t)((uint64_t)(base + l) ^ kv), o->b);
                    break;
                }
                case ARX_LD_BFLY: {
                    const uint8_t *bp = d->arrs[o->a]->base_ptr;
                    const unsigned s = (unsigned)(o->imm & 31u);
                    const size_t half = (size_t)1u << s, lmask = half - 1u, hi_off = (o->imm & 64u) ? half : 0u;
                    for (int32_t l = 0; l < n; l++) {
                        const size_t p = (size_t)(base + l);
                        vd[l] = arx_load_elem(bp, (((p >> s) << (s + 1u)) | (p & lmask)) + hi_off, o->b);
                    }
                    break;
                }
                case ARX_LD_OUTER_I: {
                    const uint64_t av = (uint64_t)(int64_t)a;
                    for (int32_t l = 0; l < n; l++) vd[l] = av;
                    break;
                }
                case ARX_LD_OUTER_1D: {
                    const uint64_t av = arx_load_elem(d->arrs[o->a]->base_ptr, (size_t)a, o->b);
                    for (int32_t l = 0; l < n; l++) vd[l] = av;
                    break;
                }
                case ARX_LD_2D_AD:
                case ARX_LD_FLAT_AD: {
                    const uint8_t *bp = d->arrs[o->a]->base_ptr;
                    const size_t start = (size_t)a * (size_t)o->imm + (size_t)base;
                    if (o->b == 6) {
                        const uint64_t *sp = (const uint64_t *)bp + start;
                        for (int32_t l = 0; l < n; l++) vd[l] = sp[l];
                    } else if (o->b == 4) {
                        const uint32_t *sp = (const uint32_t *)bp + start;
                        for (int32_t l = 0; l < n; l++) vd[l] = sp[l];
                    } else if (o->b == 5) {
                        const int32_t *sp = (const int32_t *)bp + start;
                        for (int32_t l = 0; l < n; l++) vd[l] = (uint64_t)(int64_t)sp[l];
                    } else {
                        for (int32_t l = 0; l < n; l++) vd[l] = arx_load_elem(bp, start + (size_t)l, o->b);
                    }
                    break;
                }
                case ARX_LD_AD_MASK: {
                    const uint8_t *bp = d->arrs[o->a]->base_ptr;
                    const uint64_t mk = o->imm, ao = (uint64_t)a + (uint64_t)base;
                    if (o->b == 6) {
                        const uint64_t *sp = (const uint64_t *)bp;
                        for (int32_t l = 0; l < n; l++) vd[l] = sp[(size_t)((ao + (uint64_t)l) & mk)];
                    } else if (o->b == 4) {
                        const uint32_t *sp = (const uint32_t *)bp;
                        for (int32_t l = 0; l < n; l++) vd[l] = (uint64_t)sp[(size_t)((ao + (uint64_t)l) & mk)];
                    } else if (o->b == 5) {
                        const int32_t *sp = (const int32_t *)bp;
                        for (int32_t l = 0; l < n; l++) vd[l] = (uint64_t)(int64_t)sp[(size_t)((ao + (uint64_t)l) & mk)];
                    } else {
                        for (int32_t l = 0; l < n; l++) vd[l] = arx_load_elem(bp, (size_t)((ao + (uint64_t)l) & mk), o->b);
                    }
                    break;
                }
                case ARX_LD_2D_ADM: {
                    const uint8_t *bp = d->arrs[o->a]->base_ptr;
                    const size_t row = (size_t)a * (size_t)(o->imm >> 32);
                    const uint64_t mk = (uint64_t)(uint32_t)o->imm;
                    if (o->b == 5) {
                        const int32_t *sp = (const int32_t *)bp + row;
                        for (int32_t l = 0; l < n; l++) vd[l] = (uint64_t)(int64_t)sp[(size_t)((uint64_t)(base + l) & mk)];
                    } else if (o->b == 4) {
                        const uint32_t *sp = (const uint32_t *)bp + row;
                        for (int32_t l = 0; l < n; l++) vd[l] = (uint64_t)sp[(size_t)((uint64_t)(base + l) & mk)];
                    } else if (o->b == 6) {
                        const uint64_t *sp = (const uint64_t *)bp + row;
                        for (int32_t l = 0; l < n; l++) vd[l] = sp[(size_t)((uint64_t)(base + l) & mk)];
                    } else {
                        for (int32_t l = 0; l < n; l++) vd[l] = arx_load_elem(bp, row + (size_t)((uint64_t)(base + l) & mk), o->b);
                    }
                    break;
                }
                case ARX_LD_I: for (int32_t l = 0; l < n; l++) vd[l] = (uint64_t)(int64_t)(base + l); break;
                case ARX_LD_INV: { const uint64_t iv = invs[o->a]; for (int32_t l = 0; l < n; l++) vd[l] = iv; break; }
                case ARX_LD_IMM: { const uint64_t iv = o->imm; for (int32_t l = 0; l < n; l++) vd[l] = iv; break; }
                case ARX_ADD_W: for (int32_t l = 0; l < n; l++) vd[l] = va[l] + vb[l]; break;
                case ARX_SUB_W: for (int32_t l = 0; l < n; l++) vd[l] = va[l] - vb[l]; break;
                case ARX_MUL_W: for (int32_t l = 0; l < n; l++) vd[l] = va[l] * vb[l]; break;
                case ARX_ADD_U: for (int32_t l = 0; l < n; l++) vd[l] = (uint64_t)(uint32_t)((uint32_t)va[l] + (uint32_t)vb[l]); break;
                case ARX_ADD_I: for (int32_t l = 0; l < n; l++) vd[l] = (uint64_t)(int64_t)(int32_t)((uint32_t)va[l] + (uint32_t)vb[l]); break;
                case ARX_SUB_U: for (int32_t l = 0; l < n; l++) vd[l] = (uint64_t)(uint32_t)((uint32_t)va[l] - (uint32_t)vb[l]); break;
                case ARX_SUB_I: for (int32_t l = 0; l < n; l++) vd[l] = (uint64_t)(int64_t)(int32_t)((uint32_t)va[l] - (uint32_t)vb[l]); break;
                case ARX_MUL_U: for (int32_t l = 0; l < n; l++) vd[l] = (uint64_t)(uint32_t)((uint32_t)va[l] * (uint32_t)vb[l]); break;
                case ARX_MUL_I: for (int32_t l = 0; l < n; l++) vd[l] = (uint64_t)(int64_t)(int32_t)((uint32_t)va[l] * (uint32_t)vb[l]); break;
                case ARX_BAND:  for (int32_t l = 0; l < n; l++) vd[l] = va[l] & vb[l]; break;
                case ARX_BXOR:  for (int32_t l = 0; l < n; l++) vd[l] = va[l] ^ vb[l]; break;
                case ARX_BOR:   for (int32_t l = 0; l < n; l++) vd[l] = va[l] | vb[l]; break;
                case ARX_SHL_W: for (int32_t l = 0; l < n; l++) vd[l] = va[l] << (vb[l] & 63u); break;
                case ARX_SHR_W: for (int32_t l = 0; l < n; l++) vd[l] = va[l] >> (vb[l] & 63u); break;
                case ARX_SHR_L: for (int32_t l = 0; l < n; l++) vd[l] = (uint64_t)glean_ashr64((int64_t)va[l], (unsigned)(vb[l] & 63u)); break;
                case ARX_SHL_U: for (int32_t l = 0; l < n; l++) vd[l] = (uint64_t)(uint32_t)((uint32_t)va[l] << ((uint32_t)vb[l] & 31u)); break;
                case ARX_SHL_I: for (int32_t l = 0; l < n; l++) vd[l] = (uint64_t)(int64_t)(int32_t)((uint32_t)va[l] << ((uint32_t)vb[l] & 31u)); break;
                case ARX_SHR_U: for (int32_t l = 0; l < n; l++) vd[l] = (uint64_t)((uint32_t)va[l] >> ((uint32_t)vb[l] & 31u)); break;
                case ARX_SHR_I: for (int32_t l = 0; l < n; l++) vd[l] = (uint64_t)glean_ashr64((int64_t)(int32_t)(uint32_t)va[l], (unsigned)((uint32_t)vb[l] & 31u)); break;
                case ARX_NEG_W: for (int32_t l = 0; l < n; l++) vd[l] = 0u - va[l]; break;
                case ARX_NEG_U: for (int32_t l = 0; l < n; l++) vd[l] = (uint64_t)(uint32_t)(0u - (uint32_t)va[l]); break;
                case ARX_NEG_I: for (int32_t l = 0; l < n; l++) vd[l] = (uint64_t)(int64_t)(int32_t)(0u - (uint32_t)va[l]); break;
                case ARX_INV_W: for (int32_t l = 0; l < n; l++) vd[l] = ~va[l]; break;
                case ARX_INV_U: for (int32_t l = 0; l < n; l++) vd[l] = (uint64_t)(uint32_t)(~(uint32_t)va[l]); break;
                case ARX_I32:   for (int32_t l = 0; l < n; l++) vd[l] = (uint64_t)(int64_t)(int32_t)(uint32_t)va[l]; break;
                case ARX_U32:   for (int32_t l = 0; l < n; l++) vd[l] = (uint64_t)(uint32_t)va[l]; break;
                case ARX_NOT:   for (int32_t l = 0; l < n; l++) vd[l] = (uint64_t)(va[l] == 0u); break;
                case ARX_LT_S:  for (int32_t l = 0; l < n; l++) vd[l] = (uint64_t)((int64_t)va[l] < (int64_t)vb[l]); break;
                case ARX_LT_U:  for (int32_t l = 0; l < n; l++) vd[l] = (uint64_t)(va[l] < vb[l]); break;
                case ARX_LE_S:  for (int32_t l = 0; l < n; l++) vd[l] = (uint64_t)((int64_t)va[l] <= (int64_t)vb[l]); break;
                case ARX_LE_U:  for (int32_t l = 0; l < n; l++) vd[l] = (uint64_t)(va[l] <= vb[l]); break;
                case ARX_GT_S:  for (int32_t l = 0; l < n; l++) vd[l] = (uint64_t)((int64_t)va[l] > (int64_t)vb[l]); break;
                case ARX_GT_U:  for (int32_t l = 0; l < n; l++) vd[l] = (uint64_t)(va[l] > vb[l]); break;
                case ARX_GE_S:  for (int32_t l = 0; l < n; l++) vd[l] = (uint64_t)((int64_t)va[l] >= (int64_t)vb[l]); break;
                case ARX_GE_U:  for (int32_t l = 0; l < n; l++) vd[l] = (uint64_t)(va[l] >= vb[l]); break;
                case ARX_EQ:    for (int32_t l = 0; l < n; l++) vd[l] = (uint64_t)(va[l] == vb[l]); break;
                case ARX_NE:    for (int32_t l = 0; l < n; l++) vd[l] = (uint64_t)(va[l] != vb[l]); break;
                case ARX_SELECT: {
                    const uint64_t *GLEAN_RESTRICT vc = vbuf[o->imm];
                    for (int32_t l = 0; l < n; l++) {
                        const uint64_t m = 0u - (uint64_t)(vc[l] != 0u);
                        vd[l] = vb[l] ^ (m & (va[l] ^ vb[l]));
                    }
                    break;
                }
                case ARX_ROTL32: for (int32_t l = 0; l < n; l++) vd[l] = (uint64_t)glean_rotl32((uint32_t)va[l], (int64_t)vb[l]); break;
                case ARX_ROTR32: for (int32_t l = 0; l < n; l++) vd[l] = (uint64_t)glean_rotr32((uint32_t)va[l], (int64_t)vb[l]); break;
                case ARX_ROTL64: for (int32_t l = 0; l < n; l++) vd[l] = glean_rotl64(va[l], (int64_t)vb[l]); break;
                case ARX_ROTR64: for (int32_t l = 0; l < n; l++) vd[l] = glean_rotr64(va[l], (int64_t)vb[l]); break;
                case ARX_MULHI64: for (int32_t l = 0; l < n; l++) vd[l] = glean_mulhi64(va[l], vb[l]); break;
                case ARX_MULQ:   for (int32_t l = 0; l < n; l++) vd[l] = (uint64_t)glean_mulq((int64_t)va[l], (int64_t)vb[l]); break;
                case ARX_POPC32: for (int32_t l = 0; l < n; l++) vd[l] = (uint64_t)glean_popc32((int64_t)va[l]); break;
                case ARX_POPC64: for (int32_t l = 0; l < n; l++) vd[l] = (uint64_t)glean_popc64((int64_t)va[l]); break;
                case ARX_CLZ32:  for (int32_t l = 0; l < n; l++) vd[l] = (uint64_t)glean_clz32((int64_t)va[l]); break;
                case ARX_CLZ64:  for (int32_t l = 0; l < n; l++) vd[l] = (uint64_t)glean_clz64((int64_t)va[l]); break;
                case ARX_CTZ32:  for (int32_t l = 0; l < n; l++) vd[l] = (uint64_t)glean_ctz32((int64_t)va[l]); break;
                case ARX_CTZ64:  for (int32_t l = 0; l < n; l++) vd[l] = (uint64_t)glean_ctz64((int64_t)va[l]); break;
                case ARX_MOD_ADD: { const uint64_t *GLEAN_RESTRICT vm = vbuf[o->imm]; for (int32_t l = 0; l < n; l++) vd[l] = glean_mod_add(va[l], vb[l], vm[l]); break; }
                case ARX_MOD_SUB: { const uint64_t *GLEAN_RESTRICT vm = vbuf[o->imm]; for (int32_t l = 0; l < n; l++) vd[l] = glean_mod_sub(va[l], vb[l], vm[l]); break; }
                case ARX_ROTL32_K: { const uint32_t s = (uint32_t)o->imm & 31u, sr = (0u - s) & 31u; for (int32_t l = 0; l < n; l++) { const uint32_t x = (uint32_t)va[l]; vd[l] = (uint64_t)((x << s) | (x >> sr)); } break; }
                case ARX_ROTR32_K: { const uint32_t s = (uint32_t)o->imm & 31u, sl = (0u - s) & 31u; for (int32_t l = 0; l < n; l++) { const uint32_t x = (uint32_t)va[l]; vd[l] = (uint64_t)((x >> s) | (x << sl)); } break; }
                case ARX_ROTL64_K: { const uint32_t s = (uint32_t)o->imm & 63u, sr = (0u - s) & 63u; for (int32_t l = 0; l < n; l++) vd[l] = (va[l] << s) | (va[l] >> sr); break; }
                case ARX_ROTR64_K: { const uint32_t s = (uint32_t)o->imm & 63u, sl = (0u - s) & 63u; for (int32_t l = 0; l < n; l++) vd[l] = (va[l] >> s) | (va[l] << sl); break; }
                case ARX_SHL_WK: { const uint32_t s = (uint32_t)o->imm & 63u; for (int32_t l = 0; l < n; l++) vd[l] = va[l] << s; break; }
                case ARX_SHR_WK: { const uint32_t s = (uint32_t)o->imm & 63u; for (int32_t l = 0; l < n; l++) vd[l] = va[l] >> s; break; }
                case ARX_SHL_UK: { const uint32_t s = (uint32_t)o->imm & 31u; for (int32_t l = 0; l < n; l++) vd[l] = (uint64_t)(uint32_t)((uint32_t)va[l] << s); break; }
                case ARX_SHR_UK: { const uint32_t s = (uint32_t)o->imm & 31u; for (int32_t l = 0; l < n; l++) vd[l] = (uint64_t)((uint32_t)va[l] >> s); break; }
                case ARX_MUL_WK: { const uint64_t k = o->imm; for (int32_t l = 0; l < n; l++) vd[l] = va[l] * k; break; }
                case ARX_ADD_WK: { const uint64_t k = o->imm; for (int32_t l = 0; l < n; l++) vd[l] = va[l] + k; break; }
                case ARX_BXOR_K: { const uint64_t k = o->imm; for (int32_t l = 0; l < n; l++) vd[l] = va[l] ^ k; break; }
                case ARX_BAND_K: { const uint64_t k = o->imm; for (int32_t l = 0; l < n; l++) vd[l] = va[l] & k; break; }
                case ARX_BOR_K:  { const uint64_t k = o->imm; for (int32_t l = 0; l < n; l++) vd[l] = va[l] | k; break; }
                default: break;
                }
            }
            for (int k = 0; k < naccs; k++) {
                const uint64_t *GLEAN_RESTRICT res = vbuf[d->res_vregs[k]];
                uint64_t a0 = s0[k], a1 = s1[k], a2 = s2[k], a3 = s3[k];
                int32_t l = 0;
                if (d->acts[k] == FLIP) {
                    for (; l + 3 < n; l += 4) { a0 ^= res[l]; a1 ^= res[l+1]; a2 ^= res[l+2]; a3 ^= res[l+3]; }
                    for (; l < n; l++) a0 ^= res[l];
                } else {
                    for (; l + 3 < n; l += 4) { a0 += res[l]; a1 += res[l+1]; a2 += res[l+2]; a3 += res[l+3]; }
                    for (; l < n; l++) a0 += res[l];
                }
                s0[k] = a0; s1[k] = a1; s2[k] = a2; s3[k] = a3;
            }
        }
        for (int k = 0; k < naccs; k++) {
            const uint8_t ka = d->acts[k];
            const uint64_t tot = (ka == FLIP) ? (s0[k] ^ s1[k] ^ s2[k] ^ s3[k]) : ((s0[k] + s1[k]) + (s2[k] + s3[k]));
            if (d->accs[k]->bytes == 8) {
                uint64_t *GLEAN_RESTRICT acc = (uint64_t *)d->accs[k]->base_ptr;
                if (ka == ADD) acc[a] += tot;
                else if (ka == SUB) acc[a] -= tot;
                else acc[a] ^= tot;
            } else {
                uint32_t *GLEAN_RESTRICT acc = (uint32_t *)d->accs[k]->base_ptr;
                if (ka == ADD) acc[a] += (uint32_t)tot;
                else if (ka == SUB) acc[a] -= (uint32_t)tot;
                else acc[a] ^= (uint32_t)tot;
            }
        }
    }
    for (int k = 0; k < naccs; k++) mark_dirty_range(d->accs[k], 0, (size_t)M_end);
    return 1;
}

static uint64_t vm_run(const VmProg *prog, uint64_t *regs) {
    const VmOp *pc = prog->ops;
#if defined(__GNUC__) || defined(__clang__)
    __extension__ static void *const dispatch[OP_COUNT] = {
        [OP_HALT] = &&L_OP_HALT,
        [OP_MOV] = &&L_OP_MOV, [OP_MOVK] = &&L_OP_MOVK, [OP_I32] = &&L_OP_I32, [OP_U32] = &&L_OP_U32,
        [OP_ADD_W] = &&L_OP_ADD_W, [OP_ADD_I] = &&L_OP_ADD_I, [OP_ADD_U] = &&L_OP_ADD_U,
        [OP_SUB_W] = &&L_OP_SUB_W, [OP_SUB_I] = &&L_OP_SUB_I, [OP_SUB_U] = &&L_OP_SUB_U,
        [OP_MUL_W] = &&L_OP_MUL_W, [OP_MUL_I] = &&L_OP_MUL_I, [OP_MUL_U] = &&L_OP_MUL_U,
        [OP_BAND] = &&L_OP_BAND, [OP_BXOR] = &&L_OP_BXOR, [OP_BOR] = &&L_OP_BOR,
        [OP_SHL_I] = &&L_OP_SHL_I, [OP_SHL_U] = &&L_OP_SHL_U, [OP_SHL_W] = &&L_OP_SHL_W,
        [OP_SHR_I] = &&L_OP_SHR_I, [OP_SHR_U] = &&L_OP_SHR_U, [OP_SHR_L] = &&L_OP_SHR_L, [OP_SHR_W] = &&L_OP_SHR_W,
        [OP_LT_S] = &&L_OP_LT_S, [OP_LT_U] = &&L_OP_LT_U, [OP_LE_S] = &&L_OP_LE_S, [OP_LE_U] = &&L_OP_LE_U,
        [OP_GT_S] = &&L_OP_GT_S, [OP_GT_U] = &&L_OP_GT_U, [OP_GE_S] = &&L_OP_GE_S, [OP_GE_U] = &&L_OP_GE_U,
        [OP_EQ] = &&L_OP_EQ, [OP_NE] = &&L_OP_NE,
        [OP_DIV_I] = &&L_OP_DIV_I, [OP_DIV_U] = &&L_OP_DIV_U, [OP_DIV_L] = &&L_OP_DIV_L, [OP_DIV_W] = &&L_OP_DIV_W,
        [OP_MOD_I] = &&L_OP_MOD_I, [OP_MOD_U] = &&L_OP_MOD_U, [OP_MOD_L] = &&L_OP_MOD_L, [OP_MOD_W] = &&L_OP_MOD_W,
        [OP_ADD_WK] = &&L_OP_ADD_WK, [OP_ADD_IK] = &&L_OP_ADD_IK, [OP_ADD_UK] = &&L_OP_ADD_UK,
        [OP_SUB_WK] = &&L_OP_SUB_WK, [OP_SUB_IK] = &&L_OP_SUB_IK, [OP_SUB_UK] = &&L_OP_SUB_UK,
        [OP_MUL_WK] = &&L_OP_MUL_WK, [OP_MUL_IK] = &&L_OP_MUL_IK, [OP_MUL_UK] = &&L_OP_MUL_UK,
        [OP_BAND_K] = &&L_OP_BAND_K, [OP_BXOR_K] = &&L_OP_BXOR_K, [OP_BOR_K] = &&L_OP_BOR_K,
        [OP_SHL_WK] = &&L_OP_SHL_WK, [OP_SHL_IK] = &&L_OP_SHL_IK, [OP_SHL_UK] = &&L_OP_SHL_UK,
        [OP_SHR_LK] = &&L_OP_SHR_LK, [OP_SHR_WK] = &&L_OP_SHR_WK, [OP_SHR_IK] = &&L_OP_SHR_IK, [OP_SHR_UK] = &&L_OP_SHR_UK,
        [OP_LT_SK] = &&L_OP_LT_SK, [OP_LT_UK] = &&L_OP_LT_UK, [OP_LE_SK] = &&L_OP_LE_SK, [OP_GT_SK] = &&L_OP_GT_SK, [OP_GE_SK] = &&L_OP_GE_SK,
        [OP_EQ_K] = &&L_OP_EQ_K, [OP_NE_K] = &&L_OP_NE_K,
        [OP_NOT] = &&L_OP_NOT, [OP_BOOL] = &&L_OP_BOOL, [OP_NEG_W] = &&L_OP_NEG_W, [OP_NEG_I] = &&L_OP_NEG_I, [OP_NEG_U] = &&L_OP_NEG_U,
        [OP_INV_W] = &&L_OP_INV_W, [OP_INV_U] = &&L_OP_INV_U,
        [OP_JMP] = &&L_OP_JMP, [OP_JZ] = &&L_OP_JZ, [OP_JNZ] = &&L_OP_JNZ,
        [OP_JLE_SK] = &&L_OP_JLE_SK, [OP_JLT_SK] = &&L_OP_JLT_SK, [OP_JGE_SK] = &&L_OP_JGE_SK,
        [OP_JGT_SK] = &&L_OP_JGT_SK, [OP_JNE_K] = &&L_OP_JNE_K, [OP_JEQ_K] = &&L_OP_JEQ_K,
        [OP_FOR_UP_INIT] = &&L_OP_FOR_UP_INIT, [OP_FOR_UP_NEXT] = &&L_OP_FOR_UP_NEXT,
        [OP_FOR_DN_INIT] = &&L_OP_FOR_DN_INIT, [OP_FOR_DN_NEXT] = &&L_OP_FOR_DN_NEXT,
        [OP_LD1_U32] = &&L_OP_LD1_U32, [OP_LD1_I32] = &&L_OP_LD1_I32, [OP_LD1_64] = &&L_OP_LD1_64, [OP_LD1_GEN] = &&L_OP_LD1_GEN,
        [OP_LD2_I32] = &&L_OP_LD2_I32, [OP_LD2_I32K] = &&L_OP_LD2_I32K, [OP_LD2_64] = &&L_OP_LD2_64, [OP_LD2_64K] = &&L_OP_LD2_64K,
        [OP_LD_GEN] = &&L_OP_LD_GEN, [OP_LD_NEST] = &&L_OP_LD_NEST, [OP_LD_WIRE] = &&L_OP_LD_WIRE, [OP_LD_WIREK] = &&L_OP_LD_WIREK,
        [OP_ACT1_ADD_32] = &&L_OP_ACT1_ADD_32, [OP_ACT1_SUB_32] = &&L_OP_ACT1_SUB_32, [OP_ACT1_FLIP_32] = &&L_OP_ACT1_FLIP_32,
        [OP_ACT1_ADD_64] = &&L_OP_ACT1_ADD_64, [OP_ACT1_SUB_64] = &&L_OP_ACT1_SUB_64, [OP_ACT1_FLIP_64] = &&L_OP_ACT1_FLIP_64, [OP_ACT1_GEN] = &&L_OP_ACT1_GEN,
        [OP_ACT2_I32] = &&L_OP_ACT2_I32, [OP_ACT2_I32K] = &&L_OP_ACT2_I32K, [OP_ACT2_64] = &&L_OP_ACT2_64, [OP_ACT2_64K] = &&L_OP_ACT2_64K, [OP_ACT_NEST] = &&L_OP_ACT_NEST,
        [OP_ACT_WIRE_32] = &&L_OP_ACT_WIRE_32, [OP_ACT_WIRE_32K] = &&L_OP_ACT_WIRE_32K, [OP_ACT_WIRE_64] = &&L_OP_ACT_WIRE_64, [OP_ACT_WIRE_64K] = &&L_OP_ACT_WIRE_64K, [OP_ACT_GEN] = &&L_OP_ACT_GEN,
        [OP_SWAP] = &&L_OP_SWAP, [OP_TRADE_1D_CONST] = &&L_OP_TRADE_1D_CONST, [OP_TRADE_2D_CONST] = &&L_OP_TRADE_2D_CONST, [OP_TRADE_GEN] = &&L_OP_TRADE_GEN,
        [OP_ONCE_OUT_CHK] = &&L_OP_ONCE_OUT_CHK, [OP_ONCE_SET] = &&L_OP_ONCE_SET, [OP_ONCE_IN_CHK] = &&L_OP_ONCE_IN_CHK, [OP_ONCE_IN_ELSE] = &&L_OP_ONCE_IN_ELSE,
        [OP_ASK_NZ] = &&L_OP_ASK_NZ, [OP_ASK_Z] = &&L_OP_ASK_Z, [OP_ASK_TRUE] = &&L_OP_ASK_TRUE,
        [OP_LEND_PUSH] = &&L_OP_LEND_PUSH, [OP_LEND_POP] = &&L_OP_LEND_POP,
        [OP_WORD1] = &&L_OP_WORD1, [OP_WORD2] = &&L_OP_WORD2, [OP_WORD3] = &&L_OP_WORD3, [OP_CALL_FN] = &&L_OP_CALL_FN,
        [OP_VEC_RR] = &&L_OP_VEC_RR, [OP_VEC_CONST] = &&L_OP_VEC_CONST, [OP_VEC_LCG] = &&L_OP_VEC_LCG, [OP_VEC_STENCIL3_I32] = &&L_OP_VEC_STENCIL3_I32, [OP_CHECK_BOUND] = &&L_OP_CHECK_BOUND,
        [OP_VEC_RING_RR] = &&L_OP_VEC_RING_RR, [OP_VEC_RING_CONST] = &&L_OP_VEC_RING_CONST,
        [OP_VEC_WIRE_RR] = &&L_OP_VEC_WIRE_RR, [OP_VEC2_RR] = &&L_OP_VEC2_RR, [OP_VEC2_CONST] = &&L_OP_VEC2_CONST,
        [OP_VEC2_PLANE_RR] = &&L_OP_VEC2_PLANE_RR, [OP_VEC2_PLANE_CONST] = &&L_OP_VEC2_PLANE_CONST,
        [OP_VEC2_STENCIL5_I32] = &&L_OP_VEC2_STENCIL5_I32, [OP_VEC2_STENCIL5_I64] = &&L_OP_VEC2_STENCIL5_I64,
        [OP_VEC_NEST_RR] = &&L_OP_VEC_NEST_RR, [OP_VEC_NEST_CONST] = &&L_OP_VEC_NEST_CONST, [OP_VEC_NEST_SUM] = &&L_OP_VEC_NEST_SUM, [OP_VEC_NEST_MULTI] = &&L_OP_VEC_NEST_MULTI,
        [OP_VEC_EXACT1] = &&L_OP_VEC_EXACT1, [OP_VEC_EXACT2] = &&L_OP_VEC_EXACT2, [OP_VEC_EXACT3] = &&L_OP_VEC_EXACT3,
        [OP_VEC_TRADE] = &&L_OP_VEC_TRADE, [OP_VEC_MULTI] = &&L_OP_VEC_MULTI,
        [OP_VEC2_ROW_MULTI] = &&L_OP_VEC2_ROW_MULTI, [OP_VEC2_PLANE_MULTI] = &&L_OP_VEC2_PLANE_MULTI,
        [OP_RUNGS_SL2] = &&L_OP_RUNGS_SL2, [OP_VEC_SL2_STEP] = &&L_OP_VEC_SL2_STEP, [OP_VEC_SL2_JUMP] = &&L_OP_VEC_SL2_JUMP,
        [OP_VEC_SL2_ARR] = &&L_OP_VEC_SL2_ARR, [OP_RUNGS_MULTI_O1] = &&L_OP_RUNGS_MULTI_O1, [OP_VEC_LCG_IND] = &&L_OP_VEC_LCG_IND, [OP_VEC_ARX_FEISTEL] = &&L_OP_VEC_ARX_FEISTEL, [OP_VEC_REDUCE_2D] = &&L_OP_VEC_REDUCE_2D,
        [OP_XSHR_L] = &&L_OP_XSHR_L, [OP_XSHRMUL_L] = &&L_OP_XSHRMUL_L, [OP_XSHR_W] = &&L_OP_XSHR_W, [OP_XSHRMUL_W] = &&L_OP_XSHRMUL_W, [OP_SHR_LK_SUB] = &&L_OP_SHR_LK_SUB
    };
    #define VM_DISPATCH() do { op = *pc++; goto *dispatch[op.op]; } while (0)
    #define VM_CASE(name) L_##name:
    VmOp op;
    VM_DISPATCH();
#else
    #define VM_DISPATCH() continue
    #define VM_CASE(name) case name:
    for (;;) {
        const VmOp op = *pc++;
        switch (op.op) {
#endif
    VM_CASE(OP_HALT) return regs[op.dst];
    VM_CASE(OP_MOV)  regs[op.dst] = regs[op.src1]; VM_DISPATCH();
    VM_CASE(OP_MOVK) regs[op.dst] = op.u.imm; VM_DISPATCH();
    VM_CASE(OP_I32)  regs[op.dst] = I(regs[op.src1]); VM_DISPATCH();
    VM_CASE(OP_U32)  regs[op.dst] = U(regs[op.src1]); VM_DISPATCH();

    VM_CASE(OP_ADD_W) regs[op.dst] = regs[op.src1] + regs[op.src2]; VM_DISPATCH();
    VM_CASE(OP_ADD_I) regs[op.dst] = I(regs[op.src1] + regs[op.src2]); VM_DISPATCH();
    VM_CASE(OP_ADD_U) regs[op.dst] = U(regs[op.src1] + regs[op.src2]); VM_DISPATCH();
    VM_CASE(OP_SUB_W) regs[op.dst] = regs[op.src1] - regs[op.src2]; VM_DISPATCH();
    VM_CASE(OP_SUB_I) regs[op.dst] = I(regs[op.src1] - regs[op.src2]); VM_DISPATCH();
    VM_CASE(OP_SUB_U) regs[op.dst] = U(regs[op.src1] - regs[op.src2]); VM_DISPATCH();
    VM_CASE(OP_MUL_W) regs[op.dst] = regs[op.src1] * regs[op.src2]; VM_DISPATCH();
    VM_CASE(OP_MUL_I) regs[op.dst] = I(regs[op.src1] * regs[op.src2]); VM_DISPATCH();
    VM_CASE(OP_MUL_U) regs[op.dst] = U(regs[op.src1] * regs[op.src2]); VM_DISPATCH();
    VM_CASE(OP_BAND)  regs[op.dst] = regs[op.src1] & regs[op.src2]; VM_DISPATCH();
    VM_CASE(OP_BXOR)  regs[op.dst] = regs[op.src1] ^ regs[op.src2]; VM_DISPATCH();
    VM_CASE(OP_BOR)   regs[op.dst] = regs[op.src1] | regs[op.src2]; VM_DISPATCH();
    VM_CASE(OP_SHL_I) regs[op.dst] = I((uint32_t)regs[op.src1] << (regs[op.src2] & 31u)); VM_DISPATCH();
    VM_CASE(OP_SHL_U) regs[op.dst] = U((uint32_t)regs[op.src1] << (regs[op.src2] & 31u)); VM_DISPATCH();
    VM_CASE(OP_SHL_W) regs[op.dst] = regs[op.src1] << (regs[op.src2] & 63u); VM_DISPATCH();
    VM_CASE(OP_SHR_I) regs[op.dst] = I((int32_t)regs[op.src1] >> (regs[op.src2] & 31u)); VM_DISPATCH();
    VM_CASE(OP_SHR_U) regs[op.dst] = U((uint32_t)regs[op.src1] >> (regs[op.src2] & 31u)); VM_DISPATCH();
    VM_CASE(OP_SHR_L) regs[op.dst] = (uint64_t)((int64_t)regs[op.src1] >> (regs[op.src2] & 63u)); VM_DISPATCH();
    VM_CASE(OP_SHR_W) regs[op.dst] = regs[op.src1] >> (regs[op.src2] & 63u); VM_DISPATCH();
    VM_CASE(OP_LT_S)  regs[op.dst] = (uint64_t)((int64_t)regs[op.src1] < (int64_t)regs[op.src2]); VM_DISPATCH();
    VM_CASE(OP_LT_U)  regs[op.dst] = (uint64_t)(regs[op.src1] < regs[op.src2]); VM_DISPATCH();
    VM_CASE(OP_LE_S)  regs[op.dst] = (uint64_t)((int64_t)regs[op.src1] <= (int64_t)regs[op.src2]); VM_DISPATCH();
    VM_CASE(OP_LE_U)  regs[op.dst] = (uint64_t)(regs[op.src1] <= regs[op.src2]); VM_DISPATCH();
    VM_CASE(OP_GT_S)  regs[op.dst] = (uint64_t)((int64_t)regs[op.src1] > (int64_t)regs[op.src2]); VM_DISPATCH();
    VM_CASE(OP_GT_U)  regs[op.dst] = (uint64_t)(regs[op.src1] > regs[op.src2]); VM_DISPATCH();
    VM_CASE(OP_GE_S)  regs[op.dst] = (uint64_t)((int64_t)regs[op.src1] >= (int64_t)regs[op.src2]); VM_DISPATCH();
    VM_CASE(OP_GE_U)  regs[op.dst] = (uint64_t)(regs[op.src1] >= regs[op.src2]); VM_DISPATCH();
    VM_CASE(OP_EQ)    regs[op.dst] = (uint64_t)(regs[op.src1] == regs[op.src2]); VM_DISPATCH();
    VM_CASE(OP_NE)    regs[op.dst] = (uint64_t)(regs[op.src1] != regs[op.src2]); VM_DISPATCH();

    VM_CASE(OP_DIV_I) { const int32_t a = (int32_t)regs[op.src1], b = (int32_t)regs[op.src2]; if (!b) nothing(); regs[op.dst] = (uint64_t)(int64_t)(b == -1 ? (int32_t)(0u - (uint32_t)a) : a / b); VM_DISPATCH(); }
    VM_CASE(OP_DIV_U) { const uint32_t a = (uint32_t)regs[op.src1], b = (uint32_t)regs[op.src2]; if (!b) nothing(); regs[op.dst] = a / b; VM_DISPATCH(); }
    VM_CASE(OP_DIV_L) { const int64_t a = (int64_t)regs[op.src1], b = (int64_t)regs[op.src2]; if (!b) nothing(); regs[op.dst] = b == -1 ? 0 - (uint64_t)a : (uint64_t)(a / b); VM_DISPATCH(); }
    VM_CASE(OP_DIV_W) { const uint64_t a = regs[op.src1], b = regs[op.src2]; if (!b) nothing(); regs[op.dst] = a / b; VM_DISPATCH(); }
    VM_CASE(OP_MOD_I) { const int32_t a = (int32_t)regs[op.src1], b = (int32_t)regs[op.src2]; if (!b) nothing(); regs[op.dst] = (uint64_t)(int64_t)(b == -1 ? 0 : a % b); VM_DISPATCH(); }
    VM_CASE(OP_MOD_U) { const uint32_t a = (uint32_t)regs[op.src1], b = (uint32_t)regs[op.src2]; if (!b) nothing(); regs[op.dst] = a % b; VM_DISPATCH(); }
    VM_CASE(OP_MOD_L) { const int64_t a = (int64_t)regs[op.src1], b = (int64_t)regs[op.src2]; if (!b) nothing(); regs[op.dst] = b == -1 ? 0 : (uint64_t)(a % b); VM_DISPATCH(); }
    VM_CASE(OP_MOD_W) { const uint64_t a = regs[op.src1], b = regs[op.src2]; if (!b) nothing(); regs[op.dst] = a % b; VM_DISPATCH(); }

    VM_CASE(OP_ADD_WK) regs[op.dst] = regs[op.src1] + op.u.imm; VM_DISPATCH();
    VM_CASE(OP_ADD_IK) regs[op.dst] = I(regs[op.src1] + op.u.imm); VM_DISPATCH();
    VM_CASE(OP_ADD_UK) regs[op.dst] = U(regs[op.src1] + op.u.imm); VM_DISPATCH();
    VM_CASE(OP_SUB_WK) regs[op.dst] = regs[op.src1] - op.u.imm; VM_DISPATCH();
    VM_CASE(OP_SUB_IK) regs[op.dst] = I(regs[op.src1] - op.u.imm); VM_DISPATCH();
    VM_CASE(OP_SUB_UK) regs[op.dst] = U(regs[op.src1] - op.u.imm); VM_DISPATCH();
    VM_CASE(OP_MUL_WK) regs[op.dst] = regs[op.src1] * op.u.imm; VM_DISPATCH();
    VM_CASE(OP_MUL_IK) regs[op.dst] = I(regs[op.src1] * op.u.imm); VM_DISPATCH();
    VM_CASE(OP_MUL_UK) regs[op.dst] = U(regs[op.src1] * op.u.imm); VM_DISPATCH();
    VM_CASE(OP_BAND_K) regs[op.dst] = regs[op.src1] & op.u.imm; VM_DISPATCH();
    VM_CASE(OP_BXOR_K) regs[op.dst] = regs[op.src1] ^ op.u.imm; VM_DISPATCH();
    VM_CASE(OP_BOR_K)  regs[op.dst] = regs[op.src1] | op.u.imm; VM_DISPATCH();
    VM_CASE(OP_SHL_WK) regs[op.dst] = regs[op.src1] << (op.u.imm & 63u); VM_DISPATCH();
    VM_CASE(OP_SHL_IK) regs[op.dst] = I((uint32_t)regs[op.src1] << (op.u.imm & 31u)); VM_DISPATCH();
    VM_CASE(OP_SHL_UK) regs[op.dst] = U((uint32_t)regs[op.src1] << (op.u.imm & 31u)); VM_DISPATCH();
    VM_CASE(OP_SHR_LK) regs[op.dst] = (uint64_t)((int64_t)regs[op.src1] >> (op.u.imm & 63u)); VM_DISPATCH();
    VM_CASE(OP_SHR_WK) regs[op.dst] = regs[op.src1] >> (op.u.imm & 63u); VM_DISPATCH();
    VM_CASE(OP_SHR_IK) regs[op.dst] = I((int32_t)regs[op.src1] >> (op.u.imm & 31u)); VM_DISPATCH();
    VM_CASE(OP_SHR_UK) regs[op.dst] = U((uint32_t)regs[op.src1] >> (op.u.imm & 31u)); VM_DISPATCH();
    VM_CASE(OP_LT_SK)  regs[op.dst] = (uint64_t)((int64_t)regs[op.src1] < op.u.simm); VM_DISPATCH();
    VM_CASE(OP_LT_UK)  regs[op.dst] = (uint64_t)(regs[op.src1] < op.u.imm); VM_DISPATCH();
    VM_CASE(OP_LE_SK)  regs[op.dst] = (uint64_t)((int64_t)regs[op.src1] <= op.u.simm); VM_DISPATCH();
    VM_CASE(OP_GT_SK)  regs[op.dst] = (uint64_t)((int64_t)regs[op.src1] > op.u.simm); VM_DISPATCH();
    VM_CASE(OP_GE_SK)  regs[op.dst] = (uint64_t)((int64_t)regs[op.src1] >= op.u.simm); VM_DISPATCH();
    VM_CASE(OP_EQ_K)   regs[op.dst] = (uint64_t)(regs[op.src1] == op.u.imm); VM_DISPATCH();
    VM_CASE(OP_NE_K)   regs[op.dst] = (uint64_t)(regs[op.src1] != op.u.imm); VM_DISPATCH();

    VM_CASE(OP_NOT)   regs[op.dst] = (uint64_t)(!regs[op.src1]); VM_DISPATCH();
    VM_CASE(OP_BOOL)  regs[op.dst] = (uint64_t)(!!regs[op.src1]); VM_DISPATCH();
    VM_CASE(OP_NEG_W) regs[op.dst] = 0 - regs[op.src1]; VM_DISPATCH();
    VM_CASE(OP_NEG_I) regs[op.dst] = I(0 - regs[op.src1]); VM_DISPATCH();
    VM_CASE(OP_NEG_U) regs[op.dst] = U(0 - regs[op.src1]); VM_DISPATCH();
    VM_CASE(OP_INV_W) regs[op.dst] = ~regs[op.src1]; VM_DISPATCH();
    VM_CASE(OP_INV_U) regs[op.dst] = (uint32_t)~regs[op.src1]; VM_DISPATCH();

    VM_CASE(OP_JMP) pc += op.u.simm; VM_DISPATCH();
    VM_CASE(OP_JZ)  if (!regs[op.src1]) pc += op.u.simm; VM_DISPATCH();
    VM_CASE(OP_JNZ) if (regs[op.src1]) pc += op.u.simm; VM_DISPATCH();
    VM_CASE(OP_JLE_SK) if ((int64_t)regs[op.src1] <= (int64_t)(int16_t)op.src2) pc += op.u.simm; VM_DISPATCH();
    VM_CASE(OP_JLT_SK) if ((int64_t)regs[op.src1] <  (int64_t)(int16_t)op.src2) pc += op.u.simm; VM_DISPATCH();
    VM_CASE(OP_JGE_SK) if ((int64_t)regs[op.src1] >= (int64_t)(int16_t)op.src2) pc += op.u.simm; VM_DISPATCH();
    VM_CASE(OP_JGT_SK) if ((int64_t)regs[op.src1] >  (int64_t)(int16_t)op.src2) pc += op.u.simm; VM_DISPATCH();
    VM_CASE(OP_JNE_K)  if (regs[op.src1] != (uint64_t)(int64_t)(int16_t)op.src2) pc += op.u.simm; VM_DISPATCH();
    VM_CASE(OP_JEQ_K)  if (regs[op.src1] == (uint64_t)(int64_t)(int16_t)op.src2) pc += op.u.simm; VM_DISPATCH();

    VM_CASE(OP_FOR_UP_INIT) {
        const int32_t end = (int32_t)regs[op.src1];
        regs[op.dst] = 0; regs[op.src2] = (uint64_t)(int64_t)end;
        if (end <= 0) pc += op.u.simm;
        VM_DISPATCH();
    }
    VM_CASE(OP_FOR_UP_NEXT) {
        const int32_t x = (int32_t)regs[op.dst] + 1;
        if (x < (int32_t)regs[op.src2]) { regs[op.dst] = (uint64_t)(int64_t)x; pc += op.u.simm; }
        VM_DISPATCH();
    }
    VM_CASE(OP_FOR_DN_INIT) {
        const int32_t end = (int32_t)regs[op.src1];
        if (end <= 0) pc += op.u.simm;
        else regs[op.dst] = (uint64_t)(int64_t)(end - 1);
        VM_DISPATCH();
    }
    VM_CASE(OP_FOR_DN_NEXT) {
        const int32_t x = (int32_t)regs[op.dst];
        if (x > 0) { regs[op.dst] = (uint64_t)(int64_t)(x - 1); pc += op.u.simm; }
        VM_DISPATCH();
    }

    VM_CASE(OP_LD1_U32) {
        const Reg *r = op.u.reg; const uint64_t i = regs[op.src1];
        if (i >= r->dim[0]) past(r, i, r->dim[0]);
        regs[op.dst] = ((const uint32_t *)r->base_ptr)[i];
        VM_DISPATCH();
    }
    VM_CASE(OP_LD1_I32) {
        const Reg *r = op.u.reg; const uint64_t i = regs[op.src1];
        if (i >= r->dim[0]) past(r, i, r->dim[0]);
        regs[op.dst] = (uint64_t)(int64_t)((const int32_t *)r->base_ptr)[i];
        VM_DISPATCH();
    }
    VM_CASE(OP_LD1_64) {
        const Reg *r = op.u.reg; const uint64_t i = regs[op.src1];
        if (i >= r->dim[0]) past(r, i, r->dim[0]);
        regs[op.dst] = ((const uint64_t *)r->base_ptr)[i];
        VM_DISPATCH();
    }
    VM_CASE(OP_LD1_GEN) {
        const Reg *r = op.u.reg; const uint64_t i = regs[op.src1];
        if (i >= r->dim[0]) past(r, i, r->dim[0]);
        regs[op.dst] = load_cell(r, (size_t)i);
        VM_DISPATCH();
    }
    VM_CASE(OP_LD2_I32) {
        const Reg *r = op.u.reg; const uint64_t i0 = regs[op.src1], i1 = regs[op.src2];
        if (i0 >= r->dim[0]) past(r, i0, r->dim[0]);
        if (i1 >= r->dim[1]) past(r, i1, r->dim[1]);
        regs[op.dst] = (uint64_t)(int64_t)((const int32_t *)r->base_ptr)[i0 * r->dim[1] + i1];
        VM_DISPATCH();
    }
    VM_CASE(OP_LD2_I32K) {
        const Reg *r = op.u.reg; const uint64_t i0 = regs[op.src1];
        if (i0 >= r->dim[0]) past(r, i0, r->dim[0]);
        regs[op.dst] = (uint64_t)(int64_t)((const int32_t *)r->base_ptr)[i0 * r->dim[1] + op.src2];
        VM_DISPATCH();
    }
    VM_CASE(OP_LD2_64) {
        const Reg *r = op.u.reg; const uint64_t i0 = regs[op.src1], i1 = regs[op.src2];
        if (i0 >= r->dim[0]) past(r, i0, r->dim[0]);
        if (i1 >= r->dim[1]) past(r, i1, r->dim[1]);
        regs[op.dst] = ((const uint64_t *)r->base_ptr)[i0 * r->dim[1] + i1];
        VM_DISPATCH();
    }
    VM_CASE(OP_LD2_64K) {
        const Reg *r = op.u.reg; const uint64_t i0 = regs[op.src1];
        if (i0 >= r->dim[0]) past(r, i0, r->dim[0]);
        regs[op.dst] = ((const uint64_t *)r->base_ptr)[i0 * r->dim[1] + op.src2];
        VM_DISPATCH();
    }
    VM_CASE(OP_LD_GEN) {
        const PlaceDesc *pd = op.u.ptr;
        regs[op.dst] = vp_get(resolve_place(pd, regs));
        VM_DISPATCH();
    }
    VM_CASE(OP_LD_NEST) {
        const Reg *r = op.u.reg;
        regs[op.dst] = fit(r, glean_nest_get_direct(M.nest, r->key, regs[op.src1]));
        VM_DISPATCH();
    }
    VM_CASE(OP_LD_WIRE) {
        const Reg *r = op.u.reg; const uint64_t i = regs[op.src1];
        const BorrowFrame *f = &M.bframes[op.aux];
        if (i >= f->len) past(r, i, f->len);
        regs[op.dst] = fit(r, M.borrow_bases[op.aux][i]);
        VM_DISPATCH();
    }
    VM_CASE(OP_LD_WIREK) {
        const Reg *r = op.u.reg; const uint64_t i = op.src1;
        const BorrowFrame *f = &M.bframes[op.aux];
        if (i >= f->len) past(r, i, f->len);
        regs[op.dst] = fit(r, M.borrow_bases[op.aux][i]);
        VM_DISPATCH();
    }

    VM_CASE(OP_ACT1_ADD_32) {
        Reg *r = op.u.reg; const uint64_t i = regs[op.src1];
        if (i >= r->dim[0]) past(r, i, r->dim[0]);
        ((uint32_t *)r->base_ptr)[i] += (uint32_t)regs[op.src2];
        mark_dirty(r, (size_t)i);
        VM_DISPATCH();
    }
    VM_CASE(OP_ACT1_SUB_32) {
        Reg *r = op.u.reg; const uint64_t i = regs[op.src1];
        if (i >= r->dim[0]) past(r, i, r->dim[0]);
        ((uint32_t *)r->base_ptr)[i] -= (uint32_t)regs[op.src2];
        mark_dirty(r, (size_t)i);
        VM_DISPATCH();
    }
    VM_CASE(OP_ACT1_FLIP_32) {
        Reg *r = op.u.reg; const uint64_t i = regs[op.src1];
        if (i >= r->dim[0]) past(r, i, r->dim[0]);
        ((uint32_t *)r->base_ptr)[i] ^= (uint32_t)regs[op.src2];
        mark_dirty(r, (size_t)i);
        VM_DISPATCH();
    }
    VM_CASE(OP_ACT1_ADD_64) {
        Reg *r = op.u.reg; const uint64_t i = regs[op.src1];
        if (i >= r->dim[0]) past(r, i, r->dim[0]);
        ((uint64_t *)r->base_ptr)[i] += regs[op.src2];
        mark_dirty(r, (size_t)i);
        VM_DISPATCH();
    }
    VM_CASE(OP_ACT1_SUB_64) {
        Reg *r = op.u.reg; const uint64_t i = regs[op.src1];
        if (i >= r->dim[0]) past(r, i, r->dim[0]);
        ((uint64_t *)r->base_ptr)[i] -= regs[op.src2];
        mark_dirty(r, (size_t)i);
        VM_DISPATCH();
    }
    VM_CASE(OP_ACT1_FLIP_64) {
        Reg *r = op.u.reg; const uint64_t i = regs[op.src1];
        if (i >= r->dim[0]) past(r, i, r->dim[0]);
        ((uint64_t *)r->base_ptr)[i] ^= regs[op.src2];
        mark_dirty(r, (size_t)i);
        VM_DISPATCH();
    }
    VM_CASE(OP_ACT1_GEN) {
        Reg *r = op.u.reg; const uint64_t i = regs[op.src1];
        if (i >= r->dim[0]) past(r, i, r->dim[0]);
        const uint64_t old = load_cell(r, (size_t)i), x = op.aux == TURN ? 0 : regs[op.src2];
        store_cell(r, (size_t)i, op.aux == ADD ? old + x : op.aux == SUB ? old - x : op.aux == FLIP ? old ^ x : 0 - old);
        VM_DISPATCH();
    }
    VM_CASE(OP_ACT2_I32) {
        Reg *r = op.u.reg; const uint64_t i0 = regs[op.src1], i1 = regs[op.src2];
        if (i0 >= r->dim[0]) past(r, i0, r->dim[0]);
        if (i1 >= r->dim[1]) past(r, i1, r->dim[1]);
        const size_t k = (size_t)(i0 * r->dim[1] + i1);
        uint32_t *p = (uint32_t *)r->base_ptr;
        const uint32_t old = p[k], x = (uint32_t)regs[op.dst];
        p[k] = op.aux == ADD ? old + x : op.aux == SUB ? old - x : op.aux == FLIP ? old ^ x : 0u - old;
        mark_dirty(r, k);
        VM_DISPATCH();
    }
    VM_CASE(OP_ACT2_I32K) {
        Reg *r = op.u.reg; const uint64_t i0 = regs[op.src1];
        if (i0 >= r->dim[0]) past(r, i0, r->dim[0]);
        const size_t k = (size_t)(i0 * r->dim[1] + op.src2);
        uint32_t *p = (uint32_t *)r->base_ptr;
        const uint32_t old = p[k], x = (uint32_t)regs[op.dst];
        p[k] = op.aux == ADD ? old + x : op.aux == SUB ? old - x : op.aux == FLIP ? old ^ x : 0u - old;
        mark_dirty(r, k);
        VM_DISPATCH();
    }
    VM_CASE(OP_ACT2_64) {
        Reg *r = op.u.reg; const uint64_t i0 = regs[op.src1], i1 = regs[op.src2];
        if (i0 >= r->dim[0]) past(r, i0, r->dim[0]);
        if (i1 >= r->dim[1]) past(r, i1, r->dim[1]);
        const size_t k = (size_t)(i0 * r->dim[1] + i1);
        uint64_t *p = (uint64_t *)r->base_ptr;
        const uint64_t old = p[k], x = regs[op.dst];
        p[k] = op.aux == ADD ? old + x : op.aux == SUB ? old - x : op.aux == FLIP ? old ^ x : 0 - old;
        mark_dirty(r, k);
        VM_DISPATCH();
    }
    VM_CASE(OP_ACT2_64K) {
        Reg *r = op.u.reg; const uint64_t i0 = regs[op.src1];
        if (i0 >= r->dim[0]) past(r, i0, r->dim[0]);
        const size_t k = (size_t)(i0 * r->dim[1] + op.src2);
        uint64_t *p = (uint64_t *)r->base_ptr;
        const uint64_t old = p[k], x = regs[op.dst];
        p[k] = op.aux == ADD ? old + x : op.aux == SUB ? old - x : op.aux == FLIP ? old ^ x : 0 - old;
        mark_dirty(r, k);
        VM_DISPATCH();
    }
    VM_CASE(OP_ACT_NEST) {
        const Reg *r = op.u.reg;
        const uint64_t at = regs[op.src1];
        if (op.aux != TURN) {
            const uint64_t x = regs[op.src2];
            if ((x & r->ones) == 0) VM_DISPATCH();
            uint64_t *w = glean_nest_put_direct(M.nest, r->key, at);
            const uint64_t old = fit(r, *w);
            *w = fit(r, op.aux == ADD ? old + x : op.aux == SUB ? old - x : old ^ x);
        } else {
            const uint64_t old = fit(r, glean_nest_get_direct(M.nest, r->key, at));
            const uint64_t nv = fit(r, 0 - old);
            if (nv != old) *glean_nest_put_direct(M.nest, r->key, at) = nv;
        }
        VM_DISPATCH();
    }
    VM_CASE(OP_ACT_WIRE_32) {
        const Reg *r = op.u.reg;
        const unsigned depth = op.aux >> 2, act = op.aux & 3u;
        BorrowFrame *f = &M.bframes[depth];
        const uint64_t i = regs[op.src1];
        if (i >= f->len) past(r, i, f->len);
        uint64_t *p = M.borrow_bases[depth];
        const uint32_t old = (uint32_t)p[i], x = (uint32_t)regs[op.src2];
        const uint32_t nv = act == ADD ? old + x : act == SUB ? old - x : old ^ x;
        p[i] = r->sign ? (uint64_t)(int64_t)(int32_t)nv : (uint64_t)nv;
        vm_borrow_touch(f, (size_t)i);
        VM_DISPATCH();
    }
    VM_CASE(OP_ACT_WIRE_32K) {
        const Reg *r = op.u.reg;
        const unsigned depth = op.aux >> 2, act = op.aux & 3u;
        BorrowFrame *f = &M.bframes[depth];
        const uint64_t i = op.src1;
        if (i >= f->len) past(r, i, f->len);
        uint64_t *p = M.borrow_bases[depth];
        const uint32_t old = (uint32_t)p[i], x = (uint32_t)regs[op.src2];
        const uint32_t nv = act == ADD ? old + x : act == SUB ? old - x : old ^ x;
        p[i] = r->sign ? (uint64_t)(int64_t)(int32_t)nv : (uint64_t)nv;
        vm_borrow_touch(f, (size_t)i);
        VM_DISPATCH();
    }
    VM_CASE(OP_ACT_WIRE_64) {
        const Reg *r = op.u.reg;
        const unsigned depth = op.aux >> 2, act = op.aux & 3u;
        BorrowFrame *f = &M.bframes[depth];
        const uint64_t i = regs[op.src1];
        if (i >= f->len) past(r, i, f->len);
        uint64_t *p = M.borrow_bases[depth];
        const uint64_t x = regs[op.src2];
        if (act == ADD) p[i] += x; else if (act == SUB) p[i] -= x; else p[i] ^= x;
        vm_borrow_touch(f, (size_t)i);
        VM_DISPATCH();
    }
    VM_CASE(OP_ACT_WIRE_64K) {
        const Reg *r = op.u.reg;
        const unsigned depth = op.aux >> 2, act = op.aux & 3u;
        BorrowFrame *f = &M.bframes[depth];
        const uint64_t i = op.src1;
        if (i >= f->len) past(r, i, f->len);
        uint64_t *p = M.borrow_bases[depth];
        const uint64_t x = regs[op.src2];
        if (act == ADD) p[i] += x; else if (act == SUB) p[i] -= x; else p[i] ^= x;
        vm_borrow_touch(f, (size_t)i);
        VM_DISPATCH();
    }
    VM_CASE(OP_ACT_GEN) {
        const ActGenDesc *d = op.u.ptr;
        const Reg *r = d->p.r;
        const VmPlace at = resolve_place(&d->p, regs);
        const uint64_t old = vp_get(at), x = d->act == TURN ? 0 : regs[d->val_reg];
        const uint64_t v = d->act == ADD ? old + x : d->act == SUB ? old - x : d->act == FLIP ? old ^ x : 0 - old;
        if (r->whole) { vp_set(at, v); VM_DISPATCH(); }
        if (r->masked) { vp_set(at, v & r->mask); VM_DISPATCH(); }
        if (!r->m || r->m > (unsigned __int128)INT32_MAX || r->lo < INT32_MIN || r->lo > INT32_MAX)
            stop("%s: %s goes round in more numbers than its steps are counted in", M.law, r->name);
        const int64_t lo64 = r->lo, m64 = (int64_t)(uint64_t)r->m;
        if (d->act == TURN) {
            vp_set(at, (uint64_t)(lo64 + glean_rest(-(int64_t)old - lo64, m64)));
            VM_DISPATCH();
        }
        if (d->act == FLIP) {
            vp_set(at, (uint64_t)(lo64 + (int64_t)((uint64_t)((int64_t)old - lo64) ^ (uint64_t)glean_rest((int64_t)x, m64))));
            VM_DISPATCH();
        }
        ask((int64_t)x == (int64_t)(int32_t)x);
        const int64_t step = d->act == SUB ? -(int64_t)(int32_t)x : (int64_t)(int32_t)x;
        int64_t s = (int64_t)old + (step % m64);
        s -= m64 & -(int64_t)(s >= lo64 + m64);
        s += m64 & -(int64_t)(s < lo64);
        vp_set(at, (uint64_t)s);
        VM_DISPATCH();
    }

    VM_CASE(OP_SWAP) {
        const SwapDesc *d = op.u.ptr;
        if (d->a.r->nest && d->b.r->nest) {
            const uint64_t ia = regs[d->a.ix[0]], ib = regs[d->b.ix[0]];
            const uint64_t x = fit(d->a.r, glean_nest_get_direct(M.nest, d->a.r->key, ia));
            const uint64_t y = fit(d->b.r, glean_nest_get_direct(M.nest, d->b.r->key, ib));
            const uint64_t nx = fit(d->a.r, y), ny = fit(d->b.r, x);
            if (nx != x) glean_nest_write_direct(M.nest, d->a.r->key, ia, nx);
            if (ny != y) glean_nest_write_direct(M.nest, d->b.r->key, ib, ny);
            VM_DISPATCH();
        }
        const VmPlace a = resolve_place(&d->a, regs), b = resolve_place(&d->b, regs);
        const uint64_t x = vp_get(a), y = vp_get(b);
        vp_set(a, y); vp_set(b, x);
        VM_DISPATCH();
    }
    VM_CASE(OP_TRADE_1D_CONST) {
        const TradeConstDesc *d = op.u.ptr;
        Reg *r = d->r, *q = d->q;
        const uint64_t ir = regs[d->rx0], iq = regs[d->qx0];
        if (ir >= r->dim[0]) past(r, ir, r->dim[0]);
        if (iq >= q->dim[0]) past(q, iq, q->dim[0]);
        M.asked += 3;
        if (r->bytes == 4 && r->sign && q->bytes == 8 && q->sign) {
            trade_pair_i32_i64(&((int32_t *)r->base_ptr)[ir], &((int64_t *)q->base_ptr)[iq],
                               d->m, d->mu_m, d->shift_m, d->n, d->mu_n, d->shift_n);
            mark_dirty(r, (size_t)ir);
            mark_dirty(q, (size_t)iq);
        } else if (r->bytes == 8 && r->sign && q->bytes == 8 && q->sign) {
            trade_pair_i64_i64(&((int64_t *)r->base_ptr)[ir], &((int64_t *)q->base_ptr)[iq],
                               d->m, d->mu_m, d->shift_m, d->n, d->mu_n, d->shift_n);
            mark_dirty(r, (size_t)ir);
            mark_dirty(q, (size_t)iq);
        } else {
            const int64_t a = (int64_t)load_cell(r, (size_t)ir), b = (int64_t)load_cell(q, (size_t)iq);
            int64_t rem_a, rem_b, p, qv;
            const int64_t u = ediv_const(a, d->m, d->mu_m, d->shift_m, &rem_a);
            const int64_t w = ediv_const(b, d->n, d->mu_n, d->shift_n, &rem_b);
            const int ok1 = !__builtin_mul_overflow(u, d->n, &p) && !__builtin_add_overflow(p, rem_b, &p) && same(r->t, fit(r, (uint64_t)p), I64, (uint64_t)p);
            const int ok2 = !__builtin_mul_overflow(w, d->m, &qv) && !__builtin_add_overflow(qv, rem_a, &qv) && same(q->t, fit(q, (uint64_t)qv), I64, (uint64_t)qv);
            M.wrong += (uint64_t)(!ok1) + (uint64_t)(!ok2);
            store_cell(r, (size_t)ir, (uint64_t)u * (uint64_t)d->n + (uint64_t)rem_b);
            store_cell(q, (size_t)iq, (uint64_t)w * (uint64_t)d->m + (uint64_t)rem_a);
        }
        VM_DISPATCH();
    }
    VM_CASE(OP_TRADE_2D_CONST) {
        const TradeConstDesc *d = op.u.ptr;
        Reg *r = d->r, *q = d->q;
        const uint64_t r0 = regs[d->rx0], r1 = regs[d->rx1], q0 = regs[d->qx0], q1 = regs[d->qx1];
        if (r0 >= r->dim[0]) past(r, r0, r->dim[0]);
        if (r1 >= r->dim[1]) past(r, r1, r->dim[1]);
        if (q0 >= q->dim[0]) past(q, q0, q->dim[0]);
        if (q1 >= q->dim[1]) past(q, q1, q->dim[1]);
        const size_t ir = (size_t)(r0 * r->dim[1] + r1), iq = (size_t)(q0 * q->dim[1] + q1);
        M.asked += 3;
        if (r->bytes == 4 && r->sign && q->bytes == 8 && q->sign) {
            trade_pair_i32_i64(&((int32_t *)r->base_ptr)[ir], &((int64_t *)q->base_ptr)[iq],
                               d->m, d->mu_m, d->shift_m, d->n, d->mu_n, d->shift_n);
            mark_dirty(r, ir);
            mark_dirty(q, iq);
        } else if (r->bytes == 8 && r->sign && q->bytes == 8 && q->sign) {
            trade_pair_i64_i64(&((int64_t *)r->base_ptr)[ir], &((int64_t *)q->base_ptr)[iq],
                               d->m, d->mu_m, d->shift_m, d->n, d->mu_n, d->shift_n);
            mark_dirty(r, ir);
            mark_dirty(q, iq);
        } else {
            const int64_t a = (int64_t)load_cell(r, ir), b = (int64_t)load_cell(q, iq);
            int64_t rem_a, rem_b, p, qv;
            const int64_t u = ediv_const(a, d->m, d->mu_m, d->shift_m, &rem_a);
            const int64_t w = ediv_const(b, d->n, d->mu_n, d->shift_n, &rem_b);
            const int ok1 = !__builtin_mul_overflow(u, d->n, &p) && !__builtin_add_overflow(p, rem_b, &p) && same(r->t, fit(r, (uint64_t)p), I64, (uint64_t)p);
            const int ok2 = !__builtin_mul_overflow(w, d->m, &qv) && !__builtin_add_overflow(qv, rem_a, &qv) && same(q->t, fit(q, (uint64_t)qv), I64, (uint64_t)qv);
            M.wrong += (uint64_t)(!ok1) + (uint64_t)(!ok2);
            store_cell(r, ir, (uint64_t)u * (uint64_t)d->n + (uint64_t)rem_b);
            store_cell(q, iq, (uint64_t)w * (uint64_t)d->m + (uint64_t)rem_a);
        }
        VM_DISPATCH();
    }
    VM_CASE(OP_TRADE_GEN) {
        const TradeGenDesc *d = op.u.ptr;
        const int64_t m = (int64_t)regs[d->m_reg], n = (int64_t)regs[d->n_reg];
        const VmPlace pa = resolve_place(&d->a, regs), pb = resolve_place(&d->b, regs);
        const int64_t a = (int64_t)vp_get(pa), b = (int64_t)vp_get(pb); int64_t p, qv;
        ask(m > 0 && n > 0);
        if (!m || !n) stop("%s: %s and %s trade by nothing", M.law, d->a.r->name, d->b.r->name);
        if (m < 0 || n < 0) stop("%s: %s and %s trade by a negative number", M.law, d->a.r->name, d->b.r->name);
        const int64_t rv = glean_rest(a, m), tv = glean_rest(b, n);
        const int64_t x = (int64_t)((uint64_t)a - (uint64_t)rv), y = (int64_t)((uint64_t)b - (uint64_t)tv);
        const int64_t u = x / m, w = y / n;
        ask(!__builtin_mul_overflow(u, n, &p) && !__builtin_add_overflow(p, tv, &p) && same(d->a.r->t, fit(d->a.r, (uint64_t)p), I64, (uint64_t)p));
        ask(!__builtin_mul_overflow(w, m, &qv) && !__builtin_add_overflow(qv, rv, &qv) && same(d->b.r->t, fit(d->b.r, (uint64_t)qv), I64, (uint64_t)qv));
        vp_set(pa, (uint64_t)u * (uint64_t)n + (uint64_t)tv);
        vp_set(pb, (uint64_t)w * (uint64_t)m + (uint64_t)rv);
        VM_DISPATCH();
    }

    VM_CASE(OP_ONCE_OUT_CHK) {
        const OnceDesc *d = op.u.ptr;
        const Reg *r = d->p.r;
        const uint64_t now = regs[d->now_reg];
        uint64_t is;
        if (r->own && r->dims == 1 && r->bytes == 4 && r->sign) {
            const uint64_t i = regs[d->p.ix[0]];
            if (i >= r->dim[0]) past(r, i, r->dim[0]);
            is = (uint64_t)(int64_t)((const int32_t *)r->base_ptr)[i];
        } else {
            is = vp_get(resolve_place(&d->p, regs));
        }
        regs[d->is_reg] = is;
        ask((int64_t)now != d->z && same(r->t, fit(r, now), I64, now) && !same(r->t, is, I64, now));
        if (!same(r->t, is, d->tz, (uint64_t)d->z)) pc += d->jump_off;
        VM_DISPATCH();
    }
    VM_CASE(OP_ONCE_SET) {
        const OnceDesc *d = op.u.ptr;
        const VmPlace at = resolve_place(&d->p, regs);
        vp_set(at, op.aux ? regs[d->now_reg] : (uint64_t)d->z);
        VM_DISPATCH();
    }
    VM_CASE(OP_ONCE_IN_CHK) {
        const OnceDesc *d = op.u.ptr;
        const Reg *r = d->p.r;
        const uint64_t now = regs[d->now_reg];
        uint64_t is;
        if (r->own && r->dims == 1 && r->bytes == 4 && r->sign) {
            const uint64_t i = regs[d->p.ix[0]];
            if (i >= r->dim[0]) past(r, i, r->dim[0]);
            is = (uint64_t)(int64_t)((const int32_t *)r->base_ptr)[i];
        } else {
            is = vp_get(resolve_place(&d->p, regs));
        }
        regs[d->is_reg] = is;
        if (is != fit(r, now)) pc += d->jump_off;
        VM_DISPATCH();
    }
    VM_CASE(OP_ONCE_IN_ELSE) {
        const OnceDesc *d = op.u.ptr;
        if (!same(d->p.r->t, regs[d->is_reg], d->tz, (uint64_t)d->z)) pc += d->else_jump_off;
        VM_DISPATCH();
    }
    VM_CASE(OP_ASK_NZ)   ask(regs[op.src1] != 0); VM_DISPATCH();
    VM_CASE(OP_ASK_Z)    ask(regs[op.src1] == 0); VM_DISPATCH();
    VM_CASE(OP_ASK_TRUE) ask(1); VM_DISPATCH();

    VM_CASE(OP_LEND_PUSH) vm_borrow_push(op.aux, (size_t)op.u.imm); VM_DISPATCH();
    VM_CASE(OP_LEND_POP)  vm_borrow_pop(op.aux, (int)op.src1); VM_DISPATCH();

    VM_CASE(OP_WORD1) regs[op.dst] = (uint64_t)((int64_t (*)(int64_t))op.u.ptr)((int64_t)regs[op.src1]); VM_DISPATCH();
    VM_CASE(OP_WORD2) regs[op.dst] = (uint64_t)((int64_t (*)(int64_t, int64_t))op.u.ptr)((int64_t)regs[op.src1], (int64_t)regs[op.src2]); VM_DISPATCH();
    VM_CASE(OP_WORD3) {
        const Word3Desc *wd = op.u.ptr;
        regs[op.dst] = (uint64_t)((int64_t (*)(int64_t, int64_t, int64_t))wd->fn)((int64_t)regs[wd->a], (int64_t)regs[wd->b], (int64_t)regs[wd->c]);
        VM_DISPATCH();
    }
    VM_CASE(OP_CALL_FN) {
        regs[op.dst] = vm_call_fn((const CallDesc *)op.u.ptr, regs);
        VM_DISPATCH();
    }

    VM_CASE(OP_VEC_RR) {
        vm_exec_vec_rr((const VecRRDesc *)op.u.ptr, (int32_t)regs[op.src1]);
        VM_DISPATCH();
    }
    VM_CASE(OP_VEC_CONST) {
        const VecConstDesc *d = op.u.ptr;
        vm_exec_vec_const(d, (int32_t)regs[op.src1], regs[d->val_reg]);
        VM_DISPATCH();
    }
    VM_CASE(OP_VEC_LCG) {
        const VecLcgDesc *d = op.u.ptr;
        vm_exec_vec_lcg(d, (int32_t)regs[op.src1], d->sh_is_const ? d->sh_k : regs[d->sh_slot]);
        VM_DISPATCH();
    }
    VM_CASE(OP_VEC_STENCIL3_I32) {
        vm_exec_vec_stencil3_i32((const VecStencil3Desc *)op.u.ptr, (int32_t)regs[op.src1]);
        VM_DISPATCH();
    }
    VM_CASE(OP_CHECK_BOUND) {
        const Reg *r = op.u.reg;
        const int32_t end = (int32_t)regs[op.src1];
        if (end > 0 && (uint64_t)end > r->dim[0]) past(r, op.aux ? r->dim[0] : (uint64_t)(end - 1), r->dim[0]);
        VM_DISPATCH();
    }
    VM_CASE(OP_VEC_RING_RR) {
        vm_exec_vec_ring_rr((const VecRingDesc *)op.u.ptr, (int32_t)regs[op.src1]);
        VM_DISPATCH();
    }
    VM_CASE(OP_VEC_RING_CONST) {
        const VecRingDesc *d = op.u.ptr;
        vm_exec_vec_ring_const(d, (int32_t)regs[op.src1], regs[d->val_reg]);
        VM_DISPATCH();
    }
    VM_CASE(OP_VEC_WIRE_RR) {
        vm_exec_vec_wire_rr((const VecWireRRDesc *)op.u.ptr, (int32_t)regs[op.src1]);
        VM_DISPATCH();
    }
    VM_CASE(OP_VEC2_RR) {
        const Vec2RRDesc *d = op.u.ptr;
        vm_exec_vec2_rr(d, (int32_t)regs[op.src1], regs[d->dy_reg], regs[d->sy_reg]);
        VM_DISPATCH();
    }
    VM_CASE(OP_VEC2_CONST) {
        const Vec2ConstDesc *d = op.u.ptr;
        vm_exec_vec2_const(d, (int32_t)regs[op.src1], regs[d->dy_reg], regs[d->val_reg]);
        VM_DISPATCH();
    }
    VM_CASE(OP_VEC2_PLANE_RR) {
        const Vec2PlaneDesc *d = op.u.ptr;
        vm_exec_vec2_plane_rr(d, (int32_t)regs[op.src1], (int32_t)regs[d->end_x_reg]);
        VM_DISPATCH();
    }
    VM_CASE(OP_VEC2_PLANE_CONST) {
        const Vec2PlaneDesc *d = op.u.ptr;
        vm_exec_vec2_plane_const(d, (int32_t)regs[op.src1], (int32_t)regs[d->end_x_reg], regs[d->val_reg]);
        VM_DISPATCH();
    }
    VM_CASE(OP_VEC2_STENCIL5_I32) {
        const Vec2Stencil5Desc *d = op.u.ptr;
        vm_exec_vec2_stencil5_i32(d, (int32_t)regs[op.src1], regs[d->y_reg]);
        VM_DISPATCH();
    }
    VM_CASE(OP_VEC2_STENCIL5_I64) {
        const Vec2Stencil5Desc *d = op.u.ptr;
        vm_exec_vec2_stencil5_i64(d, (int32_t)regs[op.src1], regs[d->y_reg]);
        VM_DISPATCH();
    }
    VM_CASE(OP_VEC_NEST_RR) {
        vm_exec_vec_nest_rr((const VecRRDesc *)op.u.ptr, (int32_t)regs[op.src1]);
        VM_DISPATCH();
    }
    VM_CASE(OP_VEC_NEST_CONST) {
        const VecConstDesc *d = op.u.ptr;
        vm_exec_vec_nest_const(d, (int32_t)regs[op.src1], regs[d->val_reg]);
        VM_DISPATCH();
    }
    VM_CASE(OP_VEC_NEST_SUM) {
        const VecNestSumDesc *d = op.u.ptr;
        vm_exec_vec_nest_sum(d, (int32_t)regs[op.src1], regs[d->idx_reg]);
        VM_DISPATCH();
    }
    VM_CASE(OP_VEC_NEST_MULTI) {
        vm_exec_vec_nest_multi((const VecNestMultiDesc *)op.u.ptr, (int32_t)regs[op.src1], regs);
        VM_DISPATCH();
    }
    VM_CASE(OP_VEC_EXACT1) {
        vm_exec_vec_exact1((const VecExactDesc *)op.u.ptr, (int32_t)regs[op.src1]);
        VM_DISPATCH();
    }
    VM_CASE(OP_VEC_EXACT2) {
        vm_exec_vec_exact2((const VecExactDesc *)op.u.ptr, (int32_t)regs[op.src1], regs);
        VM_DISPATCH();
    }
    VM_CASE(OP_VEC_EXACT3) {
        vm_exec_vec_exact3((const VecExactDesc *)op.u.ptr, (int32_t)regs[op.src1], regs);
        VM_DISPATCH();
    }
    VM_CASE(OP_VEC_TRADE) {
        vm_exec_vec_trade((const VecTradeDesc *)op.u.ptr, (int32_t)regs[op.src1], regs);
        VM_DISPATCH();
    }
    VM_CASE(OP_VEC_MULTI) {
        vm_exec_vec_multi((const VecMultiDesc *)op.u.ptr, (int32_t)regs[op.src1], regs);
        VM_DISPATCH();
    }
    VM_CASE(OP_VEC2_ROW_MULTI) {
        vm_exec_vec2_row_multi((const Vec2MultiDesc *)op.u.ptr, (int32_t)regs[op.src1], regs);
        VM_DISPATCH();
    }
    VM_CASE(OP_VEC2_PLANE_MULTI) {
        const Vec2MultiDesc *d = op.u.ptr;
        vm_exec_vec2_plane_multi(d, (int32_t)regs[op.src1], (int32_t)regs[d->end_x_reg], regs);
        VM_DISPATCH();
    }
    VM_CASE(OP_RUNGS_SL2) {
        vm_exec_rungs_sl2((const Sl2Desc *)op.u.ptr, regs[op.src1], regs);
        VM_DISPATCH();
    }
    VM_CASE(OP_VEC_SL2_STEP) {
        vm_exec_vec_sl2_step((const Sl2Desc *)op.u.ptr, (int32_t)regs[op.src1], regs);
        VM_DISPATCH();
    }
    VM_CASE(OP_VEC_SL2_JUMP) {
        const Sl2Desc *d = op.u.ptr;
        vm_exec_vec_sl2_jump(d, (int32_t)regs[op.src1], (int32_t)regs[d->n_reg], regs);
        VM_DISPATCH();
    }
    VM_CASE(OP_VEC_SL2_ARR) {
        vm_exec_vec_sl2_arr((const VecSl2ArrDesc *)op.u.ptr, (int32_t)regs[op.src1], regs);
        VM_DISPATCH();
    }
    VM_CASE(OP_RUNGS_MULTI_O1) {
        vm_exec_rungs_multi_o1((const RungsMultiDesc *)op.u.ptr, regs[op.src1], regs);
        VM_DISPATCH();
    }
    VM_CASE(OP_VEC_LCG_IND) {
        const VecLcgIndDesc *d = op.u.ptr;
        vm_exec_vec_lcg_ind(d, (int32_t)regs[op.src1], regs[d->sh_reg]);
        VM_DISPATCH();
    }
    VM_CASE(OP_VEC_ARX_FEISTEL) {
        const int ok = vm_exec_vec_arx_feistel((const VecArxDesc *)op.u.ptr, (int32_t)regs[op.src1], regs);
        if (op.aux) regs[op.dst] = (uint64_t)ok;
        VM_DISPATCH();
    }
    VM_CASE(OP_VEC_REDUCE_2D) {
        const VecReduce2dDesc *d = op.u.ptr;
        const int ok = vm_exec_vec_reduce_2d(d, (int32_t)regs[op.src1], (int32_t)regs[d->d_reg], regs);
        if (op.aux) regs[op.dst] = (uint64_t)ok;
        VM_DISPATCH();
    }
    VM_CASE(OP_XSHR_L) {
        const uint64_t v = regs[op.src1];
        regs[op.dst] = v ^ (uint64_t)((int64_t)v >> op.u.imm);
        VM_DISPATCH();
    }
    VM_CASE(OP_XSHRMUL_L) {
        const XshrMulDesc *xd = op.u.ptr;
        const uint64_t v = regs[op.src1];
        regs[op.dst] = ((v ^ (uint64_t)((int64_t)v >> xd->sh)) * xd->mul) & xd->mask;
        VM_DISPATCH();
    }
    VM_CASE(OP_XSHR_W) {
        const uint64_t v = regs[op.src1];
        regs[op.dst] = v ^ (v >> op.u.imm);
        VM_DISPATCH();
    }
    VM_CASE(OP_XSHRMUL_W) {
        const XshrMulDesc *xd = op.u.ptr;
        const uint64_t v = regs[op.src1];
        regs[op.dst] = ((v ^ (v >> xd->sh)) * xd->mul) & xd->mask;
        VM_DISPATCH();
    }
    VM_CASE(OP_SHR_LK_SUB) {
        regs[op.dst] = (uint64_t)((int64_t)regs[op.src1] >> op.aux) - regs[op.src2];
        VM_DISPATCH();
    }
#if !(defined(__GNUC__) || defined(__clang__))
        }
    }
#endif
    #undef VM_DISPATCH
    #undef VM_CASE
}

// ---------------------------------------------------------------- journey expression evaluator (runs outside hot laws)

static uint64_t eval_jo_expr(const Node *n, uint64_t *e) {
    switch (n->kind) {
    case NK_NUM: return n->k;
    case NK_VAR: return e[n->slot];
    case NK_I32: return I(eval_jo_expr(n->a, e));
    case NK_U32: return U(eval_jo_expr(n->a, e));
    case NK_AND: return (uint64_t)(eval_jo_expr(n->a, e) && eval_jo_expr(n->b, e));
    case NK_OR:  return (uint64_t)(eval_jo_expr(n->a, e) || eval_jo_expr(n->b, e));
    case NK_NOT: return (uint64_t)(!eval_jo_expr(n->a, e));
    case NK_NEG_W: return 0 - eval_jo_expr(n->a, e);
    case NK_NEG_I: return I(0 - eval_jo_expr(n->a, e));
    case NK_NEG_U: return U(0 - eval_jo_expr(n->a, e));
    case NK_INV_W: return ~eval_jo_expr(n->a, e);
    case NK_INV_U: return (uint32_t)~eval_jo_expr(n->a, e);
    case NK_IF: return eval_jo_expr(n->a, e) ? eval_jo_expr(n->b, e) : eval_jo_expr(n->c, e);
    case NK_WORD1: return (uint64_t)((int64_t (*)(int64_t))n->call)((int64_t)eval_jo_expr(n->a, e));
    case NK_WORD2: return (uint64_t)((int64_t (*)(int64_t, int64_t))n->call)((int64_t)eval_jo_expr(n->a, e), (int64_t)eval_jo_expr(n->b, e));
    case NK_WORD3: return (uint64_t)((int64_t (*)(int64_t, int64_t, int64_t))n->call)((int64_t)eval_jo_expr(n->a, e), (int64_t)eval_jo_expr(n->b, e), (int64_t)eval_jo_expr(n->c, e));
    default: break;
    }
    const uint64_t a = eval_jo_expr(n->a, e), b = eval_jo_expr(n->b, e);
    switch (n->kind) {
    case NK_ADD_W: return a + b; case NK_ADD_I: return I(a + b); case NK_ADD_U: return U(a + b);
    case NK_SUB_W: return a - b; case NK_SUB_I: return I(a - b); case NK_SUB_U: return U(a - b);
    case NK_MUL_W: return a * b; case NK_MUL_I: return I(a * b); case NK_MUL_U: return U(a * b);
    case NK_BAND: return a & b; case NK_BXOR: return a ^ b; case NK_BOR: return a | b;
    case NK_SHL_I: return I((uint32_t)a << (b & 31u)); case NK_SHL_U: return U((uint32_t)a << (b & 31u)); case NK_SHL_W: return a << (b & 63u);
    case NK_SHR_I: return I((int32_t)a >> (b & 31u)); case NK_SHR_U: return U((uint32_t)a >> (b & 31u));
    case NK_SHR_L: return (uint64_t)((int64_t)a >> (b & 63u)); case NK_SHR_W: return a >> (b & 63u);
    case NK_LT_S: return (uint64_t)((int64_t)a < (int64_t)b); case NK_LT_U: return (uint64_t)(a < b);
    case NK_LE_S: return (uint64_t)((int64_t)a <= (int64_t)b); case NK_LE_U: return (uint64_t)(a <= b);
    case NK_GT_S: return (uint64_t)((int64_t)a > (int64_t)b); case NK_GT_U: return (uint64_t)(a > b);
    case NK_GE_S: return (uint64_t)((int64_t)a >= (int64_t)b); case NK_GE_U: return (uint64_t)(a >= b);
    case NK_EQ: return (uint64_t)(a == b); case NK_NE: return (uint64_t)(a != b);
    case NK_DIV_I: { const int32_t x = (int32_t)a, y = (int32_t)b; if (!y) nothing(); return (uint64_t)(int64_t)(y == -1 ? (int32_t)(0u - (uint32_t)x) : x / y); }
    case NK_DIV_U: { const uint32_t x = (uint32_t)a, y = (uint32_t)b; if (!y) nothing(); return x / y; }
    case NK_DIV_L: { const int64_t x = (int64_t)a, y = (int64_t)b; if (!y) nothing(); return y == -1 ? 0 - (uint64_t)x : (uint64_t)(x / y); }
    case NK_DIV_W: { if (!b) nothing(); return a / b; }
    case NK_MOD_I: { const int32_t x = (int32_t)a, y = (int32_t)b; if (!y) nothing(); return (uint64_t)(int64_t)(y == -1 ? 0 : x % y); }
    case NK_MOD_U: { const uint32_t x = (uint32_t)a, y = (uint32_t)b; if (!y) nothing(); return x % y; }
    case NK_MOD_L: { const int64_t x = (int64_t)a, y = (int64_t)b; if (!y) nothing(); return y == -1 ? 0 : (uint64_t)(x % y); }
    case NK_MOD_W: { if (!b) nothing(); return a % b; }
    default: return 0;
    }
}

// ---------------------------------------------------------------- a program, read

static void fill_reg_origin(const Reg *r, unsigned char *dst) {
    if (r->origin_raw == 0) return;
    if (r->bytes == 4) {
        uint32_t *p = (uint32_t *)dst;
        const uint32_t v = (uint32_t)r->origin_raw;
        for (size_t i = 0; i < r->cells; i++) p[i] = v;
    } else if (r->bytes == 8) {
        uint64_t *p = (uint64_t *)dst;
        const uint64_t v = r->origin_raw;
        for (size_t i = 0; i < r->cells; i++) p[i] = v;
    } else if (r->bytes == 2) {
        uint16_t *p = (uint16_t *)dst;
        const uint16_t v = (uint16_t)r->origin_raw;
        for (size_t i = 0; i < r->cells; i++) p[i] = v;
    } else {
        memset(dst, (int)(uint8_t)r->origin_raw, r->cells);
    }
}
static void reset_world(World *w) {
    memset(w->mem, 0, w->room);
    memset(w->shadow, 0, w->room);
    if (w->has_nonzero_origin) {
        for (size_t r = 0; r < w->regs; r++) {
            const Reg *rg = &w->reg[r];
            if (rg->own && rg->origin_raw != 0) {
                fill_reg_origin(rg, rg->base_ptr);
                fill_reg_origin(rg, rg->shadow_ptr);
            }
        }
    }
    w->stand = 0; w->dirty = 0;
    for (size_t r = 0; r < w->regs; r++) {
        w->reg[r].dirty_tiles = 0;
        w->reg[r].stand = 0;
        w->reg[r].shadow_stale = 0;
        w->reg[r].fine_all_dirty = 0;
        w->reg[r].fine_has_sparse = 0;
        w->reg[r].tile_h_stale = 0;
        if (w->reg[r].fine_ntiles) {
            memset(w->reg[r].tile_h, 0, w->reg[r].fine_ntiles * sizeof(uint64_t));
            memset(w->reg[r].fine_dirty, 0, w->reg[r].fine_nwords * sizeof(uint64_t));
        }
    }
}
static unsigned __int128 wide_of(const char *s) { unsigned __int128 v = 0; for (; isdigit((unsigned char)*s); s++) v = v * 10 + (unsigned)(*s - '0'); return v; }
static uint64_t read_dim_val(const World *w, const Reg *r, const J *v) {
    long long dval = 0;
    if (is(v, J_NUM)) dval = v->i;
    else if (is(v, J_STR)) {
        errno = 0; char *end = NULL;
        dval = strtoll(v->s, &end, 10);
        if (errno || !end || *end) die("%s: %s has non-numeric extent %s", w->name, r->name, v->s);
    } else die("%s: %s is laid with no places", w->name, r->name);
    if (dval <= 0) die("%s: %s is laid with no places", w->name, r->name);
    return (uint64_t)dval;
}
static void read_reg_common(World *w, Reg *r, const J *q, int force_shared) {
    const char *type = at(q, "type")->s;
    const J *clock = at(q, "clock");
    r->name = at(q, "name")->s; r->world = w;
    r->key = strtoull(at(q, "key")->s, NULL, 10);
    r->index = at(q, "index");
    r->sign = type[0] == 'i'; r->bytes = atoi(type + (r->sign ? 3 : 4)) / 8;
    r->ones = r->bytes == 8 ? UINT64_MAX : (UINT64_C(1) << (r->bytes * 8)) - 1;
    if (r->bytes != 1 && r->bytes != 2 && r->bytes != 4 && r->bytes != 8) die("%s: %s is kept as %s, which is no number of the machine", w->name, r->name, type);
    r->t = r->bytes == 8 ? (r->sign ? I64 : U64) : r->bytes == 4 && !r->sign ? U32 : I32;
    r->lo = strtoll(at(q, "from")->s, NULL, 10); r->m = wide_of(at(q, "numbers")->s);
    const int bits = r->bytes * 8;
    r->whole = r->m == (unsigned __int128)1 << bits && r->lo == (r->sign ? (int64_t)(UINT64_MAX << (bits - 1)) : 0);
    r->masked = !r->whole && r->lo == 0 && r->m && !(r->m & (r->m - 1)); r->mask = (uint64_t)(r->m - 1);
    if (r->whole || (r->lo <= 0 && (r->m == 0 || (unsigned __int128)(-(__int128)r->lo) < r->m))) r->origin = 0;
    else r->origin = r->lo;
    r->origin_raw = (uint64_t)r->origin & r->ones;
    if (force_shared) {
        r->shared = 1; r->own = 0; r->lent = 0; r->nest = 0;
    } else {
        const J *jsh = at(q, "shared");
        r->shared = (jsh && jsh->k == J_TRUE);
        r->own = !r->shared && at(q, "own") && at(q, "own")->k == J_TRUE;
        r->lent = !r->shared && at(q, "lent") && at(q, "lent")->k == J_TRUE;
        r->nest = !r->shared && at(q, "nest") && at(q, "nest")->k == J_TRUE;
    }
    if (clock && is(clock, J_ARR)) { r->clocked = 1; r->before = strtoll(clock->v[0]->s, NULL, 10); r->clock = clock->v[1]; }
}
static void read_world(World *w, const J *j) {
    w->name = at(j, "name")->s; w->key = strtoull(at(j, "key")->s, NULL, 10); w->closed = at(j, "closed")->k == J_TRUE; w->nested = at(j, "nested")->k == J_TRUE;
    const J *regs = at(j, "registers"), *fns = at(j, "fns"), *sh = at(j, "shared");
    const size_t nshared = is(sh, J_ARR) ? sh->len : 0;
    w->regs = regs->len + nshared; w->reg = vm_alloc(sizeof *w->reg * (w->regs + 1)); w->fns = fns->len; w->fn = vm_alloc(sizeof *w->fn * (fns->len + 1));
    if (!w->closed) die("%s is open: it has tables or looks that are written in c. the machine runs closed worlds. write  world %s closed where", w->name, w->name);
    size_t most = 1;
    for (size_t i = 0; i < w->regs; i++) {
        const int from_shared_arr = (i >= regs->len);
        const J *q = from_shared_arr ? sh->v[i - regs->len] : regs->v[i];
        Reg *r = &w->reg[i];
        const J *laid = at(q, "laid");
        read_reg_common(w, r, q, from_shared_arr);
        if (!r->own && !r->shared && !r->lent && !r->nest) die("%s: %s is laid in c. the machine runs closed worlds", w->name, r->name);
        if (!r->own && !r->shared) continue;
        if (!is(laid, J_ARR) || laid->len > 8 || !laid->len) die("%s: %s is laid in %zu directions, and the machine lays one to eight", w->name, r->name, is(laid, J_ARR) ? laid->len : 0u);
        size_t cells = 1; r->dims = (int)laid->len;
        for (size_t d = 0; d < laid->len; d++) {
            r->dim[d] = read_dim_val(w, r, laid->v[d]);
            if ((uint64_t)(size_t)r->dim[d] != r->dim[d] || (size_t)r->dim[d] > SIZE_MAX / cells)
                die("%s: %s is too large to lay", w->name, r->name);
            cells *= (size_t)r->dim[d];
        }
        if (r->shared) {
            const size_t align = (size_t)r->bytes < 16u ? 16u : (size_t)r->bytes;
            const size_t pad = (w->shared_bytes + (align - 1u)) & ~(align - 1u);
            if (pad < w->shared_bytes || cells > SIZE_MAX / (size_t)r->bytes || cells * (size_t)r->bytes > SIZE_MAX - pad)
                die("%s: %s is too large to lay", w->name, r->name);
            r->off = pad; r->cells = cells; r->dirty_tiles = 0;
            w->shared_bytes = pad + cells * (size_t)r->bytes;
            continue;
        }
        if (r->origin != 0) w->has_nonzero_origin = 1;
        if (w->bytes % (size_t)r->bytes) die("%s: there is a gap before %s. every byte of a world is a register's", w->name, r->name);
        if (cells > SIZE_MAX / (size_t)r->bytes || cells * (size_t)r->bytes > SIZE_MAX - w->bytes)
            die("%s: %s is too large to lay", w->name, r->name);
        r->off = w->bytes; r->cells = cells; r->dirty_tiles = 0;
        unsigned ts = 0;
        if (cells > 64u) { size_t cq = (cells - 1u) >> 6; while (cq) { ts++; cq >>= 1; } }
        r->tile_shift = ts;
        w->bytes += cells * (size_t)r->bytes; if ((size_t)r->bytes > most) most = (size_t)r->bytes;
    }
    if (w->bytes % most) die("%s: there is a gap at its end. every byte of a world is a register's", w->name);
    if (w->nested && w->bytes > 4096) die("%s: a nested cursor is 4096 bytes and no more", w->name);
    w->room = (w->bytes + 7u) & ~(size_t)7u;
    w->mem = vm_alloc(w->room + 8u);
    w->shadow = vm_alloc(w->room + 8u);
    if (w->shared_bytes) w->shared_mem = vm_alloc(((w->shared_bytes + 15u) & ~(size_t)15u) + 8u);
    for (size_t i = 0; i < w->regs; i++) {
        Reg *r = &w->reg[i];
        if (r->shared) {
            r->base_ptr = w->shared_mem + r->off;
            r->shadow_ptr = NULL;
            continue;
        }
        if (!r->own) continue;
        r->base_ptr = w->mem + r->off;
        r->shadow_ptr = w->shadow + r->off;
        if (r->cells > 64u && r->cells <= 262144u) {
            r->fine_ntiles = (uint32_t)((r->cells + 63u) >> 6);
            r->fine_nwords = (r->fine_ntiles + 63u) >> 6;
            r->tile_h = vm_alloc(r->fine_ntiles * sizeof(uint64_t));
            r->fine_dirty = vm_alloc(r->fine_nwords * sizeof(uint64_t));
            r->fine_all_dirty = 0;
        }
        if ((r->bytes == 4 || r->bytes == 8) && r->cells <= 16384u &&
            w->addr_hash_bytes + r->cells * sizeof(uint64_t) <= 1048576u) {
            r->addr_hash = vm_alloc(r->cells * sizeof(uint64_t));
            for (size_t c = 0; c < r->cells; c++)
                r->addr_hash[c] = fold(w->key, r->off + c * (size_t)r->bytes);
            w->addr_hash_bytes += r->cells * sizeof(uint64_t);
        }
    }
    if (w->has_nonzero_origin) reset_world(w);
    for (size_t i = 0; i < fns->len; i++) { Fn *f = &w->fn[i]; f->name = at(fns->v[i], "name")->s; f->world = w; f->args = at(fns->v[i], "args"); f->text = at(fns->v[i], "body"); }
}
static World *world_of(const char *name) { for (size_t i = 0; i < nworlds; i++) if (!strcmp(worlds[i].name, name)) return &worlds[i]; die("%s is not a world that is written here", name); return NULL; }
static void read_law(Law *l, const J *j) {
    const J *given = at(j, "given");
    l->name = at(j, "name")->s; l->world = world_of(at(j, "world")->s); l->given = (int)given->len;
    if (at(j, "named")->k != J_TRUE) die("%s is given in c. the machine does a law that names what it is given, as  law %s(a, b) of %s", l->name, l->name, l->world->name);
    Ctx *c = vm_alloc(sizeof *c);
    c->world = l->world; c->law = l->name;
    for (int i = 0; i < l->given; i++) push_name(c, (Name){given->v[i]->s, slot(c, 1), I64, 0, NULL});
    l->step = st(c, at(j, "step")); l->back = st(c, at(j, "back"));
    l->fwd_prog = compile_step_prog(l->step, c->top);
    l->back_prog = compile_step_prog(l->back, c->top);
    const int max_r = l->fwd_prog->max_regs > l->back_prog->max_regs ? l->fwd_prog->max_regs : l->back_prog->max_regs;
    l->slots = max_r;
    l->env = vm_alloc(sizeof *l->env * (size_t)(max_r + 1));
}
static void read_steps(Ctx *c, const J *l, Jo **out, size_t *len, const char *journey) {
    Jo *v = vm_alloc(sizeof *v * (l->len + 1)); *out = v; *len = l->len;
    for (size_t i = 0; i < l->len; i++) {
        const J *j = l->v[i]; const char *kind = j->v[0]->s; Jo *o = &v[i];
        if (!strcmp(kind, "go")) {
            o->kind = 0; o->back = j->v[2]->k == J_TRUE; o->n = (int)j->v[3]->len; o->num = vm_alloc(sizeof *o->num * (size_t)(o->n + 1));
            for (o->law = 0; o->law < nlaws && strcmp(laws[o->law].name, j->v[1]->s); o->law++) {}
            if (o->law == nlaws) die("%s: %s is not a law that is written here", journey, j->v[1]->s);
            if (o->n != laws[o->law].given || o->n > FIELDS - 1) die("%s: %s takes %d numbers and is given %d, and an instruction carries seven", journey, j->v[1]->s, laws[o->law].given, o->n);
            for (int k = 0; k < o->n; k++) o->num[k] = to(I64, ex(c, j->v[3]->v[k]));
        } else if (!strcmp(kind, "each")) {
            o->kind = 1; o->count = to(I64, ex(c, j->v[2]));
            const int names = c->names, slots = c->slots; o->slot = slot(c, 1);
            if (*j->v[1]->s) push_name(c, (Name){j->v[1]->s, o->slot, I64, 0, NULL});
            read_steps(c, j->v[3], &o->body, &o->len, journey); c->names = names; c->slots = slots;
        } else { o->kind = 2; read_steps(c, j->v[1], &o->body, &o->len, journey); }
    }
}
static void read_program(const char *text) {
    const char *why; J *j = json(text, &why);
    if (!j) die("what the machine was handed is not whole: %s", why);
    prog_json = j;
    const J *w = at(j, "worlds"), *l = at(j, "laws"), *o = at(j, "journeys");
    nworlds = w->len; worlds = vm_alloc(sizeof *worlds * (w->len + 1)); for (size_t i = 0; i < w->len; i++) read_world(&worlds[i], w->v[i]);
    nlaws = l->len; laws = vm_alloc(sizeof *laws * (l->len + 1)); for (size_t i = 0; i < l->len; i++) read_law(&laws[i], l->v[i]);
    njourneys = o->len; journeys = vm_alloc(sizeof *journeys * (o->len + 1));
    for (size_t i = 0; i < o->len; i++) {
        Journey *y = &journeys[i]; y->name = at(o->v[i], "name")->s;
        Ctx *c = vm_alloc(sizeof *c); c->law = y->name;
        read_steps(c, at(o->v[i], "steps"), &y->step, &y->len, y->name); y->slots = c->top;
    }
}

// ---------------------------------------------------------------- a journey, gone on

// one instruction, as the page shows it: the law is done or undone, and the cursor steps the same way the journey is read
static void act(const uint64_t *f) {
    if (f[0] == ROUND) {                         // a round opens where the reading meets it first and closes where it meets it again
        if (f[1] ^ (uint64_t)M.back) { if (M.depth && M.was[--M.depth] != M.cursor.root[0]) M.lost++; }
        else { if (M.depth == DEEP) stop("rounds are %d deep and no deeper", DEEP); M.was[M.depth++] = M.cursor.root[0]; }
        return;
    }
    Law *l = &laws[f[0] >> 1]; const int back = (int)(f[0] & 1u) ^ M.back;
    for (int i = 0; i < l->given; i++) l->env[i] = f[1 + i];
    M.law = l->name;
    vm_run(back ? l->back_prog : l->fwd_prog, l->env);
    const uint64_t delta = standing() ^ M.cursor.root[0];
    if (M.back) glean_step_back(&M.cursor, (int64_t)delta); else { glean_step(&M.cursor, (int64_t)delta); M.count++; }
    qr_put(&M.page, ROOT, M.cursor.root[0]); qr_put(&M.page, CLOCK, M.cursor.clock[0]); qr_put(&M.page, SEEN, M.cursor.seen[0]);
}
static int fill(void *ctx, uint32_t offset, uint64_t word) {
    qr_page *p = ctx; const unsigned i = START + offset;
    if (qr_read(p, i)) return 1;
    qr_put(p, i, word);
    return qr_read(p, i) != word;
}
// the window: what is held goes through the bank into the page, is done there, and is taken out again
static void pass(void) {
    const unsigned n = (unsigned)M.held; M.held = 0;
    if (!n) return;
    const char *err = pbit_visit_window(M.window, n * FIELDS, fill, &M.page);
    if (err) stop("%s", err);
    qr_put(&M.page, COUNT, n);
    if (!qr_intact(&M.page)) stop("the page is not whole on the way in");
    M.words += n * FIELDS;
    for (unsigned i = 0; i < n; i++) {
        uint64_t f[FIELDS];
        for (unsigned k = 0; k < FIELDS; k++) f[k] = qr_read(&M.page, START + FIELDS * i + k);
        act(f);
    }
    if (qr_read(&M.page, COUNT) != n || !qr_intact(&M.page)) stop("the page is not whole on the way out");
    for (unsigned k = 0; k < n * FIELDS; k++) {
        const uint64_t v = qr_read(&M.page, START + k) ^ M.window[k];
        if (v) stop("an instruction changed while it was done");
        qr_put(&M.page, START + k, v);
    }
    qr_put(&M.page, COUNT, qr_read(&M.page, COUNT) ^ n);
}
static void hand(uint64_t law, const uint64_t *given, int n) {
    uint64_t *f = M.window + FIELDS * M.held;
    memset(f, 0, sizeof *f * FIELDS); f[0] = law;
    for (int i = 0; i < n; i++) f[1 + i] = given[i];
    if (++M.held == BLOCK) pass();
}
// a journey read from its start, or from its end
static void go(const Jo *v, size_t len, int back, uint64_t *e) {
    for (size_t i = 0; i < len; i++) {
        const Jo *o = &v[back ? len - 1 - i : i];
        if (o->kind == 0) {
            uint64_t given[FIELDS - 1];
            for (int k = 0; k < o->n; k++) given[k] = eval_jo_expr(o->num[k], e);
            hand(o->law << 1 | (uint64_t)o->back, given, o->n);
        } else if (o->kind == 1) {
            const int64_t end = (int64_t)eval_jo_expr(o->count, e);
            if (!back) for (int64_t x = 0; x < end; x++) { e[o->slot] = (uint64_t)x; go(o->body, o->len, 0, e); }
            else for (int64_t x = end; x-- > 0;) { e[o->slot] = (uint64_t)x; go(o->body, o->len, 1, e); }
        } else {
            const uint64_t side = (uint64_t)back; hand(ROUND, &side, 1);
            go(o->body, o->len, back, e);
            const uint64_t other = (uint64_t)(!back); hand(ROUND, &other, 1);
        }
    }
}
static int journey(const Journey *y) {
    for (size_t k = 0; k < nworlds; k++) reset_world(&worlds[k]);
    int reaches = 0;
    for (size_t k = 0; k < nworlds; k++) for (size_t i = 0; i < worlds[k].regs; i++) reaches |= worlds[k].reg[i].nest;
    M.nest = reaches ? glean_nest_new() : NULL;
    if (M.nest) glean_nest_bind(&M.token, M.nest);
    memset(&M.cursor, 0, sizeof M.cursor); qr_clear(&M.page);
    M.count = 0; M.lost = M.depth = M.held = M.call_depth = 0; M.frames = NULL; vm_borrow_reset();
    uint64_t *e = need(sizeof *e * (size_t)(y->slots + 1));
    if (setjmp(M.out)) { fprintf(stderr, "%s: %s\n", y->name, M.why); vm_frames_free(); vm_borrow_reset(); free(e); if (M.nest) { glean_nest_end(M.nest); M.nest = NULL; } return 1; }
    if (!pbit_window_empty()) stop("pbit asks for an empty, intact bank");
    M.back = 0; go(y->step, y->len, 0, e); pass();
    const uint64_t count = M.count, seen = M.cursor.seen[0];
    M.back = 1; go(y->step, y->len, 1, e); pass();
    int ok = 1, page = qr_intact(&M.page);
    for (unsigned i = 0; i < 128; i++) page &= !qr_read(&M.page, i);
    if (M.lost) ok = 0, fprintf(stderr, "%s: a round did not come back to where it began, %d times\n", y->name, M.lost);
    if (M.depth) ok = 0, fprintf(stderr, "%s: a round was left open\n", y->name);
    if (M.cursor.root[0] || M.cursor.clock[0] || M.cursor.seen[0]) ok = 0, fprintf(stderr, "%s: the cursor kept root %016" PRIx64 ", clock %" PRIu64 ", seen %016" PRIx64 "\n", y->name, M.cursor.root[0], M.cursor.clock[0], M.cursor.seen[0]);
    if (!page) ok = 0, fprintf(stderr, "%s: the page is not nothing again\n", y->name);
    if (!pbit_window_empty()) ok = 0, fprintf(stderr, "%s: the bank is not empty again\n", y->name);
    for (size_t k = 0; k < nworlds; k++) {
        if (worlds[k].dirty) flush_world(&worlds[k]);
        size_t kept = 0;
        if (!worlds[k].has_nonzero_origin) {
            for (size_t i = 0; i < worlds[k].room; i++) kept += !!worlds[k].mem[i];
        } else {
            for (size_t r = 0; r < worlds[k].regs; r++) {
                const Reg *rg = &worlds[k].reg[r];
                if (!rg->own) continue;
                const uint64_t orig = rg->origin_raw;
                for (size_t i = 0; i < rg->cells; i++) {
                    uint64_t v = 0;
                    memcpy(&v, rg->base_ptr + i * (size_t)rg->bytes, (size_t)rg->bytes);
                    if (v != orig) kept += (size_t)rg->bytes;
                }
            }
            for (size_t i = worlds[k].bytes; i < worlds[k].room; i++) kept += !!worlds[k].mem[i];
        }
        if (kept || worlds[k].stand || stand_of(&worlds[k])) ok = 0, fprintf(stderr, "%s: %s kept %zu bytes\n", y->name, worlds[k].name, kept);
    }
    if (M.nest) { if (glean_nest_kept(M.nest)) ok = 0, fprintf(stderr, "%s: the nest kept %" PRIu64 " halves\n", y->name, glean_nest_kept(M.nest)); glean_nest_end(M.nest); M.nest = NULL; }
    printf("%s: %" PRIu64 " instructions, seen %016" PRIx64 ", %s\n", y->name, count, seen, ok ? "returned" : "LOST"); fflush(stdout);
    free(e);
    return !ok;
}

// what glean was handed in the file at `said`, gone on: every journey, or the ones that are named
int glean_goes(const char *said, int names, char **name) {
    const union { uint16_t v; uint8_t b[2]; } little = {1};
    if (!little.b[0]) die("this machine keeps the last byte of a number first, and the worlds of glean are laid the other way");
    char *text = slurp(said, NULL);
    if (!text) die("what the machine was handed can not be read");
    read_program(text);
    if (!njourneys) { fprintf(stderr, "there is no journey in it. a journey is written  journey name { law(numbers) ... }\n"); vm_arena_free(); j_free(prog_json); prog_json = NULL; free(text); return 1; }
    for (int k = 0; k < names; k++) { size_t i = 0; while (i < njourneys && strcmp(journeys[i].name, name[k])) i++; if (i == njourneys) die("%s is not a journey that is written here", name[k]); }
    pbit_init(1, 51);
    int bad = 0;
    for (size_t i = 0; i < njourneys; i++) {
        int asked = !names; for (int k = 0; k < names; k++) asked |= !strcmp(journeys[i].name, name[k]);
        if (asked) bad |= journey(&journeys[i]);
    }
    printf("the machine: %" PRIu64 " words through a bank of %u bytes and a page of %zu, %" PRIu64 " numbers were asked for and %" PRIu64 " of them were wrong\n",
           M.words, (unsigned)pbit_resident_slab_bytes(), sizeof M.page, M.asked, M.wrong);
    vm_arena_free();
    vm_borrow_free();
    j_free(prog_json); prog_json = NULL;
    free(text);
    return bad || M.wrong;
}
