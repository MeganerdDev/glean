/* the nest.

   a register of the nest has a place at every address of sixty-four bits. the cursor reaches it and does not hold it, so a
   nested world stays the size of its cursor however far its nest goes. the nest is laid as qbit lays any state: a pair of
   halves at every depth. a half that is nothing is kept nowhere, and equal halves are kept once.

   a register is known by its name. worlds that reach the same nest and write a register of the same name reach the same
   register, so a world need only write the registers its own laws are about.

   glean prints two calls where a law reads or changes a register of the nest. this file says them. define GLEAN_NEST_HERE
   in the one file that holds the nest, and include this file wherever it is used. */
#ifndef GLEAN_NEST_H
#define GLEAN_NEST_H
#include <stddef.h>
#include <stdint.h>

typedef struct glean_nest glean_nest;
glean_nest *glean_nest_new(void);
void glean_nest_end(glean_nest *n);
/* the cursor that reaches this nest. a nest of NULL lets the cursor go */
void glean_nest_bind(const void *cursor, glean_nest *n);
/* what was changed is settled: halves that are nothing are let go and equal halves are kept once. it says the root, which
   is the same number for the same nest whatever was done to reach it, and 0 for a nest that is nothing */
uint64_t glean_nest_settle(glean_nest *n);
/* how many halves are kept, and the bytes they take */
uint64_t glean_nest_kept(const glean_nest *n);
uint64_t glean_nest_bytes(const glean_nest *n);
/* of a settled nest: the halves its registers reach, and the halves they would take if nothing equal were kept once. a
   nest keeps nothing its registers do not reach, so the first is glean_nest_kept */
void glean_nest_measure(glean_nest *n, uint64_t *reached, uint64_t *laid);
/* what glean prints. a place is good until the nest is next settled */
uint64_t glean_nest_get(const void *cursor, uint64_t name, uint64_t at);
uint64_t *glean_nest_put(void *cursor, uint64_t name, uint64_t at);
void glean_nest_put_val(void *cursor, uint64_t name, uint64_t at, uint64_t value);
void glean_nest_act_block8(void *cursor, uint64_t name, uint64_t block, const uint64_t src[8], int act);

#ifdef GLEAN_NEST_HERE
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum { GN_WORDS = 8, GN_SHIFT = 3, GN_CHUNK = 16384, GN_CHUNK_SHIFT = 14, GN_CHUNK_MASK = GN_CHUNK - 1, GN_DEEP = 61 };  /* a bottom half is three splits laid side by side */
enum { GN_CACHE_BITS = 6, GN_CACHE_SIZE = 1 << GN_CACHE_BITS, GN_CACHE_MASK = GN_CACHE_SIZE - 1, GN_DIRTY_TRACK = 16 };
#define GN_BOTTOM (UINT64_C(1) << 63)                                  /* an id with this bit names a bottom half */
#define GN_LO_BOT UINT32_C(0x80000000)                                 /* compact 32-bit bottom tag inside gn_pair.lo */
typedef struct { uint64_t w[GN_WORDS], hash; uint32_t link, refs, fresh; } gn_bottom;
typedef struct { uint64_t hi, hash; uint32_t lo, link, refs; uint16_t fresh, len; } gn_pair;
_Static_assert(sizeof(gn_pair) == 32, "gn_pair must be 32 bytes (half cache line)");
typedef struct { uint64_t name, id, term; unsigned deep, used, dirty; } gn_root;
typedef struct { uint64_t reg, block; uint64_t *w; uint32_t gen, writable; } gn_cache_entry;
struct glean_nest {
    gn_bottom **bottoms; gn_pair **pairs;
    uint64_t nbottom, npair, kept_bottoms, kept_pairs;
    uint32_t free_bottom, free_pair;
    uint32_t *table[2]; uint64_t mask[2], held[2];
    gn_root *reg; uint64_t reg_mask, reg_used;
    uint64_t last_reg_name, last_reg_idx;
    uint32_t last_reg_valid;
    uint64_t l0_reg, l0_at, l0_val;
    uint32_t l0_gen;
    uint64_t settled_root;
    uint32_t dirty, cache_gen, dirty_n, dirty_overflow;
    uint64_t dirty_regs[GN_DIRTY_TRACK];
    uint32_t single_path[64];
    uint8_t single_side[64];
    uint64_t single_bot, single_block;
    uint32_t single_reg_idx, single_depth, single_cache_idx;
    uint8_t single_valid;
    gn_cache_entry cache[GN_CACHE_SIZE];
};
static struct { const void *cursor; glean_nest *nest; } gn_bound[16];
static const void *gn_last_cursor, *gn_prev_cursor;
static glean_nest *gn_last_nest, *gn_prev_nest;

static void gn_stop(const char *why) { fprintf(stderr, "nest: %s\n", why); abort(); }
static void *gn_more(void *p, size_t bytes) { void *q = realloc(p, bytes); if (!q) gn_stop("this machine holds no more"); return q; }
static inline gn_bottom *gn_b(const glean_nest *n, uint64_t id) { id &= ~GN_BOTTOM; return &n->bottoms[id >> GN_CHUNK_SHIFT][id & GN_CHUNK_MASK]; }
static inline gn_pair *gn_p(const glean_nest *n, uint64_t id) { return &n->pairs[id >> GN_CHUNK_SHIFT][id & GN_CHUNK_MASK]; }
static inline uint32_t gn_pack_id(uint64_t id) { return (id & GN_BOTTOM) ? (GN_LO_BOT | (uint32_t)(id & ~GN_BOTTOM)) : (uint32_t)id; }
static inline uint64_t gn_unpack_id(uint32_t p) { return (p & GN_LO_BOT) ? ((uint64_t)(p & ~GN_LO_BOT) | GN_BOTTOM) : (uint64_t)p; }
static inline uint64_t gn_mix(uint64_t h, uint64_t v) { h = (h ^ v) * UINT64_C(0x9E3779B97F4A7C15); return h ^ (h >> 29); }
static inline uint64_t gn_hash(const glean_nest *n, uint64_t id) { return !id ? 0 : id & GN_BOTTOM ? gn_b(n, id)->hash : gn_p(n, id)->hash; }
static inline unsigned gn_clz64(uint64_t x) {
#if defined(__GNUC__) || defined(__clang__)
    return (unsigned)__builtin_clzll(x);
#else
    unsigned c = 0;
    if (!(x & UINT64_C(0xFFFFFFFF00000000))) { c += 32; x <<= 32; }
    if (!(x & UINT64_C(0xFFFF000000000000))) { c += 16; x <<= 16; }
    if (!(x & UINT64_C(0xFF00000000000000))) { c += 8;  x <<= 8;  }
    if (!(x & UINT64_C(0xF000000000000000))) { c += 4;  x <<= 4;  }
    if (!(x & UINT64_C(0xC000000000000000))) { c += 2;  x <<= 2;  }
    if (!(x & UINT64_C(0x8000000000000000))) { c += 1; }
    return c;
#endif
}
static inline unsigned gn_cache_idx(uint64_t reg, uint64_t block) {
    const uint64_t rh = reg ^ (reg >> 19) ^ (reg >> 37);
    const uint64_t bh = block ^ (block >> 12) ^ (block >> 24) ^ (block >> 36) ^ (block >> 48);
    return (unsigned)((rh ^ bh) & GN_CACHE_MASK);
}
static inline void gn_mark_reg_dirty(glean_nest *n, gn_root *g) {
    if (!g->dirty) {
        g->dirty = 1;
        if (!n->dirty_overflow) {
            if (n->dirty_n < GN_DIRTY_TRACK) n->dirty_regs[n->dirty_n++] = (uint64_t)(g - n->reg);
            else n->dirty_overflow = 1;
        }
    }
    n->dirty = 1;
}

static uint64_t gn_new_bottom(glean_nest *n) {
    uint64_t id = n->free_bottom;
    if (id) n->free_bottom = gn_b(n, id)->link;
    else {
        if (n->nbottom >= UINT32_C(0x7fffffff)) gn_stop("this machine holds no more");
        id = ++n->nbottom;
        if ((id & GN_CHUNK_MASK) == 0 || id == 1) {
            n->bottoms = gn_more(n->bottoms, ((id >> GN_CHUNK_SHIFT) + 1) * sizeof *n->bottoms);
            n->bottoms[id >> GN_CHUNK_SHIFT] = gn_more(NULL, GN_CHUNK * sizeof(gn_bottom));
        }
    }
    gn_bottom *b = gn_b(n, id); memset(b, 0, sizeof *b); b->refs = 1; b->fresh = 1;
    return id | GN_BOTTOM;
}
static uint64_t gn_new_pair_ex(glean_nest *n, uint64_t lo, uint64_t hi, uint16_t len) {
    uint64_t id = n->free_pair;
    if (id) n->free_pair = gn_p(n, id)->link;
    else {
        if (n->npair >= UINT32_C(0x7fffffff)) gn_stop("this machine holds no more");
        id = ++n->npair;
        if ((id & GN_CHUNK_MASK) == 0 || id == 1) {
            n->pairs = gn_more(n->pairs, ((id >> GN_CHUNK_SHIFT) + 1) * sizeof *n->pairs);
            n->pairs[id >> GN_CHUNK_SHIFT] = gn_more(NULL, GN_CHUNK * sizeof(gn_pair));
        }
    }
    gn_pair *p = gn_p(n, id);
    p->lo = gn_pack_id(lo); p->hi = hi; p->hash = 0; p->link = 0; p->refs = 1; p->fresh = 1; p->len = len;
    return id;
}
static inline uint64_t gn_new_pair(glean_nest *n, uint64_t lo, uint64_t hi) { return gn_new_pair_ex(n, lo, hi, 0); }
static inline uint64_t gn_new_stem(glean_nest *n, uint64_t child, uint64_t bits, unsigned len) { return gn_new_pair_ex(n, child, bits, (uint16_t)len); }
static inline void gn_inc_ref(uint32_t *refs) {
    if (*refs == UINT32_MAX) gn_stop("too many references to one half");
    (*refs)++;
}
static inline void gn_keep(glean_nest *n, uint64_t id) { if (id) { if (id & GN_BOTTOM) gn_inc_ref(&gn_b(n, id)->refs); else gn_inc_ref(&gn_p(n, id)->refs); } }
static inline void gn_unlink_b(glean_nest *n, uint64_t hash, uint32_t raw, uint32_t next_link) {
    uint32_t *at = &n->table[0][hash & n->mask[0]];
    while (*at != raw) at = &gn_b(n, *at)->link;
    *at = next_link; n->held[0]--;
}
static inline void gn_unlink_p(glean_nest *n, uint64_t hash, uint32_t raw, uint32_t next_link) {
    uint32_t *at = &n->table[1][hash & n->mask[1]];
    while (*at != raw) at = &gn_p(n, *at)->link;
    *at = next_link; n->held[1]--;
}
static void gn_drop(glean_nest *n, uint64_t id) {
    while (id) {
        if (id & GN_BOTTOM) {
            gn_bottom *b = gn_b(n, id);
            if (--b->refs) return;
            const uint32_t raw = (uint32_t)(id & ~GN_BOTTOM);
            if (!b->fresh) { gn_unlink_b(n, b->hash, raw, b->link); n->kept_bottoms--; }
            b->link = n->free_bottom; n->free_bottom = raw;
            return;
        }
        gn_pair *p = gn_p(n, id);
        if (--p->refs) return;
        if (!p->fresh) { gn_unlink_p(n, p->hash, (uint32_t)id, p->link); n->kept_pairs--; }
        const uint64_t lo = gn_unpack_id(p->lo), hi = p->hi;
        const uint16_t len = p->len;
        p->link = n->free_pair; n->free_pair = (uint32_t)id;
        if (len) { id = lo; }
        else if (lo && hi) { gn_drop(n, lo); id = hi; }
        else id = lo | hi;
    }
}
static void gn_room(glean_nest *n, int k) {
    if (n->held[k] * 10u < (n->mask[k] + 1u) * 6u) return;
    const uint64_t old = n->mask[k] + 1, size = old * 2;
    uint32_t *t = calloc(size, sizeof *t); if (!t) gn_stop("this machine holds no more");
    for (uint64_t i = 0; i < old; i++)
        for (uint32_t id = n->table[k][i], next; id; id = next) {
            uint32_t *link = k ? &gn_p(n, id)->link : &gn_b(n, id)->link; next = *link;
            uint32_t *slot = &t[(k ? gn_p(n, id)->hash : gn_b(n, id)->hash) & (size - 1)];
            *link = *slot; *slot = id;
        }
    free(n->table[k]); n->table[k] = t; n->mask[k] = size - 1;
}
/* the root of the register of this name, made where it is first written */
static inline gn_root *gn_reg(glean_nest *n, uint64_t name, int make) {
    if (n->last_reg_valid && n->last_reg_name == name) return &n->reg[n->last_reg_idx];
    for (uint64_t i = gn_mix(UINT64_C(0xA4093822299F31D0), name) & n->reg_mask;; i = (i + 1) & n->reg_mask) {
        gn_root *g = &n->reg[i];
        if (g->used && g->name == name) {
            n->last_reg_name = name; n->last_reg_idx = i; n->last_reg_valid = 1;
            return g;
        }
        if (g->used) continue;
        if (!make) return NULL;
        if ((n->reg_used + 1) * 2 > n->reg_mask + 1) {
            gn_root *old = n->reg; const uint64_t size = n->reg_mask + 1;
            n->reg = calloc(size * 2, sizeof *n->reg); if (!n->reg) gn_stop("this machine holds no more");
            n->reg_mask = size * 2 - 1;
            n->dirty_overflow = 1;
            n->single_valid = 0;
            n->last_reg_valid = 0;
            for (uint64_t k = 0; k < size; k++) if (old[k].used) {
                uint64_t j = gn_mix(UINT64_C(0xA4093822299F31D0), old[k].name) & n->reg_mask;
                while (n->reg[j].used) j = (j + 1) & n->reg_mask;
                n->reg[j] = old[k];
            }
            free(old);
            return gn_reg(n, name, 1);
        }
        g->used = 1; g->name = name; n->reg_used++;
        n->last_reg_name = name; n->last_reg_idx = i; n->last_reg_valid = 1;
        return g;
    }
}
static inline int gn_words_eq(const uint64_t a[GN_WORDS], const uint64_t b[GN_WORDS]) {
    return ((a[0] ^ b[0]) | (a[1] ^ b[1]) | (a[2] ^ b[2]) | (a[3] ^ b[3]) |
            (a[4] ^ b[4]) | (a[5] ^ b[5]) | (a[6] ^ b[6]) | (a[7] ^ b[7])) == 0;
}
/* a changed half, settled: nothing where it is nothing, the half already kept where there is an equal one, itself otherwise */
static uint64_t gn_settled(glean_nest *n, uint64_t id) {
    if (!id) return 0;
    if (id & GN_BOTTOM) {
        gn_bottom *b = gn_b(n, id);
        if (!b->fresh) return id;
        const uint64_t any = b->w[0] | b->w[1] | b->w[2] | b->w[3] | b->w[4] | b->w[5] | b->w[6] | b->w[7];
        if (!any) { gn_drop(n, id); return 0; }
        uint64_t h = UINT64_C(0x243F6A8885A308D3);
        h = gn_mix(h, b->w[0]); h = gn_mix(h, b->w[1]); h = gn_mix(h, b->w[2]); h = gn_mix(h, b->w[3]);
        h = gn_mix(h, b->w[4]); h = gn_mix(h, b->w[5]); h = gn_mix(h, b->w[6]); h = gn_mix(h, b->w[7]);
        h |= 1;
        for (uint32_t x = n->table[0][h & n->mask[0]]; x; ) {
            gn_bottom *q = gn_b(n, x);
            if (q->hash == h && gn_words_eq(q->w, b->w)) { gn_drop(n, id); gn_inc_ref(&q->refs); return (uint64_t)x | GN_BOTTOM; }
            x = q->link;
        }
        gn_room(n, 0);
        const uint64_t slot = h & n->mask[0];
        b->hash = h; b->fresh = 0; b->link = n->table[0][slot]; n->table[0][slot] = (uint32_t)(id & ~GN_BOTTOM);
        n->held[0]++; n->kept_bottoms++;
        return id;
    }
    gn_pair *p = gn_p(n, id);
    if (!p->fresh) return id;
    uint64_t lo = gn_unpack_id(p->lo);
    if (p->len) {
        if (lo && ((lo & GN_BOTTOM) ? gn_b(n, lo)->fresh : gn_p(n, lo)->fresh)) { lo = gn_settled(n, lo); p->lo = gn_pack_id(lo); }
        if (!lo) { gn_drop(n, id); return 0; }
    } else {
        if (lo && ((lo & GN_BOTTOM) ? gn_b(n, lo)->fresh : gn_p(n, lo)->fresh)) { lo = gn_settled(n, lo); p->lo = gn_pack_id(lo); }
        if (p->hi && ((p->hi & GN_BOTTOM) ? gn_b(n, p->hi)->fresh : gn_p(n, p->hi)->fresh)) p->hi = gn_settled(n, p->hi);
        if (!lo && !p->hi) { gn_drop(n, id); return 0; }
        if (!lo || !p->hi) {
            const uint64_t only = lo | p->hi;
            const uint64_t bit = p->hi ? 1u : 0u;
            lo = only; p->lo = gn_pack_id(only); p->hi = bit; p->len = 1;
        }
    }
    uint64_t h;
    if (p->len) {
        if (!(lo & GN_BOTTOM) && gn_p(n, lo)->len) {
            const gn_pair *c = gn_p(n, lo);
            const uint64_t child = gn_unpack_id(c->lo);
            const uint64_t merged_bits = (p->hi << c->len) | c->hi;
            const uint16_t merged_len = (uint16_t)(p->len + c->len);
            gn_keep(n, child);
            gn_drop(n, lo);
            lo = child; p->lo = gn_pack_id(child); p->hi = merged_bits; p->len = merged_len;
        }
        h = gn_hash(n, lo);
        const uint64_t bits = p->hi;
        for (unsigned i = 0, nlen = p->len; i < nlen; i++) {
            const uint64_t bit = (bits >> i) & 1u;
            h = gn_mix(gn_mix(UINT64_C(0x13198A2E03707344), bit ? 0 : h), bit ? h : 0) | 1;
        }
    } else {
        h = gn_mix(gn_mix(UINT64_C(0x13198A2E03707344), gn_hash(n, lo)), gn_hash(n, p->hi)) | 1;
    }
    const uint32_t plo = p->lo;
    const uint64_t phi = p->hi;
    const uint16_t plen = p->len;
    for (uint32_t x = n->table[1][h & n->mask[1]]; x; ) {
        gn_pair *q = gn_p(n, x);
        if (q->len == plen && q->lo == plo && q->hi == phi) { gn_drop(n, id); gn_inc_ref(&q->refs); return (uint64_t)x; }
        x = q->link;
    }
    gn_room(n, 1);
    const uint64_t slot = h & n->mask[1];
    p->hash = h; p->fresh = 0; p->link = n->table[1][slot]; n->table[1][slot] = (uint32_t)id;
    n->held[1]++; n->kept_pairs++;
    return id;
}

glean_nest *glean_nest_new(void) {
    glean_nest *n = calloc(1, sizeof *n); if (!n) gn_stop("this machine holds no more");
    for (int k = 0; k < 2; k++) { n->table[k] = calloc(1024, sizeof *n->table[k]); n->mask[k] = 1023; if (!n->table[k]) gn_stop("this machine holds no more"); }
    n->reg = calloc(64, sizeof *n->reg); n->reg_mask = 63; if (!n->reg) gn_stop("this machine holds no more");
    n->cache_gen = 1;
    return n;
}
void glean_nest_end(glean_nest *n) {
    if (!n) return;
    if (gn_last_nest == n) { gn_last_cursor = NULL; gn_last_nest = NULL; }
    if (gn_prev_nest == n) { gn_prev_cursor = NULL; gn_prev_nest = NULL; }
    for (unsigned i = 0; i < 16; i++) if (gn_bound[i].nest == n) gn_bound[i].nest = NULL, gn_bound[i].cursor = NULL;
    for (uint64_t i = 0; i <= n->nbottom / GN_CHUNK && n->bottoms; i++) free(n->bottoms[i]);
    for (uint64_t i = 0; i <= n->npair / GN_CHUNK && n->pairs; i++) free(n->pairs[i]);
    free(n->bottoms); free(n->pairs); free(n->table[0]); free(n->table[1]); free(n->reg); free(n);
}
void glean_nest_bind(const void *cursor, glean_nest *nest) {
    unsigned at = 16;
    for (unsigned i = 0; i < 16; i++) if (gn_bound[i].cursor == cursor) { at = i; break; }
    for (unsigned i = 0; at == 16 && i < 16; i++) if (!gn_bound[i].cursor) at = i;
    if (at == 16) gn_stop("sixteen cursors are bound already");
    gn_bound[at].cursor = nest ? cursor : NULL; gn_bound[at].nest = nest;
    if (gn_last_cursor == cursor) {
        if (nest) gn_last_nest = nest;
        else { gn_last_cursor = gn_prev_cursor; gn_last_nest = gn_prev_nest; gn_prev_cursor = NULL; gn_prev_nest = NULL; }
    } else if (gn_prev_cursor == cursor) {
        if (nest) gn_prev_nest = nest;
        else { gn_prev_cursor = NULL; gn_prev_nest = NULL; }
    } else if (nest) {
        gn_prev_cursor = gn_last_cursor; gn_prev_nest = gn_last_nest;
        gn_last_cursor = cursor; gn_last_nest = nest;
    }
}
static inline glean_nest *gn_of(const void *cursor) {
    if (gn_last_cursor == cursor && gn_last_nest) return gn_last_nest;
    if (gn_prev_cursor == cursor && gn_prev_nest) {
        const void *tc = gn_last_cursor; glean_nest *tn = gn_last_nest;
        gn_last_cursor = gn_prev_cursor; gn_last_nest = gn_prev_nest;
        gn_prev_cursor = tc; gn_prev_nest = tn;
        return gn_last_nest;
    }
    for (unsigned i = 0; i < 16; i++)
        if (gn_bound[i].cursor == cursor) {
            gn_prev_cursor = gn_last_cursor; gn_prev_nest = gn_last_nest;
            gn_last_cursor = cursor;
            gn_last_nest = gn_bound[i].nest;
            return gn_last_nest;
        }
    gn_stop("this cursor reaches no nest. bind it first"); return NULL;
}
static inline void gn_settle_root(glean_nest *n, gn_root *g) {
    if (!g->used || !g->dirty) return;
    n->settled_root ^= g->term;
    g->id = gn_settled(n, g->id);
    while (g->id && g->deep) {                               /* no higher than its furthest place asks */
        const gn_pair *p = gn_p(n, g->id);
        if (!p->len) {
            if (p->hi) break;
            const uint64_t lo = gn_unpack_id(p->lo); gn_keep(n, lo); gn_drop(n, g->id); g->id = lo; g->deep--;
        } else if (!p->hi) {
            const uint64_t child = gn_unpack_id(p->lo); const unsigned len = p->len;
            gn_keep(n, child); gn_drop(n, g->id); g->id = child; g->deep -= len;
        } else {
            const unsigned hi_one = 63u - gn_clz64(p->hi);
            const unsigned lead0 = (unsigned)p->len - 1u - hi_one;
            if (!lead0) break;
            const uint64_t child = gn_unpack_id(p->lo), bits = p->hi;
            const unsigned new_len = (unsigned)p->len - lead0;
            gn_keep(n, child); gn_drop(n, g->id);
            g->id = gn_settled(n, gn_new_stem(n, child, bits, new_len));
            g->deep -= lead0;
            break;
        }
    }
    if (!g->id) { g->deep = 0; g->term = 0; }
    else {
        g->term = gn_mix(gn_mix(gn_mix(UINT64_C(0x082EFA98EC4E6C89), g->name), g->deep), gn_hash(n, g->id)) | 1;
        n->settled_root ^= g->term;
    }
    g->dirty = 0;
}
uint64_t glean_nest_settle(glean_nest *n) {
    if (!n->dirty) return n->settled_root;
    n->l0_gen = 0;
    if (n->single_valid) {
        n->single_valid = 0;
        gn_root *g = &n->reg[n->single_reg_idx];
        gn_bottom *b = gn_b(n, n->single_bot);
        const uint64_t any = b->w[0] | b->w[1] | b->w[2] | b->w[3] | b->w[4] | b->w[5] | b->w[6] | b->w[7];
        if (any) {
            uint64_t h = UINT64_C(0x243F6A8885A308D3);
            h = gn_mix(h, b->w[0]); h = gn_mix(h, b->w[1]); h = gn_mix(h, b->w[2]); h = gn_mix(h, b->w[3]);
            h = gn_mix(h, b->w[4]); h = gn_mix(h, b->w[5]); h = gn_mix(h, b->w[6]); h = gn_mix(h, b->w[7]);
            h |= 1;
            uint64_t child_id = 0;
            for (uint32_t x = n->table[0][h & n->mask[0]]; x; ) {
                gn_bottom *q = gn_b(n, x);
                if (q->hash == h && gn_words_eq(q->w, b->w)) {
                    gn_drop(n, n->single_bot);
                    gn_inc_ref(&q->refs);
                    child_id = (uint64_t)x | GN_BOTTOM;
                    break;
                }
                x = q->link;
            }
            if (!child_id) {
                gn_room(n, 0);
                const uint64_t slot = h & n->mask[0];
                b->hash = h; b->fresh = 0;
                b->link = n->table[0][slot];
                n->table[0][slot] = (uint32_t)(n->single_bot & ~GN_BOTTOM);
                n->held[0]++; n->kept_bottoms++;
                child_id = n->single_bot;
            }
            gn_cache_entry *ce = &n->cache[n->single_cache_idx];
            if (ce->gen == n->cache_gen && ce->writable && ce->reg == g->name && ce->block == n->single_block) {
                ce->w = gn_b(n, child_id)->w;
                ce->writable = 0;
            }
            uint64_t child_h = h;
            for (int lvl = (int)n->single_depth - 1; lvl >= 0; lvl--) {
                const uint32_t pid = n->single_path[lvl];
                const int side = (int)n->single_side[lvl];
                gn_pair *p = gn_p(n, pid);
                uint64_t ph;
                uint16_t plen;
                if (side == 2) {
                    p->lo = gn_pack_id(child_id);
                    plen = p->len;
                    ph = child_h;
                    const uint64_t bits = p->hi;
                    for (unsigned bi = 0; bi < (unsigned)plen; bi++) {
                        const uint64_t bit = (bits >> bi) & 1u;
                        ph = gn_mix(gn_mix(UINT64_C(0x13198A2E03707344), bit ? 0 : ph), bit ? ph : 0) | 1;
                    }
                } else {
                    uint64_t h_lo, h_hi;
                    if (side) {
                        p->hi = child_id;
                        h_lo = gn_hash(n, gn_unpack_id(p->lo));
                        h_hi = child_h;
                    } else {
                        p->lo = gn_pack_id(child_id);
                        h_lo = child_h;
                        h_hi = gn_hash(n, p->hi);
                    }
                    plen = 0;
                    ph = gn_mix(gn_mix(UINT64_C(0x13198A2E03707344), h_lo), h_hi) | 1;
                }
                const uint32_t plo = p->lo;
                const uint64_t phi = p->hi;
                uint64_t found = 0;
                for (uint32_t x = n->table[1][ph & n->mask[1]]; x; ) {
                    gn_pair *q = gn_p(n, x);
                    if (q->len == plen && q->lo == plo && q->hi == phi) {
                        gn_drop(n, (uint64_t)pid);
                        gn_inc_ref(&q->refs);
                        found = (uint64_t)x;
                        break;
                    }
                    x = q->link;
                }
                if (found) {
                    child_id = found;
                } else {
                    gn_room(n, 1);
                    const uint64_t slot = ph & n->mask[1];
                    p->hash = ph; p->fresh = 0;
                    p->link = n->table[1][slot];
                    n->table[1][slot] = pid;
                    n->held[1]++; n->kept_pairs++;
                    child_id = (uint64_t)pid;
                }
                child_h = ph;
            }
            n->settled_root ^= g->term;
            g->id = child_id;
            g->term = gn_mix(gn_mix(gn_mix(UINT64_C(0x082EFA98EC4E6C89), g->name), g->deep), child_h) | 1;
            n->settled_root ^= g->term;
            g->dirty = 0;
            n->dirty = 0;
            n->dirty_n = 0;
            n->dirty_overflow = 0;
            return n->settled_root;
        }
    }
    if (++n->cache_gen == 0) {
        memset(n->cache, 0, sizeof n->cache);
        n->cache_gen = 1;
    }
    if (!n->dirty_overflow) {
        for (uint32_t i = 0; i < n->dirty_n; i++) gn_settle_root(n, &n->reg[n->dirty_regs[i]]);
    } else {
        for (uint64_t r = 0; r <= n->reg_mask; r++) gn_settle_root(n, &n->reg[r]);
    }
    n->dirty = 0;
    n->dirty_n = 0;
    n->dirty_overflow = 0;
    return n->settled_root;
}
uint64_t glean_nest_kept(const glean_nest *n) { return n->kept_bottoms + n->kept_pairs; }
uint64_t glean_nest_bytes(const glean_nest *n) { return n->kept_bottoms * sizeof(gn_bottom) + n->kept_pairs * sizeof(gn_pair); }

static uint64_t gn_noted(const glean_nest *n, uint64_t id, uint64_t *bnote, uint64_t *pnote, uint64_t *reached) {
    if (!id) return 0;
    if (id & GN_BOTTOM) {
        const uint64_t bi = id & ~GN_BOTTOM;
        if (!bnote[bi]) { bnote[bi] = 1; ++*reached; }
        return bnote[bi];
    }
    if (!pnote[id]) {
        const gn_pair *p = gn_p(n, id);
        if (p->len) {
            const uint64_t lo = gn_noted(n, gn_unpack_id(p->lo), bnote, pnote, reached);
            pnote[id] = lo + p->len < lo ? UINT64_MAX : lo + p->len; ++*reached;
        } else {
            const uint64_t lo = gn_noted(n, gn_unpack_id(p->lo), bnote, pnote, reached);
            const uint64_t hi = gn_noted(n, p->hi, bnote, pnote, reached);
            pnote[id] = lo + hi < lo || lo + hi + 1 < lo ? UINT64_MAX : lo + hi + 1; ++*reached;
        }
    }
    return pnote[id];
}
void glean_nest_measure(glean_nest *n, uint64_t *reached, uint64_t *laid) {
    *reached = 0; *laid = 0;
    uint64_t *bnote = n->nbottom ? calloc((size_t)n->nbottom + 1u, sizeof *bnote) : NULL;
    uint64_t *pnote = n->npair ? calloc((size_t)n->npair + 1u, sizeof *pnote) : NULL;
    if ((n->nbottom && !bnote) || (n->npair && !pnote)) { free(bnote); free(pnote); gn_stop("this machine holds no more"); }
    for (uint64_t r = 0; r <= n->reg_mask; r++) if (n->reg[r].used) {
        const uint64_t more = gn_noted(n, n->reg[r].id, bnote, pnote, reached);
        *laid = *laid + more < *laid ? UINT64_MAX : *laid + more;
    }
    free(bnote);
    free(pnote);
}

#if defined(__GNUC__) || defined(__clang__)
#define GN_NOINLINE __attribute__((noinline))
#else
#define GN_NOINLINE
#endif

static inline uint64_t gn_slot_get(const glean_nest *n, const gn_root *g, uint64_t parent, int side) {
    if (!parent) return g->id;
    const gn_pair *p = gn_p(n, parent);
    return side ? p->hi : gn_unpack_id(p->lo);
}
static inline void gn_slot_set(glean_nest *n, gn_root *g, uint64_t parent, int side, uint64_t id) {
    if (!parent) { g->id = id; return; }
    gn_pair *p = gn_p(n, parent);
    if (side) p->hi = id; else p->lo = gn_pack_id(id);
}

static GN_NOINLINE uint64_t gn_get_miss(glean_nest *n, uint64_t reg, uint64_t at, uint64_t block, gn_cache_entry *c) {
    const gn_root *g = gn_reg(n, reg, 0);
    if (!g || (g->deep < GN_DEEP && block >> g->deep)) {
        c->reg = reg; c->block = block; c->w = NULL; c->gen = n->cache_gen; c->writable = 0;
        return 0;
    }
    uint64_t id = g->id;
    unsigned d = g->deep;
    while (d && id) {
        const gn_pair *p = gn_p(n, id);
        if (p->len) {
            const unsigned len = p->len;
            const uint64_t mask = (UINT64_C(1) << len) - 1u;
            if (((block >> (d - len)) & mask) != p->hi) { id = 0; break; }
            d -= len;
            id = gn_unpack_id(p->lo);
        } else {
            id = (block >> (d - 1)) & 1 ? p->hi : gn_unpack_id(p->lo);
            d--;
        }
    }
    if (!id) {
        c->reg = reg; c->block = block; c->w = NULL; c->gen = n->cache_gen; c->writable = 0;
        return 0;
    }
    gn_bottom *b = gn_b(n, id);
    c->reg = reg; c->block = block; c->w = b->w; c->gen = n->cache_gen; c->writable = 0;
    return b->w[at & (GN_WORDS - 1)];
}
static inline uint64_t glean_nest_get_direct(glean_nest *n, uint64_t reg, uint64_t at) {
    if (n->l0_gen == n->cache_gen && n->l0_reg == reg && n->l0_at == at)
        return n->l0_val;
    const uint64_t block = at >> GN_SHIFT;
    gn_cache_entry *c = &n->cache[gn_cache_idx(reg, block)];
    const uint64_t v = (c->gen == n->cache_gen && c->reg == reg && c->block == block)
        ? (c->w ? c->w[at & (GN_WORDS - 1)] : 0)
        : gn_get_miss(n, reg, at, block, c);
    n->l0_reg = reg; n->l0_at = at; n->l0_val = v; n->l0_gen = n->cache_gen;
    return v;
}
static GN_NOINLINE uint64_t *gn_put_miss(glean_nest *n, uint64_t reg, uint64_t at, uint64_t block, gn_cache_entry *c) {
    gn_root *g = gn_reg(n, reg, 1);
    int track = (!n->dirty && g->deep <= 64u);
    if (n->dirty) n->single_valid = 0;
    if (g->deep < GN_DEEP && (block >> g->deep)) {              /* as deep as this place asks */
        const unsigned need_deep = 64u - gn_clz64(block);
        const unsigned grow = need_deep - g->deep;
        if (g->id) g->id = gn_new_stem(n, g->id, 0, grow);
        g->deep = need_deep;
        track = 0;
    }
    uint64_t parent = 0;
    int side = 0;
    unsigned d = g->deep;
    unsigned lvl = 0;
    while (d) {
        uint64_t id = gn_slot_get(n, g, parent, side);
        if (!id) {
            const uint64_t bot = gn_new_bottom(n);
            const uint64_t mask = (UINT64_C(1) << d) - 1u;
            gn_slot_set(n, g, parent, side, gn_new_stem(n, bot, block & mask, d));
            gn_bottom *b = gn_b(n, bot);
            gn_mark_reg_dirty(n, g);
            n->single_valid = 0;
            c->reg = reg; c->block = block; c->w = b->w; c->gen = n->cache_gen; c->writable = 1;
            return &b->w[at & (GN_WORDS - 1)];
        }
        gn_pair *p = gn_p(n, id);
        if (p->len) {
            const unsigned len = p->len;
            const uint64_t mask = (UINT64_C(1) << len) - 1u;
            const uint64_t want = (block >> (d - len)) & mask;
            const uint64_t diff = want ^ p->hi;
            if (!diff) {
                if (!p->fresh) {
                    if (p->refs == 1) {
                        gn_unlink_p(n, p->hash, (uint32_t)id, p->link);
                        n->kept_pairs--;
                        p->fresh = 1;
                    } else {
                        const uint64_t child = gn_unpack_id(p->lo), bits = p->hi;
                        gn_keep(n, child);
                        const uint64_t mine = gn_new_stem(n, child, bits, len);
                        gn_drop(n, id); id = mine;
                        gn_slot_set(n, g, parent, side, id);
                    }
                }
                if (track) { n->single_path[lvl] = (uint32_t)id; n->single_side[lvl] = 2u; lvl++; }
                parent = id; side = 0;
                d -= len;
                continue;
            }
            track = 0;
            const unsigned high_diff = 63u - gn_clz64(diff);
            const unsigned prefix_len = (len - 1u) - high_diff;
            const unsigned suffix_len = high_diff;
            const uint64_t old_child = gn_unpack_id(p->lo), old_bits = p->hi;
            gn_keep(n, old_child);
            gn_drop(n, id);
            const uint64_t old_branch = suffix_len
                ? gn_new_stem(n, old_child, old_bits & ((UINT64_C(1) << suffix_len) - 1u), suffix_len)
                : old_child;
            const uint64_t bot = gn_new_bottom(n);
            const unsigned rem = (d - len) + suffix_len;
            const uint64_t new_branch = rem
                ? gn_new_stem(n, bot, block & ((UINT64_C(1) << rem) - 1u), rem)
                : bot;
            const uint64_t branch_pair = ((want >> high_diff) & 1u)
                ? gn_new_pair(n, old_branch, new_branch)
                : gn_new_pair(n, new_branch, old_branch);
            gn_slot_set(n, g, parent, side, prefix_len
                ? gn_new_stem(n, branch_pair, old_bits >> (high_diff + 1u), prefix_len)
                : branch_pair);
            gn_bottom *b = gn_b(n, bot);
            gn_mark_reg_dirty(n, g);
            n->single_valid = 0;
            c->reg = reg; c->block = block; c->w = b->w; c->gen = n->cache_gen; c->writable = 1;
            return &b->w[at & (GN_WORDS - 1)];
        }
        if (!p->fresh) {
            if (p->refs == 1) {
                gn_unlink_p(n, p->hash, (uint32_t)id, p->link);
                n->kept_pairs--;
                p->fresh = 1;
            } else {
                const uint64_t lo = gn_unpack_id(p->lo), hi = p->hi;
                gn_keep(n, lo); gn_keep(n, hi);
                const uint64_t mine = gn_new_pair(n, lo, hi);
                gn_drop(n, id); id = mine;
                gn_slot_set(n, g, parent, side, id);
                p = gn_p(n, id);
            }
        }
        parent = id;
        side = (int)((block >> (d - 1)) & 1u);
        if (track) {
            if (!p->lo || !p->hi) track = 0;
            else { n->single_path[lvl] = (uint32_t)id; n->single_side[lvl] = (uint8_t)side; lvl++; }
        }
        d--;
    }
    uint64_t id = gn_slot_get(n, g, parent, side);
    gn_bottom *b;
    if (!id) { id = gn_new_bottom(n); gn_slot_set(n, g, parent, side, id); b = gn_b(n, id); track = 0; }
    else {
        b = gn_b(n, id);
        if (!b->fresh) {
            if (b->refs == 1) {
                gn_unlink_b(n, b->hash, (uint32_t)(id & ~GN_BOTTOM), b->link);
                n->kept_bottoms--;
                b->fresh = 1;
            } else {
                const uint64_t mine = gn_new_bottom(n);
                gn_bottom *nb = gn_b(n, mine);
                memcpy(nb->w, b->w, sizeof b->w);
                gn_drop(n, id); id = mine;
                gn_slot_set(n, g, parent, side, id);
                b = nb;
            }
        }
    }
    gn_mark_reg_dirty(n, g);
    if (track && lvl <= 64u) {
        n->single_bot = id;
        n->single_block = block;
        n->single_reg_idx = (uint32_t)(g - n->reg);
        n->single_depth = lvl;
        n->single_cache_idx = (uint32_t)(c - n->cache);
        n->single_valid = 1;
    } else {
        n->single_valid = 0;
    }
    c->reg = reg; c->block = block; c->w = b->w; c->gen = n->cache_gen; c->writable = 1;
    return &b->w[at & (GN_WORDS - 1)];
}
static inline uint64_t *glean_nest_put_direct(glean_nest *n, uint64_t reg, uint64_t at) {
    n->l0_gen = 0;
    const uint64_t block = at >> GN_SHIFT;
    gn_cache_entry *c = &n->cache[gn_cache_idx(reg, block)];
    if (c->gen == n->cache_gen && c->writable && c->reg == reg && c->block == block)
        return &c->w[at & (GN_WORDS - 1)];
    return gn_put_miss(n, reg, at, block, c);
}
static inline void glean_nest_write_direct(glean_nest *n, uint64_t reg, uint64_t at, uint64_t value) {
    const uint64_t block = at >> GN_SHIFT;
    gn_cache_entry *c = &n->cache[gn_cache_idx(reg, block)];
    if (c->gen == n->cache_gen && c->reg == reg && c->block == block) {
        if (c->writable) {
            c->w[at & (GN_WORDS - 1)] = value;
            n->l0_reg = reg; n->l0_at = at; n->l0_val = value; n->l0_gen = n->cache_gen;
            return;
        }
        const uint64_t old = c->w ? c->w[at & (GN_WORDS - 1)] : 0;
        if (old == value) return;
    } else {
        if (glean_nest_get_direct(n, reg, at) == value) return;
    }
    *glean_nest_put_direct(n, reg, at) = value;
}
static inline const uint64_t *glean_nest_get_block8_direct(glean_nest *n, uint64_t reg, uint64_t block) {
    gn_cache_entry *c = &n->cache[gn_cache_idx(reg, block)];
    if (c->gen == n->cache_gen && c->reg == reg && c->block == block) return c->w;
    (void)gn_get_miss(n, reg, block << GN_SHIFT, block, c);
    return c->w;
}
static inline uint64_t *glean_nest_put_block8_direct(glean_nest *n, uint64_t reg, uint64_t block) {
    n->l0_gen = 0;
    gn_cache_entry *c = &n->cache[gn_cache_idx(reg, block)];
    if (c->gen == n->cache_gen && c->writable && c->reg == reg && c->block == block) return c->w;
    return gn_put_miss(n, reg, block << GN_SHIFT, block, c);
}
static inline void glean_nest_act_block8_direct(glean_nest *n, uint64_t reg, uint64_t block, const uint64_t src[8], int act) {
    if (!(src[0] | src[1] | src[2] | src[3] | src[4] | src[5] | src[6] | src[7])) return;
    uint64_t *restrict dp = glean_nest_put_block8_direct(n, reg, block);
    if (act == 0) { for (int j = 0; j < GN_WORDS; j++) dp[j] += src[j]; }
    else if (act == 1) { for (int j = 0; j < GN_WORDS; j++) dp[j] -= src[j]; }
    else { for (int j = 0; j < GN_WORDS; j++) dp[j] ^= src[j]; }
}
static inline void glean_nest_act_block8_const_direct(glean_nest *n, uint64_t reg, uint64_t block, uint64_t val, int act) {
    if (!val) return;
    uint64_t *restrict dp = glean_nest_put_block8_direct(n, reg, block);
    if (act == 0) { for (int j = 0; j < GN_WORDS; j++) dp[j] += val; }
    else if (act == 1) { for (int j = 0; j < GN_WORDS; j++) dp[j] -= val; }
    else { for (int j = 0; j < GN_WORDS; j++) dp[j] ^= val; }
}
/* Single-pass DFS reduction over contiguous 8-word blocks [0, blocks): O(live_nodes) with O(1) zero-subtree skip */
static uint64_t gn_sum_blocks_dfs(const glean_nest *n, uint64_t id, unsigned d, uint64_t lo_blk, uint64_t lim, int is_xor) {
    if (!id || lo_blk >= lim) return 0;
    if (!d) {
        const uint64_t *w = gn_b(n, id)->w;
        if (is_xor) return w[0] ^ w[1] ^ w[2] ^ w[3] ^ w[4] ^ w[5] ^ w[6] ^ w[7];
        return w[0] + w[1] + w[2] + w[3] + w[4] + w[5] + w[6] + w[7];
    }
    const gn_pair *p = gn_p(n, id);
    if (p->len) {
        const unsigned rem = d - p->len;
        const uint64_t child_lo = lo_blk | (p->hi << rem);
        if (child_lo >= lim) return 0;
        return gn_sum_blocks_dfs(n, gn_unpack_id(p->lo), rem, child_lo, lim, is_xor);
    }
    const uint64_t half = UINT64_C(1) << (d - 1);
    uint64_t acc = gn_sum_blocks_dfs(n, gn_unpack_id(p->lo), d - 1, lo_blk, lim, is_xor);
    if (lo_blk + half < lim) {
        const uint64_t hi = gn_sum_blocks_dfs(n, p->hi, d - 1, lo_blk + half, lim, is_xor);
        acc = is_xor ? (acc ^ hi) : (acc + hi);
    }
    return acc;
}
static inline uint64_t glean_nest_sum_blocks_u64_direct(glean_nest *n, uint64_t reg, uint64_t blocks, int is_xor) {
    if (!blocks) return 0;
    const gn_root *g = gn_reg(n, reg, 0);
    if (!g || !g->id) return 0;
    uint64_t lim = blocks;
    if (g->deep < 64u) {
        const uint64_t cap = UINT64_C(1) << g->deep;
        if (lim > cap) lim = cap;
    }
    return gn_sum_blocks_dfs(n, g->id, g->deep, 0, lim, is_xor);
}
/* O(d) canonical uniform-subtree builder for empty subtrees fully covered by a bulk constant sweep */
static uint64_t gn_get_uniform_tree(glean_nest *n, unsigned d, uint64_t fill_word, uint64_t ucache[62]) {
    if (!ucache[0]) {
        const uint64_t bot = gn_new_bottom(n);
        uint64_t *w = gn_b(n, bot)->w;
        for (int j = 0; j < GN_WORDS; j++) w[j] = fill_word;
        ucache[0] = gn_settled(n, bot);
    }
    for (unsigned k = 1; k <= d; k++) {
        if (!ucache[k]) {
            const uint64_t c = ucache[k - 1];
            gn_keep(n, c);
            gn_keep(n, c);
            ucache[k] = gn_settled(n, gn_new_pair(n, c, c));
        }
    }
    gn_keep(n, ucache[d]);
    return ucache[d];
}
static uint64_t gn_act_const_dfs(glean_nest *n, uint64_t id, unsigned d, uint64_t lo_blk, uint64_t blocks,
                                 uint64_t val, uint64_t fill_word, int act, uint64_t ucache[62]) {
    if (lo_blk >= blocks) return id;
    const uint64_t span = UINT64_C(1) << d;
    if (!id) {
        if (blocks - lo_blk >= span) return gn_get_uniform_tree(n, d, fill_word, ucache);
        const uint64_t half = span >> 1;
        const uint64_t lo = gn_act_const_dfs(n, 0, d - 1, lo_blk, blocks, val, fill_word, act, ucache);
        const uint64_t hi = (lo_blk + half < blocks)
            ? gn_act_const_dfs(n, 0, d - 1, lo_blk + half, blocks, val, fill_word, act, ucache) : 0;
        return gn_new_pair(n, lo, hi);
    }
    if (!d) {
        gn_bottom *b = gn_b(n, id);
        if (!b->fresh) {
            if (b->refs == 1) {
                gn_unlink_b(n, b->hash, (uint32_t)(id & ~GN_BOTTOM), b->link);
                n->kept_bottoms--;
                b->fresh = 1;
            } else {
                const uint64_t mine = gn_new_bottom(n);
                gn_bottom *nb = gn_b(n, mine);
                memcpy(nb->w, b->w, sizeof b->w);
                gn_drop(n, id); id = mine; b = nb;
            }
        }
        uint64_t *restrict w = b->w;
        if (act == 0) { for (int j = 0; j < GN_WORDS; j++) w[j] += val; }
        else if (act == 1) { for (int j = 0; j < GN_WORDS; j++) w[j] -= val; }
        else { for (int j = 0; j < GN_WORDS; j++) w[j] ^= val; }
        return id;
    }
    gn_pair *p = gn_p(n, id);
    if (p->len) {
        const unsigned plen = p->len;
        const uint64_t child = gn_unpack_id(p->lo), bits = p->hi;
        const uint64_t top_bit = (bits >> (plen - 1u)) & 1u;
        gn_keep(n, child);
        gn_drop(n, id);
        const uint64_t sub = (plen > 1u)
            ? gn_new_stem(n, child, bits & ((UINT64_C(1) << (plen - 1u)) - 1u), plen - 1u)
            : child;
        const uint64_t half = span >> 1;
        uint64_t lo = top_bit ? 0 : sub;
        uint64_t hi = top_bit ? sub : 0;
        lo = gn_act_const_dfs(n, lo, d - 1, lo_blk, blocks, val, fill_word, act, ucache);
        if (lo_blk + half < blocks) hi = gn_act_const_dfs(n, hi, d - 1, lo_blk + half, blocks, val, fill_word, act, ucache);
        return gn_new_pair(n, lo, hi);
    }
    if (!p->fresh) {
        if (p->refs == 1) {
            gn_unlink_p(n, p->hash, (uint32_t)id, p->link);
            n->kept_pairs--;
            p->fresh = 1;
        } else {
            const uint64_t lo0 = gn_unpack_id(p->lo), hi0 = p->hi;
            gn_keep(n, lo0); gn_keep(n, hi0);
            const uint64_t mine = gn_new_pair(n, lo0, hi0);
            gn_drop(n, id); id = mine;
            p = gn_p(n, id);
        }
    }
    const uint64_t half = span >> 1;
    const uint64_t lo = gn_act_const_dfs(n, gn_unpack_id(p->lo), d - 1, lo_blk, blocks, val, fill_word, act, ucache);
    gn_p(n, id)->lo = gn_pack_id(lo);
    if (lo_blk + half < blocks) {
        const uint64_t hi = gn_act_const_dfs(n, gn_p(n, id)->hi, d - 1, lo_blk + half, blocks, val, fill_word, act, ucache);
        gn_p(n, id)->hi = hi;
    }
    return id;
}
static inline void glean_nest_act_const_blocks_u64_direct(glean_nest *n, uint64_t reg, uint64_t blocks, uint64_t val, int act) {
    if (!blocks || !val) return;
    gn_root *g = gn_reg(n, reg, 1);
    n->l0_gen = 0;
    n->single_valid = 0;
    if (++n->cache_gen == 0) { memset(n->cache, 0, sizeof n->cache); n->cache_gen = 1; }
    const uint64_t last_blk = blocks - 1u;
    if (g->deep < GN_DEEP && (last_blk >> g->deep)) {
        const unsigned need = 64u - gn_clz64(last_blk);
        const unsigned grow = need - g->deep;
        if (g->id) g->id = gn_new_stem(n, g->id, 0, grow);
        g->deep = need;
    }
    uint64_t ucache[62];
    memset(ucache, 0, sizeof ucache);
    const uint64_t fill_word = (act == 1) ? (uint64_t)(0 - val) : val;
    g->id = gn_act_const_dfs(n, g->id, g->deep, 0, blocks, val, fill_word, act, ucache);
    for (unsigned k = 0; k < 62u; k++) if (ucache[k]) gn_drop(n, ucache[k]);
    gn_mark_reg_dirty(n, g);
}
uint64_t glean_nest_get(const void *cursor, uint64_t reg, uint64_t at) {
    return glean_nest_get_direct(gn_of(cursor), reg, at);
}
uint64_t *glean_nest_put(void *cursor, uint64_t reg, uint64_t at) {
    return glean_nest_put_direct(gn_of(cursor), reg, at);
}
void glean_nest_put_val(void *cursor, uint64_t reg, uint64_t at, uint64_t value) {
    glean_nest_write_direct(gn_of(cursor), reg, at, value);
}
void glean_nest_act_block8(void *cursor, uint64_t reg, uint64_t block, const uint64_t src[8], int act) {
    glean_nest_act_block8_direct(gn_of(cursor), reg, block, src, act);
}
#endif
#endif
