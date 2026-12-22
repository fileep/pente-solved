// Heuristic Pente playouts on the GPU, one game per warp: the 32 lanes score the candidate cells in parallel from
// a board held in shared memory, then agree on the move with warp shuffles. The policy is the CPU's
// (native/src/rollout.rs `rollout`): win at once if possible; answer a five threat (the block when there is one
// cell, else a capture if any, else any block); otherwise sample among the 8 best cells within distance 2 of a
// stone, weighted by score^sharp. Move scores come from the same 65,536-entry pattern tables as the CPU
// (`pattern_tables`), so both play the same policy.
//
// Board: 25x25 bytes with a 3-cell border, as the CPU engine: 0 empty, 1 and 2 stones, 3 off-board.

#define W 25
#define SIZE 625
#define CENTER (12 * W + 12)
#define WARPS 1
#define FULL 0xffffffffu

__constant__ int DIR4[4] = {1, W, W + 1, W - 1};
__constant__ int DIR8[8] = {1, -1, W, -W, W + 1, -W - 1, W - 1, -W + 1};
__constant__ int CAPE[6] = {0, 90, 210, 400, 850, 0};

__device__ __forceinline__ unsigned long long rng_next(unsigned long long &s) {
    s ^= s >> 12; s ^= s << 25; s ^= s >> 27;
    return s * 2685821657736338717ULL;
}

__device__ __forceinline__ int cheb(int a, int b) {
    int dx = (a % W) - (b % W), dy = (a / W) - (b / W);
    dx = dx < 0 ? -dx : dx; dy = dy < 0 ? -dy : dy;
    return dx > dy ? dx : dy;
}

// Move scores are kept incrementally: S[side][k] is the summed line-table score of on-board cell k for `side` to
// move, F[side][k] its four capture nibbles summed over the 4 directions. A stone placed or removed at x changes
// the patterns of exactly the 32 cells x +- 1..4 along the 4 lines: one lane each.
struct Shared {
    // low 2 bits: 0 empty, 1 and 2 stones, 3 off-board; above: stones within distance 2 (the candidate test)
    unsigned char bn[SIZE];
    int S[2][361];
    unsigned short F[2][361];
};

__device__ __forceinline__ int kidx(int q) { return (q / W - 3) * 19 + (q % W - 3); }

// lane-parallel near update around c
__device__ __forceinline__ void near_add(Shared &g, int c, int d, int lane) {
    if (lane < 25) {
        int q = c + (lane / 5 - 2) * W + (lane % 5 - 2);
        g.bn[q] += d * 4;
    }
    __syncwarp();
}

__device__ __forceinline__ unsigned int pidx(const Shared &g, int c, int d, int me) {
    unsigned int idx = 0;
#pragma unroll
    for (int k = 1; k <= 4; k++) {
        int im = c - k * d, ip = c + k * d;
        int vm = (im >= 0 && im < SIZE) ? (g.bn[im] & 3) : 3, vp = (ip >= 0 && ip < SIZE) ? (g.bn[ip] & 3) : 3;
        unsigned int rm = vm == 0 ? 0u : vm == 3 ? 3u : (vm == me ? 1u : 2u);
        unsigned int rp = vp == 0 ? 0u : vp == 3 ? 3u : (vp == me ? 1u : 2u);
        idx |= rm << (2 * (k - 1));
        idx |= rp << (8 + 2 * (k - 1));
    }
    return idx;
}

// lane's cell on the lines through x (q = -1 when off-board) and its pattern values for both sides
__device__ __forceinline__ int line_cell(const Shared &g, int x, int lane, const int *__restrict__ lt, const unsigned int *__restrict__ ct, int *sv, unsigned int *fv) {
    int d = DIR4[lane >> 3], j = lane & 7;
    int k = j < 4 ? -(j + 1) : (j - 3);
    int q = x + k * d;
    if (q < 0 || q >= SIZE || (g.bn[q] & 3) == 3) return -1;
#pragma unroll
    for (int s = 0; s < 2; s++) {
        unsigned int ix = pidx(g, q, d, s + 1);
        sv[s] = __ldg(lt + ix);
        fv[s] = __ldg(ct + ix);
    }
    return q;
}

// sets cell x to val and updates the incremental scores of the 32 cells whose patterns it is part of
__device__ void change(Shared &g, int x, int val, int lane, const int *__restrict__ lt, const unsigned int *__restrict__ ct) {
    int so[2], sn[2];
    unsigned int fo[2], fn[2];
    int q = line_cell(g, x, lane, lt, ct, so, fo);
    __syncwarp();
    if (lane == 0) g.bn[x] = (g.bn[x] & ~3) | val;
    __syncwarp();
    if (q >= 0) {
        line_cell(g, x, lane, lt, ct, sn, fn);
        int k = kidx(q);
#pragma unroll
        for (int s = 0; s < 2; s++) {
            g.S[s][k] += sn[s] - so[s];
            g.F[s][k] = (unsigned short)(g.F[s][k] + fn[s] - fo[s]);
        }
    }
    __syncwarp();
}

// returns the winner (0 if none) after `side` plays c; updates caps
__device__ int make(Shared &g, int c, int side, int *caps, int lane, const int *__restrict__ lt, const unsigned int *__restrict__ ct) {
    int o = 3 - side;
    change(g, c, side, lane, lt, ct);
    near_add(g, c, 1, lane);
    for (int k = 0; k < 8; k++) {
        int d = DIR8[k];
        bool cap = (g.bn[c + d] & 3) == o && (g.bn[c + 2 * d] & 3) == o && (g.bn[c + 3 * d] & 3) == side;
        __syncwarp();
        if (cap) {
            change(g, c + d, 0, lane, lt, ct);
            change(g, c + 2 * d, 0, lane, lt, ct);
            near_add(g, c + d, -1, lane);
            near_add(g, c + 2 * d, -1, lane);
            caps[side]++;
        }
    }
    __syncwarp();
    int win = 0;
    if (lane < 4) {
        int d = DIR4[lane], n = 1, q = c + d;
        while ((g.bn[q] & 3) == side) { n++; q += d; }
        q = c - d;
        while ((g.bn[q] & 3) == side) { n++; q -= d; }
        win = n >= 5;
    }
    win = __any_sync(FULL, win);
    if (win || caps[side] >= 5) return side;
    return 0;
}

// exclusive prefix sum across the warp
__device__ __forceinline__ int warp_excl(int v, int lane, int &total) {
    int x = v;
#pragma unroll
    for (int o = 1; o < 32; o <<= 1) { int y = __shfl_up_sync(FULL, x, o); if (lane >= o) x += y; }
    total = __shfl_sync(FULL, x, 31);
    return x - v;
}

// The board is reached through cells 3..21 in each coordinate; with the 3-cell border, c +- 4d can leave the array
// only for cells within 1 of the array edge, which are never candidates (they are off-board), so reads stay inside
// for on-board c except c - 4d at the first row; the border rows are padded below by starting the arrays at offset.
//
// A position's list holds moves from the empty board (side 1 first; captures and wins as in the game) and may also
// hold set-up entries, so that any position can be given, also one reached by a pass:
//   0x9000 | c, 0xA000 | c   a stone of side 1 or 2 on c (no captures, no win test)
//   0xC000 | s << 8 | k1 << 4 | k2   side s to move, capture counts k1 and k2
//   0xD000 | n               n moves played so far (only the tournament rule's third move reads it, as the CPU's
//                            `move_count == 2`, whichever side is to move)
// With `seeded`, game j of position i draws from seeds[i] and j alone, so a position's results do not depend on
// which other positions share the launch; otherwise from `seed` and the game's index in the launch.
extern "C" __global__ void __launch_bounds__(WARPS * 32)
rollouts(const unsigned short *__restrict__ moves, const int *__restrict__ nmoves, int maxm, int npos, int per_pos,
         const int *__restrict__ line_tab, const unsigned int *__restrict__ cap_tab, unsigned long long seed, float sharp,
         int max_plies, int tournament, unsigned int *results, unsigned long long *plies_out,
         const unsigned long long *__restrict__ seeds, int seeded) {
    __shared__ Shared sh[WARPS];
    int lane = threadIdx.x & 31, wid = threadIdx.x >> 5;
    int game = blockIdx.x * WARPS + wid;
    if (game >= npos * per_pos) return;
    Shared &g = sh[wid];
    int pi = game / per_pos;
    for (int i = lane; i < SIZE; i += 32) {
        int x = i % W, y = i / W;
        g.bn[i] = (x >= 3 && x < 22 && y >= 3 && y < 22) ? 0 : 3;
    }
    __syncwarp();
    // scores of the empty board
    for (int k = lane; k < 361; k += 32) {
        int c = (k / 19 + 3) * W + (k % 19 + 3);
#pragma unroll
        for (int s = 0; s < 2; s++) {
            int sc = 0; unsigned int f = 0;
#pragma unroll
            for (int q = 0; q < 4; q++) {
                unsigned int ix = pidx(g, c, DIR4[q], s + 1);
                sc += __ldg(line_tab + ix);
                f += __ldg(cap_tab + ix);
            }
            g.S[s][k] = sc;
            g.F[s][k] = (unsigned short)f;
        }
    }
    __syncwarp();
    int caps[3] = {0, 0, 0};
    int side = 1, winner = 0, nm = 0, m1 = -1;
    int n0 = nmoves[pi];
    for (int i = 0; i < n0 && !winner; i++) {
        int c = moves[pi * maxm + i];
        if (c >= 0x8000) {
            // set-up entry (the same for every lane: the branch is uniform)
            int tag = c & 0xF000;
            if (tag == 0x9000 || tag == 0xA000) {
                int x = c & 0x3FF;
                change(g, x, tag == 0x9000 ? 1 : 2, lane, line_tab, cap_tab);
                near_add(g, x, 1, lane);
                // the tournament rule's third move (nm == 2, so at most two stones): near the stone off the centre,
                // as the CPU's restriction (near any stone, at least 3 from the centre)
                if (x != CENTER && m1 < 0) m1 = x;
            } else if (tag == 0xC000) {
                side = (c >> 8) & 3; caps[1] = (c >> 4) & 15; caps[2] = c & 15;
            } else if (tag == 0xD000) {
                nm = c & 0xFFF;
            }
            continue;
        }
        if (nm == 1) m1 = c;
        winner = make(g, c, side, caps, lane, line_tab, cap_tab);
        side = 3 - side; nm++;
    }
    unsigned long long rs = seeded ? (seeds[pi] ^ (0x9E3779B97F4A7C15ULL * (unsigned long long)(game - pi * per_pos + 1)))
                                   : (seed ^ (0x9E3779B97F4A7C15ULL * (unsigned long long)(game + 1)));
    rng_next(rs); rng_next(rs);
    int start = nm;
    // a lane covers on-board cells lane, lane+32, ... (slot j is cell lane + 32 j); candidates are kept as bit masks
    // and their values recomputed from the incremental scores when needed, so nothing is spilled to local memory
    while (!winner && nm - start < max_plies) {
        int me = side, capme = caps[me], capop = caps[3 - me];
        bool restrict = tournament && nm == 2;
        unsigned int cand = 0, blkm = 0, capm = 0;
        int myWin = 0x7fff;
#pragma unroll
        for (int j = 0; j < 12; j++) {
            int k = lane + 32 * j;
            if (k >= 361) break;
            int c = (k / 19 + 3) * W + (k % 19 + 3);
            if ((g.bn[c] & 3) != 0) continue;
            if (restrict) {
                int dc = cheb(c, CENTER);
                if (dc < 3) continue;
                if (dc > 3 && (m1 < 0 || cheb(c, m1) > 3)) continue;
            } else if ((g.bn[c] >> 2) == 0) continue;
            int s = g.S[me - 1][k];
            unsigned int cm = g.F[me - 1][k] & 15;
            if (s >= 4000000 || (cm > 0 && capme == 4)) { if (c < myWin) myWin = c; continue; }
            if (s >= 1000000) blkm |= 1u << j;
            if (cm > 0) capm |= 1u << j;
            cand |= 1u << j;
        }
        int myBlocks = __popc(blkm), myCaps = __popc(capm), ln = __popc(cand);
        // a win anywhere?
        int w = myWin;
#pragma unroll
        for (int o = 16; o > 0; o >>= 1) w = min(w, __shfl_xor_sync(FULL, w, o));
        int pick = -1;
        if (w != 0x7fff) pick = w;
        else {
            int totB, totC, totN;
            int offB = warp_excl(min(myBlocks, 4), lane, totB);
            int offC = warp_excl(min(myCaps, 4), lane, totC);
            warp_excl(ln, lane, totN);
            unsigned long long r = 0;
            if (lane == 0) r = rng_next(rs);
            r = __shfl_sync(FULL, r, 0);
            if (totB > 0) {
                // one block cell: play it; several: a capture if there is one, else a random block
                int which, kind;
                if (totB == 1) { kind = 0; which = 0; }
                else if (totC > 0) { kind = 1; which = (int)(((r >> 32) * (unsigned long long)totC) >> 32); }
                else { kind = 0; which = (int)(((r >> 32) * (unsigned long long)totB) >> 32); }
                int cand_c = -1;
                unsigned int m = kind == 0 ? blkm : capm;
                int j = which - (kind == 0 ? offB : offC);
                if (j >= 0 && j < min(__popc(m), 4)) {
                    for (int t = 0; t < j; t++) m &= m - 1;
                    int slot = __ffs(m) - 1;
                    int k = lane + 32 * slot;
                    cand_c = (k / 19 + 3) * W + (k % 19 + 3);
                }
                unsigned int bal = __ballot_sync(FULL, cand_c >= 0);
                pick = __shfl_sync(FULL, cand_c, __ffs(bal) - 1);
            } else if (totN == 0) {
                break;
            } else {
                // top 8 across the warp, then a weighted pick (unrolled: everything stays in registers)
                float capv = 60.0f + (float)(CAPE[capme + 1] - CAPE[capme]);
                float ctv = 18.0f + 6.0f * capme;
                float csv = capop == 4 ? 900000.0f : 40.0f + 0.8f * (float)(CAPE[capop + 1] - CAPE[capop]);
                float hgv = 25.0f + 8.0f * capop;
                unsigned int left = cand;
                float wt[8]; int tC[8];
                float tot = 0.0f;
#pragma unroll
                for (int round = 0; round < 8; round++) {
                    wt[round] = 0.0f; tC[round] = -1;
                    if (round < totN) {
                        float bv = -1.0f; int bslot = -1;
                        for (unsigned int m = left; m; m &= m - 1) {
                            int slot = __ffs(m) - 1;
                            int k = lane + 32 * slot;
                            unsigned int f = g.F[me - 1][k];
                            float v = (float)g.S[me - 1][k] + (f & 15) * capv + ((f >> 4) & 15) * ctv + ((f >> 8) & 15) * csv - ((f >> 12) & 15) * hgv;
                            if (v < 1.0f) v = 1.0f;
                            if (v > bv) { bv = v; bslot = slot; }
                        }
                        float best = bv; int bl = lane;
#pragma unroll
                        for (int o = 16; o > 0; o >>= 1) {
                            float ov = __shfl_xor_sync(FULL, best, o); int ol = __shfl_xor_sync(FULL, bl, o);
                            if (ov > best || (ov == best && ol < bl)) { best = ov; bl = ol; }
                        }
                        int myc = bslot >= 0 ? ((lane + 32 * bslot) / 19 + 3) * W + ((lane + 32 * bslot) % 19 + 3) : -1;
                        int cell = __shfl_sync(FULL, myc, bl);
                        if (lane == bl && bslot >= 0) left &= ~(1u << bslot);
                        wt[round] = __powf(best, sharp); tC[round] = cell; tot += wt[round];
                    }
                }
                float x = (float)(r & 0xffffff) * (1.0f / 16777216.0f) * tot;
                pick = tC[0];
                bool done = false;
#pragma unroll
                for (int i = 0; i < 8; i++) {
                    if (!done && tC[i] >= 0) { x -= wt[i]; if (x <= 0.0f) { pick = tC[i]; done = true; } }
                }
            }
        }
        if (nm == 1) m1 = pick;
        winner = make(g, pick, side, caps, lane, line_tab, cap_tab);
        side = 3 - side; nm++;
    }
    if (lane == 0) {
        atomicAdd(&results[pi * 3 + winner], 1u);
        atomicAdd(plies_out, (unsigned long long)(nm - start));
    }
}
