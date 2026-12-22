// long/graft/graft.js : 21 Dec 14:00. Puts newly solved branches into an existing certificate (nothing here is trusted: Lean checks the result).
//  node graft.js plan FILE TARGET [LEVEL] : the nodes whose latest win comes after move TARGET; for every ply the number of cut points; with LEVEL: the cut points themselves (moves from the empty board)
//  node graft.js apply FILE OUT NEW.pcrt.. : every node of FILE that stands on the root of a NEW file becomes a reference to it; NEW records go in front; records nothing refers to any more go
//  Cuts are never made inside a template (it is checked at many boards at once).
'use strict';
const fs = require('fs'), N = 19, W = 21, L = 'ABCDEFGHJKLMNOPQRST', nm = c => c < 0 ? 'pass' : L[c % 19] + (19 - Math.floor(c / 19));
const P = new Int32Array(361), Q = new Int32Array(W * W).fill(-1); for (let c = 0; c < 361; c++) { P[c] = (Math.floor(c / 19) + 1) * W + c % 19 + 1; Q[P[c]] = c; }
const D8 = [1, -1, W, -W, W + 1, -W - 1, W - 1, -W + 1], SY = [];
for (let s = 0; s < 8; s++) SY.push(Int32Array.from({ length: 361 }, (_, c) => { let x = c % 19, y = Math.floor(c / 19); if (s >= 4) x = 18 - x; for (let k = 0; k < s % 4; k++) [x, y] = [18 - y, x]; return 19 * y + x; }));
// Zobrist keys, 2 x 26 bits
let sd = 123456789; const rnd = () => { sd ^= sd << 13; sd ^= sd >>> 17; sd ^= sd << 5; return (sd >>> 0) & 0x3ffffff; };
const Z1 = [0, 1, 2].map(() => Int32Array.from({ length: W * W }, rnd)), Z2 = [0, 1, 2].map(() => Int32Array.from({ length: W * W }, rnd));
const B = new Uint8Array(W * W); let cap, ply, h1, h2, f, o;
const u16 = a => f[a] | f[a + 1] << 8, u32 = a => f.readUInt32LE(a), safe = p => p >= 0 && p < W * W ? B[p] : 3;
function put(p, v) { const w = B[p]; if (w) { h1 ^= Z1[w][p]; h2 ^= Z2[w][p]; } if (v) { h1 ^= Z1[v][p]; h2 ^= Z2[v][p]; } B[p] = v; }
function play(c, s) { const p = P[c], rem = []; for (const d of D8) if (safe(p + d) === 3 - s && safe(p + 2 * d) === 3 - s && safe(p + 3 * d) === s) rem.push(p + d, p + 2 * d); put(p, s); for (const q of rem) put(q, 0); cap[s] += rem.length / 2; ply++; return rem; }
function undo(c, s, rem) { put(P[c], 0); for (const q of rem) put(q, 3 - s); cap[s] -= rem.length / 2; ply--; }
const key = turn => h1 + ',' + h2 + ',' + cap[1] + cap[2] + turn;
function pos(a) {   // loads the position record at a; returns [offset after it, side to move]
  const n1 = u16(a + 3), o2 = a + 5 + 2 * n1, n2 = u16(o2); B.fill(3); h1 = h2 = 0; for (let c = 0; c < 361; c++) B[P[c]] = 0;
  for (let i = 0; i < n1; i++) put(P[u16(a + 5 + 2 * i)], 1); for (let i = 0; i < n2; i++) put(P[u16(o2 + 2 + 2 * i)], 2);
  cap = [0, f[a + 1], f[a + 2]]; ply = n1 + n2 + 2 * (cap[1] + cap[2]); return [o2 + 2 + 2 * n2, f[a]];
}
function records(name) {   // {head, metas, recs: [{t, a (position), b (body), e (end)}]}
  f = fs.readFileSync(name); if (f.toString('latin1', 0, 8) !== 'PENTCERT' || u16(10) !== 2) throw Error('header ' + name);
  const n = u16(14), root = Array.from({ length: n }, (_, i) => u16(16 + 2 * i)), R = []; let p = 16 + 2 * n, meta = [];
  for (;;) { const t = f[p];
    if (t === 0x53 || t === 0x41) { const n1 = u16(p + 4), o2 = p + 6 + 2 * n1, q = o2 + 2 + 2 * u16(o2); const e = t === 0x53 ? q + 4 + u32(q) : q; R.push({ t, a: p + 1, b: q + 4, e }); p = e; }
    else if (t === 0x4d) { const e = p + 5 + u32(p + 1); meta.push([p, e]); p = e; }
    else if (t === 0x45) break; else throw Error('record ' + t); }
  return { f, root, R, meta };
}
const wcell = o => (f[o] & 1) << 8 | f[o + 1];
// ---- pass 1: the latest win under every anchor
let M = [];
function low(tm) {   // reads the item at o; returns its latest win (absolute move number)
  const t = f[o];
  if (t >= 0x80 && t <= 0x83) { const m = wcell(o); o += 2; if (t >= 0x82) return ply + 1; const r = play(m, 1), v = low(tm); undo(m, 1, r); return v; }
  if (t === 3) { const v = M[u32(o + 2)]; o += 6; return v; }
  let v = 0, mode = t; if (t === 1) o++; else if (t === 2) { o += 3; v = ply + 2; } else if (t === 7) { o += 5; ply++; v = low(true); ply--; } else throw Error('item ' + t);
  for (let c = 0; c < 361;) { if (B[P[c]]) { c++; continue; } const s = f[o]; if (s === 4) { o++; c++; } else if (s === 5) { c = u16(o + 1); o += 3; } else if (s === 8) { o++; c = 361; } else { const r = play(c, 2), x = low(tm); undo(c, 2, r); if (x > v) v = x; c++; } }
  if (mode === 1) { const x = low(tm); if (x > v) v = x; } return v;
}
function plan(name, T, level) {
  const F = records(name); M = F.R.map(() => 0); f = F.f;
  F.R.forEach((r, i) => { const [q] = pos(r.a); if (r.t === 0x53) { o = r.b; M[i] = low(false); } });
  const top = F.R.length - 1, nodes = [], done = new Map(), cnt = {}; let cuts = [];
  // node(): walks one item; returns [latest win, list of deep nodes under it]; memo per anchor
  const stack = [];
  function walk(i, hist, only) {   // the deep nodes of segment i, in its own frame
    if (seen.has(i)) return; seen.add(i); const [, tm] = pos(F.R[i].a), save = [B.slice(), cap.slice(), ply, h1, h2]; o = F.R[i].b; const out = []; it(hist, false, out); const refs = out.filter(x => x.ref !== undefined);
    for (const x of refs) { const h = x.hist.map(c => c < 0 ? c : SY[x.s][c]); check(x, F.R[x.ref].a); walk(x.ref, h); }
  }
  function check(x, a) { pos(a); if (x.key !== undefined) { const h = [h1, h2, cap[1], cap[2]].join(); if (h !== x.key[x.s]) throw Error('symmetry'); } }
  function keys() { const r = []; for (let s = 0; s < 8; s++) { let a = 0, b = 0; for (let c = 0; c < 361; c++) { const v = B[P[c]]; if (v) { const p = P[SY[s][c]]; a ^= Z1[v][p]; b ^= Z2[v][p]; } } r.push([a, b, cap[1], cap[2]].join()); } return r; }
  function it(hist, tmpl, out) {
    const t = f[o], o0 = o, p0 = ply; let v;
    if (t === 3) { const s = f[o + 1], x = u32(o + 2); o += 6; if (M[x] > T && !tmpl) { if (level && p0 >= level && turnOf(hist) === 1) { cut(hist, M[x], p0, 6); return M[x]; } out.push({ ref: x, s, hist, key: keys() }); } return M[x]; }
    if (t >= 0x82 && t <= 0x83) { o += 2; return ply + 1; }
    const n0 = out.length, c0 = cuts.length;
    if (t >= 0x80 && t <= 0x81) { const m = wcell(o); o += 2; const r = play(m, 1); v = it([...hist, m], tmpl, out); undo(m, 1, r); }
    else { v = 0; if (t === 1) o++; else if (t === 2) { o += 3; v = ply + 2; } else { o += 5; ply++; v = it(hist, true, out); ply--; }
      for (let c = 0; c < 361;) { if (B[P[c]]) { c++; continue; } const s = f[o]; if (s === 4) { o++; c++; } else if (s === 5) { c = u16(o + 1); o += 3; } else if (s === 8) { o++; c = 361; } else { const r = play(c, 2), x = it(tmpl ? hist : [...hist, c], tmpl, out); undo(c, 2, r); if (x > v) v = x; c++; } }
      if (t === 1) { const x = it(tmpl ? hist : [...hist, -1], tmpl, out); if (x > v) v = x; } }
    if (v > T && !tmpl) { const w = t >= 0x80; cnt[p0] = cnt[p0] || [0, 0, 0]; cnt[p0][w ? 0 : 1]++; cnt[p0][2] = Math.max(cnt[p0][2], v);
      if (level && w && p0 >= level) { out.length = n0; cuts.length = c0; cut(hist, v, p0, o - o0); } }
    return v;
  }
  const turnOf = h => h.length % 2 === 0 ? 1 : 2;   // a pass counts as Black's move
  const cs = new Set(); function cut(hist, v, p0, len) { cuts.push({ hist, v, p0, len }); }
  const seen = new Set(); walk(top, F.root);
  return { max: M[top], cnt, cuts, segs: F.R.length, seen: seen.size };
}
// ---- apply
function apply(name, out, news) {
  const buf = [], at = new Map(); let n = 0; const parts = [];
  for (const g of news) { const F = records(g); F.R.forEach(r => { if (r.t !== 0x53) throw Error('an assumption in ' + g); }); pos(F.R[F.R.length - 1].a); const k = key(f[F.R[F.R.length - 1].a]); parts.push({ F, base: n }); n += F.R.length; at.set(k, n - 1); }
  const F = records(name), old = F.R, map = new Array(old.length), info = []; f = F.f; let hits = 0;
  // body of every old segment as a list of pieces: Buffer slices, or {ref, s}; template lengths are kept (no cut inside a template, and references keep their size)
  function item(tmpl, pc, turn) {
    if (!tmpl) { const k = at.get(key(turn)); if (k !== undefined) { pc.push({ from: o, neu: k }); skip(tmpl); pc.push({ to: o }); hits++; return; } }
    const t = f[o]; if (t >= 0x82 && t <= 0x83) { o += 2; return; }
    if (t >= 0x80) { const m = wcell(o); o += 2; const r = play(m, 1); item(tmpl, pc, 2); undo(m, 1, r); return; }
    if (t === 3) { pc.push({ ref: o }); o += 6; return; }
    if (t === 1) o++; else if (t === 2) o += 3; else { const q = o + 1; o += 5; item(true, pc, 1); }
    slots(tmpl, pc, true); if (t === 1) item(tmpl, pc, 1);
  }
  function slots(tmpl, pc) { for (let c = 0; c < 361;) { if (B[P[c]]) { c++; continue; } const s = f[o]; if (s === 4) { o++; c++; } else if (s === 5) { c = u16(o + 1); o += 3; } else if (s === 8) { o++; c = 361; } else { const r = play(c, 2); item(tmpl, pc, 1); undo(c, 2, r); c++; } } }
  function skip(tmpl) { const t = f[o]; if (t >= 0x82 && t <= 0x83) { o += 2; return; } if (t >= 0x80) { const m = wcell(o); o += 2; const r = play(m, 1); skip(); undo(m, 1, r); return; } if (t === 3) { o += 6; return; }
    if (t === 1) o++; else if (t === 2) o += 3; else { o += 5; skip(); }
    for (let c = 0; c < 361;) { if (B[P[c]]) { c++; continue; } const s = f[o]; if (s === 4) { o++; c++; } else if (s === 5) { c = u16(o + 1); o += 3; } else if (s === 8) { o++; c = 361; } else { const r = play(c, 2); skip(); undo(c, 2, r); c++; } } if (t === 1) skip(); }
  old.forEach((r, i) => { const [, turn] = pos(r.a), k = at.get(key(turn)); if (k !== undefined) { if (i === old.length - 1) throw Error('the root itself is new'); map[i] = { neu: k }; hits++; return; } if (r.t !== 0x53) { info[i] = []; return; } o = r.b; const pc = []; item(false, pc, turn); if (o !== r.e) throw Error('length'); info[i] = pc; });
  if (!hits) throw Error('no node of the file stands on a new root');
  // what the root still needs
  const needO = new Uint8Array(old.length), needN = new Uint8Array(n), st = [old.length - 1]; needO[old.length - 1] = 1; const sn = [], wantN = k => { if (!needN[k]) { needN[k] = 1; sn.push(k); } }, wantO = x => { if (map[x]) wantN(map[x].neu); else if (!needO[x]) { needO[x] = 1; st.push(x); } };
  while (st.length) { const i = st.pop(); for (const p of info[i]) { if (p.ref !== undefined) wantO(F.f.readUInt32LE(p.ref + 2)); else if (p.neu !== undefined) wantN(p.neu); } }
  // new files: their own references, found by walking them
  const refsN = []; for (const { F: G, base } of parts) { f = G.f; G.R.forEach((r, i) => { const pc = []; pos(r.a); o = r.b; const keep = at; (function w() { const t = f[o]; if (t >= 0x82 && t <= 0x83) { o += 2; return; } if (t >= 0x80) { const m = wcell(o); o += 2; const q = play(m, 1); w(); undo(m, 1, q); return; } if (t === 3) { pc.push(o); o += 6; return; } if (t === 1) o++; else if (t === 2) o += 3; else { o += 5; w(); } for (let c = 0; c < 361;) { if (B[P[c]]) { c++; continue; } const s = f[o]; if (s === 4) { o++; c++; } else if (s === 5) { c = u16(o + 1); o += 3; } else if (s === 8) { o++; c = 361; } else { const q = play(c, 2); w(); undo(c, 2, q); c++; } } if (t === 1) w(); })(); if (o !== r.e) throw Error('length (new)'); refsN[base + i] = pc; }); }
  const partOf = k => { let q = parts[0]; for (const x of parts) if (x.base <= k) q = x; return q; };
  while (sn.length) { const k = sn.pop(), q = partOf(k); for (const a of refsN[k]) wantN(q.base + q.F.f.readUInt32LE(a + 2)); }
  const fd = fs.openSync(out, 'w'); let size = 0; const wr = b => { fs.writeSync(fd, b); size += b.length; }; wr(F.f.subarray(0, 16 + 2 * F.root.length)); for (const [a, b] of F.meta) wr(F.f.subarray(a, b));
  let cntr = 0; const idN = new Int32Array(n).fill(-1), idO = new Int32Array(old.length).fill(-1);
  for (const { F: G, base } of parts) G.R.forEach((r, i) => { const k = base + i; if (!needN[k]) return; const b = Buffer.from(G.f.subarray(r.a - 1, r.e)); for (const a of refsN[k]) b.writeUInt32LE(idN[base + G.f.readUInt32LE(a + 2)], a + 2 - (r.a - 1)); wr(b); idN[k] = cntr++; });
  old.forEach((r, i) => { if (!needO[i]) return; if (r.t !== 0x53) { wr(F.f.subarray(r.a - 1, r.e)); idO[i] = cntr++; return; }
    const seg = []; let p = r.b; for (const x of info[i]) { if (x.ref !== undefined) { seg.push(F.f.subarray(p, x.ref + 2)); const b = Buffer.alloc(4), y = F.f.readUInt32LE(x.ref + 2), id = map[y] ? idN[map[y].neu] : idO[y]; if (id < 0) throw Error('order'); b.writeUInt32LE(id); seg.push(b); p = x.ref + 6; } else if (x.neu !== undefined) { seg.push(F.f.subarray(p, x.from)); const b = Buffer.alloc(6); b[0] = 3; b.writeUInt32LE(idN[x.neu], 2); seg.push(b); } else p = x.to; }
    seg.push(F.f.subarray(p, r.e)); const body = Buffer.concat(seg), h = Buffer.alloc(4); h.writeUInt32LE(body.length); wr(F.f.subarray(r.a - 1, r.b - 4)); wr(h); wr(body); idO[i] = cntr++; });
  const e = Buffer.alloc(9); e[0] = 0x45; e.writeUInt32LE(cntr, 1); wr(e); fs.closeSync(fd);
  return { hits, records: [old.length, n, cntr], bytes: [F.f.length, size] };
}
// ---- heavy: which positions hold the bytes. Retained size of a node = its own bytes + every record that only it needs (dominator tree over records and White-to-move nodes)
function heavy(name, min, depthMax) {
  const F = records(name); f = F.f; const n = F.R.length; let cap0 = 1 << 20; let par = new Int32Array(cap0), dep = new Int32Array(cap0), len = new Uint32Array(cap0), typ = new Uint8Array(cap0), pl = new Uint8Array(cap0), kn = 0;
  const grow = () => { cap0 *= 2; const g = (A, T) => { const x = new T(cap0); x.set(A); return x; }; par = g(par, Int32Array); dep = g(dep, Int32Array); len = g(len, Uint32Array); typ = g(typ, Uint8Array); pl = g(pl, Uint8Array); };
  const add = (p, t, y) => { if (kn === cap0) grow(); par[kn] = p; dep[kn] = p < 0 ? 0 : dep[p] + 1; typ[kn] = t; pl[kn] = y; return kn++; };
  const id = new Int32Array(n).fill(-1), dom = new Int32Array(n).fill(-1); const lca = (a, b) => { while (a !== b) { if (dep[a] >= dep[b]) a = par[a]; else b = par[b]; } return a; };
  let cur = 0; const start = new Int32Array(n);
  function w(tmpl) {
    const t = f[o]; if (t >= 0x82 && t <= 0x83) { o += 2; return; }
    if (t === 3) { const x = u32(o + 2); o += 6; dom[x] = dom[x] < 0 ? cur : lca(dom[x], cur); return; }
    if (t >= 0x80) { const sv = cur, o0 = o; if (!tmpl) cur = add(sv, 1, ply); const me = cur; const m = wcell(o); o += 2; const r = play(m, 1); w(tmpl); undo(m, 1, r); if (!tmpl) { len[me] = o - o0; cur = sv; } return; }
    if (t === 1) o++; else if (t === 2) o += 3; else { o += 5; ply++; w(true); ply--; }
    for (let c = 0; c < 361;) { if (B[P[c]]) { c++; continue; } const s = f[o]; if (s === 4) { o++; c++; } else if (s === 5) { c = u16(o + 1); o += 3; } else if (s === 8) { o++; c = 361; } else { const r = play(c, 2); w(tmpl); undo(c, 2, r); c++; } }
    if (t === 1) w(true);
  }
  for (let i = n - 1; i >= 0; i--) { const top = i === n - 1; if (!top && dom[i] < 0) continue; pos(F.R[i].a); cur = add(top ? -1 : dom[i], 2, ply); id[i] = cur; start[i] = cur; len[cur] = F.R[i].e - F.R[i].a + 1; if (F.R[i].t === 0x53) { o = F.R[i].b; w(false); } }
  const got = new Float64Array(kn); for (let x = kn - 1; x > 0; x--) { const full = got[x] + (typ[x] === 2 ? len[x] : 0); got[par[x]] += full; }
  const ret = x => got[x] + len[x];
  return { F, kn, par, dep, len, typ, pl, id, ret, n };
}
// the heavy White-to-move nodes (outside templates) with their moves from the empty board: [{id, up (nearest heavy node above it), ply, ret, moves}]
function tree(name, min) {
  const H = heavy(name, min), F = H.F, n = H.n; f = F.f; const want = new Map(); for (let x = 0; x < H.kn; x++) if (H.typ[x] === 1 && H.ret(x) >= min) want.set(x, null);
  const hist = new Array(n); hist[n - 1] = F.root; let kn = 0; const bad = h => h.includes(-1);
  function w(tmpl, h) {
    const t = f[o]; if (t >= 0x82 && t <= 0x83) { o += 2; return; }
    if (t === 3) { const s = f[o + 1], x = u32(o + 2); o += 6; if (!tmpl && (!hist[x] || (bad(hist[x]) && !bad(h)))) hist[x] = h.map(c => c < 0 ? c : SY[s][c]); return; }
    if (t >= 0x80) { const m = wcell(o); if (!tmpl) { const me = kn++; if (want.has(me)) want.set(me, { moves: h.map(nm).join(' '), ply }); } o += 2; const r = play(m, 1); w(tmpl, [...h, m]); undo(m, 1, r); return; }
    if (t === 1) o++; else if (t === 2) o += 3; else { o += 5; ply++; w(true, h); ply--; }
    for (let c = 0; c < 361;) { if (B[P[c]]) { c++; continue; } const s = f[o]; if (s === 4) { o++; c++; } else if (s === 5) { c = u16(o + 1); o += 3; } else if (s === 8) { o++; c = 361; } else { const r = play(c, 2); w(tmpl, tmpl ? h : [...h, c]); undo(c, 2, r); c++; } }
    if (t === 1) w(true, h);
  }
  for (let i = n - 1; i >= 0; i--) { if (H.id[i] < 0) continue; if (H.id[i] !== kn) throw Error('numbering'); pos(F.R[i].a); kn++; if (F.R[i].t === 0x53) { o = F.R[i].b; w(false, hist[i] || [-1]); } }
  const out = []; for (const [x, v] of want) { let u = H.par[x]; while (u >= 0 && !want.has(u)) u = H.par[u]; out.push({ id: x, up: u, ply: v.ply, ret: Math.round(H.ret(x)), moves: v.moves }); } return out;
}
function heavyShow(name, min) { const H = heavy(name, min), by = {}; const ch = new Map(); for (let x = 0; x < H.kn; x++) if (H.ret(x) >= min) { const p = H.par[x]; if (!ch.has(p)) ch.set(p, []); ch.get(p).push(x); }
  const line = (x, d) => { if (d > 14) return; console.log(' '.repeat(d) + (H.typ[x] === 2 ? 'record' : 'node') + ' move ' + H.pl[x] + ': ' + (H.ret(x) / 1e6).toFixed(2) + ' MB'); const c = (ch.get(x) || []).sort((a, b) => H.ret(b) - H.ret(a)); for (const y of c.slice(0, 6)) line(y, d + 1); if (c.length > 6) console.log(' '.repeat(d + 1) + (c.length - 6) + ' more of ' + min / 1e6 + ' MB or more'); }; console.log(name, (H.F.f.length / 1e6).toFixed(1) + ' MB', H.n, 'records', H.kn, 'nodes', (Date.now() - t0) / 1000, 's'); line(0, 0); }
const [cmd, ...a] = process.argv.slice(2), t0 = Date.now();
if (cmd === 'plan') { const r = plan(a[0], +a[1], +a[2] || 0); if (a[2]) { const u = new Map(); for (const c of r.cuts) u.set(c.hist.map(nm).join(' '), c); console.log(JSON.stringify({ max: r.max, cuts: [...u].map(([k, c]) => ({ moves: k, v: c.v, ply: c.p0, bytes: c.len })) })); } else { console.log(`latest win ${r.max}; ${r.segs} records, ${r.seen} with a win after ${a[1]}; ${(Date.now() - t0) / 1000} s`); for (const p in r.cnt) console.log(p, 'White to move', r.cnt[p][0], 'Black', r.cnt[p][1], 'latest', r.cnt[p][2]); } }
else if (cmd === 'heavy') heavyShow(a[0], +a[1] * 1e6);
else if (cmd === 'tree') console.log(JSON.stringify(tree(a[0], +a[1])));
else if (cmd === 'apply') console.log(JSON.stringify(apply(a[0], a[1], a.slice(2))));
