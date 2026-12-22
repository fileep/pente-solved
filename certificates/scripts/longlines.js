// longlines.js: census.js that also lists every stored line whose win comes after move LIMIT (79), with its file and moves. Same use.
// the stored moves to know which points are empty, but does not re-check templates at every reply (Lean does that).
//   node census.js OUT.json FILE...            or   node census.js OUT.json @LIST [--base DIR] [--every N --offset K]
// ply = stones placed so far (stones on the board + 2 per captured pair); a template is stored once, at the position
// after a Black pass, so its plies count one more (the reply it answers).
const fs = require('fs'), path = require('path');
const argv = process.argv.slice(2), out = argv.shift();
const opt = (n, d) => { const i = argv.indexOf(n); if (i < 0) return d; const v = argv[i + 1]; argv.splice(i, 2); return v; };
const base = opt('--base', '.'), every = +opt('--every', 1), offset = +opt('--offset', 0);
let files = argv.flatMap(a => a[0] === '@' ? fs.readFileSync(a.slice(1), 'utf8').split(/\r?\n/).filter(Boolean) : [a]);
files = files.filter((_, i) => i % every === offset).map(f => path.resolve(base, f));
const C = { files: 0, bytes: 0, segments: 0, assumptions: 0, white: 0, whiteWin: 0, blackPlain: 0, blackWin: 0, blackTmpl: 0, ref: 0, refSym: 0,
  replies: 0, repliesByWin: 0, repliesByTmpl: 0, repliesExplicit: 0, passItems: 0, hole: 0,
  finalFive: 0, finalPairs: 0, finalBoth: 0, waitFive: 0, waitPairs: 0, waitBoth: 0, explicitHist: [0, 0, 0, 0, 0, 0, 0],
  plyHist: Array(200).fill(0), maxPly: 0, maxFile: '', maxLine: '' };
const DX = [1, -1, 0, 0, 1, -1, -1, 1], DY = [0, 0, 1, -1, 1, -1, 1, -1];
const N = 23, PAD = 2;                        // padded board: off-board cells hold 3
const P = new Int32Array(361), D8 = DX.map((x, i) => x + N * DY[i]);
for (let c = 0; c < 361; c++) P[c] = (Math.floor(c / 19) + PAD) * N + c % 19 + PAD;
const B = new Int8Array(N * N);
let cap = [0, 0, 0], ply = 0, f = null, o = 0, cur = '', line = [];
const L = 'ABCDEFGHJKLMNOPQRST', nm = c => c < 0 ? 'pass' : L[c % 19] + (19 - Math.floor(c / 19));
const at = p => { const r = B[p]; return r; };
function caps(p, s) { let n = 0; for (const d of D8) if (at(p + d) === 3 - s && at(p + 2 * d) === 3 - s && safe(p + 3 * d) === s) n++; return n; }
const safe = p => p >= 0 && p < N * N ? B[p] : 3;
function five(p, s) {
  for (let a = 0; a < 8; a += 2) { let n = 1; for (let q = p + D8[a]; safe(q) === s; q += D8[a]) n++; for (let q = p - D8[a]; safe(q) === s; q -= D8[a]) n++; if (n >= 5) return true; }
  return false;
}
function play(c, s) {                          // returns the undo list
  const p = P[c], rem = [];
  for (const d of D8) if (at(p + d) === 3 - s && at(p + 2 * d) === 3 - s && safe(p + 3 * d) === s) rem.push(p + d, p + 2 * d);
  B[p] = s; for (const q of rem) B[q] = 0; cap[s] += rem.length / 2; ply++; line.push(c); return rem;
}
function undo(c, s, rem) { B[P[c]] = 0; for (const q of rem) B[q] = 3 - s; cap[s] -= rem.length / 2; ply--; line.pop(); }
const u16 = a => f[a] | f[a + 1] << 8, u32 = a => f.readUInt32LE(a);
function kind(c, pre) { const p = P[c], a = five(p, 1), b = cap[1] + caps(p, 1) >= 5; C[pre + (a && b ? 'Both' : a ? 'Five' : b ? 'Pairs' : 'BAD')]++; if (!a && !b) throw Error('not a win ' + nm(c) + ' in ' + cur); }
const LIMIT = 79, long = [], per = {};
function deep(n) { if (n > (per[cur] || 0)) per[cur] = n; if (n > LIMIT) long.push({ n, file: cur, seg: segName, line: line.map(nm).join(' ') }); if (n > C.maxPly) { C.maxPly = n; C.maxFile = cur; C.maxLine = segName + ' | ' + line.map(nm).join(' '); } }
let segName = '';
const PEOPLE = P;
function item() {
  const t = f[o];
  if (t >= 0x80 && t <= 0x83) {
    const m = (t & 1) << 8 | f[o + 1]; o += 2; C.plyHist[ply]++;
    if (B[P[m]] !== 0) throw Error('occupied');
    if (t >= 0x82) { C.whiteWin++; kind(m, 'final'); deep(ply + 1); return; }
    C.white++; const r = play(m, 1); item(); undo(m, 1, r); return;
  }
  if (t === 3) { C.ref++; if (f[o + 1]) C.refSym++; o += 6; return; }
  if (t === 0x0f) { C.hole++; o++; return; }
  if (t === 1 || t === 2 || t === 7) {
    C.plyHist[ply]++; let mode = t, d = -1, ex = 0;
    if (t === 1) { C.blackPlain++; o++; }
    else if (t === 2) { d = u16(o + 1); o += 3; C.blackWin++; kind(d, 'wait'); deep(ply + 2); }
    else { const len = u32(o + 1); o += 5; const e = o + len; C.blackTmpl++; ply++; line.push(-1); item(); ply--; line.pop(); if (o !== e) throw Error('template length'); }
    let c = 0;
    while (c < 361) {
      if (B[P[c]] !== 0) { c++; continue; }
      const s = f[o];
      if (s === 4) { o++; C.replies++; C[mode === 2 ? 'repliesByWin' : 'repliesByTmpl']++; c++; }
      else if (s === 5 || s === 8) {
        let q = 361; if (s === 5) { q = u16(o + 1); o += 3; } else o++;
        let n = 0; for (; c < q; c++) if (B[P[c]] === 0) n++;
        C.replies += n; C[mode === 2 ? 'repliesByWin' : 'repliesByTmpl'] += n;
      } else { const r = play(c, 2); item(); undo(c, 2, r); C.replies++; C.repliesExplicit++; ex++; c++; }
    }
    C.explicitHist[ex === 0 ? 0 : ex === 1 ? 1 : ex < 4 ? 2 : ex < 8 ? 3 : ex < 16 ? 4 : ex < 64 ? 5 : 6]++;
    if (mode === 1) { C.passItems++; line.push(-1); item(); line.pop(); }
    return;
  }
  throw Error('tag ' + t + ' at ' + o + ' in ' + cur);
}
function pos() {
  const n1 = u16(o + 3), o2 = o + 5 + 2 * n1, n2 = u16(o2); B.fill(3); for (let c = 0; c < 361; c++) B[P[c]] = 0;
  const w = [], b = [];
  for (let i = 0; i < n1; i++) { const c = u16(o + 5 + 2 * i); B[P[c]] = 1; w.push(nm(c)); }
  for (let i = 0; i < n2; i++) { const c = u16(o2 + 2 + 2 * i); B[P[c]] = 2; b.push(nm(c)); }
  cap = [0, f[o + 1], f[o + 2]]; ply = n1 + n2 + 2 * (cap[1] + cap[2]); line = [];
  segName = `to move ${f[o] === 1 ? 'W' : 'B'} caps ${cap[1]}-${cap[2]} W ${w.join(' ')} B ${b.join(' ')}`;
  o = o2 + 2 + 2 * n2;
}
const t0 = Date.now();
for (const name of files) {
  cur = name; f = fs.readFileSync(name); C.files++; C.bytes += f.length;
  if (f.toString('latin1', 0, 8) !== 'PENTCERT' || u16(10) !== 2) throw Error('header ' + name);
  o = 16 + 2 * u16(14);
  for (;;) {
    const t = f[o];
    if (t === 0x53) { o++; pos(); const len = u32(o); o += 4; const e = o + len; C.segments++; item(); if (o !== e) throw Error('segment length ' + name); }
    else if (t === 0x41) { o++; pos(); C.assumptions++; }
    else if (t === 0x4d) o += 5 + u32(o + 1);
    else if (t === 0x45) { if (o + 9 !== f.length) throw Error('end ' + name); break; }
    else throw Error('record ' + t + ' ' + name);
  }
}
C.seconds = (Date.now() - t0) / 1000;
fs.writeFileSync(out, JSON.stringify({ files: C.files, maxPly: C.maxPly, long, per }));
const pos1 = C.white + C.whiteWin + C.blackPlain + C.blackWin + C.blackTmpl;
console.log(`${C.files} files, ${(C.bytes / 1e6).toFixed(1)} MB, ${pos1} positions, ${C.replies} replies, max ply ${C.maxPly}, holes ${C.hole}, ${C.seconds.toFixed(1)} s`);
