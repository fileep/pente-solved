"""long/big/unst2.py "MOVES" DIR SECONDS [TREE] [--par 4] [--piece 240] : 21 Dec 09:00. Solves a position the way N12's M11 fell, level by level:
  white(q): KataPente's best moves, each solved by itself at the same time. The first proven one is joined to a proof of q. None: the tries that have settled the
            most Black replies and left the fewest open go on with black(): only their open replies are solved, each by white() one level deeper.
  black(p): the tree of p says which of Black's replies are open; a solved reply is given to the tree as a seed, and the tree goes on.
TREE: an open tree of the position to start from (Black to move). Ends with DIR/run.out "proven" and DIR/t-proofs.bin, or open. Log DIR/unst.log. Nothing here is trusted."""
import os, re, shutil, subprocess, sys, time
sys.dont_write_bytecode = True; sys.path.insert(0, "C:/Users/Filip/Documents/Pente Solver/tools"); import kata_oracle as K
a = sys.argv[1:]; opt = {"--par": "4", "--piece": "240", "--deep": "5"}
for k in opt:
    if k in a: i = a.index(k); opt[k] = a[i + 1]; del a[i:i + 2]
H = os.path.abspath("../../lab-bin/hyg1-labels.exe"); root = a[0].split(); D = a[1]; t0 = time.time(); END = t0 + float(a[2])
PAR = int(opt["--par"]); PIECE = float(opt["--piece"]); DEEP = int(opt["--deep"]); os.makedirs(D, exist_ok=True)
C = "ABCDEFGHJKLMNOPQRST"; cell = lambda i: C[int(i) % 25 - 3] + str(22 - int(i) // 25) if i not in ("-", "pass") else i
seeds = []; dead = set(); left = lambda: END - time.time(); short = lambda q: " ".join(q[len(root):]) or "(root)"
def log(n, s): open(D + "/unst.log", "a").write(time.strftime("%m-%d %H:%M:%S ") + "  " * n + s + "\n")
def dir_(ms): return D if ms == root else D + "/p/" + "-".join(ms[len(root):])
def cmd(ms, d, secs, th="1", fresh=False, extra=()):
    os.makedirs(d, exist_ok=True); t = d + "/t.txt"
    if os.path.exists(t + ".lock"): os.remove(t + ".lock")
    c = [H, "dfpn-tree", "--root", " ".join(ms), "--tree", t, "--out", d + "/t.js", "--free", "--seconds", str(int(max(5, secs))), "--proofs-every", "3600", "--tt-gb", "1", "--threads", th,
         "--replay-probe", "20000", "--pass-replay-probe", "20000", "--replay-budget", "100000", "--twin-replay"]
    if os.path.exists(t): c.append("--overwrite" if fresh else "--resume")
    if seeds: c += ["--seed-proofs", ",".join(seeds)]
    return subprocess.Popen(c + list(extra), stdin=subprocess.DEVNULL, stdout=open(d + "/run.out", "w"), stderr=open(d + "/run.err", "w"), creationflags=0x40 | 0x08000000)
def proven(d):
    try: return "): proven" in open(d + "/run.out", encoding="utf-8", errors="replace").readline() and os.path.getsize(d + "/t-proofs.bin") > 0
    except OSError: return False
def end(p):
    subprocess.run(["taskkill", "/T", "/F", "/PID", str(p.pid)], capture_output=True, creationflags=0x08000000); p.wait()
def replies(d):
    """(replies in the tree, open ones with the most work first) of a Black-to-move tree"""
    try: N = [l.split()[1:] for l in open(d + "/t.txt", encoding="utf-8") if l.startswith("node ")]
    except OSError: return 0, []
    w = [int(x[8]) for x in N]
    for i in range(len(N) - 1, 0, -1): w[int(N[i][0])] += w[i]
    k = [i for i, x in enumerate(N) if x[0] == "0"]
    return len(k), [cell(N[i][1]) for i in sorted(k, key=lambda i: -w[i]) if N[i][4] != "0"]
def kata(ms, n):
    g = K.Gtp()
    try:
        g._send("boardsize 19"); g._response(90); g._send("clear_board"); g._response(60)
        for i, m in enumerate(ms): g._send(f"play {'BW'[i % 2]} {m}"); g._response(60)
        mv, _ = g.analyze("B", 4000, 8, n + 4)
    finally: g.p.kill()
    return [(m, w) for m, v, w in mv if m != "pass" and w >= 0.5][:n]
def join(q, won, n):
    seeds.append(dir_(q + [won]) + "/t-proofs.bin")
    cmd(q, dir_(q), 240, fresh=True, extra=["--or-start", "400", "--or-cands", "400"]).wait(); ok = proven(dir_(q))
    if ok: seeds[-1] = dir_(q) + "/t-proofs.bin"
    else: log(n, f"{short(q)}: {won} proven, but not joined")
    return ok
def white(q, n):
    if " ".join(q) in dead or left() < 30: return False
    t1 = time.time(); M = kata(q, 2 * PAR if n == 0 else PAR + 2); todo = [m for m, _ in M]; run = {}; won = None
    log(n, f"{short(q)}: White tries " + " ".join(f"{m}:{w:.2f}" for m, w in M))
    while (todo or run) and not won and left() > 5:
        while todo and len(run) < PAR: m = todo.pop(0); run[m] = cmd(q + [m], dir_(q + [m]), min(PIECE, left()))
        time.sleep(1)
        for m, p in list(run.items()):
            if p.poll() is not None:
                del run[m]
                if proven(dir_(q + [m])): won = m
    for p in run.values(): end(p)
    if won: log(n, f"{short(q)}: {won} proven, {time.time() - t1:.0f} s"); return join(q, won, n)
    R = []
    for m, w in M: k, o = replies(dir_(q + [m])); R.append((40 * (1 - w) + min(len(o), 15) - (k - len(o)) / 8, len(o) - k, m, len(o)))   # KataPente's word, many settled replies, few open ones
    R.sort(); log(n, f"{short(q)}: none yet; replies open/settled " + " ".join(f"{m}:{o}/{-s}" for _, s, m, o in R[:6])); R = [(o, s, m) for _, s, m, o in R]
    if n < DEEP:
        ok_ = [m for o, s, m in R if -s >= 10][:2]; best = M[0][0] if M else None   # 21 Dec 09:45: KataPente's first choice too, even when its first replies are the hard ones (M11 L10)
        for m in ok_ + ([best] if best and best not in ok_ else []):
            if black(q + [m], n + 1): return join(q, m, n)
    dead.add(" ".join(q)); return False
def black(p, n):
    d = dir_(p); bad = 0; r = 0
    while left() > 30:
        k, O = replies(d)
        while len(O) > 12 and left() > 60:   # 21 Dec 11:00: many open replies are mostly easy ones not reached yet: the tree goes on by itself as long as that settles at least 10 in 10 minutes
            cmd(p, d, min(600, left()), "3").wait()
            if proven(d): log(n, f"{short(p)}: PROVEN by itself"); return True
            k2, O2 = replies(d); more = (k2 - len(O2)) - (k - len(O)); k, O = k2, O2; log(n, f"{short(p)}: {k - len(O)} replies settled, {len(O)} open")
            if more < 10: break
        O = [b for b in O if " ".join(p + [b]) not in dead and b != "pass"]; got = 0
        for b in O[:3]:
            if white(p + [b], n): got += 1
            else:
                bad += 1
                if bad >= 2 or got == 0: break
        if bad >= 2 or (O and not got): log(n, f"{short(p)}: given up at {O[0]} ({k} replies opened)"); return False
        r += 1; cmd(p, d, min(300, left()), "2").wait(); k2, O2 = replies(d)
        if proven(d): log(n, f"{short(p)}: PROVEN ({k2} replies opened)"); return True
        log(n, f"{short(p)}: {k2} replies opened, open now {' '.join(O2[:5])}")
        if not O and r > 3: return False
    return False
if len(a) > 3 and os.path.exists(a[3]) and not os.path.exists(D + "/t.txt"): shutil.copyfile(a[3], D + "/t.txt")
if len(root) % 2 == 0: ok = white(root, 0)
else:
    if not os.path.exists(D + "/t.txt"): cmd(root, D, 240, "2").wait()
    ok = proven(D) or black(root, 0)
log(0, ("PROVEN" if ok and proven(D) else "open") + f" after {time.time() - t0:.0f} s"); 
if ok: shutil.rmtree(D + "/p", ignore_errors=True)
else:   # the trees stay for another go, their proofs (100 MB and more each) do not
    for x, _, fs in os.walk(D + "/p"):
        for f in fs:
            if f.endswith(".bin"): os.remove(x + "/" + f)
