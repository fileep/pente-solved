"""kres.py "K10 J11 H10 L8" DIR [TOTAL=1800] [--par P] [--tt GB] [--seed FILES] [--skip M1,M2] [--again] : proves one White-to-move position for a
certificate hole (18 Dec 15:45, owner: use KataPente early with short tries, then longer ones). Replaces the single
fixed-time dfpn-tree runs of fixhole2.sh, pool5.sh, jhole.sh. Same result files: DIR/run.out (line 1 "root ...: proven|open"),
DIR/t-proofs.bin.
The ladder: the solver alone for 120 s; then rounds of 240, 600, 1500, 3600, 7200 s per try, each try CONTINUING the
tree of its earlier round: White's reply fixed to KataPente's top moves (2 in round 1, 3 in round 2, then 4; only moves
it rates >= 0.4) and the solver alone. If KataPente gives White < 0.1 everywhere, one 240 s round only: the caller then
goes to the ancestors. A proven try is joined by a short run of the position itself seeded with its proofs.
Nothing here is trusted: the certificate writer replays the proofs and Lean checks the file. Log: kres.log."""
import concurrent.futures as cf, os, re, subprocess, sys, time
sys.dont_write_bytecode = True
REPO = "C:/Users/Filip/Documents/Pente Solver"; H = REPO + "/data/lab-bin/hyg1-labels.exe"
a = sys.argv[1:]; AGAIN = "--again" in a; a = [x for x in a if x != "--again"]; opt = {"--par": "1", "--tt": "2", "--seed": "", "--skip": ""}
for k in list(opt):
    if k in a: i = a.index(k); opt[k] = a[i + 1]; del a[i:i + 2]
root = a[0].replace(",", " ").split(); D = a[1].rstrip("/"); TOTAL = float(a[2]) if len(a) > 2 else 1800
PAR = int(opt["--par"]); t0 = time.time(); name = " ".join(root)
def log(s): open("kres.log", "a").write(f"{time.strftime('%m-%d %H:%M:%S')} {name}: {s}\n")
def status(d):
    try: l = open(d + "/run.out", encoding="utf-8", errors="replace").readline()
    except OSError: return ""
    m = re.search(r"\): (proven|disproved|disproven|open) \(pn (\d+)", l); return (m.group(1), int(m.group(2))) if m else ""
def run(ms, d, secs, seed="", fresh=False, extra=()):
    os.makedirs(d, exist_ok=True); lock = d + "/t.txt.lock"
    if os.path.exists(lock): os.remove(lock)  # a try of a killed kres.py; one kres.py per DIR
    # 19 Dec 19:45: 1 GB table for the 120 s tries (five to seven of these solves run at once; a round of 240 s or more, or big seeds: --tt, 2 GB)
    big = sum(os.path.getsize(x) for x in seed.split(",") if x and os.path.exists(x)) > 150_000_000
    tt = "1" if secs <= 120 and not big and float(opt["--tt"]) > 1 else opt["--tt"]
    c = [H, "dfpn-tree", "--root", " ".join(ms), "--tree", d + "/t.txt", "--out", d + "/t.js", "--free", "--seconds", str(int(secs)),
         "--proofs-every", "3600", "--tt-gb", tt, "--threads", "1", "--replay-probe", "20000", "--pass-replay-probe", "20000",
         "--replay-budget", "100000", "--twin-replay"]
    if os.path.exists(d + "/t.txt"): c.append("--overwrite" if fresh else "--resume")
    if seed: c += ["--seed-proofs", seed]
    c += extra
    with open(d + "/run.out", "w") as o, open(d + "/run.err", "w") as e:
        subprocess.run(c, stdin=subprocess.DEVNULL, stdout=o, stderr=e, creationflags=0x40 | 0x08000000)
    return status(d)
def kata():
    """[(move, share of the visits, White's winrate)], best first; [] when KataPente does not answer."""
    try:
        sys.path.insert(0, REPO + "/tools"); import kata_oracle as K
        g = K.Gtp()
        try:
            g._send("boardsize 19"); g._response(90); g._send("clear_board"); g._response(60)
            for i, m in enumerate(root):
                g._send(f"play {'BW'[i % 2]} {m}")
                if not g._response(60)[0].startswith("="): return []
            mv, _ = g.analyze("B", 1500, 5, 8)
        finally: g.p.kill()
        n = sum(v for _, v, _ in mv) or 1; return [(m, v / n, w) for m, v, w in mv if m != "pass"]
    except Exception as e: log(f"KataPente failed: {e!r}"); return []
def finish(win, d):
    # every candidate at once (the default opens 3 of 24): the proven move may be far down the solver's own order
    r = run(root, D, 120, d + "/t-proofs.bin", fresh=True, extra=["--or-start", "400", "--or-cands", "400"])
    log(f"{win} proven; joined: {r and r[0]}; {time.time() - t0:.0f} s in all"); return r and r[0] == "proven"
def slim():
    """At the end: the tries' proofs files go when the position is joined (its own file holds them), and the seeds' records
    are taken out of its file (engine's proofs-diff; 18 Dec 18:10: S13's 39 holes were 1.2 GB each for 2 MB of new proofs).
    Every reader loads the seed files too (pool5.sh, fixhole2.sh: the class's files F come after the re-solves)."""
    import glob
    f = D + "/t-proofs.bin"; z = status(D)
    if not os.path.exists(f): return
    if z and z[0] == "proven":
        for x in glob.glob(D + "/plain/t-proofs.bin") + glob.glob(D + "/k-*/t-proofs.bin"): os.remove(x)
    seeds = [x for x in opt["--seed"].split(",") if x]
    if seeds and os.path.getsize(f) > 50_000_000:
        p = subprocess.run([H, "proofs-diff", "--in", f, "--base", ",".join(seeds), "--out", D + "/t-slim.bin"], stdin=subprocess.DEVNULL, capture_output=True, text=True, creationflags=0x40 | 0x08000000)
        if p.returncode == 0 and os.path.exists(D + "/t-slim.bin"): os.replace(D + "/t-slim.bin", f); open(D + "/slim.txt", "w").write(f"records of {opt['--seed']} taken out: load that file too\n{p.stdout}{p.stderr}")
        else: log("proofs-diff failed, file left whole: " + (p.stderr or p.stdout)[-160:])
# 19 Dec 22:25: --again: a position that an earlier kres.py left open is tried for TOTAL more seconds (its trees go on); without it, it stays open
if os.path.exists(D + "/t-proofs.bin") and status(D) and not (AGAIN and status(D)[0] == "open"): sys.exit(0)
import atexit; atexit.register(slim)
os.makedirs(D, exist_ok=True); plain = D + "/plain"; left = lambda: TOTAL - (time.time() - t0)
if len(root) % 2: run(root, D, TOTAL, opt["--seed"]); sys.exit(0)  # Black to move: no choice of White's to hint
r = run(root, plain, min(120, TOTAL), opt["--seed"])
if r and r[0] == "proven" and finish("solver alone (120 s)", plain): sys.exit(0)
if r and r[0].startswith("dispro"): TOTAL = 0
mv = kata() if TOTAL else []; lost = bool(mv) and max(w for _, _, w in mv) < 0.1
good = [m for m, v, w in mv if w >= 0.4 and v >= 0.02 and m not in opt["--skip"].split(",")] if not lost else [m for m, _, _ in mv[:1]]
log("KataPente " + (" ".join(f"{m}:{v:.0%}:{w:.2f}" for m, v, w in mv[:5]) or "-") + (" (lost for White)" if lost else ""))
won = None; over = []
for k, (secs, width) in enumerate([(240, 2), (600, 3), (1500, 4), (3600, 4), (7200, 5)]):
    tries = [(m, D + "/k-" + m) for m in good[:width]] + ([("solver alone", plain)] if k or not good else [])
    if left() < 30 or (lost and k): break
    with cf.ThreadPoolExecutor(PAR) as ex:
        def one(t):
            m, d = t
            if over or left() < 30: return
            s = status(d)
            if s and s[0].startswith("dispro"): return
            z = run(root + [m] if d != plain else root, d, min(secs, max(30, left())), opt["--seed"] if not os.path.exists(d + "/t.txt") else "")
            log(f"round {k + 1} {m} {secs} s: {z and z[0]} pn {z and z[1]}"); ok = bool(z) and z[0] == "proven"; over.extend([1] if ok else []); return t if ok else None
        fs = [ex.submit(one, t) for t in tries]
        for f in cf.as_completed(fs):
            if f.result() and not won:
                won = f.result()
                for m, d in tries:  # stop the other tries of this round
                    if d != won[1] and os.path.exists(d + "/t.txt.lock"): open(d + "/t.txt.stop", "w").close()
    if won: finish(*won); break
if not won:
    run(root, D, 5, plain + "/t-proofs.bin" if os.path.exists(plain + "/t-proofs.bin") else "", fresh=True)
    log(f"open after {time.time() - t0:.0f} s")
