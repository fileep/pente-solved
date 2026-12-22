"""long/graft/trim.py [--only FILE..] : 21 Dec 14:10. Shorter longest wins without solving whole files anew. graft.js finds the few positions that every late win of a file runs through; each is solved
anew (kres.py), written, counted, and put into the file in place of the old branch; then again, until no win comes after move TARGET (long/graft/target) or nothing helps. The finished file is
counted (longlines.js) and checked ALONE in Lean (same root, nothing assumed) before it gets a line in final/swap.tsv, like the files of long/big/big.py (whose functions this uses).
Files big.py has not tried yet are left to it. Processes: long/graft/workers. Ends with long/big/until. Log long/graft/trim.log. Safe to start again (solved positions are kept in long/graft/c/)."""
import sys; sys.dont_write_bytecode = True; sys.path.insert(0, "long/big")
import hashlib, json, os, shutil, threading, time, big
from big import F, call, lst, put, longest, sha, over, end, ACC, PG, B1, LC, proven, FRESH
G = "long/graft/"; JS = G + "graft.js"; lk = threading.RLock(); running = 0; busy = set(); done = {}
import glob, subprocess
def lc_running(d):
    o = subprocess.run(["powershell", "-NoProfile", "-Command", "(Get-CimInstance Win32_Process -Filter \"Name='lc4.exe'\").CommandLine"], capture_output=True, text=True, creationflags=0x08000000).stdout
    return ("@" + d + "/l.lst") in o
def num(p, d):
    try: return int(open(p).read())
    except (OSError, ValueError): return d
def log(s): put(G + "trim.log", time.strftime("%m-%d %H:%M:%S ") + s)
class cpu:   # at most long/graft/workers processes at once
    def __enter__(self):
        global running
        while True:
            with lk:
                if running < num(G + "workers", 6): running += 1; return
            time.sleep(0.5)
    def __exit__(self, *a):
        global running
        with lk: running -= 1
def js(d, *a):
    o = f"{d}/js-{threading.get_ident()}.txt"
    with cpu():
        if call(["node", "--max-old-space-size=6000", JS, *map(str, a)], o, o + ".err", 900): return None
    return open(o, encoding="utf-8").read()
sol = {}; sl = threading.Lock()
def cut(ms, sec):
    """solves one position (White to move) anew -> (file, its longest win) or None; kept in long/graft/c/"""
    k = hashlib.sha1(ms.encode()).hexdigest()[:16]; d = G + "c/" + k; sec = max(sec, num(d + "/more", 0))
    with sl: m = sol.setdefault(k, threading.Lock())
    with m:
        if os.path.exists(d + "/more") and os.path.exists(d + "/res") and open(d + "/res").read().startswith("999"): os.remove(d + "/res")   # long/graft/c/K/more: try once more with that many seconds
        if os.path.exists(d + "/res"): x = open(d + "/res").read().split(); return (d + "/c.pcrt", int(x[0])) if int(x[0]) < 900 else None
        os.makedirs(d, exist_ok=True); open(d + "/moves", "w").write(ms); t = time.time()
        with cpu(): call([sys.executable, "-I", "kres.py", ms, d + "/0", str(int(sec)), "--tt", "1"], err=d + "/err", t=sec * 3 + 120)
        n = 999
        if over(): return None
        if proven(d + "/0"):
            with cpu(): call([PG, "certify", *B1, "--root", ",".join(ms.split()), "--proofs", d + "/0/t-proofs.bin", "--out", d + "/c.pcrt"], d + "/c.out", d + "/c.err", 1200)
            if os.path.exists(d + "/c.pcrt.holes") and not os.path.getsize(d + "/c.pcrt.holes") and os.path.exists(d + "/c.pcrt"): n = longest(d + "/c.pcrt", d)
        if over(): return None
        shutil.rmtree(d + "/0", ignore_errors=True)
        if os.path.exists(d + "/more"): os.rename(d + "/more", d + "/more.done")
        open(d + "/res", "w").write(f"{n} {time.time() - t:.0f}\n"); return (d + "/c.pcrt", n) if n < 900 else None
def trim(f):
    x = F[f]; T0 = num(G + "target", 65); b = x["best"] or f; n0 = x["n"]; s0 = x["size"]; name = f"{x['c']}-" + "-".join(f.split("/")[2:])[:-5]; d = G + "w/" + name; os.makedirs(d, exist_ok=True); cur = b; t = time.time(); T = T0; depth = T - 33; gone = set(); R = len(x["root"]); n = n0; tried = 0; used = 0
    for rnd in range(20):
        if over() or time.time() > end() - 1500 or time.time() - t > 5400: break
        r = js(d, "plan", cur, T)
        if not r: log(f"{f}: the plan failed"); break
        L = r.strip().split("\n"); n = int(L[0].split()[2].rstrip(";")); lv = {int(y.split()[0]): int(y.split()[4]) for y in L[1:]}
        if n <= T: break
        opt = {p: w for p, w in lv.items() if w and R + 2 <= p <= depth}
        opt = {p: w for p, w in opt.items() if (p, T) not in gone}
        if not opt: break
        m = min(opt.values())
        if m > 14 and T < n - 2: T += 2; depth = T - 33; continue
        if not [p for p in opt if opt[p] <= max(4, 2 * m)] and not [p for p in opt if opt[p] <= 16]: break
        ok = [p for p in opt if opt[p] <= max(4, 2 * m)] or [p for p in opt if opt[p] <= 16]   # 14:45: after the few cuts right under the root failed, the levels with up to 16 cuts
        if not ok: break
        q = max(ok); gone.add((q, T)); r = js(d, "plan", cur, T, q)   # 14:06: the fewest cuts were often right under the root (as hard as the whole file)
        if not r: break
        C = [c for c in json.loads(r)["cuts"] if "pass" not in c["moves"]][:24]; res = {}
        th = [threading.Thread(target=lambda c=c: res.__setitem__(c["moves"], cut(c["moves"], num(G + "seconds", 120) * (1 if c["ply"] >= 16 else 2.5)))) for c in C]; [y.start() for y in th]; [y.join() for y in th]; tried += len(C)
        good = [(c, res[c["moves"]]) for c in C if res.get(c["moves"]) and res[c["moves"]][1] < c["v"]]
        if good:
            o = f"{d}/g{rnd}.pcrt"; a = js(d, "apply", cur, o, *[g[1][0] for g in good])
            if not a: log(f"{f}: a branch could not be put in: " + " ".join(lst(f"{d}/js-{threading.get_ident()}.txt.err"))[:160]); break
            if cur != b: os.remove(cur)
            cur = o; used += len(good)
        if len(good) < len(json.loads(r)["cuts"]) or any(g[1][1] > T for g in good): gone.update((p, T) for p in range(q - 5, q))   # the next try starts higher up (21 Dec 14:00: at move 40 a fresh solve kept the late win in 7 of 9)
    if over(): return False
    return finish(f, x, d, b, cur, n0, s0, t, "g", f"{used} of {tried} positions used")
def finish(f, x, d, b, cur, n0, s0, t, kind, what):
    say = lambda s: log(f"{f}: {s}; {what}, {time.time() - t:.0f} s")
    if cur == b: say(f"longest win {n0}: nothing helped"); return True
    with cpu(): n = longest(cur, d)
    s = os.path.getsize(cur)
    if (kind == "g" and not ((n < n0 and s <= 1.1 * s0 + 5e5) or (n <= n0 and s <= 0.93 * s0))) or (kind == "m" and (n > max(n0, 65) or s > 0.93 * s0)): say(f"longest win {n0} -> {n}, {s0 / 1e6:.1f} -> {s / 1e6:.1f} MB: stays"); return True
    h = sha(cur); k = 0; stem = f"swap/{x['c']}/{'-'.join(f.split('/')[2:])[:-5]}"; m = None
    same = [p for p in sorted(glob.glob(f"{stem}.{kind}*.pcrt")) if os.path.getsize(p) == s and sha(p) == h]   # made the same way before a restart: its Lean run may have gone on
    if same:
        q = same[0].replace("\\", "/"); os.remove(cur)
        while lc_running(d): time.sleep(30)
        m = next((ACC.match(l) for l in lst(d + "/lean.txt") if ACC.match(l)), None)
        if m and m[1] == q: log(f"{f}: Lean's run from before the restart is used")
        else: m = None
    else:
        while os.path.exists(q := f"{stem}.{kind}{k}.pcrt"): k += 1
        os.makedirs(os.path.dirname(q), exist_ok=True); os.replace(cur, q)
    if not m:
        open(d + "/l.lst", "w", newline="\n").write(q + "\n")
        with cpu(): call([LC, "--lanes", "1", "@" + d + "/l.lst"], d + "/lean.txt", d + "/lean.err", 5400)
        m = next((ACC.match(l) for l in lst(d + "/lean.txt") if ACC.match(l)), None)
    if not m or m[1] != q or m[2] != x["br"] or m[3] != "0" or sha(q) != h:
        if over(): return False
        say("LEAN DID NOT ACCEPT the trimmed file: " + " ".join(lst(d + "/lean.txt"))[:200]); put("attention.log", time.strftime("%m-%d %H:%M:%S ") + f"trim.py: Lean did not accept {q} (not used)"); return True
    with lk:
        if x["best"] and x["best"] != b and (x["n"], x["size"]) <= (n, s): say(f"something better came meanwhile ({x['best']}): stays"); return True   # 18:40: a shrink of 17:10 had overwritten a better line
    with lk: put(big.B + "lean.txt", m.string); put("final/swap.tsv", "\t".join([f, q, h, str(s), str(n)])); put(big.B + "results.tsv", "\t".join(map(str, [time.strftime("%m-%d %H:%M"), f, kind, round(s0 / 1e6, 2), n0, round(s / 1e6, 2), n])))
    say(f"longest win {n0} -> {n}, {s0 / 1e6:.1f} -> {s / 1e6:.1f} MB: TAKEN"); x.update(size=s, n=n, best=q); shutil.rmtree(d, ignore_errors=True); return True
SMALL = num(G + "minnode", 600000)
def shrink(f):
    """the heavy branches of a file (graft.js tree: bytes that only this branch needs), from the top: solved anew within `seconds` and at most 0.7 of its bytes -> goes in; still open -> the heavy branches below it"""
    x = F[f]; b = x["best"] or f; n0 = x["n"]; s0 = x["size"]; name = f"{x['c']}-" + "-".join(f.split("/")[2:])[:-5]; d = G + "w/" + name; os.makedirs(d, exist_ok=True); t = time.time(); mn = max(SMALL, int(0.025 * s0)); R = len(x["root"]); sec = num(G + "seconds", 120)
    r = js(d, "tree", b, mn)
    if not r: log(f"{f}: the tree failed"); return True
    T = json.loads(r); kids = {}; got = []; tried = [0]; lim = max(n0, 65)
    ids = {y["id"] for y in T}; [kids.setdefault(y["up"], []).append(y) for y in T]
    def go(y):
        if over() or time.time() > end() - 1500: return
        if y["ply"] > R and "pass" not in y["moves"]:
            tried[0] += 1; c = cut(y["moves"], sec)
            if c:
                z = os.path.getsize(c[0])
                if c[1] <= lim and z <= 0.7 * y["ret"]: got.append((c[0], y["ret"] - z)); return
                if z > 0.7 * y["ret"]: return   # solved anew it is no smaller: nothing to gain below either
        th = [threading.Thread(target=go, args=(k,)) for k in kids.get(y["id"], [])]; [q.start() for q in th]; [q.join() for q in th]
    top = [y for y in T if y["up"] not in ids]; th = [threading.Thread(target=go, args=(k,)) for k in top]; [q.start() for q in th]; [q.join() for q in th]
    if over(): return False
    if sum(g[1] for g in got) < 0.07 * s0 or not got: log(f"{f}: {s0 / 1e6:.1f} MB: no smaller branches ({len(got)} of {tried[0]} positions, {sum(g[1] for g in got) / 1e6:.2f} MB), {time.time() - t:.0f} s"); return True
    o = f"{d}/m.pcrt"; a = js(d, "apply", b, o, *[g[0] for g in got])
    if not a: log(f"{f}: a branch could not be put in: " + " ".join(lst(f"{d}/js-{threading.get_ident()}.txt.err"))[:160]); return True
    return finish(f, x, d, b, o, n0, s0, t, "m", f"{len(got)} of {tried[0]} branches new")
ONLY = sys.argv[sys.argv.index("--only") + 1:] if "--only" in sys.argv else None
def ready(f, x):
    if x["asm"] or f in busy or done.get(f, 99) <= num(G + "target", 65) or not num(G + "target", 65) < x["n"] < 900: return False
    return f in ONLY if ONLY else bool(x["best"] or x["level"] or f in FRESH)
sdone = set()
def ready2(f, x):
    """for shrink(): big.py could not solve it whole (or made nothing better), or its file is still large although new"""
    if x["asm"] or f in busy or f in sdone or not 0 < x["n"] < 900 or x["size"] < 2.2e6: return False
    return f in ONLY if ONLY else bool(x["best"] or x["level"] or f in FRESH)
def worker(i):
    while not over() and time.time() < end() - 1800:
        with lk:
            Q = [(x["n"], -x["size"], f) for f, x in F.items() if ready(f, x)]
            f = max(Q)[2] if Q else None
            job = trim
            if not f:
                Q = [(x["size"] * (0.4 if f in FRESH or x["best"] else 1), f) for f, x in F.items() if ready2(f, x)]; f = max(Q)[1] if Q else None; job = shrink
            if f: busy.add(f)
        if not f:
            if ONLY: return
            time.sleep(60); continue
        T = num(G + "target", 65)
        try:
            if job is trim:
                if trim(f): done[f] = T; put(G + "done.txt", f"{f} {T}")
            elif shrink(f): sdone.add(f); put(G + "sdone.txt", f)
        except Exception as e: log(f"{f}: error {e!r}"); done[f] = T; sdone.add(f)
        with lk: busy.discard(f)
if __name__ == "__main__":
    for l in lst(G + "done.txt"): f, k = l.split(); done[f] = min(int(k), done.get(f, 99))
    sdone |= set(lst(G + "sdone.txt")); big.counts(); log(f"started: {sum(ready(f, x) for f, x in F.items())} files with a win after move {num(G + 'target', 65)} ready"); W = [threading.Thread(target=worker, args=(i,), daemon=True) for i in range(num(G + "files", 6))]; [w.start() for w in W]
    while any(w.is_alive() for w in W):
        time.sleep(20); open(G + "alive", "w").close(); big.counts()
        for l in lst(big.B + "tried2.txt"):
            f, k = l.split()
            if f in F: F[f]["level"] = max(F[f]["level"], int(k) + 1)
    log("ended")
