"""long/big/big.py : 21 Dec 09:00, second version (owner 08:47: "maximize the reduction in the time given, so it's probably best to target the low hanging fruit"; first version:
big-1221.py). Solves files anew from their roots, writes each from that proof alone, counts its longest win, checks it ALONE in Lean (lc4). A better file goes to swap/CLASS/ and
a line of final/swap.tsv; the class folders are never touched. final.sh (swap.py) puts the swapped files into the list of the one run, which checks everything again.
Order: always the try with the most megabytes expected per second (rate()): a fresh file has 1.0 to 1.5 MB, so size - 1.25 MB is what a try can save.
  measured 08:55: files made from the old farm proofs shrink to 1.0-1.5 MB in 1-2 minutes; files made fresh (long/big/fresh.txt) hardly shrink, so they come last
  try 0: 240 s of solving; 1: 900 s more (kres --again) or other candidates. The hard ones: long/big/hard.py. Longest wins >= 69 come first (try 0), >= 71 also for try 1.
  taken: no holes, Lean ACCEPTED with the same root and nothing assumed, and (at most 0.87 x the size, longest win not above max(old, 65)) or (longest win lower, size at most 1.1 x + 0.3 MB).
Workers: long/big/workers; end: long/big/until (both read all the time; in the last 40 minutes only try 0, in the last 6 nothing new).
At the end final/HOLD goes and final.sh starts the one run. Stop: long/big/STOP. Log big.log, results results.tsv, tries tried2.txt. Safe to start again."""
import glob, hashlib, json, os, re, subprocess, sys, threading, time
sys.dont_write_bytecode = True; LOW = 0x40 | 0x08000000; H = os.path.abspath("../../lab-bin/hyg1-labels.exe"); PG = os.path.abspath("bin/pg.exe"); LC = os.path.abspath("bin/lc4.exe"); TOOL = "../../../docs/paper/tools/longlines.js"; B = "long/big/"
B1 = "--free --passes --repair-total 2000000000 --repair-gb 2 --hint-first --vcf-nodes 5000 --no-forced --no-check --seed-moves --threads 1".split()
L = "ABCDEFGHJKLMNOPQRST"; nm = lambda c: "pass" if c < 0 else L[c % 19] + str(19 - c // 19); lk = threading.RLock(); procs = set()
MINLONG = 67; MINMB = 1.6; hard = threading.Semaphore(2); import shutil
def end():
    """long/big/until: the time (YYYY-MM-DD HH:MM) at which everything stops; no new try in the last 40 minutes"""
    try: return time.mktime(time.strptime(open(B + "until").read().strip(), "%Y-%m-%d %H:%M"))
    except (OSError, ValueError): return 4e9
def put(p, s):
    with lk: open(p, "a", encoding="utf-8", newline="\n").write(s + "\n")
def log(s): put(B + "big.log", time.strftime("%m-%d %H:%M:%S ") + s)
def over(): return os.path.exists(B + "STOP") or time.time() > end()
def call(c, out=None, err=None, t=3600):
    if over(): return -8
    with open(out or os.devnull, "w") as o, open(err or os.devnull, "w") as e:
        p = subprocess.Popen(c, stdin=subprocess.DEVNULL, stdout=o, stderr=e, creationflags=LOW); t1 = time.time()
        with lk: procs.add(p)
        while p.poll() is None:
            if time.time() - t1 > t or over(): subprocess.run(["taskkill", "/T", "/F", "/PID", str(p.pid)], capture_output=True, creationflags=0x08000000); p.wait(); break
            time.sleep(1)
        with lk: procs.discard(p)
    return p.returncode
def lst(p): return [l.strip() for l in open(p, encoding="utf-8") if l.strip()] if os.path.exists(p) else []
def proven(d):
    try: return "): proven" in open(d + "/run.out", encoding="utf-8", errors="replace").readline() and os.path.getsize(d + "/t-proofs.bin") > 0
    except OSError: return False
ACC = re.compile(r"ACCEPTED (\S+) \[([-\d, ]+)\] \d+ anchors, assumes (\d+), (\d+) bytes")
F = {}   # file -> dict(root, size, n (longest win, 0 = not counted), level)
for c in sorted(os.listdir("done2")):
    cd = "classes/N12new" if c == "N12" else f"classes/{c}"   # the new N12 (White's M8; Lean 09:29)
    keep = set(lst(cd + "/lean.lst"))
    for l in open(cd + "/lean.txt", encoding="utf-8", errors="replace"):
        m = ACC.match(l)
        if m and m[1] in keep and not re.search(r"/top\d", m[1]): F[m[1]] = dict(c=c, br=m[2], root=[nm(int(x)) for x in m[2].split(",")], size=int(m[4]), n=0, level=0, best=None, asm=int(m[3]))
for l in lst(B + "tried.txt"):   # first version: its try 0 was 900 s
    f, k = l.split()
    if f in F: F[f]["level"] = 2
for l in lst(B + "tried2.txt"):
    f, k = l.split()
    if f in F: F[f]["level"] = max(F[f]["level"], int(k) + 1)
for l in lst("final/swap.tsv"):
    x = l.split("\t")
    if x[0] in F: F[x[0]].update(size=int(x[3]), n=int(x[4]), best=x[1], level=9)
seen = {}
def counts():
    for p in glob.glob("long/*.json") + glob.glob(B + "count/*.json"):
        t = os.path.getmtime(p)
        if seen.get(p) == t: continue
        try: per = json.load(open(p, encoding="utf-8"))["per"]
        except (ValueError, KeyError, OSError): continue
        seen[p] = t
        for k, v in per.items():
            f = k.replace("\\", "/").split("cert-queue/")[-1]
            if f in F and not F[f]["best"]: F[f]["n"] = v
    for l in lst("final/swap.tsv"):   # files that long/graft/trim.py has replaced meanwhile
        x = l.split("\t")
        if x[0] in F: F[x[0]].update(size=int(x[3]), n=int(x[4]), best=x[1], level=9)
def longest(o, d):
    open(d + "/n.lst", "w").write(o + "\n")
    if call(["node", TOOL, d + "/n.json", "@" + d + "/n.lst"], d + "/n.out", d + "/n.err"): return 999
    try: return max(json.load(open(d + "/n.json", encoding="utf-8"))["per"].values())
    except (ValueError, KeyError, OSError): return 999
def ram():
    try: return int(subprocess.run(["powershell", "-NoProfile", "-Command", "[int]((Get-CimInstance Win32_OperatingSystem).FreePhysicalMemory/1MB)"], stdin=subprocess.DEVNULL, capture_output=True, text=True, creationflags=0x08000000).stdout)
    except ValueError: return 0
sha = lambda p: hashlib.sha256(open(p, "rb").read()).hexdigest()
def solve(ms, d, k, big=True):   # 21 Dec 10:00: 202 files fell within 120 s, only 10 of the next 50 in 240 s: files under 8 MB stop at 120 s
    q = "240" if big else "120"
    e = f"{d}/{k}"; even = len(ms) % 2 == 0; os.makedirs(e, exist_ok=True); name = " ".join(ms)
    if k == 2:
        with hard: call([sys.executable, "-I", B + "unst2.py", name, e, "2400", "--par", "3"] if even else [sys.executable, "-I", B + "unst2.py", name, e, "2400", d + "/1/t.txt", "--par", "3"], err=d + "/unst.err", t=3000)
        return e if proven(e) else None
    if even:
        call([sys.executable, "-I", "kres.py", name, d + "/0", q if k == 0 else "900", "--tt", "1"] + (["--again"] if k and os.path.exists(d + "/0/run.out") else []), err=d + "/kres.err", t=600 if k == 0 else 1500)
        return d + "/0" if proven(d + "/0") else None
    x, y, sec = (("24", "40", q), ("12", "24", "900"))[k]
    call([H, "dfpn-tree", "--root", name, "--tree", e + "/t.txt", "--out", e + "/t.js", "--free", "--seconds", sec, "--proofs-every", "3600", "--tt-gb", "1", "--threads", "1", "--replay-probe", "20000",
          "--pass-replay-probe", "20000", "--replay-budget", "100000", "--twin-replay", "--or-start", x, "--or-cands", y, "--overwrite"], e + "/run.out", e + "/run.err", 2400)
    return e if proven(e) else None
def tidy(d, all_):
    """the proofs of a finished try go (100 MB and more each); the trees of an open one stay for the next try"""
    if all_: shutil.rmtree(d, ignore_errors=True); return
    for p in glob.glob(d + "/**/*.bin", recursive=True) + glob.glob(d + "/**/c.pcrt*", recursive=True):
        try: os.remove(p)
        except OSError: pass
def one(f, k):
    x = F[f]; name = f"{x['c']}-" + "-".join(f.split("/")[2:])[:-5]; d = B + "w/" + name; os.makedirs(d, exist_ok=True); t = time.time(); a = x["size"] / 1e6
    if not x["n"]: x["n"] = longest(f, d)
    say = lambda s: log(f"{f} try {k}: {s}, {time.time() - t:.0f} s")
    e = solve(x["root"], d, k, x["size"] >= 8e6)
    if over(): return False
    if not e: say(f"open ({a:.1f} MB, longest win {x['n']})"); return True
    o = f"{e}/c.pcrt"; call([PG, "certify", *B1, "--root", ",".join(x["root"]), "--proofs", e + "/t-proofs.bin", "--out", o], e + "/c.out", e + "/c.err", 2400)
    if over(): return False
    if not os.path.exists(o) or not os.path.exists(o + ".holes") or os.path.getsize(o + ".holes"): say("holes or too long to write"); return True
    n = longest(o, e); b = os.path.getsize(o) / 1e6; ok = (n < x["n"] and x["n"] >= MINLONG and b <= 1.1 * a + 0.3) or (b <= 0.87 * a and n <= max(x["n"], 65))
    if n == 999 or not ok: say(f"{a:.1f} -> {b:.1f} MB, longest win {x['n']} -> {n}: stays"); return not over()
    h = sha(o); q = f"swap/{x['c']}/{'-'.join(f.split('/')[2:])[:-5]}.{k}.pcrt"; os.makedirs(os.path.dirname(q), exist_ok=True); os.replace(o, q); open(e + "/l.lst", "w", newline="\n").write(q + "\n")
    call([LC, "--lanes", "1", "@" + e + "/l.lst"], e + "/lean.txt", e + "/lean.err", 5400); m = next((ACC.match(l) for l in lst(e + "/lean.txt") if ACC.match(l)), None)
    if not m or m[1] != q or m[2] != x["br"] or m[3] != "0" or sha(q) != h:
        if not over(): say("LEAN DID NOT ACCEPT the new file: " + " ".join(lst(e + "/lean.txt"))[:200]); put("attention.log", time.strftime("%m-%d %H:%M:%S ") + f"big.py: Lean did not accept {q} (not used)")
        return not over()
    with lk:
        if x["best"]: say("replaced by another program meanwhile: stays"); return True
        put(B + "lean.txt", m.string); put("final/swap.tsv", "\t".join([f, q, h, str(os.path.getsize(q)), str(n)])); put(B + "results.tsv", "\t".join(map(str, [time.strftime("%m-%d %H:%M"), f, k, round(a, 2), x["n"], round(b, 2), n])))
        say(f"{a:.1f} -> {b:.1f} MB, longest win {x['n']} -> {n}: TAKEN"); x.update(size=os.path.getsize(q), n=n, best=q)
    return True
busy = set()
def bring():
    for p in sorted(glob.glob("classes/[A-T]*s/lean.lst")):
        c = p.replace("\\", "/").split("/")[1][:-1]
        for g in lst(p):
            f = g.replace(f"classes/{c}s/", f"classes/{c}/")
            if f == g or f not in F or F[f]["best"] or over(): continue
            with lk:
                if f in busy: continue
                busy.add(f)
            x = F[f]; d = f"{B}w/{c}-" + "-".join(f.split("/")[2:])[:-5] + "/s"; os.makedirs(d, exist_ok=True); q = f"swap/{c}/{'-'.join(f.split('/')[2:])[:-5]}.s.pcrt"; os.makedirs(os.path.dirname(q), exist_ok=True)
            open(q, "wb").write(open(g, "rb").read()); h = sha(q); n = longest(q, d); open(d + "/l.lst", "w", newline="\n").write(q + "\n"); call([LC, "--lanes", "1", "@" + d + "/l.lst"], d + "/lean.txt", d + "/lean.err", 5400)
            m = next((ACC.match(l) for l in lst(d + "/lean.txt") if ACC.match(l)), None)
            if m and m[1] == q and m[2] == x["br"] and m[3] == "0" and sha(q) == h and n < 900:
                with lk: put(B + "lean.txt", m.string); put("final/swap.tsv", "\t".join([f, q, h, str(os.path.getsize(q)), str(n)])); put(B + "results.tsv", "\t".join(map(str, [time.strftime("%m-%d %H:%M"), f, "s", round(x["size"] / 1e6, 2), x["n"], round(os.path.getsize(q) / 1e6, 2), n]))); log(f"{f}: {x['size'] / 1e6:.1f} -> {os.path.getsize(q) / 1e6:.1f} MB, longest win {x['n'] or '?'} -> {n}: TAKEN (made before)"); x.update(size=os.path.getsize(q), n=n, best=q)
            else: log(f"{f}: the file made before ({g}) was not accepted: " + " ".join(lst(d + "/lean.txt"))[:150])
            with lk: busy.discard(f)
FRESH = set(lst(B + "fresh.txt")) | set(f for f in F if f.startswith("classes/N12new/"))
def near(r):
    """distance of the last move from the nearest other stone (fit.py, 21 Dec 11:50: 3 or more: 95% of 510 files shrink; 1 or 2: under 3 MB 88%, 3-5 MB 85%, larger 8-24%)"""
    if r[-1] == "pass": return 9
    xy = lambda m: (L.index(m[0]), int(m[1:])); a = xy(r[-1]); return min(max(abs(a[0] - q[0]), abs(a[1] - q[1])) for q in map(xy, (m for m in r[:-1] if m != "pass")))
def rate(f, x):
    """megabytes expected per second of one worker"""
    a = x["size"] / 1e6; d = near(x["root"]); v = (a - 1.25) / 85 if a < 5 else 0.05 if a < 16 else 0.2
    v *= 1 if d > 4 else 0.45 if d > 2 else 0.5 if a < 3 else 0.2 if a < 5 else 0.15 if a < 8 else 0.08   # 12:50, 1100 files: far 96%, middle 63%, near 88 / 31 / 24 / 22%
    return v * (0.15 if f in FRESH else 1) * (1 if x["level"] == 0 else 0.1)
def pick(i):
    late = time.time() > end() - 2400; H = set(l.split("|")[2].strip() for l in lst(B + "hard.txt") if l.count("|") == 2)
    with lk:
        Q = [((x["n"] if 900 > x["n"] >= 69 + 2 * x["level"] else 0) - 5 * x["level"], rate(f, x), f) for f, x in F.items() if x["level"] < (1 if late else 2) and f not in busy and f not in H and (x["size"] >= MINMB * 1e6 or 900 > x["n"] >= 69)]
        if Q: f = max(Q)[2]; busy.add(f); return f
def worker(i):
    while not over():
        try: w = int(open(B + "workers").read())
        except ValueError: w = 0
        if i >= w or time.time() > end() - 360 or ram() < 5: time.sleep(20); continue
        f = pick(i)
        if not f: time.sleep(60); continue
        k = F[f]["level"]
        try:
            if one(f, k):
                put(B + "tried2.txt", f"{f} {k}"); F[f]["level"] = 9 if F[f]["best"] else k + 1; x = F[f]; tidy(B + "w/" + f"{x['c']}-" + "-".join(f.split("/")[2:])[:-5], F[f]["best"])
        except Exception as e: log(f"{f} try {k}: error {e!r}"); F[f]["level"] = k + 1
        with lk: busy.discard(f)
if __name__ == "__main__":
    if "--list" in sys.argv:
        counts(); print(len(F), "files", sum(x["n"] > 0 for x in F.values()), "counted;", sum(x["n"] >= MINLONG for x in F.values()), "with a win at", MINLONG, "or later;", sum(x["size"] >= MINMB * 1e6 for x in F.values()), "of", MINMB, "MB or more"); Q = sorted(((rate(f, x), f, x["size"]) for f, x in F.items() if x["level"] < 2 and x["size"] >= MINMB * 1e6), reverse=True); print(len(Q), "to try"); [print("%.4f MB/s %s %.1f MB" % (r, f, z / 1e6), "try", F[f]["level"]) for r, f, z in Q[:3] + Q[300:302] + Q[1000:1002] + Q[3000:3002] + Q[-2:]]; sys.exit()
    counts(); log(f"started: {len(F)} files, {sum(x['size'] >= MINMB * 1e6 and x['level'] == 0 for x in F.values())} of {MINMB} MB or more not tried yet"); W = [threading.Thread(target=worker, args=(i,), daemon=True) for i in range(18)]; [w.start() for w in W]
    while not over():
        time.sleep(30); open(B + "alive", "w").close(); counts()
        if time.time() > end() - 360 and not busy: break
    time.sleep(10); log("ended")
    if time.time() > end() - 400 and not os.path.exists(B + "STOP") and os.path.exists("final/HOLD"): os.remove("final/HOLD"); log("final/HOLD removed")   # only at the end of the time, never after a STOP (08:51: a STOP file taken away too soon)
