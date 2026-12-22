"""swap.py LIST [SWAPS=final/swap.tsv] : 21 Dec 07:45: puts the better files of long/big/big.py into the list of the one run (final.sh). A swap is used only when the new file
is there with the SHA-256 it had when Lean accepted it alone, and its old file (or the copy of it in classes/Cs, close79.sh) is in LIST exactly once. The last swap of a file counts. The
list keeps its length. Prints what it did; exit 1 and LIST unchanged when something is wrong with the list itself."""
import hashlib, os, re, sys
p = sys.argv[1]; s = sys.argv[2] if len(sys.argv) > 2 else "final/swap.tsv"; A = [l.strip() for l in open(p, encoding="utf-8") if l.strip()]
key = lambda f: re.sub(r"^classes/([A-T]\d+)s/", r"classes/\1/", f); at = {}
for i, f in enumerate(A): at.setdefault(key(f), []).append(i)
S = {}; prev = {}   # prev: every replacement a file has had (a class list made earlier may hold one)
for l in open(s, encoding="utf-8"):
    x = l.rstrip("\n").split("\t")
    if len(x) >= 4: S[x[0]] = x; prev.setdefault(x[0], []).append(x[1])
used = 0; bad = []; gone = 0; old = new = 0
for o, x in S.items():
    if o not in at:
        q = next((y for y in prev[o] if y in at), None)
        if q is None: gone += 1; continue
        if q == x[1]: used += 1; continue
        at[o] = at[q]
    if len(at[o]) != 1: bad.append(o); continue
    try: ok = os.path.getsize(x[1]) == int(x[3]) and hashlib.sha256(open(x[1], "rb").read()).hexdigest() == x[2]
    except OSError: ok = False
    if not ok: bad.append(o); continue
    i = at[o][0]; old += os.path.getsize(A[i]); new += int(x[3]); A[i] = x[1]; used += 1
if len(set(A)) != len(A): print("a file would be listed twice; list unchanged"); sys.exit(1)
open(p + ".swap", "w", encoding="utf-8", newline="\n").write("\n".join(A) + "\n"); os.replace(p + ".swap", p)
print(f"{used} files swapped, {old / 1e9:.2f} -> {new / 1e9:.2f} GB; {gone} not in the list, {len(bad)} not usable {' '.join(bad[:5])}")
