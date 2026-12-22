"""order.py LIST LANES LEANTXT... : 20 Dec 07:15: prints the files of LIST in an order that gives every lane of the one run about the same work (lc4 --lanes N
gives file i to lane i mod N). The files that assume nothing come first, the slowest first, in rows of N; then the others in
their old order, so a file still comes after the files whose roots it assumes. Times, sizes and assumptions from the saved class runs (ACCEPTED lines); a
file without one counts as assuming something and keeps its old place among those at the end. Prints nothing (exit 1) unless it is a permutation of LIST."""
import re, sys
lst, n = sys.argv[1], int(sys.argv[2]); F = [l.strip() for l in open(lst, encoding="utf-8") if l.strip()]; T = {}
for p in sys.argv[3:]:
    for l in open(p, encoding="utf-8", errors="replace"):
        m = re.match(r"ACCEPTED (\S+) \[.*assumes (\d+), \d+ bytes (\d+) ms", l)
        if m: T[m[1]] = (int(m[2]), int(m[3]))
free = [f for f in F if T.get(f, (1, 0))[0] == 0]; s = set(free); rest = [f for f in F if f not in s]
free.sort(key=lambda f: -T[f][1]); out = []; t = [0] * n
for j, f in enumerate(rest): t[(len(free) + j) % n] += T.get(f, (0, 0))[1]
for i in range(0, len(free), n):  # a row of N: the slowest file to the lane with the least work so far
    r = free[i:i + n]; L = sorted(range(len(r)), key=lambda l: t[l]); row = [""] * len(r)
    for f, l in zip(r, L): row[l] = f; t[l] += T[f][1]
    out += row
out += rest
if sorted(out) != sorted(F) or len(set(out)) != len(out): sys.exit(1)
t = [0] * n
for i, f in enumerate(out): t[i % n] += T.get(f, (0, 0))[1]
print(f"longest lane {max(t) / 3.6e6:.2f} h, mean {sum(t) / n / 3.6e6:.2f} h by the class runs' times", file=sys.stderr)
sys.stdout.reconfigure(newline="\n"); print("\n".join(out))
