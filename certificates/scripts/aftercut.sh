# long/graft/aftercut.sh DIR MOVES BASE FILE : 21 Dec 17:40 (after79.sh for any file). Waits for unst2 in DIR, writes the position MOVES, puts it into BASE (graft.js), counts,
# checks the result ALONE in Lean (FILE's root, nothing assumed) and adds a line to final/swap.tsv only if it beats FILE's best so far (lower win, or the same and smaller). Log DIR/after.log.
cd "/c/Users/Filip/Documents/Pente Solver/data/lab-trees/cert-queue"; U=$1; M=$(echo $2 | tr ' ' ,); BASE=$3; F=$4; C=$(echo $F | cut -d/ -f2)
say(){ echo "$(date '+%m-%d %T') $*" >> $U/after.log; }; fin(){ touch $U/finished; exit; }
while ! grep -q "PROVEN after\|open after\|OPEN after" $U/unst.log 2>/dev/null; do [ -e long/big/STOP ] && { say "stopped"; fin; }; sleep 30; done
grep -q "PROVEN after" $U/unst.log || { say "open: $(tail -1 $U/unst.log)"; fin; }
B1="--free --passes --repair-total 2000000000 --repair-gb 2 --hint-first --vcf-nodes 5000 --no-forced --no-check --seed-moves --threads 1"
timeout 1800 nice -n 5 bin/pg.exe certify $B1 --root $M --proofs $U/t-proofs.bin --out $U/c.pcrt > $U/c.out 2> $U/c.err < /dev/null
[ -s $U/c.pcrt ] && [ -e $U/c.pcrt.holes ] && [ ! -s $U/c.pcrt.holes ] || { say "not written (holes or time)"; fin; }
node ../../../docs/paper/tools/longlines.js $U/c.json $U/c.pcrt > $U/cl.out 2>&1; say "written: $(tail -1 $U/cl.out)"
node --max-old-space-size=6000 long/graft/graft.js apply $BASE $U/new.pcrt $U/c.pcrt > $U/apply.out 2>&1 || { say "apply failed: $(tail -1 $U/apply.out)"; fin; }; say "grafted: $(cat $U/apply.out)"
node ../../../docs/paper/tools/longlines.js $U/n.json $U/new.pcrt > $U/nl.out 2>&1; n=$(python -I -c "import json;print(max(json.load(open('$U/n.json'))['per'].values()))"); s=$(stat -c %s $U/new.pcrt); say "longest $n, $s bytes"
pre=$(python -I - "$F" <<'PY'
import re, sys
f = sys.argv[1]; c = f.split("/")[1]
for l in open(f"classes/{c}/lean.txt", errors="replace"):
    if l.startswith("ACCEPTED " + f + " "): print(re.match(r"ACCEPTED \S+ (\[[^]]*\])", l)[1])
PY
)
better(){ python -I - "$n" "$s" "$F" "$BASE" <<'PY'
import os, sys
n, s, f, base = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3], sys.argv[4]; b = (999, 1 << 62)
for l in open("final/swap.tsv"):
    x = l.rstrip("\n").split("\t")
    if x[0] == f: b = (int(x[4]), int(x[3]))
if b[0] == 999: b = (71, os.path.getsize(base))
sys.exit(0 if (n, s) < b and n < b[0] + (1 if s < b[1] else 0) else 1)
PY
}
[ -n "$pre" ] || { say "no root found for $F"; fin; }
better || { say "no better than what is there: stays"; fin; }
st=$(echo $F | cut -d/ -f3- | tr / - | sed 's/\.pcrt$//'); k=0; while [ -e swap/$C/$st.u$k.pcrt ]; do k=$((k+1)); done; q=swap/$C/$st.u$k.pcrt; [ $C = N12new ] && { q=swap/N12/$st.u$k.pcrt; while [ -e $q ]; do k=$((k+1)); q=swap/N12/$st.u$k.pcrt; done; }
cp $U/new.pcrt $q; echo $q > $U/l.lst; h=$(sha256sum $q | cut -d' ' -f1)
nice -n 5 bin/lc4.exe --lanes 1 @$U/l.lst > $U/lean.txt 2> $U/lean.err < /dev/null; a=$(grep "^ACCEPTED" $U/lean.txt)
case "$a" in "ACCEPTED $q $pre "*"assumes 0,"*) ;; *) say "LEAN: $(tail -2 $U/lean.txt)"; echo "$(date '+%m-%d %T') aftercut: Lean did not accept $q (not used)" >> attention.log; fin;; esac
[ "$(sha256sum $q | cut -d' ' -f1)" = "$h" ] || { say "file changed"; fin; }
[ -e final/one ] && { say "too late: the one run has begun"; fin; }
better || { say "something better came meanwhile: stays"; fin; }
printf "$F\t$q\t$h\t$s\t$n\n" >> final/swap.tsv; echo "$a" >> long/big/lean.txt; say "TAKEN: longest win -> $n, $s bytes"; echo "$(date '+%m-%d %T') $F: longest win -> $n (aftercut.sh, Lean alone)" >> news.log; fin
