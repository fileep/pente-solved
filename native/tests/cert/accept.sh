#!/bin/sh
# CLI acceptance for the certificate framework (core 15, low priority, relative paths from native/).
# usage: sh tests/cert/accept.sh NAME ROOT_COMMAS [extra certify args]
# PENTE (default target-cert\release\pente.exe) and CHECK (default target-cert\release\certcheck.exe, the
# official standalone checker) name the executables, as Windows paths relative to native/.
cd "C:/Users/Filip/Documents/Pente Solver/native" || exit 2
PENTE=${PENTE:-'target-cert\release\pente.exe'}
CHECK=${CHECK:-'target-cert\release\certcheck.exe'}
# run on core 15 at low priority, keeping the program's exit code
core15() { cmd //v:on //c "start /b /wait /low /affinity 8000 $* & exit !errorlevel!"; }
name=$1
root=$2
shift 2
d=target-cert/scratch/cert/$name
w='target-cert\scratch\cert\'"$name"
mkdir -p "$d"
rm -f "$d"/t.txt "$d"/t.js "$d"/t-proofs.bin "$d"/t-proofs.bin.meta "$d"/t.log "$d"/t.txt.lock "$d"/c.pcrt* "$d"/bad-* "$d"/x.pcrt
echo "== $name: dfpn-tree --root $root"
t0=$(date +%s)
core15 "$PENTE dfpn-tree --free --root $root --threads 1 --tt-gb 0.25 --max-jobs 300 --tree $w\t.txt --out $w\t.js" > "$d/tree.out" 2> "$d/tree.err"
echo "dfpn-tree exit $? in $(( $(date +%s) - t0 )) s"
grep -E "proven|disproven|saved" "$d/tree.err" | tail -n 2
echo "== $name: certify"
t0=$(date +%s)
core15 "$PENTE certify --free --root $root --proofs $w\t-proofs.bin --out $w\c.pcrt $*" > "$d/certify.out" 2> "$d/certify.err"
echo "certify exit $? in $(( $(date +%s) - t0 )) s"
cat "$d/certify.out"
grep -v "^\[" "$d/certify.err" | tail -n 8
echo "== $name: certcheck check (official standalone build)"
fail=0
core15 "$CHECK check $w\c.pcrt"
code=$?
echo "certcheck exit $code"
if [ $code -ne 0 ]; then echo "FAIL: the certificate is not ACCEPTED (exit $code, want 0)"; fail=1; fi
core15 "$CHECK stats $w\c.pcrt --json $w\stats.json"
echo "stats exit $?"
applied=0
for k in flip-move flip-p1 p1-at-p2 drop-reply false-win bad-def bad-ref extra-def short-run root-move anchor-stone end-count trailing truncate hole; do
  msg=$(core15 "$CHECK corrupt $w\c.pcrt --kind $k --out $w\bad-$k.pcrt")
  if [ $? -eq 0 ]; then
    v=$(core15 "$CHECK check $w\bad-$k.pcrt")
    code=$?
    echo "corrupt $k: exit $code $v"
    applied=$((applied + 1))
    if [ $code -ne 1 ]; then echo "FAIL: corruption $k not REJECTED (exit $code, want 1)"; fail=1; fi
    # where the rejection is: dump --at RECORD:OFFSET, as the REJECTED line names them
    at=$(echo "$v" | sed -n 's/.*at record \([0-9]*\) (file offset [0-9]*) body offset \([0-9]*\).*/\1:\2/p')
    if { [ "$k" = flip-move ] || [ "$k" = flip-p1 ]; } && [ -n "$at" ]; then
      core15 "$CHECK dump $w\bad-$k.pcrt --at $at" | sed 's/^/    /'
    fi
  else
    echo "corrupt $k: not applicable ($msg)"
  fi
done
echo "== $name: $applied corruptions applied; result $([ $fail -eq 0 ] && echo PASS || echo FAIL)"
exit $fail
