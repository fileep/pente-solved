# final.sh [LANES=14] [CLASS...] : 19 Dec 14:30, rewritten 20 Dec 07:20 (the Lean Reviewer's list of crash cases; old versions final-1219*.sh, final-1220.sh):
# the end of the Lean proof (theorems in formal/PenteCert/Runs.lean, Lanes.lean; program bin/lc4.exe). Without classes doctor.sh starts it when done2 holds
# 54, and again whenever it is gone before the end (final/finished) and has not given up (final/ended). Safe to start at any time: final/lock lets one in.
#   1. final/cover.txt : lc4 --cover over the 54 saved class runs (classes/C/lean.txt): theorem pente_solved_runs, seconds.
#   1b. final/cover-pass.txt : lc5 --cover-pass kpass/k10.pcrt over the same 54 runs (20 Dec: theorem pente_solved_any_pass_opened_runs, the full result from
#      separate runs: what is proven even if the one run never ends); one thread, beside the rest, as soon as k10.pcrt is there.
#   2. final/lean.txt  : lc4 --lanes over EVERY file of all classes in one run: theorem pente_solved_lanes; needs nothing but the files.
# With classes: a rehearsal of step 2 on those classes, output final/rehearsal.txt.
# Between 1 and 2 it waits, at most, for (counted from final/since, also over a restart)
#   - the first-turn pass: kpass/k10.pcrt, with no limit. Its file goes last: the one run then also gives theorem
#     pente_solved_any_pass_opened_lanes. Without k10.pcrt.done it runs only when final/nopass-ok exists (the owner's word; tell the Pente solver session).
#   - the optional improvements, at most 12 h for ALL of them together (owner, 20 Dec 11:10): 11.5 h of waiting and half an hour for the last job to end.
#     A smaller N12 (while n12/WAIT exists) and the shorter longest wins (while long/WAIT exists; long/close79.sh, started here). Each must be running:
#     n12/alive, long/alive touched within the last hour (the first hour is free). A class with its own new JOINED run: its folder stands in
#     final/CLASS.run and takes the place of classes/CLASS. What is not ready by then is left out.
# Then: quiet (no solver, writer, N12new or count of longest wins: STOP6, STOPLONG, n12/STOPH, n12/STOPC, n12/GO removed), the checksums of every accepted
# file (hashes.sh; a class with a changed file is run through Lean again first), the files in an order that fills the lanes evenly (order.py), the run.
# A run that died with the PC or by itself: its output kept as final/lean-died-*.txt, started again from the beginning, at most 3 times. A run that ended with
# REJECTED or NOT JOINED is never repeated: final/ended and attention.log; a person looks, removes final/ended and final/one.
cd "${CQ:-/c/Users/Filip/Documents/Pente Solver/data/lab-trees/cert-queue}"; mkdir -p final; N=${1:-14}; [ $# -gt 0 ] && shift; LC4=${LC4:-bin/lc4.exe}; LC5=${LC5:-bin/lc5.exe}
news(){ echo "$(date '+%m-%d %T') $*" >> news.log; }
attn(){ echo "$(date '+%m-%d %T') $*" >> attention.log; }
CL="$*"; R=""; [ -n "$CL" ] && R=rehearsal || CL=$(ls done2)
L=final/${R:-all}.lst
end(){ attn "final: $*"; [ -n "$R" ] || echo "$(date '+%m-%d %T') $*" > final/ended; exit 1; }  # gives up: doctor.sh does not start it again
pl(){ local x k; for k in 1 2 3 4 5 6; do x=$(${PROCS:-powershell -NoProfile -ExecutionPolicy Bypass -File procs.ps1} < /dev/null 2>/dev/null | tr -d '\r'); [ -n "$x" ] && break; sleep ${TICK:-10}; done; echo "$x"; }
run(){ [ -s final/$1.run ] && tr -d '\r\n' < final/$1.run || printf %s classes/$1; }
dirs(){ for c in $CL; do run $c; echo; done; }
list(){ : > $L; for c in $CL; do d=$(run $c); k=$(grep -c . $d/lean.lst); j=$(tail -1 $d/lean.txt | tr -d '\r')
  [ "$j" = "JOINED $k files, $k roots" ] || end "$c: $d/lean.lst has $k files but its run says: $j"
  tr -d '\r' < $d/lean.lst | grep . >> $L; done
  [ -z "$R" ] && [ -e kpass/k10.pcrt.done ] && tr -d '\r' < kpass/lean.lst >> $L
  while read f; do [ -s "$f" ] || end "$f is missing"; done < $L
  [ "$(sort $L | uniq -d | wc -l)" = 0 ] || end "a file is listed twice"; }
cover(){ $LC4 --cover $(dirs | sed 's|$|/lean.txt|') > final/cover.txt 2>&1; news "FINAL 1 (54 runs): $(tail -1 final/cover.txt | cut -c1-200)"; }
coverp(){ [ -e kpass/k10.pcrt.done ] && [ -z "$CP" ] || return; grep -q "EVEN IF" final/cover-pass.txt 2>/dev/null && [ "$(dirs | cksum)" = "$(cat final/cover-pass.dirs 2>/dev/null)" ] && { CP=0; return; }; CP=1; dirs | cksum > final/cover-pass.dirs  # for these folders
  ( nice -n 19 $LC5 --cover-pass kpass/k10.pcrt $(dirs | sed 's|$|/lean.txt|') > final/cover-pass.txt 2>&1 < /dev/null; news "FINAL 1b (54 runs and the first-turn pass): $(tail -1 final/cover-pass.txt | tr -d '\r' | cut -c1-200)"
    grep -q "EVEN IF" final/cover-pass.txt || attn "final: step 1b: $(tail -1 final/cover-pass.txt | tr -d '\r' | cut -c1-200)" ) & CP=$!; }
W(){ [ $(( $(date +%s) - $(cat final/since) )) -lt $1 ]; }  # less than $1 seconds since the waiting began
pass(){ [ ! -e kpass/k10.pcrt.done ] && [ ! -e final/nopass-ok ] && { W 43200 || [ -e final/pass-told ] || { touch final/pass-told; attn "final: the one run has waited 12 h for kpass/k10.pcrt; without it only the weaker theorem: ask the owner, tell the Pente solver session (final/nopass-ok lets it run)"; }; true; }; }
fresh(){ W 3600 || [ -n "$(find $1 -mmin -60 2>/dev/null)" ]; }
# 21 Dec 07:50 (owner: a bigger try at smaller files and shorter wins, about a day, longer is fine): the one run waits for long/big/big.py while final/HOLD is there, 26 h at most
opt(){ [ -e final/HOLD ] && W ${OPT:-93600} && fresh long/big/alive && { v="smaller files and shorter wins (long/big)"; return 0; }; return 1; }
swap(){ [ -s final/swap.tsv ] || return; local x; if x=$(python -I swap.py $L 2>&1); then news "FINAL 2: $(echo "$x" | tail -1 | tr -d '\r')"; else attn "final: swap.py: $(echo "$x" | tail -1 | cut -c1-200); the one run takes the old files"; fi; }
quiet(){ local k=0 w; touch STOP6 STOPLONG long/STOP long/big/STOP n12/STOPH n12/STOPC; for w in $(seq 1 16); do touch STOP6-$w; done; rm -f n12/GO
  while [ $k -lt 60 ] && pl | grep -q "hyg1-labels\.exe\|pg\.exe\|lc3\.exe\|longlines\.js"; do sleep ${TICK:-30}; k=$((k+1)); done
  [ $k -lt 60 ] || news "FINAL 2: another job still runs after half an hour; started all the same"; }
sums(){ local d v n; sh hashes.sh make; sh hashes.sh check $(dirs) $([ -s kpass/sha256.txt ] && echo kpass) > final/hashes.txt; v=$(grep -c "^NOLIST" final/hashes.txt); [ $v = 0 ] || news "FINAL 2: $v classes without a list of checksums"
  for d in $(awk '$1=="BAD" {print $2}' final/hashes.txt | sort -u); do attn "final: $d: changed since Lean accepted it: $(grep "^BAD $d " final/hashes.txt | head -3 | cut -d' ' -f3 | tr '\n' ' '); the class goes through Lean again"
    n=$(grep -c . $d/lean.lst); nice -n 19 $LC4 --lanes $N @$d/lean.lst < /dev/null > $d/lean-again.txt 2>&1; v=$(grep "^JOINED\|^NOT JOINED" $d/lean-again.txt | tail -1 | tr -d '\r')
    [ "$v" = "JOINED $n files, $n roots" ] || end "$d: a file has changed and Lean does not accept the class any more: $v ($d/lean-again.txt)"
    mv $d/lean.txt $d/lean-before.txt; mv $d/lean-again.txt $d/lean.txt; rm -f $d/sha256.txt; sh hashes.sh make $d; attn "final: $d: accepted again"; done; }
o=final/${R:-lean}.txt; J=""
if [ -z "$R" ]; then [ $(ls done2 | wc -l) = 54 ] || { attn "final: not 54 classes"; exit 1; }
  # one at a time: final/lock/who = this process and the time the PC started (a number from before a restart may belong to another program now)
  B=${BOOT:-$(powershell -NoProfile -Command "(Get-CimInstance Win32_OperatingSystem).LastBootUpTime.ToString('yyyyMMddHHmmss')" < /dev/null 2>/dev/null | tr -d '\r')}; [ -n "$B" ] || exit 0
  if ! mkdir final/lock 2>/dev/null; then sleep 2; p=0; b=-; read p b < final/lock/who 2>/dev/null
    [ "$b" = "$B" ] && { kill -0 $p || { sleep 2; kill -0 $p; }; } 2>/dev/null && exit 0
    mv final/lock final/lock-old-$$ 2>/dev/null && rm -f final/lock-old-$$/who && rmdir final/lock-old-$$; mkdir final/lock 2>/dev/null || exit 0; fi
  echo "$$ $B" > final/lock/who; sleep 3; read p b < final/lock/who 2>/dev/null; [ "$p" = $$ ] || exit 0
  trap '[ "$(cut -d" " -f1 final/lock/who 2>/dev/null)" = $$ ] && rm -f final/lock/who && rmdir final/lock' EXIT
  [ -e final/finished ] || [ -e final/ended ] && exit 0
  P=$(pl); [ -n "$P" ] || exit 0
  echo "$P" | grep -q "lc4\.exe.*@final/all\.lst" && { [ -e final/orphan ] || { touch final/orphan; attn "final: lc4 still runs although its final.sh is gone; left alone, its result is taken when it ends"; }; exit 0; }
  if tail -5 $o 2>/dev/null | grep -q "^JOINED"; then J=1
  elif [ -d final/one ]; then n=$(grep -c "^ACCEPTED" $o 2>/dev/null); x=$(grep "^REJECTED\|^NOT JOINED\|^LANES INCOMPLETE" $o 2>/dev/null | head -2 | tr '\n' ' ')
    [ -z "$x" ] || end "the one run ended without JOINED: $x"
    [ $(ls final | grep -c "^lean-died") -lt 3 ] || end "the one run has died four times; not started again"
    t=$(date +%m%d-%H%M%S); mv $o final/lean-died-$t.txt 2>/dev/null; mv final/mem.txt final/mem-died-$t.txt 2>/dev/null; rmdir final/one || { sleep 3; rmdir final/one; }
    attn "final: the one run had died after ${n:-0} files (final/lean-died-$t.txt); it starts again from the beginning"; fi; fi
[ -n "$J" ] || list
if [ -z "$R" ] && [ -z "$J" ]; then cover; [ -s final/since ] || date +%s > final/since; w=""
  [ -e long/WAIT ] && { nohup sh long/close79.sh > /dev/null 2>> long/close79.err < /dev/null & }
  while { pass && v="kpass/k10.pcrt"; } || opt; do coverp; [ "$v" = "$w" ] || news "FINAL 2 waits for $v"; w=$v; sleep ${TICK:-300}; done
  w=$(for c in $CL; do [ -s final/$c.run ] && printf " $c from $(run $c)"; done); [ -z "$w" ] || { news "FINAL: $w"; cover; [ "${CP:-0}" = 0 ] || wait $CP; CP=""; }  # 1 and 1b again with the new folders
  coverp; quiet; sums; list; swap; python -I order.py $L $N $(dirs | sed 's|$|/lean.txt|') $([ -s long/big/lean.txt ] && echo long/big/lean.txt) > $L.new 2> final/order.txt && mv $L.new $L; news "FINAL 2: order of the files: $(tail -1 final/order.txt | tr -d '\r')"
  mkdir final/one 2>/dev/null || end "final/one exists"; fi
if [ -z "$J" ]; then s=$(date +%s); news "FINAL 2 ${R}: one run over $(wc -l < $L) files started, $N lanes"
  # 19 Dec 20:45: the run's memory and CPU time every 5 minutes, for the paper (final/mem.txt; the last line holds the peak)
  ( while sleep ${TICK:-300}; do powershell -NoProfile -Command "Get-Process lc4 -ErrorAction SilentlyContinue | ForEach-Object { '{0:MM-dd HH:mm} peak {1:N0} MB now {2:N0} MB CPU {3:N2} h' -f (Get-Date), (\$_.PeakWorkingSet64/1MB), (\$_.WorkingSet64/1MB), \$_.TotalProcessorTime.TotalHours }" < /dev/null >> final/mem.txt; done ) & M=$!
  nice -n 19 $LC4 --lanes $N @$L < /dev/null > $o 2>&1; e=$?; kill $M 2>/dev/null
  news "FINAL 2 ${R}: exit $e after $(($(date +%s)-s)) s: $(grep -v '^ACCEPTED' $o | head -3 | tr '\n' ' ' | cut -c1-300)"; [ -n "$R" ] && exit $e
  if ! tail -5 $o | grep -q "^JOINED"; then x=$(grep "^REJECTED\|^NOT JOINED\|^LANES INCOMPLETE" $o | head -2 | tr '\n' ' '); [ -z "$x" ] || end "the one run ended without JOINED: $x"
    attn "final: the one run died by itself (exit $e); doctor.sh starts it again"; exit 1; fi
else news "FINAL 2: the run's result was there already: $(tail -5 $o | grep -v '^ACCEPTED' | tr '\n' ' ' | cut -c1-300)"; fi
rm -f STOPLONG
# 19 Dec 20:55: afterwards, a sanity check (owner; not for the paper): a random 5% of the files with the Rust checker, lowest priority, 12 at a time
[ -n "$NOSAMPLE" ] || nice -n 19 python -I rust/sample.py $L rust/run 12 < /dev/null >> rust/run.out 2>&1
[ -z "$CP" ] || [ $CP = 0 ] || wait $CP
touch final/finished
