# hashes.sh [make|check] [LISTDIR...] : 20 Dec 07:10 (Lean Reviewer's point 6): a power cut can leave a file with the right size and wrong contents.
#   make  : for every joined class (done2) without classes/C/sha256.txt: the SHA-256 of every file of its lean.lst, at the lowest priority. Only when no
#           file is newer than the class's own Lean run (lean.txt) and every size is the one Lean printed; else attention.log.
#   check : compares the files of the given folders (default: every class in done2, kpass) with their lists, four at a time; prints "BAD FOLDER FILE"
#           for a changed or missing file and "NOLIST FOLDER" where there is no list. Nothing printed, exit 0: all as Lean accepted them.
cd "${CQ:-/c/Users/Filip/Documents/Pente Solver/data/lab-trees/cert-queue}"; m=${1:-make}; [ $# -gt 0 ] && shift
attn(){ echo "$(date '+%m-%d %T') $*" >> attention.log; }
one(){ d=$1; [ -s $d/lean.lst ] && [ -s $d/lean.txt ] || return; n=$(grep -c . $d/lean.lst)
  tr -d '\r' < $d/lean.lst | grep . | tr '\n' '\0' | xargs -0 stat -c '%n %s' 2>/dev/null | sort > $d/sha.a; tr -d '\r' < $d/lean.txt | sed -n 's/^ACCEPTED \([^ ]*\) .* \([0-9]*\) bytes .*/\1 \2/p' | sort > $d/sha.b
  x=$(cmp -s $d/sha.a $d/sha.b && echo same); rm -f $d/sha.a $d/sha.b
  [ -n "$x" ] || { attn "hashes: $d: the files are not those of its Lean run (names or sizes)"; return; }
  x=$(tr -d '\r' < $d/lean.lst | grep . | while read f; do [ $f -nt $d/lean.txt ] && echo $f; done | head -3); [ -z "$x" ] || { attn "hashes: $d: newer than its Lean run: $x"; return; }
  tr -d '\r' < $d/lean.lst | grep . | tr '\n' '\0' | nice -n 19 xargs -0 sha256sum > $d/sha256.new && [ $(wc -l < $d/sha256.new) = $n ] && { mv $d/sha256.new $d/sha256.txt 2>/dev/null || { sleep 3; mv $d/sha256.new $d/sha256.txt; }; }; }  # Windows may hold a new file for a moment
cmpr(){ d=$1; [ -s $d/sha256.txt ] || { echo "NOLIST $d"; return; }; LC_ALL=C nice -n 19 sha256sum -c --quiet $d/sha256.txt 2>/dev/null | sed -n "s|^\(.*\): FAILED.*|BAD $d \1|p"; }
case $m in
  make) for d in ${*:-$(ls done2 | sed 's|^|classes/|')}; do [ -s $d/sha256.txt ] || one $d; done;;
  check) D=${*:-$(ls done2 | sed 's|^|classes/|') $([ -e kpass/k10.pcrt.done ] && echo kpass)}; o=$(for d in $D; do echo $d; done | xargs -P 4 -n 1 sh hashes.sh one-check); [ -z "$o" ] || { echo "$o"; exit 1; };;
  one-check) cmpr $1;;
esac
