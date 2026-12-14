#!/bin/bash
# Build the kernel and measure it on brep-bench.
#
#   ./bench.sh WORD…      the cases with any of these words in their name   (./bench.sh viviani fillet/)
#   ./bench.sh            every case, then what got better, worse, slower   (about 8 minutes)
#   ./bench.sh site       every case by the official harness, then the site (about 30 minutes)
#   ./bench.sh site WORD… only the cases with any of these words in their name, put into the site's last results
#
# brep-bench is looked for beside this folder; BREP_BENCH=… says where else.
set -u
bench=${BREP_BENCH:-$(cd "$(dirname "$0")/.." && pwd)/brep-bench}
dev=$bench/kernels/leancad/dev
[ -x "$dev/go.sh" ] || { echo "no runner at $dev: set BREP_BENCH"; exit 1; }
case ${1:-} in -h|--help) sed -n '2,9s/^# \{0,1\}//p' "$0"; exit;; esac

# One at a time: a second would build over the binary the first is measuring.
exec 9> "$dev/.lock"
flock -n 9 || { echo "a bench is running already"; exit 1; }

# The build alone, when no case is asked for.
build() { echo "building…"; "$dev/go.sh" x -a no-such-case > "$dev/bench-build.log" || { cat "$dev/bench-build.log"; echo "the build failed"; return 1; }; }

case ${1:-} in
  site)
    pgrep -f '^python3 harness/run.py --kernel leancad' > /dev/null && { echo "an official run is going already"; exit 1; }
    shift; build && "$dev/official.sh" "$@" && "$dev/publish.sh" && echo "http://localhost:8410/kernel.html?k=leancad" ;;
  '')
    build || exit 1
    # (Only a run that came to its end is one to compare with.)
    grep -q '^Counter' "$dev/regression.log" && cp "$dev/regression.log" "$dev/regression-before.log"
    "$dev/whole.sh" regression-before.log ;;
  *) "$dev/go.sh" x -a "$@" ;;
esac
