#!/bin/bash
# Build the kernel and run it on brep-bench.
#
#   ./bench.sh WORD…      cases whose name contains any of these words      (./bench.sh viviani fillet/)
#   ./bench.sh            every case, then what improved, regressed, slowed (about 8 minutes)
#   ./bench.sh site       every case with the official harness, then the site (about 30 minutes)
#   ./bench.sh site WORD… only cases whose name contains any of these words, merged into the site's latest results
#
# brep-bench is expected next to this folder. Set BREP_BENCH=… to point elsewhere.
set -u
bench=${BREP_BENCH:-$(cd "$(dirname "$0")/.." && pwd)/brep-bench}
dev=$bench/kernels/leancad/dev
[ -x "$dev/go.sh" ] || { echo "no runner at $dev: set BREP_BENCH"; exit 1; }
case ${1:-} in -h|--help) sed -n '2,9s/^# \{0,1\}//p' "$0"; exit;; esac

# We allow one run at a time, since a second run would rebuild the binary that the first is measuring.
exec 9> "$dev/.lock"
flock -n 9 || { echo "a bench is running already"; exit 1; }

# We build only, by requesting a case that does not exist.
build() { echo "building…"; "$dev/go.sh" x -a no-such-case > "$dev/bench-build.log" || { cat "$dev/bench-build.log"; echo "the build failed"; return 1; }; }

case ${1:-} in
  site)
    pgrep -f '^python3 harness/run.py --kernel leancad' > /dev/null && { echo "an official run is going already"; exit 1; }
    shift; build && "$dev/official.sh" "$@" && "$dev/publish.sh" && echo "http://localhost:8410/kernel.html?k=leancad" ;;
  '')
    build || exit 1
    # We compare only against a run that finished.
    grep -q '^Counter' "$dev/regression.log" && cp "$dev/regression.log" "$dev/regression-before.log"
    "$dev/whole.sh" regression-before.log ;;
  *) "$dev/go.sh" x -a "$@" ;;
esac
