#!/bin/bash
# Serve the brep-bench site, regenerating its pages if there are newer results.
#
#   ./runsite.sh            http://localhost:8410, until Ctrl-C   (PORT=… for another port)
#
# It runs no benchmarks. Those come from ./bench.sh site, which writes the results here.
set -u
bench=${BREP_BENCH:-$(cd "$(dirname "$0")/.." && pwd)/brep-bench}; port=${PORT:-8410}
case ${1:-} in -h|--help) sed -n '2,6s/^# \{0,1\}//p' "$0"; exit;; esac
cd "$bench" || { echo "set BREP_BENCH"; exit 1; }

if [ ! -f site/board.json ] || [ -n "$(find results -maxdepth 1 -name '*.json' -newer site/board.json)" ]; then
  if pgrep -f harness/site.py > /dev/null; then echo "the pages are being made already"
  else echo "making the pages…"; python3 harness/site.py || exit 1; fi
fi
echo "leancad's results are of $(date -r results/leancad.json '+%d %b %H:%M')"
pgrep -f '^python3 harness/run.py --kernel leancad' > /dev/null && echo "an official run is going: its results are not here yet"
url="http://localhost:$port/kernel.html?k=leancad"
curl -fs -m 3 -o /dev/null "http://localhost:$port/board.json" && { echo "served already: $url"; exit; }
echo "$url   (Ctrl-C ends it)"
exec python3 -m http.server "$port" -d site > /dev/null
