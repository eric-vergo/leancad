#!/bin/bash
# Run on this machine the checks of upstream's CI (.github/workflows/ci.yml), with all 1000 random pairs of the
# tests, and say whether they all passed.
#
#   ./gate.sh                  every step below
#   ./gate.sh --skip STEP,…    every step but these: a partial run, which is never a pass
#   ./gate.sh --id NAME        the logs go to /tmp/NAME-gate (default: leancad); an earlier run's are moved aside
#   ./gate.sh selftest         how the gate judges, checked on canned logs with stand-ins for lake and Python;
#                              it builds nothing and ends "selftest PASS" (exit 0) or "selftest FAIL" (exit 1)
#
# Of CI's jobs, the gate runs "kernel and proofs" (proofs) and "leancad's own tests" (tests), every check of each,
# with 1000 random pairs where CI runs 100, and with the proofs of LongProofs, which CI does not build; it does not
# install Open CASCADE, as CI does, but uses the interpreter in PYTHON. It does not run "brep-bench" (bench), nor
# "results page" (page), which only publishes what bench measured. bench checks out the external brep-bench
# repository at the head of its main branch, builds its tools with Rust and runs every case of the bench, with a
# time limit of three hours; CI runs it on pushes to main and by hand, never on a pull request. Its result
# depends on that repository as it is on the day as much as on this commit, and upstream judges a pull request
# without it.
#
# The steps, in this order:
#   kernel      lake build: the kernel, its program and the sponge example
#   tolerances  .github/tolerances.py: no more raw tolerances than there were
#   floats      .github/floats.py: no more floats on the tested path than there were
#   picture     lake exe sponge draws the same picture as Examples/sponge.png
#   proofs      lake build in proofs/, with Mathlib as it is already built, and then lake build LongProofs, whose
#               proofs take minutes and more than 10 GB of memory each
#   axioms      lake env lean --run axioms.lean Proofs LongProofs in proofs/: nothing rests on more than the
#               standard axioms
#   tests       lake exe tests with all 1000 random pairs (CI runs 100); the STEP files go to the logs folder
#   step-files  .github/step.py on those STEP files; it needs Open CASCADE, the Python module OCP
# Every step runs whatever the steps before it gave, except axioms without proofs and step-files without tests.
# The Python scripts run with the interpreter in PYTHON (default python3); step-files expects it to be that of a
# pinned environment that has OCP (the package cadquery-ocp). LEAN_NUM_THREADS, if set, is how many workers the
# tests use.
#
# known-failures.txt lists the failures the gate accepts, as lines "STEP LINE", where LINE is a FAILED line that the
# step prints, exactly, each line once. Only tests and step-files print such lines. Such a step passes when it ran to
# its count line, its count agrees with its FAILED lines, and its FAILED lines are those listed for it, each printed
# exactly as many times as it is listed. A FAILED line printed more often than it is listed fails the gate, and so
# does a listed failure that no longer happens, so that its line gets removed. Any other step passes only when its
# command does.
#
# The last lines are a table of the steps, each with its result, its time and its log, a "not run:" line naming the
# steps that did not run, if any, and then one of three lines:
#   GATE PASS                    every step ran and passed; exit status 0. Only this outcome is a pass.
#   GATE FAIL                    a step that ran failed; exit status 1, whether or not other steps were not run.
#   GATE INCOMPLETE, not run: …  every step that ran passed, but the steps named did not run (--skip, or a step
#                                that needs a skipped one); exit status 3. This is not a pass.
# A bad option or a bad known-failures.txt ends the run before any step, with exit status 2.
set -u
self=$(cd "$(dirname "$0")" && pwd)/$(basename "$0") || exit 2
cd "$(dirname "$self")" || exit 2
steps="kernel tolerances floats picture proofs axioms tests step-files"
listable="tests step-files"

# selftest: run a copy of this script, in a scratch folder, with stand-ins for lake and Python that print canned
# logs, once for every kind of outcome, and check each run's last line, exit status and step results.
selftest() {
  local tmp bin tree canned id n=0 bad=0
  tmp=$(mktemp -d /tmp/gate-selftest.XXXXXX) || return 1
  id=gate-selftest-$$
  selftest_files="$tmp /tmp/$id-*-gate*"
  trap 'rm -rf $selftest_files' EXIT
  bin=$tmp/bin tree=$tmp/tree canned=$tmp/canned
  mkdir -p "$bin" "$tree/Examples" "$tree/proofs" "$canned" || return 1
  cp "$self" "$tree/gate.sh" || return 1
  echo picture > "$tree/Examples/sponge.png"
  cat > "$tree/known-failures.txt" <<'EOF'
# Known failures of the selftest.
tests FAILED listed pair: not told
step-files FAILED listed.step: an edge not used once each way
EOF
  cp "$tree/known-failures.txt" "$tmp/known"
  # The stand-ins: ST_KERNEL, ST_PROOFS, ST_AXIOMS, ST_TOLERANCES, ST_FLOATS and ST_OCP are exit statuses (default
  # 0); ST_SPONGE is what the picture holds; ST_TESTS and ST_STEP name the canned logs of tests and step-files,
  # which exit 1 when their log has a FAILED line, unless ST_TESTS_EXIT or ST_STEP_EXIT says otherwise.
  cat > "$bin/lake" <<'EOF'
#!/bin/sh
case $1 in
  build) case $PWD in */proofs) exit "${ST_PROOFS:-0}" ;; *) exit "${ST_KERNEL:-0}" ;; esac ;;
  exe) case $2 in
         sponge) echo "${ST_SPONGE:-picture}" > "$3"; exit 0 ;;
         tests) mkdir -p "$3"; cat "$ST_TESTS"
                if grep -q '^FAILED' "$ST_TESTS"; then exit "${ST_TESTS_EXIT:-1}"; fi; exit "${ST_TESTS_EXIT:-0}" ;;
       esac ;;
  env) exit "${ST_AXIOMS:-0}" ;;
esac
echo "lake stand-in: not expected: $*" >&2
exit 99
EOF
  cat > "$bin/python" <<'EOF'
#!/bin/sh
case $1 in
  -c) exit "${ST_OCP:-0}" ;;
  .github/tolerances.py) exit "${ST_TOLERANCES:-0}" ;;
  .github/floats.py) exit "${ST_FLOATS:-0}" ;;
  .github/step.py) cat "$ST_STEP"
                   if grep -q '^FAILED' "$ST_STEP"; then exit "${ST_STEP_EXIT:-1}"; fi; exit "${ST_STEP_EXIT:-0}" ;;
esac
echo "python stand-in: not expected: $*" >&2
exit 99
EOF
  chmod +x "$bin/lake" "$bin/python"
  local listed="FAILED listed pair: not told" other="FAILED other pair: wrong volume"
  local slisted="FAILED listed.step: an edge not used once each way" sother="FAILED other.step: not valid"
  printf '502 cases\n%s\n1000 pairs\n1 failed\n' "$listed" > "$canned/tests-pass"
  printf '502 cases\n%s\n%s\n1000 pairs\n2 failed\n' "$listed" "$listed" > "$canned/tests-twice"
  printf '502 cases\n%s\n%s\n1000 pairs\n2 failed\n' "$other" "$listed" > "$canned/tests-unlisted"
  printf '502 cases\n1000 pairs\n0 failed\n' > "$canned/tests-gone"
  printf '502 cases\n%s\n1000 pairs\n2 failed\n' "$listed" > "$canned/tests-count"
  printf '502 cases\n%s\n' "$listed" > "$canned/tests-nocount"
  printf '502 cases\n%s \n1000 pairs\n1 failed\n' "$listed" > "$canned/tests-space"
  printf '%s\n45 of 46 STEP files valid\n' "$slisted" > "$canned/step-pass"
  printf '%s\n%s\n44 of 46 STEP files valid\n' "$slisted" "$slisted" > "$canned/step-twice"
  printf '%s\n%s\n44 of 46 STEP files valid\n' "$sother" "$slisted" > "$canned/step-unlisted"
  printf '46 of 46 STEP files valid\n' > "$canned/step-gone"
  printf '0 of 0 STEP files valid\n' > "$canned/step-none"
  export ST_TESTS=$canned/tests-pass ST_STEP=$canned/step-pass

  # expect NAME STATUS LAST ROW [GATE ARGUMENTS…]: a run must exit with STATUS, end with the line LAST, print the
  # line ROW (unless it is empty), and print "GATE PASS" only if it passed.
  expect() {
    local name=$1 want=$2 last=$3 row=$4 out status got why=
    shift 4
    n=$((n + 1))
    out=$(PATH="$bin:$PATH" PYTHON="$bin/python" "$BASH" "$tree/gate.sh" --id "$id-$n" "$@" 2>&1)
    status=$?
    got=$(printf '%s\n' "$out" | tail -n 1)
    rm -rf "/tmp/$id-$n-gate"
    [ "$status" = "$want" ] || why="$why; exit status $status, not $want"
    [ "$got" = "$last" ] || why="$why; last line \"$got\", not \"$last\""
    [ -z "$row" ] || printf '%s\n' "$out" | grep -qxF -e "$row" || why="$why; no line \"$row\""
    if [ "$want" != 0 ] && printf '%s\n' "$out" | grep -q 'GATE PASS'; then why="$why; it says GATE PASS"; fi
    if [ -z "$why" ]; then echo "ok    $name"; else echo "FAIL  $name$why"; bad=$((bad + 1)); fi
  }

  expect "every step passes, the listed failures each printed once" 0 "GATE PASS" "== tests: ok, known failures: 1"
  expect "a skipped step is not a pass" 3 "GATE INCOMPLETE, not run: tests step-files" \
    "== tests: not run (--skip)" --skip tests
  expect "a step that needs a skipped one is not run" 3 "GATE INCOMPLETE, not run: proofs axioms" \
    "== axioms: not run (needs proofs)" --skip proofs
  expect "a skipped last step is not a pass" 3 "GATE INCOMPLETE, not run: step-files" "" --skip step-files
  expect "every step skipped is not a pass" 3 \
    "GATE INCOMPLETE, not run: kernel tolerances floats picture proofs axioms tests step-files" "" \
    --skip kernel,tolerances,floats,picture,proofs,axioms,tests,step-files
  ST_KERNEL=1 expect "a failed step with a skipped one fails" 1 "GATE FAIL" "== kernel: exit 1" --skip tests
  ST_TESTS=$canned/tests-twice expect "a listed failure printed twice fails" 1 "GATE FAIL" \
    "== tests: 1 FAILED lines more than known-failures.txt lists"
  ST_TESTS=$canned/tests-unlisted expect "an unlisted failure fails" 1 "GATE FAIL" \
    "== tests: 1 FAILED lines more than known-failures.txt lists"
  ST_TESTS=$canned/tests-gone expect "a listed failure that is gone fails" 1 "GATE FAIL" \
    "== tests: 1 listed failures no longer happen"
  ST_TESTS=$canned/tests-count expect "a count that disagrees with the FAILED lines fails" 1 "GATE FAIL" \
    "== tests: its count says 2 failed, 1 FAILED lines"
  ST_TESTS=$canned/tests-nocount expect "a run with no count line fails" 1 "GATE FAIL" \
    "== tests: did not finish (no count line), exit 1"
  ST_TESTS_EXIT=134 expect "a crash after the count line fails" 1 "GATE FAIL" "== tests: exit 134"
  ST_TESTS=$canned/tests-gone ST_TESTS_EXIT=1 expect "exit 1 with no failure fails" 1 "GATE FAIL" "== tests: exit 1"
  ST_TESTS=$canned/tests-space expect "a FAILED line that differs by a space fails" 1 "GATE FAIL" \
    "== tests: 1 FAILED lines more than known-failures.txt lists"
  ST_STEP=$canned/step-twice expect "a listed STEP failure printed twice fails" 1 "GATE FAIL" \
    "== step-files: 1 FAILED lines more than known-failures.txt lists"
  ST_STEP=$canned/step-unlisted expect "an unlisted STEP failure fails" 1 "GATE FAIL" \
    "== step-files: 1 FAILED lines more than known-failures.txt lists"
  ST_STEP=$canned/step-gone expect "a listed STEP failure that is gone fails" 1 "GATE FAIL" \
    "== step-files: 1 listed failures no longer happen"
  ST_STEP=$canned/step-none expect "no STEP files fails" 1 "GATE FAIL" "== step-files: no STEP files"
  ST_OCP=1 expect "no Open CASCADE fails" 1 "GATE FAIL" "== step-files: needs Open CASCADE (see its log)"
  ST_SPONGE=other expect "another picture fails" 1 "GATE FAIL" "== picture: exit 1"
  ST_TOLERANCES=1 expect "more tolerances fail" 1 "GATE FAIL" "== tolerances: exit 1"
  ST_FLOATS=1 expect "more floats fail" 1 "GATE FAIL" "== floats: exit 1"
  ST_PROOFS=1 expect "a failed proofs build fails" 1 "GATE FAIL" "== proofs: exit 1"
  ST_AXIOMS=1 expect "a failed axiom check fails" 1 "GATE FAIL" "== axioms: exit 1"
  expect "an unknown option is refused" 2 "unknown option --fast (./gate.sh --help)" "" --fast
  expect "an unknown step to skip is refused" 2 "no step build to skip; the steps: $steps" "" --skip build
  printf '%s\n' "tests $listed" >> "$tree/known-failures.txt"
  expect "a row listed twice is refused" 2 "tests $listed" "known-failures.txt: listed more than once:"
  printf '%s\n' "picture $listed" > "$tree/known-failures.txt"
  expect "a row of a step that prints no FAILED lines is refused" 2 \
    "known-failures.txt: not a step that prints FAILED lines ($listable): picture $listed" ""
  cp "$tmp/known" "$tree/known-failures.txt"

  local hint
  PATH="$bin:$PATH" PYTHON="$bin/python" ST_OCP=1 "$BASH" "$tree/gate.sh" --id "$id-ocp" > /dev/null 2>&1
  hint=$(cat "/tmp/$id-ocp-gate/step-files.log" 2>&1)
  rm -rf "/tmp/$id-ocp-gate"
  case $hint in
    *'set PYTHON to the interpreter of a pinned'*) echo "ok    the hint for a missing OCP names PYTHON" ;;
    *) echo "FAIL  the hint for a missing OCP names PYTHON; it says: $hint"; bad=$((bad + 1)) ;;
  esac

  echo "$n runs and a hint checked, $bad failed"
  if [ "$bad" = 0 ]; then echo "selftest PASS"; return 0; fi
  echo "selftest FAIL"; return 1
}

case ${1:-} in
  -h|--help) awk 'NR > 1 { if (!/^#/) exit; sub(/^# ?/, ""); print }' "$self"; exit 0 ;;
  selftest) selftest; exit ;;
esac
py=${PYTHON:-python3}
id=leancad
skip=" "
while [ $# -gt 0 ]; do
  case $1 in
    --id) id=${2:-}; shift 2 || exit 2 ;;
    --skip) skip="$skip${2//,/ } "; shift 2 || exit 2 ;;
    *) echo "unknown option $1 (./gate.sh --help)"; exit 2 ;;
  esac
done
case $id in ''|*[!A-Za-z0-9._-]*) echo "--id takes letters, digits, '.', '_' and '-'"; exit 2 ;; esac
for s in $skip; do
  case " $steps " in *" $s "*) ;; *) echo "no step $s to skip; the steps: $steps"; exit 2 ;; esac
done

# The list of known failures is read first: a row that names another step, is not a FAILED line, or is there twice,
# is an error.
known="known-failures.txt"
bad=0
if [ -f "$known" ]; then
  while IFS= read -r row; do
    case $row in ''|'#'*) continue ;; esac
    case " $listable " in
      *" ${row%% *} "*) ;;
      *) echo "$known: not a step that prints FAILED lines ($listable): $row"; bad=1 ;;
    esac
    case ${row#* } in 'FAILED'*) ;; *) echo "$known: not a FAILED line: $row"; bad=1 ;; esac
  done < "$known"
  twice=$(grep -v '^#' "$known" | grep -v '^$' | sort | uniq -d)
  [ -z "$twice" ] || { echo "$known: listed more than once:"; echo "$twice"; bad=1; }
fi
[ $bad = 0 ] || exit 2

logs=/tmp/$id-gate
[ -e "$logs" ] && mv "$logs" "$logs.old-$(date +%Y%m%d-%H%M%S)"
mkdir -p "$logs" || exit 2
table=()
fail=0
passed=" "
failed_steps=" "
notrun=""

# note STEP RESULT TIME: one row of the summary; a result that does not start with "ok" or "not run" fails the gate.
note() {
  local log=-
  [ -f "$logs/$1.log" ] && log=$logs/$1.log
  table+=("$(printf '%-11s %-44s %6s  %s' "$1" "$2" "$3" "$log")")
  case $2 in
    ok*) passed="$passed$1 " ;;
    'not run'*) notrun="$notrun $1" ;;
    *) failed_steps="$failed_steps$1 "; fail=1 ;;
  esac
  echo "== $1: $2"
}

# judge STEP STATUS COUNTED: the result of a step that prints FAILED lines, from its exit status, the number of
# failures its count line gives (empty when there is none) and the known failures listed for it. The FAILED lines
# are compared with the listed ones as counts: each printed line uses up one of the times its line is listed; a
# printed line with none left goes to STEP.unlisted, and a listed line printed fewer times than listed goes to
# STEP.gone once for each time it is missing.
judge() {
  local step=$1 status=$2 counted=$3 failed=$logs/$1.failed listed=$logs/$1.listed n
  grep '^FAILED' "$logs/$step.log" > "$failed"
  grep "^$step " "$known" 2>/dev/null | sed "s/^$step //" > "$listed"
  n=$(wc -l < "$failed" | tr -d ' ')
  awk -v listed="$listed" -v unlisted="$logs/$step.unlisted" -v gone="$logs/$step.gone" '
    BEGIN {
      while ((getline line < listed) > 0) { if (!(line in left)) order[++k] = line; left[line]++ }
      printf "" > unlisted
      printf "" > gone
    }
    { if (left[$0] > 0) left[$0]--; else print > unlisted }
    END { for (i = 1; i <= k; i++) for (j = 0; j < left[order[i]]; j++) print order[i] > gone }
  ' "$failed"
  if [ -z "$counted" ] || [ "$counted" != "$n" ]; then
    rm -f "$logs/$step.unlisted" "$logs/$step.gone"
    if [ -z "$counted" ]; then echo "did not finish (no count line), exit $status"
    else echo "its count says $counted failed, $n FAILED lines"; fi
  elif [ "$status" != 0 ] && [ "$status" != 1 ] || { [ "$status" = 1 ] && [ "$n" = 0 ]; }; then echo "exit $status"
  elif [ -s "$logs/$step.unlisted" ]; then
    echo "$(wc -l < "$logs/$step.unlisted" | tr -d ' ') FAILED lines more than $known lists"
  elif [ -s "$logs/$step.gone" ]; then echo "$(wc -l < "$logs/$step.gone" | tr -d ' ') listed failures no longer happen"
  elif [ "$n" = 0 ]; then echo ok
  else echo "ok, known failures: $n"
  fi
}

# step NAME COMMAND…: run the command into the step's log and add its row, unless the step is skipped.
step() {
  local name=$1 t0 status result counted
  shift
  case $skip in *" $name "*) note "$name" "not run (--skip)" ""; return ;; esac
  t0=$(date +%s)
  echo "== $name: $*"
  "$@" > "$logs/$name.log" 2>&1
  status=$?
  case $name in
    tests) counted=$(sed -n 's/^\([0-9][0-9]*\) failed$/\1/p' "$logs/$name.log" | tail -n 1)
           result=$(judge "$name" "$status" "$counted") ;;
    step-files) counted=$(sed -n 's/^\([0-9][0-9]*\) of \([0-9][0-9]*\) STEP files valid$/\2 \1/p' "$logs/$name.log" |
                  tail -n 1)
                if [ "$status" = 3 ] && [ -z "$counted" ]; then result="needs Open CASCADE (see its log)"
                elif [ -n "$counted" ] && [ "${counted% *}" = 0 ]; then result="no STEP files"
                else result=$(judge "$name" "$status" "${counted:+$(( ${counted% *} - ${counted#* } ))}"); fi ;;
    *) if [ "$status" = 0 ]; then result=ok; else result="exit $status"; fi ;;
  esac
  note "$name" "$result" "$(( $(date +%s) - t0 )) s"
}

# needs STEP OTHER: succeed unless STEP or OTHER was skipped, in which case STEP is noted as not run.
needs() {
  case $skip in
    *" $1 "*) note "$1" "not run (--skip)" ""; return 1 ;;
    *" $2 "*) note "$1" "not run (needs $2)" ""; return 1 ;;
  esac
}

# check_step_files: the STEP files step, which needs Open CASCADE; without it the step fails and says what it needs.
check_step_files() {
  if ! "$py" -c 'import OCP' 2>/dev/null; then
    echo "Open CASCADE (the Python module OCP) is not available to $py: set PYTHON to the interpreter of a pinned"
    echo "environment that has the package cadquery-ocp, or --skip step-files (a partial run, never a pass)"
    return 3
  fi
  "$py" .github/step.py "$logs/made"
}

step kernel lake build
step tolerances "$py" .github/tolerances.py
step floats "$py" .github/floats.py
step picture sh -c 'lake exe sponge "$1" && cmp "$1" Examples/sponge.png' sh "$logs/sponge.png"
step proofs sh -c 'cd proofs && lake build && lake build LongProofs'
needs axioms proofs && step axioms sh -c 'cd proofs && lake env lean --run axioms.lean Proofs LongProofs'
step tests lake exe tests "$logs/made" 1000
needs step-files tests && step step-files check_step_files

# A step with no result of its own fails the gate: a pass needs every step to have passed.
for s in $steps; do
  case "$passed$failed_steps $notrun " in *" $s "*) ;; *) note "$s" "no result" "" ;; esac
done

echo
for s in $listable; do
  if [ -s "$logs/$s.unlisted" ]; then
    echo "$s, FAILED lines more than $known lists:"; sed 's/^/  /' "$logs/$s.unlisted"
  fi
  if [ -s "$logs/$s.gone" ]; then
    echo "$s, listed failures that no longer happen (remove their lines):"; sed 's/^/  /' "$logs/$s.gone"
  fi
done
printf '%-11s %-44s %6s  %s\n' step result time log
printf '%s\n' "${table[@]}"
[ -z "$notrun" ] || echo "not run:$notrun"
if [ $fail != 0 ]; then echo "GATE FAIL"; exit 1; fi
if [ -n "$notrun" ]; then echo "GATE INCOMPLETE, not run:$notrun"; exit 3; fi
echo "GATE PASS"; exit 0
