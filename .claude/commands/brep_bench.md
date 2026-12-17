we will run this current branch against brep bench.

ensure https://github.com/rvdende/brep-bench main is up to date with upstream (https://github.com/bmander/brep-bench).
clone it to ~/work/brep-bench, beside this repository, or pull main if it is there.

the leancad runner is kernels/leancad there. its dev/ scripts (go.sh, official.sh, publish.sh, whole.sh, run.py, …) build
the leancad checked out at ~/work/leancad, so check this branch out there first. upstream does not carry dev/: if it is
missing, restore it from the fork's branch backup/main-2026-12-17 (kept untracked).

if there are new cases in brep-bench we have not added yet for leancad (cases/*.md there; kernels/leancad/cases and
registry.lean in the runner; BrepBench/ here, a file per case, held to the case's formula), add them. an expected value
comes from the case's formula or a derivation of our own, never from a kernel's output.

run the bench by the official runner and build the site: `./bench.sh site` from this repository (`./bench.sh site NAME`
for one case or every case with that word in its name). show me the tally beside the last run's, every case whose
outcome changed, and the local url: http://localhost:8410/kernel.html?k=leancad (if nothing serves it, serve
~/work/brep-bench/site on port 8410 with `python3 -m http.server 8410`).

if we have any missing cases add them and rerun those.
