"""bench.py PART PARTS, in brep-bench's folder: the cases its results say leancad passes, run again
by its own harness, every PARTS-th from PART on. It fails where one does not pass now."""
import json
import subprocess
import sys

RESULTS = "results/leancad.json"


def outcomes():
    with open(RESULTS) as f:
        return {c["case"]: c for c in json.load(f)["cases"]}


part, parts = map(int, sys.argv[1:])
passed = [case for case, c in outcomes().items() if c["outcome"] == "pass"][part::parts]
with open("plan.json", "w") as f:
    json.dump({"full": False, "run": {"leancad": passed}}, f)
# what is asked is whether they pass, not how fast: the limits are wide, for a slower machine
subprocess.run([sys.executable, "harness/run.py", "--plan", "plan.json",
                "--timeout", "300", "--mass-timeout", "120"], check=True)
now = outcomes()
lost = [now[case] for case in passed if now[case]["outcome"] != "pass"]
for c in lost:
    print(f"::error title={c['case']}::passed before, now {c['outcome']}: {' '.join(c['why'].split())}")
print(f"{len(passed) - len(lost)} of the {len(passed)} cases that passed before pass")
sys.exit(bool(lost))
