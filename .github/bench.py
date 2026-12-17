"""Run in brep-bench's folder after its harness has run every case. The script fails if a case that passed in
the results committed there, in results/leancad.json, does not pass in the new ones."""
import json
import subprocess
import sys

RESULTS = "results/leancad.json"


def outcomes(text):
    return {c["case"]: c for c in json.loads(text)["cases"]}


before = outcomes(subprocess.run(["git", "show", f"HEAD:{RESULTS}"], check=True,
                                 capture_output=True, text=True).stdout)
with open(RESULTS) as f:
    now = outcomes(f.read())
passed = [case for case, c in before.items() if c["outcome"] == "pass" and case in now]
lost = [now[case] for case in passed if now[case]["outcome"] != "pass"]
for c in lost:
    print(f"::error title={c['case']}::passed before, now {c['outcome']}: {' '.join(c['why'].split())}")
gained = [case for case, c in now.items()
          if c["outcome"] == "pass" and before.get(case, {}).get("outcome") != "pass"]
print(f"{len(passed) - len(lost)} of the {len(passed)} cases that passed before pass; "
      f"{len(gained)} pass that did not: {' '.join(gained) or 'none'}")
sys.exit(bool(lost))
