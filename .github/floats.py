"""Checks that the part of the kernel the tests reach through imports uses floats no more than it does now.

The tested path is every module the test cases import, together with what those modules import. Each module on it that
mentions `Float` is listed in `KNOWN` with the number of mentions. The check fails when a module with floats joins the
path, or when a module mentions them more often than listed. When a module mentions them less often, or leaves the
path, its entry should be lowered or removed.

Only imports of `LeanKernel` modules are followed, so what a test reaches through another module, such as one of `Examples`, is not counted.
"""
import glob, os, re, sys

# In Tight and TightGraph floats propose where to cut a cell and which graph to try, and whole numbers bound the error. In Upon they
# propose a path along a surface, and whole numbers bound how far a curve is from it. In LoftUpon and Reread they propose which part of a
# loft's skin a curve or a surface follows, and whole numbers bound how far it is from that part.
KNOWN = {"Trace": 84, "Step": 71, "Fit": 34, "LoftUpon": 32, "Upon": 25, "TightGraph": 24, "Tight": 16, "Tol": 12, "Brep": 10, "Curve": 5, "Measure": 4, "Reread": 4}

def imports(path):
    return re.findall(r"^import (LeanKernel[\w.]*)", open(path).read(), re.M)

todo = [m for f in glob.glob("BrepBench/**/*.lean", recursive=True) + glob.glob("Tests/**/*.lean", recursive=True) + ["BrepBench.lean", "Tests.lean"] for m in imports(f)]
seen = set()
while todo:
    m = todo.pop()
    path = m.replace(".", "/") + ".lean"
    if m in seen or not os.path.exists(path):
        continue
    seen.add(m)
    todo += imports(path)

bad = False
now = {}
for m in sorted(seen):
    n = len(re.findall(r"\bFloat\b", open(m.replace(".", "/") + ".lean").read()))
    if n:
        now[m.split(".")[-1]] = n
for name, n in sorted(now.items()):
    was = KNOWN.get(name)
    if was is None:
        print(f"LeanKernel/{name}.lean: on the tested path with {n} floats, and none were there")
        bad = True
    elif n > was:
        print(f"LeanKernel/{name}.lean: {n} floats on the tested path, more than {was}")
        bad = True
    elif n < was:
        print(f"LeanKernel/{name}.lean: {n} now, fewer than {was}: lower its count here")
for name in KNOWN:
    if name not in now:
        print(f"LeanKernel/{name}.lean: off the tested path, or no floats now: take it off here")
print(f"{len(seen)} modules on the tested path, {sum(now.values())} floats in {len(now)} of them")
sys.exit(1 if bad else 0)
