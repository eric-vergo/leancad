"""What the tests reach of the kernel, by imports, and how much of that is in floats: it must not grow.

Every module the test cases import, and what those import, is the tested path. Each one there that names `Float` is
listed below with how many times; a module that comes onto the path with floats, or one that names them more often,
fails this. One that names them less, or leaves the path, is to be lowered or taken off here.
"""
import glob, os, re, sys

KNOWN = {"Trace": 85, "Step": 34, "Fit": 34, "Brep": 10, "Curve": 6, "Tol": 5, "Measure": 4}

def imports(path):
    return re.findall(r"^import (LeanKernel[\w.]*)", open(path).read(), re.M)

todo = [m for f in glob.glob("BrepBench/**/*.lean", recursive=True) + ["BrepBench.lean", "Tests.lean"] for m in imports(f)]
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
