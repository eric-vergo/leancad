"""No file of the kernel gets more numbers like 1e-6 than it has: each such tolerance is to have a name in Tol.lean, with
what it is and why it is as large as it is (issue #10). The counts below may only go down; lower one when a file's go."""
import pathlib, re, sys

held = {
    "Net.lean": 253, "Carry.lean": 89, "Sweep.lean": 35, "Trace.lean": 34, "Closed.lean": 22, "Roll.lean": 20,
    "Follow.lean": 20, "Loft.lean": 17, "Mould.lean": 14, "Blend.lean": 11, "Offset.lean": 10, "Bodies.lean": 9,
    "Thread.lean": 8, "Step.lean": 7, "Touch.lean": 7, "Knit.lean": 5, "Edit.lean": 2, "Cast.lean": 2, "Around.lean": 2,
    "Pipe.lean": 1, "Fit.lean": 1,
}
literal = re.compile(r"\b[0-9.]+e-[0-9]+\b")
more = []
for f in sorted(pathlib.Path("LeanKernel").glob("*.lean")):
    n = len(literal.findall(f.read_text()))
    if n > held.get(f.name, 0):
        more.append(f"{f}: {n} raw tolerances, {held.get(f.name, 0)} at most; name the new ones in Tol.lean")
    elif n < held.get(f.name, 0):
        print(f"{f}: {n} now, fewer than {held[f.name]}: lower its count here")
print("\n".join(more) or "no raw tolerance more than there were")
sys.exit(1 if more else 0)
