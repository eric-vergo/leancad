"""Checks that no kernel file gains raw tolerance literals such as 1e-6. Each such tolerance should instead be named in
Tol.lean, with what it is and why it has its size (issue #10). The counts below may only decrease; lower a file's count
when its literals are removed."""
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
