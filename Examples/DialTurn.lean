import LeanKernel.Ops

/-!
# Placing an outline on a dial

One pitch is an exact turn. The axes and the origin of each cell turn together.
-/

namespace LeanKernel.Dial

/-- Move the mark out by `n` along its own x-axis, then turn its frame through `k` pitches.
A pitch the kernel cannot write in roots is refused. -/
def place {n : Nat} (k : Fin n) (s : Solid) : Res Solid :=
  match rooted (360 / (n : Rat)) with
  | none => refuse .unsupported "The dial pitch has no exact turn in the kernel"
  | some pitch =>
    let (c, d) := Val.power false pitch k.val
    let r := Surd.ofRat n
    s.placed (vec (r * c) (r * d) 0) (vec c d 0) (vec (-d) c 0) (vec 0 0 1)

end LeanKernel.Dial
