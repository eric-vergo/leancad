import LeanKernel

/-!
# The Menger sponge in a ball

    lake exe sponge out.png

A cube is split into 27 cubes, and the center cube and the six that share a face with it are removed. The same is done
to each of the 20 cubes that remain, and so on. From a volume of 27, a volume of `27 (20/27)ⁿ` remains after `n` steps,
which tends to zero.

## Main definitions

* `Examples.sponge`: the sponge after `n` steps.
* `Examples.spongeInBall`: the part of it inside a ball of radius 2.

## Tags

Menger sponge, fractal, ball, volume
-/

open LeanKernel Solid

namespace Examples

def cube : Solid := block (vec (-3 / 2) (-3 / 2) (-3 / 2)) (vec (3 / 2) (3 / 2) (3 / 2))

/-- `bars n` are the bars that step `n` removes. They are square bars straight through the cube along each of the
three axes, each centered in one of `3ⁿ⁻¹` by `3ⁿ⁻¹` squares. -/
def bars (n : Nat) : List Solid :=
  let w : Rat := 3 / (3 ^ n : Nat)
  let starts := (List.range (3 ^ (n - 1))).map fun (i : Nat) => (-3 / 2 + w + 3 * w * i : Rat)
  starts.flatMap fun a => starts.flatMap fun b =>
    let (a, b, c, d) := (Surd.ofRat a, Surd.ofRat b, Surd.ofRat (a + w), Surd.ofRat (b + w))
    [block (vec a b (-2)) (vec c d 2), block (vec a (-2) b) (vec c 2 d), block (vec (-2) a b) (vec 2 c d)]

def sponge : Nat → Solid
  | 0 => cube
  | n + 1 => cuts (sponge n) (bars (n + 1))

/-- `spongeInBall n` is the part of `sponge n` inside a ball of radius 2, which cuts away the sponge's vertices and
edges. -/
def spongeInBall (n : Nat) : Solid := sponge n ∩ ball (vec 0 0 0) 2

end Examples

open Examples in
def main (args : List String) : IO UInt32 := do
  for n in [0, 1, 2] do
    if let .ok r := (sponge n).report then IO.println s!"after {n} steps     {r.volume}"
  for n in [0, 1, 2] do
    if let .ok r := (spongeInBall n).report then IO.println s!"after {n}, in the ball {r.volume}, about {(r.volume.decimal? 6).getD ""}"
  match (spongeInBall 3).picture (vec (-1) (-1) (-1)) 560 with
  | .ok (png, v) =>
    IO.FS.writeBinFile (args.headD "sponge.png") png
    IO.println s!"after 3, in the ball about {v}, by the picture's lines"
    return 0
  | .error why => IO.eprintln why; return 1
