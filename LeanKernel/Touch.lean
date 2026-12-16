import LeanKernel.Roll

/-!
# Envelopes as large patches

In this file we find where a body touches the volume it sweeps, as a few large patches.

A line along one of the three coordinates crosses that surface a fixed number of times, and often each crossing
continues over the whole range of the other two coordinates. Such a crossing is a branch, and it is one patch if it
stays inside the cube. Where a branch leaves through an end of the coordinate it is solved for, we split it along that
end, so that a patch ends where the surface does, as those of `level3` do. Anything that is not such a branch is left
to `level3`. Nothing is guessed: each branch is traced over a grid and has to account for every zero found there.

## Main definitions

* `LeanKernel.Net.branches`: the surface where a function is zero, as its branches.
* `LeanKernel.Net.Skin.comesTo`: whether a surface may reach a solid.

## Tags

envelope, sweep, implicit surface, branch, root finding
-/
namespace LeanKernel.Net
open scoped FloatConst

/-- `zeroFrom g x` is a zero of `g` found starting from `x` nearby, with steps of at most a twentieth. -/
def zeroFrom (g : Float → Float) (x : Float) : Option Float := Id.run do
  let h := 1e-5
  let mut x := x
  let mut was := 1e300
  for _ in [0:40] do
    let e := g x * (2 * h) / (g (x + h) - g (x - h))
    if !e.isFinite then return none
    x := x - max (-0.05) (min 0.05 e)
    -- We stop when the step is tiny, or as close as rounding allows once a step comes no closer than the last.
    if e.abs < 1e-12 || (e.abs < 1e-7 && e.abs ≥ 0.5 * was) then return some x
    was := e.abs
  return none

/-- `tableAt n l a b` reads the table `l` over two parameters, with `n` cells each way, at `(a, b)`. It is bilinear
between its points and extrapolated beyond them. -/
def tableAt (n : Nat) (l : Array Float) (a b : Float) : Float :=
  let i := min (n - 1) (a * n.real).floor.toUInt64.toNat; let j := min (n - 1) (b * n.real).floor.toUInt64.toNat
  let x := a * n.real - i.real; let y := b * n.real - j.real
  let k := i * (n + 1) + j
  (l[k]! * (1 - y) + l[k + 1]! * y) * (1 - x) + (l[k + n + 1]! * (1 - y) + l[k + n + 2]! * y) * x

/-- `branchFrom g n k x` is the branch through the zero `x` at the point `k` of such a grid, at all the grid's points.
The search at each point starts from a linear continuation of the ones before it. It may also go past 0 and 1, so the
function must be defined there. -/
def branchFrom (g : Pt → Float) (n k : Nat) (x : Float) : Option (Array Float) := do
  let w := n + 1
  let walk : Array Float → (Nat → Nat) → Nat → Option (Array Float) := fun l at_ many =>
    (Array.range many).foldlM (init := l) fun (l : Array Float) (r : Nat) =>
      let a := l[at_ r]!
      let x := if r = 0 then a else 2 * a - l[at_ (r - 1)]!
      let q := at_ (r + 1)
      match zeroFrom (fun (c : Float) => g ⟨(q / w).real / n.real, (q % w).real / n.real, c⟩) x with
      | some y => if (y - x).abs < 0.3 then some (l.set! q y) else none
      | none => none
  let i := k / w; let j := k % w
  let l : Array Float := (Array.replicate (w * w) 0.0).set! k x
  let l ← walk l (fun (r : Nat) => k + r) (n - j)
  let l ← walk l (fun (r : Nat) => k - r) j
  (Array.range w).foldlM (init := l) fun (l : Array Float) (c : Nat) => do
    let l ← walk l (fun (r : Nat) => i * w + c + r * w) (n - i)
    walk l (fun (r : Nat) => i * w + c - r * w) i

/-- `branchParts g n l` gives the parts of the branch `l` that lie inside the cube. Where the branch leaves the cube, it
must be monotonic along one of the two parameters. Then for each value of the other it is inside from one point to
another, and it is split where the ends that those points lie on change. -/
def branchParts (g : Pt → Float) (n : Nat) (l : Array Float) : Option (Array (Float → Float → Pt)) := Id.run do
  let w := n + 1
  let whole := l.all fun (x : Float) => x ≥ 0 && x ≤ 1
  let flipped : Array Float := (Array.range (w * w)).map fun (k : Nat) => l[k % w * w + k / w]!
  let goes := fun (l : Array Float) =>
    let up : Bool := l[n]! > l[0]!
    (Array.range w).all fun (i : Nat) => (Array.range n).all fun (j : Nat) => (l[i * w + j + 1]! > l[i * w + j]! : Bool) == up
  let swap := !whole && !goes l
  if swap && !goes flipped then return none
  -- By the number `a` of its sides, and `b` along which it leaves.
  let l := if swap then flipped else l
  let put := fun (a b c : Float) => if swap then (⟨b, a, c⟩ : Pt) else ⟨a, b, c⟩
  let tell := fun (a b : Float) => let x := tableAt n l a b; (zeroFrom (fun (c : Float) => g (put a b c)) x).getD x
  if whole then return some #[fun (u v : Float) => put u v (tell u v)]
  -- `leaves a t` is where along `b` the branch reaches an end of the coordinate it is solved for.
  let leaves := fun (a t : Float) =>
    let at_ := fun (j : Nat) => tableAt n l a (j.real / n.real) - t
    let x := match (Array.range n).find? fun (j : Nat) => at_ j * at_ (j + 1) ≤ 0 with
      | some j => (j.real + at_ j / (at_ j - at_ (j + 1))) / n.real
      | none => if (at_ 0).abs < (at_ n).abs then 0.0 else 1.0
    (zeroFrom (fun (b : Float) => g (put a b t)) x).getD x
  let mut cuts : Array Float := #[0]
  for (b, j) in #[((0.0 : Float), 0), (1.0, n)] do
    for t in (#[0.0, 1.0] : Array Float) do
      for i in [0:n] do
        let up : Bool := l[i * w + j]! > t
        if up == (l[(i + 1) * w + j]! > t : Bool) then continue
        let mut p := i.real / n.real; let mut q := (i + 1).real / n.real
        for _ in [0:50] do
          let m := (p + q) / 2
          if (tell m b > t : Bool) == up then p := m else q := m
        cuts := cuts.push ((p + q) / 2)
  cuts := (cuts.push 1).qsort (· < ·)
  let mut out : Array (Float → Float → Pt) := #[]
  for i in [1:cuts.size] do
    let a0 := cuts[i - 1]!; let a1 := cuts[i]!
    if a1 - a0 < 1e-9 then continue
    let x := tell ((a0 + a1) / 2) 0; let y := tell ((a0 + a1) / 2) 1
    if max x y ≤ 0 || min x y ≥ 1 then continue
    let stop := fun (x : Float) => if x < 0 then some (0.0 : Float) else if x > 1 then some 1.0 else none
    let lo := stop x; let hi := stop y
    out := out.push fun (s q : Float) =>
      let a := a0 + (a1 - a0) * s
      let from_ := match lo with | some t => leaves a t | none => 0
      let to := match hi with | some t => leaves a t | none => 1
      let b := from_ + (to - from_) * q
      put a b (match (if q == 0 then lo else if q == 1 then hi else none) with | some t => t | none => tell a b)
  return some out

/-- `branches g` is the surface in the unit cube where `g` is zero, as its branches along the third coordinate, if it
is nothing else. It is `none` if a branch cannot be traced, or if a zero at the grid points is left over that lies on
none of them. -/
def branches (g : Pt → Float) : Option (Array (Float → Float → Pt)) := do
  let n := 16; let m := 32
  let w := n + 1
  let mut left : Array (Array Float) ← (Array.range (w * w)).mapM fun (k : Nat) =>
    let f := fun (c : Float) => g ⟨(k / w).real / n.real, (k % w).real / n.real, c⟩
    let up := (Array.range (m + 1)).map fun (i : Nat) => (f (i.real / m.real) ≥ 0 : Bool)
    ((Array.range m).filter fun (i : Nat) => up[i]! != up[i + 1]!).mapM fun (i : Nat) =>
      let x := (i.real + 0.5) / m.real
      match zeroFrom f x with
      | some y => if (y - x).abs < 0.6 / m.real then some y else none
      | none => none
  let mut out : Array (Float → Float → Pt) := #[]
  for _ in [0:32] do
    let some k := (Array.range left.size).find? fun (k : Nat) => !left[k]!.isEmpty | break
    let l ← branchFrom g n k left[k]![0]!
    for q in [0:l.size] do
      let x := l[q]!
      let rest := left[q]!.filter fun (y : Float) => (x - y).abs > 1e-6
      -- A zero inside the cube must be one of those found, and on no other branch.
      if x > 1e-6 && x < 1 - 1e-6 && rest.size = left[q]!.size then none
      left := left.set! q rest
    out := out ++ (← branchParts g n l)
  if out.isEmpty || left.any (fun (l : Array Float) => !l.isEmpty) then none
  return out

/-- `s.places` gives sample points of the surface `s`, and the largest distance from one to the next. -/
def Skin.places (s : Skin) : Array Pt × Float :=
  let n := 8
  let l := (Array.range (n + 1)).map fun (i : Nat) => (Array.range (n + 1)).map fun (j : Nat) => s.at_ (i.real / n.real) (j.real / n.real)
  let step := (Array.range (n + 1)).foldl (init := (0.0 : Float)) fun (d : Float) (i : Nat) => (Array.range n).foldl (init := d) fun (d : Float) (j : Nat) =>
    max d (max (l[i]![j + 1]! - l[i]![j]!).len (l[j + 1]![i]! - l[j]![i]!).len)
  (l.flatten, step)

/-- `s.comesTo side` holds when the surface `s` may reach a solid that is no nearer to a point than `side` gives there.
We check piece by piece. A piece that may reach the solid, judging by its size, is checked by its four quarters, until
they are small. -/
def Skin.comesTo (s : Skin) (side : Pt → Float) : Bool := Id.run do
  let n := 8
  let mut todo : Array (Nat × Nat × Nat) := (Array.range (n * n)).map fun (k : Nat) => (n, k / n, k % n)
  -- There are no more iterations than there are pieces down to the smallest.
  for _ in [0:n * n * 85] do
    let some (m, i, j) := todo.back? | return false
    todo := todo.pop
    let at_ := fun (a b : Float) => s.at_ ((i.real + a) / m.real) ((j.real + b) / m.real)
    let o := at_ 0.5 0.5
    let far := (#[(0.0, 0.0), (0, 0.5), (0, 1), (0.5, 0), (0.5, 1), (1, 0), (1, 0.5), (1, 1)] : Array (Float × Float)).foldl
      (init := (0.0 : Float)) fun (d : Float) ((a, b) : Float × Float) => max d (at_ a b - o).len
    -- We allow half as far again as its boundary, in case that bulges.
    if side o ≥ 1.5 * far then continue
    if m ≥ 8 * n then return true
    todo := todo ++ #[(2 * m, 2 * i, 2 * j), (2 * m, 2 * i, 2 * j + 1), (2 * m, 2 * i + 1, 2 * j), (2 * m, 2 * i + 1, 2 * j + 1)]
  return true
/-- `s.isWithin side` holds when the surface `s` lies entirely inside a solid that extends around a point as far as
`side` is negative there. -/
def Skin.isWithin (s : Skin) (side : Pt → Float) : Bool :=
  let (l, step) := s.places; l.all fun (p : Pt) => side p < -step

end LeanKernel.Net
