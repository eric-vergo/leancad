import LeanKernel.Edit
import LeanKernel.Skin
import Proofs.Space
import Proofs.Specs

/-!
# Chamfers, rounds, offsets and shells: the statements

In this file we state what the kernel's chamfers, rounds, offsets and shells make of the solids that an ordinary part
has: along a straight edge between two flat faces, along the rim of a cylinder, and for a block or a convex solid. Each
statement gives the regularized point set of the result (`Solid.regular`), the closure of the interior of its points.

As in `Proofs/Specs.lean`, each statement is a `Prop`. One is proved by the theorem named after it with `_holds`, and
one without such a theorem is a goal. `shrunkConvex` is proved, in `Proofs/Shrunk.lean`; the others are goals. Of
`chamferTakes` these cases are proved, for solids of flat faces:

* in `Proofs/ChamferTaken.lean`, every solid whose boundary tells its edges right (`EdgesToldFor`);
* in `Proofs/EdgeReads.lean`, every edge that passes an exact test of what the kernel reads of it;
* in `Proofs/Rounded.lean`, one edge of one block with no such condition, and there one round too.

## How an edge is described

An edge is described by its *corner*, the region between its two faces, on the side where they meet at less than half a
turn. At a convex edge the solid is the corner, near the edge, and the change takes a part of the corner away. At a
concave edge the solid is everything but the corner, and the change fills the same part of it. So one set serves both:

* a chamfer changes the points of the corner on the edge's side of the plane, or the cone, through the two lines at the
  given distances from the edge;
* a round changes the points of the corner that no ball of its radius in the corner reaches (`cusp`).

## Main definitions

* `LeanKernel.Spec.StraightEdge`, `LeanKernel.Spec.RimEdge`: a straight edge between two flat faces; a whole circle
  between a flat face and the wall of a cylinder square to it.
* `LeanKernel.Spec.cusp`: what the balls of one radius in a region do not reach.
* `LeanKernel.Spec.IsFace`: a flat face of a convex solid.

## Main statements

* Straight edges: `chamferTakes`, `roundTakes` where the edge ends square, `chamferTakesConvex`, `roundTakesConvex`
  where flat faces end it aslant, `chamferFills`, `roundFills` at a concave edge.
* Rims of cylinders: `chamferRim`, `roundRim`.
* Offsets: `sharplyFlat`, `shrunkConvex`, `grownBlock`.
* Shells: `shellConvex`, `shellBlock`, `hollowedBlock`, `wrappedBlock`.
* What the kernel's boundary tells the operations: `edgesTold`, `facesShown`, which say it of every solid, and
  `EdgesToldFor`, `FacesShownFor` of one. `EdgeTold` says it of one call of the kernel.

## What is not covered

Edges that end at a curved face, or aslant at a concave edge; edges that run on smoothly into another; a change along
several edges, and what it leaves where they meet; an edge between a flat face and a curved one other than a whole rim;
rounds that roll on past the edge's faces; openings of a shell of any solid but a block. The general goals `filleted`,
`bevelled` and `grown`, and `hollowed` and `wrapped` for shells with no opening, are in `Proofs/Specs.lean`.

## Tags

specification, chamfer, fillet, rolling ball, offset, shell
-/

open Metric Set Topology

namespace LeanKernel.Spec

/-- What an operation leaves of a set, regularized: the closure of the interior. -/
def reg (A : Set Space) : Set Space := closure (interior A)

/-- The points of the region `V` that no ball of radius `r` in `V` reaches. -/
def cusp (r : ℝ) (V : Set Space) : Set Space := {x ∈ V | ∀ c, closedBall c r ⊆ V → x ∉ closedBall c r}

/-- Of the two faces of an edge of `s`, `first` takes the one on which `F` lies and not the one on which `G` lies. It is
asked about each surface as it faces out of the solid (`Surf.facingOut`), also where that surface is written with other
numbers (`Surf.same`), as the kernel's boundary can have it. The solid is inside the surface of the one face where the
other face goes inside from it, if the edge is convex, or outside, if it is concave. -/
def TakesFirst (s : Solid) (first : Surf → Bool) (F G : Set Space) (convex : Bool) : Prop :=
  ∀ g ∈ s.surfsOf, ∀ f, f.Fit → g.same f = some false → ∀ out : Bool,
    let faces := fun A B : Set Space => (∀ x ∈ A, g.sideAt (coords x) = 0) ∧
      ∀ x ∈ B, g.sideAt (coords x) ≠ 0 → (f.sideAt (coords x) < 0 ↔ out = convex)
    (faces F G → first (f.facingOut out) = true) ∧ (faces G F → first (f.facingOut out) = false)

/-! ### Straight edges between two flat faces -/

/-- The point beside the edge from `p` to `q` at `τ` of its length, `α` along the first face and `β` along the second,
where `u₁` and `u₂` are the directions from the edge into the faces. -/
def beside (p q u₁ u₂ : Space) (τ α β : ℝ) : Space := p + τ • (q - p) + α • u₁ + β • u₂

/-- The corner between two flat faces, which goes on past the ends of the edge. -/
def corner (p q u₁ u₂ : Space) : Set Space := {x | ∃ τ α β, 0 ≤ α ∧ 0 ≤ β ∧ x = beside p q u₁ u₂ τ α β}

/-- The part of the corner that a chamfer changes, `d` along the first face and `e` along the second: the points on the
edge's side of `α / d + β / e = 1`. -/
def chamferPrism (p q u₁ u₂ : Space) (d e : ℝ) : Set Space :=
  {x | ∃ τ α β, 0 ≤ α ∧ 0 ≤ β ∧ α / d + β / e < 1 ∧ x = beside p q u₁ u₂ τ α β}

/-- The points between the two planes through `p` and `q` square to the segment between them. -/
def slabOf (p q : Space) : Set Space := {x | inner ℝ (x - p) (q - p) ∈ Icc 0 (‖q - p‖ ^ 2)}

/-- The segment from `p` to `q` is an edge of `s` between two flat faces, which leave it in the directions `u₁` and
`u₂`, and `m` is its middle. Near each point between its ends, `s` is the corner, or everything but the inside of the
corner if the edge is concave, and near the ends it is not. -/
structure StraightEdge (s : Solid) (m : P3) (p q u₁ u₂ : Space) (convex : Bool) : Prop where
  ne : p ≠ q
  unit₁ : ‖u₁‖ = 1
  unit₂ : ‖u₂‖ = 1
  square₁ : inner ℝ u₁ (q - p) = 0
  square₂ : inner ℝ u₂ (q - p) = 0
  independent : LinearIndependent ℝ ![u₁, u₂]
  middle : m.toSpace = midpoint ℝ p q
  near : ∀ x ∈ openSegment ℝ p q, ∀ᶠ y in 𝓝 x,
    y ∈ s.regular ↔ if convex then y ∈ corner p q u₁ u₂ else y ∉ interior (corner p q u₁ u₂)
  ends : ∀ x ∈ ({p, q} : Set Space), ¬ ∀ᶠ y in 𝓝 x,
    (y ∈ s.regular ↔ if convex then y ∈ corner p q u₁ u₂ else y ∉ interior (corner p q u₁ u₂))

/-- The concave edge from `p` to `q` ends square at `q`: near `q`, `s` is everything but the inside of the corner up
to the plane through `q` square to the edge, and past that plane it does not change along the edge. So it is at the
side of a step and at the floor of a pocket. A face aslant to the edge there would end the fill too. -/
def EndsSquare (s : Solid) (p q u₁ u₂ : Space) : Prop := ∀ᶠ x in 𝓝 q,
  (inner ℝ (x - q) (q - p) < 0 → (x ∈ s.regular ↔ x ∉ interior (corner p q u₁ u₂))) ∧
  ∀ᶠ y in 𝓝 q, 0 < inner ℝ (x - q) (q - p) → 0 < inner ℝ (y - q) (q - p) → (∃ c : ℝ, y - x = c • (q - p)) →
    (x ∈ s.regular ↔ y ∈ s.regular)

/-- Every surface of `s` is a plane. -/
def Flat (s : Solid) : Prop := ∀ f ∈ s.surfsOf, ∃ n d, f = .plane n d

/-- **A chamfer of a convex edge that ends square**, on the solid `s`. All that `s` has in the part of the corner that
the chamfer changes lies between the edge's ends. Then the chamfer takes that part away, and nothing else. The rest of
`s` is free: it can have holes, also through the chamfer. -/
def ChamferTakesFor (s : Solid) : Prop := ∀ (t : Solid) (pick : P3 → Bool) (first : Surf → Bool) (d e : Surd) (m : P3)
  (p q u₁ u₂ : Space), d.Fit → e.Fit → 0 < d.val → 0 < e.val → StraightEdge s m p q u₁ u₂ true →
  (∀ x, pick x = true ↔ x = m) →
  TakesFirst s first {x | ∃ τ α, 0 ≤ α ∧ x = beside p q u₁ u₂ τ α 0} {x | ∃ τ β, 0 ≤ β ∧ x = beside p q u₁ u₂ τ 0 β}
    true →
  let C := chamferPrism p q u₁ u₂ d.val e.val
  interior s.regular ∩ C ⊆ slabOf p q →
  s.bevelled pick first (.two d e) = .ok t → t.exactness ≠ .approximate → t.regular = reg (s.regular \ C)

/-- **A chamfer of a convex edge that ends square** takes away what it should, on every solid. -/
def chamferTakes : Prop := ∀ s : Solid, s.Fit → s.Proper → ChamferTakesFor s

/-- **A round of a convex edge that ends square.** As for `ChamferTakesFor`, with what the balls in the corner do not
reach for the part that is changed. As far as that part goes along the two faces, `s` ends there. Where it rises past
a face, as at a step, the ball rolls on over the turn, and the round is another. -/
def roundTakes : Prop := ∀ (s t : Solid) (pick : P3 → Bool) (r : Surd) (m : P3) (p q u₁ u₂ : Space), s.Fit → s.Proper →
  r.Fit → 0 < r.val → StraightEdge s m p q u₁ u₂ true → (∀ x, pick x = true ↔ x = m) →
  let C := cusp r.val (corner p q u₁ u₂)
  interior s.regular ∩ C ⊆ slabOf p q → closure C ∩ frontier (corner p q u₁ u₂) ∩ s.regular ⊆ frontier s.regular →
  s.filleted pick r = .ok t → t.exactness ≠ .approximate → t.regular = reg (s.regular \ C)

/-- **A chamfer of a convex edge between flat faces that end it aslant**, as on a wedge or a pyramid. All faces of `s`
are flat, what `s` has in the changed part of the corner is convex, and near the edge's ends `s` lies in the corner.
Then the chamfer takes that part away up to the faces that end it. -/
def chamferTakesConvex : Prop := ∀ (s t : Solid) (pick : P3 → Bool) (first : Surf → Bool) (d e : Surd) (m : P3)
  (p q u₁ u₂ : Space), s.Fit → s.Proper → d.Fit → e.Fit → 0 < d.val → 0 < e.val → StraightEdge s m p q u₁ u₂ true →
  (∀ x, pick x = true ↔ x = m) →
  TakesFirst s first {x | ∃ τ α, 0 ≤ α ∧ x = beside p q u₁ u₂ τ α 0} {x | ∃ τ β, 0 ≤ β ∧ x = beside p q u₁ u₂ τ 0 β}
    true →
  let C := chamferPrism p q u₁ u₂ d.val e.val
  Flat s → Convex ℝ (s.regular ∩ C) → (∀ x ∈ ({p, q} : Set Space), ∀ᶠ y in 𝓝 x, y ∈ s.regular → y ∈ corner p q u₁ u₂) →
  s.bevelled pick first (.two d e) = .ok t → t.regular = reg (s.regular \ C)

/-- **A round of a convex edge between flat faces that end it aslant.** As for `chamferTakesConvex`; the convex part is
that in the convex hull of what is changed, up to the plane through the lines where the round touches the faces. As in
`roundTakes`, `s` ends at the faces as far as that goes. -/
def roundTakesConvex : Prop := ∀ (s t : Solid) (pick : P3 → Bool) (r : Surd) (m : P3) (p q u₁ u₂ : Space), s.Fit →
  s.Proper → r.Fit → 0 < r.val → StraightEdge s m p q u₁ u₂ true → (∀ x, pick x = true ↔ x = m) →
  let C := cusp r.val (corner p q u₁ u₂)
  Flat s → Convex ℝ (s.regular ∩ convexHull ℝ C) →
  closure C ∩ frontier (corner p q u₁ u₂) ∩ s.regular ⊆ frontier s.regular →
  (∀ x ∈ ({p, q} : Set Space), ∀ᶠ y in 𝓝 x, y ∈ s.regular → y ∈ corner p q u₁ u₂) →
  s.filleted pick r = .ok t → t.regular = reg (s.regular \ C)

/-- **A chamfer of a concave edge that ends square** fills the part of the corner that it changes, between the planes
square to the edge at its ends, and nothing else. -/
def chamferFills : Prop := ∀ (s t : Solid) (pick : P3 → Bool) (first : Surf → Bool) (d e : Surd) (m : P3)
  (p q u₁ u₂ : Space), s.Fit → s.Proper → d.Fit → e.Fit → 0 < d.val → 0 < e.val → StraightEdge s m p q u₁ u₂ false →
  (∀ x, pick x = true ↔ x = m) →
  TakesFirst s first {x | ∃ τ α, 0 ≤ α ∧ x = beside p q u₁ u₂ τ α 0} {x | ∃ τ β, 0 ≤ β ∧ x = beside p q u₁ u₂ τ 0 β}
    false →
  EndsSquare s q p u₁ u₂ → EndsSquare s p q u₁ u₂ →
  s.bevelled pick first (.two d e) = .ok t → t.exactness ≠ .approximate →
  t.regular = s.regular ∪ closure (chamferPrism p q u₁ u₂ d.val e.val ∩ slabOf p q)

/-- **A round of a concave edge that ends square** fills what the balls in the corner do not reach, between the planes
square to the edge at its ends, and nothing else, where the edge's faces are as wide as the round. Over a narrower face
the ball rolls on, and the round is another. -/
def roundFills : Prop := ∀ (s t : Solid) (pick : P3 → Bool) (r : Surd) (m : P3) (p q u₁ u₂ : Space), s.Fit → s.Proper →
  r.Fit → 0 < r.val → StraightEdge s m p q u₁ u₂ false → (∀ x, pick x = true ↔ x = m) →
  EndsSquare s q p u₁ u₂ → EndsSquare s p q u₁ u₂ →
  let C := cusp r.val (corner p q u₁ u₂) ∩ slabOf p q
  closure C ∩ frontier (corner p q u₁ u₂) ⊆ s.regular →
  s.filleted pick r = .ok t → t.exactness ≠ .approximate → t.regular = s.regular ∪ closure C

/-! ### Rims of cylinders -/

/-- How far `x` is along the unit vector `a` from the plane through `c` square to it. -/
noncomputable def heightOver (c a x : Space) : ℝ := inner ℝ a (x - c)

/-- How far `x` is from the line through `c` along the unit vector `a`. -/
noncomputable def fromAxis (c a x : Space) : ℝ := ‖x - c - heightOver c a x • a‖

/-- The corner at a rim of radius `ρ`: the flat face goes in from the rim, or out from it if `out` holds, and the wall
goes from the rim along `a`. -/
def rimCorner (c a : Space) (ρ : ℝ) (out : Bool) : Set Space :=
  {x | 0 ≤ (if out then fromAxis c a x - ρ else ρ - fromAxis c a x) ∧ 0 ≤ heightOver c a x}

/-- The part of the corner at a rim that a chamfer changes, `d` along the flat face and `e` along the wall. -/
def chamferRing (c a : Space) (ρ : ℝ) (out : Bool) (d e : ℝ) : Set Space :=
  {x ∈ rimCorner c a ρ out | |fromAxis c a x - ρ| / d + heightOver c a x / e < 1}

/-- The whole circle of radius `ρ` about `c` square to `a` is an edge of `s` between a flat face and the wall of a
cylinder, and `m` is a point of it. A rod's end is convex and goes in from the rim, a hole's mouth is convex and goes
out from it, the foot of a boss is concave and goes out, and the floor of a hole is concave and goes in. -/
structure RimEdge (s : Solid) (m : P3) (c a : Space) (ρ : ℝ) (out convex : Bool) : Prop where
  unit : ‖a‖ = 1
  pos : 0 < ρ
  on : fromAxis c a m.toSpace = ρ ∧ heightOver c a m.toSpace = 0
  near : ∀ x, fromAxis c a x = ρ → heightOver c a x = 0 → ∀ᶠ y in 𝓝 x,
    (y ∈ s.regular ↔ if convex then y ∈ rimCorner c a ρ out else y ∉ interior (rimCorner c a ρ out))

/-- **A chamfer of a rim** takes the changed part of the corner away all round, or fills it at a concave rim, and
nothing else. -/
def chamferRim : Prop := ∀ (s t : Solid) (pick : P3 → Bool) (first : Surf → Bool) (d e : Surd) (m : P3) (c a : Space)
  (ρ : ℝ) (out convex : Bool), s.Fit → s.Proper → d.Fit → e.Fit → 0 < d.val → 0 < e.val → RimEdge s m c a ρ out convex →
  (∀ x, pick x = true ↔ x = m) →
  TakesFirst s first {x ∈ rimCorner c a ρ out | heightOver c a x = 0} {x ∈ rimCorner c a ρ out | fromAxis c a x = ρ}
    convex →
  s.bevelled pick first (.two d e) = .ok t → t.exactness ≠ .approximate →
  let C := chamferRing c a ρ out d.val e.val
  t.regular = if convex then reg (s.regular \ C) else s.regular ∪ closure C

/-- **A round of a rim** takes away, or fills at a concave rim, what the balls in the corner do not reach, all round,
and nothing else. At a concave rim, the edge's faces have to be as wide as the round, as in `roundFills`. -/
def roundRim : Prop := ∀ (s t : Solid) (pick : P3 → Bool) (r : Surd) (m : P3) (c a : Space) (ρ : ℝ) (out convex : Bool),
  s.Fit → s.Proper → r.Fit → 0 < r.val → RimEdge s m c a ρ out convex → (∀ x, pick x = true ↔ x = m) →
  let C := cusp r.val (rimCorner c a ρ out)
  (convex = false → closure C ∩ frontier (rimCorner c a ρ out) ⊆ s.regular) →
  s.filleted pick r = .ok t → t.exactness ≠ .approximate →
  t.regular = if convex then reg (s.regular \ C) else s.regular ∪ closure C

/-! ### Offsets -/

/-- The convex set `S` has a flat face in the plane `n · x = c`, with outward unit normal `n`: `S` is behind the
plane, and near some point of the plane it has all the plane's points. -/
def IsFace (S : Set Space) (n : Space) (c : ℝ) : Prop :=
  ‖n‖ = 1 ∧ (∀ x ∈ S, inner ℝ n x ≤ c) ∧ ∃ x, inner ℝ n x = c ∧ ∀ᶠ y in 𝓝 x, inner ℝ n y = c → y ∈ S

/-- The points of `S` at least `t` from its outside. -/
def deep (t : ℝ) (S : Set Space) : Set Space := {x | closedBall x t ⊆ S}

/-- The recipe is an intersection of insides of planes, balls and cylinders, and outsides of planes, so it is convex. -/
def ConvexRecipe : Solid → Prop
  | .prim sides _ => ∀ f ∈ sides, (∃ n d, f.1 = .plane n d) ∨
      f.2 = false ∧ ((∃ c r2, f.1 = .sphere c r2) ∨ ∃ c a r2, f.1 = .cyl c a r2)
  | .inter a b => ConvexRecipe a ∧ ConvexRecipe b
  | .note _ s => ConvexRecipe s
  | _ => False

/-- **A part of flat faces offset with sharp edges** is the points behind the planes of its faces moved outward by
`t`, or inward where `t` is negative. A plane of the recipe that the part only touches, or that is far from it, does
not count. -/
def sharplyFlat : Prop := ∀ (sides : List (Surf × Bool)) (box : Option Box) (u : Solid) (t : Surd),
  let s := Solid.prim sides box
  s.Fit → s.Proper → s.Boxed → Flat s → Bornology.IsBounded s.points → (interior s.points).Nonempty → t.Fit →
  s.sharply t (fun _ => false) = .ok u →
  u.regular = reg {x | ∀ n c, IsFace s.regular n c → inner ℝ n x ≤ c + t.val}

/-- **A convex solid shrunk** is its points at least `t` from its outside. No ball and no cylinder of the recipe is so
thin that nothing of it is left. -/
def shrunkConvex : Prop := ∀ (s u : Solid) (t : Surd), ConvexRecipe s → s.Fit → s.Proper → t.Fit → 0 < t.val →
  (∀ c r2, .sphere c r2 ∈ s.surfsOf → t.val ^ 2 < r2.val) → (∀ c a r2, .cyl c a r2 ∈ s.surfsOf → t.val ^ 2 < r2.val) →
  s.shrunk t = .ok u → u.regular = reg (deep t.val s.regular)

/-- The box of the points each of whose coordinates lies between two numbers. -/
def boxOf (lo hi : Fin 3 → ℝ) : Set Space := WithLp.ofLp ⁻¹' Icc lo hi

/-- **A block grown** is the points at most `t` from it, round at its edges and corners. -/
def grownBlock : Prop := ∀ (lo hi : P3) (u : Solid) (t : Surd), lo.Fit → hi.Fit → t.Fit → 0 < t.val →
  (Solid.block lo hi).grown t = .ok u → u.regular = cthickening t.val (boxOf lo.toSpace hi.toSpace)

/-! ### Shells -/

/-- **A closed shell of a convex solid** is its points less than `t` from its outside, and those just `t` from it. -/
def shellConvex : Prop := ∀ (s u : Solid) (t : Surd), ConvexRecipe s → s.Fit → s.Proper → s.Boxed →
  Bornology.IsBounded s.points → t.Fit → 0 < t.val → s.shell t (fun _ => false) = .ok u →
  u.regular = reg (s.regular \ deep t.val s.regular)

/-- The faces of a block that a shell leaves open: `low i` and `high i` say it of the lower and the upper face across
the axis `i`. -/
def blockOpening (lo hi : P3) (low high : Fin 3 → Bool) (f : Surf) : Bool :=
  let n := ![vec 1 0 0, vec 0 1 0, vec 0 0 1]
  (List.finRange 3).any fun i => (low i && Solid.facing (-(n i)) (-(n i).dot lo) f) ||
    (high i && Solid.facing (n i) ((n i).dot hi) f)

/-- What a wall of thickness `t` inside a block leaves hollow: the block less `t` at each face that is not open. -/
noncomputable def hollowOf (lo hi : Space) (low high : Fin 3 → Bool) (t : ℝ) : Set Space :=
  boxOf (fun i => if low i then lo i else lo i + t) (fun i => if high i then hi i else hi i - t)

/-- **A shell of a block**, with any of its faces open: the block less its hollow, which reaches the open faces. -/
def shellBlock : Prop := ∀ (lo hi : P3) (low high : Fin 3 → Bool) (u : Solid) (t : Surd), lo.Fit → hi.Fit → t.Fit →
  0 < t.val → (Solid.block lo hi).shell t (blockOpening lo hi low high) = .ok u →
  u.regular = reg (boxOf lo.toSpace hi.toSpace \ hollowOf lo.toSpace hi.toSpace low high t.val)

/-- **A block hollowed** is the same solid as its shell. -/
def hollowedBlock : Prop := ∀ (lo hi : P3) (low high : Fin 3 → Bool) (u : Solid) (t : Surd), lo.Fit → hi.Fit → t.Fit →
  0 < t.val → (Solid.block lo hi).hollowed t (blockOpening lo hi low high) = .ok u →
  u.regular = reg (boxOf lo.toSpace hi.toSpace \ hollowOf lo.toSpace hi.toSpace low high t.val)

/-- **A wall around a block**, with any of its faces open: the points outside the block at most `t` from it, round at
its edges, which go no further than the plane of each open face. -/
def wrappedBlock : Prop := ∀ (lo hi : P3) (low high : Fin 3 → Bool) (u : Solid) (t : Surd), lo.Fit → hi.Fit → t.Fit →
  0 < t.val → (Solid.block lo hi).wrapped t (blockOpening lo hi low high) = .ok u →
  u.regular = reg {x ∈ cthickening t.val (boxOf lo.toSpace hi.toSpace) \ boxOf lo.toSpace hi.toSpace |
    ∀ i, (low i = true → lo.toSpace i ≤ x i) ∧ (high i = true → x i ≤ hi.toSpace i)}

/-! ### What the boundary tells the operations -/

/-- A direction or a point of an edge's cross-section, as a vector of space. -/
noncomputable def across (c : Solid.Corner) (w : Solid.P2) : Space :=
  w.1.val • c.frame.2.1.toSpace + w.2.val • c.frame.2.2.toSpace

/-- The boundary `b` of `s` names a face of the edge from `p` to `q` right, the one that leaves the edge in the
direction `u₁`, where the other leaves it in the direction `u₂`: it is on a plane of `s`, which `b` can write with other
numbers, and `use` tells on which
side of that plane `s` is. -/
def FaceRead (s : Solid) (b : Brep) (use : Use) (p q u₁ u₂ : Space) (convex : Bool) : Prop :=
  ∃ g ∈ s.surfsOf, ∃ f, b.surfs[use.surf]? = some f ∧ f.Fit ∧ g.same f = some false ∧ (∃ n d, f = .plane n d) ∧
    (∀ τ α, g.sideAt (coords (beside p q u₁ u₂ τ α 0)) = 0) ∧
    ∀ τ α β, 0 < β → (f.sideAt (coords (beside p q u₁ u₂ τ α β)) < 0 ↔ use.out = convex)

/-- The kernel reads the end `p` of the edge from `p` to `q` right. The end `x` is at `p`, and `x.on` leads out of the
edge there. What the edge only touches at its end is a curved surface of `s`. And where the kernel says of a convex
edge that the solid goes on past the end, it does so between the edge's faces. -/
structure EndRead (s : Solid) (x : Solid.Stop) (p q u₁ u₂ : Space) (convex : Bool) : Prop where
  fit : x.at_.Fit ∧ x.on.Fit ∧ ∀ l ∈ x.faces, ∀ f ∈ l, f.1.Fit
  place : x.at_.toSpace = p
  out : ∃ a : ℝ, 0 < a ∧ x.on.toSpace = a • (p - q)
  touched : ∀ f ∈ x.beside, f.1 ∈ s.surfsOf ∧ ∀ n d, f.1 ≠ .plane n d
  past : convex = true → x.goesOn = true →
    ∃ᶠ z in 𝓝 p, z ∈ interior s.regular ∧ z ∈ interior (corner p q u₁ u₂) ∧ inner ℝ (z - p) (q - p) < 0

/-- The kernel reads the edge of `s` from `p` to `q` right, whose faces leave it in the directions `u₁` and `u₂` and
whose middle is `m`: `c` is the cross-section that it takes from the boundary `b`, and `x` and `y` are the ends. The
cross-section is drawn through the middle, on two unit vectors square to the edge and to each other. -/
structure EdgeRead (s : Solid) (b : Brep) (c : Solid.Corner) (x y : Solid.Stop) (m : P3) (p q u₁ u₂ : Space)
    (convex : Bool) : Prop where
  straight : c.axis = none
  kind : c.convex = convex
  fit : (c.frame.1.Fit ∧ c.frame.2.1.Fit ∧ c.frame.2.2.Fit) ∧ (c.first.into.1.Fit ∧ c.first.into.2.Fit) ∧
    c.second.into.1.Fit ∧ c.second.into.2.Fit
  middle : c.frame.1 = m
  unit : ‖c.frame.2.1.toSpace‖ = 1 ∧ ‖c.frame.2.2.toSpace‖ = 1 ∧ inner ℝ c.frame.2.1.toSpace c.frame.2.2.toSpace = 0
  square : inner ℝ c.frame.2.1.toSpace (q - p) = 0 ∧ inner ℝ c.frame.2.2.toSpace (q - p) = 0
  into₁ : across c c.first.into = u₁
  into₂ : across c c.second.into = u₂
  face₁ : FaceRead s b c.uses.1 p q u₁ u₂ convex
  face₂ : FaceRead s b c.uses.2 p q u₂ u₁ convex
  ends : c.ends = some (x, y)
  end₁ : EndRead s x p q u₁ u₂ convex
  end₂ : EndRead s y q p u₁ u₂ convex

/-- Where `pick` picks the edge of `s` from `p` to `q` by its middle `m`, the kernel reads that edge alone, and reads it
right, from one end or the other and with one face or the other first. -/
def EdgeTold (s : Solid) (pick : P3 → Bool) (first : Surf → Bool) (m : P3) (p q u₁ u₂ : Space) (convex : Bool) : Prop :=
  ∀ (b : Brep) (l : List Solid.Corner), Brep.make s = .ok b → b.exactness ≠ .approximate →
    Solid.corners' b pick first = .ok l → ∃ c x y, l = [c] ∧
      (EdgeRead s b c x y m p q u₁ u₂ convex ∨ EdgeRead s b c x y m q p u₁ u₂ convex ∨
        EdgeRead s b c x y m p q u₂ u₁ convex ∨ EdgeRead s b c x y m q p u₂ u₁ convex)

/-- What the boundary of the recipe `s` tells of straight edges between two flat faces is right (`EdgeTold`). A theorem
that needs this has it as a condition on its own `s`, so it holds for each solid whose boundary is right. It is
not shown here for any solid: `Corner.readsRight` tests one edge, and this asks for every edge and every `pick`. -/
def EdgesToldFor (s : Solid) : Prop := ∀ (pick : P3 → Bool) (first : Surf → Bool) (m : P3) (p q u₁ u₂ : Space)
  (convex : Bool), StraightEdge s m p q u₁ u₂ convex → (∀ x, pick x = true ↔ x = m) →
  EdgeTold s pick first m p q u₁ u₂ convex

/-- The boundary of the recipe `s`, with or without an end, has an edge on the plane of each of its flat faces. -/
def FacesShownFor (s : Solid) : Prop := ∀ b : Brep, Brep.makeUnbounded s = .ok b → ∀ n c, IsFace s.regular n c →
  ∃ e ∈ b.edges, ∃ u ∈ e.uses, ∃ f, b.surfs[u.surf]? = some f ∧ ∀ x : Space, f.sideAt (coords x) = 0 ↔ inner ℝ n x = c

/-- The kernel's boundary of every recipe tells its straight edges right. -/
def edgesTold : Prop := ∀ s : Solid, s.Fit → s.Proper → s.Boxed → EdgesToldFor s

/-- The kernel's boundary of every part of flat faces shows all its faces. -/
def facesShown : Prop := ∀ (sides : List (Surf × Bool)) (box : Option Box),
  let s := Solid.prim sides box
  s.Fit → s.Proper → s.Boxed → Flat s → Bornology.IsBounded s.points → (interior s.points).Nonempty → FacesShownFor s

end LeanKernel.Spec
