import Proofs.BoxCover

/-!
# Sets with inner and outer solids as close as asked

A set is approximable when there is a function that gives, for each rational `ε > 0`, two recipes
with the set between their solids and a gap of volume below `ε`. A bounded set with a recipe is
approximable, by that recipe alone. So are balls, cylinders and truncated cones whose radii are any
real numbers, compact convex sets, and the level sets of `Proofs/BoxCover.lean`.

## Which sets are approximable

The sets with a volume in the sense of Jordan, and no others: a set is approximable just when it is
bounded and its boundary has volume zero (`Spec.approximableIff`). A half-space, which has a
boundary of volume zero, is not bounded, so there is no term of type `Approximable` for it. The
points of a cube with rational coordinates have the whole cube as their boundary. A set need not
have interior points: a disc and a point are approximable, with an empty inner solid.

That theorem gives recipes made from small cubes, by a choice that is not a program. The other
statements give recipes of the shape of the set, by functions of the numbers that bound it.

## Main definitions

* `LeanKernel.Approximable`: a set with inner and outer solids as close as asked.
* `LeanKernel.polytope`: the recipe of the points of a block that lie in finitely many half-spaces.

## Main statements

Each is a `Prop`. Those that are proved have a theorem of the same name with `_holds`.

* `LeanKernel.Spec.approximableIff`: which sets are approximable.
* `LeanKernel.Spec.approximableRepresentable`, `LeanKernel.Spec.approximableConvex`,
  `LeanKernel.Spec.approximableLevel`: sets with a recipe, convex sets, level sets.
* `LeanKernel.Spec.ballSandwiches`, `LeanKernel.Spec.cylinderSandwiches`,
  `LeanKernel.Spec.frustumSandwiches`: balls, cylinders and truncated cones of any real radius.
* `LeanKernel.Spec.convexSandwiches`: a convex set between the hull of points of it and finitely
  many half-spaces that contain it.
* `LeanKernel.Spec.convexPolytopes`: such points and half-spaces exist for every gap.

## Tags

Jordan measurable, inner approximation, outer approximation, convex set, polytope, volume
-/

open MeasureTheory Metric Set

namespace LeanKernel

/-- A function that gives, for each rational `ε > 0`, two recipes with the set `A` between their
solids and a gap of volume below `ε`. For `ε` not above zero, nothing is said of the two recipes. -/
class Approximable (A : Set Space) where
  /-- The inner and the outer recipe for a gap. -/
  recipes : ℚ → Solid × Solid
  /-- The set lies between the solids of the two recipes. -/
  sandwiches : ∀ ε : ℚ, 0 < ε → (recipes ε).1.Sandwiches (recipes ε).2 A
  /-- The volume of the outer solid without the inner one is below the gap asked for. -/
  gap_lt : ∀ ε : ℚ, 0 < ε →
    volume ((recipes ε).2.regular \ (recipes ε).1.regular) < ENNReal.ofReal ε

/-- The recipe of the points of a block that lie in each of the half-spaces `n · x ≤ d` of a list.
-/
def polytope (lo hi : P3) (l : List (P3 × Surd)) : Solid :=
  l.foldl (fun s h => s ∩ .halfSpace h.1 h.2) (.block lo hi)

namespace Spec

/-- A set is approximable just when it is bounded and its boundary has volume zero. -/
def approximableIff : Prop := ∀ A : Set Space,
  Nonempty (Approximable A) ↔ Bornology.IsBounded A ∧ MeasureTheory.volume (frontier A) = 0

/-- A bounded set with a recipe is approximable. -/
def approximableRepresentable : Prop := ∀ A : Set Space, Nonempty (Representable A) →
  Bornology.IsBounded A → Nonempty (Approximable A)

/-- A bounded convex set is approximable, whether or not it is closed or has interior points. -/
def approximableConvex : Prop := ∀ A : Set Space, Convex ℝ A → Bornology.IsBounded A →
  Nonempty (Approximable A)

/-- The points of a box where a function with a tight enclosure is not positive are approximable, by
the two covers, where the points at which the function is zero have no volume. -/
def approximableLevel : Prop := ∀ (F : V3 Iv → Iv) (f : Space → ℝ) (b : Box),
  Encloses F f → Tight F b → b.Strict → MeasureTheory.volume {x ∈ b.points | f x = 0} = 0 →
    ∃ a : Approximable (levelSet b f), ∀ ε : ℚ, 0 < ε → ∃ n,
      a.recipes ε = (innerCover F b n, outerCover F b n)

/-- A ball of any real radius about any point lies between two balls of the kernel whose radii leave
room for the distance `δ` between the centres. -/
def ballSandwiches : Prop := ∀ (c : Space) (ρ δ : ℝ) (o : P3) (r s : Surd), o.Fit → r.Fit → s.Fit →
  0 < r.val → dist c o.toSpace ≤ δ → r.val + δ ≤ ρ → ρ + δ ≤ s.val →
    (Solid.ball o r).Sandwiches (.ball o s) (closedBall c ρ)

/-- A cylinder of any real radius lies between two cylinders of the kernel with the same ends. -/
def cylinderSandwiches : Prop := ∀ (p q : P3) (ρ : ℝ) (r s : Surd), p.Fit → q.Fit → r.Fit → s.Fit →
  p.toSpace ≠ q.toSpace → 0 < r.val → r.val ≤ ρ → ρ ≤ s.val →
    (Solid.cylinder p q r).Sandwiches (.cylinder p q s) (solidCylinder p.toSpace q.toSpace ρ)

/-- A truncated cone of any two real radii lies between two of the kernel with the same ends. With
one radius zero the set is a cone with its apex. -/
def frustumSandwiches : Prop := ∀ (p q : P3) (ρ σ : ℝ) (r s r' s' : Surd), p.Fit → q.Fit →
  r.Fit → s.Fit → r'.Fit → s'.Fit → p.toSpace ≠ q.toSpace → 0 ≤ r.val → 0 ≤ s.val →
    0 < r.val + s.val → r.val ≤ ρ → s.val ≤ σ → ρ ≤ r'.val → σ ≤ s'.val →
      (Solid.frustum p q r s).Sandwiches (.frustum p q r' s')
        (solidFrustum p.toSpace q.toSpace ρ σ)

/-- A closed convex set with interior points lies between the hull of finitely many of its points,
not all in one plane, and the part of a block that holds it in finitely many half-spaces that
contain it. A set with no interior points lies in one plane, so the condition on the points asks for
them. -/
def convexSandwiches : Prop := ∀ (A : Set Space) (P : List P3) (lo hi : P3) (H : List (P3 × Surd)),
  Convex ℝ A → IsClosed A → (∀ p ∈ P, p.Fit ∧ p.toSpace ∈ A) → Solid.solidly P = true →
    lo.Fit → hi.Fit → A ⊆ WithLp.ofLp ⁻¹' Icc lo.toSpace.ofLp hi.toSpace.ofLp →
      (∀ h ∈ H, h.1.Fit ∧ h.2.Fit ∧ h.1.toSpace ≠ 0 ∧ ∀ x ∈ A, inner ℝ h.1.toSpace x ≤ h.2.val) →
        (Solid.hull P).Sandwiches (polytope lo hi H) A

/-- For a compact convex set with interior points and each `ε > 0` there are points, a block and
half-spaces as in `Spec.convexSandwiches` with a gap of volume below `ε`. -/
def convexPolytopes : Prop := ∀ A : Set Space, Convex ℝ A → IsCompact A → (interior A).Nonempty →
  ∀ ε : ℝ, 0 < ε → ∃ (P : List P3) (lo hi : P3) (H : List (P3 × Surd)),
    (∀ p ∈ P, p.toSpace ∈ A) ∧ (∀ h ∈ H, ∀ x ∈ A, inner ℝ h.1.toSpace x ≤ h.2.val) ∧
      (Solid.hull P).Sandwiches (polytope lo hi H) A ∧
      MeasureTheory.volume ((polytope lo hi H).regular \ (Solid.hull P).regular) < ENNReal.ofReal ε

end Spec

end LeanKernel
