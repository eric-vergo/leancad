import Proofs.Falsify
import Proofs.RepresentsHolds

/-!
# A set between two solids

Most sets have no recipe: the kernel's numbers and surfaces are not enough for a ball of radius `π`
or for the points with `x⁴ + y⁴ + z⁴ ≤ 1`. For such a set we give two recipes, an inner one whose
solid lies in the set and an outer one whose solid contains it. What is proved about the two solids
then bounds the set.

## What a user may conclude

From `lo.Sandwiches hi A`:

* the set `A` is bounded, and its volume lies between the volumes of the two regularized point sets
  (`Spec.sandwichVolume`), so also between any lower bound of the first and any upper bound of the
  second, such as those of `Solid.volumeBetween` (`Spec.sandwichNumbers`);
* the volume of either solid differs from that of `A` by at most the volume of the outer solid
  without the inner one (`Spec.sandwichGap`);
* for each of the two recipes, every statement that holds of a recipe which is fit, proper, inside
  its boxes, accepted, and passes the kernel's test of an end.

It does not say that the kernel reports a volume for either recipe, since the kernel can refuse to
measure how the surfaces of a recipe meet. Nor does it say that the two solids are close to each
other: a set with no interior has an empty inner solid, whatever the outer one is. How close they
are is the matter of `LeanKernel.Approximable` (`Proofs/Approximable.lean`).

The inner solid can be empty. Its recipe is then `Solid.unions []`, the union of no recipes, two
half-spaces with no common point. A refused recipe (`Solid.refused`) has no point either, but the
kernel does not accept it.

A set that is not bounded has no outer solid: a half-space does not pass the kernel's test of an
end, and the regularized point set of the outer recipe is asked to be bounded. This is a condition
of its own because it is not proved that every recipe that passes the kernel's test is bounded
(`Spec.boundedPoints`).

The volume of a set that is not measurable is its outer measure. The statements hold for it as well.

## Main definitions

* `LeanKernel.Solid.Sandwiches`: the solid of one recipe lies in a set, which lies in that of
  another.

## Main statements

Each is a `Prop`, proved by the theorem of the same name with `_holds`.

* `LeanKernel.Spec.sandwichVolume`, `LeanKernel.Spec.sandwichGap`,
  `LeanKernel.Spec.sandwichNumbers`: the volume of the set.
* `LeanKernel.Spec.sandwichSelf`: a represented set that is bounded lies between its recipe and
  itself.
* `LeanKernel.Spec.sandwichUnion`: the union of two sets, each between two solids.

## Tags

inner approximation, outer approximation, recipe, regularized set, volume, bounds
-/

open MeasureTheory Set

namespace LeanKernel

/-- The solid of `lo` lies in `A`, and `A` lies in the solid of `hi`, which is bounded. Each recipe
meets the conditions of the statements about recipes: it represents its own regularized point set.

This does not say that the kernel reports a volume for `lo` or for `hi`: it can still refuse to
measure how the surfaces of a recipe meet. -/
structure Solid.Sandwiches (lo hi : Solid) (A : Set Space) : Prop where
  /-- The inner recipe meets the conditions of the statements about recipes. -/
  lower : lo.Represents lo.regular
  /-- The outer recipe meets the conditions of the statements about recipes. -/
  upper : hi.Represents hi.regular
  /-- The outer solid is bounded. -/
  isBounded : Bornology.IsBounded hi.regular
  /-- The inner solid lies in the set. -/
  inner : lo.regular ⊆ A
  /-- The set lies in the outer solid. -/
  outer : A ⊆ hi.regular

namespace Spec

/-- The volume of a set between two solids is finite, and lies between those of the solids. -/
def sandwichVolume : Prop := ∀ (lo hi : Solid) (A : Set Space), lo.Sandwiches hi A →
  MeasureTheory.volume lo.regular ≤ MeasureTheory.volume A ∧
    MeasureTheory.volume A ≤ MeasureTheory.volume hi.regular ∧
    MeasureTheory.volume hi.regular < ⊤

/-- The volume of a set between two solids is at most that of the inner solid and the gap, the
outer solid without the inner one, together. The volume of the outer solid is at most that of the
set and the gap together. -/
def sandwichGap : Prop := ∀ (lo hi : Solid) (A : Set Space), lo.Sandwiches hi A →
  MeasureTheory.volume A ≤
      MeasureTheory.volume lo.regular + MeasureTheory.volume (hi.regular \ lo.regular) ∧
    MeasureTheory.volume hi.regular ≤
      MeasureTheory.volume A + MeasureTheory.volume (hi.regular \ lo.regular)

/-- The volume of a set between two solids lies between the lower of the two numbers that the kernel
computes for the inner recipe and the higher of those for the outer recipe. The numbers are those
of `Solid.volumeBetween`, not of a report. -/
def sandwichNumbers : Prop := ∀ (lo hi : Solid) (A : Set Space) (m n : ℕ) (a b c d : ℚ),
  lo.Sandwiches hi A → lo.volumeBetween m = some (a, b) → hi.volumeBetween n = some (c, d) →
    MeasureTheory.volume.real A ∈ Icc (a : ℝ) d

/-- A bounded set with a recipe lies between the solid of the recipe and itself. -/
def sandwichSelf : Prop := ∀ (s : Solid) (A : Set Space), s.Represents A →
  Bornology.IsBounded A → s.Sandwiches s A

/-- The union of two sets lies between the unions of the inner and of the outer solids. The
intersection has no such statement: where the two outer solids share only a face, the solid of
their intersection is empty, and the sets can still meet there. -/
def sandwichUnion : Prop := ∀ (lo hi lo' hi' : Solid) (A B : Set Space), lo.Sandwiches hi A →
  lo'.Sandwiches hi' B → (lo ∪ lo').Sandwiches (hi ∪ hi') (A ∪ B)

end Spec

/-! ### Proofs -/

/-- A recipe that represents a set represents its own regularized point set. -/
theorem Solid.Represents.self {s : Solid} {A : Set Space} (h : s.Represents A) :
    s.Represents s.regular :=
  { h with regular_eq := rfl }

/-- The recipes of two represented sets, the first inside the given set and the second a bounded one
around it, have the set between their solids. -/
theorem Solid.Represents.sandwiches {lo hi : Solid} {L A H : Set Space} (hl : lo.Represents L)
    (hh : hi.Represents H) (b : Bornology.IsBounded H) (i : L ⊆ A) (o : A ⊆ H) :
    lo.Sandwiches hi A :=
  ⟨hl.self, hh.self, by rwa [hh.regular_eq], by rwa [hl.regular_eq], by rwa [hh.regular_eq]⟩

namespace Spec

theorem sandwichVolume_holds : sandwichVolume := fun _ _ _ h =>
  ⟨measure_mono h.inner, measure_mono h.outer, h.isBounded.measure_lt_top⟩

theorem sandwichGap_holds : sandwichGap := fun lo hi A h => by
  have k : hi.regular ⊆ lo.regular ∪ hi.regular \ lo.regular := by
    rw [union_sdiff_self]
    exact subset_union_right
  exact ⟨(measure_mono (h.outer.trans k)).trans (measure_union_le _ _),
    (measure_mono (k.trans (union_subset_union_left _ h.inner))).trans (measure_union_le _ _)⟩

theorem sandwichNumbers_holds : sandwichNumbers := fun lo hi A m n a b c d h ha hd => by
  have f := h.isBounded.measure_lt_top (μ := MeasureTheory.volume)
  have l := (Solid.volumeBetween_regular h.lower.fit (h.lower.proper.tame h.lower.fit)
    h.lower.boxed ha).1
  have u := (Solid.volumeBetween_regular h.upper.fit (h.upper.proper.tame h.upper.fit)
    h.upper.boxed hd).2
  exact ⟨l.trans (measureReal_mono h.inner ((measure_mono h.outer).trans_lt f).ne),
    (measureReal_mono h.outer f.ne).trans u⟩

theorem sandwichSelf_holds : sandwichSelf := fun _ _ h b => h.sandwiches h b le_rfl le_rfl

theorem sandwichUnion_holds : sandwichUnion := fun lo hi lo' hi' A B h k => by
  have u := unionRepresents_holds _ _ _ _ h.upper k.upper
  exact (unionRepresents_holds _ _ _ _ h.lower k.lower).sandwiches u (h.isBounded.union k.isBounded)
    (union_subset_union h.inner k.inner) (union_subset_union h.outer k.outer)

end Spec

end LeanKernel
