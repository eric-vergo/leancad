import Proofs.Meaning
import Proofs.Extent
import Proofs.Hull

/-!
# Points and point sets: the statements proved

In this file we prove the statements of `Proofs/Meaning.lean` about the points that the kernel
names and about point sets, and two facts about reports.

## Main statements

* `LeanKernel.Spec.exactPoints_holds`, `LeanKernel.Spec.densePoints_holds`: the kernel's exact
  test of equality is equality in space, and the points it can name are dense.
* `LeanKernel.toSpace_not_injective`: two different points of the kernel can denote one point of
  space.
* `LeanKernel.Spec.oneSpace_holds`, `LeanKernel.Spec.booleans_holds`,
  `LeanKernel.Spec.measurable_holds`: the point set is the point set in coordinates, Booleans are
  those of sets, and every point set is a Borel set.
* `LeanKernel.Spec.pointTest_holds`: the kernel's test of a point agrees with the point set, except
  on a surface of which the recipe takes the outside.
* `LeanKernel.Solid.exists_holds_notMem_points`: on such a surface the two differ.
* `LeanKernel.Solid.no_eq_none_of_report`: where the kernel gives a report for a recipe,
  `Solid.no` gives no reason against it, so the recipe has no refused part.
* `LeanKernel.Spec.sameMeaning_of_volume_of_area`: the reports depend on the meaning only, if the
  volume and area statements hold.

## Tags

specification, exact arithmetic, point set, membership test
-/

open MeasureTheory Set

namespace LeanKernel

/-! ### Points -/

theorem Spec.exactPoints_holds : Spec.exactPoints := by
  intro p q hp hq
  have fx := (Surd.sub_fit hp.1 hq.1).1
  have fy := (Surd.sub_fit hp.2.1 hq.2.1).1
  have fz := (Surd.sub_fit hp.2.2 hq.2.2).1
  rw [V3.toSpace_eq_iff]
  show ((p.x - q.x).isZero && (p.y - q.y).isZero && (p.z - q.z).isZero) = true ↔ _
  rw [Bool.and_eq_true, Bool.and_eq_true, Surd.isZero_spec fx, Surd.isZero_spec fy,
    Surd.isZero_spec fz, Surd.val_sub, Surd.val_sub, Surd.val_sub, sub_eq_zero, sub_eq_zero,
    sub_eq_zero, and_assoc]

/-- Two different points of the kernel, both with fit numbers, denote the same point of space: the
kernel can write zero as `0 + 0 √2`. -/
theorem toSpace_not_injective : ∃ p q : P3, p.Fit ∧ q.Fit ∧ p ≠ q ∧ p.toSpace = q.toSpace := by
  have h0 : (0 : Surd).val = 0 := (Surd.val_ofRat ((0 : ℕ) : ℚ)).trans (by norm_num)
  have h2 : (2 : Surd).val = 2 := (Surd.val_ofRat ((2 : ℕ) : ℚ)).trans (by norm_num)
  have f0 : (0 : Surd).Fit := Surd.fit_ofRat 0
  have f2 : (2 : Surd).Fit := Surd.fit_ofRat 2
  have fe : (Surd.ext 0 0 2).Fit := ⟨f0, f0, f2, by rw [h2]; norm_num, by decide⟩
  refine ⟨vec (Surd.ext 0 0 2) 0 0, vec 0 0 0, ⟨fe, f0, f0⟩, ⟨f0, f0, f0⟩, by decide, ?_⟩
  rw [V3.toSpace_eq_iff]
  simp [vec, Surd.val, h0]

theorem Spec.densePoints_holds : Spec.densePoints := by
  have d : DenseRange fun q : Fin 3 → ℚ => (WithLp.toLp 2 (fun i => (q i : ℝ)) : Space) :=
    (PiLp.homeomorph 2 (fun _ : Fin 3 => ℝ)).symm.surjective.denseRange.comp
      (DenseRange.piMap fun _ => Rat.denseRange_cast)
      (PiLp.homeomorph 2 (fun _ : Fin 3 => ℝ)).symm.continuous
  refine d.mono ?_
  rintro _ ⟨q, rfl⟩
  refine ⟨vec (Surd.ofRat (q 0)) (Surd.ofRat (q 1)) (Surd.ofRat (q 2)),
    ⟨Surd.fit_ofRat _, Surd.fit_ofRat _, Surd.fit_ofRat _⟩, ?_⟩
  simp only [V3.toSpace, vec, Surd.val_ofRat]
  congr 1
  ext i
  fin_cases i <;> rfl

/-! ### Point sets -/

theorem Spec.oneSpace_holds : Spec.oneSpace := Solid.points_eq_preimage_body

theorem Spec.booleans_holds : Spec.booleans := fun _ _ => ⟨rfl, rfl, rfl⟩

theorem Spec.measurable_holds : Spec.measurable := Solid.measurableSet_points

theorem Spec.pointTest_holds : Spec.pointTest := by
  have le : ∀ σ : SignType, ((σ : ℤ) ≤ 0 ↔ σ ≤ 0) := by decide
  have ge : ∀ σ : SignType, (σ : ℤ) ≠ 0 → ((σ : ℤ) ≥ 0 ↔ ¬ σ ≤ 0) := by decide
  intro s p hs hp
  induction s with
  | prim sides box =>
    intro hf
    simp only [Solid.holds, List.all_eq_true, Solid.points, mem_ofPred_eq]
    refine forall₂_congr fun x hx => ?_
    obtain ⟨f, flip⟩ := x
    have e := side_spec (hs _ hx) hp
    cases flip with
    | false =>
      simp only [Bool.false_eq_true, ite_false, decide_eq_true_eq, Surf.points, mem_ofPred_eq,
        coords_toSpace, e, le]
    | true =>
      have n : f.side p ≠ 0 := hf f (by
        simp only [Solid.flipped, List.mem_map, List.mem_filter]
        exact ⟨(f, true), ⟨hx, rfl⟩, rfl⟩)
      rw [e] at n
      simp only [ite_true, decide_eq_true_eq, Surf.points, mem_ofPred_eq, coords_toSpace, e,
        ge _ n]
  | union a b iha ihb =>
    intro hf
    simp only [Solid.flipped, List.mem_append] at hf
    simp only [Solid.holds, Bool.or_eq_true, Solid.points, mem_union,
      iha hs.1 fun f m => hf f (.inl m), ihb hs.2 fun f m => hf f (.inr m)]
  | inter a b iha ihb =>
    intro hf
    simp only [Solid.flipped, List.mem_append] at hf
    simp only [Solid.holds, Bool.and_eq_true, Solid.points, mem_inter_iff,
      iha hs.1 fun f m => hf f (.inl m), ihb hs.2 fun f m => hf f (.inr m)]
  | diff a b iha ihb =>
    intro hf
    simp only [Solid.flipped, List.mem_append] at hf
    simp only [Solid.holds, Bool.and_eq_true, Bool.not_eq_true', Solid.points, mem_sdiff,
      ← iha hs.1 fun f m => hf f (.inl m), ← ihb hs.2 fun f m => hf f (.inr m), Bool.not_eq_true]
  | refused why =>
    intro _
    simp [Solid.holds, Solid.points]
  | note n s ih => exact ih hs

/-- On a surface of which a recipe takes the outside, the kernel's test and the point set differ:
the test keeps the origin for the outside of the plane `x = 0`, and the point set leaves it out. -/
theorem Solid.exists_holds_notMem_points :
    ∃ (s : Solid) (p : P3), s.Fit ∧ p.Fit ∧ s.holds p = true ∧ p.toSpace ∉ s.points := by
  have h0 : (0 : Surd).val = 0 := (Surd.val_ofRat ((0 : ℕ) : ℚ)).trans (by norm_num)
  have f0 : (0 : Surd).Fit := Surd.fit_ofRat 0
  have f1 : (1 : Surd).Fit := Surd.fit_ofRat 1
  refine ⟨.prim [(Surf.plane (vec 1 0 0) 0, true)] none, vec 0 0 0, ?_, ⟨f0, f0, f0⟩,
    by decide +kernel, ?_⟩
  · intro x hx
    rw [List.mem_singleton] at hx
    subst hx
    exact ⟨⟨f1, f0, f0⟩, f0⟩
  · simp only [Solid.points, List.mem_singleton, forall_eq, ite_true, not_not, mem_ofPred_eq,
      Surf.points, coords_toSpace]
    rw [plane_side]
    simp [V3.real, V3.dot, vec, h0]

/-! ### Reports -/

/-- A recipe without its notes has the same reason against it as the recipe. -/
theorem Solid.no_bare (s : Solid) : s.bare.no = s.no := by
  induction s with
  | prim | refused => rfl
  | union a b iha ihb | inter a b iha ihb | diff a b iha ihb => simp only [Solid.bare, Solid.no, iha, ihb]
  | note n s ih => exact ih

/-- Where the kernel gives a report for a recipe, `Solid.no` gives no reason against it, so the
recipe has no refused part. -/
theorem Solid.no_eq_none_of_report {s : Solid} {r : Report} (h : s.report = .ok r) :
    s.no = none := by
  cases e : s.no with
  | none => rfl
  | some why =>
    have : s.report = .error why := by
      simp [Solid.report, Brep.make, Brep.makeScaled, Solid.no_bare, e, bind, Except.bind, throwThe,
        MonadExceptOf.throw]
    rw [this] at h
    cases h

/-- The reports depend on the meaning only, if the volume and area statements hold. -/
theorem Spec.sameMeaning_of_volume_of_area (hv : Spec.volume) (ha : Spec.area) :
    Spec.sameMeaning := by
  intro s t r r' sf sp sb sd tf tp tb td hr hr' e
  obtain ⟨v0, hv1⟩ := hv s r sf sp sb sd hr
  obtain ⟨v0', hv2⟩ := hv t r' tf tp tb td hr'
  refine ⟨?_, fun a a' ha1 ha2 => ?_⟩
  · rw [e, hv2] at hv1
    exact ((ENNReal.ofReal_eq_ofReal_iff v0' v0).1 hv1).symm
  · obtain ⟨a0, h1⟩ := ha s r a sf sp sb sd hr ha1
    obtain ⟨a0', h2⟩ := ha t r' a' tf tp tb td hr' ha2
    rw [e, h2] at h1
    exact ((ENNReal.ofReal_eq_ofReal_iff a0' a0).1 h1).symm

end LeanKernel
