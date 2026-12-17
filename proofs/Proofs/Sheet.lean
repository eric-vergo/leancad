import Proofs.Relation

/-!
# Planar spline surfaces

This file proves that a spline surface that `LeanKernel.Spline.surf` finds planar lies on that plane, at every point
where its weight is nonzero. De Boor's algorithm only takes affine combinations of pairs, so a linear form that vanishes
on all the weighted control points vanishes at every point of the surface.

## Main definitions

* `LeanKernel.Flat0 n v X`: `X` is a row of `n` well-formed values, or empty, on which the linear form `v` vanishes.

## Main statements

* `LeanKernel.flat0_mixed`: de Boor's algorithm preserves rows on which `v` vanishes.
* `LeanKernel.surf_plane`: every point of a spline surface that `Spline.surf` finds planar, where its weight is
  nonzero, lies on the plane it gives.

## Tags

NURBS, spline surface, plane, de Boor's algorithm, linear relation
-/

namespace LeanKernel
open Surd

/-- `Flat0 n v X` holds when `X` is a row of `n` well-formed values, or empty, on which the linear form `v` vanishes. -/
def Flat0 (n : ℕ) (v : ℕ → ℝ) (X : List Surd) : Prop := (X.length = n ∨ X = []) ∧ (∀ a ∈ X, a.Fit) ∧ ev n v X = 0

theorem flat0_nil (n : ℕ) (v : ℕ → ℝ) : Flat0 n v [] :=
  ⟨.inr rfl, by simp, Finset.sum_eq_zero fun i _ => by rw [V_past (by simp), mul_zero]⟩

theorem flat0_get {n : ℕ} {v : ℕ → ℝ} {l : Array (List Surd)} (h : ∀ X ∈ l, Flat0 n v X) (j : ℕ) : Flat0 n v l[j]! := by
  by_cases k : j < l.size
  · rw [getElem!_pos l j k]; exact h _ (Array.getElem_mem k)
  · rw [getElem!_neg l j k]; exact flat0_nil n v

theorem flat0_mix {n : ℕ} {v : ℕ → ℝ} {X Y : List Surd} (hX : Flat0 n v X) (hY : Flat0 n v Y) {c1 c2 : Surd} (f1 : c1.Fit)
    (f2 : c2.Fit) : Flat0 n v (List.zipWith (fun x y => c1 * x + c2 * y) X Y) := by
  have fit := zipWith_all (P := Surd.Fit) (f := fun x y => c1 * x + c2 * y)
    (fun a b ha hb => (add_fit (mul_fit f1 ha).1 (mul_fit f2 hb).1).1) hX.2.1 hY.2.1
  rcases hX.1 with lx | rfl
  · rcases hY.1 with ly | rfl
    · refine ⟨.inl (by simp [lx, ly]), fit, ?_⟩
      have e : ev n v (List.zipWith (fun x y => c1 * x + c2 * y) X Y) = c1.val * ev n v X + c2.val * ev n v Y := by
        simp only [ev, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [V_zipWith lx ly _ (Finset.mem_range.1 hi), val_add, val_mul f1.real (getD_fit hX.2.1 i).real,
          val_mul f2.real (getD_fit hY.2.1 i).real]
        simp only [V]; ring
      rw [e, hX.2.2, hY.2.2]; ring
    · simp only [List.zipWith_nil_right]; exact flat0_nil n v
  · simp only [List.zipWith_nil_left]; exact flat0_nil n v

/-- De Boor's algorithm, applied to rows on which `v` vanishes, gives a row on which `v` vanishes. -/
theorem flat0_mixed {n : ℕ} {v : ℕ → ℝ} (d : ℕ) (ks : Array ℚ) (k : ℕ) (t : ℚ) {pole : ℕ → List Surd}
    (h : ∀ i, Flat0 n v (pole i)) : Flat0 n v (mixed d ks k t pole) := by
  unfold mixed
  simp only
  apply flat0_get
  suffices ∀ (rs : List ℕ) (l : Array (List Surd)), (∀ X ∈ l, Flat0 n v X) → ∀ X ∈ rs.foldl (init := l) (fun l r =>
      (Array.range (d - r)).map fun j =>
        List.zipWith (fun x y => Surd.ofRat (1 - (t - ks[k - d + r + 1 + j]!) / (ks[k - d + r + 1 + j + d - r]! - ks[k - d + r + 1 + j]!)) * x +
          Surd.ofRat ((t - ks[k - d + r + 1 + j]!) / (ks[k - d + r + 1 + j + d - r]! - ks[k - d + r + 1 + j]!)) * y) (l[j]!) (l[j + 1]!)),
      Flat0 n v X from this _ _ (fun X m => by obtain ⟨j, -, rfl⟩ := Array.mem_map.1 m; exact h _)
  intro rs
  induction rs with
  | nil => intro l h; exact h
  | cons r rs ih =>
    intro l hl
    apply ih
    intro X m
    obtain ⟨j, -, rfl⟩ := Array.mem_map.1 m
    exact flat0_mix (flat0_get hl _) (flat0_get hl _) (Surd.fit_ofRat _) (Surd.fit_ofRat _)

theorem default_surd : (default : Surd) = Surd.ofRat 0 := by simp [Surd.ofRat, Flat.ofRat]; rfl

theorem ev_four (v : ℕ → ℝ) (X Y Z W : Surd) : ev 4 v [X, Y, Z, W] = v 0 * X.val + v 1 * Y.val + v 2 * Z.val + v 3 * W.val := by
  simp [ev, V, Finset.sum_range_succ]

/-- Every point of a spline surface that `Spline.surf` finds planar, where its weight is nonzero, lies on the plane it
gives. -/
theorem surf_plane {s : Spline} (fit : ∀ q ∈ s.poles, q.1.Fit ∧ q.2.Fit) {a b c d : Surd}
    (h : relation 4 s.poles lifted = some [a, b, c, d]) (x : (ℕ × ℚ) × (ℕ × ℚ)) {X Y Z W : Surd} (hx : s.at_ x = [X, Y, Z, W])
    (w0 : W.val ≠ 0) : (Surf.plane (vec a b c) (-d)).sideAt (s.place x).real = 0 := by
  have row : ∀ q : P3 × Surd, q.1.Fit → q.2.Fit → Row 4 (lifted q) := fun ⟨p, w⟩ hp hw =>
    ⟨rfl, by simp only [lifted, List.mem_cons, List.not_mem_nil, or_false]; rintro _ (rfl | rfl | rfl | rfl) <;>
      first | exact hw | exact (mul_fit hw hp.1).1 | exact (mul_fit hw hp.2.1).1 | exact (mul_fit hw hp.2.2).1⟩
  obtain ⟨⟨-, fr⟩, -, O⟩ := relation_spec (fun q m => row q (fit q m).1 (fit q m).2) h
  set v := V [a, b, c, d]
  have z0 : (Surd.ofRat 0).Fit ∧ (Surd.ofRat 0).val = 0 := ⟨Surd.fit_ofRat 0, by rw [Surd.val_ofRat]; simp⟩
  have dflt : Flat0 4 v (lifted default) := by
    have e : (default : P3 × Surd) = (⟨Surd.ofRat 0, Surd.ofRat 0, Surd.ofRat 0⟩, Surd.ofRat 0) := by
      rw [← default_surd]; rfl
    rw [e]
    have r := row (⟨Surd.ofRat 0, Surd.ofRat 0, Surd.ofRat 0⟩, Surd.ofRat 0) ⟨z0.1, z0.1, z0.1⟩ z0.1
    refine ⟨.inl r.1, r.2, ?_⟩
    simp only [lifted, ev_four, val_mul z0.1.real z0.1.real, z0.2]; ring
  have pole : ∀ i j : ℕ, Flat0 4 v (lifted ((s.net[i]!)[j]!)) := by
    intro i j
    by_cases hi : i < s.net.size
    · by_cases hj : j < (s.net[i]'hi).size
      · have m : (s.net[i]!)[j]! ∈ s.poles := by
          rw [getElem!_pos s.net i hi, getElem!_pos _ j hj]
          exact List.mem_flatMap.2 ⟨_, Array.mem_toList_iff.2 (Array.getElem_mem hi), Array.mem_toList_iff.2 (Array.getElem_mem hj)⟩
        exact ⟨.inl (row _ (fit _ m).1 (fit _ m).2).1, (row _ (fit _ m).1 (fit _ m).2).2, O _ m⟩
      · rw [getElem!_pos s.net i hi, getElem!_neg _ j hj]; exact dflt
    · rw [getElem!_neg s.net i hi, getElem!_neg _ j (by show ¬ j < (#[] : Array (P3 × Surd)).size; simp)]; exact dflt
  have F := flat0_mixed s.d s.us x.1.1 x.1.2 fun i => flat0_mixed s.e s.vs x.2.1 x.2.2 fun j => pole i j
  change Flat0 4 v (s.at_ x) at F
  rw [hx] at F
  obtain ⟨-, fx, e⟩ := F
  rw [ev_four] at e
  have fX := fx X (by simp); have fY := fx Y (by simp); have fZ := fx Z (by simp); have fW := fx W (by simp)
  unfold Spline.place; rw [hx]
  have iw := inv_spec fW
  rw [plane_side, real_smul iw.1 (show (vec X Y Z).Fit from ⟨fX, fY, fZ⟩), iw.2, val_neg, sign_eq_zero_iff]
  simp only [v, V, vec, V3.real, V3.dot, V3.smul, List.getD_cons_zero, List.getD_cons_succ] at e ⊢
  field_simp
  linear_combination e

end LeanKernel
