import Proofs.Specs

/-!
# The primitives do what they must

In this file we prove the statements of `Proofs/Specs.lean` about the primitive solids.

## Main statements

* `LeanKernel.Spec.block_holds`: `Solid.block lo hi` is the points between its two corners.
* `LeanKernel.Spec.ball_holds`: `Solid.ball c r` is the points at most `r` from `c`.

## Tags

specification, primitive, block, ball
-/

namespace LeanKernel.Spec

/-- A point is on the inner side of a plane, or on it, just where `n · p ≤ d`. -/
theorem sideAt_plane_nonpos (n : P3) (d : Surd) (p : V3 ℝ) :
    (Surf.plane n d).sideAt p ≤ 0 ↔ (V3.of n : V3 ℝ).dot p ≤ d.val := by
  show SignType.sign ((V3.of n : V3 ℝ).dot p - d.val) ≤ 0 ↔ _
  rw [sign_nonpos_iff, sub_nonpos]

theorem block_holds : block := by
  intro lo hi _ _ _ _ _
  ext x
  have o : ((1 : Surd)).val = 1 := Surd.val_ofRat 1
  have z : ((0 : Surd)).val = 0 := Surd.val_ofRat 0
  have m : ((-1 : Surd)).val = -1 := by rw [Surd.val_neg, o]
  simp only [Solid.body, Solid.block, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    Bool.false_eq_true, ↓reduceIte, sideAt_plane_nonpos, Set.mem_setOf_eq, vec, V3.of, V3.dot, V3.at_, Arith.of, o, z,
    m, Surd.val_neg, one_mul, zero_mul, add_zero, zero_add, neg_one_mul, neg_le_neg_iff]
  have p0 : ∀ q : P3, pt q 0 = q.x.val := fun _ => rfl
  have p1 : ∀ q : P3, pt q 1 = q.y.val := fun _ => rfl
  have p2 : ∀ q : P3, pt q 2 = q.z.val := fun _ => rfl
  constructor
  · rintro ⟨a, b, c, d, e, f⟩ i
    fin_cases i
    · exact ⟨(p0 lo).symm ▸ d, (p0 hi).symm ▸ a⟩
    · exact ⟨(p1 lo).symm ▸ e, (p1 hi).symm ▸ b⟩
    · exact ⟨(p2 lo).symm ▸ f, (p2 hi).symm ▸ c⟩
  · intro h
    have h0 := h 0; have h1 := h 1; have h2 := h 2
    rw [p0, p0] at h0; rw [p1, p1] at h1; rw [p2, p2] at h2
    exact ⟨h0.2, h1.2, h2.2, h0.1, h1.1, h2.1⟩

/-- A point is inside a sphere, or on it, just where its squared distance from the centre is at most `r2`. -/
theorem sideAt_sphere_nonpos (c : P3) (r2 : Surd) (p : V3 ℝ) :
    (Surf.sphere c r2).sideAt p ≤ 0 ↔ (p - V3.of c).dot (p - V3.of c) ≤ r2.val := by
  show SignType.sign ((p - V3.of c).dot (p - V3.of c) - r2.val) ≤ 0 ↔ _
  rw [sign_nonpos_iff, sub_nonpos]

theorem ball_holds : ball := by
  intro c r _ hr hno
  unfold Solid.ball at hno ⊢
  split_ifs at hno ⊢
  · simp [Solid.no] at hno
  ext x
  have rr : (r * r).val = r.val ^ 2 := by rw [Surd.val_mul hr.real hr.real]; ring
  simp only [Solid.body, List.forall_mem_singleton, Bool.false_eq_true, ↓reduceIte, sideAt_sphere_nonpos, rr,
    Set.mem_setOf_eq, dist2, Fin.sum_univ_three]
  have e : (V3.at_ x - V3.of c).dot (V3.at_ x - V3.of c) = (x 0 - pt c 0) ^ 2 + (x 1 - pt c 1) ^ 2 + (x 2 - pt c 2) ^ 2 := by
    show (x 0 - c.x.val) * (x 0 - c.x.val) + (x 1 - c.y.val) * (x 1 - c.y.val) + (x 2 - c.z.val) * (x 2 - c.z.val) = _
    simp only [pt, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    ring
  rw [e]

end LeanKernel.Spec
