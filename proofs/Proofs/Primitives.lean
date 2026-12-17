import Proofs.Specs
import Proofs.Crosses
import Proofs.Hull
import Proofs.Placed

/-!
# The primitives do what they must

In this file we prove the statements of `Proofs/Specs.lean` about the primitive solids.

## Main statements

* `LeanKernel.Spec.block_holds`: `Solid.block lo hi` is the points between its two corners.
* `LeanKernel.Spec.ball_holds`: `Solid.ball c r` is the points at most `r` from `c`.
* `LeanKernel.Spec.cylinder_holds`: `Solid.cylinder p q r` is the points at most `r` from the segment from `p` to `q`,
  with their foot on it.

## Tags

specification, primitive, block, ball, cylinder
-/

open Set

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
    Bool.false_eq_true, ↓reduceIte, sideAt_plane_nonpos, Set.mem_ofPred_eq, vec, V3.of, V3.dot, V3.at_, Arith.of, o, z,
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
    Set.mem_ofPred_eq, dist2, Fin.sum_univ_three]
  have e : (V3.at_ x - V3.of c).dot (V3.at_ x - V3.of c) = (x 0 - pt c 0) ^ 2 + (x 1 - pt c 1) ^ 2 + (x 2 - pt c 2) ^ 2 := by
    show (x 0 - c.x.val) * (x 0 - c.x.val) + (x 1 - c.y.val) * (x 1 - c.y.val) + (x 2 - c.z.val) * (x 2 - c.z.val) = _
    simp only [pt, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    ring
  rw [e]

/-- A point is inside a cylinder, or on it, just where its squared distance from the axis is at most `r2`. -/
theorem sideAt_cyl_nonpos (c a : P3) (r2 : Surd) (p : V3 ℝ) :
    (Surf.cyl c a r2).sideAt p ≤ 0 ↔ (Surf.cyl c a r2).poly p ≤ 0 := by
  rw [show (Surf.cyl c a r2).sideAt p = SignType.sign ((Surf.cyl c a r2).poly p) from rfl, sign_nonpos_iff]

/-- Within `ρ` of the axis `a` and between the planes square to it at its two ends, or at most `ρ` from a point of
the segment, with that point the foot: the same, for `w` the point less the segment's start. -/
theorem tube_iff (w0 w1 w2 a0 a1 a2 ρ : ℝ) (S0 : a0 * a0 + a1 * a1 + a2 * a2 ≠ 0) :
    (w0 * w0 + w1 * w1 + w2 * w2 - 1 / (a0 * a0 + a1 * a1 + a2 * a2) *
        ((a0 * w0 + a1 * w1 + a2 * w2) * (a0 * w0 + a1 * w1 + a2 * w2)) ≤ ρ ∧
      a0 * w0 + a1 * w1 + a2 * w2 ≤ a0 * a0 + a1 * a1 + a2 * a2 ∧ 0 ≤ a0 * w0 + a1 * w1 + a2 * w2) ↔
    ∃ t ∈ Icc (0 : ℝ) 1, (w0 - t * a0) * a0 + (w1 - t * a1) * a1 + (w2 - t * a2) * a2 = 0 ∧
      (w0 - t * a0) ^ 2 + (w1 - t * a1) ^ 2 + (w2 - t * a2) ^ 2 ≤ ρ := by
  set S := a0 * a0 + a1 * a1 + a2 * a2
  set h := a0 * w0 + a1 * w1 + a2 * w2
  have S1 : 0 < S := lt_of_le_of_ne (by nlinarith [mul_self_nonneg a0, mul_self_nonneg a1, mul_self_nonneg a2]) (Ne.symm S0)
  have d : ∀ t, (w0 - t * a0) ^ 2 + (w1 - t * a1) ^ 2 + (w2 - t * a2) ^ 2 =
      w0 * w0 + w1 * w1 + w2 * w2 - 1 / S * (h * h) + S * (t - h / S) ^ 2 := by
    intro t; field_simp; ring
  constructor
  · rintro ⟨k, hi, lo⟩
    refine ⟨h / S, ⟨div_nonneg lo S1.le, (div_le_one S1).2 hi⟩, ?_, ?_⟩
    · field_simp; ring
    · rw [d]; simpa using k
  · rintro ⟨t, ⟨t0, t1⟩, e, k⟩
    have ht : h = t * S := by linarith [e]
    refine ⟨?_, ?_, ?_⟩
    · rw [d] at k; nlinarith [sq_nonneg (t - h / S), S1]
    · rw [ht]; nlinarith
    · rw [ht]; exact mul_nonneg t0 S1.le

theorem cylinder_holds : cylinder := by
  intro p q r hp hq hr hno
  unfold Solid.cylinder at hno ⊢
  dsimp only at hno ⊢
  split_ifs at hno ⊢ with h
  · simp [Solid.no] at hno
  rw [Bool.or_eq_true, not_or] at h
  have ha : (q - p).Fit := fit_sub3 hq hp
  have A0 : (q - p).real.dot (q - p).real ≠ 0 := fun e => h.2 ((isZero_dot ha).2 e)
  have inv : (1 / (q - p).dot (q - p)).val = 1 / (q - p).real.dot (q - p).real := by
    have one : (1 : Surd).Fit := Surd.fit_ofRat _
    have o : (1 : Surd).val = 1 := by show (Surd.ofRat _).val = _; rw [Surd.val_ofRat]; norm_num
    rw [(Surd.div_spec one (fit_dot ha ha)).2, real_dot ha ha, o]
  have rr : (r * r).val = r.val ^ 2 := by rw [Surd.val_mul hr.real hr.real]; ring
  ext x
  simp only [Solid.body, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Bool.false_eq_true,
    ↓reduceIte, sideAt_cyl_nonpos, sideAt_plane_nonpos, Set.mem_ofPred_eq, Surf.poly]
  rw [show (Arith.of (1 / V3.dot (q - p) (q - p)) : ℝ) = (1 / V3.dot (q - p) (q - p)).val from rfl, inv,
    show (Arith.of (r * r) : ℝ) = (r * r).val from rfl, rr, real_dot ha hq, Surd.val_neg, real_dot ha hp]
  have A1 : (q.x.val - p.x.val) * (q.x.val - p.x.val) + (q.y.val - p.y.val) * (q.y.val - p.y.val) +
      (q.z.val - p.z.val) * (q.z.val - p.z.val) ≠ 0 := by
    rw [real_sub3] at A0; exact A0
  have key := tube_iff (x 0 - p.x.val) (x 1 - p.y.val) (x 2 - p.z.val) (q.x.val - p.x.val) (q.y.val - p.y.val)
    (q.z.val - p.z.val) (r.val ^ 2) A1
  simp only [real_sub3, V3.real, V3.of, V3.at_, V3.dot, Arith.of, Surd.val_neg, Surd.val_sub] at key ⊢
  simp only [dot, dist2, Fin.sum_univ_three, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, pt,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  have sx : ∀ a b : V3 ℝ, (a - b).x = a.x - b.x := fun _ _ => rfl
  have sy : ∀ a b : V3 ℝ, (a - b).y = a.y - b.y := fun _ _ => rfl
  have sz : ∀ a b : V3 ℝ, (a - b).z = a.z - b.z := fun _ _ => rfl
  have tx : ∀ a b : P3, (a - b).x = a.x - b.x := fun _ _ => rfl
  have ty : ∀ a b : P3, (a - b).y = a.y - b.y := fun _ _ => rfl
  have tz : ∀ a b : P3, (a - b).z = a.z - b.z := fun _ _ => rfl
  have nx : ∀ a : P3, (-a).x = -a.x := fun _ => rfl
  have ny : ∀ a : P3, (-a).y = -a.y := fun _ => rfl
  have nz : ∀ a : P3, (-a).z = -a.z := fun _ => rfl
  simp only [sx, sy, sz, tx, ty, tz, nx, ny, nz, Surd.val_sub, Surd.val_neg]
  constructor
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨t, ht, e, k⟩ := key.1 ⟨by linarith, by linarith, by linarith⟩
    exact ⟨t, ht, by linarith, by linarith⟩
  · rintro ⟨t, ht, e, k⟩
    obtain ⟨h1, h2, h3⟩ := key.2 ⟨t, ht, by linarith, by linarith⟩
    exact ⟨by linarith, by linarith, by linarith⟩

end LeanKernel.Spec
