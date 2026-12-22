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

/-- The point set of a block that the kernel does not refuse, whatever the order of its corners: where a coordinate of
`lo` is above that of `hi`, there are no points. -/
theorem body_block (lo hi : P3) (hno : (Solid.block lo hi).no = none) :
    (Solid.block lo hi).body = {x | ∀ i, pt lo i ≤ x i ∧ x i ≤ pt hi i} := by
  unfold Solid.block at hno ⊢
  split_ifs at hno ⊢
  · simp [Solid.no] at hno
  ext x
  have o : ((1 : Surd)).val = 1 := Surd.val_ofRat 1
  have z : ((0 : Surd)).val = 0 := Surd.val_ofRat 0
  have m : ((-1 : Surd)).val = -1 := by rw [Surd.val_neg, o]
  simp only [Solid.body, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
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

theorem block_holds : block := fun lo hi _ _ _ _ _ => body_block lo hi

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
  simp only [V3.real, V3.of, V3.at_, V3.dot, Arith.of] at key ⊢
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

/-- A frustum's cone and end planes, in the squared distance `d` from its start, the length `h` along its axis times the
axis's length, and that length squared `S2`: inside the cone from its tip at `R / (R - S)` of the way, and between the
planes, just where some foot at the fraction `t` of the way is at most `R + t (S - R)` away. -/
theorem cone_core (d h S2 R S G P : ℝ) (Sp : 0 < S2) (RS : S < R) (S0 : 0 ≤ S) (eG : G = R / (R - S) * S2 - h)
    (eP : P = d - 2 * (R / (R - S)) * h + (R / (R - S)) ^ 2 * S2 - (1 + (R - S) * (R - S) / S2) / S2 * (G * G)) :
    (0 ≤ G ∧ P ≤ 0 ∧ h ≤ S2 ∧ 0 ≤ h) ↔
    ∃ t ∈ Icc (0 : ℝ) 1, h - t * S2 = 0 ∧ d - 2 * t * h + t ^ 2 * S2 ≤ (R + t * (S - R)) ^ 2 := by
  subst eG eP
  have D : 0 < R - S := sub_pos.2 RS
  have l1 : 1 ≤ R / (R - S) := (one_le_div D).2 (by linarith)
  -- With the foot `τ = h / S2`, the cone's test is the distance from the axis against the radius there.
  have e : ∀ τ, h = τ * S2 →
      d - 2 * (R / (R - S)) * h + (R / (R - S)) ^ 2 * S2 - (1 + (R - S) * (R - S) / S2) / S2 *
        ((R / (R - S) * S2 - h) * (R / (R - S) * S2 - h)) = (d - 2 * τ * h + τ ^ 2 * S2) - (R + τ * (S - R)) ^ 2 := by
    intro τ ht; subst ht; field_simp; ring
  constructor
  · rintro ⟨-, k, hi, lo⟩
    refine ⟨h / S2, ⟨div_nonneg lo Sp.le, (div_le_one Sp).2 hi⟩, by field_simp; ring, ?_⟩
    have := e (h / S2) (by field_simp)
    linarith
  · rintro ⟨t, ⟨t0, t1⟩, ht, k⟩
    have ht' : h = t * S2 := by linarith
    refine ⟨?_, by rw [e t ht']; linarith, by rw [ht']; nlinarith, by rw [ht']; exact mul_nonneg t0 Sp.le⟩
    rw [ht']; nlinarith

/-- A point is inside a cone, or on it, just where it is on the side its axis points to from the tip and within the
cone's slope of the axis. -/
theorem sideAt_cone_nonpos (c a : P3) (k2 : Surd) (p : V3 ℝ) :
    (Surf.cone c a k2).sideAt p ≤ 0 ↔ ¬ (V3.of a : V3 ℝ).dot (p - V3.of c) < 0 ∧ (Surf.cone c a k2).poly p ≤ 0 := by
  rw [show (Surf.cone c a k2).sideAt p = if (V3.of a : V3 ℝ).dot (p - V3.of c) < 0 then 1
    else SignType.sign ((Surf.cone c a k2).poly p) from rfl]
  split_ifs with h
  · simp [h]
  · simp [h, sign_nonpos_iff]

/-- The frustum's solid, its radii in order, is the frustum's points. -/
theorem frustum_prim (p q : P3) (r s : Surd) (b : Option Box) (hp : p.Fit) (hq : q.Fit) (hr : r.Fit) (hs : s.Fit)
    (RS : s.val < r.val) (S0 : 0 ≤ s.val) (A0 : (q - p).isZero = false) :
    (Solid.prim [(Surf.cone (p + V3.smul (r / (r - s)) (q - p)) (-(q - p)) ((r - s) * (r - s) / V3.dot (q - p) (q - p)),
        false), (Surf.plane (q - p) (V3.dot (q - p) q), false), (Surf.plane (-(q - p)) (-V3.dot (q - p) p), false)]
        b).body =
      {x | ∃ t ∈ Icc 0 1, dot (x - pt p - t • (pt q - pt p)) (pt q - pt p) = 0 ∧
        dist2 x (pt p + t • (pt q - pt p)) ≤ (r.val + t * (s.val - r.val)) ^ 2} := by
  have ha : (q - p).Fit := fit_sub3 hq hp
  have hd := fit_dot ha ha
  have hrs := (Surd.sub_fit hr hs).1
  have hl := Surd.div_spec hr hrs
  have hk := Surd.div_spec (Surd.mul_fit hrs hrs).1 hd
  ext x
  simp only [Solid.body, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Bool.false_eq_true,
    ↓reduceIte, sideAt_cone_nonpos, sideAt_plane_nonpos, Set.mem_ofPred_eq, Surf.poly]
  have hn : (-(q - p)).Fit := fit_neg3 ha
  have one : (1 : Surd).Fit := Surd.fit_ofRat _
  have o : (1 : Surd).val = 1 := by show (Surd.ofRat _).val = _; rw [Surd.val_ofRat]; norm_num
  have hF := Surd.div_spec (Surd.add_fit one hk.1).1 (fit_dot hn hn)
  have nn : (V3.dot (-(q - p)) (-(q - p))).val = (V3.dot (q - p) (q - p)).val := by
    rw [real_dot hn hn, real_dot ha ha, real_neg3]; simp only [V3.dot]; ring
  have A1 : (q.x.val - p.x.val) * (q.x.val - p.x.val) + (q.y.val - p.y.val) * (q.y.val - p.y.val) +
      (q.z.val - p.z.val) * (q.z.val - p.z.val) ≠ 0 := by
    intro e
    have z := (isZero_dot ha).2 (by rw [real_sub3]; exact e)
    rw [A0] at z; exact Bool.false_ne_true z
  have Sp : 0 < (q.x.val - p.x.val) * (q.x.val - p.x.val) + (q.y.val - p.y.val) * (q.y.val - p.y.val) +
      (q.z.val - p.z.val) * (q.z.val - p.z.val) := by
    have n0 := mul_self_nonneg (q.x.val - p.x.val)
    have n1 := mul_self_nonneg (q.y.val - p.y.val)
    have n2 := mul_self_nonneg (q.z.val - p.z.val)
    exact lt_of_le_of_ne (by linarith) (Ne.symm A1)
  rw [show (Arith.of ((1 + (r - s) * (r - s) / V3.dot (q - p) (q - p)) / V3.dot (-(q - p)) (-(q - p))) : ℝ) =
      ((1 + (r - s) * (r - s) / V3.dot (q - p) (q - p)) / V3.dot (-(q - p)) (-(q - p))).val from rfl, hF.2, nn,
    Surd.val_add, o, hk.2, Surd.val_mul hrs.real hrs.real, Surd.val_sub, real_dot ha ha, real_dot ha hq, Surd.val_neg,
    real_dot ha hp]
  have sx : ∀ a b : V3 ℝ, (a - b).x = a.x - b.x := fun _ _ => rfl
  have sy : ∀ a b : V3 ℝ, (a - b).y = a.y - b.y := fun _ _ => rfl
  have sz : ∀ a b : V3 ℝ, (a - b).z = a.z - b.z := fun _ _ => rfl
  have tx : ∀ a b : P3, (a - b).x = a.x - b.x := fun _ _ => rfl
  have ty : ∀ a b : P3, (a - b).y = a.y - b.y := fun _ _ => rfl
  have tz : ∀ a b : P3, (a - b).z = a.z - b.z := fun _ _ => rfl
  have ux : ∀ a b : P3, (a + b).x = a.x + b.x := fun _ _ => rfl
  have uy : ∀ a b : P3, (a + b).y = a.y + b.y := fun _ _ => rfl
  have uz : ∀ a b : P3, (a + b).z = a.z + b.z := fun _ _ => rfl
  have nx : ∀ a : P3, (-a).x = -a.x := fun _ => rfl
  have ny : ∀ a : P3, (-a).y = -a.y := fun _ => rfl
  have nz : ∀ a : P3, (-a).z = -a.z := fun _ => rfl
  have lv := hl.2
  have mx : (r / (r - s) * (q.x - p.x)).val = r.val / (r.val - s.val) * (q.x.val - p.x.val) := by
    rw [Surd.val_mul hl.1.real (show (q.x - p.x).Real from ha.1.real), lv, Surd.val_sub, Surd.val_sub]
  have my : (r / (r - s) * (q.y - p.y)).val = r.val / (r.val - s.val) * (q.y.val - p.y.val) := by
    rw [Surd.val_mul hl.1.real (show (q.y - p.y).Real from ha.2.1.real), lv, Surd.val_sub, Surd.val_sub]
  have mz : (r / (r - s) * (q.z - p.z)).val = r.val / (r.val - s.val) * (q.z.val - p.z.val) := by
    rw [Surd.val_mul hl.1.real (show (q.z - p.z).Real from ha.2.2.real), lv, Surd.val_sub, Surd.val_sub]
  simp only [V3.real, V3.of, V3.at_, V3.dot, V3.smul, Arith.of, sx, sy, sz, ux, uy, uz, nx, ny, nz, mx, my,
    mz, Surd.val_add, Surd.val_neg, tx, ty, tz, Surd.val_sub]
  simp only [dot, dist2, Fin.sum_univ_three, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, pt,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  have core := fun G P => cone_core
    ((x 0 - p.x.val) * (x 0 - p.x.val) + (x 1 - p.y.val) * (x 1 - p.y.val) + (x 2 - p.z.val) * (x 2 - p.z.val))
    ((q.x.val - p.x.val) * (x 0 - p.x.val) + (q.y.val - p.y.val) * (x 1 - p.y.val) + (q.z.val - p.z.val) * (x 2 - p.z.val))
    _ r.val s.val G P Sp RS S0
  constructor
  · rintro ⟨⟨h0, h1⟩, h2, h3⟩
    obtain ⟨t, ht, e, k⟩ := (core _ _ (by ring) (by ring)).1 ⟨not_lt.1 h0, h1, by linarith, by linarith⟩
    exact ⟨t, ht, by linarith, by linarith⟩
  · rintro ⟨t, ht, e, k⟩
    obtain ⟨h0, h1, h2, h3⟩ := (core _ _ rfl rfl).2 ⟨t, ht, by linarith, by linarith⟩
    exact ⟨⟨not_lt.2 (by linear_combination h0), by linear_combination h1⟩, by linarith, by linarith⟩

/-- A frustum is the same set from its other end, the fraction along it counted back. -/
theorem frustum_swap (P Q : R3) (R S : ℝ) :
    {x : R3 | ∃ t ∈ Icc (0 : ℝ) 1, dot (x - Q - t • (P - Q)) (P - Q) = 0 ∧
      dist2 x (Q + t • (P - Q)) ≤ (S + t * (R - S)) ^ 2} =
    {x | ∃ t ∈ Icc (0 : ℝ) 1, dot (x - P - t • (Q - P)) (Q - P) = 0 ∧
      dist2 x (P + t • (Q - P)) ≤ (R + t * (S - R)) ^ 2} := by
  have m : ∀ t : ℝ, t ∈ Icc (0 : ℝ) 1 → 1 - t ∈ Icc (0 : ℝ) 1 := fun t ⟨a, b⟩ => ⟨by linarith, by linarith⟩
  have f : ∀ t : ℝ, Q + t • (P - Q) = P + (1 - t) • (Q - P) := fun t => by
    ext i; simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
  have d : ∀ v : R3, dot v (P - Q) = -dot v (Q - P) := fun v => by
    simp only [dot, Pi.sub_apply, ← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
  ext x
  have g : ∀ t : ℝ, x - Q - t • (P - Q) = x - P - (1 - t) • (Q - P) := fun t => by
    ext i; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  constructor
  · rintro ⟨t, ht, e, k⟩
    refine ⟨1 - t, m t ht, ?_, ?_⟩
    · rw [d, g, neg_eq_zero] at e; exact e
    · rw [f] at k; convert k using 2; ring
  · rintro ⟨t, ht, e, k⟩
    refine ⟨1 - t, m t ht, ?_, ?_⟩
    · rw [d, g, sub_sub_cancel, neg_eq_zero]; exact e
    · rw [f, sub_sub_cancel]; convert k using 2; ring

theorem frustum_holds : frustum := by
  intro p q r s hp hq hr hs r0 s0 hno
  unfold Solid.frustum at hno ⊢
  dsimp only at hno ⊢
  split_ifs at hno ⊢ with hrs
  · have e := (Surd.beq_spec hr hs).1 hrs
    rw [cylinder_holds p q r hp hq hr hno]
    ext x
    simp only [Set.mem_ofPred_eq, e, sub_self, mul_zero, add_zero]
  all_goals try (simp [Solid.no] at hno; done)
  · rename_i lt ok
    simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at ok
    exact (frustum_prim q p s r _ hq hp hs hr ((Surd.lt_spec hr hs).1 lt) r0 ok.2).trans (frustum_swap _ _ _ _)
  · rename_i lt ok
    simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at ok
    have ne : r.val ≠ s.val := fun e => hrs ((Surd.beq_spec hr hs).2 e)
    have le : s.val ≤ r.val := not_lt.1 fun h => lt ((Surd.lt_spec hr hs).2 h)
    exact frustum_prim p q r s _ hp hq hr hs (lt_of_le_of_ne le (Ne.symm ne)) s0 ok.2

/-- Bessel's inequality for the axis and a unit vector square to it: no more of `w` lies along the two than all of it. -/
theorem bessel3 (w0 w1 w2 a0 a1 a2 u0 u1 u2 : ℝ) (S0 : 0 < (a0 * a0 + a1 * a1 + a2 * a2))
    (hua : u0 * a0 + u1 * a1 + u2 * a2 = 0) (huu : u0 * u0 + u1 * u1 + u2 * u2 = 1) :
    (w0 * u0 + w1 * u1 + w2 * u2) ^ 2 ≤ (w0 * w0 + w1 * w1 + w2 * w2) - 1 / (a0 * a0 + a1 * a1 + a2 * a2) * ((a0 * w0 + a1 * w1 + a2 * w2) * (a0 * w0 + a1 * w1 + a2 * w2)) := by
  have key : (a0 * a0 + a1 * a1 + a2 * a2) * ((a0 * a0 + a1 * a1 + a2 * a2) * (w0 * w0 + w1 * w1 + w2 * w2) - (a0 * a0 + a1 * a1 + a2 * a2) * (w0 * u0 + w1 * u1 + w2 * u2) ^ 2 - (a0 * w0 + a1 * w1 + a2 * w2) ^ 2) =
      ((a0 * a0 + a1 * a1 + a2 * a2) * w0 - (a0 * a0 + a1 * a1 + a2 * a2) * (w0 * u0 + w1 * u1 + w2 * u2) * u0 - (a0 * w0 + a1 * w1 + a2 * w2) * a0) ^ 2 + ((a0 * a0 + a1 * a1 + a2 * a2) * w1 - (a0 * a0 + a1 * a1 + a2 * a2) * (w0 * u0 + w1 * u1 + w2 * u2) * u1 - (a0 * w0 + a1 * w1 + a2 * w2) * a1) ^ 2 + ((a0 * a0 + a1 * a1 + a2 * a2) * w2 - (a0 * a0 + a1 * a1 + a2 * a2) * (w0 * u0 + w1 * u1 + w2 * u2) * u2 - (a0 * w0 + a1 * w1 + a2 * w2) * a2) ^ 2 := by
    linear_combination (-(a0 * a0 + a1 * a1 + a2 * a2) ^ 2 * (w0 * u0 + w1 * u1 + w2 * u2) ^ 2) * huu + (-2 * (a0 * a0 + a1 * a1 + a2 * a2) * (w0 * u0 + w1 * u1 + w2 * u2) * (a0 * w0 + a1 * w1 + a2 * w2)) * hua
  have n : 0 ≤ (a0 * a0 + a1 * a1 + a2 * a2) * (w0 * w0 + w1 * w1 + w2 * w2) - (a0 * a0 + a1 * a1 + a2 * a2) * (w0 * u0 + w1 * u1 + w2 * u2) ^ 2 - (a0 * w0 + a1 * w1 + a2 * w2) ^ 2 :=
    le_of_mul_le_mul_left (by rw [mul_zero, key]; positivity) S0
  rw [show 1 / (a0 * a0 + a1 * a1 + a2 * a2) * ((a0 * w0 + a1 * w1 + a2 * w2) * (a0 * w0 + a1 * w1 + a2 * w2)) =
    (a0 * w0 + a1 * w1 + a2 * w2) ^ 2 / (a0 * a0 + a1 * a1 + a2 * a2) by ring, le_sub_comm, div_le_iff₀ S0]
  linarith

/-- Some unit vector is square to an axis. -/
theorem perp3 (a0 a1 a2 : ℝ) : ∃ u0 u1 u2 : ℝ, u0 * a0 + u1 * a1 + u2 * a2 = 0 ∧ u0 * u0 + u1 * u1 + u2 * u2 = 1 := by
  rcases (add_nonneg (mul_self_nonneg a0) (mul_self_nonneg a1)).lt_or_eq with h | h
  · have n := Real.sqrt_pos.2 h
    have nn := Real.mul_self_sqrt h.le
    refine ⟨a1 / Real.sqrt (a0 * a0 + a1 * a1), -a0 / Real.sqrt (a0 * a0 + a1 * a1), 0, ?_, ?_⟩
    · field_simp; ring
    · rw [div_mul_div_comm, div_mul_div_comm, nn, ← add_div, mul_zero, add_zero, neg_mul_neg, add_comm (a1 * a1),
        div_self h.ne']
  · have a0z : a0 = 0 := by nlinarith [mul_self_nonneg a0, mul_self_nonneg a1]
    exact ⟨1, 0, 0, by rw [a0z]; ring, by ring⟩


/-- A point is within `√r2` of some point of the circle of radius `R` about the axis, just where the torus's two tests
put it inside: nearer the centre than the circle's points are far, or no further from the circle than its tube. -/
theorem circle3 (w0 w1 w2 a0 a1 a2 R r2 : ℝ) (Rp : 0 < R) (S0 : 0 < (a0 * a0 + a1 * a1 + a2 * a2)) :
    (∃ u0 u1 u2 : ℝ, u0 * a0 + u1 * a1 + u2 * a2 = 0 ∧ u0 * u0 + u1 * u1 + u2 * u2 = 1 ∧
      (w0 - R * u0) ^ 2 + (w1 - R * u1) ^ 2 + (w2 - R * u2) ^ 2 ≤ r2) ↔
    (((w0 * w0 + w1 * w1 + w2 * w2) + (R * R - r2)) < 0 ∨ ¬ ((w0 * w0 + w1 * w1 + w2 * w2) + (R * R - r2)) < 0 ∧ ((w0 * w0 + w1 * w1 + w2 * w2) + (R * R - r2)) * ((w0 * w0 + w1 * w1 + w2 * w2) + (R * R - r2)) - 4 * R * R * ((w0 * w0 + w1 * w1 + w2 * w2) - 1 / (a0 * a0 + a1 * a1 + a2 * a2) * ((a0 * w0 + a1 * w1 + a2 * w2) * (a0 * w0 + a1 * w1 + a2 * w2))) ≤ 0) := by
  -- The squared distance from the circle's point at `u` is `|w|² - 2 R (w · u) + R²`.
  have dist : ∀ u0 u1 u2 : ℝ, u0 * u0 + u1 * u1 + u2 * u2 = 1 →
      (w0 - R * u0) ^ 2 + (w1 - R * u1) ^ 2 + (w2 - R * u2) ^ 2 = (w0 * w0 + w1 * w1 + w2 * w2) - 2 * R * (w0 * u0 + w1 * u1 + w2 * u2) + R * R :=
    fun u0 u1 u2 h => by linear_combination R * R * h
  constructor
  · rintro ⟨u0, u1, u2, hua, huu, hd⟩
    have b := bessel3 w0 w1 w2 a0 a1 a2 u0 u1 u2 S0 hua huu
    rw [dist u0 u1 u2 huu] at hd
    by_cases hk0 : ((w0 * w0 + w1 * w1 + w2 * w2) + (R * R - r2)) < 0
    · exact Or.inl hk0
    refine Or.inr ⟨hk0, ?_⟩
    have m := mul_self_le_mul_self (not_lt.1 hk0) (show ((w0 * w0 + w1 * w1 + w2 * w2) + (R * R - r2)) ≤ 2 * R * (w0 * u0 + w1 * u1 + w2 * u2) by linarith)
    have := mul_le_mul_of_nonneg_left b (show 0 ≤ 4 * R * R by positivity)
    nlinarith
  · intro h
    obtain ⟨v0, v1, v2, hva, hvv⟩ := perp3 a0 a1 a2
    have ρ0 : 0 ≤ ((w0 * w0 + w1 * w1 + w2 * w2) - 1 / (a0 * a0 + a1 * a1 + a2 * a2) * ((a0 * w0 + a1 * w1 + a2 * w2) * (a0 * w0 + a1 * w1 + a2 * w2))) := le_trans (sq_nonneg _) (bessel3 w0 w1 w2 a0 a1 a2 v0 v1 v2 S0 hva hvv)
    have ρρ := Real.mul_self_sqrt ρ0
    have h2 : 0 ≤ 2 * R * √((w0 * w0 + w1 * w1 + w2 * w2) - 1 / (a0 * a0 + a1 * a1 + a2 * a2) * ((a0 * w0 + a1 * w1 + a2 * w2) * (a0 * w0 + a1 * w1 + a2 * w2))) := by positivity
    have kle : ((w0 * w0 + w1 * w1 + w2 * w2) + (R * R - r2)) ≤ 2 * R * √((w0 * w0 + w1 * w1 + w2 * w2) - 1 / (a0 * a0 + a1 * a1 + a2 * a2) * ((a0 * w0 + a1 * w1 + a2 * w2) * (a0 * w0 + a1 * w1 + a2 * w2))) := by
      rcases h with h | ⟨-, h⟩
      · linarith
      · by_contra hc
        have := mul_self_lt_mul_self h2 (not_le.1 hc)
        nlinarith
    rcases ρ0.lt_or_eq with hp | hz
    · obtain ⟨c, hc0⟩ : ∃ c, c = (a0 * w0 + a1 * w1 + a2 * w2) / (a0 * a0 + a1 * a1 + a2 * a2) := ⟨_, rfl⟩
      have hc : c * (a0 * a0 + a1 * a1 + a2 * a2) = (a0 * w0 + a1 * w1 + a2 * w2) := by rw [hc0, div_mul_cancel₀ _ S0.ne']
      have hcA : c * (a0 * w0 + a1 * w1 + a2 * w2) = 1 / (a0 * a0 + a1 * a1 + a2 * a2) * ((a0 * w0 + a1 * w1 + a2 * w2) * (a0 * w0 + a1 * w1 + a2 * w2)) := by rw [hc0]; ring
      have ρp := Real.sqrt_pos.2 hp
      generalize √((w0 * w0 + w1 * w1 + w2 * w2) - 1 / (a0 * a0 + a1 * a1 + a2 * a2) * ((a0 * w0 + a1 * w1 + a2 * w2) * (a0 * w0 + a1 * w1 + a2 * w2))) = ρ at ρρ ρp kle
      have hua : ((w0 - c * a0) / ρ) * a0 + ((w1 - c * a1) / ρ) * a1 + ((w2 - c * a2) / ρ) * a2 = 0 := by
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, ← add_div, div_eq_zero_iff]
        left; linear_combination (-1 : ℝ) * hc
      have hwu : w0 * ((w0 - c * a0) / ρ) + w1 * ((w1 - c * a1) / ρ) + w2 * ((w2 - c * a2) / ρ) = ρ := by
        rw [mul_div_assoc', mul_div_assoc', mul_div_assoc', ← add_div, ← add_div, div_eq_iff ρp.ne', ρρ]
        linear_combination (-1 : ℝ) * hcA
      have huu : ((w0 - c * a0) / ρ) * ((w0 - c * a0) / ρ) + ((w1 - c * a1) / ρ) * ((w1 - c * a1) / ρ) + ((w2 - c * a2) / ρ) * ((w2 - c * a2) / ρ) = 1 := by
        rw [div_mul_div_comm, div_mul_div_comm, div_mul_div_comm, ← add_div, ← add_div,
          div_eq_one_iff_eq (mul_pos ρp ρp).ne', ρρ]
        linear_combination c * hc - hcA
      exact ⟨_, _, _, hua, huu, by rw [dist _ _ _ huu, hwu]; linarith⟩
    · have b := bessel3 w0 w1 w2 a0 a1 a2 v0 v1 v2 S0 hva hvv
      rw [← hz] at b kle
      have z : w0 * v0 + w1 * v1 + w2 * v2 = 0 := pow_eq_zero_iff (n := 2) two_ne_zero |>.1 (le_antisymm b (sq_nonneg _))
      rw [Real.sqrt_zero, mul_zero] at kle
      exact ⟨v0, v1, v2, hva, hvv, by rw [dist _ _ _ hvv, z]; linarith⟩

/-- With its centre circle on the near side of the axis, a point is inside a torus, or on it, just where it is nearer
the centre than the circle's points are far, or else its polynomial is not positive. -/
theorem sideAt_torus_nonpos (c a : P3) (R r : Surd) (p : V3 ℝ) (hR : ¬ R.val < 0) :
    (Surf.torus c a R r).sideAt p ≤ 0 ↔
      Surf.twice c R r p < 0 ∨ ¬ Surf.twice c R r p < 0 ∧ (Surf.torus c a R r).poly p ≤ 0 := by
  rw [show (Surf.torus c a R r).sideAt p = if R.val < 0 then (if Surf.twice c R r p < 0 then -SignType.sign
      ((Surf.torus c a R r).poly p) else if Surf.twice c R r p = 0 ∧ SignType.sign ((Surf.torus c a R r).poly p) = 0
      then 0 else 1) else if Surf.twice c R r p < 0 then -1 else SignType.sign ((Surf.torus c a R r).poly p) from rfl,
    ite_eq_right hR]
  split_ifs with h <;> simp [h, sign_nonpos_iff]

/-- A point of space is its three coordinates. -/
theorem exists_r3 (P : R3 → Prop) : (∃ u : R3, P u) ↔ ∃ u0 u1 u2 : ℝ, P ![u0, u1, u2] :=
  ⟨fun ⟨u, h⟩ => ⟨u 0, u 1, u 2, by convert h; ext i; fin_cases i <;> rfl⟩, fun ⟨_, _, _, h⟩ => ⟨_, h⟩⟩

theorem ring_holds : ring := by
  intro c a R r hc ha hR hr Rp hno
  unfold Solid.ring at hno ⊢
  dsimp only at hno ⊢
  split_ifs at hno ⊢ with h
  · simp [Solid.no] at hno
  all_goals
  simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at h
  have hd := fit_dot ha ha
  have one : (1 : Surd).Fit := Surd.fit_ofRat _
  have o : (1 : Surd).val = 1 := by show (Surd.ofRat _).val = _; rw [Surd.val_ofRat]; norm_num
  have four : (4 : Surd).val = 4 := by show (Surd.ofRat _).val = _; rw [Surd.val_ofRat]; norm_num
  have f4 : (4 : Surd).Fit := Surd.fit_ofRat _
  have h4 : (4 * R).val = 4 * R.val := by rw [Surd.val_mul f4.real hR.real, four]
  have S0 : 0 < a.x.val * a.x.val + a.y.val * a.y.val + a.z.val * a.z.val := by
    have n : a.real.dot a.real ≠ 0 := fun e => by rw [(isZero_dot ha).2 e] at h; exact Bool.false_ne_true h.2.symm
    have n0 := mul_self_nonneg a.x.val
    have n1 := mul_self_nonneg a.y.val
    have n2 := mul_self_nonneg a.z.val
    exact lt_of_le_of_ne (by linarith) (Ne.symm n)
  have e : ∀ y c R u : ℝ, y - (c + R * u) = (y - c) - R * u := fun _ _ _ _ => by ring
  ext x
  simp only [Solid.body, List.mem_cons, List.not_mem_nil, or_false, forall_eq, Bool.false_eq_true,
    ↓reduceIte, sideAt_torus_nonpos _ _ _ _ _ (not_lt.2 Rp.le), Set.mem_ofPred_eq, Surf.poly, Surf.twice, exists_r3]
  rw [show (Arith.of (1 / V3.dot a a) : ℝ) = (1 / V3.dot a a).val from rfl, (Surd.div_spec one hd).2, o, real_dot ha ha,
    show (Arith.of (R * R - r * r) : ℝ) = (R * R - r * r).val from rfl, Surd.val_sub,
    Surd.val_mul hR.real hR.real, Surd.val_mul hr.real hr.real,
    show (Arith.of (4 * R * R) : ℝ) = (4 * R * R).val from rfl, Surd.val_mul (Surd.mul_fit f4 hR).1.real hR.real,
    h4]
  simp only [V3.real, V3.of, V3.at_, V3.dot, Arith.of, dot, dist2, Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, pt, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
    e, sq]
  have := (circle3 (x 0 - c.x.val) (x 1 - c.y.val) (x 2 - c.z.val) a.x.val a.y.val a.z.val R.val (r.val * r.val) Rp
    S0).symm
  have sx : ∀ a b : V3 ℝ, (a - b).x = a.x - b.x := fun _ _ => rfl
  have sy : ∀ a b : V3 ℝ, (a - b).y = a.y - b.y := fun _ _ => rfl
  have sz : ∀ a b : V3 ℝ, (a - b).z = a.z - b.z := fun _ _ => rfl
  simp only [sq] at this
  simp only [sx, sy, sz]
  exact this

end LeanKernel.Spec
