import Proofs.ArcSolids

/-!
# Revolved outlines with arcs

In this file we prove that the regularized point set of an outline of segments and circular arcs that
`Solid.revolvePath` accepts is the points whose distance from the z axis, with their height, is in the region that the
outline encloses (`Spec.revolveArcs`).

## Main statements

* `LeanKernel.Spec.revolveArcs_holds`: the statement above.
* `LeanKernel.Planar.fst_nonneg_of_past`: an arc whose ends are not past the axis, and that the kernel's test does not
  find past it, is not past it.
* `LeanKernel.Planar.mem_torus`: the side of a torus about the z axis is that of its circle.

## Tags

solid of revolution, circular arc, sphere, torus, regularized set
-/

open Set Filter Topology

namespace LeanKernel.Planar

open Spec
open Solid (Leg P2 Cap axial continuous_axial exists_lift)

/-! ### The arc and the axis -/

section Past

variable {a c b : P2} {ccw : Bool} (fa : FitP a) (f : legFit (.arc c ccw b))
include fa f

/-- The kernel's test of a point against the chord of an arc. -/
theorem holds_arc {x : P2} (fx : FitP x) (h : 0 ≤ cross2 (pt2 (arcCap a c ccw b).a) (pt2 (arcCap a c ccw b).b) (pt2 x)) :
    Leg.holds a (.arc c ccw b) x = true := by
  refine holds_of_kept fx fun k mk => ?_
  obtain ⟨g1, g2⟩ := fit_arcCap (ccw := ccw) fa f
  by_cases e : (a == b) = true
  · simp [Leg.bounds, e] at mk
  · have : k = Solid.line (arcCap a c ccw b).a (arcCap a c ccw b).b := by
      simpa [Leg.bounds, e, arcCap] using mk
    subst this
    obtain ⟨l1, l2⟩ := kept_line g1 g2 (pt2 x)
    exact ⟨l1, l2 ▸ h⟩

/-- An arc whose ends are not past the axis, and that the kernel's test does not find past it, is not past it. -/
theorem fst_nonneg_of_past (h : Leg.unfit a (.arc c ccw b) = none) (past : Leg.past a (.arc c ccw b) = .ok false)
    (ha : 0 ≤ a.1.val) (hb : 0 ≤ b.1.val) {z : ℝ × ℝ} (hz : z ∈ legPoints (pt2 a) (.arc c ccw b)) : 0 ≤ z.1 := by
  have a1 := eq_self fa.1; have a2 := eq_self fa.2
  have c1 := eq_self f.1; have c2 := eq_self f.2.1
  have er : ((a.1 - c.1) * (a.1 - c.1) + (a.2 - c.2) * (a.2 - c.2)).Eq (dsq (pt2 c) (pt2 a)) := by
    unfold dsq pt2; values
  obtain ⟨pos, on⟩ := arc_unfit fa f h
  obtain ⟨z1, z2⟩ := (mem_legPoints_arc fa f h).1 hz
  rw [← chord_arcCap (c := c)] at z2
  by_contra n
  have n := not_le.1 n
  unfold Leg.past at past
  dsimp only at past
  split_ifs at past with k
  · -- The circle is not past the axis.
    simp only [Bool.not_eq_true', Bool.or_eq_false_iff, decide_eq_false_iff_not, not_lt] at k
    have k1 := c1.nonneg_iff.1 k.1
    have k2 := ((c1.mul c1).sub er).nonneg_iff.1 k.2
    rw [← z1] at k2
    simp only [dsq, pt2] at k2 z1
    nlinarith [sq_nonneg (z.2 - c.2.val), mul_nonneg k1 (neg_nonneg.2 n.le), mul_pos_of_neg_of_neg n n]
  · cases er' : rootOf "an arc's radius" ((a.1 - c.1) * (a.1 - c.1) + (a.2 - c.2) * (a.2 - c.2)) with
    | error e => rw [er'] at past; cases past
    | ok r =>
      rw [er'] at past
      have past : Leg.holds a (.arc c ccw b) (c.1 - r, c.2) = false := Except.ok.inj past
      obtain ⟨rf, rv⟩ := rootOf_spec er.1 er'
      rw [er.2] at rv
      have r2 : r.val * r.val = dsq (pt2 c) (pt2 a) := by rw [rv]; exact Real.mul_self_sqrt pos.le
      have r0 : 0 ≤ r.val := rv ▸ Real.sqrt_nonneg _
      have ep : (c.1 - r).Eq (c.1.val - r.val) := c1.sub (eq_self rf)
      -- The leftmost point of the circle is on the other side of the chord.
      have neg : cross2 (pt2 (arcCap a c ccw b).a) (pt2 (arcCap a c ccw b).b) (c.1.val - r.val, c.2.val) < 0 := by
        by_contra m
        have := holds_arc fa f (x := (c.1 - r, c.2)) ⟨ep.1, f.2.1⟩ (by
          simp only [pt2, ep.2] at m ⊢; exact not_lt.1 m)
        rw [this] at past; cases past
      have ab : pt2 a ≠ pt2 b := fun e => by
        rw [chord_arcCap, e] at neg
        simp only [cross2] at neg
        ring_nf at neg
        exact lt_irrefl _ neg
      -- Between it and the point past the axis the chord is met, so an end of the chord is past the axis.
      let p : ℝ × ℝ := (c.1.val - r.val, c.2.val)
      let g : ℝ → ℝ := fun t => cross2 (pt2 (arcCap a c ccw b).a) (pt2 (arcCap a c ccw b).b) (AffineMap.lineMap p z t)
      have gc : ContinuousOn g (Icc 0 1) :=
        ((continuous_cross2 _ _).comp AffineMap.lineMap_continuous).continuousOn
      obtain ⟨t, ht, gt⟩ := intermediate_value_Icc zero_le_one gc
        (show (0 : ℝ) ∈ Icc (g 0) (g 1) from ⟨by simpa [g] using neg.le, by simpa [g] using z2⟩)
      have t0 := ht.1; have t1 := ht.2
      have e1 : (AffineMap.lineMap p z t : ℝ × ℝ).1 = (1 - t) * (c.1.val - r.val) + t * z.1 := by
        simp [AffineMap.lineMap_apply, p]; ring
      have e2 : (AffineMap.lineMap p z t : ℝ × ℝ).2 = (1 - t) * c.2.val + t * z.2 := by
        simp [AffineMap.lineMap_apply, p]; ring
      have gt : cross2 (pt2 (arcCap a c ccw b).a) (pt2 (arcCap a c ccw b).b) (AffineMap.lineMap p z t) = 0 := gt
      generalize (AffineMap.lineMap p z t : ℝ × ℝ) = q at gt e1 e2
      have z1' : (z.1 - c.1.val) * (z.1 - c.1.val) + (z.2 - c.2.val) * (z.2 - c.2.val) = r.val * r.val := by
        rw [r2, ← z1]; simp only [dsq, pt2]
      have zl : c.1.val - r.val ≤ z.1 := by nlinarith [mul_self_nonneg (z.2 - c.2.val)]
      have zr : z.1 ≤ c.1.val + r.val := by nlinarith [mul_self_nonneg (z.2 - c.2.val)]
      have qin : dsq (pt2 c) q ≤ dsq (pt2 c) (pt2 a) := by
        rw [← r2]
        have : dsq (pt2 c) q = r.val * r.val - 2 * (t * (1 - t)) * (r.val * (z.1 - c.1.val + r.val)) := by
          simp only [dsq, pt2, e1, e2]
          linear_combination t ^ 2 * z1'
        rw [this]
        nlinarith [mul_nonneg (mul_nonneg t0 (sub_nonneg.2 t1)) (mul_nonneg r0 (by linarith : 0 ≤ z.1 - c.1.val + r.val))]
      have q0 : q.1 < 0 := by
        rw [e1]; nlinarith [mul_nonneg (sub_nonneg.2 t1) (sub_nonneg.2 zl)]
      have ql : cross2 (pt2 a) (pt2 b) q = 0 := by
        rw [chord_arcCap] at gt
        have s0 : -(turnOf ccw : ℝ) ≠ 0 := by rcases turnOf_or ccw with e | e <;> rw [e] <;> norm_num
        exact (mul_eq_zero.1 gt).resolve_left s0
      obtain ⟨u, v, hu, hv, uv, rfl⟩ := mem_chord on ab ql qin
      simp only [pt2, Prod.fst_add, Prod.smul_fst, smul_eq_mul] at q0
      nlinarith [mul_nonneg hu ha, mul_nonneg hv hb]

/-- The chord of an arc that is not past the axis does not go up the axis, for the cap would be past it. -/
theorem not_up (h : Leg.unfit a (.arc c ccw b) = none) (front : ∀ z ∈ legPoints (pt2 a) (.arc c ccw b), 0 ≤ z.1) :
    (arcCap a c ccw b).a.1.val = (arcCap a c ccw b).b.1.val → (arcCap a c ccw b).a.1.val ≤ 0 →
      (arcCap a c ccw b).b.2.val ≤ (arcCap a c ccw b).a.2.val := by
  intro e n
  by_contra k
  have k := not_le.1 k
  obtain ⟨pos, on⟩ := arc_unfit fa f h
  have onA : dsq (pt2 c) (pt2 (arcCap a c ccw b).a) = dsq (pt2 c) (pt2 a) := by cases ccw <;> simp [arcCap, on]
  have onB : dsq (pt2 c) (pt2 (arcCap a c ccw b).b) = dsq (pt2 c) (pt2 a) := by cases ccw <;> simp [arcCap, on]
  have r2 := Real.mul_self_sqrt pos.le
  have r0 := Real.sqrt_nonneg (dsq (pt2 c) (pt2 a))
  have ch := fun z => chord_arcCap (a := a) (c := c) (ccw := ccw) (b := b) z
  generalize (arcCap a c ccw b).a = A at *
  generalize (arcCap a c ccw b).b = B at *
  set r := √(dsq (pt2 c) (pt2 a))
  have on' := fun m => (mem_legPoints_arc fa f h (z := (c.1.val - r, c.2.val))).2 ⟨by
    rw [← r2]; simp only [dsq, pt2]; ring, by rw [← ch]; exact m⟩
  rw [← r2] at onA onB
  simp only [dsq, pt2] at onA onB
  -- The circle's leftmost point is past the line of the chord.
  have lt : c.1.val - r < A.1.val := by
    by_contra m
    have m := not_lt.1 m
    have s1 : r * r ≤ (c.1.val - A.1.val) * (c.1.val - A.1.val) := by nlinarith
    have z1 : A.2.val - c.2.val = 0 := by
      have := mul_self_nonneg (A.2.val - c.2.val)
      exact mul_self_eq_zero.1 (by nlinarith)
    have z2 : B.2.val - c.2.val = 0 := by
      have := mul_self_nonneg (B.2.val - c.2.val)
      rw [← e] at onB
      exact mul_self_eq_zero.1 (by nlinarith)
    linarith
  have := front _ (on' (by
    simp only [cross2, pt2, ← e]
    nlinarith [mul_pos (sub_pos.2 k) (sub_pos.2 lt)]))
  simp only at this
  linarith

end Past

/-! ### The cap of an arc, revolved -/

theorem axial_sq (x : Space) : (axial x).1 * (axial x).1 = x 0 * x 0 + x 1 * x 1 := by
  have : 0 ≤ x 0 ^ 2 + x 1 ^ 2 := by positivity
  change √(x 0 ^ 2 + x 1 ^ 2) * √(x 0 ^ 2 + x 1 ^ 2) = _
  rw [Real.mul_self_sqrt this]; ring

theorem mem_sphere {o : P2} (h0 : o.1.val = 0) {r2 : Surd} (x : Space) :
    x ∈ (Surf.sphere (vec 0 0 o.2) r2).points ↔ dsq (pt2 o) (axial x) ≤ r2.val := by
  have z0 : (0 : Surd).val = 0 := Surd.val_nil
  have e : x ∈ (Surf.sphere (vec 0 0 o.2) r2).points ↔
    (coords x - (vec 0 0 o.2).real).dot (coords x - (vec 0 0 o.2).real) - r2.val ≤ 0 := sign_le_zero
  have s := axial_sq x
  have a2 : (axial x).2 = x 2 := rfl
  rw [e]
  simp only [V3.dot, sub_coords, V3.real, vec, coords, z0, dsq, pt2, h0, a2]
  constructor <;> intro h <;> nlinarith

/-- The side of a torus about the z axis is that of its circle, also where the circle reaches past the axis. -/
theorem mem_torus {o : P2} (fo : FitP o) (h0 : o.1.val ≠ 0) {r : Surd} (fr : r.Fit) (x : Space) :
    x ∈ (Surf.torus (vec 0 0 o.2) (vec 0 0 1) o.1 r).points ↔ dsq (pt2 o) (axial x) ≤ r.val * r.val := by
  have z0 : (0 : Surd).val = 0 := Surd.val_nil
  have o1 : (1 : Surd).val = 1 := Surd.val_one
  have s := axial_sq x
  have a2 : (axial x).2 = x 2 := rfl
  have ρ0 : 0 ≤ (axial x).1 := Real.sqrt_nonneg _
  have k : Surf.twice (vec 0 0 o.2) o.1 r (coords x) =
      (axial x).1 * (axial x).1 + (x 2 - o.2.val) * (x 2 - o.2.val) + (o.1.val * o.1.val - r.val * r.val) := by
    have : Surf.twice (vec 0 0 o.2) o.1 r (coords x) =
      (coords x - (vec 0 0 o.2).real).dot (coords x - (vec 0 0 o.2).real) + (o.1 * o.1 - r * r).val := rfl
    rw [this, Surd.val_sub, Surd.val_mul fo.1.real fo.1.real, Surd.val_mul fr.real fr.real, s]
    simp only [V3.dot, sub_coords, V3.real, vec, coords, z0]
    ring
  have v : (Surf.torus (vec 0 0 o.2) (vec 0 0 1) o.1 r).poly (coords x) =
      Surf.twice (vec 0 0 o.2) o.1 r (coords x) * Surf.twice (vec 0 0 o.2) o.1 r (coords x) -
        4 * (o.1.val * o.1.val) * ((axial x).1 * (axial x).1) := by
    rw [poly_torus ⟨Surd.fit_ofRat 0, Surd.fit_ofRat 0, Surd.fit_ofRat 1⟩ fo.1 fr, k, s]
    simp only [V3.dot, sub_coords, V3.real, vec, coords, z0, o1]
    ring
  have e : x ∈ (Surf.torus (vec 0 0 o.2) (vec 0 0 1) o.1 r).points ↔
      (if o.1.val < 0 then (if Surf.twice (vec 0 0 o.2) o.1 r (coords x) < 0 then
          -SignType.sign ((Surf.torus (vec 0 0 o.2) (vec 0 0 1) o.1 r).poly (coords x)) else
        if Surf.twice (vec 0 0 o.2) o.1 r (coords x) = 0 ∧
          SignType.sign ((Surf.torus (vec 0 0 o.2) (vec 0 0 1) o.1 r).poly (coords x)) = 0 then 0 else 1)
        else if Surf.twice (vec 0 0 o.2) o.1 r (coords x) < 0 then -1 else
          SignType.sign ((Surf.torus (vec 0 0 o.2) (vec 0 0 1) o.1 r).poly (coords x))) ≤ (0 : SignType) := Iff.rfl
  -- The two circles where the half-plane and its opposite cut the torus.
  have d : dsq (pt2 o) (axial x) - r.val * r.val =
      Surf.twice (vec 0 0 o.2) o.1 r (coords x) - 2 * o.1.val * (axial x).1 := by
    rw [k]; simp only [dsq, pt2, a2]; ring
  rw [e, v, ← sub_nonpos (a := dsq _ _), d]
  generalize Surf.twice (vec 0 0 o.2) o.1 r (coords x) = K
  generalize (axial x).1 = ρ at ρ0
  generalize o.1.val = R at h0
  have fac : K * K - 4 * (R * R) * (ρ * ρ) = (K - 2 * (R * ρ)) * (K + 2 * (R * ρ)) := by ring
  have lin : 2 * R * ρ = 2 * (R * ρ) := by ring
  have way : (R < 0 → R * ρ ≤ 0) ∧ (0 < R → 0 ≤ R * ρ) :=
    ⟨fun n => mul_nonpos_of_nonpos_of_nonneg n.le ρ0, fun n => mul_nonneg n.le ρ0⟩
  rw [fac, lin]
  generalize R * ρ = P at way
  rcases lt_or_gt_of_ne h0 with neg | pos
  · have w := way.1 neg
    rw [ite_eq_left neg]
    split_ifs with k1 k2
    · rw [← Left.sign_neg, sign_le_zero, neg_nonpos]
      refine ⟨fun q => ?_, fun q => mul_nonneg_of_nonpos_of_nonpos q (by linarith)⟩
      by_contra n
      exact absurd q (not_le.2 (mul_neg_of_pos_of_neg (not_le.1 n) (by linarith)))
    · obtain ⟨q1, q2⟩ := k2
      rw [sign_eq_zero_iff, q1] at q2
      have : P = 0 := mul_self_eq_zero.1 (by linarith)
      simp [q1, this]
    · refine iff_of_false (by decide) fun q => ?_
      have K0 := not_lt.1 k1
      have K1 : K = 0 := by linarith
      have P1 : P = 0 := by linarith
      exact k2 ⟨K1, by rw [sign_eq_zero_iff, K1, P1]; ring⟩
  · have w := way.2 pos
    rw [ite_eq_right (not_lt.2 pos.le)]
    split_ifs with k1
    · exact iff_of_true (by decide) (by linarith)
    · have K0 := not_lt.1 k1
      rw [sign_le_zero]
      refine ⟨fun q => ?_, fun q => mul_nonpos_of_nonpos_of_nonneg q (by linarith)⟩
      by_contra n
      exact absurd q (not_le.2 (mul_pos (not_le.1 n) (by linarith)))

/-- What the kernel makes of the cap of an arc when it revolves it. -/
def revolvedCap (surf : Res Surf) (cap : Cap) (more : List (Surf × Bool)) (box : Option Box) : Solid :=
  match surf with
  | .ok s => Solid.prim ((s, false) :: (if cap.a == cap.b then [] else (Solid.turnedSide cap.a cap.b).toList) ++ more) box
  | .error why => Solid.refused why

theorem thin_circle (o : ℝ × ℝ) {r : ℝ} (hr : 0 < r) : Thin {z | dsq o z = r} := by
  refine thin_of_ray (isClosed_eq (by unfold dsq; fun_prop) continuous_const) fun z hz => ⟨z - o, ?_⟩
  refine Filter.Eventually.frequently (f := 𝓝[>] (0 : ℝ)) ?_ |>.filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin] with t ht m
  have ht : 0 < t := ht
  simp only [mem_ofPred_eq, dsq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub,
    smul_eq_mul] at m hz
  nlinarith [mul_pos ht hr, mul_pos (mul_pos ht ht) hr]

/-- What the kernel makes of a cap when it revolves it stands over the cap. -/
theorem stands_revolvedCap {a c b : P2} {ccw : Bool} (fa : FitP a) (f : legFit (.arc c ccw b))
    (h : Leg.unfit a (.arc c ccw b) = none) (front : ∀ z ∈ legPoints (pt2 a) (.arc c ccw b), 0 ≤ z.1) (box : Option Box)
    (no : (revolvedCap (if c.1.isZero then .ok (Surf.sphere (vec 0 0 c.2)
        ((a.1 - c.1) * (a.1 - c.1) + (a.2 - c.2) * (a.2 - c.2))) else
      (rootOf "an arc's radius" ((a.1 - c.1) * (a.1 - c.1) + (a.2 - c.2) * (a.2 - c.2))).map fun r =>
        Surf.torus (vec 0 0 c.2) (vec 0 0 1) c.1 r) (arcCap a c ccw b) [] box).no = none) :
    Stands axial univ (revolvedCap (if c.1.isZero then .ok (Surf.sphere (vec 0 0 c.2)
        ((a.1 - c.1) * (a.1 - c.1) + (a.2 - c.2) * (a.2 - c.2))) else
      (rootOf "an arc's radius" ((a.1 - c.1) * (a.1 - c.1) + (a.2 - c.2) * (a.2 - c.2))).map fun r =>
        Surf.torus (vec 0 0 c.2) (vec 0 0 1) c.1 r) (arcCap a c ccw b) [] box) (archOf (a, .arc c ccw b)).cap := by
  have a1 := eq_self fa.1; have a2 := eq_self fa.2
  have c1 := eq_self f.1; have c2 := eq_self f.2.1
  have er : ((a.1 - c.1) * (a.1 - c.1) + (a.2 - c.2) * (a.2 - c.2)).Eq (dsq (pt2 c) (pt2 a)) := by
    unfold dsq pt2; values
  obtain ⟨pos, -⟩ := arc_unfit fa f h
  obtain ⟨g1, g2⟩ := fit_arcCap (ccw := ccw) fa f
  have up := not_up fa f h front
  -- The surface of the arc.
  obtain ⟨s, es, hs⟩ : ∃ s, (if c.1.isZero then .ok (Surf.sphere (vec 0 0 c.2)
        ((a.1 - c.1) * (a.1 - c.1) + (a.2 - c.2) * (a.2 - c.2))) else
      (rootOf "an arc's radius" ((a.1 - c.1) * (a.1 - c.1) + (a.2 - c.2) * (a.2 - c.2))).map fun r =>
        Surf.torus (vec 0 0 c.2) (vec 0 0 1) c.1 r : Res Surf) = .ok s ∧ ∀ x, x ∈ s.points ↔ dsq (pt2 c) (axial x) ≤
          ((a.1 - c.1) * (a.1 - c.1) + (a.2 - c.2) * (a.2 - c.2)).val := by
    split_ifs at no ⊢ with k
    · exact ⟨_, rfl, mem_sphere ((Surd.isZero_spec f.1).1 k)⟩
    · cases e : rootOf "an arc's radius" ((a.1 - c.1) * (a.1 - c.1) + (a.2 - c.2) * (a.2 - c.2)) with
      | error w => rw [e] at no; simp [revolvedCap, Except.map, Solid.no] at no
      | ok r =>
        obtain ⟨rf, rv⟩ := rootOf_spec er.1 e
        refine ⟨_, rfl, fun x => ?_⟩
        rw [mem_torus ⟨f.1, f.2.1⟩ (fun q => k ((Surd.isZero_spec f.1).2 q)) rf, rv,
          Real.mul_self_sqrt (by rw [er.2]; exact pos.le)]
  rw [es]
  have cons : ∀ l x, x ∈ (Solid.prim ((s, false) :: l) box).points ↔ x ∈ s.points ∧ x ∈ (Solid.prim l box).points :=
    fun l x => by
      simp only [Solid.points, mem_ofPred_eq, List.forall_mem_cons]
      rfl
  by_cases k : ((arcCap a c ccw b).a == (arcCap a c ccw b).b) = true
  · refine ⟨∅, Thin.empty, fun x _ => ?_⟩
    have e : revolvedCap (.ok s) (arcCap a c ccw b) [] box = Solid.prim ((s, false) :: []) box := by
      simp [revolvedCap, k]
    rw [e, cons, hs, mem_cap_arc fa f, (p2_beq g1 g2).1 k]
    have : cross2 (pt2 (arcCap a c ccw b).b) (pt2 (arcCap a c ccw b).b) (axial x) = 0 := by simp only [cross2]; ring
    simp [this, Solid.points]
  · have ne : pt2 (arcCap a c ccw b).a ≠ pt2 (arcCap a c ccw b).b := fun q => k ((p2_beq g1 g2).2 q)
    refine ⟨_, Planar.thin_line ne, fun x hx => ?_⟩
    have e : revolvedCap (.ok s) (arcCap a c ccw b) [] box =
        Solid.prim ((s, false) :: (Solid.turnedSide (arcCap a c ccw b).a (arcCap a c ccw b).b).toList) box := by
      simp [revolvedCap, k]
    rw [e, cons, hs, mem_cap_arc fa f]
    simp only [mem_univ, and_true]
    refine and_congr_right fun _ => ?_
    have h0 : 0 ≤ x 0 ^ 2 + x 1 ^ 2 := by positivity
    have sq : (axial x).1 * (axial x).1 = (coords x).x * (coords x).x + (coords x).y * (coords x).y := axial_sq x
    constructor
    · intro m
      exact Solid.turnedSide_spec (v := coords x) g1 g2 (Real.sqrt_nonneg _) sq
        (fun t ht => m t (by simp [ht])) up
    · intro m t mt
      have ht : Solid.turnedSide (arcCap a c ccw b).a (arcCap a c ccw b).b = some t := by simpa using mt
      exact Solid.turnedSide_of_pos (v := coords x) g1 g2 (Real.sqrt_nonneg _) sq (lt_of_le_of_ne m (Ne.symm hx)) ht

/-! ### The outline and the axis -/

/-- What a set not past the axis cuts off is not past the axis. -/
theorem fst_nonneg_of_mem_inside {K : Set (ℝ × ℝ)} (h : ∀ z ∈ K, 0 ≤ z.1) {x : ℝ × ℝ} (hx : x ∈ inside K) : 0 ≤ x.1 := by
  by_contra n
  have n := not_le.1 n
  have sub : {z : ℝ × ℝ | z.1 < 0} ⊆ connectedComponentIn Kᶜ x := by
    refine IsPreconnected.subset_connectedComponentIn ?_ n fun z hz k => absurd (h z k) (not_le.2 hz)
    exact (convex_halfSpace_lt (LinearMap.fst ℝ ℝ ℝ).isLinear 0).isPreconnected
  obtain ⟨R, hR⟩ := (hx.2.subset sub).subset_closedBall 0
  have := hR (show ((-(|R| + 1), 0) : ℝ × ℝ) ∈ _ from by
    have := abs_nonneg R
    change -(|R| + 1) < 0
    linarith)
  rw [mem_closedBall_zero_iff, Prod.norm_def] at this
  have l := (le_max_left _ _).trans this
  simp only [norm_neg, Real.norm_eq_abs] at l
  rw [abs_of_nonneg (by positivity)] at l
  linarith [le_abs_self R]

theorem Thin.axial {N : Set (ℝ × ℝ)} (hN : Thin N) : Thin (axial ⁻¹' N) :=
  hN.preimage continuous_axial fun x => by
    obtain ⟨L, hL, e, inv⟩ := exists_lift x
    refine ⟨L, hL, e, {p | 0 < p.1}, isOpen_lt continuous_const continuous_fst, ?_, fun p hp => inv p (le_of_lt hp)⟩
    have : closure {p : ℝ × ℝ | 0 < p.1} = Prod.fst ⁻¹' closure (Ioi (0 : ℝ)) :=
      (isOpenMap_fst.preimage_closure_eq_closure_preimage continuous_fst (Ioi (0 : ℝ))).symm
    rw [this, closure_Ioi]
    exact Real.sqrt_nonneg _

theorem bind_ok {α β : Type} {x : Res α} {g : α → Res β} {b : β} (h : (x >>= g) = .ok b) :
    ∃ a, x = .ok a ∧ g a = .ok b := by
  cases x with
  | error w => cases h
  | ok a => exact ⟨a, rfl, h⟩

/-- A loop that refuses some of its items, and does nothing with the others, comes to its end where it refuses none. -/
theorem forIn_ok {α : Type} {f : α → PUnit.{1} → Res (ForInStep PUnit.{1})} {P : α → Prop}
    (hf : ∀ a r, f a PUnit.unit = .ok r → r = .yield PUnit.unit ∧ P a) :
    ∀ {l : List α} {u : PUnit.{1}}, (forIn l PUnit.unit f : Res PUnit) = .ok u → ∀ a ∈ l, P a
  | [], _, _ => by simp
  | a :: l, u, h => by
    rw [List.forIn_cons] at h
    obtain ⟨r, e, h⟩ := bind_ok h
    obtain ⟨rfl, p⟩ := hf a r e
    exact List.forall_mem_cons.2 ⟨p, forIn_ok hf (l := l) h⟩

/-- What `Solid.revolvePath` has tested where it accepts an outline, and the recipe that it gives. -/
theorem revolvePath_eq {start : P2} {legs : List Leg} {s : Solid}
    (h : Solid.revolvePath start legs = .ok s) :
    Leg.notSimple start legs (fun p => vec p.1 0 p.2) = none ∧
      (∀ x ∈ Leg.pieces start legs, 0 ≤ x.1.1.sign ∧ Leg.past x.1 x.2 = .ok false) ∧ s.no = none ∧
      ∃ (box : List P2 → Option Box) (box' : Cap → Option Box) (more : Cap → List (Surf × Bool)) (surf : Cap → Res Surf),
        s = Solid.within start legs (fun part => Solid.revolvedPart part (box part))
          (fun c => revolvedCap (surf c) c (more c) (box' c)) ∧
        ∀ a c t b, more (arcCap a c t b) = [] ∧ surf (arcCap a c t b) = if c.1.isZero then .ok (Surf.sphere (vec 0 0 c.2)
          ((a.1 - c.1) * (a.1 - c.1) + (a.2 - c.2) * (a.2 - c.2))) else
            (rootOf "an arc's radius" ((a.1 - c.1) * (a.1 - c.1) + (a.2 - c.2) * (a.2 - c.2))).map fun r =>
              Surf.torus (vec 0 0 c.2) (vec 0 0 1) c.1 r := by
  unfold Solid.revolvePath at h
  rw [Res.during_eq_ok] at h
  dsimp only at h
  cases k : Leg.notSimple start legs (fun p => vec p.1 0 p.2) with
  | some why => simp only [k] at h; cases h
  | none =>
    simp only [k] at h
    obtain ⟨u, e, h⟩ := bind_ok h
    have tested := forIn_ok (P := fun x => 0 ≤ x.1.1.sign ∧ Leg.past x.1 x.2 = .ok false) (fun x r e => by
      obtain ⟨b, e1, e2⟩ := bind_ok e
      split_ifs at e2 with q
      · cases e2
      · simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt, Bool.not_eq_true] at q
        exact ⟨(Except.ok.inj e2).symm, q.1, q.2 ▸ e1⟩) e
    split at h
    · cases h
    · rename_i no
      obtain rfl := Except.ok.inj h
      refine ⟨rfl, tested, no, fun part => Solid.joinBoxes (part.map fun p =>
          (Box.point (vec p.1 p.1 p.2)).join (Box.point (vec (-p.1) (-p.1) p.2))), fun c =>
          some ⟨(-c.box.hi.1, -c.box.hi.1, c.box.lo.2.1), (c.box.hi.1, c.box.hi.1, c.box.hi.2.1)⟩, fun c => match c.by_ with
        | .inr (p, w2) =>
          if (w2 - 1).sign > 0 then
            (Solid.turnedSide (p.1 + c.b.1 - c.a.1, p.2 + c.b.2 - c.a.2) p).toList else []
        | .inl _ => [], fun c => match c.by_ with
        | .inl (o, r2) => if o.1.isZero then .ok (Surf.sphere (vec 0 0 o.2) r2) else
          (rootOf "an arc's radius" r2).map fun r => Surf.torus (vec 0 0 o.2) (vec 0 0 1) o.1 r
        | .inr _ => .ok (.turned (vec 0 0 0) (vec 0 0 1) c.conic), ?_, fun a c t b => ⟨rfl, rfl⟩⟩
      rfl

section Outline

variable {start : P2} {legs : List Leg} (fs : FitP start) (fl : ∀ l ∈ legs, legFit l) (ar : ∀ l ∈ legs, IsArc l)
  {at_ : P2 → P3} (h : Leg.notSimple start legs at_ = none)
  (past : ∀ x ∈ Leg.pieces start legs, 0 ≤ x.1.1.sign ∧ Leg.past x.1 x.2 = .ok false)
include fs fl ar h past

/-- An outline that the kernel finds not past the axis is not past it. -/
theorem front_curves : ∀ z ∈ curves ((Leg.pieces start legs).map archOf), 0 ≤ z.1 := by
  have K := pieces_linked fs fl
  obtain ⟨h0, h1, -⟩ := passed h
  have pos := List.length_pos_iff.2 h0
  have e0 := List.getElem?_eq_getElem pos
  have s0 : ∀ x ∈ Leg.pieces start legs, 0 ≤ (pt2 x.1).1 := fun x mx =>
    (eq_self (fit_pieces fs fl _ mx).1.1).nonneg_iff.1 (past x mx).1
  have stops : ∀ x ∈ Leg.pieces start legs, 0 ≤ (pt2 x.2.stop).1 := fun x mx => by
    have m : pt2 x.2.stop ∈ (Leg.pieces start legs).map (fun x => pt2 x.1) ++ [pt2 start] := by
      rw [← K.stops]
      exact List.mem_cons_of_mem _ (List.mem_map.2 ⟨x, mx, rfl⟩)
    rcases List.mem_append.1 m with m | m
    · obtain ⟨y, my, e⟩ := List.mem_map.1 m
      exact e ▸ s0 y my
    · rw [List.mem_singleton.1 m, ← K.get_first e0]
      exact s0 _ (List.mem_of_getElem? e0)
  intro z hz
  obtain ⟨p, mp, hz⟩ := mem_iUnion₂.1 hz
  obtain ⟨⟨a, l⟩, mx, rfl⟩ := List.mem_map.1 mp
  have arx := isArc_pieces ar _ mx
  have f := fit_pieces fs fl _ mx
  rw [archOf_curve arx] at hz
  cases l with
  | bend => exact arx.elim
  | «to» b =>
    obtain ⟨u, v, hu, hv, -, rfl⟩ := hz
    have := s0 _ mx; have := stops _ mx
    simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    exact add_nonneg (mul_nonneg hu (s0 _ mx)) (mul_nonneg hv (stops _ mx))
  | arc c t b => exact fst_nonneg_of_past f.1 f.2 (h1 _ mx) (past _ mx).2 (s0 _ mx) (stops _ mx) hz

end Outline

end LeanKernel.Planar

namespace LeanKernel.Spec

open Solid (Leg axial continuous_axial exists_lift)
open Planar

theorem revolveArcs_holds : revolveArcs := by
  intro start legs s f1 f2 fl ar ok
  have fs : FitP start := ⟨f1, f2⟩
  obtain ⟨h, past, no, box, box', more, surf, rfl, hsurf⟩ := revolvePath_eq ok
  have good := (ring_of_notSimple fs fl ar h).good
  have hK := isClosed_curves good
  have front := front_curves fs fl ar h past
  obtain ⟨c0, cl⟩ := corners_mem_curves fs fl ar h
  obtain ⟨-, h1, -⟩ := passed h
  obtain ⟨N, hN, H⟩ := stands_within fs fl ar h no (π := axial) (Z := univ) kept_nonneg
    ⟨fs, front _ c0⟩ (fun l ml => ⟨legFit.stop (fl l ml), front _ (cl l ml)⟩) (fun part fp conv three _ => by
      refine ⟨frontier (leftOf pt2 part), thin_frontier isClosed_leftOf, fun x hx => ?_⟩
      simp only [mem_univ, and_true]
      constructor
      · exact fun m => Solid.points_revolvedPart_subset (fun p mp => (fp p mp).1) conv three (fun p mp => (fp p mp).2) _ m
      · intro m
        refine Solid.subset_points_revolvedPart (fun p mp => (fp p mp).1) _ ?_
        by_contra n
        exact hx (by rw [isClosed_leftOf.frontier_eq]; exact ⟨m, n⟩)) (fun a c t b m no => by
      have f := fit_pieces fs fl _ m
      rw [(hsurf a c t b).1, (hsurf a c t b).2] at no ⊢
      refine stands_revolvedCap f.1 f.2 (h1 _ m) (fun z hz => front z ?_) _ no
      refine mem_iUnion₂.2 ⟨_, List.mem_map_of_mem m, ?_⟩
      rwa [archOf_curve (isArc_pieces ar _ m)])
  have ahead : ∀ z ∈ Planar.inside (curves ((Leg.pieces start legs).map archOf)), 0 ≤ z.1 := fun z hz =>
    fst_nonneg_of_mem_inside front hz
  -- The points over the inside are dense in those over its closure.
  have goal : closure (axial ⁻¹' Planar.inside (curves ((Leg.pieces start legs).map archOf))) =
      axial ⁻¹' closure (Planar.inside (curves ((Leg.pieces start legs).map archOf))) := by
    refine subset_antisymm (continuous_axial.closure_preimage_subset _) fun x hx => ?_
    obtain ⟨L, hL, e, inv⟩ := exists_lift x
    rw [← e]
    refine closure_mono ?_ (image_closure_subset_closure_image hL (mem_image_of_mem L hx))
    rintro _ ⟨p, hp, rfl⟩
    rw [mem_preimage, inv p (ahead p hp)]
    exact hp
  rw [region_eq fs fl ar h]
  refine Eq.trans (closure_interior_of_thin ((isOpen_inside hK).preimage continuous_axial) hN.axial
    (fun x n hx => (H x n).2 ⟨hx, mem_univ _⟩) fun x n hx => subset_closure ((H x n).1 hx).1) goal

end LeanKernel.Spec
