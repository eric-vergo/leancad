import Proofs.Classic.Statements
import Proofs.Classic.RoundVolumes

/-!
# The napkin ring

In this file we prove that what a drill through the centre leaves of a ball has a volume that depends only on how high it is
(`Classic.napkinRing`), and that two such solids have one volume exactly where they have one height.

## Main statements

* `LeanKernel.Classic.napkinRing_holds`: the height and the volume of the drilled ball.
* `LeanKernel.Classic.napkinRing_volume_eq_iff`: two drilled balls, of any sizes and in any places.

## Tags

napkin ring problem, volume, ball, cylinder
-/

open MeasureTheory Set Metric
open scoped RealInnerProductSpace

namespace LeanKernel.Classic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {p q c : E} {R r : ℝ}

/-- The drilled ball, by the height along the drill from the centre and the square of the distance from its axis. -/
theorem mem_drilled_iff (h : p ≠ q) (hc : c ∈ segment ℝ p q) (hr : 0 ≤ r) (hp : R ≤ dist p c) (hq : R ≤ dist q c) (x : E) :
    x ∈ closedBall c R \ solidCylinder p q r ↔
      ‖x - c‖ ^ 2 ≤ R ^ 2 ∧ 0 ≤ R ∧ r ^ 2 < ‖x - c‖ ^ 2 - ⟪‖q - p‖⁻¹ • (q - p), x - c⟫ ^ 2 := by
  have u1 := norm_direction h
  rw [mem_sdiff, mem_solidCylinder_iff h hc hr, mem_closedBall, dist_eq_norm]
  obtain ⟨u, hu⟩ : ∃ u, u = ‖q - p‖⁻¹ • (q - p) := ⟨_, rfl⟩
  rw [← hu] at u1 ⊢
  constructor
  · rintro ⟨a, b⟩
    have R0 := (norm_nonneg _).trans a
    refine ⟨pow_le_pow_left₀ (norm_nonneg _) a 2, R0, not_le.1 fun k => b ⟨?_, k⟩⟩
    have := (abs_real_inner_le_norm u (x - c)).trans (by rw [u1, one_mul])
    have := abs_le.1 (this.trans a)
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨a, R0, b⟩
    exact ⟨abs_le_of_sq_le_sq a R0 |> (le_abs_self _).trans, fun k => b.not_ge k.2⟩

/-- The volume of the drilled ball. -/
theorem volume_drilled [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (hE : Module.finrank ℝ E = 3)
    (h : p ≠ q) (hc : c ∈ segment ℝ p q) (hr : 0 ≤ r) (rR : r ≤ R) (hp : R ≤ dist p c) (hq : R ≤ dist q c) :
    volume (closedBall c R \ solidCylinder p q r) = ENNReal.ofReal (4 / 3 * Real.pi * √(R ^ 2 - r ^ 2) ^ 3) := by
  have R0 := hr.trans rR
  obtain ⟨m, hm⟩ : ∃ m, m = √(R ^ 2 - r ^ 2) := ⟨_, rfl⟩
  have m0 : 0 ≤ m := hm ▸ Real.sqrt_nonneg _
  have m2 : m ^ 2 = R ^ 2 - r ^ 2 := hm ▸ Real.sq_sqrt (sub_nonneg.2 (pow_le_pow_left₀ hr rR 2))
  rw [← hm]
  let P : Set (ℝ × ℝ) := {z | z.1 ^ 2 + z.2 ≤ R ^ 2 ∧ r ^ 2 < z.2}
  have hP : MeasurableSet P := (isClosed_le (f := fun z : ℝ × ℝ => z.1 ^ 2 + z.2) (by fun_prop)
    continuous_const).measurableSet.inter (isOpen_lt continuous_const continuous_snd).measurableSet
  have e : closedBall c R \ solidCylinder p q r =
      {x : E | (⟪‖q - p‖⁻¹ • (q - p), x - c⟫, ‖x - c‖ ^ 2 - ⟪‖q - p‖⁻¹ • (q - p), x - c⟫ ^ 2) ∈ P} := by
    ext x
    rw [mem_drilled_iff h hc hr hp hq]
    simp only [mem_ofPred_eq, P, add_sub_cancel, R0, true_and]
  have slice : ∀ t, Prod.mk t ⁻¹' (P ∩ {z | 0 ≤ z.2}) = Ioc (r ^ 2) (R ^ 2 - t ^ 2) := fun t => by
    ext y
    constructor
    · rintro ⟨⟨a, b⟩, -⟩; exact ⟨b, by linarith [show t ^ 2 + y ≤ R ^ 2 from a]⟩
    · rintro ⟨a, b⟩; exact ⟨⟨show t ^ 2 + y ≤ R ^ 2 by linarith, a⟩, (sq_nonneg r).trans a.le⟩
  have fc : Continuous fun t : ℝ => m ^ 2 - t ^ 2 := by fun_prop
  rw [e, Slices.volume_round hE (norm_direction h) c hP, volume_eq_integral_slices
    (hP.inter (measurableSet_le measurable_const measurable_snd)) (neg_le_self m0) fc.continuousOn
    (fun t ht => sub_nonneg.2 (sq_le_sq' ht.1 ht.2))
    (fun t _ => by rw [slice, Real.volume_Ioc, m2]; ring_nf)
    (fun t ht => by
      rw [slice, Ioc_eq_empty, measure_empty]
      exact fun k => ht (abs_le.1 (abs_le_of_sq_le_sq (by linarith) m0))),
    ← ENNReal.ofReal_mul Real.pi_pos.le, intervalIntegral.integral_sub (by simp) (by simp), integral_pow]
  congr 1
  simp only [intervalIntegral.integral_const, smul_eq_mul]
  push_cast
  ring

/-- How high the regularized drilled ball is along the drill. -/
theorem heightAlong_drilled {p q c : Space} (h : p ≠ q) (hc : c ∈ segment ℝ p q) (r0 : 0 < r) (rR : r < R)
    (hp : R ≤ dist p c) (hq : R ≤ dist q c) (cl : IsClosed (solidCylinder p q r)) :
    heightAlong (q - p) (closure (interior (closedBall c R \ solidCylinder p q r))) = 2 * √(R ^ 2 - r ^ 2) := by
  have R0 := r0.trans rR
  have pos : 0 < R ^ 2 - r ^ 2 := sub_pos.2 (pow_lt_pow_left₀ rR r0.le two_ne_zero)
  have u1 := norm_direction h
  obtain ⟨m, hm⟩ : ∃ m, m = √(R ^ 2 - r ^ 2) := ⟨_, rfl⟩
  have m0 : 0 < m := hm ▸ Real.sqrt_pos.2 pos
  have m2 : m ^ 2 = R ^ 2 - r ^ 2 := hm ▸ Real.sq_sqrt pos.le
  have i : interior (closedBall c R \ solidCylinder p q r) = ball c R \ solidCylinder p q r := by
    rw [sdiff_eq, interior_inter, interior_closedBall _ R0.ne', cl.isOpen_compl.interior_eq, ← sdiff_eq]
  have mem : ∀ x, x ∈ ball c R \ solidCylinder p q r ↔
      ‖x - c‖ ^ 2 < R ^ 2 ∧ r ^ 2 < ‖x - c‖ ^ 2 - ⟪‖q - p‖⁻¹ • (q - p), x - c⟫ ^ 2 := fun x => by
    have b : x ∈ ball c R ↔ ‖x - c‖ ^ 2 < R ^ 2 := by
      rw [mem_ball, dist_eq_norm, sq_lt_sq₀ (norm_nonneg _) R0.le]
    constructor
    · rintro ⟨k, l⟩
      exact ⟨b.1 k, ((mem_drilled_iff h hc r0.le hp hq x).1 ⟨ball_subset_closedBall k, l⟩).2.2⟩
    · rintro ⟨k, l⟩
      exact ⟨b.2 k, ((mem_drilled_iff h hc r0.le hp hq x).2 ⟨k.le, R0.le, l⟩).2⟩
  rw [heightAlong, i, ← hm]
  obtain ⟨u, hu⟩ : ∃ u, u = ‖q - p‖⁻¹ • (q - p) := ⟨_, rfl⟩
  rw [← hu] at u1 mem ⊢
  have cu : Continuous fun x : Space => ⟪u, x⟫ := by fun_prop
  -- The feet of the inner points.
  have im : (fun x => ⟪u, x⟫) '' (ball c R \ solidCylinder p q r) = Ioo (⟪u, c⟫ - m) (⟪u, c⟫ + m) := by
    ext t
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨a, b⟩ := (mem x).1 hx
      rw [inner_sub_right] at b
      have := abs_lt.1 (abs_lt_of_sq_lt_sq (show (⟪u, x⟫ - ⟪u, c⟫) ^ 2 < m ^ 2 by linarith) m0.le)
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨a, b⟩
      obtain ⟨v, v1, uv⟩ := exists_unit_orthogonal u
      obtain ⟨s, hs⟩ : ∃ s, s = t - ⟪u, c⟫ := ⟨_, rfl⟩
      have s2 : s ^ 2 < m ^ 2 := sq_lt_sq' (by linarith) (by linarith)
      -- A squared distance from the axis between that of the drill and that of the sphere.
      obtain ⟨w, w1, w2⟩ := exists_between (show r ^ 2 < R ^ 2 - s ^ 2 by linarith)
      have w0 := (sq_nonneg r).trans w1.le
      have uu : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, u1, one_pow]
      have e1 : ⟪u, s • u + √w • v⟫ = s := by
        rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, uu, uv]; ring
      have e2 : ‖s • u + √w • v‖ ^ 2 = s ^ 2 + w := by
        rw [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, uv, norm_smul, norm_smul, u1, v1, mul_one, mul_one,
          Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, Real.sq_sqrt w0]; ring
      refine ⟨c + (s • u + √w • v), (mem _).2 ?_, ?_⟩
      · rw [add_sub_cancel_left, e1, e2]; constructor <;> linarith
      · change ⟪u, c + (s • u + √w • v)⟫ = t
        rw [inner_add_right, e1, hs]; ring
  have d := diam_closure ((fun x => ⟪u, x⟫) '' (ball c R \ solidCylinder p q r))
  have d' : diam ((fun x => ⟪u, x⟫) '' (ball c R \ solidCylinder p q r)) = 2 * m := by
    rw [im, Real.diam_Ioo (by linarith)]; ring
  have bd : Bornology.IsBounded (closure ((fun x => ⟪u, x⟫) '' (ball c R \ solidCylinder p q r))) :=
    im ▸ (isBounded_Ioo _ _).closure
  refine le_antisymm ?_ ?_
  · rw [← d', ← d]
    exact diam_mono (image_closure_subset_closure_image cu) bd
  · rw [← d']
    exact diam_mono (image_mono subset_closure) (bd.subset (image_closure_subset_closure_image cu))

theorem napkinRing_holds : napkinRing := by
  intro c p q R r fc fp fq fR fr r0 rR hc hp hq
  have R0 := r0.trans rR
  have ne : p.toSpace ≠ q.toSpace := fun e => by
    rw [← e, segment_same, mem_singleton_iff] at hc
    rw [hc, dist_self] at hp
    exact hp.not_gt R0
  have B := Spec.ballRepresents_holds c R fc fR R0
  have C := Spec.cylinderRepresents_holds p q r fp fq fr ne r0
  have pos : 0 ≤ R.val ^ 2 - r.val ^ 2 := sub_nonneg.2 (pow_le_pow_left₀ r0.le rR.le 2)
  have hh := heightAlong_drilled ne hc r0 rR hp hq C.isClosed
  rw [← (Spec.diffRepresents_holds _ _ _ _ B C).regular_eq] at hh
  refine ⟨hh, ?_⟩
  rw [hh, B.volume_diff C, volume_drilled finrank_euclideanSpace_fin ne hc r0.le rR.le hp hq]
  congr 1; ring

/-- **The volume depends only on the height.** Two balls of any sizes, each drilled through its centre by a drill of any
radius less than its own, leave solids of one volume exactly where the two solids are equally high along their drills. -/
theorem napkinRing_volume_eq_iff {c p q c' p' q' : P3} {R r R' r' : Surd}
    (fc : c.Fit) (fp : p.Fit) (fq : q.Fit) (fR : R.Fit) (fr : r.Fit) (r0 : 0 < r.val) (rR : r.val < R.val)
    (hc : c.toSpace ∈ segment ℝ p.toSpace q.toSpace) (hp : R.val ≤ dist p.toSpace c.toSpace)
    (hq : R.val ≤ dist q.toSpace c.toSpace)
    (fc' : c'.Fit) (fp' : p'.Fit) (fq' : q'.Fit) (fR' : R'.Fit) (fr' : r'.Fit) (r0' : 0 < r'.val) (rR' : r'.val < R'.val)
    (hc' : c'.toSpace ∈ segment ℝ p'.toSpace q'.toSpace) (hp' : R'.val ≤ dist p'.toSpace c'.toSpace)
    (hq' : R'.val ≤ dist q'.toSpace c'.toSpace) :
    volume (Solid.ball c R \ Solid.cylinder p q r).regular = volume (Solid.ball c' R' \ Solid.cylinder p' q' r').regular ↔
      heightAlong (q.toSpace - p.toSpace) (Solid.ball c R \ Solid.cylinder p q r).regular =
        heightAlong (q'.toSpace - p'.toSpace) (Solid.ball c' R' \ Solid.cylinder p' q' r').regular := by
  obtain ⟨-, v⟩ := napkinRing_holds c p q R r fc fp fq fR fr r0 rR hc hp hq
  obtain ⟨-, v'⟩ := napkinRing_holds c' p' q' R' r' fc' fp' fq' fR' fr' r0' rR' hc' hp' hq'
  have h0 : 0 ≤ heightAlong (q.toSpace - p.toSpace) (Solid.ball c R \ Solid.cylinder p q r).regular := diam_nonneg
  have h0' : 0 ≤ heightAlong (q'.toSpace - p'.toSpace) (Solid.ball c' R' \ Solid.cylinder p' q' r').regular := diam_nonneg
  have k : 0 < Real.pi / 6 := by positivity
  rw [v, v', ENNReal.ofReal_eq_ofReal_iff (by positivity) (by positivity), mul_right_inj' k.ne',
    pow_left_inj₀ h0 h0' three_ne_zero]

end LeanKernel.Classic
