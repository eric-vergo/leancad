import Proofs.Assembly.Plates

/-!
# A part that turns

In this file we prove that a turning part touches its housing at no angle just when the housing does not touch what the part sweeps
(`Assembly.turningClear`), and which bar turns freely in a square window (`Assembly.barInWindow`).

## Main statements

* `LeanKernel.Assembly.dist_turn`, `LeanKernel.Assembly.turn_axis`, `LeanKernel.Assembly.turn_turn`: a turn keeps distances and the points of its
  axis, and turns add up.
* `LeanKernel.Assembly.exists_turn_eq`: two points at the same height and the same distance from the axis differ by a turn.
* `LeanKernel.Assembly.clear_of_subset_cylinder`: a part that lies in a cylinder about its axis which the housing does not touch
  clears the housing at every angle.
* `LeanKernel.Assembly.turningClear_holds`, `LeanKernel.Assembly.barInWindow_holds`.

## Tags

rotation, clearance, swept volume, housing
-/

open Metric Set
open scoped RealInnerProductSpace

namespace LeanKernel.Assembly

/-! ### Turns -/

/-- The cross product in Euclidean space. -/
noncomputable def cross (u v : Space) : Space := WithLp.toLp 2 (crossProduct u.ofLp v.ofLp)

theorem inner_eq (u v : Space) : ⟪u, v⟫ = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]; simp; ring

theorem norm_sq_eq (u : Space) : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp

theorem cross_zero (u v : Space) : cross u v 0 = u 1 * v 2 - u 2 * v 1 := by simp [cross, cross_apply]

theorem cross_one (u v : Space) : cross u v 1 = u 2 * v 0 - u 0 * v 2 := by simp [cross, cross_apply]

theorem cross_two (u v : Space) : cross u v 2 = u 0 * v 1 - u 1 * v 0 := by simp [cross, cross_apply]

/-- The linear part of a turn about the unit vector `u`. -/
noncomputable def spin (u : Space) (θ : ℝ) (v : Space) : Space :=
  Real.cos θ • v + Real.sin θ • cross u v + ((1 - Real.cos θ) * ⟪u, v⟫) • u

theorem turn_eq (c a : Space) (θ : ℝ) (x : Space) : turn c a θ x = c + spin (‖a‖⁻¹ • a) θ (x - c) := by
  simp only [turn, spin, cross]; abel

theorem spin_apply (u : Space) (θ : ℝ) (v : Space) (i : Fin 3) :
    spin u θ v i = Real.cos θ * v i + Real.sin θ * cross u v i + (1 - Real.cos θ) * ⟪u, v⟫ * u i := by
  simp [spin]

section

variable {u : Space} (hu : ‖u‖ = 1)

include hu

theorem unit_sq : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 := by rw [← norm_sq_eq, hu, one_pow]

theorem inner_spin (θ : ℝ) (v : Space) : ⟪u, spin u θ v⟫ = ⟪u, v⟫ := by
  have h := unit_sq hu
  rw [inner_eq]
  simp only [spin_apply, cross_zero, cross_one, cross_two, inner_eq]
  linear_combination (1 - Real.cos θ) * (u 0 * v 0 + u 1 * v 1 + u 2 * v 2) * h

theorem norm_sq_cross (v : Space) : ‖cross u v‖ ^ 2 = ‖v‖ ^ 2 - ⟪u, v⟫ ^ 2 := by
  have h := unit_sq hu
  rw [norm_sq_eq, norm_sq_eq, inner_eq, cross_zero, cross_one, cross_two]
  linear_combination (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) * h

theorem norm_spin (θ : ℝ) (v : Space) : ‖spin u θ v‖ = ‖v‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
  have uc : ⟪u, cross u v⟫ = 0 := by rw [inner_eq, cross_zero, cross_one, cross_two]; ring
  have vc : ⟪v, cross u v⟫ = 0 := by rw [inner_eq, cross_zero, cross_one, cross_two]; ring
  have uu : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
  have cc := norm_sq_cross hu v
  rw [← real_inner_self_eq_norm_sq] at cc
  rw [← real_inner_self_eq_norm_sq]
  simp only [spin, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, real_inner_comm u v, real_inner_comm u (cross u v),
    real_inner_comm v (cross u v), uc, vc, uu, cc, real_inner_self_eq_norm_sq v]
  linear_combination (‖v‖ ^ 2 - ⟪u, v⟫ ^ 2) * Real.sin_sq_add_cos_sq θ

theorem spin_spin (θ η : ℝ) (v : Space) : spin u θ (spin u η v) = spin u (θ + η) v := by
  have h := unit_sq hu
  have e : ⟪u, spin u η v⟫ = ⟪u, v⟫ := inner_spin hu η v
  ext i
  rw [spin_apply, spin_apply u (θ + η), e, Real.cos_add, Real.sin_add]
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, spin_apply, cross_zero, cross_one, cross_two, inner_eq]
  · linear_combination (-Real.sin θ * Real.sin η * v 0) * h
  · linear_combination (-Real.sin θ * Real.sin η * v 1) * h
  · linear_combination (-Real.sin θ * Real.sin η * v 2) * h

/-- Two vectors of one length and one height along `u` differ by a turn about `u`. -/
theorem exists_spin_eq {v w : Space} (h1 : ⟪u, v⟫ = ⟪u, w⟫) (h2 : ‖v‖ = ‖w‖) : ∃ θ, spin u θ v = w := by
  have h := unit_sq hu
  obtain ⟨t, ht⟩ : ∃ t, t = ⟪u, v⟫ := ⟨_, rfl⟩
  have nv := norm_sq_eq v
  have nw := norm_sq_eq w
  have iv := inner_eq u v
  have iw := inner_eq u w
  have ivw := inner_eq v w
  have icw := inner_eq (cross u v) w
  rw [cross_zero, cross_one, cross_two] at icw
  rw [← h2] at nw
  rw [← h1] at iw
  rw [← ht] at iv iw
  by_cases flat : ‖v‖ ^ 2 - t ^ 2 = 0
  · -- Both are on the axis.
    have on : ∀ x : Space, ‖x‖ = ‖v‖ → ⟪u, x⟫ = t → x = t • u := fun x hx hi => by
      rw [← sub_eq_zero, ← norm_eq_zero, ← sq_eq_zero_iff, norm_sub_sq_real, norm_smul, hu, real_inner_smul_right, real_inner_comm, hi, hx,
        mul_one, Real.norm_eq_abs, sq_abs]
      linarith
    have ev := on v rfl ht.symm
    refine ⟨0, ?_⟩
    rw [on w h2.symm (h1 ▸ ht.symm), ← ev]
    ext i
    rw [spin_apply]; simp
  have pos : 0 < ‖v‖ ^ 2 - t ^ 2 := lt_of_le_of_ne (by rw [ht, ← norm_sq_cross hu]; positivity) (Ne.symm flat)
  obtain ⟨m, hm⟩ : ∃ m, m = ‖v‖ ^ 2 - t ^ 2 := ⟨_, rfl⟩
  rw [← hm] at pos
  have uc : ⟪u, cross u v⟫ = 0 := by rw [inner_eq, cross_zero, cross_one, cross_two]; ring
  have vc : ⟪v, cross u v⟫ = 0 := by rw [inner_eq, cross_zero, cross_one, cross_two]; ring
  have uu : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
  have cc : ⟪cross u v, cross u v⟫ = m := by rw [real_inner_self_eq_norm_sq, norm_sq_cross hu, hm, ht]
  obtain ⟨k, hk⟩ : ∃ k, k = √m := ⟨_, rfl⟩
  have k0 : 0 < k := hk ▸ Real.sqrt_pos.2 pos
  have kk : k * k = m := by rw [hk]; exact Real.mul_self_sqrt pos.le
  have ki : k⁻¹ * k⁻¹ * m = 1 := by rw [← kk]; field_simp
  -- The part of `v` square to the axis, that part turned by a right angle, and the axis.
  have o : Orthonormal ℝ ![k⁻¹ • (v - t • u), k⁻¹ • cross u v, u] := by
    have pp : ⟪v - t • u, v - t • u⟫ = m := by
      simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, uu, real_inner_comm u v, ← ht, real_inner_self_eq_norm_sq v]
      rw [hm]; ring
    have pc : ⟪v - t • u, cross u v⟫ = 0 := by rw [inner_sub_left, real_inner_smul_left, uc, vc]; ring
    have pu : ⟪v - t • u, u⟫ = 0 := by rw [inner_sub_left, real_inner_smul_left, uu, real_inner_comm, ← ht]; ring
    have cu : ⟪cross u v, u⟫ = 0 := (real_inner_comm _ _).trans uc
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, real_inner_smul_left, real_inner_smul_right, pp, pc, pu, cu, cc, uu, uc,
        (real_inner_comm _ _).trans pc, (real_inner_comm _ _).trans pu] <;> simp <;> linarith
  obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq (𝕜 := ℝ) (E := Space) (ι := Fin 3) (by simp)
    (v := ![k⁻¹ • (v - t • u), k⁻¹ • cross u v, u]) (s := univ) (o.comp _ Subtype.val_injective)
  have b0 : b 0 = k⁻¹ • (v - t • u) := hb 0 (mem_univ _)
  have b1 : b 1 = k⁻¹ • cross u v := hb 1 (mem_univ _)
  have b2 : b 2 = u := hb 2 (mem_univ _)
  have w0 : ⟪b 0, w⟫ = k⁻¹ * (⟪v, w⟫ - t ^ 2) := by
    rw [b0, real_inner_smul_left, inner_sub_left, real_inner_smul_left, ← h1, ← ht]; ring
  have w1 : ⟪b 1, w⟫ = k⁻¹ * ⟪cross u v, w⟫ := by rw [b1, real_inner_smul_left]
  have w2 : ⟪b 2, w⟫ = t := by rw [b2, ← h1, ht]
  have sum := b.sum_repr w
  have sq := b.sum_sq_inner_right w
  simp only [Fin.sum_univ_three, b.repr_apply_apply, w0, w1, w2] at sum sq
  rw [← h2] at sq
  -- The cosine and the sine of the angle.
  let z : ℂ := ⟨(⟪v, w⟫ - t ^ 2) / m, ⟪cross u v, w⟫ / m⟩
  have sq' : (⟪v, w⟫ - t ^ 2) ^ 2 + ⟪cross u v, w⟫ ^ 2 = m ^ 2 := by
    have e : k⁻¹ * k⁻¹ * ((⟪v, w⟫ - t ^ 2) ^ 2 + ⟪cross u v, w⟫ ^ 2) = m := by rw [hm]; linear_combination sq
    calc _ = k⁻¹ * k⁻¹ * m * ((⟪v, w⟫ - t ^ 2) ^ 2 + ⟪cross u v, w⟫ ^ 2) := by rw [ki, one_mul]
      _ = m ^ 2 := by linear_combination m * e
  have nz : ‖z‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [z]
    field_simp
    linarith
  have hc : Real.cos z.arg = (⟪v, w⟫ - t ^ 2) / m := by
    have := Complex.norm_mul_cos_arg z
    rwa [nz, one_mul] at this
  have hs : Real.sin z.arg = ⟪cross u v, w⟫ / m := by
    have := Complex.norm_mul_sin_arg z
    rwa [nz, one_mul] at this
  refine ⟨z.arg, ?_⟩
  have im : m⁻¹ = k⁻¹ * k⁻¹ := by rw [← kk, mul_inv]
  rw [spin, hc, hs, ← ht]
  refine Eq.trans ?_ sum
  rw [b0, b1, b2, div_eq_mul_inv, div_eq_mul_inv, im]
  module

end

variable {c a : Space}

/-- The direction of the axis, of length one. -/
theorem norm_unit (ha : a ≠ 0) : ‖‖a‖⁻¹ • a‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) ha

/-- A turn keeps the distance of two points. -/
theorem dist_turn (ha : a ≠ 0) (θ : ℝ) (x y : Space) : dist (turn c a θ x) (turn c a θ y) = dist x y := by
  have sub : ∀ v w : Space, spin (‖a‖⁻¹ • a) θ v - spin (‖a‖⁻¹ • a) θ w = spin (‖a‖⁻¹ • a) θ (v - w) := fun v w => by
    ext i
    rw [PiLp.sub_apply, spin_apply, spin_apply, spin_apply, inner_sub_right, PiLp.sub_apply]
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, cross_zero, cross_one, cross_two, PiLp.sub_apply] <;> ring
  rw [turn_eq, turn_eq, dist_add_left, dist_eq_norm, sub, norm_spin (norm_unit ha), sub_sub_sub_cancel_right, ← dist_eq_norm]

/-- A turn moves no point of its axis. -/
theorem turn_axis (ha : a ≠ 0) (θ t : ℝ) : turn c a θ (c + t • a) = c + t • a := by
  have hu := norm_unit ha
  obtain ⟨u, hu'⟩ : ∃ u, u = ‖a‖⁻¹ • a := ⟨_, rfl⟩
  have e : t • a = (t * ‖a‖) • u := by rw [hu', smul_smul, mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.2 ha), mul_one]
  rw [turn_eq, add_sub_cancel_left, e, ← hu']
  rw [← hu'] at hu
  have h := unit_sq hu
  congr 1
  ext i
  rw [spin_apply, inner_eq]
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, cross_zero, cross_one, cross_two, PiLp.smul_apply, smul_eq_mul]
  · linear_combination ((1 - Real.cos θ) * (t * ‖a‖) * u 0) * h
  · linear_combination ((1 - Real.cos θ) * (t * ‖a‖) * u 1) * h
  · linear_combination ((1 - Real.cos θ) * (t * ‖a‖) * u 2) * h

/-- The turn by the angle zero moves nothing. -/
theorem turn_zero (x : Space) : turn c a 0 x = x := by
  rw [turn_eq]
  have : spin (‖a‖⁻¹ • a) 0 (x - c) = x - c := by simp [spin]
  rw [this, add_sub_cancel]

/-- Two turns about one axis are the turn by the sum of the angles. -/
theorem turn_turn (ha : a ≠ 0) (θ η : ℝ) (x : Space) : turn c a θ (turn c a η x) = turn c a (θ + η) x := by
  rw [turn_eq, turn_eq, turn_eq, add_sub_cancel_left, spin_spin (norm_unit ha)]

/-- A turn keeps the height along the axis. -/
theorem inner_turn (ha : a ≠ 0) (θ : ℝ) (x : Space) : ⟪a, turn c a θ x - c⟫ = ⟪a, x - c⟫ := by
  have h := inner_spin (norm_unit ha) θ (x - c)
  rw [turn_eq, add_sub_cancel_left]
  rw [real_inner_smul_left, real_inner_smul_left] at h
  exact mul_left_cancel₀ (inv_ne_zero (norm_ne_zero_iff.2 ha)) h

/-- A turn keeps the distance from a point of the axis. -/
theorem dist_turn_centre (ha : a ≠ 0) (θ : ℝ) (x : Space) : dist (turn c a θ x) c = dist x c := by
  rw [dist_eq_norm, dist_eq_norm, turn_eq, add_sub_cancel_left, norm_spin (norm_unit ha)]

/-- Two points at the same height along the axis and the same distance from it differ by a turn. -/
theorem exists_turn_eq (ha : a ≠ 0) {x y : Space} (h1 : ⟪a, y - c⟫ = ⟪a, x - c⟫) (h2 : dist y c = dist x c) : ∃ θ, turn c a θ x = y := by
  obtain ⟨θ, h⟩ := exists_spin_eq (norm_unit ha) (v := x - c) (w := y - c)
    (by rw [real_inner_smul_left, real_inner_smul_left, h1]) (by rw [← dist_eq_norm, ← dist_eq_norm, h2])
  exact ⟨θ, by rw [turn_eq, h, add_sub_cancel]⟩

/-! ### Clear at every angle -/

/-- What a set sweeps is the union of what the turns make of it. -/
theorem swept_eq_iUnion (ha : a ≠ 0) (A : Set Space) : swept c a A = ⋃ θ, turn c a θ '' A := by
  ext y
  simp only [mem_iUnion]
  constructor
  · rintro ⟨x, hx, h1, h2⟩
    obtain ⟨θ, h⟩ := exists_turn_eq ha h1 h2
    exact ⟨θ, x, hx, h⟩
  · rintro ⟨θ, x, hx, rfl⟩
    exact ⟨x, hx, inner_turn ha θ x, dist_turn_centre ha θ x⟩

/-- A turning set meets another at no angle just when what it sweeps does not meet it. -/
theorem forall_disjoint_turn_iff (ha : a ≠ 0) (A B : Set Space) :
    (∀ θ, Disjoint (turn c a θ '' A) B) ↔ Disjoint (swept c a A) B := by
  rw [swept_eq_iUnion ha, disjoint_iUnion_left]

theorem turningClear_holds : turningClear := fun _ _ _ _ ha => forall_disjoint_turn_iff ha _ _

/-- A part that lies in a cylinder about its axis clears, at every angle, a housing that the cylinder does not touch. -/
theorem clear_of_subset_cylinder {s t : Solid} {p q : P3} {r : Surd} (hp : p.Fit) (hq : q.Fit) (hr : r.Fit) (ne : p.toSpace ≠ q.toSpace)
    (r0 : 0 < r.val) (inn : s.regular ⊆ (Solid.cylinder p q r).regular) (off : Disjoint (Solid.cylinder p q r).regular t.regular) (θ : ℝ) :
    Disjoint (turn p.toSpace (q.toSpace - p.toSpace) θ '' s.regular) t.regular := by
  refine (forall_disjoint_turn_iff (sub_ne_zero.2 ne.symm) _ _).2 (off.mono_left ?_) θ
  rw [(Spec.cylinderRepresents_holds p q r hp hq hr ne r0).regular_eq] at inn ⊢
  rintro y ⟨x, hx, h1, h2⟩
  have m := inn hx
  rw [solidCylinder, mem_ofPred_eq, Spec.infDist_line ne] at m ⊢
  have h1 : ⟪y - p.toSpace, q.toSpace - p.toSpace⟫ = ⟪x - p.toSpace, q.toSpace - p.toSpace⟫ := by
    rw [real_inner_comm, h1, real_inner_comm]
  refine ⟨h1 ▸ m.1, le_of_eq_of_le ?_ m.2⟩
  rw [h1]
  generalize ⟪x - p.toSpace, q.toSpace - p.toSpace⟫ / ‖q.toSpace - p.toSpace‖ ^ 2 = k at *
  have sq : ∀ z : Space, ‖z - p.toSpace - k • (q.toSpace - p.toSpace)‖ ^ 2 =
      dist z p.toSpace ^ 2 - 2 * (k * ⟪z - p.toSpace, q.toSpace - p.toSpace⟫) + ‖k • (q.toSpace - p.toSpace)‖ ^ 2 := fun z => by
    rw [norm_sub_sq_real, real_inner_smul_right, dist_eq_norm]
  rw [dist_eq_norm, dist_eq_norm, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← sub_sub, ← sub_sub, sq, sq, h1, h2]

/-! ### A bar in a square window -/

theorem barInWindow_holds : barInWindow := by
  intro a b l h W T w fa fb fl fh fW fT fw a0 b0 lh lT h0 T0 w0 wW
  dsimp only
  have rep := represents_block (fit_neg fa) (fit_neg fb) fl fa fb fh (by rw [Surd.val_neg]; linarith) (by rw [Surd.val_neg]; linarith) lh
  rw [Surd.val_neg, Surd.val_neg] at rep
  rw [rep.regular_eq, regular_windowPlate fW fT fw T0 w0 wW]
  -- A height at which there are both bar and plate, and the middle of a wall of the window there.
  have m1 : max l.val 0 ∈ Icc l.val h.val := ⟨le_max_left _ _, max_le lh.le h0⟩
  have m2 : max l.val 0 ∈ Icc 0 T.val := ⟨le_max_right _ _, max_le lT T0.le⟩
  have wall0 : (!₂[w.val, 0, max l.val 0] : Space) ∈ plateSet lateral W.val T.val w.val := by
    refine ⟨?_, ?_, m2, ?_⟩
    · simpa [abs_of_pos w0] using wW.le
    · simpa using (w0.trans wW).le
    · simp [lateral, abs_of_pos w0]
  have wall1 : (!₂[0, w.val, max l.val 0] : Space) ∈ plateSet lateral W.val T.val w.val := by
    refine ⟨?_, ?_, m2, ?_⟩
    · simpa using (w0.trans wW).le
    · simpa [abs_of_pos w0] using wW.le
    · simp [lateral, abs_of_pos w0]
  constructor
  · constructor
    · intro d
      constructor <;> by_contra n <;> have n := not_lt.1 n
      · exact Set.disjoint_left.1 d ⟨⟨by simp; linarith, by simpa using n⟩, ⟨by simp; linarith, by simp; linarith⟩, m1⟩ wall0
      · exact Set.disjoint_left.1 d ⟨⟨by simp; linarith, by simp; linarith⟩, ⟨by simp; linarith, by simpa using n⟩, m1⟩ wall1
    · rintro ⟨aw, bw⟩
      rw [Set.disjoint_left]
      rintro x ⟨x0, x1, -⟩ ⟨-, -, -, hx⟩
      exact hx.not_gt (max_lt ((abs_le.2 x0).trans_lt aw) ((abs_le.2 x1).trans_lt bw))
  · have ez : (vec 0 0 1).toSpace ≠ 0 := fun e => by
      have : (1 : Surd).val = 0 := congrArg (· 2) e
      rw [Surd.val_one] at this
      exact one_ne_zero this
    have height : ∀ x : Space, ⟪(vec 0 0 1).toSpace, x - 0⟫ = x 2 := fun x => by
      rw [inner_eq, sub_zero]
      change (0 : Surd).val * _ + (0 : Surd).val * _ + (1 : Surd).val * _ = _
      rw [val_zero, Surd.val_one]; ring
    rw [forall_disjoint_turn_iff ez]
    constructor
    · intro d
      by_contra n
      have n := not_lt.1 n
      -- The point of the bar towards its corner that is as far from the axis as the wall.
      obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = √(a.val ^ 2 + b.val ^ 2) := ⟨_, rfl⟩
      have ρρ : ρ ^ 2 = a.val ^ 2 + b.val ^ 2 := by rw [hρ, Real.sq_sqrt (by positivity)]
      have wρ : w.val ≤ ρ := hρ ▸ Real.le_sqrt_of_sq_le n
      have ρ0 := w0.trans_le wρ
      have k0 : 0 ≤ w.val / ρ := by positivity
      have k1 : w.val / ρ ≤ 1 := (div_le_one ρ0).2 wρ
      refine Set.disjoint_left.1 d ⟨!₂[w.val / ρ * a.val, w.val / ρ * b.val, max l.val 0], ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, m1⟩, ?_, ?_⟩ wall0
      · simp; nlinarith [mul_nonneg k0 a0.le]
      · simp; nlinarith
      · simp; nlinarith [mul_nonneg k0 b0.le]
      · simp; nlinarith
      · rw [height, height]; rfl
      · rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq, Fin.sum_univ_three, Fin.sum_univ_three]
        have key : (w.val / ρ * a.val) ^ 2 + (w.val / ρ * b.val) ^ 2 = w.val ^ 2 := by
          rw [mul_pow, mul_pow, ← mul_add, ← ρρ, div_pow, div_mul_cancel₀ _ (pow_pos ρ0 2).ne']
        congr 1
        simp only [Real.dist_eq, sq_abs]
        simp
        linarith
    · intro lt
      rw [Set.disjoint_left]
      rintro y ⟨x, ⟨x0, x1, -⟩, h1, h2⟩ ⟨-, -, -, hy⟩
      rw [height, height] at h1
      rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq, Real.sqrt_inj (by positivity) (by positivity), Fin.sum_univ_three,
        Fin.sum_univ_three] at h2
      simp only [Real.dist_eq, sq_abs, PiLp.zero_apply, sub_zero, h1] at h2
      have a1 := sq_le_sq' x0.1 x0.2
      have b1 := sq_le_sq' x1.1 x1.2
      refine hy.not_gt (max_lt (abs_lt_of_sq_lt_sq ?_ w0.le) (abs_lt_of_sq_lt_sq ?_ w0.le)) <;>
        nlinarith [sq_nonneg (y 0), sq_nonneg (y 1)]

end LeanKernel.Assembly
