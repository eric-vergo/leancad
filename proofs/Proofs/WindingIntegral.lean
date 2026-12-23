import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Proofs.DiscPotential

/-!
# The winding number of a closed curve as an integral

In this file we take pieces `g 0`, …, `g (n - 1)` of a curve in the complex plane, each gone along from the time `0` to the time
`1` with a continuous derivative, and the integral of `(z - w)⁻¹` along them. Where they make up a closed curve it is `2 * π * I`
times an integer, the winding number about `w`.

## Main definitions

* `LeanKernel.Planar.Smooth`: a piece with its derivative.
* `LeanKernel.Planar.windingIntegral`: the integral round the curve, over `2 * π * I`.

## Main statements

* `LeanKernel.Planar.exists_int_windingIntegral`: about a point off a closed curve it is an integer.
* `LeanKernel.Planar.continuousAt_windingIntegral`: off the curve it is continuous.
* `LeanKernel.Planar.norm_windingIntegral_lt`: far away it is small.
* `LeanKernel.Planar.integral_windingIntegral`: its integral over a disc with the curve in it is an integral round the curve.
* `LeanKernel.Planar.tendsto_jump`: from one side of a piece to the other the integral along the piece jumps by `2 * π * I`.

## Tags

winding number, Cauchy integral
-/

open Set Filter Topology MeasureTheory Metric Real
open scoped ComplexConjugate

namespace LeanKernel.Planar

/-- A piece of a curve with its derivative, from the time `0` to the time `1`. What the functions are at other times does not
matter, but that they are continuous. -/
structure Smooth (g g' : ℝ → ℂ) : Prop where
  cont : Continuous g
  cont' : Continuous g'
  deriv : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt g (g' s) (Icc 0 1) s

/-- The integral of `(z - w)⁻¹` along a part of a piece. -/
noncomputable def cauchy (g g' : ℝ → ℂ) (a b : ℝ) (w : ℂ) : ℂ := ∫ s in a..b, g' s * (g s - w)⁻¹

/-- The winding number of the curve of the pieces `g 0`, …, `g (n - 1)` about `w`, as an integral. -/
noncomputable def windingIntegral (g g' : ℕ → ℝ → ℂ) (n : ℕ) (w : ℂ) : ℂ :=
  (∑ i ∈ Finset.range n, cauchy (g i) (g' i) 0 1 w) / (2 * π * Complex.I)

variable {g g' : ℝ → ℂ} {a b : ℝ} {w : ℂ}

theorem two_pi_I_ne : (2 * π * Complex.I : ℂ) ≠ 0 := by simp [pi_ne_zero, Complex.I_ne_zero]

/-! ### It is an integer -/

theorem Smooth.exp_cauchy (h : Smooth g g') (off : ∀ s ∈ Icc (0 : ℝ) 1, g s ≠ w) :
    Complex.exp (cauchy g g' 0 1 w) * (g 0 - w) = g 1 - w := by
  set f : ℝ → ℂ := fun s => g' s * (g s - w)⁻¹
  have fc : ContinuousOn f (Icc 0 1) :=
    h.cont'.continuousOn.mul ((h.cont.sub continuous_const).continuousOn.inv₀ fun s hs => sub_ne_zero.2 (off s hs))
  set F := IccExtend (zero_le_one' ℝ) ((Icc (0 : ℝ) 1).domRestrict f)
  have Fc : Continuous F := (continuousOn_iff_continuous_domRestrict.1 fc).Icc_extend'
  have Ff : ∀ s ∈ Icc (0 : ℝ) 1, F s = f s := fun s hs => IccExtend_of_mem _ _ hs
  set L : ℝ → ℂ := fun s => ∫ t in (0 : ℝ)..s, F t
  have Ld : ∀ s, HasDerivAt L (F s) s := fun s => (Fc.integral_hasStrictDerivAt 0 s).hasDerivAt
  have key := constant_of_has_deriv_right_zero (f := fun s => Complex.exp (-L s) * (g s - w)) (a := 0) (b := 1)
    (Continuous.continuousOn (by
      have : Continuous L := continuous_iff_continuousAt.2 fun s => (Ld s).continuousAt
      have := h.cont
      fun_prop)) (fun s hs => by
      have m : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.le⟩
      have d1 := (Ld s).neg.cexp.hasDerivWithinAt (s := Ici s)
      have d2 := ((h.deriv s m).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hs)).sub_const w
      convert! d1.mul d2 using 1
      have := sub_ne_zero.2 (off s m)
      rw [Ff s m]
      simp only [f]
      field_simp
      ring) 1 (right_mem_Icc.2 zero_le_one)
  have e : L 1 = cauchy g g' 0 1 w := intervalIntegral.integral_congr fun s hs => Ff s (by rwa [uIcc_of_le zero_le_one] at hs)
  have z : L 0 = 0 := intervalIntegral.integral_same
  simp only [z, neg_zero, Complex.exp_zero, one_mul, e] at key
  rw [← key, ← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]

/-- About a point off a closed curve the winding number is an integer. -/
theorem exists_int_windingIntegral {g g' : ℕ → ℝ → ℂ} {n : ℕ} (n0 : 0 < n) (h : ∀ i < n, Smooth (g i) (g' i))
    (next : ∀ i, i + 1 < n → g i 1 = g (i + 1) 0) (back : g (n - 1) 1 = g 0 0)
    (off : ∀ i < n, ∀ s ∈ Icc (0 : ℝ) 1, g i s ≠ w) : ∃ m : ℤ, windingIntegral g g' n w = m := by
  have key : ∀ k, k < n → Complex.exp (∑ i ∈ Finset.range (k + 1), cauchy (g i) (g' i) 0 1 w) * (g 0 0 - w) = g k 1 - w := by
    intro k
    induction k with
    | zero => intro hk; simpa using (h 0 hk).exp_cauchy (off 0 hk)
    | succ k ih =>
      intro hk
      rw [Finset.sum_range_succ, add_comm, Complex.exp_add, mul_assoc, ih (by omega), next k hk]
      exact (h _ hk).exp_cauchy (off _ hk)
  have e := key (n - 1) (by omega)
  rw [Nat.sub_add_cancel n0, back] at e
  have ne : g 0 0 - w ≠ 0 := sub_ne_zero.2 (off 0 n0 0 (left_mem_Icc.2 zero_le_one))
  obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.1 (mul_right_cancel₀ ne (e.trans (one_mul _).symm))
  exact ⟨m, by rw [windingIntegral, hm, mul_div_assoc, div_self two_pi_I_ne, mul_one]⟩

/-! ### It is continuous, and small far away -/

theorem exists_bound (hg : Continuous g') (a b : ℝ) : ∃ C, 0 ≤ C ∧ ∀ s ∈ uIcc a b, ‖g' s‖ ≤ C := by
  obtain ⟨C, hC⟩ := isCompact_uIcc.exists_bound_of_continuousOn (hg.continuousOn (s := uIcc a b))
  exact ⟨C, (norm_nonneg _).trans (hC a left_mem_uIcc), hC⟩

theorem norm_cauchy_le {C D : ℝ} (C0 : 0 ≤ C) (D0 : 0 < D) (hC : ∀ s ∈ uIcc a b, ‖g' s‖ ≤ C)
    (hD : ∀ s ∈ uIcc a b, D ≤ ‖g s - w‖) : ‖cauchy g g' a b w‖ ≤ C / D * |b - a| := by
  refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs => ?_
  have m := uIoc_subset_uIcc hs
  rw [norm_mul, norm_inv, ← div_eq_mul_inv]
  exact div_le_div₀ C0 (hC s m) D0 (hD s m)

theorem measurable_kernel (hg : Continuous g) (hg' : Continuous g') (w : ℂ) : Measurable fun s => g' s * (g s - w)⁻¹ :=
  hg'.measurable.mul (hg.measurable.sub_const w).inv

theorem continuousAt_cauchy (hg : Continuous g) (hg' : Continuous g') (off : ∀ s ∈ uIcc a b, g s ≠ w) :
    ContinuousAt (cauchy g g' a b) w := by
  obtain ⟨C, C0, hC⟩ := exists_bound hg' a b
  have cl : IsClosed (g '' uIcc a b) := (isCompact_uIcc.image hg).isClosed
  obtain ⟨δ, δ0, hδ⟩ := Metric.isOpen_iff.1 cl.isOpen_compl w (by rintro ⟨s, m, e⟩; exact off s m e)
  have far : ∀ z ∈ ball w (δ / 2), ∀ s ∈ uIcc a b, δ / 2 ≤ ‖g s - z‖ := by
    intro z hz s hs
    by_contra q
    refine hδ (mem_ball_iff_norm.2 ?_) ⟨s, hs, rfl⟩
    rw [mem_ball_iff_norm] at hz
    calc ‖g s - w‖ = ‖(g s - z) + (z - w)‖ := by ring_nf
      _ ≤ ‖g s - z‖ + ‖z - w‖ := norm_add_le _ _
      _ < δ := by linarith [not_le.1 q]
  refine intervalIntegral.continuousAt_of_dominated_interval (bound := fun _ => C / (δ / 2))
    (Eventually.of_forall fun z => (measurable_kernel hg hg' z).aestronglyMeasurable) ?_ (by simp) ?_
  · filter_upwards [ball_mem_nhds w (half_pos δ0)] with z hz
    refine Eventually.of_forall fun s hs => ?_
    have m := uIoc_subset_uIcc hs
    rw [norm_mul, norm_inv, ← div_eq_mul_inv]
    exact div_le_div₀ C0 (hC s m) (half_pos δ0) (far z hz s m)
  · refine Eventually.of_forall fun s hs => ?_
    have := sub_ne_zero.2 (off s (uIoc_subset_uIcc hs))
    exact continuousAt_const.mul ((continuousAt_const.sub continuousAt_id).inv₀ this)

theorem continuousAt_windingIntegral {g g' : ℕ → ℝ → ℂ} {n : ℕ} (h : ∀ i < n, Smooth (g i) (g' i))
    (off : ∀ i < n, ∀ s ∈ Icc (0 : ℝ) 1, g i s ≠ w) : ContinuousAt (windingIntegral g g' n) w := by
  unfold windingIntegral
  refine ContinuousAt.div_const (tendsto_finsetSum _ fun i hi => ?_) _
  have hi := Finset.mem_range.1 hi
  exact continuousAt_cauchy (h i hi).cont (h i hi).cont' fun s hs => off i hi s (by rwa [uIcc_of_le zero_le_one] at hs)

/-- Far away the winding number is less than `1`. -/
theorem norm_windingIntegral_lt {g g' : ℕ → ℝ → ℂ} {n : ℕ} (h : ∀ i < n, Smooth (g i) (g' i)) :
    ∃ R : ℝ, ∀ w, R ≤ ‖w‖ → ‖windingIntegral g g' n w‖ < 1 := by
  have t : Tendsto (windingIntegral g g' n) (comap norm atTop) (𝓝 0) := by
    unfold windingIntegral
    have each : ∀ i < n, Tendsto (cauchy (g i) (g' i) 0 1) (comap norm atTop) (𝓝 0) := by
      intro i hi
      have hi := h i hi
      obtain ⟨C, C0, hC⟩ := exists_bound hi.cont' 0 1
      obtain ⟨M, -, hM⟩ := exists_bound hi.cont 0 1
      refine squeeze_zero_norm' (a := fun w => C / (‖w‖ - M) * |1 - 0|) ?_ ?_
      · filter_upwards [tendsto_comap.eventually_gt_atTop M] with w hw
        refine norm_cauchy_le C0 (sub_pos.2 hw) hC fun s hs => ?_
        have := norm_sub_norm_le w (g i s)
        rw [norm_sub_rev] at this
        linarith [hM s hs]
      · have : Tendsto (fun w : ℂ => ‖w‖ - M) (comap norm atTop) atTop := tendsto_atTop_add_const_right _ _ tendsto_comap
        simpa using this.const_div_atTop C
    have z : Tendsto (fun w => ∑ i ∈ Finset.range n, cauchy (g i) (g' i) 0 1 w) (comap norm atTop) (𝓝 0) := by
      rw [← Finset.sum_const_zero (ι := ℕ) (M := ℂ) (s := Finset.range n)]
      exact tendsto_finsetSum _ fun i hi => each i (Finset.mem_range.1 hi)
    simpa using z.div_const (2 * π * Complex.I)
  have := t.norm.eventually_lt_const (by simp : ‖(0 : ℂ)‖ < 1)
  rw [eventually_comap] at this
  obtain ⟨R, hR⟩ := eventually_atTop.1 this
  exact ⟨R, fun w hw => hR _ hw w rfl⟩

/-! ### Its integral over a disc -/

theorem Smooth.integral_cauchy (h : Smooth g g') {R : ℝ} (hR : ∀ s ∈ Icc (0 : ℝ) 1, ‖g s‖ < R) :
    IntegrableOn (cauchy g g' 0 1) (ball 0 R) ∧
      ∫ w in ball (0 : ℂ) R, cauchy g g' 0 1 w = ∫ s in (0 : ℝ)..1, g' s * (π * conj (g s)) := by
  have m : Measurable fun p : ℂ × ℝ => g' p.2 * (g p.2 - p.1)⁻¹ :=
    (h.cont'.measurable.comp measurable_snd).mul ((h.cont.measurable.comp measurable_snd).sub measurable_fst).inv
  obtain ⟨C, C0, hC⟩ := exists_bound h.cont' 0 1
  rw [uIcc_of_le zero_le_one] at hC
  have int : Integrable (fun p : ℂ × ℝ => g' p.2 * (g p.2 - p.1)⁻¹)
      ((volume.restrict (ball 0 R)).prod (volume.restrict (Ioc 0 1))) := by
    refine (integrable_prod_iff' m.aestronglyMeasurable).2 ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      exact (integrableOn_inv_sub (hR s ⟨hs.1.le, hs.2⟩)).const_mul _
    · refine Integrable.of_bound
        (C := C * (2 * R * (2 * π))) m.norm.stronglyMeasurable.integral_prod_left'.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      have hs : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2⟩
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      simp only [norm_mul, integral_const_mul]
      exact mul_le_mul (hC s hs) (integral_norm_inv_sub_le (hR s hs)) (integral_nonneg fun _ => norm_nonneg _) C0
  have e : cauchy g g' 0 1 = fun w => ∫ s in Ioc (0 : ℝ) 1, g' s * (g s - w)⁻¹ :=
    funext fun w => intervalIntegral.integral_of_le zero_le_one
  rw [e, intervalIntegral.integral_of_le zero_le_one]
  refine ⟨int.integral_prod_left, ?_⟩
  rw [integral_integral_swap (f := fun (w : ℂ) (s : ℝ) => g' s * (g s - w)⁻¹) int]
  refine setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
  rw [integral_const_mul, integral_inv_sub (hR s ⟨hs.1.le, hs.2⟩)]

/-! ### Its jump at the curve -/

/-- From the right side of a piece to the left side, the integral along a short part of it jumps by `2 * π * I`. -/
theorem tendsto_jump {p c : ℂ} {s₀ δ : ℝ} (hg : Continuous g) (hg' : Continuous g') (c0 : c ≠ 0) (δ0 : 0 < δ) (e0 : g s₀ = p)
    (ec : g' s₀ = c) (d : HasDerivAt g c s₀) (near : ∀ u, |u| ≤ δ → ‖g (s₀ + u) - p - u * c‖ ≤ ‖c‖ / 2 * |u|)
    (near' : ∀ u, |u| ≤ δ → ‖g' (s₀ + u)‖ ≤ 2 * ‖c‖) :
    Tendsto (fun ε : ℝ => cauchy g g' (s₀ - δ) (s₀ + δ) (p + ε * (Complex.I * c)) -
      cauchy g g' (s₀ - δ) (s₀ + δ) (p - ε * (Complex.I * c))) (𝓝[>] 0) (𝓝 (2 * π * Complex.I)) := by
  have cp : 0 < ‖c‖ := norm_pos_iff.2 c0
  -- The distance to the two points.
  have away : ∀ t : ℝ, ∀ G : ℂ, ∀ σ : ℂ, ‖σ‖ = 1 → σ.re = 0 → ‖G - t * c‖ ≤ ‖c‖ / 2 * |t| →
      ‖c‖ / 2 * √(1 + t ^ 2) ≤ ‖G + σ * c‖ := by
    intro t G σ n re hG
    have n1 : ‖(t : ℂ) + σ‖ = √(1 + t ^ 2) := by
      have : σ.im ^ 2 = 1 := by
        have := Complex.sq_norm σ
        rw [n, Complex.normSq_apply, re] at this
        nlinarith
      rw [Complex.norm_def, Complex.normSq_apply]
      congr 1
      simp [re]
      nlinarith
    have n2 : |t| ≤ √(1 + t ^ 2) := Real.abs_le_sqrt (by linarith)
    have n3 : ‖((t : ℂ) + σ) * c‖ ≤ ‖G + σ * c‖ + ‖G - t * c‖ := by
      have := norm_sub_le (G + σ * c) (G - t * c)
      rwa [show G + σ * c - (G - t * c) = ((t : ℂ) + σ) * c by ring] at this
    rw [norm_mul, n1] at n3
    nlinarith [mul_le_mul_of_nonneg_left n2 cp.le]
  -- The integrand, with the time in units of `ε`.
  set q : ℝ → ℝ → ℂ := fun ε t => (Ioc (-(δ / ε)) (δ / ε)).indicator (fun t => 2 * Complex.I * c * g' (s₀ + ε * t) *
    (((ε : ℂ)⁻¹ * (g (s₀ + ε * t) - p) + (-Complex.I) * c) * ((ε : ℂ)⁻¹ * (g (s₀ + ε * t) - p) + Complex.I * c))⁻¹) t with hq
  have scale : ∀ ε : ℝ, 0 < ε → ∀ t, |t| ≤ δ / ε →
      ‖(ε : ℂ)⁻¹ * (g (s₀ + ε * t) - p) - t * c‖ ≤ ‖c‖ / 2 * |t| := by
    intro ε ε0 t ht
    have a : |ε * t| = ε * |t| := by rw [abs_mul, abs_of_pos ε0]
    have k := near (ε * t) (by rw [a, mul_comm]; exact (le_div_iff₀ ε0).1 ht)
    have ne : (ε : ℂ) ≠ 0 := by exact_mod_cast ε0.ne'
    have e : (ε : ℂ)⁻¹ * (g (s₀ + ε * t) - p) - t * c = (ε : ℂ)⁻¹ * (g (s₀ + ε * t) - p - (ε * t : ℝ) * c) := by
      push_cast; field_simp
    rw [e, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg ε0.le]
    calc _ ≤ ε⁻¹ * (‖c‖ / 2 * |ε * t|) := by gcongr
      _ = _ := by rw [a]; field_simp
  have form : ∀ ε : ℝ, 0 < ε → cauchy g g' (s₀ - δ) (s₀ + δ) (p + ε * (Complex.I * c)) -
      cauchy g g' (s₀ - δ) (s₀ + δ) (p - ε * (Complex.I * c)) = ∫ t, q ε t := by
    intro ε ε0
    have ne : (ε : ℂ) ≠ 0 := by exact_mod_cast ε0.ne'
    have dd : δ / ε * ε = δ := div_mul_cancel₀ _ ε0.ne'
    have split : ∀ t : ℝ, |t| ≤ δ / ε → (g (s₀ + ε * t) - (p + ε * (Complex.I * c)) ≠ 0 ∧
        g (s₀ + ε * t) - (p - ε * (Complex.I * c)) ≠ 0) ∧
        ((ε : ℂ)⁻¹ * (g (s₀ + ε * t) - p) + (-Complex.I) * c ≠ 0 ∧ (ε : ℂ)⁻¹ * (g (s₀ + ε * t) - p) + Complex.I * c ≠ 0) := by
      intro t ht
      have pos : 0 < ‖c‖ / 2 * √(1 + t ^ 2) := by positivity
      have u1 := norm_pos_iff.1 (pos.trans_le (away t _ (-Complex.I) (by simp) (by simp) (scale ε ε0 t ht)))
      have u2 := norm_pos_iff.1 (pos.trans_le (away t _ Complex.I (by simp) (by simp) (scale ε ε0 t ht)))
      refine ⟨⟨fun e => u1 ?_, fun e => u2 ?_⟩, u1, u2⟩
      · rw [show g (s₀ + ε * t) - p = ε * (Complex.I * c) by linear_combination e]; field_simp; ring
      · rw [show g (s₀ + ε * t) - p = -(ε * (Complex.I * c)) by linear_combination e]; field_simp; ring
    have ch : ∀ w : ℂ, cauchy g g' (s₀ - δ) (s₀ + δ) w = ∫ t in -(δ / ε)..δ / ε,
        (ε : ℂ) * (g' (s₀ + ε * t) * (g (s₀ + ε * t) - w)⁻¹) := by
      intro w
      have := intervalIntegral.smul_integral_comp_add_mul (a := -(δ / ε)) (b := δ / ε)
        (fun s => g' s * (g s - w)⁻¹) ε s₀
      rw [show s₀ + ε * -(δ / ε) = s₀ - δ by rw [mul_neg, mul_comm, dd]; ring, show s₀ + ε * (δ / ε) = s₀ + δ by rw [mul_comm,
        dd]] at this
      rw [cauchy, ← this, Complex.real_smul, ← intervalIntegral.integral_const_mul]
    have pos : 0 ≤ δ / ε := by positivity
    have ab : ∀ t ∈ uIcc (-(δ / ε)) (δ / ε), |t| ≤ δ / ε := fun t ht => by
      rw [uIcc_of_le (by linarith)] at ht; exact abs_le.2 ht
    have ci : ∀ w : ℂ, (∀ t ∈ uIcc (-(δ / ε)) (δ / ε), g (s₀ + ε * t) - w ≠ 0) → IntervalIntegrable
        (fun t => (ε : ℂ) * (g' (s₀ + ε * t) * (g (s₀ + ε * t) - w)⁻¹)) volume (-(δ / ε)) (δ / ε) := by
      intro w hw
      refine ContinuousOn.intervalIntegrable ?_
      exact continuousOn_const.mul ((hg'.comp (by fun_prop)).continuousOn.mul
        (((hg.comp (by fun_prop)).sub continuous_const).continuousOn.inv₀ hw))
    rw [ch, ch, ← intervalIntegral.integral_sub (ci _ fun t ht => (split t (ab t ht)).1.1)
      (ci _ fun t ht => (split t (ab t ht)).1.2), hq]
    simp only
    rw [integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
    refine intervalIntegral.integral_congr fun t ht => ?_
    obtain ⟨⟨a1, a2⟩, a3, a4⟩ := split t (ab t ht)
    have f1 : (ε : ℂ)⁻¹ * (g (s₀ + ε * t) - p) + (-Complex.I) * c = (ε : ℂ)⁻¹ * (g (s₀ + ε * t) - (p + ε * (Complex.I * c))) := by
      field_simp; ring
    have f2 : (ε : ℂ)⁻¹ * (g (s₀ + ε * t) - p) + Complex.I * c = (ε : ℂ)⁻¹ * (g (s₀ + ε * t) - (p - ε * (Complex.I * c))) := by
      field_simp; ring
    rw [f1, f2, ← sub_eq_zero]
    generalize hA : g (s₀ + ε * t) - (p + ε * (Complex.I * c)) = A at a1
    generalize hB : g (s₀ + ε * t) - (p - ε * (Complex.I * c)) = B at a2
    have AB : B - A = 2 * ε * (Complex.I * c) := by rw [← hA, ← hB]; ring
    field_simp
    linear_combination ε * g' (s₀ + ε * t) * AB
  have lim : Tendsto (fun ε => ∫ t, q ε t) (𝓝[>] 0) (𝓝 (∫ t : ℝ, 2 * Complex.I * ((1 + t ^ 2)⁻¹ : ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun t => 16 * (1 + t ^ 2)⁻¹) ?_ ?_
      (integrable_inv_one_add_sq.const_mul 16) ?_
    · refine Eventually.of_forall fun ε => ?_
      refine (Measurable.indicator ?_ measurableSet_Ioc).aestronglyMeasurable
      have := hg.measurable
      have := hg'.measurable
      fun_prop
    · filter_upwards [self_mem_nhdsWithin] with ε ε0
      refine Eventually.of_forall fun t => ?_
      have ε0 : 0 < ε := ε0
      by_cases m : t ∈ Ioc (-(δ / ε)) (δ / ε)
      · have ht : |t| ≤ δ / ε := abs_le.2 ⟨m.1.le, m.2⟩
        have a1 := away t _ (-Complex.I) (by simp) (by simp) (scale ε ε0 t ht)
        have a2 := away t _ Complex.I (by simp) (by simp) (scale ε ε0 t ht)
        have a3 := near' (ε * t) (by
          rw [abs_mul, abs_of_pos ε0, mul_comm]; exact (le_div_iff₀ ε0).1 ht)
        have rt : √(1 + t ^ 2) * √(1 + t ^ 2) = 1 + t ^ 2 := Real.mul_self_sqrt (by positivity)
        have pos : 0 < ‖c‖ / 2 * √(1 + t ^ 2) := by positivity
        simp only [hq, indicator_of_mem m]
        rw [norm_mul, norm_inv, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_two]
        calc _ ≤ 2 * 1 * ‖c‖ * (2 * ‖c‖) * ((‖c‖ / 2 * √(1 + t ^ 2)) * (‖c‖ / 2 * √(1 + t ^ 2)))⁻¹ := by gcongr
          _ = 2 * 1 * ‖c‖ * (2 * ‖c‖) * (‖c‖ / 2 * (‖c‖ / 2) * (1 + t ^ 2))⁻¹ := by
              rw [mul_mul_mul_comm (‖c‖ / 2) (√(1 + t ^ 2)) (‖c‖ / 2), rt]
          _ = _ := by field_simp; ring
      · simp only [hq, indicator_of_notMem m, norm_zero]; positivity
    · refine Eventually.of_forall fun t => ?_
      have t0 : Tendsto (fun ε : ℝ => ε * t) (𝓝[>] 0) (𝓝 0) := by
        have : Tendsto (fun ε : ℝ => ε * t) (𝓝 0) (𝓝 (0 * t)) := tendsto_id.mul_const t
        rw [zero_mul] at this
        exact this.mono_left nhdsWithin_le_nhds
      have l1 : Tendsto (fun ε : ℝ => (ε : ℂ)⁻¹ * (g (s₀ + ε * t) - p)) (𝓝[>] 0) (𝓝 (t * c)) := by
        have d' : HasDerivAt (fun ε : ℝ => g (s₀ + ε * t)) (t • c) 0 := by
          have i : HasDerivAt (fun ε : ℝ => s₀ + ε * t) t 0 := by
            simpa using ((hasDerivAt_id (0 : ℝ)).mul_const t).const_add s₀
          exact HasDerivAt.scomp (0 : ℝ) (by simpa using d) i
        have := d'.tendsto_slope_zero_right
        simp only [zero_add, zero_mul, add_zero, e0] at this
        simpa [Complex.real_smul] using this
      have l2 : Tendsto (fun ε : ℝ => g' (s₀ + ε * t)) (𝓝[>] 0) (𝓝 c) := by
        have : Tendsto (fun ε : ℝ => s₀ + ε * t) (𝓝[>] 0) (𝓝 s₀) := by simpa using t0.const_add s₀
        rw [← ec]; exact (hg'.tendsto s₀).comp this
      have ne : ((t : ℂ) * c + (-Complex.I) * c) * (t * c + Complex.I * c) = c ^ 2 * ((1 + t ^ 2 : ℝ) : ℂ) := by
        push_cast; linear_combination (-c ^ 2) * Complex.I_sq
      have r0 : ((1 + t ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (1 + t ^ 2 : ℝ) ≠ 0)
      have l3 := (l2.const_mul (2 * Complex.I * c)).mul
        (((l1.add_const ((-Complex.I) * c)).mul (l1.add_const (Complex.I * c))).inv₀
          (by rw [ne]; exact mul_ne_zero (pow_ne_zero 2 c0) r0))
      rw [ne, show 2 * Complex.I * c * c * (c ^ 2 * ((1 + t ^ 2 : ℝ) : ℂ))⁻¹ = 2 * Complex.I * ((1 + t ^ 2)⁻¹ : ℝ) by
        rw [Complex.ofReal_inv]; field_simp] at l3
      refine l3.congr' ?_
      have ev : ∀ᶠ ε : ℝ in 𝓝[>] 0, |ε * t| < δ := by
        have := t0.abs
        rw [abs_zero] at this
        exact this.eventually_lt_const δ0
      filter_upwards [ev, self_mem_nhdsWithin] with ε h1 ε0
      have ε0 : 0 < ε := ε0
      rw [abs_mul, abs_of_pos ε0, mul_comm, ← lt_div_iff₀ ε0, abs_lt] at h1
      simp only [hq, indicator_of_mem (show t ∈ Ioc (-(δ / ε)) (δ / ε) from ⟨h1.1, h1.2.le⟩)]
  have val : ∫ t : ℝ, 2 * Complex.I * ((1 + t ^ 2)⁻¹ : ℝ) = 2 * π * Complex.I := by
    rw [integral_const_mul, integral_complex_ofReal, integral_univ_inv_one_add_sq]; ring
  rw [val] at lim
  refine lim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε ε0
  exact (form ε ε0).symm

end LeanKernel.Planar
