import Mathlib.MeasureTheory.Function.Jacobian
import Proofs.ArchRegion
import Proofs.ClosedCurve
import Proofs.WindingIntegral

/-!
# Green's theorem for the area inside a simple closed curve

In this file we prove that a simple closed curve of continuously differentiable pieces cuts off an area of half the integral of
`x dy - y dx` round it, but for the sign, and that this integral is not zero.

The winding number about a point, as an integral (`Proofs/WindingIntegral.lean`), is an integer that does not change along a
component of the points off the curve. It is zero far away, and by the Jordan curve theorem the points that the curve cuts off
are one component, so that it has one value on them. Its integral over a large disc is that value times the area on the one hand,
and half the integral round the curve on the other. The value is `1` or `-1`, as it jumps by `1` at a point of the curve where
the derivative is not zero.

## Main statements

* `LeanKernel.Planar.ClosedCurve.exists_winding`: the winding number is `1` about each point inside, or `-1` about each, and
  zero about the others off the curve.
* `LeanKernel.Planar.ClosedCurve.volume_track`: the curve has no area.
* `LeanKernel.Planar.ClosedCurve.volume_inside`: the area inside.

## Tags

Green's theorem, Jordan curve, winding number, area
-/

open Set Filter Topology MeasureTheory Metric Real
open scoped ComplexConjugate

namespace LeanKernel.Planar

/-- The integral of `x dy - y dx` round the curve of the pieces `γ 0`, …, `γ (n - 1)`, whose derivatives are `γ'`. -/
noncomputable def around (γ γ' : ℕ → ℝ → ℝ × ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, ∫ s in (0 : ℝ)..1, area2 (γ i s) (γ' i s)

/-- The curve of `n` pieces, each gone along from the time `0` to the time `1`. -/
def track (γ : ℕ → ℝ → ℝ × ℝ) (n : ℕ) : Set (ℝ × ℝ) := ⋃ i ∈ Finset.range n, γ i '' Icc 0 1

/-- Pieces with the derivatives `γ'`, which are continuous. -/
def SmoothPieces (γ γ' : ℕ → ℝ → ℝ × ℝ) (n : ℕ) : Prop :=
  ∀ i < n, ContinuousOn (γ' i) (Icc 0 1) ∧ ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (γ i) (γ' i s) (Icc 0 1) s

/-! ### The curve in the complex plane -/

/-- The point of the plane as a complex number. -/
noncomputable def toC : (ℝ × ℝ) ≃L[ℝ] ℂ := Complex.equivRealProdCLM.symm

theorem toC_apply (z : ℝ × ℝ) : toC z = ⟨z.1, z.2⟩ := by
  apply Complex.ext <;> simp [toC, Complex.equivRealProdCLM_symm_apply]

theorem norm_le_toC (z : ℝ × ℝ) : ‖z‖ ≤ ‖toC z‖ := by
  rw [toC_apply]
  exact max_le (Complex.abs_re_le_norm ⟨z.1, z.2⟩) (Complex.abs_im_le_norm ⟨z.1, z.2⟩)

/-- A piece as a function on all times, which stays where it is before the time `0` and after the time `1`. -/
noncomputable def held (γ : ℝ → ℝ × ℝ) (s : ℝ) : ℂ := toC (γ (projIcc 0 1 zero_le_one s))

variable {γ γ' : ℕ → ℝ → ℝ × ℝ} {n : ℕ}

theorem held_eq (γ : ℝ → ℝ × ℝ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : held γ s = toC (γ s) := by
  rw [held, projIcc_of_mem _ hs]

theorem continuous_held {γ : ℝ → ℝ × ℝ} (h : ContinuousOn γ (Icc 0 1)) : Continuous (held γ) :=
  toC.continuous.comp (h.comp_continuous (continuous_subtype_val.comp continuous_projIcc) fun s => (projIcc 0 1 zero_le_one s).2)

theorem SmoothPieces.smooth (d : SmoothPieces γ γ' n) {i : ℕ} (hi : i < n) : Smooth (held (γ i)) (held (γ' i)) where
  cont := continuous_held fun s hs => ((d i hi).2 s hs).continuousWithinAt
  cont' := continuous_held (d i hi).1
  deriv s hs := by
    rw [held_eq _ hs]
    refine HasDerivWithinAt.congr ?_ (fun t ht => held_eq _ ht) (held_eq _ hs)
    exact toC.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt s ((d i hi).2 s hs)

/-- The winding number about a point of the plane, as an integral. -/
noncomputable def windingAt (γ γ' : ℕ → ℝ → ℝ × ℝ) (n : ℕ) (z : ℝ × ℝ) : ℂ :=
  windingIntegral (fun i => held (γ i)) (fun i => held (γ' i)) n (toC z)

theorem held_ne {z : ℝ × ℝ} (hz : z ∉ track γ n) : ∀ i < n, ∀ s ∈ Icc (0 : ℝ) 1, held (γ i) s ≠ toC z := by
  intro i hi s hs e
  rw [held_eq _ hs] at e
  exact hz (mem_iUnion₂.2 ⟨i, Finset.mem_range.2 hi, s, hs, toC.injective e⟩)

theorem isCompact_track (h : ∀ i < n, ContinuousOn (γ i) (Icc 0 1)) : IsCompact (track γ n) :=
  (Finset.range n).isCompact_biUnion fun i hi => isCompact_Icc.image_of_continuousOn (h i (Finset.mem_range.1 hi))

theorem continuousAt_windingAt (d : SmoothPieces γ γ' n) {z : ℝ × ℝ} (hz : z ∉ track γ n) : ContinuousAt (windingAt γ γ' n) z :=
  ContinuousAt.comp (g := windingIntegral _ _ n) (continuousAt_windingIntegral (fun _ hi => d.smooth hi) (held_ne hz))
    toC.continuous.continuousAt

namespace ClosedCurve

theorem exists_int (h : ClosedCurve γ n) (d : SmoothPieces γ γ' n) {z : ℝ × ℝ} (hz : z ∉ track γ n) :
    ∃ m : ℤ, windingAt γ γ' n z = m := by
  have l : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have r : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  refine exists_int_windingIntegral h.pos (fun _ hi => d.smooth hi) (fun i hi => ?_) ?_ (held_ne hz)
  · simp only [held_eq _ l, held_eq _ r, h.next i hi]
  · simp only [held_eq _ l, held_eq _ r, h.back]

/-- Two integers that are less than `1` apart are the same. -/
theorem _root_.LeanKernel.Planar.int_eq_of_norm_lt {a b : ℂ} (ha : ∃ m : ℤ, a = m) (hb : ∃ m : ℤ, b = m) (h : ‖a - b‖ < 1) :
    a = b := by
  obtain ⟨m, rfl⟩ := ha
  obtain ⟨k, rfl⟩ := hb
  rw [← Int.cast_sub, Complex.norm_intCast] at h
  have : |m - k| < 1 := by exact_mod_cast h
  rw [sub_eq_zero.1 (Int.abs_lt_one_iff.1 this)]

theorem eventually_eq (h : ClosedCurve γ n) (d : SmoothPieces γ γ' n) {z : ℝ × ℝ} (hz : z ∉ track γ n) :
    ∀ᶠ y in 𝓝 z, windingAt γ γ' n y = windingAt γ γ' n z := by
  filter_upwards [(isCompact_track h.cont).isClosed.isOpen_compl.mem_nhds hz,
    (continuousAt_windingAt d hz).eventually (ball_mem_nhds _ one_pos)] with y hy k
  exact int_eq_of_norm_lt (h.exists_int d hy) (h.exists_int d hz) (mem_ball_iff_norm.1 k)

/-- On a component of the points off the curve, the winding number has one value. -/
theorem windingAt_eq (h : ClosedCurve γ n) (d : SmoothPieces γ γ' n) {x y : ℝ × ℝ}
    (hy : y ∈ connectedComponentIn (track γ n)ᶜ x) : windingAt γ γ' n y = windingAt γ γ' n x := by
  have hx : x ∈ (track γ n)ᶜ := connectedComponentIn_nonempty_iff.1 ⟨y, hy⟩
  have pre : IsPreconnected (connectedComponentIn (track γ n)ᶜ x) := isPreconnected_connectedComponentIn
  -- The points of the component with this value, and those with another, are open sets.
  have op : ∀ P : ℂ → Prop, IsOpen {z | z ∈ connectedComponentIn (track γ n)ᶜ x ∧ P (windingAt γ γ' n z)} := by
    intro P
    refine isOpen_iff_mem_nhds.2 fun z hz => ?_
    filter_upwards [((isCompact_track h.cont).isClosed.isOpen_compl.connectedComponentIn).mem_nhds hz.1,
      h.eventually_eq d (connectedComponentIn_subset _ _ hz.1)] with w hw e
    exact ⟨hw, by rw [e]; exact hz.2⟩
  by_contra ne
  obtain ⟨z, -, ⟨-, a⟩, -, b⟩ := pre _ _ (op fun v => v = windingAt γ γ' n x) (op fun v => v ≠ windingAt γ γ' n x)
    (fun z hz => (em (windingAt γ γ' n z = windingAt γ γ' n x)).imp (fun e => ⟨hz, e⟩) fun e => ⟨hz, e⟩)
    ⟨x, mem_connectedComponentIn hx, mem_connectedComponentIn hx, rfl⟩ ⟨y, hy, hy, ne⟩
  exact b a

/-- About a point off the curve that is not cut off, the winding number is zero. -/
theorem windingAt_eq_zero (h : ClosedCurve γ n) (d : SmoothPieces γ γ' n) {z : ℝ × ℝ} (hz : z ∉ track γ n)
    (out : z ∉ inside (track γ n)) : windingAt γ γ' n z = 0 := by
  obtain ⟨R, hR⟩ := norm_windingIntegral_lt (g := fun i => held (γ i)) (g' := fun i => held (γ' i)) fun _ hi => d.smooth hi
  obtain ⟨y, hy, far⟩ : ∃ y ∈ connectedComponentIn (track γ n)ᶜ z, R ≤ ‖toC y‖ := by
    by_contra q
    push Not at q
    refine out ⟨hz, (isBounded_ball (x := (0 : ℝ × ℝ)) (r := R)).subset fun y hy => ?_⟩
    exact mem_ball_zero_iff.2 ((norm_le_toC y).trans_lt (q y hy))
  rw [← h.windingAt_eq d hy]
  refine int_eq_of_norm_lt (h.exists_int d (connectedComponentIn_subset _ _ hy)) ⟨0, by simp⟩ ?_
  rw [sub_zero]
  exact hR _ far

/-! ### The jump -/

/-- There is a time inside the first piece at which its derivative is not zero. -/
theorem exists_moving (h : ClosedCurve γ n) (d : SmoothPieces γ γ' n) : ∃ s ∈ Ioo (0 : ℝ) 1, γ' 0 s ≠ 0 := by
  by_contra q
  push Not at q
  have sub : Icc (1 / 4 : ℝ) (1 / 2) ⊆ Icc 0 1 := Icc_subset_Icc (by norm_num) (by norm_num)
  have e := constant_of_has_deriv_right_zero (f := γ 0) (a := 1 / 4) (b := 1 / 2) ((h.cont 0 h.pos).mono sub) (fun s hs => by
    have m : s ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have := ((d 0 h.pos).2 s ⟨m.1.le, m.2.le⟩).hasDerivAt (Icc_mem_nhds m.1 m.2)
    rw [q s m] at this
    exact this.hasDerivWithinAt) (1 / 2) (by norm_num)
  have := h.inj 0 h.pos (by norm_num) (by norm_num) e
  norm_num at this

/-- The point at a time inside the first piece is at no other time on the curve. -/
theorem first_ne (h : ClosedCurve γ n) {s₀ : ℝ} (hs : s₀ ∈ Ioo (0 : ℝ) 1) :
    (∀ s ∈ Icc (0 : ℝ) 1, s ≠ s₀ → γ 0 s ≠ γ 0 s₀) ∧ ∀ i, i + 1 < n → ∀ s ∈ Icc (0 : ℝ) 1, γ (i + 1) s ≠ γ 0 s₀ := by
  have m0 : s₀ ∈ Ico (0 : ℝ) 1 := ⟨hs.1.le, hs.2⟩
  have z0 : (0 : ℝ) ∈ Ico (0 : ℝ) 1 := by norm_num
  have start : γ 0 s₀ ≠ γ 0 0 := fun e => hs.1.ne' (h.inj 0 h.pos m0 z0 e)
  refine ⟨fun s hs' ne e => ?_, fun i hi s hs' e => ?_⟩
  · rcases lt_or_eq_of_le hs'.2 with l | rfl
    · exact ne (h.inj 0 h.pos ⟨hs'.1, l⟩ m0 e)
    · rcases Nat.lt_or_ge 1 n with n1 | n1
      · exact h.early n1 0 h.pos s₀ m0 e.symm
      · obtain rfl : n = 1 := le_antisymm n1 h.pos
        exact start (e.symm.trans h.back)
  · rcases h.apart 0 (i + 1) (by omega) hi s₀ ⟨m0.1, m0.2.le⟩ s hs' e.symm with ⟨k, a⟩ | ⟨-, -, a⟩
    · obtain rfl : i = 0 := by omega
      exact h.early (by omega) 0 h.pos s₀ m0 (by rw [← e, a, h.next 0 hi])
    · exact start (e.symm.trans a)

/-- For a short time about `s₀` a function is near its tangent, and its derivative is at most twice as large. -/
theorem _root_.LeanKernel.Planar.exists_near {g g' : ℝ → ℂ} {s₀ : ℝ} (hs : s₀ ∈ Ioo (0 : ℝ) 1) (cont' : Continuous g')
    (c0 : g' s₀ ≠ 0) (gd : HasDerivAt g (g' s₀) s₀) : ∃ δ : ℝ, 0 < δ ∧ 0 < s₀ - δ ∧ s₀ + δ < 1 ∧
      (∀ u, |u| ≤ δ → ‖g (s₀ + u) - g s₀ - u * g' s₀‖ ≤ ‖g' s₀‖ / 2 * |u|) ∧ ∀ u, |u| ≤ δ → ‖g' (s₀ + u)‖ ≤ 2 * ‖g' s₀‖ := by
  set p := g s₀
  set c := g' s₀ with hc
  have cp : 0 < ‖c‖ := norm_pos_iff.2 c0
  have e1 : ∀ᶠ u : ℝ in 𝓝 0, ‖g (s₀ + u) - p - u * c‖ ≤ ‖c‖ / 2 * |u| := by
    filter_upwards [(hasDerivAt_iff_isLittleO_nhds_zero.1 gd).def (half_pos cp)] with u hu
    simpa [Complex.real_smul] using hu
  have e2 : ∀ᶠ u : ℝ in 𝓝 0, ‖g' (s₀ + u)‖ ≤ 2 * ‖c‖ := by
    have : Tendsto (fun u : ℝ => ‖g' (s₀ + u)‖) (𝓝 0) (𝓝 ‖c‖) := by
      have := (cont'.comp (continuous_const.add continuous_id : Continuous fun u : ℝ => s₀ + u)).norm.tendsto 0
      simpa using this
    exact (this.eventually_lt_const (by linarith : ‖c‖ < 2 * ‖c‖)).mono fun _ k => k.le
  obtain ⟨η, η0, hη⟩ := Metric.eventually_nhds_iff.1 (e1.and e2)
  refine ⟨min (η / 2) (min (s₀ / 2) ((1 - s₀) / 2)), ?_, ?_, ?_, fun u hu => (hη ?_).1, fun u hu => (hη ?_).2⟩
  · exact lt_min (half_pos η0) (lt_min (half_pos hs.1) (half_pos (sub_pos.2 hs.2)))
  · have := (min_le_right (η / 2) (min (s₀ / 2) ((1 - s₀) / 2))).trans (min_le_left _ _); linarith [hs.1]
  · have := (min_le_right (η / 2) (min (s₀ / 2) ((1 - s₀) / 2))).trans (min_le_right _ _); linarith [hs.2]
  all_goals
    rw [Real.dist_eq, sub_zero]
    linarith [hu.trans (min_le_left _ _)]

/-- The line across the tangent meets the short part of the curve at no other point. -/
theorem _root_.LeanKernel.Planar.short_ne {g : ℝ → ℂ} {p c : ℂ} {s₀ δ : ℝ} (hp : p = g s₀) (c0 : c ≠ 0) (δ0 : 0 < δ)
    (near : ∀ u, |u| ≤ δ → ‖g (s₀ + u) - p - u * c‖ ≤ ‖c‖ / 2 * |u|) :
    ∀ σ : ℝ, σ ≠ 0 → ∀ s ∈ uIcc (s₀ - δ) (s₀ + δ), g s ≠ p + σ * (Complex.I * c) := by
  have cp : 0 < ‖c‖ := norm_pos_iff.2 c0
  intro σ σ0 s m e
  rw [uIcc_of_le (by linarith)] at m
  have hu : |s - s₀| ≤ δ := abs_le.2 ⟨by linarith [m.1], by linarith [m.2]⟩
  have a := near _ hu
  rw [add_sub_cancel, e, show p + σ * (Complex.I * c) - p - ((s - s₀ : ℝ) : ℂ) * c = (⟨-(s - s₀), σ⟩ : ℂ) * c by
    rw [Complex.mk_eq_add_mul_I]; push_cast; ring, norm_mul] at a
  have b := Complex.abs_re_le_norm (⟨-(s - s₀), σ⟩ : ℂ)
  simp only [abs_neg] at b
  have z : |s - s₀| = 0 := by
    by_contra q
    have := (abs_nonneg (s - s₀)).lt_of_ne' q
    nlinarith [mul_le_mul_of_nonneg_right b cp.le]
  have z' : s = s₀ := sub_eq_zero.1 (abs_eq_zero.1 z)
  rw [z', ← hp] at e
  have : (σ : ℂ) * (Complex.I * c) = 0 := by linear_combination -e
  simp [σ0, Complex.I_ne_zero, c0] at this

theorem _root_.LeanKernel.Planar.tendsto_across (p c : ℂ) (σ : ℝ) :
    Tendsto (fun ε : ℝ => p + ((σ * ε : ℝ) : ℂ) * (Complex.I * c)) (𝓝[>] 0) (𝓝 p) := by
  have cont : Continuous fun ε : ℝ => p + ((σ * ε : ℝ) : ℂ) * (Complex.I * c) :=
    continuous_const.add ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul continuous_const)
  have lim := cont.tendsto 0
  rw [mul_zero, Complex.ofReal_zero, zero_mul, add_zero] at lim
  exact lim.mono_left nhdsWithin_le_nhds

theorem _root_.LeanKernel.Planar.eventually_ne {f : ℝ → ℂ} {a b : ℝ} {p : ℂ} (hf : Continuous f) (no : ∀ s ∈ uIcc a b, f s ≠ p) :
    ∀ᶠ w in 𝓝 p, ∀ s ∈ uIcc a b, f s ≠ w := by
  filter_upwards [(isCompact_uIcc.image hf).isClosed.isOpen_compl.mem_nhds (x := p) (by rintro ⟨s, m, e⟩; exact no s m e)]
    with w hw s m e
  exact hw ⟨s, m, e⟩

/-- The integral along a piece is the sum of those along three parts of it. -/
theorem _root_.LeanKernel.Planar.Smooth.cauchy_split {g g' : ℝ → ℂ} (sm : Smooth g g') {a b : ℝ} {w : ℂ}
    (w1 : ∀ s ∈ uIcc 0 a, g s ≠ w) (w2 : ∀ s ∈ uIcc a b, g s ≠ w) (w3 : ∀ s ∈ uIcc b 1, g s ≠ w) :
    cauchy g g' 0 1 w = cauchy g g' 0 a w + cauchy g g' a b w + cauchy g g' b 1 w := by
  have int : ∀ {a b : ℝ}, (∀ s ∈ uIcc a b, g s ≠ w) → IntervalIntegrable (fun s => g' s * (g s - w)⁻¹) volume a b :=
    fun no => ContinuousOn.intervalIntegrable (sm.cont'.continuousOn.mul
      ((sm.cont.sub continuous_const).continuousOn.inv₀ fun s m => sub_ne_zero.2 (no s m)))
  unfold cauchy
  rw [intervalIntegral.integral_add_adjacent_intervals (int w1) (int w2),
    intervalIntegral.integral_add_adjacent_intervals ((int w1).trans (int w2)) (int w3)]

/-- The winding number but for the part of the first piece from the time `a` to the time `b`, times `2 * π * I`. -/
noncomputable def _root_.LeanKernel.Planar.rest (g g' : ℕ → ℝ → ℂ) (k : ℕ) (a b : ℝ) (w : ℂ) : ℂ :=
  (∑ i ∈ Finset.range k, cauchy (g (i + 1)) (g' (i + 1)) 0 1 w) + (cauchy (g 0) (g' 0) 0 a w + cauchy (g 0) (g' 0) b 1 w)

/-- Where the curve comes to a point of its first piece at one time only, at which the derivative is not zero, there are two
points off the curve, one on each side, whose winding numbers are about `1` apart. -/
theorem _root_.LeanKernel.Planar.exists_jump_integral {g g' : ℕ → ℝ → ℂ} {k : ℕ} (sm : ∀ i < k + 1, Smooth (g i) (g' i)) {s₀ : ℝ}
    (hs : s₀ ∈ Ioo (0 : ℝ) 1) (c0 : g' 0 s₀ ≠ 0) (own : ∀ s ∈ Icc (0 : ℝ) 1, s ≠ s₀ → g 0 s ≠ g 0 s₀)
    (others : ∀ i < k, ∀ s ∈ Icc (0 : ℝ) 1, g (i + 1) s ≠ g 0 s₀) :
    ∃ x y, (∀ i < k + 1, ∀ s ∈ Icc (0 : ℝ) 1, g i s ≠ x) ∧ (∀ i < k + 1, ∀ s ∈ Icc (0 : ℝ) 1, g i s ≠ y) ∧
      ‖windingIntegral g g' (k + 1) x - windingIntegral g g' (k + 1) y - 1‖ < 1 := by
  have s0 := sm 0 k.succ_pos
  have gd : HasDerivAt (g 0) (g' 0 s₀) s₀ := (s0.deriv s₀ ⟨hs.1.le, hs.2.le⟩).hasDerivAt (Icc_mem_nhds hs.1 hs.2)
  obtain ⟨δ, δ0, δl, δr, near, near'⟩ := exists_near hs s0.cont' c0 gd
  have short := short_ne rfl c0 δ0 near
  have offL : ∀ s ∈ uIcc 0 (s₀ - δ), g 0 s ≠ g 0 s₀ := fun s m => by
    rw [uIcc_of_le δl.le] at m; exact own s ⟨m.1, by linarith [m.2, hs.2]⟩ (by linarith [m.2])
  have offR : ∀ s ∈ uIcc (s₀ + δ) 1, g 0 s ≠ g 0 s₀ := fun s m => by
    rw [uIcc_of_le δr.le] at m; exact own s ⟨by linarith [m.1, hs.1], m.2⟩ (by linarith [m.1])
  have off : ∀ i < k, ∀ s ∈ uIcc (0 : ℝ) 1, g (i + 1) s ≠ g 0 s₀ := fun i hi s m =>
    others i hi s (by rwa [uIcc_of_le zero_le_one] at m)
  have rc : ContinuousAt (rest g g' k (s₀ - δ) (s₀ + δ)) (g 0 s₀) := by
    unfold rest
    refine ContinuousAt.add (tendsto_finsetSum _ fun i hi => ?_)
      ((continuousAt_cauchy s0.cont s0.cont' offL).add (continuousAt_cauchy s0.cont s0.cont' offR))
    have hi := Finset.mem_range.1 hi
    exact continuousAt_cauchy (sm _ (Nat.succ_lt_succ hi)).cont (sm _ (Nat.succ_lt_succ hi)).cont' (off i hi)
  -- Near the point, only the short part can pass.
  have clear : ∀ᶠ w in 𝓝 (g 0 s₀), (∀ i ∈ Finset.range k, ∀ s ∈ uIcc (0 : ℝ) 1, g (i + 1) s ≠ w) ∧
      (∀ s ∈ uIcc 0 (s₀ - δ), g 0 s ≠ w) ∧ ∀ s ∈ uIcc (s₀ + δ) 1, g 0 s ≠ w := by
    refine Eventually.and ?_ ((eventually_ne s0.cont offL).and (eventually_ne s0.cont offR))
    refine (Finset.eventually_all _).2 fun i hi => ?_
    have hi := Finset.mem_range.1 hi
    exact eventually_ne (sm _ (Nat.succ_lt_succ hi)).cont (off i hi)
  have parts : ∀ w, (∀ s ∈ uIcc 0 (s₀ - δ), g 0 s ≠ w) → (∀ s ∈ uIcc (s₀ - δ) (s₀ + δ), g 0 s ≠ w) →
      (∀ s ∈ uIcc (s₀ + δ) 1, g 0 s ≠ w) → windingIntegral g g' (k + 1) w =
        (rest g g' k (s₀ - δ) (s₀ + δ) w + cauchy (g 0) (g' 0) (s₀ - δ) (s₀ + δ) w) / (2 * π * Complex.I) := by
    intro w w1 w2 w3
    rw [windingIntegral, Finset.sum_range_succ', s0.cauchy_split w1 w2 w3, rest]
    ring
  have mem : ∀ w, ((∀ i ∈ Finset.range k, ∀ s ∈ uIcc (0 : ℝ) 1, g (i + 1) s ≠ w) ∧
      (∀ s ∈ uIcc 0 (s₀ - δ), g 0 s ≠ w) ∧ ∀ s ∈ uIcc (s₀ + δ) 1, g 0 s ≠ w) → (∀ s ∈ uIcc (s₀ - δ) (s₀ + δ), g 0 s ≠ w) →
      ∀ i < k + 1, ∀ s ∈ Icc (0 : ℝ) 1, g i s ≠ w := by
    rintro w ⟨w1, w2, w3⟩ w4 (_ | i) hi s ms
    · rcases le_total s (s₀ - δ) with l | l
      · exact w2 s (by rw [uIcc_of_le δl.le]; exact ⟨ms.1, l⟩)
      · rcases le_total s (s₀ + δ) with l' | l'
        · exact w4 s (by rw [uIcc_of_le (by linarith)]; exact ⟨l, l'⟩)
        · exact w3 s (by rw [uIcc_of_le δr.le]; exact ⟨l', ms.2⟩)
    · exact w1 i (Finset.mem_range.2 (Nat.lt_of_succ_lt_succ hi)) s (by rwa [uIcc_of_le zero_le_one])
  have lim := (((rc.tendsto.comp (tendsto_across _ (g' 0 s₀) 1)).sub (rc.tendsto.comp (tendsto_across _ (g' 0 s₀) (-1)))).add
    (tendsto_jump s0.cont s0.cont' c0 δ0 rfl rfl gd near near')).div_const (2 * π * Complex.I)
  rw [sub_self, zero_add, div_self two_pi_I_ne] at lim
  obtain ⟨ε, close, ⟨a, b⟩, ε0⟩ := ((lim.eventually (ball_mem_nhds _ one_pos)).and
    ((((tendsto_across _ (g' 0 s₀) 1).eventually clear).and ((tendsto_across _ (g' 0 s₀) (-1)).eventually clear)).and
      self_mem_nhdsWithin)).exists
  have ε0 : 0 < ε := ε0
  have a4 := short (1 * ε) (by simpa using ε0.ne')
  have b4 := short (-1 * ε) (by simpa using ε0.ne')
  refine ⟨_, _, mem _ a a4, mem _ b b4, ?_⟩
  rw [dist_eq_norm] at close
  refine lt_of_eq_of_lt (congrArg norm (congrArg (· - (1 : ℂ)) ?_)) close
  rw [parts _ a.2.1 a4 a.2.2, parts _ b.2.1 b4 b.2.2]
  simp only [Function.comp_apply]
  rw [show g 0 s₀ + ((1 * ε : ℝ) : ℂ) * (Complex.I * g' 0 s₀) = g 0 s₀ + ε * (Complex.I * g' 0 s₀) by push_cast; ring,
    show g 0 s₀ + ((-1 * ε : ℝ) : ℂ) * (Complex.I * g' 0 s₀) = g 0 s₀ - ε * (Complex.I * g' 0 s₀) by push_cast; ring]
  ring

/-- There are two points off the curve whose winding numbers are `1` apart. -/
theorem exists_jump (h : ClosedCurve γ n) (d : SmoothPieces γ γ' n) :
    ∃ x ∉ track γ n, ∃ y ∉ track γ n, windingAt γ γ' n x - windingAt γ γ' n y = 1 := by
  obtain ⟨s₀, hs, c0⟩ := h.exists_moving d
  obtain ⟨own, others⟩ := h.first_ne hs
  have hs' : s₀ ∈ Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2.le⟩
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by have := h.pos; omega⟩
  obtain ⟨x, y, ox, oy, close⟩ := exists_jump_integral (g := fun i => held (γ i)) (g' := fun i => held (γ' i))
    (fun i hi => d.smooth hi) hs (by rw [held_eq _ hs']; exact fun e => c0 (toC.map_eq_zero_iff.1 e))
    (fun s m ne => by rw [held_eq _ m, held_eq _ hs']; exact fun e => own s m ne (toC.injective e))
    (fun i hi s m => by rw [held_eq _ m, held_eq _ hs']; exact fun e => others i (Nat.succ_lt_succ hi) s m (toC.injective e))
  have mem : ∀ w, (∀ i < k + 1, ∀ s ∈ Icc (0 : ℝ) 1, held (γ i) s ≠ w) → toC.symm w ∉ track γ (k + 1) := by
    intro w off m
    obtain ⟨i, hi, s, ms, e⟩ := mem_iUnion₂.1 m
    exact off i (Finset.mem_range.1 hi) s ms (by rw [held_eq _ ms, e, toC.apply_symm_apply])
  refine ⟨_, mem x ox, _, mem y oy, int_eq_of_norm_lt ?_ ⟨1, by simp⟩ ?_⟩
  · obtain ⟨m, hm⟩ := h.exists_int d (mem x ox)
    obtain ⟨m', hm'⟩ := h.exists_int d (mem y oy)
    exact ⟨m - m', by rw [hm, hm']; push_cast; ring⟩
  · rw [windingAt, windingAt, toC.apply_symm_apply, toC.apply_symm_apply]
    exact close

/-- The winding number of a simple closed curve is `1` about each point inside, or `-1` about each, and zero about the other
points off the curve. There is a point inside. -/
theorem exists_winding (h : ClosedCurve γ n) (d : SmoothPieces γ γ' n) : ∃ τ :
    ℝ, (τ = 1 ∨ τ = -1) ∧ (inside (track γ n)).Nonempty ∧
    ∀ z ∉ track γ n, (z ∈ inside (track γ n) → windingAt γ γ' n z = τ) ∧ (z ∉ inside (track γ n) → windingAt γ γ' n z = 0) := by
  have one : ∀ x ∈ inside (track γ n), ∀ y ∈ inside (track γ n), windingAt γ γ' n y = windingAt γ γ' n x := by
    intro x hx y hy
    refine h.windingAt_eq d ?_
    rw [h.component_unique (K := track γ n) rfl hx.1 hy.1 hx.2 hy.2]
    exact mem_connectedComponentIn hy.1
  obtain ⟨x, hx, y, hy, j⟩ := h.exists_jump d
  by_cases ix : x ∈ inside (track γ n)
  · have oy : y ∉ inside (track γ n) := fun iy => by rw [one x ix y iy, sub_self] at j; exact zero_ne_one j
    rw [h.windingAt_eq_zero d hy oy, sub_zero] at j
    exact ⟨1, .inl rfl, ⟨x, ix⟩, fun z hz => ⟨fun iz => by rw [one x ix z iz, j]; simp, h.windingAt_eq_zero d hz⟩⟩
  · rw [h.windingAt_eq_zero d hx ix, zero_sub] at j
    have iy : y ∈ inside (track γ n) := by
      by_contra oy
      rw [h.windingAt_eq_zero d hy oy, neg_zero] at j
      exact zero_ne_one j
    exact ⟨-1, .inr rfl, ⟨y, iy⟩, fun z hz => ⟨fun iz => by rw [one y iy z iz, ← neg_neg (windingAt γ γ' n y), j]; simp,
      h.windingAt_eq_zero d hz⟩⟩

/-! ### The area -/

/-- The curve has no area. -/
theorem _root_.LeanKernel.Planar.SmoothPieces.volume_track (d : SmoothPieces γ γ' n) : volume (track γ n) = 0 := by
  refine (measure_biUnion_null_iff (Finset.countable_toSet _)).2 fun i hi => ?_
  have hi : i < n := Finset.mem_range.1 hi
  have e : γ i '' Icc 0 1 = (fun p : ℝ × ℝ => γ i p.1) '' (Icc 0 1 ×ˢ {0}) := by
    ext z; simp
  rw [e]
  refine addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume (fun p hp => ?_) ?_
  · have k := ((d i hi).2 p.1 hp.1).differentiableWithinAt
    exact k.comp p differentiableWithinAt_fst fun q hq => hq.1
  · rw [Measure.volume_eq_prod, Measure.prod_prod]; simp

/-- The points inside a simple closed curve of continuously differentiable pieces have half the size of the integral of
`x dy - y dx` round it for their area, and that integral is not zero. -/
theorem volume_inside (h : ClosedCurve γ n) (d : SmoothPieces γ γ' n) :
    volume (inside (track γ n)) = ENNReal.ofReal (|around γ γ' n| / 2) ∧ around γ γ' n ≠ 0 := by
  obtain ⟨τ, t, ⟨x, hx⟩, val⟩ := h.exists_winding d
  have K := isCompact_track h.cont
  have op : IsOpen (inside (track γ n)) := isOpen_inside K.isClosed
  have bd : Bornology.IsBounded (inside (track γ n)) := hx.2.subset fun y hy => by
    rw [h.component_unique (K := track γ n) rfl hx.1 hy.1 hx.2 hy.2]; exact mem_connectedComponentIn hy.1
  -- A disc with the curve and the points inside in it.
  obtain ⟨R, hR⟩ : ∃ R, ∀ z ∈ inside (track γ n) ∪ track γ n, ‖toC z‖ < R := by
    have b := toC.toContinuousLinearMap.lipschitz.isBounded_image (bd.union K.isBounded)
    obtain ⟨R, hR⟩ := b.subset_ball 0
    exact ⟨R, fun z hz => mem_ball_zero_iff.1 (hR ⟨z, hz, rfl⟩)⟩
  have hg : ∀ i < n, ∀ s ∈ Icc (0 : ℝ) 1, ‖held (γ i) s‖ < R := fun i hi s hs => by
    rw [held_eq _ hs]; exact hR _ (.inr (mem_iUnion₂.2 ⟨i, Finset.mem_range.2 hi, s, hs, rfl⟩))
  -- The integral of the winding number, by the curve.
  have left : ∫ w in ball (0 : ℂ) R, windingIntegral (fun i => held (γ i)) (fun i => held (γ' i)) n w =
      (∑ i ∈ Finset.range n, ∫ s in (0 : ℝ)..1, held (γ' i) s * (π * conj (held (γ i) s))) / (2 * π * Complex.I) := by
    unfold windingIntegral
    rw [integral_div, integral_finsetSum _ fun i hi =>
      ((d.smooth (Finset.mem_range.1 hi)).integral_cauchy (hg i (Finset.mem_range.1 hi))).1]
    refine congrArg (· / _) (Finset.sum_congr rfl fun i hi => ?_)
    exact ((d.smooth (Finset.mem_range.1 hi)).integral_cauchy (hg i (Finset.mem_range.1 hi))).2
  have piece : ∀ i ∈ Finset.range n, ∃ A : ℝ, ∫ s in (0 : ℝ)..1, held (γ' i) s * (π * conj (held (γ i) s)) =
      π * A + π * ((∫ s in (0 : ℝ)..1, area2 (γ i s) (γ' i s) : ℝ) : ℂ) * Complex.I := by
    intro i hi
    have hi := Finset.mem_range.1 hi
    have c1 := (d.smooth hi).cont
    have c2 := (d.smooth hi).cont'
    refine ⟨∫ s in (0 : ℝ)..1, ((held (γ i) s).re * (held (γ' i) s).re + (held (γ i) s).im * (held (γ' i) s).im), ?_⟩
    have a : ∫ s in (0 : ℝ)..1, area2 (γ i s) (γ' i s) =
        ∫ s in (0 : ℝ)..1, ((held (γ i) s).re * (held (γ' i) s).im - (held (γ i) s).im * (held (γ' i) s).re) := by
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [uIcc_of_le zero_le_one] at hs
      simp only [held_eq _ hs, toC_apply, area2]
    rw [a, ← intervalIntegral.integral_ofReal, ← intervalIntegral.integral_ofReal, mul_assoc, ← mul_add,
      ← intervalIntegral.integral_mul_const, ← intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _), ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ => ?_
    apply Complex.ext <;> simp <;> ring
  choose! A hA using piece
  -- The same integral, by the points inside.
  have right : ∫ w in ball (0 : ℂ) R, windingIntegral (fun i => held (γ i)) (fun i => held (γ' i)) n w =
      ((volume.real (inside (track γ n)) * τ : ℝ) : ℂ) := by
    have mp := Complex.volume_preserving_equiv_real_prod.symm
    have co : ∀ z, Complex.measurableEquivRealProd.symm z = toC z := fun z => rfl
    rw [← mp.setIntegral_preimage_emb Complex.measurableEquivRealProd.symm.measurableEmbedding]
    have sub : inside (track γ n) ⊆ Complex.measurableEquivRealProd.symm ⁻¹' ball 0 R := fun z hz =>
      mem_ball_zero_iff.2 (hR z (.inl hz))
    have e : (fun z => windingIntegral (fun i => held (γ i)) (fun i => held (γ' i)) n
        (Complex.measurableEquivRealProd.symm z)) =ᵐ[volume]
        (inside (track γ n)).indicator fun _ => (τ : ℂ) := by
      have nul : ∀ᵐ z ∂volume, z ∉ track γ n := measure_eq_zero_iff_ae_notMem.1 d.volume_track
      filter_upwards [nul] with z hz
      by_cases m : z ∈ inside (track γ n)
      · rw [indicator_of_mem m]; exact (val z hz).1 m
      · rw [indicator_of_notMem m]; exact (val z hz).2 m
    rw [integral_congr_ae (ae_restrict_of_ae e), setIntegral_indicator op.measurableSet, inter_eq_right.2 sub, setIntegral_const,
      Complex.real_smul]
    push_cast; ring
  have eq : volume.real (inside (track γ n)) * τ = around γ γ' n / 2 := by
    rw [right, Finset.sum_congr rfl hA, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Complex.ofReal_sum, ← Complex.ofReal_sum, eq_div_iff two_pi_I_ne] at left
    have im := congrArg Complex.im left
    simp at im
    have : π * (volume.real (inside (track γ n)) * τ * 2 - around γ γ' n) = 0 := by unfold around; linear_combination im
    have := (mul_eq_zero.1 this).resolve_left pi_ne_zero
    linarith
  have fin : volume (inside (track γ n)) ≠ ⊤ := bd.measure_lt_top.ne
  have pos : 0 < volume.real (inside (track γ n)) := ENNReal.toReal_pos (op.measure_pos volume ⟨x, hx⟩).ne' fin
  have r : volume.real (inside (track γ n)) = |around γ γ' n| / 2 := by
    rcases t with rfl | rfl
    · rw [show around γ γ' n = 2 * volume.real (inside (track γ n)) by linarith, abs_of_pos (by linarith)]; ring
    · rw [show around γ γ' n = -(2 * volume.real (inside (track γ n))) by linarith, abs_neg, abs_of_pos (by linarith)]; ring
  refine ⟨by rw [← r, ofReal_measureReal fin], fun z => ?_⟩
  rw [r, z] at pos
  simp at pos

end ClosedCurve

end LeanKernel.Planar
