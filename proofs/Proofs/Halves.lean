import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-!
# A box cut by a half-space

In this file we compute the volume of the part of a box that lies in a half-space.

The length along one side is a difference of the positive part $(t)_+$ at the two ends. Each integral over the next
side turns that into a difference of the next function in the sequence $(t)_+$, $(t)_+^2/2$, $(t)_+^3/6$.

## Main definitions

* `Halves.along f a l h t`: the difference of `f` at the two ends of a side along which the slope is `a`.

## Main statements

* `Halves.length`: the length of the part of a side that lies in a half-line.
* `Halves.slices`: a measure computed by slices, each of known size.
* `Halves.volume_half`: the volume of the part of a box that lies in a half-space, whatever the plane's slope.

## Tags

box, half-space, volume, positive part, truncated power
-/

open MeasureTheory Set

namespace Halves

noncomputable def p1 (t : ℝ) : ℝ := max t 0
noncomputable def p2 (t : ℝ) : ℝ := max t 0 * max t 0 / 2
noncomputable def p3 (t : ℝ) : ℝ := max t 0 * max t 0 * max t 0 / 6

theorem cont1 : Continuous p1 := continuous_id.max continuous_const
theorem cont2 : Continuous p2 := (cont1.mul cont1).div_const 2
theorem cont3 : Continuous p3 := ((cont1.mul cont1).mul cont1).div_const 6

theorem deriv_of {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) (low : ∀ t < 0, f t = 0 ∧ g t = 0)
    (up : ∀ t > 0, HasDerivAt f (g t) t) (t : ℝ) : HasDerivAt f (g t) t := by
  have key : ∀ t ≠ (0 : ℝ), HasDerivAt f (g t) t := by
    intro t h
    rcases lt_or_gt_of_ne h with l | l
    · rw [(low t l).2]
      exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ((eventually_lt_nhds l).mono fun x hx => (low x hx).1)
    · exact up t l
  by_cases h : t = 0
  · subst h
    exact hasDerivAt_of_hasDerivAt_of_ne (fun y hy => key y hy) hf.continuousAt hg.continuousAt
  · exact key t h

theorem deriv2 : ∀ t, HasDerivAt p2 (p1 t) t := deriv_of cont2 cont1 (fun t h => by simp [p1, p2, max_eq_right h.le]) fun t h => by
  have e : p2 =ᶠ[nhds t] fun x => x * x / 2 := (eventually_gt_nhds h).mono fun x hx => by simp [p2, max_eq_left (le_of_lt hx)]
  have d := (((hasDerivAt_id t).mul (hasDerivAt_id t)).div_const 2).congr_of_eventuallyEq e
  convert d using 1; simp [p1, max_eq_left h.le]

theorem deriv3 : ∀ t, HasDerivAt p3 (p2 t) t := deriv_of cont3 cont2 (fun t h => by simp [p2, p3, max_eq_right h.le]) fun t h => by
  have e : p3 =ᶠ[nhds t] fun x => x * x * x / 6 := (eventually_gt_nhds h).mono fun x hx => by simp [p3, max_eq_left (le_of_lt hx)]
  have d := ((((hasDerivAt_id t).mul (hasDerivAt_id t)).mul (hasDerivAt_id t)).div_const 6).congr_of_eventuallyEq e
  convert d using 1; simp [p2, max_eq_left h.le]; ring

/-- The difference of `f` at the two ends of a side along which the slope is `a`. -/
noncomputable def along (f : ℝ → ℝ) (a l h t : ℝ) : ℝ := (f (t - a * l) - f (t - a * h)) / a

theorem along_cont {f : ℝ → ℝ} (hf : Continuous f) (a l h : ℝ) : Continuous (along f a l h) := by
  unfold along; fun_prop

theorem along_deriv {f g : ℝ → ℝ} (d : ∀ t, HasDerivAt f (g t) t) (a l h t : ℝ) : HasDerivAt (along f a l h) (along g a l h t) t := by
  have k := fun c => (d (t - c)).comp_sub_const t c
  exact ((k (a * l)).sub (k (a * h))).div_const a

/-- Integrated over a side, `g` along the slope gives the difference of its antiderivative `f` at the two ends. -/
theorem sum_along {f g : ℝ → ℝ} (d : ∀ t, HasDerivAt f (g t) t) (hg : Continuous g) {a : ℝ} (a0 : a ≠ 0) (l h t : ℝ) :
    ∫ x in l..h, g (t - a * x) = along f a l h t := by
  have k : ∀ x, HasDerivAt (fun x => -(f (t - a * x)) / a) (g (t - a * x)) x := by
    intro x
    have i : HasDerivAt (fun x => t - a * x) (-a) x := by
      simpa using ((hasDerivAt_id x).const_mul a).const_sub t
    have j := (((d (t - a * x)).comp x i).neg).div_const a
    have v : -(g (t - a * x) * -a) / a = g (t - a * x) := by field_simp
    rw [← v]; exact j
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => k x) ((hg.comp (by fun_prop)).intervalIntegrable _ _)]
  unfold along; ring

theorem along_nonneg {f g : ℝ → ℝ} (d : ∀ t, HasDerivAt f (g t) t) (hg : Continuous g) (g0 : ∀ t, 0 ≤ g t) {a : ℝ} (a0 : a ≠ 0)
    {l h : ℝ} (lh : l ≤ h) (t : ℝ) : 0 ≤ along f a l h t := by
  rw [← sum_along d hg a0]; exact intervalIntegral.integral_nonneg lh fun _ _ => g0 _

/-- The length of the part of a side that lies in a half-line. -/
theorem length {a : ℝ} (a0 : a ≠ 0) {l h : ℝ} (lh : l ≤ h) (t : ℝ) :
    volume {x | x ∈ Ioc l h ∧ a * x ≤ t} = ENNReal.ofReal (along p1 a l h t) := by
  rcases lt_or_gt_of_ne a0 with n | p
  · have e : {x | x ∈ Ioc l h ∧ a * x ≤ t} =ᵐ[volume] Ioc (max l (t / a)) h := by
      have e1 : {x | x ∈ Ioc l h ∧ a * x ≤ t} = Ioc l h ∩ Ici (t / a) := by
        ext x; simp only [mem_ofPred_eq, mem_inter_iff, mem_Ici, div_le_iff_of_neg n, mul_comm]
      have e2 : Ioc (max l (t / a)) h = Ioc l h ∩ Ioi (t / a) := by
        ext x; simp only [mem_Ioc, mem_inter_iff, mem_Ioi, max_lt_iff]; tauto
      rw [e1, e2]; exact ae_eq_set_inter (by rfl) Ioi_ae_eq_Ici.symm
    rw [measure_congr e, Real.volume_Ioc]
    obtain ⟨s, rfl⟩ : ∃ s, t = a * s := ⟨t / a, by field_simp⟩
    rw [mul_div_cancel_left₀ _ a0]
    have k : along p1 a l h (a * s) = max (h - s) 0 - max (l - s) 0 := by
      have q : ∀ x, max (a * s - a * x) 0 = -a * max (x - s) 0 := fun x => by
        rw [mul_max_of_nonneg _ _ (by linarith : (0 : ℝ) ≤ -a)]; ring_nf
      unfold along p1; rw [q, q]; field_simp; ring
    rw [k]
    rcases le_total l s with u | u <;> rcases le_total h s with v | v
    · rw [max_eq_right u, ENNReal.ofReal_of_nonpos (by linarith), max_eq_right (by linarith), max_eq_right (by linarith)]; simp
    · rw [max_eq_right u, max_eq_left (by linarith), max_eq_right (by linarith)]; simp
    · rw [max_eq_left u, max_eq_right (by linarith), max_eq_left (by linarith)]; congr 1; linarith
    · rw [max_eq_left u, max_eq_left (by linarith), max_eq_left (by linarith)]; congr 1; ring
  · have e : {x | x ∈ Ioc l h ∧ a * x ≤ t} = Ioc l (min h (t / a)) := by
      ext x; simp only [mem_ofPred_eq, mem_Ioc, le_min_iff, le_div_iff₀ p, mul_comm]; tauto
    rw [e, Real.volume_Ioc]
    obtain ⟨s, rfl⟩ : ∃ s, t = a * s := ⟨t / a, by field_simp⟩
    rw [mul_div_cancel_left₀ _ a0]
    have k : along p1 a l h (a * s) = max (s - l) 0 - max (s - h) 0 := by
      have q : ∀ x, max (a * s - a * x) 0 = a * max (s - x) 0 := fun x => by
        rw [mul_max_of_nonneg _ _ p.le]; ring_nf
      unfold along p1; rw [q, q]; field_simp
    rw [k]
    rcases le_total s h with v | v <;> rcases le_total s l with u | u
    · rw [min_eq_right v, ENNReal.ofReal_of_nonpos (by linarith), max_eq_right (by linarith), max_eq_right (by linarith)]; simp
    · rw [min_eq_right v, max_eq_left (by linarith), max_eq_right (by linarith)]; simp
    · rw [min_eq_left v, max_eq_right (by linarith), max_eq_left (by linarith)]; congr 1; linarith
    · rw [min_eq_left v, max_eq_left (by linarith), max_eq_left (by linarith)]; congr 1; ring

theorem p1_nonneg (t : ℝ) : 0 ≤ p1 t := le_max_right _ _

theorem len_nonneg {a : ℝ} (a0 : a ≠ 0) {l h : ℝ} (lh : l ≤ h) (t : ℝ) : 0 ≤ along p1 a l h t := by
  have mono : Monotone p1 := fun x y k => max_le_max_right 0 k
  unfold along
  rcases lt_or_gt_of_ne a0 with n | p
  · exact div_nonneg_of_nonpos (sub_nonpos.2 (mono (by nlinarith))) n.le
  · exact div_nonneg (sub_nonneg.2 (mono (by nlinarith))) p.le

/-- A measure computed by slices, each of known size. -/
theorem slices {α : Type*} [MeasureSpace α] [SFinite (volume : Measure α)] {S : Set (ℝ × α)} (hS : MeasurableSet S) {l h : ℝ} (lh : l ≤ h)
    {g : ℝ → ℝ} (hg : Continuous g) (g0 : ∀ x, 0 ≤ g x) (inside : ∀ x ∈ Ioc l h, volume (Prod.mk x ⁻¹' S) = ENNReal.ofReal (g x))
    (outside : ∀ x ∉ Ioc l h, Prod.mk x ⁻¹' S = ∅) : volume S = ENNReal.ofReal (∫ x in l..h, g x) := by
  rw [Measure.volume_eq_prod, Measure.prod_apply hS, intervalIntegral.integral_of_le lh,
    ofReal_integral_eq_lintegral_ofReal ((hg.integrableOn_Icc).mono_set Ioc_subset_Icc_self) (ae_of_all _ g0),
    ← lintegral_indicator measurableSet_Ioc]
  refine lintegral_congr fun x => ?_
  by_cases m : x ∈ Ioc l h
  · rw [indicator_of_mem m, inside x m]
  · rw [indicator_of_notMem m, outside x m, measure_empty]

/-- The volume of the part of a box that lies in a half-space, whatever the plane's slope. -/
theorem volume_half {a b c : ℝ} (a0 : a ≠ 0) (b0 : b ≠ 0) (c0 : c ≠ 0) {l h : Fin 3 → ℝ} (lh : ∀ i, l i ≤ h i) (t : ℝ) :
    volume {p : Fin 3 → ℝ | (∀ i, p i ∈ Ioc (l i) (h i)) ∧ a * p 0 + b * p 1 + c * p 2 ≤ t} =
      ENNReal.ofReal (along (along (along p3 c (l 2) (h 2)) b (l 1) (h 1)) a (l 0) (h 0) t) := by
  -- We integrate one coordinate after another.
  let S1 : ℝ → Set (Fin 1 → ℝ) := fun t => {p | p 0 ∈ Ioc (l 2) (h 2) ∧ c * p 0 ≤ t}
  let S2 : ℝ → Set (Fin 2 → ℝ) := fun t => {p | p 0 ∈ Ioc (l 1) (h 1) ∧ p 1 ∈ Ioc (l 2) (h 2) ∧ b * p 0 + c * p 1 ≤ t}
  have v1 : ∀ t, volume (S1 t) = ENNReal.ofReal (along p1 c (l 2) (h 2) t) := by
    intro t
    rw [← length c0 (lh 2)]
    have m := (volume_preserving_funUnique (Fin 1) ℝ).measure_preimage_equiv {x | x ∈ Ioc (l 2) (h 2) ∧ c * x ≤ t}
    rw [← m]; rfl
  have v2 : ∀ t, volume (S2 t) = ENNReal.ofReal (along (along p2 c (l 2) (h 2)) b (l 1) (h 1) t) := by
    intro t
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 2 => ℝ) 0
    have m := (volume_preserving_piFinSuccAbove (fun _ : Fin 2 => ℝ) 0).measure_preimage_equiv
      {q : ℝ × (Fin 1 → ℝ) | q.1 ∈ Ioc (l 1) (h 1) ∧ q.2 ∈ S1 (t - b * q.1)}
    have s : S2 t = e ⁻¹' {q : ℝ × (Fin 1 → ℝ) | q.1 ∈ Ioc (l 1) (h 1) ∧ q.2 ∈ S1 (t - b * q.1)} := by
      ext p
      change _ ↔ p 0 ∈ _ ∧ (p 1 ∈ _ ∧ c * p 1 ≤ t - b * p 0)
      simp only [S2, mem_ofPred_eq, le_sub_iff_add_le']
    rw [s, m, slices (g := fun x => along p1 c (l 2) (h 2) (t - b * x)) _ (lh 1) ((along_cont cont1 ..).comp (by fun_prop))
      (fun x => len_nonneg c0 (lh 2) _), sum_along (along_deriv deriv2 c _ _) (along_cont cont1 ..) b0]
    · intro x hx
      rw [← v1]; congr 1; ext q; exact ⟨And.right, fun m => ⟨hx, m⟩⟩
    · intro x hx; exact eq_empty_of_forall_notMem fun q m => hx m.1
    · simp only [S1, mem_ofPred_eq]; measurability
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0
  have m := (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).measure_preimage_equiv
    {q : ℝ × (Fin 2 → ℝ) | q.1 ∈ Ioc (l 0) (h 0) ∧ q.2 ∈ S2 (t - a * q.1)}
  have s : {p : Fin 3 → ℝ | (∀ i, p i ∈ Ioc (l i) (h i)) ∧ a * p 0 + b * p 1 + c * p 2 ≤ t} =
      e ⁻¹' {q : ℝ × (Fin 2 → ℝ) | q.1 ∈ Ioc (l 0) (h 0) ∧ q.2 ∈ S2 (t - a * q.1)} := by
    ext p
    change _ ↔ p 0 ∈ _ ∧ (p 1 ∈ _ ∧ p 2 ∈ _ ∧ b * p 1 + c * p 2 ≤ t - a * p 0)
    rw [le_sub_iff_add_le']
    simp only [mem_ofPred_eq, Fin.forall_fin_succ, ← add_assoc]
    simp; tauto
  rw [s, m, slices (g := fun x => along (along p2 c (l 2) (h 2)) b (l 1) (h 1) (t - a * x)) _ (lh 0)
      ((along_cont (along_cont cont2 ..) ..).comp (by fun_prop))
      (fun x => along_nonneg (along_deriv deriv2 c _ _) (along_cont cont1 ..) (fun _ => len_nonneg c0 (lh 2) _) b0 (lh 1) _),
    sum_along (along_deriv (along_deriv deriv3 c _ _) b _ _) (along_cont (along_cont cont2 ..) ..) a0]
  · intro x hx
    rw [← v2]; congr 1; ext q; exact ⟨And.right, fun m => ⟨hx, m⟩⟩
  · intro x hx; exact eq_empty_of_forall_notMem fun q m => hx m.1
  · simp only [S2, mem_ofPred_eq]; measurability

end Halves
