import Proofs.LoftTraced
import Proofs.Spline

/-!
# The volume of a loft with a smooth skin

In this file we prove the statements of `Proofs.LoftSmooth`. The kernel makes the weights of the outlines by an algorithm for the
natural cubic spline, and checks what it has made (`Loft.isNatural`). What it checks says that the weights are the natural splines
through ones and zeros. So the points of a cross-section are those of the natural splines through the points of the outlines, and
the rest is as for a straight skin.

## Main statements

* `LeanKernel.Loft.Made.weight_spline`: the weights are natural splines.
* `LeanKernel.Loft.Made.stacked_eq`: what the kernel's cross-sections enclose is the solid of the statements.
* `LeanKernel.Spec.smoothBetween_holds`: closed curves trace the outlines, and the volume of the solid between them lies between
the kernel's two numbers.
* `LeanKernel.Spec.smoothTwo_holds`: through two outlines the solid is the one with a straight skin.
* `LeanKernel.Loft.smooth_shown`: the volume by the number that is written with its ±.

## Tags

loft, natural cubic spline, volume, enclosure
-/

open Set MeasureTheory

namespace LeanKernel

namespace Loft

open Planar
open NaturalSpline (cub cub₁ cub₂)

variable {t : Loft} {c : ℕ → ℕ → Piece}

/-- The weight of the outline `i` is the natural spline that is one at its height and zero at those of the others. -/
theorem Made.weight_spline (m : Made t) (nat : isNatural t.heights t.weights = true) {i : ℕ} (hi : i < t.heights.size) :
    ∃ g, NaturalSpline t.heights.size (fun k => (t.heights[k]! : ℝ)) (fun k => if i = k then (1 : ℝ) else 0) g ∧
      ∀ k, k + 1 < t.heights.size → ∀ u ∈ Icc (0 : ℝ) 1,
        g ((1 - u) * (t.heights[k]! : ℝ) + u * (t.heights[k + 1]! : ℝ)) = ((t.weights[k]!)[i]!).at_ u := by
  obtain ⟨sz, all⟩ := isNatural_spec nat
  have two := m.two
  have rise : ∀ k, k + 1 < t.heights.size → (t.heights[k]! : ℝ) < t.heights[k + 1]! := fun k hk => by exact_mod_cast m.rise k hk
  have pos : ∀ k, k + 1 < t.heights.size → (0 : ℝ) < t.heights[k + 1]! - t.heights[k]! := fun k hk => sub_pos.2 (rise k hk)
  -- What is checked, in real numbers.
  have h0 : ∀ k, k + 1 < t.heights.size → ((((t.weights[k]!)[i]!)[0]! : ℚ) : ℝ) = if i = k then 1 else 0 := fun k hk => by
    rw [((all k (by omega)).2 i hi).1]; split_ifs <;> simp
  have h1 : ∀ k, k + 1 < t.heights.size → ((((t.weights[k]!)[i]!)[0]! : ℚ) : ℝ) + (((t.weights[k]!)[i]!)[1]! : ℚ) +
      (((t.weights[k]!)[i]!)[2]! : ℚ) + (((t.weights[k]!)[i]!)[3]! : ℚ) = if i = k + 1 then 1 else 0 := fun k hk => by
    have := congrArg (Rat.cast : ℚ → ℝ) ((all k (by omega)).2 i hi).2.1
    push_cast at this
    rw [this]; split_ifs <;> simp
  have h2 : ((((t.weights[0]!)[i]!)[2]! : ℚ) : ℝ) = 0 := by
    exact_mod_cast ((all 0 (by omega)).2 i hi).2.2.1 rfl
  have h3 : ((((t.weights[t.heights.size - 2]!)[i]!)[2]! : ℚ) : ℝ) + 3 * (((t.weights[t.heights.size - 2]!)[i]!)[3]! : ℚ) =
      0 := by
    exact_mod_cast ((all (t.heights.size - 2) (by omega)).2 i hi).2.2.2.1 (by omega)
  have h4 : ∀ k, k + 2 < t.heights.size → ((((t.weights[k]!)[i]!)[1]! : ℚ) + 2 * (((t.weights[k]!)[i]!)[2]! : ℚ) +
      3 * (((t.weights[k]!)[i]!)[3]! : ℚ) : ℝ) * (t.heights[k + 2]! - t.heights[k + 1]!) =
        (((t.weights[k + 1]!)[i]!)[1]! : ℚ) * (t.heights[k + 1]! - t.heights[k]!) := fun k hk => by
    exact_mod_cast (((all k (by omega)).2 i hi).2.2.2.2 (by omega)).1
  have h5 : ∀ k, k + 2 < t.heights.size → ((((t.weights[k]!)[i]!)[2]! : ℚ) + 3 * (((t.weights[k]!)[i]!)[3]! : ℚ) : ℝ) *
      (t.heights[k + 2]! - t.heights[k + 1]!) ^ 2 =
        (((t.weights[k + 1]!)[i]!)[2]! : ℚ) * (t.heights[k + 1]! - t.heights[k]!) ^ 2 := fun k hk => by
    exact_mod_cast (((all k (by omega)).2 i hi).2.2.2.2 (by omega)).2
  have e : t.heights.size - 2 + 1 = t.heights.size - 1 := by omega
  obtain ⟨g, hg, on⟩ := NaturalSpline.of_cubics (n := t.heights.size) (z := fun k => (t.heights[k]! : ℝ))
    (y := fun k => if i = k then (1 : ℝ) else 0)
    (α := fun k => (((t.weights[k]!)[i]!)[0]! : ℚ))
      (β := fun k => (((t.weights[k]!)[i]!)[1]! : ℚ) / (t.heights[k + 1]! - t.heights[k]!))
    (γ := fun k => (((t.weights[k]!)[i]!)[2]! : ℚ) / (t.heights[k + 1]! - t.heights[k]!) ^ 2)
    (δ := fun k => (((t.weights[k]!)[i]!)[3]! : ℚ) / (t.heights[k + 1]! - t.heights[k]!) ^ 3) rise
    (fun k hk => by
      have p := (pos k (by omega)).ne'
      rw [h0 (k + 1) hk, ← h1 k (by omega)]
      simp only [cub]; field_simp)
    (fun k hk => by
      have p := (pos k (by omega)).ne'; have q := (pos (k + 1) hk).ne'
      have := h4 k hk
      simp only [cub₁, show k + 1 + 1 = k + 2 from rfl] at q ⊢
      field_simp
      linear_combination -this)
    (fun k hk => by
      have p := (pos k (by omega)).ne'; have q := (pos (k + 1) hk).ne'
      have := h5 k hk
      simp only [cub₂, show k + 1 + 1 = k + 2 from rfl] at q ⊢
      field_simp
      linear_combination -2 * this)
    two (by simp [h2])
    (by
      have p := (pos (t.heights.size - 2) (by omega)).ne'
      rw [e] at p
      simp only [cub₂, e]
      field_simp
      linear_combination 2 * h3)
    (fun k hk => (h0 k hk).symm)
    (by
      have p := (pos (t.heights.size - 2) (by omega)).ne'
      have := h1 (t.heights.size - 2) (by omega)
      rw [e] at p this
      simp only [cub, e]
      rw [← this]
      field_simp)
  refine ⟨g, hg, fun k hk u hu => ?_⟩
  have p := pos k hk
  rw [on k hk _ ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩]
  have q := p.ne'
  rw [show (1 - u) * (t.heights[k]! : ℝ) + u * t.heights[k + 1]! - t.heights[k]! = u *
    (t.heights[k + 1]! - t.heights[k]!) by ring]
  simp only [cub, Cubic.at_]
  field_simp

/-- The points of a cross-section are those of the natural splines through equal places of the outlines. -/
theorem Made.track_sect (m : Made t) (nat : isNatural t.heights t.weights = true) (c : ℕ → ℕ → Piece) {k : ℕ}
    (hk : k + 1 < t.heights.size) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (n : ℕ) :
    track (sect t c k u) n = smoothCurveAt n t.heights.size (fun i => (t.heights[i]! : ℝ)) c
      ((1 - u) * (t.heights[k]! : ℝ) + u * (t.heights[k + 1]! : ℝ)) := by
  have two := m.two
  have rise : ∀ k, k + 1 < t.heights.size → (t.heights[k]! : ℝ) < t.heights[k + 1]! := fun k hk => by exact_mod_cast m.rise k hk
  have w : ∀ i, ∃ g : ℝ → ℝ, i < t.heights.size →
      NaturalSpline t.heights.size (fun k => (t.heights[k]! : ℝ)) (fun k => if i = k then (1 : ℝ) else 0) g ∧
        ∀ k, k + 1 < t.heights.size → ∀ u ∈ Icc (0 : ℝ) 1,
          g ((1 - u) * (t.heights[k]! : ℝ) + u * (t.heights[k + 1]! : ℝ)) = ((t.weights[k]!)[i]!).at_ u := fun i => by
    by_cases hi : i < t.heights.size
    · obtain ⟨g, hg⟩ := m.weight_spline nat hi; exact ⟨g, fun _ => hg⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose g hg using w
  have path := fun j s => NaturalSpline.sum (rising_lt two rise) (fun i hi => (hg i hi).1) fun i => (c i j).at_ s
  have at_ : ∀ j s, sect t c k u j s = ∑ i ∈ Finset.range t.heights.size,
      g i ((1 - u) * (t.heights[k]! : ℝ) + u * (t.heights[k + 1]! : ℝ)) • (c i j).at_ s := fun j s => by
    simp only [sect, fig, m.rows k (by have := m.layers; omega)]
    exact Finset.sum_congr rfl fun i hi => by rw [(hg i (Finset.mem_range.1 hi)).2 k hk u hu]
  have inside : (1 - u) * (t.heights[k]! : ℝ) + u * (t.heights[k + 1]! : ℝ) ∈
      Icc (t.heights[0]! : ℝ) (t.heights[t.heights.size - 1]! : ℝ) := by
    have a := rising_mono rise (Nat.zero_le k) (by omega)
    have b := rising_mono rise (show k + 1 ≤ t.heights.size - 1 by omega) (by omega)
    have r := rise k hk
    constructor <;> nlinarith [hu.1, hu.2]
  ext x
  simp only [track, mem_iUnion, Finset.mem_range, mem_image, exists_prop, smoothCurveAt, mem_ofPred_eq]
  constructor
  · rintro ⟨j, hj, s, hs, rfl⟩
    exact ⟨j, hj, s, hs, _, path j s, at_ j s⟩
  · rintro ⟨j, hj, s, hs, f, hf, rfl⟩
    exact ⟨j, hj, s, hs, (at_ j s).trans ((path j s).eqOn two rise hf inside)⟩

/-- What the kernel's cross-sections enclose is the solid of the statements. -/
theorem Made.stacked_eq (m : Made t) (nat : isNatural t.heights t.weights = true) (c : ℕ → ℕ → Piece) :
    t.stacked c = t.smoothBody c := by
  have two := m.two
  have rise : ∀ k, k + 1 < t.heights.size → (t.heights[k]! : ℝ) < t.heights[k + 1]! := fun k hk => by exact_mod_cast m.rise k hk
  ext x
  constructor
  · rintro ⟨k, hk, u, hu, hz, hx⟩
    rw [m.track_sect nat c hk hu] at hx
    refine ⟨?_, by rw [hz]; exact hx⟩
    have a := rising_mono rise (Nat.zero_le k) (by omega)
    have b := rising_mono rise (show k + 1 ≤ t.heights.size - 1 by omega) (by omega)
    have r := rise k hk
    rw [hz]
    constructor <;> nlinarith [hu.1, hu.2]
  · rintro ⟨h, hx⟩
    obtain ⟨k, hk, a, b⟩ := exists_layer (z := fun k => (t.heights[k]! : ℝ)) two h
    have p := sub_pos.2 (rise k hk)
    have hu : (x 2 - t.heights[k]!) / (t.heights[k + 1]! - t.heights[k]!) ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (sub_nonneg.2 a) p.le, (div_le_one p).2 (sub_le_sub_right b _)⟩
    have hz : x 2 = (1 - (x 2 - t.heights[k]!) / (t.heights[k + 1]! - t.heights[k]!)) * (t.heights[k]! : ℝ) +
        (x 2 - t.heights[k]!) / (t.heights[k + 1]! - t.heights[k]!) * (t.heights[k + 1]! : ℝ) := by
      have := p.ne'
      field_simp; ring
    refine ⟨k, hk, _, hu, hz, ?_⟩
    rw [m.track_sect nat c hk hu, ← hz]
    exact hx

end Loft

namespace Spec

open Loft

/-- The volume of a loft with a smooth skin, free at both ends, through untilted outlines is finite and lies between the kernel's
two numbers, for all closed outlines of lines and arcs that its enclosures hold. -/
theorem smoothVolume_holds : smoothVolume := fun _ _ _ h c fits =>
  let ⟨m, _, nat, _⟩ := Loft.from_steps h.flat h.made
  m.stacked_eq (nat rfl) c ▸ m.within fits

theorem smoothFits_holds : smoothFits := fun _ _ _ h => Given.fits ⟨h.flat, h.fit, h.made⟩

/-- For outlines of lines and arcs as they are given there are closed curves that trace them, and the volume of the solid between
these with a smooth skin, free at both ends, lies between the kernel's two numbers. -/
theorem smoothBetween_holds : smoothBetween := fun l matching t h =>
  let ⟨z, c, h1, h2⟩ := smoothFits_holds l matching t h
  ⟨z, c, h1, h2, smoothVolume_holds l matching t h c h1⟩

/-- Through two outlines, one above the other, the solid is the one with a straight skin. -/
theorem smoothTwo_holds : smoothTwo := by
  intro t c two lt
  have lt : (t.heights[0]! : ℝ) < t.heights[1]! := by exact_mod_cast lt
  have p := sub_pos.2 lt
  have rise : ∀ k : ℕ, k + 1 < 2 → (t.heights[k]! : ℝ) < t.heights[k + 1]! := fun k hk => by
    obtain rfl : k = 0 := by omega
    exact lt
  -- The path is the line between the two points.
  have line : ∀ q : ℕ → ℝ × ℝ, NaturalSpline 2 (fun k => (t.heights[k]! : ℝ)) q fun x =>
      q 0 + ((x - t.heights[0]!) / (t.heights[1]! - t.heights[0]!)) • (q 1 - q 0) := fun q => by
    refine NaturalSpline.of_derivs (g₁ := fun _ => (1 / (t.heights[1]! - t.heights[0]! : ℝ)) • (q 1 - q 0)) (g₂ := fun _ => 0) lt
      (fun i hi => ?_) (fun k hk => ?_) (fun x _ => ?_) (fun x _ => hasDerivWithinAt_const _ _ _) continuousOn_const rfl rfl
    · rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
      · simp
      · rw [div_self p.ne', one_smul, add_sub_cancel]
    · refine ⟨q 0 - (t.heights[0]! / (t.heights[1]! - t.heights[0]!) : ℝ) • (q 1 - q 0),
        (1 / (t.heights[1]! - t.heights[0]!) : ℝ) • (q 1 - q 0), 0, 0, fun x _ => ?_⟩
      rw [sub_div, div_eq_mul_one_div x]
      module
    · exact ((((hasDerivAt_id' x).sub_const _).div_const _).smul_const _).const_add _ |>.hasDerivWithinAt
  have curve : ∀ u : ℝ, u ∈ Icc (0 : ℝ) 1 → smoothCurveAt t.around 2 (fun k => (t.heights[k]! : ℝ)) c
      (((1 : ℝ) - u) * (t.heights[0]! : ℝ) + u * (t.heights[1]! : ℝ)) = curveAt t.around (c 0) (c 1) u := fun u hu => by
    have inside : ((1 : ℝ) - u) * (t.heights[0]! : ℝ) + u * (t.heights[1]! : ℝ) ∈ Icc (t.heights[0]! : ℝ)
        (t.heights[1]! : ℝ) := by
      have a := mul_nonneg hu.1 p.le; have b := mul_nonneg (sub_nonneg.2 hu.2) p.le
      constructor <;> nlinarith
    have val : ∀ q : ℕ → ℝ × ℝ, q 0 + (((1 - u) * (t.heights[0]! : ℝ) + u * t.heights[1]! - t.heights[0]!) /
        (t.heights[1]! - t.heights[0]!)) • (q 1 - q 0) = (1 - u) • q 0 + u • q 1 := fun q => by
      rw [show ((1 - u) * (t.heights[0]! : ℝ) + u * t.heights[1]! - t.heights[0]!) / (t.heights[1]! - t.heights[0]!) = u by
        have := p.ne'
        field_simp; ring]
      module
    ext x
    refine exists_congr fun j => and_congr_right fun _ => exists_congr fun s => and_congr_right fun _ => ?_
    constructor
    · rintro ⟨g, hg, rfl⟩
      exact (hg.eqOn le_rfl rise (line _) inside).trans (val fun i => (c i j).at_ s)
    · rintro rfl
      exact ⟨_, line _, (val fun i => (c i j).at_ s).symm⟩
  ext x
  simp only [smoothBody, body, two, mem_ofPred_eq]
  constructor
  · rintro ⟨h, hx⟩
    have hu : (x 2 - t.heights[0]!) / (t.heights[1]! - t.heights[0]!) ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (sub_nonneg.2 h.1) p.le, (div_le_one p).2 (sub_le_sub_right h.2 _)⟩
    have hz : x 2 = ((1 : ℝ) - (x 2 - t.heights[0]!) / (t.heights[1]! - t.heights[0]!)) * (t.heights[0]! : ℝ) +
        (x 2 - t.heights[0]!) / (t.heights[1]! - t.heights[0]!) * (t.heights[1]! : ℝ) := by
      have := p.ne'
      field_simp; ring
    refine ⟨0, by omega, _, hu, hz, ?_⟩
    rw [← curve _ hu, ← hz]
    exact hx
  · rintro ⟨k, hk, u, hu, hz, hx⟩
    obtain rfl : k = 0 := by omega
    rw [zero_add] at hz hx
    rw [← curve u hu, ← hz] at hx
    refine ⟨?_, hx⟩
    change x 2 ∈ Icc (t.heights[0]! : ℝ) (t.heights[1]! : ℝ)
    rw [hz]
    have a := mul_nonneg hu.1 p.le; have b := mul_nonneg (sub_nonneg.2 hu.2) p.le
    constructor <;> linarith

end Spec

namespace Loft

/-- A loft with a smooth skin, free at both ends, through untilted outlines of lines and arcs: closed curves trace the outlines as
they are given, and the volume of the solid between them is finite and no further from the number that is written than what is
written after the ±. -/
theorem smooth_shown {l : List Outline} {matching : Matching} {t : Loft} (h : Spec.Smooth l matching t) :
    ∃ c, t.Fits c ∧ Traces t.around c l ∧ MeasureTheory.volume (t.smoothBody c) ≠ ⊤ ∧
      |MeasureTheory.volume.real (t.smoothBody c) - (t.bounds.shown.1 * Tight.Answer.place t.bounds.shown.2.2 : ℚ)| ≤
        (t.bounds.shown.2.1 * Tight.Answer.place t.bounds.shown.2.2 : ℚ) :=
  let ⟨_, c, h1, h2, h3⟩ := Spec.smoothBetween_holds l matching t h
  ⟨c, h1, h2, h3.1, h3.shown⟩

end Loft

end LeanKernel
