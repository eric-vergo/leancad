import Proofs.LoftTraced
import Proofs.Spline

/-!
# The volume of a loft with a smooth skin

In this file we prove the statements of `Proofs.LoftSmooth` and `Proofs.LoftHeld`, for ends that are free or upright. The kernel
makes the weights of the outlines by an algorithm for cubic splines, and checks what it has made (`Loft.isSpline`). What it
checks says that the weights are the splines through ones and zeros. So the points of a cross-section are those of the paths
through the points of the outlines, and the rest is as for a straight skin.

## Main statements

* `LeanKernel.Loft.SplineAt.weight`: the weights are splines.
* `LeanKernel.Loft.Made.stacked_eq`: what the kernel's cross-sections enclose is the solid of the statements.
* `LeanKernel.Spec.heldBetween_holds`: closed curves trace the outlines, and the volume of the solid between them lies between the
  kernel's two numbers. `LeanKernel.Spec.smoothBetween_holds` is this for free ends.
* `LeanKernel.Spec.smoothTwo_holds`: through two outlines with free ends the solid is the one with a straight skin.

## Tags

loft, cubic spline, volume, enclosure
-/

open Set MeasureTheory

namespace LeanKernel

namespace Loft

open Planar
open EndSpline (cub cub₁ cub₂)

section Weights

variable {q : Array ℚ} {low high : Option ℚ} {h : Array ℚ} {w : Array (Array Cubic)} {a b : ℕ} {z : ℕ → ℝ}

local notation "K" => knot q.size z (low.map (↑)) (high.map (↑))

theorem SplineAt.knot_eq (x : SplineAt q low high h w a b) (hz : ∀ i < q.size, z i = (q[i]! : ℝ)) {i : ℕ} (hi : i < q.size) :
    (h[a + i]! : ℝ) = K i := by
  have e1 : ((low.map (↑) : Option ℝ).getD 0) = ((low.getD 0 : ℚ) : ℝ) := by cases low <;> simp
  have e2 : ((high.map (↑) : Option ℝ).getD 0) = ((high.getD 0 : ℚ) : ℝ) := by cases high <;> simp
  rw [x.knots i hi, knot, hz i hi, e1, e2]
  push_cast
  split_ifs <;> simp

theorem SplineAt.rise' (x : SplineAt q low high h w a b) : ∀ k, k + 1 < h.size → (h[k]! : ℝ) < h[k + 1]! := fun k hk => by
  exact_mod_cast x.rise k (by have := x.layers; omega)

theorem SplineAt.rise_knot (x : SplineAt q low high h w a b) (hz : ∀ i < q.size, z i = (q[i]! : ℝ)) :
    ∀ k, k + 1 < q.size → K k < K (k + 1) := fun k hk => by
  rw [← x.knot_eq hz (by omega), ← x.knot_eq hz hk]
  exact x.rise' (a + k) (by have := x.size; omega)

/-- No height for which the skin is held is negative. -/
theorem SplineAt.nonneg (x : SplineAt q low high h w a b) (two : 2 ≤ q.size) (hz : ∀ i < q.size, z i = (q[i]! : ℝ)) :
    (∀ r ∈ (low.map (↑) : Option ℝ), 0 ≤ r) ∧ ∀ r ∈ (high.map (↑) : Option ℝ), 0 ≤ r := by
  have sz := x.size
  constructor
  · intro r hr
    have e : (low.map (↑) : Option ℝ).getD 0 = r := by rw [Option.mem_def.1 hr]; rfl
    have h1 := rising_mono x.rise' (Nat.zero_le a) (by omega)
    have h2 := x.knot_eq hz (i := 0) (by omega)
    rw [knot_first two, e, add_zero] at h2
    rw [h2, x.first, hz 0 (by omega)] at h1
    linarith
  · intro r hr
    have e : (high.map (↑) : Option ℝ).getD 0 = r := by rw [Option.mem_def.1 hr]; rfl
    have h1 := rising_mono x.rise' (show a + (q.size - 1) ≤ q.size + a + b - 1 by omega) (by omega)
    have h2 := x.knot_eq hz (i := q.size - 1) (by omega)
    rw [knot_last two, e] at h2
    rw [h2, x.last, hz _ (by omega)] at h1
    linarith

/-- Between the heights at which the cubics meet, the weight of the outline `i` is the spline that is one at its own and zero at
the others. -/
theorem SplineAt.weight (x : SplineAt q low high h w a b) (two : 2 ≤ q.size) (hz : ∀ i < q.size, z i = (q[i]! : ℝ)) {i : ℕ}
    (hi : i < q.size) :
    ∃ g, EndSpline q.size K (fun k => if i = k then (1 : ℝ) else 0) low.isSome high.isSome g ∧
      ∀ k, k + 1 < q.size → ∀ u ∈ Icc (0 : ℝ) 1,
        g ((1 - u) * (h[a + k]! : ℝ) + u * (h[a + k + 1]! : ℝ)) = ((w[a + k]!)[i]!).at_ u := by
  have sz := x.size; have ly := x.layers
  have rise : ∀ k : ℕ, k + 1 < q.size → (h[a + k]! : ℝ) < h[a + k + 1]! := fun k hk => x.rise' (a + k) (by omega)
  have pos : ∀ k : ℕ, k + 1 < q.size → (0 : ℝ) < h[a + k + 1]! - h[a + k]! := fun k hk => sub_pos.2 (rise k hk)
  -- What is checked, in real numbers.
  have h0 : ∀ k : ℕ, k + 1 < q.size → ((((w[a + k]!)[i]!)[0]! : ℚ) : ℝ) = if i = k then 1 else 0 := fun k hk => by
    rw [x.below (a + k) (by omega) i hi, show min (a + k - a) (q.size - 1) = k by omega]; split_ifs <;> simp
  have h1 : ∀ k : ℕ, k + 1 < q.size → ((((w[a + k]!)[i]!)[0]! : ℚ) : ℝ) + (((w[a + k]!)[i]!)[1]! : ℚ) +
      (((w[a + k]!)[i]!)[2]! : ℚ) + (((w[a + k]!)[i]!)[3]! : ℚ) = if i = k + 1 then 1 else 0 := fun k hk => by
    have := congrArg (Rat.cast : ℚ → ℝ) (x.above (a + k) (by omega) i hi)
    rw [show min (a + k + 1 - a) (q.size - 1) = k + 1 by omega] at this
    push_cast at this
    rw [this]; split_ifs <;> simp
  have h2 := x.start (by omega) i hi
  have h3 := x.stop (a + (q.size - 2)) (by omega) (by omega) i hi
  have h4 : ∀ k : ℕ, k + 2 < q.size → ((((w[a + k]!)[i]!)[1]! : ℚ) + 2 * (((w[a + k]!)[i]!)[2]! : ℚ) +
      3 * (((w[a + k]!)[i]!)[3]! : ℚ) : ℝ) * (h[a + k + 2]! - h[a + k + 1]!) =
        (((w[a + k + 1]!)[i]!)[1]! : ℚ) * (h[a + k + 1]! - h[a + k]!) := fun k hk => by
    exact_mod_cast (x.joins (a + k) (by omega) (by omega) (by omega) i hi).1
  have h5 : ∀ k : ℕ, k + 2 < q.size → ((((w[a + k]!)[i]!)[2]! : ℚ) + 3 * (((w[a + k]!)[i]!)[3]! : ℚ) : ℝ) *
      (h[a + k + 2]! - h[a + k + 1]!) ^ 2 =
        (((w[a + k + 1]!)[i]!)[2]! : ℚ) * (h[a + k + 1]! - h[a + k]!) ^ 2 := fun k hk => by
    exact_mod_cast (x.joins (a + k) (by omega) (by omega) (by omega) i hi).2
  have e : a + (q.size - 2) + 1 = a + (q.size - 1) := by omega
  have pl := (pos (q.size - 2) (by omega)).ne'
  rw [e] at pl
  obtain ⟨g, hg, on⟩ := EndSpline.of_cubics (lo := low.isSome) (hi := high.isSome) (n := q.size) (z := fun k => (h[a + k]! : ℝ))
    (y := fun k => if i = k then (1 : ℝ) else 0)
    (α := fun k => (((w[a + k]!)[i]!)[0]! : ℚ)) (β := fun k => (((w[a + k]!)[i]!)[1]! : ℚ) / (h[a + k + 1]! - h[a + k]!))
    (γ := fun k => (((w[a + k]!)[i]!)[2]! : ℚ) / (h[a + k + 1]! - h[a + k]!) ^ 2)
    (δ := fun k => (((w[a + k]!)[i]!)[3]! : ℚ) / (h[a + k + 1]! - h[a + k]!) ^ 3) rise
    (fun k hk => by
      have p := (pos k (by omega)).ne'
      have := h0 (k + 1) hk
      have := h1 k (by omega)
      simp only [← add_assoc] at *
      simp only [cub]; field_simp; linarith)
    (fun k hk => by
      have p := (pos k (by omega)).ne'; have p' := (pos (k + 1) hk).ne'
      have := h4 k hk
      simp only [← add_assoc, show ∀ m, m + 1 + 1 = m + 2 from fun _ => rfl] at *
      simp only [cub₁]
      field_simp
      linear_combination -this)
    (fun k hk => by
      have p := (pos k (by omega)).ne'; have p' := (pos (k + 1) hk).ne'
      have := h5 k hk
      simp only [← add_assoc, show ∀ m, m + 1 + 1 = m + 2 from fun _ => rfl] at *
      simp only [cub₂]
      field_simp
      linear_combination -2 * this)
    two
    (by
      cases low with
      | none =>
        have : ((((w[a]!)[i]!)[2]! : ℚ) : ℝ) = 0 := by exact_mod_cast h2
        simp [this]
      | some r =>
        have : ((((w[a]!)[i]!)[1]! : ℚ) : ℝ) = 0 := by exact_mod_cast h2
        simp [this])
    (by
      cases high with
      | none =>
        have : ((((w[a + (q.size - 2)]!)[i]!)[2]! : ℚ) : ℝ) + 3 * (((w[a + (q.size - 2)]!)[i]!)[3]! : ℚ) = 0 := by
          exact_mod_cast h3
        simp only [Option.isSome_none, Bool.false_eq_true, ite_false, cub₂, e]
        field_simp
        linear_combination 2 * this
      | some r =>
        have : ((((w[a + (q.size - 2)]!)[i]!)[1]! : ℚ) : ℝ) + 2 * (((w[a + (q.size - 2)]!)[i]!)[2]! : ℚ) +
            3 * (((w[a + (q.size - 2)]!)[i]!)[3]! : ℚ) = 0 := by exact_mod_cast h3
        simp only [Option.isSome_some, ite_true, cub₁, e]
        field_simp
        linear_combination this)
    (fun k hk => (h0 k hk).symm)
    (by
      have := h1 (q.size - 2) (by omega)
      rw [show q.size - 2 + 1 = q.size - 1 by omega] at this
      simp only [cub, e]
      rw [← this]
      field_simp)
  refine ⟨g, hg.heights two fun k hk => x.knot_eq hz hk, fun k hk u hu => ?_⟩
  have p := pos k hk
  have p1 := mul_nonneg hu.1 p.le; have p2 := mul_nonneg (sub_nonneg.2 hu.2) p.le
  rw [on k hk _ ⟨by linarith, by rw [← add_assoc]; linarith⟩]
  have p' := p.ne'
  rw [show (1 - u) * (h[a + k]! : ℝ) + u * h[a + k + 1]! - h[a + k]! = u * (h[a + k + 1]! - h[a + k]!) by ring]
  simp only [cub, Cubic.at_]
  field_simp

/-- Where the weights are zero but for one, the sum is one point. -/
theorem sum_own {n o : ℕ} (ho : o < n) {f : ℕ → ℝ} (hf : ∀ i < n, f i = if i = o then 1 else 0) (p : ℕ → ℝ × ℝ) :
    ∑ i ∈ Finset.range n, f i • p i = p o := by
  rw [Finset.sum_eq_single o]
  · rw [hf o ho, ite_eq_left rfl, one_smul]
  · intro i hi e; rw [hf i (Finset.mem_range.1 hi), ite_eq_right e, zero_smul]
  · intro e; exact absurd (Finset.mem_range.2 ho) e

/-- In each layer the sum of points with the weights there is the path through these points. -/
theorem SplineAt.path (x : SplineAt q low high h w a b) (two : 2 ≤ q.size) (hz : ∀ i < q.size, z i = (q[i]! : ℝ))
    (p : ℕ → ℝ × ℝ) :
    ∃ g, HeldSpline q.size z p (low.map (↑)) (high.map (↑)) g ∧ ∀ k, k + 1 < h.size → ∀ u ∈ Icc (0 : ℝ) 1,
      g ((1 - u) * (h[k]! : ℝ) + u * (h[k + 1]! : ℝ)) = ∑ i ∈ Finset.range q.size, ((w[k]!)[i]!).at_ u • p i := by
  have sz := x.size; have ly := x.layers
  have rk := x.rise_knot hz
  obtain ⟨b0, a0⟩ := x.nonneg two hz
  have ex : ∀ i, ∃ g : ℝ → ℝ, i < q.size → EndSpline q.size K (fun k => if i = k then (1 : ℝ) else 0) low.isSome high.isSome g ∧
      ∀ k, k + 1 < q.size → ∀ u ∈ Icc (0 : ℝ) 1,
        g ((1 - u) * (h[a + k]! : ℝ) + u * (h[a + k + 1]! : ℝ)) = ((w[a + k]!)[i]!).at_ u := fun i => by
    by_cases hi : i < q.size
    · obtain ⟨g, hg⟩ := x.weight two hz hi; exact ⟨g, fun _ => hg⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose W hW using ex
  have sp := EndSpline.sum (rising_lt two rk) (fun i hi => (hW i hi).1) p
  obtain ⟨g, hg, on⟩ := EndSpline.held (below := low.map (↑)) (above := high.map (↑)) two b0 a0 rk
    (by simpa only [Option.isSome_map] using sp)
  refine ⟨g, hg, fun k hk u hu => ?_⟩
  have r := x.rise' k hk
  have p1 := mul_nonneg hu.1 (sub_pos.2 r).le; have p2 := mul_nonneg (sub_nonneg.2 hu.2) (sub_pos.2 r).le
  have in1 : (h[k]! : ℝ) ≤ (1 - u) * (h[k]! : ℝ) + u * (h[k + 1]! : ℝ) := by linarith
  have in2 : (1 - u) * (h[k]! : ℝ) + u * (h[k + 1]! : ℝ) ≤ (h[k + 1]! : ℝ) := by linarith
  have fixed : k < a ∨ a + q.size ≤ k + 1 → ∀ i < q.size, ((w[k]!)[i]!).at_ u =
      if i = min (k - a) (q.size - 1) then 1 else 0 := fun c i hi => by
    obtain ⟨s1, s2, s3⟩ := x.still k (by omega) c i hi
    simp only [Cubic.at_, x.below k (by omega) i hi, s1, s2, s3]
    split_ifs <;> simp
  by_cases c1 : k < a
  · obtain ⟨m, hm⟩ : ∃ m, low = some m := Option.ne_none_iff_exists'.1 fun e => by have := x.lowFree e; omega
    have f1 := (rising_mono x.rise' (Nat.zero_le k) (by omega)).trans in1
    have f2 := in2.trans (rising_mono x.rise' (show k + 1 ≤ a by omega) (by omega))
    have f3 := x.knot_eq hz (i := 0) (by omega)
    rw [add_zero, knot_first two, hm] at f3
    rw [x.first, ← hz 0 (by omega)] at f1
    rw [hg.first m (by rw [hm]; rfl) _ ⟨f1, by rw [f3] at f2; simpa using f2⟩,
      sum_own (o := 0) (by omega) fun i hi => by rw [fixed (.inl c1) i hi, show min (k - a) (q.size - 1) = 0 by omega]]
  by_cases c2 : a + q.size ≤ k + 1
  · obtain ⟨m, hm⟩ : ∃ m, high = some m := Option.ne_none_iff_exists'.1 fun e => by have := x.highFree e; omega
    have f1 := (rising_mono x.rise' (show a + (q.size - 1) ≤ k by omega) (by omega)).trans in1
    have f2 := in2.trans (rising_mono x.rise' (show k + 1 ≤ q.size + a + b - 1 by omega) (by omega))
    have f3 := x.knot_eq hz (i := q.size - 1) (by omega)
    rw [knot_last two, hm] at f3
    rw [x.last, ← hz _ (by omega)] at f2
    rw [hg.last m (by rw [hm]; rfl) _ ⟨by rw [f3] at f1; simpa using f1, f2⟩,
      sum_own (o := q.size - 1) (by omega) fun i hi => by
        rw [fixed (.inr c2) i hi, show min (k - a) (q.size - 1) = q.size - 1 by omega]]
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 c1)
    have hj : j + 1 < q.size := by omega
    have f1 := (rising_mono x.rise' (show a + 0 ≤ a + j by omega) (by omega)).trans in1
    have f2 := in2.trans (rising_mono x.rise' (show a + j + 1 ≤ a + (q.size - 1) by omega) (by omega))
    rw [x.knot_eq hz (i := 0) (by omega)] at f1
    rw [x.knot_eq hz (i := q.size - 1) (by omega)] at f2
    rw [on ⟨f1, f2⟩]
    exact Finset.sum_congr rfl fun i hi => by rw [(hW i (Finset.mem_range.1 hi)).2 j hj u hu]

end Weights

variable {t : Loft} {q : Array ℚ} {low high : Option ℚ} {a b : ℕ} {z : ℕ → ℝ}

/-- The points of a cross-section are those of the paths through equal places of the outlines. -/
theorem Made.track_sect (m : Made t) (x : SplineAt q low high t.heights t.weights a b) (sp : t.spans.size = q.size)
    (hz : ∀ i < q.size, z i = (q[i]! : ℝ)) (c : ℕ → ℕ → Piece) {k : ℕ} (hk : k + 1 < t.heights.size) {u : ℝ}
      (hu : u ∈ Icc (0 : ℝ) 1)
    (n : ℕ) : track (sect t c k u) n = heldCurveAt n q.size z (low.map (↑)) (high.map (↑)) c
      ((1 - u) * (t.heights[k]! : ℝ) + u * (t.heights[k + 1]! : ℝ)) := by
  have two : 2 ≤ q.size := sp ▸ m.many
  have sz := x.size
  obtain ⟨b0, a0⟩ := x.nonneg two hz
  have sum : ∀ j s, sect t c k u j s = ∑ i ∈ Finset.range q.size, ((t.weights[k]!)[i]!).at_ u • (c i j).at_ s := fun j s => by
    simp only [sect, fig, m.rows k (by have := m.layers; omega), sp]
  have inside : (1 - u) * (t.heights[k]! : ℝ) + u * (t.heights[k + 1]! : ℝ) ∈ Icc (z 0) (z (q.size - 1)) := by
    have f1 := rising_mono x.rise' (Nat.zero_le k) (by omega)
    have f2 := rising_mono x.rise' (show k + 1 ≤ q.size + a + b - 1 by omega) (by omega)
    rw [x.first, ← hz 0 (by omega)] at f1
    rw [x.last, ← hz _ (by omega)] at f2
    have r := (sub_pos.2 (x.rise' k hk)).le
    have p1 := mul_nonneg hu.1 r; have p2 := mul_nonneg (sub_nonneg.2 hu.2) r
    constructor <;> linarith
  ext y
  simp only [track, mem_iUnion, Finset.mem_range, mem_image, exists_prop, heldCurveAt, mem_ofPred_eq]
  constructor
  · rintro ⟨j, hj, s, hs, rfl⟩
    obtain ⟨g, hg, on⟩ := x.path two hz fun i => (c i j).at_ s
    exact ⟨j, hj, s, hs, g, hg, (sum j s).trans (on k hk u hu).symm⟩
  · rintro ⟨j, hj, s, hs, f, hf, rfl⟩
    obtain ⟨g, hg, on⟩ := x.path two hz fun i => (c i j).at_ s
    exact ⟨j, hj, s, hs, (sum j s).trans ((on k hk u hu).symm.trans (hg.eqOn two b0 a0 (x.rise_knot hz) hf inside))⟩

/-- What the kernel's cross-sections enclose is the solid of the statements. -/
theorem Made.stacked_eq (m : Made t) (x : SplineAt q low high t.heights t.weights a b) (sp : t.spans.size = q.size)
    (hz : ∀ i < q.size, z i = (q[i]! : ℝ)) (c : ℕ → ℕ → Piece) :
    t.stacked c = heldBody t.around q.size z (low.map (↑)) (high.map (↑)) c := by
  have two : 2 ≤ q.size := sp ▸ m.many
  have sz := x.size
  have ends : z 0 = (t.heights[0]! : ℝ) ∧ z (q.size - 1) = (t.heights[t.heights.size - 1]! : ℝ) := by
    rw [hz 0 (by omega), hz _ (by omega), x.first, sz, x.last]; exact ⟨rfl, rfl⟩
  ext y
  constructor
  · rintro ⟨k, hk, u, hu, hy, hx⟩
    rw [m.track_sect x sp hz c hk hu] at hx
    refine ⟨?_, by rw [hy]; exact hx⟩
    have f1 := rising_mono x.rise' (Nat.zero_le k) (by omega)
    have f2 := rising_mono x.rise' (show k + 1 ≤ t.heights.size - 1 by omega) (by omega)
    have r := (sub_pos.2 (x.rise' k hk)).le
    have p1 := mul_nonneg hu.1 r; have p2 := mul_nonneg (sub_nonneg.2 hu.2) r
    rw [hy, ends.1, ends.2]
    constructor <;> linarith
  · rintro ⟨h, hx⟩
    rw [ends.1, ends.2] at h
    obtain ⟨k, hk, k1, k2⟩ := exists_layer (z := fun k => (t.heights[k]! : ℝ)) m.two h
    have p := sub_pos.2 (x.rise' k hk)
    have hu : (y 2 - t.heights[k]!) / (t.heights[k + 1]! - t.heights[k]!) ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (sub_nonneg.2 k1) p.le, (div_le_one p).2 (sub_le_sub_right k2 _)⟩
    have hy : y 2 = (1 - (y 2 - t.heights[k]!) / (t.heights[k + 1]! - t.heights[k]!)) * (t.heights[k]! : ℝ) +
        (y 2 - t.heights[k]!) / (t.heights[k + 1]! - t.heights[k]!) * (t.heights[k + 1]! : ℝ) := by
      have := p.ne'
      field_simp; ring
    refine ⟨k, hk, _, hu, hy, ?_⟩
    rw [m.track_sect x sp hz c hk hu, ← hy]
    exact hx

/-- With free ends each outline has its own height. -/
theorem SplineAt.free {h : Array ℚ} {w : Array (Array Cubic)} (x : SplineAt q none none h w a b) : h = q := by
  have a0 := x.lowFree rfl; have b0 := x.highFree rfl; have sz := x.size
  subst a0 b0
  refine Array.ext (by omega) fun i h1 h2 => ?_
  have := x.knots i h2
  simpa [h1, h2] using this

theorem smoothBody_eq (t : Loft) (c : ℕ → ℕ → Piece) :
    t.smoothBody c = heldBody t.around t.heights.size (fun i => (t.heights[i]! : ℝ)) none none c := by
  simp only [smoothBody, heldBody, smoothCurveAt, heldCurveAt, heldSpline_iff]

end Loft

namespace Spec

open Loft

/-- The volume of a loft whose smooth skin is free or upright at each end, through untilted outlines, is finite and lies between
the kernel's two numbers, for all closed outlines of lines and arcs that its enclosures hold. -/
theorem heldVolume_holds : heldVolume := fun l _ _ _ _ _ t h c keeps => by
  obtain ⟨m, -, nat, traced, cuts, real, f⟩ := Loft.from_steps h.flat h.low h.high h.made
  have sp := f.count
  have two : 2 ≤ (l.toArray.map (·.height)).size := by have := m.many; simp only [Array.size_map]; omega
  obtain ⟨a, b, x⟩ := isSpline_spec two (nat rfl)
  have e := m.stacked_eq x (z := fun i => (l[i]!.height : ℝ)) (by simpa using sp) (fun i hi => by
    have hi : i < l.length := by simpa using hi
    rw [getElem!_pos l i hi, getElem!_pos _ i (by simpa using hi)]; simp) c
  have := m.within keeps
  rw [e] at this
  simpa [heldSolid] using this

theorem heldFits_holds : heldFits := fun _ _ _ _ _ _ _ h => Given.keeps ⟨h.flat, h.fit, h.low, h.high, h.made⟩

/-- For outlines of lines and arcs as they are given there are closed curves that trace them, and the volume of the solid between
these with a smooth skin, free or upright at each end, lies between the kernel's two numbers. -/
theorem heldBetween_holds : heldBetween := fun l matching below above low high t h =>
  let ⟨n, c, h1, h2⟩ := heldFits_holds l matching below above low high t h
  ⟨n, c, h1, h2, heldVolume_holds l matching below above low high t h c h1⟩

theorem Smooth.free {l : List Outline} {matching : Matching} {t : Loft} (h : Smooth l matching t) :
    Made t ∧ t.spans.size = t.heights.size ∧ t.heights = l.toArray.map (·.height) ∧
      ∃ a b, SplineAt t.heights none none t.heights t.weights a b := by
  obtain ⟨m, -, nat, traced, cuts, real, f⟩ := Loft.from_steps h.flat rfl rfl h.made
  have sp := f.count
  obtain ⟨a, b, x⟩ := isSpline_spec (by have := m.many; simp only [Array.size_map]; omega) (nat rfl)
  have e := x.free
  exact ⟨m, by rw [e, sp]; simp, e, a, b, by rw [← e] at x; exact x⟩

/-- For free ends, by natural splines. -/
theorem smoothVolume_holds : smoothVolume := fun _ _ t h c fits => by
  obtain ⟨m, sp, -, a, b, x⟩ := h.free
  have := m.within (fits.keeps sp)
  rwa [m.stacked_eq x (z := fun i => (t.heights[i]! : ℝ)) sp (fun _ _ => rfl) c, Option.map_none, ← smoothBody_eq] at this

theorem smoothFits_holds : smoothFits := fun _ _ _ h => by
  obtain ⟨-, sp, e, -⟩ := h.free
  obtain ⟨-, c, k, tr⟩ := Given.keeps ⟨h.flat, h.fit, rfl, rfl, h.made⟩
  exact ⟨by rw [e]; simp, c, k.fits sp, tr⟩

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
    refine naturalSpline_iff.1
      (EndSpline.of_derivs (g₁ := fun _ => (1 / (t.heights[1]! - t.heights[0]! : ℝ)) • (q 1 - q 0)) (g₂ := fun _ => 0) lt
      (fun i hi => ?_) (fun k hk => ?_) (fun x _ => ?_) (fun x _ => hasDerivWithinAt_const _ _ _) continuousOn_const rfl rfl)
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
      exact ((naturalSpline_iff.2 hg).eqOn le_rfl rise (naturalSpline_iff.2 (line _)) inside).trans (val fun i => (c i j).at_ s)
    · rintro rfl
      exact ⟨_, line _, (val fun i => (c i j).at_ s).symm⟩
  ext x
  simp only [smoothBody, straightBody, two, mem_ofPred_eq]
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

end LeanKernel
