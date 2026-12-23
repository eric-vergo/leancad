import Proofs.LoftSpans

/-!
# The skin of a loft does not meet itself

In this file we prove that where the kernel's search (`Loft.shown`) ends without a doubt, no cross-section of the figure
that it looks at meets itself: two places on the outline with the same point are the same place, or where one piece ends
and the next one starts.

## Main definitions

* `LeanKernel.Loft.fig`: a point of a cross-section, as a sum of points of the outlines with weights.
* `LeanKernel.Loft.Same`: two places on the outline are the same place of the closed curve.
* `LeanKernel.Loft.Rows`: curves that the numbers of a loft are near.

## Main statements

* `LeanKernel.Loft.apart_spec`, `LeanKernel.Loft.forward_spec`: the two tests.
* `LeanKernel.Loft.shown_spec`: the search.

## Tags

loft, self-intersection, enclosure
-/

open Finset

namespace LeanKernel.Loft

open Tight Tight.Two

local notation "B" => Loft.Outline.bits
local notation "U" => ((unit : ℤ) : ℝ)

/-! ### The two tests -/

/-- The terms of a polynomial that depend on the height alone. -/
noncomputable def upVal (p : Two) (v : ℝ) : ℝ := ∑ j ∈ range terms, (p.at_ terms 0 j : ℝ) * v ^ j

theorem zero_at (p : Two) : p.at_ terms 0 0 = p.c[0]! := by simp [Two.at_]

theorem up_eq (p : Two) : (up p : ℝ) = ∑ j ∈ range order, |(p.at_ terms 0 (j + 1) : ℝ)| := by
  have k : ∀ (n : ℕ) (s : ℤ), (List.range n).foldl (fun s t => s + Tight.size (p.at_ terms 0 (t + 1))) s =
      s + ∑ t ∈ range n, Tight.size (p.at_ terms 0 (t + 1)) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => intro s; rw [List.range_succ, List.foldl_append, ih, sum_range_succ]; simp; ring
  rw [up, k, zero_add]
  push_cast
  exact sum_congr rfl fun _ _ => cast_size _

theorem along_spec {p : Two} {u v r : ℝ} (hu : |u| ≤ 1) (hv : |v| ≤ 1) (h : Near terms terms p u v r) :
    |r - upVal p v| ≤ along p := by
  have split : ∀ f : ℕ × ℕ → ℝ, ∑ k ∈ Two.places terms terms, f k =
      ∑ j ∈ range terms, f (0, j) + ∑ k ∈ (Two.places terms terms).filter (fun k => k.1 ≠ 0), f k := fun f => by
    rw [← sum_filter_add_sum_filter_not (Two.places terms terms) (fun k => k.1 = 0)]
    congr 1
  have a : val terms terms p u v - upVal p v = ∑ k ∈ (Two.places terms terms).filter (fun k => k.1 ≠ 0),
      (p.at_ terms k.1 k.2 : ℝ) * (u ^ k.1 * v ^ k.2) := by
    rw [Two.val, poly, split]
    simp [upVal]
  have b : (along p : ℝ) = p.off + ∑ k ∈ (Two.places terms terms).filter (fun k => k.1 ≠ 0), |(p.at_ terms k.1 k.2 : ℝ)| := by
    have s := split fun k => |(p.at_ terms k.1 k.2 : ℝ)|
    rw [show terms = order + 1 from rfl, sum_range_succ'] at s
    rw [along, Two.norm]
    push_cast
    rw [cast_total, up_eq, cast_size, ← zero_at]
    simp only [cast_size]
    simp only [show order + 1 = terms from rfl] at s
    rw [s]; ring
  have c : |val terms terms p u v - upVal p v| ≤ ∑ k ∈ (Two.places terms terms).filter (fun k => k.1 ≠ 0),
      |(p.at_ terms k.1 k.2 : ℝ)| := by
    rw [a]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => ?_)
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (power_le hu hv _ _)
  have h := abs_le.1 h; have c := abs_le.1 c
  rw [b, abs_le]
  constructor <;> linarith [h.1, h.2, c.1, c.2]

/-- Polynomials that have a coefficient for each place. -/
def Full (p : Two) : Prop := p.c.size = terms * terms

theorem at_mix {p q : Two} (hp : Full p) (hq : Full q) (u v : ℤ) {i j : ℕ} (m : (i, j) ∈ Two.places terms terms) :
    (mix p q u v).at_ terms i j = p.at_ terms i j * u + q.at_ terms i j * v := by
  have m := mem_places.1 m
  have l : i * terms + j < terms * terms := by simp only [terms, order] at *; omega
  unfold Full at hp hq
  simp only [mix, Two.at_]
  rw [getElem!_pos _ _ (by simp [hp, hq, l]), getElem!_pos _ _ (by omega), getElem!_pos _ _ (by omega)]
  simp

theorem near_mix {p q : Two} (hp : Full p) (hq : Full q) (a b : ℤ) {u v r s : ℝ} (h : Near terms terms p u v r)
    (k : Near terms terms q u v s) :
    Near terms terms (mix p q a b) u v (a * r + b * s) := by
  have e : val terms terms (mix p q a b) u v = a * val terms terms p u v + b * val terms terms q u v := by
    rw [Two.val, Two.val, Two.val, poly, poly, poly, mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun k m => by rw [at_mix hp hq a b m]; push_cast; ring
  unfold Near at *
  rw [e, show (mix p q a b).off = p.off * Tight.size a + q.off * Tight.size b from rfl,
    show ∀ x y : ℝ, a * x + b * y - (a * r + b * s) = a * (x - r) + b * (y - s) from fun x y => by ring]
  push_cast
  rw [cast_size, cast_size]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right h (abs_nonneg _)
  · rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right k (abs_nonneg _)

/-- `s.Is f f'`: the polynomials of `s` are near the curve `f v` in the cross-section `v`, and near its derivative `f' v`. -/
structure Sheet.Is (s : Sheet) (f f' : ℝ → ℝ → ℝ × ℝ) : Prop where
  x : Full s.x
  y : Full s.y
  dx : Full s.dx
  dy : Full s.dy
  at_ : ∀ u v, |u| ≤ 1 → |v| ≤ 1 → Near terms terms s.x u v (U * (f v u).1) ∧ Near terms terms s.y u v (U * (f v u).2)
  rate : ∀ u v, |u| ≤ 1 → |v| ≤ 1 → Near terms terms s.dx u v (U * (f' v u).1) ∧ Near terms terms s.dy u v (U * (f' v u).2)

theorem apart_spec {p q : Sheet} {f f' g g' : ℝ → ℝ → ℝ × ℝ} (hp : p.Is f f') (hq : q.Is g g') {a b : ℤ}
    (h : p.apart q a b = true)
    {u u' v : ℝ} (hu : |u| ≤ 1) (hu' : |u'| ≤ 1) (hv : |v| ≤ 1) : f v u ≠ g v u' := by
  intro e
  simp only [Sheet.apart, decide_eq_true_eq] at h
  have na := along_spec hu hv (near_mix hp.x hp.y a b (hp.at_ u v hu hv).1 (hp.at_ u v hu hv).2)
  have nb := along_spec hu' hv (near_mix hq.x hq.y a b (hq.at_ u' v hu' hv).1 (hq.at_ u' v hu' hv).2)
  rw [← e] at nb
  generalize mix p.x p.y a b = P at *
  generalize mix q.x q.y a b = Q at *
  have h : ((along P : ℤ) : ℝ) + along Q + up (Two.sub terms terms P Q) < |((P.c[0]! - Q.c[0]! : ℤ) : ℝ)| := by
    rw [← cast_size]; exact_mod_cast (by linarith : along P + along Q + up (Two.sub terms terms P Q) < _)
  have d : |upVal P v - upVal Q v - ((P.c[0]! - Q.c[0]! : ℤ) : ℝ)| ≤ up (Two.sub terms terms P Q) := by
    rw [up_eq, upVal, upVal, ← sum_sub_distrib, show terms = order + 1 from rfl, sum_range_succ']
    simp only [show order + 1 = terms from rfl, zero_at, pow_zero, mul_one]
    push_cast
    rw [add_sub_cancel_right]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj => ?_)
    have m : (0, j + 1) ∈ Two.places terms terms := by
      have := Finset.mem_range.1 hj
      exact mem_places.2 ⟨by simp only [terms]; omega, by simp only [terms]; omega⟩
    have : (Two.sub terms terms P Q).at_ terms 0 (j + 1) = P.at_ terms 0 (j + 1) - Q.at_ terms 0 (j + 1) := build_at m _ _
    rw [this, ← sub_mul, abs_mul]
    push_cast
    exact mul_le_of_le_one_right (abs_nonneg _) (by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) hv)
  have na := abs_le.1 na; have nb := abs_le.1 nb; have d := abs_le.1 d
  rcases abs_cases ((P.c[0]! - Q.c[0]! : ℤ) : ℝ) with ⟨k, _⟩ | ⟨k, _⟩ <;> rw [k] at h <;> linarith [na.1, na.2, nb.1, nb.2, d.1,
    d.2]

theorem clear_spec {p q : Sheet} {f f' g g' : ℝ → ℝ → ℝ × ℝ} (hp : p.Is f f') (hq : q.Is g g') (h : p.clear q = true)
    {u u' v : ℝ} (hu : |u| ≤ 1) (hu' : |u'| ≤ 1) (hv : |v| ≤ 1) : f v u ≠ g v u' := by
  simp only [Sheet.clear] at h
  obtain ⟨i, _, h⟩ := Array.any_eq_true.1 h
  exact apart_spec hp hq h hu hu' hv

theorem forward_spec {l : List Sheet} {a b : ℤ} (h : forward l a b = true) {p : Sheet} (mp : p ∈ l) {f f' : ℝ → ℝ → ℝ × ℝ}
    (hp : p.Is f f') {u v : ℝ} (hu : |u| ≤ 1) (hv : |v| ≤ 1) : 0 < a * (f' v u).1 + b * (f' v u).2 := by
  have k := List.all_eq_true.1 h p mp
  simp only [decide_eq_true_eq] at k
  have n := near_mix hp.dx hp.dy a b (hp.rate u v hu hv).1 (hp.rate u v hu hv).2
  have r := (range_spec (by simp [terms]) (by simp [terms]) hu hv n).1
  have k : (0 : ℝ) < ((mix p.dx p.dy a b).range terms terms).1 := by exact_mod_cast k
  have p := unit_pos
  have : 0 < U * (a * (f' v u).1 + b * (f' v u).2) := by linarith
  exact pos_of_mul_pos_right this p.le

/-! ### Places on the outline -/

/-- The places from `n / 2ᵈ` to `(n + 1) / 2ᵈ`. -/
noncomputable def part (d n : ℕ) : Set ℝ := Set.Icc ((n : ℝ) / 2 ^ d) ((n + 1 : ℝ) / 2 ^ d)

theorem reach_pos (d : ℕ) : (0 : ℝ) < reach d := by
  simp only [reach, Rat.mkRat_eq_div]; push_cast; positivity

theorem mem_part {d n : ℕ} {x : ℝ} : x ∈ part d n ↔ ∃ u, |u| ≤ 1 ∧ x = (middle n d : ℝ) + (reach d : ℝ) * u := by
  have p : (0 : ℝ) < 2 ^ d := by positivity
  have m : (middle n d : ℝ) = (2 * n + 1) / (2 * 2 ^ d) := by
    simp only [middle, Rat.mkRat_eq_div]; push_cast; rw [pow_succ]; ring
  have r : (reach d : ℝ) = 1 / (2 * 2 ^ d) := by
    simp only [reach, Rat.mkRat_eq_div]; push_cast; rw [pow_succ]; ring
  rw [m, r, part, Set.mem_Icc, div_le_iff₀ p, le_div_iff₀ p]
  constructor
  · rintro ⟨a, b⟩
    refine ⟨2 * 2 ^ d * x - (2 * n + 1), abs_le.2 ⟨by linarith, by linarith⟩, ?_⟩
    field_simp; ring
  · rintro ⟨u, h, rfl⟩
    have h := abs_le.1 h
    have e : ((2 * n + 1) / (2 * 2 ^ d) + 1 / (2 * 2 ^ d) * u) * 2 ^ d = (2 * (n : ℝ) + 1 + u) / 2 := by field_simp
    rw [e]
    constructor <;> linarith

theorem part_halves {d n : ℕ} {x : ℝ} (h : x ∈ part d n) : x ∈ part (d + 1) (2 * n) ∨ x ∈ part (d + 1) (2 * n + 1) := by
  have p : (0 : ℝ) < 2 ^ d := by positivity
  simp only [part, Set.mem_Icc, div_le_iff₀ p, le_div_iff₀ p, pow_succ, div_le_iff₀ (by positivity : (0 : ℝ) < 2 ^ d * 2),
    le_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ d * 2)] at h ⊢
  push_cast
  rcases le_total (x * (2 ^ d * 2)) (2 * n + 1) with k | k
  · exact .inl ⟨by linarith, by linarith⟩
  · exact .inr ⟨by linarith, by linarith⟩

theorem part_zero {x : ℝ} : x ∈ part 0 0 ↔ x ∈ Set.Icc (0 : ℝ) 1 := by simp [part]

/-- The places at the shares `x` and `y` of the pieces `i` and `j` of `n` are the same place of the closed curve. -/
def Same (n : ℕ) (i : ℕ) (x : ℝ) (j : ℕ) (y : ℝ) : Prop :=
  i = j ∧ x = y ∨ (x = 1 ∧ y = 0 ∧ j = (i + 1) % n) ∨ x = 0 ∧ y = 1 ∧ i = (j + 1) % n

theorem Same.symm {n i j : ℕ} {x y : ℝ} : Same n i x j y → Same n j y i x := by
  rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl, h⟩ | ⟨rfl, rfl, h⟩)
  · exact .inl ⟨rfl, rfl⟩
  · exact .inr (.inr ⟨rfl, rfl, h⟩)
  · exact .inr (.inl ⟨rfl, rfl, h⟩)

/-- Curves, with their derivatives, that the numbers of a loft are near: `f i j` is the piece `j` of the row `i` of
`Loft.spans`, and each row is closed. -/
structure Rows (t : Loft) (f f' : ℕ → ℕ → ℝ → ℝ × ℝ) : Prop where
  near : ∀ i < t.spans.size, ∀ j < t.around, ∀ (n : ℕ) (m h : ℚ), 0 < n →
    Span.Follows ((t.spans[i]!)[j]!.lines B n m h) (n + 1) m h (f i j) (f' i j)
  deriv : ∀ i < t.spans.size, ∀ j < t.around, ∀ x, HasDerivAt (fun x => (f i j x).1) (f' i j x).1 x ∧
    HasDerivAt (fun x => (f i j x).2) (f' i j x).2 x
  cont : ∀ i < t.spans.size, ∀ j < t.around, Continuous (f' i j)
  closes : ∀ i < t.spans.size, ∀ j < t.around, f i j 1 = f i ((j + 1) % t.around) 0

/-- The sum of the curves `f i j` with the weights of the row `w` at the share `u`. -/
noncomputable def fig (w : Array Cubic) (f : ℕ → ℕ → ℝ → ℝ × ℝ) (u : ℝ) (j : ℕ) (x : ℝ) : ℝ × ℝ :=
  ∑ i ∈ range w.size, (w[i]!).at_ u • f i j x

theorem fig_fst (w : Array Cubic) (f : ℕ → ℕ → ℝ → ℝ × ℝ) (u : ℝ) (j : ℕ) (x : ℝ) :
    (fig w f u j x).1 = ∑ i ∈ range w.size, (w[i]!).at_ u * (f i j x).1 := by simp [fig, Prod.fst_sum]
theorem fig_snd (w : Array Cubic) (f : ℕ → ℕ → ℝ → ℝ × ℝ) (u : ℝ) (j : ℕ) (x : ℝ) :
    (fig w f u j x).2 = ∑ i ∈ range w.size, (w[i]!).at_ u * (f i j x).2 := by simp [fig, Prod.snd_sum]

/-- The polynomials for the weights of a layer, as they are without what has been computed before. -/
def weightsOf (t : Loft) (l : Layer) : Array Two := (t.sizes l.k).map fun c => upOf (Cubic.about c (middle l.n l.d) (reach l.d))

theorem sheetOf_spec {t : Loft} {f f' : ℕ → ℕ → ℝ → ℝ × ℝ} (r : Rows t f f') {l : Layer}
    (sz : (t.sizes l.k).size = t.spans.size) {s : Stretch}
    (hs : s.span < t.around) : (sheetOf (weightsOf t l) (seriesOf t.spans s)).Is
      (fun v u => fig (t.sizes l.k) f (middle l.n l.d + reach l.d * v) s.span (middle s.n s.d + reach s.d * u))
      (fun v u => (reach s.d : ℝ) • fig (t.sizes l.k) f' (middle l.n l.d + reach l.d * v) s.span
        (middle s.n s.d + reach s.d * u)) := by
  have key : ∀ {u v : ℝ}, |u| ≤ 1 → |v| ≤ 1 → ∀ (pick : Span.Lines → Two) (X : ℕ → ℝ),
      (∀ i < t.spans.size, Near (order + 1) 1 (pick ((t.spans[i]!)[s.span]!.lines B order (middle s.n s.d) (reach s.d))) u 0
        (U * X i)) →
      Near terms terms (grid (weightsOf t l) ((seriesOf t.spans s).map pick)) u v
        (U * ∑ i ∈ range (t.sizes l.k).size, ((t.sizes l.k)[i]!).at_ (middle l.n l.d + reach l.d * v) * X i) := by
    intro u v hu hv pick X h
    refine near_grid (n := (t.sizes l.k).size) (by simp [weightsOf]) (by simp [seriesOf, sz]) hu hv (fun i hi => ?_) fun i hi =>
      ?_
    · have := near_upOf (Cubic.about ((t.sizes l.k)[i]!) (middle l.n l.d) (reach l.d)) (u := u) hv
      rw [Cubic.about_at] at this
      rw [weightsOf, getElem!_pos (Array.map _ _) i (by simpa using hi)]
      rw [getElem!_pos (t.sizes l.k) i hi] at this ⊢
      simpa using this
    · have hi' : i < t.spans.size := sz ▸ hi
      have := h i hi'
      rw [getElem!_pos _ _ (by simpa [seriesOf] using hi')]
      rw [getElem!_pos t.spans _ hi'] at this
      simpa [seriesOf] using this
  have near := fun {u v : ℝ} (hu : |u| ≤ 1) (i : ℕ) (hi : i < t.spans.size) =>
      r.near i hi s.span hs order (middle s.n s.d) (reach s.d) (by simp [order]) u 0 hu
  have pull : ∀ (g : ℕ → ℝ) (w : ℕ → ℝ) (n : ℕ), (reach s.d : ℝ) * ∑ i ∈ range n, w i * g i = ∑ i ∈ range n,
      w i * ((reach s.d : ℝ) * g i) := fun g w n => by
    rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
  refine ⟨size_grid _ _, size_grid _ _, size_grid _ _, size_grid _ _, fun u v hu hv => ⟨?_, ?_⟩, fun u v hu hv => ⟨?_, ?_⟩⟩
  · rw [fig_fst]; exact key hu hv (·.x) _ fun i hi => (near (v := v) hu i hi).1.1
  · rw [fig_snd]; exact key hu hv (·.y) _ fun i hi => (near (v := v) hu i hi).1.2
  · rw [Prod.smul_fst, smul_eq_mul, fig_fst, pull]; exact key hu hv (·.dx) _ fun i hi => (near (v := v) hu i hi).2.1
  · rw [Prod.smul_snd, smul_eq_mul, fig_snd, pull]; exact key hu hv (·.dy) _ fun i hi => (near (v := v) hu i hi).2.2

/-! ### What the tests say of two stretches -/

/-- In the cross-sections of the layer `l`, a point that is on both stretches is at the same place of the closed curve. -/
def Clear (t : Loft) (f : ℕ → ℕ → ℝ → ℝ × ℝ) (p q : Stretch) (l : Layer) : Prop :=
  ∀ u ∈ part l.d l.n, ∀ x ∈ part p.d p.n, ∀ y ∈ part q.d q.n,
    fig (t.sizes l.k) f u p.span x = fig (t.sizes l.k) f u q.span y → Same t.around p.span x q.span y

theorem Clear.symm {t : Loft} {f : ℕ → ℕ → ℝ → ℝ × ℝ} {p q : Stretch} {l : Layer} (h : Clear t f p q l) : Clear t f q p l :=
  fun u hu x hx y hy e => (h u hu y hy x hx e.symm).symm

theorem Clear.left {t : Loft} {f : ℕ → ℕ → ℝ → ℝ × ℝ} {p q : Stretch} {l : Layer} (h : Clear t f p.halves.1 q l)
    (k : Clear t f p.halves.2 q l) :
    Clear t f p q l := fun u hu x hx y hy e => (part_halves hx).elim (fun m => h u hu x m y hy e) fun m => k u hu x m y hy e

theorem Clear.right {t : Loft} {f : ℕ → ℕ → ℝ → ℝ × ℝ} {p q : Stretch} {l : Layer} (h : Clear t f p q.halves.1 l)
    (k : Clear t f p q.halves.2 l) :
    Clear t f p q l := (Clear.left h.symm k.symm).symm

theorem Clear.layers {t : Loft} {f : ℕ → ℕ → ℝ → ℝ × ℝ} {p q : Stretch} {l : Layer} (h : Clear t f p q l.halves.1)
    (k : Clear t f p q l.halves.2) :
    Clear t f p q l := fun u hu x hx y hy e => (part_halves hu).elim (fun m => h u m x hx y hy e) fun m => k u m x hx y hy e

theorem meets_spec {n : ℕ} {p q : Stretch} (h : p.meets n q = true) :
    p.span = q.span ∧ ((p.n : ℝ) + 1) / 2 ^ p.d = q.n / 2 ^ q.d ∨
      ((p.n : ℝ) + 1) / 2 ^ p.d = 1 ∧ (q.n : ℝ) / 2 ^ q.d = 0 ∧ q.span = (p.span + 1) % n := by
  unfold Stretch.meets at h
  have a : (0 : ℝ) < 2 ^ p.d := by positivity
  have b : (0 : ℝ) < 2 ^ q.d := by positivity
  split_ifs at h with c
  · simp only [beq_iff_eq] at c
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    have c : (p.n : ℝ) + 1 = 2 ^ p.d := by exact_mod_cast c
    exact .inr ⟨by rw [c, div_self a.ne'], by simp [h.2], h.1⟩
  · simp only [Bool.and_eq_true, beq_iff_eq] at h
    have k : ((p.n : ℝ) + 1) * 2 ^ q.d = q.n * 2 ^ p.d := by exact_mod_cast h.2
    exact .inl ⟨h.1, by rw [div_eq_div_iff a.ne' b.ne', k]⟩

section Tests

variable {t : Loft} {f f' : ℕ → ℕ → ℝ → ℝ × ℝ} (r : Rows t f f') {l : Layer} (sz : (t.sizes l.k).size = t.spans.size)
include r sz

local notation "S" => fun s : Stretch => sheetOf (weightsOf t l) (seriesOf t.spans s)

theorem clear_of_apart {p q : Stretch} (hp : p.span < t.around) (hq : q.span < t.around) (h : (S p).clear (S q) = true) :
    Clear t f p q l := by
  intro u hu x hx y hy e
  obtain ⟨u, au, rfl⟩ := mem_part.1 hu
  obtain ⟨x, ax, rfl⟩ := mem_part.1 hx
  obtain ⟨y, ay, rfl⟩ := mem_part.1 hy
  exact absurd e (clear_spec (sheetOf_spec r sz hp) (sheetOf_spec r sz hq) h ax ay au)

/-- Along a stretch that runs forward in the direction `(a, b)` the points come further and further in this direction. -/
theorem strictMono_of_forward {p : Stretch} (hp : p.span < t.around) {a b : ℤ} {L : List Sheet} (m : S p ∈ L)
    (h : forward L a b = true)
    {u : ℝ} (hu : u ∈ part l.d l.n) : StrictMonoOn
      (fun x => a * (fig (t.sizes l.k) f u p.span x).1 + b * (fig (t.sizes l.k) f u p.span x).2) (part p.d p.n) := by
  obtain ⟨u, au, rfl⟩ := mem_part.1 hu
  have D : ∀ x, HasDerivAt
      (fun x => a * (fig (t.sizes l.k) f (middle l.n l.d + reach l.d * u) p.span x).1 + b *
        (fig (t.sizes l.k) f (middle l.n l.d + reach l.d * u) p.span x).2)
      (a * (fig (t.sizes l.k) f' (middle l.n l.d + reach l.d * u) p.span x).1 + b *
        (fig (t.sizes l.k) f' (middle l.n l.d + reach l.d * u) p.span x).2) x := fun x => by
    simp only [fig_fst, fig_snd]
    refine HasDerivAt.add (HasDerivAt.const_mul _ ?_) (HasDerivAt.const_mul _ ?_)
    · exact HasDerivAt.fun_sum fun i hi => (r.deriv i (sz ▸ Finset.mem_range.1 hi) _ hp x).1.const_mul _
    · exact HasDerivAt.fun_sum fun i hi => (r.deriv i (sz ▸ Finset.mem_range.1 hi) _ hp x).2.const_mul _
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (fun x _ => (D x).continuousAt.continuousWithinAt) fun x hx => ?_
  rw [(D x).deriv]
  obtain ⟨x, ax, rfl⟩ := mem_part.1 (interior_subset hx)
  have k := forward_spec h m (sheetOf_spec r sz hp) ax au
  have pos := reach_pos p.d
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at k
  refine pos_of_mul_pos_right (a := (reach p.d : ℝ)) ?_ pos.le
  linarith

theorem clear_of_forward {p : Stretch} (hp : p.span < t.around) {a b : ℤ} (h : forward [S p] a b = true) : Clear t f p p l := by
  intro u hu x hx y hy e
  have m := strictMono_of_forward r sz hp (List.mem_singleton_self _) h hu
  exact .inl ⟨rfl, m.injOn hx hy (by simp only [e])⟩

theorem clear_of_joined {p q : Stretch} (hp : p.span < t.around) (hq : q.span < t.around) {a b : ℤ} {L : List Sheet}
    (mp : S p ∈ L) (mq : S q ∈ L)
    (h : forward L a b = true) (j : p.meets t.around q = true) : Clear t f p q l := by
  intro u hu x hx y hy e
  have kp := strictMono_of_forward r sz hp mp h hu
  have kq := strictMono_of_forward r sz hq mq h hu
  have ep : ((p.n : ℝ) + 1) / 2 ^ p.d ∈ part p.d p.n := ⟨div_le_div_of_nonneg_right (by linarith) (by positivity), le_rfl⟩
  have eq : (q.n : ℝ) / 2 ^ q.d ∈ part q.d q.n := ⟨le_rfl, div_le_div_of_nonneg_right (by linarith) (by positivity)⟩
  -- The stretches share the point where the one ends and the other starts.
  have join : fig (t.sizes l.k) f u p.span (((p.n : ℝ) + 1) / 2 ^ p.d) = fig (t.sizes l.k) f u q.span ((q.n : ℝ) / 2 ^ q.d) := by
    rcases meets_spec j with ⟨s, k⟩ | ⟨k1, k2, s⟩
    · rw [s, k]
    · rw [k1, k2, s, fig, fig]
      exact sum_congr rfl fun i hi => by rw [r.closes i (sz ▸ Finset.mem_range.1 hi) _ hp]
  have x1 := kp.monotoneOn hx ep hx.2
  have y1 := kq.monotoneOn eq hy hy.1
  simp only [e] at x1
  simp only [join] at x1
  have x2 : x = ((p.n : ℝ) + 1) / 2 ^ p.d := kp.injOn hx ep (by simp only [e, join]; linarith)
  have y2 : y = (q.n : ℝ) / 2 ^ q.d := kq.injOn hy eq (by linarith)
  rcases meets_spec j with ⟨s, k⟩ | ⟨k1, k2, s⟩
  · exact .inl ⟨s, by rw [x2, y2, k]⟩
  · exact .inr (.inl ⟨by rw [x2, k1], by rw [y2, k2], s⟩)

end Tests

/-! ### The search -/

/-- What has been computed before is what it would be if it was computed again. -/
structure Known.Good (t : Loft) (k : Known) : Prop where
  series : ∀ s x, k.series[s]? = some x → x = seriesOf t.spans s
  weights : ∀ l x, k.weights[l]? = some x → x = weightsOf t l
  sheets : ∀ s l x, k.sheets[(s, l)]? = some x → x = sheetOf (weightsOf t l) (seriesOf t.spans s)

/-- A step of the search keeps what is known good, and if it ends without a doubt its result is as said. -/
def Sure {α : Type} (t : Loft) (m : Search α) (Q : α → Prop) : Prop :=
  ∀ k, Known.Good t k → Known.Good t (m.run k).2 ∧ ∀ a, (m.run k).1 = .ok a → Q a

namespace Sure

variable {t : Loft} {α β : Type}

theorem pure {a : α} {Q : α → Prop} (h : Q a) : Sure t (pure a : Search α) Q := fun _ hk => ⟨hk, fun _ e => by cases e; exact h⟩

theorem throw {d : Doubt} {Q : α → Prop} : Sure t (throw d : Search α) Q := fun _ hk => ⟨hk, fun _ e => by cases e⟩

theorem bind {m : Search α} {g : α → Search β} {Q : α → Prop} {R : β → Prop} (h : Sure t m Q) (k : ∀ a, Q a → Sure t (g a) R) :
    Sure t (m >>= g) R := by
  intro s hs
  have a := h s hs
  have e : (m >>= g).run s = (ExceptT.bindCont g (m.run s).1) (m.run s).2 := rfl
  rw [e]
  cases h : m.run s with
  | mk r s' =>
    rw [h] at a
    cases r with
    | ok x => exact k x (a.2 x rfl) s' a.1
    | error d => exact ⟨a.1, fun _ e => by cases e⟩

theorem mono {m : Search α} {Q R : α → Prop} (h : Sure t m Q) (k : ∀ a, Q a → R a) : Sure t m R := fun s hs =>
  ⟨(h s hs).1, fun a e => k a ((h s hs).2 a e)⟩

theorem get : Sure t (get : Search Known) (Known.Good t) := fun k hk => ⟨hk, fun a e => by cases e; exact hk⟩

theorem modify {g : Known → Known} (h : ∀ k, Known.Good t k → Known.Good t (g k)) :
    Sure t (modify g : Search PUnit) fun _ => True :=
  fun k hk => ⟨h k hk, fun _ _ => trivial⟩

theorem modifyGet {g : Known → α × Known} (h : ∀ k, Known.Good t k → Known.Good t (g k).2) :
    Sure t (modifyGet g : Search α) fun _ => True :=
  fun k hk => ⟨h k hk, fun _ _ => trivial⟩

theorem forM {ι : Type} {g : ι → Search PUnit} {Q : ι → Prop} : ∀ {l : List ι}, (∀ i ∈ l, Sure t (g i) fun _ => Q i) →
    Sure t (l.forM g) fun _ => ∀ i ∈ l, Q i
  | [], _ => pure (by simp)
  | i :: l, h => by
    refine bind (h i (List.mem_cons_self ..)) fun _ a => ?_
    refine mono (forM fun j m => h j (List.mem_cons_of_mem _ m)) fun _ b j m => ?_
    rcases List.mem_cons.1 m with rfl | m
    · exact a
    · exact b j m

end Sure

theorem sure_weights (t : Loft) (l : Layer) : Sure t (layerWeights t l) fun w => w = weightsOf t l := by
  unfold layerWeights
  refine Sure.bind Sure.get fun k hk => ?_
  cases e : k.weights[l]? with
  | some x => exact Sure.pure (hk.weights l x e)
  | none =>
    refine Sure.bind (Sure.modify fun k hk => ⟨hk.series, fun l' x h => ?_, hk.sheets⟩) fun _ _ => Sure.pure rfl
    rw [Std.HashMap.getElem?_insert] at h
    split_ifs at h with c
    · obtain rfl := beq_iff_eq.1 c
      exact (Option.some.inj h).symm
    · exact hk.weights l' x h

theorem sure_series (t : Loft) (s : Stretch) : Sure t (stretchSeries t s) fun p => p = seriesOf t.spans s := by
  unfold stretchSeries
  refine Sure.bind Sure.get fun k hk => ?_
  cases e : k.series[s]? with
  | some x => exact Sure.pure (hk.series s x e)
  | none =>
    refine Sure.bind (Sure.modify fun k hk => ⟨fun s' x h => ?_, hk.weights, hk.sheets⟩) fun _ _ => Sure.pure rfl
    rw [Std.HashMap.getElem?_insert] at h
    split_ifs at h with c
    · obtain rfl := beq_iff_eq.1 c
      exact (Option.some.inj h).symm
    · exact hk.series s' x h

theorem sure_sheet (t : Loft) (s : Stretch) (l : Layer) :
    Sure t (sheet t s l) fun x => x = sheetOf (weightsOf t l) (seriesOf t.spans s) := by
  unfold sheet
  refine Sure.bind Sure.get fun k hk => ?_
  cases e : k.sheets[(s, l)]? with
  | some x => exact Sure.pure (hk.sheets s l x e)
  | none =>
    refine Sure.bind (sure_weights t l) fun w hw => Sure.bind (sure_series t s) fun p hp => ?_
    subst hw hp
    refine Sure.bind (Sure.modify fun k hk => ⟨hk.series, hk.weights, fun s' l' x h => ?_⟩) fun _ _ => Sure.pure rfl
    rw [Std.HashMap.getElem?_insert] at h
    split_ifs at h with c
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (beq_iff_eq.1 c)
      exact (Option.some.inj h).symm
    · exact hk.sheets s' l' x h

theorem clear_of_settled {t : Loft} {f f' : ℕ → ℕ → ℝ → ℝ × ℝ} (r : Rows t f f') {l : Layer}
    (sz : (t.sizes l.k).size = t.spans.size)
    {p q : Stretch} (hp : p.span < t.around) (hq : q.span < t.around)
    (h : settled t.around p q (sheetOf (weightsOf t l) (seriesOf t.spans p)) (sheetOf (weightsOf t l) (seriesOf t.spans q)) =
      true) :
    Clear t f p q l := by
  unfold settled at h
  split_ifs at h with c c'
  · obtain rfl := beq_iff_eq.1 c
    exact clear_of_forward r sz hp (Bool.and_eq_true_iff.1 h).2
  · exact clear_of_apart r sz hp hq h
  · obtain ⟨j, h⟩ := Bool.and_eq_true_iff.1 h
    simp only [beq_iff_eq, joins] at j
    by_cases m : p.meets t.around q = true
    · exact clear_of_joined r sz hp hq (List.mem_cons_self ..) (List.mem_cons_of_mem _ (List.mem_singleton_self _)) h m
    · have m' : q.meets t.around p = true := by
        by_contra n
        simp [m, n] at j
      exact (clear_of_joined r sz hq hp (List.mem_cons_of_mem _ (List.mem_singleton_self _)) (List.mem_cons_self ..) h m').symm

theorem cut_spec {t : Loft} {f : ℕ → ℕ → ℝ → ℝ × ℝ} {p q : Stretch} {l : Layer} {L : List (Stretch × Stretch × Layer)}
    {c₁ c₂ c₃ c₄ c₅ : Prop} [Decidable c₁] [Decidable c₂] [Decidable c₃] [Decidable c₄] [Decidable c₅]
    (h : (if c₁ then some [(p, q, l.halves.1), (p, q, l.halves.2)]
      else if (p == q) = true then
        if c₂ then none else some [(p.halves.1, p.halves.1, l), (p.halves.2, p.halves.2, l), (p.halves.1, p.halves.2, l)]
      else if c₃ then none
      else if c₄ then some [(p.halves.1, q.halves.1, l), (p.halves.1, q.halves.2, l), (p.halves.2, q.halves.1, l),
        (p.halves.2, q.halves.2, l)]
      else if c₅ then some [(p.halves.1, q, l), (p.halves.2, q, l)]
      else some [(p, q.halves.1, l), (p, q.halves.2, l)]) = some L) :
    (∀ x ∈ L, x.1.span = p.span ∧ x.2.1.span = q.span ∧ x.2.2.k = l.k) ∧
      ((∀ x ∈ L, Clear t f x.1 x.2.1 x.2.2) → Clear t f p q l) := by
  split_ifs at h with c1 c2 c3 c4 c5 c6 <;> cases h
  · refine ⟨by simp [Layer.halves], fun k => ?_⟩
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true] at k
    exact Clear.layers k.1 k.2
  · obtain rfl := beq_iff_eq.1 c2
    refine ⟨by simp [Stretch.halves], fun k => ?_⟩
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true] at k
    exact Clear.left (Clear.right k.1 k.2.2) (Clear.right k.2.2.symm k.2.1)
  · refine ⟨by simp [Stretch.halves], fun k => ?_⟩
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true] at k
    exact Clear.left (Clear.right k.1 k.2.1) (Clear.right k.2.2.1 k.2.2.2)
  · refine ⟨by simp [Stretch.halves], fun k => ?_⟩
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true] at k
    exact Clear.left k.1 k.2
  · refine ⟨by simp [Stretch.halves], fun k => ?_⟩
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true] at k
    exact Clear.right k.1 k.2

/-- The parts are of the same pieces, and where all of them are clear the whole is. -/
theorem parts_spec {t : Loft} {f : ℕ → ℕ → ℝ → ℝ × ℝ}
    {n : ℕ} {p q : Stretch} {l : Layer} {a b : Sheet} {L : List (Stretch × Stretch × Layer)}
    (h : parts n p q l a b = some L) : (∀ x ∈ L, x.1.span = p.span ∧ x.2.1.span = q.span ∧ x.2.2.k = l.k) ∧
      ((∀ x ∈ L, Clear t f x.1 x.2.1 x.2.2) → Clear t f p q l) := by
  exact cut_spec h

theorem sure_simple {t : Loft} {f f' : ℕ → ℕ → ℝ → ℝ × ℝ} (r : Rows t f f') : ∀ (n : ℕ) {p q : Stretch} {l : Layer},
    (t.sizes l.k).size = t.spans.size → p.span < t.around → q.span < t.around → Sure t (simple t n p q l) fun _ => Clear t f p q l
  | 0, _, _, _, _, _, _ => Sure.throw
  | n + 1, p, q, l, sz, hp, hq => by
    rw [simple]
    refine Sure.bind (Sure.modifyGet fun k hk => ⟨hk.series, hk.weights, hk.sheets⟩) fun k _ => ?_
    have go : Sure t (do
        let a ← sheet t p l
        let b ← sheet t q l
        if settled t.around p q a b then return
        match parts t.around p q l a b with
        | none => throw ⟨l, p, q, false⟩
        | some todo => todo.forM fun (p, q, l) => simple t n p q l) fun _ => Clear t f p q l := by
      refine Sure.bind (sure_sheet t p l) fun a ha => Sure.bind (sure_sheet t q l) fun b hb => ?_
      subst ha hb
      split_ifs with c
      · exact Sure.pure (clear_of_settled r sz hp hq c)
      · cases e : parts t.around p q l (sheetOf (weightsOf t l) (seriesOf t.spans p))
          (sheetOf (weightsOf t l) (seriesOf t.spans q)) with
        | none => exact Sure.throw
        | some L =>
          obtain ⟨same, all⟩ := parts_spec (t := t) (f := f) e
          refine Sure.mono (Sure.forM (Q := fun x => Clear t f x.1 x.2.1 x.2.2) fun x hx => ?_) fun _ h => all h
          obtain ⟨h1, h2, h3⟩ := same x hx
          exact sure_simple r n (by rw [h3]; exact sz) (by rw [h1]; exact hp) (by rw [h2]; exact hq)
    by_cases c : k ≥ patience
    · rw [ite_eq_left c]
      exact Sure.bind (Q := fun _ => False) Sure.throw fun _ h => h.elim
    · rw [ite_eq_right c]
      exact go

/-- Where the search ends without a doubt, two places on the outline with the same point in a cross-section are the same place of
the closed curve. -/
theorem shown_spec {t : Loft} {f f' : ℕ → ℕ → ℝ → ℝ × ℝ} (r : Rows t f f') (h : ((shown t).run.run {}).1 = .ok ())
    (sz : ∀ k < t.weights.size, (t.sizes k).size = t.spans.size) {k : ℕ} (hk : k < t.weights.size) {u : ℝ}
      (hu : u ∈ Set.Icc (0 : ℝ) 1)
    {i j : ℕ} (hi : i < t.around) (hj : j < t.around) {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1)
    (e : fig (t.sizes k) f u i x = fig (t.sizes k) f u j y) : Same t.around i x j y := by
  have s : Sure t (shown t) fun _ => ∀ k ∈ List.range t.weights.size, ∀ i ∈ List.range t.around, ∀ j ∈ List.range (t.around - i),
      Clear t f ⟨i, 0, 0⟩ ⟨i + j, 0, 0⟩ ⟨k, 0, 0⟩ := by
    refine Sure.forM fun k hk => ?_
    refine Sure.bind (Q := fun _ => ∀ i ∈ List.range t.around, ∀ j ∈ List.range (t.around - i),
      Clear t f ⟨i, 0, 0⟩ ⟨i + j, 0, 0⟩ ⟨k, 0, 0⟩)
      (Sure.forM fun i hi => Sure.forM fun j hj => ?_) fun _ q => ?_
    · have hi : i < t.around := List.mem_range.1 hi; have hj : j < t.around - i := List.mem_range.1 hj
      exact sure_simple r _ (sz k (List.mem_range.1 hk)) hi (by change i + j < _; omega)
    · exact Sure.mono (Sure.modify fun k hk => ⟨hk.series, hk.weights, fun s l x h => by simp at h⟩) fun _ _ => q
  have all := (s {} ⟨fun s x h => by simp at h, fun s x h => by simp at h, fun s l x h => by simp at h⟩).2 () h
  rcases le_total i j with le | le
  · have c := all k (List.mem_range.2 hk) i (List.mem_range.2 hi) (j - i) (List.mem_range.2 (by omega))
    rw [Nat.add_sub_cancel' le] at c
    exact c u (part_zero.2 hu) x (part_zero.2 hx) y (part_zero.2 hy) e
  · have c := all k (List.mem_range.2 hk) j (List.mem_range.2 hj) (i - j) (List.mem_range.2 (by omega))
    rw [Nat.add_sub_cancel' le] at c
    exact (c u (part_zero.2 hu) y (part_zero.2 hy) x (part_zero.2 hx) e.symm).symm

end LeanKernel.Loft
