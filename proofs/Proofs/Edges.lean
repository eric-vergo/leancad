import Proofs.Halving

/-!
# The course of a curve in a STEP file

This file proves what four tests of a STEP file's edges show: that a piece of a curve does not turn back (`Patch.steady`), that a curve
is cut into such pieces and small ones, and does not turn back from one to the next (`Extent.ahead`), that a curve comes near a point or
does not (`Patch.comes`), and that two surfaces meet along one strand only near a curve (`Patch.crosses`).

A Bernstein polynomial over another with positive coefficients rises where its control values do. For `s ≤ t` its values at
`s` and at `t` differ by a sum over pairs of control values, each taken with a weight that is not negative. So where the legs of a control
polygon are all within a cone about an axis, the way from any point of the curve to any later one is within that cone.

## Main definitions

* `LeanKernel.Leans`: a vector whose angle to another has at least a given cosine.
* `LeanKernel.Steady`: a curve on which the way from each point to each later one is within 29° of its chord.
* `LeanKernel.Patch.Cut`: a part of a curve, cut into pieces.
* `LeanKernel.Extent.Ahead`: pieces of a curve that do not turn back, but for small ones.
* `LeanKernel.Surf.Strand`: two surfaces that meet along at most one strand in a box.

## Main statements

* `LeanKernel.Bez.ev_ahead`: a rational Bernstein polynomial goes back no further than its control values do.
* `LeanKernel.Steady.length_le`: a steady curve is at most 8/7 times as long as its chord.
* `LeanKernel.Patch.steady_spec`: where `Patch.steady` holds, the curve is `Steady`.
* `LeanKernel.Patch.parts_spec`: `Patch.parts` cuts a curve into its pieces.
* `LeanKernel.Extent.ahead_spec`: where `Extent.ahead` holds, the pieces are `Ahead`.
* `LeanKernel.Patch.comes_spec`, `LeanKernel.Patch.comes_not`: a curve that comes near a point, and one that does not.
* `LeanKernel.Patch.crosses_spec`: where `Patch.crosses` holds, each point of the curve is in a box with one `Strand`.

## Tags

Bézier curve, arc length, variation diminishing, transversal, STEP
-/

namespace LeanKernel
open List

namespace Bez

/-! ### Rational Bernstein polynomials that rise -/

variable {α : Type} {s t : ℝ}

theorem ev_map_add (f g : α → ℝ) : ∀ l : List α, ev s t (l.map fun a => f a + g a) = ev s t (l.map f) + ev s t (l.map g)
  | [] => by simp [ev]
  | a :: l => by simp only [map_cons, ev, length_map, ev_map_add f g l]; ring

theorem ev_nonneg (hs : 0 ≤ s) (ht : 0 ≤ t) : ∀ {l : List ℝ}, (∀ a ∈ l, 0 ≤ a) → 0 ≤ ev s t l
  | [], _ => le_rfl
  | a :: l, h => add_nonneg (mul_nonneg (h a mem_cons_self) (pow_nonneg hs _))
      (mul_nonneg ht (ev_nonneg hs ht fun b k => h b (mem_cons_of_mem _ k)))

/-- Against the power of `1 - t`, a polynomial with coefficients that are not negative rises. -/
private theorem ev_later (hs : 0 ≤ s) (st : s ≤ t) (ht : t ≤ 1) : ∀ {l : List ℝ}, (∀ a ∈ l, 0 ≤ a) →
    s * (1 - t) ^ l.length * ev (1 - s) s l ≤ t * (1 - s) ^ l.length * ev (1 - t) t l
  | [], _ => by simp [ev]
  | a :: l, h => by
    have ih := ev_later hs st ht fun b k => h b (mem_cons_of_mem _ k)
    have ha := h a mem_cons_self
    have E := ev_nonneg (s := 1 - s) (t := s) (by linarith) hs fun b k => h b (mem_cons_of_mem _ k)
    have p := pow_nonneg (show (0 : ℝ) ≤ 1 - t by linarith) l.length
    have q := pow_nonneg (show (0 : ℝ) ≤ 1 - s by linarith) l.length
    have one : 0 ≤ (t - s) * (a * ((1 - t) ^ l.length * (1 - s) ^ l.length)) :=
      mul_nonneg (by linarith) (mul_nonneg ha (mul_nonneg p q))
    have two : s * (1 - t) * (s * (1 - t) ^ l.length * ev (1 - s) s l) ≤ t * (1 - s) * (t * (1 - s) ^ l.length * ev (1 - t) t l) :=
      mul_le_mul (by nlinarith) ih (mul_nonneg (mul_nonneg hs p) E) (mul_nonneg (by linarith) (by linarith))
    simp only [ev, length_cons, pow_succ]
    nlinarith

/-- For control values, each with its weight, that never go back by more than `δ`, neither does the quotient of the polynomials. -/
theorem ev_ahead (hs : 0 ≤ s) (st : s ≤ t) (ht : t ≤ 1) {δ : ℝ} (hδ : 0 ≤ δ) : ∀ {l : List (ℝ × ℝ)}, (∀ p ∈ l, 0 ≤ p.1) →
    l.Pairwise (fun p q => p.2 ≤ q.2 + δ) →
    ev (1 - s) s (l.map fun p => p.1 * p.2) * ev (1 - t) t (l.map (·.1)) ≤ ev (1 - t) t (l.map fun p => p.1 * p.2) * ev (1 - s) s (l.map (·.1)) +
      δ * (ev (1 - s) s (l.map (·.1)) * ev (1 - t) t (l.map (·.1)))
  | [], _, _ => by simp [ev]
  | (a, x) :: l, h, k => by
    obtain ⟨k, k'⟩ := pairwise_cons.1 k
    have h' : ∀ p ∈ l, 0 ≤ p.1 := fun p m => h p (mem_cons_of_mem _ m)
    have ha : 0 ≤ a := h _ mem_cons_self
    have ih := ev_ahead hs st ht hδ h' k'
    have G := ev_later hs st ht (l := l.map fun p => p.1 * p.2 + (δ - x) * p.1) fun b m => by
      obtain ⟨p, hp, rfl⟩ := mem_map.1 m
      nlinarith [mul_nonneg (h' p hp) (by linarith [k p hp] : (0 : ℝ) ≤ p.2 + δ - x)]
    rw [ev_map_add, ev_map_add, ev_map_mul, ev_map_mul, length_map] at G
    have nn : ∀ b ∈ l.map (·.1), (0 : ℝ) ≤ b := fun b m => by obtain ⟨p, hp, rfl⟩ := mem_map.1 m; exact h' p hp
    have A := ev_nonneg (s := 1 - s) (t := s) (by linarith) hs nn
    have p := pow_nonneg (show (0 : ℝ) ≤ 1 - t by linarith) l.length
    have q := pow_nonneg (show (0 : ℝ) ≤ 1 - s by linarith) l.length
    have one := mul_le_mul_of_nonneg_left ih (mul_nonneg hs (hs.trans st))
    have two := mul_le_mul_of_nonneg_left G ha
    have three : 0 ≤ δ * (a * ((1 - t) ^ l.length * (s * ev (1 - s) s (l.map (·.1))))) :=
      mul_nonneg hδ (mul_nonneg ha (mul_nonneg p (mul_nonneg hs A)))
    have four : 0 ≤ δ * (a * a * ((1 - s) ^ l.length * (1 - t) ^ l.length)) :=
      mul_nonneg hδ (mul_nonneg (mul_nonneg ha ha) (mul_nonneg q p))
    simp only [map_cons, ev, length_map]
    nlinarith

theorem ev_start (a : ℝ) (l : List ℝ) : ev (1 - 0) 0 (a :: l) = a := by simp [ev]

theorem ev_end : ∀ {l : List ℝ} (h : l ≠ []), ev (1 - 1) 1 l = l.getLast h
  | [a], _ => by simp [ev]
  | a :: b :: l, _ => by
    rw [ev, ev_end (l := b :: l) (by simp)]; simp

end Bez

/-! ### Curves that do not turn back -/

/-- The vector `v` is at an angle to `w` whose cosine is at least `k`, or one of them is zero. -/
def Leans (k : ℝ) (v w : V3 ℝ) : Prop := 0 ≤ v.dot w ∧ k ^ 2 * (v.dot v * w.dot w) ≤ v.dot w ^ 2

/-- On the curve `c` between the parameters 0 and 1, the way from each point to each later one is at an angle to the chord whose cosine is at
least 7/8, and the chord is not zero. -/
def Steady (c : ℝ → V3 ℝ) : Prop :=
  0 < (c 1 - c 0).dot (c 1 - c 0) ∧ ∀ s t, 0 ≤ s → s ≤ t → t ≤ 1 → Leans (7 / 8) (c t - c s) (c 1 - c 0)

section Vectors
variable {k : ℝ} {u v w : V3 ℝ}

private theorem sub_dot (u v w : V3 ℝ) : (u - v).dot w = u.dot w - v.dot w := by
  change (u.x - v.x) * w.x + (u.y - v.y) * w.y + (u.z - v.z) * w.z = _
  simp only [V3.dot]; ring

private theorem dot_swap (v w : V3 ℝ) : v.dot w = w.dot v := by simp only [V3.dot]; ring

private theorem dot_self (v : V3 ℝ) : 0 ≤ v.dot v := by
  simp only [V3.dot]; nlinarith [mul_self_nonneg v.x, mul_self_nonneg v.y, mul_self_nonneg v.z]

private theorem dot_sq (v w : V3 ℝ) : v.dot w ^ 2 ≤ v.dot v * w.dot w := by
  simp only [V3.dot]
  nlinarith [sq_nonneg (v.x * w.y - v.y * w.x), sq_nonneg (v.y * w.z - v.z * w.y), sq_nonneg (v.z * w.x - v.x * w.z)]

theorem Leans.sqrt_le (h : Leans k v w) : k * (√(v.dot v) * √(w.dot w)) ≤ v.dot w := by
  rw [← Real.sqrt_mul (dot_self v)]
  refine (abs_le_of_sq_le_sq' ?_ h.1).2
  rw [mul_pow, Real.sq_sqrt (mul_nonneg (dot_self v) (dot_self w))]
  exact h.2

/-- A vector is in the cone about `w` where it leans no less to `w` than to each vector as long as `k` times `w`. -/
private theorem leans_of_forall (hk : 0 ≤ k) (h : ∀ u : V3 ℝ, u.dot u ≤ k ^ 2 * w.dot w → u.dot v ≤ w.dot v) : Leans k v w := by
  have zero := h ⟨0, 0, 0⟩ (by simpa [V3.dot] using mul_nonneg (sq_nonneg k) (dot_self w))
  have pos : 0 ≤ v.dot w := by rw [dot_swap]; simpa [V3.dot] using zero
  refine ⟨pos, ?_⟩
  rcases (dot_self v).eq_or_lt with e | v0
  · rw [← e, zero_mul, mul_zero]; exact sq_nonneg _
  have a := Real.sqrt_pos.2 v0
  let r := k * √(w.dot w) / √(v.dot v)
  have sm : ∀ x : V3 ℝ, (V3.smul r v).dot x = r * v.dot x := fun x => by simp only [V3.dot, V3.smul]; ring
  have sq : r * v.dot v = k * √(w.dot w) * √(v.dot v) := by
    have := Real.mul_self_sqrt v0.le
    simp only [r]; field_simp; rw [sq, this]
  have i := h (V3.smul r v) (by
    rw [sm, dot_swap, sm, ← mul_assoc, mul_right_comm, sq]
    have : r * √(v.dot v) = k * √(w.dot w) := div_mul_cancel₀ _ a.ne'
    calc k * √(w.dot w) * √(v.dot v) * r = k * √(w.dot w) * (r * √(v.dot v)) := by ring
      _ = k ^ 2 * √(w.dot w) ^ 2 := by rw [this]; ring
      _ ≤ _ := by rw [Real.sq_sqrt (dot_self w)])
  rw [sm, sq, dot_swap w v] at i
  have := pow_le_pow_left₀ (by positivity) i 2
  rw [mul_pow, mul_pow, Real.sq_sqrt (dot_self w), Real.sq_sqrt v0.le] at this
  linarith

end Vectors

/-- A steady curve is at most 8/7 times as long as its chord: so is each polygon with its corners on the curve, one after the other. -/
theorem Steady.length_le {c : ℝ → V3 ℝ} (h : Steady c) {u : ℕ → ℝ} (mono : Monotone u) (mem : ∀ i, u i ∈ Set.Icc 0 1) (n : ℕ) :
    ∑ i ∈ Finset.range n, √((c (u (i + 1)) - c (u i)).dot (c (u (i + 1)) - c (u i))) ≤ 8 / 7 * √((c 1 - c 0).dot (c 1 - c 0)) := by
  obtain ⟨pos, h⟩ := h
  have a := h 0 (u 0) le_rfl (mem 0).1 (mem 0).2 |>.1
  have b := h (u n) 1 (mem n).1 (mem n).2 le_rfl |>.1
  have each := fun i => (h (u i) (u (i + 1)) (mem i).1 (mono i.le_succ) (mem _).2).sqrt_le
  have C := Real.mul_self_sqrt pos.le
  have q := Real.sqrt_pos.2 pos
  have self := sub_dot (c 1) (c 0) (c 1 - c 0)
  generalize c 1 - c 0 = e at *
  simp only [sub_dot _ _ e] at each a b
  have sum := Finset.sum_le_sum fun i (_ : i ∈ Finset.range n) => each i
  rw [Finset.sum_range_sub (fun i => (c (u i)).dot e), ← Finset.mul_sum, ← Finset.sum_mul] at sum
  refine le_of_mul_le_mul_right ?_ q
  nlinarith

namespace Patch
open Bez Grid

variable {p : Patch} {N : List (List RealPole)} {t : ℝ}

/-! ### Pieces of curves -/

/-- The point of a control point. -/
noncomputable def _root_.LeanKernel.RealPole.place (q : RealPole) : V3 ℝ := ⟨q.x / q.w, q.y / q.w, q.z / q.w⟩

/-- A piece of a curve by its control points. -/
private theorem curve_net (hc : ∀ r ∈ p.net, r.length = 1) (h : Forall₂ (Forall₂ Pole.Near) p.net N) :
    ∃ P Q, p.net = P.map ([·]) ∧ N = Q.map ([·]) ∧ Forall₂ Pole.Near P Q := by
  generalize p.net = l at h hc
  induction h with
  | nil => exact ⟨[], [], rfl, rfl, .nil⟩
  | @cons r r' l l' a _ ih =>
    obtain ⟨P, Q, rfl, rfl, k⟩ := ih fun r m => hc r (mem_cons_of_mem _ m)
    obtain ⟨x, rfl⟩ := length_eq_one_iff.1 (hc _ mem_cons_self)
    cases a with
    | cons a b => cases b; exact ⟨x :: P, _ :: Q, rfl, rfl, .cons a k⟩

/-- The control points with the binomial coefficients. -/
private def counted (Q : List RealPole) : List (RealPole × ℕ) := Q.zip (binomials (Q.length - 1))

private theorem counted_fst {Q : List RealPole} (h : Q ≠ []) : (counted Q).map Prod.fst = Q := by
  have := length_pos_of_ne_nil h
  exact map_fst_zip (by rw [(binomials_spec _).1]; omega)

private theorem counted_pos {Q : List RealPole} {a : RealPole × ℕ} (h : a ∈ counted Q) : (0 : ℝ) < a.2 :=
  Nat.cast_pos.2 ((binomials_spec _).2 _ (of_mem_zip h).2)

private theorem val_curve (Q : List RealPole) (f : RealPole → ℝ) (s t : ℝ) : val s t (1 - 0) 0 (realTable (Q.map ([·])) f) =
    ev s t ((counted Q).map fun a => (a.2 : ℝ) * f a.1) := by
  rw [val_table, length_map, counted, zip_map_left, map_map]
  congr 1
  refine map_congr_left fun a ha => ?_
  have w : (((Q.map ([·])).headD [] : List RealPole)).length - 1 = 0 := by cases Q <;> simp
  have o : binomials 0 = [1] := rfl
  simp only [Function.comp, Prod.map, id, w, o, zip_cons_cons, zip_nil_right, map_cons, map_nil, ev, length_nil, pow_zero]
  push_cast; ring

private theorem weight_pos {Q : List RealPole} (h : Q ≠ []) (pos : ∀ q ∈ Q, 0 < q.w) (t0 : 0 ≤ t) (t1 : t ≤ 1) :
    0 < ev (1 - t) t ((counted Q).map fun a => (a.2 : ℝ) * a.1.w) := by
  refine ev_pos (by linarith) t0 (by ring) (by
    rw [Ne, map_eq_nil_iff]; intro e; have := counted_fst h; rw [e] at this; exact h this.symm) fun x hx => ?_
  obtain ⟨a, ha, rfl⟩ := mem_map.1 hx
  exact mul_pos (counted_pos ha) (pos _ (of_mem_zip ha).1)

/-- Along a direction, the point at `t` is the mean of the control points, by their weights at `t`. -/
private theorem dot_spot {Q : List RealPole} (h : Q ≠ []) (pos : ∀ q ∈ Q, 0 < q.w) (e : V3 ℝ) (t0 : 0 ≤ t) (t1 : t ≤ 1) :
    e.dot (spot (Q.map ([·])) t 0) * ev (1 - t) t ((counted Q).map fun a => (a.2 : ℝ) * a.1.w) =
      ev (1 - t) t ((counted Q).map fun a => (a.2 : ℝ) * a.1.w * e.dot a.1.place) := by
  have W := (weight_pos h pos t0 t1).ne'
  have each : ((counted Q).map fun a => (a.2 : ℝ) * a.1.w * e.dot a.1.place) =
      (counted Q).map fun a => e.x * ((a.2 : ℝ) * a.1.x) + e.y * ((a.2 : ℝ) * a.1.y) + e.z * ((a.2 : ℝ) * a.1.z) :=
    map_congr_left fun a ha => by
      have := (pos _ (of_mem_zip ha).1).ne'
      simp only [V3.dot, RealPole.place]; field_simp
  rw [each, ev_map_add (fun a : RealPole × ℕ => e.x * ((a.2 : ℝ) * a.1.x) + e.y * ((a.2 : ℝ) * a.1.y)), ev_map_add, ev_map_mul, ev_map_mul, ev_map_mul]
  simp only [spot, val_curve, V3.dot]
  field_simp

/-- A curve starts and ends at its first and its last control point. -/
private theorem spot_ends {Q : List RealPole} (h : Q ≠ []) :
    spot (Q.map ([·])) 0 0 = (Q.head h).place ∧ spot (Q.map ([·])) 1 0 = (Q.getLast h).place := by
  have ne : counted Q ≠ [] := fun e => h (by rw [← counted_fst h, e]; rfl)
  have first : ∀ f : RealPole × ℕ → ℝ, ev (1 - 0) 0 ((counted Q).map f) = f ((counted Q).head ne) := fun f => by
    revert ne
    generalize counted Q = l
    intro ne
    cases l with
    | nil => exact absurd rfl ne
    | cons a l => rw [map_cons, ev_start]; simp
  have last : ∀ f : RealPole × ℕ → ℝ, ev (1 - 1) 1 ((counted Q).map f) = f ((counted Q).getLast ne) := fun f => by
    rw [ev_end (by simpa using ne), getLast_map]
  have a : ((counted Q).head ne).1 = Q.head h := by
    have : ((counted Q).map Prod.fst).head (by simpa using ne) = Q.head h := by simp only [counted_fst h]
    rwa [head_map] at this
  have b : ((counted Q).getLast ne).1 = Q.getLast h := by
    have : ((counted Q).map Prod.fst).getLast (by simpa using ne) = Q.getLast h := by simp only [counted_fst h]
    rwa [getLast_map] at this
  have i := (counted_pos (head_mem ne)).ne'
  have j := (counted_pos (getLast_mem ne)).ne'
  constructor
  · simp only [spot, val_curve, first, a, RealPole.place, mul_div_mul_left _ _ i]
  · simp only [spot, val_curve, last, b, RealPole.place, mul_div_mul_left _ _ j]

/-- What the control points of a piece of a curve give: the points themselves, and their places. -/
private theorem curve_places (hp : p.IsCurve) (h : Forall₂ (Forall₂ Pole.Near) p.net N) : ∃ Q : List RealPole, ∃ hQ : Q ≠ [],
    N = Q.map ([·]) ∧ (∀ q ∈ Q, 0 < q.w) ∧ 2 ≤ Q.length ∧ Forall₂ (V3.Rel Iv.Holds) p.places (Q.map RealPole.place) ∧
      spot N 0 0 = (Q.head hQ).place ∧ spot N 1 0 = (Q.getLast hQ).place := by
  have S := sound_real hp.sound h
  have low := sound_pos hp.sound
  obtain ⟨P, Q, eP, rfl, near⟩ := curve_net hp.row h
  have hQ : Q ≠ [] := fun e => S.rows (by rw [e]; rfl)
  have pos : ∀ q ∈ Q, 0 < q.w := fun q hq => S.pos _ (mem_map_of_mem hq) _ mem_cons_self
  refine ⟨Q, hQ, rfl, pos, ?_, ?_, spot_ends hQ⟩
  · have := hp.two; rw [eP, length_map, near.length_eq] at this; exact this
  rw [places, eP, map_map, forall₂_map_left_iff, forall₂_map_right_iff]
  have low : ∀ q ∈ P, 0 < q.w.lo := fun q hq => low _ (by rw [eP]; exact mem_map_of_mem hq) _ mem_cons_self
  clear * - near low
  induction near with
  | nil => exact .nil
  | cons a _ ih => exact .cons (place_spec a (low _ mem_cons_self)) (ih fun q m => low q (mem_cons_of_mem _ m))

private theorem rel_headD {α β : Type} {R : α → β → Prop} {d : α} {l : List α} {L : List β} (h : Forall₂ R l L) (hL : L ≠ []) :
    R (l.headD d) (L.head hL) := by
  cases h with
  | nil => exact absurd rfl hL
  | cons a _ => exact a

private theorem rel_getLastD {α β : Type} {R : α → β → Prop} {d : α} {l : List α} {L : List β} (h : Forall₂ R l L) (hL : L ≠ []) :
    R (l.getLastD d) (L.getLast hL) := by
  have e := h.length_eq
  have n := length_pos_of_ne_nil hL
  have k := h.get (i := l.length - 1) (by omega) (by omega)
  rw [getLast_eq_getElem, getLastD_eq_getLast?, getLast?_eq_getElem?, getElem?_eq_getElem (by omega)]
  simpa [e] using k

/-- The first and the last control point of a piece of a curve are its ends. -/
private theorem ends_spec (hp : p.IsCurve) (h : Forall₂ (Forall₂ Pole.Near) p.net N) :
    p.first.place.Rel Iv.Holds (spot N 0 0) ∧ p.last.place.Rel Iv.Holds (spot N 1 0) := by
  have S := sound_real hp.sound h
  have low := sound_pos hp.sound
  obtain ⟨P, Q, eP, rfl, near⟩ := curve_net hp.row h
  have hQ : Q ≠ [] := fun e => S.rows (by rw [e]; rfl)
  have hP : P ≠ [] := fun e => by subst e; cases near; exact hQ rfl
  have pos : ∀ q ∈ Q, 0 < q.w := fun q hq => S.pos _ (mem_map_of_mem hq) _ mem_cons_self
  have low : ∀ q ∈ P, 0 < q.w.lo := fun q hq => low _ (by rw [eP]; exact mem_map_of_mem hq) _ mem_cons_self
  obtain ⟨a, b⟩ := spot_ends hQ
  have f : p.first = P.headD default := by rw [Patch.first, eP]; cases P <;> rfl
  have g : p.last = P.getLastD default := by
    rw [Patch.last, eP, getLastD_eq_getLast?, getLastD_eq_getLast?, getLastD_eq_getLast?, getLast?_map, getLast?_eq_some_getLast hP]; rfl
  have mf : P.headD default ∈ P := by cases P with | nil => exact absurd rfl hP | cons a l => exact mem_cons_self
  have mg : P.getLastD default ∈ P := by rw [getLastD_eq_getLast?, getLast?_eq_some_getLast hP]; exact getLast_mem hP
  rw [a, b, f, g]
  exact ⟨place_spec (rel_headD near hQ) (low _ mf), place_spec (rel_getLastD near hQ) (low _ mg)⟩

private theorem chord_spec (hp : p.IsCurve) (h : Forall₂ (Forall₂ Pole.Near) p.net N) : p.chord.Rel Iv.Holds (spot N 1 0 - spot N 0 0) := by
  obtain ⟨Q, hQ, -, -, -, near, a, b⟩ := curve_places hp h
  have ne : Q.map RealPole.place ≠ [] := by simpa using hQ
  have i := rel_headD (d := default) near ne
  have j := rel_getLastD (d := default) near ne
  rw [head_map, ← a] at i
  rw [getLast_map, ← b] at j
  exact holds_alike.sub3 j i

/-! ### Going ahead -/

theorem seven_eighths : ((mkRat 7 8 : ℚ) : ℝ) = 7 / 8 := by rw [Rat.mkRat_eq_div]; norm_num

theorem one_half : ((mkRat 1 2 : ℚ) : ℝ) = 1 / 2 := by rw [Rat.mkRat_eq_div]; norm_num

theorem slight_spec {k : ℚ} {v w : V3 Iv} {V W : V3 ℝ} (hv : v.Rel Iv.Holds V) (hw : w.Rel Iv.Holds W) (h : slight k v w = true) :
    Leans k V W := by
  simp only [slight, ge_iff_le, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h₀, h₁⟩ := h
  have a : (0 : ℝ) ≤ (v.dot w).lo := by exact_mod_cast h₀
  have b : (k : ℝ) * k * ((v.dot v).hi * (w.dot w).hi) ≤ (v.dot w).lo * (v.dot w).lo := by exact_mod_cast h₁
  have x := (holds_alike.dot hv hw).1
  have y := (holds_alike.dot hv hv).2
  have z := (holds_alike.dot hw hw).2
  refine ⟨a.trans x, ?_⟩
  calc (k : ℝ) ^ 2 * (V.dot V * W.dot W) ≤ k ^ 2 * ((v.dot v).hi * (w.dot w).hi) :=
        mul_le_mul_of_nonneg_left (mul_le_mul y z (dot_self W) ((dot_self V).trans y)) (sq_nonneg _)
    _ ≤ (v.dot w).lo * (v.dot w).lo := by rw [sq]; exact b
    _ ≤ _ := by rw [sq]; exact mul_self_le_mul_self a x

/-- A curve goes on along a line if its control points do. -/
private theorem spot_le {Q : List RealPole} (h : Q ≠ []) (pos : ∀ q ∈ Q, 0 < q.w) {e : V3 ℝ}
    (k : (Q.map RealPole.place).Pairwise fun x y => e.dot x ≤ e.dot y) {s : ℝ} (s0 : 0 ≤ s) (st : s ≤ t) (t1 : t ≤ 1) :
    e.dot (spot (Q.map ([·])) s 0) ≤ e.dot (spot (Q.map ([·])) t 0) := by
  have m := ev_ahead s0 st t1 le_rfl (l := (counted Q).map fun a => ((a.2 : ℝ) * a.1.w, e.dot a.1.place)) (fun x hx => by
    obtain ⟨a, ha, rfl⟩ := mem_map.1 hx
    exact (mul_pos (counted_pos ha) (pos _ (of_mem_zip ha).1)).le) (by
    rw [← counted_fst h, map_map, pairwise_map] at k
    exact pairwise_map.2 (k.imp fun {a b} k => by rw [add_zero]; exact k))
  simp only [map_map, Function.comp_def] at m
  rw [← dot_spot h pos e s0 (st.trans t1), ← dot_spot h pos e (s0.trans st) t1] at m
  have a := weight_pos h pos s0 (st.trans t1)
  have b := weight_pos h pos (s0.trans st) t1
  refine le_of_mul_le_mul_right ?_ (mul_pos a b)
  linarith

private theorem legs_spec {l : List (V3 Iv)} {Y : List (V3 ℝ)} (h : Forall₂ (V3.Rel Iv.Holds) l Y) {k : ℚ} {c : V3 Iv} {C : V3 ℝ}
    (hc : c.Rel Iv.Holds C) : (∀ a ∈ l.zip (l.drop 1), slight k (a.2 - a.1) c = true) → Y.IsChain fun x y => Leans k (y - x) C := by
  induction h with
  | nil => intro _; exact .nil
  | @cons a x l Y ax t ih =>
    intro all
    cases t with
    | nil => exact .singleton _
    | @cons b y l Y bY t =>
      rw [drop_one, tail_cons, zip_cons_cons, forall_mem_cons] at all
      exact .cons_cons (slight_spec (holds_alike.sub3 bY ax) hc all.1) (ih (by simpa using all.2))

/-- Where `steady` holds, the curve is `Steady`. -/
theorem steady_spec (hp : p.IsCurve) (h : Forall₂ (Forall₂ Pole.Near) p.net N) (ok : p.steady = true) : Steady fun t => spot N t 0 := by
  have hC := chord_spec hp h
  rw [steady, Bool.and_eq_true, decide_eq_true_eq, all_eq_true] at ok
  obtain ⟨long, ok⟩ := ok
  obtain ⟨Q, hQ, rfl, pos, -, near, -, -⟩ := curve_places hp h
  have legs := legs_spec near hC (fun a ha => ok a ha)
  rw [seven_eighths] at legs
  refine ⟨lt_of_lt_of_le (by exact_mod_cast long) (holds_alike.dot hC hC).1, fun s t hs st ht => ?_⟩
  dsimp only
  generalize spot (Q.map ([·])) 1 0 - spot (Q.map ([·])) 0 0 = C at legs
  refine leans_of_forall (by norm_num) fun u hu => ?_
  have m := spot_le (e := C - u) hQ pos (by
    refine (legs.imp fun {x y} (l : Leans _ (y - x) C) => ?_ : (Q.map RealPole.place).IsChain fun x y => (C - u).dot x ≤ (C - u).dot y).pairwise
    have k := l.2
    have i := (abs_le_of_sq_le_sq' (((dot_sq u (y - x)).trans (mul_le_mul_of_nonneg_right hu (dot_self _))).trans
      (by linarith : _ ≤ (y - x).dot C ^ 2)) l.1).2
    rw [dot_swap u, sub_dot, sub_dot] at i
    rw [sub_dot, sub_dot, dot_swap C, dot_swap u, dot_swap C, dot_swap u]
    linarith) hs st ht
  rw [sub_dot, sub_dot, dot_swap C, dot_swap u, dot_swap C, dot_swap u] at m
  rw [dot_swap u, dot_swap C, sub_dot, sub_dot]
  linarith

/-- The pieces `l` are the curve `c` between the parameters `a` and `b`, one after the other. -/
inductive Cut (c : ℝ → V3 ℝ) : ℝ → ℝ → List Patch → Prop
  | one {a b : ℝ} {p : Patch} {N : List (List RealPole)} (ab : a < b) (hp : p.IsCurve) (h : Forall₂ (Forall₂ Pole.Near) p.net N)
      (e : ∀ t, spot N t 0 = c (a + t * (b - a))) : Cut c a b [p]
  | append {a m b : ℝ} {l l' : List Patch} (h : Cut c a m l) (h' : Cut c m b l') : Cut c a b (l ++ l')

/-- `parts` cuts a curve into its pieces. -/
theorem parts_spec {m : ℚ} {c : ℝ → V3 ℝ} : ∀ {n : ℕ} {p : Patch} {N : List (List RealPole)} {a b : ℝ}, a < b → p.IsCurve →
    Forall₂ (Forall₂ Pole.Near) p.net N → (∀ t, spot N t 0 = c (a + t * (b - a))) → Cut c a b (parts m n p) := by
  intro n
  induction n with
  | zero => intro p N a b ab hp h e; exact .one ab hp h e
  | succ n ih =>
    intro p N a b ab hp h e
    rw [parts]
    split_ifs
    · exact .one ab hp h e
    · obtain ⟨x, y, N₁, N₂, h₁, h₂, k⟩ := halves_curve hp h
      refine .append (m := (a + b) / 2) (ih (by linarith) x h₁ fun t => ?_) (ih (by linarith) y h₂ fun t => ?_)
      · rw [(k t).1, e]; congr 1; ring
      · rw [(k t).2, e]; congr 1; ring

/-- Every piece of a cut curve is one. -/
theorem Cut.isCurve {c : ℝ → V3 ℝ} {a b : ℝ} {l : List Patch} (h : Cut c a b l) : ∀ p ∈ l, p.IsCurve := by
  induction h with
  | one _ hp => simpa using hp
  | append _ _ i j => exact fun p hp => (mem_append.1 hp).elim (i p) (j p)

end Patch

namespace Extent
open Patch

/-- Pieces of a curve that do not turn back, but for those no wider than `m`: each other piece is `Steady`; where only such small pieces are
between two others, the chords of these are less than 60° apart; the way from the start of such small pieces to the end of the next other
one is within 29° of its chord; and small pieces that follow each other stay within `m` of the start of the first, along each axis. -/
structure Ahead (m : ℚ) (l : List Patch) : Prop where
  steady : ∀ p ∈ l, m < p.wide → ∀ N, Forall₂ (Forall₂ Pole.Near) p.net N → Steady fun t => spot N t 0
  turn : ∀ u a small b v, l = u ++ a :: (small ++ b :: v) → m < a.wide → (∀ p ∈ small, p.wide ≤ m) → m < b.wide →
    ∀ N M, Forall₂ (Forall₂ Pole.Near) a.net N → Forall₂ (Forall₂ Pole.Near) b.net M →
      Leans (1 / 2) (spot N 1 0 - spot N 0 0) (spot M 1 0 - spot M 0 0)
  on : ∀ u o small b v, l = u ++ o :: (small ++ b :: v) → (∀ a ∈ u.getLast?, m < a.wide) → (∀ p ∈ o :: small, p.wide ≤ m) → m < b.wide →
    ∀ N M, Forall₂ (Forall₂ Pole.Near) o.net N → Forall₂ (Forall₂ Pole.Near) b.net M →
      Leans (7 / 8) (spot M 1 0 - spot N 0 0) (spot M 1 0 - spot M 0 0)
  near : ∀ u o small v, l = u ++ o :: (small ++ v) → (∀ a ∈ u.getLast?, m < a.wide) → (∀ p ∈ o :: small, p.wide ≤ m) →
    ∀ p ∈ o :: small, ∀ q ∈ p.points, ∀ N, Forall₂ (Forall₂ Pole.Near) o.net N →
      |q.x - (spot N 0 0).x| ≤ m ∧ |q.y - (spot N 0 0).y| ≤ m ∧ |q.z - (spot N 0 0).z| ≤ m

section Strides
variable {m : ℚ}

private theorem strides_small {b : Patch} {v : List Patch} (hb : m < b.wide) : ∀ {small s : List Patch}, (∀ p ∈ small, p.wide ≤ m) →
    strides m s (small ++ b :: v) = (s.reverse ++ small, b) :: strides m [] v
  | [], s, _ => by rw [nil_append, strides, ite_eq_right (not_le.2 hb), append_nil]
  | p :: small, s, h => by
    rw [cons_append, strides, ite_eq_left (h p mem_cons_self), strides_small hb fun q hq => h q (mem_cons_of_mem _ hq), reverse_cons,
      append_assoc, singleton_append]

private theorem strides_long {a : Patch} {w : List Patch} (ha : m < a.wide) : ∀ {u s : List Patch},
    ∃ X q, strides m s (u ++ a :: w) = X ++ (q, a) :: strides m [] w
  | [], s => ⟨[], s.reverse, by rw [nil_append, strides, ite_eq_right (not_le.2 ha), nil_append]⟩
  | p :: u, s => by
    rw [cons_append, strides]
    split_ifs
    · exact strides_long ha
    · obtain ⟨X, q, e⟩ := strides_long (w := w) ha (u := u) (s := [])
      exact ⟨(s.reverse, p) :: X, q, by rw [e, cons_append]⟩

/-- After a piece wider than `m`, the strides start anew. -/
private theorem strides_after {u w : List Patch} (hu : ∀ a ∈ u.getLast?, m < a.wide) : ∃ X, strides m [] (u ++ w) = X ++ strides m [] w := by
  rcases eq_nil_or_concat u with rfl | ⟨u, a, rfl⟩
  · exact ⟨[], rfl⟩
  · obtain ⟨X, q, e⟩ := strides_long (w := w) (hu a (by simp)) (u := u) (s := [])
    exact ⟨X ++ [(q, a)], by rw [concat_eq_append, append_assoc, singleton_append, e, append_assoc, singleton_append]⟩

private theorem gathered_long {a : Patch} {w : List Patch} (ha : m < a.wide) : ∀ {u : List Patch} {s : Option (V3 Iv)},
    gathered m s (u ++ a :: w) = true → gathered m none w = true
  | [], s, h => by rwa [nil_append, gathered, ite_eq_right (not_le.2 ha)] at h
  | p :: u, s, h => by
    rw [cons_append, gathered] at h
    split_ifs at h
    · exact gathered_long ha (Bool.and_eq_true _ _ ▸ h).2
    · exact gathered_long ha h

private theorem gathered_after {u w : List Patch} (hu : ∀ a ∈ u.getLast?, m < a.wide) (h : gathered m none (u ++ w) = true) :
    gathered m none w = true := by
  rcases eq_nil_or_concat u with rfl | ⟨u, a, rfl⟩
  · exact h
  · rw [concat_eq_append, append_assoc, singleton_append] at h
    exact gathered_long (hu a (by simp)) h

private theorem gathered_spec {o : V3 Iv} {O : V3 ℝ} (hO : o.Rel Iv.Holds O) {v : List Patch} : ∀ {small : List Patch},
    (∀ p ∈ small, p.wide ≤ m) → (∀ p ∈ small, p.sound = true) → gathered m (some o) (small ++ v) = true →
    ∀ p ∈ small, ∀ q ∈ p.points, |q.x - O.x| ≤ m ∧ |q.y - O.y| ≤ m ∧ |q.z - O.z| ≤ m
  | [], _, _, _ => by simp
  | p :: small, w, hs, h => by
    rw [cons_append, gathered, ite_eq_left (w p mem_cons_self), Bool.and_eq_true] at h
    refine forall_mem_cons.2 ⟨fun q hq => ?_, gathered_spec hO (fun p hp => w p (mem_cons_of_mem _ hp)) (fun p hp => hs p (mem_cons_of_mem _ hp)) h.2⟩
    have D := holds_alike.sub3 (points_spec (hs p mem_cons_self) hq) hO
    have k := h.1
    simp only [Option.getD_some, all_cons, all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at k
    have one : ∀ {I : Iv} {x : ℝ}, I.Holds x → -m ≤ I.lo ∧ I.hi ≤ m → |x| ≤ m := fun {I x} hx c => by
      have a : -(m : ℝ) ≤ I.lo := by exact_mod_cast c.1
      have b : (I.hi : ℝ) ≤ m := by exact_mod_cast c.2
      exact abs_le.2 ⟨a.trans hx.1, hx.2.trans b⟩
    exact ⟨one D.1 k.1, one D.2.1 k.2.1, one D.2.2 k.2.2⟩

private theorem pair_mem {α : Type} (x y : α) (Z : List α) : ∀ X : List α, (x, y) ∈ (X ++ x :: y :: Z).zip ((X ++ x :: y :: Z).drop 1)
  | [] => by simp
  | [a] => by simp
  | a :: b :: X => by
    have := pair_mem x y Z (b :: X)
    simp only [cons_append, drop_one, tail_cons, zip_cons_cons] at this ⊢
    exact mem_cons_of_mem _ this

end Strides

/-- Where `ahead` holds, the parts into which it cuts the pieces of a curve, as `Patch.parts_spec` tells, are `Ahead`. -/
theorem ahead_spec {d : ℚ} {l : List Patch} (hl : ∀ p ∈ l.flatMap (parts (fine d) 8), p.IsCurve) (ok : ahead d l = true) :
    Ahead (fine d) (l.flatMap (parts (fine d) 8)) := by
  rw [ahead] at ok
  dsimp only at ok
  generalize l.flatMap (parts (fine d) 8) = l at hl ok
  generalize fine d = m at ok ⊢
  simp only [Bool.and_eq_true, all_eq_true] at ok
  obtain ⟨⟨each, gather⟩, pairs⟩ := ok
  refine ⟨fun p hp long N h => ?_, ?_, ?_, ?_⟩
  · obtain ⟨u, v, rfl⟩ := append_of_mem hp
    obtain ⟨X, q, e⟩ := strides_long (w := v) long (u := u) (s := [])
    exact steady_spec (hl _ hp) h (each (q, p) (by rw [e]; simp)).1
  · rintro u a small b v rfl ha hs hb N M hN hM
    obtain ⟨X, q, e⟩ := strides_long (w := small ++ b :: v) ha (u := u) (s := [])
    rw [strides_small hb hs] at e
    have k := pairs ((q, a), (small, b)) (by rw [e]; exact pair_mem _ _ _ X)
    dsimp only at k
    have := slight_spec (chord_spec (hl a (by simp)) hN) (chord_spec (hl b (by simp)) hM) k
    rwa [one_half] at this
  · rintro u o small b v rfl hu hs hb N M hN hM
    obtain ⟨X, e⟩ := strides_after (w := o :: small ++ b :: v) hu
    rw [strides_small hb hs, reverse_nil, nil_append] at e
    have k := (each (o :: small, b) (by rw [← cons_append, e]; simp)).2
    simp only [stride, head?_cons, Option.getD_some] at k
    have := slight_spec (holds_alike.sub3 (ends_spec (hl b (by simp)) hM).2 (ends_spec (hl o (by simp)) hN).1) (chord_spec (hl b (by simp)) hM) k
    rwa [seven_eighths] at this
  · rintro u o small v rfl hu hs p hp q hq N hN
    have g := gathered_after hu gather
    have O := (ends_spec (hl o (by simp)) hN).1
    refine gathered_spec O (v := v) hs (fun p hp => (hl p (by simp only [mem_append, mem_cons] at hp ⊢; tauto)).sound) ?_ p hp q hq
    rw [gathered, ite_eq_left (hs o mem_cons_self)] at g
    rw [cons_append, gathered, ite_eq_left (hs o mem_cons_self)]
    exact g

end Extent

namespace Patch
open Bez Grid

variable {p : Patch} {N : List (List RealPole)} {t : ℝ}

/-! ### Coming near a point -/

private theorem apart_of_far {b q : Iv} {d : ℚ} {x y : ℝ} (hx : b.Holds x) (hy : q.Holds y)
    (h : (decide (b.hi + d < q.lo) || decide (q.hi < b.lo - d)) = true) : (d : ℝ) < |x - y| := by
  rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h
  rcases h with h | h
  · have : ((b.hi : ℚ) : ℝ) + d < q.lo := by exact_mod_cast h
    rw [lt_abs]; right; linarith [hx.2, hy.1]
  · have : ((q.hi : ℚ) : ℝ) < b.lo - d := by exact_mod_cast h
    rw [lt_abs]; left; linarith [hx.1, hy.2]

/-- Where `comes` is `some false`, no point of the pieces is within `d` of the point. -/
theorem comes_not {q : V3 Iv} {y : V3 ℝ} (hy : q.Rel Iv.Holds y) {d : ℚ} : ∀ {n : ℕ} {l : List Patch} {told : Bool},
    (∀ p ∈ l, p.sound = true) → comes q d n l told = some false → told = true ∧
      ∀ p ∈ l, ∀ x ∈ p.points, (d : ℝ) < √((x.x - y.x) ^ 2 + (x.y - y.y) ^ 2 + (x.z - y.z) ^ 2) := by
  intro n
  induction n with
  | zero => intro l told _ h; cases l <;> cases told <;> simp_all [comes]
  | succ n ih =>
    intro l told hl h
    cases l with
    | nil => cases told <;> simp_all [comes]
    | cons p l =>
      obtain ⟨hp, hl⟩ := forall_mem_cons.1 hl
      unfold comes at h
      dsimp only at h
      split_ifs at h with _ c
      · cases h
      · obtain ⟨i, j⟩ := ih hl h
        refine ⟨i, forall_mem_cons.2 ⟨fun x hx => ?_, j⟩⟩
        have b := points_spec hp hx
        rw [Bool.or_eq_true, Bool.or_eq_true] at c
        rcases c with (c | c) | c
        · exact (apart_of_far b.1 hy.1 c).trans_le (Real.abs_le_sqrt (by nlinarith [sq_nonneg (x.y - y.y), sq_nonneg (x.z - y.z)]))
        · exact (apart_of_far b.2.1 hy.2.1 c).trans_le (Real.abs_le_sqrt (by nlinarith [sq_nonneg (x.x - y.x), sq_nonneg (x.z - y.z)]))
        · exact (apart_of_far b.2.2 hy.2.2 c).trans_le (Real.abs_le_sqrt (by nlinarith [sq_nonneg (x.x - y.x), sq_nonneg (x.y - y.y)]))
      · exact absurd (ih hl h).1 (by simp)
      · obtain ⟨a, b⟩ := halves_sound hp
        obtain ⟨i, j⟩ := ih (forall_mem_cons.2 ⟨a, forall_mem_cons.2 ⟨b, hl⟩⟩) h
        rw [forall_mem_cons, forall_mem_cons] at j
        exact ⟨i, forall_mem_cons.2 ⟨fun x hx => (halves_spec hp hx).elim (j.1 x) (j.2.1 x), j.2.2⟩⟩

private theorem near_of_within {a : Pole} {r : RealPole} (h : a.Near r) (l : 0 < a.w.lo) {q : V3 Iv} {y : V3 ℝ} (hy : q.Rel Iv.Holds y)
    {d : ℚ} (c : (a.place - q).long.hi ≤ d) :
    √((r.place.x - y.x) ^ 2 + (r.place.y - y.y) ^ 2 + (r.place.z - y.z) ^ 2) ≤ d := by
  have k := place_spec h l
  have D : (a.place - q).Rel Iv.Holds (r.place - y) := ⟨Iv.holds_sub k.1 hy.1, Iv.holds_sub k.2.1 hy.2.1, Iv.holds_sub k.2.2 hy.2.2⟩
  have m := (Iv.sqrtOfSquare_spec Iv.bits (holds_alike.dot D D)
    (by simp only [V3.dot]; nlinarith [mul_self_nonneg (r.place - y).x, mul_self_nonneg (r.place - y).y, mul_self_nonneg (r.place - y).z])).2
  have e : (r.place - y).dot (r.place - y) = (r.place.x - y.x) ^ 2 + (r.place.y - y.y) ^ 2 + (r.place.z - y.z) ^ 2 := by
    change (r.place.x - y.x) * (r.place.x - y.x) + (r.place.y - y.y) * (r.place.y - y.y) + (r.place.z - y.z) * (r.place.z - y.z) = _; ring
  rw [← e]
  exact m.trans (by exact_mod_cast c)

/-- Where `comes` is `some true`, one of the curves has a point within `d` of the point, whichever curves the pieces enclose. -/
theorem comes_spec {q : V3 Iv} {y : V3 ℝ} (hy : q.Rel Iv.Holds y) {d : ℚ} : ∀ {n : ℕ} {l : List Patch} {told : Bool}
    {L : List (List (List RealPole))}, (∀ p ∈ l, p.IsCurve) →
    Forall₂ (fun p N => Forall₂ (Forall₂ Pole.Near) p.net N) l L → comes q d n l told = some true →
    ∃ N ∈ L, ∃ t ∈ Set.Icc (0 : ℝ) 1,
      √(((spot N t 0).x - y.x) ^ 2 + ((spot N t 0).y - y.y) ^ 2 + ((spot N t 0).z - y.z) ^ 2) ≤ d := by
  intro n
  induction n with
  | zero => intro l told L _ _ h; cases l <;> cases told <;> simp_all [comes]
  | succ n ih =>
    intro l told L hl hL h
    cases hL with
    | nil => cases told <;> simp_all [comes]
    | @cons p N l L k hL =>
      obtain ⟨hp, hl⟩ := forall_mem_cons.1 hl
      have later : (∃ N ∈ L, ∃ t ∈ Set.Icc (0 : ℝ) 1, √(((spot N t 0).x - y.x) ^ 2 + ((spot N t 0).y - y.y) ^ 2 + ((spot N t 0).z - y.z) ^ 2) ≤ d) →
          ∃ N' ∈ N :: L, ∃ t ∈ Set.Icc (0 : ℝ) 1, √(((spot N' t 0).x - y.x) ^ 2 + ((spot N' t 0).y - y.y) ^ 2 + ((spot N' t 0).z - y.z) ^ 2) ≤ d :=
        fun ⟨N, m, r⟩ => ⟨N, mem_cons_of_mem _ m, r⟩
      unfold comes at h
      dsimp only at h
      split_ifs at h with c
      · have S := sound_real hp.sound k
        have low := sound_pos hp.sound
        obtain ⟨P, Q, eP, rfl, near⟩ := curve_net hp.row k
        have hQ : Q ≠ [] := fun e => S.rows (by rw [e]; rfl)
        have hP : P ≠ [] := fun e => hQ (by rw [e] at near; cases near; rfl)
        have pos : ∀ q ∈ Q, 0 < q.w := fun q hq => S.pos _ (mem_map_of_mem hq) _ mem_cons_self
        have low : ∀ q ∈ P, 0 < q.w.lo := fun q hq => low _ (by rw [eP]; exact mem_map_of_mem hq) _ mem_cons_self
        obtain ⟨a, b⟩ := spot_ends hQ
        have hf : p.first = P.head hP := by
          rw [first, eP]; cases P with | nil => exact absurd rfl hP | cons x l => rfl
        have hz : p.last = P.getLast hP := by
          simp [last, eP, getLastD_eq_getLast?, getLast?_eq_some_getLast hP]
        have ends : (P.head hP).Near (Q.head hQ) ∧ (P.getLast hP).Near (Q.getLast hQ) := by
          clear * - near
          induction near with
          | nil => exact absurd rfl hP
          | cons a k ih =>
            refine ⟨a, ?_⟩
            cases k with
            | nil => exact a
            | cons a' k => rw [getLast_cons (cons_ne_nil _ _), getLast_cons (cons_ne_nil _ _)]; exact (ih (cons_ne_nil _ _) (cons_ne_nil _ _)).2
        rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq] at c
        rcases c with c | c
        · exact ⟨_, mem_cons_self, 0, ⟨le_rfl, zero_le_one⟩, by rw [a]; exact near_of_within ends.1 (low _ (head_mem _)) hy (hf ▸ c)⟩
        · exact ⟨_, mem_cons_self, 1, ⟨zero_le_one, le_rfl⟩, by rw [b]; exact near_of_within ends.2 (low _ (getLast_mem _)) hy (hz ▸ c)⟩
      · exact later (ih hl hL h)
      · exact later (ih hl hL h)
      · obtain ⟨c₁, c₂, N₁, N₂, h₁, h₂, eq⟩ := halves_curve hp k
        obtain ⟨N', m, t, ⟨t0, t1⟩, r⟩ := ih (forall_mem_cons.2 ⟨c₁, forall_mem_cons.2 ⟨c₂, hl⟩⟩)
          (.cons h₁ (.cons h₂ hL)) h
        rcases mem_cons.1 m with rfl | m
        · rw [(eq t).1] at r; exact ⟨N, mem_cons_self, _, ⟨by linarith, by linarith⟩, r⟩
        rcases mem_cons.1 m with rfl | m
        · rw [(eq t).2] at r; exact ⟨N, mem_cons_self, _, ⟨by linarith, by linarith⟩, r⟩
        · exact ⟨N', mem_cons_of_mem _ m, t, ⟨t0, t1⟩, r⟩

/-! ### Surfaces that cross -/

/-- In the box `b` the surfaces `s` and `t` meet along one strand at most: along some direction, no two of their common points are
level. -/
def _root_.LeanKernel.Surf.Strand (s t : Surf) (b : V3 Iv) : Prop := ∃ e : V3 ℝ, ∀ q r : V3 ℝ, b.Rel Iv.Holds q → b.Rel Iv.Holds r →
  s.poly q = 0 → t.poly q = 0 → s.poly r = 0 → t.poly r = 0 → e.dot q = e.dot r → q = r

/-- Where `crosses` holds, each point of the pieces is in a box in which the surfaces meet along one strand at most. -/
theorem crosses_spec {s t : Surf} (hs : s.Fit) (ht : t.Fit) {m : ℚ} : ∀ {n : ℕ} {way : Option Bool} {l : List Patch}, (∀ p ∈ l, p.sound = true) →
    crosses s t m way n l = true → ∀ p ∈ l, ∀ q ∈ p.points, ∃ b : V3 Iv, b.Rel Iv.Holds q ∧ s.Strand t b := by
  intro n
  induction n with
  | zero => intro way l _ h; cases l <;> simp_all [crosses]
  | succ n ih =>
    intro way l hl h
    cases l with
    | nil => simp
    | cons p l =>
      obtain ⟨hp, hl⟩ := forall_mem_cons.1 hl
      unfold crosses at h
      dsimp only at h
      have halved : ∀ {way}, crosses s t m way n (p.halves.1 :: p.halves.2 :: l) = true →
          ∀ r ∈ p :: l, ∀ q ∈ r.points, ∃ b : V3 Iv, b.Rel Iv.Holds q ∧ s.Strand t b := fun h => by
        obtain ⟨a, b⟩ := halves_sound hp
        have j := ih (forall_mem_cons.2 ⟨a, forall_mem_cons.2 ⟨b, hl⟩⟩) h
        rw [forall_mem_cons, forall_mem_cons] at j
        exact forall_mem_cons.2 ⟨fun q hq => (halves_spec hp hq).elim (j.1 q) (j.2.1 q), j.2.2⟩
      by_cases c : 0 < (((s.gradOver p.box).cross (t.gradOver p.box)).dot
          ((V3.iv (s.gradOver p.box).mid).cross (V3.iv (t.gradOver p.box).mid))).lo
      · rw [ite_eq_left c] at h
        suffices S : s.Strand t p.box by
          have done : ∀ {way}, crosses s t m way n l = true → ∀ r ∈ p :: l, ∀ q ∈ r.points, ∃ b : V3 Iv, b.Rel Iv.Holds q ∧ s.Strand t b :=
            fun h => forall_mem_cons.2 ⟨fun q hq => ⟨p.box, points_spec hp hq, S⟩, ih hl h⟩
          split_ifs at h
          · exact done h
          · exact done (Bool.and_eq_true _ _ ▸ h).2
          · exact halved h
        clear h halved
        generalize (s.gradOver p.box).mid = g at c
        generalize (t.gradOver p.box).mid = k at c
        let G : V3 ℝ := ⟨g.x, g.y, g.z⟩
        let K : V3 ℝ := ⟨k.x, k.y, k.z⟩
        have hG : (V3.iv g).Rel Iv.Holds G := ⟨Iv.holds_ofRat _, Iv.holds_ofRat _, Iv.holds_ofRat _⟩
        have hK : (V3.iv k).Rel Iv.Holds K := ⟨Iv.holds_ofRat _, Iv.holds_ofRat _, Iv.holds_ofRat _⟩
        have cross : ∀ {a b : V3 Iv} {x y : V3 ℝ}, a.Rel Iv.Holds x → b.Rel Iv.Holds y → (a.cross b).Rel Iv.Holds (x.cross y) := fun h k =>
          ⟨Iv.holds_sub (Iv.holds_mul h.2.1 k.2.2) (Iv.holds_mul h.2.2 k.2.1), Iv.holds_sub (Iv.holds_mul h.2.2 k.1) (Iv.holds_mul h.1 k.2.2),
            Iv.holds_sub (Iv.holds_mul h.1 k.2.1) (Iv.holds_mul h.2.1 k.1)⟩
        refine ⟨G.cross K, fun a b ha hb sa ta sb tb level => ?_⟩
        obtain ⟨u, hu, eu⟩ := s.gradOver_spec hs ha hb
        obtain ⟨v, hv, ev⟩ := t.gradOver_spec ht ha hb
        rw [sa, sb, sub_zero] at eu
        rw [ta, tb, sub_zero] at ev
        have pos : 0 < (u.cross v).dot (G.cross K) := lt_of_lt_of_le (by exact_mod_cast c) (holds_alike.dot (cross hu hv) (cross hG hK)).1
        have e₁ : 0 = u.x * (b.x - a.x) + u.y * (b.y - a.y) + u.z * (b.z - a.z) := eu
        have e₂ : 0 = v.x * (b.x - a.x) + v.y * (b.y - a.y) + v.z * (b.z - a.z) := ev
        have e₃ : 0 = (G.cross K).x * (b.x - a.x) + (G.cross K).y * (b.y - a.y) + (G.cross K).z * (b.z - a.z) := by
          simp only [V3.dot] at level; linarith
        generalize G.cross K = w at pos e₃
        simp only [V3.dot, V3.cross] at pos
        have x : b.x - a.x = 0 := by
          refine (mul_eq_zero.1 ?_).resolve_left pos.ne'
          linear_combination (-(v.y * w.z - v.z * w.y)) * e₁ - (w.y * u.z - w.z * u.y) * e₂ - (u.y * v.z - u.z * v.y) * e₃
        have y : b.y - a.y = 0 := by
          refine (mul_eq_zero.1 ?_).resolve_left pos.ne'
          linear_combination (-(v.z * w.x - v.x * w.z)) * e₁ - (w.z * u.x - w.x * u.z) * e₂ - (u.z * v.x - u.x * v.z) * e₃
        have z : b.z - a.z = 0 := by
          refine (mul_eq_zero.1 ?_).resolve_left pos.ne'
          linear_combination (-(v.x * w.y - v.y * w.x)) * e₁ - (w.x * u.y - w.y * u.x) * e₂ - (u.x * v.y - u.y * v.x) * e₃
        cases a; cases b
        simp only [V3.mk.injEq]
        exact ⟨(sub_eq_zero.1 x).symm, (sub_eq_zero.1 y).symm, (sub_eq_zero.1 z).symm⟩
      · rw [ite_eq_right c] at h
        exact halved h

end Patch
end LeanKernel
