import Proofs.Halving

/-!
# The course of a curve in a STEP file

This file proves what three tests of a STEP file's edges show: that a curve never turns back by more than the accuracy
(`Patch.forward`, `Extent.ahead`), that a curve comes near a point or does not (`Patch.comes`), and that two surfaces meet along one
strand only near a curve (`Patch.crosses`).

A Bernstein polynomial over another with positive coefficients rises where its control values do. For `s ≤ t` its values at
`s` and at `t` differ by a sum over pairs of control values, each taken with a weight that is not negative.

## Main definitions

* `LeanKernel.Onward`: a curve that never turns back by more than a distance.
* `LeanKernel.Passes`, `LeanKernel.Joined`: two curves of which the second does not turn back where it follows the first.
* `LeanKernel.Surf.Strand`: two surfaces that meet along at most one strand in a box.

## Main statements

* `LeanKernel.Bez.ev_ahead`: a rational Bernstein polynomial goes back no further than its control values do.
* `LeanKernel.Patch.forward_spec`: where `Patch.forward` holds, the curve is `Onward`.
* `LeanKernel.Extent.ahead_spec`: where `Extent.ahead` holds, each piece is `Onward`, and `Joined` to the next.
* `LeanKernel.Patch.comes_spec`, `LeanKernel.Patch.comes_not`: a curve that comes near a point, and one that does not.
* `LeanKernel.Patch.crosses_spec`: where `Patch.crosses` holds, each point of the curve is in a box with one `Strand`.

## Tags

Bézier curve, monotone, variation diminishing, transversal, STEP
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

/-- `ev_later` where all coefficients are positive. -/
private theorem ev_later_lt (hs : 0 ≤ s) (st : s < t) (ht : t ≤ 1) : ∀ {l : List ℝ}, l ≠ [] → (∀ a ∈ l, 0 < a) →
    s * (1 - t) ^ l.length * ev (1 - s) s l < t * (1 - s) ^ l.length * ev (1 - t) t l
  | [], h, _ => absurd rfl h
  | [a], _, h => by
    have := mul_pos (h a mem_cons_self) (sub_pos.2 st)
    simp only [ev, length_cons, length_nil, pow_zero, pow_one, zero_add, mul_one, mul_zero, add_zero]; nlinarith
  | a :: b :: l, _, h => by
    have ih := ev_later_lt hs st ht (l := b :: l) (by simp) fun x k => h x (mem_cons_of_mem _ k)
    have ha := (h a mem_cons_self).le
    have E := ev_nonneg (s := 1 - s) (t := s) (l := b :: l) (by linarith) hs fun x k => (h x (mem_cons_of_mem _ k)).le
    generalize b :: l = l at ih E ⊢
    have p := pow_nonneg (show (0 : ℝ) ≤ 1 - t by linarith) l.length
    have q := pow_nonneg (show (0 : ℝ) ≤ 1 - s by linarith) l.length
    have one : 0 ≤ (t - s) * (a * ((1 - t) ^ l.length * (1 - s) ^ l.length)) :=
      mul_nonneg (by linarith) (mul_nonneg ha (mul_nonneg p q))
    have two := mul_le_mul_of_nonneg_right (show s * (1 - t) ≤ t * (1 - s) by nlinarith) (mul_nonneg (mul_nonneg hs p) E)
    have three := mul_lt_mul_of_pos_left ih (show 0 < t * (1 - s) from mul_pos (by linarith) (by linarith))
    simp only [ev, length_cons, pow_succ]
    nlinarith

/-- For control values, each with its weight, that always go on, so does the quotient of the polynomials. -/
theorem ev_ahead_lt (hs : 0 ≤ s) (st : s < t) (ht : t ≤ 1) {l : List (ℝ × ℝ)} (two : 2 ≤ l.length) (h : ∀ p ∈ l, 0 < p.1)
    (k : l.Pairwise fun p q => p.2 < q.2) :
    ev (1 - s) s (l.map fun p => p.1 * p.2) * ev (1 - t) t (l.map (·.1)) < ev (1 - t) t (l.map fun p => p.1 * p.2) * ev (1 - s) s (l.map (·.1)) := by
  obtain _ | ⟨⟨a, x⟩, l⟩ := l
  · simp at two
  obtain ⟨k, k'⟩ := pairwise_cons.1 k
  have h' : ∀ p ∈ l, 0 < p.1 := fun p m => h p (mem_cons_of_mem _ m)
  have ha : 0 < a := h _ mem_cons_self
  have ih := ev_ahead hs st.le ht le_rfl (fun p m => (h' p m).le) (k'.imp fun {p q} c => by rw [add_zero]; exact c.le)
  have G := ev_later_lt hs st ht (l := l.map fun p => p.1 * p.2 + (-x) * p.1) (by
    rw [Ne, map_eq_nil_iff]; rintro rfl; simp at two) fun b m => by
    obtain ⟨p, hp, rfl⟩ := mem_map.1 m
    nlinarith [mul_pos (h' p hp) (sub_pos.2 (k p hp))]
  rw [ev_map_add, ev_map_add, ev_map_mul, ev_map_mul, length_map] at G
  have one := mul_le_mul_of_nonneg_left ih (mul_nonneg hs (hs.trans st.le))
  have two := mul_lt_mul_of_pos_left G ha
  simp only [map_cons, ev, length_map]
  nlinarith

theorem ev_start (a : ℝ) (l : List ℝ) : ev (1 - 0) 0 (a :: l) = a := by simp [ev]

theorem ev_end : ∀ {l : List ℝ} (h : l ≠ []), ev (1 - 1) 1 l = l.getLast h
  | [a], _ => by simp [ev]
  | a :: b :: l, _ => by
    rw [ev, ev_end (l := b :: l) (by simp)]; simp

end Bez

/-! ### Curves that never turn back -/

/-- The curve `c` goes on along a line between the parameters `a` and `b`, but for `d`. -/
def GoesOn (d : ℝ) (c : ℝ → V3 ℝ) (a b : ℝ) : Prop :=
  ∃ e : V3 ℝ, 0 < e.dot e ∧ ∀ s t, a ≤ s → s ≤ t → t ≤ b → e.dot (c s) ≤ e.dot (c t) + d * √(e.dot e)

/-- No coordinate changes by more than `d` along the curve `c` between the parameters `a` and `b`. -/
def Short (d : ℝ) (c : ℝ → V3 ℝ) (a b : ℝ) : Prop :=
  ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b, |(c s).x - (c t).x| ≤ d ∧ |(c s).y - (c t).y| ≤ d ∧ |(c s).z - (c t).z| ≤ d

/-- The curve `c'` from the parameter `m'` to `b` does not turn back where it follows the curve `c` from `a` to `m`: for a while before
that place and for a while after it, both go strictly on along one line. -/
def Passes (c : ℝ → V3 ℝ) (a m : ℝ) (c' : ℝ → V3 ℝ) (m' b : ℝ) : Prop :=
  ∃ e : V3 ℝ, ∃ a' ∈ Set.Ico a m, ∃ b' ∈ Set.Ioc m' b,
    (∀ s t, a' ≤ s → s < t → t ≤ m → e.dot (c s) < e.dot (c t)) ∧ ∀ s t, m' ≤ s → s < t → t ≤ b' → e.dot (c' s) < e.dot (c' t)

/-- The curve `c'` does not turn back where it follows the curve `c`, or one of them is `Short`. -/
def Joined (d : ℝ) (c : ℝ → V3 ℝ) (a m : ℝ) (c' : ℝ → V3 ℝ) (m' b : ℝ) : Prop :=
  Short d c a m ∨ Short d c' m' b ∨ Passes c a m c' m' b

/-- The curve `c` never turns back by more than `d` between the parameters `a` and `b`: it goes on along a line, but for `d`, or it does
not turn back on either side of a parameter in between, nor there. -/
inductive Onward (d : ℝ) (c : ℝ → V3 ℝ) : ℝ → ℝ → Prop
  | straight {a b : ℝ} (h : GoesOn d c a b) : Onward d c a b
  | join {a m b : ℝ} (am : a ≤ m) (mb : m ≤ b) (one : Onward d c a m) (two : Onward d c m b) (h : Joined d c a m c m b) : Onward d c a b

section Scale
variable {d r o o' : ℝ} {c c' k k' : ℝ → V3 ℝ} {a m m' b : ℝ}

theorem Short.scale (hr : 0 < r) (e : ∀ t, c t = k (r * t + o)) (h : Short d c a b) : Short d k (r * a + o) (r * b + o) := by
  have pull : ∀ {s}, s ∈ Set.Icc (r * a + o) (r * b + o) → (s - o) / r ∈ Set.Icc a b ∧ k s = c ((s - o) / r) := fun {s} hs =>
    ⟨⟨(le_div_iff₀ hr).2 (by linarith [hs.1]), (div_le_iff₀ hr).2 (by linarith [hs.2])⟩, by
      rw [e, mul_div_cancel₀ _ hr.ne', sub_add_cancel]⟩
  intro s hs t ht
  rw [(pull hs).2, (pull ht).2]
  exact h _ (pull hs).1 _ (pull ht).1

theorem Passes.scale (hr : 0 < r) (e : ∀ t, c t = k (r * t + o)) (e' : ∀ t, c' t = k' (r * t + o')) (h : Passes c a m c' m' b) :
    Passes k (r * a + o) (r * m + o) k' (r * m' + o') (r * b + o') := by
  have pull : ∀ {f g : ℝ → V3 ℝ} {o : ℝ}, (∀ t, f t = g (r * t + o)) → ∀ s, g s = f ((s - o) / r) := fun e s => by
    rw [e, mul_div_cancel₀ _ hr.ne', sub_add_cancel]
  obtain ⟨w, x, hx, y, hy, i, j⟩ := h
  refine ⟨w, r * x + o, ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩, r * y + o', ⟨by nlinarith [hy.1], by nlinarith [hy.2]⟩,
    fun s t hs st ht => ?_, fun s t hs st ht => ?_⟩
  · rw [pull e, pull e]
    exact i _ _ ((le_div_iff₀ hr).2 (by linarith)) (div_lt_div_of_pos_right (by linarith) hr) ((div_le_iff₀ hr).2 (by linarith))
  · rw [pull e', pull e']
    exact j _ _ ((le_div_iff₀ hr).2 (by linarith)) (div_lt_div_of_pos_right (by linarith) hr) ((div_le_iff₀ hr).2 (by linarith))

theorem Passes.mono {a₁ b₁ : ℝ} (ha : a₁ ≤ a) (hb : b ≤ b₁) : Passes c a m c' m' b → Passes c a₁ m c' m' b₁ :=
  fun ⟨w, x, hx, y, hy, h⟩ => ⟨w, x, ⟨ha.trans hx.1, hx.2⟩, y, ⟨hy.1, hy.2.trans hb⟩, h⟩

theorem Joined.scale (hr : 0 < r) (e : ∀ t, c t = k (r * t + o)) (e' : ∀ t, c' t = k' (r * t + o')) (h : Joined d c a m c' m' b) :
    Joined d k (r * a + o) (r * m + o) k' (r * m' + o') (r * b + o') :=
  h.imp (·.scale hr e) (·.imp (·.scale hr e') (·.scale hr e e'))

theorem Onward.scale (hr : 0 < r) (e : ∀ t, c t = k (r * t + o)) (h : Onward d c a b) : Onward d k (r * a + o) (r * b + o) := by
  induction h with
  | straight h =>
    obtain ⟨w, pos, on⟩ := h
    refine .straight ⟨w, pos, fun s t hs st ht => ?_⟩
    have i := on ((s - o) / r) ((t - o) / r) ((le_div_iff₀ hr).2 (by linarith)) (div_le_div_of_nonneg_right (by linarith) hr.le)
      ((div_le_iff₀ hr).2 (by linarith))
    rwa [e, e, mul_div_cancel₀ _ hr.ne', mul_div_cancel₀ _ hr.ne', sub_add_cancel, sub_add_cancel] at i
  | join am mb _ _ h one two => exact .join (by nlinarith) (by nlinarith) one two (h.scale hr e e)

end Scale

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

/-- GoesOn a direction, the point at `t` is the mean of the control points, by their weights at `t`. -/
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
private theorem spot_ends {Q : List RealPole} (h : Q ≠ []) (pos : ∀ q ∈ Q, 0 < q.w) :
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
  refine ⟨Q, hQ, rfl, pos, ?_, ?_, spot_ends hQ pos⟩
  · have := hp.two; rw [eP, length_map, near.length_eq] at this; exact this
  rw [places, eP, map_map, forall₂_map_left_iff, forall₂_map_right_iff]
  have low : ∀ q ∈ P, 0 < q.w.lo := fun q hq => low _ (by rw [eP]; exact mem_map_of_mem hq) _ mem_cons_self
  clear * - near low
  induction near with
  | nil => exact .nil
  | cons a _ ih => exact .cons (place_spec a (low _ mem_cons_self)) (ih fun q m => low q (mem_cons_of_mem _ m))

/-! ### Going forward -/

/-- What the walk along the points in `onward` shows. -/
private theorem walk_spec {back : ℚ} {l : List Iv} {xs : List ℝ} (h : Forall₂ Iv.Holds l xs) : ∀ {m : Option ℚ} {ok : Bool},
    (l.foldl (fun ((m, ok) : Option Rat × Bool) x => (some (max (m.getD x.hi) x.hi), ok && m.all fun m => m - x.lo < back)) (m, ok)).2 = true →
    ok = true ∧ (∀ k ∈ m, ∀ x ∈ xs, (k : ℝ) < x + back) ∧ xs.Pairwise fun x y : ℝ => x < y + back := by
  induction h with
  | nil => intro m ok h; exact ⟨h, by simp, .nil⟩
  | @cons a x l xs hx _ ih =>
    intro m ok h
    rw [foldl_cons] at h
    obtain ⟨i, j, k⟩ := ih h
    rw [Bool.and_eq_true] at i
    have j := j _ rfl
    push_cast at j
    refine ⟨i.1, fun k' hk y hy => ?_, pairwise_cons.2 ⟨fun y hy => ?_, k⟩⟩
    · obtain rfl := Option.mem_def.1 hk
      have q : ((k' : ℚ) : ℝ) - a.lo < back := by exact_mod_cast of_decide_eq_true (by simpa using i.2)
      rcases mem_cons.1 hy with rfl | hy
      · linarith [hx.1]
      · exact lt_of_le_of_lt (le_max_left (k' : ℝ) (a.hi : ℝ)) (j y hy)
    · exact (hx.2.trans (le_max_right _ _)).trans_lt (j y hy)

/-- Where `onward` holds, the points go on along some direction, but for `d`. -/
theorem onward_spec {d : ℚ} (hd : 0 ≤ d) {l : List (V3 Iv)} {Y : List (V3 ℝ)} (h : Forall₂ (V3.Rel Iv.Holds) l Y) (o : onward d l = true) :
    ∃ e : V3 ℝ, 0 < e.dot e ∧ Y.Pairwise fun x y : V3 ℝ => e.dot x < e.dot y + d * √(e.dot e) := by
  unfold onward at o
  simp only [Bool.and_eq_true, decide_eq_true_eq] at o
  obtain ⟨long, ok⟩ := o
  generalize V3.mid _ = e at ok long
  let E : V3 ℝ := ⟨e.x, e.y, e.z⟩
  have hE : (V3.iv e).Rel Iv.Holds E := ⟨Iv.holds_ofRat _, Iv.holds_ofRat _, Iv.holds_ofRat _⟩
  have E0 : 0 ≤ E.dot E := by simp only [V3.dot]; nlinarith [mul_self_nonneg E.x, mul_self_nonneg E.y, mul_self_nonneg E.z]
  have hL : (V3.long (V3.iv e)).Holds √(E.dot E) := Iv.sqrtOfSquare_spec Iv.bits (holds_alike.dot hE hE) E0
  have L0 : 0 < √(E.dot E) := lt_of_lt_of_le (by exact_mod_cast long) hL.1
  obtain ⟨-, -, walk⟩ := walk_spec (xs := Y.map fun y => E.dot y)
    (forall₂_map_left_iff.2 (forall₂_map_right_iff.2 (h.imp fun _ _ k => holds_alike.dot hE k))) ok
  refine ⟨E, Real.sqrt_pos.1 L0, (pairwise_map.1 walk).imp fun {a b} k => lt_of_lt_of_le k (by
    push_cast
    exact (add_le_add_iff_left _).2 (mul_le_mul_of_nonneg_left hL.1 (by exact_mod_cast hd)))⟩

/-- A curve goes back no further than its control points do. -/
private theorem spot_le {Q : List RealPole} (h : Q ≠ []) (pos : ∀ q ∈ Q, 0 < q.w) {e : V3 ℝ} {δ : ℝ} (hδ : 0 ≤ δ)
    (k : (Q.map RealPole.place).Pairwise fun x y => e.dot x < e.dot y + δ) {s : ℝ} (s0 : 0 ≤ s) (st : s ≤ t) (t1 : t ≤ 1) :
    e.dot (spot (Q.map ([·])) s 0) ≤ e.dot (spot (Q.map ([·])) t 0) + δ := by
  have m := ev_ahead s0 st t1 hδ (l := (counted Q).map fun a => ((a.2 : ℝ) * a.1.w, e.dot a.1.place)) (fun x hx => by
    obtain ⟨a, ha, rfl⟩ := mem_map.1 hx
    exact (mul_pos (counted_pos ha) (pos _ (of_mem_zip ha).1)).le) (by
    rw [← counted_fst h, map_map, pairwise_map] at k
    exact pairwise_map.2 (k.imp fun {a b} k => k.le))
  simp only [map_map, Function.comp_def] at m
  rw [← dot_spot h pos e s0 (st.trans t1), ← dot_spot h pos e (s0.trans st) t1] at m
  have a := weight_pos h pos s0 (st.trans t1)
  have b := weight_pos h pos (s0.trans st) t1
  refine le_of_mul_le_mul_right ?_ (mul_pos a b)
  linarith

/-- A curve whose control points always go on does so too. -/
private theorem spot_lt {Q : List RealPole} (two : 2 ≤ Q.length) (pos : ∀ q ∈ Q, 0 < q.w) {e : V3 ℝ}
    (k : (Q.map RealPole.place).Pairwise fun x y => e.dot x < e.dot y) {s : ℝ} (s0 : 0 ≤ s) (st : s < t) (t1 : t ≤ 1) :
    e.dot (spot (Q.map ([·])) s 0) < e.dot (spot (Q.map ([·])) t 0) := by
  have h : Q ≠ [] := ne_nil_of_length_pos (by omega)
  have len : (counted Q).length = Q.length := by have := congrArg length (counted_fst h); rwa [length_map] at this
  have m := ev_ahead_lt s0 st t1 (l := (counted Q).map fun a => ((a.2 : ℝ) * a.1.w, e.dot a.1.place)) (by rw [length_map, len]; exact two)
    (fun x hx => by
      obtain ⟨a, ha, rfl⟩ := mem_map.1 hx
      exact mul_pos (counted_pos ha) (pos _ (of_mem_zip ha).1)) (by
    rw [← counted_fst h, map_map, pairwise_map] at k
    exact pairwise_map.2 k)
  simp only [map_map, Function.comp_def] at m
  rw [← dot_spot h pos e s0 (st.le.trans t1), ← dot_spot h pos e (s0.trans st.le) t1] at m
  have a := weight_pos h pos s0 (st.le.trans t1)
  have b := weight_pos h pos (s0.trans st.le) t1
  refine lt_of_mul_lt_mul_right ?_ (mul_pos a b).le
  linarith

/-- Where `meets` holds, a curve does not turn back where the next one follows it. -/
theorem meets_spec : ∀ {n : ℕ} {a b : Patch} {N M : List (List RealPole)}, a.IsCurve → b.IsCurve → Forall₂ (Forall₂ Pole.Near) a.net N →
    Forall₂ (Forall₂ Pole.Near) b.net M → spot N 1 0 = spot M 0 0 → a.meets b n = true →
    Passes (fun t => spot N t 0) 0 1 (fun t => spot M t 0) 0 1 := by
  have one : ∀ {a b : Patch} {N M : List (List RealPole)}, a.IsCurve → b.IsCurve → Forall₂ (Forall₂ Pole.Near) a.net N →
      Forall₂ (Forall₂ Pole.Near) b.net M → spot N 1 0 = spot M 0 0 → onward 0 (a.places ++ b.places.drop 1) = true →
      Passes (fun t => spot N t 0) 0 1 (fun t => spot M t 0) 0 1 := by
    intro a b N M ha hb hN hM eq h
    obtain ⟨Q, hQ, rfl, posQ, twoQ, nearQ, -, lastQ⟩ := curve_places ha hN
    obtain ⟨R, hR, rfl, posR, twoR, nearR, firstR, -⟩ := curve_places hb hM
    obtain ⟨e, -, k⟩ := onward_spec le_rfl (rel_append nearQ (forall₂_drop 1 nearR)) h
    simp only [Rat.cast_zero, zero_mul, add_zero] at k
    obtain ⟨k₁, k₂, k₃⟩ := pairwise_append.1 k
    refine ⟨e, 0, ⟨le_rfl, one_pos⟩, 1, ⟨one_pos, le_rfl⟩, fun s t hs st ht => spot_lt twoQ posQ k₁ hs st ht,
      fun s t hs st ht => spot_lt twoR posR ?_ hs st ht⟩
    obtain _ | ⟨r, R⟩ := R
    · exact absurd rfl hR
    refine pairwise_cons.2 ⟨fun y hy => ?_, k₂⟩
    have : (r.place) = (Q.getLast hQ).place := by rw [← lastQ, eq, firstR]; rfl
    rw [this]
    exact k₃ _ (mem_map_of_mem (getLast_mem hQ)) y hy
  intro n
  induction n with
  | zero => intro a b N M ha hb hN hM eq h; exact one ha hb hN hM eq h
  | succ n ih =>
    intro a b N M ha hb hN hM eq h
    rw [meets, Bool.or_eq_true] at h
    rcases h with h | h
    · exact one ha hb hN hM eq h
    · obtain ⟨-, ca, _, N₂, -, hN₂, eN⟩ := halves_curve ha hN
      obtain ⟨cb, -, M₁, _, hM₁, -, eM⟩ := halves_curve hb hM
      have e₁ : ∀ t, spot N₂ t 0 = spot N (1 / 2 * t + 1 / 2) 0 := fun t => by rw [(eN t).2]; congr 1; ring
      have e₂ : ∀ t, spot M₁ t 0 = spot M (1 / 2 * t + 0) 0 := fun t => by rw [(eM t).1]; congr 1; ring
      have j := (ih ca cb hN₂ hM₁ (by rw [e₁, e₂]; norm_num; exact eq) h).scale (k := fun t => spot N t 0) (k' := fun t => spot M t 0)
        (by norm_num) e₁ e₂
      norm_num at j
      exact j.mono (by norm_num) (by norm_num)

/-- A piece no wider than `d` is `Short`. -/
private theorem short_of_wide {d : ℚ} (hp : p.IsCurve) (h : Forall₂ (Forall₂ Pole.Near) p.net N) (w : p.wide ≤ d) :
    Short d (fun t => spot N t 0) 0 1 := by
  intro s hs t ht
  have a := points_spec hp.sound ⟨N, h, s, hs, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  have b := points_spec hp.sound ⟨N, h, t, ht, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  obtain ⟨x, w⟩ := max_le_iff.1 w
  obtain ⟨y, z⟩ := max_le_iff.1 w
  have one : ∀ {I : Iv} {x y : ℝ}, I.Holds x → I.Holds y → I.hi - I.lo ≤ d → |x - y| ≤ d := fun {I x y} hx hy w => by
    have w : ((I.hi : ℚ) : ℝ) - I.lo ≤ d := by exact_mod_cast w
    rw [abs_le]; constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
  exact ⟨one a.1 b.1 x, one a.2.1 b.2.1 y, one a.2.2 b.2.2 z⟩

/-- Where `joins` holds, a curve does not turn back where the next one follows it, or one of them is no longer than `d`. -/
theorem joins_spec {d : ℚ} {n : ℕ} {a b : Patch} {N M : List (List RealPole)} (ha : a.IsCurve) (hb : b.IsCurve)
    (hN : Forall₂ (Forall₂ Pole.Near) a.net N) (hM : Forall₂ (Forall₂ Pole.Near) b.net M) (eq : spot N 1 0 = spot M 0 0)
    (h : joins d n a b = true) : Joined d (fun t => spot N t 0) 0 1 (fun t => spot M t 0) 0 1 := by
  rw [joins, Bool.or_eq_true, Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h
  rcases h with (h | h) | h
  · exact .inl (short_of_wide ha hN h)
  · exact .inr (.inl (short_of_wide hb hM h))
  · exact .inr (.inr (meets_spec ha hb hN hM eq h))

/-- Where `forward` holds, the piece never turns back by more than `d`. -/
theorem forward_spec {d : ℚ} (hd : 0 ≤ d) : ∀ {n : ℕ} {p : Patch} {N : List (List RealPole)}, p.IsCurve → p.forward d n = true →
    Forall₂ (Forall₂ Pole.Near) p.net N → Onward d (fun t => spot N t 0) 0 1 := by
  have one : ∀ {p : Patch} {N : List (List RealPole)}, p.IsCurve → Forall₂ (Forall₂ Pole.Near) p.net N → onward d p.places = true →
      Onward d (fun t => spot N t 0) 0 1 := by
    intro p N hp h o
    obtain ⟨Q, hQ, rfl, pos, -, near, -⟩ := curve_places hp h
    obtain ⟨e, e0, k⟩ := onward_spec hd near o
    exact .straight ⟨e, e0, fun s t hs st ht => spot_le hQ pos (mul_nonneg (by exact_mod_cast hd) (Real.sqrt_nonneg _)) k hs st ht⟩
  intro n
  induction n with
  | zero =>
    intro p N hp hf h
    unfold forward at hf
    exact one hp h (by simpa using hf)
  | succ n ih =>
    intro p N hp hf h
    unfold forward at hf
    simp only [Bool.or_eq_true, Bool.and_eq_true] at hf
    rcases hf with o | ⟨⟨a, b⟩, j⟩
    · exact one hp h o
    · obtain ⟨c₁, c₂, N₁, N₂, h₁, h₂, eq⟩ := halves_curve hp h
      have e₁ : ∀ t, spot N₁ t 0 = spot N (1 / 2 * t + 0) 0 := fun t => by rw [(eq t).1]; congr 1; ring
      have e₂ : ∀ t, spot N₂ t 0 = spot N (1 / 2 * t + 1 / 2) 0 := fun t => by rw [(eq t).2]; congr 1; ring
      have x := (ih c₁ a h₁).scale (k := fun t => spot N t 0) (by norm_num) e₁
      have y := (ih c₂ b h₂).scale (k := fun t => spot N t 0) (by norm_num) e₂
      have z := (joins_spec c₁ c₂ h₁ h₂ (by rw [e₁, e₂]; norm_num) j).scale (k := fun t => spot N t 0) (k' := fun t => spot N t 0)
        (by norm_num) e₁ e₂
      norm_num at x y z
      exact .join (by norm_num) (by norm_num) x y z

/-- Where `ahead` holds, no piece turns back by more than `d`, nor does the curve where one follows another. -/
theorem _root_.LeanKernel.Extent.ahead_spec {d : ℚ} (hd : 0 ≤ d) {l : List Patch} {L : List (List (List RealPole))}
    (hl : ∀ p ∈ l, p.IsCurve) (h : Forall₂ (fun p N => Forall₂ (Forall₂ Pole.Near) p.net N) l L) (ok : Extent.ahead d l = true) :
    (∀ N ∈ L, Onward d (fun t => spot N t 0) 0 1) ∧
      ∀ a ∈ L.zip (L.drop 1), spot a.1 1 0 = spot a.2 0 0 → Joined d (fun t => spot a.1 t 0) 0 1 (fun t => spot a.2 t 0) 0 1 := by
  rw [Extent.ahead, Bool.and_eq_true, all_eq_true, all_eq_true] at ok
  obtain ⟨each, meet⟩ := ok
  refine ⟨fun N hN => ?_, fun a ha eq => ?_⟩
  · obtain ⟨p, hp, k⟩ := exists_of_forall₂_right h hN
    exact forward_spec hd (hl p hp) (each p hp) k
  · obtain ⟨i, hi, rfl⟩ := getElem_of_mem ha
    simp only [length_zip, length_drop] at hi
    have e := h.length_eq
    simp only [getElem_zip, getElem_drop] at eq ⊢
    have g : ∀ j (hj : j < L.length), Forall₂ (Forall₂ Pole.Near) (l[j]'(e ▸ hj)).net L[j] := fun j hj => h.get (e ▸ hj) hj
    refine joins_spec (hl _ (getElem_mem _)) (hl _ (getElem_mem _)) (g _ (by omega)) (g _ (by omega)) eq (meet (l[i]'(by omega), l[1 + i]'(by omega)) ?_)
    rw [mem_iff_getElem]
    exact ⟨i, by simp only [length_zip, length_drop]; omega, by simp [Nat.add_comm]⟩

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
        obtain ⟨a, b⟩ := spot_ends hQ pos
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
theorem crosses_spec {s t : Surf} (hs : s.Fit) (ht : t.Fit) : ∀ {n : ℕ} {l : List Patch}, (∀ p ∈ l, p.sound = true) →
    crosses s t n l = true → ∀ p ∈ l, ∀ q ∈ p.points, ∃ b : V3 Iv, b.Rel Iv.Holds q ∧ s.Strand t b := by
  intro n
  induction n with
  | zero => intro l _ h; cases l <;> simp_all [crosses]
  | succ n ih =>
    intro l hl h
    cases l with
    | nil => simp
    | cons p l =>
      obtain ⟨hp, hl⟩ := forall_mem_cons.1 hl
      unfold crosses at h
      dsimp only at h
      split_ifs at h with c
      · refine forall_mem_cons.2 ⟨fun q hq => ⟨p.box, points_spec hp hq, ?_⟩, ih hl h⟩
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
      · obtain ⟨a, b⟩ := halves_sound hp
        have j := ih (forall_mem_cons.2 ⟨a, forall_mem_cons.2 ⟨b, hl⟩⟩) h
        rw [forall_mem_cons, forall_mem_cons] at j
        exact forall_mem_cons.2 ⟨fun q hq => (halves_spec hp hq).elim (j.1 q) (j.2.1 q), j.2.2⟩

end Patch
end LeanKernel
