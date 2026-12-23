import Proofs.Near

/-!
# Halving Bézier pieces

This file proves that the two halves which `Patch.halves` makes of a rational Bézier piece hold all of its points, so that what
`Patch.lies` shows of the pieces it is left with is so for every point of the pieces it was given.

A Bernstein polynomial of degree `n` is `L ((s + t X)ⁿ)` for the linear function `L` with `L Xⁱ` its `i`th control value. De
Casteljau's algorithm replaces powers of `X` by powers of `(1 + X) / 2`, so its two halves are again powers of a linear
polynomial, with other parameters.

## Main definitions

* `LeanKernel.Bez.bern`: a Bernstein polynomial by its control values.

## Main statements

* `LeanKernel.Bez.bern_firsts`, `LeanKernel.Bez.bern_lasts`: the halves of a Bernstein polynomial.
* `LeanKernel.Patch.halves_spec`: each point of a piece is a point of one of its halves.
* `LeanKernel.Patch.halves_curve`: the halves of a piece of a curve, with their parameters.
* `LeanKernel.Patch.lies_spec`: where `Patch.lies` is `some true`, each point of the pieces is as `Patch.holds` shows.

## Tags

Bézier, Bernstein polynomial, de Casteljau's algorithm, STEP
-/

namespace LeanKernel
open List

namespace Bez
open Polynomial

/-! ### Bernstein polynomials -/

/-- The Bernstein polynomial of degree `n` with the control values `F`, at `t` where `s + t = 1`. -/
noncomputable def bern (n : ℕ) (F : ℕ → ℝ) (s t : ℝ) : ℝ := ∑ i ∈ Finset.range (n + 1), n.choose i * s ^ (n - i) * t ^ i * F i

/-- The mean of each value and the next. -/
noncomputable def avg (F : ℕ → ℝ) (i : ℕ) : ℝ := (F i + F (i + 1)) / 2

/-- The linear function on polynomials that takes `Xⁱ` to `F i`. -/
private noncomputable def umbra (F : ℕ → ℝ) : ℝ[X] →ₗ[ℝ] ℝ := lsum fun i => F i • LinearMap.id

private theorem umbra_monomial (F : ℕ → ℝ) (i : ℕ) (a : ℝ) : umbra F (monomial i a) = a * F i := by
  simp [umbra, lsum_apply, sum_monomial_index, mul_comm]

private theorem umbra_X_pow (F : ℕ → ℝ) (i : ℕ) : umbra F (X ^ i) = F i := by
  rw [← monomial_one_right_eq_X_pow, umbra_monomial, one_mul]

private theorem umbra_C_mul (F : ℕ → ℝ) (a : ℝ) (p : ℝ[X]) : umbra F (C a * p) = a * umbra F p := by
  rw [C_mul', map_smul, smul_eq_mul]

private theorem umbra_avg (F : ℕ → ℝ) (r : ℕ) : ∀ k, avg^[r] F k = umbra F ((C (1 / 2) * (1 + X)) ^ r * X ^ k) := by
  induction r with
  | zero => intro k; simp [umbra_X_pow]
  | succ r ih =>
    intro k
    rw [Function.iterate_succ_apply', avg, ih, ih, ← map_add]
    rw [show ((C (1 / 2) * (1 + X)) ^ (r + 1) * X ^ k : ℝ[X]) =
      C (1 / 2) * ((C (1 / 2) * (1 + X)) ^ r * X ^ k + (C (1 / 2) * (1 + X)) ^ r * X ^ (k + 1)) by ring, umbra_C_mul]
    ring

private theorem umbra_pow (F : ℕ → ℝ) (n : ℕ) (s t : ℝ) (p q : ℝ[X]) :
    ∑ i ∈ Finset.range (n + 1), n.choose i * s ^ (n - i) * t ^ i * umbra F (p ^ (n - i) * q ^ i) = umbra F ((C s * p + C t * q) ^ n) := by
  rw [add_comm (C s * p), add_pow, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show ((C t * q) ^ i * (C s * p) ^ (n - i) * (n.choose i : ℝ[X]) : ℝ[X]) =
    C (n.choose i * s ^ (n - i) * t ^ i) * (p ^ (n - i) * q ^ i) by
      simp only [mul_pow, C_mul, C_pow, map_natCast]; ring, umbra_C_mul]

private theorem bern_eq (F : ℕ → ℝ) (n : ℕ) (s t : ℝ) : bern n F s t = umbra F ((C s + C t * X) ^ n) := by
  rw [← mul_one (C s), ← umbra_pow, bern]
  exact Finset.sum_congr rfl fun i _ => by rw [one_pow, one_mul, umbra_X_pow]

theorem bern_congr {n : ℕ} {F G : ℕ → ℝ} (h : ∀ i < n + 1, F i = G i) (s t : ℝ) : bern n F s t = bern n G s t :=
  Finset.sum_congr rfl fun i hi => by rw [h i (Finset.mem_range.1 hi)]

theorem bern_avg (n : ℕ) (F G : ℕ → ℝ) (s t : ℝ) : bern n (fun i => (F i + G i) / 2) s t = (bern n F s t + bern n G s t) / 2 := by
  simp only [bern]
  rw [← Finset.sum_add_distrib, Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The first half of a Bernstein polynomial. -/
theorem bern_firsts (n : ℕ) (F : ℕ → ℝ) (s t : ℝ) : bern n (fun k => avg^[k] F 0) s t = bern n F (s + t / 2) (t / 2) := by
  have e : ∀ k, avg^[k] F 0 = umbra F (1 ^ (n - k) * (C (1 / 2) * (1 + X)) ^ k) := fun k => by rw [umbra_avg]; simp
  simp only [e]
  rw [bern, umbra_pow, bern_eq]
  congr 2
  simp only [C_add, div_eq_mul_inv, C_mul, one_mul]; ring

/-- The second half of a Bernstein polynomial. -/
theorem bern_lasts (n : ℕ) (F : ℕ → ℝ) (s t : ℝ) : bern n (fun k => avg^[n - k] F k) s t = bern n F (s / 2) (s / 2 + t) := by
  simp only [umbra_avg]
  rw [bern, umbra_pow, bern_eq]
  congr 2
  simp only [C_add, div_eq_mul_inv, C_mul, one_mul]; ring

/-! ### De Casteljau's algorithm on lists -/

variable {α β γ : Type} {l : List α}

theorem ev_eq_sum (s t : ℝ) : ∀ l : List ℝ, ev s t l = ∑ i ∈ Finset.range l.length, s ^ (l.length - 1 - i) * t ^ i * l.getD i 0
  | [] => by simp [ev]
  | a :: l => by
    rw [ev, ev_eq_sum s t l, length_cons, Finset.sum_range_succ', Finset.mul_sum, add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [show l.length + 1 - 1 - (i + 1) = l.length - 1 - i by omega, getD_cons_succ]; ring
    · simp [mul_comm]

theorem plus_getD : ∀ (l m : List ℕ) (i : ℕ), (plus l m).getD i 0 = l.getD i 0 + m.getD i 0
  | [], m, i => by simp [plus]
  | a :: l, [], i => by simp [plus]
  | a :: l, b :: m, 0 => by simp [plus]
  | a :: l, b :: m, i + 1 => by simpa [plus] using plus_getD l m i

theorem binomials_getD (n : ℕ) : ∀ i, (binomials n).getD i 0 = n.choose i := by
  induction n with
  | zero => intro i; cases i <;> simp [binomials]
  | succ n ih =>
    have e : binomials (n + 1) = times [1, 1] (binomials n) := by simp [binomials, range_succ]
    have l := (binomials_spec n).1
    rw [e]
    cases h : binomials n with
    | nil => rw [h] at l; simp at l
    | cons a m =>
      rw [h] at ih
      intro i
      cases i with
      | zero => simpa [times] using ih 0
      | succ i =>
        have j := ih i; have k := ih (i + 1)
        simp only [getD_cons_succ] at k
        simp only [times, map_cons, one_mul, map_id', getD_cons_succ, plus_getD]
        rw [j, k, Nat.choose_succ_succ]; ring

theorem ev_binomials {n : ℕ} {l : List γ} (h : l.length = n + 1) (f : γ → ℝ) (s t : ℝ) :
    ev s t ((l.zip (binomials n)).map fun a => (a.2 : ℝ) * f a.1) = bern n (fun i => (l.map f).getD i 0) s t := by
  have b := (binomials_spec n).1
  have e : ((l.zip (binomials n)).map fun a => (a.2 : ℝ) * f a.1).length = n + 1 := by simp [h, b]
  rw [ev_eq_sum, bern, e]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi := Finset.mem_range.1 hi
  have c := binomials_getD n i
  rw [getD_eq_getElem _ _ (by omega)] at c
  rw [getD_eq_getElem _ _ (by omega), getD_eq_getElem _ _ (by simp; omega)]
  simp only [getElem_map, getElem_zip, c, Nat.add_sub_cancel]; ring

/-- `Reps P φ F n l` states that `l` has `n` members, all with the property `P`, and that `φ` takes them to `F 0`, `F 1`, …. -/
def Reps (P : α → Prop) (φ : α → ℝ) (F : ℕ → ℝ) (n : ℕ) (l : List α) : Prop :=
  l.length = n ∧ ∀ i < n, ∃ a, l[i]? = some a ∧ P a ∧ φ a = F i

theorem reps_self {P : α → Prop} (φ : α → ℝ) (h : ∀ a ∈ l, P a) : Reps P φ (fun i => (l.map φ).getD i 0) l.length l :=
  ⟨rfl, fun i hi => ⟨l[i], getElem?_eq_getElem hi, h _ (getElem_mem hi), by simp [getD_eq_getElem?_getD, hi]⟩⟩

theorem Reps.mem {P : α → Prop} {φ : α → ℝ} {F : ℕ → ℝ} {n : ℕ} (h : Reps P φ F n l) {a : α} (ha : a ∈ l) : P a := by
  obtain ⟨i, hi, rfl⟩ := getElem_of_mem ha
  obtain ⟨b, e, p, -⟩ := h.2 i (h.1 ▸ hi)
  rw [getElem?_eq_getElem hi] at e
  exact Option.some.inj e ▸ p

theorem Reps.bern {P : α → Prop} {φ : α → ℝ} {F : ℕ → ℝ} {n : ℕ} (h : Reps P φ F (n + 1) l) (s t : ℝ) :
    bern n (fun i => (l.map φ).getD i 0) s t = bern n F s t := bern_congr (fun i hi => by
  obtain ⟨a, e, -, k⟩ := h.2 i hi
  simp [getD_eq_getElem?_getD, e, k]) s t

variable {mid : α → α → α}

/-- The list of the means. -/
private def step (mid : α → α → α) (l : List α) : List α := zipWith mid l (l.drop 1)
private def firsts (mid : α → α → α) : ℕ → List α → List α
  | 0, _ => []
  | n + 1, l => l.take 1 ++ firsts mid n (step mid l)
private def lasts (mid : α → α → α) : ℕ → List α → List α
  | 0, _ => []
  | n + 1, l => lasts mid n (step mid l) ++ l.drop (l.length - 1)

private theorem go_eq : ∀ (n : ℕ) (l a b : List α),
    Patch.cut.go mid n l a b = (a.reverse ++ firsts mid n l, lasts mid n l ++ b)
  | 0, l, a, b => by simp [Patch.cut.go, firsts, lasts]
  | n + 1, l, a, b => by
    rw [Patch.cut.go, go_eq n]
    have : (l.take 1).reverse = l.take 1 := by cases l <;> simp
    simp [firsts, lasts, step, this]

private theorem cut_eq (l : List α) : Patch.cut mid l = (firsts mid l.length l, lasts mid l.length l) := by
  rw [Patch.cut, go_eq]; simp

private theorem step_reps {P : α → Prop} {φ : α → ℝ} (hm : ∀ {a b}, P a → P b → P (mid a b) ∧ φ (mid a b) = (φ a + φ b) / 2)
    {F : ℕ → ℝ} {n : ℕ} (h : Reps P φ F (n + 1) l) : Reps P φ (avg F) n (step mid l) := by
  refine ⟨by simp [step, h.1], fun i hi => ?_⟩
  obtain ⟨a, ea, pa, fa⟩ := h.2 i (by omega)
  obtain ⟨b, eb, pb, fb⟩ := h.2 (i + 1) (by omega)
  refine ⟨mid a b, ?_, (hm pa pb).1, by rw [(hm pa pb).2, fa, fb, avg]⟩
  simp [step, getElem?_zipWith, ea, eb]

private theorem firsts_reps {P : α → Prop} {φ : α → ℝ} (hm : ∀ {a b}, P a → P b → P (mid a b) ∧ φ (mid a b) = (φ a + φ b) / 2) :
    ∀ {n : ℕ} {F : ℕ → ℝ} {l : List α}, Reps P φ F n l → Reps P φ (fun k => avg^[k] F 0) n (firsts mid n l)
  | 0, _, _, _ => ⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | n + 1, F, l, h => by
    have ih := firsts_reps hm (step_reps hm h)
    cases l with
    | nil => exact absurd h.1 (by simp)
    | cons a l =>
      refine ⟨by simp [firsts, ih.1], fun i hi => ?_⟩
      cases i with
      | zero => simpa [firsts] using h.2 0 hi
      | succ i => simpa [firsts] using ih.2 i (by omega)

private theorem lasts_reps {P : α → Prop} {φ : α → ℝ} (hm : ∀ {a b}, P a → P b → P (mid a b) ∧ φ (mid a b) = (φ a + φ b) / 2) :
    ∀ {n : ℕ} {F : ℕ → ℝ} {l : List α}, Reps P φ F n l → Reps P φ (fun k => avg^[n - 1 - k] F k) n (lasts mid n l)
  | 0, _, _, _ => ⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | n + 1, F, l, h => by
    have ih := lasts_reps hm (step_reps hm h)
    refine ⟨by simp [lasts, ih.1, h.1], fun i hi => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · obtain ⟨a, e, p, f⟩ := ih.2 i hi
      refine ⟨a, by rw [lasts, getElem?_append_left (by rw [ih.1]; exact hi), e], p, ?_⟩
      change φ a = avg^[n + 1 - 1 - i] F i
      rw [f, show n + 1 - 1 - i = n - 1 - i + 1 by omega, Function.iterate_succ_apply]
    · obtain ⟨a, e, p, f⟩ := h.2 i hi
      refine ⟨a, ?_, p, by simpa using f⟩
      rw [lasts, getElem?_append_right (by rw [ih.1]), ih.1, h.1]
      simpa using e

/-- What `Patch.cut` makes of a list that `φ` takes to control values: two lists for the two halves. -/
theorem cut_reps {P : α → Prop} {φ : α → ℝ} (hm : ∀ {a b}, P a → P b → P (mid a b) ∧ φ (mid a b) = (φ a + φ b) / 2)
    (h : ∀ a ∈ l, P a) : Reps P φ (fun k => avg^[k] (fun i => (l.map φ).getD i 0) 0) l.length (Patch.cut mid l).1 ∧
      Reps P φ (fun k => avg^[l.length - 1 - k] (fun i => (l.map φ).getD i 0) k) l.length (Patch.cut mid l).2 := by
  rw [cut_eq]; exact ⟨firsts_reps hm (reps_self φ h), lasts_reps hm (reps_self φ h)⟩

theorem zipWith_rel {R : α → β → Prop} {mid' : β → β → β} (hm : ∀ {a b c d}, R a c → R b d → R (mid a b) (mid' c d)) :
    ∀ {l m : List α} {l' m' : List β}, Forall₂ R l l' → Forall₂ R m m' → Forall₂ R (zipWith mid l m) (zipWith mid' l' m')
  | _, _, _, _, .nil, _ => by simp
  | _, _, _, _, .cons _ _, .nil => by simp
  | _, _, _, _, .cons a h, .cons b k => .cons (hm a b) (zipWith_rel hm h k)

/-- `Patch.cut` keeps a relation that the two ways to take a mean keep. -/
theorem cut_rel {R : α → β → Prop} {mid' : β → β → β} (hm : ∀ {a b c d}, R a c → R b d → R (mid a b) (mid' c d)) {l' : List β}
    (h : Forall₂ R l l') : Forall₂ R (Patch.cut mid l).1 (Patch.cut mid' l').1 ∧ Forall₂ R (Patch.cut mid l).2 (Patch.cut mid' l').2 := by
  have go : ∀ (n : ℕ) {l : List α} {l' : List β}, Forall₂ R l l' →
      Forall₂ R (firsts mid n l) (firsts mid' n l') ∧ Forall₂ R (lasts mid n l) (lasts mid' n l') := by
    intro n
    induction n with
    | zero => intro l l' _; exact ⟨.nil, .nil⟩
    | succ n ih =>
      intro l l' h
      have i := ih (zipWith_rel hm h (forall₂_drop 1 h))
      exact ⟨rel_append (forall₂_take 1 h) i.1, rel_append i.2 (h.length_eq ▸ forall₂_drop _ h)⟩
  rw [cut_eq, cut_eq, ← h.length_eq]; exact go _ h

theorem ev_map_mul {s t c : ℝ} (f : γ → ℝ) : ∀ l : List γ, ev s t (l.map fun a => c * f a) = c * ev s t (l.map f)
  | [] => by simp [ev]
  | a :: l => by simp only [map_cons, ev, length_map, ev_map_mul f l]; ring

end Bez

/-! ### The halves of a piece -/

theorem Fine.near_half {x y : Fine} {a b : ℝ} (h : x.Near a) (k : y.Near b) : (x.half y).Near ((a + b) / 2) := by
  have l := Fix.shift_le (x.lo + y.lo) 1
  have u := Fix.le_up (x.hi + y.hi) 1
  push_cast at l u
  obtain ⟨h1, h2⟩ := h
  obtain ⟨k1, k2⟩ := k
  have el : (x.half y).lo = (x.lo + y.lo) >>> (1 : ℕ) := rfl
  have eu : (x.half y).hi = Fix.up (x.hi + y.hi) 1 := rfl
  exact ⟨by rw [el]; linarith, by rw [eu]; linarith⟩

/-- The point halfway between two control points. -/
noncomputable def RealPole.half (a b : RealPole) : RealPole := ⟨(a.x + b.x) / 2, (a.y + b.y) / 2, (a.z + b.z) / 2, (a.w + b.w) / 2⟩

theorem Pole.near_half {a b : Pole} {c d : RealPole} (h : a.Near c) (k : b.Near d) : (a.half b).Near (c.half d) :=
  ⟨Fine.near_half h.1 k.1, Fine.near_half h.2.1 k.2.1, Fine.near_half h.2.2.1 k.2.2.1, Fine.near_half h.2.2.2 k.2.2.2⟩

namespace Patch
open Bez Grid

variable {p : Patch} {N : List (List RealPole)} {n m : ℕ} {s t u v : ℝ} {f : RealPole → ℝ}

/-- The Bernstein polynomial along a row. -/
private noncomputable def row (f : RealPole → ℝ) (m : ℕ) (u v : ℝ) (r : List RealPole) : ℝ := bern m (fun j => (r.map f).getD j 0) u v

private theorem val_eq (hl : N.length = n + 1) (hr : ∀ r ∈ N, r.length = m + 1) (f : RealPole → ℝ) :
    val s t u v (realTable N f) = bern n (fun i => (N.map (row f m u v)).getD i 0) s t := by
  have w : (N.headD []).length = m + 1 := by
    cases N with
    | nil => simp at hl
    | cons r _ => exact hr r mem_cons_self
  rw [val_table, w, hl, Nat.add_sub_cancel, Nat.add_sub_cancel, ← ev_binomials hl]
  congr 1
  refine map_congr_left fun a ha => ?_
  simp only [Nat.cast_mul, mul_assoc]
  rw [ev_map_mul, ev_binomials (hr _ (of_mem_zip ha).1), row]

/-- `f` takes the point halfway to the mean. -/
private def Mean (f : RealPole → ℝ) : Prop := ∀ a b, f (a.half b) = (f a + f b) / 2

private theorem row_half (hf : Mean f) {a b : List RealPole} (ha : a.length = m + 1) (hb : b.length = m + 1) :
    (zipWith RealPole.half a b).length = m + 1 ∧ row f m u v (zipWith RealPole.half a b) = (row f m u v a + row f m u v b) / 2 := by
  refine ⟨by simp [ha, hb], ?_⟩
  rw [row, row, row, ← bern_avg]
  refine bern_congr (fun j hj => ?_) u v
  simp [getD_eq_getElem?_getD, ha ▸ hj, hb ▸ hj, hf _ _]

private theorem val_rows (hl : N.length = n + 1) (hr : ∀ r ∈ N, r.length = m + 1) (hf : Mean f) :
    val s t u v (realTable (cut (zipWith RealPole.half) N).1 f) = val (s + t / 2) (t / 2) u v (realTable N f) ∧
      val s t u v (realTable (cut (zipWith RealPole.half) N).2 f) = val (s / 2) (s / 2 + t) u v (realTable N f) := by
  obtain ⟨a, b⟩ := cut_reps (φ := row f m u v) (fun ha hb => row_half (u := u) (v := v) hf ha hb) hr
  rw [hl] at a b
  rw [val_eq a.1 (fun r => a.mem), val_eq b.1 (fun r => b.mem), a.bern, b.bern, bern_firsts, val_eq hl hr, val_eq hl hr]
  exact ⟨rfl, bern_lasts _ _ _ _⟩

private theorem val_columns (hl : N.length = n + 1) (hr : ∀ r ∈ N, r.length = m + 1) (hf : Mean f) :
    val s t u v (realTable (N.map fun r => (cut RealPole.half r).1) f) = val s t (u + v / 2) (v / 2) (realTable N f) ∧
      val s t u v (realTable (N.map fun r => (cut RealPole.half r).2) f) = val s t (u / 2) (u / 2 + v) (realTable N f) := by
  have c := fun r (h : r ∈ N) => hr r h ▸ cut_reps (l := r) (P := fun _ => True) (φ := f) (fun {a b} _ _ => ⟨trivial, hf a b⟩) fun _ _ => trivial
  have one : ∀ {g : List RealPole → List RealPole}, (∀ r ∈ N, (g r).length = m + 1) → ∀ r ∈ N.map g, r.length = m + 1 := by
    intro g h r hr
    obtain ⟨a, ha, rfl⟩ := mem_map.1 hr
    exact h a ha
  rw [val_eq (by simpa using hl) (one fun r h => (c r h).1.1), val_eq (by simpa using hl) (one fun r h => (c r h).2.1),
    val_eq hl hr, val_eq hl hr, map_map, map_map]
  constructor <;> refine congrArg (fun l => bern n (fun i => getD l i 0) s t) (map_congr_left fun r h => ?_)
  · simp only [Function.comp, row]; rw [(c r h).1.bern, bern_firsts]
  · simp only [Function.comp, row]; rw [(c r h).2.bern]; exact bern_lasts _ _ _ _

private theorem sound_iff : p.sound = true ↔ p.net ≠ [] ∧ ∃ m, ∀ r ∈ p.net, r.length = m + 1 ∧ ∀ q ∈ r, 0 < q.w.lo := by
  unfold sound
  cases h : p.net with
  | nil => simp
  | cons r l =>
    simp only [Bool.and_eq_true, Bool.not_eq_true', isEmpty_eq_false_iff, all_eq_true, decide_eq_true_eq, ne_eq, reduceCtorEq,
      not_false_eq_true, true_and]
    constructor
    · rintro ⟨a, b⟩
      have := length_pos_of_ne_nil a
      exact ⟨r.length - 1, fun q hq => ⟨by rw [(b q hq).1]; omega, (b q hq).2⟩⟩
    · rintro ⟨m, h⟩
      have e := (h r mem_cons_self).1
      exact ⟨ne_nil_of_length_pos (by omega), fun q hq => ⟨by rw [(h q hq).1, e], (h q hq).2⟩⟩

private theorem half_pos {a b : Pole} (ha : 0 < a.w.lo) (hb : 0 < b.w.lo) : 0 < (a.half b).w.lo := by
  have e : (a.half b).w.lo = (a.w.lo + b.w.lo) >>> (1 : ℕ) := rfl
  rw [e, Int.shiftRight_eq_div_pow]; omega

private theorem halves_eq (p : Patch) : p.halves = (⟨(cut (zipWith Pole.half) p.net).1⟩, ⟨(cut (zipWith Pole.half) p.net).2⟩) ∨
    p.halves = (⟨p.net.map fun r => (cut Pole.half r).1⟩, ⟨p.net.map fun r => (cut Pole.half r).2⟩) := by
  unfold halves
  dsimp only
  split
  · exact .inl rfl
  · exact .inr (by simp [map_map, Function.comp_def])

/-- The halves of a piece have points, and all weights in them are positive. -/
theorem halves_sound (hp : p.sound = true) : p.halves.1.sound = true ∧ p.halves.2.sound = true := by
  obtain ⟨ne, m, h⟩ := sound_iff.1 hp
  have ne := length_pos_of_ne_nil ne
  rcases halves_eq p with e | e <;> rw [e, sound_iff, sound_iff]
  · obtain ⟨a, b⟩ := cut_reps (P := fun r : List Pole => r.length = m + 1 ∧ ∀ q ∈ r, 0 < q.w.lo) (φ := fun _ => 0) (mid := zipWith Pole.half)
      (fun {a b} ha hb => ⟨⟨by simp [ha.1, hb.1], fun q hq => by
        obtain ⟨i, hi, rfl⟩ := getElem_of_mem hq
        rw [getElem_zipWith]; exact half_pos (ha.2 _ (getElem_mem _)) (hb.2 _ (getElem_mem _))⟩, by simp⟩) h
    exact ⟨⟨ne_nil_of_length_pos (a.1 ▸ ne), m, fun r => a.mem⟩, ⟨ne_nil_of_length_pos (b.1 ▸ ne), m, fun r => b.mem⟩⟩
  · have c := fun r (hr : r ∈ p.net) => cut_reps (P := fun q : Pole => 0 < q.w.lo) (φ := fun _ => 0) (mid := Pole.half)
      (fun ha hb => ⟨half_pos ha hb, by simp⟩) (h r hr).2
    constructor <;> refine ⟨ne_nil_of_length_pos (by simpa using ne), m, fun r' hr' => ?_⟩ <;> obtain ⟨r, hr, rfl⟩ := mem_map.1 hr'
    · exact ⟨(c r hr).1.1.trans (h r hr).1, fun q => (c r hr).1.mem⟩
    · exact ⟨(c r hr).2.1.trans (h r hr).1, fun q => (c r hr).2.mem⟩

private theorem mem_points {a : Patch} {N' : List (List RealPole)} (h : Forall₂ (Forall₂ Pole.Near) a.net N') {t v t' v' : ℝ}
    (ht : t' ∈ Set.Icc (0 : ℝ) 1) (hv : v' ∈ Set.Icc (0 : ℝ) 1)
    (e : ∀ {f}, Mean f → val (1 - t') t' (1 - v') v' (realTable N' f) = val (1 - t) t (1 - v) v (realTable N f)) :
    spot N t v ∈ a.points :=
  ⟨N', h, t', ht, v', hv, by
    simp only [spot, e (f := (·.x)) fun _ _ => rfl, e (f := (·.y)) fun _ _ => rfl, e (f := (·.z)) fun _ _ => rfl, e (f := (·.w)) fun _ _ => rfl]⟩

/-- Each point of a piece is a point of one of its halves. -/
theorem halves_spec (hp : p.sound = true) {q : V3 ℝ} (hq : q ∈ p.points) : q ∈ p.halves.1.points ∨ q ∈ p.halves.2.points := by
  obtain ⟨N, h, t, ⟨t0, t1⟩, v, ⟨v0, v1⟩, rfl⟩ := hq
  have S := sound_real hp h
  obtain ⟨n, hl⟩ := Nat.exists_eq_add_one.2 (length_pos_of_ne_nil S.rows)
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_one.2 S.width
  have hr : ∀ r ∈ N, r.length = m + 1 := fun r hr => (S.same r hr).trans hm
  rcases halves_eq p with e | e <;> rw [e]
  · have near := cut_rel (fun a b => zipWith_rel (R := Pole.Near) Pole.near_half a b) h
    rcases le_total t (1 / 2) with k | k
    · refine .inl (mem_points near.1 (t' := 2 * t) (v' := v) ⟨by linarith, by linarith⟩ ⟨v0, v1⟩ fun hf => ?_)
      rw [(val_rows hl hr hf).1]; congr 1 <;> ring
    · refine .inr (mem_points near.2 (t' := 2 * t - 1) (v' := v) ⟨by linarith, by linarith⟩ ⟨v0, v1⟩ fun hf => ?_)
      rw [(val_rows hl hr hf).2]; congr 1 <;> ring
  · have near := fun r r' (k : Forall₂ Pole.Near r r') => cut_rel (R := Pole.Near) Pole.near_half k
    rcases le_total v (1 / 2) with k | k
    · refine .inl (mem_points (N' := N.map fun r => (cut RealPole.half r).1) (forall₂_map_left_iff.2 (forall₂_map_right_iff.2
        (h.imp fun r r' k => (near r r' k).1))) (t' := t) (v' := 2 * v) ⟨t0, t1⟩ ⟨by linarith, by linarith⟩ fun hf => ?_)
      rw [(val_columns hl hr hf).1]; congr 1 <;> ring
    · refine .inr (mem_points (N' := N.map fun r => (cut RealPole.half r).2) (forall₂_map_left_iff.2 (forall₂_map_right_iff.2
        (h.imp fun r r' k => (near r r' k).2))) (t' := t) (v' := 2 * v - 1) ⟨t0, t1⟩ ⟨by linarith, by linarith⟩ fun hf => ?_)
      rw [(val_columns hl hr hf).2]; congr 1 <;> ring

/-- `p` is a piece of a curve, of degree one at least. -/
structure IsCurve (p : Patch) : Prop where
  sound : p.sound = true
  row : ∀ r ∈ p.net, r.length = 1
  two : 2 ≤ p.net.length

/-- The halves of a piece of a curve: the first runs to the middle, and the second from there. -/
theorem halves_curve (hp : p.IsCurve) (h : Forall₂ (Forall₂ Pole.Near) p.net N) :
    p.halves.1.IsCurve ∧ p.halves.2.IsCurve ∧ ∃ N₁ N₂, Forall₂ (Forall₂ Pole.Near) p.halves.1.net N₁ ∧
      Forall₂ (Forall₂ Pole.Near) p.halves.2.net N₂ ∧ ∀ t, spot N₁ t 0 = spot N (t / 2) 0 ∧ spot N₂ t 0 = spot N ((1 + t) / 2) 0 := by
  obtain ⟨x, y⟩ := halves_sound hp.sound
  obtain ⟨hp, hc, two⟩ := hp
  have S := sound_real hp h
  obtain ⟨n, hl⟩ := Nat.exists_eq_add_one.2 (length_pos_of_ne_nil S.rows)
  have hr : ∀ r ∈ N, r.length = 0 + 1 := fun r hr => by
    obtain ⟨a, ha, k⟩ := exists_of_forall₂_right h hr
    rw [← k.length_eq, hc a ha]
  have e : p.halves = (⟨(cut (zipWith Pole.half) p.net).1⟩, ⟨(cut (zipWith Pole.half) p.net).2⟩) := by
    have w : (p.net.headD []).length < 2 := by
      cases k : p.net with
      | nil => simp
      | cons r l => rw [headD_cons, hc r (k ▸ mem_cons_self)]; norm_num
    unfold halves
    dsimp only
    rw [ite_eq_left (by rw [Bool.or_eq_true, decide_eq_true_eq]; exact .inl w)]
  obtain ⟨a, b⟩ := cut_reps (P := fun r : List Pole => r.length = 1) (φ := fun _ => 0) (mid := zipWith Pole.half)
    (fun {a b} ha hb => ⟨by simp [ha, hb], by simp⟩) hc
  obtain ⟨u, v⟩ := cut_rel (fun a b => zipWith_rel (R := Pole.Near) Pole.near_half a b) h
  rw [e] at x y ⊢
  refine ⟨⟨x, fun r => a.mem, two.trans a.1.ge⟩, ⟨y, fun r => b.mem, two.trans b.1.ge⟩, _, _, u, v, fun t => ?_⟩
  have one : ∀ {f}, Mean f → _ := fun {f} hf => (val_rows (s := 1 - t) (t := t) (u := 1 - 0) (v := 0) (f := f) hl hr hf).1
  have two : ∀ {f}, Mean f → _ := fun {f} hf => (val_rows (s := 1 - t) (t := t) (u := 1 - 0) (v := 0) (f := f) hl hr hf).2
  have c : 1 - t + t / 2 = 1 - t / 2 := by ring
  have c' : (1 - t) / 2 = 1 - (1 + t) / 2 := by ring
  have c'' : 1 - (1 + t) / 2 + t = (1 + t) / 2 := by ring
  constructor
  · simp only [spot, one (f := (·.x)) fun _ _ => rfl, one (f := (·.y)) fun _ _ => rfl, one (f := (·.z)) fun _ _ => rfl,
      one (f := (·.w)) fun _ _ => rfl, c]
  · simp only [spot, two (f := (·.x)) fun _ _ => rfl, two (f := (·.y)) fun _ _ => rfl, two (f := (·.z)) fun _ _ => rfl,
      two (f := (·.w)) fun _ _ => rfl, c', c'']

/-! ### Halving until all is shown -/

/-- What `holds` shows of the points of each piece, `lies` shows of the points of all the pieces it is given. -/
theorem lies_of_holds {S : Surf} {d : ℚ} {C : V3 ℝ → Prop}
    (hC : ∀ p : Patch, p.sound = true → p.holds S d = true → ∀ q ∈ p.points, C q) {n : ℕ} {l : List Patch} {work : ℕ}
    (hl : ∀ p ∈ l, p.sound = true) (h : (lies S d n l work).1 = some true) : ∀ p ∈ l, ∀ q ∈ p.points, C q := by
  suffices go : ∀ (n : ℕ) (l : List Patch) (told : Bool) (w : ℕ), (∀ p ∈ l, p.sound = true) → (lies.go S d n l told w).1 = some true →
      told = true ∧ ∀ p ∈ l, ∀ q ∈ p.points, C q from (go _ l _ _ hl h).2
  intro n
  induction n with
  | zero =>
    intro l told w _ h
    cases l with
    | nil => cases told <;> simp_all [lies.go]
    | cons p l => unfold lies.go at h; dsimp only at h; split at h <;> simp at h
  | succ n ih =>
    intro l told w hl h
    cases l with
    | nil => cases told <;> simp_all [lies.go]
    | cons p l =>
      have hp := hl p mem_cons_self
      have hl := fun q hq => hl q (mem_cons_of_mem _ hq)
      unfold lies.go at h
      dsimp only at h
      split_ifs at h <;> try (exfalso; revert h; simp; done)
      · obtain ⟨i, j⟩ := ih _ _ _ hl h
        exact ⟨i, forall_mem_cons.2 ⟨hC p hp (by assumption), j⟩⟩
      · exact absurd (ih _ _ _ hl h).1 (by simp)
      · obtain ⟨a, b⟩ := halves_sound hp
        obtain ⟨i, j⟩ := ih _ _ _ (forall_mem_cons.2 ⟨a, forall_mem_cons.2 ⟨b, hl⟩⟩) h
        rw [forall_mem_cons, forall_mem_cons] at j
        exact ⟨i, forall_mem_cons.2 ⟨fun q hq => (halves_spec hp hq).elim (j.1 q) (j.2.1 q), j.2.2⟩⟩

/-- Where `lies` is `some true`, every point of the pieces has a zero of the surface's polynomial within the distance `d`, or
`Surf.pinch` gives a bound for a box about it and the polynomial is no larger. -/
theorem lies_spec {S : Surf} (hs : S.Fit) {d : ℚ} (hd : 0 ≤ d) {n : ℕ} {l : List Patch} {work : ℕ} (hl : ∀ p ∈ l, p.sound = true)
    (h : (lies S d n l work).1 = some true) : ∀ p ∈ l, ∀ q ∈ p.points, S.Near d q ∨ S.Pinched d q :=
  lies_of_holds (fun p hp h _ hq => (holds_spec hs hd hp h hq).imp_right fun ⟨e, k, i⟩ => ⟨p.box, e, points_spec hp hq, k, i⟩) hl h

/-- A surface for which `Surf.pinch` has no bound: all but cones, tori, turned curves and some quadrics. -/
theorem lies_near {S : Surf} (hs : S.Fit) {d : ℚ} (hd : 0 ≤ d) (hn : ∀ b, S.pinch d b = none) {n : ℕ} {l : List Patch} {work : ℕ}
    (hl : ∀ p ∈ l, p.sound = true) (h : (lies S d n l work).1 = some true) : ∀ p ∈ l, ∀ q ∈ p.points, S.Near d q :=
  fun p hp q hq => (lies_spec hs hd hl h p hp q hq).resolve_right fun ⟨b, e, _, k, _⟩ => by simp [hn b] at k

end Patch
end LeanKernel
