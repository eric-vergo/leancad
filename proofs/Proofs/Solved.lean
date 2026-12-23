import Proofs.Quadratic
import Proofs.Roots

/-!
# Exact real roots of a polynomial

This file proves that `solved` returns every real root of a polynomial, and only roots. A polynomial of degree at most
two is solved by the quadratic formula. Repeated roots are split off through the gcd of the polynomial and its
derivative. A quartic symmetric about the mean of its roots is solved as a quadratic in the squared distance from that
mean. Otherwise an exact rational root is found and divided out.

## Main definitions

* `LeanKernel.Solves p l`: the list `l` consists of roots of `p` and contains all of them.

## Main statements

* `LeanKernel.Poly.gcd_spec`: the last element of the remainder chain is a gcd of the two polynomials.
* `LeanKernel.Poly.divMod_exact`: division by a divisor leaves no remainder.
* `LeanKernel.Poly.shift_spec'`: the coefficients of a polynomial shifted to be centred at `m`.
* `LeanKernel.solved_spec`: `solved` returns exactly the real roots of a nonzero polynomial.

## Tags

polynomial, real roots, gcd, repeated root, quartic, exact arithmetic
-/

open Polynomial

namespace LeanKernel.Poly

/-- A coefficient list of length at most `n` denotes the sum of its coefficients times the corresponding powers of
`X`. -/
theorem row_sum : ∀ (l : List Surd) (n : ℕ), l.length ≤ n → row l = ∑ i ∈ Finset.range n, C (l.getD i 0).val * X ^ i
  | [], n, _ => by simp [val_zero]
  | a :: l, 0, h => by simp at h
  | a :: l, n + 1, h => by
    rw [row_cons, row_sum l n (by simpa using h), Finset.sum_range_succ', Finset.mul_sum]
    simp only [List.getD_cons_succ, List.getD_cons_zero, pow_zero, mul_one, pow_succ]
    rw [add_comm]; congr 1; refine Finset.sum_congr rfl fun i _ => by ring

/-- The last element of the kernel's remainder chain of `a` and `b` is a greatest common divisor of `a` and `b`. -/
theorem gcd_spec {a b : Poly} (ha : a.Fit) (hb : b.Fit) :
    ((chain a b).getLast?.getD a).Fit ∧ ((chain a b).getLast?.getD a).real ∣ a.real ∧
      ((chain a b).getLast?.getD a).real ∣ b.real ∧
      ∀ d, d ∣ a.real → d ∣ b.real → d ∣ ((chain a b).getLast?.getD a).real := by
  obtain ⟨fs, l, el, hd, lk⟩ := chain_spec ha hb
  obtain ⟨g, gl, g1, g2, g3⟩ := linked_last lk
  rw [← el, List.getLast?_map, Option.map_eq_some_iff] at gl
  obtain ⟨G, hG, rfl⟩ := gl
  rw [hG, Option.getD_some]
  rw [hd] at g2 g3
  exact ⟨fs G (List.mem_of_getLast? hG), g1, g2, g3⟩

/-- Division of `a` by a divisor `b` of `a` leaves no remainder. -/
theorem divMod_exact {a b : Poly} (ha : a.Fit) (hb : b.Fit) (b0 : b.real ≠ 0) (d : b.real ∣ a.real) :
    (divMod a b).1.Fit ∧ (divMod a b).1.real * b.real = a.real := by
  obtain ⟨fq, fr, e, len⟩ := divMod_spec ha hb b0
  refine ⟨fq, ?_⟩
  by_cases r0 : (divMod a b).2.real = 0
  · rw [e, r0, add_zero]
  exfalso
  have dr : b.real ∣ (divMod a b).2.real := by
    have : (divMod a b).2.real = a.real - (divMod a b).1.real * b.real := by rw [e]; ring
    rw [this]; exact dvd_sub d (dvd_mul_left _ _)
  have := natDegree_le_of_dvd dr r0
  have B := (degree_spec hb b0).1
  have R := (degree_spec fr r0).1
  omega

theorem row_coeff : ∀ (l : List Surd) (i : ℕ), (row l).coeff i = (l.getD i 0).val
  | [], i => by simp [val_zero]
  | a :: l, 0 => by simp
  | a :: l, i + 1 => by simp [row_coeff l i]

/-- The coefficient list `[m, 1]` denotes `X + m`. -/
theorem lin_spec {m : Surd} (hm : m.Fit) : (⟨[m, 1]⟩ : Poly).Fit ∧ (⟨[m, 1]⟩ : Poly).real = X + C m.val := by
  refine ⟨⟨fun a h => ?_, fun a h => ?_⟩, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact hm
    · exact fit_one
  · simp at h; subst h; rw [Surd.val_one]; norm_num
  · simp [real, Surd.val_one]; ring

/-- The polynomial shifted to be centred at `m`, built from the coefficients by Horner's scheme: its value at `y` is
the original polynomial's value at `m + y`. -/
theorem shift_spec' {m : Surd} (hm : m.Fit) : ∀ l : List Surd, FitRow l →
    (l.foldr (fun a (q : Poly) => (q.mul ⟨[m, 1]⟩).add (.const a)) ⟨[]⟩).Fit ∧
    (l.foldr (fun a (q : Poly) => (q.mul ⟨[m, 1]⟩).add (.const a)) ⟨[]⟩).real = (row l).comp (X + C m.val)
  | [], _ => ⟨fit_nil, by simp [real]⟩
  | a :: l, h => by
    obtain ⟨f, e⟩ := shift_spec' hm l h.tail
    have L := lin_spec hm
    have M := mul_spec f L.1
    have K := const_spec h.head
    have A := add_spec M.1 K.1
    refine ⟨A.1, ?_⟩
    simp only [List.foldr_cons]
    rw [A.2, M.2, K.2, e, L.2, row_cons, add_comp, mul_comp, C_comp, X_comp]; ring

/-- The coefficients of a quartic shifted to be centred at `m`. -/
theorem quartic_comp (a0 a1 a2 a3 a4 m : ℝ) :
    (C a0 + C a1 * X + C a2 * X ^ 2 + C a3 * X ^ 3 + C a4 * X ^ 4 : ℝ[X]).comp (X + C m) =
      C (a0 + a1 * m + a2 * m ^ 2 + a3 * m ^ 3 + a4 * m ^ 4) + C (a1 + 2 * a2 * m + 3 * a3 * m ^ 2 + 4 * a4 * m ^ 3) * X +
      C (a2 + 3 * a3 * m + 6 * a4 * m ^ 2) * X ^ 2 + C (a3 + 4 * a4 * m) * X ^ 3 + C a4 * X ^ 4 := by
  simp only [add_comp, mul_comp, C_comp, X_comp, pow_comp, C_add, C_mul, C_pow]
  have h2 : (C 2 : ℝ[X]) = 2 := rfl
  have h3 : (C 3 : ℝ[X]) = 3 := rfl
  have h4 : (C 4 : ℝ[X]) = 4 := rfl
  have h6 : (C 6 : ℝ[X]) = 6 := rfl
  rw [h2, h3, h4, h6]; ring

theorem quartic_coeff (c0 c1 c2 c3 c4 : ℝ) :
    let q : ℝ[X] := C c0 + C c1 * X + C c2 * X ^ 2 + C c3 * X ^ 3 + C c4 * X ^ 4
    q.coeff 0 = c0 ∧ q.coeff 1 = c1 ∧ q.coeff 2 = c2 ∧ q.coeff 3 = c3 ∧ q.coeff 4 = c4 := by
  intro q
  simp [q, coeff_X, coeff_C, coeff_X_pow]

end LeanKernel.Poly

namespace LeanKernel

open scoped Quick
open LeanKernel.Poly

theorem mapM_ok {α β : Type} {f : α → Res β} : ∀ {l : List α} {r : List β}, l.mapM f = .ok r →
    List.Forall₂ (fun a b => f a = .ok b) l r
  | [], r, h => by
    have : r = [] := (Except.ok.inj h).symm
    subst this; exact .nil
  | a :: l, r, h => by
    rw [List.mapM_cons] at h
    cases e : f a with
    | error _ => rw [e] at h; cases h
    | ok b =>
    cases e' : l.mapM f with
    | error _ => rw [e] at h; simp only [bind, Except.bind] at h; rw [e'] at h; cases h
    | ok bs =>
    rw [e] at h; simp only [bind, Except.bind] at h; rw [e'] at h
    cases (Except.ok.inj h)
    exact .cons e (mapM_ok e')

theorem getD_fit' {l : List Surd} (h : FitRow l) (i : ℕ) : (l.getD i 0).Fit := by
  rw [List.getD_eq_getElem?_getD]
  cases e : l[i]? with
  | none => exact fit_zero
  | some a => exact h a (List.mem_of_getElem? e)

/-- For a nonzero polynomial, the degree the kernel computes is Mathlib's `natDegree`. -/
theorem degree_eq {p : Poly} (hp : p.Fit) (p0 : p.real ≠ 0) : p.degree = p.real.natDegree := by
  have := (degree_spec hp p0).1; unfold Poly.degree; omega

theorem forall₂_left {α β : Type} {R : α → β → Prop} : ∀ {l : List α} {r : List β}, List.Forall₂ R l r → ∀ a ∈ l, ∃ b ∈ r, R a b
  | _, _, .nil, a, m => by simp at m
  | _, _, .cons h t, a, m => by
    rcases List.mem_cons.1 m with rfl | m
    · exact ⟨_, List.mem_cons_self .., h⟩
    · obtain ⟨b, mb, k⟩ := forall₂_left t a m; exact ⟨b, List.mem_cons_of_mem _ mb, k⟩

theorem forall₂_right {α β : Type} {R : α → β → Prop} : ∀ {l : List α} {r : List β}, List.Forall₂ R l r → ∀ b ∈ r, ∃ a ∈ l, R a b
  | _, _, .nil, b, m => by simp at m
  | _, _, .cons h t, b, m => by
    rcases List.mem_cons.1 m with rfl | m
    · exact ⟨_, List.mem_cons_self .., h⟩
    · obtain ⟨a, ma, k⟩ := forall₂_right t b m; exact ⟨a, List.mem_cons_of_mem _ ma, k⟩

/-- `Solves p l` holds when every element of `l` is a well-formed root of `p`, and every real root of `p` is in `l`. -/
def Solves (p : ℝ[X]) (l : List Surd) : Prop := (∀ r ∈ l, r.Fit ∧ p.eval r.val = 0) ∧ ∀ x, p.eval x = 0 → ∃ r ∈ l, r.val = x

theorem solved_spec : ∀ (fuel : ℕ) {p : Poly} {l : List Surd}, p.Fit → p.real ≠ 0 → p.real.natDegree ≤ fuel →
    solved fuel p = .ok l → Solves p.real l
  | 0, p, l, hp, p0, dg, h => by
    cases h
    refine ⟨by simp, fun x e => ?_⟩
    rw [eq_C_of_natDegree_le_zero dg] at e p0
    simp only [eval_C] at e; rw [e, C_0] at p0; exact absurd rfl p0
  | fuel + 1, p, l, hp, p0, dg, h => by
    unfold solved at h
    have z : p.isZero = false := by
      cases k : p.isZero
      · rfl
      · exact absurd ((isZero_spec hp).1 k) p0
    rw [if_neg (by simp [z])] at h
    have D := degree_eq hp p0
    split_ifs at h with d2
    · -- Degree at most two.
      have fr := hp.1
      have len : p.c.length ≤ 3 := by have := (degree_spec hp p0).1; omega
      have ev : ∀ x, p.real.eval x = (p.c.getD 2 0).val * x ^ 2 + (p.c.getD 1 0).val * x + (p.c.getD 0 0).val := fun x => by
        rw [Poly.real, row_sum _ 3 len]; simp [Finset.sum_range_succ]; ring
      obtain ⟨S, K⟩ := curve_roots_spec (getD_fit' fr 2) (getD_fit' fr 1) (getD_fit' fr 0) h
      refine ⟨fun r m => ⟨(S r m).1, by rw [ev]; exact (S r m).2⟩, fun x e => ?_⟩
      rw [ev] at e
      by_cases k : (p.c.getD 2 0).val = 0 ∧ (p.c.getD 1 0).val = 0
      · exfalso; apply p0
        rw [k.1, k.2] at e
        have c : p.real = C (p.c.getD 0 0).val := by
          rw [Poly.real, row_sum _ 3 len]
          simp only [Finset.sum_range_succ, Finset.sum_range_zero, k.1, k.2, map_zero, zero_mul, add_zero, zero_add, pow_zero,
            mul_one]
        rw [c, show (p.c.getD 0 0).val = 0 by simpa using e, C_0]
      · exact K k x e
    dsimp only at h
    split_ifs at h with tw bq
    · -- Repeated roots, split off through the gcd with the derivative.
      set T := (chain p (deriv p)).getLast?.getD p with hT
      have dv := deriv_spec hp
      obtain ⟨fT, Tp, Td, -⟩ := gcd_spec hp dv.1
      rw [← hT] at fT Tp Td
      rw [dv.2] at Td
      have T0 : T.real ≠ 0 := fun k => by
        have := (isZero_spec fT).2 k
        simp only [Poly.isZero, List.isEmpty_iff] at this
        simp [Poly.degree, this] at tw
      have dp0 : derivative p.real ≠ 0 := fun k => by
        have := derivative_eq_zero.1 k; omega
      have dT := natDegree_le_of_dvd Td dp0
      have dd := natDegree_derivative_le p.real
      have tD := degree_eq fT T0
      obtain ⟨fO, eO⟩ := divMod_exact hp fT T0 Tp
      set O := (divMod p T).1 with hO
      have O0 : O.real ≠ 0 := fun k => p0 (by rw [← eO, k, zero_mul])
      obtain ⟨fG, GO, GT, -⟩ := gcd_spec fO fT
      set G := (chain O T).getLast?.getD O with hG
      have G0 : G.real ≠ 0 := fun k => O0 (by rw [k] at GO; exact zero_dvd_iff.1 GO)
      obtain ⟨fS, eS⟩ := divMod_exact fO fG G0 GO
      set S := (divMod O G).1 with hS
      have S0 : S.real ≠ 0 := fun k => O0 (by rw [← eS, k, zero_mul])
      have nS : S.real.natDegree ≤ O.real.natDegree := natDegree_le_of_dvd ⟨G.real, by rw [eS]⟩ O0
      have nO : O.real.natDegree + T.real.natDegree = p.real.natDegree := by rw [← eO, natDegree_mul O0 T0]
      cases e1 : solved fuel T with
      | error _ => rw [e1] at h; cases h
      | ok lT =>
      cases e2 : solved fuel S with
      | error _ => rw [e1] at h; simp only [bind, Except.bind] at h; rw [e2] at h; cases h
      | ok lS =>
      rw [e1] at h; simp only [bind, Except.bind] at h; rw [e2] at h
      cases (Except.ok.inj h)
      have IT := solved_spec fuel fT T0 (by omega) e1
      have IS := solved_spec fuel fS S0 (by omega) e2
      refine ⟨fun r m => ?_, fun x e => ?_⟩
      · rcases List.mem_append.1 m with m | m
        · exact ⟨(IT.1 r m).1, by rw [← eO, eval_mul, (IT.1 r m).2, mul_zero]⟩
        · exact ⟨(IS.1 r m).1, by rw [← eO, ← eS, eval_mul, eval_mul, (IS.1 r m).2, zero_mul, zero_mul]⟩
      · by_cases t : T.real.eval x = 0
        · obtain ⟨r, m, v⟩ := IT.2 x t; exact ⟨r, List.mem_append_left _ m, v⟩
        · rw [← eO, eval_mul] at e
          have o := (mul_eq_zero.1 e).resolve_right t
          obtain ⟨k, hk⟩ := GT
          have g : G.real.eval x ≠ 0 := fun g => t (by rw [hk, eval_mul, g, zero_mul])
          rw [← eS, eval_mul] at o
          obtain ⟨r, m, v⟩ := IS.2 x ((mul_eq_zero.1 o).resolve_right g)
          exact ⟨r, List.mem_append_right _ m, v⟩
    · -- A quartic symmetric about the mean of its roots.
      simp only [Bool.and_eq_true, decide_eq_true_eq] at bq
      obtain ⟨d4, q1⟩ := bq
      have fr := hp.1
      have len : p.c.length = 5 := by have := (degree_spec hp p0).1; omega
      set m := -(p.c.getD (p.degree - 1) 0 / (Surd.ofRat ↑p.degree * p.c.getD p.degree 0)) with hm
      rw [d4] at hm
      have f4 := getD_fit' fr 4
      have a4 : (p.c.getD 4 0).val ≠ 0 := by
        have := (degree_spec hp p0).2.2.2
        rwa [Poly.lead, List.getLast?_eq_getElem?, len, ← List.getD_eq_getElem?_getD] at this
      have f4' : (Surd.ofRat ((4 : ℕ) : ℚ) * p.c.getD 4 0).Fit := (Surd.mul_fit (Surd.fit_ofRat _) f4).1
      have dm := Surd.div_spec (getD_fit' fr 3) f4'
      have fm : m.Fit := by rw [hm]; exact (Surd.neg_fit dm.1).1
      have vm : m.val = -((p.c.getD 3 0).val / (4 * (p.c.getD 4 0).val)) := by
        rw [hm, Surd.val_neg, dm.2, Surd.val_mul (Surd.fit_ofRat _).real f4.real, Surd.val_ofRat]; norm_num
      set q := List.foldr (fun a (q : Poly) => (q.mul ⟨[m, 1]⟩).add (const a)) (⟨[]⟩ : Poly) p.c with hq
      obtain ⟨fq, eq⟩ := shift_spec' fm p.c fr
      rw [← hq] at fq eq
      have sh : ∀ y, q.real.eval y = p.real.eval (m.val + y) := fun y => by
        rw [eq, eval_comp, Poly.real]; simp only [eval_add, eval_X, eval_C]; rw [add_comm]
      have ep : p.real = C (p.c.getD 0 0).val + C (p.c.getD 1 0).val * X + C (p.c.getD 2 0).val * X ^ 2 +
          C (p.c.getD 3 0).val * X ^ 3 + C (p.c.getD 4 0).val * X ^ 4 := by
        rw [Poly.real, row_sum _ 5 len.le]; simp only [Finset.sum_range_succ, Finset.sum_range_zero]; ring
      rw [show row p.c = p.real from rfl, ep, quartic_comp] at eq
      have qc := quartic_coeff ((p.c.getD 0 0).val + (p.c.getD 1 0).val * m.val + (p.c.getD 2 0).val * m.val ^ 2 +
        (p.c.getD 3 0).val * m.val ^ 3 + (p.c.getD 4 0).val * m.val ^ 4)
        ((p.c.getD 1 0).val + 2 * (p.c.getD 2 0).val * m.val + 3 * (p.c.getD 3 0).val * m.val ^ 2 +
          4 * (p.c.getD 4 0).val * m.val ^ 3)
        ((p.c.getD 2 0).val + 3 * (p.c.getD 3 0).val * m.val + 6 * (p.c.getD 4 0).val * m.val ^ 2)
        ((p.c.getD 3 0).val + 4 * (p.c.getD 4 0).val * m.val) (p.c.getD 4 0).val
      simp only at qc
      rw [← eq, Poly.real, row_coeff, row_coeff, row_coeff, row_coeff, row_coeff] at qc
      obtain ⟨c0, c1, c2, c3, c4⟩ := qc
      have z1 : (q.c.getD 1 0).val = 0 := by
        have := (Surd.isZero_spec (getD_fit' fq.1 1)).1 q1; exact this
      have z3 : (p.c.getD 3 0).val + 4 * (p.c.getD 4 0).val * m.val = 0 := by rw [vm]; field_simp; ring
      rw [c1] at z1
      -- At `m + y` it is a quadratic in `y²`.
      have key : ∀ y, p.real.eval (m.val + y) = (q.c.getD 4 0).val * (y ^ 2) ^ 2 + (q.c.getD 2 0).val * y ^ 2 +
          (q.c.getD 0 0).val := fun y => by
        rw [← sh, eq, c4, c2, c0]; simp only [eval_add, eval_mul, eval_C, eval_X, eval_pow]
        linear_combination y * z1 + y ^ 3 * z3
      have nonneg : ∀ x : Surd, x.Fit → (decide (x.sign ≥ 0) = true ↔ 0 ≤ x.val) := fun x fx => by
        rw [decide_eq_true_iff, Surd.sign_spec fx]
        rcases lt_trichotomy x.val 0 with k | k | k
        · simp [sign_neg k]; linarith
        · simp [k]
        · simp [sign_pos k]; linarith
      cases e1 : Curve.roots (q.c.getD 4 0) (q.c.getD 2 0) (q.c.getD 0 0) with
      | error _ => rw [e1] at h; cases h
      | ok sq =>
      rw [e1] at h; simp only [bind, Except.bind] at h
      split at h
      · cases h
      rename_i L e2
      dsimp only [pure, Except.pure] at h; cases (Except.ok.inj h)
      obtain ⟨Sq, Kq⟩ := curve_roots_spec (getD_fit' fq.1 4) (getD_fit' fq.1 2) (getD_fit' fq.1 0) e1
      have F := mapM_ok e2
      refine ⟨fun r mr => ?_, fun x e => ?_⟩
      · obtain ⟨ys, my, ry⟩ := List.mem_flatten.1 mr
        obtain ⟨x, mx, fx⟩ := forall₂_right F ys my
        obtain ⟨R, hR, rfl⟩ :
          ∃ R, rootOf "where two surfaces cross" x = .ok R ∧ ys = [m + R, m - R] := by
            split at fx
            · cases fx
            · rename_i R hR; exact ⟨R, hR, (Except.ok.inj fx).symm⟩
        obtain ⟨xs, sg⟩ := List.mem_filter.1 mx
        have sx := Sq x xs
        obtain ⟨fR, vR⟩ := rootOf_spec sx.1 hR
        have R2 : R.val ^ 2 = x.val := by rw [vR, Real.sq_sqrt ((nonneg x sx.1).1 sg)]
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ry
        rcases ry with rfl | rfl
        · refine ⟨(Surd.add_fit fm fR).1, ?_⟩
          rw [Surd.val_add, key, R2]; exact sx.2
        · refine ⟨(Surd.sub_fit fm fR).1, ?_⟩
          rw [Surd.val_sub, sub_eq_add_neg, key, neg_sq, R2]; exact sx.2
      · have k := key (x - m.val)
        rw [show m.val + (x - m.val) = x by ring, e] at k
        have q4 : (q.c.getD 4 0).val ≠ 0 := by rw [c4]; exact a4
        obtain ⟨S, mS, vS⟩ := Kq (fun k => q4 k.1) ((x - m.val) ^ 2) (by linarith)
        have fS := (Sq S mS).1
        obtain ⟨ys, my, fy⟩ := forall₂_left F S (List.mem_filter.2 ⟨mS, (nonneg S fS).2 (by rw [vS]; positivity)⟩)
        obtain ⟨R, hR, rfl⟩ :
          ∃ R, rootOf "where two surfaces cross" S = .ok R ∧ ys = [m + R, m - R] := by
            split at fy
            · cases fy
            · rename_i R hR; exact ⟨R, hR, (Except.ok.inj fy).symm⟩
        obtain ⟨fR, vR⟩ := rootOf_spec fS hR
        rw [vS, Real.sqrt_sq_eq_abs] at vR
        rcases le_or_gt 0 (x - m.val) with y0 | y0
        · exact ⟨m + R, List.mem_flatten.2 ⟨_, my, by simp⟩, by rw [Surd.val_add, vR, abs_of_nonneg y0]; ring⟩
        · exact ⟨m - R, List.mem_flatten.2 ⟨_, my, by simp⟩, by rw [Surd.val_sub, vR, abs_of_neg y0]; ring⟩
    · -- Otherwise an exact rational root is found and divided out.
      split at h
      · rename_i ls hr
        obtain ⟨-, rs, F, -, all⟩ := roots_spec hp hr
        split_ifs at h with emp
        · dsimp only [pure, Except.pure] at h; cases (Except.ok.inj h)
          refine ⟨by simp, fun x e => ?_⟩
          rw [List.isEmpty_iff.1 emp] at F
          cases F; exact absurd ((all x).2 e) (by simp)
        split at h
        · rename_i r hr2
          obtain ⟨a, -, fa⟩ := List.exists_of_findSome?_eq_some hr2
          split_ifs at fa with k
          cases fa
          set r := Surd.ofRat (a.rat 53) with hr'
          have fr : r.Fit := Surd.fit_ofRat _
          have ev := eval_spec hp fr
          have pr : p.real.eval r.val = 0 := by rw [← ev.2]; exact (Surd.isZero_spec ev.1).1 k
          have L := lin_spec (Surd.neg_fit fr).1
          rw [Surd.val_neg, map_neg, ← sub_eq_add_neg] at L
          have dv : (⟨[-r, 1]⟩ : Poly).real ∣ p.real := by rw [L.2]; exact dvd_iff_isRoot.2 pr
          have L0 : (⟨[-r, 1]⟩ : Poly).real ≠ 0 := by rw [L.2]; exact X_sub_C_ne_zero _
          obtain ⟨fQ, eQ⟩ := divMod_exact hp L.1 L0 dv
          set Q := (divMod p ⟨[-r, 1]⟩).1 with hQ
          have Q0 : Q.real ≠ 0 := fun k => p0 (by rw [← eQ, k, zero_mul])
          have nQ : Q.real.natDegree + 1 = p.real.natDegree := by
            rw [← eQ, natDegree_mul Q0 L0, L.2, natDegree_X_sub_C]
          cases e : solved fuel Q with
          | error _ => rw [e] at h; cases h
          | ok lQ =>
          rw [e] at h; dsimp only [bind, Except.bind, pure, Except.pure] at h; cases (Except.ok.inj h)
          have IQ := solved_spec fuel fQ Q0 (by omega) e
          refine ⟨fun s m => ?_, fun x ex => ?_⟩
          · rcases List.mem_cons.1 m with rfl | m
            · exact ⟨fr, pr⟩
            · exact ⟨(IQ.1 s m).1, by rw [← eQ, eval_mul, (IQ.1 s m).2, zero_mul]⟩
          · by_cases xr : x = r.val
            · exact ⟨r, List.mem_cons_self .., xr.symm⟩
            · rw [← eQ, eval_mul, L.2] at ex
              simp only [eval_sub, eval_X, eval_C] at ex
              obtain ⟨s, m, v⟩ := IQ.2 x ((mul_eq_zero.1 ex).resolve_right (sub_ne_zero.2 xr))
              exact ⟨s, List.mem_cons_of_mem _ m, v⟩
        · cases h
      · cases h


end LeanKernel
