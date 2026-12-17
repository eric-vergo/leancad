import Proofs.Enclose
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Arcosh

/-!
# Exact zero tests for sums of arc cosines

This file proves that the kernel's exact tests that a sum of arc cosines, or of inverse hyperbolic cosines, is zero
are sound. `Val.noTurn` handles integer multiples, by composing the rotations they amount to, and `Val.related`
handles rational multiples, by integer relations among the arcs that `noTurn` proves.

A rotation is a pair of exact numbers `(cos t, sin t)`, or `(cosh t, sinh t)` when `wide` holds: `times` adds the
angles of two rotations, and `power` multiplies the angle of one by a natural number. The relations themselves are in
effect found in floating point, by lattice reduction on enclosures, but only relations that `noTurn` proves are used,
so how they are found is not part of what is proved.

## Main definitions

* `LeanKernel.Val.Law wide C S`: the addition laws for `cos` and `sin`, or for `cosh` and `sinh`.
* `LeanKernel.Val.IsTurn C S z t`: the pair of exact numbers `z` is `(C t, S t)`.
* `LeanKernel.Val.arcOf`, `LeanKernel.Val.arcTotal`: the value of an arc, and of a sum of integer multiples of arcs.

## Main statements

* `LeanKernel.Val.times_spec`, `LeanKernel.Val.power_spec`: composing rotations adds and multiplies their angles.
* `LeanKernel.Val.noTurn_spec`: when `noTurn` holds, the sum of integer multiples of arcs is zero.
* `LeanKernel.Val.inSpan_spec`: a rational combination of rows with zero weighted sum has zero weighted sum.
* `LeanKernel.Val.related_spec`: when `related` holds, the sum of rational multiples of arcs is zero.

## Tags

arc cosine, inverse hyperbolic cosine, rotation, zero test, integer relation, exact arithmetic
-/

namespace LeanKernel.Val
open Surd

/-! ### Rotations -/

/-- `Law wide C S` states the addition laws that `times wide` relies on: `C` and `S` behave as `cos` and `sin`, or as
`cosh` and `sinh` when `wide` holds. -/
structure Law (wide : Bool) (C S : ℝ → ℝ) : Prop where
  zero : C 0 = 1 ∧ S 0 = 0
  neg : ∀ a, C (-a) = C a ∧ S (-a) = -S a
  add : ∀ a b, C (a + b) = (if wide then C a * C b + S a * S b else C a * C b - S a * S b) ∧
    S (a + b) = C a * S b + S a * C b

theorem law_round : Law false Real.cos Real.sin :=
  ⟨⟨Real.cos_zero, Real.sin_zero⟩, fun a => ⟨Real.cos_neg a, Real.sin_neg a⟩,
    fun a b => ⟨by simp [Real.cos_add], by rw [Real.sin_add]; ring⟩⟩

theorem law_wide : Law true Real.cosh Real.sinh :=
  ⟨⟨Real.cosh_zero, Real.sinh_zero⟩, fun a => ⟨Real.cosh_neg a, Real.sinh_neg a⟩,
    fun a b => ⟨by simp [Real.cosh_add], by rw [Real.sinh_add]; ring⟩⟩

/-- `IsTurn C S z t` holds when `z` is a pair of well-formed exact numbers with values `(C t, S t)`. -/
def IsTurn (C S : ℝ → ℝ) (z : Surd × Surd) (t : ℝ) : Prop :=
  z.1.Fit ∧ z.2.Fit ∧ z.1.val = C t ∧ z.2.val = S t

theorem times_spec {wide : Bool} {C S : ℝ → ℝ} (L : Law wide C S) {a b : Surd × Surd} {s t : ℝ}
    (ha : IsTurn C S a s) (hb : IsTurn C S b t) : IsTurn C S (times wide a b) (s + t) := by
  obtain ⟨a1, a2, va1, va2⟩ := ha
  obtain ⟨b1, b2, vb1, vb2⟩ := hb
  have m11 := (mul_fit a1 b1).1; have m22 := (mul_fit a2 b2).1
  have m12 := (mul_fit a1 b2).1; have m21 := (mul_fit a2 b1).1
  have e11 := val_mul a1.real b1.real; have e22 := val_mul a2.real b2.real
  have e12 := val_mul a1.real b2.real; have e21 := val_mul a2.real b1.real
  obtain ⟨c, sn⟩ := L.add s t
  refine ⟨?_, (add_fit m12 m21).1, ?_, ?_⟩
  · cases wide
    · exact (sub_fit m11 m22).1
    · exact (add_fit m11 m22).1
  · cases wide
    · simp only [times, Bool.false_eq_true, ite_false] at c ⊢
      rw [val_sub, e11, e22, c, va1, va2, vb1, vb2]
    · simp only [times, ite_true] at c ⊢
      rw [val_add, e11, e22, c, va1, va2, vb1, vb2]
  · simp only [times]; rw [val_add, e12, e21, sn, va1, va2, vb1, vb2]

theorem one_turn {C S : ℝ → ℝ} {wide : Bool} (L : Law wide C S) : IsTurn C S ((1, 0) : Surd × Surd) 0 :=
  ⟨fit_ofRat 1, fit_ofRat 0, by rw [L.zero.1]; exact val_one, by rw [L.zero.2]; exact val_nil⟩

theorem power_spec {wide : Bool} {C S : ℝ → ℝ} (L : Law wide C S) (n : ℕ) :
    ∀ {z : Surd × Surd} {t : ℝ}, IsTurn C S z t → IsTurn C S (power wide z n) (n * t) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro z t hz
    rw [power]
    by_cases n0 : n = 0
    · simp only [n0, ite_true, Nat.cast_zero, zero_mul]; exact one_turn L
    simp only [n0, ite_false]
    have h := ih (n / 2) (by omega) (times_spec L hz hz)
    by_cases odd : n % 2 = 1
    · simp only [odd, ite_true]
      have e : (n : ℝ) * t = t + ((n / 2 : ℕ) : ℝ) * (t + t) := by
        have : (n : ℝ) = 2 * ((n / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast (by omega : n = 2 * (n / 2) + 1)
        rw [this]; ring
      rw [e]; exact times_spec L hz h
    · simp only [odd, ite_false]
      have e : (n : ℝ) * t = ((n / 2 : ℕ) : ℝ) * (t + t) := by
        have : (n : ℝ) = 2 * ((n / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : n = 2 * (n / 2))
        rw [this]; ring
      rw [e]; exact h

/-! ### Integer multiples: `noTurn` -/

/-- `arcOf wide x` is `arccos x`, or `arcosh x` when `wide` holds, and `π` when there is no cosine. -/
noncomputable def arcOf (wide : Bool) : Option Surd → ℝ
  | none => Real.pi
  | some x => if wide then Real.arcosh x.val else Real.arccos x.val

/-- `Good wide x` holds when `x` is an arc as the kernel stores it: a well-formed number in `[0, 1]` for an arc cosine
(`Val.acos` maps a negative cosine to `π` minus the arc cosine of its negation), or at least 1 for an inverse hyperbolic
cosine. The arc `π` occurs only among arc cosines. -/
def Good (wide : Bool) : Option Surd → Prop
  | none => wide = false
  | some x => x.Fit ∧ if wide then 1 ≤ x.val else 0 ≤ x.val ∧ x.val ≤ 1

/-- `arcTotal wide l` is the sum of the integer multiples of arcs in `l`. -/
noncomputable def arcTotal (wide : Bool) (l : List (Option Surd × ℤ)) : ℝ := (l.map fun p => (p.2 : ℝ) * arcOf wide p.1).sum

/-- `cosOf wide` and `sinOf wide` are `cos` and `sin`, or `cosh` and `sinh` when `wide` holds. -/
noncomputable def cosOf (wide : Bool) : ℝ → ℝ := if wide then Real.cosh else Real.cos
noncomputable def sinOf (wide : Bool) : ℝ → ℝ := if wide then Real.sinh else Real.sin

theorem law (wide : Bool) : Law wide (cosOf wide) (sinOf wide) := by
  cases wide
  · exact law_round
  · exact law_wide

theorem one_fit {x : Surd} (hx : x.Fit) (wide : Bool) :
    (if wide then x * x - 1 else 1 - x * x).Fit ∧
      (if wide then x * x - 1 else 1 - x * x).val = if wide then x.val ^ 2 - 1 else 1 - x.val ^ 2 := by
  have m := (mul_fit hx hx).1
  have e := val_mul hx.real hx.real
  cases wide
  · exact ⟨(sub_fit (fit_ofRat 1) m).1, by simp only [Bool.false_eq_true, ite_false]; rw [val_sub, e, val_one]; ring⟩
  · exact ⟨(sub_fit m (fit_ofRat 1)).1, by simp only [ite_true]; rw [val_sub, e, val_one]; ring⟩

/-- `unitOf wide x` is the rotation by the arc `arcOf wide x`. -/
def unitOf (wide : Bool) : Option Surd → Option (Surd × Surd)
  | none => some ((-1, 0) : Surd × Surd)
  | some x => (if wide then x * x - 1 else 1 - x * x).root?.map (x, ·)

theorem turnStep_eq (wide : Bool) (z : Surd × Surd) (x : Option Surd) (n : ℤ) :
    turnStep wide z (x, n) = (unitOf wide x).bind fun one =>
      some (times wide z (power wide (if n < 0 then (one.1, -one.2) else one) n.natAbs)) := by
  cases x <;> rfl

theorem unitOf_spec {wide : Bool} {x : Option Surd} {one : Surd × Surd} (g : Good wide x) (e : unitOf wide x = some one) :
    IsTurn (cosOf wide) (sinOf wide) one (arcOf wide x) := by
  cases x with
  | none =>
    simp only [unitOf, Option.some.injEq] at e
    subst e
    simp only [Good] at g; subst g
    refine ⟨(neg_fit (fit_ofRat 1)).1, fit_ofRat 0, ?_, ?_⟩
    · show (-(1 : Surd)).val = _; rw [val_neg, val_one]; simp [cosOf, arcOf]
    · show (0 : Surd).val = _; rw [val_nil]; simp [sinOf, arcOf]
  | some x =>
    obtain ⟨hx, r⟩ := g
    simp only [unitOf, Option.map_eq_some_iff] at e
    obtain ⟨y, hy, rfl⟩ := e
    obtain ⟨f, v⟩ := one_fit hx wide
    obtain ⟨yf, yv, _⟩ := root_spec f hy
    refine ⟨hx, yf, ?_, ?_⟩
    · cases wide
      · simp only [cosOf, arcOf, Bool.false_eq_true, ite_false] at r ⊢; rw [Real.cos_arccos (by linarith) r.2]
      · simp only [cosOf, arcOf, ite_true] at r ⊢; rw [Real.cosh_arcosh r]
    · rw [yv, v]; cases wide
      · simp [sinOf, arcOf, Real.sin_arccos]
      · simp only [ite_true] at r; simp [sinOf, arcOf, Real.sinh_arcosh r]

theorem turnStep_spec {wide : Bool} {z w : Surd × Surd} {A : ℝ} {p : Option Surd × ℤ}
    (hz : IsTurn (cosOf wide) (sinOf wide) z A) (g : Good wide p.1) (h : turnStep wide z p = some w) :
    IsTurn (cosOf wide) (sinOf wide) w (A + p.2 * arcOf wide p.1) := by
  obtain ⟨x, n⟩ := p
  rw [turnStep_eq, Option.bind_eq_some_iff] at h
  obtain ⟨one, e, h⟩ := h
  simp only [Option.some.injEq] at h; subst h
  have u := unitOf_spec g e
  have L := law wide
  -- For a negative multiple, the rotation is reversed.
  have back : IsTurn (cosOf wide) (sinOf wide) (if n < 0 then (one.1, -one.2) else one)
      (if n < 0 then -arcOf wide x else arcOf wide x) := by
    split_ifs
    · obtain ⟨a, b, c, d⟩ := u
      exact ⟨a, (neg_fit b).1, by rw [(L.neg _).1]; exact c, by rw [val_neg, d, (L.neg _).2]⟩
    · exact u
  have pw := power_spec L n.natAbs back
  have e : ((n.natAbs : ℕ) : ℝ) * (if n < 0 then -arcOf wide x else arcOf wide x) = n * arcOf wide x := by
    split_ifs with neg
    · rw [Nat.cast_natAbs, Int.cast_abs, abs_of_neg (by exact_mod_cast neg)]; ring
    · rw [Nat.cast_natAbs, Int.cast_abs, abs_of_nonneg (by exact_mod_cast not_lt.1 neg)]
  rw [e] at pw
  exact times_spec L hz pw

theorem fold_spec {wide : Bool} : ∀ (l : List (Option Surd × ℤ)) {z w : Surd × Surd} {A : ℝ},
    IsTurn (cosOf wide) (sinOf wide) z A → (∀ p ∈ l, Good wide p.1) → l.foldlM (turnStep wide) z = some w →
      IsTurn (cosOf wide) (sinOf wide) w (A + arcTotal wide l)
  | [], z, w, A, hz, _, h => by
    simp only [List.foldlM_nil, Option.pure_def, Option.some.injEq] at h; subst h; simpa [arcTotal] using hz
  | p :: l, z, w, A, hz, g, h => by
    simp only [List.foldlM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨z', e, h⟩ := h
    have := fold_spec l (turnStep_spec hz (g p (List.mem_cons_self ..)) e) (fun q m => g q (List.mem_cons_of_mem _ m)) h
    simp only [arcTotal, List.map_cons, List.sum_cons] at this ⊢
    convert this using 1; ring

theorem arcIv_spec {wide : Bool} {x : Option Surd} (g : Good wide x) (b : ℕ) : (arcIv wide x b).Holds (arcOf wide x) := by
  cases x with
  | none => exact Iv.piTo_spec b
  | some x =>
    obtain ⟨hx, r⟩ := g
    cases wide
    · simp only [Bool.false_eq_true, ite_false] at r
      exact Iv.acos_spec b (Iv.ofSurd_spec b hx.real) r.1 r.2
    · simp only [ite_true] at r
      exact Iv.acosh_spec b (Iv.ofSurd_spec b hx.real) r

theorem arcSum_spec {wide : Bool} (l : List (Option Surd × ℤ)) (g : ∀ p ∈ l, Good wide p.1) :
    (arcSum wide l).Holds (arcTotal wide l) := by
  have : ∀ (l : List (Option Surd × ℤ)) (acc : Iv) (A : ℝ), acc.Holds A → (∀ p ∈ l, Good wide p.1) →
      (l.foldl (fun acc p => acc + Iv.ofRat p.2 * arcIv wide p.1) acc).Holds (A + arcTotal wide l) := by
    intro l
    induction l with
    | nil => intro acc A h _; simpa [arcTotal] using h
    | cons p l ih =>
      intro acc A h g
      have s := Iv.holds_add h (Iv.holds_mul (Iv.holds_ofRat (p.2 : ℚ)) (arcIv_spec (g p (List.mem_cons_self ..)) Iv.bits))
      have := ih _ _ s (fun q m => g q (List.mem_cons_of_mem _ m))
      simp only [List.foldl_cons, arcTotal, List.map_cons, List.sum_cons] at this ⊢
      push_cast at this; convert this using 1; ring
  have := this l (Iv.ofRat 0) 0 (by simpa using Iv.holds_ofRat 0) g
  simpa [arcSum] using this

/-- When `noTurn wide l` holds, the sum of the integer multiples of arcs in `l` is zero. -/
theorem noTurn_spec {wide : Bool} {l : List (Option Surd × ℤ)} (g : ∀ p ∈ l, Good wide p.1) (h : noTurn wide l = true) :
    arcTotal wide l = 0 := by
  simp only [noTurn, Bool.and_eq_true] at h
  obtain ⟨t, rest⟩ := h
  cases e : l.foldlM (turnStep wide) (1, 0) with
  | none => rw [e] at t; exact absurd t (by decide)
  | some w =>
    rw [e] at t
    have hw := fold_spec l (one_turn (law wide)) g e
    rw [zero_add] at hw
    obtain ⟨f1, f2, v1, v2⟩ := hw
    have b : (w.1 == 1) = true ∧ (w.2 == 0) = true := by
      obtain ⟨a, b⟩ := w
      have t' : (a == 1 && b == 0) = true := t
      simpa using t'
    have c1 : w.1.val = 1 := by rw [(beq_spec f1 (fit_ofRat 1)).1 b.1]; exact val_one
    have c2 : w.2.val = 0 := by rw [(beq_spec f2 (fit_ofRat 0)).1 b.2]; exact val_nil
    cases wide
    · -- An integer number of full revolutions within less than one revolution of zero is zero.
      simp only [Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at rest
      obtain ⟨hz, wide⟩ := rest
      simp only [Iv.hasZero, Bool.and_eq_true, decide_eq_true_eq] at hz
      obtain ⟨z, z'⟩ := hz
      have hs := arcSum_spec l g
      have pi := Iv.pi_spec.1
      rw [c1] at v1
      simp only [cosOf, Bool.false_eq_true, ite_false] at v1
      obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff _).1 v1.symm
      have lo := hs.1; have hi := hs.2
      have z0 : ((arcSum false l).lo : ℝ) ≤ 0 := by exact_mod_cast z
      have z1 : (0 : ℝ) ≤ (arcSum false l).hi := by exact_mod_cast z'
      have wd : ((arcSum false l).hi : ℝ) - (arcSum false l).lo < 2 * Iv.pi.lo := by exact_mod_cast wide
      have bound : |arcTotal false l| < 2 * Real.pi := by rw [abs_lt]; constructor <;> linarith
      rw [← hk, abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2), abs_of_pos Real.pi_pos] at bound
      have : |(k : ℝ)| < 1 := by nlinarith [Real.pi_pos]
      have k0 : k = 0 := by
        rw [← Int.cast_abs] at this
        have := abs_lt.1 (show |k| < 1 by exact_mod_cast this)
        omega
      rw [← hk, k0]; simp
    · rw [c2] at v2
      simp only [sinOf, ite_true] at v2
      exact Real.sinh_eq_zero.1 v2.symm

/-! ### Rational multiples: `inSpan` and `related` -/

/-- `weigh w x` is the sum of the rational row `x` against the real weights `w`. -/
noncomputable def weigh (w : List ℝ) (x : List ℚ) : ℝ := (List.zipWith (fun (q : ℚ) (v : ℝ) => (q : ℝ) * v) x w).sum

theorem weigh_sub (f : ℚ) : ∀ (x r : List ℚ) (w : List ℝ), x.length = r.length →
    weigh w (List.zipWith (fun a b => a - f * b) x r) = weigh w x - f * weigh w r
  | [], [], w, _ => by simp [weigh]
  | a :: x, b :: r, [], _ => by simp [weigh]
  | a :: x, b :: r, v :: w, h => by
    have := weigh_sub f x r w (by simpa using h)
    simp only [weigh, List.zipWith_cons_cons, List.sum_cons] at this ⊢
    rw [this]; push_cast; ring
  | [], _ :: _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h

/-- `Null w n basis` holds when every row of `basis` has length `n` and weighs zero against `w`. -/
def Null (w : List ℝ) (n : ℕ) (basis : List (ℕ × List ℚ)) : Prop := ∀ pr ∈ basis, weigh w pr.2 = 0 ∧ pr.2.length = n

theorem clearBy_spec {w : List ℝ} {n : ℕ} : ∀ (basis : List (ℕ × List ℚ)) (x : List ℚ), Null w n basis →
    x.length = n → weigh w (clearBy basis x) = weigh w x ∧ (clearBy basis x).length = n
  | [], x, _, h => ⟨rfl, h⟩
  | pr :: basis, x, b, h => by
    obtain ⟨z, len⟩ := b pr (List.mem_cons_self ..)
    have hx : (List.zipWith (fun a b => a - x.getD pr.1 0 / pr.2.getD pr.1 1 * b) x pr.2).length = n := by
      simp [List.length_zipWith, h, len]
    have := clearBy_spec basis _ (fun q m => b q (List.mem_cons_of_mem _ m)) hx
    simp only [clearBy, List.foldl_cons] at this ⊢
    refine ⟨?_, this.2⟩
    rw [this.1, weigh_sub _ _ _ _ (h.trans len.symm), z, mul_zero, sub_zero]

theorem addRow_spec {w : List ℝ} {n : ℕ} {basis : List (ℕ × List ℚ)} {r : List ℚ} (b : Null w n basis)
    (z : weigh w r = 0) (len : r.length = n) : Null w n (addRow basis r) := by
  obtain ⟨e, l⟩ := clearBy_spec basis r b len
  simp only [addRow]
  cases List.findIdx? (· ≠ 0) (clearBy basis r)
  · exact b
  · intro pr m
    rcases List.mem_append.1 m with m | m
    · exact b pr m
    · simp only [List.mem_singleton] at m; subst m; exact ⟨e.trans z, l⟩

theorem weigh_zero (w : List ℝ) : ∀ x : List ℚ, x.all (· = 0) = true → weigh w x = 0
  | [], _ => by simp [weigh]
  | a :: x, h => by
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    cases w with
    | nil => simp [weigh]
    | cons v w =>
      have := weigh_zero w x h.2
      simp only [weigh, List.zipWith_cons_cons, List.sum_cons] at this ⊢
      rw [this, h.1]; simp

/-- When `inSpan rows c` holds and every row weighs zero against `w`, so does `c`. -/
theorem inSpan_spec {w : List ℝ} {rows : List (List ℚ)} {c : List ℚ} (z : ∀ r ∈ rows, weigh w r = 0)
    (h : inSpan rows c = true) : weigh w c = 0 := by
  simp only [inSpan, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨len, h⟩ := h
  have : ∀ (rows : List (List ℚ)) (acc : List (ℕ × List ℚ)), Null w c.length acc → (∀ r ∈ rows, weigh w r = 0) →
      (∀ r ∈ rows, r.length = c.length) → Null w c.length (rows.foldl addRow acc) := by
    intro rows
    induction rows with
    | nil => intro acc b _ _; exact b
    | cons r rows ih =>
      intro acc b z len
      exact ih _ (addRow_spec b (z r (List.mem_cons_self ..)) (len r (List.mem_cons_self ..)))
        (fun q m => z q (List.mem_cons_of_mem _ m)) (fun q m => len q (List.mem_cons_of_mem _ m))
  have b := this rows [] (by simp [Null]) z len
  rw [← (clearBy_spec _ c b rfl).1]
  exact weigh_zero w _ (by simpa [List.all_eq_true] using h)

theorem weigh_zip (wide : Bool) : ∀ (xs : List (Option Surd)) (k : List ℤ),
    weigh (xs.map (arcOf wide)) (k.map fun (k : ℤ) => (k : ℚ)) = arcTotal wide (xs.zip k)
  | [], _ => by simp [weigh, arcTotal]
  | _ :: _, [] => by simp [weigh, arcTotal]
  | x :: xs, k :: ks => by
    have := weigh_zip wide xs ks
    simp only [weigh, arcTotal, List.map_cons, List.zipWith_cons_cons, List.zip_cons_cons, List.sum_cons] at this ⊢
    rw [this]; push_cast; ring

theorem weigh_map (wide : Bool) : ∀ l : List (Option Surd × ℚ),
    weigh ((l.map (·.1)).map (arcOf wide)) (l.map (·.2)) = (l.map fun p => (p.2 : ℝ) * arcOf wide p.1).sum
  | [] => by simp [weigh]
  | p :: l => by
    have := weigh_map wide l
    simp only [weigh, List.map_cons, List.zipWith_cons_cons, List.sum_cons] at this ⊢
    rw [this]

/-- When `related wide l` holds, the sum of the rational multiples of arcs in `l` is zero. -/
theorem related_spec {wide : Bool} {l : List (Option Surd × ℚ)} (g : ∀ p ∈ l, Good wide p.1)
    (h : related wide l = true) : (l.map fun p => (p.2 : ℝ) * arcOf wide p.1).sum = 0 := by
  rw [← weigh_map]
  simp only [related, Bool.or_eq_true] at h
  rcases h with h | h
  · exact weigh_zero _ _ h
  · refine inSpan_spec ?_ h
    intro r m
    simp only [List.mem_map, List.mem_filter] at m
    obtain ⟨k, ⟨_, t⟩, rfl⟩ := m
    rw [weigh_zip]
    refine noTurn_spec ?_ t
    intro p m
    have := (List.of_mem_zip m).1
    simp only [List.mem_map] at this
    obtain ⟨q, mq, e⟩ := this
    rw [← e]; exact g q mq

end LeanKernel.Val
