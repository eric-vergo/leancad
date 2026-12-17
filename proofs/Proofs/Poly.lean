import LeanKernel.Alg
import Proofs.Nested
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Div

/-!
# Polynomials

This file proves that the kernel's polynomials are Mathlib's polynomials over the reals that their coefficients
denote. We prove this for sums, products, derivatives, values, and remainders of division.

## Main definitions

* `LeanKernel.Poly.row`: a list of coefficients as a polynomial, starting from the constant term.
* `LeanKernel.Poly.Fit`: the coefficients of a polynomial are fit, and the last one is nonzero.

## Main statements

* `LeanKernel.Poly.add_spec`, `LeanKernel.Poly.mul_spec`: sums and products.
* `LeanKernel.Poly.deriv_spec`: derivatives.
* `LeanKernel.Poly.eval_spec`: values.
* `LeanKernel.Poly.divMod_spec`: division with remainder.

## Tags

polynomial, coefficient list, derivative, polynomial division
-/

open Polynomial

namespace LeanKernel.Poly

/-- A list of coefficients as a polynomial, starting from the constant term. -/
noncomputable def row : List Surd → ℝ[X]
  | [] => 0
  | a :: l => C a.val + X * row l

noncomputable def real (p : Poly) : ℝ[X] := row p.c

def FitRow (l : List Surd) : Prop := ∀ a ∈ l, a.Fit

/-- A polynomial is fit when its coefficients are fit and the last one is nonzero. -/
def Fit (p : Poly) : Prop := FitRow p.c ∧ ∀ a ∈ p.c.getLast?, a.val ≠ 0

@[simp] theorem row_nil : row [] = 0 := rfl
@[simp] theorem row_cons (a : Surd) (l : List Surd) : row (a :: l) = C a.val + X * row l := rfl
theorem val_zero : (0 : Surd).val = 0 := Surd.val_nil
theorem fit_zero : (0 : Surd).Fit := Surd.fit_ofRat 0
theorem fit_one : (1 : Surd).Fit := Surd.fit_ofRat 1

theorem FitRow.tail {a : Surd} {l : List Surd} (h : FitRow (a :: l)) : FitRow l := fun b m => h b (by simp [m])
theorem FitRow.head {a : Surd} {l : List Surd} (h : FitRow (a :: l)) : a.Fit := h a (by simp)

theorem row_append (l m : List Surd) : row (l ++ m) = row l + X ^ l.length * row m := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.cons_append, row_cons, ih, List.length_cons, pow_succ]; ring

theorem row_zeros (n : ℕ) : row (List.replicate n (0 : Surd)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, row_cons, ih, val_zero]; simp

/-! ### Trimming trailing zeros -/

theorem trim_spec {l : List Surd} (h : FitRow l) : (trim l).Fit ∧ (trim l).real = row l ∧ (trim l).c.length ≤ l.length := by
  induction l using List.reverseRecOn with
  | nil => exact ⟨⟨fun a m => by simp [trim] at m, fun a m => by simp [trim] at m⟩, rfl, by simp [trim]⟩
  | append_singleton l a ih =>
    have fa : a.Fit := h a (by simp)
    have fl : FitRow l := fun b m => h b (by simp [m])
    by_cases z : a.val = 0
    · have e : trim (l ++ [a]) = trim l := by
        have : (a.sign == 0) = true := by rw [beq_iff_eq, Surd.sign_eq_zero fa]; exact z
        simp [trim, List.dropWhile_cons, this]
      have i := ih fl
      refine ⟨e ▸ i.1, ?_, ?_⟩
      · rw [e, i.2.1, row_append]; simp [z]
      · rw [e]; exact i.2.2.trans (by simp)
    · have e : trim (l ++ [a]) = ⟨l ++ [a]⟩ := by
        have : (a.sign == 0) = false := by rw [beq_eq_false_iff_ne, ne_eq, Surd.sign_eq_zero fa]; exact z
        simp [trim, List.dropWhile_cons, this]
      rw [e]
      exact ⟨⟨h, fun b m => by simp at m; exact m ▸ z⟩, rfl, le_rfl⟩

theorem fit_nil : Fit ⟨[]⟩ := ⟨fun a m => by simp at m, fun a m => by simp at m⟩

theorem const_spec {x : Surd} (h : x.Fit) : (const x).Fit ∧ (const x).real = C x.val := by
  have t := trim_spec (l := [x]) (fun a m => by simp at m; exact m ▸ h)
  exact ⟨t.1, t.2.1.trans (by simp)⟩

/-! ### Coefficient by coefficient -/

theorem both_spec {f : Surd → Surd → Surd} {s : ℝ} (hf : ∀ {x y : Surd}, x.Fit → y.Fit → (f x y).Fit ∧ (f x y).val = x.val + s * y.val) :
    ∀ {a b : List Surd}, FitRow a → FitRow b → FitRow (both f a b) ∧ row (both f a b) = row a + C s * row b ∧
      (both f a b).length = max a.length b.length
  | [], b, _, hb => by
    rw [both]
    refine ⟨fun x m => ?_, ?_, by simp⟩
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 m; exact (hf fit_zero (hb y hy)).1
    · induction b with
      | nil => simp
      | cons y b ih => rw [List.map_cons, row_cons, ih hb.tail, (hf fit_zero hb.head).2, val_zero, row_cons]; simp; ring
  | x :: a, [], ha, hb => by
    have i := both_spec hf ha.tail hb
    simp only [both, List.headD_nil, List.tail_nil]
    refine ⟨?_, ?_, by simp [i.2.2]⟩
    · intro y m
      rcases List.mem_cons.1 m with rfl | m
      · exact (hf ha.head fit_zero).1
      · exact i.1 y m
    · rw [row_cons, i.2.1, (hf ha.head fit_zero).2, val_zero]; simp
  | x :: a, y :: b, ha, hb => by
    have i := both_spec hf ha.tail hb.tail
    simp only [both, List.headD_cons, List.tail_cons]
    refine ⟨?_, ?_, by simp [i.2.2]⟩
    · intro z m
      rcases List.mem_cons.1 m with rfl | m
      · exact (hf ha.head hb.head).1
      · exact i.1 z m
    · rw [row_cons, i.2.1, (hf ha.head hb.head).2]; simp; ring

theorem plus {x y : Surd} (h : x.Fit) (k : y.Fit) : (x + y).Fit ∧ (x + y).val = x.val + 1 * y.val :=
  ⟨(Surd.add_fit h k).1, by rw [Surd.val_add, one_mul]⟩
theorem less {x y : Surd} (h : x.Fit) (k : y.Fit) : (x - y).Fit ∧ (x - y).val = x.val + -1 * y.val :=
  ⟨(Surd.sub_fit h k).1, by rw [Surd.val_sub]; ring⟩

theorem add_spec {p q : Poly} (hp : p.Fit) (hq : q.Fit) : (add p q).Fit ∧ (add p q).real = p.real + q.real := by
  have b := both_spec plus hp.1 hq.1
  have t := trim_spec b.1
  exact ⟨t.1, t.2.1.trans (b.2.1.trans (by simp [real]))⟩

theorem sub_spec {p q : Poly} (hp : p.Fit) (hq : q.Fit) : (sub p q).Fit ∧ (sub p q).real = p.real - q.real := by
  have b := both_spec less hp.1 hq.1
  have t := trim_spec b.1
  exact ⟨t.1, t.2.1.trans (b.2.1.trans (by simp [real]; ring))⟩

theorem map_spec {g : Surd → Surd} {k : ℝ} {l : List Surd} (hl : FitRow l) (hg : ∀ {x : Surd}, x.Fit → (g x).Fit ∧ (g x).val = k * x.val) :
    FitRow (l.map g) ∧ row (l.map g) = C k * row l := by
  induction l with
  | nil => exact ⟨fun a m => by simp at m, by simp⟩
  | cons a l ih =>
    have i := ih hl.tail
    refine ⟨fun x m => ?_, ?_⟩
    · rcases List.mem_cons.1 (List.map_cons .. ▸ m) with rfl | m
      · exact (hg hl.head).1
      · exact i.1 x m
    · rw [List.map_cons, row_cons, i.2, (hg hl.head).2, row_cons]; simp; ring

theorem neg_spec {p : Poly} (hp : p.Fit) : (neg p).Fit ∧ (neg p).real = -p.real := by
  have m := map_spec (g := fun x => -x) (k := -1) hp.1 fun h => ⟨(Surd.neg_fit h).1, by rw [Surd.val_neg]; ring⟩
  refine ⟨⟨m.1, fun a h => ?_⟩, m.2.trans (by simp [real])⟩
  simp only [neg, List.getLast?_map, Option.mem_def, Option.map_eq_some_iff] at h
  obtain ⟨b, hb, rfl⟩ := h
  rw [Surd.val_neg]; exact neg_ne_zero.2 (hp.2 b hb)

theorem times {k : Surd} (hk : k.Fit) {x : Surd} (h : x.Fit) : (k * x).Fit ∧ (k * x).val = k.val * x.val :=
  ⟨(Surd.mul_fit hk h).1, Surd.val_mul hk.real h.real⟩

theorem scale_spec {k : Surd} {p : Poly} (hk : k.Fit) (hp : p.Fit) : (scale k p).Fit ∧ (scale k p).real = C k.val * p.real := by
  have m := map_spec hp.1 (times hk)
  have t := trim_spec m.1
  exact ⟨t.1, t.2.1.trans m.2⟩

theorem shift_spec {p : Poly} (hp : p.Fit) :
    (if p.isZero then p else ⟨(0 : Surd) :: p.c⟩ : Poly).Fit ∧ (if p.isZero then p else ⟨(0 : Surd) :: p.c⟩ : Poly).real = X * p.real := by
  split_ifs with z
  · have : p.c = [] := by simpa [isZero] using z
    exact ⟨hp, by simp [real, this]⟩
  · have n : p.c ≠ [] := by simpa [isZero] using z
    refine ⟨⟨fun a m => ?_, fun a m => ?_⟩, by simp [real, val_zero]⟩
    · rcases List.mem_cons.1 m with rfl | m
      · exact fit_zero
      · exact hp.1 a m
    · refine hp.2 a ?_
      change _ = some a at m
      change _ = some a
      rw [← m]; simp only [List.getLast?_cons]
      cases e : p.c.getLast? with
      | none => exact absurd (List.getLast?_eq_none_iff.1 e) n
      | some b => simp

theorem mul_spec {p q : Poly} (hp : p.Fit) (hq : q.Fit) : (mul p q).Fit ∧ (mul p q).real = p.real * q.real := by
  unfold mul real
  have := hp.1
  generalize p.c = l at this
  induction l with
  | nil => exact ⟨fit_nil, by simp⟩
  | cons a l ih =>
    have i := ih this.tail
    have s := shift_spec i.1
    have k := scale_spec this.head hq
    have r := add_spec k.1 s.1
    rw [List.foldr_cons]
    refine ⟨r.1, r.2.trans ?_⟩
    rw [k.2, s.2, row_cons]
    change _ + X * row _ = _
    rw [i.2]; unfold real; ring

theorem eval_spec {p : Poly} {x : Surd} (hp : p.Fit) (hx : x.Fit) : (p.eval x).Fit ∧ (p.eval x).val = p.real.eval x.val := by
  unfold eval real
  have := hp.1
  generalize p.c = l at this
  induction l with
  | nil => exact ⟨fit_zero, by simp [val_zero]⟩
  | cons a l ih =>
    have i := ih this.tail
    have m := Surd.mul_fit hx i.1
    rw [List.foldr_cons]
    exact ⟨(Surd.add_fit this.head m.1).1, by rw [Surd.val_add, Surd.val_mul hx.real i.1.real, i.2]; simp⟩

theorem deriv_spec {p : Poly} (hp : p.Fit) : (deriv p).Fit ∧ (deriv p).real = derivative p.real := by
  -- We multiply each coefficient by its index, with indices starting at `n`.
  have key : ∀ (l : List Surd) (n : ℕ), FitRow l →
      FitRow ((l.zipIdx n).map fun (a, i) => Surd.ofRat (i : ℚ) * a) ∧
        row ((l.zipIdx n).map fun (a, i) => Surd.ofRat (i : ℚ) * a) = C (n : ℝ) * row l + X * derivative (row l) := by
    intro l
    induction l with
    | nil => intro n _; exact ⟨fun a m => by simp at m, by simp⟩
    | cons a l ih =>
      intro n h
      have i := ih (n + 1) h.tail
      have t := times (Surd.fit_ofRat (n : ℚ)) h.head
      rw [List.zipIdx_cons, List.map_cons]
      refine ⟨fun x m => ?_, ?_⟩
      · rcases List.mem_cons.1 m with rfl | m
        · exact t.1
        · exact i.1 x m
      · rw [row_cons, i.2, t.2, Surd.val_ofRat, row_cons]; simp; ring
  unfold deriv real
  have := hp.1
  cases h : p.c with
  | nil => exact ⟨(trim_spec (fun a m => by simp at m)).1, (trim_spec (l := []) (fun a m => by simp at m)).2.1.trans (by simp)⟩
  | cons a l =>
    rw [h] at this
    have k := key l 1 this.tail
    have t := trim_spec k.1
    simp only [List.zipIdx_cons, List.drop_succ_cons, List.drop_zero, Nat.zero_add]
    exact ⟨t.1, t.2.1.trans (k.2.trans (by simp))⟩

/-! ### Degrees -/

theorem row_degree {l : List Surd} (h : l ≠ []) (k : ∀ a ∈ l.getLast?, a.val ≠ 0) :
    (row l).natDegree = l.length - 1 ∧ (row l).leadingCoeff = ((l.getLast?.getD 0).val) ∧ row l ≠ 0 := by
  induction l with
  | nil => exact absurd rfl h
  | cons a l ih =>
    cases l with
    | nil =>
      have : a.val ≠ 0 := k a (by simp)
      simp [this]
    | cons b l =>
      have i := ih (by simp) (fun x m => k x (by simpa using m))
      have n : (C a.val).degree < (X * row (b :: l)).degree := by
        rw [degree_mul, degree_X]
        refine lt_of_le_of_lt degree_C_le ?_
        rw [degree_eq_natDegree i.2.2]; exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_add_right 1 _)
      rw [row_cons]
      refine ⟨?_, ?_, ?_⟩
      · rw [natDegree_eq_of_degree_eq (degree_add_eq_right_of_degree_lt n), natDegree_X_mul i.2.2, i.1]; simp
      · rw [leadingCoeff_add_of_degree_lt n, leadingCoeff_mul, leadingCoeff_X, one_mul, i.2.1]; simp
      · intro z
        have := degree_add_eq_right_of_degree_lt n
        rw [z, degree_zero] at this
        rw [← this] at n; exact absurd n (by simp)

theorem isZero_spec {p : Poly} (h : p.Fit) : p.isZero = true ↔ p.real = 0 := by
  unfold isZero real
  constructor
  · intro z; rw [List.isEmpty_iff.1 z]; rfl
  · intro z; by_contra n
    exact (row_degree (by simpa using n) h.2).2.2 z

theorem degree_spec {p : Poly} (h : p.Fit) (n : p.real ≠ 0) :
    p.real.natDegree + 1 = p.c.length ∧ p.lead.Fit ∧ p.lead.val = p.real.leadingCoeff ∧ p.lead.val ≠ 0 := by
  have ne : p.c ≠ [] := fun z => n (by simp [real, z])
  have r := row_degree ne h.2
  have l := List.length_pos_iff.2 ne
  obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.1 (fun z => ne (List.getLast?_eq_none_iff.1 z))
  have e : p.lead = a := by simp [lead, ha]
  refine ⟨by unfold real; omega, e ▸ h.1 a (List.mem_of_getLast? ha), r.2.1.symm, e ▸ h.2 a ha⟩

/-! ### Division with remainder -/

theorem term_spec {k : Surd} {n : ℕ} (hk : k.Fit) (k0 : k.val ≠ 0) : (term k n).Fit ∧ (term k n).real = C k.val * X ^ n := by
  refine ⟨⟨fun a m => ?_, fun a m => ?_⟩, ?_⟩
  · rcases List.mem_append.1 m with m | m
    · rw [(List.mem_replicate.1 m).2]; exact fit_zero
    · rw [List.mem_singleton.1 m]; exact hk
  · simp [term] at m; exact m ▸ k0
  · simp only [term, real, row_append, row_zeros, List.length_replicate, row_cons, row_nil]; simp

theorem divMod_spec {a b : Poly} (ha : a.Fit) (hb : b.Fit) (b0 : b.real ≠ 0) :
    (divMod a b).1.Fit ∧ (divMod a b).2.Fit ∧ a.real = (divMod a b).1.real * b.real + (divMod a b).2.real ∧
      (divMod a b).2.c.length < b.c.length := by
  have B := degree_spec hb b0
  have blen : 0 < b.c.length := by omega
  have key : ∀ (fuel : ℕ) (q r : Poly), q.Fit → r.Fit → r.c.length ≤ fuel →
      (divMod.go b fuel q r).1.Fit ∧ (divMod.go b fuel q r).2.Fit ∧
      q.real * b.real + r.real = (divMod.go b fuel q r).1.real * b.real + (divMod.go b fuel q r).2.real ∧
      (divMod.go b fuel q r).2.c.length < b.c.length := by
    intro fuel
    induction fuel with
    | zero => intro q r hq hr h; exact ⟨hq, hr, rfl, by simp only [divMod.go]; omega⟩
    | succ fuel ih =>
      intro q r hq hr h
      rw [divMod.go]
      split_ifs with lt
      · exact ⟨hq, hr, rfl, lt⟩
      · have r0 : r.real ≠ 0 := by
          intro z
          have := (isZero_spec hr).2 z
          rw [isZero, List.isEmpty_iff] at this
          rw [this] at lt; exact lt blen
        have A := degree_spec hr r0
        have k := Surd.div_spec A.2.1 B.2.1
        have k0 : (r.lead / b.lead).val ≠ 0 := by rw [k.2]; exact div_ne_zero A.2.2.2 B.2.2.2
        have t := term_spec (n := r.c.length - b.c.length) k.1 k0
        have s := map_spec hb.1 (times k.1)
        have pad : FitRow (List.replicate (r.c.length - b.c.length) (0 : Surd) ++ b.c.map fun x => r.lead / b.lead * x) := by
          intro x m
          rcases List.mem_append.1 m with m | m
          · rw [(List.mem_replicate.1 m).2]; exact fit_zero
          · exact s.1 x m
        have w := both_spec less hr.1 pad
        have W : row (both (fun x y => x - y) r.c (List.replicate (r.c.length - b.c.length) (0 : Surd) ++ b.c.map fun x => r.lead / b.lead * x)) =
            r.real - C (r.lead / b.lead).val * X ^ (r.c.length - b.c.length) * b.real := by
          rw [w.2.1, row_append, row_zeros, List.length_replicate, s.2]; simp [real]; ring
        have len : (both (fun x y => x - y) r.c (List.replicate (r.c.length - b.c.length) (0 : Surd) ++ b.c.map fun x => r.lead / b.lead * x)).length = r.c.length := by
          rw [w.2.2, List.length_append, List.length_replicate, List.length_map]; omega
        dsimp only
        generalize hl : both (fun x y => x - y) r.c (List.replicate (r.c.length - b.c.length) (0 : Surd) ++ b.c.map fun x => r.lead / b.lead * x) = l at w W len
        -- The last coefficient is zero, so we drop it.
        have top : row (l.take (r.c.length - 1)) = row l := by
          have rl : 0 < r.c.length := by omega
          obtain ⟨m, z, e⟩ : ∃ m z, l = m ++ [z] :=
            ⟨_, _, (List.dropLast_append_getLast (List.length_pos_iff.1 (len ▸ rl))).symm⟩
          have ml : m.length = r.c.length - 1 := by rw [e] at len; simp at len; omega
          have co : ∀ (m : List Surd) (z : Surd), (row (m ++ [z])).coeff m.length = z.val := by
            intro m z
            have hm : ∀ m : List Surd, (row m).coeff m.length = 0 := by
              intro m; induction m with
              | nil => simp
              | cons a m ih => rw [row_cons, List.length_cons, coeff_add, coeff_C_succ, coeff_X_mul, ih, zero_add]
            rw [row_append, coeff_add, hm, coeff_X_pow_mul']; simp
          have c0 : (row l).coeff (r.c.length - 1) = 0 := by
            rw [W, coeff_sub, mul_assoc, coeff_C_mul, coeff_X_pow_mul']
            have d1 : r.c.length - 1 = r.real.natDegree := by omega
            have d2 : r.c.length - 1 - (r.c.length - b.c.length) = b.real.natDegree := by omega
            rw [ite_eq_left (by omega), d2, d1, coeff_natDegree, coeff_natDegree, k.2, ← A.2.2.1, ← B.2.2.1]
            field_simp [B.2.2.2]; ring
          have z0 : z.val = 0 := by rw [← co m z, ← e, ml, c0]
          rw [e, List.take_left' ml, row_append]; simp [z0]
        have tr := trim_spec (l := l.take (r.c.length - 1)) (fun x m => w.1 x (List.mem_of_mem_take m))
        have i := ih (add q (term (r.lead / b.lead) (r.c.length - b.c.length))) (trim (l.take (r.c.length - 1)))
          (add_spec hq t.1).1 tr.1 (tr.2.2.trans (by rw [List.length_take]; omega))
        refine ⟨i.1, i.2.1, ?_, i.2.2.2⟩
        rw [← i.2.2.1, (add_spec hq t.1).2, t.2, tr.2.1, top, W]; ring
  unfold divMod
  rw [ite_eq_right (fun z => b0 ((isZero_spec hb).1 z))]
  have z := key a.c.length ⟨[]⟩ a fit_nil ha le_rfl
  exact ⟨z.1, z.2.1, by rw [← z.2.2.1]; simp [real], z.2.2.2⟩

end LeanKernel.Poly
