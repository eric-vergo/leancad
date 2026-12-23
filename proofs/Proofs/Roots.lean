import Proofs.Poly
import Proofs.Enclose
import Proofs.Sturm

/-!
# Counting and isolating roots

In this file we prove that the kernel counts correctly how many roots a polynomial has between two numbers, and the
sign of another polynomial at them. We also prove that the roots it isolates are all the real roots, each once.

## Main definitions

* `LeanKernel.Alg.Is x r`: `x` is the real root `r`.
* `LeanKernel.Poly.Once p`: `p` has no repeated root.

## Main statements

* `LeanKernel.Poly.lost_spec`: the kernel's count of the roots of `p` weighted by the sign of `q` is correct.
* `LeanKernel.Alg.sign_spec`: the sign of a polynomial at a root is computed correctly.
* `LeanKernel.Alg.on_spec`: where a divisor of a root's polynomial changes sign between the bounds, it is zero at the root.
* `LeanKernel.Alg.signs_spec`: and so at many roots at once, from enclosures where they tell it.
* `LeanKernel.Poly.lostIn_spec`: signs of a chain from enclosures are its signs.
* `LeanKernel.Alg.cmp_spec`: which of two roots is larger is determined correctly.
* `LeanKernel.Poly.isolate_spec`: what is found between two numbers is every root there.
* `LeanKernel.Poly.roots_spec`: the roots the kernel returns are all the real roots, each once, in increasing order.

## Tags

real root isolation, Sturm sequence, bisection, algebraic number, square-free part
-/

open Polynomial Sturm

namespace LeanKernel.Poly

/-! ### The remainder sequence -/

theorem chain_go : ∀ (n : ℕ) {a b : Poly}, a.Fit → b.Fit → b.c.length + 1 ≤ n →
    (∀ p ∈ chain.go (n + 1) a b, p.Fit) ∧
      ∃ l, (chain.go (n + 1) a b).map real = a.real :: l ∧ l.headD 0 = b.real ∧ Linked (a.real :: l)
  | 0, _, _, _, _, h => by omega
  | n + 1, a, b, ha, hb, h => by
    rw [chain.go]
    split_ifs with z
    · exact ⟨fun p m => List.mem_singleton.1 m ▸ ha, [], rfl, ((isZero_spec hb).1 z).symm, .one _⟩
    · have d := divMod_spec ha hb (fun k => z ((isZero_spec hb).2 k))
      have m := neg_spec d.2.1
      have len : (neg (divMod a b).2).c.length = (divMod a b).2.c.length := by simp [neg]
      obtain ⟨f, l, e, hd, lk⟩ := chain_go n hb m.1 (by omega)
      refine ⟨fun p k => ?_, b.real :: l, by rw [List.map_cons, e], rfl, .cons ⟨(divMod a b).1.real, ?_⟩ lk⟩
      · rcases List.mem_cons.1 k with rfl | k
        · exact ha
        · exact f p k
      · rw [hd, m.2, d.2.2.1]; ring

theorem chain_spec {a b : Poly} (ha : a.Fit) (hb : b.Fit) : (∀ p ∈ chain a b, p.Fit) ∧
    ∃ l, (chain a b).map real = a.real :: l ∧ l.headD 0 = b.real ∧ Linked (a.real :: l) :=
  chain_go (b.c.length + 1) ha hb le_rfl

theorem linked_last : ∀ {l : List ℝ[X]} {f : ℝ[X]}, Linked (f :: l) → ∃ g, (f :: l).getLast? = some g ∧ g ∣ f ∧ g ∣ l.headD 0 ∧
    ∀ d, d ∣ f → d ∣ l.headD 0 → d ∣ g
  | [], f, _ => ⟨f, rfl, dvd_rfl, dvd_zero _, fun _ h _ => h⟩
  | g :: l, f, h => by
    cases h with
    | cons hq t =>
      obtain ⟨q, hq⟩ := hq
      obtain ⟨k, e, k1, k2, k3⟩ := linked_last t
      refine ⟨k, by rw [← e]; rfl, ?_, k1, fun d d1 d2 => k3 d d2 ?_⟩
      · have : f = q * g - l.headD 0 := by rw [← hq]; ring
        rw [this]; exact dvd_sub (k1.mul_left q) k2
      · have : l.headD 0 = q * g - f := by rw [← hq]; ring
        rw [this]; exact dvd_sub (Dvd.dvd.mul_left d2 q) d1

/-! ### Sign changes -/

/-- The number of sign changes along a list that follows `s`. -/
def after (s : ℤ) (l : List ℤ) : ℕ :=
  ((l.filter fun s => s != 0).foldl (fun (acc : ℕ × ℤ) s => (if acc.2 != 0 && acc.2 != s then acc.1 + 1 else acc.1, s)) (0, s)).1

theorem after_from (l : List ℤ) : ∀ (n : ℕ) (s : ℤ),
    (l.foldl (fun (acc : ℕ × ℤ) s => (if acc.2 != 0 && acc.2 != s then acc.1 + 1 else acc.1, s)) (n, s)).1 =
      n + (l.foldl (fun (acc : ℕ × ℤ) s => (if acc.2 != 0 && acc.2 != s then acc.1 + 1 else acc.1, s)) (0, s)).1 := by
  induction l with
  | nil => intro n s; rfl
  | cons t l ih =>
    intro n s
    rw [List.foldl_cons, List.foldl_cons, ih _ t, ih (if ((0, s) : ℕ × ℤ).2 != 0 && ((0, s) : ℕ × ℤ).2 != t then _ else _) t]
    dsimp only; split_ifs <;> omega

theorem after_zero (s : ℤ) (l : List ℤ) : after s (0 :: l) = after s l := rfl

theorem after_cons {s t : ℤ} (hs : s ≠ 0) (ht : t ≠ 0) (l : List ℤ) : after s (t :: l) = (if s = t then 0 else 1) + after t l := by
  unfold after
  rw [List.filter_cons_of_pos (by simpa using ht), List.foldl_cons, after_from]
  simp only [bne_iff_ne, ne_eq, hs, not_false_eq_true, Bool.and_eq_true, true_and]
  split_ifs <;> simp_all

theorem changes_cons {t : ℤ} (ht : t ≠ 0) (l : List ℤ) : changes (t :: l) = after t l := by
  unfold changes after
  rw [List.filter_cons_of_pos (by simpa using ht), List.foldl_cons]; rfl

/-- Where the first polynomial is nonzero, the number of sign changes is half the count `S`. -/
theorem after_S {y : ℝ} : ∀ {l : List ℝ[X]} {f : ℝ[X]}, Linked (f :: l) → f.eval y ≠ 0 →
    (2 * after (sg f y) (l.map (sg · y)) : ℤ) = S y (f :: l)
  | [], f, _, _ => by simp [S, after]
  | g :: l, f, h, hf => by
    have f0 : sg f y ≠ 0 := fun z => hf (sg_zero.1 z)
    cases h with
    | cons hq t =>
      by_cases hg : g.eval y = 0
      · obtain ⟨q, hq⟩ := hq
        have e := congrArg (Polynomial.eval y) hq
        rw [eval_add, eval_mul, hg, mul_zero] at e
        cases l with
        | nil => simp at e; exact absurd e hf
        | cons k l =>
          have e : k.eval y = -f.eval y := by simp at e; linarith
          have hk : k.eval y ≠ 0 := by rw [e]; exact neg_ne_zero.2 hf
          cases t with
          | cons _ t =>
            have i := after_S t hk
            have o := sg_neg e
            have k0 : sg k y ≠ 0 := fun z => hk (sg_zero.1 z)
            simp only [S, List.map_cons]
            rw [sg_zero.2 hg, after_zero, after_cons f0 k0, ← i, o]
            rcases sg_cases f y with a | a | a
            · rw [a]; norm_num; ring
            · exact absurd a f0
            · rw [a]; norm_num; ring
      · have i := after_S t hg
        have g0 : sg g y ≠ 0 := fun z => hg (sg_zero.1 z)
        simp only [S, List.map_cons]
        rw [after_cons f0 g0, ← i]
        rcases sg_cases f y with a | a | a <;> rcases sg_cases g y with b | b | b <;>
          first | exact absurd a f0 | exact absurd b g0 | (rw [a, b]; norm_num; try ring)
termination_by l => l.length

theorem sign_sg {p : Poly} (h : p.Fit) (x : ℚ) : (p.eval (Surd.ofRat x)).sign = sg p.real x := by
  have e := eval_spec h (Surd.fit_ofRat x)
  rw [Surd.sign_spec e.1, e.2, Surd.val_ofRat]; rfl

theorem turnsAt_spec {a b : Poly} (ha : a.Fit) (hb : b.Fit) {x : ℚ} (h : a.real.eval (x : ℝ) ≠ 0) :
    (2 * turnsAt (chain a b) x : ℤ) = S x ((chain a b).map real) := by
  obtain ⟨f, l, e, -, lk⟩ := chain_spec ha hb
  have m : (chain a b).map (fun p => (p.eval (Surd.ofRat x)).sign) = ((chain a b).map real).map (sg · (x : ℝ)) := by
    rw [List.map_map]; exact List.map_congr_left fun p hp => sign_sg (f p hp) x
  unfold turnsAt
  rw [m, e, List.map_cons, changes_cons (fun z => h (sg_zero.1 z))]
  exact after_S lk h

/-- The kernel's count is correct. Over the roots of `p` between two numbers, it is the number of roots where `q` is
positive minus the number where `q` is negative. -/
theorem lost_spec {p m : Poly} {q : ℝ[X]} (hp : p.Fit) (hm : m.Fit) (e : m.real = derivative p.real * q) (p0 : p.real ≠ 0)
    (once : ∀ c, p.real.eval c = 0 → (derivative p.real).eval c ≠ 0) {a b : ℚ} (ab : a ≤ b) (ha : p.real.eval (a : ℝ) ≠ 0)
    (hb : p.real.eval (b : ℝ) ≠ 0) :
    lost (chain p m) a b = ∑ c ∈ p.real.roots.toFinset with (a : ℝ) < c ∧ c < b, sg q c := by
  classical
  have A := turnsAt_spec hp hm ha
  have B := turnsAt_spec hp hm hb
  obtain ⟨-, l, el, hd, lk⟩ := chain_spec hp hm
  rw [el] at A B
  have two : 2 * lost (chain p m) a b = S a (p.real :: l) - S b (p.real :: l) := by
    unfold lost; rw [← A, ← B]; simp only [Int.ofNat_eq_natCast]; ring
  cases l with
  | nil =>
    -- The product is zero, so `q` is zero at each root.
    have z : derivative p.real * q = 0 := by rw [← e, ← hd]; rfl
    have s : ∑ c ∈ p.real.roots.toFinset with (a : ℝ) < c ∧ c < b, sg q c = 0 := by
      refine Finset.sum_eq_zero fun c hc => sg_zero.2 ?_
      have r : p.real.eval c = 0 := by simpa [p0] using (Finset.mem_filter.1 hc).1
      have k := congrArg (Polynomial.eval c) z
      rw [eval_mul, eval_zero] at k
      exact (mul_eq_zero.1 k).resolve_left (once c r)
    rw [s]; simp [S] at two; exact two
  | cons g l =>
    obtain rfl : g = derivative p.real * q := by rw [← e, ← hd]; rfl
    have t := tarski lk p0 once (by exact_mod_cast ab) ha hb
    omega

theorem query_spec {p q : Poly} (hp : p.Fit) (hq : q.Fit) (p0 : p.real ≠ 0)
    (once : ∀ c, p.real.eval c = 0 → (derivative p.real).eval c ≠ 0) {a b : ℚ} (ab : a ≤ b) (ha : p.real.eval (a : ℝ) ≠ 0)
    (hb : p.real.eval (b : ℝ) ≠ 0) :
    query p q a b = ∑ c ∈ p.real.roots.toFinset with (a : ℝ) < c ∧ c < b, sg q.real c := by
  have d := deriv_spec hp
  have m := mul_spec d.1 hq
  exact lost_spec hp m.1 (by rw [m.2, d.2]) p0 once ab ha hb

/-- The kernel's count of the roots of `p` between two numbers is correct, with each root counted once. -/
theorem lost_one {p : Poly} (hp : p.Fit) (p0 : p.real ≠ 0)
    (once : ∀ c, p.real.eval c = 0 → (derivative p.real).eval c ≠ 0) {a b : ℚ} (ab : a ≤ b) (ha : p.real.eval (a : ℝ) ≠ 0)
    (hb : p.real.eval (b : ℝ) ≠ 0) :
    lost (chain p (deriv p)) a b = (p.real.roots.toFinset.filter fun c => (a : ℝ) < c ∧ c < b).card := by
  have d := deriv_spec hp
  rw [lost_spec (q := 1) hp d.1 (by rw [d.2, mul_one]) p0 once ab ha hb, Finset.card_eq_sum_ones, Nat.cast_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  unfold sg; rw [eval_one, sign_one]; rfl

/-! ### Signs from enclosures -/

/-- Where every number of an enclosure has one sign, `signOf` gives it. -/
theorem _root_.LeanKernel.Iv.signOf_spec {a : Iv} {y : ℝ} {s : ℤ} (h : a.Holds y) (e : a.signOf = some s) :
    (SignType.sign y : ℤ) = s := by
  unfold Iv.signOf at e
  split_ifs at e with p n
  · obtain rfl := Option.some.inj e
    have : (0 : ℝ) < y := lt_of_lt_of_le (by exact_mod_cast p) h.1
    simp [sign_pos this]
  · obtain rfl := Option.some.inj e
    have : y < 0 := lt_of_le_of_lt h.2 (by exact_mod_cast n)
    simp [sign_neg this]

/-- `signOf` never gives zero. -/
theorem _root_.LeanKernel.Iv.signOf_ne_zero {a : Iv} {s : ℤ} (e : a.signOf = some s) : s ≠ 0 := by
  unfold Iv.signOf at e
  split_ifs at e <;> obtain rfl := Option.some.inj e <;> decide

/-- Horner's rule on enclosures of the coefficients encloses the polynomial's values on an enclosure. -/
theorem ivAt_spec {t : ℝ} {x : Iv} (hx : x.Holds t) : ∀ {l : List Surd} {cs : List Iv},
    List.Forall₂ (fun (a : Surd) (c : Iv) => c.Holds a.val) l cs → (ivAt cs x).Holds ((row l).eval t)
  | [], [], .nil => by
    simp only [ivAt, List.foldr_nil, row_nil, eval_zero]
    simpa using Iv.holds_ofRat 0
  | a :: l, c :: cs, .cons h r => by
    have := Iv.holds_add h (Iv.holds_mulTo Iv.bits (ivAt_spec hx r) hx)
    simp only [ivAt, List.foldr_cons] at this ⊢
    rw [row_cons, eval_add, eval_C, eval_mul, eval_X]
    convert this using 2; ring

/-- `encl` encloses each coefficient. -/
theorem encl_spec {p : Poly} (hp : p.Fit) : List.Forall₂ (fun (a : Surd) (c : Iv) => c.Holds a.val) p.c p.encl := by
  unfold encl
  rw [List.forall₂_map_right_iff]
  exact List.forall₂_same.2 fun a ha => Iv.ofSurd_spec _ (hp.1 a ha).real

/-- The sign that `signAt` gives is the sign of the polynomial. -/
theorem signAt_spec {p : Poly} (hp : p.Fit) (x : ℚ) : p.signAt p.encl x = sg p.real x := by
  unfold signAt
  split
  · rename_i s e
    rw [← Iv.signOf_spec (ivAt_spec (Iv.holds_ofRat x) (encl_spec hp)) e]; rfl
  · exact sign_sg hp x

/-- `lostIn` with each polynomial's own enclosures is `lost`. -/
theorem lostIn_spec {ch : List Poly} (hf : ∀ p ∈ ch, p.Fit) (a b : ℚ) :
    lostIn (ch.map fun q => (q, q.encl)) a b = lost ch a b := by
  have e : ∀ x : ℚ, (ch.map fun q => (q, q.encl)).map (fun (pc : Poly × List Iv) => pc.1.signAt pc.2 x) =
      ch.map fun p => (p.eval (Surd.ofRat x)).sign := by
    intro x; rw [List.map_map]
    exact List.map_congr_left fun p hp => by
      simp only [Function.comp_apply]; rw [signAt_spec (hf p hp), sign_sg (hf p hp)]
  unfold lostIn lost turnsAt
  simp only [e]

end LeanKernel.Poly

namespace LeanKernel.Alg

/-- `x.Is r` states that `r` is the unique root of the polynomial of `x` between its two bounds, or the single number
that both bounds are. -/
def Is (x : Alg) (r : ℝ) : Prop :=
  (x.lo = x.hi ∧ r = x.lo) ∨
    (x.lo < x.hi ∧ x.p.Fit ∧ x.p.real ≠ 0 ∧ (∀ c, x.p.real.eval c = 0 → (derivative x.p.real).eval c ≠ 0) ∧
      x.p.real.eval (x.lo : ℝ) ≠ 0 ∧ x.p.real.eval (x.hi : ℝ) ≠ 0 ∧
      ∀ c, (x.p.real.eval c = 0 ∧ (x.lo : ℝ) < c ∧ c < x.hi) ↔ c = r)

/-- The sign of a polynomial at a root is computed correctly, even when the root cannot be written with radicals. -/
theorem sign_spec {x : Alg} {r : ℝ} (h : x.Is r) {q : Poly} (hq : q.Fit) : x.sign q = sg q.real r := by
  unfold sign
  rcases h with ⟨e, rfl⟩ | ⟨lt, hp, p0, once, ha, hb, one⟩
  · rw [ite_eq_left e, Poly.sign_sg hq]
  · rw [ite_eq_right lt.ne, Poly.query_spec hp hq p0 once lt.le ha hb]
    have : (x.p.real.roots.toFinset.filter fun c => (x.lo : ℝ) < c ∧ c < x.hi) = {r} := by
      ext c; simp [p0, one]
    rw [this, Finset.sum_singleton]

theorem lin_spec (m : ℚ) : (⟨[Surd.ofRat (-m), 1]⟩ : Poly).Fit ∧ (⟨[Surd.ofRat (-m), 1]⟩ : Poly).real = X - C (m : ℝ) := by
  refine ⟨⟨fun a k => ?_, fun a k => ?_⟩, ?_⟩
  · simp at k; rcases k with rfl | rfl
    · exact Surd.fit_ofRat _
    · exact Poly.fit_one
  · simp at k; rw [← k, Surd.val_one]; exact one_ne_zero
  · simp [Poly.real, Surd.val_ofRat, Surd.val_one]; ring

/-- Between the two bounds, a polynomial has one sign before its root there and the opposite sign after it. -/
theorem sides {p : ℝ[X]} {a b r : ℝ} (once : ∀ c, p.eval c = 0 → (derivative p).eval c ≠ 0) (ha : p.eval a ≠ 0) (hb : p.eval b ≠ 0)
    (one : ∀ c, (p.eval c = 0 ∧ a < c ∧ c < b) ↔ c = r) :
    ∃ σ : ℤ, σ ≠ 0 ∧ ∀ t, a ≤ t → t ≤ b → sg p t = σ * (SignType.sign (t - r) : ℤ) := by
  obtain ⟨hr, ar, rb⟩ := (one r).2 rfl
  obtain ⟨u, hu⟩ := dvd_iff_isRoot.2 hr
  have ur : u.eval r ≠ 0 := by have := once r hr; rw [hu] at this; simpa using this
  have u0 : ∀ t, a ≤ t → t ≤ b → u.eval t ≠ 0 := by
    intro t h1 h2 z
    have pt : p.eval t = 0 := by rw [hu]; simp [z]
    have e := (one t).1 ⟨pt, lt_of_le_of_ne h1 (fun e => ha (e ▸ pt)), lt_of_le_of_ne h2 (fun e => hb (e ▸ pt))⟩
    exact ur (e ▸ z)
  -- There is no root, so there is no change of sign.
  have flat : ∀ s t, a ≤ s → s ≤ t → t ≤ b → sg u s = sg u t := by
    intro s t h1 h2 h3
    have c := u.continuous.continuousOn (s := Set.Icc s t)
    rcases lt_or_gt_of_ne (u0 s h1 (h2.trans h3)) with k | k <;> rcases lt_or_gt_of_ne (u0 t (h1.trans h2) h3) with m | m
    · simp only [sg]; rw [sign_neg k, sign_neg m]
    · obtain ⟨z, ⟨z1, z2⟩, z3⟩ := intermediate_value_Icc h2 c ⟨k.le, m.le⟩
      exact absurd z3 (u0 z (h1.trans z1) (z2.trans h3))
    · obtain ⟨z, ⟨z1, z2⟩, z3⟩ := intermediate_value_Icc' h2 c ⟨m.le, k.le⟩
      exact absurd z3 (u0 z (h1.trans z1) (z2.trans h3))
    · simp only [sg]; rw [sign_pos k, sign_pos m]
  refine ⟨sg u r, fun z => ur (sg_zero.1 z), fun t h1 h2 => ?_⟩
  have e : sg u t = sg u r := by
    rcases le_total t r with k | k
    · exact flat t r h1 k rb.le
    · exact (flat r t ar.le k h2).symm
  rw [← e]; unfold sg
  have : p.eval t = u.eval t * (t - r) := by
    have := congrArg (Polynomial.eval t) hu; rw [this]; simp; ring
  rw [this, sign_mul]
  cases SignType.sign (u.eval t) <;> cases SignType.sign (t - r) <;> rfl

/-- Halving the interval leaves the number unchanged. -/
theorem halve_spec {x : Alg} {r : ℝ} (h : x.Is r) : x.halve.Is r := by
  unfold halve
  by_cases e : x.lo = x.hi
  · rw [ite_eq_left e]; exact h
  rw [ite_eq_right e]
  rcases h with ⟨e', rfl⟩ | ⟨lt, hp, p0, once, ha, hb, one⟩
  · exact absurd e' e
  have am : x.lo < (x.lo + x.hi) / 2 := by linarith
  have mb : (x.lo + x.hi) / 2 < x.hi := by linarith
  dsimp only
  generalize (x.lo + x.hi) / 2 = m at am mb ⊢
  have amr : (x.lo : ℝ) < m := by exact_mod_cast am
  have mbr : (m : ℝ) < x.hi := by exact_mod_cast mb
  obtain ⟨σ, s0, hs⟩ := sides once ha hb one
  obtain ⟨-, ar, rb⟩ := (one r).2 rfl
  have lo := hs x.lo le_rfl (amr.trans mbr).le
  have mi := hs m amr.le mbr.le
  rw [sign_neg (by linarith)] at lo
  rw [Poly.sign_sg hp, Poly.sign_sg hp, lo, mi]
  rcases lt_trichotomy (m : ℝ) r with k | k | k
  · rw [sign_neg (by linarith)] at mi ⊢
    rw [ite_eq_right (by simpa using s0), ite_eq_left rfl]
    have m0 : x.p.real.eval (m : ℝ) ≠ 0 := fun z => by rw [sg_zero.2 z] at mi; simp at mi; first | exact s0 mi | exact s0 mi.symm
    refine .inr ⟨mb, hp, p0, once, m0, hb, fun c => ?_⟩
    rw [← one]; constructor
    · rintro ⟨z, u, v⟩; exact ⟨z, amr.trans u, v⟩
    · rintro ⟨z, u, v⟩; exact ⟨z, by rw [(one c).1 ⟨z, u, v⟩]; exact k, v⟩
  · rw [k]; simp only [sub_self, sign_zero]
    rw [ite_eq_left (by simp)]
    exact .inl ⟨rfl, k.symm⟩
  · rw [sign_pos (by linarith)] at mi ⊢
    rw [ite_eq_right (by simpa using s0), ite_eq_right (by simp; omega)]
    have m0 : x.p.real.eval (m : ℝ) ≠ 0 := fun z => by rw [sg_zero.2 z] at mi; simp at mi; first | exact s0 mi | exact s0 mi.symm
    refine .inr ⟨am, hp, p0, once, ha, m0, fun c => ?_⟩
    rw [← one]; constructor
    · rintro ⟨z, u, v⟩; exact ⟨z, u, v.trans mbr⟩
    · rintro ⟨z, u, v⟩; exact ⟨z, u, by rw [(one c).1 ⟨z, u, v⟩]; exact k⟩

/-- However often the interval is halved, it is the same root. -/
theorem narrow_spec {x : Alg} {r : ℝ} (h : x.Is r) (bits : ℕ) : (x.narrow bits).Is r := by
  unfold narrow
  dsimp only
  generalize List.range _ = l
  induction l generalizing x with
  | nil => exact h
  | cons _ l ih => exact ih (halve_spec h)

/-- The root lies between its two bounds, however often the interval is halved. -/
theorem within_spec {x : Alg} {r : ℝ} (h : x.Is r) (bits : ℕ) : (x.within bits).Holds r := by
  have b : ∀ {x : Alg}, x.Is r → (x.lo : ℝ) ≤ r ∧ r ≤ x.hi := by
    rintro x (⟨e, rfl⟩ | ⟨_, _, _, _, _, _, one⟩)
    · exact ⟨le_rfl, by rw [e]⟩
    · have := (one r).2 rfl; exact ⟨this.2.1.le, this.2.2.le⟩
  exact b (narrow_spec h bits)

/-- The root lies between the two bounds of its interval. -/
theorem Is.bounds {x : Alg} {r : ℝ} (h : x.Is r) : (x.lo : ℝ) ≤ r ∧ r ≤ x.hi := by
  rcases h with ⟨e, rfl⟩ | ⟨_, _, _, _, _, _, one⟩
  · exact ⟨le_rfl, by rw [e]⟩
  · have := (one r).2 rfl; exact ⟨this.2.1.le, this.2.2.le⟩

theorem halve_p (x : Alg) : x.halve.p = x.p := by
  unfold halve; dsimp only; split_ifs <;> rfl

/-- Where `halveBy` halves, it halves as `halve` does. -/
theorem halveBy_spec {x y : Alg} {r : ℝ} (h : x.Is r) (e : x.halveBy x.p.encl = some y) : y = x.halve := by
  unfold halveBy at e
  split_ifs at e with k
  rcases h with ⟨k', -⟩ | ⟨-, hp, -⟩
  · exact absurd k' k
  dsimp only at e
  split at e
  · rename_i s s0 es es0
    obtain rfl := Option.some.inj e
    have sm := Iv.signOf_spec (Poly.ivAt_spec (Iv.holds_ofRat _) (Poly.encl_spec hp)) es
    have sl := Iv.signOf_spec (Poly.ivAt_spec (Iv.holds_ofRat _) (Poly.encl_spec hp)) es0
    unfold halve
    rw [ite_eq_right k]
    dsimp only
    rw [Poly.sign_sg hp, Poly.sign_sg hp]
    unfold sg
    rw [show x.p.real = Poly.row x.p.c from rfl, sm, sl, ite_eq_right (Iv.signOf_ne_zero es)]
  · simp at e

theorem tight_go {c : List Iv} {r : ℝ} : ∀ (l : List ℕ) (y : Alg), y.Is r → y.p.encl = c →
    (l.foldl (fun y _ => (y.halveBy c).getD y) y).Is r ∧ (l.foldl (fun y _ => (y.halveBy c).getD y) y).p = y.p
  | [], y, hy, _ => ⟨hy, rfl⟩
  | _ :: l, y, hy, hc => by
    simp only [List.foldl_cons]
    have step : ((y.halveBy c).getD y).Is r ∧ ((y.halveBy c).getD y).p = y.p := by
      cases e : y.halveBy c with
      | none => exact ⟨hy, rfl⟩
      | some z =>
        rw [← hc] at e
        rw [Option.getD_some, halveBy_spec hy e]
        exact ⟨halve_spec hy, halve_p y⟩
    obtain ⟨a, b⟩ := tight_go l _ step.1 (by rw [step.2, hc])
    exact ⟨a, b.trans step.2⟩

/-- `tight` keeps the root and its polynomial. -/
theorem tight_spec {x : Alg} {r : ℝ} (h : x.Is r) (steps : ℕ) : (x.tight steps).Is r ∧ (x.tight steps).p = x.p := by
  unfold tight
  exact tight_go _ x h rfl

/-- A sign that `signFrom` gives is the sign of the polynomial at the root. -/
theorem signFrom_spec {x : Alg} {r : ℝ} (h : x.Is r) {q : Poly} (hq : q.Fit) {steps : ℕ} {s : ℤ}
    (e : x.signFrom q.encl steps = some s) : x.sign q = s := by
  dsimp only [signFrom] at e
  obtain ⟨ti, -⟩ := tight_spec h steps
  generalize x.tight steps = y at ti e
  have b : Iv.Holds ⟨y.lo, y.hi⟩ r := ti.bounds
  rw [sign_spec h hq, ← Iv.signOf_spec (Poly.ivAt_spec b (Poly.encl_spec hq)) e]; rfl

/-- `common` divides both polynomials. -/
theorem _root_.LeanKernel.Poly.common_spec {p q : Poly} (hp : p.Fit) (hq : q.Fit) :
    (p.common q).Fit ∧ (p.common q).real ∣ p.real ∧ (p.common q).real ∣ q.real := by
  obtain ⟨f, l, e, hd, lk⟩ := Poly.chain_spec hp hq
  obtain ⟨g, gl, g1, g2, -⟩ := Poly.linked_last lk
  rw [← e, List.getLast?_map, Option.map_eq_some_iff] at gl
  obtain ⟨t, tl, rfl⟩ := gl
  unfold Poly.common
  rw [tl, Option.getD_some]
  exact ⟨f t (List.mem_of_getLast? tl), g1, hd ▸ g2⟩

/-- Where a divisor of the root's polynomial changes sign between the bounds, the root is a root of it. -/
theorem on_spec {x : Alg} {r : ℝ} (h : x.Is r) (ne : x.lo ≠ x.hi) {g : Poly} (hg : g.Fit) (d : g.real ∣ x.p.real)
    (e : x.on g = true) : g.real.eval r = 0 := by
  rcases h with ⟨k, -⟩ | ⟨lt, -, -, -, ha, hb, one⟩
  · exact absurd k ne
  have up : ∀ c, g.real.eval c = 0 → x.p.real.eval c = 0 := fun c hc => by
    obtain ⟨u, hu⟩ := d; rw [hu, eval_mul, hc, zero_mul]
  have cont := g.real.continuous.continuousOn (s := Set.Icc (x.lo : ℝ) x.hi)
  have le : (x.lo : ℝ) ≤ x.hi := by exact_mod_cast lt.le
  have at_ : ∀ c ∈ Set.Icc (x.lo : ℝ) x.hi, g.real.eval c = 0 → g.real.eval r = 0 := fun c hc z => by
    have := (one c).1 ⟨up c z, lt_of_le_of_ne hc.1 fun k => ha (k ▸ up c z), lt_of_le_of_ne hc.2 fun k => hb (k ▸ up c z)⟩
    exact this ▸ z
  unfold on at e
  rw [bne_iff_ne, Poly.sign_sg hg, Poly.sign_sg hg] at e
  have za : g.real.eval (x.lo : ℝ) ≠ 0 := fun z => ha (up _ z)
  have zb : g.real.eval (x.hi : ℝ) ≠ 0 := fun z => hb (up _ z)
  rcases lt_or_gt_of_ne za with k | k <;> rcases lt_or_gt_of_ne zb with m | m
  · exact absurd (by unfold sg; rw [sign_neg k, sign_neg m]) e
  · obtain ⟨c, hc, z⟩ := intermediate_value_Icc le cont ⟨k.le, m.le⟩
    exact at_ c hc z
  · obtain ⟨c, hc, z⟩ := intermediate_value_Icc' le cont ⟨m.le, k.le⟩
    exact at_ c hc z
  · exact absurd (by unfold sg; rw [sign_pos k, sign_pos m]) e

theorem signs_go {q : Poly} (hq : q.Fit) (xs : List Alg) : ∀ (last : Option (List Surd × Poly)),
    (∀ x ∈ xs, ∃ r, x.Is r) → (∀ c g, last = some (c, g) → g = Poly.common ⟨c⟩ q) →
    signs.go q q.encl last xs = xs.map (·.sign q) := by
  induction xs with
  | nil => intros; rfl
  | cons x rest ih =>
    intro last hx hl
    obtain ⟨r, hr⟩ := hx x List.mem_cons_self
    have hrest : ∀ y ∈ rest, ∃ r, y.Is r := fun y hy => hx y (List.mem_cons_of_mem _ hy)
    rw [signs.go.eq_def, List.map_cons]
    dsimp only
    by_cases k : x.lo = x.hi
    · rw [ite_eq_left k, ih last hrest hl]; unfold sign; rw [ite_eq_left k]
    rw [ite_eq_right k]
    cases e : x.signFrom q.encl 16 with
    | some s => rw [ih last hrest hl, signFrom_spec hr hq e]
    | none =>
      have one : (if x.on (x.p.common q) then 0 else (x.signFrom q.encl).getD (x.sign q)) = x.sign q := by
        split_ifs with o
        · have hp : x.p.Fit := by
            rcases hr with ⟨k', -⟩ | ⟨-, hp, -⟩
            · exact absurd k' k
            · exact hp
          obtain ⟨gf, g1, g2⟩ := Poly.common_spec hp hq
          have z := on_spec hr k gf g1 o
          obtain ⟨u, hu⟩ := g2
          rw [sign_spec hr hq]
          exact (sg_zero.2 (by rw [hu, eval_mul, z, zero_mul])).symm
        · cases e' : x.signFrom q.encl with
          | some s => rw [Option.getD_some, signFrom_spec hr hq e']
          | none => rfl
      have next := ih (some (x.p.c, x.p.common q)) hrest fun c g e => by cases e; rfl
      rcases last with _ | ⟨c, g⟩ <;> dsimp only
      · rw [next, one]
      · have same : (if c = x.p.c then g else x.p.common q) = x.p.common q := by
          split_ifs with hc
          · rw [hl c g rfl, hc]
          · rfl
        simp only [same]
        rw [next, one]

/-- `signs` gives the sign of the polynomial at each root, as `sign` does. -/
theorem signs_spec {q : Poly} (hq : q.Fit) {xs : List Alg} (hx : ∀ x ∈ xs, ∃ r, x.Is r) :
    signs q xs = xs.map (·.sign q) := by
  unfold signs
  exact signs_go hq xs none hx (fun _ _ e => by cases e)

/-- Which side of a number the root lies on is determined correctly, from the sign of its polynomial there. -/
theorem cmpAt_spec {x : Alg} {r : ℝ} (h : x.Is r) {c : Surd} (hc : c.Fit) :
    x.cmpAt c = (SignType.sign (r - c.val) : ℤ) := by
  have z1 : ∀ s : SignType, (s : ℤ) ≥ 0 ↔ s ≠ -1 := by decide
  have z2 : ∀ s : SignType, (s : ℤ) ≤ 0 ↔ s ≠ 1 := by decide
  have ends : ∀ q : ℚ, (Surd.ofRat q - c).sign = (SignType.sign ((q : ℝ) - c.val) : ℤ) := fun q => by
    rw [Surd.sign_spec (Surd.sub_fit (Surd.fit_ofRat q) hc).1, Surd.val_sub, Surd.val_ofRat]
  unfold cmpAt
  dsimp only
  rw [ends, ends]
  rcases h with ⟨e, rfl⟩ | ⟨lt, hp, p0, once, ha, hb, one⟩
  · rw [ite_eq_left e]
  obtain ⟨-, ar, rb⟩ := (one r).2 rfl
  rw [ite_eq_right lt.ne]
  split_ifs with c1 c2 c3 c4
  · rw [z1, ne_eq, sign_eq_neg_one_iff, not_lt] at c1
    rw [sign_pos (by linarith)]; rfl
  · rw [z2, ne_eq, sign_eq_one_iff, not_lt] at c2
    rw [sign_neg (by linarith)]; rfl
  all_goals
    rw [z1, ne_eq, not_not, sign_eq_neg_one_iff] at c1
    rw [z2, ne_eq, not_not, sign_eq_one_iff] at c2
    obtain ⟨σ, s0, hs⟩ := sides once ha hb one
    have ev := Poly.eval_spec hp hc
    have at_ : (x.p.eval c).sign = σ * (SignType.sign (c.val - r) : ℤ) := by
      rw [Surd.sign_spec ev.1, ev.2]; exact hs c.val (by linarith) (by linarith)
    have lo := hs x.lo le_rfl (ar.trans rb).le
    rw [sign_neg (by linarith)] at lo
    rw [at_] at c3
    rcases lt_trichotomy r c.val with u | u | u
  · exact absurd c3 (by rw [sign_pos (by linarith)]; simpa using s0)
  · rw [u]; simp
  · exact absurd c3 (by rw [sign_neg (by linarith)]; simpa using s0)
  · rw [at_, Poly.sign_sg hp, lo, sign_pos (by linarith)] at c4
    simp at c4; omega
  · exact absurd (by rw [u]; simp) c3
  · rw [sign_pos (by linarith)]; rfl
  · rw [sign_neg (by linarith)]; rfl
  · exact absurd (by rw [u]; simp) c3
  · exact absurd (by rw [at_, Poly.sign_sg hp, lo, sign_neg (by linarith)]) c4

theorem cmpRat_spec {x : Alg} {r : ℝ} (h : x.Is r) (c : ℚ) : x.cmpRat c = (SignType.sign (r - c) : ℤ) := by
  unfold cmpRat; rw [cmpAt_spec h (Surd.fit_ofRat c), Surd.val_ofRat]

/-- Which of two roots is larger is determined correctly, and they compare equal exactly when they are equal. -/
theorem cmp_spec {x y : Alg} {r s : ℝ} (h : x.Is r) (k : y.Is s) : x.cmp y = (SignType.sign (r - s) : ℤ) := by
  have z1 : ∀ s : SignType, (s : ℤ) ≤ 0 ↔ s ≠ 1 := by decide
  have z2 : ∀ s : SignType, (s : ℤ) ≥ 0 ↔ s ≠ -1 := by decide
  unfold cmp
  rcases k with ⟨e, rfl⟩ | ⟨lt, hp, p0, once, ha, hb, one⟩
  · rw [ite_eq_left e, cmpRat_spec h]
  rw [ite_eq_right lt.ne]
  have k : y.Is s := .inr ⟨lt, hp, p0, once, ha, hb, one⟩
  obtain ⟨-, ys, sy⟩ := (one s).2 rfl
  by_cases e : x.lo = x.hi
  · rw [ite_eq_left e, cmpRat_spec k]
    rcases h with ⟨_, rfl⟩ | ⟨lt', _⟩
    · rw [← neg_sub s, Left.sign_neg]; cases SignType.sign (s - x.lo) <;> rfl
    · exact absurd e lt'.ne
  rw [ite_eq_right e, cmpRat_spec h, cmpRat_spec h]
  split_ifs with c1 c2 <;> rw [z1] at c1 <;> try rw [z2] at c2
  · rw [ne_eq, sign_eq_one_iff, not_lt] at c1
    rw [sign_neg (by linarith)]; rfl
  · rw [ne_eq, sign_eq_neg_one_iff, not_lt] at c2
    rw [sign_pos (by linarith)]; rfl
  · rw [ne_eq, not_not, sign_eq_one_iff] at c1
    rw [ne_eq, not_not, sign_eq_neg_one_iff] at c2
    obtain ⟨σ, s0, hs⟩ := sides once ha hb one
    have lo := hs y.lo le_rfl (ys.trans sy).le
    rw [sign_neg (by linarith)] at lo
    have mi := hs r (by linarith) (by linarith)
    dsimp only
    rw [sign_spec h hp, Poly.sign_sg hp, lo, mi]
    rcases lt_trichotomy r s with u | u | u
    · rw [sign_neg (by linarith)]; rw [ite_eq_right (by simpa using s0), ite_eq_left rfl]; rfl
    · rw [u]; simp
    · rw [sign_pos (by linarith)]; rw [ite_eq_right (by simpa using s0), ite_eq_right (by simp; omega)]; rfl

theorem real_inj {x : Alg} {r s : ℝ} (h : x.Is r) (k : x.Is s) : r = s := by
  rcases h with ⟨e, rfl⟩ | ⟨lt, _, _, _, _, _, one⟩ <;> rcases k with ⟨e', rfl⟩ | ⟨lt', _, _, _, _, _, one'⟩
  · rfl
  · exact absurd e lt'.ne
  · exact absurd e' lt.ne
  · exact (one' r).1 ((one r).2 rfl)

end LeanKernel.Alg

namespace LeanKernel.Poly

/-- `p` has no repeated root. -/
def Once (p : ℝ[X]) : Prop := ∀ c, p.eval c = 0 → (derivative p).eval c ≠ 0

/-- A list of roots in increasing order, each the number its own data describes, which contains all the roots between
two numbers. -/
def All (l : List Alg) (p : ℝ[X]) (a b : ℝ) : Prop :=
  ∃ rs : List ℝ, List.Forall₂ Alg.Is l rs ∧ rs.Pairwise (· < ·) ∧ ∀ c, c ∈ rs ↔ p.eval c = 0 ∧ a < c ∧ c < b

/-- What is found between two numbers is every root there, each once, in increasing order. -/
theorem isolate_spec : ∀ (fuel : ℕ) {p : Poly} {a b : ℚ} {l : List Alg}, p.Fit → p.real ≠ 0 → Once p.real → a < b →
    p.real.eval (a : ℝ) ≠ 0 → p.real.eval (b : ℝ) ≠ 0 → isolate fuel p ((chain p (deriv p)).map fun q => (q, q.encl)) a b = some l →
      All l p.real a b
  | 0, _, _, _, _, _, _, _, _, _, _, h => by simp [isolate] at h
  | fuel + 1, p, a, b, l, hp, p0, once, ab, ha, hb, h => by
    classical
    rw [isolate] at h
    have q := lost_one hp p0 once ab.le ha hb
    have mem : ∀ {c}, c ∈ (p.real.roots.toFinset.filter fun c => (a : ℝ) < c ∧ c < b) ↔ p.real.eval c = 0 ∧ (a : ℝ) < c ∧ c < b := by
      simp [p0]
    dsimp only at h
    rw [lostIn_spec (chain_spec hp (deriv_spec hp).1).1, q] at h
    by_cases n0 : ((p.real.roots.toFinset.filter fun c => (a : ℝ) < c ∧ c < b).card : ℤ) ≤ 0
    · rw [ite_eq_left n0] at h
      obtain rfl := Option.some.inj h
      have z : (p.real.roots.toFinset.filter fun c => (a : ℝ) < c ∧ c < b) = ∅ := Finset.card_eq_zero.1 (by omega)
      exact ⟨[], .nil, .nil, fun c => by rw [← mem, z]; simp⟩
    rw [ite_eq_right n0] at h
    by_cases n1 : ((p.real.roots.toFinset.filter fun c => (a : ℝ) < c ∧ c < b).card : ℤ) = 1
    · rw [ite_eq_left n1] at h
      obtain rfl := Option.some.inj h
      obtain ⟨r, hr⟩ := Finset.card_eq_one.1 (show _ = 1 by exact_mod_cast n1)
      have one : ∀ c, (p.real.eval c = 0 ∧ (a : ℝ) < c ∧ c < b) ↔ c = r := fun c => by rw [← mem, hr]; simp
      exact ⟨[r], .cons (.inr ⟨ab, hp, p0, once, ha, hb, one⟩) .nil, by simp, fun c => by rw [one]; simp⟩
    · rw [ite_eq_right n1] at h
      have am : a < (a + b) / 2 := by linarith
      have mb : (a + b) / 2 < b := by linarith
      generalize (a + b) / 2 = m at h am mb
      have amr : (a : ℝ) < m := by exact_mod_cast am
      have mbr : (m : ℝ) < b := by exact_mod_cast mb
      have ev := eval_spec hp (Surd.fit_ofRat m)
      have hit : ((p.eval (Surd.ofRat m)).sign == 0) = true ↔ p.real.eval (m : ℝ) = 0 := by
        rw [beq_iff_eq, Surd.sign_eq_zero ev.1, ev.2, Surd.val_ofRat]
      -- We continue with a polynomial that has no root at the midpoint, and otherwise has the roots of `p`.
      obtain ⟨rest, er, rf, r0, ro, rm, rr⟩ : ∃ rest : Poly, rest = (if (p.eval (Surd.ofRat m)).sign == 0 then (divMod p ⟨[Surd.ofRat (-m), 1]⟩).1 else p) ∧
          rest.Fit ∧ rest.real ≠ 0 ∧ Once rest.real ∧ rest.real.eval (m : ℝ) ≠ 0 ∧
          ∀ c, c ≠ (m : ℝ) → (rest.real.eval c = 0 ↔ p.real.eval c = 0) := by
        refine ⟨_, rfl, ?_⟩
        split_ifs with k
        · have pm := hit.1 k
          have L := Alg.lin_spec m
          have d := divMod_spec hp L.1 (by rw [L.2]; exact X_sub_C_ne_zero _)
          generalize (divMod p ⟨[Surd.ofRat (-m), 1]⟩).1 = u at d ⊢
          have e : p.real = u.real * (X - C (m : ℝ)) := by
            have z : (divMod p ⟨[Surd.ofRat (-m), 1]⟩).2.real = 0 := by
              by_contra n
              have g := degree_spec d.2.1 n
              have len := d.2.2.2
              simp only [List.length_cons, List.length_nil] at len
              obtain ⟨v, hv⟩ := natDegree_eq_zero.1 (show (divMod p ⟨[Surd.ofRat (-m), 1]⟩).2.real.natDegree = 0 by omega)
              have t := congrArg (Polynomial.eval (m : ℝ)) d.2.2.1
              rw [pm, L.2, ← hv] at t
              simp at t
              exact n (by rw [← hv, ← t, C_0])
            rw [d.2.2.1, z, add_zero, L.2]
          have u0 : u.real ≠ 0 := fun z => p0 (by rw [e, z, zero_mul])
          have dm : (derivative p.real).eval (m : ℝ) = u.real.eval (m : ℝ) := by rw [e]; simp
          refine ⟨d.1, u0, fun c hc => ?_, dm ▸ once m pm, fun c hc => ?_⟩
          · have cm : p.real.eval c = 0 := by rw [e]; simp [hc]
            have o := once c cm
            rw [e] at o; simp [hc] at o; exact o.1
          · rw [e]; simp [sub_ne_zero.2 hc]
        · exact ⟨hp, p0, once, fun z => k (hit.2 z), fun _ _ => Iff.rfl⟩
      have same : (if (p.eval (Surd.ofRat m)).sign == 0 then (chain rest (deriv rest)).map (fun q => (q, q.encl))
          else (chain p (deriv p)).map (fun q => (q, q.encl))) = (chain rest (deriv rest)).map (fun q => (q, q.encl)) := by
        split_ifs with k
        · rfl
        · rw [er, ite_eq_right k]
      rw [← er, same] at h
      split at h
      · rename_i l1 l2 h1 h2
        obtain rfl := Option.some.inj h
        obtain ⟨s1, f1, o1, m1⟩ := isolate_spec fuel rf r0 ro am (fun z => ha ((rr _ amr.ne).1 z)) rm h1
        obtain ⟨s2, f2, o2, m2⟩ := isolate_spec fuel rf r0 ro mb rm (fun z => hb ((rr _ mbr.ne').1 z)) h2
        have mid : ∃ s : List ℝ, List.Forall₂ Alg.Is (if (p.eval (Surd.ofRat m)).sign == 0 then [(⟨p, m, m⟩ : Alg)] else []) s ∧
            s.Pairwise (· < ·) ∧ ∀ c, c ∈ s ↔ p.real.eval c = 0 ∧ c = m := by
          split_ifs with k
          · exact ⟨[(m : ℝ)], .cons (.inl ⟨rfl, rfl⟩) .nil, by simp, fun c => by
              simp only [List.mem_singleton]; exact ⟨fun e => ⟨e ▸ hit.1 k, e⟩, And.right⟩⟩
          · exact ⟨[], .nil, .nil, fun c => by
              simp only [List.not_mem_nil, false_iff]; rintro ⟨z, rfl⟩; exact k (hit.2 z)⟩
        obtain ⟨s, f, o, mm⟩ := mid
        refine ⟨s1 ++ s ++ s2, List.rel_append (List.rel_append f1 f) f2, ?_, fun c => ?_⟩
        · rw [List.pairwise_append, List.pairwise_append]
          refine ⟨⟨o1, o, fun x hx y hy => ?_⟩, o2, fun x hx y hy => ?_⟩
          · rw [((mm y).1 hy).2]; exact ((m1 x).1 hx).2.2
          · have := ((m2 y).1 hy).2.1
            rcases List.mem_append.1 hx with hx | hx
            · exact ((m1 x).1 hx).2.2.trans this
            · rw [((mm x).1 hx).2]; exact this
        · rw [List.mem_append, List.mem_append, m1, m2, mm]
          constructor
          · rintro ((⟨z, u, v⟩ | ⟨z, rfl⟩) | ⟨z, u, v⟩)
            · exact ⟨(rr c v.ne).1 z, u, v.trans mbr⟩
            · exact ⟨z, amr, mbr⟩
            · exact ⟨(rr c u.ne').1 z, amr.trans u, v⟩
          · rintro ⟨z, u, v⟩
            rcases lt_trichotomy c m with t | t | t
            · exact .inl (.inl ⟨(rr c t.ne).2 z, u, t⟩)
            · exact .inl (.inr ⟨z, t⟩)
            · exact .inr ⟨(rr c t.ne').2 z, t, v⟩
      · simp at h

/-! ### The common divisor with its derivative -/

/-- Divided by its common divisor with its derivative, a polynomial has the same roots, each once. -/
theorem once_of {p s g : ℝ[X]} (p0 : p ≠ 0) (e : p = s * g) (g1 : g ∣ derivative p)
    (g2 : ∀ d, d ∣ p → d ∣ derivative p → d ∣ g) : Once s ∧ ∀ c, s.eval c = 0 ↔ p.eval c = 0 := by
  have s0 : s ≠ 0 := fun z => p0 (by rw [e, z, zero_mul])
  have g0 : g ≠ 0 := fun z => p0 (by rw [e, z, mul_zero])
  have one : ∀ c, p.eval c = 0 → s.rootMultiplicity c = 1 := by
    intro c hc
    have m0 : 0 < p.rootMultiplicity c := (rootMultiplicity_pos p0).2 hc
    have dm := derivative_rootMultiplicity_of_root (p := p) (t := c) hc
    have d0 : derivative p ≠ 0 := by
      intro z
      rw [derivative_eq_zero.1 z |> eq_C_of_natDegree_eq_zero] at hc
      apply p0
      rw [derivative_eq_zero.1 z |> eq_C_of_natDegree_eq_zero]
      rw [eval_C] at hc; rw [hc, C_0]
    have up : g.rootMultiplicity c ≤ p.rootMultiplicity c - 1 := dm ▸ rootMultiplicity_le_rootMultiplicity_of_dvd d0 g1 c
    have low : p.rootMultiplicity c - 1 ≤ g.rootMultiplicity c := by
      rw [le_rootMultiplicity_iff g0]
      refine g2 _ ?_ ?_
      · exact (pow_dvd_pow _ (Nat.sub_le _ _)).trans (pow_rootMultiplicity_dvd p c)
      · rw [← dm]; exact pow_rootMultiplicity_dvd _ c
    have t := rootMultiplicity_mul (x := c) (e ▸ p0)
    rw [← e] at t
    omega
  have sp : ∀ c, s.eval c = 0 → p.eval c = 0 := fun c h => by rw [e, eval_mul, h, zero_mul]
  refine ⟨fun c hc hd => ?_, fun c => ⟨sp c, fun h => ?_⟩⟩
  · have := (one_lt_rootMultiplicity_iff_isRoot s0).2 ⟨hc, hd⟩
    rw [one c (sp c hc)] at this; exact lt_irrefl _ this
  · exact (rootMultiplicity_pos s0).1 (by rw [one c h]; exact one_pos)

/-! ### Root bounds -/

noncomputable def sizes (l : List Surd) : ℝ := (l.map fun a => |a.val|).sum

theorem sizes_nonneg (l : List Surd) : 0 ≤ sizes l := List.sum_nonneg (by simp)

theorem size_spec {p : Poly} (h : p.Fit) : p.size.Fit ∧ p.size.val = sizes p.c := by
  have key : ∀ (l : List Surd) (x : Surd), FitRow l → x.Fit →
      (l.foldl (fun acc a => acc + a.abs) x).Fit ∧ (l.foldl (fun acc a => acc + a.abs) x).val = x.val + sizes l := by
    intro l
    induction l with
    | nil => intro x _ hx; exact ⟨hx, by simp [sizes]⟩
    | cons a l ih =>
      intro x hl hx
      have A := Surd.abs_spec hl.head
      have i := ih (x + a.abs) hl.tail (Surd.add_fit hx A.1).1
      rw [List.foldl_cons]
      exact ⟨i.1, by rw [i.2, Surd.val_add, A.2]; simp [sizes]; ring⟩
  have k := key p.c 0 h.1 fit_zero
  exact ⟨k.1, k.2.trans (by rw [val_zero, zero_add])⟩

theorem row_le {c : ℝ} (hc : 1 ≤ |c|) : ∀ l : List Surd, |(row l).eval c| * |c| ≤ sizes l * |c| ^ l.length
  | [] => by simp [sizes]
  | a :: l => by
    have i := row_le hc l
    have p : 1 ≤ |c| ^ l.length := one_le_pow₀ hc
    have e : |(row (a :: l)).eval c| ≤ |a.val| + |c| * |(row l).eval c| := by
      rw [row_cons]; simp only [eval_add, eval_C, eval_mul, eval_X]
      exact (abs_add_le _ _).trans (by rw [abs_mul])
    have s : sizes (a :: l) = |a.val| + sizes l := by simp [sizes]
    rw [s, List.length_cons, pow_succ]
    have a0 := abs_nonneg a.val
    have c0 : 0 < |c| := lt_of_lt_of_le one_pos hc
    calc |(row (a :: l)).eval c| * |c| ≤ (|a.val| + |c| * |(row l).eval c|) * |c| := by gcongr
      _ = |a.val| * |c| + |c| * (|(row l).eval c| * |c|) := by ring
      _ ≤ |a.val| * (|c| ^ l.length * |c|) + |c| * (sizes l * |c| ^ l.length) := by
          gcongr; exact le_mul_of_one_le_left c0.le p
      _ = _ := by ring

theorem root_le {p : Poly} (h : p.Fit) (p0 : p.real ≠ 0) {c : ℝ} (hc : p.real.eval c = 0) :
    |c| * |p.lead.val| ≤ p.size.val := by
  have D := degree_spec h p0
  have a0 : 0 < |p.lead.val| := abs_pos.2 D.2.2.2
  obtain ⟨l, a, e⟩ : ∃ l a, p.c = l ++ [a] :=
    ⟨_, _, (List.dropLast_append_getLast (fun z => p0 (by simp [real, z]))).symm⟩
  have la : p.lead = a := by simp [lead, e]
  have sz : p.size.val = sizes l + |a.val| := by rw [(size_spec h).2, e]; simp [sizes]
  rw [la] at a0 ⊢; rw [sz]
  have sl := sizes_nonneg l
  rcases le_total |c| 1 with k | k
  · nlinarith
  · have r := row_le k l
    have z : (row l).eval c = -(c ^ l.length * a.val) := by
      unfold real at hc; rw [e, row_append] at hc; simp at hc; linarith
    rw [z, abs_neg, abs_mul, abs_pow] at r
    have pp : 0 < |c| ^ l.length := by positivity
    have : |a.val| * |c| ≤ sizes l := le_of_mul_le_mul_right (by linarith) pp
    linarith

theorem above_spec {x : Surd} (h : x.Fit) : x.val ≤ above x := by
  have o := (Iv.ofSurd_spec Iv.bits h.real).2
  have c : (Iv.ofSurd x).hi ≤ (((Iv.ofSurd x).hi.ceil : ℤ) : ℚ) := Rat.le_ceil
  have t : (((Iv.ofSurd x).hi.ceil : ℤ) : ℚ) ≤ ((above x : ℕ) : ℚ) := by exact_mod_cast Int.self_le_toNat _
  exact o.trans (by exact_mod_cast c.trans t)

/-- The roots the kernel returns are all the real roots, each once, in increasing order. -/
theorem roots_spec {p : Poly} {l : List Alg} (hp : p.Fit) (h : p.roots = some l) : p.real ≠ 0 ∧
    ∃ rs : List ℝ, List.Forall₂ Alg.Is l rs ∧ rs.Pairwise (· < ·) ∧ ∀ c, c ∈ rs ↔ p.real.eval c = 0 := by
  unfold roots at h
  split_ifs at h with z0
  have p0 : p.real ≠ 0 := fun z => z0 ((isZero_spec hp).2 z)
  refine ⟨p0, ?_⟩
  have d := deriv_spec hp
  obtain ⟨cf, l', el, hd, lk⟩ := chain_spec hp d.1
  obtain ⟨g, gl, g1, g2, g3⟩ := linked_last lk
  rw [← el, List.getLast?_map, Option.map_eq_some_iff] at gl
  obtain ⟨t, tl, rfl⟩ := gl
  rw [hd, d.2] at g2 g3
  have tf : t.Fit := cf t (List.mem_of_getLast? tl)
  have t0 : t.real ≠ 0 := fun z => p0 (zero_dvd_iff.1 (z ▸ g1))
  have T := degree_spec tf t0
  dsimp only at h
  rw [tl, Option.getD_some] at h
  -- The remaining polynomial has each root exactly once.
  obtain ⟨s, es, sf, s0, so, sr⟩ : ∃ s : Poly, s = (if t.degree = 0 then p else (divMod p t).1) ∧ s.Fit ∧ s.real ≠ 0 ∧ Once s.real ∧
      ∀ c, s.real.eval c = 0 ↔ p.real.eval c = 0 := by
    refine ⟨_, rfl, ?_⟩
    split_ifs with k
    · obtain ⟨v, hv⟩ := natDegree_eq_zero.1 (show t.real.natDegree = 0 by unfold degree at k; omega)
      have v0 : v ≠ 0 := fun z => t0 (by rw [← hv, z, C_0])
      have o := once_of (s := p.real * C v⁻¹) p0 (by rw [← hv, mul_assoc, ← C_mul, inv_mul_cancel₀ v0, C_1, mul_one]) g2 g3
      refine ⟨hp, p0, fun c hc => ?_, fun _ => Iff.rfl⟩
      have := o.1 c (by simp [hc])
      simp [v0] at this; exact this
    · have m := divMod_spec hp tf t0
      have rz : (divMod p t).2.real = 0 := by
        by_contra n
        have e : (divMod p t).2.real = p.real - (divMod p t).1.real * t.real := by rw [m.2.2.1]; ring
        have dv : t.real ∣ (divMod p t).2.real := e ▸ dvd_sub g1 (dvd_mul_left _ _)
        have le := natDegree_le_of_dvd dv n
        have R := degree_spec m.2.1 n
        have := m.2.2.2; omega
      have e : p.real = (divMod p t).1.real * t.real := by rw [← add_zero (_ * _), ← rz]; exact m.2.2.1
      have o := once_of p0 e g2 g3
      exact ⟨m.1, fun z => p0 (by rw [e, z, zero_mul]), o.1, o.2⟩
  have same : (if t.degree = 0 then chain p (deriv p) else chain s (deriv s)) = chain s (deriv s) := by
    split_ifs with k
    · rw [es, ite_eq_left k]
    · rfl
  rw [← es, same] at h
  split_ifs at h with k
  · obtain rfl := Option.some.inj h
    obtain ⟨v, hv⟩ := natDegree_eq_zero.1 (show s.real.natDegree = 0 by
      have := degree_spec sf s0; unfold degree at k; omega)
    refine ⟨[], .nil, .nil, fun c => ?_⟩
    rw [← sr, ← hv, eval_C]
    simp only [List.not_mem_nil, false_iff]
    intro z; exact s0 (by rw [← hv, z, C_0])
  · have D := degree_spec sf s0
    have A := Surd.abs_spec D.2.1
    have q := Surd.div_spec (size_spec sf).1 A.1
    have a0 : 0 < |s.lead.val| := abs_pos.2 D.2.2.2
    have far : ∀ c, s.real.eval c = 0 → |c| < ((above (s.size / s.lead.abs) + 1 : ℕ) : ℝ) := by
      intro c hc
      have b := root_le sf s0 hc
      have u := above_spec q.1
      rw [q.2, A.2, div_le_iff₀ a0] at u
      have : |c| ≤ above (s.size / s.lead.abs) := le_of_mul_le_mul_right (b.trans u) a0
      push_cast; linarith
    have rp : (0 : ℝ) < ((above (s.size / s.lead.abs) + 1 : ℕ) : ℝ) := by positivity
    generalize above (s.size / s.lead.abs) + 1 = reach at h far rp
    have i := isolate_spec _ sf s0 so (by have : (0 : ℚ) < (reach : ℕ) := by exact_mod_cast rp
                                          linarith)
      (fun z => by have := far _ z; push_cast at this; rw [abs_neg, abs_of_pos rp] at this; exact lt_irrefl _ this)
      (fun z => by have := far _ z; push_cast at this; rw [abs_of_pos rp] at this; exact lt_irrefl _ this) h
    obtain ⟨rs, f, o, m⟩ := i
    refine ⟨rs, f, o, fun c => ?_⟩
    rw [m, sr]
    refine ⟨And.left, fun z => ⟨z, ?_⟩⟩
    have := abs_lt.1 (far c ((sr c).2 z))
    push_cast; exact this

end LeanKernel.Poly
