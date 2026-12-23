import LeanKernel.Interval
import Proofs.Nested
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Analysis.SpecialFunctions.Artanh

/-!
# Interval enclosures

This file proves that each enclosure contains the number it encloses. We treat sums, products, roots, exact numbers,
`π`, arc tangents, arc cosines and inverse hyperbolic cosines.

## Main definitions

* `LeanKernel.Iv.Holds a x`: the number `x` is in the enclosure `a`.

## Main statements

* `LeanKernel.Iv.holds_add`, `LeanKernel.Iv.holds_mul`: sums and products.
* `LeanKernel.Iv.ofSurd_spec`: the enclosure of an exact number contains it.
* `LeanKernel.Iv.piTo_spec`: the enclosure of `π` contains it.
* `LeanKernel.Iv.atan_spec`, `LeanKernel.Iv.acos_spec`, `LeanKernel.Iv.acosh_spec`: arc tangents, arc cosines and
  inverse hyperbolic cosines.

## Tags

interval arithmetic, enclosure, arc tangent, Machin's formula, alternating series
-/

namespace LeanKernel.Iv

/-- `a.Holds x` holds when the number `x` is in the enclosure `a`. -/
def Holds (a : Iv) (x : ℝ) : Prop := (a.lo : ℝ) ≤ x ∧ x ≤ a.hi

theorem mkRat_real (a : ℤ) (n : ℕ) : ((mkRat a (2 ^ n) : ℚ) : ℝ) = a / 2 ^ n := by
  rw [Rat.mkRat_eq_div]; push_cast; rfl

theorem down_le (q : ℚ) (n : ℕ) : (down q n : ℝ) ≤ q := by
  unfold down
  rw [mkRat_real, div_le_iff₀ (by positivity)]
  have h : (((q * (2 ^ n : ℕ)).floor : ℤ) : ℚ) ≤ q * (2 ^ n : ℕ) := Rat.floor_le _
  exact_mod_cast h

theorem le_up (q : ℚ) (n : ℕ) : (q : ℝ) ≤ up q n := by
  unfold up
  rw [mkRat_real, le_div_iff₀ (by positivity)]
  have h : q * (2 ^ n : ℕ) ≤ (((q * (2 ^ n : ℕ)).ceil : ℤ) : ℚ) := Rat.le_ceil
  exact_mod_cast h

theorem down_nonneg {q : ℚ} (h : 0 ≤ q) (n : ℕ) : 0 ≤ down q n := by
  unfold down
  rw [Rat.mkRat_eq_div]
  have : 0 ≤ (q * (2 ^ n : ℕ)).floor := Rat.le_floor_iff.2 (by push_cast; positivity)
  have : (0 : ℚ) ≤ ((q * (2 ^ n : ℕ)).floor : ℤ) := by exact_mod_cast this
  positivity

theorem holds_ofRat (q : ℚ) : Holds (ofRat q) q := ⟨le_rfl, le_rfl⟩

theorem holds_add {a b : Iv} {x y : ℝ} (h : a.Holds x) (k : b.Holds y) : (a + b).Holds (x + y) := by
  rw [add_eq]; change ((a.lo + b.lo : ℚ) : ℝ) ≤ _ ∧ _ ≤ ((a.hi + b.hi : ℚ) : ℝ)
  push_cast; exact ⟨add_le_add h.1 k.1, add_le_add h.2 k.2⟩

theorem holds_neg {a : Iv} {x : ℝ} (h : a.Holds x) : (-a).Holds (-x) := by
  change ((-a.hi : ℚ) : ℝ) ≤ _ ∧ _ ≤ ((-a.lo : ℚ) : ℝ)
  push_cast; exact ⟨neg_le_neg h.2, neg_le_neg h.1⟩

theorem holds_sub {a b : Iv} {x y : ℝ} (h : a.Holds x) (k : b.Holds y) : (a - b).Holds (x - y) := by
  rw [sub_eq_add_neg]; exact holds_add h (holds_neg k)

/-- If each of two numbers lies in an interval, their product lies between the least and greatest of the four products
of the endpoints. -/
theorem corner {x y c d u v lo hi : ℝ} (h1 : c ≤ x) (h2 : x ≤ d) (h3 : u ≤ y) (h4 : y ≤ v) (l1 : lo ≤ c * u)
    (l2 : lo ≤ c * v) (l3 : lo ≤ d * u) (l4 : lo ≤ d * v) (m1 : c * u ≤ hi) (m2 : c * v ≤ hi) (m3 : d * u ≤ hi)
    (m4 : d * v ≤ hi) : lo ≤ x * y ∧ x * y ≤ hi := by
  constructor
  · rcases le_total 0 y with k | k
    · rcases le_total 0 c with j | j <;> nlinarith
    · rcases le_total 0 d with j | j <;> nlinarith
  · rcases le_total 0 y with k | k
    · rcases le_total 0 d with j | j <;> nlinarith
    · rcases le_total 0 c with j | j <;> nlinarith

theorem holds_mul {a b : Iv} {x y : ℝ} (h : a.Holds x) (k : b.Holds y) : (a * b).Holds (x * y) := by
  rw [mul_eq]; change ((min (min (a.lo * b.lo) (a.lo * b.hi)) (min (a.hi * b.lo) (a.hi * b.hi)) : ℚ) : ℝ) ≤ _ ∧
    _ ≤ ((max (max (a.lo * b.lo) (a.lo * b.hi)) (max (a.hi * b.lo) (a.hi * b.hi)) : ℚ) : ℝ)
  push_cast
  exact corner h.1 h.2 k.1 k.2 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)

theorem holds_mulTo {a b : Iv} {x y : ℝ} (n : ℕ) (h : a.Holds x) (k : b.Holds y) : (mul a b n).Holds (x * y) := by
  have m : (times a b).Holds (x * y) := holds_mul h k
  exact ⟨(down_le _ n).trans m.1, m.2.trans (le_up _ n)⟩

/-- A number in an enclosure that excludes zero is nonzero. -/
theorem hasZero_spec {a : Iv} {x : ℝ} (h : a.Holds x) (z : a.hasZero = false) : x ≠ 0 := by
  rintro rfl
  have l : a.lo ≤ 0 := by exact_mod_cast h.1
  have u : 0 ≤ a.hi := by exact_mod_cast h.2
  simp [hasZero, l, u] at z

/-! ### Roots -/

theorem sqrtLo_le {q : ℚ} (h : 0 ≤ q) (n : ℕ) : (sqrtLo q n : ℝ) ≤ √(q : ℝ) := by
  unfold sqrtLo
  rw [Rat.mkRat_eq_div]
  apply Real.le_sqrt_of_sq_le
  have i := (Flat.isqrt_spec (q * (4 ^ n : ℕ)).floor.toNat).1
  have f0 : 0 ≤ (q * (4 ^ n : ℕ)).floor := Rat.le_floor_iff.2 (by push_cast; positivity)
  have f : (((q * (4 ^ n : ℕ)).floor : ℤ) : ℚ) ≤ q * (4 ^ n : ℕ) := Rat.floor_le _
  have t : (((q * (4 ^ n : ℕ)).floor.toNat : ℕ) : ℚ) = ((q * (4 ^ n : ℕ)).floor : ℤ) := by
    exact_mod_cast congrArg (fun z : ℤ => (z : ℚ)) (Int.toNat_of_nonneg f0)
  have i' : ((Flat.isqrt (q * (4 ^ n : ℕ)).floor.toNat : ℕ) : ℚ) * (Flat.isqrt (q * (4 ^ n : ℕ)).floor.toNat : ℕ) ≤ q * (4 ^ n : ℕ) :=
    le_trans (by exact_mod_cast i) (t.le.trans f)
  have r : ((Flat.isqrt (q * (4 ^ n : ℕ)).floor.toNat : ℕ) : ℝ) * (Flat.isqrt (q * (4 ^ n : ℕ)).floor.toNat : ℕ) ≤ q * 4 ^ n := by
    exact_mod_cast i'
  generalize Flat.isqrt (q * (4 ^ n : ℕ)).floor.toNat = w at r ⊢
  push_cast
  rw [div_pow, div_le_iff₀ (by positivity), ← pow_mul, mul_comm n 2, pow_mul, sq]
  rw [show (2 : ℝ) ^ 2 = 4 by norm_num]
  exact r

theorem sqrtLo_nonneg (q : ℚ) (n : ℕ) : 0 ≤ sqrtLo q n := by
  unfold sqrtLo; rw [Rat.mkRat_eq_div]; positivity

theorem le_sqrtHi (q : ℚ) (n : ℕ) : √(q : ℝ) ≤ sqrtHi q n := by
  unfold sqrtHi
  rw [Rat.mkRat_eq_div]
  rw [Real.sqrt_le_left (by positivity)]
  have i := (Flat.isqrt_spec (q * (4 ^ n : ℕ)).ceil.toNat).2
  have f : q * (4 ^ n : ℕ) ≤ (((q * (4 ^ n : ℕ)).ceil : ℤ) : ℚ) := Rat.le_ceil
  have t : (((q * (4 ^ n : ℕ)).ceil : ℤ) : ℚ) ≤ (((q * (4 ^ n : ℕ)).ceil.toNat : ℕ) : ℚ) := by
    exact_mod_cast Int.self_le_toNat _
  have i' : q * (4 ^ n : ℕ) ≤ ((Flat.isqrt (q * (4 ^ n : ℕ)).ceil.toNat : ℕ) + 1) * ((Flat.isqrt (q * (4 ^ n : ℕ)).ceil.toNat : ℕ) + 1) :=
    (f.trans t).trans (by exact_mod_cast i.le)
  have r : (q : ℝ) * 4 ^ n ≤ ((Flat.isqrt (q * (4 ^ n : ℕ)).ceil.toNat : ℕ) + 1) * ((Flat.isqrt (q * (4 ^ n : ℕ)).ceil.toNat : ℕ) + 1) := by
    exact_mod_cast i'
  generalize Flat.isqrt (q * (4 ^ n : ℕ)).ceil.toNat = w at r ⊢
  push_cast
  rw [div_pow, le_div_iff₀ (by positivity), ← pow_mul, mul_comm n 2, pow_mul, sq (_ + 1 : ℝ)]
  rw [show (2 : ℝ) ^ 2 = 4 by norm_num]
  exact r

theorem sqrtOfSquare_spec {a : Iv} {x : ℝ} (n : ℕ) (h : a.Holds x) (x0 : 0 ≤ x) : (sqrtOfSquare a n).Holds √x := by
  constructor
  · refine (sqrtLo_le (le_max_right _ _) n).trans (Real.sqrt_le_sqrt ?_)
    push_cast; exact max_le h.1 x0
  · refine le_trans (Real.sqrt_le_sqrt ?_) (le_sqrtHi _ n)
    push_cast; exact h.2.trans (le_max_left _ _)

theorem sqrt?_spec {a b : Iv} {x : ℝ} {n : ℕ} (h : a.Holds x) (x0 : 0 ≤ x) (e : a.sqrt? n = some b) : b.Holds √x := by
  unfold sqrt? at e
  split_ifs at e
  obtain rfl := Option.some.inj e
  constructor
  · refine (sqrtLo_le (le_max_right _ _) n).trans (Real.sqrt_le_sqrt ?_)
    push_cast; exact max_le h.1 x0
  · exact le_trans (Real.sqrt_le_sqrt h.2) (le_sqrtHi _ n)

/-- The enclosure of an exact number contains it. -/
theorem ofSurd_spec (n : ℕ) {x : Surd} (hx : x.Real) : (ofSurd x n).Holds x.val := by
  induction x generalizing n with
  | flat x =>
    simp only [ofSurd, Surd.val, Flat.val]
    suffices ∀ (l : List (ℕ × ℚ)) (a : Iv) (v : ℝ), a.Holds v →
        (l.foldl (fun acc (t : ℕ × ℚ) => acc + if t.1 = 1 then ofRat t.2 else
          mul (ofRat t.2) ⟨sqrtLo t.1 (n + lg t.2), sqrtHi t.1 (n + lg t.2)⟩ n) a).Holds (v + termsVal l) by
      simpa using this x.terms (ofRat 0) 0 (by simpa using holds_ofRat 0)
    intro l
    induction l with
    | nil => intro a v h; simpa using h
    | cons t l ih =>
      intro a v h
      rw [List.foldl_cons, termsVal_cons, ← add_assoc]
      refine ih _ _ (holds_add h ?_)
      split_ifs with c
      · rw [c]; simpa using holds_ofRat t.2
      · refine holds_mulTo n (holds_ofRat _) ⟨?_, ?_⟩
        · exact_mod_cast sqrtLo_le (q := (t.1 : ℚ)) (by positivity) _
        · exact_mod_cast le_sqrtHi (t.1 : ℚ) _
  | ext a b r iha ihb ihr =>
    simp only [ofSurd, Surd.val]
    exact holds_add (iha n hx.1) (holds_mulTo n (ihb _ hx.2.1) (sqrtOfSquare_spec _ (ihr _ hx.2.2.1) hx.2.2.2))

/-! ### Arc tangents -/

/-- The first `n` terms of the series `x - x³/3 + x⁵/5 - …` for the arc tangent. -/
noncomputable def series (n : ℕ) (x : ℝ) : ℝ := ∑ k ∈ Finset.range n, (-1) ^ k * x ^ (2 * k + 1) / (2 * k + 1)

theorem series_succ (n : ℕ) (x : ℝ) : series (n + 1) x = series n x + (-1) ^ n * x ^ (2 * n + 1) / (2 * n + 1) :=
  Finset.sum_range_succ _ _

theorem series_deriv (n : ℕ) (x : ℝ) :
    HasDerivAt (fun x => Real.arctan x - series n x) ((-1) ^ n * (x ^ 2) ^ n / (1 + x ^ 2)) x := by
  induction n with
  | zero => simpa [series] using Real.hasDerivAt_arctan x
  | succ n ih =>
    have p : HasDerivAt (fun x : ℝ => (-1) ^ n * x ^ (2 * n + 1) / (2 * n + 1)) ((-1) ^ n * x ^ (2 * n)) x := by
      have h := ((hasDerivAt_pow (2 * n + 1) x).const_mul ((-1 : ℝ) ^ n)).div_const (2 * n + 1 : ℝ)
      refine h.congr_deriv ?_
      have : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
      push_cast; field_simp
    refine ((ih.sub p).congr_of_eventuallyEq (.of_forall fun y => ?_)).congr_deriv ?_
    · simp only [series_succ, Pi.sub_apply]; ring
    · have : (1 + x ^ 2) ≠ 0 := by positivity
      field_simp; ring

/-- The arc tangent minus the first `n` terms of its series has the sign of the next term. -/
theorem series_sign (n : ℕ) {x : ℝ} (h : 0 ≤ x) : 0 ≤ (-1) ^ n * (Real.arctan x - series n x) := by
  have m : MonotoneOn (fun x => (-1 : ℝ) ^ n * (Real.arctan x - series n x)) (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact fun y _ => ((series_deriv n y).const_mul _).continuousAt.continuousWithinAt
    · exact fun y _ => ((series_deriv n y).const_mul _).differentiableAt.differentiableWithinAt
    · intro y _
      rw [((series_deriv n y).const_mul _).deriv]
      have : (-1 : ℝ) ^ n * (-1) ^ n = 1 := by rw [← mul_pow]; simp
      rw [← mul_div_assoc, ← mul_assoc, this]; positivity
  have z : series n 0 = 0 := by simp [series]
  simpa [z] using m Set.self_mem_Ici h h

theorem atanTerms_spec (b : ℕ) {x : ℝ} {x2 : Iv} (h : 0 ≤ x) (h2 : x2.Holds (x ^ 2)) :
    ∀ (n j : ℕ) {p s last : Iv}, p.Holds ((-1) ^ j * x ^ (2 * j + 1)) → s.Holds (series (j + 1) x) →
      last.Holds (series j x) → (atanTerms b x2 n (2 * j + 1) p s last).Holds (Real.arctan x)
  | 0, j, p, s, last, _, hs, hl => by
    have a := series_sign j h
    have c := series_sign (j + 1) h
    simp only [atanTerms, Holds]
    push_cast
    rcases neg_one_pow_eq_or ℝ j with e | e <;> rw [pow_succ, e] at c <;> rw [e] at a
    · exact ⟨(min_le_right _ _).trans (hl.1.trans (by linarith)), le_trans (by linarith [hs.2]) (le_max_left _ _)⟩
    · exact ⟨(min_le_left _ _).trans (hs.1.trans (by linarith)), le_trans (by linarith [hl.2]) (le_max_right _ _)⟩
  | n + 1, j, p, s, last, hp, hs, hl => by
    rw [atanTerms]
    have q : (neg (mul p x2 b)).Holds ((-1) ^ (j + 1) * x ^ (2 * (j + 1) + 1)) := by
      have := holds_neg (holds_mulTo b hp h2)
      convert this using 1; ring
    refine atanTerms_spec b h h2 n (j + 1) q ?_ hs
    rw [series_succ]
    refine holds_add hs ?_
    have k : (0 : ℝ) < 2 * ((j + 1 : ℕ) : ℝ) + 1 := by positivity
    have e : (((2 * j + 1 + 2 : ℕ) : ℚ) : ℝ) = 2 * ((j + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
    constructor
    · refine (down_le _ b).trans ?_
      rw [Rat.cast_div, e]; exact div_le_div_of_nonneg_right q.1 k.le
    · refine le_trans ?_ (le_up _ b)
      rw [Rat.cast_div, e]; exact div_le_div_of_nonneg_right q.2 k.le

theorem atanSmall_spec {x : ℚ} (n : ℕ) (h : 0 ≤ x) : (atanSmall x n).Holds (Real.arctan x) := by
  have h' : (0 : ℝ) ≤ x := by exact_mod_cast h
  refine atanTerms_spec n (x := x) h' ?_ _ 0 ?_ ?_ ?_
  · have := holds_ofRat (x * x); push_cast at this; rwa [sq]
  · simpa using holds_ofRat x
  · simpa [series] using holds_ofRat x
  · simpa [series] using holds_ofRat 0

/-- The enclosure of π contains it, at any number of bits. -/
theorem piTo_spec (n : ℕ) : (piTo n).Holds Real.pi := by
  have a := holds_mulTo n (holds_ofRat 16) (atanSmall_spec (x := 1 / 5) n (by norm_num))
  have b := holds_mulTo n (holds_ofRat 4) (atanSmall_spec (x := 1 / 239) n (by norm_num))
  have m := Real.four_mul_arctan_inv_5_sub_arctan_inv_239
  have c := holds_sub a b
  have e : Real.pi = (16 : ℚ) * Real.arctan (1 / 5 : ℚ) - (4 : ℚ) * Real.arctan (1 / 239 : ℚ) := by
    push_cast; rw [one_div, one_div]; linarith
  rw [e]; exact c

theorem pi_spec : pi.Holds Real.pi := piTo_spec bits

/-- The tangent of half an angle, in terms of the tangent of the angle. -/
theorem arctan_half {x : ℝ} (h : 0 ≤ x) : Real.arctan x = 2 * Real.arctan (x / (1 + √(1 + x ^ 2))) := by
  have s := Real.mul_self_sqrt (show 0 ≤ 1 + x ^ 2 by positivity)
  have s0 := Real.sqrt_nonneg (1 + x ^ 2)
  have lt : x < 1 + √(1 + x ^ 2) := by nlinarith
  have d : 0 < 1 + √(1 + x ^ 2) := by positivity
  rw [Real.two_mul_arctan (lt_of_lt_of_le (by norm_num : (-1 : ℝ) < 0) (by positivity)) ((div_lt_one d).2 lt)]
  congr 1
  have e : 1 - (x / (1 + √(1 + x ^ 2))) ^ 2 = 2 / (1 + √(1 + x ^ 2)) := by
    field_simp; nlinarith
  rw [e]; field_simp

theorem half_mono {x y : ℝ} (h : 0 ≤ x) (k : x ≤ y) : x / (1 + √(1 + x ^ 2)) ≤ y / (1 + √(1 + y ^ 2)) := by
  have a := arctan_half h
  have b := arctan_half (h.trans k)
  have := Real.arctan_strictMono.monotone k
  exact Real.arctan_strictMono.le_iff_le.1 (by linarith)

theorem atan_spec {x : ℚ} (n : ℕ) (h : 0 ≤ x) : (atan x n).Holds (Real.arctan x) := by
  let H : ℝ → ℝ := fun x => x / (1 + √(1 + x ^ 2))
  have lo : ∀ {q : ℚ} {y : ℝ}, 0 ≤ q → (q : ℝ) ≤ y → 0 ≤ down (q / (1 + sqrtHi (1 + q * q) n)) n ∧
      (down (q / (1 + sqrtHi (1 + q * q) n)) n : ℝ) ≤ H y := by
    intro q y q0 qy
    have q0' : (0 : ℝ) ≤ q := by exact_mod_cast q0
    have s := le_sqrtHi (1 + q * q) n
    have s1 : (0 : ℝ) ≤ sqrtHi (1 + q * q) n := (Real.sqrt_nonneg _).trans s
    have s2 : 0 ≤ sqrtHi (1 + q * q) n := by exact_mod_cast s1
    refine ⟨down_nonneg (by positivity) n, (down_le _ n).trans (le_trans ?_ (half_mono q0' qy))⟩
    push_cast at s ⊢
    rw [sq]; gcongr
  have hi : ∀ {q : ℚ} {y : ℝ}, 0 ≤ y → y ≤ (q : ℝ) → H y ≤ (up (q / (1 + sqrtLo (1 + q * q) n)) n : ℝ) := by
    intro q y y0 yq
    have q0 : (0 : ℝ) ≤ q := y0.trans yq
    have s := sqrtLo_le (q := 1 + q * q) (add_nonneg zero_le_one (mul_self_nonneg q)) n
    have s1 : (0 : ℝ) ≤ sqrtLo (1 + q * q) n := by exact_mod_cast sqrtLo_nonneg _ n
    refine (half_mono y0 yq).trans (le_trans ?_ (le_up _ n))
    push_cast at s ⊢
    rw [sq]; gcongr
  have x0 : (0 : ℝ) ≤ x := by exact_mod_cast h
  have H0 : ∀ {y : ℝ}, 0 ≤ y → 0 ≤ H y := fun h => div_nonneg h (by positivity)
  have l1 := lo h le_rfl
  have l2 := lo l1.1 l1.2
  have u1 := hi x0 le_rfl
  have u2 := hi (H0 x0) u1
  have u0 := fun {q : ℚ} (k : H (H x) ≤ q) => (H0 (H0 x0)).trans k
  have e : Real.arctan x = 4 * Real.arctan (H (H x)) := by
    rw [arctan_half x0, arctan_half (H0 x0)]; ring
  have a := atanSmall_spec n l2.1
  have b := atanSmall_spec n (by exact_mod_cast u0 u2)
  rw [e]
  unfold atan
  constructor
  · have := a.1.trans (Real.arctan_strictMono.monotone l2.2); push_cast; linarith
  · have := (Real.arctan_strictMono.monotone u2).trans b.2; push_cast; linarith

theorem arccos_arctan {x : ℝ} (h : 0 ≤ x) (h1 : x ≤ 1) : Real.arccos x = 2 * Real.arctan √((1 - x) / (1 + x)) := by
  have t : √((1 - x) / (1 + x)) ^ 2 = (1 - x) / (1 + x) := Real.sq_sqrt (div_nonneg (by linarith) (by linarith))
  have c : Real.cos (2 * Real.arctan √((1 - x) / (1 + x))) = x := by
    rw [Real.cos_two_mul, Real.cos_sq_arctan, t]; field_simp; ring
  have p := Real.arctan_nonneg.2 (Real.sqrt_nonneg ((1 - x) / (1 + x)))
  have q := Real.arctan_lt_pi_div_two √((1 - x) / (1 + x))
  rw [← Real.arccos_cos (x := 2 * Real.arctan √((1 - x) / (1 + x))) (by linarith) (by linarith), c]

theorem acos_spec {a : Iv} {x : ℝ} (n : ℕ) (h : a.Holds x) (h0 : 0 ≤ x) (h1 : x ≤ 1) : (acos a n).Holds (Real.arccos x) := by
  have t1 : ∀ {y : ℝ}, 0 ≤ y → √((1 - y) / (1 + y)) ≤ 1 := fun h =>
    Real.sqrt_le_one.2 ((div_le_one (by linarith)).2 (by linarith))
  constructor
  · have q0 : (0 : ℝ) ≤ (min a.hi 1 : ℚ) := by push_cast; exact le_min (h0.trans h.2) zero_le_one
    have q1 : ((min a.hi 1 : ℚ) : ℝ) ≤ 1 := by push_cast; exact min_le_right _ _
    have xq : x ≤ (min a.hi 1 : ℚ) := by push_cast; exact le_min h.2 h1
    refine le_trans ?_ (Real.arccos_le_arccos xq)
    rw [arccos_arctan q0 q1]
    simp only [acos]
    generalize min a.hi 1 = q at q0 q1
    have q0' : 0 ≤ q := by exact_mod_cast q0
    have q1' : q ≤ 1 := by exact_mod_cast q1
    have s := sqrtLo_le (q := (1 - q) / (1 + q)) (div_nonneg (by linarith) (by linarith)) n
    have s0 := sqrtLo_nonneg ((1 - q) / (1 + q)) n
    have b := (atan_spec n (x := min (sqrtLo ((1 - q) / (1 + q)) n) 1) (le_min s0 zero_le_one)).1
    have m : ((min (sqrtLo ((1 - q) / (1 + q)) n) 1 : ℚ) : ℝ) ≤ √((1 - q) / (1 + q)) := by
      push_cast at s ⊢; exact (min_le_left _ _).trans s
    have := b.trans (Real.arctan_strictMono.monotone m)
    simp only [ite_true]; push_cast at this ⊢; linarith
  · have q0 : (0 : ℝ) ≤ (max a.lo 0 : ℚ) := by push_cast; exact le_max_right _ _
    have xq : ((max a.lo 0 : ℚ) : ℝ) ≤ x := by push_cast; exact max_le h.1 h0
    refine le_trans (Real.arccos_le_arccos xq) ?_
    rw [arccos_arctan q0 (xq.trans h1)]
    simp only [acos]
    generalize max a.lo 0 = q at q0 xq
    have s := le_sqrtHi ((1 - q) / (1 + q)) n
    have s0 : (0 : ℚ) ≤ sqrtHi ((1 - q) / (1 + q)) n := by exact_mod_cast (Real.sqrt_nonneg _).trans s
    have b := (atan_spec n (x := min (sqrtHi ((1 - q) / (1 + q)) n) 1) (le_min s0 zero_le_one)).2
    have m : √((1 - q) / (1 + q)) ≤ ((min (sqrtHi ((1 - q) / (1 + q)) n) 1 : ℚ) : ℝ) := by
      push_cast at s ⊢; exact le_min s (t1 q0)
    have := (Real.arctan_strictMono.monotone m).trans b
    simp only [Bool.false_eq_true, ite_false]; push_cast at this ⊢; linarith

/-! ### The inverse hyperbolic tangent and cosine -/

/-- The first `n` terms of the series for the inverse hyperbolic tangent. -/
noncomputable def rising (n : ℕ) (x : ℝ) : ℝ := ∑ i ∈ Finset.range n, x ^ (2 * i + 1) / (2 * i + 1)

theorem artanh_log {x : ℝ} (h : 0 ≤ x) (h1 : x < 1) : Real.artanh x = 1 / 2 * Real.log ((1 + x) / (1 - x)) :=
  Real.artanh_eq_half_log ⟨by linarith, h1.le⟩

theorem atanhTerms_spec (b : ℕ) {x : ℝ} {x2 : Iv} (h : 0 ≤ x) (h2 : x2.Holds (x ^ 2)) (lt : x2.hi < 1) :
    ∀ (n j : ℕ) {p s : Iv}, p.Holds (x ^ (2 * j + 1)) → s.Holds (rising j x) →
      (atanhTerms b x2 n (2 * j + 1) p s).Holds (Real.artanh x)
  | 0, j, p, s, hp, hs => by
    have lt' : (x2.hi : ℝ) < 1 := by exact_mod_cast lt
    have x1 : x < 1 := by nlinarith [h2.2]
    rw [artanh_log h x1]
    refine ⟨hs.1.trans (Real.sum_range_le_log_div h x1 j), (Real.log_div_le_sum_range_add h x1 j).trans ?_⟩
    simp only [atanhTerms]; push_cast
    refine add_le_add hs.2 (div_le_div₀ ?_ hp.2 (by linarith) (by linarith [h2.2]))
    exact (by positivity : (0 : ℝ) ≤ x ^ (2 * j + 1)).trans hp.2
  | n + 1, j, p, s, hp, hs => by
    rw [atanhTerms]
    refine atanhTerms_spec b h h2 lt n (j + 1) (p := mul p x2 b) ?_ ?_
    · have := holds_mulTo b hp h2
      convert this using 1; ring
    · rw [rising, Finset.sum_range_succ]
      have k : (0 : ℝ) < 2 * (j : ℝ) + 1 := by positivity
      refine holds_add hs ⟨(down_le _ b).trans ?_, le_trans ?_ (le_up _ b)⟩ <;> push_cast
      · exact div_le_div_of_nonneg_right hp.1 k.le
      · exact div_le_div_of_nonneg_right hp.2 k.le

theorem atanhSmall_spec {x : ℚ} (n : ℕ) (h : 0 ≤ x) (h1 : x < 1) : (atanhSmall x n).Holds (Real.artanh x) := by
  have h' : (0 : ℝ) ≤ x := by exact_mod_cast h
  refine atanhTerms_spec n (x := x) h' ?_ (by change x * x < 1; nlinarith) _ 0 ?_ ?_
  · have := holds_ofRat (x * x); push_cast at this; rwa [sq]
  · simpa using holds_ofRat x
  · simpa [rising] using holds_ofRat 0

/-- The hyperbolic tangent of half a hyperbolic angle, in terms of the hyperbolic tangent of the angle. -/
noncomputable def halved (x : ℝ) : ℝ := x / (1 + √(1 - x ^ 2))

theorem halved_spec {x : ℝ} (h : 0 ≤ x) (h1 : x < 1) :
    0 ≤ halved x ∧ halved x ≤ x ∧ Real.artanh x = 2 * Real.artanh (halved x) := by
  have s := Real.mul_self_sqrt (show 0 ≤ 1 - x ^ 2 by nlinarith)
  have s0 := Real.sqrt_nonneg (1 - x ^ 2)
  have l : halved x ≤ x := div_le_self h (by linarith)
  have p : 0 ≤ halved x := div_nonneg h (by linarith)
  refine ⟨p, l, ?_⟩
  rw [artanh_log h h1, artanh_log p (l.trans_lt h1)]
  have e : (1 + x) / (1 - x) = ((1 + halved x) / (1 - halved x)) ^ 2 := by
    unfold halved
    generalize √(1 - x ^ 2) = r at s s0
    have d : 1 - x ≠ 0 := by linarith
    have d1 : 1 + r ≠ 0 := by linarith
    have d2 : 1 + r - x ≠ 0 := by linarith
    have : (1 + x / (1 + r)) / (1 - x / (1 + r)) = (1 + r + x) / (1 + r - x) := by field_simp
    rw [this, div_pow, div_eq_div_iff d (pow_ne_zero 2 d2)]
    linear_combination (2 * x) * s
  rw [e, Real.log_pow]; push_cast; ring

theorem halved_mono {x y : ℝ} (h : 0 ≤ x) (k : x ≤ y) : halved x ≤ halved y := by
  unfold halved
  have : √(1 - y ^ 2) ≤ √(1 - x ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
  have := Real.sqrt_nonneg (1 - y ^ 2)
  exact div_le_div₀ (h.trans k) k (by linarith) (by linarith)

theorem atanh_spec (n : ℕ) : ∀ (k : ℕ) {lo hi : ℚ} {x : ℝ}, 0 ≤ lo → (lo : ℝ) ≤ x → x ≤ hi → hi < 1 →
    (atanh n k lo hi).Holds (Real.artanh x) := by
  have small : ∀ {lo hi : ℚ} {x : ℝ}, 0 ≤ lo → (lo : ℝ) ≤ x → x ≤ hi → hi < 1 →
      Iv.Holds ⟨(atanhSmall lo n).lo, (atanhSmall hi n).hi⟩ (Real.artanh x) := by
    intro lo hi x l0 l h h1
    have l0' : (0 : ℝ) ≤ lo := by exact_mod_cast l0
    have h1' : (hi : ℝ) < 1 := by exact_mod_cast h1
    have lh : lo ≤ hi := by exact_mod_cast l.trans h
    exact ⟨(atanhSmall_spec n l0 (lh.trans_lt h1)).1.trans (Real.artanh_le_artanh (by linarith) (h.trans_lt h1') l),
      (Real.artanh_le_artanh (by linarith) h1' h).trans (atanhSmall_spec n (l0.trans lh) h1).2⟩
  intro k
  induction k with
  | zero => exact small
  | succ k ih =>
    intro lo hi x l0 l h h1
    rw [atanh]
    split
    · exact small l0 l h h1
    have l0' : (0 : ℝ) ≤ lo := by exact_mod_cast l0
    have h1' : (hi : ℝ) < 1 := by exact_mod_cast h1
    have x0 := l0'.trans l
    obtain ⟨p, q, e⟩ := halved_spec x0 (h.trans_lt h1')
    have r0 : 0 ≤ lo / (1 + sqrtHi (1 - lo * lo) n) := by
      have : (0 : ℝ) ≤ sqrtHi (1 - lo * lo) n := (Real.sqrt_nonneg _).trans (le_sqrtHi _ n)
      have : 0 ≤ sqrtHi (1 - lo * lo) n := by exact_mod_cast this
      positivity
    have m := ih (x := halved x) (hi := min hi (up (hi / (1 + sqrtLo (1 - hi * hi) n)) n)) (down_nonneg r0 n) ?_ ?_ ((min_le_left hi _).trans_lt h1)
    · rw [e]; constructor
      · have := m.1; push_cast; linarith
      · have := m.2; push_cast at this ⊢; linarith
    · refine (down_le _ n).trans (le_trans ?_ (halved_mono l0' l))
      have s := le_sqrtHi (1 - lo * lo) n
      unfold halved
      push_cast at s ⊢
      rw [sq]; gcongr
    · push_cast
      refine le_min (q.trans h) (le_trans (halved_mono x0 h) (le_trans ?_ (le_up _ n)))
      have hh : 0 ≤ hi := by exact_mod_cast x0.trans h
      have s := sqrtLo_le (q := 1 - hi * hi) (by nlinarith) n
      have s1 : (0 : ℝ) ≤ sqrtLo (1 - hi * hi) n := by exact_mod_cast sqrtLo_nonneg _ n
      have hh' : (0 : ℝ) ≤ hi := by exact_mod_cast hh
      unfold halved
      push_cast at s ⊢
      rw [sq]; gcongr

theorem arcosh_artanh {x : ℝ} (h : 1 ≤ x) : √((x - 1) / (x + 1)) < 1 ∧ Real.arcosh x = 2 * Real.artanh √((x - 1) / (x + 1)) := by
  have q0 : 0 ≤ (x - 1) / (x + 1) := div_nonneg (by linarith) (by linarith)
  have q1 : (x - 1) / (x + 1) < 1 := (div_lt_one (by linarith)).2 (by linarith)
  have t1 : √((x - 1) / (x + 1)) < 1 := by rw [Real.sqrt_lt' one_pos]; simpa using q1
  refine ⟨t1, ?_⟩
  have t0 := Real.sqrt_nonneg ((x - 1) / (x + 1))
  have t2 := Real.sq_sqrt q0
  generalize √((x - 1) / (x + 1)) = t at t0 t1 t2
  have m : t ∈ Set.Ioo (-1) 1 := ⟨by linarith, t1⟩
  rw [← Real.arcosh_cosh (x := 2 * Real.artanh t) (by have := Real.artanh_nonneg t0; linarith)]
  congr 1
  have d : 0 < 1 - t ^ 2 := by nlinarith
  have r := Real.sq_sqrt d.le
  rw [Real.cosh_two_mul, Real.cosh_artanh m, Real.sinh_artanh m, div_pow, div_pow, r, t2]
  have : 1 - (x - 1) / (x + 1) ≠ 0 := by rw [← t2]; exact d.ne'
  have : x + 1 ≠ 0 := by linarith
  field_simp; ring

/-- The enclosure of an inverse hyperbolic cosine contains it, at any number of bits. -/
theorem acosh_spec {a : Iv} {x : ℝ} (n : ℕ) (h : a.Holds x) (h1 : 1 ≤ x) : (acosh a n).Holds (Real.arcosh x) := by
  have mono : ∀ {y z : ℝ}, 1 ≤ y → y ≤ z → √((y - 1) / (y + 1)) ≤ √((z - 1) / (z + 1)) := fun p q =>
    Real.sqrt_le_sqrt (by rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith)
  have nn : ∀ q : ℚ, 0 ≤ (max q 1 - 1) / (max q 1 + 1) := fun q => by
    have := le_max_right q 1; exact div_nonneg (by linarith) (by linarith)
  obtain ⟨t1, e⟩ := arcosh_artanh h1
  unfold acosh
  simp only
  split
  · refine ⟨by simpa using Real.arcosh_nonneg h1, ?_⟩
    have c := Real.cosh_arcosh h1
    have s := Real.self_le_sinh_iff.2 (Real.arcosh_nonneg h1)
    have := Real.sinh_lt_cosh (Real.arcosh x)
    push_cast; exact le_max_of_le_left (by linarith [h.2])
  · rename_i hi
    have m := atanh_spec n n (x := √((x - 1) / (x + 1))) (sqrtLo_nonneg ((max a.lo 1 - 1) / (max a.lo 1 + 1)) n) ?_ ?_ (not_le.1 hi)
    · rw [e]; constructor
      · have := m.1; push_cast; linarith
      · have := m.2; push_cast; linarith
    · refine (sqrtLo_le (nn _) n).trans ?_
      push_cast; exact mono (le_max_right _ _) (max_le h.1 h1)
    · refine le_trans ?_ (le_sqrtHi _ n)
      push_cast; exact mono h1 (le_max_of_le_left h.2)

end LeanKernel.Iv
