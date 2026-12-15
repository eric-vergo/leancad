/-
The enclosures hold the numbers they are of: sums, products, roots, exact numbers, π, arc tangents and arc cosines.
-/
import LeanKernel.Interval
import Proofs.Nested
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.Real.Pi.Bounds

namespace LeanKernel.Iv

/-- The number is in the enclosure. -/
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
  change ((a.lo + b.lo : ℚ) : ℝ) ≤ _ ∧ _ ≤ ((a.hi + b.hi : ℚ) : ℝ)
  push_cast; exact ⟨add_le_add h.1 k.1, add_le_add h.2 k.2⟩

theorem holds_neg {a : Iv} {x : ℝ} (h : a.Holds x) : (-a).Holds (-x) := by
  change ((-a.hi : ℚ) : ℝ) ≤ _ ∧ _ ≤ ((-a.lo : ℚ) : ℝ)
  push_cast; exact ⟨neg_le_neg h.2, neg_le_neg h.1⟩

theorem holds_sub {a b : Iv} {x y : ℝ} (h : a.Holds x) (k : b.Holds y) : (a - b).Holds (x - y) := by
  rw [sub_eq_add_neg]; exact holds_add h (holds_neg k)

/-- A product of two numbers, each between two, is between the least and the most of the four products of those. -/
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
  change ((min (min (a.lo * b.lo) (a.lo * b.hi)) (min (a.hi * b.lo) (a.hi * b.hi)) : ℚ) : ℝ) ≤ _ ∧
    _ ≤ ((max (max (a.lo * b.lo) (a.lo * b.hi)) (max (a.hi * b.lo) (a.hi * b.hi)) : ℚ) : ℝ)
  push_cast
  exact corner h.1 h.2 k.1 k.2 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)

theorem holds_mulTo {a b : Iv} {x y : ℝ} (n : ℕ) (h : a.Holds x) (k : b.Holds y) : (mul a b n).Holds (x * y) := by
  have m : (times a b).Holds (x * y) := holds_mul h k
  exact ⟨(down_le _ n).trans m.1, m.2.trans (le_up _ n)⟩

/-- An enclosure with no zero in it is of no zero. -/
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

/-- **The enclosure of an exact number holds it.** -/
theorem ofSurd_spec (n : ℕ) {x : Surd} (hx : x.Real) : (ofSurd x n).Holds x.val := by
  induction x with
  | flat x =>
    simp only [ofSurd, Surd.val, Flat.val]
    suffices ∀ (l : List (ℕ × ℚ)) (a : Iv) (v : ℝ), a.Holds v →
        (l.foldl (fun acc (t : ℕ × ℚ) => acc + if t.1 = 1 then ofRat t.2 else
          mul (ofRat t.2) ⟨sqrtLo t.1 n, sqrtHi t.1 n⟩ n) a).Holds (v + termsVal l) by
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
        · exact_mod_cast sqrtLo_le (q := (t.1 : ℚ)) (by positivity) n
        · exact_mod_cast le_sqrtHi (t.1 : ℚ) n
  | ext a b r iha ihb ihr =>
    simp only [ofSurd, Surd.val]
    exact holds_add (iha hx.1) (holds_mulTo n (ihb hx.2.1) (sqrtOfSquare_spec n (ihr hx.2.2.1) hx.2.2.2))

/-! ### Arc tangents -/

/-- `x - x³/3 + x⁵/5 - …`, `n` terms. -/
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

/-- The arc tangent less `n` terms has the sign of the next. -/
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

/-- **The enclosure of π holds it,** to any number of bits. -/
theorem piTo_spec (n : ℕ) : (piTo n).Holds Real.pi := by
  have a := holds_mulTo n (holds_ofRat 16) (atanSmall_spec (x := 1 / 5) n (by norm_num))
  have b := holds_mulTo n (holds_ofRat 4) (atanSmall_spec (x := 1 / 239) n (by norm_num))
  have m := Real.four_mul_arctan_inv_5_sub_arctan_inv_239
  have c := holds_sub a b
  have e : Real.pi = (16 : ℚ) * Real.arctan (1 / 5 : ℚ) - (4 : ℚ) * Real.arctan (1 / 239 : ℚ) := by
    push_cast; rw [one_div, one_div]; linarith
  rw [e]; exact c

theorem pi_spec : pi.Holds Real.pi := piTo_spec bits

/-- Half the angle, by its tangent. -/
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

end LeanKernel.Iv
