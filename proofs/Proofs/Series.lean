import LeanKernel.Integral
import Proofs.Enclose
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.RingTheory.PowerSeries.Derivative

/-!
# Power series enclosures

In this file we define enclosures in integer multiples of $2^{-b}$, and we prove that the kernel's series of them
contain the coefficients of a function's power series.

## Main definitions

* `LeanKernel.Fix.Holds b a x`: the number `x` lies between the two endpoints of `a`.
* `LeanKernel.taylor f x`: the power series of `f` about `x`.
* `LeanKernel.stepped f x h`: the power series rescaled to steps of `h`.
* `LeanKernel.Series.Holds`: each coefficient of a power series lies in the corresponding enclosure.

## Main statements

* `LeanKernel.taylor_mul`: the power series of a product is the product of the power series.
* `LeanKernel.Series.mul_spec`, `LeanKernel.Series.div_spec`, `LeanKernel.Series.sqrt_spec`: products, quotients and
  square roots of series contain those of the power series.

## Tags

power series, Taylor series, fixed point, interval enclosure
-/

namespace LeanKernel

namespace Fix

/-- `a.Holds b x` holds when `x` lies between the two endpoints of `a`. -/
def Holds (b : ℕ) (a : Fix) (x : ℝ) : Prop := (a.lo : ℝ) ≤ x * 2 ^ b ∧ x * 2 ^ b ≤ a.hi

variable {b : ℕ} {u v : Fix} {x y : ℝ}

theorem two_pos (b : ℕ) : (0 : ℝ) < 2 ^ b := by positivity

theorem holds_ofIv {a : Iv} (h : a.Holds x) : (ofIv b a).Holds b x := by
  have p := two_pos b
  constructor
  · have : ((ofIv b a).lo : ℚ) ≤ a.lo * (2 ^ b : ℕ) := Rat.floor_le _
    have : ((ofIv b a).lo : ℝ) ≤ a.lo * 2 ^ b := by exact_mod_cast this
    nlinarith [h.1]
  · have : a.hi * (2 ^ b : ℕ) ≤ ((ofIv b a).hi : ℚ) := Rat.le_ceil
    have : (a.hi : ℝ) * 2 ^ b ≤ (ofIv b a).hi := by exact_mod_cast this
    nlinarith [h.2]

theorem holds_ofRat (q : ℚ) : (ofRat b q).Holds b q := holds_ofIv (Iv.holds_ofRat q)

theorem holds_toIv (h : u.Holds b x) : (toIv b u).Holds x := by
  have p := two_pos b
  simp only [toIv, Iv.Holds, Iv.mkRat_real]
  exact ⟨(div_le_iff₀ p).2 h.1, (le_div_iff₀ p).2 h.2⟩

theorem holds_add (h : u.Holds b x) (k : v.Holds b y) : (u + v).Holds b (x + y) := by
  change ((u.lo + v.lo : ℤ) : ℝ) ≤ _ ∧ _ ≤ ((u.hi + v.hi : ℤ) : ℝ)
  push_cast; constructor <;> nlinarith [h.1, h.2, k.1, k.2]

theorem holds_sub (h : u.Holds b x) (k : v.Holds b y) : (u - v).Holds b (x - y) := by
  change ((u.lo - v.hi : ℤ) : ℝ) ≤ _ ∧ _ ≤ ((u.hi - v.lo : ℤ) : ℝ)
  push_cast; constructor <;> nlinarith [h.1, h.2, k.1, k.2]

theorem holds_zero : (⟨0, 0⟩ : Fix).Holds b 0 := by simp [Holds]

theorem shift_le (z : ℤ) (b : ℕ) : ((z >>> b : ℤ) : ℝ) * 2 ^ b ≤ z := by
  rw [Int.shiftRight_eq_div_pow]
  exact_mod_cast Int.ediv_mul_le z (by positivity)

theorem le_up (z : ℤ) (b : ℕ) : (z : ℝ) ≤ up z b * 2 ^ b := by
  have := shift_le (-z) b
  simp only [up]; push_cast at this ⊢; linarith

theorem holds_mul (h : u.Holds b x) (k : v.Holds b y) : (mul b u v).Holds b (x * y) := by
  have p := two_pos b
  have c := Iv.corner (lo := ((min (min (u.lo * v.lo) (u.lo * v.hi)) (min (u.hi * v.lo) (u.hi * v.hi)) : ℤ) : ℝ))
    (hi := ((max (max (u.lo * v.lo) (u.lo * v.hi)) (max (u.hi * v.lo) (u.hi * v.hi)) : ℤ) : ℝ)) h.1 h.2 k.1 k.2
    (by exact_mod_cast (min_le_left _ _).trans (min_le_left _ _)) (by exact_mod_cast (min_le_left _ _).trans (min_le_right _ _))
    (by exact_mod_cast (min_le_right _ _).trans (min_le_left _ _)) (by exact_mod_cast (min_le_right _ _).trans (min_le_right _ _))
    (by exact_mod_cast (le_max_left _ _).trans (le_max_left _ _)) (by exact_mod_cast (le_max_right _ _).trans (le_max_left _ _))
    (by exact_mod_cast (le_max_left _ _).trans (le_max_right _ _)) (by exact_mod_cast (le_max_right _ _).trans (le_max_right _ _))
  have e : x * 2 ^ b * (y * 2 ^ b) = x * y * 2 ^ b * 2 ^ b := by ring
  rw [e] at c
  constructor
  · exact le_of_mul_le_mul_right ((shift_le _ b).trans c.1) p
  · exact le_of_mul_le_mul_right (c.2.trans (le_up _ b)) p

theorem holds_inv (h : u.Holds b x) (l : 0 < u.lo) : (inv b u).Holds b x⁻¹ := by
  have p := two_pos b
  have l' : (0 : ℝ) < u.lo := by exact_mod_cast l
  have x0 : 0 < x * 2 ^ b := l'.trans_le h.1
  have xp : 0 < x := pos_of_mul_pos_left x0 p.le
  have hp : (0 : ℝ) < u.hi := x0.trans_le h.2
  have hz : (0 : ℤ) < u.hi := by exact_mod_cast hp
  have e : x⁻¹ * 2 ^ b * (x * 2 ^ b) = 2 ^ (2 * b) := by rw [two_mul, pow_add]; field_simp
  have q : 0 < x⁻¹ * 2 ^ b := by positivity
  constructor
  · have : ((2 ^ (2 * b) / u.hi : ℤ) : ℝ) * u.hi ≤ 2 ^ (2 * b) := by exact_mod_cast Int.ediv_mul_le _ hz.ne'
    change ((2 ^ (2 * b) / u.hi : ℤ) : ℝ) ≤ _
    rw [← e] at this
    refine le_of_mul_le_mul_right (this.trans ?_) hp
    exact mul_le_mul_of_nonneg_left h.2 q.le
  · have : ((-(2 ^ (2 * b)) / u.lo : ℤ) : ℝ) * u.lo ≤ -2 ^ (2 * b) := by exact_mod_cast Int.ediv_mul_le _ l.ne'
    change _ ≤ ((-(-(2 ^ (2 * b)) / u.lo) : ℤ) : ℝ)
    rw [← e] at this
    refine le_of_mul_le_mul_right ?_ l'
    have := mul_le_mul_of_nonneg_left h.1 q.le
    push_cast at *; linarith

theorem isqrt_le (n : ℕ) : (Flat.isqrt n : ℝ) ≤ √n :=
  Real.le_sqrt_of_sq_le (by rw [sq]; exact_mod_cast (Flat.isqrt_spec n).1)

theorem le_isqrt (n : ℕ) : √(n : ℝ) ≤ Flat.isqrt n + 1 :=
  Real.sqrt_le_iff.2 ⟨by positivity, by rw [sq]; exact_mod_cast (Flat.isqrt_spec n).2.le⟩

/-- The square root of an enclosure of `x` encloses `√x`. This holds also for a negative number, which has no square
root. -/
theorem holds_sqrt (h : u.Holds b x) : (sqrt b u).Holds b √x := by
  have p := two_pos b
  rcases lt_or_ge x 0 with x0 | x0
  · have l : u.lo.toNat = 0 := by
      have : (u.lo : ℝ) < 0 := h.1.trans_lt (mul_neg_of_neg_of_pos x0 p)
      have : u.lo < 0 := by exact_mod_cast this
      omega
    rw [Real.sqrt_eq_zero_of_nonpos x0.le, Holds, zero_mul]
    have e := isqrt_le 0
    constructor
    · simpa [sqrt, l] using e
    · change (0 : ℝ) ≤ ((Flat.isqrt (u.hi.toNat <<< b) + 1 : ℤ) : ℝ)
      positivity
  have e : √x * 2 ^ b = √(x * 2 ^ b * 2 ^ b) := by
    rw [mul_assoc, Real.sqrt_mul x0, Real.sqrt_mul_self p.le]
  rw [Holds, e]
  constructor
  · refine (by exact_mod_cast isqrt_le _ : ((sqrt b u).lo : ℝ) ≤ √((u.lo.toNat <<< b : ℕ) : ℝ)).trans (Real.sqrt_le_sqrt ?_)
    rw [Nat.shiftLeft_eq]; push_cast
    refine mul_le_mul_of_nonneg_right ?_ p.le
    rw [show ((u.lo.toNat : ℕ) : ℝ) = max (u.lo : ℝ) 0 by exact_mod_cast Int.toNat_eq_max u.lo]
    exact max_le h.1 (by positivity)
  · refine (Real.sqrt_le_sqrt ?_).trans (by exact_mod_cast le_isqrt (u.hi.toNat <<< b) : _ ≤ ((sqrt b u).hi : ℝ))
    rw [Nat.shiftLeft_eq]; push_cast
    refine mul_le_mul_of_nonneg_right (h.2.trans ?_) p.le
    exact_mod_cast Int.self_le_toNat u.hi

theorem pos_of_holds (h : u.Holds b x) (l : 0 < u.lo) : 0 < x :=
  pos_of_mul_pos_left ((by exact_mod_cast l : (0 : ℝ) < u.lo).trans_le h.1) (two_pos b).le

end Fix

/-! ### The power series of a function -/

open PowerSeries

/-- A function's power series about a point. -/
noncomputable def taylor (f : ℝ → ℝ) (x : ℝ) : ℝ⟦X⟧ := .mk fun k => iteratedDeriv k f x / k.factorial

theorem taylor_deriv (f : ℝ → ℝ) (x : ℝ) : taylor (deriv f) x = PowerSeries.derivative (taylor f x) := by
  ext k
  rw [coeff_derivative, taylor, taylor, coeff_mk, coeff_mk, iteratedDeriv_succ', Nat.factorial_succ]
  push_cast; field_simp

theorem taylor_congr {f g : ℝ → ℝ} {x : ℝ} (h : f =ᶠ[nhds x] g) : taylor f x = taylor g x := by
  ext k; simp only [taylor, coeff_mk, h.iteratedDeriv_eq k]

theorem taylor_add {f g : ℝ → ℝ} {x : ℝ} (hf : AnalyticAt ℝ f x) (hg : AnalyticAt ℝ g x) :
    taylor (fun t => f t + g t) x = taylor f x + taylor g x := by
  ext k
  simp only [taylor, coeff_mk, map_add]
  rw [show (fun t => f t + g t) = f + g from rfl, iteratedDeriv_add hf.contDiffAt hg.contDiffAt, add_div]

theorem coeff_taylor_zero (f : ℝ → ℝ) (x : ℝ) : coeff 0 (taylor f x) = f x := by simp [taylor]

/-- The power series of a product is the product of the power series. -/
theorem taylor_mul {f g : ℝ → ℝ} {x : ℝ} (hf : AnalyticAt ℝ f x) (hg : AnalyticAt ℝ g x) :
    taylor (fun t => f t * g t) x = taylor f x * taylor g x := by
  ext k
  induction k generalizing f g with
  | zero => rw [coeff_taylor_zero]; simp [coeff_mul, coeff_taylor_zero, -coeff_zero_eq_constantCoeff]
  | succ k ih =>
    have d : deriv (fun t => f t * g t) =ᶠ[nhds x] fun t => deriv f t * g t + f t * deriv g t := by
      filter_upwards [hf.eventually_analyticAt, hg.eventually_analyticAt] with t h1 h2
      exact deriv_fun_mul h1.differentiableAt h2.differentiableAt
    have e : coeff k (PowerSeries.derivative (taylor (fun t => f t * g t) x)) = coeff k (PowerSeries.derivative (taylor f x * taylor g x)) := by
      rw [← taylor_deriv, taylor_congr d, taylor_add (f := fun t => deriv f t * g t) (g := fun t => f t * deriv g t) (hf.deriv.mul hg) (hf.mul hg.deriv), map_add, ih hf.deriv hg, ih hf hg.deriv,
        ← map_add, taylor_deriv, taylor_deriv, Derivation.leibniz]
      simp only [smul_eq_mul]; congr 1; ring
    rw [coeff_derivative, coeff_derivative] at e
    exact mul_right_cancel₀ (by positivity) e

theorem taylor_const (c x : ℝ) : taylor (fun _ => c) x = C c := by
  ext k
  simp only [taylor, coeff_mk, coeff_C, iteratedDeriv_const]
  split <;> simp_all

theorem taylor_id (x : ℝ) : taylor (fun t => t) x = C x + X := by
  ext k
  match k with
  | 0 => simp [taylor]
  | 1 => simp [taylor, coeff_C, iteratedDeriv_one]
  | k + 2 =>
    have : deriv (deriv fun t : ℝ => t) = fun _ => 0 := by funext t; simp
    simp only [taylor, coeff_mk, map_add, coeff_C, coeff_X]
    rw [iteratedDeriv_succ', iteratedDeriv_succ', this]; simp [iteratedDeriv_const]

/-- The power series rescaled to steps of `h`. -/
noncomputable def stepped (f : ℝ → ℝ) (x h : ℝ) : ℝ⟦X⟧ := rescale h (taylor f x)

theorem stepped_mul {f g : ℝ → ℝ} {x : ℝ} (h : ℝ) (hf : AnalyticAt ℝ f x) (hg : AnalyticAt ℝ g x) :
    stepped (fun t => f t * g t) x h = stepped f x h * stepped g x h := by
  rw [stepped, taylor_mul hf hg, map_mul]; rfl

theorem coeff_stepped_zero (f : ℝ → ℝ) (x h : ℝ) : coeff 0 (stepped f x h) = f x := by
  rw [stepped, coeff_rescale, coeff_taylor_zero]; simp

/-- The value of a polynomial given by its coefficients, constant term first. -/
noncomputable def polyVal (p : List ℝ) (t : ℝ) : ℝ := p.foldr (fun c s => s * t + c) 0

theorem polyVal_analytic (p : List ℝ) (x : ℝ) : AnalyticAt ℝ (polyVal p) x := by
  induction p with
  | nil => exact analyticAt_const
  | cons c p ih => exact (ih.mul analyticAt_id).add analyticAt_const

theorem rescale_const (h c : ℝ) : rescale h (C c) = C c := by
  ext k; rw [coeff_rescale, coeff_C]; split <;> simp_all

theorem stepped_cons (c : ℝ) (p : List ℝ) (x h : ℝ) :
    stepped (polyVal (c :: p)) x h = stepped (polyVal p) x h * (C x + C h * X) + C c := by
  have : taylor (polyVal (c :: p)) x = taylor (polyVal p) x * (C x + X) + C c := by
    rw [← taylor_id, ← taylor_const c x, ← taylor_mul (g := fun t => t) (polyVal_analytic p x) analyticAt_id,
      ← taylor_add (f := fun t => polyVal p t * t) ((polyVal_analytic p x).mul analyticAt_id) analyticAt_const]; rfl
  rw [stepped, this, map_add, map_mul, map_add, rescale_X, rescale_const, rescale_const]; rfl


/-! ### The kernel's series -/

namespace Series

/-- Each coefficient of a power series lies in the corresponding enclosure. -/
def Holds (b : ℕ) (s : Series) (F : ℝ⟦X⟧) : Prop := ∀ k < s.size, (s[k]!).Holds b (coeff k F)

variable {b : ℕ}

theorem get_ofFn {n k : ℕ} (f : Fin n → Fix) (h : k < n) : (Array.ofFn f)[k]! = f ⟨k, h⟩ := by
  simp [h]

theorem ofPoly_size (n b : ℕ) (p : List Fix) (x h : Fix) : (ofPoly n b p x h).size = n := by
  cases p <;> simp [ofPoly]

theorem ofPoly_spec (n : ℕ) {p : List Fix} {q : List ℝ} (hp : List.Forall₂ (Fix.Holds b) p q) {x h : Fix} {x' h' : ℝ}
    (hx : x.Holds b x') (hh : h.Holds b h') : Holds b (ofPoly n b p x h) (stepped (polyVal q) x' h') := by
  induction hp with
  | nil =>
    intro k hk
    have z : stepped (polyVal []) x' h' = 0 := by
      rw [stepped, show polyVal [] = fun _ => (0 : ℝ) from rfl, taylor_const, rescale_const, map_zero]
    rw [ofPoly_size] at hk
    rw [z, map_zero, ofPoly, List.foldr_nil, show (Array.replicate n (⟨0, 0⟩ : Fix))[k]! = ⟨0, 0⟩ by simp [hk]]
    exact Fix.holds_zero
  | @cons c c' p q hc _ ih =>
    intro k hk
    rw [ofPoly_size] at hk
    have e : ofPoly n b (c :: p) x h = Array.ofFn (n := n) fun i =>
      ((ofPoly n b p x h)[i.val]!).mul b x + if i.val = 0 then c else ((ofPoly n b p x h)[i.val - 1]!).mul b h := rfl
    rw [e, get_ofFn _ hk, stepped_cons]
    have one := ih k (by rw [ofPoly_size]; exact hk)
    have w : coeff k (stepped (polyVal q) x' h' * (C x' + C h' * X) + C c') =
        coeff k (stepped (polyVal q) x' h') * x' + if k = 0 then c' else coeff (k - 1) (stepped (polyVal q) x' h') * h' := by
      rw [mul_add, map_add, map_add, coeff_mul_C, ← mul_assoc, coeff_C, add_assoc]
      congr 1
      cases k with
      | zero => simp
      | succ k => rw [coeff_succ_mul_X, coeff_mul_C]; simp
    rw [w]
    refine Fix.holds_add (Fix.holds_mul one hx) ?_
    by_cases k0 : k = 0
    · simpa [k0] using hc
    · simp only [k0, if_false]
      exact Fix.holds_mul (ih (k - 1) (by rw [ofPoly_size]; omega)) hh

theorem sum_spec {f : ℕ → Fix} {g : ℕ → ℝ} : ∀ (n : ℕ), (∀ i < n, (f i).Holds b (g i)) → ∀ {s : Fix} {t : ℝ}, s.Holds b t →
    ((List.range n).foldl (fun (s : Fix) i => s + f i) s).Holds b (t + ∑ i ∈ Finset.range n, g i)
  | 0, _, _, _, hs => by simpa using hs
  | n + 1, h, _, _, hs => by
    rw [List.range_succ, List.foldl_append, Finset.sum_range_succ, ← add_assoc]
    exact Fix.holds_add (sum_spec n (fun i k => h i (by omega)) hs) (h n (by omega))

theorem cross_spec {x y : Series} {F G : ℝ⟦X⟧} (hx : Holds b x F) (hy : Holds b y G) (k i₀ n : ℕ) (h1 : i₀ + n ≤ x.size)
    (h2 : ∀ i < n, k - (i₀ + i) < y.size) :
    (cross b x y k i₀ n).Holds b (∑ i ∈ Finset.range n, coeff (i₀ + i) F * coeff (k - (i₀ + i)) G) := by
  have := sum_spec (b := b) (f := fun i => (x[i₀ + i]!).mul b (y[k - (i₀ + i)]!))
    (g := fun i => coeff (i₀ + i) F * coeff (k - (i₀ + i)) G) n
    (fun i h => Fix.holds_mul (hx _ (by omega)) (hy _ (h2 i h))) Fix.holds_zero
  simpa [cross] using this

theorem coeff_prod (F G : ℝ⟦X⟧) (k : ℕ) : coeff k (F * G) = ∑ i ∈ Finset.range (k + 1), coeff i F * coeff (k - i) G := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i F * coeff j G)]

theorem mul_spec {x y : Series} {F G : ℝ⟦X⟧} (hx : Holds b x F) (hy : Holds b y G) (h : x.size = y.size) :
    Holds b (mul b x y) (F * G) := by
  intro k hk
  have hk : k < x.size := by simpa [mul] using hk
  rw [mul, get_ofFn _ hk, coeff_prod]
  simpa using cross_spec hx hy k 0 (k + 1) (by omega) (fun i _ => by omega)

/-- A list built by appending entries one at a time, each computed from the ones before it, encloses the
coefficients. -/
theorem push_spec (g : Series → ℕ → Fix) (F : ℝ⟦X⟧) (o : ℕ) (n : ℕ)
    (h : ∀ j < n, ∀ c : Series, c.size = o + j → Holds b c F → (g c j).Holds b (coeff (o + j) F)) {c : Series} (hs : c.size = o)
    (hc : Holds b c F) : ((List.range n).foldl (fun c j => c.push (g c j)) c).size = o + n ∧
      Holds b ((List.range n).foldl (fun c j => c.push (g c j)) c) F := by
  induction n with
  | zero => simpa using ⟨hs, hc⟩
  | succ n ih =>
    have i := ih fun j k => h j (by omega)
    rw [List.range_succ, List.foldl_append]
    generalize (List.range n).foldl (fun c j => c.push (g c j)) c = c' at i
    simp only [List.foldl_cons, List.foldl_nil]
    refine ⟨by simp [i.1]; omega, fun k hk => ?_⟩
    simp only [Array.size_push] at hk
    by_cases e : k = c'.size
    · subst e
      rw [show (c'.push (g c' n))[c'.size]! = g c' n by simp, i.1]
      exact h n (by omega) c' i.1 i.2
    · have : k < c'.size := by omega
      rw [show (c'.push (g c' n))[k]! = c'[k]! by simp [Array.getElem_push, this, hk]]
      exact i.2 k this

theorem div_spec {x y : Series} {F G Q : ℝ⟦X⟧} (hx : Holds b x F) (hy : Holds b y G) (h : x.size = y.size) (e : F = G * Q)
    (l : 0 < (y[0]!).lo) : (div b x y).size = x.size ∧ Holds b (div b x y) Q := by
  have := push_spec (b := b) (fun c k => (x[k]! - cross b y c k 1 k).mul b ((y[0]!).inv b)) Q 0 x.size ?_ (c := #[]) rfl
    (fun k hk => by simp at hk)
  · simpa [div] using this
  intro k hk c hs hc
  have y0 := hy 0 (by omega)
  have p := Fix.pos_of_holds y0 l
  have v : coeff (0 + k) Q = (coeff k F - ∑ i ∈ Finset.range k, coeff (1 + i) G * coeff (k - (1 + i)) Q) * (coeff 0 G)⁻¹ := by
    rw [e, coeff_prod, Finset.sum_range_succ', zero_add]
    simp only [add_comm 1, Nat.sub_zero]
    field_simp; ring
  rw [v]
  exact Fix.holds_mul (Fix.holds_sub (hx k hk) (cross_spec hy hc k 1 k (by omega) fun i _ => by omega)) (Fix.holds_inv y0 l)

theorem sqrt_spec {x : Series} {F R : ℝ⟦X⟧} (hx : Holds b x F) (h : 0 < x.size) (e : F = R * R) (r0 : 0 ≤ coeff 0 R)
    (l : 0 < ((x[0]!).sqrt b).lo) : (sqrt b x).size = x.size ∧ Holds b (sqrt b x) R := by
  have r : ((x[0]!).sqrt b).Holds b (coeff 0 R) := by
    have := Fix.holds_sqrt (hx 0 h)
    rwa [e, coeff_prod, Finset.sum_range_one, Nat.sub_zero, Real.sqrt_mul_self r0] at this
  have p := Fix.pos_of_holds r l
  have := push_spec (b := b) (fun c j => (x[j + 1]! - cross b c c (j + 1) 1 j).mul b (((x[0]!).sqrt b + (x[0]!).sqrt b).inv b)) R 1
    (x.size - 1) ?_ (c := #[(x[0]!).sqrt b]) rfl (fun k hk => by
      have : k = 0 := by simpa using hk
      subst this; simpa using r)
  · rw [show 1 + (x.size - 1) = x.size by omega] at this; exact this
  intro j hj c hs hc
  have v : coeff (1 + j) R = (coeff (j + 1) F - ∑ i ∈ Finset.range j, coeff (1 + i) R * coeff (j + 1 - (1 + i)) R) *
      (coeff 0 R + coeff 0 R)⁻¹ := by
    rw [e, coeff_prod, Finset.sum_range_succ', Finset.sum_range_succ]
    simp only [add_comm 1, Nat.sub_zero, Nat.sub_self]
    field_simp; ring
  rw [v]
  refine Fix.holds_mul (Fix.holds_sub (hx _ (by omega)) (cross_spec hc hc (j + 1) 1 j (by omega) fun i _ => by omega))
    (Fix.holds_inv (Fix.holds_add r r) ?_)
  change 0 < ((x[0]!).sqrt b).lo + ((x[0]!).sqrt b).lo; omega

end Series
end LeanKernel
