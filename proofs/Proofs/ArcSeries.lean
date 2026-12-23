import LeanKernel.Patch
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Proofs.LoftSpans

/-!
# The kernel's sine, cosine and arcs

In this file we prove that `Fix.sinCos` encloses the sine and the cosine, and that the polynomials that the kernel makes of an
arc are near the arc and its derivative.

## Main statements

* `LeanKernel.norm_exp_sub_taylor_le`: the error of Taylor's polynomial of `exp (I y)` is no more than the size of the next term.
* `LeanKernel.Fix.sinCos_spec`: the enclosures of the sine and the cosine.
* `LeanKernel.Span.lines_arc`: the polynomials of an arc.

## Tags

sine, cosine, Taylor polynomial, enclosure, arc
-/

open Finset

namespace LeanKernel

/-! ### Taylor's polynomials of the way round the circle -/

/-- Taylor's polynomial of `exp z` with `n` terms. -/
noncomputable def expSum (n : ℕ) (z : ℂ) : ℂ := ∑ k ∈ range n, z ^ k / (k.factorial : ℂ)

theorem hasDerivAt_expSum (n : ℕ) (z : ℂ) (t : ℝ) :
    HasDerivAt (fun t : ℝ => expSum (n + 1) (t * z)) (z * expSum n (t * z)) t := by
  have e : (fun t : ℝ => expSum (n + 1) (t * z)) =
      fun t : ℝ => ∑ k ∈ range n, ((t : ℂ) * z) ^ (k + 1) / ((k + 1).factorial : ℂ) + 1 := by
    funext t; simp [expSum, sum_range_succ']
  rw [e, expSum, mul_sum]
  refine HasDerivAt.add_const _ (HasDerivAt.fun_sum fun k _ => ?_)
  have d : HasDerivAt (fun t : ℝ => (t : ℂ) * z) z t := by simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const z
  refine ((d.pow (k + 1)).div_const _).congr_deriv ?_
  have : ((k + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast k.succ_ne_zero
  have : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  rw [Nat.factorial_succ]; push_cast at *; field_simp

theorem norm_exp_sub_taylor_le (n : ℕ) (y : ℝ) :
    ‖Complex.exp (y * Complex.I) - expSum n (y * Complex.I)‖ ≤ |y| ^ n / n.factorial := by
  induction n generalizing y with
  | zero => simp [expSum, Complex.norm_exp_ofReal_mul_I]
  | succ n ih =>
    set z : ℂ := y * Complex.I with hz
    have nz : ‖z‖ = |y| := by simp [hz]
    have d : ∀ t : ℝ, HasDerivAt (fun t : ℝ => Complex.exp (t * z) - expSum (n + 1) (t * z))
        (z * (Complex.exp (t * z) - expSum n (t * z))) t := fun t => by
      have e : HasDerivAt (fun t : ℝ => (t : ℂ) * z) z t := by simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const z
      exact (e.cexp.sub (hasDerivAt_expSum n z t)).congr_deriv (by ring)
    have := image_norm_le_of_norm_deriv_right_le_deriv_boundary (a := 0) (b := 1)
      (f := fun t : ℝ => Complex.exp (t * z) - expSum (n + 1) (t * z))
      (f' := fun t : ℝ => z * (Complex.exp (t * z) - expSum n (t * z)))
      (B := fun t => |y| ^ (n + 1) / (n + 1).factorial * t ^ (n + 1)) (B' := fun t => |y| ^ (n + 1) / n.factorial * t ^ n)
      (fun t _ => (d t).continuousAt.continuousWithinAt) (fun t _ => (d t).hasDerivWithinAt)
      (by simp [expSum, sum_range_succ']) (fun t => by
        refine ((hasDerivAt_pow (n + 1) t).const_mul _).congr_deriv ?_
        have : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
        have : ((n : ℝ) + 1) ≠ 0 := by positivity
        rw [Nat.factorial_succ]; push_cast; field_simp) (fun t ht => by
        have i := ih (t * y)
        have e : ((t * y : ℝ) : ℂ) * Complex.I = t * z := by rw [hz]; push_cast; ring
        rw [e, abs_mul, abs_of_nonneg ht.1, mul_pow] at i
        rw [norm_mul, nz]
        refine (mul_le_mul_of_nonneg_left i (abs_nonneg _)).trans (le_of_eq ?_)
        ring) (Set.right_mem_Icc.2 zero_le_one)
    simpa using this

/-! ### Enclosures -/

namespace Fix

variable {b : ℕ} {u : Fix} {x : ℝ}

theorem holds_neg (h : u.Holds b x) : u.neg.Holds b (-x) := by
  simp only [Holds, neg]; push_cast; constructor <;> nlinarith [h.1, h.2]

theorem holds_one : (one b).Holds b 1 := by simp [Holds, one]

theorem holds_times (h : u.Holds b x) (n : ℕ) : (u.times n).Holds b (x * n) := by
  have n0 : (0 : ℝ) ≤ n := n.cast_nonneg
  rw [times, ite_eq_left (by positivity)]
  simp only [Holds]; push_cast
  constructor <;> nlinarith [mul_le_mul_of_nonneg_right h.1 n0, mul_le_mul_of_nonneg_right h.2 n0]

theorem holds_parts (h : u.Holds b x) {n : ℕ} (hn : 0 < n) : (u.parts n).Holds b (x / n) := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have k : ∀ z : ℤ, ((z / (n : ℤ) : ℤ) : ℝ) * n ≤ z := fun z => by
    exact_mod_cast Int.ediv_mul_le z (by omega)
  have e : x / n * 2 ^ b * n = x * 2 ^ b := by field_simp
  have k1 := k u.lo; have k2 := k (-u.hi)
  simp only [parts, Holds]; push_cast at k2 ⊢
  constructor
  · refine le_of_mul_le_mul_right ?_ n0; rw [e]; exact k1.trans h.1
  · refine le_of_mul_le_mul_right ?_ n0; rw [e]; linarith [h.2]

theorem holds_wider (h : u.Holds b x) {r : ℤ} {y : ℝ} (k : |y - x| * 2 ^ b ≤ r) : (u.wider r).Holds b y := by
  have p := two_pos b
  rw [show |y - x| * 2 ^ b = |(y - x) * 2 ^ b| by rw [abs_mul, abs_of_pos p], sub_mul] at k
  have k := abs_le.1 k
  simp only [wider, Holds]; push_cast
  constructor <;> linarith [h.1, h.2, k.1, k.2]

theorem abs_le_size (h : u.Holds b x) : |x| * 2 ^ b ≤ (u.size : ℝ) := by
  have p := two_pos b
  rw [show |x| * 2 ^ b = |x * 2 ^ b| by rw [abs_mul, abs_of_pos p]]
  simp only [size]; push_cast
  exact abs_le.2 ⟨by linarith [h.1, le_max_right (u.hi : ℝ) (-u.lo)], h.2.trans (le_max_left _ _)⟩

/-- What holds of the state of a loop that may end early holds at its end. -/
theorem forIn_inv {σ : Type} (n : ℕ) (init : σ) (f : ℕ → σ → Id (ForInStep σ)) (I : ℕ → σ → Prop) (R : σ → Prop) (h0 : I 0 init)
    (step : ∀ k < n, ∀ s, I k s → match f k s with | .yield s' => I (k + 1) s' | .done s' => R s') (fin : ∀ s, I n s → R s) :
    R (forIn (m := Id) [0:n] init f) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  have go : ∀ (m k : ℕ) (s : σ), k + m = n → I k s → R (forIn (m := Id) (List.range' k m) s f) := by
    intro m
    induction m with
    | zero => intro k s e h; exact fin s (by simpa [← e] using h)
    | succ m ih =>
      intro k s e h
      have st := step k (by omega) s h
      rw [List.range'_succ, List.forIn_cons]
      cases q : f k s with
      | done s' => rw [q] at st; exact st
      | yield s' => rw [q] at st; exact ih (k + 1) s' (by omega) st
  simpa [Std.Legacy.Range.size] using go n 0 init (by omega) h0

theorem loop_inv {σ ρ : Type} {n : ℕ} {init : σ} {f : ℕ → σ → Id (ForInStep σ)} {g : σ → Id ρ} (P : ρ → Prop) (I : ℕ → σ → Prop)
    (h0 : I 0 init) (step : ∀ k < n, ∀ s, I k s → match f k s with | .yield s' => I (k + 1) s' | .done s' => P (g s'))
    (fin : ∀ s, I n s → P (g s)) : P ((forIn (m := Id) [0:n] init f >>= g : Id ρ)) :=
  forIn_inv n init f I (fun s => P (g s)) h0 step fin

/-- The powers of `I`. -/
theorem _root_.LeanKernel.I_pow_cases (k : ℕ) : k % 4 = 0 ∧ Complex.I ^ k = 1 ∨ k % 4 = 1 ∧ Complex.I ^ k = Complex.I ∨
    k % 4 = 2 ∧ Complex.I ^ k = -1 ∨ k % 4 = 3 ∧ Complex.I ^ k = -Complex.I := by
  have h : k % 4 < 4 := Nat.mod_lt _ (by norm_num)
  rw [Complex.I_pow_eq_pow_mod k]
  interval_cases k % 4 <;> simp [Complex.I_pow_three]

theorem _root_.LeanKernel.expSum_succ (k : ℕ) (y : ℝ) :
    expSum (k + 1) (y * Complex.I) = expSum k (y * Complex.I) + ((y ^ k / k.factorial : ℝ) : ℂ) * Complex.I ^ k := by
  rw [expSum, sum_range_succ, expSum, mul_pow]; push_cast; ring

/-- The enclosures of the sums, once a term is less than a unit and those after it are less than half of the one before. -/
theorem sinCos_stop (h : u.Holds b x) {t s c : Fix} {k : ℕ} (ht : t.Holds b ((u.mid / 2 ^ b : ℝ) ^ k / k.factorial))
    (hs : s.Holds b (expSum (k + 1) ((u.mid / 2 ^ b : ℝ) * Complex.I)).im)
    (hc : c.Holds b (expSum (k + 1) ((u.mid / 2 ^ b : ℝ) * Complex.I)).re)
    (small : t.size ≤ 1) (far : k ≥ 2 * (((Fix.size ⟨u.mid, u.mid⟩) >>> b).toNat + 1)) :
    (s.wider (max (u.hi - u.mid) (u.mid - u.lo) + 2)).Holds b (Real.sin x) ∧
      (c.wider (max (u.hi - u.mid) (u.mid - u.lo) + 2)).Holds b (Real.cos x) := by
  have p := two_pos b
  set y : ℝ := u.mid / 2 ^ b with hy
  have yb : y * 2 ^ b = u.mid := div_mul_cancel₀ _ p.ne'
  -- The middle is less than half of `k`.
  have hk : |y| ≤ k / 2 := by
    have a := abs_le_size (b := b) (u := ⟨u.mid, u.mid⟩) (x := y) ⟨yb.ge, yb.le⟩
    have up : ((Fix.size ⟨u.mid, u.mid⟩ : ℤ) : ℝ) < (((((Fix.size ⟨u.mid, u.mid⟩) >>> b).toNat + 1 : ℕ)) : ℝ) * 2 ^ b := by
      have z : (0 : ℤ) < 2 ^ b := by positivity
      have q := Int.lt_mul_ediv_self_add (x := Fix.size ⟨u.mid, u.mid⟩) z
      rw [show Fix.size ⟨u.mid, u.mid⟩ / 2 ^ b = Fix.size ⟨u.mid, u.mid⟩ >>> b by rw [Int.shiftRight_eq_div_pow]; norm_cast] at q
      have l := Int.self_le_toNat ((Fix.size ⟨u.mid, u.mid⟩) >>> b)
      have : (Fix.size ⟨u.mid, u.mid⟩) < (((Fix.size ⟨u.mid, u.mid⟩) >>> b).toNat + 1 : ℤ) * 2 ^ b := by nlinarith
      exact_mod_cast this
    have f : (2 * (((Fix.size ⟨u.mid, u.mid⟩) >>> b).toNat + 1 : ℕ) : ℝ) ≤ k := by exact_mod_cast far
    have := lt_of_mul_lt_mul_right (a.trans_lt up) p.le
    linarith
  have T : |y| ^ k / k.factorial * 2 ^ b ≤ 1 := by
    have a := abs_le_size ht
    rw [abs_div, abs_pow, Nat.abs_cast] at a
    exact a.trans (by exact_mod_cast small)
  have E : ‖Complex.exp (y * Complex.I) - expSum (k + 1) (y * Complex.I)‖ * 2 ^ b ≤ 1 := by
    refine le_trans (mul_le_mul_of_nonneg_right (norm_exp_sub_taylor_le (k + 1) y) p.le) (le_trans ?_ T)
    refine mul_le_mul_of_nonneg_right ?_ p.le
    have k1 : (0 : ℝ) < k + 1 := by positivity
    rw [pow_succ, Nat.factorial_succ]; push_cast
    rw [mul_comm ((k : ℝ) + 1), mul_div_mul_comm]
    refine mul_le_of_le_one_right (by positivity) ((div_le_one k1).2 ?_)
    linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have near : |x - y| * 2 ^ b ≤ ((max (u.hi - u.mid) (u.mid - u.lo) : ℤ) : ℝ) := by
    rw [show |x - y| * 2 ^ b = |(x - y) * 2 ^ b| by rw [abs_mul, abs_of_pos p], sub_mul, yb]
    push_cast
    exact abs_le.2 ⟨by linarith [h.1, le_max_right ((u.hi : ℝ) - u.mid) (u.mid - u.lo)],
      by linarith [h.2, le_max_left ((u.hi : ℝ) - u.mid) (u.mid - u.lo)]⟩
  have all : ∀ F S X : ℝ, |F - X| ≤ |x - y| → |X - S| ≤ ‖Complex.exp (y * Complex.I) - expSum (k + 1) (y * Complex.I)‖ →
      |F - S| * 2 ^ b ≤ ((max (u.hi - u.mid) (u.mid - u.lo) + 2 : ℤ) : ℝ) := by
    intro F S X h1 h2
    have := abs_sub_le F X S
    rw [Int.cast_add]; push_cast at near ⊢
    nlinarith
  constructor
  · refine holds_wider hs (all _ _ (Real.sin y) (Real.abs_sin_sub_sin_le x y) ?_)
    have := Complex.abs_im_le_norm (Complex.exp (y * Complex.I) - expSum (k + 1) (y * Complex.I))
    rwa [Complex.sub_im, Complex.exp_ofReal_mul_I_im] at this
  · refine holds_wider hc (all _ _ (Real.cos y) (Real.abs_cos_sub_cos_le x y) ?_)
    have := Complex.abs_re_le_norm (Complex.exp (y * Complex.I) - expSum (k + 1) (y * Complex.I))
    rwa [Complex.sub_re, Complex.exp_ofReal_mul_I_re] at this

/-- `Fix.sinCos` encloses the sine and the cosine. -/
theorem sinCos_spec (h : u.Holds b x) : (sinCos b u).1.Holds b (Real.sin x) ∧ (sinCos b u).2.Holds b (Real.cos x) := by
  have p := two_pos b
  set y : ℝ := u.mid / 2 ^ b with hy
  have hm : (⟨u.mid, u.mid⟩ : Fix).Holds b y := by
    have : y * 2 ^ b = u.mid := div_mul_cancel₀ _ p.ne'
    exact ⟨this.ge, this.le⟩
  have all : (⟨-2 ^ b, 2 ^ b⟩ : Fix).Holds b (Real.sin x) ∧ (⟨-2 ^ b, 2 ^ b⟩ : Fix).Holds b (Real.cos x) := by
    simp only [Holds]; push_cast
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith [Real.neg_one_le_sin x, Real.sin_le_one x, Real.neg_one_le_cos x, Real.cos_le_one x]
  obtain ⟨P, hP⟩ : ∃ P : Fix × Fix → Prop, ∀ r, P r ↔ r.1.Holds b (Real.sin x) ∧ r.2.Holds b (Real.cos x) := ⟨_, fun _ => Iff.rfl⟩
  rw [← hP]
  unfold sinCos
  simp only [Id.run]
  refine loop_inv P (fun k s => s.1 = none ∧ s.2.1.Holds b (y ^ k / k.factorial) ∧ s.2.2.1.Holds b (expSum k (y * Complex.I)).im ∧
      s.2.2.2.Holds b (expSum k (y * Complex.I)).re)
    ⟨rfl, by simpa using holds_one, by simpa [expSum, Fix.zero] using holds_zero, by simpa [expSum, Fix.zero] using holds_zero⟩ ?_
    (fun s hs => by rw [hs.1]; exact (hP _).2 all)
  rintro k - ⟨o, t, s, c⟩ ⟨rfl, ht, hs, hc⟩
  simp only at ht hs hc ⊢
  have next : ((mul b t ⟨u.mid, u.mid⟩).parts (k + 1)).Holds b (y ^ (k + 1) / (k + 1).factorial) := by
    have := holds_parts (holds_mul ht hm) k.succ_pos
    convert this using 1
    have : ((k : ℝ) + 1) ≠ 0 := by positivity
    rw [Nat.factorial_succ]; push_cast; field_simp; ring
  have e := expSum_succ k y
  have re : (expSum (k + 1) (y * Complex.I)).re = (expSum k (y * Complex.I)).re + y ^ k / k.factorial * (Complex.I ^ k).re := by
    rw [e, Complex.add_re, Complex.re_ofReal_mul]
  have im : (expSum (k + 1) (y * Complex.I)).im = (expSum k (y * Complex.I)).im + y ^ k / k.factorial * (Complex.I ^ k).im := by
    rw [e, Complex.add_im, Complex.im_ofReal_mul]
  have fin : ∀ s' c' : Fix, s'.Holds b (expSum (k + 1) (y * Complex.I)).im → c'.Holds b (expSum (k + 1) (y * Complex.I)).re →
      (decide (t.size ≤ 1) && decide (k ≥ 2 * (((Fix.size ⟨u.mid, u.mid⟩) >>> b).toNat + 1))) = true →
      P (s'.wider (max (u.hi - u.mid) (u.mid - u.lo) + 2), c'.wider (max (u.hi - u.mid) (u.mid - u.lo) + 2)) :=
        fun s' c' hs' hc' q => by
    simp only [Bool.and_eq_true, decide_eq_true_eq] at q
    exact (hP _).2 (sinCos_stop h ht hs' hc' q.1 q.2)
  rcases LeanKernel.I_pow_cases k with ⟨q, i⟩ | ⟨q, i⟩ | ⟨q, i⟩ | ⟨q, i⟩ <;> rw [i] at re im <;> simp only [q]
  · have hs' : s.Holds b (expSum (k + 1) (y * Complex.I)).im := by rw [im]; simpa using hs
    have hc' : (c + t).Holds b (expSum (k + 1) (y * Complex.I)).re := by rw [re]; simpa using holds_add hc ht
    split_ifs with d
    · exact fin _ _ hs' hc' d
    · exact ⟨rfl, next, hs', hc'⟩
  · have hs' : (s + t).Holds b (expSum (k + 1) (y * Complex.I)).im := by rw [im]; simpa using holds_add hs ht
    have hc' : c.Holds b (expSum (k + 1) (y * Complex.I)).re := by rw [re]; simpa using hc
    split_ifs with d
    · exact fin _ _ hs' hc' d
    · exact ⟨rfl, next, hs', hc'⟩
  · have hs' : s.Holds b (expSum (k + 1) (y * Complex.I)).im := by rw [im]; simpa using hs
    have hc' : (c - t).Holds b (expSum (k + 1) (y * Complex.I)).re := by rw [re]; simpa [sub_eq_add_neg] using holds_sub hc ht
    split_ifs with d
    · exact fin _ _ hs' hc' d
    · exact ⟨rfl, next, hs', hc'⟩
  · have hs' : (s - t).Holds b (expSum (k + 1) (y * Complex.I)).im := by rw [im]; simpa [sub_eq_add_neg] using holds_sub hs ht
    have hc' : c.Holds b (expSum (k + 1) (y * Complex.I)).re := by rw [re]; simpa using hc
    split_ifs with d
    · exact fin _ _ hs' hc' d
    · exact ⟨rfl, next, hs', hc'⟩

end Fix

/-! ### The polynomials of an arc -/

namespace Span

open Tight Tight.Two

local notation "B" => Loft.Outline.bits
local notation "U" => ((unit : ℤ) : ℝ)

/-- A power series whose first coefficient is changed by a map that adds `d`. -/
theorem near_first {n : ℕ} {p : Array Fix} (sz : p.size = n + 1) {c : ℕ → ℝ} (h : ∀ i < n + 1, (p.getD i Fix.zero).Holds B (c i))
    {φ : Fix → Fix} {d : ℝ} (hφ : ∀ z : Fix, z.Holds B (c 0) → (φ z).Holds B (c 0 + d)) {u v : ℝ} (hu : |u| ≤ 1) :
    Near (n + 1) 1 (rounded B (n + 1) (p.modify 0 φ)) u v (U * (∑ i ∈ range (n + 1), c i * u ^ i + d)) := by
  have e : ∑ i ∈ range (n + 1), c i * u ^ i + d = ∑ i ∈ range (n + 1), (if i = 0 then c 0 + d else c i) * u ^ i := by
    rw [sum_range_succ', sum_range_succ']; simp; ring
  rw [e]
  refine near_rounded (fun i hi => ?_) hu
  have k := h i hi
  have l : i < p.size := by omega
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem l] at k
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by simpa using l), Array.getElem_modify]
  by_cases z : i = 0
  · subst z; simpa using hφ _ (by simpa using k)
  · simpa [z, Ne.symm z] using k

/-- The numbers `r βᵏ / k!`. -/
theorem powers_spec {r β : Fix} {R b : ℝ} (hr : r.Holds B R) (hb : β.Holds B b) : ∀ n : ℕ,
    ((List.range n).foldl (init := (#[r] : Series)) fun w k => w.push ((Fix.mul B w[k]! β).parts (k + 1))).size = n + 1 ∧
      ∀ k ≤ n, (((List.range n).foldl (init := (#[r] : Series)) fun w k =>
        w.push ((Fix.mul B w[k]! β).parts (k + 1)))[k]!).Holds B
        (R * b ^ k / k.factorial) := by
  intro n
  induction n with
  | zero => exact ⟨rfl, fun k hk => by rw [Nat.le_zero.1 hk]; simpa using hr⟩
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    obtain ⟨s, h⟩ := ih
    refine ⟨by rw [Array.size_push, s], fun k hk => ?_⟩
    rcases Nat.lt_or_ge n k with l | l
    · obtain rfl : k = n + 1 := by omega
      rw [getElem!_pos _ _ (by rw [Array.size_push, s]; omega), Array.getElem_push, dite_eq_right (by omega)]
      convert Fix.holds_parts (Fix.holds_mul (h n le_rfl) hb) n.succ_pos using 1
      have : ((n : ℝ) + 1) ≠ 0 := by positivity
      rw [Nat.factorial_succ]; push_cast; field_simp; ring
    · have := h k l
      rw [getElem!_pos _ _ (by omega)] at this
      rw [getElem!_pos _ _ (by rw [Array.size_push, s]; omega), Array.getElem_push, dite_eq_left (by omega)]
      exact this

/-- The way that the derivative of the degree `k` points in, after `k` quarter turns. -/
theorem ways_spec {s c : Fix} {θ : ℝ} (hs : s.Holds B (Real.sin θ)) (hc : c.Holds B (Real.cos θ)) (k : ℕ) :
    ((#[(c, s), (s.neg, c), (c.neg, s.neg), (s, c.neg)] : Array (Fix × Fix))[k % 4]!).1.Holds B
      (Complex.I ^ k * Complex.exp (θ * Complex.I)).re ∧
    ((#[(c, s), (s.neg, c), (c.neg, s.neg), (s, c.neg)] : Array (Fix × Fix))[k % 4]!).2.Holds B
      (Complex.I ^ k * Complex.exp (θ * Complex.I)).im := by
  have re := Complex.exp_ofReal_mul_I_re θ
  have im := Complex.exp_ofReal_mul_I_im θ
  rcases LeanKernel.I_pow_cases k with ⟨q, i⟩ | ⟨q, i⟩ | ⟨q, i⟩ | ⟨q, i⟩ <;> rw [i, q]
  · simp only [one_mul, re, im]; exact ⟨hc, hs⟩
  · simp only [Complex.I_mul_re, Complex.I_mul_im, re, im]; exact ⟨Fix.holds_neg hs, hc⟩
  · simp only [neg_mul, one_mul, Complex.neg_re, Complex.neg_im, re, im]; exact ⟨Fix.holds_neg hc, Fix.holds_neg hs⟩
  · simp only [neg_mul, Complex.neg_re, Complex.neg_im, Complex.I_mul_re, Complex.I_mul_im, re, im, neg_neg]
    exact ⟨hs, Fix.holds_neg hc⟩

/-- Taylor's polynomial along the arc, with real numbers. -/
theorem arc_taylor (n : ℕ) (R θ β u : ℝ) (hu : |u| ≤ 1) :
    ‖(R : ℂ) * Complex.exp ((θ + β * u : ℝ) * Complex.I) -
      ∑ k ∈ range n, ((R * β ^ k / k.factorial : ℝ) : ℂ) * (Complex.I ^ k * Complex.exp (θ * Complex.I)) * (u : ℂ) ^ k‖ ≤
        |R * β ^ n / n.factorial| := by
  have e : (R : ℂ) * Complex.exp ((θ + β * u : ℝ) * Complex.I) -
      ∑ k ∈ range n, ((R * β ^ k / k.factorial : ℝ) : ℂ) * (Complex.I ^ k * Complex.exp (θ * Complex.I)) * (u : ℂ) ^ k =
      R * Complex.exp (θ * Complex.I) * (Complex.exp ((β * u : ℝ) * Complex.I) - expSum n ((β * u : ℝ) * Complex.I)) := by
    rw [mul_sub, expSum, mul_sum]
    congr 1
    · push_cast; rw [add_mul, Complex.exp_add]; ring
    · refine sum_congr rfl fun k _ => ?_
      push_cast; rw [mul_pow, mul_pow]; ring
  have one := Complex.norm_exp_ofReal_mul_I θ
  rw [e, norm_mul, norm_mul, one, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_mul, abs_pow, Nat.abs_cast,
    mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ((norm_exp_sub_taylor_le n (β * u)).trans ?_) (abs_nonneg _)
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  rw [abs_mul]
  exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_right (abs_nonneg _) hu) _

/-- The polynomials of an arc are near it. -/
theorem lines_arc {c : Fix × Fix} {r a e : Fix} {C : ℝ × ℝ} {R A E : ℝ} (c1 : c.1.Holds B C.1) (c2 : c.2.Holds B C.2)
    (hr : r.Holds B R) (ha : a.Holds B A) (he : e.Holds B E) (n : ℕ) (m h : ℚ) :
    Follows ((Span.arc c r a e).lines B n m h) (n + 1) m h
      (fun s => C + (R * Real.cos (A + s * (E - A)), R * Real.sin (A + s * (E - A))))
      fun s => ((E - A) * -(R * Real.sin (A + s * (E - A))), (E - A) * (R * Real.cos (A + s * (E - A)))) := by
  intro u v hu
  have turn := Fix.holds_sub he ha
  have hβ := Fix.holds_mul turn (Fix.holds_ofRat (b := B) h)
  obtain ⟨hs, hc⟩ := Fix.sinCos_spec (Fix.holds_add ha (Fix.holds_mul turn (Fix.holds_ofRat (b := B) m)))
  set θ : ℝ := A + (E - A) * m with hθ
  set β : ℝ := (E - A) * h with hb
  have at_ : A + ((m : ℝ) + h * u) * (E - A) = θ + β * u := by rw [hθ, hb]; ring
  obtain ⟨-, hw⟩ := powers_spec hr hβ (n + 1)
  have way := ways_spec hs hc
  -- What the kernel makes, in a form that the lemmas take.
  set w := (List.range (n + 1)).foldl (init := (#[r] : Series)) fun w k =>
    w.push ((Fix.mul B w[k]! (Fix.mul B (e - a) (Fix.ofRat B h))).parts (k + 1)) with hW
  have left := Fix.abs_le_size (hw (n + 1) le_rfl)
  have slope := Fix.abs_le_size (Fix.holds_mul (hw (n + 1) le_rfl) hβ)
  have T := arc_taylor (n + 1) R θ β u hu
  -- One coordinate: `g` holds the ways, `G` is what they are.
  have coord : ∀ (g : ℕ → Fix) (G : ℕ → ℝ), (∀ k, (g k).Holds B (G k)) → ∀ (q : Fix) (Q : ℝ), q.Holds B Q → ∀ X : ℝ,
      |X - ∑ k ∈ range (n + 1), R * β ^ k / k.factorial * G k * u ^ k| ≤ |R * β ^ (n + 1) / (n + 1).factorial| →
      Near (n + 1) 1 (rounded B (n + 1) (((Array.ofFn (n := n + 1) fun k => Fix.mul B w[k.val]! (g k.val)).modify 0
        (·.wider (w[n + 1]!).size)).modify 0 (· + q))) u v (U * (Q + X)) := by
    intro g G hg q Q hq X hX
    have two : ((Array.ofFn (n := n + 1) fun k => Fix.mul B w[k.val]! (g k.val)).modify 0 (·.wider (w[n + 1]!).size)).modify 0
        (· + q) =
        (Array.ofFn (n := n + 1) fun k => Fix.mul B w[k.val]! (g k.val)).modify 0 fun z => z.wider (w[n + 1]!).size + q := by
      ext i h1 h2 <;> simp [Array.getElem_modify]; split_ifs <;> rfl
    rw [two]
    convert near_first (n := n) (c := fun k => R * β ^ k / k.factorial * G k) Array.size_ofFn (fun i hi => ?_)
      (d := Q + (X - ∑ k ∈ range (n + 1), R * β ^ k / k.factorial * G k * u ^ k)) (fun z hz => ?_) hu using 2
    · ring
    · rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by simpa using hi)]
      simpa using Fix.holds_mul (hw i (by omega)) (hg i)
    · rw [show ∀ x : ℝ, x + (Q + (X - ∑ k ∈ range (n + 1), R * β ^ k / k.factorial * G k * u ^ k)) =
        x + (X - ∑ k ∈ range (n + 1), R * β ^ k / k.factorial * G k * u ^ k) + Q from fun x => by ring]
      refine Fix.holds_add (Fix.holds_wider hz ?_) hq
      rw [add_sub_cancel_left]
      exact (mul_le_mul_of_nonneg_right hX (by positivity)).trans left
  have rate : ∀ (g : ℕ → Fix) (G : ℕ → ℝ), (∀ k, (g k).Holds B (G k)) → ∀ X : ℝ,
      |X - ∑ k ∈ range (n + 1), R * β ^ (k + 1) / k.factorial * G (k + 1) * u ^ k| ≤ |R * β ^ (n + 1) / (n + 1).factorial * β| →
      Near (n + 1) 1 (rounded B (n + 1) ((Array.ofFn (n := n + 1) fun k => (Fix.mul B (w[k.val + 1]!) (g (k.val + 1))).times
        (k.val + 1 : Nat)).modify 0 (·.wider (Fix.mul B w[n + 1]! (Fix.mul B (e - a) (Fix.ofRat B h))).size))) u v (U * X) := by
    intro g G hg X hX
    convert near_first (n := n) (c := fun k => R * β ^ (k + 1) / k.factorial * G (k + 1)) Array.size_ofFn (fun i hi => ?_)
      (d := X - ∑ k ∈ range (n + 1), R * β ^ (k + 1) / k.factorial * G (k + 1) * u ^ k) (fun z hz => ?_) hu using 2
    · ring
    · rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by simpa using hi)]
      have := Fix.holds_times (Fix.holds_mul (hw (i + 1) (by omega)) (hg (i + 1))) (i + 1)
      convert this using 1
      · simp
      · have : ((i : ℝ) + 1) ≠ 0 := by positivity
        rw [Nat.factorial_succ]; push_cast; field_simp
    · refine Fix.holds_wider hz ?_
      rw [add_sub_cancel_left]
      exact (mul_le_mul_of_nonneg_right hX (by positivity)).trans slope
  -- The derivative turns by a quarter more.
  have T' : ‖(β * R : ℝ) * (Complex.I * Complex.exp ((θ + β * u : ℝ) * Complex.I)) - ∑ k ∈ range (n + 1),
      ((R * β ^ (k + 1) / k.factorial : ℝ) : ℂ) * (Complex.I ^ (k + 1) * Complex.exp (θ * Complex.I)) * (u : ℂ) ^ k‖ ≤
        |R * β ^ (n + 1) / (n + 1).factorial * β| := by
    have e : ((β * R : ℝ) : ℂ) * (Complex.I * Complex.exp ((θ + β * u : ℝ) * Complex.I)) - ∑ k ∈ range (n + 1),
        ((R * β ^ (k + 1) / k.factorial : ℝ) : ℂ) * (Complex.I ^ (k + 1) * Complex.exp (θ * Complex.I)) * (u : ℂ) ^ k =
        (β * Complex.I) * ((R : ℂ) * Complex.exp ((θ + β * u : ℝ) * Complex.I) - ∑ k ∈ range (n + 1),
          ((R * β ^ k / k.factorial : ℝ) : ℂ) * (Complex.I ^ k * Complex.exp (θ * Complex.I)) * (u : ℂ) ^ k) := by
      rw [mul_sub, mul_sum]
      congr 1
      · push_cast; ring
      · refine sum_congr rfl fun k _ => ?_
        push_cast; ring
    rw [e, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul _ β, mul_comm]
    exact mul_le_mul_of_nonneg_right T (abs_nonneg _)
  have cosE := Complex.exp_ofReal_mul_I_re (θ + β * u)
  have sinE := Complex.exp_ofReal_mul_I_im (θ + β * u)
  have pw : ∀ (z : ℂ) (x y : ℝ) (k : ℕ), ((x : ℂ) * z * (y : ℂ) ^ k).re = x * z.re * y ^ k ∧
      ((x : ℂ) * z * (y : ℂ) ^ k).im = x * z.im * y ^ k := fun z x y k => by
    rw [← Complex.ofReal_pow, Complex.re_mul_ofReal, Complex.im_mul_ofReal, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
    exact ⟨rfl, rfl⟩
  have Tx := (Complex.abs_re_le_norm _).trans T
  have Ty := (Complex.abs_im_le_norm _).trans T
  have Tx' := (Complex.abs_re_le_norm _).trans T'
  have Ty' := (Complex.abs_im_le_norm _).trans T'
  simp only [Complex.sub_re, Complex.sub_im, Complex.re_sum, Complex.im_sum, pw, Complex.re_ofReal_mul, Complex.im_ofReal_mul,
    Complex.I_mul_re, Complex.I_mul_im, cosE, sinE] at Tx Ty Tx' Ty'
  simp only [Prod.fst_add, Prod.snd_add, at_]
  refine ⟨⟨coord _ _ (fun k => (way k).1) _ _ c1 _ Tx, coord _ _ (fun k => (way k).2) _ _ c2 _ Ty⟩, ?_, ?_⟩
  · have := rate _ _ (fun k => (way k).1) _ Tx'
    rwa [show β * R * -Real.sin (θ + β * u) = h * ((E - A) * -(R * Real.sin (θ + β * u))) by rw [hb]; ring] at this
  · have := rate _ _ (fun k => (way k).2) _ Ty'
    rwa [show β * R * Real.cos (θ + β * u) = h * ((E - A) * (R * Real.cos (θ + β * u))) by rw [hb]; ring] at this

end Span

end LeanKernel
