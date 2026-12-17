/-
**What `ratio?` asks first only saves time**: a product that is a square always leaves over what a square may, by each of
the numbers `residues` is made of; so a square is never turned away, and `ratio?` finds every ratio of two roots it is asked.
-/
import Proofs.Sign

namespace LeanKernel.Flat

/-- By one number `p` that `residues` is a multiple of, whose table has the bits of every square: a square passes. -/
theorem passes {p squares : ℕ} (hp : 0 < p) (hR : p ∣ residues) (table : ∀ x < p, squares.testBit (x * x % p) = true)
    {n m k : ℕ} (h : n * m = k * k) : squares.testBit (n % residues % p * (m % residues % p) % p) = true := by
  rw [Nat.mod_mod_of_dvd _ hR, Nat.mod_mod_of_dvd _ hR, ← Nat.mul_mod, h, Nat.mul_mod]
  exact table _ (Nat.mod_lt _ hp)

/-- **A square always may be one**, by `mayBeSquare`. -/
theorem mayBeSquare_of_sq {n m k : ℕ} (h : n * m = k * k) : mayBeSquare (n % residues) (m % residues) = true := by
  simp only [mayBeSquare, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
  refine ⟨passes (by norm_num) (by decide) (by decide) h, passes (by norm_num) (by decide) (by decide) h,
    passes (by norm_num) (by decide) (by decide) h, passes (by norm_num) (by decide) (by decide) h,
    passes (by norm_num) (by decide) (by decide) h, passes (by norm_num) (by decide) (by decide) h,
    passes (by norm_num) (by decide) (by decide) h, passes (by norm_num) (by decide) (by decide) h⟩

/-- **`ratio?` finds the ratio of two roots whenever there is one**, past where every square factor is taken out already
(`told`): `√n = (k / m) √m` with `k = √(n m)`. -/
theorem ratio_complete {n m k : ℕ} (big : ¬(n < told ∧ m < told)) (hm : m ≠ 0) (h : n * m = k * k) :
    ratio? n m = some (mkRat k m) := by
  have root : isqrt (k * k) = k := by
    obtain ⟨lo, hi⟩ := isqrt_spec (k * k)
    apply le_antisymm
    · exact Nat.mul_self_le_mul_self_iff.1 lo
    · exact Nat.lt_succ_iff.1 (Nat.mul_self_lt_mul_self_iff.1 hi)
  unfold ratio?
  rw [if_neg (by simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', not_or]; exact
    ⟨⟨big, hm⟩, by rw [mayBeSquare_of_sq h]; decide⟩)]
  simp only [h, root, if_true]

end LeanKernel.Flat
