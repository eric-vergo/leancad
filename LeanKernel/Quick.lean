/-!
# Arithmetic that Lean's kernel computes in a few steps

Lean's kernel computes `+`, `*`, `gcd` and comparisons of natural numbers at once, whatever their size, but it unfolds those of integers
and rationals down to them, instance by instance, which costs it far more than the numbers do. In this file we define the same operations
on integers and rationals with as little as possible to unfold, and prove that each is equal to Lean's own.

They take an integer apart by its sign, which copies a large one in compiled code. So compiled code runs Lean's own operations in their
place, by those proofs (`@[csimp]`).

## Main definitions

* `LeanKernel.Quick.intLe`, `LeanKernel.Quick.ratLe`: comparisons, which `open scoped LeanKernel.Quick` makes those that `if` and
  `decide` use.
* `LeanKernel.Quick.ratEq`: equality of rationals, likewise.
* `LeanKernel.Quick.radd`, `LeanKernel.Quick.rmul`: the sum and the product of two rationals.

## Tags

kernel reduction, rational arithmetic
-/

namespace LeanKernel.Quick

/-! ### Comparisons -/

/-- `intLe a b` is `a ≤ b` on the integers, from one comparison of natural numbers. -/
def intLe : Int → Int → Bool
  | .ofNat m, .ofNat n => Nat.ble m n
  | .ofNat _, .negSucc _ => false
  | .negSucc _, .ofNat _ => true
  | .negSucc m, .negSucc n => Nat.ble n m

theorem intLe_iff (a b : Int) : intLe a b = true ↔ a ≤ b := by
  cases a <;> cases b <;> simp [intLe, Int.negSucc_eq] <;> omega

/-- The four cases of `ratLe`, by the signs of the numerators. -/
theorem ratLe_cases (m n c d : Nat) (hc : 0 < c) (hd : 0 < d) :
    ((m:Int) * d ≤ (n:Int) * c ↔ Nat.mul m d ≤ Nat.mul n c) ∧ ¬ ((m:Int) * d ≤ -((n:Int)+1) * c) ∧
    (-((m:Int)+1) * d ≤ (n:Int) * c) ∧ (-((m:Int)+1) * d ≤ -((n:Int)+1) * c ↔ Nat.mul (Nat.succ n) c ≤ Nat.mul (Nat.succ m) d) := by
  have e1 : ((Nat.mul m d : Nat) : Int) = (m:Int) * d := Int.natCast_mul m d
  have e2 : ((Nat.mul n c : Nat) : Int) = (n:Int) * c := Int.natCast_mul n c
  have e3 : ((Nat.mul (Nat.succ n) c : Nat) : Int) = ((n:Int)+1) * c := by
    show ((Nat.succ n * c : Nat) : Int) = _; rw [Int.natCast_mul]; rfl
  have e4 : ((Nat.mul (Nat.succ m) d : Nat) : Int) = ((m:Int)+1) * d := by
    show ((Nat.succ m * d : Nat) : Int) = _; rw [Int.natCast_mul]; rfl
  have p3 : 0 < Nat.mul (Nat.succ n) c := Nat.mul_pos (Nat.succ_pos n) hc
  have p4 : 0 < Nat.mul (Nat.succ m) d := Nat.mul_pos (Nat.succ_pos m) hd
  rw [Int.neg_mul, Int.neg_mul, ← e1, ← e2, ← e3, ← e4]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

/-- `ratLe a b` is `a ≤ b` on the rationals. -/
def ratLe : Rat → Rat → Bool
  | ⟨.ofNat m, c, _, _⟩, ⟨.ofNat n, d, _, _⟩ => Nat.ble (Nat.mul m d) (Nat.mul n c)
  | ⟨.ofNat _, _, _, _⟩, ⟨.negSucc _, _, _, _⟩ => false
  | ⟨.negSucc _, _, _, _⟩, ⟨.ofNat _, _, _, _⟩ => true
  | ⟨.negSucc m, c, _, _⟩, ⟨.negSucc n, d, _, _⟩ => Nat.ble (Nat.mul (Nat.succ n) c) (Nat.mul (Nat.succ m) d)

theorem ratLe_iff (a b : Rat) : ratLe a b = true ↔ a ≤ b := by
  rw [Rat.le_iff]
  match a, b with
  | ⟨.ofNat m, c, hc, _⟩, ⟨.ofNat n, d, hd, _⟩ =>
    exact Nat.ble_eq.to_iff.trans (ratLe_cases m n c d (Nat.pos_of_ne_zero hc) (Nat.pos_of_ne_zero hd)).1.symm
  | ⟨.ofNat m, c, hc, _⟩, ⟨.negSucc n, d, hd, _⟩ =>
    have h := (ratLe_cases m n c d (Nat.pos_of_ne_zero hc) (Nat.pos_of_ne_zero hd)).2.1
    simp only [ratLe, Int.negSucc_eq]; exact ⟨nofun, fun k => absurd k h⟩
  | ⟨.negSucc m, c, hc, _⟩, ⟨.ofNat n, d, hd, _⟩ =>
    have h := (ratLe_cases m n c d (Nat.pos_of_ne_zero hc) (Nat.pos_of_ne_zero hd)).2.2.1
    simp only [ratLe, Int.negSucc_eq]; exact ⟨fun _ => h, fun _ => trivial⟩
  | ⟨.negSucc m, c, hc, _⟩, ⟨.negSucc n, d, hd, _⟩ =>
    have h := (ratLe_cases m n c d (Nat.pos_of_ne_zero hc) (Nat.pos_of_ne_zero hd)).2.2.2
    simp only [ratLe, Int.negSucc_eq]; exact Nat.ble_eq.to_iff.trans h.symm

/-- The comparison of integers that compiled code runs for `intLe`. -/
def intLeBig (a b : Int) : Bool := @decide (a ≤ b) (Int.decLe a b)

@[csimp] theorem intLe_eq_big : @intLe = @intLeBig := by
  funext a b; rw [Bool.eq_iff_iff, intLe_iff]; exact decide_eq_true_iff.symm

/-- The comparison of rationals that compiled code runs for `ratLe`. -/
def ratLeBig (a b : Rat) : Bool := @decide (a ≤ b) (Rat.instDecidableLe a b)

@[csimp] theorem ratLe_eq_big : @ratLe = @ratLeBig := by
  funext a b; rw [Bool.eq_iff_iff, ratLe_iff]; exact decide_eq_true_iff.symm

scoped instance (priority := high) intDecLe (a b : Int) : Decidable (a ≤ b) :=
  match h : intLe a b with
  | true => .isTrue ((intLe_iff a b).1 h)
  | false => .isFalse fun k => by simp [(intLe_iff a b).2 k] at h

scoped instance (priority := high) intDecLt (a b : Int) : Decidable (a < b) :=
  match h : intLe b a with
  | true => .isFalse (Int.not_lt.2 ((intLe_iff b a).1 h))
  | false => .isTrue (Int.not_le.1 fun k => by simp [(intLe_iff b a).2 k] at h)

scoped instance (priority := high) ratDecLe (a b : Rat) : Decidable (a ≤ b) :=
  match h : ratLe a b with
  | true => .isTrue ((ratLe_iff a b).1 h)
  | false => .isFalse fun k => by simp [(ratLe_iff a b).2 k] at h

scoped instance (priority := high) ratDecLt (a b : Rat) : Decidable (a < b) :=
  match h : ratLe b a with
  | true => .isFalse (Rat.not_lt.2 ((ratLe_iff b a).1 h))
  | false => .isTrue (Rat.not_le.1 fun k => by simp [(ratLe_iff b a).2 k] at h)

/-! ### Equality -/

/-- `ratEq a b` is `a = b` on the rationals, from their numerators and denominators. Lean's own instance carries its
answer along the equations of the four fields. Lean's kernel can drop such a step only where it finds the two sides
equal, and to find that it compares them unevaluated, which can take exponentially many steps. -/
def ratEq : Rat → Rat → Bool
  | ⟨.ofNat m, c, _, _⟩, ⟨.ofNat n, d, _, _⟩ => Nat.beq m n && Nat.beq c d
  | ⟨.negSucc m, c, _, _⟩, ⟨.negSucc n, d, _, _⟩ => Nat.beq m n && Nat.beq c d
  | _, _ => false

theorem ratEq_iff (a b : Rat) : ratEq a b = true ↔ a = b := by
  have h : a = b ↔ a.num = b.num ∧ a.den = b.den := ⟨fun h => h ▸ ⟨rfl, rfl⟩, fun h => Rat.ext h.1 h.2⟩
  rw [h]
  obtain ⟨m, c, _, _⟩ := a
  obtain ⟨n, d, _, _⟩ := b
  cases m <;> cases n <;> simp only [ratEq, Bool.and_eq_true, Nat.beq_eq, Int.ofNat.injEq, Int.negSucc.injEq, reduceCtorEq,
    false_and]

/-- The equality of rationals that compiled code runs for `ratEq`. -/
def ratEqBig (a b : Rat) : Bool := @decide (a = b) (instDecidableEqRat a b)

@[csimp] theorem ratEq_eq_big : @ratEq = @ratEqBig := by
  funext a b; rw [Bool.eq_iff_iff, ratEq_iff]; exact decide_eq_true_iff.symm

scoped instance (priority := high) ratDecEq : DecidableEq Rat := fun a b =>
  match h : ratEq a b with
  | true => .isTrue ((ratEq_iff a b).1 h)
  | false => .isFalse fun k => by simp [(ratEq_iff a b).2 k] at h

/-! ### Sums and products -/

/-- `nabs a` is the size of the integer `a`. -/
def nabs : Int → Nat
  | .ofNat m => m
  | .negSucc m => Nat.succ m

/-- `imul a b` is `a * b` on the integers, from one product of natural numbers. -/
def imul : Int → Int → Int
  | .ofNat m, .ofNat n => .ofNat (Nat.mul m n)
  | .ofNat m, .negSucc n => .negOfNat (Nat.mul m (Nat.succ n))
  | .negSucc m, .ofNat n => .negOfNat (Nat.mul (Nat.succ m) n)
  | .negSucc m, .negSucc n => .ofNat (Nat.mul (Nat.succ m) (Nat.succ n))

/-- `iadd a b` is `a + b` on the integers, from one or two operations on natural numbers. -/
def iadd : Int → Int → Int
  | .ofNat m, .ofNat n => .ofNat (Nat.add m n)
  | .ofNat m, .negSucc n => bif Nat.ble (Nat.succ n) m then .ofNat (Nat.sub m (Nat.succ n)) else .negSucc (Nat.sub n m)
  | .negSucc m, .ofNat n => bif Nat.ble (Nat.succ m) n then .ofNat (Nat.sub n (Nat.succ m)) else .negSucc (Nat.sub m n)
  | .negSucc m, .negSucc n => .negSucc (Nat.succ (Nat.add m n))

/-- `idiv p d` is `p / d`, where `d` divides `p` (`idiv_eq`). -/
def idiv : Int → Nat → Int
  | .ofNat m, d => .ofNat (Nat.div m d)
  | .negSucc m, d => .negOfNat (Nat.div (Nat.succ m) d)

theorem nabs_eq (a : Int) : nabs a = a.natAbs := by cases a <;> rfl

@[csimp] theorem nabs_eq_natAbs : @nabs = @Int.natAbs := funext nabs_eq

theorem imul_eq (a b : Int) : imul a b = a * b := by cases a <;> cases b <;> rfl

theorem iadd_eq (a b : Int) : iadd a b = a + b := by
  cases a <;> cases b
  · rfl
  · rename_i m n
    show (bif Nat.ble (n + 1) m then _ else _) = _
    cases h : Nat.ble (n + 1) m
    · have : ¬ n + 1 ≤ m := fun k => by simp [Nat.ble_eq_true_of_le k] at h
      show Int.negSucc (n - m) = Int.ofNat m + Int.negSucc n
      rw [Int.negSucc_eq, Int.negSucc_eq]; simp only [Int.ofNat_eq_natCast]; omega
    · have := Nat.le_of_ble_eq_true h
      show Int.ofNat (m - (n + 1)) = Int.ofNat m + Int.negSucc n
      rw [Int.negSucc_eq]; simp only [Int.ofNat_eq_natCast]; omega
  · rename_i m n
    show (bif Nat.ble (m + 1) n then _ else _) = _
    cases h : Nat.ble (m + 1) n
    · have : ¬ m + 1 ≤ n := fun k => by simp [Nat.ble_eq_true_of_le k] at h
      show Int.negSucc (m - n) = Int.negSucc m + Int.ofNat n
      rw [Int.negSucc_eq, Int.negSucc_eq]; simp only [Int.ofNat_eq_natCast]; omega
    · have := Nat.le_of_ble_eq_true h
      show Int.ofNat (n - (m + 1)) = Int.negSucc m + Int.ofNat n
      rw [Int.negSucc_eq]; simp only [Int.ofNat_eq_natCast]; omega
  · rfl

theorem idiv_eq (p : Int) (g : Nat) (h : (g : Int) ∣ p) : idiv p g = p / g := by
  rw [← Int.tdiv_eq_ediv_of_dvd h]; cases p <;> rfl

theorem idiv_gcd (p : Int) (q : Nat) : idiv p (Nat.gcd (nabs p) q) = p / (p.natAbs.gcd q : Nat) := by
  rw [nabs_eq]; exact idiv_eq _ _ (Int.dvd_natAbs.1 (Int.ofNat_dvd.2 (Nat.gcd_dvd_left ..)))

/-- `lowest p q` is `p / q` in lowest terms. -/
def lowest (p : Int) (q : Nat) (h : q ≠ 0) : Rat :=
  let g := Nat.gcd (nabs p) q
  ⟨idiv p g, Nat.div q g, by
    have k := (Rat.normalize p q h).den_nz
    rw [Rat.normalize_eq] at k; show q / Nat.gcd (nabs p) q ≠ 0; rw [nabs_eq]; exact k, by
    have k := (Rat.normalize p q h).reduced
    rw [Rat.normalize_eq] at k; show (idiv p (Nat.gcd (nabs p) q)).natAbs.Coprime (q / Nat.gcd (nabs p) q)
    rw [idiv_gcd, nabs_eq]; exact k⟩

theorem lowest_eq (p : Int) (q : Nat) (h : q ≠ 0) : lowest p q h = Rat.normalize p q h := by
  rw [Rat.normalize_eq]
  exact Rat.ext (idiv_gcd p q) (by show q / Nat.gcd (nabs p) q = _; rw [nabs_eq])

theorem whole_eq (p : Int) (h : (1 : Nat) ≠ 0) : Rat.ofInt p = Rat.normalize p 1 h := Rat.mk_eq_normalize ..

/-- `isZero a` is whether the rational `a` is zero. -/
def isZero (a : Rat) : Bool := Nat.beq (nabs a.num) 0

theorem isZero_iff (a : Rat) : isZero a = true ↔ a = 0 := by
  unfold isZero; rw [nabs_eq]
  exact ⟨fun h => Rat.num_eq_zero.1 (Int.natAbs_eq_zero.1 (Nat.eq_of_beq_eq_true h)), fun h => by subst h; rfl⟩

/-- `rmul a b` is `a * b` on the rationals (`rmul_eq`), with one greatest common divisor, and none where both are whole or one is zero. -/
def rmul (a b : Rat) : Rat :=
  bif isZero a || isZero b then 0 else
  bif Nat.beq (Nat.mul a.den b.den) 1 then Rat.ofInt (imul a.num b.num) else
    lowest (imul a.num b.num) (Nat.mul a.den b.den) (Nat.mul_ne_zero a.den_nz b.den_nz)

/-- `radd a b` is `a + b` on the rationals (`radd_eq`), with one greatest common divisor, and none where both are whole or one is zero. -/
def radd (a b : Rat) : Rat :=
  bif isZero a then b else bif isZero b then a else
  bif Nat.beq (Nat.mul a.den b.den) 1 then Rat.ofInt (iadd a.num b.num) else
    lowest (iadd (imul a.num (.ofNat b.den)) (imul b.num (.ofNat a.den))) (Nat.mul a.den b.den) (Nat.mul_ne_zero a.den_nz b.den_nz)

theorem one_one {m n : Nat} (h : Nat.beq (Nat.mul m n) 1 = true) : m = 1 ∧ n = 1 :=
  ⟨Nat.eq_one_of_mul_eq_one_right (Nat.eq_of_beq_eq_true h), Nat.eq_one_of_mul_eq_one_left (Nat.eq_of_beq_eq_true h)⟩

theorem rmul_eq (a b : Rat) : rmul a b = a * b := by
  unfold rmul
  cases p : isZero a
  case true => rw [(isZero_iff a).1 p]; exact (Rat.zero_mul b).symm
  cases q : isZero b
  case true => rw [(isZero_iff b).1 q]; exact (Rat.mul_zero a).symm
  rw [Bool.or_false, Bool.cond_false]
  cases h : Nat.beq (Nat.mul a.den b.den) 1
  · change lowest _ _ (Nat.mul_ne_zero a.den_nz b.den_nz) = _
    rw [lowest_eq, imul_eq, Rat.mul_def]
  · obtain ⟨h, k⟩ := one_one h
    show Rat.ofInt _ = _
    rw [imul_eq, Rat.mul_def, whole_eq _ Nat.one_ne_zero]; simp only [h, k]

theorem radd_eq (a b : Rat) : radd a b = a + b := by
  unfold radd
  cases p : isZero a
  case true => rw [(isZero_iff a).1 p]; exact (Rat.zero_add b).symm
  cases q : isZero b
  case true => rw [(isZero_iff b).1 q]; exact (Rat.add_zero a).symm
  rw [Bool.cond_false, Bool.cond_false]
  cases h : Nat.beq (Nat.mul a.den b.den) 1
  · change lowest _ _ (Nat.mul_ne_zero a.den_nz b.den_nz) = _
    rw [lowest_eq, iadd_eq, imul_eq, imul_eq, Rat.add_def]; rfl
  · obtain ⟨h, k⟩ := one_one h
    show Rat.ofInt _ = _
    rw [iadd_eq, Rat.add_def, whole_eq _ Nat.one_ne_zero]; simp only [h, k, Int.natCast_one, Int.mul_one]

@[csimp] theorem rmul_eq_mul : @rmul = @Rat.mul := funext fun a => funext fun b => rmul_eq a b

@[csimp] theorem radd_eq_add : @radd = @Rat.add := funext fun a => funext fun b => radd_eq a b

end LeanKernel.Quick
