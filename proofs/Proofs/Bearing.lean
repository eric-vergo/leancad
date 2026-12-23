import Proofs.ArcSeries

/-!
# The kernel's quotients and angles

In this file we prove that `Fix.over?` encloses a quotient, and that `Fix.angle` encloses an angle of the direction that it is
given.

## Main statements

* `LeanKernel.Fix.over_spec`: quotients.
* `LeanKernel.Fix.angle_spec`: angles.

## Tags

quotient, angle, arc tangent, enclosure
-/

namespace LeanKernel

/-- An angle of a direction to the right, from the arc tangent of its slope. -/
theorem polar_right {X Y : ℝ} (h : 0 < X) :
    X = √(X * X + Y * Y) * Real.cos (Real.arctan (Y / X)) ∧ Y = √(X * X + Y * Y) * Real.sin (Real.arctan (Y / X)) := by
  have e : √(X * X + Y * Y) = X * √(1 + (Y / X) ^ 2) := by
    rw [show X * X + Y * Y = X ^ 2 * (1 + (Y / X) ^ 2) by field_simp, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq h.le]
  have p : √(1 + (Y / X) ^ 2) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  rw [Real.cos_arctan, Real.sin_arctan, e]
  constructor <;> field_simp

namespace Fix

variable {b : ℕ} {u v a : Fix} {x y : ℝ}

theorem holds_pi : (pi b).Holds b Real.pi := holds_ofIv (Iv.piTo_spec b)

/-- The lower end of an enclosure is in it. -/
theorem holds_lo (h : u.lo ≤ u.hi) : u.Holds b ((u.lo : ℝ) / 2 ^ b) := by
  have p := two_pos b
  exact ⟨(div_mul_cancel₀ _ p.ne').ge, by rw [div_mul_cancel₀ _ p.ne']; exact_mod_cast h⟩

theorem ediv_le {z d : ℤ} (hd : 0 < d) : ((z / d : ℤ) : ℝ) * d ≤ z := by
  exact_mod_cast Int.ediv_mul_le z hd.ne'

/-- What `Fix.over?` gives where the divisor is above zero. -/
def quot (b : ℕ) (u v : Fix) : Fix :=
  let least := u.lo * 2 ^ b; let most := u.hi * 2 ^ b
  ⟨least / (if least ≥ 0 then v.hi else v.lo), -(-most / (if most ≥ 0 then v.lo else v.hi))⟩

theorem over_eq (b : ℕ) (u v : Fix) : u.over? b v =
    if v.lo > 0 then some (quot b u v) else if v.hi < 0 then some (quot b u.neg v.neg) else none := rfl

/-- The quotient by a number above zero. -/
theorem over_pos (h : u.Holds b x) (k : v.Holds b y) (l : 0 < v.lo) :
    (quot b u v).Holds b (x / y) := by
  unfold quot
  have p := two_pos b
  have l0 : (0 : ℝ) < v.lo := by exact_mod_cast l
  have y0 : 0 < y * 2 ^ b := l0.trans_le k.1
  have h0 : (0 : ℝ) < v.hi := y0.trans_le k.2
  have h0' : 0 < v.hi := by exact_mod_cast h0
  have e : x / y * 2 ^ b * (y * 2 ^ b) = x * 2 ^ b * 2 ^ b := by
    have : y ≠ 0 := by rintro rfl; simp at y0
    field_simp
  -- A bound of the quotient from one of its product with the divisor.
  constructor
  · dsimp only
    refine le_of_mul_le_mul_right ?_ y0
    rw [e]
    have h1 : (u.lo : ℝ) * 2 ^ b ≤ x * 2 ^ b * 2 ^ b := mul_le_mul_of_nonneg_right h.1 p.le
    split_ifs with s
    · have q := ediv_le (z := u.lo * 2 ^ b) h0'
      have q0 : (0 : ℝ) ≤ ((u.lo * 2 ^ b / v.hi : ℤ) : ℝ) := by exact_mod_cast Int.ediv_nonneg s h0'.le
      push_cast at q
      nlinarith [mul_le_mul_of_nonneg_left k.2 q0]
    · have q := ediv_le (z := u.lo * 2 ^ b) l
      have q0 : ((u.lo * 2 ^ b / v.lo : ℤ) : ℝ) ≤ 0 := by
        exact_mod_cast (Int.ediv_neg_of_neg_of_pos (not_le.1 s) l).le
      push_cast at q
      nlinarith [mul_le_mul_of_nonpos_left k.1 q0]
  · dsimp only
    refine le_of_mul_le_mul_right ?_ y0
    rw [e]
    have h1 : x * 2 ^ b * 2 ^ b ≤ (u.hi : ℝ) * 2 ^ b := mul_le_mul_of_nonneg_right h.2 p.le
    split_ifs with s
    · have q := ediv_le (z := -(u.hi * 2 ^ b)) l
      have q0 : ((-(u.hi * 2 ^ b) / v.lo : ℤ) : ℝ) ≤ 0 := by
        have : -(u.hi * 2 ^ b) / v.lo ≤ 0 := by
          have := Int.ediv_le_ediv l (Int.neg_nonpos_of_nonneg s); simpa using this
        exact_mod_cast this
      push_cast at q ⊢
      nlinarith [mul_le_mul_of_nonpos_left k.1 q0]
    · have q := ediv_le (z := -(u.hi * 2 ^ b)) h0'
      have q0 : (0 : ℝ) ≤ ((-(u.hi * 2 ^ b) / v.hi : ℤ) : ℝ) := by
        exact_mod_cast Int.ediv_nonneg (Int.neg_nonneg.2 (not_le.1 s).le) h0'.le
      push_cast at q ⊢
      nlinarith [mul_le_mul_of_nonneg_left k.2 q0]

/-- `Fix.over?` encloses the quotient, and gives one only by a number whose sign is known. -/
theorem over_spec (h : u.Holds b x) (k : v.Holds b y) (e : u.over? b v = some a) : a.Holds b (x / y) ∧ (0 < v.lo ∨ v.hi < 0) := by
  rw [over_eq] at e
  split_ifs at e with c d <;> obtain rfl := Option.some.inj e
  · exact ⟨over_pos h k c, .inl c⟩
  · refine ⟨?_, .inr d⟩
    rw [← neg_div_neg_eq]
    exact over_pos (holds_neg h) (holds_neg k) (by simpa [neg] using d)

/-- The arc tangent of any rational number. -/
theorem arctan_one (q : ℚ) (n : ℕ) : (if q < 0 then -(Iv.atan (-q) n) else Iv.atan q n).Holds (Real.arctan q) := by
  split_ifs with c
  · have := Iv.holds_neg (Iv.atan_spec (x := -q) n (by linarith))
    simpa using this
  · exact Iv.atan_spec n (not_lt.1 c)

/-- The arc tangent as `Fix.angle` takes it. -/
def tang (b : ℕ) (u : Fix) : Fix :=
  let one_ := fun (q : ℚ) => if q < 0 then -(Iv.atan (-q) b) else Iv.atan q b
  let t := u.toIv b
  ofIv b ⟨(one_ t.lo).lo, (one_ t.hi).hi⟩

theorem tang_spec (h : u.Holds b x) : (tang b u).Holds b (Real.arctan x) := by
  have k := holds_toIv h
  exact holds_ofIv ⟨(arctan_one _ b).1.trans (Real.arctan_strictMono.monotone k.1),
    (Real.arctan_strictMono.monotone k.2).trans (arctan_one _ b).2⟩

theorem angle_eq (b : ℕ) (u v : Fix) : angle b u v =
    if (if v.mid < 0 then -v.mid else v.mid) ≤ (if u.mid < 0 then -u.mid else u.mid) then
      (v.over? b u).bind fun t => some (if u.lo > 0 then tang b t else if v.mid ≥ 0 then tang b t + pi b else tang b t - pi b)
    else (u.over? b v).bind fun t => some ((if v.lo > 0 then (pi b).parts 2 else ((pi b).parts 2).neg) - tang b t) := rfl

/-- `Fix.angle` encloses an angle of the direction, which is not zero. -/
theorem angle_spec (h : u.Holds b x) (k : v.Holds b y) (e : angle b u v = some a) :
    ∃ θ, a.Holds b θ ∧ x = √(x * x + y * y) * Real.cos θ ∧ y = √(x * x + y * y) * Real.sin θ := by
  rw [angle_eq] at e
  have p := two_pos b
  generalize (if v.mid < 0 then -v.mid else v.mid) = m1, (if u.mid < 0 then -u.mid else u.mid) = m2 at e
  by_cases c : m1 ≤ m2
  · rw [ite_eq_left c] at e
    obtain ⟨t, ht, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨q, s⟩ := over_spec k h ht
    have A := tang_spec q
    have e := Option.some.inj e
    split_ifs at e with c1 c2 <;> subst e
    · exact ⟨_, A, polar_right (by have : (0 : ℝ) < u.lo := by exact_mod_cast c1
                                   exact pos_of_mul_pos_left (this.trans_le h.1) p.le)⟩
    all_goals
      have s : u.hi < 0 := s.resolve_left c1
      have x0 : x < 0 := by
        have : (u.hi : ℝ) < 0 := by exact_mod_cast s
        by_contra g
        linarith [h.2, mul_nonneg (not_lt.1 g) p.le]
      obtain ⟨r1, r2⟩ := polar_right (Y := -y) (neg_pos.2 x0)
      rw [neg_div_neg_eq, neg_mul_neg, neg_mul_neg] at r1 r2
    · refine ⟨_, holds_add A holds_pi, ?_, ?_⟩
      · rw [Real.cos_add_pi]; linarith
      · rw [Real.sin_add_pi]; linarith
    · refine ⟨_, holds_sub A holds_pi, ?_, ?_⟩
      · rw [Real.cos_sub_pi]; linarith
      · rw [Real.sin_sub_pi]; linarith
  · rw [ite_eq_right c] at e
    obtain ⟨t, ht, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨q, s⟩ := over_spec h k ht
    have A := tang_spec q
    have half : ((pi b).parts 2).Holds b (Real.pi / 2) := by exact_mod_cast holds_parts (n := 2) holds_pi (by norm_num)
    have e := Option.some.inj e
    split_ifs at e with c1 <;> subst e
    · have y0 : 0 < y := by
        have : (0 : ℝ) < v.lo := by exact_mod_cast c1
        exact pos_of_mul_pos_left (this.trans_le k.1) p.le
      obtain ⟨r1, r2⟩ := polar_right (Y := x) y0
      rw [add_comm (y * y)] at r1 r2
      exact ⟨_, holds_sub half A, by rwa [Real.cos_pi_div_two_sub], by rwa [Real.sin_pi_div_two_sub]⟩
    · have s : v.hi < 0 := s.resolve_left c1
      have y0 : y < 0 := by
        have : (v.hi : ℝ) < 0 := by exact_mod_cast s
        by_contra g
        linarith [k.2, mul_nonneg (not_lt.1 g) p.le]
      obtain ⟨r1, r2⟩ := polar_right (Y := -x) (neg_pos.2 y0)
      rw [neg_div_neg_eq, neg_mul_neg, neg_mul_neg, add_comm (y * y)] at r1 r2
      refine ⟨_, holds_sub (holds_neg half) A, ?_, ?_⟩
      · rw [show -(Real.pi / 2) - Real.arctan (x / y) = Real.pi / 2 - Real.arctan (x / y) - Real.pi by ring, Real.cos_sub_pi,
          Real.cos_pi_div_two_sub]; linarith
      · rw [show -(Real.pi / 2) - Real.arctan (x / y) = Real.pi / 2 - Real.arctan (x / y) - Real.pi by ring, Real.sin_sub_pi,
          Real.sin_pi_div_two_sub]; linarith

end Fix

end LeanKernel
