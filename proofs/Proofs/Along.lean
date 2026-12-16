import Proofs.Meets

/-!
# Positions along a curve

In this file we treat a position along a curve as a number. We prove that comparing two such numbers determines which
position comes later, and whether two positions computed in different ways are equal.

## Main definitions

* `LeanKernel.Num.Is`: `x.Is r` holds when `x` is the real number `r`.

## Main statements

* `LeanKernel.Num.cmp_spec`: `x.cmp y` is the sign of the difference of the two real numbers.
* `LeanKernel.Num.same_spec`: two positions compare equal exactly when they are equal.
* `LeanKernel.Curve.At.num_spec`: a position around a closed curve is the tangent of its half angle.

## Tags

curve parameter, comparison, exact arithmetic, half-angle tangent
-/

open Polynomial

namespace LeanKernel.Num

/-- `x` is the real number `r`. -/
def Is (x : Num) (r : ℝ) : Prop := match x with
  | .quot n d => n.Fit ∧ d.Fit ∧ 0 < d.val ∧ r = n.val / d.val
  | .root x => x.Is r

theorem root_quot {x : Alg} {r : ℝ} (h : x.Is r) {n d : Surd} (hn : n.Fit) (hd : d.Fit) :
    x.cmpAt (n / d) = (SignType.sign (r - n.val / d.val) : ℤ) := by
  have q := Surd.div_spec hn hd
  rw [Alg.cmpAt_spec h q.1, q.2]

/-- Two positions computed in different ways compare equal exactly when they are equal, and otherwise the comparison
determines which comes first. There is no tolerance within which two positions are treated as one. -/
theorem cmp_spec {x y : Num} {r s : ℝ} (h : x.Is r) (k : y.Is s) : x.cmp y = (SignType.sign (r - s) : ℤ) := by
  have flip : ∀ a b : ℝ, -(SignType.sign (a - b) : ℤ) = (SignType.sign (b - a) : ℤ) := by
    intro a b; rw [← neg_sub b a, Left.sign_neg]; cases SignType.sign (b - a) <;> rfl
  cases x with
  | quot n d =>
    obtain ⟨hn, hd, d0, rfl⟩ := h
    cases y with
    | quot n' d' =>
      obtain ⟨hn', hd', d0', rfl⟩ := k
      have a := Surd.mul_fit hn hd'; have b := Surd.mul_fit hn' hd
      have c := Surd.sub_fit a.1 b.1
      change (n * d' - n' * d).sign = _
      rw [Surd.sign_spec c.1, Surd.val_sub, Surd.val_mul hn.real hd'.real, Surd.val_mul hn'.real hd.real]
      have e : n.val * d'.val - n'.val * d.val = d.val * d'.val * (n.val / d.val - n'.val / d'.val) := by field_simp
      rw [e, sign_mul, sign_pos (mul_pos d0 d0'), one_mul]
    | root y => change -(y.cmpAt (n / d)) = _; rw [root_quot k hn hd, flip]
  | root x => cases y with
    | quot n d => obtain ⟨hn, hd, d0, rfl⟩ := k; exact root_quot h hn hd
    | root y => exact Alg.cmp_spec h k

theorem same_spec {x y : Num} {r s : ℝ} (h : x.Is r) (k : y.Is s) : x.cmp y = 0 ↔ r = s := by
  have z : ∀ s : SignType, (s : ℤ) = 0 ↔ s = 0 := by decide
  rw [cmp_spec h k, z, sign_eq_zero_iff, sub_eq_zero]

end LeanKernel.Num

namespace LeanKernel.Curve.At

/-- A position around a closed curve is the tangent of its half angle. -/
theorem num_spec {c s : Surd} (hc : c.Fit) (hs : s.Fit) (on : c.val ^ 2 + s.val ^ 2 = 1) :
    ∃ t : ℝ, (At.turn c s).num.2.Is t ∧ -1 ≤ t ∧ t ≤ 1 ∧
      let k : ℝ := if (At.turn c s).num.1 then -1 else 1
      c.val = k * ((1 - t ^ 2) / (1 + t ^ 2)) ∧ s.val = k * (2 * t / (1 + t ^ 2)) := by
  have o : (1 : Surd).Fit := Surd.fit_ofRat 1
  have key : ∀ c s : ℝ, 0 ≤ c → c ^ 2 + s ^ 2 = 1 → -1 ≤ s / (1 + c) ∧ s / (1 + c) ≤ 1 ∧
      c = (1 - (s / (1 + c)) ^ 2) / (1 + (s / (1 + c)) ^ 2) ∧ s = 2 * (s / (1 + c)) / (1 + (s / (1 + c)) ^ 2) := by
    intro c s h e
    have p : 0 < 1 + c := by linarith
    have q : 1 + (s / (1 + c)) ^ 2 = 2 / (1 + c) := by field_simp; nlinarith
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [le_div_iff₀ p]; nlinarith
    · rw [div_le_iff₀ p]; nlinarith
    · rw [q]; field_simp; nlinarith
    · rw [q]; field_simp
  unfold At.num
  by_cases h : c.sign ≥ 0
  · have c0 : 0 ≤ c.val := by
      rw [Surd.sign_spec hc] at h; by_contra n; rw [sign_neg (not_le.1 n)] at h; exact absurd h (by decide)
    have a := Surd.add_fit o hc
    have k := key _ _ c0 on
    simp only [h, ite_true]
    refine ⟨s.val / (1 + c.val), ⟨hs, a.1, ?_, ?_⟩, k.1, k.2.1, by simpa using k.2.2⟩ <;> rw [Surd.val_add, Surd.val_one]
    linarith
  · have c0 : c.val ≤ 0 := by
      rw [Surd.sign_spec hc] at h; by_contra n; rw [sign_pos (not_le.1 n)] at h; exact h (by decide)
    have a := Surd.sub_fit o hc
    have k := key (-c.val) (-s.val) (by linarith) (by nlinarith)
    simp only [h, ite_false]
    refine ⟨-s.val / (1 + -c.val), ⟨(Surd.neg_fit hs).1, a.1, ?_, ?_⟩, k.1, k.2.1, ?_⟩
    · rw [Surd.val_sub, Surd.val_one]; linarith
    · rw [Surd.val_sub, Surd.val_one, Surd.val_neg, sub_eq_add_neg]
    · simp only [ite_true]; exact ⟨by linarith [k.2.2.1], by linarith [k.2.2.2]⟩

end LeanKernel.Curve.At
