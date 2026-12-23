import Proofs.Bearing
import Proofs.Loft
import Proofs.LegMeets
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle

/-!
# Closed curves of lines and arcs, in enclosures

In this file we say when the kernel's pieces hold a closed curve of lines and arcs, and what becomes of it when a piece is cut or
the curve is run the other way.

## Main definitions

* `LeanKernel.Loft.onCircle`: the point of a circle at an angle.
* `LeanKernel.Loft.HeldCurve`: the numbers of an array of pieces hold a closed curve.
* `LeanKernel.Loft.dots`: the points of such a curve.

## Main statements

* `LeanKernel.Loft.legPoints_onCircle`: an arc of an outline is a piece between two angles.
* `LeanKernel.Loft.HeldCurve.back`: the curve the other way.
* `LeanKernel.Loft.dots_circle`: arcs of one circle that follow each other the same way, and close, are the whole circle.

## Tags

arc, circle, closed curve, enclosure
-/

open Set

namespace LeanKernel.Loft

open Spec Planar

local notation "B" => Loft.Outline.bits

/-! ### Angles on a circle -/

/-- The point of the circle of radius `R` about `c` at the angle `θ`. -/
noncomputable def onCircle (c : ℝ × ℝ) (R θ : ℝ) : ℝ × ℝ := c + (R * Real.cos θ, R * Real.sin θ)

theorem at_arc (c : ℝ × ℝ) (R a e s : ℝ) : (Piece.arc c R a e).at_ s = onCircle c R (a + s * (e - a)) := rfl

theorem onCircle_add (c : ℝ × ℝ) (R α θ : ℝ) : c + rot θ (onCircle c R α - c) = onCircle c R (α + θ) := by
  simp only [onCircle, rot, add_sub_cancel_left, Real.cos_add, Real.sin_add]
  ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> ring

theorem onCircle_period (c : ℝ × ℝ) (R α : ℝ) (m : ℤ) : onCircle c R (α + m * (2 * Real.pi)) = onCircle c R α := by
  simp only [onCircle, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

theorem onCircle_inj {c : ℝ × ℝ} {R α β : ℝ} (R0 : R ≠ 0) (h : onCircle c R α = onCircle c R β) : ∃ m :
    ℤ, α = β + m * (2 * Real.pi) := by
  simp only [onCircle, add_right_inj, Prod.mk.injEq, mul_right_inj' R0] at h
  obtain ⟨m, hm⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj h.1 h.2)
  exact ⟨m, by linarith⟩

theorem exists_onCircle (c p : ℝ × ℝ) : ∃ θ, onCircle c √(dsq c p) θ = p := by
  refine ⟨Complex.arg ⟨p.1 - c.1, p.2 - c.2⟩, ?_⟩
  have n : √(dsq c p) = ‖(⟨p.1 - c.1, p.2 - c.2⟩ : ℂ)‖ := by rw [Complex.norm_def, Complex.normSq_mk]; rfl
  rw [onCircle, n, Complex.norm_mul_cos_arg, Complex.norm_mul_sin_arg]
  ext <;> simp

/-- An arc of an outline, from the angle `α` to the angle `ε`, which are up to a whole turn apart, the way that it runs. -/
theorem legPoints_onCircle {c q : Solid.P2} {w : Bool} {R α ε : ℝ} (R0 : R ≠ 0)
    (h : if w then 0 < ε - α ∧ ε - α ≤ 2 * Real.pi else 0 < α - ε ∧ α - ε ≤ 2 * Real.pi) (hq : onCircle (pt2 c) R ε = pt2 q) :
    legPoints (onCircle (pt2 c) R α) (.arc c w q) = (Piece.arc (pt2 c) R α ε).at_ '' Icc 0 1 := by
  obtain ⟨σ, hσ, hw⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ σ = if w then 1 else -1 := ⟨_, by cases w <;> simp, rfl⟩
  have ss : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have h : 0 < σ * (ε - α) ∧ σ * (ε - α) ≤ 2 * Real.pi := by
    cases w <;> simp only [Bool.false_eq_true, ite_true, ite_false] at h hw <;> subst hw <;> constructor <;> linarith [h.1, h.2]
  generalize hD : σ * (ε - α) = D at h
  have hε : ε = α + σ * D := by rw [← hD, ← mul_assoc, ss]; ring
  simp only [legPoints, ← hw]
  ext x
  simp only [mem_ofPred_eq, mem_image, onCircle_add]
  constructor
  · rintro ⟨Θ, hΘ, e, θ, hθ, rfl⟩
    have : Θ = D := by
      obtain ⟨m, hm⟩ := onCircle_inj R0 (e.trans (hq.symm.trans (by rw [hε])))
      have hm : Θ - D = σ * m * (2 * Real.pi) := by
        have : σ * (σ * Θ) = σ * (σ * D + m * (2 * Real.pi)) := by congr 1; linarith
        rw [← mul_assoc, ss, mul_add, ← mul_assoc, ss] at this
        linarith
      have m0 : m = 0 := by
        have l1 : |Θ - D| < 2 * Real.pi := abs_lt.2 ⟨by linarith [hΘ.1, h.2], by linarith [hΘ.2, h.1]⟩
        have s1 : |σ| = 1 := by rcases hσ with rfl | rfl <;> simp
        rw [hm, abs_mul, abs_mul, s1, one_mul, abs_of_pos Real.two_pi_pos] at l1
        have : |(m : ℝ)| < 1 := by
          by_contra g
          nlinarith [Real.two_pi_pos, not_lt.1 g]
        exact Int.abs_lt_one_iff.1 (by exact_mod_cast this)
      rw [m0] at hm; simp at hm; linarith
    subst this
    refine ⟨θ / Θ, ⟨div_nonneg hθ.1 hΘ.1.le, (div_le_one hΘ.1).2 hθ.2⟩, ?_⟩
    rw [at_arc]
    congr 1
    have := hΘ.1.ne'
    rw [hε]; field_simp; ring
  · rintro ⟨s, hs, rfl⟩
    refine ⟨D, h, by rw [← hq, hε], s * D, ⟨mul_nonneg hs.1 h.1.le, mul_le_of_le_one_left h.1.le hs.2⟩, ?_⟩
    rw [at_arc]
    congr 1
    rw [hε]; ring

/-- The ends of an arc of an outline are on it. -/
theorem ends_mem_arc {c p q : Solid.P2} (w : Bool) (e : dsq (pt2 c) (pt2 p) = dsq (pt2 c) (pt2 q)) :
    pt2 p ∈ legPoints (pt2 p) (.arc c w q) ∧ pt2 q ∈ legPoints (pt2 p) (.arc c w q) := by
  obtain ⟨α, hα⟩ := exists_onCircle (pt2 c) (pt2 p)
  obtain ⟨β, hβ⟩ := exists_onCircle (pt2 c) (pt2 q)
  rw [← e] at hβ
  obtain ⟨σ, hσ, hw⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ σ = if w then 1 else -1 := ⟨_, by cases w <;> simp, rfl⟩
  have ss : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  -- The turn from the one to the other.
  let Θ := toIocMod Real.two_pi_pos 0 (σ * (β - α))
  have hΘ : Θ ∈ Ioc (0 : ℝ) (2 * Real.pi) := by simpa using toIocMod_mem_Ioc Real.two_pi_pos 0 (σ * (β - α))
  obtain ⟨m, hm⟩ : ∃ m : ℤ, Θ = σ * (β - α) - m * (2 * Real.pi) :=
    ⟨toIocDiv Real.two_pi_pos 0 (σ * (β - α)), by
      rw [← zsmul_eq_mul]; rfl⟩
  have stop : pt2 c + rot (σ * Θ) (pt2 p - pt2 c) = pt2 q := by
    rw [← hα, onCircle_add, ← hβ]
    have : α + σ * Θ = β + (if w then -m else m : ℤ) * (2 * Real.pi) := by
      rw [hm, mul_sub, ← mul_assoc, ss]
      cases w <;> simp only [Bool.false_eq_true, ite_true, ite_false] at hw ⊢ <;> subst hw <;> push_cast <;> ring
    rw [this, onCircle_period]
  simp only [legPoints, ← hw, mem_ofPred_eq]
  exact ⟨⟨Θ, hΘ, stop, 0, ⟨le_rfl, hΘ.1.le⟩, by rw [mul_zero]; ext <;> simp [rot]⟩,
    ⟨Θ, hΘ, stop, Θ, ⟨hΘ.1.le, le_rfl⟩, stop.symm⟩⟩

/-! ### Parts of a piece, and the way back -/

/-- The part of a piece from the share `u` of its length to the share `v`. -/
noncomputable def Piece.sub : Piece → ℝ → ℝ → Piece
  | line p q, u, v => line ((1 - u) • p + u • q) ((1 - v) • p + v • q)
  | arc c r a e, u, v => arc c r (a + u * (e - a)) (a + v * (e - a))

theorem Piece.at_sub (p : Piece) (u v s : ℝ) : (p.sub u v).at_ s = p.at_ ((1 - s) * u + s * v) := by
  cases p with
  | line p q => simp only [sub, at_]; module
  | arc c r a e =>
    simp only [sub, at_arc]
    congr 1; ring

/-- The piece from its end to its start. -/
def Piece.back : Piece → Piece
  | line p q => line q p
  | arc c r a e => arc c r e a

theorem Piece.at_back (p : Piece) (s : ℝ) : p.back.at_ s = p.at_ (1 - s) := by
  cases p with
  | line p q => simp only [back, at_]; module
  | arc c r a e =>
    simp only [back, at_arc]
    congr 1; ring

/-- A number between two others, as `Span.sub` takes it. -/
theorem holds_between {p q : Fix} {x y : ℝ} (hp : p.Holds B x) (hq : q.Holds B y) (u : ℚ) :
    (if u = 0 then p else if u = 1 then q else p + Fix.mul B (q - p) (Fix.ofRat B u)).Holds B (x + u * (y - x)) := by
  split_ifs with c d
  · subst c; simpa using hp
  · subst d; simpa using hq
  · convert Fix.holds_add hp (Fix.holds_mul (Fix.holds_sub hq hp) (Fix.holds_ofRat u)) using 1
    ring

theorem Piece.In.sub {k : ℤ} {p : Piece} {s : Span} (h : p.In k s) (u v : ℚ) : (p.sub u v).In k (s.sub B u v) := by
  have one : ∀ {p q : Fix} {x y : ℝ}, Piece.In.length k x p → Piece.In.length k y q → ∀ u :
      ℚ, Piece.In.length k ((1 - (u : ℝ)) * x + u * y)
      (if u = 0 then p else if u = 1 then q else p + Fix.mul B (q - p) (Fix.ofRat B u)) := by
    intro p q x y hp hq u
    have := holds_between hp hq u
    unfold Piece.In.length
    convert this using 1
    ring
  cases p with
  | line a b =>
    cases s with
    | arc => exact h.elim
    | oval => exact h.elim
    | line p q => exact ⟨one h.1 h.2.2.1 u, one h.2.1 h.2.2.2 u, one h.1 h.2.2.1 v, one h.2.1 h.2.2.2 v⟩
  | arc c r a e =>
    cases s with
    | line => exact h.elim
    | oval => exact h.elim
    | arc c' r' a' e' =>
      obtain ⟨h1, h2, h3, h4, h5⟩ := h
      exact ⟨h1, h2, h3, holds_between h4 h5 u, holds_between h4 h5 v⟩

theorem Piece.In.back {k : ℤ} {p : Piece} {s : Span} (h : p.In k s) : p.back.In k s.back := by
  cases p with
  | line a b =>
    cases s with
    | arc => exact h.elim
    | oval => exact h.elim
    | line p q => exact ⟨h.2.2.1, h.2.2.2, h.1, h.2.1⟩
  | arc c r a e =>
    cases s with
    | line => exact h.elim
    | oval => exact h.elim
    | arc c' r' a' e' => exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2, h.2.2.2.1⟩

/-! ### Closed curves in enclosures -/

/-- The numbers of `spans` hold the pieces `c 0`, …, which make a closed curve. -/
structure HeldCurve (k : ℤ) (spans : Array Span) (c : ℕ → Piece) : Prop where
  pos : 0 < spans.size
  side : ∀ j < spans.size, (c j).In k spans[j]!
  next : ∀ j < spans.size, (c j).at_ 1 = (c ((j + 1) % spans.size)).at_ 0

/-- The points of `n` pieces. -/
def dots (n : ℕ) (c : ℕ → Piece) : Set (ℝ × ℝ) := {x | ∃ j < n, ∃ u ∈ Icc (0 : ℝ) 1, x = (c j).at_ u}

theorem HeldCurve.back {k : ℤ} {s : Array Span} {c : ℕ → Piece} (h : HeldCurve k s c) :
    HeldCurve k (s.reverse.map Span.back) (fun j => (c (s.size - 1 - j)).back) ∧
      dots s.size (fun j => (c (s.size - 1 - j)).back) = dots s.size c := by
  have n0 := h.pos
  refine ⟨⟨by simpa using n0, fun j hj => ?_, fun j hj => ?_⟩, ?_⟩
  · have hj : j < s.size := by simpa using hj
    have := (h.side (s.size - 1 - j) (by omega)).back
    rw [getElem!_pos _ _ (by simpa using hj)]
    rw [getElem!_pos _ _ (by omega)] at this
    simpa only [Array.getElem_map, Array.getElem_reverse] using this
  · have hj : j < s.size := by simpa using hj
    simp only [Array.size_map, Array.size_reverse, Piece.at_back, sub_self, sub_zero]
    rcases Nat.lt_or_ge (j + 1) s.size with g | g
    · rw [Nat.mod_eq_of_lt g, h.next _ (by omega), Nat.mod_eq_of_lt (by omega),
        show s.size - 1 - (j + 1) + 1 = s.size - 1 - j by omega]
    · rw [show j + 1 = s.size by omega, Nat.mod_self, h.next _ (by omega), show s.size - 1 - 0 + 1 = s.size by omega,
        Nat.mod_self,
        show s.size - 1 - j = 0 by omega]
  · ext x
    simp only [dots, mem_ofPred_eq, Piece.at_back]
    constructor
    · rintro ⟨j, hj, u, hu, e⟩
      exact ⟨s.size - 1 - j, by omega, 1 - u, ⟨by linarith [hu.2], by linarith [hu.1]⟩, e⟩
    · rintro ⟨j, hj, u, hu, e⟩
      refine ⟨s.size - 1 - j, by omega, 1 - u, ⟨by linarith [hu.2], by linarith [hu.1]⟩, ?_⟩
      rw [show s.size - 1 - (s.size - 1 - j) = j by omega, sub_sub_cancel]; exact e

/-- Arcs of one circle that follow each other counterclockwise, and close, are the whole circle. -/
theorem dots_circle {n : ℕ} (n0 : 0 < n) {c : ℕ → Piece} {C : ℝ × ℝ} {R : ℝ} (R0 : R ≠ 0)
    (next : ∀ j < n, (c j).at_ 1 = (c ((j + 1) % n)).at_ 0) (arcs : ∀ j < n, ∃ a e, c j = .arc C R a e ∧ a < e) :
    dots n c = range (onCircle C R) := by
  choose! a e hc lt using arcs
  have s0 : ∀ j < n, (c j).at_ 0 = onCircle C R (a j) := fun j hj => by rw [hc j hj, at_arc]; simp
  have s1 : ∀ j < n, (c j).at_ 1 = onCircle C R (e j) := fun j hj => by rw [hc j hj, at_arc]; simp
  -- The angles added up from the start of the first arc.
  let A : ℕ → ℝ := fun j => a 0 + ∑ i ∈ Finset.range j, (e i - a i)
  have A0 : A 0 = a 0 := by simp [A]
  have step : ∀ j, A (j + 1) = A j + (e j - a j) := fun j => by simp only [A, Finset.sum_range_succ]; ring
  have turn : ∀ j ≤ n, onCircle C R (A j) = onCircle C R (a (j % n)) := by
    intro j
    induction j with
    | zero => intro _; rw [A0, Nat.zero_mod]
    | succ j ih =>
      intro hj
      have ih := ih (by omega)
      rw [Nat.mod_eq_of_lt (by omega)] at ih
      obtain ⟨m, hm⟩ := onCircle_inj R0 ih
      rw [step, hm, show a j + m * (2 * Real.pi) + (e j - a j) = e j + m * (2 * Real.pi) by ring, onCircle_period,
        ← s1 j (by omega),
        next j (by omega), s0 _ (Nat.mod_lt _ n0)]
  have up : A 0 < A n := by
    have : 0 < ∑ i ∈ Finset.range n, (e i - a i) :=
      Finset.sum_pos (fun i hi => sub_pos.2 (lt i (Finset.mem_range.1 hi))) ⟨0, Finset.mem_range.2 n0⟩
    simp only [A, Finset.range_zero, Finset.sum_empty]; linarith
  have full : A 0 + 2 * Real.pi ≤ A n := by
    obtain ⟨m, hm⟩ := onCircle_inj R0 ((turn n le_rfl).trans (by rw [Nat.mod_self, A0] : _ = onCircle C R (A 0)))
    have m0 : 0 < m := by
      by_contra g
      have : (m : ℝ) ≤ 0 := by exact_mod_cast not_lt.1 g
      nlinarith [Real.two_pi_pos]
    have : (1 : ℝ) ≤ m := by exact_mod_cast m0
    nlinarith [Real.two_pi_pos]
  ext x
  constructor
  · rintro ⟨j, hj, u, -, rfl⟩
    rw [hc j hj, at_arc]; exact ⟨_, rfl⟩
  · rintro ⟨θ, rfl⟩
    -- The same angle within the turn from the start.
    let φ := toIcoMod Real.two_pi_pos (A 0) θ
    have hφ : φ ∈ Ico (A 0) (A 0 + 2 * Real.pi) := toIcoMod_mem_Ico Real.two_pi_pos (A 0) θ
    have eφ : onCircle C R θ = onCircle C R φ := by
      rw [← onCircle_period C R φ (toIcoDiv Real.two_pi_pos (A 0) θ)]
      rw [← zsmul_eq_mul]; exact congrArg _ (toIcoMod_add_toIcoDiv_zsmul Real.two_pi_pos (A 0) θ).symm
    have ex : ∃ j, φ < A j := ⟨n, hφ.2.trans_le full⟩
    classical
    obtain ⟨i, hi⟩ : ∃ i, Nat.find ex = i + 1 := Nat.exists_eq_succ_of_ne_zero fun z => by
      have := Nat.find_spec ex; rw [z] at this; exact absurd this (not_lt.2 hφ.1)
    have h1 : φ < A (i + 1) := hi ▸ Nat.find_spec ex
    have h0 : A i ≤ φ := not_lt.1 (Nat.find_min ex (by omega))
    have hin : i < n := by
      have := Nat.find_min' ex (hφ.2.trans_le full); omega
    have d : 0 < e i - a i := sub_pos.2 (lt i hin)
    rw [step] at h1
    refine ⟨i, hin, (φ - A i) / (e i - a i), ⟨div_nonneg (by linarith) d.le, (div_le_one d).2 (by linarith)⟩, ?_⟩
    have ti := turn i hin.le
    rw [Nat.mod_eq_of_lt hin] at ti
    obtain ⟨m, hm⟩ := onCircle_inj R0 ti
    rw [eφ, hc i hin, at_arc, div_mul_cancel₀ _ d.ne', ← onCircle_period C R (a i + (φ - A i)) m]
    congr 1; linarith

end LeanKernel.Loft
