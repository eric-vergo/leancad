import LeanKernel.Stroke
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith

/-!
# A lower bound on the feature size of polygonal lettering

## Main statements

* `width_checked` bounds the real distance to every point of each nonincident
  side, including its endpoints. It also bounds the side lengths themselves.

Authors: Eric Vergo and GPT-6.3 Astra (OpenAI)
-/

namespace LeanKernel.Lettering

/-- Distance from a vertex to a point a fraction t along a side in the face plane. -/
noncomputable def separation (p a b : ℚ × ℚ) (t : ℝ) : ℝ :=
  Real.sqrt (((p.1 : ℝ) - a.1 - t * ((b.1 : ℝ) - a.1)) ^ 2 +
    ((p.2 : ℝ) - a.2 - t * ((b.2 : ℝ) - a.2)) ^ 2)

/-- Every side has the requested length or more. A vertex on this or any other
loop keeps at least that distance from every point of each nonincident side. -/
def Spacing (loops : List (List (ℚ × ℚ))) (least : ℚ) : Prop :=
  0 < least ∧ ∀ l ∈ loops, 3 ≤ l.length ∧ ∀ e ∈ Solid.sides l,
    (least : ℝ) ≤ separation e.2 e.1 e.2 0 ∧
    ∀ p ∈ loops.flatten, p ≠ e.1 → p ≠ e.2 →
      ∀ t ∈ Set.Icc (0 : ℝ) 1, (least : ℝ) ≤ separation p e.1 e.2 t

/-- The exact check on rational coordinates certifies the whole real segment. -/
def WidthChecked : Prop :=
  ∀ (loops : List (List (ℚ × ℚ))) (least : ℚ), wide loops least = true → Spacing loops least

/-- On the two sides of the projection interval, moving along the segment
can only increase the distance from its nearer endpoint. In the middle,
the squared determinant gives the perpendicular distance after division
by the squared length. -/
private theorem clear_sq {w u v x y : ℚ} (test : clearsSide w u v x y = true)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (w : ℝ) ≤ ((x : ℝ) - t * u) ^ 2 + ((y : ℝ) - t * v) ^ 2 := by
  unfold clearsSide at test
  dsimp only at test
  split at test
  · rename_i start
    have h : (x : ℝ) * u + (y : ℝ) * v ≤ 0 := by exact_mod_cast start
    have m : (w : ℝ) ≤ (x : ℝ) * x + (y : ℝ) * y := by
      exact_mod_cast of_decide_eq_true test
    nlinarith only [m, mul_nonpos_of_nonneg_of_nonpos ht.1 h, sq_nonneg (t * u), sq_nonneg (t * v)]
  · rename_i start
    split at test
    · rename_i finish
      have h : (u : ℝ) * u + (v : ℝ) * v ≤ (x : ℝ) * u + (y : ℝ) * v := by
        exact_mod_cast finish
      have m : (w : ℝ) ≤ ((x : ℝ) - u) * ((x : ℝ) - u) + ((y : ℝ) - v) * ((y : ℝ) - v) := by
        exact_mod_cast of_decide_eq_true test
      nlinarith only [m, mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr h),
        sq_nonneg ((1 - t) * u), sq_nonneg ((1 - t) * v)]
    · rename_i finish
      have len : 0 < (u : ℝ) * u + (v : ℝ) * v := by
        exact_mod_cast (lt_of_not_ge start).trans (lt_of_not_ge finish)
      have m : (w : ℝ) * ((u : ℝ) * u + (v : ℝ) * v) ≤
          ((x : ℝ) * v - (y : ℝ) * u) * ((x : ℝ) * v - (y : ℝ) * u) := by
        exact_mod_cast of_decide_eq_true test
      apply le_of_mul_le_mul_right _ len
      nlinarith only [m, sq_nonneg (((x : ℝ) - t * u) * u + ((y : ℝ) - t * v) * v)]

/-- Every accepted glyph meets the stated distance bound in face units. -/
theorem width_checked : WidthChecked := by
  intro loops least ok
  simp only [wide, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at ok
  refine ⟨ok.1, ?_⟩
  intro l hl
  obtain ⟨count, edges⟩ := ok.2 l hl
  refine ⟨count, ?_⟩
  intro e he
  have edge := edges e he
  simp only [wideSide, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    List.all_eq_true] at edge
  constructor
  · apply Real.le_sqrt_of_sq_le
    simp only [zero_mul, sub_zero, pow_two]
    exact_mod_cast edge.1
  · intro p hp ha hb t ht
    have d := clear_sq ((edge.2 p hp).resolve_left (not_or.mpr ⟨ha, hb⟩)) ht
    apply Real.le_sqrt_of_sq_le
    rw [pow_two]
    push_cast at d
    exact d

end LeanKernel.Lettering
