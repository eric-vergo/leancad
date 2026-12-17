import LeanKernel.Plainer
import Proofs.Corners

/-!
# The circle through three points

In this file we prove that `circled p q s` finds the circle through three points: its centre is equidistant from the
three points and lies in their plane, and its axis is perpendicular to that plane.

## Main statements

* `LeanKernel.circle_mid`: the circumcentre formula, for points given relative to the third one.
* `LeanKernel.circled_spec`: the centre and axis that `circled` returns are well-formed, the centre is equidistant from
  `p`, `q` and `s` and lies in their plane, and the axis is the nonzero normal of that plane.

## Tags

circumcentre, circle through three points, circumcircle
-/

namespace LeanKernel
open Surd

/-- For three non-collinear points `0`, `a` and `b`, the centre `x` given by the circumcentre formula is equidistant
from all three and lies in their plane. -/
theorem circle_mid {a b : V3 ℝ} (h : (a.cross b).dot (a.cross b) ≠ 0) :
    let x := ((b.smul (a.dot a) - a.smul (b.dot b)).cross (a.cross b)).smul (2 * (a.cross b).dot (a.cross b))⁻¹
    2 * a.dot x = a.dot a ∧ 2 * b.dot x = b.dot b ∧ (a.cross b).dot x = 0 := by
  intro x
  have m : ∀ c : V3 ℝ, c.dot x = (2 * (a.cross b).dot (a.cross b))⁻¹ *
      c.dot ((b.smul (a.dot a) - a.smul (b.dot b)).cross (a.cross b)) := fun c => by
    simp only [x, V3.dot, V3.smul]; ring
  refine ⟨?_, ?_, ?_⟩ <;> rw [m] <;> field_simp <;> simp only [V3.dot, V3.cross, V3.smul, sub_x, sub_y, sub_z] <;> ring

/-- When `circled p q s` returns the centre `c` and the axis `n`, both are well-formed, `n` is the nonzero normal
`(q - p) × (s - p)`, and `c` is equidistant from `p`, `q` and `s` and lies in their plane. -/
theorem circled_spec {p q s c n : P3} (hp : p.Fit) (hq : q.Fit) (hs : s.Fit) (h : circled p q s = some (c, n)) :
    c.Fit ∧ n.Fit ∧ n.real = (q.real - p.real).cross (s.real - p.real) ∧ n.real.dot n.real ≠ 0 ∧
      (c.real - p.real).dot (c.real - p.real) = (c.real - q.real).dot (c.real - q.real) ∧
      (c.real - p.real).dot (c.real - p.real) = (c.real - s.real).dot (c.real - s.real) ∧ n.real.dot (c.real - p.real) = 0 := by
  unfold circled at h
  simp only at h
  split_ifs at h with z
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  have fa := fit_sub3 hq hp; have fb := fit_sub3 hs hp
  have fn := fit_cross fa fb
  have en : ((q - p).cross (s - p)).real = (q.real - p.real).cross (s.real - p.real) := by
    rw [real_cross fa fb, real_sub3, real_sub3]
  have n0 : ((q.real - p.real).cross (s.real - p.real)).dot ((q.real - p.real).cross (s.real - p.real)) ≠ 0 := by
    rw [← en]; intro e; exact absurd ((isZero_dot fn).2 e) (by simp [z])
  have two : (2 : Surd).Fit := Surd.fit_ofRat 2
  have fk := mul_fit two (fit_dot fn fn)
  have ik := inv_spec fk.1
  have fw := fit_cross (fit_sub3 (fit_smul (fit_dot fa fa) fb) (fit_smul (fit_dot fb fb) fa)) fn
  have ex : ((((s - p).smul ((q - p).dot (q - p)) - (q - p).smul ((s - p).dot (s - p))).cross ((q - p).cross (s - p))).smul
      (2 * ((q - p).cross (s - p)).dot ((q - p).cross (s - p))).inv).real =
      (((s.real - p.real).smul ((q.real - p.real).dot (q.real - p.real)) - (q.real - p.real).smul
        ((s.real - p.real).dot (s.real - p.real))).cross ((q.real - p.real).cross (s.real - p.real))).smul
        (2 * ((q.real - p.real).cross (s.real - p.real)).dot ((q.real - p.real).cross (s.real - p.real)))⁻¹ := by
    have v2 : (2 : Surd).val = 2 := by rw [show (2 : Surd) = Surd.ofRat 2 from rfl, Surd.val_ofRat]; norm_num
    rw [real_smul ik.1 fw, ik.2, val_mul two.real (fit_dot fn fn).real, v2, real_dot fn fn, en, real_cross (fit_sub3 (fit_smul (fit_dot fa fa) fb)
      (fit_smul (fit_dot fb fb) fa)) fn, en, real_sub3, real_smul (fit_dot fa fa) fb, real_smul (fit_dot fb fb) fa,
      real_dot fa fa, real_dot fb fb, real_sub3, real_sub3]
  obtain ⟨ea, eb, ec⟩ := circle_mid n0
  have fc := fit_add3 hp (fit_smul ik.1 fw)
  refine ⟨fc, fn, en, by rw [en]; exact n0, ?_⟩
  rw [real_add, ex, en]
  simp only [V3.dot, sub_x, sub_y, sub_z, add_x, add_y, add_z] at ea eb ec ⊢
  refine ⟨?_, ?_, ?_⟩
  · first | linear_combination ea | linear_combination -ea
  · first | linear_combination eb | linear_combination -eb
  · first | linear_combination ec | linear_combination -ec

end LeanKernel
