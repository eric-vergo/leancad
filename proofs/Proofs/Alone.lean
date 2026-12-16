import LeanKernel.Brep
import Proofs.Side

/-!
# Isolated vertices

This file proves that two vertices coincide when `Brep.alone` returns `true`. Between two points, each surface's
polynomial changes by a slope that the interval enclosure of its gradient contains, and no direction from one point to
the other is level on all three surfaces.

## Main definitions

* `LeanKernel.Secant`: a value at each of two points, and a slope that takes the one to the other.
* `LeanKernel.Slope.Tells`: an interval slope encloses both values and the secant slope.

## Main statements

* `LeanKernel.alone_spec`: two points of a box that lie on all the surfaces are equal when `Brep.alone` holds.

## Tags

vertex, interval arithmetic, secant, uniqueness
-/

namespace LeanKernel

/-- A value at each of two points, together with a slope that takes the one to the other. -/
structure Secant where
  p : ℝ
  q : ℝ
  g : V3 ℝ

noncomputable instance : Arith Secant where
  add a b := ⟨a.p + b.p, a.q + b.q, a.g + b.g⟩
  sub a b := ⟨a.p - b.p, a.q - b.q, a.g - b.g⟩
  mul a b := ⟨a.p * b.p, a.q * b.q, a.g.smul b.p + b.g.smul a.q⟩
  of a := ⟨a.val, a.val, ⟨0, 0, 0⟩⟩

/-- `Slope.Tells d a b` holds when the interval slope `a` encloses both values of `b` and its secant slope, which is the
slope between two points `d` apart. -/
def Slope.Tells (d : V3 ℝ) (a : Brep.Slope) (b : Secant) : Prop :=
  a.at_.Holds b.p ∧ a.at_.Holds b.q ∧ a.d.Rel Iv.Holds b.g ∧ b.p - b.q = b.g.dot d

theorem holds_zero : (Iv.ofRat 0).Holds 0 := by simp [Iv.Holds, Iv.ofRat]
theorem holds_one : (Iv.ofRat 1).Holds 1 := by simp [Iv.Holds, Iv.ofRat]

theorem tells_alike (d : V3 ℝ) : Alike (Slope.Tells d) where
  add := by
    rintro a b c e ⟨p, q, g, h⟩ ⟨p', q', g', h'⟩
    refine ⟨Iv.holds_add p p', Iv.holds_add q q', ⟨Iv.holds_add g.1 g'.1, Iv.holds_add g.2.1 g'.2.1, Iv.holds_add g.2.2 g'.2.2⟩, ?_⟩
    change b.p + e.p - (b.q + e.q) = (b.g.x + e.g.x) * d.x + (b.g.y + e.g.y) * d.y + (b.g.z + e.g.z) * d.z
    simp only [V3.dot] at h h'; linarith
  sub := by
    rintro a b c e ⟨p, q, g, h⟩ ⟨p', q', g', h'⟩
    refine ⟨Iv.holds_sub p p', Iv.holds_sub q q', ⟨Iv.holds_sub g.1 g'.1, Iv.holds_sub g.2.1 g'.2.1, Iv.holds_sub g.2.2 g'.2.2⟩, ?_⟩
    change b.p - e.p - (b.q - e.q) = (b.g.x - e.g.x) * d.x + (b.g.y - e.g.y) * d.y + (b.g.z - e.g.z) * d.z
    simp only [V3.dot] at h h'; linarith
  mul := by
    rintro a b c e ⟨p, q, g, h⟩ ⟨p', q', g', h'⟩
    refine ⟨Iv.holds_mul p p', Iv.holds_mul q q', ⟨Iv.holds_add (Iv.holds_mul p' g.1) (Iv.holds_mul q g'.1),
      Iv.holds_add (Iv.holds_mul p' g.2.1) (Iv.holds_mul q g'.2.1), Iv.holds_add (Iv.holds_mul p' g.2.2) (Iv.holds_mul q g'.2.2)⟩, ?_⟩
    change b.p * e.p - b.q * e.q = (e.p * b.g.x + b.q * e.g.x) * d.x + (e.p * b.g.y + b.q * e.g.y) * d.y + (e.p * b.g.z + b.q * e.g.z) * d.z
    simp only [V3.dot] at h h'
    linear_combination e.p * h + b.q * h'
  of := by
    intro x hx
    have i := Iv.ofSurd_spec Iv.bits hx.real
    refine ⟨i, i, ⟨holds_zero, holds_zero, holds_zero⟩, ?_⟩
    change x.val - x.val = 0 * d.x + 0 * d.y + 0 * d.z
    ring

/-- Evaluated on the pair of points, a surface's polynomial gives its value at each of them. -/
theorem first_alike : Alike (fun (a : Secant) (b : ℝ) => a.p = b) where
  add h k := congrArg₂ (· + ·) h k
  sub h k := congrArg₂ (· - ·) h k
  mul h k := congrArg₂ (· * ·) h k
  of _ := rfl
theorem second_alike : Alike (fun (a : Secant) (b : ℝ) => a.q = b) where
  add h k := congrArg₂ (· + ·) h k
  sub h k := congrArg₂ (· - ·) h k
  mul h k := congrArg₂ (· * ·) h k
  of _ := rfl

/-- Two points of a box that lie on all the surfaces are equal when the kernel determines that the surfaces meet only
once there. -/
theorem alone_spec {l : List Surf} (hl : ∀ s ∈ l, s.Fit) {b : Box} (h : Brep.alone l b = true) {p q : V3 ℝ}
    (hp : b.ivs.Rel Iv.Holds p) (hq : b.ivs.Rel Iv.Holds q) (zp : ∀ s ∈ l, s.poly p = 0) (zq : ∀ s ∈ l, s.poly q = 0) : p = q := by
  let d : V3 ℝ := ⟨p.x - q.x, p.y - q.y, p.z - q.z⟩
  let w : V3 Secant := ⟨⟨p.x, q.x, ⟨1, 0, 0⟩⟩, ⟨p.y, q.y, ⟨0, 1, 0⟩⟩, ⟨p.z, q.z, ⟨0, 0, 1⟩⟩⟩
  let v : V3 Brep.Slope := ⟨⟨b.ivs.x, ⟨Iv.ofRat 1, Iv.ofRat 0, Iv.ofRat 0⟩⟩, ⟨b.ivs.y, ⟨Iv.ofRat 0, Iv.ofRat 1, Iv.ofRat 0⟩⟩,
    ⟨b.ivs.z, ⟨Iv.ofRat 0, Iv.ofRat 0, Iv.ofRat 1⟩⟩⟩
  have vw : v.Rel (Slope.Tells d) w := by
    refine ⟨⟨hp.1, hq.1, ⟨holds_one, holds_zero, holds_zero⟩, ?_⟩, ⟨hp.2.1, hq.2.1, ⟨holds_zero, holds_one, holds_zero⟩, ?_⟩,
      ⟨hp.2.2, hq.2.2, ⟨holds_zero, holds_zero, holds_one⟩, ?_⟩⟩ <;> simp [V3.dot, w, d]
  have level : ∀ s ∈ l, ∃ g : V3 ℝ, (s.poly v).d.Rel Iv.Holds g ∧ g.dot d = 0 := by
    intro s m
    have t := (tells_alike d).poly (hl s m) vw
    have a : (s.poly w).p = s.poly p := first_alike.poly (hl s m) (p := w) (q := p) ⟨rfl, rfl, rfl⟩
    have c : (s.poly w).q = s.poly q := second_alike.poly (hl s m) (p := w) (q := q) ⟨rfl, rfl, rfl⟩
    exact ⟨_, t.2.2.1, by rw [← t.2.2.2, a, c, zp s m, zq s m, sub_zero]⟩
  simp only [Brep.alone, List.any_map, List.any_eq_true, Function.comp, Bool.not_eq_true'] at h
  obtain ⟨s1, m1, s2, m2, s3, m3, n⟩ := h
  obtain ⟨x, hx, ex⟩ := level s1 m1
  obtain ⟨y, hy, ey⟩ := level s2 m2
  obtain ⟨z, hz, ez⟩ := level s3 m3
  have c : V3.Rel Iv.Holds ((s2.poly v).d.cross (s3.poly v).d) (y.cross z) :=
    ⟨Iv.holds_sub (Iv.holds_mul hy.2.1 hz.2.2) (Iv.holds_mul hy.2.2 hz.2.1), Iv.holds_sub (Iv.holds_mul hy.2.2 hz.1) (Iv.holds_mul hy.1 hz.2.2),
      Iv.holds_sub (Iv.holds_mul hy.1 hz.2.1) (Iv.holds_mul hy.2.1 hz.1)⟩
  have D : x.dot (y.cross z) ≠ 0 := Iv.hasZero_spec (holds_alike.dot hx c) n
  simp only [V3.dot, V3.cross] at D ex ey ez
  have dx : d.x = 0 := by
    refine (mul_eq_zero.1 ?_).resolve_left D
    linear_combination (y.y * z.z - y.z * z.y) * ex + (x.z * z.y - x.y * z.z) * ey + (x.y * y.z - x.z * y.y) * ez
  have dy : d.y = 0 := by
    refine (mul_eq_zero.1 ?_).resolve_left D
    linear_combination (y.z * z.x - y.x * z.z) * ex + (x.x * z.z - x.z * z.x) * ey + (x.z * y.x - x.x * y.z) * ez
  have dz : d.z = 0 := by
    refine (mul_eq_zero.1 ?_).resolve_left D
    linear_combination (y.x * z.y - y.y * z.x) * ex + (x.y * z.x - x.x * z.y) * ey + (x.x * y.y - x.y * y.x) * ez
  cases p; cases q
  simp only [d, sub_eq_zero] at dx dy dz
  subst dx dy dz; rfl

end LeanKernel
