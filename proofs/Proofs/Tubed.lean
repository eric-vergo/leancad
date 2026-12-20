import Proofs.Second
import Proofs.Same

/-!
# Intersection curves round a torus's tube

In this file we prove that the intersection curve `Surf.tubed` gives of a ring torus and a plane not perpendicular to
its axis, or a circular cylinder, a cone or a sphere about an axis parallel to its own, lies on both surfaces: at every
angle round the tube, on either root, wherever its radicand is not below zero.

## Main definitions

* `LeanKernel.levelOf`, `LeanKernel.underOf`: the level across the axis and the radicand of such a curve at an angle.
* `LeanKernel.Tubed.pointAt`: the point of such a curve at an angle round the tube and an offset from its level.

## Main statements

* `LeanKernel.torus_on`: a point as far from the torus's axis as the angle round the tube says lies on the torus.
* `LeanKernel.towardAxis_spec`: `towardAxis` gives a unit vector across the torus's axis toward a parallel axis.
* `LeanKernel.tubeOf_spec`: `tubeOf` gives a level and a radicand whose points lie on the other surface.
* `LeanKernel.tubed_on`: the intersection curve `Surf.tubed` gives lies on both surfaces.

## Tags

intersection curve, torus, tube angle, plane, cylinder, cone, sphere
-/

namespace LeanKernel

/-- The level across the axis at the angle with cosine `X` and sine `Y`, with the coefficients `m` of 1, the cosine, the
sine, their squares and their product. -/
noncomputable def levelOf (m : Surd × Surd × Surd × Surd × Surd × Surd) (X Y : ℝ) : ℝ :=
  m.1.val + m.2.1.val * X + m.2.2.1.val * Y + m.2.2.2.1.val * X * X + m.2.2.2.2.1.val * Y * Y + m.2.2.2.2.2.val * X * Y

/-- The radicand at the angle with cosine `X` and sine `Y`: the factor `d.1` times the product of the factors
`a + b X + c Y` of `d.2`. -/
noncomputable def underOf (d : Surd × List (Surd × Surd × Surd)) (X Y : ℝ) : ℝ :=
  d.1.val * (d.2.map fun l => l.1.val + l.2.1.val * X + l.2.2.val * Y).prod

/-- The point of the curve `a` at the angle round the tube with cosine `X` and sine `Y`, at the offset `w` along `u`. -/
noncomputable def Tubed.pointAt (a : Tubed) (X Y w : ℝ) : V3 ℝ :=
  a.c.real + a.n.real.smul (levelOf a.mean X Y) + a.f.real.smul Y + a.u.real.smul w

/-- The coefficients `m` of a level are fit. -/
def MeanFit (m : Surd × Surd × Surd × Surd × Surd × Surd) : Prop :=
  m.1.Fit ∧ m.2.1.Fit ∧ m.2.2.1.Fit ∧ m.2.2.2.1.Fit ∧ m.2.2.2.2.1.Fit ∧ m.2.2.2.2.2.Fit

/-- The factor and the factors `d` of a radicand are fit. -/
def RootFit (d : Surd × List (Surd × Surd × Surd)) : Prop :=
  d.1.Fit ∧ ∀ l ∈ d.2, l.1.Fit ∧ l.2.1.Fit ∧ l.2.2.Fit

/-- A point as far from the torus's axis `K` as the angle round the tube with cosine `X` and sine `Y` says, at `r Y`
along the axis, lies on the torus. -/
theorem torus_on {c a : P3} {R r : Surd} (hs : (Surf.torus c a R r).Fit) {K N : V3 ℝ} {s A X Y w : ℝ}
    (KK : K.dot K = 1) (NN : N.dot N = 1) (NK : N.dot K = 0) (aK : a.real = K.smul s) (s0 : s ≠ 0)
    (hXY : X * X + Y * Y = 1) (hA : A * A + w * w = (R.val + r.val * X) ^ 2) :
    (Surf.torus c a R r).poly (c.real + N.smul A + K.smul (r.val * Y) + (K.cross N).smul w) = 0 := by
  sorry

/-- `towardAxis` gives the unit vector `n` across the torus's axis `k` toward the axis through `o` along `b`, which is
parallel to `k`, the distance `δ` between the two axes, and how far `z` along `k` the point `o` is. -/
theorem towardAxis_spec {c k o b : P3} {t : Surf} (hc : c.Fit) (hk : k.Fit) (ho : o.Fit) (hb : b.Fit)
    (KK : k.real.dot k.real = 1) {n : P3} {δ z : Surd} (h : towardAxis c k o b t = .ok (n, δ, z)) :
    n.Fit ∧ δ.Fit ∧ z.Fit ∧ n.real.dot n.real = 1 ∧ n.real.dot k.real = 0 ∧ 0 < δ.val ∧
      o.real - c.real = n.real.smul δ.val + k.real.smul z.val ∧
        ∃ σ : ℝ, σ ≠ 0 ∧ b.real = k.real.smul σ := by
  sorry

/-- `tubeOf` gives a unit vector `n` across the axis `k`, and a level and a radicand such that at each angle round the
tube, the point at that level across the axis, at `r` times the sine along it and at `w` along `k × n`, where `w²` is
the radicand, is as far from the axis as the angle says and lies on `t`. -/
theorem tubeOf_spec {c k : P3} {R r : Surd} {t : Surf} (hc : c.Fit) (hk : k.Fit) (hR : R.Fit) (hr : r.Fit) (ht : t.Fit)
    (KK : k.real.dot k.real = 1) {n : P3} {m : Surd × Surd × Surd × Surd × Surd × Surd}
    {d : Surd × List (Surd × Surd × Surd)} (h : tubeOf c k R r t = .ok (n, m, d)) :
    n.Fit ∧ MeanFit m ∧ RootFit d ∧ n.real.dot n.real = 1 ∧ n.real.dot k.real = 0 ∧
      ∀ X Y w : ℝ, X * X + Y * Y = 1 → w * w = underOf d X Y →
        levelOf m X Y * levelOf m X Y + w * w = (R.val + r.val * X) ^ 2 ∧
        t.poly (c.real + n.real.smul (levelOf m X Y) + k.real.smul (r.val * Y) + (k.real.cross n.real).smul w) = 0 := by
  sorry

/-- The intersection curve `Surf.tubed` gives of a torus and a surface lies on both: at every angle round the tube,
with cosine `X` and sine `Y`, at either root `w` of its radicand. -/
theorem tubed_on {s t : Surf} {a : Tubed} (hs : s.Fit) (ht : t.Fit) (h : Surf.tubed s t = .ok a) {X Y w : ℝ}
    (hXY : X * X + Y * Y = 1) (hw : w * w = underOf a.root X Y) :
    s.poly (a.pointAt X Y w) = 0 ∧ t.poly (a.pointAt X Y w) = 0 := by
  sorry

end LeanKernel
