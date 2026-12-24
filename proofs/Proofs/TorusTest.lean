import Proofs.Bare
import Proofs.RevolvedCircle

/-!
# A test that a part is a torus

In this file we prove one theorem that applies to a part as it is written in a file, whose
hypothesis Lean's kernel decides by computing the recipe of the part:

    def ring : Res Solid := Solid.revolvePath (4, 0) [.arc (3, 0) true (4, 0)]

    theorem ring_torus : ∃ s, ring = .ok s ∧ s.no = none ∧
        Nonempty (s.regular ≃ₜ closedBall (0 : ℂ) 1 × Circle) ∧
        Nonempty (frontier s.regular ≃ₜ Circle × Circle) :=
      Solid.torus_of_isTorus (by decide +kernel)

It applies to a whole circle revolved about the z axis (`Solid.revolvePath`), to the kernel's ring
(`Solid.ring`), and to either of them placed anywhere (`Solid.placed`), with or without notes such
as names of faces. Where the kernel refuses the part, the test fails, so that a refused part makes
no theorem.

The test reads the recipe. Where it fails, nothing is proved: another recipe can have the same
points. A circle drawn as two arcs has such a recipe, and `Solid.torus_of_two_arcs` is for it. A
rectangle or another polygon that is revolved fails the test too.

The theorems are about the solid of the recipe as it is written. The test does not look at two
things that a recipe can hold besides: a mark that its numbers were rounded or are approximate, so
that nothing is said of the shape that was meant before rounding; and the box, which the kernel
works out for its own parts and which a recipe written by hand can have wrong.

## Main definitions

* `LeanKernel.Solid.isTorus`: whether a recipe is one torus whose tube misses its axis.
* `LeanKernel.Solid.twoArcsMissAxis`: whether two arcs are a circle that the kernel accepts and that
  misses the axis.

## Main statements

* `LeanKernel.Solid.torus_of_isTorus`: a part that passes the test is a solid torus, and its
  boundary a closed torus.
* `LeanKernel.Solid.solidTorus_of_isTorus`: such a part is the round solid torus about some axis.
* `LeanKernel.Solid.torus_of_two_arcs`: the first for a circle drawn as two arcs.

## Tags

torus, solid torus, decision procedure, recipe
-/

open Metric Shapes

namespace LeanKernel.Solid

/-- Whether the recipe `s`, without its notes, is one torus with an axis whose tube has a positive
radius less than the radius of its centre circle. The marks and the box of the recipe are not looked
at. -/
def isTorus (s : Solid) : Bool :=
  match s.bare with
  | .prim [(.torus c a R r, false)] _ =>
    c.fits && a.fits && R.fits && r.fits && !a.isZero && Surd.lt 0 r && Surd.lt r R
  | _ => false

theorem exists_ring_of_isTorus {s : Solid} (h : s.isTorus = true) :
    ∃ (c a : P3) (R r : Surd), c.Fit ∧ a.Fit ∧ R.Fit ∧ r.Fit ∧ a.toSpace ≠ 0 ∧ 0 < r.val ∧
      r.val < R.val ∧ s.regular = solidTorus c.toSpace a.toSpace R.val r.val := by
  unfold isTorus at h
  split at h
  · next c a R r b e =>
    simp only [Bool.and_eq_true, V3.fits_iff, Surd.fits_iff, Bool.not_eq_true'] at h
    obtain ⟨⟨⟨⟨⟨⟨hc, ha⟩, hR⟩, hr⟩, a0⟩, r0⟩, lt⟩ := h
    have r0 : 0 < r.val := by
      have := (Surd.lt_spec (Surd.fit_ofRat 0) hr).1 r0
      rwa [Surd.val_ofRat, Rat.cast_zero] at this
    have lt := (Surd.lt_spec hr hR).1 lt
    have a1 : a.toSpace ≠ 0 := (toSpace_ne_zero_iff a).2 fun z => by
      rw [(isZero_dot ha).2 z] at a0
      cases a0
    refine ⟨c, a, R, r, hc, ha, hR, hr, a1, r0, lt, ?_⟩
    have ring := Spec.torusRepresents_holds c a R r hc ha hR hr a1 (r0.trans lt) r0
    have zR : R.isZero = false := Bool.eq_false_iff.2 fun z =>
      (r0.trans lt).ne' ((Surd.isZero_spec hR).1 z)
    have k : Solid.ring c a R r = _ :=
      ite_eq_right (by simp [Surd.not_sign_nonpos hr r0, a0, zR])
    rw [← ring.regular_eq, ← s.regular_bare, e, k]
    rfl
  · cases h

/-- The kernel accepts a recipe that passes the test. -/
theorem no_of_isTorus {s : Solid} (h : s.isTorus = true) : s.no = none := by
  unfold isTorus at h
  split at h
  · next c a R r b e =>
    simp only [Bool.and_eq_true, V3.fits_iff, Surd.fits_iff, Bool.not_eq_true'] at h
    obtain ⟨⟨⟨⟨⟨⟨hc, ha⟩, hR⟩, hr⟩, a0⟩, r0⟩, lt⟩ := h
    have r0 : 0 < r.val := by
      have := (Surd.lt_spec (Surd.fit_ofRat 0) hr).1 r0
      rwa [Surd.val_ofRat, Rat.cast_zero] at this
    have lt := (Surd.lt_spec hr hR).1 lt
    have a1 : a.toSpace ≠ 0 := (toSpace_ne_zero_iff a).2 fun z => by
      rw [(isZero_dot ha).2 z] at a0
      cases a0
    have f : (Surf.torus c a R r).Fit := ⟨hc, ha, hR, hr⟩
    have p := (Surf.proper_iff f trivial).2 (by
      simp only [Surf.Proper]
      exact ⟨a1, r0, .inl (r0.trans lt)⟩)
    rw [← no_bare, e]
    simp [Solid.no, Surf.fits_iff.2 f, p]
  · cases h

/-- A part that passes the test is the round solid torus about some axis: the points at most `r`
from a circle of radius `R`, with `0 < r < R`. -/
theorem solidTorus_of_isTorus {part : Res Solid} (h : part.toOption.any isTorus = true) :
    ∃ s, part = .ok s ∧ s.no = none ∧ ∃ (c a : Space) (R r : ℝ), a ≠ 0 ∧ 0 < r ∧ r < R ∧
      s.regular = solidTorus c a R r := by
  cases part with
  | error => cases h
  | ok s =>
    obtain ⟨c, a, R, r, -, -, -, -, a0, r0, lt, e⟩ := exists_ring_of_isTorus h
    exact ⟨s, rfl, no_of_isTorus h, _, _, _, _, a0, r0, lt, e⟩

/-- **A part is a torus, by computing its recipe.** The kernel accepts the part; its solid is
homeomorphic to a closed disc times a circle, a solid torus; and its boundary to a circle times a
circle, a closed torus. -/
theorem torus_of_isTorus {part : Res Solid} (h : part.toOption.any isTorus = true) :
    ∃ s, part = .ok s ∧ s.no = none ∧ Nonempty (s.regular ≃ₜ closedBall (0 : ℂ) 1 × Circle) ∧
      Nonempty (frontier s.regular ≃ₜ Circle × Circle) := by
  obtain ⟨s, e, n, c, a, R, r, a0, r0, lt, k⟩ := solidTorus_of_isTorus h
  refine ⟨s, e, n, ?_⟩
  rw [k]
  exact ⟨(solidTorus_homeomorph_iff a0 (r0.trans lt) r0).2 lt,
    (frontier_solidTorus_homeomorph_iff a0 (r0.trans lt) r0).2 lt⟩

/-- Whether the arc about `c` from `a` to `b`, and on to `a`, is a circle that `Solid.revolvePath`
accepts and whose radius is less than the distance of `c` from the axis. -/
def twoArcsMissAxis (a b c : P2) (ccw : Bool) : Bool :=
  let sq := fun (p : P2) => (p.1 - c.1) * (p.1 - c.1) + (p.2 - c.2) * (p.2 - c.2)
  a.1.fits && a.2.fits && b.1.fits && b.2.fits && c.1.fits && c.2.fits && !(a == b) &&
    sq b == sq a && Surd.lt (sq a) (c.1 * c.1) &&
    (revolvePath a [.arc c ccw b, .arc c ccw a]).isOk

/-- **A circle drawn as two arcs is a torus**, by computing with its numbers. -/
theorem torus_of_two_arcs {a b c : P2} {ccw : Bool} (h : twoArcsMissAxis a b c ccw = true) :
    ∃ s, revolvePath a [.arc c ccw b, .arc c ccw a] = .ok s ∧ s.no = none ∧
      Nonempty (s.regular ≃ₜ closedBall (0 : ℂ) 1 × Circle) ∧
      Nonempty (frontier s.regular ≃ₜ Circle × Circle) := by
  simp only [twoArcsMissAxis, Bool.and_eq_true, Surd.fits_iff, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨a1, a2⟩, b1⟩, b2⟩, c1⟩, c2⟩, ne⟩, on⟩, lt⟩, ok⟩ := h
  have fit : ∀ p : P2, p.1.Fit → p.2.Fit →
      ((p.1 - c.1) * (p.1 - c.1) + (p.2 - c.2) * (p.2 - c.2)).Fit ∧
      ((p.1 - c.1) * (p.1 - c.1) + (p.2 - c.2) * (p.2 - c.2)).val =
        ((Spec.pt2 p).1 - (Spec.pt2 c).1) ^ 2 + ((Spec.pt2 p).2 - (Spec.pt2 c).2) ^ 2 :=
    fun p p1 p2 => by
      have e1 := (Planar.eq_self p1).sub (Planar.eq_self c1)
      have e2 := (Planar.eq_self p2).sub (Planar.eq_self c2)
      have e := (e1.mul e1).add (e2.mul e2)
      exact ⟨e.1, by rw [e.2, Spec.pt2, Spec.pt2]; ring⟩
  obtain ⟨fa, va⟩ := fit a a1 a2
  obtain ⟨fb, vb⟩ := fit b b1 b2
  cases e : revolvePath a [.arc c ccw b, .arc c ccw a] with
  | error => rw [e] at ok; cases ok
  | ok s =>
    have fl : ∀ l ∈ [Leg.arc c ccw b, Leg.arc c ccw a], Spec.legFit l := by
      simpa [Spec.legFit] using ⟨⟨c1, c2, b1, b2⟩, c1, c2, a1, a2⟩
    have hr := Spec.radius_pos a1 a2 fl e
    have rr : Spec.radius c a ^ 2 = _ := Real.sq_sqrt (by positivity)
    have on := (Surd.beq_spec fb fa).1 on
    rw [va, vb] at on
    have ne : Spec.pt2 a ≠ Spec.pt2 b := fun k => by
      rw [(Planar.p2_beq ⟨a1, a2⟩ ⟨b1, b2⟩).2 k] at ne
      cases ne
    obtain ⟨le, -, t, u⟩ := Spec.revolvedCircleArcs_holds a _ s (Spec.pt2 c) _ a1 a2 fl
      (by simp [Spec.IsArc]) hr (Spec.iUnion_pieces_two_arcs ccw hr rfl rfl
        (on.trans rr.symm) ne) e
    have cc := (Planar.eq_self c1).mul (Planar.eq_self c1)
    have lt := (Surd.lt_spec fa cc.1).1 lt
    rw [va, cc.2, ← rr] at lt
    have lt : Spec.radius c a < (Spec.pt2 c).1 := by
      have : 0 ≤ (Spec.pt2 c).1 := hr.le.trans le
      change _ < (Spec.pt2 c).1 * (Spec.pt2 c).1 at lt
      nlinarith
    exact ⟨s, rfl, (Planar.revolvePath_eq e).2.2.1, t.2 lt, u.2 lt⟩

end LeanKernel.Solid
