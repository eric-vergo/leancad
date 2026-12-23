import Proofs.ArcSide
import Proofs.ArcSpecs
import Proofs.Boxes
import Proofs.Swing

/-!
# Where two legs of an outline meet

In this file we prove that two legs of an outline, segments or circular arcs, meet only at the points that they share
as ends where the kernel finds no other (`Solid.Leg.meets`). The kernel goes along the leg of lower degree by rational
functions, and finds all places where the curve of the other leg passes as the real roots of a polynomial.

## Main definitions

* `LeanKernel.Planar.Sound`: a leg with fit numbers that is a segment between two points or an arc of a circle.
* `LeanKernel.Planar.Kept`: a point is on the good side of each of a list of lines.

## Main statements

* `LeanKernel.Planar.mem_legPoints_arc`: an arc as the kernel's numbers tell it.
* `LeanKernel.Planar.meets_spec`: two legs that the kernel finds not to meet but where they share an end.

## Tags

intersection of curves, circular arc, real root
-/

open Set Filter Topology

namespace LeanKernel.Planar

open Spec
open Solid (Leg P2)

/-! ### Numbers, polynomials and boxes -/

/-- `p` is a polynomial that the kernel has computed and `P` is its value. -/
def PolyEq (p : Poly) (P : Polynomial ℝ) : Prop := p.Fit ∧ p.real = P

section PolyEq

open Polynomial

variable {p q : Poly} {P Q : ℝ[X]}

theorem PolyEq.add (h : PolyEq p P) (k : PolyEq q Q) : PolyEq (p + q) (P + Q) :=
  ⟨(Poly.add_spec h.1 k.1).1, by rw [← h.2, ← k.2]; exact (Poly.add_spec h.1 k.1).2⟩
theorem PolyEq.sub (h : PolyEq p P) (k : PolyEq q Q) : PolyEq (p - q) (P - Q) :=
  ⟨(Poly.sub_spec h.1 k.1).1, by rw [← h.2, ← k.2]; exact (Poly.sub_spec h.1 k.1).2⟩
theorem PolyEq.mul (h : PolyEq p P) (k : PolyEq q Q) : PolyEq (p * q) (P * Q) :=
  ⟨(Poly.mul_spec h.1 k.1).1, by rw [← h.2, ← k.2]; exact (Poly.mul_spec h.1 k.1).2⟩
theorem PolyEq.scale {x : Surd} {v : ℝ} (h : x.Eq v) (k : PolyEq q Q) : PolyEq (Poly.scale x q) (C v * Q) :=
  ⟨(Poly.scale_spec h.1 k.1).1, by rw [← h.2, ← k.2]; exact (Poly.scale_spec h.1 k.1).2⟩
theorem PolyEq.const {x : Surd} {v : ℝ} (h : x.Eq v) : PolyEq (Poly.const x) (C v) :=
  ⟨(Poly.const_spec h.1).1, by rw [(Poly.const_spec h.1).2, h.2]⟩
theorem PolyEq.two {x y : Surd} {v w : ℝ} (h : x.Eq v) (k : y.Eq w) : PolyEq (Poly.trim [x, y]) (C v + X * C w) := by
  have f : Poly.FitRow [x, y] := fun z m => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl
    exacts [h.1, k.1]
  exact ⟨(Poly.trim_spec f).1, by rw [(Poly.trim_spec f).2.1]; simp [Poly.row, h.2, k.2]⟩
theorem PolyEq.three {x y z : Surd} {u v w : ℝ} (h : x.Eq u) (k : y.Eq v) (l : z.Eq w) :
    PolyEq (Poly.trim [x, y, z]) (C u + X * (C v + X * C w)) := by
  have f : Poly.FitRow [x, y, z] := fun z m => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl
    exacts [h.1, k.1, l.1]
  exact ⟨(Poly.trim_spec f).1, by rw [(Poly.trim_spec f).2.1]; simp [Poly.row, h.2, k.2, l.2]⟩

end PolyEq

theorem eq_self {x : Surd} (h : x.Fit) : x.Eq x.val := ⟨h, rfl⟩
theorem eq_zero : (0 : Surd).Eq 0 := ⟨Surd.fit_ofRat 0, Surd.val_nil⟩
theorem eq_one : (1 : Surd).Eq 1 := ⟨Surd.fit_ofRat 1, Surd.val_one⟩

/-- Finds the value of a number, or of a polynomial, that the kernel computes from others. -/
macro "values" : tactic => `(tactic| repeat' first
  | assumption
  | exact eq_zero
  | exact eq_one
  | exact eqNat _
  | apply Surd.Eq.add
  | apply Surd.Eq.sub
  | apply Surd.Eq.mul
  | apply Surd.Eq.div
  | apply Surd.Eq.neg
  | apply PolyEq.add
  | apply PolyEq.sub
  | apply PolyEq.mul
  | apply PolyEq.scale
  | apply PolyEq.const
  | apply PolyEq.two
  | apply PolyEq.three)

theorem _root_.LeanKernel.Surd.Eq.zero_iff {x : Surd} {v : ℝ} (a : x.Eq v) : x.isZero = true ↔ v = 0 := by
  rw [Surd.isZero_spec a.1, a.2]

theorem _root_.LeanKernel.Surd.Eq.nonneg_iff {x : Surd} {v : ℝ} (a : x.Eq v) : 0 ≤ x.sign ↔ 0 ≤ v := by
  rw [Surd.sign_spec a.1, sign_cast_nonneg_iff, a.2]

theorem _root_.LeanKernel.Surd.Eq.sign_eq_zero_iff {x : Surd} {v : ℝ} (a : x.Eq v) : x.sign = 0 ↔ v = 0 := by
  have n := a.nonneg_iff
  have p := a.pos_iff
  constructor
  · intro h; rw [h] at n p; exact le_antisymm (not_lt.1 fun k => absurd (p.2 k) (lt_irrefl _)) (n.1 le_rfl)
  · intro h; rw [h] at n p; have := n.2 le_rfl; have := mt p.1 (lt_irrefl _); omega

/-- A point of the plane is in a box, as the point of space at height zero. -/
def InBox (b : Box) (z : ℝ × ℝ) : Prop := b.ivs.Rel Iv.Holds ⟨z.1, z.2, 0⟩

theorem inBox_point {p : P2} (h : FitP p) : InBox (Box.point (vec p.1 p.2 0)) (pt2 p) := by
  have := Solid.point_spec (c := vec p.1 p.2 0) ⟨h.1, h.2, eq_zero.1⟩
  have e : (vec p.1 p.2 0).real = ⟨p.1.val, p.2.val, 0⟩ := by simp [V3.real, vec, eq_zero.2]
  rwa [e] at this

theorem inBox_meet {a b : Box} {z : ℝ × ℝ} (h : InBox a z) (k : InBox b z) : (a.meet b).isNone = false := by
  obtain ⟨⟨a1, a2⟩, ⟨a3, a4⟩, a5, a6⟩ := h
  obtain ⟨⟨b1, b2⟩, ⟨b3, b4⟩, b5, b6⟩ := k
  simp only [Box.ivs] at a1 a2 a3 a4 a5 a6 b1 b2 b3 b4 b5 b6
  have c : ∀ {p q r s : ℚ} {t : ℝ}, (p : ℝ) ≤ t → (q : ℝ) ≤ t → t ≤ r → t ≤ s → max p q ≤ min r s := by
    intro p q r s t h1 h2 h3 h4
    exact max_le (le_min (by exact_mod_cast h1.trans h3) (by exact_mod_cast h1.trans h4))
      (le_min (by exact_mod_cast h2.trans h3) (by exact_mod_cast h2.trans h4))
  unfold Box.meet
  dsimp only
  rw [ite_eq_left (by simp only [Bool.and_eq_true, decide_eq_true_eq]
                      exact ⟨⟨c a1 b1 a2 b2, c a3 b3 a4 b4⟩, c a5 b5 a6 b6⟩)]
  rfl

theorem inBox_join {a b : Box} {z : ℝ × ℝ} (h : InBox a z ∨ InBox b z) : InBox (a.join b) z := Solid.join_spec h

/-- The points of a segment are in each box that holds its ends. -/
theorem inBox_segment {b : Box} {p q z : ℝ × ℝ} (hp : InBox b p) (hq : InBox b q) (hz : z ∈ segment ℝ p q) :
    InBox b z := by
  obtain ⟨u, v, u0, v0, uv, rfl⟩ := hz
  have c : ∀ {i : Iv} {x y : ℝ}, i.Holds x → i.Holds y → i.Holds (u * x + v * y) := by
    intro i x y hx hy
    obtain rfl : v = 1 - u := by linarith
    exact ⟨by nlinarith [mul_le_mul_of_nonneg_left hx.1 u0, mul_le_mul_of_nonneg_left hy.1 v0],
      by nlinarith [mul_le_mul_of_nonneg_left hx.2 u0, mul_le_mul_of_nonneg_left hy.2 v0]⟩
  have z := c hp.2.2 hq.2.2
  simp only [mul_zero, add_zero] at z
  exact ⟨c hp.1 hq.1, c hp.2.1 hq.2.1, z⟩

/-! ### Legs -/

/-- A leg with fit numbers that is a segment between two different points or an arc of a circle that ends elsewhere than
it starts. -/
structure Sound (a : P2) (l : Leg) : Prop where
  start : FitP a
  fit : legFit l
  arc : IsArc l
  curve : Leg.unfit a l = none
  ne : pt2 a ≠ pt2 l.stop

theorem legFit.stop {l : Leg} (h : legFit l) : FitP l.stop := by
  cases l with
  | «to» b => exact h
  | arc c t b => exact ⟨h.2.2.1, h.2.2.2⟩
  | bend p w b => exact ⟨h.2.2.2.1, h.2.2.2.2⟩

/-- The way an arc turns, as a number. -/
def turnOf (ccw : Bool) : ℤ := if ccw then 1 else -1

theorem turnOf_or (ccw : Bool) : turnOf ccw = 1 ∨ turnOf ccw = -1 := by cases ccw <;> simp [turnOf]

theorem legPoints_arc (a : ℝ × ℝ) (c : P2) (ccw : Bool) (b : P2) :
    legPoints a (.arc c ccw b) = arcCurve (pt2 c) a (turnOf ccw) (pt2 b) := by
  cases ccw <;> simp [legPoints, arcCurve, turnOf]

section Arc

variable {a c b : P2} {ccw : Bool} (fa : FitP a) (f : legFit (.arc c ccw b))
include fa f

/-- What the kernel's test of an arc says. -/
theorem arc_unfit (h : Leg.unfit a (.arc c ccw b) = none) :
    0 < dsq (pt2 c) (pt2 a) ∧ dsq (pt2 c) (pt2 b) = dsq (pt2 c) (pt2 a) := by
  have a1 := eq_self fa.1; have a2 := eq_self fa.2
  have c1 := eq_self f.1; have c2 := eq_self f.2.1
  have b1 := eq_self f.2.2.1; have b2 := eq_self f.2.2.2
  have ra : ((a.1 - c.1) * (a.1 - c.1) + (a.2 - c.2) * (a.2 - c.2)).Eq (dsq (pt2 c) (pt2 a)) := by
    unfold dsq pt2; values
  have rb : ((b.1 - c.1) * (b.1 - c.1) + (b.2 - c.2) * (b.2 - c.2)).Eq (dsq (pt2 c) (pt2 b)) := by
    unfold dsq pt2; values
  simp only [Leg.unfit] at h
  split_ifs at h with h1 h2
  refine ⟨lt_of_le_of_ne (dsq_nonneg _ _) fun e => h1 (ra.zero_iff.2 e.symm), ?_⟩
  have := (ra.sub rb).zero_iff.1 (by simpa using h2)
  linarith

theorem capped_arc (h : Leg.unfit a (.arc c ccw b) = none) :
    (arcSide (pt2 c) (pt2 a) (turnOf ccw) (pt2 b)).Capped :=
  capped_arcSide (turnOf_or ccw) (arc_unfit fa f h).1 (arc_unfit fa f h).2

theorem mem_legPoints_arc (h : Leg.unfit a (.arc c ccw b) = none) {z : ℝ × ℝ} : z ∈ legPoints (pt2 a) (.arc c ccw b) ↔
    dsq (pt2 c) z = dsq (pt2 c) (pt2 a) ∧ 0 ≤ -(turnOf ccw : ℝ) * cross2 (pt2 a) (pt2 b) z := by
  rw [legPoints_arc, arcCurve_eq (turnOf_or ccw) (arc_unfit fa f h).1 (arc_unfit fa f h).2]; rfl

end Arc

/-- The point is where each of the linear functions, as `Solid.line` gives them, is at least zero. -/
def Kept (L : List (Surd × Surd × Surd)) (z : ℝ × ℝ) : Prop := ∀ k ∈ L, (k.1.Fit ∧ k.2.1.Fit ∧ k.2.2.Fit) ∧
  0 ≤ k.1.val * z.1 + k.2.1.val * z.2 + k.2.2.val

theorem kept_line {a b : P2} (fa : FitP a) (fb : FitP b) (z : ℝ × ℝ) :
    ((Solid.line a b).1.Fit ∧ (Solid.line a b).2.1.Fit ∧ (Solid.line a b).2.2.Fit) ∧
      (Solid.line a b).1.val * z.1 + (Solid.line a b).2.1.val * z.2 + (Solid.line a b).2.2.val =
        cross2 (pt2 a) (pt2 b) z := by
  have a1 := eq_self fa.1; have a2 := eq_self fa.2
  have b1 := eq_self fb.1; have b2 := eq_self fb.2
  have h1 : (a.2 - b.2).Eq _ := a2.sub b2
  have h2 : (b.1 - a.1).Eq _ := b1.sub a1
  have h3 : (a.1 * b.2 - a.2 * b.1).Eq _ := (a1.mul b2).sub (a2.mul b1)
  refine ⟨⟨h1.1, h2.1, h3.1⟩, ?_⟩
  change (a.2 - b.2).val * z.1 + (b.1 - a.1).val * z.2 + (a.1 * b.2 - a.2 * b.1).val = _
  rw [h1.2, h2.2, h3.2]
  simp only [cross2, pt2]; ring

/-- The bounds of a leg hold on it. -/
theorem kept_bounds {a : P2} {l : Leg} (h : Sound a l) {z : ℝ × ℝ} (hz : z ∈ legPoints (pt2 a) l) :
    Kept (Leg.bounds a l) z := by
  obtain ⟨fa, f, ar, cu, -⟩ := h
  cases l with
  | bend => exact ar.elim
  | «to» b =>
    have a1 := eq_self fa.1; have a2 := eq_self fa.2
    have b1 := eq_self f.1; have b2 := eq_self f.2
    obtain ⟨u, v, u0, v0, uv, rfl⟩ := hz
    obtain rfl : u = 1 - v := by linarith
    have sq : 0 ≤ (b.1.val - a.1.val) ^ 2 + (b.2.val - a.2.val) ^ 2 := by positivity
    intro k mk
    simp only [Leg.bounds, List.mem_cons, List.not_mem_nil, or_false] at mk
    rcases mk with rfl | rfl
    · have h1 := b1.sub a1
      have h2 := b2.sub a2
      have h3 := ((a1.mul h1).add (a2.mul h2)).neg
      refine ⟨⟨h1.1, h2.1, h3.1⟩, ?_⟩
      dsimp only
      rw [h1.2, h2.2, h3.2]
      simp only [pt2, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      nlinarith [mul_nonneg v0 sq]
    · have h1 := a1.sub b1
      have h2 := a2.sub b2
      have h3 := ((b1.mul h1).add (b2.mul h2)).neg
      refine ⟨⟨h1.1, h2.1, h3.1⟩, ?_⟩
      dsimp only
      rw [h1.2, h2.2, h3.2]
      simp only [pt2, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      nlinarith [mul_nonneg u0 sq]
  | arc c ccw b =>
    have fb : FitP b := ⟨f.2.2.1, f.2.2.2⟩
    have side := ((mem_legPoints_arc fa f cu).1 hz).2
    intro k mk
    unfold Leg.bounds at mk
    dsimp only at mk
    split_ifs at mk with e t
    · simp at mk
    · obtain rfl := List.mem_singleton.1 mk
      obtain ⟨h1, h2⟩ := kept_line fb fa z
      refine ⟨h1, ?_⟩
      rw [h2]
      simp only [turnOf, t, ite_true, Int.cast_one, cross2, pt2] at side ⊢
      linarith
    · obtain rfl := List.mem_singleton.1 mk
      obtain ⟨h1, h2⟩ := kept_line fa fb z
      refine ⟨h1, ?_⟩
      rw [h2]
      simp only [turnOf, t, Bool.false_eq_true, ite_false, Int.cast_neg, Int.cast_one, neg_neg, one_mul] at side
      exact side

theorem holds_of_kept {a : P2} {l : Leg} {x : P2} (fx : FitP x) (h : Kept (Leg.bounds a l) (pt2 x)) :
    Leg.holds a l x = true := by
  refine List.all_eq_true.2 fun k mk => decide_eq_true ?_
  obtain ⟨⟨h1, h2, h3⟩, h4⟩ := h k mk
  exact (((eq_self h1).mul (eq_self fx.1)).add ((eq_self h2).mul (eq_self fx.2))).add (eq_self h3) |>.nonneg_iff.2 h4

/-- The value of a conic at a point. -/
noncomputable def conicAt (q : Conic) (z : ℝ × ℝ) : ℝ :=
  q.xx.val * z.1 * z.1 + q.xy.val * z.1 * z.2 + q.yy.val * z.2 * z.2 + q.x.val * z.1 + q.y.val * z.2 + q.o.val

theorem conicAt_eq {q : Conic} (h : q.Fit) {x : P2} (fx : FitP x) : (q.at_ x.1 x.2).Eq (conicAt q (pt2 x)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have h1 := eq_self h1; have h2 := eq_self h2; have h3 := eq_self h3
  have h4 := eq_self h4; have h5 := eq_self h5; have h6 := eq_self h6
  have x1 := eq_self fx.1; have x2 := eq_self fx.2
  unfold Conic.at_ conicAt pt2
  values

/-- The circle of an arc, as the kernel writes it. -/
theorem carrier_arc {a c b : P2} {ccw : Bool} (fa : FitP a) (f : legFit (.arc c ccw b)) :
    (Leg.carrier a (.arc c ccw b)).Fit ∧
      ∀ z, conicAt (Leg.carrier a (.arc c ccw b)) z = dsq (pt2 c) z - dsq (pt2 c) (pt2 a) := by
  have a1 := eq_self fa.1; have a2 := eq_self fa.2
  have c1 := eq_self f.1; have c2 := eq_self f.2.1
  have h4 : (-2 * c.1).Eq (-2 * c.1.val) := by values
  have h5 : (-2 * c.2).Eq (-2 * c.2.val) := by values
  have h6 : (2 * c.1 * a.1 + 2 * c.2 * a.2 - a.1 * a.1 - a.2 * a.2).Eq
      (2 * c.1.val * a.1.val + 2 * c.2.val * a.2.val - a.1.val * a.1.val - a.2.val * a.2.val) := by values
  refine ⟨⟨eq_one.1, eq_zero.1, eq_one.1, h4.1, h5.1, h6.1⟩, fun z => ?_⟩
  simp only [conicAt, Leg.carrier, eq_one.2, eq_zero.2, h4.2, h5.2, h6.2, dsq, pt2]
  ring

/-! ### Along a leg -/

/-- A place on a leg by the functions that the kernel goes along it by. -/
structure Along (w : (Poly × Poly × Poly) × Option P2) (z : ℝ × ℝ) : Prop where
  fit : w.1.1.Fit ∧ w.1.2.1.Fit ∧ w.1.2.2.Fit
  far : ∀ x ∈ w.2, FitP x
  at_ : (∃ t : ℝ, 0 < w.1.2.2.real.eval t ∧ w.1.1.real.eval t = z.1 * w.1.2.2.real.eval t ∧
    w.1.2.1.real.eval t = z.2 * w.1.2.2.real.eval t) ∨ ∃ x ∈ w.2, pt2 x = z

theorem along_to {a b : P2} (fa : FitP a) (fb : FitP b) :
    PolyEq (Leg.along a (.to b)).1.1 (.C a.1.val + .X * .C (b.1.val - a.1.val)) ∧
      PolyEq (Leg.along a (.to b)).1.2.1 (.C a.2.val + .X * .C (b.2.val - a.2.val)) ∧
        PolyEq (Leg.along a (.to b)).1.2.2 (.C 1) := by
  have a1 := eq_self fa.1; have a2 := eq_self fa.2
  have b1 := eq_self fb.1; have b2 := eq_self fb.2
  unfold Leg.along
  dsimp only
  exact ⟨by values, by values, by values⟩

/-- The direction in which an arc leaves its start, as long as its radius. -/
def ahead (c a : ℝ × ℝ) (s : ℤ) : ℝ × ℝ := (-s * (a.2 - c.2), s * (a.1 - c.1))

theorem along_arc {a c b : P2} {ccw : Bool} (fa : FitP a) (f : legFit (.arc c ccw b)) :
    let v := ahead (pt2 c) (pt2 a) (turnOf ccw)
    PolyEq (Leg.along a (.arc c ccw b)).1.1 (.C a.1.val + .X * (.C (2 * v.1) + .X * .C (2 * c.1.val - a.1.val))) ∧
      PolyEq (Leg.along a (.arc c ccw b)).1.2.1 (.C a.2.val + .X * (.C (2 * v.2) + .X * .C (2 * c.2.val - a.2.val))) ∧
        PolyEq (Leg.along a (.arc c ccw b)).1.2.2 (.C 1 + .X * (.C 0 + .X * .C 1)) ∧
          ∀ x ∈ (Leg.along a (.arc c ccw b)).2, FitP x ∧
            pt2 x = (2 * c.1.val - a.1.val, 2 * c.2.val - a.2.val) := by
  intro v
  have a1 := eq_self fa.1; have a2 := eq_self fa.2
  have c1 := eq_self f.1; have c2 := eq_self f.2.1
  have e1 : ∀ x y : ℝ, y + (x - y) = x := fun x y => by ring
  have e2 : ∀ x y : ℝ, y - (x - y) = 2 * y - x := fun x y => by ring
  have p1 : (c.1 + (a.1 - c.1)).Eq a.1.val := e1 a.1.val c.1.val ▸ by values
  have p2 : (c.2 + (a.2 - c.2)).Eq a.2.val := e1 a.2.val c.2.val ▸ by values
  have m1 : (c.1 - (a.1 - c.1)).Eq (2 * c.1.val - a.1.val) := e2 a.1.val c.1.val ▸ by values
  have m2 : (c.2 - (a.2 - c.2)).Eq (2 * c.2.val - a.2.val) := e2 a.2.val c.2.val ▸ by values
  have far : ∀ x ∈ (Leg.along a (.arc c ccw b)).2, FitP x ∧
      pt2 x = (2 * c.1.val - a.1.val, 2 * c.2.val - a.2.val) := by
    intro x hx
    have : x = (c.1 - (a.1 - c.1), c.2 - (a.2 - c.2)) := by simpa [Leg.along] using hx.symm
    subst this
    exact ⟨⟨m1.1, m2.1⟩, by simp only [pt2, m1.2, m2.2]⟩
  cases ccw
  · have v1 : (2 * (a.2 - c.2)).Eq (2 * v.1) := by
      have : v.1 = a.2.val - c.2.val := by simp [v, ahead, turnOf, pt2]
      rw [this]; values
    have v2 : (2 * -(a.1 - c.1)).Eq (2 * v.2) := by
      have : v.2 = -(a.1.val - c.1.val) := by simp [v, ahead, turnOf, pt2]
      rw [this]; values
    refine ⟨?_, ?_, ?_, far⟩ <;> unfold Leg.along <;> dsimp only
    · exact .three p1 v1 m1
    · exact .three p2 v2 m2
    · exact .three eq_one eq_zero eq_one
  · have v1 : (2 * -(a.2 - c.2)).Eq (2 * v.1) := by
      have : v.1 = -(a.2.val - c.2.val) := by simp [v, ahead, turnOf, pt2]
      rw [this]; values
    have v2 : (2 * (a.1 - c.1)).Eq (2 * v.2) := by
      have : v.2 = a.1.val - c.1.val := by simp [v, ahead, turnOf, pt2]
      rw [this]; values
    refine ⟨?_, ?_, ?_, far⟩ <;> unfold Leg.along <;> dsimp only
    · exact .three p1 v1 m1
    · exact .three p2 v2 m2
    · exact .three eq_one eq_zero eq_one

/-- Each point of a leg is at some place along it. -/
theorem along_spec {a : P2} {l : Leg} (h : Sound a l) {z : ℝ × ℝ} (hz : z ∈ legPoints (pt2 a) l) :
    Along (Leg.along a l) z := by
  obtain ⟨fa, f, ar, cu, -⟩ := h
  cases l with
  | bend => exact ar.elim
  | «to» b =>
    obtain ⟨⟨h1, e1⟩, ⟨h2, e2⟩, h3, e3⟩ := along_to fa f
    refine ⟨⟨h1, h2, h3⟩, by simp [Leg.along], .inl ?_⟩
    have hz : z ∈ segment ℝ (pt2 a) (pt2 b) := hz
    rw [segment_eq_image'] at hz
    obtain ⟨t, -, rfl⟩ := hz
    exact ⟨t, by simp [e3], by simp [e1, e3, pt2], by simp [e2, e3, pt2]⟩
  | arc c ccw b =>
    obtain ⟨⟨h1, e1⟩, ⟨h2, e2⟩, ⟨h3, e3⟩, h4⟩ := along_arc fa f
    refine ⟨⟨h1, h2, h3⟩, fun x hx => (h4 x hx).1, ?_⟩
    obtain ⟨pos, -⟩ := arc_unfit fa f cu
    obtain ⟨on, -⟩ := (mem_legPoints_arc fa f cu).1 hz
    rw [e1, e2, e3]
    have s2 : (turnOf ccw : ℝ) * turnOf ccw = 1 := by rcases turnOf_or ccw with e | e <;> rw [e] <;> norm_num
    generalize (turnOf ccw : ℤ) = s at s2 ⊢
    simp only [dsq, pt2] at on pos
    -- The point, measured from the centre.
    obtain ⟨x, hx⟩ : ∃ x, x = z.1 - c.1.val := ⟨_, rfl⟩
    obtain ⟨y, hy⟩ : ∃ y, y = z.2 - c.2.val := ⟨_, rfl⟩
    obtain ⟨u, hu⟩ : ∃ u, u = a.1.val - c.1.val := ⟨_, rfl⟩
    obtain ⟨w, hw⟩ : ∃ w, w = a.2.val - c.2.val := ⟨_, rfl⟩
    rw [← hx, ← hy, ← hu, ← hw] at on
    rw [← hu, ← hw] at pos
    by_cases k : u * u + w * w + (x * u + y * w) = 0
    · right
      have q : (x + u) * (x + u) + (y + w) * (y + w) = 0 := by linear_combination on + 2 * k
      have q1 := mul_self_nonneg (x + u)
      have q2 := mul_self_nonneg (y + w)
      have r1 := mul_self_eq_zero.1 (by linarith : (x + u) * (x + u) = 0)
      have r2 := mul_self_eq_zero.1 (by linarith : (y + w) * (y + w) = 0)
      obtain ⟨far, hf⟩ : ∃ far, (Leg.along a (.arc c ccw b)).2 = some far := ⟨_, rfl⟩
      refine ⟨far, hf, ?_⟩
      rw [(h4 far hf).2]
      exact Prod.ext (by dsimp only; linarith) (by dsimp only; linarith)
    · left
      -- The tangent of half the angle to the point.
      obtain ⟨m, hm⟩ : ∃ m, m * (u * u + w * w + (x * u + y * w)) = y * u - x * w := ⟨_, div_mul_cancel₀ _ k⟩
      have k2 := mul_ne_zero k k
      have g1 : u - 2 * w * m - m * m * u = x * (1 + m * m) := by
        refine mul_left_cancel₀ k2 ?_
        linear_combination (-2 * w * (u * u + w * w + (x * u + y * w)) -
          (u + x) * (m * (u * u + w * w + (x * u + y * w)) + (y * u - x * w))) * hm -
          (u * u + w * w) * (u + x) * on
      have g2 : w + 2 * u * m - m * m * w = y * (1 + m * m) := by
        refine mul_left_cancel₀ k2 ?_
        linear_combination (2 * u * (u * u + w * w + (x * u + y * w)) -
          (w + y) * (m * (u * u + w * w + (x * u + y * w)) + (y * u - x * w))) * hm -
          (u * u + w * w) * (w + y) * on
      refine ⟨s * m, ?_, ?_, ?_⟩ <;>
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, ahead, pt2]
      · nlinarith [mul_self_nonneg (s * m)]
      · rw [show z.1 = c.1.val + x by linarith, show a.1.val = c.1.val + u by linarith, ← hw]
        linear_combination g1 - (2 * w * m + m * m * (u + x)) * s2
      · rw [show z.2 = c.2.val + y by linarith, show a.2.val = c.2.val + w by linarith, ← hu]
        linear_combination g2 + (2 * u * m - m * m * (w + y)) * s2

/-! ### Where the kernel finds none -/

/-- The value of a conic along a leg, times the square of the denominator. -/
def joint (q : Conic) (X Y D : Poly) : Poly :=
  Poly.scale q.xx (X * X) + Poly.scale q.xy (X * Y) + Poly.scale q.yy (Y * Y) +
    (Poly.scale q.x X + Poly.scale q.y Y) * D + Poly.scale q.o (D * D)

theorem joint_spec {q : Conic} (h : q.Fit) {X Y D : Poly} (hX : X.Fit) (hY : Y.Fit) (hD : D.Fit) :
    (joint q X Y D).Fit ∧ ∀ (t : ℝ) (z : ℝ × ℝ), X.real.eval t = z.1 * D.real.eval t →
      Y.real.eval t = z.2 * D.real.eval t → (joint q X Y D).real.eval t = D.real.eval t ^ 2 * conicAt q z := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have h1 := eq_self h1; have h2 := eq_self h2; have h3 := eq_self h3
  have h4 := eq_self h4; have h5 := eq_self h5; have h6 := eq_self h6
  have X1 : PolyEq X X.real := ⟨hX, rfl⟩
  have Y1 : PolyEq Y Y.real := ⟨hY, rfl⟩
  have D1 : PolyEq D D.real := ⟨hD, rfl⟩
  have F := ((((PolyEq.scale h1 (X1.mul X1)).add (PolyEq.scale h2 (X1.mul Y1))).add (PolyEq.scale h3 (Y1.mul Y1))).add
    (((PolyEq.scale h4 X1).add (PolyEq.scale h5 Y1)).mul D1)).add (PolyEq.scale h6 (D1.mul D1))
  refine ⟨F.1, fun t z e1 e2 => ?_⟩
  rw [show (joint q X Y D).real = _ from F.2]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, e1, e2, conicAt]
  ring

theorem eraseDups_eq_nil {α : Type} [BEq α] {l : List α} (h : l.eraseDups = []) : l = [] := by
  cases l with
  | nil => rfl
  | cons a l => rw [List.eraseDups_cons] at h; cases h

/-- What the kernel has tested where it finds that two legs, not both straight, meet nowhere but at the points `S`. -/
theorem meets_tests {a b : P2} {l m : Leg} {S : List P2}
    (rank : (∃ p c t q, l = .to p ∧ m = .arc c t q) ∨ ∃ c t q c' t' q', l = .arc c t q ∧ m = .arc c' t' q')
    (h : Leg.meets (a, l) (b, m) S = some []) :
    ((Leg.box a l).meet (Leg.box b m)).isNone = true ∨
      ((joint (Leg.carrier b m) (Leg.along a l).1.1 (Leg.along a l).1.2.1 (Leg.along a l).1.2.2).isZero = true ∧
        (∀ z ∈ [Leg.inside a l, Leg.inside b m], Leg.holds a l z = true → Leg.holds b m z = true → False) ∧
        ∀ z ∈ [a, l.stop, b, m.stop], Leg.holds a l z = true → Leg.holds b m z = true → S.contains z = true) ∨
      ∃ roots, (joint (Leg.carrier b m) (Leg.along a l).1.1 (Leg.along a l).1.2.1 (Leg.along a l).1.2.2).roots = some roots ∧
        (∀ z ∈ roots, z.sign (Leg.along a l).1.2.2 ≠ 0 →
          (∀ k ∈ Leg.bounds a l ++ Leg.bounds b m, 0 ≤ z.sign (Poly.scale k.1 (Leg.along a l).1.1 +
            Poly.scale k.2.1 (Leg.along a l).1.2.1 + Poly.scale k.2.2 (Leg.along a l).1.2.2) *
              z.sign (Leg.along a l).1.2.2) →
          ∃ s ∈ S, z.sign ((Leg.along a l).1.1 - Poly.scale s.1 (Leg.along a l).1.2.2) = 0 ∧
            z.sign ((Leg.along a l).1.2.1 - Poly.scale s.2 (Leg.along a l).1.2.2) = 0) ∧
        ∀ w ∈ (Leg.along a l).2, ((Leg.carrier b m).at_ w.1 w.2).isZero = true → Leg.holds a l w = true →
          Leg.holds b m w = true → S.contains w = true := by
  have body : (if ((Leg.box a l).meet (Leg.box b m)).isNone = true then some [] else
      if (joint (Leg.carrier b m) (Leg.along a l).1.1 (Leg.along a l).1.2.1 (Leg.along a l).1.2.2).isZero = true then
        some (([Leg.inside a l, Leg.inside b m].filter fun z => Leg.holds a l z && Leg.holds b m z) ++
          [a, l.stop, b, m.stop].filter fun z => Leg.holds a l z && Leg.holds b m z && !S.contains z).eraseDups
      else (joint (Leg.carrier b m) (Leg.along a l).1.1 (Leg.along a l).1.2.1 (Leg.along a l).1.2.2).roots >>= fun roots =>
        some ((List.map (fun z => match Leg.exactly z with
          | some t => [((Leg.along a l).1.1.eval t * ((Leg.along a l).1.2.2.eval t).inv,
              (Leg.along a l).1.2.1.eval t * ((Leg.along a l).1.2.2.eval t).inv)]
          | none => [a, l.stop, b, m.stop].eraseDups)
          (roots.filter fun z => (decide (z.sign (Leg.along a l).1.2.2 ≠ 0) &&
            (Leg.bounds a l ++ Leg.bounds b m).all fun k => decide (z.sign (Poly.scale k.1 (Leg.along a l).1.1 +
              Poly.scale k.2.1 (Leg.along a l).1.2.1 + Poly.scale k.2.2 (Leg.along a l).1.2.2) *
                z.sign (Leg.along a l).1.2.2 ≥ 0)) &&
            !S.any fun s => decide (z.sign ((Leg.along a l).1.1 - Poly.scale s.1 (Leg.along a l).1.2.2) = 0) &&
              decide (z.sign ((Leg.along a l).1.2.1 - Poly.scale s.2 (Leg.along a l).1.2.2) = 0))).flatten ++
          ((Leg.along a l).2.filter fun z => ((Leg.carrier b m).at_ z.1 z.2).isZero &&
            (Leg.holds a l z && Leg.holds b m z && !S.contains z)).toList).eraseDups) = some [] := by
    rcases rank with ⟨p, c, t, q, rfl, rfl⟩ | ⟨c, t, q, c', t', q', rfl, rfl⟩
    · unfold Leg.meets at h
      simp only [Nat.zero_le, ite_true] at h
      exact h
    · unfold Leg.meets at h
      simp only [le_refl, ite_true] at h
      exact h
  split_ifs at body with h1 h2
  · exact .inl h1
  · right; left
    have e := List.append_eq_nil_iff.1 (eraseDups_eq_nil (Option.some.inj body))
    refine ⟨h2, fun z mz k1 k2 => ?_, fun z mz k1 k2 => ?_⟩
    · exact List.filter_eq_nil_iff.1 e.1 z mz (by rw [k1, k2]; rfl)
    · by_contra n
      exact List.filter_eq_nil_iff.1 e.2 z mz (by rw [k1, k2, Bool.eq_false_iff.2 n]; rfl)
  · right; right
    obtain ⟨roots, hr, body⟩ := Option.bind_eq_some_iff.1 body
    have e := List.append_eq_nil_iff.1 (eraseDups_eq_nil (Option.some.inj body))
    refine ⟨roots, hr, fun z mz k1 k2 => ?_, fun w hw k1 k2 k3 => ?_⟩
    · by_contra n
      push Not at n
      have t := List.flatten_eq_nil_iff.1 e.1 _ (List.mem_map_of_mem (List.mem_filter.2 ⟨mz, ?_⟩))
      · split at t
        · cases t
        · cases eraseDups_eq_nil t
      · rw [Bool.and_eq_true, Bool.and_eq_true]
        refine ⟨⟨decide_eq_true k1, List.all_eq_true.2 fun k mk => decide_eq_true (k2 k mk)⟩, ?_⟩
        rw [Bool.not_eq_true', List.any_eq_false]
        intro s ms
        rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
        exact fun k => n s ms k.1 k.2
    · by_contra n
      have t := e.2
      rw [show (Leg.along a l).2 = some w from hw, Option.filter_some, ite_eq_left (by
        rw [k1, k2, k3, Bool.eq_false_iff.2 n]; rfl)] at t
      cases t

/-- Two legs meet at a place that the kernel finds as a root, only where they share an end. -/
theorem meets_roots {a b : P2} {l m : Leg} {S : List P2} (hl : Sound a l) (hm : Sound b m) (fS : ∀ s ∈ S, FitP s)
    {q : Conic} (hq : q.Fit) {z : ℝ × ℝ} (h1 : z ∈ legPoints (pt2 a) l) (h2 : z ∈ legPoints (pt2 b) m)
    (hz : conicAt q z = 0) {roots : List Alg}
    (hr : (joint q (Leg.along a l).1.1 (Leg.along a l).1.2.1 (Leg.along a l).1.2.2).roots = some roots)
    (t1 : ∀ z ∈ roots, z.sign (Leg.along a l).1.2.2 ≠ 0 →
      (∀ k ∈ Leg.bounds a l ++ Leg.bounds b m, 0 ≤ z.sign (Poly.scale k.1 (Leg.along a l).1.1 +
        Poly.scale k.2.1 (Leg.along a l).1.2.1 + Poly.scale k.2.2 (Leg.along a l).1.2.2) *
          z.sign (Leg.along a l).1.2.2) →
      ∃ s ∈ S, z.sign ((Leg.along a l).1.1 - Poly.scale s.1 (Leg.along a l).1.2.2) = 0 ∧
        z.sign ((Leg.along a l).1.2.1 - Poly.scale s.2 (Leg.along a l).1.2.2) = 0)
    (t2 : ∀ w ∈ (Leg.along a l).2, (q.at_ w.1 w.2).isZero = true → Leg.holds a l w = true →
      Leg.holds b m w = true → S.contains w = true) : ∃ s ∈ S, pt2 s = z := by
  have k1 := kept_bounds hl h1
  have k2 := kept_bounds hm h2
  obtain ⟨⟨fX, fY, fD⟩, far, pl⟩ := along_spec hl h1
  generalize Leg.along a l = w at *
  obtain ⟨⟨X, Y, D⟩, o⟩ := w
  dsimp only at *
  rcases pl with ⟨t, Dt, e1, e2⟩ | ⟨x, hx, rfl⟩
  · obtain ⟨fJ, ev⟩ := joint_spec hq fX fY fD
    have zero := ev t z e1 e2
    rw [hz, mul_zero] at zero
    obtain ⟨-, rs, all, -, mem⟩ := Poly.roots_spec fJ hr
    obtain ⟨i, hi, e⟩ := List.mem_iff_getElem.1 ((mem t).2 zero)
    have len := all.length_eq
    have is : (roots[i]'(len ▸ hi)).Is t := by
      have := (List.forall₂_iff_get.1 all).2 i (len ▸ hi) hi
      rwa [List.get_eq_getElem, List.get_eq_getElem, e] at this
    have sg : ∀ {p : Poly} {P : Polynomial ℝ}, PolyEq p P →
        (roots[i]'(len ▸ hi)).sign p = (SignType.sign (P.eval t) : ℤ) := fun h => by
      rw [Alg.sign_spec is h.1, h.2]; rfl
    have X1 : PolyEq X X.real := ⟨fX, rfl⟩
    have Y1 : PolyEq Y Y.real := ⟨fY, rfl⟩
    have D1 : PolyEq D D.real := ⟨fD, rfl⟩
    have sD := sg D1
    rw [_root_.sign_pos Dt] at sD
    obtain ⟨s, ms, s1, s2⟩ := t1 _ (List.getElem_mem (len ▸ hi)) (by rw [sD]; decide) fun k mk => by
      have kk : (k.1.Fit ∧ k.2.1.Fit ∧ k.2.2.Fit) ∧ 0 ≤ k.1.val * z.1 + k.2.1.val * z.2 + k.2.2.val :=
        (List.mem_append.1 mk).elim (k1 k) (k2 k)
      obtain ⟨⟨f1, f2, f3⟩, f4⟩ := kk
      rw [sD, sg (((PolyEq.scale (eq_self f1) X1).add (PolyEq.scale (eq_self f2) Y1)).add (PolyEq.scale (eq_self f3) D1))]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, e1, e2, SignType.coe_one, mul_one]
      refine sign_cast_nonneg_iff.2 ?_
      have := mul_nonneg f4 Dt.le
      linarith
    refine ⟨s, ms, ?_⟩
    have z0 : ∀ {p : Poly} {P : Polynomial ℝ}, PolyEq p P → (roots[i]'(len ▸ hi)).sign p = 0 → P.eval t = 0 := by
      intro p P h e
      rw [sg h] at e
      exact sign_eq_zero_iff.1 (by revert e; generalize SignType.sign (P.eval t) = u; revert u; decide)
    have g1 := z0 (X1.sub (PolyEq.scale (eq_self (fS s ms).1) D1)) s1
    have g2 := z0 (Y1.sub (PolyEq.scale (eq_self (fS s ms).2) D1)) s2
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, e1, e2, ← sub_mul] at g1 g2
    exact Prod.ext (by have := (mul_eq_zero.1 g1).resolve_right Dt.ne'; simp only [pt2]; linarith)
      (by have := (mul_eq_zero.1 g2).resolve_right Dt.ne'; simp only [pt2]; linarith)
  · have fx := far x hx
    have c := t2 x hx ((conicAt_eq hq fx).zero_iff.2 hz) (holds_of_kept fx k1) (holds_of_kept fx k2)
    obtain ⟨s, ms, e⟩ := List.contains_iff_exists_mem_beq.1 c
    exact ⟨s, ms, ((p2_beq fx (fS s ms)).1 e).symm⟩

end LeanKernel.Planar
