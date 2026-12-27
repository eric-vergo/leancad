import LeanKernel.Across
import Proofs.Hull
import Proofs.Marks
import Proofs.Placed
import Proofs.Quadratic
import Proofs.Section
import Proofs.Slant

/-!
# Balls that touch two faces, or three

A round over the faces between two others is made along the ball that `Solid.balls` finds. In this file we prove that each such ball
satisfies the three conditions it is found from, and that the condition of a side means that the ball touches it: its centre is one
radius from a straight side, on the side that is asked for, and from the centre of a round one it is as far as the two radii
together, or their difference. So the radius of a round over a face is that of a ball that touches the three faces' surfaces. That the
kernel takes the right one of several balls, and that the solid it makes is the one the ball leaves, is not covered.

We also prove that what is made is no more exact than the boundary it is read from.

## Main definitions

* `LeanKernel.Solid.Tangent.Holds`: a ball satisfies a condition.

## Main statements

* `LeanKernel.Solid.balls_sound`: each ball that is found satisfies the three conditions, and its radius is positive.
* `LeanKernel.Solid.tangent_line`, `LeanKernel.Solid.tangent_circle`: what the condition of a side says.
* `LeanKernel.Spec.filletedAcrossMark_holds`, `LeanKernel.Spec.filletedOverMark_holds`: the marks of the two rounds.

## Tags

fillet, face blend, full round, tangent circles, exactness
-/

namespace LeanKernel

open Surd

private theorem bind_eq_ok {ε α β : Type} {m : Except ε α} {f : α → Except ε β} {t : β} :
    m >>= f = .ok t ↔ ∃ x, m = .ok x ∧ f x = .ok t := by
  cases m <;> simp [bind, Except.bind]

namespace Solid

/-- The disc with the centre `(v.x, v.y)` and the radius `v.z` satisfies the condition `t`. -/
def Tangent.Holds (t : Tangent) (v : V3 ℝ) : Prop :=
  (if t.round then v.x ^ 2 + v.y ^ 2 - v.z ^ 2 else 0) + t.lin.real.dot v + t.d.val = 0

/-- The numbers of a condition are well-formed. -/
def Tangent.Fit (t : Tangent) : Prop := t.lin.Fit ∧ t.d.Fit

/-- A point of the line that two planes share, and the direction of that line, satisfy the equations of both. -/
private theorem on_both (a b : V3 ℝ) (d e t : ℝ) (h : (a.cross b).dot (a.cross b) ≠ 0) :
    let w := a.cross b
    let v := ((b.cross w).smul (-d) + (w.cross a).smul (-e)).smul (w.dot w)⁻¹ + w.smul t
    a.dot v + d = 0 ∧ b.dot v + e = 0 := by
  intro w v
  have h : (w.dot w)⁻¹ * w.dot w = 1 := inv_mul_cancel₀ h
  constructor
  · have k : a.dot v = -d * ((w.dot w)⁻¹ * w.dot w) := by
      simp only [v, w, V3.dot, V3.cross, V3.smul, add_x, add_y, add_z]; ring
    rw [k, h]; ring
  · have k : b.dot v = -e * ((w.dot w)⁻¹ * w.dot w) := by
      simp only [v, w, V3.dot, V3.cross, V3.smul, add_x, add_y, add_z]; ring
    rw [k, h]; ring

/-- A disc that is found, as a point of space with its radius for the third coordinate. -/
noncomputable def discReal (e : P2 × Surd) : V3 ℝ := ⟨e.1.1.val, e.1.2.val, e.2.val⟩

private theorem ballsOn_sound {a b c : Tangent} (fa : a.Fit) (fb : b.Fit) (fc : c.Fit) (ra : a.round = false)
    (rb : b.round = false) {m : List (P2 × Surd)} (h : ballsOn a b c = .ok m) :
    ∀ e ∈ m, 0 < e.2.val ∧ a.Holds (discReal e) ∧ b.Holds (discReal e) ∧ c.Holds (discReal e) := by
  have fw : (a.lin.cross b.lin).Fit := fit_cross fa.1 fb.1
  unfold ballsOn at h
  simp only at h
  split at h
  · cases h; simp
  rename_i nz
  generalize ew : a.lin.cross b.lin = w at h fw nz
  have fww := fit_dot fw fw
  have hw : w.real.dot w.real ≠ 0 := fun k => nz ((isZero_spec fww).2 (by rw [real_dot fw fw, k]))
  have iw := inv_spec fww
  have fs := fit_add3 (fit_smul (neg_fit fa.2).1 (fit_cross fb.1 fw)) (fit_smul (neg_fit fb.2).1 (fit_cross fw fa.1))
  have fv := fit_smul iw.1 fs
  have ev : (((b.lin.cross w).smul (-a.d) + (w.cross a.lin).smul (-b.d)).smul (w.dot w).inv).real =
      ((b.lin.real.cross w.real).smul (-a.d.val) + (w.real.cross a.lin.real).smul (-b.d.val)).smul (w.real.dot w.real)⁻¹ := by
    rw [real_smul iw.1 fs, iw.2, real_dot fw fw, real_add, real_smul (neg_fit fa.2).1 (fit_cross fb.1 fw),
      real_smul (neg_fit fb.2).1 (fit_cross fw fa.1), real_cross fb.1 fw, real_cross fw fa.1, val_neg, val_neg]
  generalize ((b.lin.cross w).smul (-a.d) + (w.cross a.lin).smul (-b.d)).smul (w.dot w).inv = v at h fv ev
  -- The form of the third condition, and its value.
  have form : ∀ {x y : P3}, x.Fit → y.Fit →
      (if c.round then x.x * y.x + x.y * y.y - x.z * y.z else 0 : Surd).Fit ∧
      (if c.round then x.x * y.x + x.y * y.y - x.z * y.z else 0 : Surd).val =
        if c.round then x.x.val * y.x.val + x.y.val * y.y.val - x.z.val * y.z.val else 0 := fun hx hy => by
    split
    · have f1 := (mul_fit hx.1 hy.1).1
      have f2 := (mul_fit hx.2.1 hy.2.1).1
      have f3 := (mul_fit hx.2.2 hy.2.2).1
      refine ⟨(sub_fit (add_fit f1 f2).1 f3).1, ?_⟩
      rw [val_sub, val_add, val_mul hx.1.real hy.1.real, val_mul hx.2.1.real hy.2.1.real, val_mul hx.2.2.real hy.2.2.real]
    · exact ⟨fit_ofRat 0, (val_ofRat 0).trans Rat.cast_zero⟩
  have two : (2 : Surd).Fit := fit_ofRat 2
  have v2 : (2 : Surd).val = 2 := by rw [show (2 : Surd) = ofRat 2 from rfl, val_ofRat]; norm_num
  obtain ⟨ts, hts, h⟩ := bind_eq_ok.1 h
  cases h
  have roots := (curve_roots_spec (form fw fw).1 (add_fit (mul_fit two (form fv fw).1).1 (fit_dot fc.1 fw)).1
    (add_fit (add_fit (form fv fv).1 (fit_dot fc.1 fv)).1 fc.2).1 hts).1
  intro e he
  obtain ⟨q, hq, hs⟩ := List.mem_filterMap.1 he
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hq
  obtain ⟨ft, root⟩ := roots t ht
  split at hs
  swap
  · cases hs
  rename_i pos
  cases hs
  have fq := fit_add3 fv (fit_smul ft fw)
  have eq : (v + w.smul t).real = v.real + w.real.smul t.val := by rw [real_add, real_smul ft fw]
  have both := on_both a.lin.real b.lin.real a.d.val b.d.val t.val (by rw [← real_cross fa.1 fb.1, ew]; exact hw)
  simp only [← real_cross fa.1 fb.1, ew] at both
  rw [← ev, ← eq] at both
  refine ⟨(pos_iff fq.2.2).1 pos, ?_, ?_, ?_⟩
  · change a.Holds (v + w.smul t).real
    simpa [Tangent.Holds, ra] using both.1
  · change b.Holds (v + w.smul t).real
    simpa [Tangent.Holds, rb] using both.2
  · change c.Holds (v + w.smul t).real
    rw [val_add, val_add, val_add, val_mul two.real (form fv fw).1.real, v2, (form fw fw).2, (form fv fw).2, (form fv fv).2,
      real_dot fc.1 fw, real_dot fc.1 fv] at root
    rw [Tangent.Holds, eq]
    simp only [V3.real, V3.dot, V3.smul, add_x, add_y, add_z] at root ⊢
    split at root <;> rename_i k <;> simp only [k, ite_true, ite_false, Bool.false_eq_true] <;> linear_combination root

/-- Each ball that is found satisfies the three conditions, and its radius is positive. -/
theorem balls_sound {l : List Tangent} (fl : ∀ t ∈ l, t.Fit) {m : List (P2 × Surd)} (h : balls l = .ok m) :
    ∀ e ∈ m, 0 < e.2.val ∧ ∀ t ∈ l, t.Holds (discReal e) := by
  have less : ∀ {s t : Tangent} {v : V3 ℝ}, s.round = true → t.round = true →
      Tangent.Holds ⟨false, s.lin - t.lin, s.d - t.d⟩ v → t.Holds v → s.Holds v := fun hs ht h k => by
    simp only [Tangent.Holds, hs, ht, ite_true, Bool.false_eq_true, ite_false, real_sub3, val_sub, V3.dot, sub_x, sub_y,
      sub_z] at h k ⊢
    linear_combination h + k
  have fless : ∀ {s t : Tangent}, s.Fit → t.Fit → Tangent.Fit ⟨false, s.lin - t.lin, s.d - t.d⟩ := fun hs ht =>
    ⟨fit_sub3 hs.1 ht.1, (sub_fit hs.2 ht.2).1⟩
  have parts : ∀ t, t ∈ l ↔ t ∈ (l.partition (·.round)).1 ∨ t ∈ (l.partition (·.round)).2 := fun t => by
    simp only [List.partition_eq_filter_filter, List.mem_filter, Function.comp]
    cases t.round <;> simp
  have round : ∀ t ∈ (l.partition (·.round)).1, t.round = true := fun t ht => by
    simp only [List.partition_eq_filter_filter, List.mem_filter] at ht; exact ht.2
  have flat : ∀ t ∈ (l.partition (·.round)).2, t.round = false := fun t ht => by
    simp only [List.partition_eq_filter_filter, List.mem_filter, Function.comp] at ht; simpa using ht.2
  have f := fun t ht => fl t ((parts t).2 ht)
  simp only [parts]
  unfold balls at h
  simp only at h
  split at h <;> rename_i e <;>
    simp only [e, List.mem_cons, List.not_mem_nil, or_false, false_or, or_assoc, forall_eq_or_imp, forall_eq] at round flat f ⊢
  · exact ballsOn_sound f.1 f.2.1 f.2.2 flat.1 flat.2.1 h
  · intro x hx
    have k := ballsOn_sound f.2.1 f.2.2 f.1 flat.1 flat.2 h x hx
    exact ⟨k.1, k.2.2.2, k.2.1, k.2.2.1⟩
  · intro x hx
    have k := ballsOn_sound f.2.2 (fless f.1 f.2.1) f.2.1 flat rfl h x hx
    exact ⟨k.1, less round.1 round.2 k.2.2.1 k.2.2.2, k.2.2.2, k.2.1⟩
  · intro x hx
    have k := ballsOn_sound (fless f.1 f.2.2) (fless f.2.1 f.2.2) f.2.2 rfl rfl h x hx
    exact ⟨k.1, less round.1 round.2.2 k.2.1 k.2.2.2, less round.2.1 round.2.2 k.2.2.1 k.2.2.2, k.2.2.2⟩
  · cases h; simp

/-- What the condition of a straight side says, where its normal `out` has length 1: the centre is one radius from the line, outside of the
solid where `outer` holds and else inside. -/
theorem tangent_line {s : Side} {p : P2} {outer : Bool} {t : Tangent} (hs : s.centre = none) (h : s.tangent p outer = .ok t)
    (fs : s.out.1.Fit ∧ s.out.2.Fit) (fp : p.1.Fit ∧ p.2.Fit) (v : V3 ℝ) :
    t.Holds v ↔ s.out.1.val * (v.x - p.1.val) + s.out.2.val * (v.y - p.2.val) = if outer then v.z else -v.z := by
  have one : (1 : Surd).val = 1 := by rw [show (1 : Surd) = ofRat 1 from rfl, val_ofRat]; norm_num
  simp only [Side.tangent, hs] at h
  cases h
  simp only [Tangent.Holds, Bool.false_eq_true, ite_false, V3.real, V3.dot, dot2, val_neg, val_add, val_mul fs.1.real fp.1.real,
    val_mul fs.2.real fp.2.real]
  cases outer <;> simp only [Bool.false_eq_true, ite_false, ite_true, val_neg, one] <;> constructor <;> intro h <;> linarith

/-- What the condition of a round side about `m` says: the centre of the ball is as far from `m` as the radius of the side and that
of the ball together, or as their difference. -/
theorem tangent_circle {s : Side} {p m : P2} {outer : Bool} {t : Tangent} (hs : s.centre = some m) (h : s.tangent p outer = .ok t)
    (fp : p.1.Fit ∧ p.2.Fit) (fm : m.1.Fit ∧ m.2.Fit) :
    ∃ R : ℝ, 0 ≤ R ∧ R ^ 2 = (p.1.val - m.1.val) ^ 2 + (p.2.val - m.2.val) ^ 2 ∧ ∃ k : ℝ, (k = 1 ∨ k = -1) ∧
      ∀ v, t.Holds v ↔ (v.x - m.1.val) ^ 2 + (v.y - m.2.val) ^ 2 = (R + k * v.z) ^ 2 := by
  have one : (1 : Surd).val = 1 := by rw [show (1 : Surd) = ofRat 1 from rfl, val_ofRat]; norm_num
  have two : (2 : Surd).Fit := fit_ofRat 2
  have v2 : (2 : Surd).val = 2 := by rw [show (2 : Surd) = ofRat 2 from rfl, val_ofRat]; norm_num
  have f1 : (1 : Surd).Fit := fit_ofRat 1
  simp only [Side.tangent, hs] at h
  obtain ⟨r, hr, h⟩ := bind_eq_ok.1 h
  cases h
  have fx := (sub_fit fp.1 fm.1).1
  have fy := (sub_fit fp.2 fm.2).1
  have fd := (add_fit (mul_fit fx fx).1 (mul_fit fy fy).1).1
  have root := rootOf_spec fd hr
  have vd : (dot2 (p.1 - m.1, p.2 - m.2) (p.1 - m.1, p.2 - m.2)).val = (p.1.val - m.1.val) ^ 2 + (p.2.val - m.2.val) ^ 2 := by
    simp only [dot2, val_add, val_mul fx.real fx.real, val_mul fy.real fy.real, val_sub]; ring
  have R2 : r.val ^ 2 = (p.1.val - m.1.val) ^ 2 + (p.2.val - m.2.val) ^ 2 := by
    have v0 : 0 ≤ (dot2 (p.1 - m.1, p.2 - m.2) (p.1 - m.1, p.2 - m.2)).val := by rw [vd]; positivity
    rw [root.2]; exact (Real.sq_sqrt v0).trans vd
  refine ⟨r.val, by rw [root.2]; exact Real.sqrt_nonneg _, R2, ?_⟩
  generalize ek : (if (dot2 (p.1 - m.1, p.2 - m.2) s.out).sign > 0 then (if outer = true then 1 else -1 : Surd)
    else -(if outer = true then 1 else -1)) = k
  have hk : k.Fit ∧ (k.val = 1 ∨ k.val = -1) := by
    subst ek
    split <;> cases outer <;> simp [val_neg, one, f1, (neg_fit f1).1, (neg_fit (neg_fit f1).1).1]
  refine ⟨k.val, hk.2, fun v => ?_⟩
  have k2 : k.val ^ 2 = 1 := by rcases hk.2 with h | h <;> rw [h] <;> norm_num
  simp only [Tangent.Holds, ite_true, V3.real, V3.dot, val_neg, val_sub, val_mul two.real fm.1.real, val_mul two.real fm.2.real,
    val_mul (mul_fit two hk.1).1.real root.1.real, val_mul two.real hk.1.real, v2, vd]
  simp only [dot2, val_add, val_mul fm.1.real fm.1.real, val_mul fm.2.real fm.2.real]
  constructor <;> intro h
  · linear_combination h - R2 - v.z ^ 2 * k2
  · linear_combination h + R2 + v.z ^ 2 * k2

end Solid

namespace Spec

/-- A solid rounded over the faces between two others is no more exact than its boundary. -/
def roundedRunsMark : Prop := ∀ (s t : Solid) (b : Brep) rests, s.roundedRuns b rests = .ok t → t.exactness ≤ b.exactness

/-- So is one that is rounded from one face to another with a given radius. -/
def filletedAcrossMark : Prop := ∀ (s t : Solid) (b : Brep) one other r,
  Brep.make s = .ok b → s.filletedAcross one other r = .ok t → t.exactness ≤ b.exactness

/-- So is one with a face rounded away. -/
def filletedOverMark : Prop := ∀ (s t : Solid) (b : Brep) one middle other,
  Brep.make s = .ok b → s.filletedOver one middle other = .ok t → t.exactness ≤ b.exactness

end Spec

theorem Spec.roundedRunsMark_holds : Spec.roundedRunsMark := fun s t b rests h => by
  simp only [Solid.roundedRuns] at h
  repeat' obtain ⟨_, _, h⟩ := bind_eq_ok.1 h
  cases h
  exact Solid.withMark_le _ _

private theorem mapError_eq_ok {ε ε' α : Type} {f : ε → ε'} {x : Except ε α} {a : α} (h : x.mapError f = .ok a) :
    x = .ok a := by
  cases x with
  | error e => cases h
  | ok y => cases h; rfl

theorem Spec.filletedAcrossMark_holds : Spec.filletedAcrossMark := fun s t b one other r h1 h => by
  simp only [Solid.filletedAcross, h1, Res.asked_eq_ok] at h
  repeat' first
    | exact Spec.roundedRunsMark_holds s t b _ (mapError_eq_ok h)
    | cases h
    | obtain ⟨_, hb, h⟩ := bind_eq_ok.1 h
      try cases hb
    | split at h

theorem Spec.filletedOverMark_holds : Spec.filletedOverMark := fun s t b one middle other h1 h => by
  simp only [Solid.filletedOver, h1, Res.asked_eq_ok] at h
  repeat' first
    | exact Spec.roundedRunsMark_holds s t b _ h
    | cases h
    | obtain ⟨_, hb, h⟩ := bind_eq_ok.1 h
      try cases hb

end LeanKernel
