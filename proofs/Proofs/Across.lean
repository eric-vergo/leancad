import LeanKernel.Across
import Proofs.Between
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
together, where the ball is asked to lie outside it, or their difference, where inside. So the radius of a round over a face is that
of a ball that touches the three faces' surfaces. The other way, we prove that each ball which satisfies the three conditions is
found, where it is isolated.

A round takes or fills one region for each ball, between the ball and the outline that it goes over (`Solid.Rest.region`). We prove
that what is made agrees with the old solid at every point outside these regions, and that the region of a round over at least one
face has nothing of the ball in it.

Four things are open and only tested, in `Tests/Across.lean`: that the outline is read rightly from the boundary
(`Solid.Corner.next`), that the ball which is taken is the one that is meant (`Solid.Run.rests`), that its region lies between the
two contacts and has all that it should (`Solid.Rest.holds` and `Solid.Rest.only` look for that), and for which solids a round is
given and not refused.

We also prove that what is made is no more exact than the boundary it is read from.

## Main definitions

* `LeanKernel.Solid.Tangent.Holds`: a ball satisfies a condition.

## Main statements

* `LeanKernel.Solid.balls_sound`: each ball that is found satisfies the three conditions, and its radius is positive.
* `LeanKernel.Solid.balls_complete`: each isolated ball that satisfies them is found.
* `LeanKernel.Solid.tangent_line`, `LeanKernel.Solid.tangent_circle`: what the condition of a side says.
* `LeanKernel.Solid.tangent_fit`: that condition has well-formed numbers, as the two statements on balls ask.
* `LeanKernel.Solid.roundedRuns_points`: a round changes nothing outside its regions.
* `LeanKernel.Solid.region_ball`: a region has nothing of the ball in it.
* `LeanKernel.Solid.filletedAcross_ok`, `LeanKernel.Solid.filletedOver_ok`: both commands give such a round, by some balls.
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

/-- The direction in which the condition `t` changes fastest at the disc `v`. -/
noncomputable def Tangent.grad (t : Tangent) (v : V3 ℝ) : V3 ℝ :=
  t.lin.real + if t.round then ⟨2 * v.x, 2 * v.y, -(2 * v.z)⟩ else ⟨0, 0, 0⟩

/-- Every point of two planes is on the line that they share. -/
private theorem of_both (a b u : V3 ℝ) (d e : ℝ) (h : (a.cross b).dot (a.cross b) ≠ 0) (ha : a.dot u + d = 0)
    (hb : b.dot u + e = 0) :
    let w := a.cross b
    u = ((b.cross w).smul (-d) + (w.cross a).smul (-e)).smul (w.dot w)⁻¹ + w.smul ((w.dot w)⁻¹ * w.dot u) := by
  intro w
  have h : (w.dot w)⁻¹ * w.dot w = 1 := inv_mul_cancel₀ h
  rw [show -d = a.dot u by linarith, show -e = b.dot u by linarith]
  apply V3.ext' <;> simp only [smul_x, smul_y, smul_z, add_x, add_y, add_z]
  · refine (one_mul u.x).symm.trans (h ▸ ?_)
    simp only [w, V3.dot, V3.cross]; ring
  · refine (one_mul u.y).symm.trans (h ▸ ?_)
    simp only [w, V3.dot, V3.cross]; ring
  · refine (one_mul u.z).symm.trans (h ▸ ?_)
    simp only [w, V3.dot, V3.cross]; ring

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

private theorem ballsOn_spec {a b c : Tangent} (fa : a.Fit) (fb : b.Fit) (fc : c.Fit) (ra : a.round = false)
    (rb : b.round = false) {m : List (P2 × Surd)} (h : ballsOn a b c = .ok m) :
    (∀ e ∈ m, 0 < e.2.val ∧ a.Holds (discReal e) ∧ b.Holds (discReal e) ∧ c.Holds (discReal e)) ∧
    ∀ u, 0 < u.z → a.Holds u → b.Holds u → c.Holds u → (a.lin.real.cross b.lin.real).dot (c.grad u) ≠ 0 →
      ∃ e ∈ m, discReal e = u := by
  have fw : (a.lin.cross b.lin).Fit := fit_cross fa.1 fb.1
  unfold ballsOn at h
  simp only at h
  split at h
  · rename_i z
    cases h
    refine ⟨by simp, fun u _ _ _ _ k => absurd ?_ k⟩
    have z := (isZero_spec (fit_dot fw fw)).1 z
    rw [real_dot fw fw, real_cross fa.1 fb.1] at z
    generalize a.lin.real.cross b.lin.real = w at z
    simp only [V3.dot] at z ⊢
    have x0 : w.x = 0 := by nlinarith [mul_self_nonneg w.x, mul_self_nonneg w.y, mul_self_nonneg w.z]
    have y0 : w.y = 0 := by nlinarith [mul_self_nonneg w.x, mul_self_nonneg w.y, mul_self_nonneg w.z]
    have z0 : w.z = 0 := by nlinarith [mul_self_nonneg w.x, mul_self_nonneg w.y, mul_self_nonneg w.z]
    rw [x0, y0, z0]; ring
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
  have spec := curve_roots_spec (form fw fw).1 (add_fit (mul_fit two (form fv fw).1).1 (fit_dot fc.1 fw)).1
    (add_fit (add_fit (form fv fv).1 (fit_dot fc.1 fv)).1 fc.2).1 hts
  rw [val_add, val_add, val_add, val_mul two.real (form fv fw).1.real, v2, (form fw fw).2, (form fv fw).2, (form fv fv).2,
    real_dot fc.1 fw, real_dot fc.1 fv] at spec
  -- The third condition along the line, as the polynomial whose roots are taken.
  have third : ∀ t : ℝ, c.Holds (v.real + w.real.smul t) ↔
      (if c.round then w.x.val * w.x.val + w.y.val * w.y.val - w.z.val * w.z.val else 0) * t ^ 2 +
      (2 * (if c.round then v.x.val * w.x.val + v.y.val * w.y.val - v.z.val * w.z.val else 0) + c.lin.real.dot w.real) * t +
      ((if c.round then v.x.val * v.x.val + v.y.val * v.y.val - v.z.val * v.z.val else 0) + c.lin.real.dot v.real +
        c.d.val) = 0 := fun t => by
    refine iff_of_eq (congrArg (· = (0 : ℝ)) ?_)
    simp only [V3.real, V3.dot, V3.smul, add_x, add_y, add_z]
    split <;> ring
  have both := fun t => on_both a.lin.real b.lin.real a.d.val b.d.val t (by rw [← real_cross fa.1 fb.1, ew]; exact hw)
  simp only [← real_cross fa.1 fb.1, ew, ← ev] at both
  refine ⟨fun e he => ?_, fun u pos ha hb hc iso => ?_⟩
  · obtain ⟨q, hq, hs⟩ := List.mem_filterMap.1 he
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hq
    obtain ⟨ft, root⟩ := spec.1 t ht
    split at hs
    swap
    · cases hs
    rename_i pos
    cases hs
    have eq : (v + w.smul t).real = v.real + w.real.smul t.val := by rw [real_add, real_smul ft fw]
    refine ⟨(pos_iff (fit_add3 fv (fit_smul ft fw)).2.2).1 pos, ?_, ?_, ?_⟩
    · change a.Holds (v + w.smul t).real
      simpa [Tangent.Holds, ra, eq] using (both t.val).1
    · change b.Holds (v + w.smul t).real
      simpa [Tangent.Holds, rb, eq] using (both t.val).2
    · change c.Holds (v + w.smul t).real
      rw [eq]; exact (third _).2 root
  · have on := of_both a.lin.real b.lin.real u a.d.val b.d.val (by rw [← real_cross fa.1 fb.1, ew]; exact hw)
      (by simpa [Tangent.Holds, ra] using ha) (by simpa [Tangent.Holds, rb] using hb)
    simp only [← real_cross fa.1 fb.1, ew, ← ev] at on iso
    generalize (w.real.dot w.real)⁻¹ * w.real.dot u = t at on
    subst on
    obtain ⟨s, hs, rfl⟩ := spec.2 (fun ⟨k, k'⟩ => iso (by
      simp only [Tangent.grad, V3.real, V3.dot, V3.smul, add_x, add_y, add_z] at k k' ⊢
      split <;> rename_i r <;> simp only [r, ite_true, ite_false, Bool.false_eq_true] at k k'
      · linear_combination 2 * t * k + k'
      · linear_combination k')) t ((third t).1 hc)
    have eq : (v + w.smul s).real = v.real + w.real.smul s.val := by rw [real_add, real_smul (spec.1 s hs).1 fw]
    refine ⟨_, List.mem_filterMap.2 ⟨_, List.mem_map.2 ⟨s, hs, rfl⟩, ite_eq_left ?_⟩, eq⟩
    refine (pos_iff (fit_add3 fv (fit_smul (spec.1 s hs).1 fw)).2.2).2 ?_
    rw [← eq] at pos; exact pos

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
  · exact (ballsOn_spec f.1 f.2.1 f.2.2 flat.1 flat.2.1 h).1
  · intro x hx
    have k := (ballsOn_spec f.2.1 f.2.2 f.1 flat.1 flat.2 h).1 x hx
    exact ⟨k.1, k.2.2.2, k.2.1, k.2.2.1⟩
  · intro x hx
    have k := (ballsOn_spec f.2.2 (fless f.1 f.2.1) f.2.1 flat rfl h).1 x hx
    exact ⟨k.1, less round.1 round.2 k.2.2.1 k.2.2.2, k.2.2.2, k.2.1⟩
  · intro x hx
    have k := (ballsOn_spec (fless f.1 f.2.2) (fless f.2.1 f.2.2) f.2.2 rfl rfl h).1 x hx
    exact ⟨k.1, less round.1 round.2.2 k.2.1 k.2.2.2, less round.2.1 round.2.2 k.2.2.1 k.2.2.2, k.2.2.2⟩
  · cases h; simp

/-- Each ball that satisfies the three conditions is found, where it is isolated: where the directions in which the three change
fastest there do not lie in one plane. So a ball is missed only where one that is moved a little keeps to all three to first order. -/
theorem balls_complete {p q s : Tangent} (fp : p.Fit) (fq : q.Fit) (fs : s.Fit) {m : List (P2 × Surd)}
    (h : balls [p, q, s] = .ok m) {u : V3 ℝ} (pos : 0 < u.z) (hp : p.Holds u) (hq : q.Holds u) (hs : s.Holds u)
    (iso : ((p.grad u).cross (q.grad u)).dot (s.grad u) ≠ 0) : ∃ e ∈ m, discReal e = u := by
  have fless : ∀ {s t : Tangent}, s.Fit → t.Fit → Tangent.Fit ⟨false, s.lin - t.lin, s.d - t.d⟩ := fun hs ht =>
    ⟨fit_sub3 hs.1 ht.1, (sub_fit hs.2 ht.2).1⟩
  have less : ∀ {s t : Tangent}, s.round = true → t.round = true → s.Holds u → t.Holds u →
      Tangent.Holds ⟨false, s.lin - t.lin, s.d - t.d⟩ u := fun hs ht h k => by
    simp only [Tangent.Holds, hs, ht, ite_true, Bool.false_eq_true, ite_false, real_sub3, val_sub, V3.dot, sub_x, sub_y,
      sub_z] at h k ⊢
    linear_combination h - k
  unfold balls at h
  cases rp : p.round <;> cases rq : q.round <;> cases rs : s.round <;>
    simp only [List.partition, List.partition.loop, rp, rq, rs, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.cons_append] at h
  on_goal 1 => refine (ballsOn_spec fp fq fs rp rq h).2 u pos hp hq hs fun k => iso ?_
  on_goal 2 => refine (ballsOn_spec fp fq fs rp rq h).2 u pos hp hq hs fun k => iso ?_
  on_goal 3 => refine (ballsOn_spec fp fs fq rp rs h).2 u pos hp hs hq fun k => iso ?_
  on_goal 4 => refine (ballsOn_spec fp (fless fq fs) fs rp rfl h).2 u pos hp (less rq rs hq hs) hs fun k => iso ?_
  on_goal 5 => refine (ballsOn_spec fq fs fp rq rs h).2 u pos hq hs hp fun k => iso ?_
  on_goal 6 => refine (ballsOn_spec fq (fless fp fs) fs rq rfl h).2 u pos hq (less rp rs hp hs) hs fun k => iso ?_
  on_goal 7 => refine (ballsOn_spec fs (fless fp fq) fq rs rfl h).2 u pos hs (less rp rq hp hq) hq fun k => iso ?_
  on_goal 8 =>
    refine (ballsOn_spec (fless fp fs) (fless fq fs) fs rfl rfl h).2 u pos (less rp rs hp hs) (less rq rs hq hs) hs
      fun k => iso ?_
  all_goals
    simp only [Tangent.grad, rp, rq, rs, real_sub3, V3.dot, V3.cross, add_x, add_y, add_z, sub_x, sub_y, sub_z, ite_true,
      ite_false, Bool.false_eq_true] at k ⊢
    first | linear_combination k | linear_combination -k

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

/-- What the condition of a round side about `m` says, where the outward normal at `p` is `out`: the centre of the ball is as far from
`m` as the radius of the side and that of the ball together, where the ball is on the side of the circle away from `m`, and as their
difference where it is on the side of `m`. It is away from `m` where the solid is within the circle and the ball outside the solid, or
the other way round. -/
theorem tangent_circle {s : Side} {p m : P2} {outer : Bool} {t : Tangent} (hs : s.centre = some m) (h : s.tangent p outer = .ok t)
    (fs : s.out.1.Fit ∧ s.out.2.Fit) (fp : p.1.Fit ∧ p.2.Fit) (fm : m.1.Fit ∧ m.2.Fit) :
    ∃ R : ℝ, 0 ≤ R ∧ R ^ 2 = (p.1.val - m.1.val) ^ 2 + (p.2.val - m.2.val) ^ 2 ∧
      ∀ v, t.Holds v ↔ (v.x - m.1.val) ^ 2 + (v.y - m.2.val) ^ 2 =
        if (0 < (p.1.val - m.1.val) * s.out.1.val + (p.2.val - m.2.val) * s.out.2.val ↔ outer = true)
          then (R + v.z) ^ 2 else (R - v.z) ^ 2 := by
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
  have away : (dot2 (p.1 - m.1, p.2 - m.2) s.out).sign > 0 ↔
      0 < (p.1.val - m.1.val) * s.out.1.val + (p.2.val - m.2.val) * s.out.2.val := by
    simp only [dot2]
    rw [pos_iff (add_fit (mul_fit fx fs.1).1 (mul_fit fy fs.2).1).1]
    simp only [val_add, val_mul fx.real fs.1.real, val_mul fy.real fs.2.real, val_sub]
  generalize ek : (if (dot2 (p.1 - m.1, p.2 - m.2) s.out).sign > 0 then (if outer = true then 1 else -1 : Surd)
    else -(if outer = true then 1 else -1)) = k
  have hk : k.Fit ∧ k.val = if (0 < (p.1.val - m.1.val) * s.out.1.val + (p.2.val - m.2.val) * s.out.2.val ↔ outer = true)
      then 1 else -1 := by
    subst ek
    by_cases g : (dot2 (p.1 - m.1, p.2 - m.2) s.out).sign > 0 <;> have g' := g <;> rw [away] at g' <;> cases outer <;>
      simp [g, g', val_neg, one, f1, (neg_fit f1).1, (neg_fit (neg_fit f1).1).1]
  intro v
  have k2 : k.val ^ 2 = 1 := by rw [hk.2]; split <;> norm_num
  have e : (if (0 < (p.1.val - m.1.val) * s.out.1.val + (p.2.val - m.2.val) * s.out.2.val ↔ outer = true)
      then (r.val + v.z) ^ 2 else (r.val - v.z) ^ 2) = (r.val + k.val * v.z) ^ 2 := by
    rw [hk.2]; split <;> ring
  rw [e]
  simp only [Tangent.Holds, ite_true, V3.real, V3.dot, val_neg, val_sub, val_mul two.real fm.1.real, val_mul two.real fm.2.real,
    val_mul (mul_fit two hk.1).1.real root.1.real, val_mul two.real hk.1.real, v2, vd]
  simp only [dot2, val_add, val_mul fm.1.real fm.1.real, val_mul fm.2.real fm.2.real]
  constructor <;> intro h
  · linear_combination h - R2 - v.z ^ 2 * k2
  · linear_combination h + R2 + v.z ^ 2 * k2

/-- The numbers of the condition of a side are well-formed, as `balls_sound` and `balls_complete` ask for. -/
theorem tangent_fit {s : Side} {p : P2} {outer : Bool} {t : Tangent} (h : s.tangent p outer = .ok t)
    (fs : s.out.1.Fit ∧ s.out.2.Fit) (fp : p.1.Fit ∧ p.2.Fit) (fm : ∀ m ∈ s.centre, m.1.Fit ∧ m.2.Fit) : t.Fit := by
  have two : (2 : Surd).Fit := fit_ofRat 2
  have fk : (if outer then 1 else -1 : Surd).Fit := by
    cases outer <;> simp [show (1 : Surd).Fit from fit_ofRat 1, (neg_fit (show (1 : Surd).Fit from fit_ofRat 1)).1]
  have dot : ∀ {a b : P2}, a.1.Fit ∧ a.2.Fit → b.1.Fit ∧ b.2.Fit → (dot2 a b).Fit := fun ha hb =>
    (add_fit (mul_fit ha.1 hb.1).1 (mul_fit ha.2 hb.2).1).1
  unfold Side.tangent at h
  simp only at h
  split at h
  · cases h
    exact ⟨⟨fs.1, fs.2, (neg_fit fk).1⟩, (neg_fit (dot fs fp)).1⟩
  · rename_i m hm
    obtain ⟨r, hr, h⟩ := bind_eq_ok.1 h
    cases h
    have fm := fm m hm
    have fd : (p.1 - m.1).Fit ∧ (p.2 - m.2).Fit := ⟨(sub_fit fp.1 fm.1).1, (sub_fit fp.2 fm.2).1⟩
    have fw := @dot (p.1 - m.1, p.2 - m.2) (p.1 - m.1, p.2 - m.2) fd fd
    refine ⟨⟨(neg_fit (mul_fit two fm.1).1).1, (neg_fit (mul_fit two fm.2).1).1,
      (neg_fit (mul_fit (mul_fit two ?_).1 (rootOf_spec fw hr).1).1).1⟩, (sub_fit (dot fm fm) fw).1⟩
    split
    exacts [fk, (neg_fit fk).1]

/-! ### What a round leaves alone -/

private theorem points_put {c : Corner} {s q : Solid} {z : Space} (h : z ∉ q.points) :
    z ∈ (c.put s (some q)).points ↔ z ∈ s.points := by
  have taken : (s \ q).points = s.points \ q.points := rfl
  have joined : (s ∪ q).points = s.points ∪ q.points := rfl
  cases k : c.convex <;> simp [Corner.put, k, taken, joined, h]

/-- A round agrees with the old solid at every point that is in no region between a ball and the outline of its run
(`Rest.region`). It does not say where such a region lies. -/
theorem roundedRuns_points {s t : Solid} {b : Brep} {ways : List (List Edge)} {rests : List Rest}
    (h : s.roundedRuns b ways rests = .ok t) {z : Space}
    (hz : ∀ r ∈ rests, ∀ q, r.region (s, b) = .ok q → z ∉ q.points) : z ∈ t.points ↔ z ∈ s.points := by
  simp only [roundedRuns] at h
  obtain ⟨regions, hr, h⟩ := bind_eq_ok.1 h
  have key : ∀ (l : List Rest) (m : List (Rest × Solid)),
      l.mapM (fun t => return (t, ← t.region (s, b))) = Except.ok m → ∀ x ∈ m, x.1 ∈ l ∧ x.1.region (s, b) = .ok x.2 := by
    intro l
    induction l with
    | nil => intro m k x hx; cases k; cases hx
    | cons r l ih =>
      intro m k x hx
      rw [List.mapM_cons] at k
      obtain ⟨u, hu, k⟩ := bind_eq_ok.1 k
      obtain ⟨q, hq, hu⟩ := bind_eq_ok.1 hu
      obtain ⟨m', hm, k⟩ := bind_eq_ok.1 k
      cases hu
      cases k
      rcases List.mem_cons.1 hx with rfl | hx
      · exact ⟨List.mem_cons_self, hq⟩
      · exact ⟨List.mem_cons_of_mem _ (ih _ hm x hx).1, (ih _ hm x hx).2⟩
  have key := key rests regions hr
  have fold : ∀ (l : List (Rest × Solid)) (m : Solid), (∀ x ∈ l, z ∉ x.2.points) →
      (z ∈ (l.foldl (fun m (t, x) => t.run.edge.put m (some x)) m).points ↔ z ∈ m.points) := by
    intro l
    induction l with
    | nil => intro m _; rfl
    | cons x l ih =>
      intro m k
      exact (ih _ fun y hy => k y (List.mem_cons_of_mem _ hy)).trans (points_put (k x List.mem_cons_self))
  have e := fold regions s fun x hx => hz x.1 (key x hx).1 x.2 (key x hx).2
  repeat' obtain ⟨_, _, h⟩ := bind_eq_ok.1 h
  split at h
  all_goals
    repeat' obtain ⟨_, _, h⟩ := bind_eq_ok.1 h
    cases h
    rw [points_withMark', ← points_bare, bare_carrying, points_bare, e]

/-- The region of a round over at least one face has nothing of the ball in it, swept along the edge or round its axis. -/
theorem region_ball {r : Rest} {g : Solid × Brep} {q : Solid} (h : r.region g = .ok q)
    (far : ¬(r.run.a.length = 1 ∧ r.run.z.length = 1)) :
    ∃ d, r.run.edge.disc r.centre r.r = .ok d ∧ Disjoint q.points (prim [(d, false)] none).points := by
  simp only [Rest.region] at h
  obtain ⟨d, hd, h⟩ := bind_eq_ok.1 h
  split at h
  · rename_i k
    exact absurd (by simpa using k) far
  repeat' obtain ⟨_, _, h⟩ := bind_eq_ok.1 h
  cases h
  exact ⟨d, hd, Set.disjoint_left.2 fun _ k k' => k.2 k'⟩

end Solid

namespace Spec

/-- A solid rounded over the faces between two others is no more exact than its boundary. -/
def roundedRunsMark : Prop := ∀ (s t : Solid) (b : Brep) ways rests,
  s.roundedRuns b ways rests = .ok t → t.exactness ≤ b.exactness

/-- So is one that is rounded by the balls seen from any of the edges they go over. -/
def roundedByMark : Prop := ∀ (s t : Solid) (b : Brep) ways l, s.roundedBy b ways l = .ok t → t.exactness ≤ b.exactness

/-- So is one that is rounded from one face to another with a given radius. -/
def filletedAcrossMark : Prop := ∀ (s t : Solid) (b : Brep) one other r,
  Brep.make s = .ok b → s.filletedAcross one other r = .ok t → t.exactness ≤ b.exactness

/-- So is one with a face rounded away. -/
def filletedOverMark : Prop := ∀ (s t : Solid) (b : Brep) one middle other,
  Brep.make s = .ok b → s.filletedOver one middle other = .ok t → t.exactness ≤ b.exactness

end Spec

theorem Spec.roundedRunsMark_holds : Spec.roundedRunsMark := fun s t b ways rests h => by
  simp only [Solid.roundedRuns] at h
  repeat' obtain ⟨_, _, h⟩ := bind_eq_ok.1 h
  split at h
  all_goals
    repeat' obtain ⟨_, _, h⟩ := bind_eq_ok.1 h
    cases h
    exact Solid.withMark_le _ _

private theorem mapError_eq_ok {ε ε' α : Type} {f : ε → ε'} {x : Except ε α} {a : α} (h : x.mapError f = .ok a) :
    x = .ok a := by
  cases x with
  | error e => cases h
  | ok y => cases h; rfl

/-- What `Solid.roundedBy` gives is a round by some of the balls it is asked to try. -/
theorem Solid.roundedBy_ok {s t : Solid} {b : Brep} {ways : List (List Edge)} {l : List (List Rest)}
    (h : s.roundedBy b ways l = .ok t) :
    ∃ k : ℕ, s.roundedRuns b ways (l.filterMap fun t => t[k]?.or t.head?) = .ok t := by
  have go : ∀ (ks : List ℕ) (e : Refusal),
      roundedBy.go (fun k => s.roundedRuns b ways (l.filterMap fun t => t[k]?.or t.head?)) ks e = .ok t →
      ∃ k : ℕ, s.roundedRuns b ways (l.filterMap fun t => t[k]?.or t.head?) = .ok t := by
    intro ks
    induction ks with
    | nil => intro e h; cases h
    | cons k ks ih =>
      intro e h
      rw [roundedBy.go] at h
      split at h
      · cases h; exact ⟨k, by assumption⟩
      · exact ih _ h
  simp only [roundedBy] at h
  split at h
  · cases h; exact ⟨0, by assumption⟩
  · exact go _ _ h

theorem Spec.roundedByMark_holds : Spec.roundedByMark := fun s t b _ _ h =>
  let ⟨_, h⟩ := Solid.roundedBy_ok h
  Spec.roundedRunsMark_holds s t b _ _ h

/-- A round from one face to another is `Solid.roundedRuns` of some balls, so `Solid.roundedRuns_points` holds of it. That these
balls come from `Solid.restsOn` and touch the two faces is not stated here. -/
theorem Solid.filletedAcross_ok {s t : Solid} {b : Brep} {one other : List FacePick} {r : Surd} (h1 : Brep.make s = .ok b)
    (h : s.filletedAcross one other r = .ok t) : ∃ ways rests, s.roundedRuns b ways rests = .ok t := by
  simp only [Solid.filletedAcross, h1, Res.asked_eq_ok] at h
  repeat' first
    | exact (Solid.roundedBy_ok (mapError_eq_ok h)).elim fun _ h => ⟨_, _, h⟩
    | cases h
    | obtain ⟨_, hb, h⟩ := bind_eq_ok.1 h
      try cases hb
    | split at h

/-- So is a round over a face, with the same left open. -/
theorem Solid.filletedOver_ok {s t : Solid} {b : Brep} {one middle other : List FacePick} (h1 : Brep.make s = .ok b)
    (h : s.filletedOver one middle other = .ok t) : ∃ ways rests, s.roundedRuns b ways rests = .ok t := by
  simp only [Solid.filletedOver, h1, Res.asked_eq_ok] at h
  repeat' first
    | exact (Solid.roundedBy_ok h).elim fun _ h => ⟨_, _, h⟩
    | cases h
    | obtain ⟨_, hb, h⟩ := bind_eq_ok.1 h
      try cases hb

theorem Spec.filletedAcrossMark_holds : Spec.filletedAcrossMark := fun s t b _ _ _ h1 h =>
  let ⟨_, _, h⟩ := Solid.filletedAcross_ok h1 h
  Spec.roundedRunsMark_holds s t b _ _ h

theorem Spec.filletedOverMark_holds : Spec.filletedOverMark := fun s t b _ _ _ h1 h =>
  let ⟨_, _, h⟩ := Solid.filletedOver_ok h1 h
  Spec.roundedRunsMark_holds s t b _ _ h

end LeanKernel
