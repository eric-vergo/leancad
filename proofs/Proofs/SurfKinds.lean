import LeanKernel.Bounds
import Proofs.Side
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# What the bounds on volume need of each kind of surface

This file proves, kind by kind, the facts about the kernel's surfaces that `Proofs/Laws.lean` states as laws and that
are not in `Proofs/Side.lean` or `Proofs/Placed.lean`. A new kind of surface needs its case here; the proofs that take
the laws, such as `Proofs/Bounds.lean`, stay as they are.

## Main definitions

* `LeanKernel.Linear.Near`: a real number is within the remainder of a linear form's value at a point of a box.
* `LeanKernel.cutOff`: the points of space inside a surface, or outside it.

## Main statements

* `LeanKernel.Linear.near_alike`: the kernel's arithmetic of linear forms keeps `Near`.
* `LeanKernel.plain_spec`: over a box where a surface is plain, its side is the sign of its polynomial.
* `LeanKernel.Solid.cutOff_measurable`: the points inside a surface, or outside it, are a Borel set.

## Tags

implicit surface, side, linear form, remainder, measurable set
-/

open MeasureTheory

namespace LeanKernel

abbrev R3 := Fin 3 → ℝ
def V3.at_ (p : R3) : V3 ℝ := ⟨p 0, p 1, p 2⟩

/-! ### The polynomial of a surface over a box -/

namespace Linear

/-- The value of the linear form at a point of the box, apart from the remainder. -/
noncomputable def flat (a : Linear) (d : V3 ℝ) : ℝ := a.mid + (a.x * d.x + a.y * d.y + a.z * d.z)

def Within (d : V3 ℝ) : Prop := |d.x| ≤ 1 ∧ |d.y| ≤ 1 ∧ |d.z| ≤ 1

/-- At the point `d`, the value `r` is within `off` of `a.flat d`. -/
def Near (d : V3 ℝ) (a : Linear) (r : ℝ) : Prop := |r - a.flat d| ≤ a.off

theorem abs_cast (q : ℚ) : ((abs q : ℚ) : ℝ) = |(q : ℝ)| := by
  unfold abs; split_ifs with h
  · rw [abs_of_neg (by exact_mod_cast h)]; push_cast; rfl
  · rw [abs_of_nonneg (by exact_mod_cast not_lt.1 h)]

theorem reach_spec {d : V3 ℝ} (h : Within d) (a : Linear) : |a.x * d.x + a.y * d.y + a.z * d.z| ≤ a.reach := by
  have k : ∀ {q : ℚ} {t : ℝ}, |t| ≤ 1 → |q * t| ≤ ((abs q : ℚ) : ℝ) := fun {q t} l => by
    rw [abs_mul, abs_cast]; exact mul_le_of_le_one_right (abs_nonneg _) l
  unfold reach; push_cast
  exact (abs_add_three _ _ _).trans (add_le_add (add_le_add (k h.1) (k h.2.1)) (k h.2.2))

theorem near_alike {d : V3 ℝ} (h : Within d) : Alike (Near d) where
  add {a b c e} x y := by
    change |_ - flat (⟨a.mid + c.mid, a.x + c.x, a.y + c.y, a.z + c.z, a.off + c.off⟩ : Linear) d| ≤ ((a.off + c.off : ℚ) : ℝ)
    have := abs_add_le (b - a.flat d) (e - c.flat d)
    push_cast; refine le_trans (le_of_eq ?_) (this.trans (add_le_add x y)); congr 1; unfold flat; push_cast; ring
  sub {a b c e} x y := by
    change |_ - flat (⟨a.mid - c.mid, a.x - c.x, a.y - c.y, a.z - c.z, a.off + c.off⟩ : Linear) d| ≤ ((a.off + c.off : ℚ) : ℝ)
    have := abs_sub (b - a.flat d) (e - c.flat d)
    push_cast; refine le_trans (le_of_eq ?_) (this.trans (add_le_add x y)); congr 1; unfold flat; push_cast; ring
  mul {a b c e} x y := by
    change |_ - flat (⟨a.mid * c.mid, a.mid * c.x + c.mid * a.x, a.mid * c.y + c.mid * a.y, a.mid * c.z + c.mid * a.z,
      a.reach * c.reach + (abs a.mid + a.reach) * c.off + (abs c.mid + c.reach) * a.off + a.off * c.off⟩ : Linear) d| ≤
      ((a.reach * c.reach + (abs a.mid + a.reach) * c.off + (abs c.mid + c.reach) * a.off + a.off * c.off : ℚ) : ℝ)
    have p := reach_spec h a; have q := reach_spec h c
    have u : |a.flat d| ≤ ((abs a.mid + a.reach : ℚ) : ℝ) := by
      push_cast; rw [abs_cast]; exact (abs_add_le _ _).trans (add_le_add le_rfl p)
    have v : |c.flat d| ≤ ((abs c.mid + c.reach : ℚ) : ℝ) := by
      push_cast; rw [abs_cast]; exact (abs_add_le _ _).trans (add_le_add le_rfl q)
    have a0 := (abs_nonneg _).trans x; have c0 := (abs_nonneg _).trans y
    have e1 : b * e - flat (⟨a.mid * c.mid, a.mid * c.x + c.mid * a.x, a.mid * c.y + c.mid * a.y, a.mid * c.z + c.mid * a.z,
        a.reach * c.reach + (abs a.mid + a.reach) * c.off + (abs c.mid + c.reach) * a.off + a.off * c.off⟩ : Linear) d =
        (a.x * d.x + a.y * d.y + a.z * d.z) * (c.x * d.x + c.y * d.y + c.z * d.z) + a.flat d * (e - c.flat d) +
        c.flat d * (b - a.flat d) + (b - a.flat d) * (e - c.flat d) := by unfold flat; push_cast; ring
    rw [e1]; push_cast at u v ⊢
    have t1 := mul_le_mul p q (abs_nonneg _) ((abs_nonneg _).trans p)
    have t2 := mul_le_mul u y (abs_nonneg _) ((abs_nonneg _).trans u)
    have t3 := mul_le_mul v x (abs_nonneg _) ((abs_nonneg _).trans v)
    have t4 := mul_le_mul x y (abs_nonneg _) a0
    rw [← abs_mul] at t1 t2 t3 t4
    exact (abs_add_le _ _).trans (add_le_add ((abs_add_three _ _ _).trans (add_le_add (add_le_add t1 t2) t3)) t4)
  of {x} k := by
    have i := Iv.ofSurd_spec Iv.bits k.real
    change |x.val - flat (⟨((Iv.ofSurd x).lo + (Iv.ofSurd x).hi) / 2, 0, 0, 0, ((Iv.ofSurd x).hi - (Iv.ofSurd x).lo) / 2⟩ : Linear) d| ≤
      ((((Iv.ofSurd x).hi - (Iv.ofSurd x).lo) / 2 : ℚ) : ℝ)
    have l : ((Iv.ofSurd x).lo : ℝ) ≤ x.val := i.1
    have u : x.val ≤ ((Iv.ofSurd x).hi : ℝ) := i.2
    unfold flat; push_cast; rw [abs_le]; constructor <;> linarith

end Linear

theorem plain_spec {s : Surf} (hs : s.Fit) {b : V3 Iv} {p : V3 ℝ} (k : b.Rel Iv.Holds p) (h : s.plain b = true) :
    s.sideAt p ≤ 0 ↔ s.poly p ≤ 0 := by
  have z : ∀ x : ℝ, SignType.sign x ≤ 0 ↔ x ≤ 0 := fun x => by
    rcases lt_trichotomy x 0 with l | rfl | l
    · simp [sign_neg l, l.le]
    · simp
    · rw [sign_pos l]; exact ⟨fun n => absurd n (by decide), fun n => absurd l n.not_gt⟩
  cases s with
  | cone c a k2 =>
    have v := holds_alike.dot (holds_alike.of3 (R := Iv.Holds) hs.2.1) (holds_alike.sub3 k (holds_alike.of3 hs.1))
    have l : (0 : ℝ) ≤ (V3.of a).dot (p - V3.of c) := le_trans (by exact_mod_cast of_decide_eq_true h) v.1
    simp only [Surf.sideAt]; rw [ite_eq_right (not_lt.2 l)]; exact z _
  | torus c a R r =>
    have v := holds_alike.twice hs.1 hs.2.2.1 hs.2.2.2 k
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h
    have l : (0 : ℝ) ≤ Surf.twice c R r p := le_trans (by exact_mod_cast of_decide_eq_true h2) v.1
    have n : ¬ R.val < 0 := fun n => by
      have := (sign_lt hs.2.2.1).2 n; have := of_decide_eq_true h1; omega
    simp only [Surf.sideAt]; rw [ite_eq_right n, ite_eq_right (not_lt.2 l)]; exact z _
  | husk => cases h
  | plate => cases h
  | eave => cases h
  | bead => cases h
  | spun => cases h
  | lathe => cases h
  | wall => cases h
  | _ => exact z _

/-! ### The points inside a surface -/

/-- The part of a box inside a surface, or outside it. -/
def cutOff (s : Surf) (flip : Bool) : Set R3 := {p | if flip then ¬ s.sideAt (V3.at_ p) ≤ 0 else s.sideAt (V3.at_ p) ≤ 0}

namespace Solid

local instance : MeasurableSpace SignType := ⊤
local instance : MeasurableSingletonClass SignType := ⟨fun _ => trivial⟩

theorem sub_parts (a b : V3 ℝ) : (a - b).x = a.x - b.x ∧ (a - b).y = a.y - b.y ∧ (a - b).z = a.z - b.z := ⟨rfl, rfl, rfl⟩

theorem husked_continuous (c x y z : P3) (long : Bool) (r : Surd) :
    let t := fun p : R3 => Surf.husked x y z long r (V3.at_ p - V3.of c)
    (Continuous fun p => (t p).1) ∧ (Continuous fun p => (t p).2.1) ∧ (Continuous fun p => (t p).2.2.1) ∧
      (Continuous fun p => (t p).2.2.2.1) ∧ Continuous fun p => (t p).2.2.2.2 := by
  cases long <;> refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [Surf.husked, Surf.parallel, V3.dot, V3.of, V3.at_, sub_parts, ite_true, ite_false, Bool.false_eq_true] <;> fun_prop

section
variable {f g : R3 → Surf.Twin ℝ} {m : R3 → ℝ}

/-- Numbers `x + y √m` that vary continuously. -/
def Goes (f : R3 → Surf.Twin ℝ) : Prop := (Continuous fun p => (f p).x) ∧ Continuous fun p => (f p).y

theorem Goes.add (a : Goes f) (b : Goes g) : Goes fun p => (Surf.Twin.arith (m p)).add (f p) (g p) := ⟨a.1.add b.1, a.2.add b.2⟩
theorem Goes.sub (a : Goes f) (b : Goes g) : Goes fun p => (Surf.Twin.arith (m p)).sub (f p) (g p) := ⟨a.1.sub b.1, a.2.sub b.2⟩
theorem Goes.mul (hm : Continuous m) (a : Goes f) (b : Goes g) : Goes fun p => (Surf.Twin.arith (m p)).mul (f p) (g p) :=
  ⟨(a.1.mul b.1).add (hm.mul (a.2.mul b.2)), (a.1.mul b.2).add (a.2.mul b.1)⟩
theorem Goes.of (s : Surd) : Goes fun p => (Surf.Twin.arith (m p)).of s := ⟨continuous_const, continuous_const⟩

theorem Goes.parallel (hm : Continuous m) {e : R3 → Surf.Twin ℝ} (a : Goes f) (b : Goes g) (k : Surd) (he : Goes e) :
    Goes fun p => (@Surf.parallel _ (Surf.Twin.arith (m p)) (f p) (g p) k (e p)).1 := by
  have add := fun {f g : R3 → Surf.Twin ℝ} (a : Goes f) (b : Goes g) => a.add (m := m) b
  have sub := fun {f g : R3 → Surf.Twin ℝ} (a : Goes f) (b : Goes g) => a.sub (m := m) b
  have mul := fun {f g : R3 → Surf.Twin ℝ} (a : Goes f) (b : Goes g) => a.mul hm b
  have of := Goes.of (m := m)
  have kb := mul (of k) b
  have c2 := sub (add (add a kb) (of (2 * k - 1))) he
  have c1 := add (sub (mul kb (of (1 - 2 * k))) (mul (of k) a)) (mul (sub (of k) he) (of (1 - k)))
  have c0 := mul kb (of (k * (k - 1)))
  exact sub (sub (sub (add (mul (mul c2 c2) (mul c1 c1)) (mul (of 4) (mul c1 (mul c1 c1)))) (mul (of 4) (mul (mul c2 (mul c2 c2)) c0)))
    (mul (of 18) (mul (mul c2 c1) c0))) (mul (of 27) (mul c0 c0))
end

theorem rolled_continuous {x y t : R3 → ℝ} (hx : Continuous x) (hy : Continuous y) (ht : Continuous t) (k s : Surd) :
    let t := fun p : R3 => Surf.rolled (x p) (y p) (t p) k s
    ((Continuous fun p => (t p).1.1) ∧ (Continuous fun p => (t p).1.2.1) ∧ (Continuous fun p => (t p).1.2.2.1) ∧
      (Continuous fun p => (t p).1.2.2.2.1) ∧ Continuous fun p => (t p).1.2.2.2.2) ∧ (Continuous fun p => (t p).2.1) ∧
      (Continuous fun p => (t p).2.2.1) ∧ (Continuous fun p => (t p).2.2.2.1) ∧ Continuous fun p => (t p).2.2.2.2 := by
  have hm : Continuous fun p => (Arith.of 1 : ℝ) - t p * t p := by fun_prop
  have v := Goes.parallel hm (f := fun p => ⟨x p * x p, Arith.of 0⟩) (g := fun p => ⟨y p * y p, Arith.of 0⟩)
    (e := fun p => ⟨Arith.of s * (Arith.of 1 + (Arith.of 1 - t p * t p)), Arith.of (2 * s)⟩)
    ⟨hx.mul hx, continuous_const⟩ ⟨hy.mul hy, continuous_const⟩ k ⟨continuous_const.mul (continuous_const.add hm), continuous_const⟩
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, (v.1.mul v.1).sub (hm.mul (v.2.mul v.2)), v.1, hm, ht⟩ <;>
    simp only [Surf.rolled, Surf.parallel] <;> fun_prop

theorem beaded_continuous (c x y a : P3) :
    let t := fun p : R3 => Surf.beaded x y a (V3.at_ p - V3.of c)
    ((Continuous fun p => (t p).1.1) ∧ (Continuous fun p => (t p).1.2.1) ∧ (Continuous fun p => (t p).1.2.2.1) ∧
      (Continuous fun p => (t p).1.2.2.2.1) ∧ Continuous fun p => (t p).1.2.2.2.2) ∧ (Continuous fun p => (t p).2.1) ∧
      (Continuous fun p => (t p).2.2.1) ∧ (Continuous fun p => (t p).2.2.2.1) ∧ Continuous fun p => (t p).2.2.2.2 := by
  have g : ∀ u : P3, Continuous fun p : R3 => (Arith.of (1 / u.dot u) : ℝ) * (V3.of u).dot (V3.at_ p - V3.of c) := fun u => by
    simp only [V3.dot, V3.of, V3.at_, sub_parts]; fun_prop
  exact rolled_continuous (g x) (g y) (g a) _ _

theorem turning_continuous (c a : P3) (q : Conic) :
    let t := fun p : R3 => Surf.turning a q (V3.at_ p - V3.of c)
    (Continuous fun p => (t p).1) ∧ (Continuous fun p => (t p).2.1) ∧ Continuous fun p => (t p).2.2 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [Surf.turning, V3.dot, V3.of, V3.at_, sub_parts] <;> fun_prop

theorem lathed_continuous (c a : P3) (o v w : Surd × Surd) (b : Surd) :
    let t := fun p : R3 => Surf.lathed a o v w b (V3.at_ p - V3.of c)
    (Continuous fun p => (t p).1) ∧ (Continuous fun p => (t p).2.1) ∧ (Continuous fun p => (t p).2.2.1) ∧
      (Continuous fun p => (t p).2.2.2.1) ∧ Continuous fun p => (t p).2.2.2.2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp only [Surf.lathed, V3.dot, V3.of, V3.at_, sub_parts] <;> fun_prop

theorem eaved_continuous (c x y r : P3) :
    let t := fun p : R3 => Surf.eaved x y r (V3.at_ p - V3.of c)
    (Continuous fun p => (t p).1.1) ∧ (Continuous fun p => (t p).1.2.1) ∧ (Continuous fun p => (t p).1.2.2.1) ∧
      (Continuous fun p => (t p).1.2.2.2.1) ∧ (Continuous fun p => (t p).1.2.2.2.2) ∧ Continuous fun p => (t p).2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [Surf.eaved, Surf.parallel, V3.dot, V3.of, V3.at_, sub_parts] <;> fun_prop

theorem plated_continuous (c x y : P3) (r : Surd) :
    let t := fun p : R3 => Surf.plated x y r (V3.at_ p - V3.of c)
    (Continuous fun p => (t p).1.1) ∧ (Continuous fun p => (t p).1.2.1) ∧ (Continuous fun p => (t p).1.2.2.1) ∧
      (Continuous fun p => (t p).1.2.2.2.1) ∧ (Continuous fun p => (t p).1.2.2.2.2) ∧ Continuous fun p => (t p).2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [Surf.plated, Surf.parallel, V3.dot, V3.of, V3.at_, sub_parts] <;> fun_prop

theorem cutOff_measurable (s : Surf) (flip : Bool) : MeasurableSet (cutOff s flip) := by
  have m : Measurable fun p : R3 => s.sideAt (V3.at_ p) := by
    have sg : Measurable (SignType.sign : ℝ → SignType) := by
      refine measurable_to_countable' fun x => ?_
      cases x
      · convert measurableSet_singleton (0 : ℝ) using 1; ext x; simp [sign_eq_zero_iff]
      · convert measurableSet_Iio (a := (0 : ℝ)) using 1; ext x; exact sign_eq_neg_one_iff
      · convert measurableSet_Ioi (a := (0 : ℝ)) using 1; ext x; exact sign_eq_one_iff
    have v : Measurable fun p : R3 => SignType.sign (s.poly (V3.at_ p)) := by
      refine sg.comp (Continuous.measurable ?_)
      cases s with
      | husk c x y z long r => exact (husked_continuous c x y z long r).1
      | wall c v w b => simp only [wall_poly, Surf.flat, V3.dot, V3.of, V3.at_, sub_parts]; fun_prop
      | spun c a q => have k := turning_continuous c a q; exact (k.2.1.mul k.2.1).sub ((k.1.mul k.1).mul k.2.2)
      | lathe c a o g w b => have k := lathed_continuous c a o g w b; exact (k.2.1.mul k.2.1).sub ((k.1.mul k.1).mul k.2.2.1)
      | bead c x y a => exact (beaded_continuous c x y a).2.1
      | eave c x y a => exact (eaved_continuous c x y a).1
      | plate c x y r => have k := plated_continuous c x y r; exact k.1.mul k.2.2.2.2.2
      | _ => simp only [Surf.poly, Surf.shares, V3.dot, V3.of, V3.at_, sub_parts]; fun_prop
    cases s with
    | cone c a k2 =>
      refine Measurable.ite (measurableSet_lt (Continuous.measurable ?_) measurable_const) measurable_const v
      simp only [V3.dot, V3.of, V3.at_, sub_parts]; fun_prop
    | torus c a R r =>
      have k : Measurable fun p : R3 => Surf.twice c R r (V3.at_ p) := by
        refine Continuous.measurable ?_
        simp only [Surf.twice, V3.dot, V3.of, V3.at_, sub_parts]; fun_prop
      have neg : MeasurableSet {p : R3 | Surf.twice c R r (V3.at_ p) < 0} := measurableSet_lt k measurable_const
      refine Measurable.ite (MeasurableSet.const _) (Measurable.ite neg ((measurable_of_countable _).comp v)
        (Measurable.ite ((measurableSet_eq_fun k measurable_const).inter (v (measurableSet_singleton 0))) measurable_const
          measurable_const)) (Measurable.ite neg measurable_const v)
    | wall c x y b =>
      refine Measurable.ite (measurableSet_lt (Continuous.measurable ?_) measurable_const) measurable_const v
      simp only [Surf.flat, V3.dot, V3.of, V3.at_, sub_parts]; fun_prop
    | spun c a q =>
      obtain ⟨k1, k2, _⟩ := turning_continuous c a q
      exact (measurable_of_countable fun t : SignType × SignType × SignType => Surf.spunSide t.1 t.2.1 t.2.2).comp
        ((sg.comp k1.measurable).prodMk ((sg.comp k2.measurable).prodMk v))
    | lathe c a o g w b =>
      obtain ⟨k1, k2, k3, k4, k5⟩ := lathed_continuous c a o g w b
      have sp := measurable_of_countable fun t : SignType × SignType × SignType => Surf.spunSide t.1 t.2.1 t.2.2
      have x : Measurable fun p : R3 => SignType.sign ((Surf.lathed a o g w b (V3.at_ p - V3.of c)).2.2.2.2 *
          (Surf.lathed a o g w b (V3.at_ p - V3.of c)).2.2.2.2 - (Surf.lathed a o g w b (V3.at_ p - V3.of c)).2.2.2.1 *
          (Surf.lathed a o g w b (V3.at_ p - V3.of c)).2.2.2.1 * (Surf.lathed a o g w b (V3.at_ p - V3.of c)).2.2.1) :=
        sg.comp ((k5.mul k5).sub ((k4.mul k4).mul k3)).measurable
      have far := sp.comp ((sg.comp k4.measurable).prodMk ((sg.comp k5.measurable).prodMk x))
      exact Measurable.ite (far (Set.to_countable {x : SignType | x < 0}).measurableSet) measurable_const
        (sp.comp ((sg.comp k1.measurable).prodMk ((sg.comp k2.measurable).prodMk v)))
    | bead c x y r outer =>
      obtain ⟨⟨k1, k2, k3, k4, k5⟩, l1, l2, l3, l4⟩ := beaded_continuous c x y r
      exact (measurable_of_countable fun t : (SignType × SignType × SignType × SignType × SignType) × SignType × SignType × SignType × SignType =>
        Surf.beadSide outer t.1.2.1 (Surf.huskSide false t.1.1 1 t.1.2.2.1 t.1.2.2.2.1 t.1.2.2.2.2) t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2).comp
          (((sg.comp k1.measurable).prodMk ((sg.comp k2.measurable).prodMk ((sg.comp k3.measurable).prodMk
            ((sg.comp k4.measurable).prodMk (sg.comp k5.measurable))))).prodMk ((sg.comp l1.measurable).prodMk
              ((sg.comp l2.measurable).prodMk ((sg.comp l3.measurable).prodMk (sg.comp l4.measurable)))))
    | eave c x y r =>
      obtain ⟨k1, k2, k3, k4, k5, k6⟩ := eaved_continuous c x y r
      exact (measurable_of_countable fun t : SignType × SignType × SignType × SignType × SignType × SignType =>
        Surf.eaveSide t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2).comp
          ((sg.comp k1.measurable).prodMk ((sg.comp k2.measurable).prodMk ((sg.comp k3.measurable).prodMk
            ((sg.comp k4.measurable).prodMk ((sg.comp k5.measurable).prodMk (sg.comp k6.measurable))))))
    | plate c x y r =>
      obtain ⟨k1, k2, k3, k4, k5, k6⟩ := plated_continuous c x y r
      exact (measurable_of_countable fun t : SignType × SignType × SignType × SignType × SignType × SignType =>
        Surf.plateSide t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2).comp
          ((sg.comp k1.measurable).prodMk ((sg.comp k2.measurable).prodMk ((sg.comp k3.measurable).prodMk
            ((sg.comp k4.measurable).prodMk ((sg.comp k5.measurable).prodMk (sg.comp k6.measurable))))))
    | husk c x y z long r =>
      obtain ⟨k1, k2, k3, k4, k5⟩ := husked_continuous c x y z long r
      exact (measurable_of_countable fun t : SignType × SignType × SignType × SignType × SignType =>
        Surf.huskSide (decide (r.val < 0)) t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2).comp
          ((sg.comp k1.measurable).prodMk ((sg.comp k2.measurable).prodMk ((sg.comp k3.measurable).prodMk
            ((sg.comp k4.measurable).prodMk (sg.comp k5.measurable)))))
    | _ => exact v
  cases flip
  · have e : cutOff s false = (fun p => s.sideAt (V3.at_ p)) ⁻¹' {x | x ≤ 0} := by ext p; simp [cutOff]
    rw [e]; exact m trivial
  · have e : cutOff s true = (fun p => s.sideAt (V3.at_ p)) ⁻¹' {x | ¬ x ≤ 0} := by ext p; simp [cutOff]
    rw [e]; exact m trivial

end Solid
end LeanKernel
