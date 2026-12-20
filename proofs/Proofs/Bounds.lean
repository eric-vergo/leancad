import LeanKernel.Bounds
import Proofs.Side
import Proofs.Halves
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Volume bounds for any recipe

This file proves that the volume of any recipe lies between the two numbers the kernel gives for it.

A recipe's points are determined by the sides of its surfaces, as the kernel computes them and `side_spec` proves,
whatever its surfaces are and however it is put together.

## Main definitions

* `LeanKernel.Solid.body`: a recipe's point set, including the surfaces that bound it.
* `LeanKernel.Solid.Fit`: the numbers defining all the surfaces of a recipe are fit.
* `LeanKernel.Box.set`: the points of a box, without its three lower faces.
* `LeanKernel.Solid.Boxed`: each part of a recipe that is assigned a box lies inside it.

## Main statements

* `LeanKernel.half_spec`: the part of a box inside a half-space is the fraction `halfShare` gives.
* `LeanKernel.share_spec`: the part of a box inside a surface lies between the two fractions `Box.share` gives.
* `LeanKernel.Solid.bounds_spec`: the volume of the part of any recipe inside a box lies between the kernel's two
  numbers.
* `LeanKernel.Solid.extent_spec`: the box computed for a recipe contains all of it.

## Tags

volume, bounds, bisection, recipe, CSG, interval arithmetic
-/

open MeasureTheory

namespace LeanKernel

abbrev R3 := Fin 3 → ℝ
def V3.at_ (p : R3) : V3 ℝ := ⟨p 0, p 1, p 2⟩

/-- A recipe's point set, including the surfaces that bound it. -/
def Solid.body : Solid → Set R3
  | .prim sides _ => {p | ∀ s ∈ sides, if s.2 then ¬ s.1.sideAt (V3.at_ p) ≤ 0 else s.1.sideAt (V3.at_ p) ≤ 0}
  | .union a b => a.body ∪ b.body
  | .inter a b => a.body ∩ b.body
  | .diff a b => a.body \ b.body
  | .refused _ => ∅
  | .note _ s => s.body

/-- A recipe is fit when the numbers defining all its surfaces are fit. -/
def Solid.Fit : Solid → Prop
  | .prim sides _ => ∀ s ∈ sides, s.1.Fit
  | .union a b | .inter a b | .diff a b => a.Fit ∧ b.Fit
  | .refused _ => True
  | .note _ s => s.Fit

/-- The points of a box, without its three lower faces. Without them, the two halves of a box share no point. -/
def Box.set (b : Box) : Set R3 :=
  Set.univ.pi fun i => Set.Ioc (![(b.lo.1 : ℝ), b.lo.2.1, b.lo.2.2] i) (![(b.hi.1 : ℝ), b.hi.2.1, b.hi.2.2] i)

theorem Box.mem_set {b : Box} {p : R3} : p ∈ b.set ↔
    ((b.lo.1 : ℝ) < p 0 ∧ p 0 ≤ b.hi.1) ∧ ((b.lo.2.1 : ℝ) < p 1 ∧ p 1 ≤ b.hi.2.1) ∧ ((b.lo.2.2 : ℝ) < p 2 ∧ p 2 ≤ b.hi.2.2) := by
  simp [Box.set, Fin.forall_fin_succ]

/-- A box is right when its two corners are in order in each coordinate. -/
def Box.Right (b : Box) : Prop := b.lo.1 ≤ b.hi.1 ∧ b.lo.2.1 ≤ b.hi.2.1 ∧ b.lo.2.2 ≤ b.hi.2.2

theorem Box.volume_nonneg {b : Box} (h : b.Right) : 0 ≤ b.volume :=
  mul_nonneg (mul_nonneg (sub_nonneg.2 h.1) (sub_nonneg.2 h.2.1)) (sub_nonneg.2 h.2.2)

theorem Box.volume_spec {b : Box} (h : b.Right) : MeasureTheory.volume b.set = ENNReal.ofReal b.volume := by
  have x : (0 : ℝ) ≤ b.hi.1 - b.lo.1 := sub_nonneg.2 (by exact_mod_cast h.1)
  have y : (0 : ℝ) ≤ b.hi.2.1 - b.lo.2.1 := sub_nonneg.2 (by exact_mod_cast h.2.1)
  rw [Box.set, Real.volume_pi_Ioc, Fin.prod_univ_three, Box.volume]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val]
  rw [← ENNReal.ofReal_mul x, ← ENNReal.ofReal_mul (mul_nonneg x y)]
  push_cast; rfl

theorem Box.measurable (b : Box) : MeasurableSet b.set := MeasurableSet.univ_pi fun _ => measurableSet_Ioc

theorem Box.holds {b : Box} {p : R3} (h : p ∈ b.set) : b.ivs.Rel Iv.Holds (V3.at_ p) := by
  obtain ⟨x, y, z⟩ := Box.mem_set.1 h
  exact ⟨⟨x.1.le, x.2⟩, ⟨y.1.le, y.2⟩, ⟨z.1.le, z.2⟩⟩

/-! ### The part of a box cut off by a surface -/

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

/-- What `halfShare` computes, over the reals. -/
noncomputable def alongR (f : ℝ → ℝ) (a t : ℝ) : ℝ := (f (t + a) - f (t - a)) / a

theorem halfShare_cast (x y z t : ℚ) : ((halfShare x y z t : ℚ) : ℝ) = alongR (alongR (alongR Halves.p3 z) y) x t / 8 := by
  simp [halfShare, alongR, Halves.p3]

theorem along_shift {f : ℝ → ℝ} {x u : ℝ} (hu : u ≠ 0) (hx : x ≠ 0) (m w t : ℝ) :
    Halves.along f (x / u) (m - u) (m + u) (t + x / u * m + w) = u * alongR (fun t => f (t + w)) x t := by
  unfold Halves.along alongR
  rw [show t + x / u * m + w - x / u * (m - u) = t + x + w by field_simp; ring,
    show t + x / u * m + w - x / u * (m + u) = t - x + w by field_simp; ring]
  field_simp

/-- The part of a box inside a half-space is the fraction `halfShare` gives. -/
theorem half_spec {m u : Fin 3 → ℝ} (hu : ∀ i, 0 < u i) {x y z : ℚ} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) (t : ℚ) :
    0 ≤ ((halfShare x y z t : ℚ) : ℝ) ∧
    volume {p : R3 | (∀ i, p i ∈ Set.Ioc (m i - u i) (m i + u i)) ∧
      x * ((p 0 - m 0) / u 0) + y * ((p 1 - m 1) / u 1) + z * ((p 2 - m 2) / u 2) ≤ (t : ℝ)} =
      ENNReal.ofReal (8 * (u 0 * u 1 * u 2) * (halfShare x y z t : ℚ)) := by
  have x0 : (x : ℝ) ≠ 0 := by exact_mod_cast hx
  have y0 : (y : ℝ) ≠ 0 := by exact_mod_cast hy
  have z0 : (z : ℝ) ≠ 0 := by exact_mod_cast hz
  have a0 := div_ne_zero x0 (hu 0).ne'; have b0 := div_ne_zero y0 (hu 1).ne'; have c0 := div_ne_zero z0 (hu 2).ne'
  have lh : ∀ i, m i - u i ≤ m i + u i := fun i => by linarith [hu i]
  have v := Halves.volume_half a0 b0 c0 lh (t + x / u 0 * m 0 + (y / u 1 * m 1 + z / u 2 * m 2))
  have n := Halves.along_nonneg (Halves.along_deriv (Halves.along_deriv Halves.deriv3 (z / u 2) (m 2 - u 2) (m 2 + u 2)) (y / u 1) (m 1 - u 1) (m 1 + u 1))
    (Halves.along_cont (Halves.along_cont Halves.cont2 ..) ..)
    (fun _ => Halves.along_nonneg (Halves.along_deriv Halves.deriv2 (z / u 2) _ _) (Halves.along_cont Halves.cont1 ..)
      (fun _ => Halves.len_nonneg c0 (lh 2) _) b0 (lh 1) _) a0 (lh 0) (t + x / u 0 * m 0 + (y / u 1 * m 1 + z / u 2 * m 2))
  have e : Halves.along (Halves.along (Halves.along Halves.p3 (z / u 2) (m 2 - u 2) (m 2 + u 2)) (y / u 1) (m 1 - u 1) (m 1 + u 1))
      (x / u 0) (m 0 - u 0) (m 0 + u 0) (t + x / u 0 * m 0 + (y / u 1 * m 1 + z / u 2 * m 2)) =
      8 * (u 0 * u 1 * u 2) * ((halfShare x y z t : ℚ) : ℝ) := by
    rw [along_shift (hu 0).ne' x0, halfShare_cast]
    have i1 : (fun t => Halves.along Halves.p3 (z / u 2) (m 2 - u 2) (m 2 + u 2) (t + z / u 2 * m 2)) =
        fun t => u 2 * alongR Halves.p3 z t := by
      funext t; have := along_shift (f := Halves.p3) (hu 2).ne' z0 (m 2) 0 t; simpa using this
    have i2 : (fun t => Halves.along (Halves.along Halves.p3 (z / u 2) (m 2 - u 2) (m 2 + u 2)) (y / u 1) (m 1 - u 1) (m 1 + u 1)
        (t + (y / u 1 * m 1 + z / u 2 * m 2))) = fun t => u 1 * (u 2 * alongR (alongR Halves.p3 z) y t) := by
      funext t; rw [← add_assoc, along_shift (hu 1).ne' y0, i1]; unfold alongR; ring
    rw [i2]; unfold alongR; ring
  rw [e] at v n
  refine ⟨?_, ?_⟩
  · have p : 0 < 8 * (u 0 * u 1 * u 2) := by have := hu 0; have := hu 1; have := hu 2; positivity
    exact nonneg_of_mul_nonneg_right n p
  · rw [← v]; congr 1; ext p
    simp only [Set.mem_ofPred_eq]
    have : ∀ (x p m u : ℝ), x * ((p - m) / u) = x / u * p - x / u * m := fun x p m u => by ring
    rw [this, this, this]
    constructor <;> rintro ⟨h, k⟩ <;> exact ⟨h, by linarith⟩

/-- The part of a box inside a surface, or outside it. -/
def cutOff (s : Surf) (flip : Bool) : Set R3 := {p | if flip then ¬ s.sideAt (V3.at_ p) ≤ 0 else s.sideAt (V3.at_ p) ≤ 0}

theorem Box.empty {b : Box} (h : ¬ (b.lo.1 < b.hi.1 ∧ b.lo.2.1 < b.hi.2.1 ∧ b.lo.2.2 < b.hi.2.2)) : b.set = ∅ :=
  Set.eq_empty_of_forall_notMem fun p m => by
    obtain ⟨x, y, z⟩ := Box.mem_set.1 m
    exact h ⟨by exact_mod_cast x.1.trans_le x.2, by exact_mod_cast y.1.trans_le y.2, by exact_mod_cast z.1.trans_le z.2⟩

/-- The part of a box inside a surface lies between the two fractions `Box.share` gives. -/
theorem share_spec {s : Surf} (hs : s.Fit) {b : Box} (hb : b.Right) {flip : Bool} {lo hi : ℚ} (h : b.share s flip = some (lo, hi)) :
    ENNReal.ofReal ((b.volume * lo : ℚ) : ℝ) ≤ volume (cutOff s flip ∩ b.set) ∧
      volume (cutOff s flip ∩ b.set) ≤ ENNReal.ofReal ((b.volume * hi : ℚ) : ℝ) ∧
      0 ≤ b.volume * lo ∧ 0 ≤ b.volume * hi := by
  by_cases nd : b.lo.1 < b.hi.1 ∧ b.lo.2.1 < b.hi.2.1 ∧ b.lo.2.2 < b.hi.2.2
  swap
  · have v := Box.volume_spec hb
    rw [Box.empty nd, measure_empty] at v
    have z : b.volume = 0 := le_antisymm (by have := ENNReal.ofReal_eq_zero.1 v.symm; exact_mod_cast this) (Box.volume_nonneg hb)
    rw [Box.empty nd, z]; simp
  obtain ⟨n0, n1, n2⟩ := nd
  let m : Fin 3 → ℝ := ![(((b.lo.1 + b.hi.1) / 2 : ℚ) : ℝ), ((b.lo.2.1 + b.hi.2.1) / 2 : ℚ), ((b.lo.2.2 + b.hi.2.2) / 2 : ℚ)]
  let u : Fin 3 → ℝ := ![(((b.hi.1 - b.lo.1) / 2 : ℚ) : ℝ), ((b.hi.2.1 - b.lo.2.1) / 2 : ℚ), ((b.hi.2.2 - b.lo.2.2) / 2 : ℚ)]
  have r0 : (b.lo.1 : ℝ) < b.hi.1 := by exact_mod_cast n0
  have r1 : (b.lo.2.1 : ℝ) < b.hi.2.1 := by exact_mod_cast n1
  have r2 : (b.lo.2.2 : ℝ) < b.hi.2.2 := by exact_mod_cast n2
  have hu : ∀ i, 0 < u i := by
    intro i; fin_cases i <;> simp [u] <;> linarith
  have set_eq : b.set = {p : R3 | ∀ i, p i ∈ Set.Ioc (m i - u i) (m i + u i)} := by
    ext p; rw [Box.mem_set]; simp only [Set.mem_ofPred_eq, Fin.forall_fin_succ, Set.mem_Ioc]
    simp [m, u]
    constructor
    · rintro ⟨⟨_, _⟩, ⟨_, _⟩, _, _⟩; refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
    · rintro ⟨⟨_, _⟩, ⟨_, _⟩, _, _⟩; refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  have vol : (b.volume : ℝ) = 8 * (u 0 * u 1 * u 2) := by simp [Box.volume, u]; ring
  have V := Box.volume_spec hb
  have Vp : (0 : ℝ) < b.volume := by rw [vol]; have := hu 0; have := hu 1; have := hu 2; positivity
  unfold Box.share at h
  by_cases hp : s.plain b.ivs = true
  swap
  · simp [hp] at h
  simp only [hp, Bool.not_true, Bool.false_eq_true, ite_false] at h
  generalize ef : (s.poly ⟨(⟨(b.lo.1 + b.hi.1) / 2, (b.hi.1 - b.lo.1) / 2, 0, 0, 0⟩ : Linear),
    ⟨(b.lo.2.1 + b.hi.2.1) / 2, 0, (b.hi.2.1 - b.lo.2.1) / 2, 0, 0⟩, ⟨(b.lo.2.2 + b.hi.2.2) / 2, 0, 0, (b.hi.2.2 - b.lo.2.2) / 2, 0⟩⟩) = f at h
  by_cases hr : f.reach = 0
  · simp [hr] at h
  rw [ite_eq_right hr] at h
  -- The polynomial is close to a linear one.
  let d : R3 → V3 ℝ := fun p => ⟨(p 0 - m 0) / u 0, (p 1 - m 1) / u 1, (p 2 - m 2) / u 2⟩
  have within : ∀ p ∈ b.set, Linear.Within (d p) := by
    intro p hp; rw [set_eq] at hp
    have k : ∀ i, |(p i - m i) / u i| ≤ 1 := fun i => by
      rw [abs_div, abs_of_pos (hu i), div_le_one (hu i), abs_le]
      have := hp i; constructor <;> linarith [this.1, this.2]
    exact ⟨k 0, k 1, k 2⟩
  have near : ∀ p ∈ b.set, |s.poly (V3.at_ p) - f.flat (d p)| ≤ f.off := by
    intro p hp
    rw [← ef]
    refine (Linear.near_alike (within p hp)).poly hs ⟨?_, ?_, ?_⟩
    · have := (hu 0).ne'
      have e : (((b.hi.1 - b.lo.1) / 2 : ℚ) : ℝ) = u 0 := rfl
      have g : (((b.lo.1 + b.hi.1) / 2 : ℚ) : ℝ) = m 0 := rfl
      simp only [Linear.Near, Linear.flat, V3.at_, d, e, g]; rw [mul_div_cancel₀ _ this]; simp
    · have := (hu 1).ne'
      have e : (((b.hi.2.1 - b.lo.2.1) / 2 : ℚ) : ℝ) = u 1 := rfl
      have g : (((b.lo.2.1 + b.hi.2.1) / 2 : ℚ) : ℝ) = m 1 := rfl
      simp only [Linear.Near, Linear.flat, V3.at_, d, e, g]; rw [mul_div_cancel₀ _ this]; simp
    · have := (hu 2).ne'
      have e : (((b.hi.2.2 - b.lo.2.2) / 2 : ℚ) : ℝ) = u 2 := rfl
      have g : (((b.lo.2.2 + b.hi.2.2) / 2 : ℚ) : ℝ) = m 2 := rfl
      simp only [Linear.Near, Linear.flat, V3.at_, d, e, g]; rw [mul_div_cancel₀ _ this]; simp
  -- Zero slopes are replaced by a small one.
  set little : ℚ := f.reach / (2 ^ 40 : ℕ) with hl
  have reach0 : 0 ≤ f.reach := by
    have a0 : ∀ q, 0 ≤ Linear.abs q := fun q => by unfold Linear.abs; split_ifs <;> linarith
    exact add_nonneg (add_nonneg (a0 _) (a0 _)) (a0 _)
  have lp : 0 < little := div_pos (lt_of_le_of_ne reach0 (Ne.symm hr)) (by positivity)
  let slope : ℚ → ℚ := fun a => if a = 0 then little else a
  have slope0 : ∀ a, slope a ≠ 0 := fun a => by dsimp [slope]; split_ifs with k; exacts [lp.ne', k]
  have slope1 : ∀ (a : ℚ) (t : ℝ), |t| ≤ 1 → |(slope a : ℝ) * t - a * t| ≤ little := fun a t ht => by
    dsimp [slope]; split_ifs with k
    · subst k; push_cast; rw [zero_mul, sub_zero, abs_mul, abs_of_pos (by exact_mod_cast lp)]
      exact mul_le_of_le_one_right (by exact_mod_cast lp.le) ht
    · rw [sub_self, abs_zero]; exact_mod_cast lp.le
  let H : ℚ → Set R3 := fun t => {p : R3 | (∀ i, p i ∈ Set.Ioc (m i - u i) (m i + u i)) ∧
      slope f.x * ((p 0 - m 0) / u 0) + slope f.y * ((p 1 - m 1) / u 1) + slope f.z * ((p 2 - m 2) / u 2) ≤ (t : ℝ)}
  have hH := fun t => half_spec (m := m) hu (slope0 f.x) (slope0 f.y) (slope0 f.z) t
  let In : Set R3 := {p | s.poly (V3.at_ p) ≤ 0} ∩ b.set
  have close : ∀ p ∈ b.set, |(slope f.x * ((p 0 - m 0) / u 0) + slope f.y * ((p 1 - m 1) / u 1) + slope f.z * ((p 2 - m 2) / u 2) : ℝ) -
      (s.poly (V3.at_ p) - f.mid)| ≤ f.off + 3 * little := by
    intro p hp
    obtain ⟨w0, w1, w2⟩ := within p hp
    have a := abs_le.1 (slope1 f.x _ w0); have b' := abs_le.1 (slope1 f.y _ w1); have c := abs_le.1 (slope1 f.z _ w2)
    have e := abs_le.1 (near p hp)
    simp only [Linear.flat, d] at e a b' c
    rw [abs_le]; constructor <;> linarith [a.1, a.2, b'.1, b'.2, c.1, c.2, e.1, e.2]
  have sub1 : H (-f.mid - f.off - 3 * little) ⊆ In := by
    rintro p ⟨q, k⟩
    have hb' : p ∈ b.set := by rw [set_eq]; exact q
    refine ⟨?_, hb'⟩
    have := (abs_le.1 (close p hb')).1
    push_cast at k; change s.poly (V3.at_ p) ≤ 0; linarith
  have sub2 : In ⊆ H (-f.mid + f.off + 3 * little) := by
    rintro p ⟨k, hb'⟩
    refine ⟨by rw [set_eq] at hb'; exact hb', ?_⟩
    have := (abs_le.1 (close p hb')).2
    have k : s.poly (V3.at_ p) ≤ 0 := k
    push_cast; linarith
  have M1 := measure_mono (μ := volume) sub1; have M2 := measure_mono (μ := volume) sub2
  rw [(hH _).2, ← vol] at M1 M2
  have top : ∀ t, (halfShare (slope f.x) (slope f.y) (slope f.z) t : ℝ) ≤ 1 := by
    intro t
    have q : volume (H t) ≤ volume b.set := measure_mono fun p k => by rw [set_eq]; exact k.1
    rw [(hH t).2, V, ← vol, ENNReal.ofReal_le_ofReal_iff Vp.le] at q
    exact le_of_mul_le_mul_left (by linarith) Vp
  have sides : ∀ p ∈ b.set, (s.sideAt (V3.at_ p) ≤ 0 ↔ s.poly (V3.at_ p) ≤ 0) := fun p hp' => plain_spec hs (Box.holds hp') hp
  obtain ⟨rfl, rfl⟩ : lo = (if flip then 1 - halfShare (slope f.x) (slope f.y) (slope f.z) (-f.mid + f.off + 3 * little) else
        halfShare (slope f.x) (slope f.y) (slope f.z) (-f.mid - f.off - 3 * little)) ∧
      hi = (if flip then 1 - halfShare (slope f.x) (slope f.y) (slope f.z) (-f.mid - f.off - 3 * little) else
        halfShare (slope f.x) (slope f.y) (slope f.z) (-f.mid + f.off + 3 * little)) := by
    have h := Option.some.inj h
    cases flip
    · exact ⟨(Prod.ext_iff.1 h).1.symm, (Prod.ext_iff.1 h).2.symm⟩
    · exact ⟨(Prod.ext_iff.1 h).1.symm, (Prod.ext_iff.1 h).2.symm⟩
  have Vq : (0 : ℚ) ≤ b.volume := by exact_mod_cast Vp.le
  cases flip with
  | false =>
    have e : cutOff s false ∩ b.set = In := by
      ext p; constructor
      · rintro ⟨k, q⟩; exact ⟨(sides p q).1 (by simpa [cutOff] using k), q⟩
      · rintro ⟨k, q⟩; exact ⟨by simpa [cutOff] using (sides p q).2 k, q⟩
    rw [e]; simp only [Bool.false_eq_true, ite_false]; push_cast
    exact ⟨M1, M2, mul_nonneg Vq (by exact_mod_cast (hH _).1), mul_nonneg Vq (by exact_mod_cast (hH _).1)⟩
  | true =>
    have e : cutOff s true ∩ b.set = b.set \ In := by
      ext p; constructor
      · rintro ⟨k, q⟩; exact ⟨q, fun i => (by simpa [cutOff] using k : ¬ s.sideAt (V3.at_ p) ≤ 0) ((sides p q).2 i.1)⟩
      · rintro ⟨q, k⟩; exact ⟨by simpa [cutOff] using fun i => k ⟨(sides p q).1 i, q⟩, q⟩
    have inb : ∀ t, H t ⊆ b.set := fun t p k => by rw [set_eq]; exact k.1
    have mH : ∀ t, MeasurableSet (H t) := fun t => by
      have e : H t = b.set ∩ {p : R3 | slope f.x * ((p 0 - m 0) / u 0) + slope f.y * ((p 1 - m 1) / u 1) +
          slope f.z * ((p 2 - m 2) / u 2) ≤ (t : ℝ)} := by rw [set_eq]; rfl
      rw [e]; exact b.measurable.inter (measurableSet_le (by fun_prop) measurable_const)
    have rest : ∀ t, volume (b.set \ H t) = ENNReal.ofReal (b.volume : ℝ) -
        ENNReal.ofReal (b.volume * (halfShare (slope f.x) (slope f.y) (slope f.z) t : ℚ)) := fun t => by
      rw [measure_sdiff (inb t) (mH t).nullMeasurableSet (by rw [(hH t).2]; exact ENNReal.ofReal_ne_top), V, (hH t).2, vol]
    have N1 := measure_mono (μ := volume) (Set.diff_subset_diff_right (s := b.set) sub1)
    have N2 := measure_mono (μ := volume) (Set.diff_subset_diff_right (s := b.set) sub2)
    rw [rest] at N1 N2
    rw [e]
    simp only [ite_true]; push_cast
    rw [mul_sub, mul_sub, mul_one, ENNReal.ofReal_sub _ (mul_nonneg Vp.le (hH _).1), ENNReal.ofReal_sub _ (mul_nonneg Vp.le (hH _).1)]
    exact ⟨N2, N1,
      mul_nonneg Vq (sub_nonneg.2 (by exact_mod_cast top _)), mul_nonneg Vq (sub_nonneg.2 (by exact_mod_cast top _))⟩

namespace Solid

theorem sideways_spec {b : V3 Iv} {p : V3 ℝ} (k : b.Rel Iv.Holds p) : ∀ {sides : List (Surf × Bool)}, (∀ s ∈ sides, s.1.Fit) →
    let In := fun (l : List (Surf × Bool)) => ∀ s ∈ l, if s.2 then ¬ s.1.sideAt p ≤ 0 else s.1.sideAt p ≤ 0
    match allOver.sideways b sides with
    | none => ¬ In sides
    | some l => (In sides ↔ In l) ∧ ∀ s ∈ l, s.1.Fit
  | [], _ => by simp [allOver.sideways]
  | (s, flip) :: rest, h => by
    have i := sideways_spec k (sides := rest) fun t m => h t (List.mem_cons_of_mem _ m)
    have hs := h (s, flip) List.mem_cons_self
    dsimp only at i ⊢
    unfold allOver.sideways
    cases e : s.sideIv b with
    | none =>
      dsimp only
      cases f : allOver.sideways b rest with
      | none => rw [f] at i; simp only [Option.map_none]; exact fun n => i fun t m => n t (List.mem_cons_of_mem _ m)
      | some l =>
        rw [f] at i; simp only [Option.map_some]
        exact ⟨by rw [List.forall_mem_cons, List.forall_mem_cons, i.1], List.forall_mem_cons.2 ⟨hs, i.2⟩⟩
    | some w =>
      have q := sideIv_spec hs k e
      dsimp only
      by_cases c : w = flip
      · rw [ite_eq_left c]; subst c
        intro n; have n := n (s, w) List.mem_cons_self
        dsimp only at n; rw [q] at n
        have m : (-1 : SignType) ≤ 0 := by decide
        have o : ¬ (1 : SignType) ≤ 0 := by decide
        cases w <;> simp [m, o] at n
      · rw [ite_eq_right c]
        have t : (if flip then ¬ s.sideAt p ≤ 0 else s.sideAt p ≤ 0) := by
          have m : (-1 : SignType) ≤ 0 := by decide
          have o : ¬ (1 : SignType) ≤ 0 := by decide
          rw [q]; cases w <;> cases flip <;> first | exact absurd rfl c | simp [m, o]
        cases f : allOver.sideways b rest with
        | none => rw [f] at i; exact fun n => i fun t m => n t (List.mem_cons_of_mem _ m)
        | some l => rw [f] at i; exact ⟨by rw [List.forall_mem_cons, ← i.1]; exact ⟨And.right, fun r => ⟨t, r⟩⟩, i.2⟩

/-- What is determined about a recipe over a whole box holds at each point of it. -/
theorem over_spec {b : V3 Iv} {p : R3} (k : b.Rel Iv.Holds (V3.at_ p)) : ∀ {s : Solid}, s.Fit →
    match allOver b s with
    | .inl w => p ∈ s.body ↔ w = true
    | .inr t => (p ∈ s.body ↔ p ∈ t.body) ∧ t.Fit
  | .refused _, _ => by simp [allOver, body]
  | .prim sides x, h => by
    have i := sideways_spec k (sides := sides) h
    dsimp only at i
    unfold allOver
    cases f : allOver.sideways b sides with
    | none => rw [f] at i; simpa [body] using i
    | some l =>
      rw [f] at i
      cases l with
      | nil => simpa [body] using i.1
      | cons t l => exact i
  | .union x y, h => by
    have i := over_spec k h.1; have j := over_spec k h.2
    unfold allOver
    generalize allOver b x = u at i ⊢; generalize allOver b y = v at j ⊢
    rcases u with (_ | _) | s <;> rcases v with (_ | _) | t <;>
      simp_all [body, Fit, Set.mem_union]
  | .inter x y, h => by
    have i := over_spec k h.1; have j := over_spec k h.2
    unfold allOver
    generalize allOver b x = u at i ⊢; generalize allOver b y = v at j ⊢
    rcases u with (_ | _) | s <;> rcases v with (_ | _) | t <;>
      simp_all [body, Fit, Set.mem_inter_iff]
  | .diff x y, h => by
    have i := over_spec k h.1; have j := over_spec k h.2
    unfold allOver
    generalize allOver b x = u at i ⊢; generalize allOver b y = v at j ⊢
    rcases u with (_ | _) | s <;> rcases v with (_ | _) | t <;>
      simp_all [body, Fit, Set.mem_diff]
  | .note _ s, h => over_spec k (s := s) h

theorem sideways_fit {b : V3 Iv} : ∀ {sides l : List (Surf × Bool)}, allOver.sideways b sides = some l → ∀ t ∈ l, t ∈ sides
  | [], l, h => by simp [allOver.sideways] at h; simp [← h]
  | (s, flip) :: rest, l, h => by
    unfold allOver.sideways at h
    cases e : s.sideIv b with
    | none =>
      rw [e] at h; dsimp only at h
      obtain ⟨m, g, rfl⟩ := Option.map_eq_some_iff.1 h
      intro t k; rcases List.mem_cons.1 k with rfl | k
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (sideways_fit g t k)
    | some w =>
      rw [e] at h; dsimp only at h; split_ifs at h
      exact fun t k => List.mem_cons_of_mem _ (sideways_fit h t k)

theorem allOver_fit {b : V3 Iv} : ∀ {s t : Solid}, s.Fit → allOver b s = .inr t → t.Fit
  | .refused _, _, _, h => by simp [allOver] at h
  | .prim sides x, t, f, h => by
    unfold allOver at h
    cases e : allOver.sideways b sides with
    | none => rw [e] at h; simp at h
    | some l =>
      rw [e] at h
      cases l with
      | nil => simp at h
      | cons u l => obtain rfl := Sum.inr.inj h; exact fun s m => f s (sideways_fit e s m)
  | .union x y, t, f, h => by
    have i := fun t => allOver_fit (b := b) (t := t) f.1; have j := fun t => allOver_fit (b := b) (t := t) f.2
    unfold allOver at h
    rcases p : allOver b x with (_ | _) | u <;> rcases q : allOver b y with (_ | _) | v <;> rw [p, q] at h <;> simp at h <;>
      subst h <;> first | exact i _ p | exact j _ q | exact ⟨i _ p, j _ q⟩
  | .inter x y, t, f, h => by
    have i := fun t => allOver_fit (b := b) (t := t) f.1; have j := fun t => allOver_fit (b := b) (t := t) f.2
    unfold allOver at h
    rcases p : allOver b x with (_ | _) | u <;> rcases q : allOver b y with (_ | _) | v <;> rw [p, q] at h <;> simp at h <;>
      subst h <;> first | exact i _ p | exact j _ q | exact ⟨i _ p, j _ q⟩
  | .diff x y, t, f, h => by
    have i := fun t => allOver_fit (b := b) (t := t) f.1; have j := fun t => allOver_fit (b := b) (t := t) f.2
    unfold allOver at h
    rcases p : allOver b x with (_ | _) | u <;> rcases q : allOver b y with (_ | _) | v <;> rw [p, q] at h <;> simp at h <;>
      subst h <;> first | exact i _ p | exact ⟨i _ p, j _ q⟩ | exact ⟨by simp [Fit], j _ q⟩
  | .note _ s, t, f, h => allOver_fit (s := s) f h

/-- The two halves of a box partition it. -/
theorem halves_spec {b : Box} (h : b.Right) : ∃ x y, b.halves = [x, y] ∧ x.Right ∧ y.Right ∧ b.set = x.set ∪ y.set ∧
    Disjoint x.set y.set := by
  have key : ∀ {x y : Box} (i : Fin 3) (m : ℝ), b.set = x.set ∪ y.set → (∀ p ∈ x.set, p i ≤ m) → (∀ p ∈ y.set, m < p i) →
      b.set = x.set ∪ y.set ∧ Disjoint x.set y.set := fun i m e l u =>
    ⟨e, Set.disjoint_left.2 fun p a c => (u p c).not_ge (l p a)⟩
  obtain ⟨h1, h2, h3⟩ := h
  unfold Box.halves; dsimp only
  split_ifs
  · refine ⟨_, _, rfl, ⟨by dsimp; linarith, h2, h3⟩, ⟨by dsimp; linarith, h2, h3⟩, key 0 (((b.lo.1 + b.hi.1) / 2 : ℚ) : ℝ) ?_ ?_ ?_⟩
    · have u : (b.lo.1 : ℝ) ≤ ((b.lo.1 + b.hi.1) / 2 : ℚ) := by exact_mod_cast (by linarith : b.lo.1 ≤ (b.lo.1 + b.hi.1) / 2)
      have v : (((b.lo.1 + b.hi.1) / 2 : ℚ) : ℝ) ≤ b.hi.1 := by exact_mod_cast (by linarith : (b.lo.1 + b.hi.1) / 2 ≤ b.hi.1)
      ext p; simp only [Set.mem_union, Box.mem_set]
      constructor
      · rintro ⟨⟨a, c⟩, r⟩
        rcases le_or_gt (p 0) (((b.lo.1 + b.hi.1) / 2 : ℚ) : ℝ) with t | t
        · exact .inl ⟨⟨a, t⟩, r⟩
        · exact .inr ⟨⟨t, c⟩, r⟩
      · rintro (⟨⟨a, c⟩, r⟩ | ⟨⟨a, c⟩, r⟩)
        · exact ⟨⟨a, c.trans v⟩, r⟩
        · exact ⟨⟨u.trans_lt a, c⟩, r⟩
    · exact fun p m => (Box.mem_set.1 m).1.2
    · exact fun p m => (Box.mem_set.1 m).1.1
  · refine ⟨_, _, rfl, ⟨h1, by dsimp; linarith, h3⟩, ⟨h1, by dsimp; linarith, h3⟩, key 1 (((b.lo.2.1 + b.hi.2.1) / 2 : ℚ) : ℝ) ?_ ?_ ?_⟩
    · have u : (b.lo.2.1 : ℝ) ≤ ((b.lo.2.1 + b.hi.2.1) / 2 : ℚ) := by exact_mod_cast (by linarith : b.lo.2.1 ≤ (b.lo.2.1 + b.hi.2.1) / 2)
      have v : (((b.lo.2.1 + b.hi.2.1) / 2 : ℚ) : ℝ) ≤ b.hi.2.1 := by exact_mod_cast (by linarith : (b.lo.2.1 + b.hi.2.1) / 2 ≤ b.hi.2.1)
      ext p; simp only [Set.mem_union, Box.mem_set]
      constructor
      · rintro ⟨q, ⟨a, c⟩, r⟩
        rcases le_or_gt (p 1) (((b.lo.2.1 + b.hi.2.1) / 2 : ℚ) : ℝ) with t | t
        · exact .inl ⟨q, ⟨a, t⟩, r⟩
        · exact .inr ⟨q, ⟨t, c⟩, r⟩
      · rintro (⟨q, ⟨a, c⟩, r⟩ | ⟨q, ⟨a, c⟩, r⟩)
        · exact ⟨q, ⟨a, c.trans v⟩, r⟩
        · exact ⟨q, ⟨u.trans_lt a, c⟩, r⟩
    · exact fun p m => (Box.mem_set.1 m).2.1.2
    · exact fun p m => (Box.mem_set.1 m).2.1.1
  · refine ⟨_, _, rfl, ⟨h1, h2, by dsimp; linarith⟩, ⟨h1, h2, by dsimp; linarith⟩, key 2 (((b.lo.2.2 + b.hi.2.2) / 2 : ℚ) : ℝ) ?_ ?_ ?_⟩
    · have u : (b.lo.2.2 : ℝ) ≤ ((b.lo.2.2 + b.hi.2.2) / 2 : ℚ) := by exact_mod_cast (by linarith : b.lo.2.2 ≤ (b.lo.2.2 + b.hi.2.2) / 2)
      have v : (((b.lo.2.2 + b.hi.2.2) / 2 : ℚ) : ℝ) ≤ b.hi.2.2 := by exact_mod_cast (by linarith : (b.lo.2.2 + b.hi.2.2) / 2 ≤ b.hi.2.2)
      ext p; simp only [Set.mem_union, Box.mem_set]
      constructor
      · rintro ⟨q, r, a, c⟩
        rcases le_or_gt (p 2) (((b.lo.2.2 + b.hi.2.2) / 2 : ℚ) : ℝ) with t | t
        · exact .inl ⟨q, r, a, t⟩
        · exact .inr ⟨q, r, t, c⟩
      · rintro (⟨q, r, a, c⟩ | ⟨q, r, a, c⟩)
        · exact ⟨q, r, a, c.trans v⟩
        · exact ⟨q, r, u.trans_lt a, c⟩
    · exact fun p m => (Box.mem_set.1 m).2.2.2
    · exact fun p m => (Box.mem_set.1 m).2.2.1

/-! ### The part of a box inside a solid -/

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

theorem prim_cons (s : Surf) (flip : Bool) (l : List (Surf × Bool)) (x : Option Box) :
    body (prim ((s, flip) :: l) x) = cutOff s flip ∩ body (prim l x) := by
  ext p; simp only [body, Set.mem_ofPred_eq, List.forall_mem_cons, Set.mem_inter_iff, cutOff]

theorem body_measurable : ∀ s : Solid, MeasurableSet s.body
  | .prim [] _ => by simp [body]
  | .prim ((s, flip) :: l) x => by rw [prim_cons]; exact (cutOff_measurable s flip).inter (body_measurable (.prim l x))
  | .union a b => (body_measurable a).union (body_measurable b)
  | .inter a b => (body_measurable a).inter (body_measurable b)
  | .diff a b => (body_measurable a).diff (body_measurable b)
  | .refused _ => MeasurableSet.empty
  | .note _ s => body_measurable s

/-- The part of a box inside a set lies between two fractions of the box. -/
def Share (b : Box) (S : Set R3) (q : ℚ × ℚ) : Prop :=
  (b.volume : ℝ) * q.1 ≤ volume.real (S ∩ b.set) ∧ volume.real (S ∩ b.set) ≤ b.volume * q.2

theorem _root_.LeanKernel.Box.finite (b : Box) (S : Set R3) : volume (S ∩ b.set) ≠ ⊤ :=
  ((measure_mono Set.inter_subset_right).trans_lt (by rw [Box.set, Real.volume_pi_Ioc]; exact ENNReal.prod_lt_top fun _ _ => ENNReal.ofReal_lt_top)).ne

theorem _root_.LeanKernel.Box.real {b : Box} (hb : b.Right) : volume.real b.set = b.volume := by
  rw [Measure.real, Box.volume_spec hb, ENNReal.toReal_ofReal (by exact_mod_cast Box.volume_nonneg hb)]

theorem Share.both {b : Box} (hb : b.Right) {S T : Set R3} (hT : MeasurableSet T) {q r : ℚ × ℚ} (h : Share b S q) (k : Share b T r) :
    Share b (S ∩ T) (Solid.both q r) := by
  have e : volume.real ((S ∩ b.set) ∪ (T ∩ b.set)) + volume.real ((S ∩ b.set) ∩ (T ∩ b.set)) =
      volume.real (S ∩ b.set) + volume.real (T ∩ b.set) :=
    measureReal_union_add_inter (hT.inter b.measurable) (b.finite S) (b.finite T)
  have i : (S ∩ b.set) ∩ (T ∩ b.set) = (S ∩ T) ∩ b.set := by ext p; simp only [Set.mem_inter_iff]; tauto
  have u : volume.real ((S ∩ b.set) ∪ (T ∩ b.set)) ≤ b.volume := by
    rw [← Box.real hb, ← Set.union_inter_distrib_right]
    exact measureReal_mono Set.inter_subset_right (by simpa using b.finite Set.univ)
  rw [i] at e
  have v0 : (0 : ℝ) ≤ b.volume := by exact_mod_cast Box.volume_nonneg hb
  refine ⟨?_, ?_⟩
  · simp only [Solid.both]; push_cast; rw [mul_max_of_nonneg _ _ v0]
    refine max_le (by rw [mul_zero]; exact measureReal_nonneg) ?_
    have := h.1; have := k.1; linarith
  · simp only [Solid.both]; push_cast; rw [mul_min_of_nonneg _ _ v0]
    exact le_min ((measureReal_mono (Set.inter_subset_inter_left _ Set.inter_subset_left) (b.finite S)).trans h.2)
      ((measureReal_mono (Set.inter_subset_inter_left _ Set.inter_subset_right) (b.finite T)).trans k.2)

theorem Share.rest {b : Box} (hb : b.Right) {S : Set R3} (hS : MeasurableSet S) {q : ℚ × ℚ} (h : Share b S q) :
    Share b Sᶜ (Solid.rest q) := by
  have e := measureReal_inter_add_sdiff (μ := volume) (s := b.set) hS (by simpa using b.finite Set.univ)
  rw [Box.real hb, Set.inter_comm, show b.set \ S = Sᶜ ∩ b.set by ext p; simp [and_comm]] at e
  have := h.1; have := h.2
  simp only [Share, Solid.rest]; push_cast; constructor <;> linarith

theorem surf_share {b : Box} (hb : b.Right) {s : Surf} (hs : s.Fit) (flip : Bool) :
    Share b (cutOff s flip) ((b.share s flip).getD (0, 1)) := by
  rcases e : b.share s flip with _ | ⟨lo, hi⟩
  · simp only [Share, Option.getD_none]; push_cast
    rw [mul_zero, mul_one, ← Box.real hb]
    exact ⟨measureReal_nonneg, measureReal_mono Set.inter_subset_right (by simpa using b.finite Set.univ)⟩
  · obtain ⟨x, y, _, n⟩ := share_spec hs hb e
    have x := ENNReal.toReal_mono (b.finite _) x; have y := ENNReal.toReal_mono ENNReal.ofReal_ne_top y
    rw [ENNReal.toReal_ofReal (by exact_mod_cast n)] at y
    simp only [Share, Option.getD_some, Measure.real]
    exact ⟨by have := (Real.le_coe_toNNReal _).trans x; push_cast at this; exact this, by push_cast at y; exact y⟩

/-- The part of a box inside a solid lies between the two fractions that `shares` computes from those of its
surfaces. -/
theorem shares_spec {b : Box} (hb : b.Right) : ∀ {s : Solid}, s.Fit → Share b s.body (shares b s)
  | .prim [] _, _ => by
    simp [Share, shares, body, Box.real hb]
  | .prim ((s, flip) :: l) x, h => by
    rw [prim_cons]
    exact (surf_share hb (h _ List.mem_cons_self) flip).both hb (body_measurable _)
      (shares_spec hb (s := .prim l x) fun t m => h t (List.mem_cons_of_mem _ m))
  | .union x y, h => by
    have e : body (.union x y) = (x.bodyᶜ ∩ y.bodyᶜ)ᶜ := by simp [body]
    rw [e]
    exact (((shares_spec hb h.1).rest hb (body_measurable x)).both hb (body_measurable y).compl
      ((shares_spec hb h.2).rest hb (body_measurable y))).rest hb ((body_measurable x).compl.inter (body_measurable y).compl)
  | .inter x y, h => (shares_spec hb h.1).both hb (body_measurable y) (shares_spec hb h.2)
  | .diff x y, h => (shares_spec hb h.1).both hb (body_measurable y).compl ((shares_spec hb h.2).rest hb (body_measurable y))
  | .refused _, _ => by simp [Share, shares, body]
  | .note _ s, h => shares_spec hb (s := s) h

/-- The volume of the part of any recipe inside a box lies between the two numbers the kernel gives, however many
times it bisects. -/
theorem bounds_spec (fine : ℚ) : ∀ (n : ℕ) {s : Solid} {b : Box}, s.Fit → b.Right →
    ((bounds fine n s b).1 : ℝ) ≤ volume.real (s.body ∩ b.set) ∧ volume.real (s.body ∩ b.set) ≤ (bounds fine n s b).2 := by
  intro n
  induction n with
  | zero =>
    intro s b hs hb
    have o := fun (p : R3) (m : p ∈ b.set) => over_spec (Box.holds m) hs
    unfold bounds
    rcases e : allOver b.ivs s with (_ | _) | t <;> simp only [e] at o ⊢
    · have z : s.body ∩ b.set = ∅ := Set.eq_empty_of_forall_notMem fun p m => by simpa using (o p m.2).1 m.1
      simp [z]
    · have z : s.body ∩ b.set = b.set := Set.inter_eq_right.2 fun p m => (o p m).2 trivial
      rw [z, Box.real hb]; exact ⟨le_rfl, le_rfl⟩
    · have z : s.body ∩ b.set = t.body ∩ b.set := Set.ext fun p =>
        ⟨fun m => ⟨(o p m.2).1.1 m.1, m.2⟩, fun m => ⟨(o p m.2).1.2 m.1, m.2⟩⟩
      have q := shares_spec hb (allOver_fit hs e)
      rw [z]; unfold Share at q
      split_ifs <;> (push_cast; exact q)
  | succ n ih =>
    intro s b hs hb
    have o := fun (p : R3) (m : p ∈ b.set) => over_spec (Box.holds m) hs
    unfold bounds
    rcases e : allOver b.ivs s with (_ | _) | t <;> simp only [e] at o ⊢
    · have z : s.body ∩ b.set = ∅ := Set.eq_empty_of_forall_notMem fun p m => by simpa using (o p m.2).1 m.1
      simp [z]
    · have z : s.body ∩ b.set = b.set := Set.inter_eq_right.2 fun p m => (o p m).2 trivial
      rw [z, Box.real hb]; exact ⟨le_rfl, le_rfl⟩
    · have z : s.body ∩ b.set = t.body ∩ b.set := Set.ext fun p =>
        ⟨fun m => ⟨(o p m.2).1.1 m.1, m.2⟩, fun m => ⟨(o p m.2).1.2 m.1, m.2⟩⟩
      have ht := allOver_fit hs e
      rw [z]
      split_ifs
      · have q := shares_spec hb ht
        unfold Share at q; push_cast; exact q
      obtain ⟨x, y, f, hx, hy, u, d⟩ := halves_spec hb
      have i := ih ht hx; have j := ih ht hy
      have w : volume.real (t.body ∩ b.set) = volume.real (t.body ∩ x.set) + volume.real (t.body ∩ y.set) := by
        rw [u, Set.inter_union_distrib_left]
        exact measureReal_union (d.mono Set.inter_subset_right Set.inter_subset_right) ((body_measurable t).inter y.measurable)
          (x.finite _) (y.finite _)
      rw [f, w]; dsimp only; push_cast
      exact ⟨add_le_add i.1 j.1, add_le_add i.2 j.2⟩

/-- Each part that is assigned a box lies inside it. -/
def Boxed : Solid → Prop
  | .prim sides b => ∀ x ∈ b, body (.prim sides b) ⊆ {p | x.ivs.Rel Iv.Holds (V3.at_ p)}
  | .union a b | .inter a b | .diff a b => a.Boxed ∧ b.Boxed
  | .refused _ => True
  | .note _ s => s.Boxed

theorem join_spec {a b : Box} {p : V3 ℝ} (h : a.ivs.Rel Iv.Holds p ∨ b.ivs.Rel Iv.Holds p) : (a.join b).ivs.Rel Iv.Holds p := by
  have lo : ∀ {x y : ℚ} {t : ℝ}, (x : ℝ) ≤ t ∨ (y : ℝ) ≤ t → ((min x y : ℚ) : ℝ) ≤ t := fun h => by push_cast; exact min_le_iff.2 h
  have hi : ∀ {x y : ℚ} {t : ℝ}, t ≤ (x : ℝ) ∨ t ≤ (y : ℝ) → t ≤ ((max x y : ℚ) : ℝ) := fun h => by push_cast; exact le_max_iff.2 h
  exact ⟨⟨lo (h.imp (·.1.1) (·.1.1)), hi (h.imp (·.1.2) (·.1.2))⟩, ⟨lo (h.imp (·.2.1.1) (·.2.1.1)), hi (h.imp (·.2.1.2) (·.2.1.2))⟩,
    ⟨lo (h.imp (·.2.2.1) (·.2.2.1)), hi (h.imp (·.2.2.2) (·.2.2.2))⟩⟩

/-- The box computed for a recipe contains all of it, provided the parts' own boxes contain them. -/
theorem extent_spec : ∀ {s : Solid}, s.Boxed → ∀ x ∈ s.extent, s.body ⊆ {p | x.ivs.Rel Iv.Holds (V3.at_ p)}
  | .prim _ _, h => h
  | .union a b, h => by
    intro x m p q
    simp only [extent, Option.mem_def, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at m
    obtain ⟨y, e, z, f, rfl⟩ := m
    exact join_spec (q.imp (fun q => extent_spec h.1 y e q) (fun q => extent_spec h.2 z f q))
  | .inter a b, h => by
    intro x m p q
    rcases (Option.orElse_eq_some _ _ _).1 m with e | ⟨_, e⟩
    · exact extent_spec h.1 x e q.1
    · exact extent_spec h.2 x e q.2
  | .diff a b, h => fun x m _ q => extent_spec h.1 x m q.1
  | .refused _, _ => by simp [extent]
  | .note _ s, h => extent_spec (s := s) h

end Solid
end LeanKernel
