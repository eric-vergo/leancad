import Proofs.Assembly.Statements
import Proofs.RepresentsHolds

/-!
# Plates with a hole

In this file we work out which sets the blocks, upright cylinders and drilled plates of `Proofs/Assembly/Statements.lean` are, in
coordinates, and when a set in the hole of a plate does not overlap the plate.

A round and a square hole are treated as one, by a function that measures how far a point is from the axis: the distance for the
round hole, and the greater of the first two coordinates, without their signs, for the square one (`Gauge`).

## Main definitions

* `LeanKernel.Assembly.Gauge`: a way to measure how far a point is from the z axis.
* `LeanKernel.Assembly.radial`, `LeanKernel.Assembly.lateral`: the two that are used.
* `LeanKernel.Assembly.plateSet`: a plate with a hole, as a set.

## Main statements

* `LeanKernel.Assembly.represents_block`, `LeanKernel.Assembly.represents_upright`: a block and an upright cylinder.
* `LeanKernel.Assembly.regular_boredPlate`, `LeanKernel.Assembly.regular_windowPlate`: the two plates.
* `LeanKernel.Assembly.Gauge.disjoint_interior`: what lies in the hole does not overlap the plate.

## Tags

plate, hole, drilled, block, cylinder, regularized set
-/

open Metric Set Filter Topology
open scoped RealInnerProductSpace

namespace LeanKernel.Assembly

/-! ### Blocks and upright cylinders -/

theorem val_zero : (0 : Surd).val = 0 := Surd.val_nil

theorem fit_zero : (0 : Surd).Fit := Surd.fit_ofRat 0

theorem fit_one : (1 : Surd).Fit := Surd.fit_ofRat 1

theorem fit_neg {x : Surd} (h : x.Fit) : (-x).Fit := (Surd.neg_fit h).1

theorem fit_add_one {x : Surd} (h : x.Fit) : (x + 1).Fit := (Surd.add_fit h fit_one).1

theorem val_neg_one : (-1 : Surd).val = -1 := (Surd.val_neg _).trans (by rw [Surd.val_one])

theorem fit_neg_one : (-1 : Surd).Fit := fit_neg fit_one

theorem val_add_one (x : Surd) : (x + 1).val = x.val + 1 := by rw [Surd.val_add, Surd.val_one]

/-- A block between two corners, in coordinates. -/
theorem represents_block {a b c a' b' c' : Surd} (ha : a.Fit) (hb : b.Fit) (hc : c.Fit) (ha' : a'.Fit) (hb' : b'.Fit) (hc' : c'.Fit)
    (h0 : a.val < a'.val) (h1 : b.val < b'.val) (h2 : c.val < c'.val) : (Solid.block (vec a b c) (vec a' b' c')).Represents
      {x | x 0 ∈ Icc a.val a'.val ∧ x 1 ∈ Icc b.val b'.val ∧ x 2 ∈ Icc c.val c'.val} := by
  have h := Spec.boxRepresents_holds (vec a b c) (vec a' b' c') ⟨ha, hb, hc⟩ ⟨ha', hb', hc'⟩ (Fin.forall_fin_succ.2 ⟨h0,
    Fin.forall_fin_two.2 ⟨h1, h2⟩⟩)
  convert h using 1
  ext x
  simp only [mem_ofPred_eq, mem_preimage, mem_Icc, Pi.le_def, Fin.forall_fin_succ, IsEmpty.forall_iff, and_true]
  change (_ ∧ _ ∧ _) ↔ (a.val ≤ x 0 ∧ b.val ≤ x 1 ∧ c.val ≤ x 2) ∧ (x 0 ≤ a'.val ∧ x 1 ≤ b'.val ∧ x 2 ≤ c'.val)
  tauto

/-- A cylinder about the z axis, in coordinates. -/
theorem solidCylinder_upright {p q : Space} (p0 : p 0 = 0) (p1 : p 1 = 0) (q0 : q 0 = 0) (q1 : q 1 = 0) (h : p 2 < q 2) {r : ℝ} (hr : 0 ≤ r) :
    solidCylinder p q r = {x | x 0 ^ 2 + x 1 ^ 2 ≤ r ^ 2 ∧ x 2 ∈ Icc (p 2) (q 2)} := by
  have ne : p ≠ q := fun e => by rw [e] at h; exact h.false
  have k : 0 < q 2 - p 2 := sub_pos.2 h
  ext x
  have i : ⟪x - p, q - p⟫ = (x 2 - p 2) * (q 2 - p 2) := by
    simp [PiLp.inner_apply, Fin.sum_univ_three, p0, p1, q0, q1]; ring
  have n : ‖q - p‖ ^ 2 = (q 2 - p 2) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [p0, p1, q0, q1]
  have d : dist x (p + ((x 2 - p 2) * (q 2 - p 2) / (q 2 - p 2) ^ 2) • (q - p)) = √(x 0 ^ 2 + x 1 ^ 2) := by
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_three]
    have e : (x 2 - p 2) * (q 2 - p 2) / (q 2 - p 2) ^ 2 * (q 2 - p 2) = x 2 - p 2 := by field_simp
    simp [sq_abs, p0, p1, q0, q1, e]
  rw [solidCylinder, mem_ofPred_eq, Spec.infDist_line ne, i, n, d, Real.sqrt_le_left hr, mem_ofPred_eq, and_comm]
  refine and_congr_right fun _ => and_congr ⟨fun h => ?_, fun h => ?_⟩ ⟨fun h => ?_, fun h => ?_⟩ <;> nlinarith

/-- An upright cylinder about the z axis. -/
theorem represents_upright {z z' r : Surd} (hz : z.Fit) (hz' : z'.Fit) (hr : r.Fit) (r0 : 0 < r.val) (h : z.val < z'.val) :
    (Solid.cylinder (vec 0 0 z) (vec 0 0 z') r).Represents {x | x 0 ^ 2 + x 1 ^ 2 ≤ r.val ^ 2 ∧ x 2 ∈ Icc z.val z'.val} := by
  have ne : (vec 0 0 z).toSpace ≠ (vec 0 0 z').toSpace := fun e => h.ne (congrArg (· 2) e)
  have k := Spec.cylinderRepresents_holds (vec 0 0 z) (vec 0 0 z') r ⟨fit_zero, fit_zero, hz⟩ ⟨fit_zero, fit_zero, hz'⟩ hr ne r0
  rwa [solidCylinder_upright val_zero val_zero val_zero val_zero h r0.le] at k

/-! ### How far a point is from the axis -/

/-- A way to measure how far a point is from the z axis: it does not depend on the height, is no less than the first two coordinates without their
signs, and grows in proportion to them. -/
structure Gauge (ν : Space → ℝ) : Prop where
  continuous : Continuous ν
  abs_zero_le : ∀ x, |x 0| ≤ ν x
  abs_one_le : ∀ x, |x 1| ≤ ν x
  scale : ∀ (x y : Space) (k : ℝ), 0 ≤ k → y 0 = k * x 0 → y 1 = k * x 1 → ν y = k * ν x

/-- The distance from the z axis. -/
noncomputable def radial (x : Space) : ℝ := √(x 0 ^ 2 + x 1 ^ 2)

/-- The greater of the first two coordinates, without their signs. -/
noncomputable def lateral (x : Space) : ℝ := max |x 0| |x 1|

theorem gauge_radial : Gauge radial where
  continuous := by unfold radial; fun_prop
  abs_zero_le x := Real.abs_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
  abs_one_le x := Real.abs_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))
  scale x y k hk h0 h1 := by
    rw [radial, radial, h0, h1, show (k * x 0) ^ 2 + (k * x 1) ^ 2 = k ^ 2 * (x 0 ^ 2 + x 1 ^ 2) by ring, Real.sqrt_mul (sq_nonneg k),
      Real.sqrt_sq hk]

theorem gauge_lateral : Gauge lateral where
  continuous := by unfold lateral; fun_prop
  abs_zero_le x := le_max_left _ _
  abs_one_le x := le_max_right _ _
  scale x y k hk h0 h1 := by rw [lateral, lateral, h0, h1, abs_mul, abs_mul, abs_of_nonneg hk, mul_max_of_nonneg _ _ hk]

theorem radial_le_iff {x : Space} {r : ℝ} (hr : 0 ≤ r) : radial x ≤ r ↔ x 0 ^ 2 + x 1 ^ 2 ≤ r ^ 2 := Real.sqrt_le_left hr

theorem le_radial_iff {x : Space} {r : ℝ} (hr : 0 ≤ r) : r ≤ radial x ↔ r ^ 2 ≤ x 0 ^ 2 + x 1 ^ 2 :=
  Real.le_sqrt hr (add_nonneg (sq_nonneg _) (sq_nonneg _))

theorem lateral_le_iff {x : Space} {b : ℝ} : lateral x ≤ b ↔ x 0 ∈ Icc (-b) b ∧ x 1 ∈ Icc (-b) b := by
  rw [lateral, max_le_iff, abs_le, abs_le, mem_Icc, mem_Icc]

/-- The point whose first two coordinates are `k` times those of `x`, and whose height is the height of `x`, brought nearer to `m` by
the part `e` of its distance. -/
noncomputable def drawn (x : Space) (m k e : ℝ) : Space := !₂[k * x 0, k * x 1, m + (1 - e) * (x 2 - m)]

theorem tendsto_drawn (x : Space) (m σ : ℝ) : Tendsto (fun e : ℝ => drawn x m (1 + σ * e) e) (𝓝[>] 0) (𝓝 x) := by
  have c : Continuous fun e : ℝ => drawn x m (1 + σ * e) e := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i <;> simp <;> fun_prop
  have h := c.tendsto 0
  have e0 : drawn x m (1 + σ * 0) 0 = x := by
    ext i
    fin_cases i <;> simp [drawn]
  rw [e0] at h
  exact h.mono_left nhdsWithin_le_nhds

/-- A plate from the height 0 to the height `T`, `2 * W` wide, without the points that are nearer than `ρ` to the axis. -/
def plateSet (ν : Space → ℝ) (W T ρ : ℝ) : Set Space := {x | |x 0| ≤ W ∧ |x 1| ≤ W ∧ x 2 ∈ Icc 0 T ∧ ρ ≤ ν x}

/-- The same without its boundary. -/
def openPlate (ν : Space → ℝ) (W T ρ : ℝ) : Set Space := {x | |x 0| < W ∧ |x 1| < W ∧ x 2 ∈ Ioo 0 T ∧ ρ < ν x}

namespace Gauge

variable {ν : Space → ℝ} {W T ρ : ℝ}

theorem isOpen_openPlate (G : Gauge ν) : IsOpen (openPlate ν W T ρ) := by
  have h0 : Continuous fun x : Space => x 0 := by fun_prop
  have h1 : Continuous fun x : Space => x 1 := by fun_prop
  have h2 : Continuous fun x : Space => x 2 := by fun_prop
  exact (isOpen_lt h0.abs continuous_const).inter ((isOpen_lt h1.abs continuous_const).inter
    ((isOpen_Ioo.preimage h2).inter (isOpen_lt continuous_const G.continuous)))

theorem isClosed_plateSet (G : Gauge ν) : IsClosed (plateSet ν W T ρ) := by
  have h0 : Continuous fun x : Space => x 0 := by fun_prop
  have h1 : Continuous fun x : Space => x 1 := by fun_prop
  have h2 : Continuous fun x : Space => x 2 := by fun_prop
  exact (isClosed_le h0.abs continuous_const).inter ((isClosed_le h1.abs continuous_const).inter
    ((isClosed_Icc.preimage h2).inter (isClosed_le continuous_const G.continuous)))

theorem openPlate_subset_interior (G : Gauge ν) : openPlate ν W T ρ ⊆ interior (plateSet ν W T ρ) :=
  interior_maximal (fun _ h => ⟨h.1.le, h.2.1.le, ⟨h.2.2.1.1.le, h.2.2.1.2.le⟩, h.2.2.2.le⟩) G.isOpen_openPlate

/-- Every point of the plate is a limit of points that are not on its boundary. -/
theorem plateSet_subset_closure (G : Gauge ν) (hT : 0 < T) (h0 : 0 < ρ) (hW : ρ < W) :
    plateSet ν W T ρ ⊆ closure (openPlate ν W T ρ) := by
  rintro x ⟨x0, x1, x2, hx⟩
  have small : ∀ᶠ e : ℝ in 𝓝[>] 0, e ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT one_pos
  -- Drawn towards the middle, the height is strictly between those of the two sides.
  have height : ∀ e ∈ Ioo (0 : ℝ) 1, T / 2 + (1 - e) * (x 2 - T / 2) ∈ Ioo 0 T := fun e he => by
    have a := mul_nonneg (sub_nonneg.2 he.2.le) x2.1
    have b := mul_nonneg (sub_nonneg.2 he.2.le) (sub_nonneg.2 x2.2)
    have c := mul_pos he.1 hT
    constructor <;> nlinarith
  rcases hx.lt_or_eq with far | on
  · refine mem_closure_of_tendsto (tendsto_drawn x (T / 2) (-1)) ?_
    have lim : Tendsto (fun e : ℝ => (1 + -1 * e) * ν x) (𝓝[>] 0) (𝓝 (ν x)) := by
      have c : Continuous fun e : ℝ => (1 + -1 * e) * ν x := by fun_prop
      have := c.tendsto 0
      simp only [mul_zero, add_zero, one_mul] at this
      exact this.mono_left nhdsWithin_le_nhds
    filter_upwards [small, lim.eventually_const_lt far] with e he hf
    have k : 0 < 1 + -1 * e := by linarith [he.2]
    have near : ∀ t : ℝ, |t| ≤ W → |(1 + -1 * e) * t| < W := fun t ht => by
      rw [abs_mul, abs_of_pos k]
      nlinarith [mul_le_mul_of_nonneg_left ht k.le, mul_pos he.1 (h0.trans hW)]
    exact ⟨near _ x0, near _ x1, height e he, by rwa [G.scale x _ _ k.le rfl rfl]⟩
  · refine mem_closure_of_tendsto (tendsto_drawn x (T / 2) 1) ?_
    have lim : Tendsto (fun e : ℝ => (1 + 1 * e) * ρ) (𝓝[>] 0) (𝓝 ρ) := by
      have c : Continuous fun e : ℝ => (1 + 1 * e) * ρ := by fun_prop
      have := c.tendsto 0
      rw [mul_zero, add_zero, one_mul] at this
      exact this.mono_left nhdsWithin_le_nhds
    filter_upwards [small, lim.eventually_lt_const hW] with e he hf
    have k : 0 < 1 + 1 * e := by linarith [he.1]
    have near : ∀ t : ℝ, |t| ≤ ν x → |(1 + 1 * e) * t| < W := fun t ht => by
      rw [abs_mul, abs_of_pos k]
      exact (mul_le_mul_of_nonneg_left (ht.trans on.ge) k.le).trans_lt hf
    refine ⟨near _ (G.abs_zero_le x), near _ (G.abs_one_le x), height e he, ?_⟩
    rw [G.scale x _ _ k.le rfl rfl, ← on]
    nlinarith [mul_pos he.1 h0]

/-- A plate from which a longer tool is taken away, regularized. -/
theorem closure_interior_cut (G : Gauge ν) (hT : 0 < T) (h0 : 0 < ρ) (hW : ρ < W) {B H : Set Space}
    (hB : ∀ x, x ∈ B ↔ |x 0| ≤ W ∧ |x 1| ≤ W ∧ x 2 ∈ Icc 0 T) (hH : ∀ x : Space, x 2 ∈ Icc 0 T → (x ∈ H ↔ ν x ≤ ρ)) :
    closure (interior (B \ H)) = plateSet ν W T ρ := by
  refine subset_antisymm ?_ ((G.plateSet_subset_closure hT h0 hW).trans (closure_mono (interior_maximal ?_ G.isOpen_openPlate)))
  · refine closure_minimal (interior_subset.trans fun x hx => ?_) G.isClosed_plateSet
    obtain ⟨x0, x1, x2⟩ := (hB x).1 hx.1
    exact ⟨x0, x1, x2, (not_le.1 fun h => hx.2 ((hH x x2).2 h)).le⟩
  · rintro x ⟨x0, x1, x2, h⟩
    exact ⟨(hB x).2 ⟨x0.le, x1.le, x2.1.le, x2.2.le⟩, fun m => h.not_ge ((hH x ⟨x2.1.le, x2.2.le⟩).1 m)⟩

/-- **What lies in the hole does not overlap the plate**, even where it touches the wall. -/
theorem disjoint_interior (G : Gauge ν) (h0 : 0 < ρ) {A Q : Set Space} (hA : ∀ x ∈ A, ν x ≤ ρ) (hQ : ∀ x ∈ Q, ρ ≤ ν x) :
    Disjoint (interior A) (interior Q) := by
  rw [Set.disjoint_left]
  intro x xA xQ
  -- A point of both is on the wall, and a little farther out it is still in both.
  have on := le_antisymm (hA x (interior_subset xA)) (hQ x (interior_subset xQ))
  have ev := (tendsto_drawn x 0 1).eventually (isOpen_interior.mem_nhds xA)
  obtain ⟨e, he, e0⟩ := (ev.and self_mem_nhdsWithin).exists
  have e0 : 0 < e := e0
  have k := hA _ (interior_subset he)
  rw [G.scale x _ (1 + 1 * e) (by linarith) rfl rfl, on] at k
  nlinarith [mul_pos e0 h0]

end Gauge

/-! ### The two plates -/

section

variable {W T r b : Surd}

theorem represents_square (hW : W.Fit) (hT : T.Fit) (W0 : 0 < W.val) (T0 : 0 < T.val) :
    (Solid.block (vec (-W) (-W) 0) (vec W W T)).Represents {x | |x 0| ≤ W.val ∧ |x 1| ≤ W.val ∧ x 2 ∈ Icc 0 T.val} := by
  have h := represents_block (fit_neg hW) (fit_neg hW) fit_zero hW hW hT (by rw [Surd.val_neg]; linarith) (by rw [Surd.val_neg]; linarith)
    (by rwa [val_zero])
  simpa only [Surd.val_neg, val_zero, abs_le, mem_Icc] using h

/-- The drill of `boredPlate`. -/
theorem represents_drill (hT : T.Fit) (hr : r.Fit) (T0 : 0 < T.val) (r0 : 0 < r.val) :
    (Solid.cylinder (vec 0 0 (-1)) (vec 0 0 (T + 1)) r).Represents
      {x | x 0 ^ 2 + x 1 ^ 2 ≤ r.val ^ 2 ∧ x 2 ∈ Icc (-1) (T.val + 1)} := by
  have h := represents_upright fit_neg_one (fit_add_one hT) hr r0 (by rw [val_neg_one, val_add_one]; linarith)
  rwa [val_neg_one, val_add_one] at h

/-- The tool of `windowPlate`. -/
theorem represents_punch (hT : T.Fit) (hb : b.Fit) (T0 : 0 < T.val) (b0 : 0 < b.val) :
    (Solid.block (vec (-b) (-b) (-1)) (vec b b (T + 1))).Represents
      {x | x 0 ∈ Icc (-b.val) b.val ∧ x 1 ∈ Icc (-b.val) b.val ∧ x 2 ∈ Icc (-1) (T.val + 1)} := by
  have h := represents_block (fit_neg hb) (fit_neg hb) fit_neg_one hb hb (fit_add_one hT) (by rw [Surd.val_neg]; linarith)
    (by rw [Surd.val_neg]; linarith) (by rw [val_neg_one, val_add_one]; linarith)
  rwa [Surd.val_neg, val_neg_one, val_add_one] at h

/-- The plate with a round hole. -/
theorem regular_boredPlate (hW : W.Fit) (hT : T.Fit) (hr : r.Fit) (T0 : 0 < T.val) (r0 : 0 < r.val) (rW : r.val < W.val) :
    (boredPlate W T r).regular = plateSet radial W.val T.val r.val := by
  rw [boredPlate, (Spec.diffRepresents_holds _ _ _ _ (represents_square hW hT (r0.trans rW) T0) (represents_drill hT hr T0 r0)).regular_eq]
  refine gauge_radial.closure_interior_cut T0 r0 rW (fun x => Iff.rfl) fun x hx => ?_
  rw [radial_le_iff r0.le]
  exact ⟨fun h => h.1, fun h => ⟨h, by linarith [hx.1], by linarith [hx.2]⟩⟩

/-- The plate with a square hole. -/
theorem regular_windowPlate (hW : W.Fit) (hT : T.Fit) (hb : b.Fit) (T0 : 0 < T.val) (b0 : 0 < b.val) (bW : b.val < W.val) :
    (windowPlate W T b).regular = plateSet lateral W.val T.val b.val := by
  rw [windowPlate, (Spec.diffRepresents_holds _ _ _ _ (represents_square hW hT (b0.trans bW) T0) (represents_punch hT hb T0 b0)).regular_eq]
  refine gauge_lateral.closure_interior_cut T0 b0 bW (fun x => Iff.rfl) fun x hx => ?_
  rw [lateral_le_iff]
  exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, by linarith [hx.1], by linarith [hx.2]⟩⟩

end

end LeanKernel.Assembly
