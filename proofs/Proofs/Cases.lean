import BrepBench.boolean.boxes_common
import BrepBench.primitives.box
import BrepBench.primitives.cylinder
import BrepBench.primitives.sphere
import Proofs.Slices
import Proofs.Placed
import Proofs.Closed

/-!
# Exact volumes of brep-bench cases

This file proves that, for a few of brep-bench's cases, the kernel's answer is the solid's true
volume.

A recipe is interpreted as a set of points in space, using the same polynomials the kernel
works with, over the real numbers. On one side we compute the set's volume, as Mathlib defines
volume. On the other side the kernel is run by Lean's own proof checker. The two numbers are
equal.

## Main definitions

* `LeanKernel.Solid.points`: the point set of a recipe.
* `LeanKernel.Solid.Right`: the kernel returns an answer for a recipe, and that answer is the
  set's volume.

## Main statements

* `LeanKernel.box_right`: brep-bench's `primitives/box`.
* `LeanKernel.boxesCommon_right`: `boolean/boxes-common`.
* `LeanKernel.sphere_right`: `primitives/sphere`.
* `LeanKernel.cylinder_right`: `primitives/cylinder`.

## Tags

brep-bench, volume, verification, recipe
-/

namespace LeanKernel
open MeasureTheory


abbrev Space := EuclideanSpace ℝ (Fin 3)
def coords (p : Space) : V3 ℝ := ⟨p 0, p 1, p 2⟩

/-- The points inside a surface, its boundary included. The side is the one that the kernel is proved to compute
(`side_spec`). -/
def Surf.points (s : Surf) : Set Space := {p | s.sideAt (coords p) ≤ 0}

/-- For every surface except a cone, a torus, those defined by an ellipse's offset or revolution, and a revolved cubic,
the points are where the polynomial is nonpositive. -/
theorem Surf.points_eq (s : Surf) (h : ∀ c a k2, s ≠ .cone c a k2) (k : ∀ c a R r, s ≠ .torus c a R r)
    (l : ∀ c u v w long r, s ≠ .husk c u v w long r) (m : ∀ c u w r, s ≠ .plate c u w r) (n : ∀ c u w a, s ≠ .eave c u w a)
    (o : ∀ c u w a outer, s ≠ .bead c u w a outer) (q : ∀ c a q, s ≠ .spun c a q)
    (r : ∀ c v w b, s ≠ .wall c v w b) (t : ∀ c a o v w b, s ≠ .lathe c a o v w b) :
    s.points = {p | s.poly (coords p) ≤ 0} := by
  have z : ∀ x : ℝ, SignType.sign x ≤ 0 ↔ x ≤ 0 := fun x => by
    rcases lt_trichotomy x 0 with l | rfl | l
    · simp [sign_neg l, l.le]
    · simp
    · rw [sign_pos l]; exact ⟨fun n => absurd n (by decide), fun n => absurd l n.not_gt⟩
  ext p
  cases s with
  | cone c a k2 => exact absurd rfl (h _ _ _)
  | torus c a R r => exact absurd rfl (k _ _ _ _)
  | husk => exact absurd rfl (l _ _ _ _ _ _)
  | plate => exact absurd rfl (m _ _ _ _)
  | eave => exact absurd rfl (n _ _ _ _)
  | bead => exact absurd rfl (o _ _ _ _ _)
  | spun => exact absurd rfl (q _ _ _)
  | wall => exact absurd rfl (r _ _ _ _)
  | lathe => exact absurd rfl (t _ _ _ _ _ _)
  | _ => exact z _

/-- The point set of a recipe. -/
def Solid.points : Solid → Set Space
  | .prim sides _ => {p | ∀ s ∈ sides, if s.2 then p ∉ s.1.points else p ∈ s.1.points}
  | .union a b => a.points ∪ b.points
  | .inter a b => a.points ∩ b.points
  | .diff a b => a.points \ b.points
  | .refused _ => ∅

/-- The volume the kernel computes for a recipe. -/
def Solid.volume? (s : Solid) : Option Val := s.report.toOption.map (·.volume)

/-- The kernel measures a recipe correctly. It returns an answer, and that answer is the set's volume. -/
def Solid.Right (s : Solid) : Prop :=
  ∃ v, s.volume? = some v ∧ volume s.points = ENNReal.ofReal v.val

/-! ### The kernel's results, computed by running it inside the proof checker -/

def rat (q : ℚ) : Val := Val.ofSurd (Surd.ofRat q)

theorem box_runs : BrepBench.primitives.box.shape.volume? = some (rat 6000) := by decide +kernel
theorem boxesCommon_runs : BrepBench.boolean.boxes_common.shape.volume? = some (rat 250) := by decide +kernel
theorem sphere_runs : BrepBench.primitives.sphere.shape.volume? = some ⟨[(⟨1, [], []⟩, Surd.ofRat (500 / 3))]⟩ := by
  decide +kernel
theorem cylinder_runs : BrepBench.primitives.cylinder.shape.volume? = some ⟨[(⟨1, [], []⟩, Surd.ofRat 250)]⟩ := by decide +kernel

theorem rat_val {q : ℚ} (h : q ≠ 0) : (rat q).val = q := by
  have : ¬ (Surd.ofRat q).isZero = true := by
    change ¬ (Flat.ofRat q).isZero = true
    rw [Flat.isZero_spec (Flat.fit_ofRat q), Flat.val_ofRat]
    exact_mod_cast h
  simp [rat, Val.ofSurd, Val.insert, Val.val, Val.total, Val.Mono.val, this, Surd.val_ofRat]

/-! ### The true volumes -/

/-- The points of a block that has some length along each axis are those between its two corners. -/
theorem block_points (a b : Fin 3 → ℚ)
    (hno : (Solid.block (vec (Surd.ofRat (a 0)) (Surd.ofRat (a 1)) (Surd.ofRat (a 2)))
      (vec (Surd.ofRat (b 0)) (Surd.ofRat (b 1)) (Surd.ofRat (b 2)))).no = none) :
    (Solid.block (vec (Surd.ofRat (a 0)) (Surd.ofRat (a 1)) (Surd.ofRat (a 2)))
      (vec (Surd.ofRat (b 0)) (Surd.ofRat (b 1)) (Surd.ofRat (b 2)))).points =
    (WithLp.ofLp : Space → Fin 3 → ℝ) ⁻¹' Set.Icc (fun i => (a i : ℝ)) (fun i => (b i : ℝ)) := by
  unfold Solid.block at hno ⊢
  split_ifs at hno ⊢
  · simp [Solid.no] at hno
  have h0 : (0 : Surd).val = 0 := (Surd.val_ofRat ((0 : ℕ) : ℚ)).trans (by norm_num)
  have h1 : (1 : Surd).val = 1 := (Surd.val_ofRat ((1 : ℕ) : ℚ)).trans (by norm_num)
  ext p
  simp only [Solid.points, List.forall_mem_cons, Bool.false_eq_true, ite_false,
    fun n d => Surf.points_eq (.plane n d) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), Surf.poly, vec, coords, V3.dot, V3.of, Arith.of,
    List.forall_mem_cons, List.not_mem_nil, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Icc, Pi.le_def,
    Fin.forall_fin_succ, Fin.forall_fin_zero, Surd.val_neg, Surd.val_ofRat, h0, h1]
  simp
  constructor
  · rintro ⟨x, y, z, u, v, w⟩; refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> linarith
  · rintro ⟨⟨x, y, z⟩, u, v, w⟩; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

theorem volume_between (a b : Fin 3 → ℝ) :
    volume ((WithLp.ofLp : Space → Fin 3 → ℝ) ⁻¹' Set.Icc a b) = ∏ i, ENNReal.ofReal (b i - a i) := by
  exact ((EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).measure_preimage
    measurableSet_Icc.nullMeasurableSet).trans Real.volume_Icc_pi

/-- The kernel's volume of brep-bench's `primitives/box` is correct. -/
theorem box_right : BrepBench.primitives.box.shape.Right := by
  refine ⟨_, box_runs, ?_⟩
  have h := block_points ![0, 0, 0] ![10, 20, 30] (by decide +kernel)
  have e : BrepBench.primitives.box.shape.points = _ := h
  rw [e, volume_between, rat_val (by norm_num), Fin.prod_univ_three]
  rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num)]
  norm_num

/-- The kernel's volume of `boolean/boxes-common`, a Boolean operation, is correct. -/
theorem boxesCommon_right : BrepBench.boolean.boxes_common.shape.Right := by
  refine ⟨_, boxesCommon_runs, ?_⟩
  have ha := block_points ![0, 0, 0] ![10, 10, 10] (by decide +kernel)
  have hb := block_points ![5, 5, 0] ![15, 15, 10] (by decide +kernel)
  have e : BrepBench.boolean.boxes_common.shape.points = BrepBench.blockA.points ∩ BrepBench.blockB.points := rfl
  have ha' : BrepBench.blockA.points = _ := ha
  have hb' : BrepBench.blockB.points = _ := hb
  rw [e, ha', hb', ← Set.preimage_inter, Set.Icc_inter_Icc, volume_between, rat_val (by norm_num),
    Fin.prod_univ_three, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num)]
  norm_num

/-- The kernel's volume of `primitives/sphere`, `500/3 π`, is correct. -/
theorem sphere_right : BrepBench.primitives.sphere.shape.Right := by
  refine ⟨_, sphere_runs, ?_⟩
  have h0 : (0 : Surd).val = 0 := (Surd.val_ofRat ((0 : ℕ) : ℚ)).trans (by norm_num)
  have h5 : (5 : Surd).val = 5 := (Surd.val_ofRat ((5 : ℕ) : ℚ)).trans (by norm_num)
  have h25 : (5 * 5 : Surd).val = 5 * 5 := by rw [Surd.val_mul (a := 5) (b := 5) trivial trivial, h5]
  have e : BrepBench.primitives.sphere.shape.points = Metric.closedBall (0 : Space) 5 := by
    ext p
    rw [EuclideanSpace.closedBall_zero_eq _ (by norm_num)]
    rw [BrepBench.primitives.sphere.shape, Solid.ball, ite_eq_right (by decide +kernel)]
    simp only [BrepBench.o, Solid.points, fun c r => Surf.points_eq (.sphere c r) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), Surf.poly, vec, coords, V3.dot,
      V3.of, Arith.of, List.forall_mem_cons, List.not_mem_nil, Set.mem_ofPred_eq, h0, h25,
      Fin.sum_univ_three]
    simp [HSub.hSub, Sub.sub]
    constructor <;> intro h <;> nlinarith
  rw [e, EuclideanSpace.volume_closedBall_fin_three]
  simp only [Val.val, Val.total, Val.Mono.val, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.prod_nil, Surd.val_ofRat]
  rw [← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_mul (by norm_num)]
  congr 1
  push_cast
  ring

/-- The kernel's volume of `primitives/cylinder`, `250 π`, is correct. We compute it from the cylinder's profile of
revolution, which is a rectangle. -/
theorem cylinder_right : BrepBench.primitives.cylinder.shape.Right := by
  refine ⟨_, cylinder_runs, ?_⟩
  have h0 : (0 : Surd).val = 0 := (Surd.val_ofRat ((0 : ℕ) : ℚ)).trans (by norm_num)
  have h10 : (10 : Surd).val = 10 := (Surd.val_ofRat ((10 : ℕ) : ℚ)).trans (by norm_num)
  have e : BrepBench.primitives.cylinder.shape.points = {x : Space | (inner ℝ (EuclideanSpace.single 2 1) (x - 0),
      ‖x - 0‖ ^ 2 - inner ℝ (EuclideanSpace.single 2 1) (x - 0) ^ 2) ∈ Set.Icc (0 : ℝ) 10 ×ˢ Set.Iic (25 : ℝ)} := by
    ext p
    have hc : p ∈ BrepBench.primitives.cylinder.shape.points ↔ (Surf.cyl BrepBench.o (vec 0 0 10 - BrepBench.o) (5 * 5)).poly (coords p) ≤ 0 ∧
        (Surf.plane (vec 0 0 10 - BrepBench.o) ((vec 0 0 10 - BrepBench.o).dot (vec 0 0 10))).poly (coords p) ≤ 0 ∧
        (Surf.plane (-(vec 0 0 10 - BrepBench.o)) (-((vec 0 0 10 - BrepBench.o).dot BrepBench.o))).poly (coords p) ≤ 0 := by
      rw [BrepBench.primitives.cylinder.shape, Solid.cylinder]
      rw [ite_eq_right (by decide +kernel)]
      simp only [Solid.points, List.forall_mem_cons, List.not_mem_nil]
      simp
      rw [Surf.points_eq (.cyl ..) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), Surf.points_eq (.plane ..) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp),
        Surf.points_eq (.plane ..) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)]
      simp only [Set.mem_ofPred_eq]
      tauto
    have hk : (1 : Surd) / (vec 0 0 10).dot (vec 0 0 10) = Surd.ofRat (1 / 100) := by decide +kernel
    rw [hc, show vec 0 0 10 - BrepBench.o = vec 0 0 10 by decide +kernel,
      show -((vec 0 0 10).dot BrepBench.o) = Surd.ofRat 0 by decide +kernel,
      show -(vec 0 0 10) = vec 0 0 (Surd.ofRat (-10)) by decide +kernel,
      show (5 * 5 : Surd) = Surd.ofRat 25 by decide +kernel]
    simp only [Surf.poly, hk]
    rw [show (vec 0 0 10).dot (vec 0 0 10) = Surd.ofRat 100 by decide +kernel]
    simp only [Arith.of, V3.of, coords, vec, BrepBench.o, V3.dot, h0, h10, Surd.val_ofRat, Set.mem_ofPred_eq,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, Set.mem_prod, Set.mem_Icc, Set.mem_Iic]
    simp [HSub.hSub, Sub.sub, EuclideanSpace.inner_single_left]
    constructor
    · rintro ⟨h1, h2, h3⟩; refine ⟨⟨?_, ?_⟩, ?_⟩ <;> nlinarith
    · rintro ⟨⟨h1, h2⟩, h3⟩; refine ⟨?_, ?_, ?_⟩ <;> nlinarith
  rw [e, Slices.volume_round (by simp) (by simp) 0 (measurableSet_Icc.prod measurableSet_Iic)]
  have e' : Set.Icc (0 : ℝ) 10 ×ˢ Set.Iic (25 : ℝ) ∩ {p | 0 ≤ p.2} = Set.Icc 0 10 ×ˢ Set.Icc 0 25 := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_prod, Set.mem_Icc, Set.mem_Iic, Set.mem_ofPred_eq]; tauto
  rw [e', Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]
  simp only [Val.val, Val.total, Val.Mono.val, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.prod_nil, Surd.val_ofRat]
  rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  push_cast
  ring

end LeanKernel
