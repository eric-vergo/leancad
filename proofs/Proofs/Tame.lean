import Proofs.Meaning
import Proofs.Hull
import Proofs.Extent

/-!
# Proper planes and spheres are tame

In this file we prove the statement `Spec.tame` for two kinds of surface: a plane whose normal is
not zero and a sphere are tame. A block and a ball are then proper and tame recipes. The other kinds
of surface that can be proper (circular cylinders, cones, tori, quadrics of revolution, elliptic,
parabolic and cubic cylinders, oblique cones, ellipsoids and saddles) are in `Proofs/Kinds.lean`,
with the proof of the statement itself (`Spec.tame_holds`).

The side of a point from a plane or a sphere is the sign of a continuous function, so the two
strict sides are open, and the surface itself is a plane or a sphere of Euclidean space, which has
volume zero. A plane whose normal and offset are zero is not tame: every point is on it.

## Main statements

* `LeanKernel.Surf.Tame.of_sign`: a surface whose side is the sign of a continuous function with a
  null zero set is tame.
* `LeanKernel.Surf.tame_plane`, `LeanKernel.Surf.tame_sphere`: a proper plane and every sphere are
  tame.
* `LeanKernel.Surf.not_tame_plane_zero`: the plane whose normal and offset are zero is not tame.
* `LeanKernel.Solid.block_proper`, `LeanKernel.Solid.ball_proper`, `LeanKernel.Solid.block_tame`,
  `LeanKernel.Solid.ball_tame`: blocks and balls are proper and tame.

## Tags

tame surface, plane, sphere, null set, regularized set
-/

open MeasureTheory Set

namespace LeanKernel

theorem sign_lt_zero_iff {a : ℝ} : SignType.sign a < 0 ↔ a < 0 := by
  rw [lt_iff_not_ge, sign_nonneg_iff, not_le]

theorem zero_lt_sign_iff {a : ℝ} : 0 < SignType.sign a ↔ 0 < a := by
  rw [lt_iff_not_ge, sign_nonpos_iff, not_le]

/-- A surface is tame when the side of a point from it is the sign of a continuous function whose
zero set has volume zero. -/
theorem Surf.Tame.of_sign {f : Surf} {g : Space → ℝ} (hg : Continuous g)
    (h : ∀ x, f.sideAt (coords x) = SignType.sign (g x)) (h0 : volume {x | g x = 0} = 0) :
    f.Tame where
  isOpen_inside := by
    simp only [h, sign_lt_zero_iff]
    exact isOpen_lt hg continuous_const
  isOpen_outside := by
    simp only [h, zero_lt_sign_iff]
    exact isOpen_lt continuous_const hg
  volume_on := by
    simp only [h, sign_eq_zero_iff]
    exact h0

/-! ### Planes -/

/-- A plane of Euclidean space has volume zero. -/
private theorem volume_inner_eq {v : Space} (hv : v ≠ 0) (d : ℝ) :
    volume {x : Space | inner ℝ v x = d} = 0 := by
  have vv : inner ℝ v v ≠ 0 := by simpa using hv
  let x₀ : Space := (d / inner ℝ v v) • v
  have h₀ : inner ℝ v x₀ = d := by
    rw [inner_smul_right]
    field_simp
  let K : Submodule ℝ Space := LinearMap.ker (innerSL ℝ v : Space →L[ℝ] ℝ).toLinearMap
  have hK : ∀ y, y ∈ K ↔ inner ℝ v y = 0 := fun y => by simp [K, LinearMap.mem_ker]
  have e : {x : Space | inner ℝ v x = d} = (AffineSubspace.mk' x₀ K : Set Space) := by
    ext x
    rw [mem_ofPred_eq, SetLike.mem_coe, AffineSubspace.mem_mk', hK, vsub_eq_sub, inner_sub_right,
      h₀, sub_eq_zero]
  rw [e]
  refine Measure.addHaar_affineSubspace _ _ fun top => ?_
  have m : x₀ + v ∈ AffineSubspace.mk' x₀ K := by
    rw [top]
    trivial
  rw [AffineSubspace.mem_mk', hK, vsub_eq_sub, add_sub_cancel_left] at m
  exact vv m

/-- The inner product of the vector that `n` denotes with a point of space is the dot product of
their coordinates. -/
theorem inner_toSpace (n : P3) (x : Space) : inner ℝ n.toSpace x = n.real.dot (coords x) := by
  simp [V3.toSpace, coords, V3.real, V3.dot, PiLp.inner_apply, Fin.sum_univ_three]
  ring

/-- A plane whose normal is not zero is tame. -/
theorem Surf.tame_plane {n : P3} (d : Surd) (hn : n.toSpace ≠ 0) : (Surf.plane n d).Tame := by
  refine .of_sign (g := fun x => inner ℝ n.toSpace x - d.val) (by fun_prop) (fun x => ?_) ?_
  · rw [plane_side, inner_toSpace]
  · simp only [sub_eq_zero]
    exact volume_inner_eq hn _

/-- The plane whose normal and offset are zero is not tame: every point of space is on it. -/
theorem Surf.not_tame_plane_zero : ¬ (Surf.plane (vec 0 0 0) 0).Tame := by
  intro h
  have h0 : (0 : Surd).val = 0 := (Surd.val_ofRat ((0 : ℕ) : ℚ)).trans (by norm_num)
  have e : {x : Space | (Surf.plane (vec 0 0 0) 0).sideAt (coords x) = 0} = univ := by
    ext x
    simp only [mem_ofPred_eq, mem_univ, iff_true]
    rw [plane_side]
    simp [V3.real, V3.dot, vec, h0]
  have z := h.volume_on
  rw [e] at z
  exact NeZero.ne (volume (univ : Set Space)) z

/-! ### Spheres -/

/-- The squared distance of a point of space from the point that `c` denotes, in coordinates. -/
theorem norm_sub_toSpace_sq (c : P3) (x : Space) :
    ‖x - c.toSpace‖ ^ 2 = (coords x - V3.of c).dot (coords x - V3.of c) := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs]
  show _ = (x 0 - c.x.val) * (x 0 - c.x.val) + (x 1 - c.y.val) * (x 1 - c.y.val) +
    (x 2 - c.z.val) * (x 2 - c.z.val)
  simp [V3.toSpace]
  ring

/-- The side of a point from a sphere is the sign of its squared distance from the centre less the
squared radius. -/
theorem Surf.sideAt_sphere (c : P3) (r2 : Surd) (x : Space) :
    (Surf.sphere c r2).sideAt (coords x) = SignType.sign (‖x - c.toSpace‖ ^ 2 - r2.val) := by
  rw [norm_sub_toSpace_sq]
  rfl

/-- A sphere is tame, whatever its squared radius. -/
theorem Surf.tame_sphere (c : P3) (r2 : Surd) : (Surf.sphere c r2).Tame := by
  refine .of_sign (g := fun x => ‖x - c.toSpace‖ ^ 2 - r2.val) (by fun_prop)
    (Surf.sideAt_sphere c r2) ?_
  refine measure_mono_null (t := Metric.sphere c.toSpace (√r2.val)) (fun x hx => ?_)
    (Measure.addHaar_sphere _ _ _)
  simp only [mem_ofPred_eq, sub_eq_zero] at hx
  rw [mem_sphere_iff_norm, ← hx, Real.sqrt_sq (norm_nonneg _)]

/-! ### Blocks and balls -/

private theorem toSpace_ne_zero_x {x y z : Surd} (h : x.val ≠ 0) : (vec x y z).toSpace ≠ 0 :=
  fun e => h (congrArg (· 0) e)

private theorem toSpace_ne_zero_y {x y z : Surd} (h : y.val ≠ 0) : (vec x y z).toSpace ≠ 0 :=
  fun e => h (congrArg (· 1) e)

private theorem toSpace_ne_zero_z {x y z : Surd} (h : z.val ≠ 0) : (vec x y z).toSpace ≠ 0 :=
  fun e => h (congrArg (· 2) e)

/-- Each surface of a block is one of six planes, whose normals are along the three axes. -/
private theorem Solid.mem_surfsOf_block {lo hi : P3} {f : Surf}
    (hf : f ∈ (Solid.block lo hi).surfsOf) :
    f ∈ [Surf.plane (vec 1 0 0) hi.x, .plane (vec 0 1 0) hi.y, .plane (vec 0 0 1) hi.z,
      .plane (vec (-1) 0 0) (-lo.x), .plane (vec 0 (-1) 0) (-lo.y),
      .plane (vec 0 0 (-1)) (-lo.z)] := by
  rcases Solid.block_cases lo hi with ⟨why, e⟩ | e <;> rw [e] at hf
  · simp [Solid.surfsOf] at hf
  · simpa [Solid.surfsOf] using hf

/-- A block is proper: each of its surfaces is a plane whose normal is not zero. -/
theorem Solid.block_proper (lo hi : P3) : (Solid.block lo hi).Proper := by
  have o : (1 : Surd).val ≠ 0 := by
    rw [show (1 : Surd).val = 1 from Surd.val_ofRat 1]
    norm_num
  have m : (-1 : Surd).val ≠ 0 := by
    rw [Surd.val_neg, show (1 : Surd).val = 1 from Surd.val_ofRat 1]
    norm_num
  intro f hf
  have k := Solid.mem_surfsOf_block hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at k
  rcases k with rfl | rfl | rfl | rfl | rfl | rfl
  exacts [toSpace_ne_zero_x o, toSpace_ne_zero_y o, toSpace_ne_zero_z o, toSpace_ne_zero_x m,
    toSpace_ne_zero_y m, toSpace_ne_zero_z m]

/-- A ball is proper: where the kernel does not refuse it, its radius is positive. -/
theorem Solid.ball_proper (c : P3) {r : Surd} (hr : r.Fit) : (Solid.ball c r).Proper := by
  intro f hf
  unfold Solid.ball at hf
  split_ifs at hf with h
  · simp [Solid.surfsOf] at hf
  · simp only [Solid.surfsOf, List.map_cons, List.map_nil, List.mem_singleton] at hf
    subst hf
    have p := Solid.not_sign_le hr h
    show 0 < (r * r).val
    rw [Surd.val_mul hr.real hr.real]
    exact mul_pos p p

/-- A block is tame: each of its surfaces is a plane whose normal is not zero. -/
theorem Solid.block_tame (lo hi : P3) : (Solid.block lo hi).Tame := by
  intro f hf
  have p := Solid.block_proper lo hi f hf
  have k := Solid.mem_surfsOf_block hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at k
  rcases k with rfl | rfl | rfl | rfl | rfl | rfl <;> exact Surf.tame_plane _ p

/-- A ball is tame: its one surface, where the kernel does not refuse it, is a sphere. -/
theorem Solid.ball_tame (c : P3) (r : Surd) : (Solid.ball c r).Tame := by
  intro f hf
  unfold Solid.ball at hf
  split_ifs at hf with h
  · simp [Solid.surfsOf] at hf
  · simp only [Solid.surfsOf, List.map_cons, List.map_nil, List.mem_singleton] at hf
    subst hf
    exact Surf.tame_sphere _ _

end LeanKernel
