import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Solids of revolution

A plane set `P`, read as pairs of a distance from the z axis and a height, gives the solid of
revolution `Shapes.revolved P` of Euclidean space: the points whose distance from the z axis,
with their height, is in `P`. Points of `P` at a negative distance count nothing. Where `P` has none,
the solid is what `P`, drawn in a half-plane that ends at the axis, sweeps in a whole turn
(`Shapes.revolved_eq_iUnion`).

Where `P` stays off the axis, the solid is homeomorphic to `P × Circle`, whatever `P` is, and where
`P` is closed too, the boundary of the solid is the boundary of `P`, revolved. So the topology of
such a solid and of its boundary is a question about the plane.

This file needs nothing of the kernel.

## Main definitions

* `Shapes.axial`: the distance of a point from the z axis, and its height.
* `Shapes.revolved`: the solid of revolution about the z axis with a given profile.
* `Shapes.rotation`: the rotation about the z axis by an angle.
* `Shapes.revolvedHomeomorph`: off the axis, a solid of revolution is its profile times a
  circle.

## Main statements

* `Shapes.revolved_eq_iUnion`: the solid of revolution of a profile that has no point at a negative
  distance is the union of the rotations of that profile.
* `Shapes.interior_revolved`, `Shapes.frontier_revolved`: off the axis, the interior and the
  boundary of a solid of revolution are those of its profile, revolved.

## Tags

solid of revolution, profile, homeomorphism, rotation, frontier
-/

open Set Metric Topology

namespace Shapes

local notation "E³" => EuclideanSpace ℝ (Fin 3)

/-! ### The profile of a point -/

/-- The distance of a point from the z axis, and its height. -/
noncomputable def axial (x : E³) : ℝ × ℝ := (√(x 0 ^ 2 + x 1 ^ 2), x 2)

/-- The solid of revolution about the z axis with the profile `P`: the points whose distance from
the axis, with their height, is in `P`. The part of `P` at negative distances plays no role. -/
noncomputable def revolved (P : Set (ℝ × ℝ)) : Set E³ := axial ⁻¹' P

theorem mem_revolved {P : Set (ℝ × ℝ)} {x : E³} : x ∈ revolved P ↔ axial x ∈ P := Iff.rfl

theorem continuous_axial : Continuous axial := by unfold axial; fun_prop

theorem axial_fst_nonneg (x : E³) : 0 ≤ (axial x).1 := Real.sqrt_nonneg _

theorem axial_fst_sq (x : E³) : (axial x).1 ^ 2 = x 0 ^ 2 + x 1 ^ 2 :=
  Real.sq_sqrt (by positivity)

theorem isClosed_revolved {P : Set (ℝ × ℝ)} (hP : IsClosed P) : IsClosed (revolved P) :=
  hP.preimage continuous_axial

/-- The point at the distance `p.1` from the z axis and the height `p.2`, in the direction `u`. -/
noncomputable def cylindrical (p : ℝ × ℝ) (u : Circle) : E³ :=
  !₂[p.1 * (u : ℂ).re, p.1 * (u : ℂ).im, p.2]

theorem continuous_coe_circle : Continuous fun u : Circle => (u : ℂ) :=
  continuous_subtype_val

theorem continuous_cylindrical : Continuous fun q : (ℝ × ℝ) × Circle => cylindrical q.1 q.2 := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  have h : Continuous fun q : (ℝ × ℝ) × Circle => (q.2 : ℂ) :=
    continuous_coe_circle.comp continuous_snd
  have h1 := Complex.continuous_re.comp h
  have h2 := Complex.continuous_im.comp h
  fin_cases i
  · exact (continuous_fst.comp continuous_fst).mul h1
  · exact (continuous_fst.comp continuous_fst).mul h2
  · exact continuous_snd.comp continuous_fst

theorem circle_sq (u : Circle) : (u : ℂ).re ^ 2 + (u : ℂ).im ^ 2 = 1 := by
  have h := Circle.normSq_coe u
  rw [Complex.normSq_apply] at h
  linarith

theorem axial_cylindrical {p : ℝ × ℝ} (hp : 0 ≤ p.1) (u : Circle) :
    axial (cylindrical p u) = p := by
  have e : (p.1 * (u : ℂ).re) ^ 2 + (p.1 * (u : ℂ).im) ^ 2 = p.1 ^ 2 := by
    linear_combination p.1 ^ 2 * circle_sq u
  ext
  · simp [axial, cylindrical, e, Real.sqrt_sq hp]
  · simp [axial, cylindrical]

/-- The direction of a point off the axis, seen from the axis. -/
noncomputable def direction (x : E³) (h : 0 < (axial x).1) : Circle :=
  ⟨⟨x 0 / (axial x).1, x 1 / (axial x).1⟩, by
    have sq := axial_fst_sq x
    change _ ∈ sphere (0 : ℂ) 1
    rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
      ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    field_simp
    linarith⟩

theorem direction_cylindrical {p : ℝ × ℝ} (u : Circle) (h : 0 < (axial (cylindrical p u)).1)
    (hp : 0 < p.1) : direction (cylindrical p u) h = u := by
  have e : (axial (cylindrical p u)).1 = p.1 := by rw [axial_cylindrical hp.le]
  refine Circle.ext (Complex.ext ?_ ?_)
  · change p.1 * (u : ℂ).re / _ = _
    rw [e]; field_simp
  · change p.1 * (u : ℂ).im / _ = _
    rw [e]; field_simp

theorem cylindrical_direction (x : E³) (h : 0 < (axial x).1) :
    cylindrical (axial x) (direction x h) = x := by
  ext i
  fin_cases i
  · change (axial x).1 * (x 0 / (axial x).1) = x 0
    field_simp
  · change (axial x).1 * (x 1 / (axial x).1) = x 1
    field_simp
  · rfl

/-! ### Rotations about the axis -/

/-- The rotation about the z axis by the angle `θ`. -/
noncomputable def rotation (θ : ℝ) (x : E³) : E³ :=
  !₂[Real.cos θ * x 0 - Real.sin θ * x 1, Real.sin θ * x 0 + Real.cos θ * x 1, x 2]

theorem axial_rotation (θ : ℝ) (x : E³) : axial (rotation θ x) = axial x := by
  ext
  · change √((Real.cos θ * x 0 - Real.sin θ * x 1) ^ 2 +
      (Real.sin θ * x 0 + Real.cos θ * x 1) ^ 2) = √(x 0 ^ 2 + x 1 ^ 2)
    congr 1
    linear_combination (x 0 ^ 2 + x 1 ^ 2) * Real.sin_sq_add_cos_sq θ
  · rfl

/-- Two points at the same height and the same distance from the axis differ by a rotation. -/
theorem exists_rotation_eq {x y : E³} (h : axial x = axial y) : ∃ θ, rotation θ x = y := by
  have h2 : x 2 = y 2 := congrArg Prod.snd h
  have h1 : √(x 0 ^ 2 + x 1 ^ 2) = √(y 0 ^ 2 + y 1 ^ 2) := congrArg Prod.fst h
  let z : ℂ := ⟨x 0, x 1⟩
  let w : ℂ := ⟨y 0, y 1⟩
  have n : ‖z‖ = ‖w‖ := by
    rw [Complex.norm_eq_sqrt_sq_add_sq, Complex.norm_eq_sqrt_sq_add_sq]
    exact h1
  have z0 : ‖z‖ * Real.cos z.arg = x 0 := Complex.norm_mul_cos_arg z
  have z1 : ‖z‖ * Real.sin z.arg = x 1 := Complex.norm_mul_sin_arg z
  have w0 : ‖w‖ * Real.cos w.arg = y 0 := Complex.norm_mul_cos_arg w
  have w1 : ‖w‖ * Real.sin w.arg = y 1 := Complex.norm_mul_sin_arg w
  have p := Real.sin_sq_add_cos_sq z.arg
  refine ⟨w.arg - z.arg, ?_⟩
  ext i
  fin_cases i
  · change Real.cos (w.arg - z.arg) * x 0 - Real.sin (w.arg - z.arg) * x 1 = y 0
    rw [← z0, ← z1, ← w0, n, Real.cos_sub, Real.sin_sub]
    linear_combination ‖w‖ * Real.cos w.arg * p
  · change Real.sin (w.arg - z.arg) * x 0 + Real.cos (w.arg - z.arg) * x 1 = y 1
    rw [← z0, ← z1, ← w1, n, Real.cos_sub, Real.sin_sub]
    linear_combination ‖w‖ * Real.sin w.arg * p
  · exact h2

/-- **A solid of revolution is what its profile sweeps.** The profile, drawn in the half-plane
`y = 0`, `x ≥ 0`, is rotated about the z axis by every angle. -/
theorem revolved_eq_iUnion {P : Set (ℝ × ℝ)} (h : ∀ p ∈ P, 0 ≤ p.1) :
    revolved P = ⋃ θ, rotation θ '' ((fun p : ℝ × ℝ => (!₂[p.1, 0, p.2] : E³)) '' P) := by
  have flat : ∀ p ∈ P, axial (!₂[p.1, 0, p.2] : E³) = p := fun p hp => by
    ext
    · change √(p.1 ^ 2 + 0 ^ 2) = p.1
      rw [zero_pow two_ne_zero, add_zero, Real.sqrt_sq (h p hp)]
    · rfl
  ext x
  simp only [mem_iUnion]
  constructor
  · intro hx
    obtain ⟨θ, e⟩ := exists_rotation_eq (flat _ hx)
    exact ⟨θ, _, ⟨_, hx, rfl⟩, e⟩
  · rintro ⟨θ, _, ⟨p, hp, rfl⟩, rfl⟩
    rwa [mem_revolved, axial_rotation, flat p hp]

/-! ### Off the axis -/

/-- **A solid of revolution whose profile misses the axis is its profile times a circle.** -/
noncomputable def revolvedHomeomorph (P : Set (ℝ × ℝ)) (h : ∀ p ∈ P, 0 < p.1) :
    revolved P ≃ₜ P × Circle where
  toFun x := (⟨axial x, x.2⟩, direction x (h _ x.2))
  invFun q := ⟨cylindrical q.1 q.2, by
    rw [mem_revolved, axial_cylindrical (h _ q.1.2).le]; exact q.1.2⟩
  left_inv x := Subtype.ext (cylindrical_direction _ (h _ x.2))
  right_inv q := by
    have hq := h _ q.1.2
    exact Prod.ext (Subtype.ext (axial_cylindrical hq.le q.2))
      (direction_cylindrical q.2 (by rwa [axial_cylindrical hq.le]) hq)
  continuous_toFun := by
    refine ((continuous_axial.comp continuous_subtype_val).subtype_mk _).prodMk ?_
    refine continuous_induced_rng.2 ?_
    have c : Continuous fun x : revolved P => (axial x).1 :=
      continuous_fst.comp (continuous_axial.comp continuous_subtype_val)
    have ne : ∀ x : revolved P, (axial x).1 ≠ 0 := fun x => (h _ x.2).ne'
    have c0 : Continuous fun x : revolved P => (x : E³) 0 := by fun_prop
    have c1 : Continuous fun x : revolved P => (x : E³) 1 := by fun_prop
    exact Complex.equivRealProdCLM.symm.continuous.comp ((c0.div c ne).prodMk (c1.div c ne))
  continuous_invFun := Continuous.subtype_mk (continuous_cylindrical.comp
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)) _

/-- Where a profile misses the axis, the interior of its solid of revolution is the interior of the
profile, revolved. -/
theorem interior_revolved (P : Set (ℝ × ℝ)) (h : ∀ p ∈ P, 0 < p.1) :
    interior (revolved P) = revolved (interior P) := by
  refine subset_antisymm (fun x hx => ?_)
    (preimage_interior_subset_interior_preimage continuous_axial)
  have hp : 0 < (axial x).1 := h _ (interior_subset (s := revolved P) hx)
  have c : Continuous fun p : ℝ × ℝ => cylindrical p (direction x hp) :=
    continuous_cylindrical.comp (continuous_id.prodMk continuous_const)
  have o : IsOpen ((fun p : ℝ × ℝ => cylindrical p (direction x hp)) ⁻¹' interior (revolved P) ∩
      {p | 0 < p.1}) :=
    (isOpen_interior.preimage c).inter (isOpen_lt continuous_const continuous_fst)
  refine mem_interior.2 ⟨_, fun p hq => ?_, o, ?_, hp⟩
  · have k : axial (cylindrical p (direction x hp)) ∈ P :=
      interior_subset (s := revolved P) hq.1
    rwa [axial_cylindrical (le_of_lt hq.2)] at k
  · rwa [mem_preimage, cylindrical_direction]

/-- Where a closed profile misses the axis, the boundary of its solid of revolution is the boundary
of the profile, revolved. -/
theorem frontier_revolved {P : Set (ℝ × ℝ)} (hP : IsClosed P) (h : ∀ p ∈ P, 0 < p.1) :
    frontier (revolved P) = revolved (frontier P) := by
  rw [(isClosed_revolved hP).frontier_eq, hP.frontier_eq, interior_revolved P h]
  rfl

end Shapes
