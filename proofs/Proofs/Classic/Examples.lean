import Proofs.Classic.Napkin
import Proofs.Classic.Archimedes
import Proofs.Classic.CrossedCylinders
import Proofs.Classic.Rounded

/-!
# Parts with the classical volumes

In this file we apply the classical volume theorems to parts with numbers, so that it is seen that what the theorems ask of a part can
be met, and what they say of it. Each volume is a number that is proved, as a volume of the solid and not of the kernel's report. The theorems on
recipes that are written out say that the kernel accepts them (`no = none`: there is no reason against the recipe).

## Main statements

* `LeanKernel.Classic.drilledBall_volume`: of a ball of radius 5 and one of radius 13/3, each drilled through its centre, a ring 8 high is
  left, with the volume `256 / 3 * π` both times.
* `LeanKernel.Classic.cone_ball_cylinder_volume`: a cone, a ball and a cylinder of radius 3 and height 6 have the volumes `18 * π`,
  `36 * π` and `54 * π`.
* `LeanKernel.Classic.crossedRods_volume`: two rods of radius 3 and length 10 that cross at a right angle in their middles share
  the volume 144.
* `LeanKernel.Classic.ring_three_one_volume`: a ring of radius 3 with a tube of radius 1 has the volume `6 * π ^ 2`.
* `LeanKernel.Classic.revolvedHalfDisc_volume`, `LeanKernel.Classic.revolvedWasher_volume`: outlines that `Solid.revolvePath` accepts,
  one that touches the axis along a side and one with a rounded side. Their volumes are `32 / 3 * π` and `92 / 3 * π + 3 * π ^ 2`, and each is the
  area of the outline times the way of its centroid. The area and the centroid are not worked out as numbers.

## Tags

example, volume, napkin ring, Archimedes, Pappus, Steinmetz solid
-/

open MeasureTheory Set

namespace LeanKernel.Classic

open Solid (ball cylinder frustum ring)

/-- The point `(x, y, z)`. -/
def at_ (x y z : ℚ) : P3 := ⟨.ofRat x, .ofRat y, .ofRat z⟩

theorem at_fit (x y z : ℚ) : (at_ x y z).Fit := ⟨Surd.fit_ofRat x, Surd.fit_ofRat y, Surd.fit_ofRat z⟩

theorem at_toSpace (x y z : ℚ) : (at_ x y z).toSpace = !₂[(x : ℝ), (y : ℝ), (z : ℝ)] := by
  ext i
  fin_cases i <;> exact Surd.val_ofRat _

/-- The distance of two of these points. -/
theorem dist_at (x y z x' y' z' : ℚ) : dist (at_ x y z).toSpace (at_ x' y' z').toSpace =
    √(((x : ℝ) - x') ^ 2 + ((y : ℝ) - y') ^ 2 + ((z : ℝ) - z') ^ 2) := by
  rw [at_toSpace, at_toSpace, EuclideanSpace.dist_eq, Fin.sum_univ_three]
  simp [Real.dist_eq, sq_abs]

/-- The origin is in the middle of two opposite points. -/
theorem origin_eq_midpoint {x y z x' y' z' : ℚ} (hx : x' = -x) (hy : y' = -y) (hz : z' = -z) :
    (at_ 0 0 0).toSpace = midpoint ℝ (at_ x y z).toSpace (at_ x' y' z').toSpace := by
  subst hx hy hz
  rw [midpoint_eq_smul_add, at_toSpace, at_toSpace, at_toSpace]
  ext i
  fin_cases i <;> simp

theorem origin_mem_segment {x y z x' y' z' : ℚ} (hx : x' = -x) (hy : y' = -y) (hz : z' = -z) :
    (at_ 0 0 0).toSpace ∈ segment ℝ (at_ x y z).toSpace (at_ x' y' z').toSpace :=
  origin_eq_midpoint hx hy hz ▸ midpoint_mem_segment _ _

/-! ### The napkin ring -/

/-- A ball of radius `R` about the origin, drilled along the z axis with the radius `r`. The drill is as long as the ball is wide. -/
def drilledBall (R r : ℚ) : Solid := ball (at_ 0 0 0) (.ofRat R) \ cylinder (at_ 0 0 (-R)) (at_ 0 0 R) (.ofRat r)

/-- What is left of a drilled ball is as high as `h` says, and has the volume that this height gives. -/
theorem drilledBall_height_volume {R r h : ℚ} (r0 : 0 < r) (rR : r < R) (h0 : 0 ≤ h) (e : h ^ 2 = 4 * (R ^ 2 - r ^ 2)) :
    heightAlong ((at_ 0 0 R).toSpace - (at_ 0 0 (-R)).toSpace) (drilledBall R r).regular = h ∧
      volume (drilledBall R r).regular = ENNReal.ofReal (Real.pi / 6 * h ^ 3) := by
  have R0 : (0 : ℝ) ≤ R := by exact_mod_cast (r0.trans rR).le
  have k := napkinRing_holds (at_ 0 0 0) (at_ 0 0 (-R)) (at_ 0 0 R) (.ofRat R) (.ofRat r) (at_fit ..) (at_fit ..) (at_fit ..)
    (Surd.fit_ofRat _) (Surd.fit_ofRat _) (by rw [Surd.val_ofRat]; exact_mod_cast r0)
    (by rw [Surd.val_ofRat, Surd.val_ofRat]; exact_mod_cast rR) (origin_mem_segment (by norm_num) (by norm_num) (by norm_num))
    (by rw [dist_at, Surd.val_ofRat]; exact Real.le_sqrt_of_sq_le (by push_cast; nlinarith))
    (by rw [dist_at, Surd.val_ofRat]; exact Real.le_sqrt_of_sq_le (by push_cast; nlinarith))
  have hh : 2 * √((R : ℝ) ^ 2 - r ^ 2) = h := by
    have : (R : ℝ) ^ 2 - r ^ 2 = (h / 2) ^ 2 := by
      have : (h : ℝ) ^ 2 = 4 * (R ^ 2 - r ^ 2) := by exact_mod_cast e
      linarith
    rw [this, Real.sqrt_sq (by exact div_nonneg (by exact_mod_cast h0) zero_le_two)]
    ring
  rw [Surd.val_ofRat, Surd.val_ofRat] at k
  obtain ⟨k1, k2⟩ := k
  rw [k1, hh] at k2
  exact ⟨k1.trans hh, k2⟩

/-- **Two napkin rings of the height 8.** The ball of radius 5 is drilled with the radius 3, and the one of radius 13/3 with the
radius 5/3. The kernel accepts both. What is left is 8 high both times, measured along the drill, and has the same volume. -/
theorem drilledBall_volume : (drilledBall 5 3).no = none ∧ (drilledBall (13 / 3) (5 / 3)).no = none ∧
    heightAlong ((at_ 0 0 5).toSpace - (at_ 0 0 (-5)).toSpace) (drilledBall 5 3).regular = 8 ∧
    heightAlong ((at_ 0 0 (13 / 3)).toSpace - (at_ 0 0 (-(13 / 3))).toSpace) (drilledBall (13 / 3) (5 / 3)).regular = 8 ∧
    volume (drilledBall 5 3).regular = ENNReal.ofReal (256 / 3 * Real.pi) ∧
    volume (drilledBall (13 / 3) (5 / 3)).regular = ENNReal.ofReal (256 / 3 * Real.pi) := by
  obtain ⟨h1, v1⟩ := drilledBall_height_volume (R := 5) (r := 3) (h := 8) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨h2, v2⟩ := drilledBall_height_volume (R := 13 / 3) (r := 5 / 3) (h := 8) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have e : Real.pi / 6 * ((8 : ℚ) : ℝ) ^ 3 = 256 / 3 * Real.pi := by push_cast; ring
  rw [e] at v1 v2
  exact ⟨Option.isNone_iff_eq_none.1 (by decide +kernel), Option.isNone_iff_eq_none.1 (by decide +kernel), h1.trans (by norm_num),
    h2.trans (by norm_num), v1, v2⟩

/-! ### Archimedes -/

/-- **A cone, a ball and a cylinder** of radius 3 and height 6: the kernel accepts them, and their volumes are as 1 to 2 to 3. -/
theorem cone_ball_cylinder_volume :
    ((frustum (at_ 0 0 (-3)) (at_ 0 0 3) (.ofRat 3) 0).no = none ∧ (ball (at_ 0 0 0) (.ofRat 3)).no = none ∧
      (cylinder (at_ 0 0 (-3)) (at_ 0 0 3) (.ofRat 3)).no = none) ∧
    volume (frustum (at_ 0 0 (-3)) (at_ 0 0 3) (.ofRat 3) 0).regular = ENNReal.ofReal (18 * Real.pi) ∧
      volume (ball (at_ 0 0 0) (.ofRat 3)).regular = ENNReal.ofReal (36 * Real.pi) ∧
      volume (cylinder (at_ 0 0 (-3)) (at_ 0 0 3) (.ofRat 3)).regular = ENNReal.ofReal (54 * Real.pi) := by
  have v : (Surd.ofRat 3).val = 3 := by rw [Surd.val_ofRat]; norm_num
  obtain ⟨-, -, h1, h2, h3⟩ := archimedes_holds (at_ 0 0 0) (at_ 0 0 (-3)) (at_ 0 0 3) (.ofRat 3) (at_fit ..) (at_fit ..)
    (at_fit ..) (Surd.fit_ofRat _) (by rw [v]; norm_num) (origin_eq_midpoint (by norm_num) (by norm_num) (by norm_num)) (by
      rw [dist_at, v, Real.sqrt_eq_iff_mul_self_eq (by positivity) (by norm_num)]
      norm_num)
  rw [v] at h1 h2 h3
  refine ⟨⟨Option.isNone_iff_eq_none.1 (by decide +kernel), Option.isNone_iff_eq_none.1 (by decide +kernel),
    Option.isNone_iff_eq_none.1 (by decide +kernel)⟩, h1.trans ?_, h2.trans ?_, h3.trans ?_⟩
  · congr 1; ring
  · rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]; congr 1; ring
  · rw [← ENNReal.ofReal_ofNat 3, ← ENNReal.ofReal_mul (by norm_num)]; congr 1; ring

/-! ### Crossing rods -/

/-- **Two rods** of radius 3 and length 10 that cross at a right angle in their middles share the volume 144. The kernel accepts the
recipe of what they share. -/
theorem crossedRods_volume : (cylinder (at_ (-5) 0 0) (at_ 5 0 0) (.ofRat 3) ∩ cylinder (at_ 0 (-5) 0) (at_ 0 5 0) (.ofRat 3)).no = none ∧
    volume (cylinder (at_ (-5) 0 0) (at_ 5 0 0) (.ofRat 3) ∩ cylinder (at_ 0 (-5) 0) (at_ 0 5 0) (.ofRat 3)).regular = ENNReal.ofReal 144 := by
  have v : (Surd.ofRat 3).val = 3 := by rw [Surd.val_ofRat]; norm_num
  refine ⟨Option.isNone_iff_eq_none.1 (by decide +kernel), ?_⟩
  rw [crossedCylinders_holds (at_ 0 0 0) (at_ (-5) 0 0) (at_ 5 0 0) (at_ 0 (-5) 0) (at_ 0 5 0) (.ofRat 3) (at_fit ..)
    (at_fit ..) (at_fit ..) (at_fit ..) (at_fit ..) (Surd.fit_ofRat _) (by rw [v]; norm_num) (origin_mem_segment (by norm_num) (by norm_num) (by norm_num))
    (origin_mem_segment (by norm_num) (by norm_num) (by norm_num)) ?_ ?_, v]
  · norm_num
  · simp [at_toSpace, PiLp.inner_apply, Fin.sum_univ_three]
  · simp only [List.forall_mem_cons, dist_at, v]
    refine ⟨?_, ?_, ?_, ?_, by simp⟩ <;> exact Real.le_sqrt_of_sq_le (by norm_num)

/-! ### Rings and revolved outlines -/

/-- **A ring** of radius 3 about the z axis, with a tube of radius 1: the kernel accepts it, and its volume is `6 * π ^ 2`. -/
theorem ring_three_one_volume : (ring (at_ 0 0 0) (at_ 0 0 1) (.ofRat 3) (.ofRat 1)).no = none ∧
    volume (ring (at_ 0 0 0) (at_ 0 0 1) (.ofRat 3) (.ofRat 1)).regular = ENNReal.ofReal (6 * Real.pi ^ 2) := by
  refine ⟨Option.isNone_iff_eq_none.1 (by decide +kernel), ?_⟩
  rw [volume_ring (at_fit ..) (at_fit ..) (Surd.fit_ofRat _) (Surd.fit_ofRat _) ?_ ?_ ?_]
  · rw [Surd.val_ofRat, Surd.val_ofRat]; congr 1; push_cast; ring
  · intro h
    have := congrArg (· 2) h
    simp [at_toSpace] at this
  · rw [Surd.val_ofRat]; norm_num
  · rw [Surd.val_ofRat, Surd.val_ofRat]; norm_num

/-- What `Res.isOk` finds of a recipe. -/
theorem exists_of_isOk {r : Res Solid} (h : r.isOk = true) : ∃ s, r = .ok s := by
  cases r with
  | ok s => exact ⟨s, rfl⟩
  | error _ => cases h

/-- Half a disc of radius 2 with its straight side on the axis, revolved. -/
def revolvedHalfDisc : Res Solid := Solid.revolvePath (0, -2) [.arc (0, 0) true (0, 2), .to (0, -2)]

/-- A rectangle from 3 to 5 beside the axis, with a round side towards it, revolved. -/
def revolvedWasher : Res Solid := Solid.revolvePath (3, -1) [.to (5, -1), .to (5, 1), .to (3, 1), .arc (3, 0) true (3, -1)]

/-- The kernel accepts both outlines, and refuses a circle that crosses the axis. -/
theorem revolved_isOk : revolvedHalfDisc.isOk = true ∧ revolvedWasher.isOk = true ∧
    (Solid.revolvePath (3, 0) [.arc (1, 0) true (3, 0)]).isOk = false := by
  decide +kernel

/-- **Half a disc, revolved**, is as large as a ball of radius 2: the kernel accepts the outline, and the volume is `32 / 3 * π`. It is also
the area of the region that the outline encloses times the way of its centroid, neither of which is worked out here. -/
theorem revolvedHalfDisc_volume : ∃ s, revolvedHalfDisc = .ok s ∧ s.no = none ∧ volume s.regular = ENNReal.ofReal (32 / 3 * Real.pi) ∧
    let P := Spec.region (0, -2) [.arc (0, 0) true (0, 2), .to (0, -2), .to (0, -2)]
    0 < volume P ∧ volume P < ⊤ ∧ 0 < (centroid P).1 ∧
      volume s.regular = volume P * ENNReal.ofReal (2 * Real.pi * (centroid P).1) := by
  obtain ⟨s, h⟩ := exists_of_isOk revolved_isOk.1
  have f := Surd.fit_ofRat
  have m := (Surd.neg_fit (f 2)).1
  obtain ⟨h0, h1, h2, c, h3⟩ := pappus_holds _ _ s (f 0) m (by
    simp only [List.forall_mem_cons, Spec.legFit]
    exact ⟨⟨f 0, f 0, f 0, f 2⟩, ⟨f 0, m⟩, by simp⟩) (by simp [Spec.IsArc]) h
  exact ⟨s, h, (Planar.revolvePath_eq h).2.2.1, by rw [h0]; exact volume_halfDisc, h1, h2, c, h3⟩

/-- **A washer with a round inner side**: the kernel accepts the outline, and the volume is `92 / 3 * π + 3 * π ^ 2`. It is also the area of
the region that the outline encloses times the way of its centroid, neither of which is worked out here. -/
theorem revolvedWasher_volume : ∃ s, revolvedWasher = .ok s ∧ s.no = none ∧
    volume s.regular = ENNReal.ofReal (92 / 3 * Real.pi + 3 * Real.pi ^ 2) ∧
    let P := Spec.region (3, -1) [.to (5, -1), .to (5, 1), .to (3, 1), .arc (3, 0) true (3, -1), .to (3, -1)]
    0 < volume P ∧ volume P < ⊤ ∧ 0 < (centroid P).1 ∧
      volume s.regular = volume P * ENNReal.ofReal (2 * Real.pi * (centroid P).1) := by
  obtain ⟨s, h⟩ := exists_of_isOk revolved_isOk.2.1
  have f := Surd.fit_ofRat
  have m := (Surd.neg_fit (f 1)).1
  obtain ⟨h0, h1, h2, c, h3⟩ := pappus_holds _ _ s (f 3) m (by
    simp only [List.forall_mem_cons, Spec.legFit]
    exact ⟨⟨f 5, m⟩, ⟨f 5, f 1⟩, ⟨f 3, f 1⟩, ⟨f 3, f 0, f 3, m⟩, by simp⟩) (by simp [Spec.IsArc]) h
  exact ⟨s, h, (Planar.revolvePath_eq h).2.2.1, by rw [h0]; exact volume_washer, h1, h2, c, h3⟩

end LeanKernel.Classic
