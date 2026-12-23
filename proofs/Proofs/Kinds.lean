import Proofs.Height
import Proofs.Thin

/-!
# Proper surfaces of every kind are tame

In this file we prove the statement `Spec.tame`: a proper surface whose numbers are fit is tame. We also prove that the
kernel's test of a surface (`Surf.proper`) is the condition `Surf.Proper` on its numbers, for each of the twelve kinds
of surface for which that condition is stated, so that the surfaces of those kinds of a recipe the kernel accepts are
proper. For an ellipsoid both ask that its three vectors are mutually perpendicular, as the kernel takes them to be
when it measures one. A proper surface of any kind passes the kernel's test.

The side of a point from a surface of most kinds is the sign of the surface's polynomial. The two strict sides are
then open, and the zero set of the polynomial has volume zero because the polynomial is not the zero polynomial
(`MvPolynomial.volume_zeros_eq_zero`): we give a point where it is not zero. For three kinds the side is not the sign
of the polynomial everywhere, and the two strict sides are open for a reason of their own.

* A cone keeps one of the two nappes of its polynomial: a point behind the apex is outside. On the plane through the
  apex across the axis, the polynomial is the squared distance from the apex. So no point of that plane is strictly
  inside, and each of its points but the apex, such as `c + e` with `e` across the axis, has the polynomial positive
  around it: it is strictly outside by either reading.
* A torus reads its polynomial by the sign of `k = |p - c|² + R² - r²`. Where `k` is zero the polynomial is
  `-4 R² ρ²`, with `ρ` the distance from the axis, which is never positive. For `0 ≤ R` a point with `k < 0` is
  inside, and a point with `k = 0` off the axis, such as a point of the sphere `k = 0` on the plane through `c`
  across the axis, has the polynomial negative around it: it is strictly inside by either reading. For `R < 0`, a
  lemon, the same point is strictly outside by either reading.
* A cubic cylinder keeps the part of its polynomial's zero set that is not behind `c` along `v`. Where the coordinate
  along `v` is zero the polynomial is the square of the coordinate along `w`. So no point there is strictly inside,
  and each such point off the line through `c`, such as `c + w`, has the polynomial positive around it.

## Main definitions

* `LeanKernel.Surf.Tested`: the kinds of surface for which the kernel's test is the condition `Surf.Proper`.

## Main statements

* `LeanKernel.Spec.properTest`: the kernel's test of a surface is the condition on its numbers.
* `LeanKernel.Spec.acceptedProper`: the surfaces of the tested kinds (`Surf.Tested`) of a recipe that the kernel
  accepts are proper.
* `LeanKernel.Spec.tame_holds`: a proper surface is tame.
* `LeanKernel.linearIndependent_pair_iff`, `LeanKernel.linearIndependent_triple_iff`: vectors of the kernel are
  linearly independent just when their cross product, or their triple product, is not zero.
* `LeanKernel.Surf.Proper.proper_eq_true`: a proper surface passes the kernel's test.
* `LeanKernel.Surf.exists_proper_not_proper`, `LeanKernel.Surf.not_tame_bareHusk`: the kernel's test passes a
  surface that is not proper, an offset ellipsoid with no offset, and that surface is not tame.
* `LeanKernel.Surf.skewEgg_refused`: the kernel's test refuses an ellipsoid whose vectors are linearly independent and
  not perpendicular.
* `LeanKernel.Solid.proper_of_accepted`, `LeanKernel.Solid.Proper.tame`: a fit recipe that the kernel accepts, with
  surfaces only of the tested kinds, is proper, and a proper recipe is tame.

## Tags

tame surface, proper surface, quadric, cylinder, cone, torus, ellipsoid, saddle, null set
-/

open MeasureTheory Set

open scoped LeanKernel.Quick

namespace LeanKernel

/-! ### The statements -/

/-- The kinds of surface for which the kernel's test of a surface is the condition `Surf.Proper`: every kind but the
six for which the condition is not stated, an offset ellipsoid (`husk`), a plate, an eave, a bead, a turned conic
(`spun`) and a turned cubic (`lathe`). -/
def Surf.Tested : Surf → Prop
  | .husk .. | .plate .. | .eave .. | .bead .. | .spun .. | .lathe .. => False
  | .plane .. | .sphere .. | .cyl .. | .cone .. | .torus .. | .quad .. | .tube .. | .trough .. | .wall .. | .horn ..
  | .egg .. | .saddle .. => True

/-- Whether a surface is of a kind for which the kernel's test is the condition can be decided. -/
instance : DecidablePred Surf.Tested := fun f => by
  cases f <;> first | exact isTrue trivial | exact isFalse id

namespace Spec

/-- The kernel's test of a surface is the condition on its numbers. For a surface whose numbers are fit, of a kind
in `Surf.Tested`, the kernel's test `Surf.proper` holds just when the surface is proper. The kernel's test also
passes surfaces of the other kinds that are not proper (`Surf.exists_proper_not_proper`). -/
def properTest : Prop := ∀ f : Surf, f.Fit → f.Tested → (f.proper = true ↔ f.Proper)

/-- The surfaces of the tested kinds of a recipe that the kernel accepts are proper. Let the recipe `s` be fit, and
let the kernel accept it (`s.no = none`). Then each surface of `s` of a kind in `Surf.Tested` is proper. -/
def acceptedProper : Prop := ∀ s : Solid, s.Fit → s.no = none → ∀ f ∈ s.surfsOf, f.Tested → f.Proper

end Spec

/-! ### Vectors of the kernel as vectors of space -/

/-- The first coordinate of the vector of space that `p` denotes. -/
theorem toSpace_apply_zero (p : P3) : p.toSpace 0 = p.real.x := rfl
/-- The second coordinate of the vector of space that `p` denotes. -/
theorem toSpace_apply_one (p : P3) : p.toSpace 1 = p.real.y := rfl
/-- The third coordinate of the vector of space that `p` denotes. -/
theorem toSpace_apply_two (p : P3) : p.toSpace 2 = p.real.z := rfl

/-- A vector of space is zero just when its three coordinates are. -/
theorem space_eq_zero_iff (v : Space) : v = 0 ↔ v 0 = 0 ∧ v 1 = 0 ∧ v 2 = 0 := by
  constructor
  · rintro rfl
    exact ⟨rfl, rfl, rfl⟩
  · rintro ⟨h0, h1, h2⟩
    ext i
    fin_cases i
    exacts [h0, h1, h2]

/-- The vector that `a` denotes is not zero just when its squared length is not zero. -/
theorem toSpace_ne_zero_iff (a : P3) : a.toSpace ≠ 0 ↔ a.real.dot a.real ≠ 0 := by
  rw [Ne, space_eq_zero_iff, toSpace_apply_zero, toSpace_apply_one, toSpace_apply_two]
  simp only [V3.dot]
  constructor
  · intro h e
    exact h ⟨by nlinarith [mul_self_nonneg a.real.x, mul_self_nonneg a.real.y, mul_self_nonneg a.real.z],
      by nlinarith [mul_self_nonneg a.real.x, mul_self_nonneg a.real.y, mul_self_nonneg a.real.z],
      by nlinarith [mul_self_nonneg a.real.x, mul_self_nonneg a.real.y, mul_self_nonneg a.real.z]⟩
  · rintro h ⟨x, y, z⟩
    exact h (by rw [x, y, z]; ring)

/-- A vector whose squared length is zero has no component. -/
theorem eq_zero_of_dot_self {a : V3 ℝ} (h : a.dot a = 0) : a.x = 0 ∧ a.y = 0 ∧ a.z = 0 := by
  simp only [V3.dot] at h
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith [mul_self_nonneg a.x, mul_self_nonneg a.y, mul_self_nonneg a.z]

/-- Two vectors of the kernel denote linearly independent vectors of space just when their cross product is not
zero. -/
theorem linearIndependent_pair_iff (u w : P3) :
    LinearIndependent ℝ ![u.toSpace, w.toSpace] ↔ (u.real.cross w.real).dot (u.real.cross w.real) ≠ 0 := by
  have comb : ∀ s t : ℝ, s • u.toSpace + t • w.toSpace = 0 ↔
      s * u.real.x + t * w.real.x = 0 ∧ s * u.real.y + t * w.real.y = 0 ∧ s * u.real.z + t * w.real.z = 0 :=
    fun s t => by
      rw [space_eq_zero_iff]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, toSpace_apply_zero, toSpace_apply_one,
        toSpace_apply_two]
  rw [LinearIndependent.pair_iff]
  simp only [comb]
  constructor
  · intro h e
    obtain ⟨cx, cy, cz⟩ := eq_zero_of_dot_self e
    simp only [V3.cross] at cx cy cz
    have x := h w.real.x (-u.real.x) ⟨by ring, by linarith, by linarith⟩
    have y := h w.real.y (-u.real.y) ⟨by linarith, by ring, by linarith⟩
    have z := h w.real.z (-u.real.z) ⟨by linarith, by linarith, by ring⟩
    have one := h 1 0 ⟨by linarith [x.2], by linarith [y.2], by linarith [z.2]⟩
    exact one_ne_zero one.1
  · intro h s t ⟨x, y, z⟩
    by_contra n
    refine h ?_
    rcases not_and_or.1 n with s0 | t0
    · have cx : s * (u.real.cross w.real).x = 0 := by
        simp only [V3.cross]
        linear_combination w.real.z * y - w.real.y * z
      have cy : s * (u.real.cross w.real).y = 0 := by
        simp only [V3.cross]
        linear_combination w.real.x * z - w.real.z * x
      have cz : s * (u.real.cross w.real).z = 0 := by
        simp only [V3.cross]
        linear_combination w.real.y * x - w.real.x * y
      simp only [V3.dot, (mul_eq_zero.1 cx).resolve_left s0, (mul_eq_zero.1 cy).resolve_left s0,
        (mul_eq_zero.1 cz).resolve_left s0]
      ring
    · have cx : t * (u.real.cross w.real).x = 0 := by
        simp only [V3.cross]
        linear_combination u.real.y * z - u.real.z * y
      have cy : t * (u.real.cross w.real).y = 0 := by
        simp only [V3.cross]
        linear_combination u.real.z * x - u.real.x * z
      have cz : t * (u.real.cross w.real).z = 0 := by
        simp only [V3.cross]
        linear_combination u.real.x * y - u.real.y * x
      simp only [V3.dot, (mul_eq_zero.1 cx).resolve_left t0, (mul_eq_zero.1 cy).resolve_left t0,
        (mul_eq_zero.1 cz).resolve_left t0]
      ring

/-- Three vectors are linearly independent just when no combination of them is zero but the one with all
coefficients zero. -/
theorem linearIndependent_triple {u v w : Space} :
    LinearIndependent ℝ ![u, v, w] ↔ ∀ a b c : ℝ, a • u + b • v + c • w = 0 → a = 0 ∧ b = 0 ∧ c = 0 := by
  rw [Fintype.linearIndependent_iff]
  constructor
  · intro h a b c e
    have k := h ![a, b, c] (by simpa [Fin.sum_univ_three] using e)
    exact ⟨by simpa using k 0, by simpa using k 1, by simpa using k 2⟩
  · intro h g e
    rw [Fin.sum_univ_three] at e
    obtain ⟨a, b, c⟩ := h (g 0) (g 1) (g 2) (by simpa using e)
    intro i
    fin_cases i
    exacts [a, b, c]

/-- Three vectors of the kernel denote linearly independent vectors of space just when their triple product is
not zero. -/
theorem linearIndependent_triple_iff (u v w : P3) :
    LinearIndependent ℝ ![u.toSpace, v.toSpace, w.toSpace] ↔ u.real.dot (v.real.cross w.real) ≠ 0 := by
  have comb : ∀ a b c : ℝ, a • u.toSpace + b • v.toSpace + c • w.toSpace = 0 ↔
      a * u.real.x + b * v.real.x + c * w.real.x = 0 ∧ a * u.real.y + b * v.real.y + c * w.real.y = 0 ∧
        a * u.real.z + b * v.real.z + c * w.real.z = 0 := fun a b c => by
    rw [space_eq_zero_iff]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, toSpace_apply_zero, toSpace_apply_one,
      toSpace_apply_two]
  rw [linearIndependent_triple]
  simp only [comb]
  constructor
  · intro h e
    simp only [V3.dot, V3.cross] at e
    -- Each row of the adjugate is a combination that gives zero, so the cross product of `v` and `w` is zero.
    have a := (h (v.real.y * w.real.z - v.real.z * w.real.y) (w.real.y * u.real.z - w.real.z * u.real.y)
      (u.real.y * v.real.z - u.real.z * v.real.y) ⟨by linear_combination e, by ring, by ring⟩).1
    have b := (h (v.real.z * w.real.x - v.real.x * w.real.z) (w.real.z * u.real.x - w.real.x * u.real.z)
      (u.real.z * v.real.x - u.real.x * v.real.z) ⟨by ring, by linear_combination e, by ring⟩).1
    have c := (h (v.real.x * w.real.y - v.real.y * w.real.x) (w.real.x * u.real.y - w.real.y * u.real.x)
      (u.real.x * v.real.y - u.real.y * v.real.x) ⟨by ring, by ring, by linear_combination e⟩).1
    -- So each coordinate of the two gives a combination of them that is zero, and `v` is zero.
    have x := (h 0 w.real.x (-v.real.x) ⟨by ring, by linarith, by linarith⟩).2.2
    have y := (h 0 w.real.y (-v.real.y) ⟨by linarith, by ring, by linarith⟩).2.2
    have z := (h 0 w.real.z (-v.real.z) ⟨by linarith, by linarith, by ring⟩).2.2
    exact one_ne_zero (h 0 1 0 ⟨by linarith, by linarith, by linarith⟩).2.1
  · intro h a b c ⟨x, y, z⟩
    simp only [V3.dot, V3.cross] at h
    have ha : a * (u.real.x * (v.real.y * w.real.z - v.real.z * w.real.y) +
        u.real.y * (v.real.z * w.real.x - v.real.x * w.real.z) + u.real.z * (v.real.x * w.real.y - v.real.y *
            w.real.x)) = 0 := by
      linear_combination (v.real.y * w.real.z - v.real.z * w.real.y) * x +
        (v.real.z * w.real.x - v.real.x * w.real.z) * y + (v.real.x * w.real.y - v.real.y * w.real.x) * z
    have hb : b * (u.real.x * (v.real.y * w.real.z - v.real.z * w.real.y) +
        u.real.y * (v.real.z * w.real.x - v.real.x * w.real.z) + u.real.z * (v.real.x * w.real.y - v.real.y *
            w.real.x)) = 0 := by
      linear_combination (w.real.y * u.real.z - w.real.z * u.real.y) * x +
        (w.real.z * u.real.x - w.real.x * u.real.z) * y + (w.real.x * u.real.y - w.real.y * u.real.x) * z
    have hc : c * (u.real.x * (v.real.y * w.real.z - v.real.z * w.real.y) +
        u.real.y * (v.real.z * w.real.x - v.real.x * w.real.z) + u.real.z * (v.real.x * w.real.y - v.real.y *
            w.real.x)) = 0 := by
      linear_combination (u.real.y * v.real.z - u.real.z * v.real.y) * x +
        (u.real.z * v.real.x - u.real.x * v.real.z) * y + (u.real.x * v.real.y - u.real.y * v.real.x) * z
    exact ⟨(mul_eq_zero.1 ha).resolve_right h, (mul_eq_zero.1 hb).resolve_right h, (mul_eq_zero.1 hc).resolve_right h⟩

/-! ### The numbers of a surface as real numbers -/

private theorem add_sub_real (c w : V3 ℝ) : c + w - c = w := by
  apply V3.ext' <;> simp only [add_x, add_y, add_z, sub_x, sub_y, sub_z] <;> ring

private theorem dot_sub_self (a c : V3 ℝ) : a.dot (c - c) = 0 := by
  simp only [V3.dot, sub_x, sub_y, sub_z, sub_self, mul_zero, add_zero]

/-- The product of a fixed vector with the offset of a point of space from a fixed point is continuous. -/
theorem continuous_dot_coords (a c : V3 ℝ) : Continuous fun x : Space => a.dot (coords x - c) := by
  show Continuous fun x : Space => a.x * (x 0 - c.x) + a.y * (x 1 - c.y) + a.z * (x 2 - c.z)
  fun_prop

/-- The squared distance of a point of space from a fixed point is continuous. -/
theorem continuous_dot_self_coords (c : V3 ℝ) : Continuous fun x : Space => (coords x - c).dot (coords x - c) := by
  show Continuous fun x : Space =>
    (x 0 - c.x) * (x 0 - c.x) + (x 1 - c.y) * (x 1 - c.y) + (x 2 - c.z) * (x 2 - c.z)
  fun_prop

/-- The coordinates of a vector along two vectors, over the reals: quotients by the squared length of the cross
product of the two. -/
theorem flat_eq {v w : P3} (hv : v.Fit) (hw : w.Fit) (d : V3 ℝ) :
    Surf.flat v w d =
      ((w.real.cross (v.real.cross w.real)).dot d / (v.real.cross w.real).dot (v.real.cross w.real),
        ((v.real.cross w.real).cross v.real).dot d / (v.real.cross w.real).dot (v.real.cross w.real)) := by
  have a := fit_cross hv hw
  have e : Surf.flat v w d = ((1 / v.dot (w.cross (v.cross w))).val * (w.cross (v.cross w)).real.dot d,
      (1 / w.dot ((v.cross w).cross v)).val * ((v.cross w).cross v).real.dot d) := rfl
  have n1 : v.real.dot (w.real.cross (v.real.cross w.real)) = (v.real.cross w.real).dot (v.real.cross w.real) := by
    simp only [V3.dot, V3.cross]; ring
  have n2 : w.real.dot ((v.real.cross w.real).cross v.real) = (v.real.cross w.real).dot (v.real.cross w.real) := by
    simp only [V3.dot, V3.cross]; ring
  rw [e, val_inv (fit_dot hv (fit_cross hw a)), val_inv (fit_dot hw (fit_cross a hv)), real_dot hv (fit_cross hw a),
    real_dot hw (fit_cross a hv), real_cross hw a, real_cross a hv, real_cross hv hw, n1, n2, one_div_mul_eq_div,
    one_div_mul_eq_div]

/-- The coordinates of a vector in the basis of three vectors, over the reals: quotients by their triple
product. -/
theorem shares_eq {u v w : P3} (hu : u.Fit) (hv : v.Fit) (hw : w.Fit) (d : V3 ℝ) :
    Surf.shares u v w d =
      ((v.real.cross w.real).dot d / u.real.dot (v.real.cross w.real),
        (w.real.cross u.real).dot d / u.real.dot (v.real.cross w.real),
        (u.real.cross v.real).dot d / u.real.dot (v.real.cross w.real)) := by
  have e : Surf.shares u v w d = ((1 / u.dot (v.cross w)).val * (v.cross w).real.dot d,
      (1 / u.dot (v.cross w)).val * (w.cross u).real.dot d, (1 / u.dot (v.cross w)).val * (u.cross v).real.dot d) := rfl
  rw [e, val_inv (fit_dot hu (fit_cross hv hw)), real_dot hu (fit_cross hv hw), real_cross hv hw, real_cross hw hu,
    real_cross hu hv, one_div_mul_eq_div, one_div_mul_eq_div, one_div_mul_eq_div]

/-- The square of the distance of a vector from a line through the origin is not negative. -/
theorem dot_self_sub_nonneg (a w : V3 ℝ) : 0 ≤ w.dot w - 1 / a.dot a * (a.dot w * a.dot w) := by
  rcases (dot_self_nonneg a).eq_or_lt with z | z
  · rw [← z]; simpa using dot_self_nonneg w
  · have l : a.dot w * a.dot w ≤ a.dot a * w.dot w := by
      simp only [V3.dot]
      nlinarith [mul_self_nonneg (a.x * w.y - a.y * w.x), mul_self_nonneg (a.y * w.z - a.z * w.y),
        mul_self_nonneg (a.z * w.x - a.x * w.z)]
    rw [sub_nonneg, one_div_mul_eq_div, div_le_iff₀ z]
    linarith

/-! ### Each kind of surface is tame -/

/-- A circular cylinder whose squared radius is not zero is tame. -/
theorem Surf.tame_cyl {c a : P3} {r2 : Surd} (hf : (Surf.cyl c a r2).Fit) (hr : r2.val ≠ 0) :
    (Surf.cyl c a r2).Tame := by
  refine .of_poly hf (fun _ => rfl) (y := c.real) ?_
  have e : (Surf.cyl c a r2).poly c.real = (c.real - c.real).dot (c.real - c.real) -
      (1 / a.dot a).val * (a.real.dot (c.real - c.real) * a.real.dot (c.real - c.real)) - r2.val := rfl
  rw [e, dot_sub_self, dot_sub_self]
  simpa using hr

/-- A cone whose axis and squared slope are not zero is tame. -/
theorem Surf.tame_cone {c a : P3} {k2 : Surd} (hf : (Surf.cone c a k2).Fit) (ha : a.real.dot a.real ≠ 0)
    (hk : k2.val ≠ 0) : (Surf.cone c a k2).Tame := by
  have hp := Surf.continuous_poly hf
  have hh : Continuous fun x : Space => a.real.dot (coords x - c.real) := continuous_dot_coords _ _
  have side : ∀ p : V3 ℝ, (Surf.cone c a k2).sideAt p =
      if a.real.dot (p - c.real) < 0 then 1 else SignType.sign ((Surf.cone c a k2).poly p) := fun _ => rfl
  have form : ∀ p : V3 ℝ, (Surf.cone c a k2).poly p = (p - c.real).dot (p - c.real) -
      ((1 + k2) / a.dot a).val * (a.real.dot (p - c.real) * a.real.dot (p - c.real)) := fun _ => rfl
  have at0 : ∀ p : V3 ℝ, a.real.dot (p - c.real) = 0 → 0 ≤ (Surf.cone c a k2).poly p := fun p h => by
    rw [form, h]
    simpa using dot_self_nonneg _
  refine .of_sides hf ?_ ?_ ?_ (y := c.real + a.real) ?_
  · have e : {x : Space | (Surf.cone c a k2).sideAt (coords x) < 0} =
        {x | 0 < a.real.dot (coords x - c.real)} ∩ {x | (Surf.cone c a k2).poly (coords x) < 0} := by
      ext x
      simp only [mem_ofPred_eq, mem_inter_iff, side]
      split_ifs with h
      · exact ⟨fun k => absurd k (by decide), fun k => absurd h (not_lt.2 k.1.le)⟩
      · rw [sign_lt_zero_iff]
        exact ⟨fun k => ⟨lt_of_le_of_ne (not_lt.1 h) fun e => absurd (at0 _ e.symm) (not_le.2 k), k⟩, fun k => k.2⟩
    rw [e]
    exact (isOpen_lt continuous_const hh).inter (isOpen_lt hp continuous_const)
  · have e : {x : Space | 0 < (Surf.cone c a k2).sideAt (coords x)} =
        {x | a.real.dot (coords x - c.real) < 0} ∪ {x | 0 < (Surf.cone c a k2).poly (coords x)} := by
      ext x
      simp only [mem_ofPred_eq, mem_union, side]
      split_ifs with h
      · exact ⟨fun _ => .inl h, fun _ => by decide⟩
      · rw [zero_lt_sign_iff]
        exact ⟨.inr, fun k => k.resolve_left h⟩
    rw [e]
    exact (isOpen_lt hh continuous_const).union (isOpen_lt continuous_const hp)
  · intro p h
    rw [side] at h
    split_ifs at h with k
    exact sign_eq_zero_iff.1 h
  · rw [form, add_sub_real, (Surd.div_spec (Surd.add_fit Solid.fit_one hf.2.2).1 (fit_dot hf.2.1 hf.2.1)).2,
      Surd.val_add, Surd.val_one, real_dot hf.2.1 hf.2.1]
    have e : a.real.dot a.real - (1 + k2.val) / a.real.dot a.real * (a.real.dot a.real * a.real.dot a.real) =
        -(k2.val * a.real.dot a.real) := by
      field_simp
      ring
    rw [e]
    exact neg_ne_zero.2 (mul_ne_zero hk ha)

/-- The sign of a real number, reversed, is negative just when the number is positive. -/
theorem neg_sign_lt_zero_iff {a : ℝ} : -SignType.sign a < 0 ↔ 0 < a := by
  rcases lt_trichotomy a 0 with l | rfl | l
  · rw [sign_neg l]
    exact ⟨fun h => absurd h (by decide), fun h => absurd h (not_lt.2 l.le)⟩
  · simp
  · rw [sign_pos l]
    exact ⟨fun _ => l, fun _ => by decide⟩

/-- The sign of a real number, reversed, is positive just when the number is negative. -/
theorem lt_neg_sign_iff {a : ℝ} : 0 < -SignType.sign a ↔ a < 0 := by
  rcases lt_trichotomy a 0 with l | rfl | l
  · rw [sign_neg l]
    exact ⟨fun _ => l, fun _ => by decide⟩
  · simp
  · rw [sign_pos l]
    exact ⟨fun h => absurd h (by decide), fun h => absurd h (not_lt.2 l.le)⟩

/-- A torus whose axis is not zero is tame. -/
theorem Surf.tame_torus {c a : P3} {R r : Surd} (hf : (Surf.torus c a R r).Fit) (ha : a.real.dot a.real ≠ 0) :
    (Surf.torus c a R r).Tame := by
  have hp := Surf.continuous_poly hf
  obtain ⟨-, haf, hR, hr⟩ := id hf
  let k : V3 ℝ → ℝ := fun p => (p - c.real).dot (p - c.real) + (R * R - r * r).val
  have hk : Continuous fun x : Space => k (coords x) := (continuous_dot_self_coords _).add continuous_const
  have side : ∀ p : V3 ℝ, (Surf.torus c a R r).sideAt p =
      if R.val < 0 then
        (if k p < 0 then -SignType.sign ((Surf.torus c a R r).poly p)
          else if k p = 0 ∧ SignType.sign ((Surf.torus c a R r).poly p) = 0 then 0 else 1)
      else if k p < 0 then -1 else SignType.sign ((Surf.torus c a R r).poly p) := fun _ => rfl
  have four : (4 * R * R).val = 4 * R.val * R.val := by
    have f : (4 : Surd).val = 4 := (Surd.val_ofRat 4).trans (by norm_num)
    have real : (4 : Surd).Real := Surd.real_ofRat 4
    rw [Surd.val_mul (Surd.real_mul real hR.real) hR.real, Surd.val_mul real hR.real, f]
  have form : ∀ p : V3 ℝ, (Surf.torus c a R r).poly p = k p * k p - 4 * R.val * R.val *
      ((p - c.real).dot (p - c.real) -
        1 / a.real.dot a.real * (a.real.dot (p - c.real) * a.real.dot (p - c.real))) := fun p => by
    rw [← four, ← real_dot haf haf, ← val_inv (fit_dot haf haf)]
    rfl
  have at0 : ∀ p : V3 ℝ, k p = 0 → (Surf.torus c a R r).poly p ≤ 0 := fun p h => by
    rw [form, h]
    nlinarith [dot_self_sub_nonneg a.real (p - c.real), mul_self_nonneg R.val,
      mul_nonneg (mul_self_nonneg R.val) (dot_self_sub_nonneg a.real (p - c.real))]
  have wit : ∃ y : V3 ℝ, (Surf.torus c a R r).poly y ≠ 0 := by
    by_cases d : (R * R - r * r).val = 0
    · refine ⟨c.real + a.real, ?_⟩
      rw [form]
      simp only [k, add_sub_real, d, add_zero]
      have e : a.real.dot a.real - 1 / a.real.dot a.real * (a.real.dot a.real * a.real.dot a.real) = 0 := by
        field_simp
        ring
      rw [e, mul_zero, sub_zero]
      exact mul_ne_zero ha ha
    · refine ⟨c.real, ?_⟩
      rw [form]
      simp only [k, dot_sub_self, zero_add, mul_zero, sub_zero]
      exact mul_ne_zero d d
  obtain ⟨y, hy⟩ := wit
  by_cases hR0 : R.val < 0
  · refine .of_sides hf ?_ ?_ ?_ hy
    · have e : {x : Space | (Surf.torus c a R r).sideAt (coords x) < 0} =
          {x | k (coords x) < 0} ∩ {x | 0 < (Surf.torus c a R r).poly (coords x)} := by
        ext x
        simp only [mem_ofPred_eq, mem_inter_iff, side, ite_eq_left hR0]
        split_ifs with h1 h2
        · rw [neg_sign_lt_zero_iff]
          exact ⟨fun l => ⟨h1, l⟩, fun l => l.2⟩
        · exact ⟨fun l => absurd l (by decide), fun l => absurd l.1 h1⟩
        · exact ⟨fun l => absurd l (by decide), fun l => absurd l.1 h1⟩
      rw [e]
      exact (isOpen_lt hk continuous_const).inter (isOpen_lt continuous_const hp)
    · have e : {x : Space | 0 < (Surf.torus c a R r).sideAt (coords x)} =
          {x | (Surf.torus c a R r).poly (coords x) < 0} ∪ {x | 0 < k (coords x)} := by
        ext x
        simp only [mem_ofPred_eq, mem_union, side, ite_eq_left hR0]
        split_ifs with h1 h2
        · rw [lt_neg_sign_iff]
          exact ⟨.inl, fun l => l.resolve_right (not_lt.2 h1.le)⟩
        · refine ⟨fun l => absurd l (by decide), fun l => ?_⟩
          rcases l with l | l
          · exact absurd (sign_eq_zero_iff.1 h2.2) l.ne
          · exact absurd h2.1 l.ne'
        · refine ⟨fun _ => ?_, fun _ => by decide⟩
          rcases (not_lt.1 h1).eq_or_lt with z | z
          · have n : (Surf.torus c a R r).poly (coords x) ≠ 0 := fun e => h2 ⟨z.symm, sign_eq_zero_iff.2 e⟩
            exact .inl (lt_of_le_of_ne (at0 _ z.symm) n)
          · exact .inr z
      rw [e]
      exact (isOpen_lt hp continuous_const).union (isOpen_lt continuous_const hk)
    · intro p h
      rw [side, ite_eq_left hR0] at h
      split_ifs at h with h1 h2
      · exact sign_eq_zero_iff.1 ((by decide : ∀ s : SignType, -s = 0 → s = 0) _ h)
      · exact sign_eq_zero_iff.1 h2.2
  · refine .of_sides hf ?_ ?_ ?_ hy
    · have e : {x : Space | (Surf.torus c a R r).sideAt (coords x) < 0} =
          {x | k (coords x) < 0} ∪ {x | (Surf.torus c a R r).poly (coords x) < 0} := by
        ext x
        simp only [mem_ofPred_eq, mem_union, side, ite_eq_right hR0]
        split_ifs with h1
        · exact ⟨fun _ => .inl h1, fun _ => by decide⟩
        · rw [sign_lt_zero_iff]
          exact ⟨.inr, fun l => l.resolve_left h1⟩
      rw [e]
      exact (isOpen_lt hk continuous_const).union (isOpen_lt hp continuous_const)
    · have e : {x : Space | 0 < (Surf.torus c a R r).sideAt (coords x)} =
          {x | 0 < k (coords x)} ∩ {x | 0 < (Surf.torus c a R r).poly (coords x)} := by
        ext x
        simp only [mem_ofPred_eq, mem_inter_iff, side, ite_eq_right hR0]
        split_ifs with h1
        · exact ⟨fun l => absurd l (by decide), fun l => absurd h1 (not_lt.2 l.1.le)⟩
        · rw [zero_lt_sign_iff]
          exact ⟨fun l => ⟨lt_of_le_of_ne (not_lt.1 h1) fun z => absurd (at0 _ z.symm) (not_le.2 l), l⟩, fun l => l.2⟩
      rw [e]
      exact (isOpen_lt continuous_const hk).inter (isOpen_lt continuous_const hp)
    · intro p h
      rw [side, ite_eq_right hR0] at h
      split_ifs at h with h1
      exact sign_eq_zero_iff.1 h

/-- A quadric of revolution whose axis is not zero, and whose squared radius `p + q h + s h²` is not zero at some
height `h`, is tame. -/
theorem Surf.tame_quad {c a : P3} {p q s : Surd} (hf : (Surf.quad c a p q s).Fit) (ha : a.real.dot a.real ≠ 0)
    (h : ∃ t : ℝ, p.val + q.val * t + s.val * t ^ 2 ≠ 0) : (Surf.quad c a p q s).Tame := by
  obtain ⟨t, ht⟩ := h
  obtain ⟨-, haf, -, -, hs⟩ := id hf
  refine .of_poly hf (fun _ => rfl) (y := c.real + a.real.smul t) ?_
  have form : ∀ y : V3 ℝ, (Surf.quad c a p q s).poly y = (y - c.real).dot (y - c.real) -
      (a.real.dot a.real + s.val) * (1 / a.real.dot a.real * a.real.dot (y - c.real) *
        (1 / a.real.dot a.real * a.real.dot (y - c.real))) -
      q.val * (1 / a.real.dot a.real * a.real.dot (y - c.real)) - p.val := fun y => by
    rw [← real_dot haf haf, ← val_inv (fit_dot haf haf), ← Surd.val_add]
    rfl
  rw [form, add_sub_real]
  have e1 : a.real.dot (a.real.smul t) = t * a.real.dot a.real := by
    simp only [V3.dot, smul_x, smul_y, smul_z]; ring
  have e2 : (a.real.smul t).dot (a.real.smul t) = t * t * a.real.dot a.real := by
    simp only [V3.dot, smul_x, smul_y, smul_z]; ring
  have e3 : 1 / a.real.dot a.real * (t * a.real.dot a.real) = t := by field_simp
  rw [e1, e2, e3]
  intro z
  exact ht (by linear_combination -z)

/-- An elliptic cylinder is tame. -/
theorem Surf.tame_tube {c u w : P3} (hf : (Surf.tube c u w).Fit) : (Surf.tube c u w).Tame := by
  refine .of_poly hf (fun _ => rfl) (y := c.real) ?_
  have e : (Surf.tube c u w).poly c.real =
      (1 / u.dot (w.cross (u.cross w))).val * (w.cross (u.cross w)).real.dot (c.real - c.real) *
        ((1 / u.dot (w.cross (u.cross w))).val * (w.cross (u.cross w)).real.dot (c.real - c.real)) +
      (1 / w.dot ((u.cross w).cross u)).val * ((u.cross w).cross u).real.dot (c.real - c.real) *
        ((1 / w.dot ((u.cross w).cross u)).val * ((u.cross w).cross u).real.dot (c.real - c.real)) -
      (1 : Surd).val := rfl
  rw [e, dot_sub_self, dot_sub_self, Surd.val_one]
  norm_num

/-- An ellipsoid is tame. -/
theorem Surf.tame_egg {c u v w : P3} (hf : (Surf.egg c u v w).Fit) : (Surf.egg c u v w).Tame := by
  refine .of_poly hf (fun _ => rfl) (y := c.real) ?_
  have e : (Surf.egg c u v w).poly c.real =
      (1 / u.dot u).val * u.real.dot (c.real - c.real) * ((1 / u.dot u).val * u.real.dot (c.real - c.real)) +
      (1 / v.dot v).val * v.real.dot (c.real - c.real) * ((1 / v.dot v).val * v.real.dot (c.real - c.real)) +
      (1 / w.dot w).val * w.real.dot (c.real - c.real) * ((1 / w.dot w).val * w.real.dot (c.real - c.real)) -
      (1 : Surd).val := rfl
  rw [e, dot_sub_self, dot_sub_self, dot_sub_self, Surd.val_one]
  norm_num

/-- The coordinates along `v` and `w` of the vector `w` are 0 and 1, when the two are not parallel. -/
theorem flat_right {v w : P3} (hv : v.Fit) (hw : w.Fit)
    (h : (v.real.cross w.real).dot (v.real.cross w.real) ≠ 0) : Surf.flat v w w.real = (0, 1) := by
  have e1 : (w.real.cross (v.real.cross w.real)).dot w.real = 0 := by simp only [V3.dot, V3.cross]; ring
  have e2 : ((v.real.cross w.real).cross v.real).dot w.real =
      (v.real.cross w.real).dot (v.real.cross w.real) := by simp only [V3.dot, V3.cross]; ring
  rw [flat_eq hv hw, e1, e2, zero_div, div_self h]

/-- A parabolic cylinder whose two vectors are not parallel is tame. -/
theorem Surf.tame_trough {c u w : P3} (hf : (Surf.trough c u w).Fit)
    (h : (u.real.cross w.real).dot (u.real.cross w.real) ≠ 0) : (Surf.trough c u w).Tame := by
  refine .of_poly hf (fun _ => rfl) (y := c.real + w.real) ?_
  have e : (Surf.trough c u w).poly (c.real + w.real) =
      (Surf.flat u w (c.real + w.real - c.real)).1 * (Surf.flat u w (c.real + w.real - c.real)).1 -
        (Surf.flat u w (c.real + w.real - c.real)).2 := rfl
  rw [e, add_sub_real, flat_right hf.2.1 hf.2.2 h]
  norm_num

/-- A cubic cylinder whose two vectors are not parallel is tame. -/
theorem Surf.tame_wall {c v w : P3} {b : Surd} (hf : (Surf.wall c v w b).Fit)
    (h : (v.real.cross w.real).dot (v.real.cross w.real) ≠ 0) : (Surf.wall c v w b).Tame := by
  have hp := Surf.continuous_poly hf
  have hx : Continuous fun x : Space => (Surf.flat v w (coords x - c.real)).1 :=
    continuous_const.mul (continuous_dot_coords (w.cross (v.cross w)).real c.real)
  have side : ∀ p : V3 ℝ, (Surf.wall c v w b).sideAt p =
      if (Surf.flat v w (p - c.real)).1 < 0 then 1 else SignType.sign ((Surf.wall c v w b).poly p) := fun _ => rfl
  have form : ∀ p : V3 ℝ, (Surf.wall c v w b).poly p =
      (Surf.flat v w (p - c.real)).2 * (Surf.flat v w (p - c.real)).2 - (Surf.flat v w (p - c.real)).1 *
        (((Surf.flat v w (p - c.real)).1 + b.val) * ((Surf.flat v w (p - c.real)).1 + b.val)) := fun _ => rfl
  have at0 : ∀ p : V3 ℝ, (Surf.flat v w (p - c.real)).1 = 0 → 0 ≤ (Surf.wall c v w b).poly p := fun p z => by
    rw [form, z, zero_mul, sub_zero]
    exact mul_self_nonneg _
  refine .of_sides hf ?_ ?_ ?_ (y := c.real + w.real) ?_
  · have e : {x : Space | (Surf.wall c v w b).sideAt (coords x) < 0} =
        {x | 0 < (Surf.flat v w (coords x - c.real)).1} ∩ {x | (Surf.wall c v w b).poly (coords x) < 0} := by
      ext x
      simp only [mem_ofPred_eq, mem_inter_iff, side]
      split_ifs with k
      · exact ⟨fun l => absurd l (by decide), fun l => absurd k (not_lt.2 l.1.le)⟩
      · rw [sign_lt_zero_iff]
        exact ⟨fun l => ⟨lt_of_le_of_ne (not_lt.1 k) fun e => absurd (at0 _ e.symm) (not_le.2 l), l⟩, fun l => l.2⟩
    rw [e]
    exact (isOpen_lt continuous_const hx).inter (isOpen_lt hp continuous_const)
  · have e : {x : Space | 0 < (Surf.wall c v w b).sideAt (coords x)} =
        {x | (Surf.flat v w (coords x - c.real)).1 < 0} ∪ {x | 0 < (Surf.wall c v w b).poly (coords x)} := by
      ext x
      simp only [mem_ofPred_eq, mem_union, side]
      split_ifs with k
      · exact ⟨fun _ => .inl k, fun _ => by decide⟩
      · rw [zero_lt_sign_iff]
        exact ⟨.inr, fun l => l.resolve_left k⟩
    rw [e]
    exact (isOpen_lt hx continuous_const).union (isOpen_lt continuous_const hp)
  · intro p k
    rw [side] at k
    split_ifs at k with l
    exact sign_eq_zero_iff.1 k
  · rw [form, add_sub_real, flat_right hf.2.1 hf.2.2.1 h]
    norm_num

/-- An oblique cone whose three vectors are not coplanar is tame. -/
theorem Surf.tame_horn {c u w m : P3} (hf : (Surf.horn c u w m).Fit) (h : u.real.dot (w.real.cross m.real) ≠ 0) :
    (Surf.horn c u w m).Tame := by
  refine .of_poly hf (fun _ => rfl) (y := c.real + u.real) ?_
  have e : (Surf.horn c u w m).poly (c.real + u.real) =
      (Surf.shares u w m (c.real + u.real - c.real)).1 * (Surf.shares u w m (c.real + u.real - c.real)).1 +
      (Surf.shares u w m (c.real + u.real - c.real)).2.1 * (Surf.shares u w m (c.real + u.real - c.real)).2.1 -
      (Surf.shares u w m (c.real + u.real - c.real)).2.2 * (Surf.shares u w m (c.real + u.real - c.real)).2.2 := rfl
  have e1 : (w.real.cross m.real).dot u.real = u.real.dot (w.real.cross m.real) := by simp only [V3.dot, V3.cross]; ring
  have e2 : (m.real.cross u.real).dot u.real = 0 := by simp only [V3.dot, V3.cross]; ring
  have e3 : (u.real.cross w.real).dot u.real = 0 := by simp only [V3.dot, V3.cross]; ring
  rw [e, add_sub_real, shares_eq hf.2.1 hf.2.2.1 hf.2.2.2, e1, e2, e3, div_self h]
  norm_num

/-- A saddle whose three vectors are not coplanar is tame. -/
theorem Surf.tame_saddle {c u v w : P3} (hf : (Surf.saddle c u v w).Fit)
    (h : u.real.dot (v.real.cross w.real) ≠ 0) : (Surf.saddle c u v w).Tame := by
  refine .of_poly hf (fun _ => rfl) (y := c.real + w.real) ?_
  have e : (Surf.saddle c u v w).poly (c.real + w.real) = (Surf.shares u v w (c.real + w.real - c.real)).2.2 -
      (Surf.shares u v w (c.real + w.real - c.real)).1 * (Surf.shares u v w (c.real + w.real - c.real)).2.1 := rfl
  have e1 : (v.real.cross w.real).dot w.real = 0 := by simp only [V3.dot, V3.cross]; ring
  have e2 : (w.real.cross u.real).dot w.real = 0 := by simp only [V3.dot, V3.cross]; ring
  have e3 : (u.real.cross v.real).dot w.real = u.real.dot (v.real.cross w.real) := by simp only [V3.dot, V3.cross]; ring
  rw [e, add_sub_real, shares_eq hf.2.1 hf.2.2.1 hf.2.2.2, e1, e2, e3, div_self h]
  norm_num

/-! ### The kernel's tests, over the reals -/

/-- The kernel finds the sign of a fit number positive just when its value is positive. -/
theorem Surd.decide_sign_pos {x : Surd} (hx : x.Fit) : decide (x.sign > 0) = true ↔ 0 < x.val := by
  rw [decide_eq_true_iff, Surd.sign_spec hx]
  rcases lt_trichotomy x.val 0 with l | l | l
  · rw [sign_neg l]
    exact ⟨fun h => absurd h (by decide), fun h => absurd h (not_lt.2 l.le)⟩
  · rw [l, sign_zero]
    exact ⟨fun h => absurd h (by decide), fun h => absurd h (lt_irrefl _)⟩
  · rw [sign_pos l]
    exact ⟨fun _ => l, fun _ => by decide⟩

/-- The kernel finds a fit number not zero just when its value is not zero. -/
theorem isZero_eq_false {x : Surd} (hx : x.Fit) : x.isZero = false ↔ x.val ≠ 0 := by
  rw [← Bool.not_eq_true, Surd.isZero_spec hx]

/-- The kernel finds a fit vector not zero just when its squared length is not zero. -/
theorem isZero3_eq_false {a : P3} (ha : a.Fit) : a.isZero = false ↔ a.real.dot a.real ≠ 0 := by
  rw [← Bool.not_eq_true]
  simp only [V3.isZero, Bool.and_eq_true, Surd.isZero_spec ha.1, Surd.isZero_spec ha.2.1, Surd.isZero_spec ha.2.2]
  constructor
  · intro h e
    obtain ⟨x, y, z⟩ := eq_zero_of_dot_self e
    exact h ⟨⟨x, y⟩, z⟩
  · rintro h ⟨⟨x, y⟩, z⟩
    refine h ?_
    simp only [V3.dot]
    rw [show a.real.x = 0 from x, show a.real.y = 0 from y, show a.real.z = 0 from z]
    ring

private theorem fit_ex : (vec 1 0 0).Fit := ⟨Solid.fit_one, Surd.fit_ofRat 0, Surd.fit_ofRat 0⟩
private theorem fit_ey : (vec 0 1 0).Fit := ⟨Surd.fit_ofRat 0, Solid.fit_one, Surd.fit_ofRat 0⟩
private theorem real_ex : (vec 1 0 0).real = ⟨1, 0, 0⟩ := V3.ext' Surd.val_one Surd.val_nil Surd.val_nil
private theorem real_ey : (vec 0 1 0).real = ⟨0, 1, 0⟩ := V3.ext' Surd.val_nil Surd.val_one Surd.val_nil

/-- The product of a vector with a multiple of a second vector is that multiple of their product. -/
theorem dot_smul_real (a e : V3 ℝ) (t : ℝ) : a.dot (e.smul t) = t * a.dot e := by
  simp only [V3.dot, smul_x, smul_y, smul_z]; ring

/-- The squared length of `t` times a vector is `t²` times the vector's squared length. -/
theorem smul_dot_smul (e : V3 ℝ) (t : ℝ) : (e.smul t).dot (e.smul t) = t * t * e.dot e := by
  simp only [V3.dot, smul_x, smul_y, smul_z]; ring

/-! ### Polynomials of positive degree -/

/-- A polynomial that takes two different values has more than one coefficient. -/
theorem Poly.length_of_values {P : Poly} {s t : ℝ} (h : P.real.eval s ≠ P.real.eval t) : 1 < P.c.length := by
  by_contra n
  apply h
  obtain ⟨c⟩ := P
  match c, n with
  | [], _ => simp [Poly.real]
  | [a], _ => simp [Poly.real]
  | _ :: _ :: _, n => simp at n

/-- The kernel finds that the polynomial of a surface varies when it takes two different values on the line
through the point the surface is placed at, along one of the surface's vectors or along a coordinate axis. -/
theorem Surf.varies_of_values {f : Surf} (hf : f.Fit) {d : P3} (hd : d.Fit)
    (m : d ∈ f.frame.2 ++ [vec 1 0 0, vec 0 1 0, vec 0 0 1]) {s t : ℝ}
    (h : f.poly (f.frame.1.real + d.real.smul s) ≠ f.poly (f.frame.1.real + d.real.smul t)) :
    f.varies = true := by
  obtain ⟨fo, -⟩ := f.frame_fit hf
  have k := Poly.length_of_values (P := f.onLine f.frame.1 d) (s := s) (t := t)
    (by rw [(onLine_spec hf fo hd s).2, (onLine_spec hf fo hd t).2]; exact h)
  revert m k
  unfold Surf.varies
  generalize f.frame = fr
  obtain ⟨o, l⟩ := fr
  intro m k
  dsimp only at m k ⊢
  refine List.any_eq_true.2 ⟨d, ?_, by simpa using k⟩
  rw [List.mem_append]
  exact .inl m

/-! ### The polynomials of the surfaces of revolution, over the reals -/

/-- The polynomial of a circular cylinder at a point: the squared distance from `c`, less the squared height along
the axis, less the squared radius. -/
theorem poly_cyl {c a : P3} {r2 : Surd} (ha : a.Fit) (y : V3 ℝ) :
    (Surf.cyl c a r2).poly y = (y - c.real).dot (y - c.real) -
      1 / a.real.dot a.real * (a.real.dot (y - c.real) * a.real.dot (y - c.real)) - r2.val := by
  rw [← real_dot ha ha, ← val_inv (fit_dot ha ha)]
  rfl

/-- The polynomial of a cone at a point: the squared distance from the apex, less `1 + k2` times the squared height
along the axis. -/
theorem poly_cone {c a : P3} {k2 : Surd} (ha : a.Fit) (hk : k2.Fit) (y : V3 ℝ) :
    (Surf.cone c a k2).poly y = (y - c.real).dot (y - c.real) -
      (1 + k2.val) / a.real.dot a.real * (a.real.dot (y - c.real) * a.real.dot (y - c.real)) := by
  rw [← real_dot ha ha, ← Surd.val_one, ← Surd.val_add,
    ← (Surd.div_spec (Surd.add_fit Solid.fit_one hk).1 (fit_dot ha ha)).2]
  rfl

/-- The polynomial of a quadric of revolution at a point at the height `h` along the axis, in multiples of the axis:
the squared distance from the axis, less `p + q h + s h²`. -/
theorem poly_quad {c a : P3} {p q s : Surd} (ha : a.Fit) (y : V3 ℝ) :
    (Surf.quad c a p q s).poly y = (y - c.real).dot (y - c.real) -
      (a.real.dot a.real + s.val) * (1 / a.real.dot a.real * a.real.dot (y - c.real) *
        (1 / a.real.dot a.real * a.real.dot (y - c.real))) -
      q.val * (1 / a.real.dot a.real * a.real.dot (y - c.real)) - p.val := by
  rw [← real_dot ha ha, ← val_inv (fit_dot ha ha), ← Surd.val_add]
  rfl

/-- The polynomial of a torus at a point, with `d²` the squared distance from the centre and `ρ²` that from the
axis: `(d² + R² - r²)² - 4 R² ρ²`. -/
theorem poly_torus {c a : P3} {R r : Surd} (ha : a.Fit) (hR : R.Fit) (hr : r.Fit) (y : V3 ℝ) :
    (Surf.torus c a R r).poly y =
      ((y - c.real).dot (y - c.real) + (R.val * R.val - r.val * r.val)) *
        ((y - c.real).dot (y - c.real) + (R.val * R.val - r.val * r.val)) -
      4 * R.val * R.val * ((y - c.real).dot (y - c.real) -
        1 / a.real.dot a.real * (a.real.dot (y - c.real) * a.real.dot (y - c.real))) := by
  have four : (4 * R * R).val = 4 * R.val * R.val := by
    have f : (4 : Surd).val = 4 := (Surd.val_ofRat 4).trans (by norm_num)
    have real : (4 : Surd).Real := Surd.real_ofRat 4
    rw [Surd.val_mul (Surd.real_mul real hR.real) hR.real, Surd.val_mul real hR.real, f]
  have d : (R * R - r * r).val = R.val * R.val - r.val * r.val := by
    rw [Surd.val_sub, Surd.val_mul hR.real hR.real, Surd.val_mul hr.real hr.real]
  rw [← four, ← d, ← real_dot ha ha, ← val_inv (fit_dot ha ha)]
  rfl

/-! ### The polynomial of each kind of surface varies -/

/-- The polynomial of a plane varies just when its normal is not zero. -/
theorem Surf.varies_plane {n : P3} {d : Surd} (hf : (Surf.plane n d).Fit) :
    (Surf.plane n d).varies = true ↔ n.real.dot n.real ≠ 0 := by
  have form : ∀ y : V3 ℝ, (Surf.plane n d).poly y = n.real.dot y - d.val := fun _ => rfl
  constructor
  · intro h e
    obtain ⟨x, y, k⟩ := Spec.varies_holds _ hf (by simpa [Surf.proper] using h)
    obtain ⟨nx, ny, nz⟩ := eq_zero_of_dot_self e
    refine k ?_
    simp only [Surf.fn, form, V3.dot, nx, ny, nz, zero_mul, add_zero]
  · intro h
    refine Surf.varies_of_values hf hf.1 (List.mem_append_left _ (List.mem_singleton_self n)) (s := 0) (t := 1)
      fun k => h ?_
    change (Surf.plane n d).poly ((vec 0 0 0).real + n.real.smul 0) =
      (Surf.plane n d).poly ((vec 0 0 0).real + n.real.smul 1) at k
    simp only [form, V3.dot, add_x, add_y, add_z, smul_x, smul_y, smul_z] at k ⊢
    linarith

/-- The polynomial of a sphere varies. -/
theorem Surf.varies_sphere {c : P3} {r2 : Surd} (hf : (Surf.sphere c r2).Fit) : (Surf.sphere c r2).varies = true := by
  have form : ∀ y : V3 ℝ, (Surf.sphere c r2).poly y = (y - c.real).dot (y - c.real) - r2.val := fun _ => rfl
  refine Surf.varies_of_values hf fit_ex (by simp [Surf.frame]) (s := 0) (t := 1) fun k => ?_
  change (Surf.sphere c r2).poly (c.real + (vec 1 0 0).real.smul 0) =
    (Surf.sphere c r2).poly (c.real + (vec 1 0 0).real.smul 1) at k
  rw [form, form, add_sub_real, add_sub_real, smul_dot_smul, smul_dot_smul, real_ex] at k
  simp only [V3.dot] at k
  norm_num at k
  linarith

/-- A vector that is not zero is not along two coordinate axes at once: off the first axis, or off the second. -/
theorem off_axis {a : V3 ℝ} (ha : a.dot a ≠ 0) :
    (⟨1, 0, 0⟩ : V3 ℝ).dot ⟨1, 0, 0⟩ - 1 / a.dot a * (a.dot ⟨1, 0, 0⟩ * a.dot ⟨1, 0, 0⟩) ≠ 0 ∨
      (⟨0, 1, 0⟩ : V3 ℝ).dot ⟨0, 1, 0⟩ - 1 / a.dot a * (a.dot ⟨0, 1, 0⟩ * a.dot ⟨0, 1, 0⟩) ≠ 0 := by
  by_contra n
  obtain ⟨x, y⟩ := not_or.1 n
  rw [not_not] at x y
  have x' : a.dot a = a.x * a.x := by
    field_simp at x
    simp only [V3.dot] at x ⊢
    linarith
  have y' : a.dot a = a.y * a.y := by
    field_simp at y
    simp only [V3.dot] at y ⊢
    linarith
  simp only [V3.dot] at x' y' ha
  exact ha (by nlinarith [mul_self_nonneg a.x, mul_self_nonneg a.y, mul_self_nonneg a.z])

/-- The polynomial of a circular cylinder whose axis is not zero varies. -/
theorem Surf.varies_cyl {c a : P3} {r2 : Surd} (hf : (Surf.cyl c a r2).Fit) (ha : a.real.dot a.real ≠ 0) :
    (Surf.cyl c a r2).varies = true := by
  have key : ∀ e : P3, e.Fit → e ∈ [vec 1 0 0, vec 0 1 0, vec 0 0 1] →
      e.real.dot e.real - 1 / a.real.dot a.real * (a.real.dot e.real * a.real.dot e.real) ≠ 0 →
      (Surf.cyl c a r2).varies = true := by
    intro e he me h
    refine Surf.varies_of_values hf he (List.mem_append_right _ me) (s := 0) (t := 1) fun k => h ?_
    change (Surf.cyl c a r2).poly (c.real + e.real.smul 0) = (Surf.cyl c a r2).poly (c.real + e.real.smul 1) at k
    rw [poly_cyl hf.2.1, poly_cyl hf.2.1, add_sub_real, add_sub_real, smul_dot_smul, smul_dot_smul, dot_smul_real,
      dot_smul_real] at k
    linarith
  rcases off_axis ha with h | h
  · exact key _ fit_ex (by simp) (by rwa [real_ex])
  · exact key _ fit_ey (by simp) (by rwa [real_ey])

/-- The polynomial of a cone whose axis and squared slope are not zero varies. -/
theorem Surf.varies_cone {c a : P3} {k2 : Surd} (hf : (Surf.cone c a k2).Fit) (ha : a.real.dot a.real ≠ 0)
    (hk : k2.val ≠ 0) : (Surf.cone c a k2).varies = true := by
  refine Surf.varies_of_values hf hf.2.1 (List.mem_append_left _ (List.mem_singleton_self a)) (s := 0) (t := 1)
    fun k => ?_
  change (Surf.cone c a k2).poly (c.real + a.real.smul 0) = (Surf.cone c a k2).poly (c.real + a.real.smul 1) at k
  rw [poly_cone hf.2.1 hf.2.2, poly_cone hf.2.1 hf.2.2, add_sub_real, add_sub_real, smul_dot_smul, smul_dot_smul,
    dot_smul_real, dot_smul_real] at k
  have e : (1 + k2.val) / a.real.dot a.real * (1 * a.real.dot a.real * (1 * a.real.dot a.real)) =
      (1 + k2.val) * a.real.dot a.real := by
    field_simp
  rw [e] at k
  exact mul_ne_zero hk ha (by linarith)

/-- The polynomial of a torus whose axis is not zero varies. -/
theorem Surf.varies_torus {c a : P3} {R r : Surd} (hf : (Surf.torus c a R r).Fit) (ha : a.real.dot a.real ≠ 0) :
    (Surf.torus c a R r).varies = true := by
  have val : ∀ t : ℝ, (Surf.torus c a R r).poly (c.real + a.real.smul t) =
      (t * t * a.real.dot a.real + (R.val * R.val - r.val * r.val)) *
        (t * t * a.real.dot a.real + (R.val * R.val - r.val * r.val)) := fun t => by
    rw [poly_torus hf.2.1 hf.2.2.1 hf.2.2.2, add_sub_real, smul_dot_smul, dot_smul_real]
    have e : t * t * a.real.dot a.real - 1 / a.real.dot a.real * (t * a.real.dot a.real * (t * a.real.dot a.real)) = 0
        := by
      field_simp
      ring
    rw [e, mul_zero, sub_zero]
  have mem : a ∈ (Surf.torus c a R r).frame.2 ++ [vec 1 0 0, vec 0 1 0, vec 0 0 1] :=
    List.mem_append_left _ (List.mem_singleton_self a)
  by_cases h : (Surf.torus c a R r).poly (c.real + a.real.smul 0) = (Surf.torus c a R r).poly (c.real + a.real.smul 1)
  · refine Surf.varies_of_values hf hf.2.1 mem (s := 0) (t := 2) fun k => ha ?_
    change (Surf.torus c a R r).poly (c.real + a.real.smul 0) = (Surf.torus c a R r).poly (c.real + a.real.smul 2) at k
    rw [val, val] at h k
    have h1 : a.real.dot a.real * (a.real.dot a.real + 2 * (R.val * R.val - r.val * r.val)) = 0 := by
      linear_combination -h
    have h2 : a.real.dot a.real * (2 * a.real.dot a.real + (R.val * R.val - r.val * r.val)) = 0 := by
      linear_combination -k / 8
    have e1 := (mul_eq_zero.1 h1).resolve_left ha
    have e2 := (mul_eq_zero.1 h2).resolve_left ha
    linarith
  · exact Surf.varies_of_values hf hf.2.1 mem h

/-- The polynomial of a quadric of revolution whose axis is not zero varies. -/
theorem Surf.varies_quad {c a : P3} {p q s : Surd} (hf : (Surf.quad c a p q s).Fit) (ha : a.real.dot a.real ≠ 0) :
    (Surf.quad c a p q s).varies = true := by
  have haf : a.Fit := hf.2.1
  have val : ∀ t : ℝ, (Surf.quad c a p q s).poly (c.real + a.real.smul t) = -(s.val * (t * t)) - q.val * t - p.val :=
    fun t => by
      rw [poly_quad haf, add_sub_real, smul_dot_smul, dot_smul_real]
      have e : 1 / a.real.dot a.real * (t * a.real.dot a.real) = t := by field_simp
      rw [e]
      ring
  have mem : a ∈ (Surf.quad c a p q s).frame.2 ++ [vec 1 0 0, vec 0 1 0, vec 0 0 1] :=
    List.mem_append_left _ (List.mem_singleton_self a)
  by_cases h1 : (Surf.quad c a p q s).poly (c.real + a.real.smul 0) = (Surf.quad c a p q s).poly (c.real + a.real.smul
      1)
  swap
  · exact Surf.varies_of_values hf haf mem h1
  by_cases h2 : (Surf.quad c a p q s).poly (c.real + a.real.smul 0) = (Surf.quad c a p q s).poly (c.real + a.real.smul
      2)
  swap
  · exact Surf.varies_of_values hf haf mem h2
  -- Along the axis the polynomial is constant, so the quadric is a circular cylinder, and it varies across the axis.
  rw [val, val] at h1 h2
  have s0 : s.val = 0 := by linarith
  have q0 : q.val = 0 := by linarith
  have key : ∀ e : P3, e.Fit → e ∈ [vec 1 0 0, vec 0 1 0, vec 0 0 1] →
      e.real.dot e.real - 1 / a.real.dot a.real * (a.real.dot e.real * a.real.dot e.real) ≠ 0 →
      (Surf.quad c a p q s).varies = true := by
    intro e he me h
    refine Surf.varies_of_values hf he (List.mem_append_right _ me) (s := 0) (t := 1) fun k => h ?_
    change (Surf.quad c a p q s).poly (c.real + e.real.smul 0) = (Surf.quad c a p q s).poly (c.real + e.real.smul 1)
        at k
    rw [poly_quad haf, poly_quad haf, add_sub_real, add_sub_real, smul_dot_smul, smul_dot_smul, dot_smul_real,
        dot_smul_real,
      s0, q0] at k
    have e1 : 1 / a.real.dot a.real * (a.real.dot e.real * a.real.dot e.real) =
        a.real.dot a.real * (1 / a.real.dot a.real * a.real.dot e.real * (1 / a.real.dot a.real * a.real.dot e.real))
            := by
      field_simp
    rw [e1]
    linarith
  rcases off_axis ha with h | h
  · exact key _ fit_ex (by simp) (by rwa [real_ex])
  · exact key _ fit_ey (by simp) (by rwa [real_ey])

/-- The coordinates along `v` and `w` of a multiple of `v`, when the two are not parallel. -/
theorem flat_smul_left {v w : P3} (hv : v.Fit) (hw : w.Fit) (h : (v.real.cross w.real).dot (v.real.cross w.real) ≠ 0)
    (t : ℝ) : Surf.flat v w (v.real.smul t) = (t, 0) := by
  have e1 : (w.real.cross (v.real.cross w.real)).dot (v.real.smul t) =
      t * (v.real.cross w.real).dot (v.real.cross w.real) := by
    simp only [V3.dot, V3.cross, smul_x, smul_y, smul_z]; ring
  have e2 : ((v.real.cross w.real).cross v.real).dot (v.real.smul t) = 0 := by
    simp only [V3.dot, V3.cross, smul_x, smul_y, smul_z]; ring
  rw [flat_eq hv hw, e1, e2, zero_div, mul_div_assoc, div_self h, mul_one]

/-- The coordinates in the basis `u`, `v`, `w` of a multiple of `u`. -/
theorem shares_smul_left {u v w : P3} (hu : u.Fit) (hv : v.Fit) (hw : w.Fit) (h : u.real.dot (v.real.cross w.real) ≠ 0)
    (t : ℝ) : Surf.shares u v w (u.real.smul t) = (t, 0, 0) := by
  have e1 : (v.real.cross w.real).dot (u.real.smul t) = t * u.real.dot (v.real.cross w.real) := by
    simp only [V3.dot, V3.cross, smul_x, smul_y, smul_z]; ring
  have e2 : (w.real.cross u.real).dot (u.real.smul t) = 0 := by
    simp only [V3.dot, V3.cross, smul_x, smul_y, smul_z]; ring
  have e3 : (u.real.cross v.real).dot (u.real.smul t) = 0 := by
    simp only [V3.dot, V3.cross, smul_x, smul_y, smul_z]; ring
  rw [shares_eq hu hv hw, e1, e2, e3, zero_div, mul_div_assoc, div_self h, mul_one]

/-- The coordinates in the basis `u`, `v`, `w` of a multiple of `w`. -/
theorem shares_smul_right {u v w : P3} (hu : u.Fit) (hv : v.Fit) (hw : w.Fit)
    (h : u.real.dot (v.real.cross w.real) ≠ 0) (t : ℝ) : Surf.shares u v w (w.real.smul t) = (0, 0, t) := by
  have e1 : (v.real.cross w.real).dot (w.real.smul t) = 0 := by
    simp only [V3.dot, V3.cross, smul_x, smul_y, smul_z]; ring
  have e2 : (w.real.cross u.real).dot (w.real.smul t) = 0 := by
    simp only [V3.dot, V3.cross, smul_x, smul_y, smul_z]; ring
  have e3 : (u.real.cross v.real).dot (w.real.smul t) = t * u.real.dot (v.real.cross w.real) := by
    simp only [V3.dot, V3.cross, smul_x, smul_y, smul_z]; ring
  rw [shares_eq hu hv hw, e1, e2, e3, zero_div, mul_div_assoc, div_self h, mul_one]

/-- The polynomial of an elliptic cylinder whose two vectors are not parallel varies. -/
theorem Surf.varies_tube {c u w : P3} (hf : (Surf.tube c u w).Fit)
    (h : (u.real.cross w.real).dot (u.real.cross w.real) ≠ 0) : (Surf.tube c u w).varies = true := by
  have form : ∀ y : V3 ℝ, (Surf.tube c u w).poly y = (Surf.flat u w (y - c.real)).1 * (Surf.flat u w (y - c.real)).1 +
      (Surf.flat u w (y - c.real)).2 * (Surf.flat u w (y - c.real)).2 - (1 : Surd).val := fun _ => rfl
  refine Surf.varies_of_values hf hf.2.1 (List.mem_append_left _ (List.mem_cons_self ..)) (s := 0) (t := 1) fun k => ?_
  change (Surf.tube c u w).poly (c.real + u.real.smul 0) = (Surf.tube c u w).poly (c.real + u.real.smul 1) at k
  rw [form, form, add_sub_real, add_sub_real, flat_smul_left hf.2.1 hf.2.2 h, flat_smul_left hf.2.1 hf.2.2 h] at k
  norm_num at k
  linarith

/-- The polynomial of a parabolic cylinder whose two vectors are not parallel varies. -/
theorem Surf.varies_trough {c u w : P3} (hf : (Surf.trough c u w).Fit)
    (h : (u.real.cross w.real).dot (u.real.cross w.real) ≠ 0) : (Surf.trough c u w).varies = true := by
  have form : ∀ y : V3 ℝ, (Surf.trough c u w).poly y =
      (Surf.flat u w (y - c.real)).1 * (Surf.flat u w (y - c.real)).1 - (Surf.flat u w (y - c.real)).2 := fun _ => rfl
  refine Surf.varies_of_values hf hf.2.1 (List.mem_append_left _ (List.mem_cons_self ..)) (s := 0) (t := 1) fun k => ?_
  change (Surf.trough c u w).poly (c.real + u.real.smul 0) = (Surf.trough c u w).poly (c.real + u.real.smul 1) at k
  rw [form, form, add_sub_real, add_sub_real, flat_smul_left hf.2.1 hf.2.2 h, flat_smul_left hf.2.1 hf.2.2 h] at k
  norm_num at k

/-- The polynomial of a cubic cylinder whose two vectors are not parallel varies. -/
theorem Surf.varies_wall {c v w : P3} {b : Surd} (hf : (Surf.wall c v w b).Fit)
    (h : (v.real.cross w.real).dot (v.real.cross w.real) ≠ 0) : (Surf.wall c v w b).varies = true := by
  have val : ∀ t : ℝ, (Surf.wall c v w b).poly (c.real + v.real.smul t) = -(t * ((t + b.val) * (t + b.val))) :=
    fun t => by
      have form : (Surf.wall c v w b).poly (c.real + v.real.smul t) =
          (Surf.flat v w (c.real + v.real.smul t - c.real)).2 * (Surf.flat v w (c.real + v.real.smul t - c.real)).2 -
            (Surf.flat v w (c.real + v.real.smul t - c.real)).1 *
              (((Surf.flat v w (c.real + v.real.smul t - c.real)).1 + b.val) *
                ((Surf.flat v w (c.real + v.real.smul t - c.real)).1 + b.val)) := rfl
      rw [form, add_sub_real, flat_smul_left hf.2.1 hf.2.2.1 h]
      ring
  have mem : v ∈ (Surf.wall c v w b).frame.2 ++ [vec 1 0 0, vec 0 1 0, vec 0 0 1] :=
    List.mem_append_left _ (List.mem_cons_self ..)
  by_cases h1 : (Surf.wall c v w b).poly (c.real + v.real.smul 0) = (Surf.wall c v w b).poly (c.real + v.real.smul 1)
  · refine Surf.varies_of_values hf hf.2.1 mem (s := 0) (t := 2) fun h2 => ?_
    change (Surf.wall c v w b).poly (c.real + v.real.smul 0) = (Surf.wall c v w b).poly (c.real + v.real.smul 2) at h2
    rw [val, val] at h1 h2
    have b1 : 1 + b.val = 0 := by
      have z : (1 + b.val) * (1 + b.val) = 0 := by linarith
      exact mul_self_eq_zero.1 z
    have b2 : 2 + b.val = 0 := by
      have z : (2 + b.val) * (2 + b.val) = 0 := by linarith
      exact mul_self_eq_zero.1 z
    linarith
  · exact Surf.varies_of_values hf hf.2.1 mem h1

/-- The polynomial of an oblique cone whose three vectors are not coplanar varies. -/
theorem Surf.varies_horn {c u w m : P3} (hf : (Surf.horn c u w m).Fit) (h : u.real.dot (w.real.cross m.real) ≠ 0) :
    (Surf.horn c u w m).varies = true := by
  have form : ∀ y : V3 ℝ, (Surf.horn c u w m).poly y =
      (Surf.shares u w m (y - c.real)).1 * (Surf.shares u w m (y - c.real)).1 +
      (Surf.shares u w m (y - c.real)).2.1 * (Surf.shares u w m (y - c.real)).2.1 -
      (Surf.shares u w m (y - c.real)).2.2 * (Surf.shares u w m (y - c.real)).2.2 := fun _ => rfl
  refine Surf.varies_of_values hf hf.2.1 (List.mem_append_left _ (List.mem_cons_self ..)) (s := 0) (t := 1) fun k => ?_
  change (Surf.horn c u w m).poly (c.real + u.real.smul 0) = (Surf.horn c u w m).poly (c.real + u.real.smul 1) at k
  rw [form, form, add_sub_real, add_sub_real, shares_smul_left hf.2.1 hf.2.2.1 hf.2.2.2 h,
    shares_smul_left hf.2.1 hf.2.2.1 hf.2.2.2 h] at k
  norm_num at k

/-- The polynomial of a saddle whose three vectors are not coplanar varies. -/
theorem Surf.varies_saddle {c u v w : P3} (hf : (Surf.saddle c u v w).Fit)
    (h : u.real.dot (v.real.cross w.real) ≠ 0) : (Surf.saddle c u v w).varies = true := by
  have form : ∀ y : V3 ℝ, (Surf.saddle c u v w).poly y = (Surf.shares u v w (y - c.real)).2.2 -
      (Surf.shares u v w (y - c.real)).1 * (Surf.shares u v w (y - c.real)).2.1 := fun _ => rfl
  refine Surf.varies_of_values hf hf.2.2.2 (List.mem_append_left _ (by simp [Surf.frame])) (s := 0) (t := 1)
    fun k => ?_
  change (Surf.saddle c u v w).poly (c.real + w.real.smul 0) = (Surf.saddle c u v w).poly (c.real + w.real.smul 1) at k
  rw [form, form, add_sub_real, add_sub_real, shares_smul_right hf.2.1 hf.2.2.1 hf.2.2.2 h,
    shares_smul_right hf.2.1 hf.2.2.1 hf.2.2.2 h] at k
  norm_num at k

/-- The polynomial of an ellipsoid whose first vector is not zero varies. -/
theorem Surf.varies_egg {c u v w : P3} (hf : (Surf.egg c u v w).Fit) (hu : u.real.dot u.real ≠ 0) :
    (Surf.egg c u v w).varies = true := by
  have form : ∀ y : V3 ℝ, (Surf.egg c u v w).poly y =
      1 / u.real.dot u.real * u.real.dot (y - c.real) * (1 / u.real.dot u.real * u.real.dot (y - c.real)) +
      (1 / v.dot v).val * v.real.dot (y - c.real) * ((1 / v.dot v).val * v.real.dot (y - c.real)) +
      (1 / w.dot w).val * w.real.dot (y - c.real) * ((1 / w.dot w).val * w.real.dot (y - c.real)) -
      (1 : Surd).val := fun y => by
    rw [← real_dot hf.2.1 hf.2.1, ← val_inv (fit_dot hf.2.1 hf.2.1)]
    rfl
  refine Surf.varies_of_values hf hf.2.1 (List.mem_append_left _ (List.mem_cons_self ..)) (s := 0) (t := 1) fun k => ?_
  change (Surf.egg c u v w).poly (c.real + u.real.smul 0) = (Surf.egg c u v w).poly (c.real + u.real.smul 1) at k
  rw [form, form, add_sub_real, add_sub_real, dot_smul_real, dot_smul_real, dot_smul_real, dot_smul_real,
      dot_smul_real, dot_smul_real] at k
  have e : 1 / u.real.dot u.real * (1 * u.real.dot u.real) = 1 := by field_simp
  rw [e] at k
  nlinarith [mul_self_nonneg ((1 / v.dot v).val * (1 * v.real.dot u.real)),
    mul_self_nonneg ((1 / w.dot w).val * (1 * w.real.dot u.real))]

/-- The first of three vectors that are not coplanar is not zero. -/
theorem dot_self_ne_zero_of_triple {u v w : V3 ℝ} (h : u.dot (v.cross w) ≠ 0) : u.dot u ≠ 0 := fun e => by
  obtain ⟨x, y, z⟩ := eq_zero_of_dot_self e
  refine h ?_
  simp only [V3.dot, x, y, z, zero_mul, add_zero]

/-- A quadratic is positive somewhere just when its leading coefficient or its discriminant is positive, or it is a
positive constant. -/
theorem exists_quadratic_pos (p q s : ℝ) :
    (∃ h : ℝ, 0 < p + q * h + s * h ^ 2) ↔ (0 < s ∨ 0 < q * q - 4 * p * s) ∨ s = 0 ∧ 0 < p := by
  have up : 0 < s → ∃ h : ℝ, 0 < p + q * h + s * h ^ 2 := fun s0 => by
    obtain ⟨h, hh⟩ : ∃ h : ℝ, h = 1 + |p| / s := ⟨_, rfl⟩
    have h1 : 1 ≤ h := by rw [hh]; linarith [div_nonneg (abs_nonneg p) s0.le]
    have sh : s * h = s + |p| := by rw [hh]; field_simp
    have big : 0 < p + s * h ^ 2 := by nlinarith [neg_abs_le p, mul_nonneg s0.le (sub_nonneg.2 h1)]
    by_contra n
    have a := not_lt.1 (not_exists.1 n h)
    have b := not_lt.1 (not_exists.1 n (-h))
    nlinarith
  constructor
  · rintro ⟨h, hh⟩
    by_contra n
    obtain ⟨n1, n2⟩ := not_or.1 n
    obtain ⟨s0, d0⟩ := not_or.1 n1
    rcases (not_lt.1 s0).eq_or_lt with z | z
    · rw [z] at hh d0
      have q0 : q = 0 := by nlinarith [mul_self_nonneg q]
      rw [q0] at hh
      exact n2 ⟨z, by linarith⟩
    · nlinarith [mul_self_nonneg (2 * s * h + q)]
  · rintro ((s0 | d0) | ⟨s0, p0⟩)
    · exact up s0
    · rcases lt_trichotomy s 0 with z | z | z
      · refine ⟨-q / (2 * s), ?_⟩
        have s' : s ≠ 0 := z.ne
        have e : p + q * (-q / (2 * s)) + s * (-q / (2 * s)) ^ 2 = (q * q - 4 * p * s) / (-(4 * s)) := by
          field_simp
          ring
        rw [e]
        exact div_pos d0 (by linarith)
      · rw [z] at d0 ⊢
        have q0 : q ≠ 0 := fun e => by rw [e] at d0; norm_num at d0
        refine ⟨(1 - p) / q, ?_⟩
        have e : p + q * ((1 - p) / q) + 0 * ((1 - p) / q) ^ 2 = 1 := by
          field_simp
          ring
        rw [e]
        exact one_pos
      · exact up z
    · exact ⟨0, by rw [s0]; simpa using p0⟩

/-! ### The kernel's test of a surface -/

/-- Three vectors that are not zero and are mutually perpendicular have a triple product that is not zero. -/
theorem triple_ne_zero_of_perp {u v w : V3 ℝ} (hu : u.dot u ≠ 0) (hv : v.dot v ≠ 0) (hw : w.dot w ≠ 0)
    (uv : u.dot v = 0) (uw : u.dot w = 0) (vw : v.dot w = 0) : u.dot (v.cross w) ≠ 0 := by
  intro h
  have e : u.dot (v.cross w) * u.dot (v.cross w) = u.dot u * v.dot v * w.dot w + 2 * u.dot v * v.dot w * u.dot w -
      u.dot u * (v.dot w * v.dot w) - v.dot v * (u.dot w * u.dot w) - w.dot w * (u.dot v * u.dot v) := by
    simp only [V3.dot, V3.cross]
    ring
  rw [h, uv, uw, vw] at e
  exact mul_ne_zero (mul_ne_zero hu hv) hw (by linarith)

/-- The vectors of a proper ellipsoid are linearly independent. -/
theorem Surf.linearIndependent_of_proper_egg {c u v w : P3} (h : (Surf.egg c u v w).Proper) :
    LinearIndependent ℝ ![u.toSpace, v.toSpace, w.toSpace] := by
  obtain ⟨u0, v0, w0, uv, uw, vw⟩ := h
  rw [inner_toSpace, coords_toSpace] at uv uw vw
  exact (linearIndependent_triple_iff u v w).2 (triple_ne_zero_of_perp ((toSpace_ne_zero_iff u).1 u0)
    ((toSpace_ne_zero_iff v).1 v0) ((toSpace_ne_zero_iff w).1 w0) uv uw vw)

/-- The kernel's test of an ellipsoid asks that its three vectors are linearly independent and mutually
perpendicular. -/
theorem Surf.proper_egg_iff {c u v w : P3} (hf : (Surf.egg c u v w).Fit) :
    (Surf.egg c u v w).proper = true ↔ LinearIndependent ℝ ![u.toSpace, v.toSpace, w.toSpace] ∧
      inner ℝ u.toSpace v.toSpace = 0 ∧ inner ℝ v.toSpace w.toSpace = 0 ∧ inner ℝ w.toSpace u.toSpace = 0 := by
  obtain ⟨-, hu, hv, hw⟩ := id hf
  simp only [Surf.proper, Bool.and_eq_true, Bool.not_eq_true',
    isZero_eq_false (fit_dot hu (fit_cross hv hw)), real_dot hu (fit_cross hv hw), real_cross hv hw,
    Surd.isZero_spec (fit_dot hu hv), Surd.isZero_spec (fit_dot hv hw), Surd.isZero_spec (fit_dot hw hu),
    real_dot hu hv, real_dot hv hw, real_dot hw hu, linearIndependent_triple_iff, inner_toSpace, coords_toSpace]
  exact ⟨fun h => ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2⟩,
    fun h => ⟨⟨⟨⟨h.1, h.2.1⟩, h.2.2.1⟩, h.2.2.2⟩, Surf.varies_egg hf (dot_self_ne_zero_of_triple h.1)⟩⟩

/-- The kernel's test of a surface of a kind in `Surf.Tested` holds just when the surface is proper. -/
theorem Surf.proper_iff {f : Surf} (hf : f.Fit) (hs : f.Tested) : f.proper = true ↔ f.Proper := by
  cases f with
  | plane n d =>
    simp only [Surf.proper, Bool.true_and, Surf.Proper]
    rw [Surf.varies_plane hf, toSpace_ne_zero_iff]
  | sphere c r2 =>
    simp only [Surf.proper, Bool.and_eq_true, Surf.Proper, Surd.decide_sign_pos hf.2, Surf.varies_sphere hf, and_true]
  | cyl c a r2 =>
    simp only [Surf.proper, Bool.and_eq_true, Bool.not_eq_true', Surf.Proper, Surd.decide_sign_pos hf.2.2,
      isZero3_eq_false hf.2.1, toSpace_ne_zero_iff]
    exact ⟨fun h => h.1, fun h => ⟨h, Surf.varies_cyl hf h.1⟩⟩
  | cone c a k2 =>
    simp only [Surf.proper, Bool.and_eq_true, Bool.not_eq_true', Surf.Proper, Surd.decide_sign_pos hf.2.2,
      isZero3_eq_false hf.2.1, toSpace_ne_zero_iff]
    exact ⟨fun h => h.1, fun h => ⟨h, Surf.varies_cone hf h.1 h.2.ne'⟩⟩
  | torus c a R r =>
    obtain ⟨-, ha, hR, hr⟩ := id hf
    simp only [Surf.proper, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Surf.Proper,
      Surd.decide_sign_pos hr, Surd.decide_sign_pos hR, Surd.decide_sign_pos (Surd.add_fit hr hR).1, Surd.val_add,
      isZero3_eq_false ha, isZero_eq_false hR, toSpace_ne_zero_iff]
    constructor
    · rintro ⟨⟨⟨⟨a0, R0⟩, r0⟩, o⟩, -⟩
      refine ⟨a0, r0, o.elim .inl fun l => ?_⟩
      rcases lt_or_gt_of_ne R0 with n | n
      · exact .inr ⟨n, by linarith⟩
      · exact .inl n
    · rintro ⟨a0, r0, o⟩
      exact ⟨⟨⟨⟨a0, o.elim (fun l => l.ne') fun l => l.1.ne⟩, r0⟩, o.elim .inl fun l => .inr (by linarith [l.2])⟩,
        Surf.varies_torus hf a0⟩
  | quad c a p q s =>
    obtain ⟨-, ha, hp, hq, hs⟩ := id hf
    have four : (4 * p * s).val = 4 * p.val * s.val := by
      have f : (4 : Surd).val = 4 := (Surd.val_ofRat 4).trans (by norm_num)
      have real : (4 : Surd).Real := Surd.real_ofRat 4
      rw [Surd.val_mul (Surd.real_mul real hp.real) hs.real, Surd.val_mul real hp.real, f]
    have fd : (q * q - 4 * p * s).Fit :=
      (Surd.sub_fit (Surd.mul_fit hq hq).1 (Surd.mul_fit (Surd.mul_fit (Surd.fit_ofRat 4) hp).1 hs).1).1
    have vd : (q * q - 4 * p * s).val = q.val * q.val - 4 * p.val * s.val := by
      rw [Surd.val_sub, Surd.val_mul hq.real hq.real, four]
    simp only [Surf.proper, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Surf.Proper,
      Surd.decide_sign_pos hs, Surd.decide_sign_pos fd, Surd.decide_sign_pos hp, vd, isZero3_eq_false ha,
      Surd.isZero_spec hs, toSpace_ne_zero_iff, ← exists_quadratic_pos]
    exact ⟨fun h => h.1, fun h => ⟨h, Surf.varies_quad hf h.1⟩⟩
  | tube c u w =>
    simp only [Surf.proper, Bool.and_eq_true, Bool.not_eq_true', Surf.Proper,
      isZero3_eq_false (fit_cross hf.2.1 hf.2.2), real_cross hf.2.1 hf.2.2, linearIndependent_pair_iff]
    exact ⟨fun h => h.1, fun h => ⟨h, Surf.varies_tube hf h⟩⟩
  | trough c u w =>
    simp only [Surf.proper, Bool.and_eq_true, Bool.not_eq_true', Surf.Proper,
      isZero3_eq_false (fit_cross hf.2.1 hf.2.2), real_cross hf.2.1 hf.2.2, linearIndependent_pair_iff]
    exact ⟨fun h => h.1, fun h => ⟨h, Surf.varies_trough hf h⟩⟩
  | wall c v w b =>
    simp only [Surf.proper, Bool.and_eq_true, Bool.not_eq_true', Surf.Proper,
      isZero3_eq_false (fit_cross hf.2.1 hf.2.2.1), real_cross hf.2.1 hf.2.2.1, linearIndependent_pair_iff]
    exact ⟨fun h => h.1, fun h => ⟨h, Surf.varies_wall hf h⟩⟩
  | horn c u w m =>
    obtain ⟨-, hu, hw, hm⟩ := id hf
    simp only [Surf.proper, Bool.and_eq_true, Bool.not_eq_true', Surf.Proper,
      isZero_eq_false (fit_dot hu (fit_cross hw hm)), real_dot hu (fit_cross hw hm), real_cross hw hm,
      linearIndependent_triple_iff]
    exact ⟨fun h => h.1, fun h => ⟨h, Surf.varies_horn hf h⟩⟩
  | saddle c u v w =>
    obtain ⟨-, hu, hv, hw⟩ := id hf
    simp only [Surf.proper, Bool.and_eq_true, Bool.not_eq_true', Surf.Proper,
      isZero_eq_false (fit_dot hu (fit_cross hv hw)), real_dot hu (fit_cross hv hw), real_cross hv hw,
      linearIndependent_triple_iff]
    exact ⟨fun h => h.1, fun h => ⟨h, Surf.varies_saddle hf h⟩⟩
  | egg c u v w =>
    rw [Surf.proper_egg_iff hf]
    constructor
    · rintro ⟨h, uv, vw, wu⟩
      refine ⟨by simpa using h.ne_zero 0, by simpa using h.ne_zero 1, by simpa using h.ne_zero 2, uv, ?_, vw⟩
      rwa [real_inner_comm]
    · intro h
      have li := Surf.linearIndependent_of_proper_egg h
      obtain ⟨-, -, -, uv, uw, vw⟩ := h
      exact ⟨li, uv, vw, by rwa [real_inner_comm]⟩
  | husk | plate | eave | bead | spun | lathe => exact hs.elim

/-- A proper surface whose numbers are fit passes the kernel's test. -/
theorem Surf.Proper.proper_eq_true {f : Surf} (h : f.Proper) (hf : f.Fit) : f.proper = true := by
  cases f with
  | husk | plate | eave | bead | spun | lathe => exact h.elim
  | plane | sphere | cyl | cone | torus | quad | tube | trough | wall | horn | egg | saddle =>
    exact (Surf.proper_iff hf trivial).2 h

namespace Spec

/-- For a surface of a tested kind, the kernel's test of its numbers is `Surf.Proper` (`Spec.properTest`). -/
theorem properTest_holds : properTest := fun _ hf hs => Surf.proper_iff hf hs

/-- A surface of a tested kind, in a recipe that the kernel accepts, is proper (`Spec.acceptedProper`). -/
theorem acceptedProper_holds : acceptedProper := fun s hs h f m k =>
  (Surf.proper_iff (s.fit_of_mem hs m) k).1 (accepted_holds s h f m)

/-- Proper surfaces are tame, kind by kind. -/
theorem tame_holds : tame := by
  intro f hf hp
  cases f with
  | plane n d => exact Surf.tame_plane d hp
  | sphere c r2 => exact Surf.tame_sphere c r2
  | cyl c a r2 => exact Surf.tame_cyl hf hp.2.ne'
  | cone c a k2 => exact Surf.tame_cone hf ((toSpace_ne_zero_iff a).1 hp.1) hp.2.ne'
  | torus c a R r => exact Surf.tame_torus hf ((toSpace_ne_zero_iff a).1 hp.1)
  | quad c a p q s => exact Surf.tame_quad hf ((toSpace_ne_zero_iff a).1 hp.1) (hp.2.imp fun _ h => h.ne')
  | tube c u w => exact Surf.tame_tube hf
  | trough c u w => exact Surf.tame_trough hf ((linearIndependent_pair_iff u w).1 hp)
  | wall c v w b => exact Surf.tame_wall hf ((linearIndependent_pair_iff v w).1 hp)
  | horn c u w m => exact Surf.tame_horn hf ((linearIndependent_triple_iff u w m).1 hp)
  | egg c u v w => exact Surf.tame_egg hf
  | saddle c u v w => exact Surf.tame_saddle hf ((linearIndependent_triple_iff u v w).1 hp)
  | husk | plate | eave | bead | spun | lathe => exact hp.elim

end Spec

/-- A fit recipe whose surfaces are proper is tame. -/
theorem Solid.Proper.tame {s : Solid} (h : s.Proper) (hs : s.Fit) : s.Tame := fun f m =>
  Spec.tame_holds f (s.fit_of_mem hs m) (h f m)

/-- A fit recipe that the kernel accepts, with surfaces only of the kinds in `Surf.Tested`, is proper. -/
theorem Solid.proper_of_accepted {s : Solid} (hs : s.Fit) (h : s.no = none) (k : ∀ f ∈ s.surfsOf, f.Tested) :
    s.Proper := fun f m => Spec.acceptedProper_holds s hs h f m (k f m)

/-! ### Where the kernel's test and the condition differ -/

/-- The ellipsoid with semi-axes 1, 1 and 2, as an offset ellipsoid with no offset. -/
def Surf.bareHusk : Surf := .husk (vec 0 0 0) (vec 1 0 0) (vec 0 1 0) (vec 0 0 2) true 0

/-- The kernel's test passes a surface that is not proper: an offset ellipsoid with no offset. It is not tame
(`Surf.not_tame_bareHusk`), so no condition under which `Spec.tame` holds could count it as proper. -/
theorem Surf.exists_proper_not_proper : ∃ f : Surf, f.Fit ∧ f.proper = true ∧ ¬ f.Proper :=
  ⟨Surf.bareHusk, by repeat' first | exact Surd.fit_ofRat _ | refine ⟨?_, ?_⟩, by decide +kernel, id⟩

private abbrev huskK : Surd := (1 * 1 + 0 * 0 + 0 * 0) / (0 * 0 + 0 * 0 + 2 * 2)

/-- The side of a point of the third axis from the ellipsoid `Surf.bareHusk`, in the numbers of the point. -/
theorem Surf.bareHusk_sideAt (t : ℝ) : Surf.bareHusk.sideAt ⟨0, 0, t⟩ =
    Surf.huskSide false
      (SignType.sign ((t ^ 2 / 4 - 1 / 2) ^ 2 * (3 / 16 - t ^ 2 / 16) ^ 2 + 4 * (3 / 16 - t ^ 2 / 16) ^ 3))
      (SignType.sign (t ^ 2 / 4 - 1)) (SignType.sign (t ^ 2 / 4 - 1 / 2)) (SignType.sign (3 / 16 - t ^ 2 / 16))
      (SignType.sign (0 : ℝ)) := by
  have q : ∀ {a : Surd} {r : ℚ}, a = Surd.ofRat r → a.val = r := fun h => h ▸ Surd.val_ofRat _
  have v0 : Surd.val 0 = 0 := (q (r := 0) (by decide +kernel)).trans (by norm_num)
  have v1 : Surd.val 1 = 1 := (q (r := 1) (by decide +kernel)).trans (by norm_num)
  have v2 : Surd.val 2 = 2 := (q (r := 2) (by decide +kernel)).trans (by norm_num)
  have v4 : Surd.val 4 = 4 := (q (r := 4) (by decide +kernel)).trans (by norm_num)
  have v18 : Surd.val 18 = 18 := (q (r := 18) (by decide +kernel)).trans (by norm_num)
  have v27 : Surd.val 27 = 27 := (q (r := 27) (by decide +kernel)).trans (by norm_num)
  have e00 : ((0 : Surd) * 0).val = 0 := (q (r := 0) (by decide +kernel)).trans (by norm_num)
  have e1 : ((1 : Surd) / (1 * 1 + 0 * 0 + 0 * 0)).val = 1 := (q (r := 1) (by decide +kernel)).trans (by norm_num)
  have e2 : ((1 : Surd) / (0 * 0 + 1 * 1 + 0 * 0)).val = 1 := (q (r := 1) (by decide +kernel)).trans (by norm_num)
  have e3 : ((1 : Surd) / (0 * 0 + 0 * 0 + 2 * 2)).val = 1 / 4 :=
    (q (r := 1 / 4) (by decide +kernel)).trans (by norm_num)
  have k1 : huskK.val = 1 / 4 := (q (r := 1 / 4) (by decide +kernel)).trans (by norm_num)
  have k2 : (2 * huskK - 1).val = -1 / 2 := (q (r := -1 / 2) (by decide +kernel)).trans (by norm_num)
  have k3 : (1 - 2 * huskK).val = 1 / 2 := (q (r := 1 / 2) (by decide +kernel)).trans (by norm_num)
  have k4 : (1 - huskK).val = 3 / 4 := (q (r := 3 / 4) (by decide +kernel)).trans (by norm_num)
  have k5 : (huskK * (huskK - 1)).val = -3 / 16 := (q (r := -3 / 16) (by decide +kernel)).trans (by norm_num)
  simp only [Surf.bareHusk, Surf.sideAt, Surf.husked, Surf.parallel, V3.dot, V3.of, vec, Arith.of, sub_x, sub_y,
    sub_z, ite_true, v0, v1, v2, v4, v18, v27, e00, e1, e2, e3, k1, k2, k3, k4, k5, lt_irrefl, decide_false]
  congr 1 <;> (congr 1; ring)

/-- The ellipsoid `Surf.bareHusk`, which the kernel's test passes, is not tame. The point `(0, 0, 2)` of the ellipsoid
is strictly inside it, and no point `(0, 0, t)` with `2 < t` is: the points strictly inside are not an open set. -/
theorem Surf.not_tame_bareHusk : ¬ Surf.bareHusk.Tame := by
  intro h
  have inside : ∀ v c2 c1 c0 : SignType, Surf.huskSide false v 0 c2 c1 c0 = -1 := by decide
  have outside : ∀ v c1 c0 : SignType, 0 ≤ v → ¬ Surf.huskSide false v 1 1 c1 c0 < 0 := by decide
  let g : ℝ → Space := fun t => t • EuclideanSpace.single 2 1
  have hg : ∀ t, coords (g t) = ⟨0, 0, t⟩ := fun t => by simp [coords, g]
  have o : IsOpen {t : ℝ | Surf.bareHusk.sideAt ⟨0, 0, t⟩ < 0} := by
    have := h.isOpen_inside.preimage (f := g) (by fun_prop)
    simpa only [preimage_ofPred_eq, hg] using this
  have m : (2 : ℝ) ∈ {t : ℝ | Surf.bareHusk.sideAt ⟨0, 0, t⟩ < 0} := by
    rw [mem_ofPred_eq, Surf.bareHusk_sideAt, show SignType.sign ((2 : ℝ) ^ 2 / 4 - 1) = 0 by norm_num, inside]
    decide
  obtain ⟨l, u, ⟨hl, hu⟩, k⟩ := mem_nhds_iff_exists_Ioo_subset.1 (o.mem_nhds m)
  have n : (2 + u) / 2 ∈ {t : ℝ | Surf.bareHusk.sideAt ⟨0, 0, t⟩ < 0} := k ⟨by linarith, by linarith⟩
  have t2 : 2 < (2 + u) / 2 := by linarith
  generalize (2 + u) / 2 = t at n t2
  rw [mem_ofPred_eq, Surf.bareHusk_sideAt, sign_pos (by nlinarith : 0 < t ^ 2 / 4 - 1),
    sign_pos (by nlinarith : 0 < t ^ 2 / 4 - 1 / 2)] at n
  refine outside _ _ _ (sign_nonneg_iff.2 ?_) n
  have e : (t ^ 2 / 4 - 1 / 2) ^ 2 * (3 / 16 - t ^ 2 / 16) ^ 2 + 4 * (3 / 16 - t ^ 2 / 16) ^ 3 =
      (3 / 16 - t ^ 2 / 16) ^ 2 * (t ^ 2 / 4 - 1) ^ 2 := by ring
  rw [e]
  positivity

/-! ### An ellipsoid that the kernel's test refuses -/

/-- An ellipsoid whose three vectors are linearly independent and not perpendicular. -/
def Surf.skewEgg : Surf := .egg (vec 0 0 0) (vec 1 0 0) (vec 1 1 0) (vec 0 1 1)

/-- The kernel's test refuses an ellipsoid whose vectors are linearly independent and not perpendicular, and it is not
proper. The kernel measures an ellipsoid as one whose semi-axes are its three vectors, which they are only where they
are perpendicular: see `Refuted.skewEgg_volume_ge` for the volume of this one. -/
theorem Surf.skewEgg_refused : Surf.skewEgg.Fit ∧ Surf.skewEgg.proper = false ∧ ¬ Surf.skewEgg.Proper := by
  refine ⟨by repeat' first | exact Surd.fit_ofRat _ | refine ⟨?_, ?_⟩, by decide +kernel, fun h => ?_⟩
  have k := h.2.2.2.1
  have v0 : Surd.val 0 = 0 := (Surd.val_ofRat ((0 : ℕ) : ℚ)).trans (by norm_num)
  have v1 : Surd.val 1 = 1 := (Surd.val_ofRat ((1 : ℕ) : ℚ)).trans (by norm_num)
  simp only [inner_toSpace, coords_toSpace, V3.dot, V3.real, vec, v0, v1] at k
  norm_num at k

end LeanKernel
