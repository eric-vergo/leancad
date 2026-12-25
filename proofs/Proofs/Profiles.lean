import Proofs.Boxes
import Proofs.OutlineParts
import Proofs.Points

/-!
# Extruded and revolved outlines

In this file we prove what `Solid.extrude` and `Solid.revolve` give for each closed outline of points that they accept.
The regularized point set of the first is the points over the region that the outline encloses, between the two heights.
That of the second is the points whose distance from the axis, with their height, is in that region.

The region is the union of the convex parts that the kernel makes of the outline (`outline_parts`). The kernel's recipe
of a part holds the points strictly inside it and no point outside it. An extruded part holds its boundary as well, and
a revolved part lacks some of its boundary: the kernel takes the outside of a cone or a cylinder there, which leaves
out the surface itself.

## Main statements

* `LeanKernel.Spec.extrude_holds`, `LeanKernel.Spec.revolve_holds`: the regularized point set of an outline, extruded
  or turned.
* `LeanKernel.Spec.extrudeSimple_holds`, `LeanKernel.Spec.revolveSimple_holds`: an outline that the kernel
  accepts is a simple closed curve.
* `LeanKernel.Solid.points_extrude`: the point set of an extruded outline, which is the same.

## Tags

extrusion, solid of revolution, polygon, regularized set
-/

open Set Filter Topology

namespace LeanKernel

open Spec Planar

/-- A set between an open set and a closed set that the open set is dense in has the closed set for the closure of its
interior. -/
private theorem closure_interior_of_between {X : Type*} [TopologicalSpace X] {U A Q : Set X} (hU : IsOpen U)
    (h1 : U ⊆ A) (h2 : A ⊆ Q) (hQ : IsClosed Q) (h3 : Q ⊆ closure U) : closure (interior A) = Q :=
  subset_antisymm (closure_minimal (interior_subset.trans h2) hQ)
    (h3.trans (closure_mono (interior_maximal h1 hU)))

/-- The point of space with three coordinates. -/
def spot (x y z : ℝ) : Space := WithLp.toLp 2 ![x, y, z]

theorem spot_eta (x : Space) : spot (x 0) (x 1) (x 2) = x := by
  ext i
  fin_cases i <;> rfl

theorem continuous_spot {X : Type*} [TopologicalSpace X] {f g h : X → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hh : Continuous h) : Continuous fun x => spot (f x) (g x) (h x) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i <;> simpa

namespace Solid

/-! ### What the kernel accepts -/

/-- The point set of a union of recipes. -/
theorem points_unions : ∀ l : List Solid, (unions l).points = ⋃ s ∈ l, s.points
  | [] => by
    have z0 : (0 : Surd).val = 0 := Surd.val_nil
    have o1 : (1 : Surd).val = 1 := Surd.val_one
    simp only [List.not_mem_nil, iUnion_of_empty, iUnion_empty]
    refine eq_empty_iff_forall_notMem.2 fun x hx => ?_
    have a : (vec 0 0 1).real.dot (coords x) - (0 : Surd).val ≤ 0 :=
      (sign_le _).1 (hx (.plane (vec 0 0 1) 0, false) (by simp))
    have b : (vec 0 0 (-1)).real.dot (coords x) - (-1 : Surd).val ≤ 0 :=
      (sign_le _).1 (hx (.plane (vec 0 0 (-1)) (-1), false) (by simp))
    simp only [V3.dot, V3.real, vec, coords, Surd.val_neg, z0, o1] at a b
    linarith
  | [a] => by simp [unions]
  | a :: b :: l => by
    have : (unions (a :: b :: l)).points = a.points ∪ (unions (b :: l)).points := rfl
    rw [this, points_unions (b :: l)]
    simp only [List.mem_cons, iUnion_iUnion_eq_or_left]

/-- The recipe of a convex part, extruded. -/
def extrudedPart (lo hi : Surd) (part : List P2) (box : Option Box) : Solid :=
  prim ((((Solid.sides part).filter fun (a, b) => a != b).map fun (a, b) =>
      let n := vec (b.2 - a.2) (a.1 - b.1) 0
      (Surf.plane n (n.dot (vec a.1 a.2 0)), false)) ++
    [(.plane (vec 0 0 1) hi, false), (.plane (vec 0 0 (-1)) (-lo), false)]) box

/-- What `extrude` has tested where it accepts an outline, and the recipe it gives. -/
theorem extrude_eq {o : List P2} {lo hi : Surd} (h : (extrude o lo hi).no = none) :
    (hi - lo).isZero = false ∧ (twiceArea o).isZero = false ∧ crossed (tidied o) = none ∧
      cutWhole (ccw (tidied o)) (convexParts (tidied o).length (ccw (tidied o))) = true ∧
      ∃ box : List P2 → Option Box, extrude o lo hi =
        unions ((convexParts (tidied o).length (ccw (tidied o))).map fun part =>
          extrudedPart lo hi part (box part)) := by
  unfold extrude at h ⊢
  split_ifs at h ⊢ with h1 hd h2
  · cases h
  · cases h
  · cases h
  dsimp only at h ⊢
  split at h
  · cases h
  rename_i simple
  split_ifs at h with cut
  · cases h
  rw [ite_eq_right cut]
  exact ⟨by simpa using h1, by simpa using h2, Option.map_eq_none_iff.1 simple, by simpa using cut, _, rfl⟩

/-- The recipe of a convex part, revolved. -/
def revolvedPart (part : List P2) (box : Option Box) : Solid :=
  prim ((Solid.sides part).filterMap fun (a, b) => turnedSide a b) box

/-- What `revolve` has tested where it accepts an outline, and the recipe it gives. -/
theorem revolve_eq {o : List P2} (h : (revolve o).no = none) :
    (∀ p ∈ o, 0 ≤ p.1.sign) ∧ (twiceArea o).isZero = false ∧ crossed (tidied o) = none ∧
      cutWhole (ccw (tidied o)) (convexParts (tidied o).length (ccw (tidied o))) = true ∧
      ∃ box : List P2 → Option Box, revolve o =
        unions (((convexParts (tidied o).length (ccw (tidied o))).filter fun part => part.any (·.1.sign > 0)).map
          fun part => revolvedPart part (box part)) := by
  unfold revolve at h ⊢
  split_ifs at h ⊢ with h1
  · cases h
  split at h
  · cases h
  rename_i behind
  unfold revolveCut at h ⊢
  rw [ite_eq_right h1] at h ⊢
  dsimp only at h ⊢
  split at h
  · cases h
  rename_i simple
  split_ifs at h with off cut
  · cases h
  · cases h
  rw [ite_eq_right off, ite_eq_right cut]
  exact ⟨fun p m => not_lt.1 (by simpa using List.find?_eq_none.1 behind p m), by simpa using h1,
    Option.map_eq_none_iff.1 simple, by simpa using cut, _, rfl⟩

/-! ### Extruded parts -/

/-- A point is inside the plane that the kernel makes of a side, or on it, just when the point below it is on the left
of the side, or on it. -/
theorem mem_wall {a b : P2} (fa : a.1.Fit ∧ a.2.Fit) (fb : b.1.Fit ∧ b.2.Fit) (x : Space) :
    x ∈ (Surf.plane (vec (b.2 - a.2) (a.1 - b.1) 0) ((vec (b.2 - a.2) (a.1 - b.1) 0).dot (vec a.1 a.2 0))).points ↔
      0 ≤ cross2 (pt2 a) (pt2 b) (x 0, x 1) := by
  have z : (0 : Surd).Fit := Surd.fit_ofRat 0
  have z0 : (0 : Surd).val = 0 := Surd.val_nil
  have e : x ∈ (Surf.plane (vec (b.2 - a.2) (a.1 - b.1) 0)
      ((vec (b.2 - a.2) (a.1 - b.1) 0).dot (vec a.1 a.2 0))).points ↔
      (vec (b.2 - a.2) (a.1 - b.1) 0).real.dot (coords x) -
        ((vec (b.2 - a.2) (a.1 - b.1) 0).dot (vec a.1 a.2 0)).val ≤ 0 := sign_le _
  rw [e, real_dot ⟨(Surd.sub_fit fb.2 fa.2).1, (Surd.sub_fit fa.1 fb.1).1, z⟩ ⟨fa.1, fa.2, z⟩]
  simp only [V3.dot, V3.real, vec, coords, Surd.val_sub, z0, cross2, pt2]
  constructor <;> intro h <;> linarith

/-- The point set of the walls over some sides, between two heights. -/
theorem points_walls {lo hi : Surd} {l : List (P2 × P2)} (fit : ∀ s ∈ l, (s.1.1.Fit ∧ s.1.2.Fit) ∧ s.2.1.Fit ∧ s.2.2.Fit)
    (box : Option Box) :
    (prim ((l.map fun (a, b) =>
        let n := vec (b.2 - a.2) (a.1 - b.1) 0
        (Surf.plane n (n.dot (vec a.1 a.2 0)), false)) ++
      [(.plane (vec 0 0 1) hi, false), (.plane (vec 0 0 (-1)) (-lo), false)]) box).points =
      {x : Space | (∀ s ∈ l, 0 ≤ cross2 (pt2 s.1) (pt2 s.2) (x 0, x 1)) ∧ lo.val ≤ x 2 ∧ x 2 ≤ hi.val} := by
  have z0 : (0 : Surd).val = 0 := Surd.val_nil
  have o1 : (1 : Surd).val = 1 := Surd.val_one
  have top : ∀ x : Space, x ∈ (Surf.plane (vec 0 0 1) hi).points ↔ x 2 ≤ hi.val := fun x => by
    have e : x ∈ (Surf.plane (vec 0 0 1) hi).points ↔ (vec 0 0 1).real.dot (coords x) - hi.val ≤ 0 := sign_le _
    rw [e]
    simp only [V3.dot, V3.real, vec, coords, z0, o1]
    constructor <;> intro h <;> linarith
  have bot : ∀ x : Space, x ∈ (Surf.plane (vec 0 0 (-1)) (-lo)).points ↔ lo.val ≤ x 2 := fun x => by
    have e : x ∈ (Surf.plane (vec 0 0 (-1)) (-lo)).points ↔
      (vec 0 0 (-1)).real.dot (coords x) - (-lo).val ≤ 0 := sign_le _
    rw [e]
    simp only [V3.dot, V3.real, vec, coords, z0, o1, Surd.val_neg]
    constructor <;> intro h <;> linarith
  ext x
  simp only [points, mem_ofPred_eq, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · intro h
    exact ⟨fun s ms => (mem_wall (fit s ms).1 (fit s ms).2 x).1 (h _ (.inl (List.mem_map.2 ⟨s, ms, rfl⟩))),
      (bot x).1 (h _ (.inr (.inr rfl))), (top x).1 (h _ (.inr (.inl rfl)))⟩
  · rintro ⟨h1, h2, h3⟩ s (ms | rfl | rfl)
    · obtain ⟨t, mt, rfl⟩ := List.mem_map.1 ms
      exact (mem_wall (fit t mt).1 (fit t mt).2 x).2 (h1 t mt)
    · exact (top x).2 h3
    · exact (bot x).2 h2

/-- The point set of an extruded part. -/
theorem points_extrudedPart {lo hi : Surd} {part : List P2} (fit : ∀ p ∈ part, p.1.Fit ∧ p.2.Fit) (box : Option Box) :
    (extrudedPart lo hi part box).points =
      {x : Space | (x 0, x 1) ∈ leftOf pt2 part ∧ lo.val ≤ x 2 ∧ x 2 ≤ hi.val} := by
  unfold extrudedPart
  rw [points_walls fun s ms => have m := mem_of_mem_sides (List.mem_filter.1 ms).1; ⟨fit _ m.1, fit _ m.2⟩]
  ext x
  refine and_congr_left fun _ => ⟨fun h s ms => ?_, fun h s ms => h s (List.mem_filter.1 ms).1⟩
  by_cases e : (s.1 != s.2) = true
  · exact h s (List.mem_filter.2 ⟨ms, e⟩)
  · have m := mem_of_mem_sides ms
    rw [(p2_beq (fit _ m.1) (fit _ m.2)).1 (by simpa [bne] using e)]
    simp only [cross2]
    linarith

/-- The point set of an extruded outline is the points over the region that the outline encloses, between the two
heights: here the recipe has all of its boundary. -/
theorem points_extrude {p : P2} {rest : List P2} {lo hi : Surd} (fit : ∀ q ∈ p :: rest, q.1.Fit ∧ q.2.Fit)
    (h : (extrude (p :: rest) lo hi).no = none) : (extrude (p :: rest) lo hi).points =
      {x : Space | (x 0, x 1) ∈ region p (rest.map .to ++ [.to p]) ∧ lo.val ≤ x 2 ∧ x 2 ≤ hi.val} := by
  obtain ⟨-, area, simple, cut, box, e⟩ := extrude_eq h
  rw [e, points_unions, outline_parts fit area simple cut]
  have spec := convexParts_spec kept_fit (fuel := (tidied (p :: rest)).length) (l := ccw (tidied (p :: rest)))
    (hubs := []) fun q m => fit q (mem_of_mem_tidied (mem_of_mem_ccw m))
  ext x
  simp only [mem_iUnion, List.mem_map, exists_prop, mem_ofPred_eq]
  constructor
  · rintro ⟨_, ⟨part, mp, rfl⟩, hx⟩
    rw [points_extrudedPart (spec part mp).1] at hx
    exact ⟨⟨part, mp, hx.1⟩, hx.2⟩
  · rintro ⟨⟨part, mp, hx⟩, hz⟩
    refine ⟨_, ⟨part, mp, rfl⟩, ?_⟩
    rw [points_extrudedPart (spec part mp).1]
    exact ⟨hx, hz⟩

/-- The convex parts of an outline that the kernel accepts turn to the left, and have three points that are not on one
line. -/
theorem parts_turn {fuel : ℕ} {l : List P2} (fit : ∀ q ∈ l, FitP q) (cut : cutWhole l (convexParts fuel l) = true) :
    ∀ part ∈ convexParts fuel l, (∀ p ∈ part, FitP p) ∧ Turns part ∧
      (∀ s ∈ Solid.sides part, ∀ c ∈ part, 0 ≤ cross2 (pt2 s.1) (pt2 s.2) (pt2 c)) ∧
      (∃ a ∈ part, ∃ b ∈ part, ∃ c ∈ part, Solid.left a b c ≠ 0) ∧
      ∃ a ∈ part, ∃ b ∈ part, ∃ c ∈ part, cross2 (pt2 a) (pt2 b) (pt2 c) ≠ 0 := by
  intro part mp
  obtain ⟨f, conv⟩ := convexParts_spec kept_fit fit part mp
  have t := exists_left_ne_zero_of_twiceArea f (twiceArea_pos_of_cutWhole cut part mp).ne'
  refine ⟨f, conv, fun s ms c mc => cross2_nonneg_of_turns f conv ms mc, t, ?_⟩
  obtain ⟨a, ma, b, mb, c, mc, ne⟩ := t
  exact ⟨a, ma, b, mb, c, mc, cross2_ne_zero_of_left (f a ma) (f b mb) (f c mc) ne⟩

/-! ### Revolved parts -/

/-- The distance of a point from the z axis, with its height. -/
noncomputable def axial (x : Space) : ℝ × ℝ := (Real.sqrt (x 0 ^ 2 + x 1 ^ 2), x 2)

theorem continuous_axial : Continuous axial := by unfold axial; fun_prop

/-- Through each point there is a half-plane from the axis, laid out by the distance from the axis and the height. -/
theorem exists_lift (x : Space) : ∃ L : ℝ × ℝ → Space, Continuous L ∧ L (axial x) = x ∧
    ∀ p : ℝ × ℝ, 0 ≤ p.1 → axial (L p) = p := by
  -- A direction from the axis to the point.
  obtain ⟨c, s, cs, h0, h1⟩ : ∃ c s : ℝ, c ^ 2 + s ^ 2 = 1 ∧ (axial x).1 * c = x 0 ∧ (axial x).1 * s = x 1 := by
    have sq : (axial x).1 ^ 2 = x 0 ^ 2 + x 1 ^ 2 := Real.sq_sqrt (by positivity)
    by_cases z : (axial x).1 = 0
    · rw [z] at sq
      have a := sq_nonneg (x 0)
      have b := sq_nonneg (x 1)
      exact ⟨1, 0, by norm_num, by rw [z, pow_eq_zero_iff two_ne_zero |>.1 (by linarith : x 0 ^ 2 = 0)]; ring,
        by rw [z, pow_eq_zero_iff two_ne_zero |>.1 (by linarith : x 1 ^ 2 = 0)]; ring⟩
    · exact ⟨x 0 / (axial x).1, x 1 / (axial x).1,
        by rw [div_pow, div_pow, ← add_div, ← sq, div_self (pow_ne_zero 2 z)], mul_div_cancel₀ _ z, mul_div_cancel₀ _ z⟩
  let L : ℝ × ℝ → Space := fun p => spot (p.1 * c) (p.1 * s) p.2
  have Lc : Continuous L := continuous_spot (by fun_prop) (by fun_prop) (by fun_prop)
  have Lx : L (axial x) = x := by
    change spot ((axial x).1 * c) ((axial x).1 * s) (x 2) = x
    rw [h0, h1, spot_eta]
  have Lt : ∀ p : ℝ × ℝ, 0 ≤ p.1 → axial (L p) = p := fun p hp => by
    refine Prod.ext ?_ rfl
    change Real.sqrt ((p.1 * c) ^ 2 + (p.1 * s) ^ 2) = p.1
    rw [show (p.1 * c) ^ 2 + (p.1 * s) ^ 2 = p.1 ^ 2 by linear_combination p.1 ^ 2 * cs, Real.sqrt_sq hp]
  exact ⟨L, Lc, Lx, Lt⟩

/-- A point whose distance from the axis and height are strictly on the left of a side is in the region that the kernel
revolves the side into. -/
theorem turnedSide_of_pos {a b : P2} (fa : a.1.Fit ∧ a.2.Fit) (fb : b.1.Fit ∧ b.2.Fit) {v : V3 ℝ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (e : ρ * ρ = v.x * v.x + v.y * v.y) (pos : 0 < cross2 (pt2 a) (pt2 b) (ρ, v.z)) {s : Surf × Bool}
    (h : turnedSide a b = some s) : if s.2 then ¬ s.1.sideAt v ≤ 0 else s.1.sideAt v ≤ 0 := by
  have z : (0 : Surd).Fit := Surd.fit_ofRat 0
  have z0 : (0 : Surd).val = 0 := Surd.val_nil
  have o1 : (1 : Surd).val = 1 := Surd.val_one
  have o : (1 : Surd).Fit := Surd.fit_ofRat 1
  have fα := (Surd.sub_fit fb.2 fa.2).1
  have fβ := (Surd.sub_fit fa.1 fb.1).1
  have vα : (b.2 - a.2).val = b.2.val - a.2.val := Surd.val_sub ..
  have vβ : (a.1 - b.1).val = a.1.val - b.1.val := Surd.val_sub ..
  have fγ := (Surd.add_fit (Surd.mul_fit fα fa.1).1 (Surd.mul_fit fβ fa.2).1).1
  have vγ : ((b.2 - a.2) * a.1 + (a.1 - b.1) * a.2).val =
      (b.2.val - a.2.val) * a.1.val + (a.1.val - b.1.val) * a.2.val := by
    rw [Surd.val_add, Surd.val_mul fα.real fa.1.real, Surd.val_mul fβ.real fa.2.real, vα, vβ]
  simp only [cross2, pt2] at pos
  unfold turnedSide at h
  dsimp only at h
  split_ifs at h with α0 β0 β0 neg
  · obtain rfl := Option.some.inj h
    have A := (Surd.isZero_spec fα).1 α0
    rw [vα] at A
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine (sign_le _).2 (?_ : (vec 0 0 (a.1 - b.1)).real.dot v -
      ((b.2 - a.2) * a.1 + (a.1 - b.1) * a.2).val ≤ 0)
    rw [vγ]
    simp only [V3.dot, V3.real, vec, z0, vβ]
    rw [A] at pos ⊢
    linarith
  · obtain rfl := Option.some.inj h
    have B := (Surd.isZero_spec fβ).1 β0
    rw [vβ] at B
    have hB : b.1.val = a.1.val := by linarith
    have ap : 0 < a.1.val := by
      by_contra n
      exact neg (Surd.sign_spec fa.1 ▸ sign_cast_nonpos_iff.2 (not_lt.1 n))
    have P : (Surf.cyl (vec 0 0 0) (vec 0 0 1) (a.1 * a.1)).poly v = ρ * ρ - a.1.val * a.1.val := by
      rw [poly_cyl ⟨z, z, o⟩, Surd.val_mul fa.1.real fa.1.real, e]
      simp only [V3.dot, V3.real, vec, sub_x, sub_y, sub_z, z0, o1]
      ring
    have S : (Surf.cyl (vec 0 0 0) (vec 0 0 1) (a.1 * a.1)).sideAt v = SignType.sign (ρ * ρ - a.1.val * a.1.val) := by
      rw [← P]; rfl
    rw [hB, sub_self, zero_mul, zero_sub, Left.neg_pos_iff] at pos
    dsimp only
    rw [S, sign_le]
    by_cases flag : (b.2 - a.2).sign < 0
    · have αn := (sign_lt fα).1 flag
      rw [vα] at αn
      simp only [flag, decide_true, ↓reduceIte, not_le]
      have : a.1.val < ρ := by
        by_contra n
        nlinarith [mul_nonneg (sub_nonneg.2 (not_lt.1 n)) (neg_nonneg.2 αn.le)]
      nlinarith
    · have αp : 0 ≤ b.2.val - a.2.val := not_lt.1 fun n => flag ((sign_lt fα).2 (vα ▸ n))
      simp only [flag, decide_false, Bool.false_eq_true, ↓reduceIte]
      have : ρ < a.1.val := by
        by_contra n
        nlinarith [mul_nonneg (sub_nonneg.2 (not_lt.1 n)) αp]
      nlinarith
  · obtain rfl := Option.some.inj h
    have A : b.2.val - a.2.val ≠ 0 := fun n => α0 ((Surd.isZero_spec fα).2 (vα ▸ n))
    have B : a.1.val - b.1.val ≠ 0 := fun n => β0 ((Surd.isZero_spec fβ).2 (vβ ▸ n))
    have kv := Surd.div_spec fβ fα
    have gv := Surd.div_spec fγ fβ
    rw [vα, vβ] at kv
    rw [vγ, vβ] at gv
    obtain ⟨T, hT⟩ : ∃ T : ℝ, T = ((b.2.val - a.2.val) * a.1.val + (a.1.val - b.1.val) * a.2.val -
      (a.1.val - b.1.val) * v.z) / (b.2.val - a.2.val) := ⟨_, rfl⟩
    have Tα : T * (b.2.val - a.2.val) = (b.2.val - a.2.val) * a.1.val + (a.1.val - b.1.val) * a.2.val -
        (a.1.val - b.1.val) * v.z := by rw [hT, div_mul_cancel₀ _ A]
    have D : (vec 0 0 (-((a.1 - b.1) / (b.2 - a.2)))).real.dot
        (v - (vec 0 0 (((b.2 - a.2) * a.1 + (a.1 - b.1) * a.2) / (a.1 - b.1))).real) = T := by
      simp only [V3.dot, V3.real, vec, sub_x, sub_y, sub_z, z0, Surd.val_neg, kv.2, gv.2]
      rw [hT]
      field_simp
      ring
    have P : (Surf.cone (vec 0 0 (((b.2 - a.2) * a.1 + (a.1 - b.1) * a.2) / (a.1 - b.1)))
        (vec 0 0 (-((a.1 - b.1) / (b.2 - a.2)))) ((a.1 - b.1) / (b.2 - a.2) * ((a.1 - b.1) / (b.2 - a.2)))).poly v =
          ρ * ρ - T * T := by
      rw [poly_cone ⟨z, z, (Surd.neg_fit kv.1).1⟩ (Surd.mul_fit kv.1 kv.1).1, Surd.val_mul kv.1.real kv.1.real, e]
      simp only [V3.dot, V3.real, vec, sub_x, sub_y, sub_z, z0, Surd.val_neg, kv.2, gv.2]
      rw [hT]
      field_simp
      ring
    have S : (Surf.cone (vec 0 0 (((b.2 - a.2) * a.1 + (a.1 - b.1) * a.2) / (a.1 - b.1)))
        (vec 0 0 (-((a.1 - b.1) / (b.2 - a.2)))) ((a.1 - b.1) / (b.2 - a.2) * ((a.1 - b.1) / (b.2 - a.2)))).sideAt v =
          if T < 0 then 1 else SignType.sign (ρ * ρ - T * T) := by
      rw [← P, ← D]
      rfl
    have pos : 0 < (T - ρ) * (b.2.val - a.2.val) := by rw [sub_mul, Tα]; linarith
    dsimp only
    rw [S]
    by_cases flag : (b.2 - a.2).sign < 0
    · have αn := (sign_lt fα).1 flag
      rw [vα] at αn
      simp only [flag, decide_true, ↓reduceIte]
      have lt : T < ρ := by
        by_contra n
        nlinarith [mul_nonneg (sub_nonneg.2 (not_lt.1 n)) (neg_nonneg.2 αn.le)]
      split_ifs with Tn
      · decide
      · rw [sign_le, not_le]
        nlinarith [not_lt.1 Tn]
    · have αp : 0 ≤ b.2.val - a.2.val := not_lt.1 fun n => flag ((sign_lt fα).2 (vα ▸ n))
      simp only [flag, decide_false, Bool.false_eq_true, ↓reduceIte]
      have lt : ρ < T := by
        by_contra n
        nlinarith [mul_nonneg (sub_nonneg.2 (not_lt.1 n)) αp]
      rw [ite_eq_right (not_lt.2 (hρ.trans lt.le)), sign_le]
      nlinarith

/-- A point in the interior of a convex part is strictly on the left of each side that has a length. -/
theorem cross2_pos_of_mem_interior {part : List P2} {y : ℝ × ℝ} (h : y ∈ interior (leftOf pt2 part)) {s : P2 × P2}
    (ms : s ∈ Solid.sides part) (ne : pt2 s.1 ≠ pt2 s.2) : 0 < cross2 (pt2 s.1) (pt2 s.2) y := by
  obtain ⟨ε, ε0, k⟩ := exists_step h ((pt2 s.2).2 - (pt2 s.1).2, -((pt2 s.2).1 - (pt2 s.1).1))
  have k := k s ms
  have e : cross2 (pt2 s.1) (pt2 s.2) (y + ε • ((pt2 s.2).2 - (pt2 s.1).2, -((pt2 s.2).1 - (pt2 s.1).1))) =
      cross2 (pt2 s.1) (pt2 s.2) y - ε * (((pt2 s.2).2 - (pt2 s.1).2) * ((pt2 s.2).2 - (pt2 s.1).2) +
        ((pt2 s.2).1 - (pt2 s.1).1) * ((pt2 s.2).1 - (pt2 s.1).1)) := by
    simp only [cross2, Prod.fst_add, Prod.snd_add, Prod.smul_mk, smul_eq_mul]
    ring
  rw [e] at k
  have p : 0 < ((pt2 s.2).2 - (pt2 s.1).2) * ((pt2 s.2).2 - (pt2 s.1).2) +
      ((pt2 s.2).1 - (pt2 s.1).1) * ((pt2 s.2).1 - (pt2 s.1).1) := by
    refine lt_of_le_of_ne (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) fun z => ne ?_
    have h1 := mul_self_nonneg ((pt2 s.2).2 - (pt2 s.1).2)
    have h2 := mul_self_nonneg ((pt2 s.2).1 - (pt2 s.1).1)
    have e1 := mul_self_eq_zero.1 (by linarith : ((pt2 s.2).1 - (pt2 s.1).1) * ((pt2 s.2).1 - (pt2 s.1).1) = 0)
    have e2 := mul_self_eq_zero.1 (by linarith : ((pt2 s.2).2 - (pt2 s.1).2) * ((pt2 s.2).2 - (pt2 s.1).2) = 0)
    exact Prod.ext (by linarith) (by linarith)
  linarith [mul_pos ε0 p]

section Part

variable {part : List P2} (fit : ∀ p ∈ part, FitP p) (conv : Turns part)
  (three : ∃ a ∈ part, ∃ b ∈ part, ∃ c ∈ part, Solid.left a b c ≠ 0) (front : ∀ p ∈ part, 0 ≤ p.1.val)

include fit conv three front

/-- The recipe of a revolved part holds no point outside the part. -/
theorem points_revolvedPart_subset (box : Option Box) : (revolvedPart part box).points ⊆ axial ⁻¹' leftOf pt2 part := by
  intro x hx s ms
  have m := mem_of_mem_sides ms
  have h0 : 0 ≤ x 0 ^ 2 + x 1 ^ 2 := by positivity
  refine turnedSide_spec (v := coords x) (fit _ m.1) (fit _ m.2) (Real.sqrt_nonneg _)
    (by rw [Real.mul_self_sqrt h0]; simp only [coords]; ring)
    (fun t ht => hx t (List.mem_filterMap.2 ⟨s, ms, ht⟩)) fun e1 n => ?_
  -- A vertical side that goes up on the axis has the part on the axis.
  by_contra k
  have k := not_le.1 k
  obtain ⟨a, ma, b, mb, c, mc, ne⟩ := three
  have zero : ∀ c ∈ part, c.1.val = 0 := fun c mc => by
    have h := cross2_nonneg_of_turns fit conv ms mc
    simp only [cross2, pt2] at h
    rw [← e1] at h
    have le : c.1.val - s.1.1.val ≤ 0 := by
      by_contra q
      nlinarith [mul_pos (sub_pos.2 k) (not_le.1 q)]
    exact le_antisymm (by linarith) (front c mc)
  refine cross2_ne_zero_of_left (fit _ ma) (fit _ mb) (fit _ mc) ne ?_
  simp only [cross2, pt2, zero a ma, zero b mb, zero c mc]
  ring

omit conv three front in
/-- The recipe of a revolved part holds each point strictly inside the part. -/
theorem subset_points_revolvedPart (box : Option Box) :
    axial ⁻¹' interior (leftOf pt2 part) ⊆ (revolvedPart part box).points := by
  intro x hx s ms
  obtain ⟨t, mt, ht⟩ := List.mem_filterMap.1 ms
  have m := mem_of_mem_sides mt
  have h0 : 0 ≤ x 0 ^ 2 + x 1 ^ 2 := by positivity
  have ne : pt2 t.1 ≠ pt2 t.2 := fun k => by
    -- The kernel makes no surface of a side that has no length.
    have e1 : (t.2.2 - t.1.2).isZero = true :=
      (Surd.isZero_spec (Surd.sub_fit (fit _ m.2).2 (fit _ m.1).2).1).2
        (by rw [Surd.val_sub, sub_eq_zero]; exact (congrArg Prod.snd k).symm)
    have e2 : (t.1.1 - t.2.1).isZero = true :=
      (Surd.isZero_spec (Surd.sub_fit (fit _ m.1).1 (fit _ m.2).1).1).2
        (by rw [Surd.val_sub, sub_eq_zero]; exact congrArg Prod.fst k)
    simp [turnedSide, e1, e2] at ht
  exact turnedSide_of_pos (v := coords x) (fit _ m.1) (fit _ m.2) (Real.sqrt_nonneg _)
    (by rw [Real.mul_self_sqrt h0]; simp only [coords]; ring) (cross2_pos_of_mem_interior hx mt ne) ht

/-- Near each point of a revolved part are points strictly inside it. -/
theorem subset_closure_axial : axial ⁻¹' leftOf pt2 part ⊆ closure (axial ⁻¹' interior (leftOf pt2 part)) := by
  intro x hx
  obtain ⟨L, Lc, Lx, Lt⟩ := exists_lift x
  have ax : ∀ p ∈ leftOf pt2 part, 0 ≤ p.1 := fun p hp => by
    have := part_below fit conv three hp (α := -1) (β := 0) (M := 0) fun q mq => by linarith [front q mq]
    linarith
  obtain ⟨a, ma, b, mb, d, md, ne⟩ := three
  have m : axial x ∈ closure (interior (leftOf pt2 part)) := by
    rw [closure_interior_leftOf (fun s ms c mc => cross2_nonneg_of_turns fit conv ms mc)
      ⟨a, ma, b, mb, d, md, cross2_ne_zero_of_left (fit _ ma) (fit _ mb) (fit _ md) ne⟩]
    exact hx
  rw [← Lx]
  refine closure_mono ?_ (image_closure_subset_closure_image Lc (mem_image_of_mem L m))
  rintro _ ⟨p, hp, rfl⟩
  rw [mem_preimage, Lt p (ax p (interior_subset hp))]
  exact hp

end Part

end Solid

namespace Spec

/-! ### The statements -/

open Solid

theorem extrude_holds : Spec.extrude := by
  intro p rest lo hi fit fl fh h
  obtain ⟨flat, area, simple, cut, -, -⟩ := extrude_eq h
  have ne : lo.val ≠ hi.val := fun e => by
    rw [(Surd.isZero_spec (Surd.sub_fit fh fl).1).2 (by rw [Surd.val_sub, e, sub_self])] at flat
    cases flat
  have turns := parts_turn (fun q m => fit q (mem_of_mem_tidied (mem_of_mem_ccw m))) cut
  rw [Solid.regular, points_extrude fit h, outline_parts fit area simple cut]
  generalize convexParts _ _ = parts at turns
  rcases lt_or_gt_of_ne ne with lt | lt
  swap
  · have : {x : Space | (x 0, x 1) ∈ (⋃ part ∈ parts, leftOf pt2 part) ∧ lo.val ≤ x 2 ∧ x 2 ≤ hi.val} = ∅ :=
      eq_empty_iff_forall_notMem.2 fun x hx => by linarith [hx.2.1, hx.2.2]
    rw [this, interior_empty, closure_empty]
  have c2 : Continuous fun x : Space => (x 0, x 1) := by fun_prop
  have c1 : Continuous fun x : Space => x 2 := by fun_prop
  refine closure_interior_of_between
    (U := {x : Space | (x 0, x 1) ∈ (⋃ part ∈ parts, interior (leftOf pt2 part)) ∧ x 2 ∈ Ioo lo.val hi.val}) ?_ ?_
    subset_rfl ?_ ?_
  · exact ((isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_interior).preimage c2).inter (isOpen_Ioo.preimage c1)
  · exact fun x hx => ⟨iUnion₂_mono (fun _ _ => interior_subset) hx.1, hx.2.1.le, hx.2.2.le⟩
  · exact (((List.finite_toSet parts).isClosed_biUnion fun _ _ => isClosed_leftOf).preimage c2).inter
      (isClosed_Icc.preimage c1)
  · rintro x ⟨hx, hz⟩
    obtain ⟨part, mp, hx⟩ := mem_iUnion₂.1 hx
    obtain ⟨-, -, conv, -, three⟩ := turns part mp
    let L : (ℝ × ℝ) × ℝ → Space := fun q => spot q.1.1 q.1.2 q.2
    have Lc : Continuous L := continuous_spot (by fun_prop) (by fun_prop) (by fun_prop)
    have m : ((x 0, x 1), x 2) ∈ closure (interior (leftOf pt2 part) ×ˢ Ioo lo.val hi.val) := by
      rw [closure_prod_eq, closure_interior_leftOf conv three, closure_Ioo lt.ne]
      exact ⟨hx, hz⟩
    rw [← spot_eta x]
    refine closure_mono ?_ (image_closure_subset_closure_image Lc (mem_image_of_mem L m))
    rintro _ ⟨q, hq, rfl⟩
    exact ⟨mem_iUnion₂.2 ⟨part, mp, hq.1⟩, hq.2⟩

theorem revolve_holds : Spec.revolve := by
  intro p rest fit h
  obtain ⟨front, area, simple, cut, box, e⟩ := revolve_eq h
  have turns := parts_turn (fun q m => fit q (mem_of_mem_tidied (mem_of_mem_ccw m))) cut
  have ahead : ∀ part ∈ convexParts (tidied (p :: rest)).length (Solid.ccw (tidied (p :: rest))), ∀ q ∈ part,
      0 ≤ q.1.val := fun part mp q mq =>
    ((convexParts_spec kept_nonneg (fun q m => by
      have m := mem_of_mem_tidied (mem_of_mem_ccw m)
      exact ⟨fit q m, sign_cast_nonneg_iff.1 (Surd.sign_spec (fit q m).1 ▸ front q m)⟩) part mp).1 q mq).2
  have tile := outline_parts fit area simple cut
  have goal : {x : Space | (Real.sqrt (x 0 ^ 2 + x 1 ^ 2), x 2) ∈ region p (rest.map .to ++ [.to p])} =
      axial ⁻¹' region p (rest.map .to ++ [.to p]) := rfl
  rw [Solid.regular, goal, e, points_unions, tile]
  generalize convexParts _ _ = parts at turns ahead
  -- Each part reaches off the axis, so the kernel leaves none out.
  have all : (parts.filter fun part => part.any (·.1.sign > 0)) = parts := by
    refine List.filter_eq_self.2 fun part mp => ?_
    obtain ⟨f, -, -, -, a, ma, b, mb, c, mc, ne⟩ := turns part mp
    by_contra n
    simp only [List.any_eq_true, decide_eq_true_eq, not_exists, not_and, gt_iff_lt, not_lt] at n
    have zero : ∀ q ∈ part, q.1.val = 0 := fun q mq =>
      le_antisymm (sign_cast_nonpos_iff.1 (Surd.sign_spec (f q mq).1 ▸ n q mq)) (ahead part mp q mq)
    refine ne ?_
    simp only [cross2, pt2, zero a ma, zero b mb, zero c mc]
    ring
  rw [all]
  simp only [List.mem_map, iUnion_exists, biUnion_and', iUnion_iUnion_eq_right, preimage_iUnion]
  refine closure_interior_of_between (U := ⋃ part ∈ parts, axial ⁻¹' interior (leftOf pt2 part))
    (isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_interior.preimage continuous_axial)
    (iUnion₂_mono fun part mp => subset_points_revolvedPart (turns part mp).1 _)
    (iUnion₂_mono fun part mp => points_revolvedPart_subset (turns part mp).1 (turns part mp).2.1
      (turns part mp).2.2.2.1 (ahead part mp) _)
    ((List.finite_toSet parts).isClosed_biUnion fun _ _ => isClosed_leftOf.preimage continuous_axial)
    (iUnion₂_subset fun part mp => ?_)
  refine (subset_closure_axial (turns part mp).1 (turns part mp).2.1 (turns part mp).2.2.2.1 (ahead part mp)).trans
    (closure_mono fun x hx => ?_)
  exact mem_iUnion₂.2 ⟨part, mp, hx⟩

/-- An outline of points that is a simple polygon is a simple closed curve. -/
theorem simplyClosed_of_isSimple {p : P2} {rest : List P2} (h : IsSimple (p :: rest)) :
    SimplyClosed p (rest.map Leg.to ++ [Leg.to p]) := by
  obtain ⟨h0, h⟩ := h
  have pc : ∀ (rest : List P2) (a z : P2), pieces a (rest.map Leg.to ++ [Leg.to z]) =
      ((a :: rest).zip (rest ++ [z])).map fun s => segment ℝ (pt2 s.1) (pt2 s.2) := by
    intro rest
    induction rest with
    | nil => intro a z; rfl
    | cons b rest ih =>
      intro a z
      have : pieces a ((b :: rest).map Leg.to ++ [Leg.to z]) =
        segment ℝ (pt2 a) (pt2 b) :: pieces b (rest.map Leg.to ++ [Leg.to z]) := rfl
      rw [this, ih]
      rfl
  refine ⟨by simp [Leg.stop], ?_⟩
  intro i j ij P hP Q hQ z hz
  rw [pc, ← sides_cons, List.getElem?_map] at hP hQ
  have len : (Solid.sides (p :: rest)).length = (p :: rest).length := by simp [Solid.sides]
  have jn : j < (p :: rest).length := by
    by_contra n
    rw [List.getElem?_eq_none (by omega)] at hQ
    simp at hQ
  have ei := sides_getElem? h0 (ij.trans jn)
  have ej := sides_getElem? h0 jn
  simp only [ei, ej, Option.map_some, Option.mem_def, Option.some.injEq] at hP hQ
  subst hP hQ
  rcases h.apart i j ij jn z hz.1 hz.2 with ⟨rfl, hz⟩ | ⟨rfl, e, hz⟩
  · refine .inl ⟨rfl, ?_⟩
    have k : i < rest.length := by simpa using jn
    rw [hz, List.getElem?_append_left (by simpa using k)]
    simp [corner, Nat.mod_eq_of_lt (Nat.succ_lt_succ k), k, Leg.stop]
  · exact .inr ⟨rfl, by simpa using e, hz.trans (by simp [corner])⟩

theorem extrudeSimple_holds : extrudeSimple := by
  intro outline lo hi p rest fit h e
  obtain ⟨-, area, simple, -⟩ := extrude_eq h
  cases outline with
  | nil => simp [tidied] at e
  | cons q l => exact simplyClosed_of_isSimple (e ▸ isSimple_tidied fit area simple)

theorem revolveSimple_holds : revolveSimple := by
  intro outline p rest fit h e
  obtain ⟨-, area, simple, -⟩ := revolve_eq h
  cases outline with
  | nil => simp [tidied] at e
  | cons q l => exact simplyClosed_of_isSimple (e ▸ isSimple_tidied fit area simple)

end Spec

end LeanKernel
