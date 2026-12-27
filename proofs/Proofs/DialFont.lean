import Examples.DialFont
import Proofs.DialCell
import Proofs.DialValidity
import Proofs.Points

/-!
# Reading the decimal formula face

The tests are of the actual reliefs, in the coordinates of the reading window. Distinctness
means different sets of points in the plane, even if one ignores how a relief was built.

Authors: Eric Vergo and GPT-6.3 Astra
-/

namespace LeanKernel.Dial

/-- The kernel accepts every decimal relief. -/
def FormulaAccepted : Prop :=
  ∀ k : Fin 10, (glyph formula k.val.digitChar).no = none

/-- All decimal reliefs are within the reading window. -/
def FormulaInside : Prop :=
  ∀ k : Fin 10, InCell (glyph formula k.val.digitChar)

/-- Every decimal digit leaves a mark, and different digits leave different marks. -/
def FormulaReadable : Prop :=
  (∀ k : Fin 10, (ink formula k.val.digitChar).Nonempty) ∧
    Function.Injective (fun k : Fin 10 => ink formula k.val.digitChar)

/-- Each cross section through the unit height shows the very same outline. -/
def FormulaExtruded : Prop :=
  ∀ (k : Fin 10) (z : ℝ), 0 ≤ z → z ≤ 1 →
    sectionAt (formula k.val.digitChar) z = ink formula k.val.digitChar

/-- The kernel accepts every decimal relief. -/
theorem formula_ok (k : Fin 10) : (formula k.val.digitChar).no = none := by
  fin_cases k <;> decide +kernel

theorem formula_fit (k : Fin 10) : (formula k.val.digitChar).Fit :=
  Solid.fit_of_no (formula_ok k)

theorem formula_planesWalls (k : Fin 10) : PlanesWalls (formula k.val.digitChar) := by
  unfold PlanesWalls
  fin_cases k <;> decide +kernel

theorem formula_inside (k : Fin 10) : InCell (formula k.val.digitChar) :=
  clip_inside _

private theorem unflipped (k : Fin 10) : (formula k.val.digitChar).flipped = [] := by
  apply List.isEmpty_iff.mp
  fin_cases k <;> decide +kernel

private def probe (q : ℚ × ℚ) : P3 := vec (.ofRat q.1) (.ofRat q.2) (.ofRat (1 / 2))

private theorem probe_iff (k : Fin 10) (q : ℚ × ℚ) :
    (formula k.val.digitChar).holds (probe q) = true ↔
      ((q.1 : ℝ), (q.2 : ℝ)) ∈ ink formula k.val.digitChar := by
  have h := Spec.pointTest_holds _ (probe q) (formula_fit k)
    ⟨Surd.fit_ofRat _, Surd.fit_ofRat _, Surd.fit_ofRat _⟩
    (by rw [unflipped k]; simp)
  simpa [probe, vec, V3.toSpace, Surd.val_ofRat, ink, sectionAt, spot] using h

/-- Rational coordinates at which the ten solid sections can be distinguished. -/
private def samples : List (ℚ × ℚ) :=
  [(7/25, -13/25),
   (16/25, -13/25),
   (11/25, 1/25),
   (11/25, -14/25),
   (22/25, 0)]

private def code (k : Fin 10) : List Bool :=
  match k.val with
  | 0 => [true, false, false, false, true]
  | 1 => [false, false, true, true, false]
  | 2 => [true, true, false, true, false]
  | 3 => [false, true, true, false, false]
  | 4 => [false, true, false, true, false]
  | 5 => [false, true, false, false, false]
  | 6 => [true, false, false, false, false]
  | 7 => [false, false, false, true, false]
  | 8 => [true, false, true, false, false]
  | 9 => [true, true, false, false, true]
  | _ => []

private def hits (k : Fin 10) : List Bool :=
  samples.map fun q => (formula k.val.digitChar).holds (probe q)

private theorem hits_code (k : Fin 10) : hits k = code k := by
  fin_cases k <;> decide +kernel

/-- Every digit occupies at least one of the sample points. -/
theorem formula_nonempty (k : Fin 10) : (ink formula k.val.digitChar).Nonempty := by
  have h : true ∈ hits k := by
    rw [hits_code]
    fin_cases k <;> decide
  obtain ⟨q, _, hq⟩ := List.mem_map.mp h
  exact ⟨_, (probe_iff k q).mp hq⟩

/-- Equality of the sections implies equality at every sample point. The resulting
list of Booleans identifies exactly one digit. -/
theorem formula_injective :
    Function.Injective (fun k : Fin 10 => ink formula k.val.digitChar) := by
  intro i j he
  have marked : hits i = hits j := by
    apply List.map_congr_left
    intro q _
    apply Bool.eq_iff_iff.mpr
    rw [probe_iff, probe_iff]
    change ink formula i.val.digitChar = ink formula j.val.digitChar at he
    rw [he]
  rw [hits_code, hits_code] at marked
  have h : ∀ a b : Fin 10, code a = code b → a = b := by decide +kernel
  exact h i j marked

theorem formula_accepted : FormulaAccepted := formula_ok

theorem formula_in_window : FormulaInside := formula_inside

theorem formula_readable : FormulaReadable := ⟨formula_nonempty, formula_injective⟩

/-- The walls of a relief do not change side as the point moves vertically. The
two vectors tested for a parabolic cylinder are those used in `Surf.poly`. -/
private def vertical : Surf → Bool
  | .plane n _ => n.z.isZero
  | .trough _ u w =>
    let a := u.cross w
    (w.cross a).z.isZero && (a.cross u).z.isZero
  | _ => false

private theorem dot_eq {n : P3} (hn : n.Fit) (hz : n.z.isZero)
    (a b : V3 ℝ) (hx : a.x = b.x) (hy : a.y = b.y) :
    (V3.of n).dot a = (V3.of n).dot b := by
  have z : (V3.of n : V3 ℝ).z = 0 := (Surd.isZero_spec hn.2.2).mp hz
  rw [V3.dot, V3.dot, hx, hy, z, zero_mul, zero_mul]

private theorem vertical_side {f : Surf} (hf : f.Fit) (hv : vertical f)
    (x y z t : ℝ) :
    f.sideAt (coords (spot x y z)) = f.sideAt (coords (spot x y t)) := by
  let p := coords (spot x y z)
  let q := coords (spot x y t)
  change f.sideAt p = f.sideAt q
  cases f with
  | plane n d =>
    simp only [Surf.sideAt, Surf.poly, dot_eq hf.1 hv p q rfl rfl]
  | trough c u w =>
    simp only [vertical, Bool.and_eq_true] at hv
    obtain ⟨hm, hn⟩ := hv
    have ha := fit_cross hf.2.1 hf.2.2
    have m := dot_eq (fit_cross hf.2.2 ha) hm (p - V3.of c) (q - V3.of c) rfl rfl
    have n := dot_eq (fit_cross ha hf.2.1) hn (p - V3.of c) (q - V3.of c) rfl rfl
    simp only [Surf.sideAt, Surf.poly, m, n]
  | _ => simp [vertical] at hv

private theorem vertical_points {s : Solid} (hs : s.Fit) (hv : s.surfsOf.all vertical)
    (x y z t : ℝ) :
    spot x y z ∈ s.points ↔ spot x y t ∈ s.points := by
  induction s with
  | prim sides box =>
    simp only [Solid.points, Set.mem_ofPred_eq]
    refine forall₂_congr fun a ha => ?_
    simp only [Solid.surfsOf, List.all_eq_true] at hv
    have h := hv a.1 (List.mem_map.mpr ⟨a, ha, rfl⟩)
    simp only [Surf.points, Set.mem_ofPred_eq, vertical_side (hs a ha) h x y z t]
  | union a b iha ihb | inter a b iha ihb | diff a b iha ihb =>
    simp only [Solid.surfsOf, List.all_append, Bool.and_eq_true] at hv
    simp only [Solid.points, Set.mem_union, Set.mem_inter_iff, Set.mem_sdiff,
      iha hs.1 hv.1, ihb hs.2 hv.2]
  | refused _ => simp [Solid.points]
  | note _ _ ih => exact ih hs hv

private theorem formula_vertical (k : Fin 10) :
    (Numerals.columns k.val.digitChar).surfsOf.all vertical := by
  fin_cases k <;> decide +kernel

theorem formula_height (k : Fin 10) (p : Space)
    (h : p ∈ (formula k.val.digitChar).points) : p 2 ≤ 1 :=
  clip_height _ p h

/-- A horizontal cut anywhere through the raised letter shows the same ink. -/
theorem formula_section (k : Fin 10) (z : ℝ) (hz : 0 ≤ z) (hz' : z ≤ 1) :
    sectionAt (formula k.val.digitChar) z = ink formula k.val.digitChar := by
  ext ⟨x, y⟩
  let s := Numerals.columns k.val.digitChar
  have fit : s.Fit := (formula_fit k).1
  change spot x y z ∈ s.points ∩ prism.points ↔ spot x y (1 / 2) ∈ s.points ∩ prism.points
  rw [Set.mem_inter_iff, Set.mem_inter_iff, vertical_points fit (formula_vertical k) x y z (1 / 2),
    prism_points, prism_points]
  change _ ∧ aperture (x, y) ∧ 0 ≤ z ∧ z ≤ 1 ↔
    _ ∧ aperture (x, y) ∧ 0 ≤ (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) ≤ 1
  norm_num [hz, hz']

theorem formula_extruded : FormulaExtruded := formula_section

end LeanKernel.Dial
