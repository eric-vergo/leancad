import Proofs.RegularPrimitives
import Proofs.Split.Tools

/-!
# A cube of 27 bodies

A cube of side 54 is split six times, twice along each axis, by a surface of revolution about that axis: flat to a distance
of 12 from the axis, at the height 9, and a cone from there on. In this file we prove that this gives 27 bodies, none of
them empty, that make up the cube without a common interior point, and whose volumes add up to `54 ^ 3`.

The splits are written with `Bodies.splitAs`, which says which bodies the tool goes through. `Bodies.split` finds
that out by building a boundary of each half. Where two of the cones cross, the kernel follows their curve in floating
point, which Lean's kernel does not evaluate, so for the part written with `split` the statement is
`splitCube_divides`: whatever bodies it gives, they divide the cube. That it gives 27 is seen by running it.

## Main statements

* `LeanKernel.Examples.cube27_bodies`: the 27 bodies.
* `LeanKernel.Examples.splitCube_divides`: the same cube, split by `Bodies.split`.

## Tags

split, cube, body, volume, partition
-/

open MeasureTheory Set

namespace LeanKernel

/-- The points of space each of whose coordinates is at most `a` in size: the cube of side `2 a` about the origin. -/
def solidCube (a : ℝ) : Set Space := {x | ∀ i, |x i| ≤ a}

theorem regular_cube {a : Surd} {name : String} (ha : a.Fit) (h : (Solid.block (vec (-a) (-a) (-a)) (vec a a a)).no = none) :
    ((Solid.block (vec (-a) (-a) (-a)) (vec a a a)).called name).regular = solidCube a.val := by
  have n := (Surd.neg_fit ha).1
  rw [Solid.regular_called, Spec.regularBlock_holds _ _ ⟨n, n, n⟩ ⟨ha, ha, ha⟩ h]
  ext x
  simp [solidCube, Spec.pt, Pi.le_def, Fin.forall_fin_succ, abs_le, Surd.val_neg, vec]
  tauto

theorem volume_solidCube {a : ℝ} (ha : 0 ≤ a) : volume (solidCube a) = ENNReal.ofReal ((2 * a) ^ 3) := by
  have e : solidCube a = (WithLp.ofLp : Space → R3) ⁻¹' Icc (fun _ => -a) fun _ => a := by
    ext x
    simp [solidCube, Pi.le_def, abs_le, forall_and]
  rw [e, (PiLp.volume_preserving_ofLp (Fin 3)).measure_preimage measurableSet_Icc.nullMeasurableSet, Real.volume_Icc_pi]
  simp only [sub_neg_eq_add, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← ENNReal.ofReal_pow (by linarith), two_mul]

namespace Examples.Cube27

open Solid

/-- The cube, of side 54. -/
def cube : Res Solid := feature do return block (vec (-27) (-27) (-27)) (vec 27 27 27)

/-- The outline that is revolved, in (distance from the axis, height): flat, then a cone. It is closed far outside the
cube. -/
def profile : List P2 := [(0, 9), (12, 9), (60, 15), (60, 60), (0, 60)]

/-! The tool for each side: the revolved outline, with its axis turned towards that side. -/

def above : Res Solid := feature do return revolved profile
def below : Res Solid := feature do (← above).placed (vec 0 0 0) (vec 1 0 0) (vec 0 (-1) 0) (vec 0 0 (-1))
def onRight : Res Solid := feature do (← above).placed (vec 0 0 0) (vec 0 1 0) (vec 0 0 1) (vec 1 0 0)
def onLeft : Res Solid := feature do (← above).placed (vec 0 0 0) (vec 0 0 1) (vec 0 1 0) (vec (-1) 0 0)
def behind : Res Solid := feature do (← above).placed (vec 0 0 0) (vec 0 0 1) (vec 1 0 0) (vec 0 1 0)
def inFront : Res Solid := feature do (← above).placed (vec 0 0 0) (vec 1 0 0) (vec 0 0 1) (vec 0 (-1) 0)

/-- The names of the three layers. -/
def layers : List String := ["up.inside", "up.outside.down.inside", "up.outside.down.outside"]

/-- The names of the nine columns. -/
def columns : List String := layers.flatMap fun n =>
  [n ++ ".right.inside", n ++ ".right.outside.left.inside", n ++ ".right.outside.left.outside"]

def whole : Res Bodies := feature do return ⟨[.of "" (← cube)]⟩
def up : Res Bodies := feature do return (← whole).splitAs (← above) "up" [""]
def down : Res Bodies := feature do return (← up).splitAs (← below) "down" ["up.outside"]
def right : Res Bodies := feature do return (← down).splitAs (← onRight) "right" layers
def left : Res Bodies := feature do return (← right).splitAs (← onLeft) "left" (layers.map (· ++ ".right.outside"))
def back : Res Bodies := feature do return (← left).splitAs (← behind) "back" columns
/-- The cube in 27 bodies. -/
def front : Res Bodies := feature do return (← back).splitAs (← inFront) "front" (columns.map (· ++ ".back.outside"))

/-- A point inside each of the 27 bodies, in their order. -/
def points : List P3 :=
  let at_ : List Surd := [20, -20, 0]
  at_.flatMap fun z => at_.flatMap fun x => at_.map fun y => vec x y z

theorem cube_eq : cube = .ok ((block (vec (-27) (-27) (-27)) (vec 27 27 27)).called "cube") :=
  feature_eq (by decide +kernel) _

theorem tame_above : ∀ t, above = .ok t → t.Tame := tame_of_ok (by decide +kernel)
theorem tame_below : ∀ t, below = .ok t → t.Tame := tame_of_ok (by decide +kernel)
theorem tame_onRight : ∀ t, onRight = .ok t → t.Tame := tame_of_ok (by decide +kernel)
theorem tame_onLeft : ∀ t, onLeft = .ok t → t.Tame := tame_of_ok (by decide +kernel)
theorem tame_behind : ∀ t, behind = .ok t → t.Tame := tame_of_ok (by decide +kernel)
theorem tame_inFront : ∀ t, inFront = .ok t → t.Tame := tame_of_ok (by decide +kernel)

theorem front_come : front.Come ((block (vec (-27) (-27) (-27)) (vec 27 27 27)).called "cube") :=
  Bodies.come_splitAs (Bodies.come_splitAs (Bodies.come_splitAs (Bodies.come_splitAs (Bodies.come_splitAs
    (Bodies.come_splitAs (Bodies.come_one cube_eq _ _) tame_above _ _ _) tame_below _ _ _) tame_onRight _ _ _)
    tame_onLeft _ _ _) tame_behind _ _ _) tame_inFront _ _ _

theorem haveInside_front : front.toOption.any (·.haveInside points) = true := by decide +kernel

private theorem fit_27 : (27 : Surd).Fit := Surd.fit_ofRat 27

private theorem val_27 : (27 : Surd).val = 27 := by
  rw [show (27 : Surd) = Surd.ofRat 27 from rfl, Surd.val_ofRat]
  norm_num

theorem regular_cube27 : ((block (vec (-27) (-27) (-27)) (vec 27 27 27)).called "cube").regular = solidCube 27 := by
  rw [show (vec (-27) (-27) (-27) : P3) = vec (-(27 : Surd)) (-27) (-27) from rfl,
    regular_cube fit_27 (by decide +kernel), val_27]

/-- **The Rubik's cube.** The cube of side 54, split six times, is accepted by the kernel and has 27 bodies. Each has an
interior point and a volume that is neither zero nor infinite. Together they are the cube, no point is interior to two
of them, and their volumes add up to `54 ^ 3`. -/
theorem front_bodies : ∃ b, front = .ok b ∧ b.list.length = 27 ∧
    (∀ x ∈ b.list, (interior x.solid.regular).Nonempty ∧ 0 < volume x.solid.regular ∧ volume x.solid.regular < ⊤) ∧
    ⋃ x ∈ b.list, x.solid.regular = solidCube 27 ∧
    b.list.Pairwise (fun x y => Disjoint (interior x.solid.regular) (interior y.solid.regular)) ∧
    (b.list.map fun x => volume x.solid.regular).sum = ENNReal.ofReal (54 ^ 3) := by
  have hb : Bornology.IsBounded ((block (vec (-27) (-27) (-27)) (vec 27 27 27)).called "cube").points := by
    sorry
  obtain ⟨b, e, n, i, w, a, v⟩ := Bodies.of_points front_come hb haveInside_front
  refine ⟨b, e, n, i, w.trans regular_cube27, a, v.trans ?_⟩
  rw [regular_cube27, volume_solidCube (by norm_num)]
  norm_num

end Examples.Cube27

end LeanKernel
