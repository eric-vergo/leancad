import Proofs.RegularPrimitives
import Proofs.Split.Tools

/-!
# A cube of 27 bodies

A cube of side 54 is split six times by one tool, turned to each of its six sides. In this file we prove that a tool that
passes a test, which Lean's kernel works out, gives 27 bodies, none of them empty, that make up the cube without a common
interior point, and whose volumes add up to `54 ^ 3`.

The six splits are written twice. `Cube27.run` is what a file says: `split`, which finds out which bodies the tool goes
through by building a boundary of each half. `Cube27.told` is written with `splitAs`, which is told. The two are equal
where the kernel finds what `told` says (`Cube27.found`). Where curved surfaces cross, the kernel follows their curve in
floating point, which Lean's kernel does not evaluate; there `run_divide` says what holds of the bodies of `run`, whatever
they are, and `told_bodies` that the 27 bodies of `told` are as they should be.

## Main definitions

* `LeanKernel.Cube27.run`, `LeanKernel.Cube27.told`: the cube, split six times.
* `LeanKernel.Cube27.InTwentySeven`: what is said of a cube of 27 bodies.

## Main statements

* `LeanKernel.Cube27.told_bodies`: a tool that passes the test splits the cube into 27 bodies.
* `LeanKernel.Cube27.run_divide`: whatever bodies `split` gives, they divide the cube.
* `LeanKernel.Cube27.run_eq_told`: when `split` gives the 27 bodies.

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

namespace Cube27

open Solid

/-- The cube, of side 54. -/
def cube : Res Solid := feature do return block (vec (-27) (-27) (-27)) (vec 27 27 27)

/-- The solid of `cube`, with the names of its faces. -/
abbrev cubeSolid : Solid := (block (vec (-27) (-27) (-27)) (vec 27 27 27)).called "cube"

section

variable (above : Res Solid)

/-! ### The tools, for the side above and turned towards each other side -/

def below : Res Solid := feature do (← above).placed (vec 0 0 0) (vec 1 0 0) (vec 0 (-1) 0) (vec 0 0 (-1))
def onRight : Res Solid := feature do (← above).placed (vec 0 0 0) (vec 0 1 0) (vec 0 0 1) (vec 1 0 0)
def onLeft : Res Solid := feature do (← above).placed (vec 0 0 0) (vec 0 0 1) (vec 0 1 0) (vec (-1) 0 0)
def behind : Res Solid := feature do (← above).placed (vec 0 0 0) (vec 0 0 1) (vec 1 0 0) (vec 0 1 0)
def inFront : Res Solid := feature do (← above).placed (vec 0 0 0) (vec 1 0 0) (vec 0 0 1) (vec 0 (-1) 0)

/-! ### The six splits, by `split` -/

def up : Res Bodies := feature do (← cube).split (← above)
def down : Res Bodies := feature do (← up above).split (← below above)
def right : Res Bodies := feature do (← down above).split (← onRight above)
def left : Res Bodies := feature do (← right above).split (← onLeft above)
def back : Res Bodies := feature do (← left above).split (← behind above)
def front : Res Bodies := feature do (← back above).split (← inFront above)

/-- The cube, split six times by `split`. -/
abbrev run : Res Bodies := front above

/-! ### The six splits, with the bodies that each goes through -/

/-- The names of the three layers. -/
def layers : List String := ["up.inside", "up.outside.down.inside", "up.outside.down.outside"]

/-- The names of the nine columns. -/
def columns : List String := layers.flatMap fun n =>
  [n ++ ".right.inside", n ++ ".right.outside.left.inside", n ++ ".right.outside.left.outside"]

def told0 : Res Bodies := .ok ⟨[.of "" cubeSolid]⟩
def told1 : Res Bodies := feature (do return (← told0).splitAs (← above) "up" [""]) "up"
def told2 : Res Bodies := feature (do return (← told1 above).splitAs (← below above) "down" ["up.outside"]) "down"
def told3 : Res Bodies := feature (do return (← told2 above).splitAs (← onRight above) "right" layers) "right"
def told4 : Res Bodies :=
  feature (do return (← told3 above).splitAs (← onLeft above) "left" (layers.map (· ++ ".right.outside"))) "left"
def told5 : Res Bodies := feature (do return (← told4 above).splitAs (← behind above) "back" columns) "back"
/-- The cube, split six times by `splitAs`, which is told which bodies the tool goes through. -/
def told : Res Bodies :=
  feature (do return (← told5 above).splitAs (← inFront above) "front" (columns.map (· ++ ".back.outside"))) "front"

/-! ### The tests -/

/-- A point inside each of the 27 bodies, in their order. -/
def points : List P3 :=
  let at_ : List Surd := [20, -20, 0]
  at_.flatMap fun z => at_.flatMap fun x => at_.map fun y => vec x y z

/-- Whether the kernel accepts the tool and its turned copies, if it does not refuse them, and their surfaces are of the
kinds in `Surf.Tested`. -/
def areTools : Bool :=
  [above, below above, onRight above, onLeft above, behind above, inFront above].all (·.toOption.all (·.isTool))

/-- Whether the kernel finds, for each split, that the tool goes through the bodies that `told` says and through no
other. -/
structure Found : Prop where
  one : (do return (← told0).cutBy (← above) "up" [""] : Res Bool).toOption = some true
  two : (do return (← told1 above).cutBy (← below above) "down" ["up.outside"] : Res Bool).toOption = some true
  three : (do return (← told2 above).cutBy (← onRight above) "right" layers : Res Bool).toOption = some true
  four : (do return (← told3 above).cutBy (← onLeft above) "left" (layers.map (· ++ ".right.outside")) :
    Res Bool).toOption = some true
  five : (do return (← told4 above).cutBy (← behind above) "back" columns : Res Bool).toOption = some true
  six : (do return (← told5 above).cutBy (← inFront above) "front" (columns.map (· ++ ".back.outside")) :
    Res Bool).toOption = some true

end

/-! ### The statements -/

/-- What is said of a cube of side 54 in 27 bodies. The kernel accepts the part `x`, and it has 27 bodies. Each has an
interior point and a volume that is neither zero nor infinite. Together they are the cube, no point is interior to two of
them, and their volumes add up to `54 ^ 3`. -/
def InTwentySeven (x : Res Bodies) : Prop := ∃ b, x = .ok b ∧ b.list.length = 27 ∧
  (∀ y ∈ b.list, (interior y.solid.regular).Nonempty ∧ 0 < volume y.solid.regular ∧ volume y.solid.regular < ⊤) ∧
  ⋃ y ∈ b.list, y.solid.regular = solidCube 27 ∧
  b.list.Pairwise (fun y z => Disjoint (interior y.solid.regular) (interior z.solid.regular)) ∧
  (b.list.map fun y => volume y.solid.regular).sum = ENNReal.ofReal (54 ^ 3)

theorem cube_eq : cube = .ok cubeSolid := feature_eq (by decide +kernel) _

private theorem fit_27 : (27 : Surd).Fit := Surd.fit_ofRat 27

private theorem val_27 : (27 : Surd).val = 27 := by
  rw [show (27 : Surd) = Surd.ofRat 27 from rfl, Surd.val_ofRat]
  norm_num

theorem regular_cubeSolid : cubeSolid.regular = solidCube 27 := by
  rw [cubeSolid, show (vec (-27) (-27) (-27) : P3) = vec (-(27 : Surd)) (-27) (-27) from rfl,
    regular_cube fit_27 (by decide +kernel), val_27]

theorem volume_cubeSolid : volume cubeSolid.regular = ENNReal.ofReal (54 ^ 3) := by
  rw [regular_cubeSolid, volume_solidCube (by norm_num)]
  norm_num

variable {above : Res Solid}

/-- **The Rubik's cube.** Where the tool passes the test, and the 27 points are inside the bodies, the six splits of
`told` make 27 bodies of the cube. -/
theorem told_bodies (h : areTools above = true) (hl : (told above).toOption.any (·.haveInside points) = true) :
    InTwentySeven (told above) := by
  simp only [areTools, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at h
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have come : (told above).Come cubeSolid :=
    Bodies.come_splitAs (Bodies.come_splitAs (Bodies.come_splitAs (Bodies.come_splitAs (Bodies.come_splitAs
      (Bodies.come_splitAs (fun b hb => by obtain rfl := Except.ok.inj hb; exact .one "") (tame_of_ok h1) _ _ _)
      (tame_of_ok h2) _ _ _) (tame_of_ok h3) _ _ _) (tame_of_ok h4) _ _ _) (tame_of_ok h5) _ _ _) (tame_of_ok h6) _ _ _
  obtain ⟨b, e, n, i, w, a, v⟩ := Bodies.of_points come (by rw [volume_cubeSolid]; exact ENNReal.ofReal_lt_top) hl
  exact ⟨b, e, n, i, w.trans regular_cubeSolid, a, v.trans volume_cubeSolid⟩

/-- Whatever bodies the six splits of `run` give, they divide the cube: together they are the cube, no point is interior to
two of them, and their volumes add up to its volume. This does not say that the kernel accepts the part, nor how many
bodies it has. -/
theorem run_divide (h : areTools above = true) : ∀ b, run above = .ok b → b.Divide (solidCube 27) := by
  intro b e
  simp only [areTools, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at h
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have c := Bodies.come_split (Bodies.come_split (Bodies.come_split (Bodies.come_split (Bodies.come_split
    (Bodies.come_first cube_eq (tame_of_ok h1) _ _) (tame_of_ok h2) _ _ _) (tame_of_ok h3) _ _ _)
    (tame_of_ok h4) _ _ _) (tame_of_ok h5) _ _ _) (tame_of_ok h6) _ _ _ b e
  exact regular_cubeSolid ▸ (Spec.splitChain_holds _ b c).1

/-- Where the kernel finds that the tool goes through the bodies that `told` says, `split` gives those bodies. -/
theorem run_eq_told (h : Found above) : run above = told above := by
  have first : up above = told1 above := by
    have e : up above = feature (do (← told0).split (← above) [] "up") "up" := by
      unfold up
      rw [cube_eq]
      rfl
    rw [e]
    exact feature_split_eq rfl h.one _
  exact feature_split_eq (feature_split_eq (feature_split_eq (feature_split_eq (feature_split_eq first h.two _)
    h.three _) h.four _) h.five _) h.six _

/-- So the part that is written with `split` has the 27 bodies too. -/
theorem run_bodies (h : areTools above = true) (hl : (told above).toOption.any (·.haveInside points) = true)
    (hf : Found above) : InTwentySeven (run above) :=
  run_eq_told hf ▸ told_bodies h hl

end Cube27

end LeanKernel
