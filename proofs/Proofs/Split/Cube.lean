import Proofs.RegularPrimitives
import Proofs.Split.Cutters
import Proofs.Split.Each

/-!
# A cube of 27 bodies

A cube of side 54 is split six times by one cutter, turned to each of its six sides. In this file we state what is to hold
of its 27 bodies, and prove it of any cutter for which Lean's kernel works out some tests: how many bodies there are, that none is
empty, that they are together the cube, that no two have an interior point in common, and that their volumes add up to
`54 ^ 3`. The bodies are at rest: nothing is said about turning a layer of them, nor that each is in one piece.

The six splits are written as a file writes them, with `split` (`Cube27.bottom`). Beside it stands the same chain that is told
which bodies the cutter goes through (`Cube27.told`), whose bodies are quickly worked out. The two are the same part where
the kernel finds what `told` says (`Cube27.Goes`). Then `splitEach`, with the six tools in one step (`Cube27.each`), gives these bodies
too, with other names.

## Main definitions

* `LeanKernel.Cube27.bottom`: the cube, split six times by `split`.
* `LeanKernel.Cube27.each`: the cube, split by the six tools in one step.
* `LeanKernel.Cube27.InTwentySeven`: what is said of a cube of 27 bodies.

## Main statements

* `LeanKernel.Cube27.bottom_bodies`: the 27 bodies of `split`, where the tests pass.
* `LeanKernel.Cube27.each_bodies`: the 27 bodies of `splitEach`, where the same tests pass.
* `LeanKernel.Cube27.told_bodies`: the 27 bodies of `told`, where fewer tests pass.
* `LeanKernel.Cube27.bottom_divide`: whatever bodies `split` gives, they divide the cube.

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

variable (cut : P3 → Cutter)

/-! ### The six splits -/

def right : Res Bodies := feature do (← cube).split (cut (vec 1 0 0))
def left : Res Bodies := feature do (← right cut).split (cut (vec (-1) 0 0))
def back : Res Bodies := feature do (← left cut).split (cut (vec 0 1 0))
def front : Res Bodies := feature do (← back cut).split (cut (vec 0 (-1) 0))
def top : Res Bodies := feature do (← front cut).split (cut (vec 0 0 1))
/-- The cube, split by the cutters `cut` along each axis both ways. -/
def bottom : Res Bodies := feature do (← top cut).split (cut (vec 0 0 (-1)))

/-! ### The bodies that each split goes through -/

/-- The names of the three slices, from right to left. -/
def slices : List String := ["right.inside", "right.outside.left.inside", "right.outside.left.outside"]

/-- The names of the nine columns. -/
def columns : List String := slices.flatMap fun n =>
  [n ++ ".back.inside", n ++ ".back.outside.front.inside", n ++ ".back.outside.front.outside"]

def told0 : Res Bodies := .ok ⟨[.of "" cubeSolid]⟩
def told1 : Res Bodies := told0.told (cut (vec 1 0 0)) "right" [""]
def told2 : Res Bodies := (told1 cut).told (cut (vec (-1) 0 0)) "left" ["right.outside"]
def told3 : Res Bodies := (told2 cut).told (cut (vec 0 1 0)) "back" slices
def told4 : Res Bodies := (told3 cut).told (cut (vec 0 (-1) 0)) "front" (slices.map (· ++ ".back.outside"))
def told5 : Res Bodies := (told4 cut).told (cut (vec 0 0 1)) "top" columns
/-- The cube, split six times, each time in the bodies that are named. -/
def told : Res Bodies := (told5 cut).told (cut (vec 0 0 (-1))) "bottom" (columns.map (· ++ ".top.outside"))

/-! ### The tests -/

/-- A point inside each of the 27 bodies, in their order. -/
def points : List P3 :=
  let at_ : List Surd := [20, -20, 0]
  at_.flatMap fun x => at_.flatMap fun y => at_.map fun z => vec x y z

/-- Whether the kernel accepts the six solids that split the cube. -/
def hasTools : Bool :=
  told0.hasTool (cut (vec 1 0 0)) "right" [""] &&
  (told1 cut).hasTool (cut (vec (-1) 0 0)) "left" ["right.outside"] &&
  (told2 cut).hasTool (cut (vec 0 1 0)) "back" slices &&
  (told3 cut).hasTool (cut (vec 0 (-1) 0)) "front" (slices.map (· ++ ".back.outside")) &&
  (told4 cut).hasTool (cut (vec 0 0 1)) "top" columns &&
  (told5 cut).hasTool (cut (vec 0 0 (-1))) "bottom" (columns.map (· ++ ".top.outside"))

/-- Whether the parts have no more bodies than 1, 2, 3, 6, 9 and 18. -/
def hasSizes : Bool :=
  let atMost := fun (x : Res Bodies) (n : ℕ) => x.toOption.all (·.list.length ≤ n)
  atMost told0 1 && atMost (told1 cut) 2 && atMost (told2 cut) 3 && atMost (told3 cut) 6 && atMost (told4 cut) 9 &&
    atMost (told5 cut) 18

/-- The kernel finds, for each split, that the cutter goes through the bodies that are named and through no other. -/
structure Goes : Prop where
  right : ∀ i, i < 1 → told0.cutsAt (cut (vec 1 0 0)) "right" [""] [i] = true
  left : ∀ i, i < 2 → (told1 cut).cutsAt (cut (vec (-1) 0 0)) "left" ["right.outside"] [i] = true
  back : ∀ i, i < 3 → (told2 cut).cutsAt (cut (vec 0 1 0)) "back" slices [i] = true
  front : ∀ i, i < 6 → (told3 cut).cutsAt (cut (vec 0 (-1) 0)) "front" (slices.map (· ++ ".back.outside")) [i] = true
  top : ∀ i, i < 9 → (told4 cut).cutsAt (cut (vec 0 0 1)) "top" columns [i] = true
  bottom : ∀ i, i < 18 →
    (told5 cut).cutsAt (cut (vec 0 0 (-1))) "bottom" (columns.map (· ++ ".top.outside")) [i] = true

end

/-! ### The statements -/

/-- What is said of a cube of side 54 in 27 bodies. The kernel accepts the part `x`, and it has 27 bodies. It
accepts the recipe of each, and each has an interior point and a volume that is neither zero nor infinite. Together they are
the cube, no two have an interior point in common, and their volumes add up to `54 ^ 3`. -/
def InTwentySeven (x : Res Bodies) : Prop := ∃ b, x = .ok b ∧ b.list.length = 27 ∧
  (∀ y ∈ b.list, y.solid.no = none ∧ (interior y.solid.regular).Nonempty ∧
    0 < volume y.solid.regular ∧ volume y.solid.regular < ⊤) ∧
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

variable {cut : P3 → Cutter}

/-- The bodies of `told` are as they should be, where the kernel accepts the tools and the 27 points are inside the
bodies. -/
theorem told_bodies (hc : ∀ a, (cut a).Tame) (ht : hasTools cut = true)
    (hl : (told cut).toOption.any (·.haveInside points) = true) : InTwentySeven (told cut) := by
  simp only [hasTools, Bool.and_eq_true] at ht
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := ht
  have come : (told cut).Come cubeSolid :=
    Bodies.come_told (Bodies.come_told (Bodies.come_told (Bodies.come_told (Bodies.come_told (Bodies.come_told
      (fun b hb => by obtain rfl := Except.ok.inj hb; exact .one "") (hc _) h1) (hc _) h2) (hc _) h3) (hc _) h4)
      (hc _) h5) (hc _) h6
  obtain ⟨b, e, n, i, w, a, v⟩ := Bodies.of_points come (by rw [volume_cubeSolid]; exact ENNReal.ofReal_lt_top) hl
  exact ⟨b, e, n, i, w.trans regular_cubeSolid, a, v.trans volume_cubeSolid⟩

/-- Whatever bodies the six splits give, they divide the cube: together they are the cube, no two have an interior point in
common, and their volumes add up to its volume. This does not say that the kernel accepts the part, nor how many bodies it
has. -/
theorem bottom_divide (hc : ∀ a, (cut a).Tame) : ∀ b, bottom cut = .ok b → b.Divide (solidCube 27) := by
  have first : (right cut).Come cubeSolid := by
    intro c e
    unfold right at e
    rw [cube_eq] at e
    exact Bodies.come_feature (x := (⟨[.of "" cubeSolid]⟩ : Bodies).split (cut (vec 1 0 0)) [] "right")
      (fun d hd => .split _ _ _ (.one "") (hc _) hd) _ c e
  have next : ∀ {x : Res Bodies} (a : P3) (f g : String), x.Come cubeSolid →
      (feature (do (← x).split (cut a) [] f) g).Come cubeSolid := by
    intro x a f g h
    refine Bodies.come_feature (fun d hd => ?_) _
    cases x with
    | error _ => cases hd
    | ok b => exact .split _ _ _ (h b rfl) (hc a) hd
  intro b e
  have c : b.From cubeSolid := next _ _ _ (next _ _ _ (next _ _ _ (next _ _ _ (next _ _ _ first)))) b e
  exact regular_cubeSolid ▸ (Spec.splitChain_holds _ b c).1

/-- Where the kernel finds that the cutter goes through the bodies that `told` names, `split` gives those bodies. -/
theorem bottom_eq_told (ht : hasTools cut = true) (hn : hasSizes cut = true) (h : Goes cut) : bottom cut = told cut := by
  simp only [hasTools, Bool.and_eq_true] at ht
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := ht
  simp only [hasSizes, Bool.and_eq_true] at hn
  obtain ⟨⟨⟨⟨⟨n1, n2⟩, n3⟩, n4⟩, n5⟩, n6⟩ := hn
  have e1 : right cut = told1 cut := by
    unfold right
    rw [cube_eq]
    exact split_eq_told h1 n1 h.right
  have e2 : left cut = told2 cut := by unfold left; rw [e1]; exact split_eq_told h2 n2 h.left
  have e3 : back cut = told3 cut := by unfold back; rw [e2]; exact split_eq_told h3 n3 h.back
  have e4 : front cut = told4 cut := by unfold front; rw [e3]; exact split_eq_told h4 n4 h.front
  have e5 : top cut = told5 cut := by unfold top; rw [e4]; exact split_eq_told h5 n5 h.top
  unfold bottom
  rw [e5]
  exact split_eq_told h6 n6 h.bottom

/-- **A cube in 27 bodies.** Where the tests pass, the cube that is split six times by `split` has 27 bodies, none of them
empty. Together they are the cube, and no two have an interior point in common. -/
theorem bottom_bodies (hc : ∀ a, (cut a).Tame) (ht : hasTools cut = true) (hn : hasSizes cut = true)
    (hl : (told cut).toOption.any (·.haveInside points) = true) (h : Goes cut) : InTwentySeven (bottom cut) :=
  bottom_eq_told ht hn h ▸ told_bodies hc ht hl

/-! ### All six tools in one step -/

section

variable (cut : P3 → Cutter)

/-- The six tools, each with a name. -/
def ways : List (String × Cutter) :=
  [("right", cut (vec 1 0 0)), ("left", cut (vec (-1) 0 0)), ("back", cut (vec 0 1 0)), ("front", cut (vec 0 (-1) 0)),
    ("top", cut (vec 0 0 1)), ("bottom", cut (vec 0 0 (-1)))]

/-- The cube, split by the six tools in one step. -/
def each : Res Bodies := feature do (← cube).splitEach (ways cut)

/-- For each step of `told`, through which of the bodies with the names `l` it goes. -/
def flags : List (String × List String) → List String → List (List Bool)
  | [], _ => []
  | (f, through) :: steps, l => let m := l.map through.contains; m :: flags steps (Bodies.partedNames f l m)

/-- The steps of `told`. -/
def steps : List (String × List String) :=
  [("right", [""]), ("left", ["right.outside"]), ("back", slices), ("front", slices.map (· ++ ".back.outside")), ("top", columns),
    ("bottom", columns.map (· ++ ".top.outside"))]

end

private theorem step_of_told {x : Res Bodies} {tool : Cutter} {f : String} {through : List String} {n : ℕ} {d e : Bodies}
    {ks : List Cutter} {r : List (String × List String)} (ht : x.hasTool tool f through = true)
    (hn : x.toOption.all (·.list.length ≤ n) = true) (hl : ∀ i, i < n → x.cutsAt tool f through [i] = true)
    (hd : x.told tool f through = .ok d) (h : d.Splits ks (flags r d.names) e) :
    ∃ b, x = .ok b ∧ b.Splits (tool :: ks) (flags ((f, through) :: r) b.names) e := by
  cases x with
  | error _ => cases ht
  | ok b =>
    obtain ⟨t, p, k⟩ := Res.passes ht (by simpa [Except.toOption] using hn) hl
    rw [Res.told_eq p k] at hd
    have m : b.list.map (·.through t) = b.names.map through.contains := by
      unfold Bodies.names
      rw [List.map_map]
      exact List.map_congr_left k
    refine ⟨b, rfl, ?_⟩
    have s := Bodies.Splits.cons f p (Bodies.alike_feature hd) h
    rw [Bodies.names_told hd, m] at s
    exact s

/-- Where the kernel finds that the cutter goes through the bodies that `told` names, the six tools in one step give the bodies of
`told` but for names. -/
theorem each_alike_told (ht : hasTools cut = true) (hn : hasSizes cut = true) (h : Goes cut) {d : Bodies} (hd : told cut = .ok d)
    (hr : ∀ y ∈ d.list, y.solid.refusal? = none) : ∃ b, each cut = .ok b ∧ b.Alike d := by
  simp only [hasTools, Bool.and_eq_true] at ht
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := ht
  simp only [hasSizes, Bool.and_eq_true] at hn
  obtain ⟨⟨⟨⟨⟨n1, n2⟩, n3⟩, n4⟩, n5⟩, n6⟩ := hn
  obtain ⟨b5, e5, s5⟩ := step_of_told (r := []) h6 n6 h.bottom hd (.nil d)
  obtain ⟨b4, e4, s4⟩ := step_of_told h5 n5 h.top e5 s5
  obtain ⟨b3, e3, s3⟩ := step_of_told h4 n4 h.front e4 s4
  obtain ⟨b2, e2, s2⟩ := step_of_told h3 n3 h.back e3 s3
  obtain ⟨b1, e1, s1⟩ := step_of_told h2 n2 h.left e2 s2
  obtain ⟨b0, e0, s0⟩ := step_of_told h1 n1 h.right e1 s1
  obtain rfl := Except.ok.inj e0
  have names : Bodies.tells "each" ["right", "left", "back", "front", "top", "bottom"] [""] (flags steps [""]) = true := by
    decide +kernel
  obtain ⟨c, hc, a⟩ := Bodies.splitEach_of_splits (tools := ways cut) s0 names
  obtain ⟨b, hb⟩ := Bodies.exists_feature (b := c) (fun x hx => by
    obtain ⟨y, hy, k, -⟩ := a.exists_of_mem hx
    rw [← Solid.refusal?_bare, k, Solid.refusal?_bare]
    exact hr y hy) "each"
  refine ⟨b, ?_, (Bodies.alike_feature hb).symm.trans a⟩
  unfold each
  rw [cube_eq]
  change feature ((Bodies.mk [.of "" cubeSolid]).splitEach (ways cut) [] "each") "each" = _
  rw [hc, hb]

/-- What is said of a cube of 27 bodies does not depend on names. -/
theorem InTwentySeven.of_alike {b d : Bodies} (h : InTwentySeven (.ok d)) (a : b.Alike d) : InTwentySeven (.ok b) := by
  obtain ⟨d', e, n, i, w, p, v⟩ := h
  obtain rfl := Except.ok.inj e
  have k := a.divide (A := solidCube 27) ⟨w, p, by rw [v, ← regular_cubeSolid, volume_cubeSolid]⟩
  refine ⟨b, rfl, (List.Forall₂.length_eq a).trans n, fun x hx => ?_, k.whole, k.apart, k.volume.trans ?_⟩
  · obtain ⟨y, hy, z, -⟩ := a.exists_of_mem hx
    rw [Solid.regular_congr z, ← Solid.no_bare, z, Solid.no_bare]
    exact i y hy
  · rw [← regular_cubeSolid, volume_cubeSolid]

/-- **A cube in 27 bodies, by six tools in one step.** Where the tests pass that `bottom_bodies` asks for, the cube that `splitEach`
splits by the six tools has 27 bodies, none of them empty. Together they are the cube, and no two have an interior point in common. -/
theorem each_bodies (hc : ∀ a, (cut a).Tame) (ht : hasTools cut = true) (hn : hasSizes cut = true)
    (hl : (told cut).toOption.any (·.haveInside points) = true) (h : Goes cut) : InTwentySeven (each cut) := by
  have t := told_bodies hc ht hl
  obtain ⟨d, e, -, i, -⟩ := id t
  obtain ⟨b, hb, a⟩ := each_alike_told ht hn h e fun y hy => Solid.refusal?_of_no (i y hy).1
  rw [e] at t
  rw [hb]
  exact t.of_alike a

end Cube27

end LeanKernel
