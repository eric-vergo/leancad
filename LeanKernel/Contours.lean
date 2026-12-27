import LeanKernel.Edit

/-!
# Polygonal contours with holes

A contour is a polygon closed from its last vertex to its first. The filled part is where the
sum of the winding numbers is nonzero. For instance, drawing a smaller square in the same
direction as the square around it adds no boundary. Reversing just one gives a hole.

`Solid.outlines` arranges disjoint simple contours into components. Each has its material on
the left, as for a planar face seen from outside. Subtract a component's holes from its rim
before joining the components, so that an island in a hole survives the subtraction.

## Tags

polygon, winding number, hole, outline
-/

namespace LeanKernel.Solid

/-- One connected piece of a planar outline, with its holes. -/
structure Perforated where
  /-- Its outer contour, counterclockwise. -/
  rim : List P2
  /-- Its inner contours, clockwise. -/
  holes : List (List P2)
deriving BEq

namespace Contour

/-- Signed crossings of the rightward ray from `p` by `l`. The point must be off the contour.
As in `Planar.crossing` in `Proofs.Winding`, count a lower end and omit an upper end. -/
def winding (l : List P2) (p : P2) : Int :=
  (Solid.sides l).foldl (init := 0) fun n (a, b) =>
    if a.2.le p.2 then
      if p.2.lt b.2 && Solid.left a b p > 0 then n + 1 else n
    else if !p.2.lt b.2 && Solid.left a b p < 0 then n - 1 else n

/-- Whether two contours miss one another, including at their corners. -/
def apart (l m : List P2) : Bool :=
  let sides := Solid.sides m
  (Solid.sides l).all fun (a, b) => sides.all fun (c, d) => (segmentsMeet a b c d).isEmpty

/-- The winding just outside `l`. The other contours miss it, so one vertex suffices. -/
def outside (all : List (List P2)) (l : List P2) : Int :=
  match l with
  | [] => 0
  | p :: _ => all.foldl (init := 0) fun n m =>
    if m.head? == some p then n else n + winding m p

/-- The outside rims and holes, both with material on the left. Going in across a contour
adds the sign of its area to the winding number. Only changes to or from zero matter. -/
def borders (all : List (List P2)) : List (List P2) × List (List P2) :=
  let marked := all.map fun l => (l, outside all l)
  let rims := marked.filterMap fun (l, n) => if n = 0 then some (ccw l) else none
  let holes := marked.filterMap fun (l, n) =>
    if n + (twiceArea l).sign = 0 then some (ccw l).reverse else none
  let sized := rims.map fun l => (twiceArea l, l)
  ((sorted (fun l m => m.1.le l.1) sized).map Prod.snd, holes)

/-- The first rim enclosing a hole, searching from the smallest area up, as for the planar
loops of a STEP face. -/
def home (smallFirst : List (List P2)) (hole : List P2) : Option (List P2) :=
  smallFirst.find? fun l => hole.head?.any fun p => winding l p == 1

/-- Whether each of two holes is outside the other. -/
def beside (l m : List P2) : Bool :=
  (l.all fun p => winding m p == 0) && m.all fun p => winding l p == 0

/-- The signs and nesting of a planar component, checked after orienting its contours. -/
def ordered (o : Perforated) : Bool :=
  (twiceArea o.rim).sign > 0 &&
    (o.holes.all fun h => (twiceArea h).sign < 0 && h.all fun p => winding o.rim p == 1) &&
    decide (o.holes.Pairwise fun h k => beside h k = true)

/-- Pair the holes with their smallest enclosing rims once, before collecting them in order. -/
def grouped (rims holes : List (List P2)) : Res (List Perforated) :=
  let smallFirst := rims.reverse
  let placed := holes.map fun h => (home smallFirst h, h)
  if placed.all (·.1.isSome) then
    let parts := rims.map fun l =>
      (⟨l, (placed.filter fun a => a.1 = some l).map Prod.snd⟩ : Perforated)
    if parts.all ordered then .ok parts
    else refuse .undecided "the direction or nesting of the contours"
  else refuse .undecided "a hole without a surrounding contour"

end Contour

open Contour

/-- Group the polygonal contours of a nonzero fill, in decreasing order of outer area.
Consecutive repetitions and a repeated closing point are allowed. Crossings and touches are
refused. An empty input has no components. -/
def outlines (contours : List (List P2)) : Res (List Perforated) :=
  let all := contours.map tidied
  if all.any fun l => (twiceArea l).isZero then
    refuse .invalid "a contour whose signed area is zero"
  else if all.any fun l => (crossed l).isSome then
    refuse .invalid "a contour that crosses or touches itself"
  else if ¬all.Pairwise (fun l m => apart l m = true) then
    refuse .unsupported "two contours that cross or touch"
  else
    let b := borders all
    grouped b.1 b.2

namespace Perforated

/-- Draw up the rim and cut its own holes through it. Join the results for separate pieces. -/
def extrude (o : Perforated) (lo hi : Surd) : Solid :=
  cuts (Solid.extrude o.rim lo hi) (o.holes.map fun h => Solid.extrude h lo hi)

/-- The planar winding conditions on one component. Its rim goes counterclockwise and
surrounds every corner of every clockwise hole once. No hole surrounds another. -/
def Nested (o : Perforated) : Prop :=
  0 < (twiceArea o.rim).sign ∧
  (∀ h ∈ o.holes, (twiceArea h).sign < 0 ∧ ∀ p ∈ h, winding o.rim p = 1) ∧
  o.holes.Pairwise fun h k => (∀ p ∈ h, winding k p = 0) ∧ (∀ p ∈ k, winding h p = 0)

end Perforated

/-- Each rim occurs in order, with precisely the holes assigned to it, in their original order.
Every hole has a home, even if its rim is an island inside another hole. -/
def Contour.Assigned (rims holes : List (List P2)) (os : List Perforated) : Prop :=
  os.map Perforated.rim = rims ∧
  (∀ o ∈ os, o.Nested ∧ o.holes = holes.filter fun h => home rims.reverse h = some o.rim) ∧
  ∀ h ∈ holes, ∃ o ∈ os, h ∈ o.holes

/-- Every accepted contour is simple, and separate from the others. The output accounts for
all the boundaries selected by changes between zero and nonzero winding. -/
def OutlinesCorrect : Prop :=
  ∀ (cs : List (List P2)) (os : List Perforated), outlines cs = .ok os →
    let all := cs.map tidied
    let b := borders all
    (∀ l ∈ all, (twiceArea l).isZero = false ∧ crossed l = none) ∧
    all.Pairwise (fun l m => apart l m = true) ∧ Assigned b.1 b.2 os

private theorem nested_of_ordered {o : Perforated} (h : ordered o = true) : o.Nested := by
  simpa only [ordered, Perforated.Nested, Bool.and_eq_true, List.all_eq_true, beq_iff_eq,
    decide_eq_true_eq, beside, and_assoc] using h

private theorem holes_eq (rs hs : List (List P2)) (r : List P2) :
    (((hs.map fun h => (home rs h, h)).filter fun a => a.1 = some r).map Prod.snd) =
      hs.filter fun h => home rs h = some r := by
  induction hs with
  | nil => rfl
  | cons h hs ih =>
    simp only [List.map_cons, List.filter_cons]
    split <;> simp only [List.map_cons, ih]

private theorem grouped_correct {rs hs : List (List P2)} {os : List Perforated}
    (h : grouped rs hs = .ok os) : Assigned rs hs os := by
  simp only [grouped] at h
  split at h
  · rename_i placed
    split at h
    · rename_i checked
      cases h
      refine ⟨by simp [List.map_map, Function.comp_def], ?_, ?_⟩
      · intro o ho
        refine ⟨nested_of_ordered (List.all_eq_true.mp checked o ho), ?_⟩
        obtain ⟨r, _, rfl⟩ := List.mem_map.mp ho
        exact holes_eq rs.reverse hs r
      · intro k hk
        have has : (home rs.reverse k).isSome = true :=
          List.all_eq_true.mp placed _ (List.mem_map_of_mem hk)
        obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp has
        have mem : r ∈ rs := List.mem_reverse.mp (List.mem_of_find?_eq_some hr)
        refine ⟨_, List.mem_map_of_mem mem, ?_⟩
        change k ∈ ((hs.map fun h => (home rs.reverse h, h)).filter
          fun a => a.1 = some r).map Prod.snd
        rw [holes_eq]
        exact List.mem_filter.mpr ⟨hk, decide_eq_true hr⟩
    · cases h
  · cases h

/-- Successful grouping preserves the active rims and holes, with their orientation and
nesting determined by signed area and ray crossings. -/
theorem outlines_correct : OutlinesCorrect := by
  intro cs os h
  simp only [outlines] at h
  split at h
  · cases h
  rename_i area
  split at h
  · cases h
  rename_i simple
  split at h
  · cases h
  rename_i separate
  refine ⟨?_, Decidable.byContradiction separate, grouped_correct h⟩
  intro l hl
  constructor
  · cases az : (twiceArea l).isZero with
    | false => rfl
    | true => exact False.elim (area (List.any_eq_true.mpr ⟨l, hl, az⟩))
  · cases cr : crossed l with
    | none => rfl
    | some _ => exact False.elim (simple (List.any_eq_true.mpr ⟨l, hl, by simp [cr]⟩))

/-- From the input alone, a rim starts at winding zero and a hole ends there. The output
keeps all such rims with multiplicity and assigns precisely those holes. -/
def FillTransitions : Prop :=
  ∀ (cs : List (List P2)) (os : List Perforated), outlines cs = .ok os →
    let all := cs.map tidied
    let entering := all.filter fun l => outside all l = 0
    let leaving := all.filter fun l => outside all l + (twiceArea l).sign = 0
    (os.map Perforated.rim).Perm (entering.map ccw) ∧
    Assigned (os.map Perforated.rim) (leaving.map fun l => (ccw l).reverse) os

private theorem perm_put {α : Type} (le : α → α → Bool) (a : α) (l : List α) :
    (sorted.put le a l).Perm (a :: l) := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons b l ih =>
    simp only [sorted.put]
    split
    · exact List.Perm.refl _
    · exact (ih.cons b).trans (.swap a b l)

private theorem perm_sorted {α : Type} (le : α → α → Bool) (l : List α) :
    (sorted le l).Perm l := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons a l ih => exact (perm_put le a (sorted le l)).trans (ih.cons a)

private theorem select_marked (all ls : List (List P2)) :
    let marked := ls.map fun l => (l, outside all l)
    (marked.filterMap fun (l, n) => if n = 0 then some (ccw l) else none) =
      (ls.filter fun l => outside all l = 0).map ccw ∧
    (marked.filterMap fun (l, n) =>
      if n + (twiceArea l).sign = 0 then some (ccw l).reverse else none) =
      (ls.filter fun l => outside all l + (twiceArea l).sign = 0).map fun l => (ccw l).reverse := by
  induction ls with
  | nil => exact ⟨rfl, rfl⟩
  | cons l ls ih =>
    simp only [List.map_cons, List.filterMap_cons, List.filter_cons, decide_eq_true_eq]
    constructor
    · rw [ih.1]
      by_cases h : outside all l = 0
      · simp only [ite_eq_left h, List.map_cons]
      · simp only [ite_eq_right h]
    · rw [ih.2]
      by_cases h : outside all l + (twiceArea l).sign = 0
      · simp only [ite_eq_left h, List.map_cons]
      · simp only [ite_eq_right h]

/-- Sorting the outer contours loses none, including those with equal area. The hole list
is selected from the input by cancellation of the winding number. -/
theorem fill_transitions : FillTransitions := by
  intro cs os h
  have ha := (outlines_correct cs os h).2.2
  let all := cs.map tidied
  obtain ⟨enter, leave⟩ := select_marked all all
  constructor
  · rw [ha.1]
    simp only [borders]
    rw [enter]
    have perm := perm_sorted (fun l m : Surd × List P2 => m.1.le l.1)
      (((all.filter fun l => outside all l = 0).map ccw).map fun l => (twiceArea l, l))
    simpa [List.map_map, Function.comp_def, all] using perm.map Prod.snd
  · rw [ha.1, ← leave]
    exact ha

end LeanKernel.Solid
