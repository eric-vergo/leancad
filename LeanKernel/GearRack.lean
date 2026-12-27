import LeanKernel.GearSpec

/-!
# Racks with plane faces

A tooth narrows linearly above the pitch line. The two outer flanks bound the blank.
The spaces cut between them have the opposite slope. Each space has its own name even
though the bottoms of all the spaces lie in one plane.

In a section at height `z` every point has moved by the same amount along the pitch line.
The sides therefore stay planar. A double rack uses two such shears, equal at the join.

## Main definitions

* `LeanKernel.Gear.Spec.rackSolid`: a rack from its record.

## Tags

gear, rack, helical, herringbone
-/

namespace LeanKernel.Gear
open Solid

/-- The section in the plane at height zero, and how fast it moves with height. -/
structure RackProfile where
  pitch : Surd
  half : Surd
  tip : Surd
  root : Surd
  slope : Surd
  lean : Surd

/-- Use the enclosures for a module of one with no play, then scale and subtract the
play in exact arithmetic. Where roots express the angles, keep them too. -/
def Spec.rackProfile (g : Spec) (unit : Flat) : RackProfile :=
  let pitch := g.module * Surd.ofRat unit.pitch.mid
  let helix := rooted g.angle
  let lean := match helix with
    | some (c, s) => -Surd.ofRat g.sign * s / c
    | none => Surd.ofRat unit.lean.mid
  let slope := match rooted g.pressure, helix with
    | some (c, s), some (h, _) => s / (c * h)
    | _, _ => Surd.ofRat unit.slope.mid
  { pitch, half := (pitch - g.backlash) / 4, slope, lean
    tip := g.module * Surd.ofRat above, root := -g.module * Surd.ofRat below }

/-- The distance from the centre line of a tooth to its flank at `y`. -/
def RackProfile.halfAt (p : RackProfile) (y : Surd) : Surd := p.half - p.slope * y

/-- A tooth has a tip, and where there are two teeth there is a space down to the root. -/
def RackProfile.fits (p : RackProfile) (n : Nat) : Prop :=
  (p.halfAt p.tip).sign > 0 ∧ (n > 1 → (2 * p.halfAt p.root).lt p.pitch = true)

instance (p : RackProfile) (n : Nat) : Decidable (p.fits n) := by
  unfold RackProfile.fits
  infer_instance

/-- An empty name is for an internal plane. -/
private def planes (name : String) (walls : List (Surf × String)) (box : Box) : Solid :=
  let names := walls.filterMap fun (t, label) =>
    if label.isEmpty then none else some (t, [s!"{name}.{label}"])
  note { named := true, sides := names } (prim (walls.map (·.1, false)) (some box))

/-- One stretch where each tooth moves by `a + b z` along the rack. At either end of the
stretch, `x ± r` bounds the part horizontally before it moves. -/
private def RackProfile.stretch (p : RackProfile) (g : Spec) (under : Surd) (name part : String)
    (lo hi a b : Surd) : Solid :=
  let box := fun (x r y : Surd) =>
    let atZ := fun (z : Surd) =>
      let c := x + a + b * z
      (Box.point (vec (c - r) y z)).join (Box.point (vec (c + r) p.tip z))
    (atZ lo).join (atZ hi)
  let caps := [(Surf.plane (vec 0 0 (-1)) (-lo), if lo.isZero then "bottom" else ""),
    (Surf.plane (vec 0 0 1) hi, if hi == g.width then "top" else "")]
  let reach := Surd.ofRat (g.teeth - 1 : Nat) * p.pitch / 2
  let edge := reach + p.halfAt p.root
  let back := p.root - under
  let blank := planes name ([
    (.plane (vec 0 (-1) 0) (-back), "back"),
    (.plane (vec 0 1 0) p.tip, "tip"),
    (.plane (vec (-1) 0 b) (edge - a), "start"),
    (.plane (vec 1 0 (-b)) (edge + a), "end"),
    (.plane (vec (-1) p.slope b) (reach + p.half - a), s!"flank.1.right{part}"),
    (.plane (vec 1 p.slope (-b)) (reach + p.half + a), s!"flank.{g.teeth}.left{part}")] ++ caps)
    (box 0 edge back)
  let gap := fun (j : Nat) =>
    let x := (Surd.ofRat j + 1 / 2) * p.pitch - reach
    let half := p.pitch / 2 - p.half
    planes name ([
      (.plane (vec 0 (-1) 0) (-p.root), s!"root.{j + 1}{part}"),
      (.plane (vec 0 1 0) p.tip, ""),
      (.plane (vec (-1) (-p.slope) b) (half - x - a), s!"flank.{j + 1}.left{part}"),
      (.plane (vec 1 (-p.slope) (-b)) (half + x + a), s!"flank.{j + 2}.right{part}")] ++ caps)
      (box x (p.pitch / 2 - p.halfAt p.tip) p.root)
  cuts blank ((List.range (g.teeth - 1)).map gap)

/-- The rack has exact plane faces for the chosen pitch. Even for straight teeth the
pitch contains π, so its mark must record the rounding of the pitch. -/
private def RackProfile.solid (p : RackProfile) (g : Spec) (under : Surd) (name : String) : Solid :=
  let make := p.stretch g under name
  let shape := if g.double then
      make ".lower" 0 (g.width / 2) 0 p.lean ∪
      make ".upper" (g.width / 2) g.width (p.lean * g.width) (-p.lean)
    else make "" 0 g.width 0 p.lean
  let remarks := ["the rack has plane faces. Its pitch and any slopes not given by rooted are rounded"]
  note { mark := .rounded, whole := true, remarks } shape

/-- Make the rack for the given numbers, with `name` before each face name. -/
def Spec.rackSolid (g : Spec) (name : String) : Res Solid :=
  match g.checked with
  | .error e => .error e
  | .ok s =>
    match s.kind, ({ s with module := 1, backlash := 0 } : Spec).flat with
    | .rack under, some f =>
      let p := s.rackProfile f
      if p.fits s.teeth then .ok (p.solid s under name)
      else refuse .invalid "the rack needs a flat tip and a space between neighbouring roots"
    | _, _ => refuse .invalid "a rack needs a height under its teeth"

private theorem cuts_exact (s : Solid) (l : List Solid) (hs : s.exactness = .exact)
    (hl : ∀ t ∈ l, t.exactness = .exact) : (cuts s l).exactness = .exact := by
  induction l generalizing s with
  | nil => exact hs
  | cons t l ih =>
    rw [List.forall_mem_cons] at hl
    apply ih (s \ t) _ hl.2
    rw [show s \ t = Solid.diff s t from rfl, Solid.exactness, hs, hl.1]
    rfl

private theorem RackProfile.stretch_exact (p : RackProfile) (g : Spec) (under : Surd)
    (name part : String) (lo hi a b : Surd) :
    (p.stretch g under name part lo hi a b).exactness = .exact := by
  unfold stretch
  apply cuts_exact _ _ rfl
  intro t ht
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp ht
  rfl

private theorem RackProfile.solid_mark (p : RackProfile) (g : Spec) (under : Surd) (name : String) :
    (p.solid g under name).exactness = .rounded := by
  simp only [solid, Solid.exactness]
  split
  · change Exactness.rounded.min (Solid.union _ _).exactness = _
    rw [Solid.exactness, stretch_exact, stretch_exact]
    rfl
  · rw [stretch_exact]
    rfl

/-- The numeric checks and the two section inequalities suffice for construction. -/
theorem Spec.rackSolid_of_checked (g : Spec) (under : Surd) (f : Flat) (name : String)
    (checked : g.checked = .ok g) (kind : g.kind = .rack under)
    (sizes : ({ g with module := 1, backlash := 0 } : Spec).flat = some f)
    (tip : ((g.rackProfile f).halfAt (g.rackProfile f).tip).sign > 0)
    (space : g.teeth > 1 →
      (2 * (g.rackProfile f).halfAt (g.rackProfile f).root).lt (g.rackProfile f).pitch = true) :
    ∃ s, g.rackSolid name = .ok s ∧ s.exactness = .rounded := by
  have fits : (g.rackProfile f).fits g.teeth := ⟨tip, space⟩
  exact ⟨(g.rackProfile f).solid g under name,
    by simp only [rackSolid, checked, sizes]; simp only [kind, ite_eq_left fits],
    RackProfile.solid_mark ..⟩

/-- Every successful rack reports the rounding of the pitch. -/
theorem Spec.rackSolid_mark (g : Spec) (name : String) (s : Solid)
    (h : g.rackSolid name = .ok s) : s.exactness = .rounded := by
  unfold rackSolid at h
  split at h
  · contradiction
  · split at h
    · dsimp only at h
      split at h
      · cases h
        exact RackProfile.solid_mark ..
      · contradiction
    · contradiction

end LeanKernel.Gear
