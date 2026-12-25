import Examples.Features.TurningCube
import Proofs.Split.Cutters

/-!
# What a file says of the bodies of its splits

A file starts with one solid and splits it, as often as it likes. In this file we make one line of the proof that the bodies
are together the solid, that no two of them have an interior point in common, and that their volumes add up to its volume:

    theorem front_divides : front.Divides cube := by split_chain

It works out no body and no boundary, so its cost grows with the number of splits and not with the number of bodies. It is
about the bodies of a part that the kernel accepts, and says that the solid is accepted then too. It says neither that the
kernel accepts the part, nor how many bodies there are, nor that none is empty. Where Lean's kernel can evaluate the part,
`Res.Divides.of_isOk` with `by decide +kernel` shows that it is accepted.

The tactic `split_chain` reads the definitions of the part back to the solid. Each definition between has to be one step that splits the
one before, with `split` or with `splitEach`, by cutters of the kinds that `tame_cutter` knows. Otherwise a goal is left that shows the
step. A package with cutters of its own adds them with `macro_rules`.

After `keep` or `without` the bodies need not be the whole solid. Of them the same line proves less: they lie in the solid, no two have an
interior point in common, and their volumes add up to at most its volume.

    theorem kept_within : kept.Within cube := by split_chain

## Main definitions

* `LeanKernel.Res.Divides`: the bodies of a part divide a solid.
* `LeanKernel.Res.Within`: the bodies of a part are within a solid.
* `LeanKernel.Res.SplitFrom`: a part comes from a solid by splits.

## Main statements

* `LeanKernel.Res.SplitFrom.divides`: the bodies of a part that comes from a solid by splits divide it.
* `LeanKernel.Res.Divides.of_isOk`: the same as a statement that there are such bodies, for a part that is not refused.
* `LeanKernel.Examples.turningCube_divides`: an example.

## Tags

split, body, volume, partition, tactic
-/

namespace LeanKernel

open Spec (IsArc)

instance : DecidablePred IsArc := fun l => by
  cases l <;> first | exact isTrue trivial | exact isFalse id

/-- Where the part `x` is not refused, neither is the solid `base`, and the bodies of `x` divide it: they are together the solid,
no two have an interior point in common, and their volumes add up to its volume. For a part that is refused this says
nothing; `Res.Divides.of_isOk` takes the evidence that it is not. -/
def Res.Divides (x : Res Bodies) (base : Res Solid) : Prop :=
  ∀ b, x = .ok b → ∃ s, base = .ok s ∧ b.Divide s.regular

/-- Where the part `x` is not refused, neither is the solid `base`, and the bodies of `x` are within it: they lie in the solid, no two have
an interior point in common, and their volumes add up to at most its volume. That they are the whole solid is not said. -/
def Res.Within (x : Res Bodies) (base : Res Solid) : Prop :=
  ∀ b, x = .ok b → ∃ s, base = .ok s ∧ b.Within s.regular

/-- The part `x` comes from the solid `base` by splits with tame cutters, where it is not refused. -/
def Res.SplitFrom (x : Res Bodies) (base : Res Solid) : Prop := ∀ b, x = .ok b → ∃ s, base = .ok s ∧ b.From s

/-- A part that is not refused has bodies, and they divide the solid that it is made of, which is not refused either. -/
theorem Res.Divides.of_isOk {x : Res Bodies} {base : Res Solid} (h : x.Divides base) (hx : x.isOk = true) :
    ∃ b s, x = .ok b ∧ base = .ok s ∧ b.Divide s.regular := by
  cases x with
  | error _ => cases hx
  | ok b =>
    obtain ⟨s, hs, d⟩ := h b rfl
    exact ⟨b, s, rfl, hs, d⟩

/-- A part that is not refused has bodies, and they are within the solid that it is made of, which is not refused either. -/
theorem Res.Within.of_isOk {x : Res Bodies} {base : Res Solid} (h : x.Within base) (hx : x.isOk = true) :
    ∃ b s, x = .ok b ∧ base = .ok s ∧ b.Within s.regular := by
  cases x with
  | error _ => cases hx
  | ok b =>
    obtain ⟨s, hs, d⟩ := h b rfl
    exact ⟨b, s, rfl, hs, d⟩

namespace Res.SplitFrom

variable {α : Type} {x : Res Bodies} {base : Res Solid} {k : Res α} {g : α → Cutter}

/-- The bodies of a part that comes from a solid by splits divide it. -/
theorem divides (h : x.SplitFrom base) : x.Divides base := by
  intro b hb
  obtain ⟨s, hs, f⟩ := h b hb
  exact ⟨s, hs, (Spec.splitChain_holds _ b f).1⟩

private theorem of_bind {β γ : Type} {y : Res β} {f : β → Res γ} {c : γ} (h : (y >>= f) = .ok c) :
    ∃ a, y = .ok a ∧ f a = .ok c := by
  cases y with
  | error _ => cases h
  | ok a => exact ⟨a, rfl, h⟩

/-- The names of a feature change nothing. -/
theorem feature (h : x.SplitFrom base) (name : String) : (LeanKernel.feature x name).SplitFrom base := by
  intro c e
  cases x with
  | error _ => cases e
  | ok b =>
    obtain ⟨s, hs, f⟩ := h b rfl
    exact ⟨s, hs, f.feature name e⟩

/-- The first split, by a cutter that is written out. -/
theorem first {c : Cutter} {f : String} (hc : c.Tame) : (do (← base).split c f : Res Bodies).SplitFrom base := by
  intro d e
  obtain ⟨s, hs, e⟩ := of_bind e
  exact ⟨s, hs, .split c [] f (.one "") hc e⟩

/-- The first split, by a cutter that can be refused. -/
theorem firstOf {f : String} (hc : ∀ t, k = .ok t → (g t).Tame) :
    (do (← base).split (g (← k)) f : Res Bodies).SplitFrom base := by
  intro d e
  obtain ⟨s, hs, e⟩ := of_bind e
  obtain ⟨t, ht, e⟩ := of_bind e
  exact ⟨s, hs, .split (g t) [] f (.one "") (hc t ht) e⟩

/-- A further split, by a cutter that is written out. -/
theorem split {c : Cutter} {only : List String} {f : String} (h : x.SplitFrom base) (hc : c.Tame) :
    (do (← x).split c only f : Res Bodies).SplitFrom base := by
  intro d e
  obtain ⟨b, hb, e⟩ := of_bind e
  obtain ⟨s, hs, r⟩ := h b hb
  exact ⟨s, hs, .split c only f r hc e⟩

/-- A further split, by a cutter that can be refused. -/
theorem splitOf {only : List String} {f : String} (h : x.SplitFrom base) (hc : ∀ t, k = .ok t → (g t).Tame) :
    (do (← x).split (g (← k)) only f : Res Bodies).SplitFrom base := by
  intro d e
  obtain ⟨b, hb, e⟩ := of_bind e
  obtain ⟨t, ht, e⟩ := of_bind e
  obtain ⟨s, hs, r⟩ := h b hb
  exact ⟨s, hs, .split (g t) only f r (hc t ht) e⟩

/-- A step that takes the solid, whatever it does then. -/
theorem firstStep {f : Solid → Res Bodies} (h : ∀ s, (f s).Come s) : (base >>= f).SplitFrom base := by
  intro d e
  obtain ⟨s, hs, e⟩ := of_bind e
  exact ⟨s, hs, h s d e⟩

/-- A step that takes the bodies before it, whatever it does then. -/
theorem nextStep {f : Bodies → Res Bodies} (h : x.SplitFrom base) (hf : ∀ s b, b.From s → (f b).Come s) :
    (x >>= f).SplitFrom base := by
  intro d e
  obtain ⟨b, hb, e⟩ := of_bind e
  obtain ⟨s, hs, r⟩ := h b hb
  exact ⟨s, hs, hf s b r d e⟩

/-- A step that takes a solid to split by. -/
theorem takeSolid {s : Solid} {k : Res Solid} {f : Solid → Res Bodies} (hk : ∀ t, k = .ok t → Cutter.Tame t)
    (hf : ∀ t : Solid, Cutter.Tame t → (f t).Come s) : (k >>= f).Come s := by
  intro d e
  obtain ⟨t, ht, e⟩ := of_bind e
  exact hf t (hk t ht) d e

/-- A step that takes a cutter. -/
theorem takeCutter {s : Solid} {k : Res Cutter} {f : Cutter → Res Bodies} (hk : ∀ t, k = .ok t → t.Tame)
    (hf : ∀ t, t.Tame → (f t).Come s) : (k >>= f).Come s := by
  intro d e
  obtain ⟨t, ht, e⟩ := of_bind e
  exact hf t (hk t ht) d e

/-- A step that takes several cutters at once. -/
theorem takeCutters {s : Solid} {k : Res (List (String × Cutter))} {f : List (String × Cutter) → Res Bodies}
    (hk : ∀ l, k = .ok l → Cutter.AllTame l) (hf : ∀ l, Cutter.AllTame l → (f l).Come s) : (k >>= f).Come s := by
  intro d e
  obtain ⟨t, ht, e⟩ := of_bind e
  exact hf t (hk t ht) d e

end Res.SplitFrom

namespace Res.Within

variable {x : Res Bodies} {base : Res Solid}

private theorem step {f : Bodies → Res Bodies} (h : x.Within base) (hf : ∀ b c, f b = .ok c → c.list.Sublist b.list) :
    (x >>= f).Within base := by
  intro c e
  cases x with
  | error _ => cases e
  | ok b =>
    obtain ⟨s, hs, w⟩ := h b rfl
    exact ⟨s, hs, w.of_sublist (hf b c e)⟩

/-- The bodies of a part that comes from a solid by splits are within it. -/
theorem of_splitFrom (h : x.SplitFrom base) : x.Within base := fun b hb => by
  obtain ⟨s, hs, d⟩ := h.divides b hb
  exact ⟨s, hs, d.within⟩

/-- The names of a feature change nothing. -/
theorem feature (h : x.Within base) (name : String) : (LeanKernel.feature x name).Within base := by
  intro c e
  cases x with
  | error _ => cases e
  | ok b =>
    obtain ⟨s, hs, w⟩ := h b rfl
    exact ⟨s, hs, w.feature e⟩

/-- The bodies that are kept. -/
theorem keep (h : x.Within base) (l : List String) : (do (← x).keep l : Res Bodies).Within base :=
  step h fun b c e => (Spec.keepBodies_holds b c l e).1 ▸ List.filter_sublist

/-- The bodies that are left where some are left out. -/
theorem without (h : x.Within base) (l : List String) : (do (← x).without l : Res Bodies).Within base :=
  step h fun b c e => (Spec.withoutBodies_holds b c l e).1 ▸ List.filter_sublist

end Res.Within

theorem Cutter.allTame_nil : Cutter.AllTame [] := List.forall_mem_nil _

theorem Cutter.allTame_cons {n : String} {c : Cutter} {l : List (String × Cutter)} (h : c.Tame) (hl : Cutter.AllTame l) :
    Cutter.AllTame ((n, c) :: l) := List.forall_mem_cons.2 ⟨h, hl⟩

/-! ### The tactics -/

/-- `tame_cutter` proves that a cutter meets the condition of the theorems about splits: a plane, a profile of segments and
circular arcs that is revolved, a profile that is extruded, a solid whose surfaces are of the kinds in `Surf.Tested`, one of
these with a mark (`Cutter.withMark`), and what `macro_rules` add. -/
syntax "tame_cutter" : tactic

macro_rules | `(tactic| tame_cutter) => `(tactic| assumption)
macro_rules | `(tactic| tame_cutter) => `(tactic| exact Cutter.tame_solidOf (by decide +kernel))
macro_rules | `(tactic| tame_cutter) => `(tactic| (refine Cutter.tame_solid (Solid.tested_of_all ?_); decide +kernel))
macro_rules | `(tactic| tame_cutter) => `(tactic| exact Cutter.tame_plane _ _)
macro_rules | `(tactic| tame_cutter) => `(tactic| exact Cutter.tame_extruded _ _ _ _ _ _)
macro_rules | `(tactic| tame_cutter) => `(tactic| exact Cutter.tame_revolved (by decide) _ _ _)
macro_rules | `(tactic| tame_cutter) => `(tactic| (refine Cutter.tame_withMark ?_ _; tame_cutter))

/-- `split_chain` proves `part.Divides solid`, where `part` is made of `solid` by splits alone, and `part.Within solid`, where bodies are
left out after them. -/
macro "split_chain" : tactic => `(tactic| (
  first
    | refine Res.SplitFrom.divides ?_
    | (repeat first
        | refine Res.Within.feature ?_ _
        | refine Res.Within.keep ?_ _
        | refine Res.Within.without ?_ _)
      refine Res.Within.of_splitFrom ?_
  repeat' first
    | refine Res.SplitFrom.feature ?_ _
    | refine Res.SplitFrom.split ?_ ?_
    | refine Res.SplitFrom.splitOf ?_ ?_
    | refine Res.SplitFrom.first ?_
    | refine Res.SplitFrom.firstOf ?_
    | exact Cutter.allTame_nil
    | refine Cutter.allTame_cons ?_ ?_
    | refine Bodies.come_eachSolid ?_ _
    | refine Bodies.come_each (by assumption) ?_ _ _
    | refine Res.SplitFrom.takeSolid ?_ fun _ _ => ?_
    | refine Res.SplitFrom.takeCutter ?_ fun _ _ => ?_
    | refine Res.SplitFrom.takeCutters ?_ fun _ _ => ?_
    | refine Res.SplitFrom.nextStep ?_ fun _ _ _ => ?_
    | refine Res.SplitFrom.firstStep fun _ => ?_
    | tame_cutter))

/-! ### Examples -/

/-- The bodies of the example `TurningCube` divide its cube. -/
theorem Examples.turningCube_divides :
    Res.Divides _root_.Examples.Features.TurningCube.bottom _root_.Examples.Features.TurningCube.cube := by split_chain

namespace SplitChain

open Solid

/-- A cube about the origin. -/
def cube : Res Solid := feature do return block (vec (-5) (-5) (-5)) (vec 5 5 5)

/-- A ball at a corner of the cube. -/
def corner : Res Solid := feature do return ball (vec 5 5 5) 3

/-- The cube split by a plane. -/
def halves : Res Bodies := feature do (← cube).split (.plane (vec 0 0 0) (vec 0 0 1))

/-- The cube split by a solid. -/
def byBall : Res Bodies := feature do (← cube).split (← corner)

/-- One of the bodies split again, by a plane. -/
def byPlane : Res Bodies := feature do (← byBall).split (.plane (vec 0 0 0) (vec 0 0 1)) ["byBall.outside"]

/-- The bodies split by a profile with an arc that is revolved. -/
def byArc : Res Bodies := feature do
  (← byPlane).split (.revolved (0, 1) [.to (1, 1), .arc (1, 0) false (2, 0), .to (2, -9)])

/-- The bodies split by a profile with a conic arc that is extruded. -/
def byConic : Res Bodies := feature do
  (← byArc).split (.extruded (-9, 1) [.to (0, 1), .bend (1, 1) (1 / 2) (2, 0), .to (9, 0)])

/-- The bodies divide the cube, for a cutter of every kind that `tame_cutter` knows. -/
theorem byConic_divides : byConic.Divides cube := by split_chain

/-- The bodies split by a profile whose slope is at the angle of 72.1°, a number that is rounded and said to be. -/
def byAngle : Res Bodies := feature do
  let (c, s) := degrees (721 / 10)
  (← byPlane).split ((Cutter.revolved (0, 1) [.to (1, 1), .to (1 + s, 1 - c)]).withMark (degreesExactness (721 / 10)))

theorem byAngle_divides : byAngle.Divides cube := by split_chain

/-- The kernel accepts the cube split by a plane, so there are bodies, and they divide the cube. -/
theorem halves_exist : ∃ b s, halves = .ok b ∧ cube = .ok s ∧ b.Divide s.regular :=
  Res.Divides.of_isOk (by split_chain) (by decide +kernel)

/-- The cube split by two tools in one step, a solid of the file and a plane. -/
def pieces : Res Bodies := feature do (← cube).splitEach [("ball", ← corner), ("up", .plane (vec 0 0 0) (vec 0 0 1))]

/-- One of these bodies split again by two tools in one step. -/
def smaller : Res Bodies := feature do
  (← pieces).splitEach [("right", .plane (vec 0 0 0) (vec 1 0 0)), ("back", .plane (vec 0 0 0) (vec 0 1 0))] (only := ["pieces.core"])

/-- Two of the bodies. -/
def kept : Res Bodies := feature do (← smaller).keep ["pieces.ball", "pieces.up"]

/-- All bodies but one, and then one less. -/
def fewer : Res Bodies := feature do (← (do (← pieces).without ["pieces.core"] : Res Bodies)).without ["pieces.up"]

theorem smaller_divides : smaller.Divides cube := by split_chain

/-- Bodies that are kept are within the cube. That they are the whole cube is not said. -/
theorem kept_within : kept.Within cube := by split_chain

theorem fewer_within : fewer.Within cube := by split_chain

/-- The kernel accepts the part of two bodies that are kept, so there are such bodies, and they are within the cube. -/
theorem kept_exist : ∃ b s, kept = .ok b ∧ cube = .ok s ∧ b.Within s.regular :=
  Res.Within.of_isOk (by split_chain) (by
    unfold kept smaller pieces Solid.splitEach Bodies.splitEach
    simp only [String.contains_char_eq]
    decide +kernel)

/-- The kernel accepts the cube split by two tools in one step, so there are bodies, and they divide the cube. -/
theorem pieces_exist : ∃ b s, pieces = .ok b ∧ cube = .ok s ∧ b.Divide s.regular :=
  Res.Divides.of_isOk (by split_chain) (by
    unfold pieces Solid.splitEach Bodies.splitEach
    simp only [String.contains_char_eq]
    decide +kernel)

end SplitChain

end LeanKernel
