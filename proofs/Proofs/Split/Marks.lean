import Proofs.Bodies
import Proofs.Parting
import Proofs.Split.Bodies
import Proofs.Split.Runs

/-!
# The marks that a split passes on

A cutter that takes a number rounded before it came in says so (`Cutter.withMark`). In this file we state and prove that this changes no
point, that a frame, a split and several splits in one feature pass the mark on, and that no split makes a body more exact. So
no half that such a cutter cuts counts as exact.

## Main definitions

* `LeanKernel.Cutter.AtMost`: a cutter gives no solid more exact than a mark.

## Main statements

* `LeanKernel.Spec.cutterMark`: what a cutter with a mark gives.
* `LeanKernel.Spec.cutterPlaced`: a cutter that is moved is no more exact than before.
* `LeanKernel.Spec.splitMarks`: each half is no more exact than the cutter, and neither is a body that is left whole, unless
  a clear gap is between the two. No body is more exact than the one it comes from.
* `LeanKernel.Spec.splitEachMarks`: the same of splits by several tools.
* `LeanKernel.Spec.keptMarks`: a body that is kept has the mark that it had.

## Tags

split, body, exactness, mark, cutter
-/

namespace LeanKernel

/-- The cutter `c` gives no solid that is more exact than `m`. -/
def Cutter.AtMost (c : Cutter) (m : Exactness) : Prop := ∀ box t, c.solidFor box = .ok t → t.exactness ≤ m

namespace Spec

/-- A cutter with the mark `m` is refused where the cutter is, and else gives the same solid but for the notes in it, no more exact than
`m` nor than it was. Where `m` is `exact` it gives the same solid. The faces that may cut no body are the same. -/
def cutterMark : Prop := ∀ (c : Cutter) (m : Exactness),
  (c.withMark m).AtMost m ∧ (c.withMark m).carried = c.carried ∧ c.withMark .exact = c ∧
    ∀ box, match c.solidFor box, (c.withMark m).solidFor box with
      | .error why, .error why' => why' = why
      | .ok s, .ok t => t.bare = s.bare ∧ t.exactness = s.exactness.min m
      | _, _ => False

/-- A cutter that is moved by a frame is no more exact than a mark that bounds it before. -/
def cutterPlaced : Prop := ∀ (c : Cutter) (m : Exactness) (o i j k : P3), c.AtMost m → (c.placed o i j k).AtMost m

/-- Each body `y` that a split by a cutter no more exact than `m` gives comes from a body `x` of the part, and is no more exact than it. It is
no more exact than `m` either, but for a body that is left whole: one that is not to be split, or that has a clear gap to the solid `t`
that the cutter gives. -/
def splitMarks : Prop := ∀ (b c : Bodies) (tool : Cutter) (m : Exactness) (only : List String) (f : String),
  tool.AtMost m → b.split tool only f = .ok c → ∃ box t, tool.solidFor box = .ok t ∧
    ∀ y ∈ c.list, ∃ x ∈ b.list, y.solid.exactness ≤ x.solid.exactness ∧
      (y.solid.exactness ≤ m ∨ y.solid.bare = x.solid.bare ∧ y.name = x.name ∧
        ((if only.isEmpty then x.shown.isSome else x.name ∉ only) ∨ x.farFrom (b.knife t f) = true))

/-- Each body that splits by tools no more exact than `m` give is no more exact than the body it comes from. It is no more exact than
`m` either, unless it has the recipe of that body, but for the notes in it. -/
def splitEachMarks : Prop := ∀ (b c : Bodies) (tools : List (String × Cutter)) (m : Exactness) (only : List String) (f : String),
  (∀ t ∈ tools, t.2.AtMost m) → b.splitEach tools only f = .ok c →
    ∀ y ∈ c.list, ∃ x ∈ b.list, y.solid.exactness ≤ x.solid.exactness ∧ (y.solid.exactness ≤ m ∨ y.solid.bare = x.solid.bare)

/-- A body that `keep` or `without` leaves in the part is one of its bodies, with the mark that it had. -/
def keptMarks : Prop := ∀ (b c : Bodies) (l : List String), b.keep l = .ok c ∨ b.without l = .ok c → ∀ y ∈ c.list, y ∈ b.list

end Spec

private theorem bind_eq_ok {ε α β : Type} {m : Except ε α} {f : α → Except ε β} {t : β} :
    m >>= f = .ok t ↔ ∃ x, m = .ok x ∧ f x = .ok t := by
  cases m <;> simp [bind, Except.bind]

/-! ### Cutters -/

theorem Cutter.atMost_withMark (c : Cutter) (m : Exactness) : (c.withMark m).AtMost m := fun box t h => by
  unfold Cutter.withMark at h
  dsimp only at h
  cases e : c.solidFor box with
  | error _ => rw [e] at h; cases h
  | ok s => rw [e] at h; cases h; exact Solid.withMark_le s m

theorem Spec.cutterMark_holds : Spec.cutterMark := fun c m => by
  refine ⟨c.atMost_withMark m, rfl, ?_, fun box => ?_⟩
  · have e : (fun s : Solid => s.withMark .exact) = id := funext fun s => (Spec.markLowers_holds s .exact).2.1 (Exactness.le_exact _)
    unfold Cutter.withMark
    rw [e]
    congr 1
    funext box
    cases c.solidFor box <;> rfl
  · unfold Cutter.withMark
    dsimp only
    cases c.solidFor box with
    | error _ => exact rfl
    | ok s => exact ⟨Solid.bare_withMark s m, Solid.exactness_withMark s m⟩

/-- A recipe whose surfaces are mapped has the marks that it had. -/
theorem Solid.exactness_mapped {f : Surf → Res (Surf × Bool)} {g : Box → Box} : ∀ {s t : Solid}, s.mapped f g = .ok t →
    t.exactness = s.exactness := by
  intro s
  induction s with
  | prim sides box =>
    intro t h
    obtain ⟨_, _, h⟩ := bind_eq_ok.1 h
    cases h; rfl
  | refused => intro t h; cases h
  | union a b ha hb | inter a b ha hb | diff a b ha hb =>
    intro t h
    obtain ⟨_, h₁, h⟩ := bind_eq_ok.1 h
    obtain ⟨_, h₂, h⟩ := bind_eq_ok.1 h
    cases h
    simp only [exactness, ha h₁, hb h₂]
  | note n s ih =>
    intro t h
    obtain ⟨_, h₁, h⟩ := bind_eq_ok.1 h
    cases h
    simp only [exactness, ih h₁]
    rfl

theorem Solid.exactness_placed {s t : Solid} {o i j k : P3} (h : s.placed o i j k = .ok t) : t.exactness = s.exactness := by
  unfold Solid.placed at h
  dsimp only at h
  split at h
  · cases h
  split at h
  · cases h
  obtain ⟨_, _, h⟩ := bind_eq_ok.1 h
  exact exactness_mapped h

theorem Spec.cutterPlaced_holds : Spec.cutterPlaced := fun c m o i j k h box t e => by
  obtain ⟨u, hu, e⟩ := bind_eq_ok.1 e
  rw [Solid.exactness_placed e]
  dsimp only at hu
  generalize hb : (if i.isZero then none else _ : Option Box) = b at hu
  cases w : c.solidFor b with
  | error _ => rw [w] at hu; cases hu
  | ok v => rw [w] at hu; cases hu; exact h _ _ w

/-! ### Splits -/

private theorem eq_exact {m : Exactness} (h : (m == .exact) = true) : m = .exact := by
  cases m <;> first | rfl | cases h

private theorem foldl_le {α : Type} (g : α → Exactness) : ∀ (l : List α) (a : Exactness),
    l.foldl (fun m x => m.min (g x)) a ≤ a ∧ ∀ x ∈ l, l.foldl (fun m x => m.min (g x)) a ≤ g x
  | [], a => ⟨Exactness.le_refl a, fun _ h => by cases h⟩
  | x :: l, a => by
    obtain ⟨h, k⟩ := foldl_le g l (a.min (g x))
    refine ⟨Exactness.le_trans h (Exactness.min_le_left _ _), fun y hy => ?_⟩
    rcases List.mem_cons.1 hy with rfl | hy
    · exact Exactness.le_trans h (Exactness.min_le_right _ _)
    · exact k y hy

/-- What decides on which side of a tool a body is is no more exact than the tool, unless a clear gap is between the two. -/
theorem Body.cutMark_le {x : Body} {tool : Solid} (h : x.farFrom tool = false) (l : List Carried) (f : String) :
    x.cutMark tool l (x.halves tool f) ≤ tool.exactness := by
  unfold Body.cutMark
  dsimp only
  split
  · refine Exactness.le_trans (foldl_le _ l _).1 ?_
    unfold Body.boxMark
    dsimp only
    rw [h, Bool.and_false, Bool.or_false]
    split
    · rename_i e
      have e : x.solid.exactness.min tool.exactness = .exact := eq_exact e
      have k : tool.exactness = .exact := by
        have := Exactness.min_le_right x.solid.exactness tool.exactness
        rw [e] at this
        exact Exactness.le_antisymm (Exactness.le_exact _) this
      rw [k]
      exact Exactness.le_exact _
    · exact Exactness.le_trans (Exactness.min_le_right _ _) (Exactness.min_le_right _ _)
  · have k : Body.of _ (x.solid ∩ tool) ∈ x.halves tool f := List.mem_cons_self
    refine Exactness.le_trans ((foldl_le (fun y : Body => ((y.boundary.get.toOption).map (·.exactness)).getD y.solid.exactness) _ _).2 _ k) ?_
    have i : (x.solid ∩ tool).exactness ≤ tool.exactness := Exactness.min_le_right _ _
    refine Exactness.le_trans ?_ i
    change ((Brep.make (x.solid ∩ tool)).toOption.map (·.exactness)).getD (x.solid ∩ tool).exactness ≤ _
    cases e : Brep.make (x.solid ∩ tool) with
    | error _ => exact Exactness.le_refl _
    | ok b => exact Brep.exactness_le_of_make e

private theorem marked_le (x : Body) (m : Exactness) : (x.marked m).solid.exactness ≤ x.solid.exactness ∧
    (x.marked m).solid.exactness ≤ m := by
  unfold Body.marked
  split
  · rename_i e
    exact ⟨Exactness.le_refl _, eq_exact e ▸ Exactness.le_exact _⟩
  · exact ⟨Solid.withMark_le_self _ _, Solid.withMark_le _ _⟩

theorem Spec.splitMarks_holds : Spec.splitMarks := fun b c tool m only f ht h => by
  obtain ⟨box, t, hb, _, hc⟩ := Spec.splitRuns_holds b c tool only f h
  have hm : (b.knife t f).exactness ≤ m := (b.exactness_knife t f).symm ▸ ht _ _ hb
  refine ⟨box, t, hb, fun y hy => ?_⟩
  rw [hc] at hy
  obtain ⟨g, hg, w, hw, solid, kept⟩ := Bodies.mem_cutList hy
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hg
  rw [solid]
  refine ⟨x, hx, ?_⟩
  by_cases asked : (if only.isEmpty then x.shown.isNone else only.contains x.name) = true
  swap
  · rw [ite_eq_right asked] at hw kept
    have e := List.mem_singleton.1 hw
    subst w
    refine ⟨Exactness.le_refl _, .inr ⟨rfl, kept rfl, .inl ?_⟩⟩
    by_cases o : only.isEmpty = true
    · rw [ite_eq_left o] at asked ⊢
      cases k : x.shown with
      | none => rw [k] at asked; exact absurd rfl asked
      | some _ => rfl
    · rw [ite_eq_right o] at asked ⊢
      simpa using asked
  rw [ite_eq_left asked] at hw kept
  obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hw
  set k := b.bound.min (x.cutMark (b.knife t f) (tool.carried box) (x.halves (b.knife t f) f)) with hk
  obtain ⟨low, mark⟩ := marked_le z k
  split at hz <;> rename_i branch
  · have e : z.solid = x.solid ∩ b.knife t f ∨ z.solid = x.solid \ b.knife t f := by
      rcases List.mem_cons.1 hz with rfl | hz
      · exact .inl rfl
      · obtain rfl := List.mem_singleton.1 hz
        exact .inr rfl
    have both : z.solid.exactness = x.solid.exactness.min (b.knife t f).exactness := by rcases e with e | e <;> rw [e] <;> rfl
    rw [both] at low
    exact ⟨Exactness.le_trans low (Exactness.min_le_left _ _),
      .inl (Exactness.le_trans (Exactness.le_trans low (Exactness.min_le_right _ _)) hm)⟩
  · obtain rfl := List.mem_singleton.1 hz
    refine ⟨low, ?_⟩
    cases far : z.farFrom (b.knife t f) with
    | true =>
      have e := kept (by
        cases hs : z.isWhole (b.knife t f) f with
        | error _ => rfl
        | ok v =>
          cases v
          · exact (branch hs).elim
          · rfl)
      exact .inr ⟨(Spec.markedBody_holds z k).2.1, e.trans (Spec.markedBody_holds z k).1, .inr rfl⟩
    | false =>
      exact .inl (Exactness.le_trans (Exactness.le_trans mark (Exactness.min_le_right _ _)) (Exactness.le_trans (Body.cutMark_le far _ f) hm))

private theorem Bodies.Cuts.marks {b c : Bodies} {tools : List Cutter} {m : Exactness} (h : b.Cuts tools c)
    (ht : ∀ t ∈ tools, t.AtMost m) : ∀ y ∈ c.list, ∃ x ∈ b.list, y.solid.exactness ≤ x.solid.exactness ∧
      (y.solid.exactness ≤ m ∨ y.solid.bare = x.solid.bare) := by
  induction h with
  | none => exact fun y hy => ⟨y, hy, Exactness.le_refl _, .inr rfl⟩
  | split tool only name _ hi e ih =>
    intro y hy
    obtain ⟨_, _, _, k⟩ := Spec.splitMarks_holds _ _ tool m only name (ht _ hi) e
    obtain ⟨x, hx, low, or⟩ := k y hy
    obtain ⟨w, hw, low', or'⟩ := ih x hx
    refine ⟨w, hw, Exactness.le_trans low low', ?_⟩
    rcases or with h | ⟨h, -⟩
    · exact .inl h
    · exact or'.imp (Exactness.le_trans low) h.trans

theorem Spec.splitEachMarks_holds : Spec.splitEachMarks := fun b c tools m only f ht h y hy => by
  obtain ⟨d, hd, e⟩ := Spec.splitEachBodies_holds b c tools only f h
  have k : y.solid ∈ d.list.map (·.solid) := e ▸ List.mem_map_of_mem hy
  obtain ⟨z, hz, e⟩ := List.mem_map.1 k
  rw [← e]
  refine hd.marks (fun t h => ?_) z hz
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 h
  exact ht a ha

theorem Spec.keptMarks_holds : Spec.keptMarks := fun b c l h y hy => by
  rcases h with h | h
  · rw [(Spec.keepBodies_holds b c l h).1] at hy
    exact (List.mem_filter.1 hy).1
  · rw [(Spec.withoutBodies_holds b c l h).1] at hy
    exact (List.mem_filter.1 hy).1

end LeanKernel
