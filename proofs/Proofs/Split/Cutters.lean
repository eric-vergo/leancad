import LeanKernel.Cutting
import Proofs.Within
import Proofs.Split.Tools

/-!
# The surfaces that a file splits with

`Bodies.split` takes a cutter: a plane, a profile revolved about an axis, or a profile extruded. In this file we prove that
each of `Cutter.plane`, `Cutter.revolved` and `Cutter.extruded` meets the condition of the theorems about splits
(`Cutter.Tame`), whatever numbers it is given. A profile that is extruded may have legs of every kind, and one that is
revolved segments and circular arcs.

A solid is a cutter too, and meets the condition where its surfaces are of the kinds in `Surf.Tested`. Not covered are a
revolved profile with a conic arc, and solids with a turned conic or a turned cubic, an offset ellipsoid, or a round, a slope or a
plate along an ellipse.

## Main statements

* `LeanKernel.Cutter.tame_plane`, `LeanKernel.Cutter.tame_revolved`, `LeanKernel.Cutter.tame_extruded`: the three cutters.
* `LeanKernel.Cutter.tame_withMark`: a tame cutter with a mark.
* `LeanKernel.Cutter.tame_solid`: a solid with surfaces of the kinds in `Surf.Tested`, as a cutter.

## Tags

cutter, profile, revolve, extrude, tame
-/

namespace LeanKernel

open Spec (IsArc)

private theorem of_bind {ε α β : Type*} {x : Except ε α} {f : α → Except ε β} {b : β} (h : x.bind f = .ok b) :
    ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error _ => cases h
  | ok a => exact ⟨a, rfl, h⟩

private theorem of_mapError {ε ε' α : Type*} {x : Except ε α} {f : ε → ε'} {a : α} (h : x.mapError f = .ok a) :
    x = .ok a := by
  cases x with
  | error _ => cases h
  | ok a => exact congrArg Except.ok (Except.ok.inj h)

namespace Solid

theorem tested_refused (why : Refusal) : (refused why).Tested := fun _ h => by simp [surfsOf] at h

private theorem Tested.append {s t u : Solid} (e : u.surfsOf = s.surfsOf ++ t.surfsOf) (hs : s.Tested) (ht : t.Tested) :
    u.Tested := fun f hf => (List.mem_append.1 (e ▸ hf)).elim (hs f) (ht f)

/-- Placing a recipe keeps the kinds of its surfaces. -/
theorem Tested.placed {s t : Solid} {o i j k : P3} (hs : s.Tested) (h : s.placed o i j k = .ok t) : t.Tested := by
  have main : ∀ (l2 l : Surd) (g : Box → Box) (s t : Solid), s.Tested →
      s.mapped (fun f => .ok (f.placed o i j k l2 l, false)) g = .ok t → t.Tested := by
    intro l2 l g s
    induction s with
    | prim sides box =>
      intro t hs h
      obtain ⟨m, hm, h⟩ := of_bind h
      obtain rfl := Except.ok.inj h
      have e : List.mapM (fun x : Surf × Bool => (Except.ok (x.1.placed o i j k l2 l, x.2 != false) :
        Res (Surf × Bool))) sides = .ok (sides.map fun x => (x.1.placed o i j k l2 l, x.2 != false)) := List.mapM_pure
      obtain rfl := Except.ok.inj (hm.symm.trans e)
      intro f hf
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (show f ∈ List.map _ _ from hf)
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      have := hs y.1 (List.mem_map_of_mem hy)
      revert this
      cases y.1 <;> exact id
    | union a b iha ihb | inter a b iha ihb | diff a b iha ihb =>
      intro t hs h
      obtain ⟨u, hu, h⟩ := of_bind h
      obtain ⟨v, hv, h⟩ := of_bind h
      obtain rfl := Except.ok.inj h
      exact .append rfl (iha u (fun f m => hs f (List.mem_append_left _ m)) hu)
        (ihb v (fun f m => hs f (List.mem_append_right _ m)) hv)
    | refused why => intro t _ h; cases h
    | note n s ih =>
      intro t hs h
      obtain ⟨u, hu, h⟩ := of_bind h
      obtain rfl := Except.ok.inj h
      exact ih u hs hu
  unfold Solid.placed at h
  dsimp only at h
  split at h
  · cases h
  split at h
  · cases h
  obtain ⟨l, -, h⟩ := of_bind h
  exact main _ _ _ _ _ hs h

/-! ### What is put together over an outline -/

theorem tested_unions : ∀ {l : List Solid}, (∀ s ∈ l, s.Tested) → (unions l).Tested
  | [], _ => by simp [unions, Tested, surfsOf, Surf.Tested]
  | [a], h => h a (by simp)
  | a :: b :: l, h => .append (s := a) (t := unions (b :: l)) rfl (h a (by simp))
      (tested_unions fun s hs => h s (List.mem_cons_of_mem _ hs))

theorem tested_cuts : ∀ {l : List Solid} {a : Solid}, a.Tested → (∀ s ∈ l, s.Tested) → (cuts a l).Tested
  | [], _, ha, _ => ha
  | b :: l, a, ha, h => tested_cuts (l := l) (a := a \ b) (.append (s := a) (t := b) rfl ha (h b (by simp)))
      fun s hs => h s (List.mem_cons_of_mem _ hs)

private theorem tested_odd : ∀ {n : ℕ} {l : List Solid}, (∀ s ∈ l, s.Tested) → (odd n l).Tested
  | 0, _, h => tested_unions h
  | n + 1, l, h => by
    unfold odd
    split
    · exact tested_unions h
    have ha := tested_odd (n := n) fun s hs => h s (List.mem_of_mem_take (i := l.length / 2) hs)
    have hb := tested_odd (n := n) fun s hs => h s (List.mem_of_mem_drop (i := l.length / 2) hs)
    exact .append (s := _ \ _) (t := _ \ _) rfl (.append (s := _) (t := _) rfl ha hb) (.append (s := _) (t := _) rfl hb ha)

/-- The solid over the inside of an outline has the kinds of surface of the pieces that it is put together from. -/
theorem tested_within {start : P2} {legs : List Leg} {flat : List P2 → Solid} {round : Cap → Solid}
    (hf : ∀ p, (flat p).Tested) (hr : ∀ y ∈ Planar.capsOf (Leg.pieces start legs), (round y.2.2).Tested) :
    (within start legs flat round).Tested := by
  rw [Planar.within_eq]
  split
  · refine tested_cuts (tested_unions fun s hs => ?_) fun s hs => ?_
    · rcases List.mem_append.1 hs with m | m
      · obtain ⟨p, -, rfl⟩ := List.mem_map.1 m
        exact hf p
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 m
        exact hr y (List.mem_filter.1 hy).1
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hs
      exact hr y (List.mem_filter.1 hy).1
  · refine tested_odd fun s hs => ?_
    rcases List.mem_append.1 hs with m | m
    · obtain ⟨p, -, rfl⟩ := List.mem_map.1 m
      exact hf p
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 m
      exact hr y hy

private theorem tested_bent {at_ : P2 → P3} {a p b : P2} {w2 : Surd} {f : Surf} (h : bent at_ a p b w2 = .ok f) :
    f.Tested := by
  unfold bent at h
  dsimp only at h
  split at h
  · obtain rfl := Except.ok.inj h; trivial
  split at h
  · cases h
  obtain ⟨_, -, h⟩ := of_bind h
  obtain ⟨_, -, h⟩ := of_bind h
  obtain ⟨_, -, h⟩ := of_bind h
  obtain rfl := Except.ok.inj h
  trivial

/-- An extruded outline has planes, circular cylinders, and cylinders over conics for its surfaces. -/
theorem tested_extrudePath (start : P2) (legs : List Leg) (lo hi : Surd) : (extrudePath start legs lo hi).Tested := by
  unfold extrudePath
  split
  · exact tested_refused _
  split
  · exact tested_refused _
  split
  · exact tested_refused _
  refine tested_within (fun p f hf => ?_) fun y _ => ?_
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (show f ∈ List.map _ _ from hf)
    rcases List.mem_append.1 hx with m | m
    · obtain ⟨_, -, rfl⟩ := List.mem_map.1 m
      trivial
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at m
      rcases m with rfl | rfl <;> trivial
  · dsimp only
    split
    · rename_i s hs
      intro f hf
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (show f ∈ List.map _ _ from hf)
      rcases List.mem_cons.1 hx with rfl | hx
      · split at hs
        · obtain rfl := Except.ok.inj hs; trivial
        · exact tested_bent hs
      rcases List.mem_append.1 hx with m | m
      · split at m
        · cases m
        · obtain rfl := List.mem_singleton.1 m; trivial
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at m
        rcases m with rfl | rfl <;> trivial
    · exact tested_refused _

private theorem isArc_pieces {start : P2} {legs : List Leg} (h : ∀ l ∈ legs, IsArc l) :
    ∀ x ∈ Leg.pieces start legs, IsArc x.2 := by
  intro x hx
  have m := (List.of_mem_zip (List.mem_filter.1 hx).1).2
  rcases List.mem_append.1 m with m | m
  · exact h _ m
  · split at m
    · cases m
    · obtain e := List.mem_singleton.1 m
      rw [e]; trivial

private theorem mem_of_mem_ite {α : Type*} {p : Bool} {o : Option α} {z : α} (h : z ∈ if p = true then [] else o.toList) :
    o = some z := by
  cases p with
  | true => exact absurd h List.not_mem_nil
  | false => exact Option.mem_toList.1 h

/-- An outline of segments and circular arcs, revolved, has planes, cylinders, cones, spheres and tori for its surfaces. -/
theorem tested_revolvePath {start : P2} {legs : List Leg} (ha : ∀ l ∈ legs, IsArc l) {s : Solid}
    (h : revolvePath start legs = .ok s) : s.Tested := by
  unfold revolvePath Res.during at h
  replace h := of_mapError h
  dsimp only at h
  split at h
  · cases h
  obtain ⟨_, -, h⟩ := of_bind h
  split at h
  · cases h
  obtain rfl := Except.ok.inj h
  refine tested_within (fun p f hf => ?_) fun y hy => ?_
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (show f ∈ List.map _ _ from hf)
    obtain ⟨⟨a, b⟩, -, e⟩ := List.mem_filterMap.1 hx
    exact tested_turnedSide e
  · obtain ⟨i, t, cap⟩ := y
    obtain ⟨x, hx, hc⟩ := Planar.mem_capsOf.1 hy
    obtain ⟨a, c, b, -, rfl⟩ := Planar.capMark_arc (isArc_pieces ha x (List.mem_of_getElem? hx)) hc
    dsimp only [Planar.arcCap]
    split
    · rename_i u hu
      intro f hf
      obtain ⟨z, hz, rfl⟩ := List.mem_map.1 (show f ∈ List.map _ _ from hf)
      rcases List.mem_cons.1 hz with rfl | hz
      · split at hu
        · obtain rfl := Except.ok.inj hu; trivial
        · obtain ⟨r, -, e⟩ := Except.map_eq_ok.1 hu
          rw [e]; trivial
      rcases List.mem_append.1 hz with m | m
      · exact tested_turnedSide (mem_of_mem_ite m)
      · cases m
    · exact tested_refused _

end Solid

/-! ### The cutters -/

namespace Cutter

open Solid

/-- Each solid that the cutter gives has surfaces of the kinds in `Surf.Tested` alone. -/
def Tested (c : Cutter) : Prop := ∀ box t, c.solidFor box = .ok t → t.Tested

/-- A cutter that gives solids with surfaces of the kinds in `Surf.Tested` is tame. -/
theorem tame_of_tested {c : Cutter} (h : c.Tested) : c.Tame := fun box t e n => tame_of_accepted n (h box t e)

/-- Whether every surface of a solid is of a kind in `Surf.Tested` can be worked out. -/
theorem _root_.LeanKernel.Solid.tested_of_all {s : Solid} (h : (s.surfsOf.all fun f => decide f.Tested) = true) : s.Tested :=
  fun f hf => of_decide_eq_true (List.all_eq_true.1 h f hf)

/-- A solid with surfaces of the kinds in `Surf.Tested`, as a cutter. -/
theorem tame_solid {s : Solid} (h : s.Tested) : (s : Cutter).Tame :=
  tame_of_tested fun _ t e => by obtain rfl := Except.ok.inj e; exact h

/-- A solid with surfaces of the kinds in `Surf.Tested`, as a cutter, where it is not refused. -/
theorem tame_solidOf {k : Res Solid} (h : (k.toOption.all fun s => s.surfsOf.all fun f => decide f.Tested) = true) :
    ∀ s, k = .ok s → (s : Cutter).Tame := by
  rintro s rfl
  exact tame_solid (tested_of_all h)

private theorem tested_taggedOn {s : Solid} (h : s.Tested) (pick : Surf → Bool) (t : String) : (s.taggedOn pick t).Tested := by
  unfold taggedOn
  split
  · exact h
  · split
    · simp [Solid.Tested, surfsOf]
    · exact (tested_of_bare (by unfold withSides; split <;> rfl)).2 h

/-- A plane is tame. Where its normal is zero it refuses. -/
theorem tame_plane (p n : P3) : (plane p n).Tame := tame_of_tested fun _ t e => by
  dsimp only [plane] at e
  split at e
  · cases e
  obtain rfl := Except.ok.inj e
  refine tested_taggedOn (s := halfSpace (-n) (-(n.dot p))) (fun f hf => ?_) _ _
  obtain rfl : f = .plane (-n) (-(n.dot p)) := by simpa [halfSpace, surfsOf] using hf
  trivial

private theorem tested_placed {c : Cutter} (h : c.Tested) (o i j k : P3) : (c.placed o i j k).Tested := fun _ t e => by
  obtain ⟨u, hu, e⟩ := of_bind e
  exact (h _ u (of_mapError hu)).placed e

/-- A cutter that is told to be no more exact than a mark is tame where the cutter is. -/
theorem tame_withMark {c : Cutter} (h : c.Tame) (m : Exactness) : (c.withMark m).Tame := fun box t e n => by
  unfold withMark at e
  dsimp only at e
  cases hu : c.solidFor box with
  | error _ => rw [hu] at e; cases e
  | ok u =>
    rw [hu] at e
    obtain rfl := Except.ok.inj e
    change (u.withMark m).no = none at n
    change (u.withMark m).Tame
    unfold Solid.withMark at n ⊢
    split at n <;> rename_i k
    · rw [ite_eq_left k]; exact h box u hu n
    · rw [ite_eq_right k]; exact (tame_note _ _).2 (h box u hu n)

/-- The pieces of a profile that is carried on are its own and segments. -/
private theorem isArc_opened {start : P2} {legs : List Leg} {names : List String} {w : Window} {turned : Bool} {at_ : P2 → P3}
    {o : Opened} (ha : ∀ l ∈ legs, IsArc l) (h : Opened.of start legs names w turned at_ = .ok o) :
    ∀ x ∈ o.pieces, IsArc x.leg := by
  unfold Opened.of at h
  dsimp only at h
  split at h
  swap
  · cases h
  obtain ⟨_, -, h⟩ := of_bind h
  split at h
  · cases h
  have e : ∃ (before after : Option P2) (first last : P2),
      o.pieces = (before.map fun p => { start := p, leg := .to first, name := "before", drawn := false }).toList ++
        ((((start :: legs.map Leg.stop).zip legs).zipIdx.map fun ((a, l), i) =>
          ({ start := a, leg := l, name := names[i]?.getD s!"side{i + 1}" } : ProfilePiece)).filter
            fun s => match s.leg with | .to b => s.start != b | _ => true) ++
        (after.map fun p => { start := last, leg := .to p, name := "after", drawn := false }).toList := by
    split at h
    · obtain ⟨_, -, h⟩ := of_bind h
      obtain rfl := Except.ok.inj h
      exact ⟨_, _, _, _, rfl⟩
    · obtain rfl := Except.ok.inj h
      exact ⟨_, _, _, _, rfl⟩
  obtain ⟨before, after, first, last, e⟩ := e
  intro x hx
  rw [e] at hx
  rcases List.mem_append.1 hx with hx | hx
  · rcases List.mem_append.1 hx with hx | hx
    · obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 (Option.mem_toList.1 hx)
      trivial
    · obtain ⟨⟨⟨a, l⟩, i⟩, hm, rfl⟩ := List.mem_map.1 (List.mem_filter.1 hx).1
      exact ha l (List.of_mem_zip (List.fst_mem_of_mem_zipIdx hm)).2
  · obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 (Option.mem_toList.1 hx)
    trivial

private theorem isArc_outline {o : Opened} (h : ∀ x ∈ o.pieces, IsArc x.leg) : ∀ l ∈ o.outline.2.1, IsArc l := by
  have far : ∀ (l : List P2), ∀ x ∈ l.map Leg.to, IsArc x := fun l x hx => by
    obtain ⟨_, -, rfl⟩ := List.mem_map.1 hx
    trivial
  -- Joining a segment with its continuation at one end keeps the kinds.
  have front : ∀ l : List ProfilePiece, (∀ x ∈ l, IsArc x.leg) → ∀ x ∈ (match l with
      | a :: b :: rest => if !a.drawn && b.leg matches .to _ then { b with start := a.start } :: rest else l
      | l => l : List ProfilePiece), IsArc x.leg := by
    intro l hl
    split
    · rename_i a b rest
      split_ifs
      · intro x hx
        rcases List.mem_cons.1 hx with rfl | hx
        · exact hl b (by simp)
        · exact hl x (by simp [hx])
      · exact hl
    · exact hl
  have back : ∀ l : List ProfilePiece, (∀ x ∈ l, IsArc x.leg) → ∀ x ∈ (match l.reverse with
      | a :: b :: rest => if !a.drawn && b.leg matches .to _ then
          (({ b with leg := a.leg } : ProfilePiece) :: rest).reverse else l
      | _ => l : List ProfilePiece), IsArc x.leg := by
    intro l hl
    split
    · rename_i a b rest e
      have k : ∀ x ∈ a :: b :: rest, IsArc x.leg := fun x hx => hl x (List.mem_reverse.1 (e ▸ hx))
      split_ifs
      · intro x hx
        rcases List.mem_cons.1 (List.mem_reverse.1 hx) with rfl | hx
        · exact k a (by simp)
        · exact k x (by simp [hx])
      · exact hl
    · exact hl
  intro l hl
  rcases List.mem_append.1 (show l ∈ _ ++ _ from hl) with hl | hl
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hl
    exact back _ (front _ h) x hx
  · exact far _ l hl

private theorem tested_revolvedPath {start : P2} {legs : List Leg} {names : List String} (ha : ∀ l ∈ legs, IsArc l)
    {s : Solid} (h : revolvedPath start legs names = .ok s) : s.Tested := by
  have b := bare_revolvedPath start legs names
  rw [h] at b
  cases e : revolvePath start legs with
  | error _ => rw [e] at b; cases b
  | ok t =>
    rw [e] at b
    exact (tested_of_bare (Except.ok.inj b)).2 (tested_revolvePath ha e)

/-- The recipe over few surfaces has only surfaces of the one it is made from (`Solid.fewer`). -/
theorem _root_.LeanKernel.Solid.surfsOf_fewer {s : Solid} {half : Bool} : ∀ f ∈ (s.fewer half).surfsOf, f ∈ s.surfsOf := by
  unfold Solid.fewer
  cases e : s.fewer? half with
  | none => exact fun f hf => hf
  | some t => exact Solid.surfsOf_fewer? e

private theorem tested_fewer {s : Solid} (h : s.Tested) (half : Bool) : (s.fewer half).Tested := fun f hf =>
  h f (Solid.surfsOf_fewer f hf)

theorem tested_revolved {start : P2} {legs : List Leg} (ha : ∀ l ∈ legs, IsArc l) (p a : P3) (names : List String) :
    (revolved start legs p a names).Tested := by
  unfold revolved
  cases axes a with
  | error why => intro _ _ e; cases e
  | ok f =>
    refine tested_placed (fun box t e => ?_) p f.1 f.2.1 f.2.2
    dsimp only [revolvedZ] at e
    split at e
    · obtain ⟨s, hs, e⟩ := of_bind e
      obtain rfl := Except.ok.inj e
      exact tested_fewer (tested_revolvedPath ha hs) true
    · obtain ⟨o, ho, e⟩ := of_bind e
      obtain ⟨b, -, ho⟩ := of_bind ho
      obtain ⟨s, hs, e⟩ := of_bind e
      obtain rfl := Except.ok.inj e
      exact tested_fewer (tested_revolvedPath (isArc_outline (isArc_opened ha ho)) hs) true

/-- A profile of segments and circular arcs, open or closed, revolved about any axis, is tame. -/
theorem tame_revolved {start : P2} {legs : List Leg} (ha : ∀ l ∈ legs, IsArc l) (p a : P3) (names : List String) :
    (revolved start legs p a names).Tame := tame_of_tested (tested_revolved ha p a names)

theorem tested_extruded (start : P2) (legs : List Leg) (o i j : P3) (names : List String) :
    (extruded start legs o i j names).Tested := by
  have made : ∀ (start : P2) (legs : List Leg) (names : List String) (lo hi : Surd) (t : Solid),
      (match (extrudedPath start legs lo hi names).refusal? with
        | some why => throwThe Refusal why
        | none => return (extrudedPath start legs lo hi names).fewer false : Res Solid) = .ok t → t.Tested := by
    intro start legs names lo hi t e
    split at e
    · cases e
    obtain rfl := Except.ok.inj e
    exact tested_fewer ((tested_of_bare (bare_extrudedPath start legs lo hi names)).2 (tested_extrudePath start legs lo hi)) false
  unfold extruded
  split_ifs
  · intro _ _ e; cases e
  cases rootOf "the length of a sketch plane's direction" (i.dot i) with
  | error why => intro _ _ e; cases e
  | ok l =>
    refine tested_placed (fun box t e => ?_) _ _ _ _
    obtain ⟨b, -, e⟩ := of_bind e
    dsimp only at e
    split at e
    · exact made _ _ _ _ _ _ e
    · obtain ⟨o, -, e⟩ := of_bind e
      exact made _ _ _ _ _ _ e

/-- A profile, open or closed, extruded in any plane, is tame. -/
theorem tame_extruded (start : P2) (legs : List Leg) (o i j : P3) (names : List String) :
    (extruded start legs o i j names).Tame := tame_of_tested (tested_extruded start legs o i j names)

end Cutter

end LeanKernel
