import Proofs.BodyNames
import Proofs.Parting

/-!
# The bodies outside a selection

A place without a piece stays outside the positional selection. Each cut
replaces that body by one body, itself, and leaves its place empty. The
final assignment of names gives a retained body priority over a new one.

## Main statements

* `LeanKernel.Spec.outsideSelection_holds` preserves an unselected body through all tools.
* `LeanKernel.Bodies.pairedWays_holds` associates each child with its parent and ways.
-/

namespace LeanKernel

open private bind_eq_ok forIn_eq_ok from Proofs.Parting

namespace Bodies

open private Piece Piece.ways Piece.made Piece.before advance selected splitWay from LeanKernel.Parting

private def blank (x : Body) : Body := { x with name := "" }

private def tag (p : Piece) : String × Bool × List String :=
  (Piece.before p, Piece.made p, Piece.ways p)

private def inside (way : String) (p : Piece) : String × Bool × List String :=
  (Piece.before p, true, Piece.ways p ++ [way])

private def outside (p : Piece) : String × Bool × List String :=
  (Piece.before p, true, Piece.ways p)

/-- The actual loop step pairs every body with its own record. A miss
keeps the record. Inside takes this way, outside keeps the earlier ways.
A slot outside the selection keeps the body and stays empty. -/
def trackedWay (run : String → String × Cutter → Bodies × List (Option Piece) →
    Res (Bodies × List (Option Piece))) : Prop :=
  ∀ (name : String) (tool : String × Cutter) (b d : Bodies) (ps qs : List (Option Piece)),
    run name tool (b, ps) = .ok (d, qs) →
    ps.length = b.list.length ∧ qs.length = d.list.length ∧
    ∃ (box : Option Box) (t : Solid) (gs : List (List Body)),
      box = ((b.list.filter (·.shown.isNone)).mapM Body.box?).bind Solid.joinBoxes ∧
      tool.2.solidFor box = .ok t ∧ t.no = none ∧
      List.Forall₂ (fun (xp : Body × Option Piece) g =>
        let x := xp.1
        let f := s!"{name}.{tool.1}"
        if xp.2.isSome then
          ∃ whole k, x.isWhole (b.knife t f) f = .ok whole ∧
            g = (if whole then [x] else x.halves (b.knife t f) f).map (·.marked k)
        else g = [x]) (b.list.zip ps) gs ∧
      (d.list.map blank).zip (qs.map (·.map tag)) =
        (gs.zip ps).flatMap fun (g, p) =>
          match g with
          | [i, o] =>
            [(blank i, p.map (inside tool.1)), (blank o, p.map outside)]
          | _ => g.map fun y => (blank y, p.map tag)

/-- Provenance for the step used by the actual loop. -/
def pairedWays : Prop := trackedWay splitWay

private theorem pairs (way : String) :
    ∀ (gs : List (List Body)) (ps : List (Option Piece)), ps.length = gs.length →
      (∀ g ∈ gs, g.length = 1 ∨ g.length = 2) →
      (gs.flatten.map blank).zip
          ((advance way ps (gs.map (·.length != 1))).map (·.map tag)) =
        (gs.zip ps).flatMap fun (g, p) =>
          match g with
          | [i, o] =>
            [(blank i, p.map (inside way)), (blank o, p.map outside)]
          | _ => g.map fun y => (blank y, p.map tag)
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ | _ :: _, [], h, _ => by cases h
  | g :: gs, p :: ps, len, size => by
    have ih := pairs way gs ps (Nat.succ.inj len)
      (fun y m => size y (List.mem_cons_of_mem _ m))
    rcases size g List.mem_cons_self with one | two
    · obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp one
      exact congrArg ((blank x, p.map tag) :: ·) ih
    · obtain ⟨i, o, rfl⟩ := List.length_eq_two.mp two
      have pair := congrArg (fun l =>
        (blank i, p.map (inside way)) :: (blank o, p.map outside) :: l) ih
      cases p <;> exact pair

/-- A selected miss carries its record to one body. The inside child alone gains this way. -/
theorem pairedWays_holds : pairedWays := by
  intro name tool b d ps qs run
  obtain ⟨_, flags, cut, step, rfl⟩ := way_step run
  obtain ⟨len, box, t, gs, boxEq, ht, hn, e, u, shape⟩ := Spec.splitMaskRuns_holds _ _ _ _ _ _ cut
  rw [List.length_map] at len
  rw [List.zip_map_right, List.forall₂_map_left_iff] at shape
  refine ⟨len, advance_length step _ len, box, t, gs, boxEq, ht, hn, ?_, ?_⟩
  · refine shape.imp fun xp g h => ?_
    dsimp only [Prod.map, id_eq] at h ⊢
    split at h
    · rename_i chosen
      rw [ite_eq_left chosen]
      obtain ⟨w, hw, e⟩ := h
      exact ⟨w, _, hw, e⟩
    · rename_i no
      rw [ite_eq_right no]
      exact h
  · have same : gs.flatten.map blank = d.list.map blank := by
      rw [e, ← List.forall₂_eq_eq_eq, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
      exact (cutList_order _ _).imp fun x y k => by rw [k]; rfl
    rw [← same, u]
    have size : ps.length = gs.length := by
      rw [← shape.length_eq, List.length_zip, len, min_self]
    refine pairs tool.1 gs ps size fun g hg => ?_
    obtain ⟨xp, _, hx⟩ := input_of_mem shape hg
    dsimp only at hx
    split at hx
    · obtain ⟨w, _, rfl⟩ := hx
      cases w <;> simp [Body.halves]
    · rw [hx]
      exact .inl rfl

private def Keeps (p q : Body × Bool) : Prop := p.2 = false → q.1 = p.1

private theorem resolve_keeps (old : List String) (l : List (Body × Bool)) :
    List.Forall₂ Keeps l (resolve old l) := by
  refine (resolve_spec old l).2.imp fun p q h keep => ?_
  rw [h.2.1, h.2.2 keep]

private abbrev Slots := List (Option Piece)

private def Safe (x : Body) (s : Bodies × Slots) : Prop :=
  s.1.names.Nodup ∧ s.2.length = s.1.list.length ∧ (x, none) ∈ s.1.list.zip s.2

private theorem absent {b : Bodies} {ps : Slots} {x : Body} (h : Safe x (b, ps)) :
    x.name ∉ selected b.names ps := by
  have nd := h.1
  change b.names.Nodup at nd
  have len : b.names.length = ps.length := by rw [names, List.length_map, h.2.1]
  have m : (x.name, none) ∈ b.names.zip ps := by
    unfold names
    rw [List.zip_map_left]
    exact List.mem_map.mpr ⟨(x, none), h.2.2, rfl⟩
  rw [← List.map_fst_zip len.le] at nd
  intro bad
  obtain ⟨p, hp, e⟩ := List.mem_filterMap.mp bad
  split at e
  · have eq := List.inj_on_of_nodup_map nd hp m (Option.some.inj e)
    subst p
    contradiction
  · cases e

private theorem slot (way : String) {x : Body} {xs : List Body} {gs : List (List Body)}
    (groups : List.Forall₂ (fun y g =>
      (g.length = 1 ∨ g.length = 2) ∧ (x = y → g = [x])) xs gs)
    {ps : Slots} {out : List (Body × Bool)} (order : List.Forall₂ Keeps (gs.flatMap tagCut) out)
    (m : (x, none) ∈ xs.zip ps) :
    (x, none) ∈ (out.map Prod.fst).zip (advance way ps (gs.map (·.length != 1))) := by
  induction groups generalizing ps out with
  | nil => cases m
  | @cons y g ys gs hg _ ih =>
    cases ps with
    | nil => cases m
    | cons p ps =>
      change (x, none) ∈ (y, p) :: ys.zip ps at m
      obtain ⟨size, at_x⟩ := hg
      rcases size with size | size
      · obtain ⟨z, rfl⟩ := List.length_eq_one_iff.mp size
        change List.Forall₂ Keeps ((z, false) :: gs.flatMap tagCut) out at order
        cases order with
        | @cons _ q _ qs kept tail =>
          change (x, none) ∈ (q.1, p) ::
            (qs.map Prod.fst).zip (advance way ps (gs.map (·.length != 1)))
          rcases List.mem_cons.mp m with e | m
          · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
            have eq : q.1 = z := kept rfl
            rw [eq, List.singleton_inj.mp (at_x rfl)]
            exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (ih tail m)
      · obtain ⟨i, o, rfl⟩ := List.length_eq_two.mp size
        change List.Forall₂ Keeps ((i, true) :: (o, true) :: gs.flatMap tagCut) out at order
        cases order with
        | cons _ tail =>
          cases tail with
          | cons _ tail =>
            rcases List.mem_cons.mp m with e | m
            · cases at_x (Prod.mk.inj e).1
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (ih tail m))

private theorem safe_step {x : Body} {b d : Bodies} {ps : Slots} {t : Cutter} {f : String}
    {flags : List Bool} (way : String) (h : Safe x (b, ps))
    (live : ¬ (selected b.names ps).isEmpty = true)
    (step : b.splitStep t (selected b.names ps) f = .ok (d, flags)) :
    Safe x (d, advance way ps flags) := by
  refine ⟨(Spec.splitNames_holds b h.1 x.solid t [] _ f).1 d (split_of_step step),
    advance_length step way h.2.1, ?_⟩
  obtain ⟨_, _, gs, _, _, e, u, groups⟩ := Spec.splitStepRuns_holds _ _ _ _ _ _ step
  change (x, none) ∈ d.list.zip (advance way ps flags)
  rw [e, u]
  refine slot way (xs := b.list) (groups.imp fun y g hy => ?_) (resolve_keeps _ _) h.2.2
  rw [ite_eq_right live] at hy
  split at hy
  · rename_i chosen
    refine ⟨?_, fun eq => (absent h (List.contains_iff_mem.mp (eq.symm ▸ chosen))).elim⟩
    obtain ⟨_, rfl | rfl⟩ := hy <;> simp [Body.halves]
  · subst g
    exact ⟨.inl rfl, fun eq => by rw [eq]⟩

private theorem finish {b : Bodies} {ps : Slots} {x : Body} (h : Safe x (b, ps))
    (old : List String) (g : Body × Option Piece → Body × Bool)
    (untouched : g (x, none) = (x, false))
    (retains : ∀ p, (g p).2 = false → (g p).1.name = p.1.name) :
    x ∈ (distinguish old ((b.list.zip ps).map g)).map Prod.fst := by
  let l := b.list.zip ps
  have nd : (l.map (·.1.name)).Nodup := by
    have e := congrArg (List.map Body.name) (List.map_fst_zip h.2.1.symm.le)
    rw [List.map_map] at e
    have d : b.names.Nodup := h.1
    unfold names at d
    rw [← e] at d
    exact d
  have retained : (((l.map g).filter fun p => !p.2).map (·.1.name)).Nodup := by
    rw [List.filter_map, List.map_map]
    have sub := nd.sublist ((List.filter_sublist (p := fun p => !(g p).2) (l := l)).map _)
    have eq : (l.filter fun p => !(g p).2).map (fun p => (g p).1.name) =
        (l.filter fun p => !(g p).2).map (·.1.name) := by
      refine List.map_congr_left fun p hp => retains p ?_
      simpa using (List.mem_filter.mp hp).2
    rw [← eq] at sub
    exact sub
  unfold distinguish
  rw [ite_eq_left retained]
  have m : (x, false) ∈ l.map g := List.mem_map.mpr ⟨_, h.2.2, untouched⟩
  obtain ⟨q, hq, e⟩ := input_of_mem (resolve_keeps old _).flip m
  exact List.mem_map.mpr ⟨q, hq, e rfl⟩

private theorem initial {x : Body} {xs : List Body} (hx : x ∈ xs)
    (f : Body → Option Piece) (e : f x = none) : (x, none) ∈ xs.zip (xs.map f) := by
  induction xs with
  | nil => cases hx
  | cons y ys ih =>
    rw [List.map_cons, List.zip_cons_cons]
    rcases List.mem_cons.mp hx with rfl | m
    · rw [e]
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih m)

/-- An empty place remains empty through each tool and the final assignment of names. -/
theorem _root_.LeanKernel.Spec.outsideSelection_holds : Spec.outsideSelection := by
  intro b c tools only f nd h x hx skip
  unfold splitEach at h
  obtain ⟨_, _, h⟩ := bind_eq_ok.mp h
  dsimp only at h
  split at h
  · cases h
  split at h
  · cases h
  obtain ⟨s, hs, h⟩ := bind_eq_ok.mp h
  cases h
  suffices safe : Safe x s by
    refine finish safe _ _ rfl ?_
    rintro ⟨y, p⟩
    dsimp only
    cases p
    · exact fun _ => rfl
    · dsimp only
      split
      · simp
      · exact fun _ => rfl
  refine forIn_eq_ok (P := Safe x) (fun a _ s r hp hr => ?_) ?_ hs
  · obtain ⟨now, ps⟩ := s
    obtain ⟨⟨d, qs⟩, hd, hr⟩ := bind_eq_ok.mp hr
    cases hr
    obtain ⟨live, flags, _, step, rfl⟩ := way_step hd
    exact ⟨_, rfl, safe_step a.1 hp (by rw [live]; decide) step⟩
  · refine ⟨nd, List.length_map _, initial hx _ ?_⟩
    revert skip
    cases only.isEmpty <;> cases x.shown <;> cases only.contains x.name <;> simp

end Bodies

end LeanKernel
