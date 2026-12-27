import Proofs.BodyNaming
import Proofs.Bare
import Proofs.Kinds
import Proofs.Marks
import Proofs.Reported
import Proofs.Split.Sets
import Proofs.Split.Statements

/-!
# The bodies of a split divide the solid

In this file we prove the statements of `Proofs/Split/Statements.lean` about one split. `Proofs/Split/Steps.lean` puts splits together.

## Main statements

* `LeanKernel.Solid.tame_of_accepted`: when a tool meets the condition.
* `LeanKernel.Spec.splitWhole_holds`, `LeanKernel.Spec.splitApart_holds`, `LeanKernel.Spec.splitVolume_holds`,
  `LeanKernel.Spec.splitMissed_holds`: one split of one solid.
* `LeanKernel.Bodies.Divide.splitAs`, `LeanKernel.Bodies.Divide.split`, `LeanKernel.Bodies.Divide.feature`: one step of a
  chain.
* `LeanKernel.Spec.splitRuns_holds`: what `Bodies.split` gives.

## Tags

split, body, regularized set, volume, partition
-/

open MeasureTheory Set

namespace LeanKernel

/-! ### When a tool is tame -/

/-- A recipe that the kernel accepts is tame, if its surfaces are of the kinds in `Surf.Tested`. -/
theorem Solid.tame_of_accepted {s : Solid} (h : s.no = none) (k : ∀ f ∈ s.surfsOf, f.Tested) : s.Tame :=
  (Solid.proper_of_accepted (Solid.fit_of_no h) h k).tame (Solid.fit_of_no h)

theorem Solid.regular_congr {s t : Solid} (h : s.bare = t.bare) : s.regular = t.regular := by
  rw [← s.regular_bare, h, t.regular_bare]

theorem Body.regular_marked (x : Body) (m : Exactness) : (x.marked m).solid.regular = x.solid.regular := by
  unfold Body.marked
  split
  exacts [rfl, Solid.regular_congr (Solid.bare_withMark _ _)]

theorem Solid.tame_congr {s t : Solid} (h : s.bare = t.bare) : s.Tame ↔ t.Tame := by
  unfold Solid.Tame
  rw [← s.surfsOf_bare, h, t.surfsOf_bare]

theorem Solid.regular_called (s : Solid) (f : String) : (s.called f).regular = s.regular :=
  Solid.regular_congr (s.bare_called f)

theorem Solid.Tame.called {s : Solid} (h : s.Tame) (f : String) : (s.called f).Tame :=
  (Solid.tame_congr (s.bare_called f)).2 h

/-! ### One split -/

theorem Spec.splitWhole_holds : Spec.splitWhole := fun s t h =>
  closure_interior_inter_union_diff s.points (Spec.nullFrontier_holds t h).1

theorem Spec.splitApart_holds : Spec.splitApart := fun s t => disjoint_interior_pieces s.points t.points

theorem Solid.volume_lt_top {s : Solid} (h : Bornology.IsBounded s.points) : volume s.regular < ⊤ :=
  (Solid.isCompact_regular h).measure_lt_top

theorem Spec.splitVolume_holds : Spec.splitVolume := fun s t h => by
  refine ⟨?_, fun b => ⟨Solid.volume_lt_top (b.subset inter_subset_left),
    Solid.volume_lt_top (b.subset sdiff_subset), Solid.volume_lt_top b⟩⟩
  have z : MeasureTheory.volume ((s ∩ t).regular ∩ (s \ t).regular) = 0 :=
    measure_mono_null (pieces_inter_subset_frontier s.points t.points) (Spec.nullFrontier_holds t h).2
  rw [← measure_union_add_inter _ (s \ t).isClosed_regular.measurableSet, z, add_zero, Spec.splitWhole_holds s t h]

theorem Spec.splitMissed_holds : Spec.splitMissed := fun s t h =>
  ⟨closure_interior_inter_eq_empty_iff s.points t.points, fun e => by
    rw [← Spec.splitWhole_holds s t h, e, empty_union]⟩

/-! ### The bodies of a part -/

namespace Bodies

/-- One body divides its solid. -/
theorem divide_one (name : String) (s : Solid) : (⟨[.of name s]⟩ : Bodies).Divide s.regular :=
  ⟨by simp [Body.of], by simp, by simp [Body.of]⟩

/-- Whether bodies divide a set depends on their closed solids alone. -/
theorem Divide.congr {b c : Bodies} {A : Set Space} (h : b.Divide A)
    (e : c.list.map (fun x => x.solid.regular) = b.list.map fun x => x.solid.regular) : c.Divide A := by
  have key : ∀ d : Bodies, d.Divide A ↔ (⋃ P ∈ d.list.map (fun x => x.solid.regular), P = A) ∧
      (d.list.map fun x => x.solid.regular).Pairwise (fun P Q => Disjoint (interior P) (interior Q)) ∧
      ((d.list.map fun x => x.solid.regular).map fun P => MeasureTheory.volume P).sum = MeasureTheory.volume A :=
    fun d => by
      rw [List.pairwise_map, List.map_map]
      have u : ⋃ P ∈ d.list.map (fun x => x.solid.regular), P = ⋃ x ∈ d.list, x.solid.regular := by
        ext p; simp
      rw [u]
      exact ⟨fun k => ⟨k.whole, k.apart, k.volume⟩, fun k => ⟨k.1, k.2.1, k.2.2⟩⟩
  rw [key, e, ← key]
  exact h

/-- A body has at most the volume of what is divided. -/
theorem Divide.volume_le {b : Bodies} {A : Set Space} (h : b.Divide A) {x : Body} (hx : x ∈ b.list) :
    MeasureTheory.volume x.solid.regular ≤ MeasureTheory.volume A :=
  measure_mono ((subset_biUnion_of_mem (s := {x | x ∈ b.list}) (u := fun x : Body => x.solid.regular) hx).trans
    h.whole.subset)

/-- What the bodies `l` have to do with the body `x` that they came from: they make it up, without a common interior
point, and with its volume. -/
private structure Of (x : Body) (l : List Body) : Prop where
  whole : ⋃ y ∈ l, y.solid.regular = x.solid.regular
  apart : l.Pairwise fun y z => Disjoint (interior y.solid.regular) (interior z.solid.regular)
  volume : (l.map fun y => volume y.solid.regular).sum = volume x.solid.regular

private theorem Of.same {x y : Body} (h : y.solid.regular = x.solid.regular) : Of x [y] :=
  ⟨by simp [h], by simp, by simp [h]⟩

private theorem Of.halves (x : Body) {t : Solid} (h : t.Tame) (f : String) : Of x (x.halves t f) := by
  refine ⟨?_, ?_, ?_⟩
  · simpa [Body.halves, Body.of] using Spec.splitWhole_holds x.solid t h
  · simpa [Body.halves, Body.of] using Spec.splitApart_holds x.solid t
  · simpa [Body.halves, Body.of] using (Spec.splitVolume_holds x.solid t h).1

private theorem Of.either {x : Body} {t : Solid} {f : String} {p : Prop} [Decidable p] (h : t.Tame) :
    Of x (if p then x.halves t f else [x]) := by
  split
  exacts [Of.halves x h f, Of.same rfl]

private theorem Of.marked {x : Body} {l : List Body} (h : Of x l) (m : Exactness) : Of x (l.map (·.marked m)) := by
  refine ⟨?_, ?_, ?_⟩
  · simpa [Body.regular_marked] using h.whole
  · simpa [List.pairwise_map, Body.regular_marked] using h.apart
  · simpa [Function.comp_def, Body.regular_marked] using h.volume

private theorem Of.ite {x : Body} {l m : List Body} {p : Prop} [Decidable p] (hl : Of x l) (hm : Of x m) : Of x (if p then l else m) := by
  split
  exacts [hl, hm]

/-- Where each body is replaced by bodies that make it up, the new bodies divide what the old ones did. -/
private theorem Divide.replace {b c : Bodies} {A : Set Space} (h : b.Divide A) {g : Body → List Body}
    (hg : ∀ x ∈ b.list, Of x (g x)) (e : c.list = b.list.flatMap g) : c.Divide A := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← h.whole, e]
    ext p
    simp only [mem_iUnion₂, List.mem_flatMap, exists_prop]
    constructor
    · rintro ⟨y, ⟨x, hx, hy⟩, m⟩
      exact ⟨x, hx, (hg x hx).whole ▸ mem_iUnion₂.2 ⟨y, hy, m⟩⟩
    · rintro ⟨x, hx, m⟩
      obtain ⟨y, hy, m⟩ := mem_iUnion₂.1 ((hg x hx).whole.symm ▸ m)
      exact ⟨y, ⟨x, hx, hy⟩, m⟩
  · rw [e, List.pairwise_flatMap]
    have sub : ∀ x ∈ b.list, ∀ y ∈ g x, interior y.solid.regular ⊆ interior x.solid.regular := fun x hx y hy =>
      interior_mono (((subset_biUnion_of_mem (s := {y | y ∈ g x}) (u := fun y : Body => y.solid.regular) hy)).trans
        (hg x hx).whole.subset)
    refine ⟨fun x hx => (hg x hx).apart, h.apart.imp_of_mem fun {x y} hx hy d u hu v hv => ?_⟩
    exact d.mono (sub x hx u hu) (sub y hy v hv)
  · rw [← h.volume, e]
    clear e h
    generalize b.list = l at hg
    induction l with
    | nil => rfl
    | cons x l ih =>
      rw [List.flatMap_cons, List.map_append, List.sum_append, (hg x List.mem_cons_self).volume,
        ih fun y hy => hg y (List.mem_cons_of_mem _ hy), List.map_cons, List.sum_cons]

private theorem Divide.replaceNamed {b c : Bodies} {A : Set Space} (h : b.Divide A)
    {g : Body → List Body} (hg : ∀ x ∈ b.list, Of x (g x))
    (e : c.list = cutList b.names (b.list.map g)) : c.Divide A := by
  have raw : (Bodies.mk (b.list.flatMap g)).Divide A := h.replace hg rfl
  apply raw.congr
  rw [e]
  simpa only [List.flatMap_def, List.map_map, Function.comp_def] using
    congrArg (List.map Solid.regular) (cutList_solids b.names (b.list.map g))

/-- A split of some of the bodies divides what they did. -/
theorem Divide.splitAs {b : Bodies} {A : Set Space} (h : b.Divide A) {tool : Solid} (ht : tool.Tame) (f : String)
    (through : List String) : (b.splitAs tool f through).Divide A :=
  h.replaceNamed (g := fun x => if through.contains x.name then x.halves tool f else [x]) (fun x _ => by
    split
    exacts [Of.halves x ht f, Of.same rfl]) rfl

end Bodies

/-! ### What `split` gives -/

private theorem ok_of_mapError {ε ε' α : Type*} {x : Except ε α} {f : ε → ε'} {a : α} (h : x.mapError f = .ok a) :
    x = .ok a := by
  cases x with
  | error e => cases h
  | ok b => exact congrArg _ (Except.ok.inj h)

private theorem exists_of_bind {ε α β : Type*} {x : Except ε α} {f : α → Except ε β} {b : β}
    (h : x.bind f = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩

private theorem map_of_mapM {ε α β γ : Type*} {f : α → Except ε β} {φ : α → γ} {ψ : β → γ} :
    ∀ {l : List α} {m : List β}, l.mapM f = .ok m → (∀ x r, f x = .ok r → ψ r = φ x) → m.map ψ = l.map φ
  | [], m, h, _ => by
    rw [List.mapM_nil] at h
    obtain rfl := Except.ok.inj h
    rfl
  | x :: l, m, h, k => by
    rw [List.mapM_cons] at h
    obtain ⟨r, hr, h⟩ := exists_of_bind h
    obtain ⟨m', hm, h⟩ := exists_of_bind h
    obtain rfl := Except.ok.inj h
    rw [List.map_cons, List.map_cons, map_of_mapM hm k, k x r hr]

private theorem groups_of_mapM {α β : Type} {f : α → Res β} :
    ∀ {l : List α} {r : List β}, l.mapM f = .ok r →
    List.Forall₂ (fun x y => f x = .ok y) l r
  | [], _, h => by cases h; exact .nil
  | _ :: _, _, h => by
    rw [List.mapM_cons] at h
    obtain ⟨_, hy, h⟩ := exists_of_bind h
    obtain ⟨_, hs, h⟩ := exists_of_bind h
    cases h
    exact .cons hy (groups_of_mapM hs)

/-- What `Body.cut` gives, including the decision when a cut misses. -/
private theorem cut_eq {x : Body} {tool : Solid} {l : List Carried} {f : String} {r : List Body}
    (h : x.cut tool l f = .ok r) :
    ∃ w, x.isWhole tool f = .ok w ∧ r = if w then [x] else x.halves tool f := by
  unfold Body.cut at h
  dsimp only at h
  unfold Body.isWhole
  have fin : ∀ {w : Bool} {m : Res PUnit}, ((if w = true then pure [x] else m >>= fun _ => pure (x.halves tool f)) :
      Res (List Body)) = .ok r → r = if w then [x] else x.halves tool f := by
    intro w m h
    cases w with
    | true => exact (Except.ok.inj h).symm
    | false =>
      obtain ⟨_, -, h⟩ := exists_of_bind h
      exact (Except.ok.inj h).symm
  cases k : x.box?.bind (x.solid.seenBy tool) with
  | some s => rw [k] at h; exact ⟨_, rfl, fin h⟩
  | none =>
    rw [k] at h
    obtain ⟨w, hw, h⟩ := exists_of_bind h
    exact ⟨w, hw, fin h⟩

theorem Solid.no_called (s : Solid) (f : String) : (s.called f).no = s.no := by
  rw [← (s.called f).no_bare, s.bare_called, s.no_bare]

theorem Solid.no_knife (b : Bodies) (s : Solid) (f : String) : (b.knife s f).no = s.no := by
  rw [← (b.knife s f).no_bare, b.bare_knife, s.no_bare]

theorem Solid.Tame.knife {s : Solid} (h : s.Tame) (b : Bodies) (f : String) : (b.knife s f).Tame :=
  (Solid.tame_congr (b.bare_knife s f)).2 h

/-- The tool's successful whole-body test determines both the output group and its flag. -/
theorem Spec.splitMaskRuns_holds : Spec.splitMaskRuns := by
  intro b c tool take name flags h
  unfold Bodies.splitMask Res.during at h
  replace h := ok_of_mapError h
  split at h
  · cases h
  rename_i length
  obtain ⟨t, ht, h⟩ := exists_of_bind h
  dsimp only at h
  split at h
  · cases h
  rename_i hn
  replace hn := Option.eq_none_iff_forall_ne_some.2 hn
  obtain ⟨m, hm, h⟩ := exists_of_bind h
  split at h
  · cases h
  cases h
  refine ⟨not_not.mp length, _, t, m, rfl, ht, hn, rfl, rfl, ?_⟩
  rw [List.mapM_map, List.mapM_map] at hm
  refine (groups_of_mapM hm).imp ?_
  rintro ⟨x, chosen⟩ r hr
  dsimp only [Function.comp_apply, id_eq] at hr ⊢
  cases chosen with
  | false => exact (Except.ok.inj hr).symm
  | true =>
    change (x.cut _ _ _).map _ = .ok r at hr
    cases k : x.cut (b.knife t name) (tool.carried _) name with
    | error _ => rw [k] at hr; cases hr
    | ok l =>
      rw [k] at hr
      obtain rfl := Except.ok.inj hr
      obtain ⟨w, hw, rfl⟩ := cut_eq k
      refine ⟨w, hw, ?_⟩
      cases w <;> rfl

private theorem step_detail {b c : Bodies} {tool : Cutter} {only : List String} {name : String}
    {flags : List Bool} (h : b.splitStep tool only name = .ok (c, flags)) :
    ∃ box t gs, tool.solidFor box = .ok t ∧ t.no = none ∧
      c.list = Bodies.cutList b.names gs ∧ flags = gs.map (·.length != 1) ∧
      gs = b.list.map fun x =>
        if (if only.isEmpty then x.shown.isNone else only.contains x.name) then
          (if x.isWhole (b.knife t name) name matches .ok false then
            x.halves (b.knife t name) name else [x]).map
            (·.marked (b.bound.min (x.cutMark (b.knife t name) (tool.carried box)
              (x.halves (b.knife t name) name))))
        else [x] := by
  unfold Bodies.splitStep at h
  obtain ⟨_, _, h⟩ := exists_of_bind h
  obtain ⟨_, box, t, gs, _, ht, hn, e, u, shape⟩ := Spec.splitMaskRuns_holds _ _ _ _ _ _ h
  refine ⟨box, t, gs, ht, hn, e, u, ?_⟩
  rw [Bodies.zip_choices, List.forall₂_map_left_iff] at shape
  symm
  rw [← List.forall₂_eq_eq_eq, List.forall₂_map_left_iff]
  refine shape.imp fun x g hx => ?_
  dsimp only at hx
  by_cases a : (if only.isEmpty then x.shown.isNone else only.contains x.name) = true
  · simp only [a, ite_true] at hx ⊢
    obtain ⟨w, hw, rfl⟩ := hx
    rw [hw]
    cases w <;> rfl
  · simp only [a, Bool.false_eq_true, ite_false] at hx ⊢
    exact hx.symm

/-- Each flag describes precisely the group at that input position. -/
theorem Spec.splitStepRuns_holds : Spec.splitStepRuns := by
  intro b d tool only f flags h
  obtain ⟨box, t, gs, ht, hn, e, u, rfl⟩ := step_detail h
  refine ⟨box, t, _, ht, hn, e, u, ?_⟩
  rw [List.forall₂_map_right_iff, List.forall₂_same]
  intro x _
  by_cases a : (if only.isEmpty then x.shown.isNone else only.contains x.name) = true
  · simp only [a, ite_true]
    split <;> first | exact ⟨_, .inr rfl⟩ | exact ⟨_, .inl rfl⟩
  · simp only [ite_eq_right a]

theorem Spec.splitRuns_holds : Spec.splitRuns := by
  intro b c tool only name h
  unfold Bodies.split at h
  obtain ⟨⟨d, flags⟩, hs, h⟩ := exists_of_bind h
  cases h
  obtain ⟨box, t, gs, ht, hn, e, _, rfl⟩ := step_detail hs
  exact ⟨box, t, ht, hn, e⟩

namespace Bodies

/-- What `split` gives divides what the bodies that were split did. -/
theorem Divide.split {b c : Bodies} {A : Set Space} (h : b.Divide A) {tool : Cutter} (ht : tool.Tame)
    {only : List String} {name : String} (e : b.split tool only name = .ok c) : c.Divide A := by
  obtain ⟨box, t, hb, hn, e⟩ := Spec.splitRuns_holds b c tool only name e
  refine h.replaceNamed (fun x _ => ?_) e
  exact .ite ((Of.either ((ht box t hb hn).knife b name)).marked _) (.same rfl)

/-- The names that a feature gives change nothing in what the bodies are. -/
theorem regular_feature {b c : Bodies} {name : String} (e : LeanKernel.feature (.ok b) name = .ok c) :
    c.list.map (fun x => x.solid.regular) = b.list.map fun x => x.solid.regular := by
  replace e := ok_of_mapError e
  obtain ⟨l, hl, e⟩ := exists_of_bind (show Named.called name b = .ok c from e)
  obtain rfl := Except.ok.inj e
  refine map_of_mapM hl fun x y hy => ?_
  split at hy
  · obtain rfl := Except.ok.inj hy
    rfl
  obtain ⟨t, ht, hy⟩ := exists_of_bind hy
  obtain rfl : t = x.solid := by
    unfold Solid.sound at ht
    split at ht
    · cases ht
    · exact (Except.ok.inj ht).symm
  split at hy
  · obtain rfl := Except.ok.inj hy
    rfl
  · obtain rfl := Except.ok.inj hy
    exact x.solid.regular_called name

/-- What the bodies of a part divide, they divide with the names of a feature. -/
theorem Divide.feature {b c : Bodies} {A : Set Space} (h : b.Divide A) {name : String}
    (e : LeanKernel.feature (.ok b) name = .ok c) : c.Divide A := h.congr (regular_feature e)

end Bodies

end LeanKernel
