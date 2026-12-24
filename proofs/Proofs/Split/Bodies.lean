import Proofs.Bare
import Proofs.Kinds
import Proofs.Reported
import Proofs.Split.Sets
import Proofs.Split.Statements

/-!
# The bodies of a split divide the solid

In this file we prove the statements of `Proofs/Split/Statements.lean`.

## Main statements

* `LeanKernel.Solid.tame_of_accepted`: when a tool meets the condition.
* `LeanKernel.Spec.splitWhole_holds`, `LeanKernel.Spec.splitApart_holds`, `LeanKernel.Spec.splitVolume_holds`,
  `LeanKernel.Spec.splitMissed_holds`: one split of one solid.
* `LeanKernel.Bodies.Divide.splitAs`, `LeanKernel.Bodies.Divide.split`, `LeanKernel.Bodies.Divide.feature`: one step of a
  chain.
* `LeanKernel.Spec.splitRuns_holds`, `LeanKernel.Spec.splitChain_holds`: what `Bodies.split` gives, and any chain.
* `LeanKernel.Bodies.split_eq_splitAs`: when `Bodies.split` gives what `Bodies.splitAs` says.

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
private theorem Divide.congr {b c : Bodies} {A : Set Space} (h : b.Divide A)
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

/-- A split of some of the bodies divides what they did. -/
theorem Divide.splitAs {b : Bodies} {A : Set Space} (h : b.Divide A) {tool : Solid} (ht : tool.Tame) (f : String)
    (through : List String) : (b.splitAs tool f through).Divide A :=
  h.replace (g := fun x => if through.contains x.name then x.halves tool f else [x]) (fun x _ => by
    split
    exacts [Of.halves x ht f, Of.same rfl]) rfl

end Bodies

/-! ### What `split` gives -/

private theorem ok_of_mapError {ε ε' α : Type*} {x : Except ε α} {f : ε → ε'} {a : α} (h : x.mapError f = .ok a) :
    x = .ok a := by
  cases x with
  | error e => cases h
  | ok b => exact congrArg _ (Except.ok.inj h)

private theorem exists_of_bind {ε : Type*} {α β : Type*} {x : Except ε α} {f : α → Except ε β} {b : β} (h : x.bind f = .ok b) :
    ∃ a, x = .ok a ∧ f a = .ok b := by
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

private theorem flatten_of_mapM {ε α β : Type*} {f : α → Except ε (List β)} {g : α → List β} :
    ∀ {l : List α} {m : List (List β)}, l.mapM f = .ok m → (∀ x r, f x = .ok r → r = g x) → m.flatten = l.flatMap g
  | [], m, h, _ => by
    rw [List.mapM_nil] at h
    obtain rfl := Except.ok.inj h
    rfl
  | x :: l, m, h, k => by
    rw [List.mapM_cons] at h
    obtain ⟨r, hr, h⟩ := exists_of_bind h
    obtain ⟨m', hm, h⟩ := exists_of_bind h
    obtain rfl := Except.ok.inj h
    rw [List.flatten_cons, List.flatMap_cons, flatten_of_mapM hm k, k x r hr]

theorem Spec.splitRuns_holds : Spec.splitRuns := by
  intro b c tool only name h
  unfold Bodies.split Res.during at h
  replace h := ok_of_mapError h
  obtain ⟨_, -, h⟩ := exists_of_bind h
  obtain ⟨t, ht, h⟩ := exists_of_bind h
  obtain ⟨m, hm, h⟩ := exists_of_bind h
  refine ⟨_, t, ht, ?_⟩
  have e : c.list = m.flatten := by
    split at h
    · cases h
    · obtain rfl := Except.ok.inj h
      rfl
  rw [e]
  refine flatten_of_mapM hm fun x r hr => ?_
  dsimp only at hr
  by_cases o : (only.isEmpty || only.contains x.name) = true
  · have o' : (!only.isEmpty && !only.contains x.name) = false := by
      cases ha : only.isEmpty <;> cases hb : only.contains x.name <;> simp_all
    rw [o'] at hr
    replace hr : ((x.halves (t.called name) name).anyM (·.isEmpty) >>= fun e =>
      if e = true then .ok [x] else .ok (x.halves (t.called name) name)) = .ok r := hr
    rw [o, Bool.true_and]
    obtain ⟨p, q, hl⟩ : ∃ p q, x.halves (t.called name) name = [p, q] := ⟨_, _, rfl⟩
    rw [hl] at hr ⊢
    simp only [List.anyM, List.all_cons, List.all_nil, Bool.and_true] at hr ⊢
    cases hp : p.isEmpty with
    | error e => rw [hp] at hr; cases hr
    | ok u =>
      cases u with
      | true => rw [hp] at hr; exact (Except.ok.inj hr).symm
      | false =>
        cases hq : q.isEmpty with
        | error e => rw [hp, hq] at hr; cases hr
        | ok v =>
          rw [hp, hq] at hr
          cases v <;> exact (Except.ok.inj hr).symm
  · have o' : (!only.isEmpty && !only.contains x.name) = true := by
      cases ha : only.isEmpty <;> cases hb : only.contains x.name <;> simp_all
    rw [o'] at hr
    rw [Bool.not_eq_true] at o
    rw [o]
    exact (Except.ok.inj hr).symm

namespace Bodies

/-- What `split` gives divides what the bodies that were split did. -/
theorem Divide.split {b c : Bodies} {A : Set Space} (h : b.Divide A) {tool : Cutter} (ht : tool.Tame)
    {only : List String} {name : String} (e : b.split tool only name = .ok c) : c.Divide A := by
  obtain ⟨box, t, hb, e⟩ := Spec.splitRuns_holds b c tool only name e
  refine h.replace (fun x _ => ?_) e
  split
  exacts [Of.halves x ((ht box t hb).called name) name, Of.same rfl]

/-- The names that a feature gives change nothing in what the bodies are. -/
theorem Divide.feature {b c : Bodies} {A : Set Space} (h : b.Divide A) {name : String}
    (e : LeanKernel.feature (.ok b) name = .ok c) : c.Divide A := by
  replace e := ok_of_mapError e
  obtain ⟨l, hl, e⟩ := exists_of_bind (show Named.called name b = .ok c from e)
  obtain rfl := Except.ok.inj e
  refine h.congr (map_of_mapM hl fun x y hy => ?_)
  split at hy
  · obtain rfl := Except.ok.inj hy
    rfl
  · obtain ⟨t, ht, hy⟩ := exists_of_bind hy
    obtain rfl := Except.ok.inj hy
    change (match x.solid.refusal? with
      | some why => Except.error why
      | none => Except.ok (x.solid.called name)) = Except.ok t at ht
    split at ht
    · cases ht
    · obtain rfl := Except.ok.inj ht
      exact x.solid.regular_called name

end Bodies

theorem Spec.splitChain_holds : Spec.splitChain := by
  intro s b h
  have d : b.Divide s.regular := by
    induction h with
    | one name => exact Bodies.divide_one name s
    | split tool only name _ ht e ih => exact ih.split ht e
    | splitAs tool name through _ ht ih => exact ih.splitAs ht name through
    | feature name _ e ih => exact ih.feature e
  exact ⟨d, fun hb => ⟨Solid.volume_lt_top hb, fun x hx => (d.volume_le hx).trans_lt (Solid.volume_lt_top hb)⟩⟩

/-! ### Where `split` gives what `splitAs` says -/

/-- `b.cutBy tool f through` is whether the kernel finds what `through` says of the split of `b` by `tool` in the feature
`f`: both halves of each body that `through` names have a boundary with a face, and a half of each other body has a boundary
without one. At least one body is named, and every surface of the tool has a name. -/
def Bodies.cutBy (b : Bodies) (tool : Solid) (f : String) (through : List String) : Bool :=
  tool.isNamed && (b.list.any fun x => through.contains x.name) && b.list.all fun x =>
    if through.contains x.name then (x.halves tool f).all (·.isEmpty matches .ok false)
    else (x.halves tool f).anyM (·.isEmpty) matches .ok true

private theorem mapM_of_forall {ε α β : Type*} {f : α → Except ε β} {g : α → β} :
    ∀ {l : List α}, (∀ x ∈ l, f x = .ok (g x)) → l.mapM f = .ok (l.map g)
  | [], _ => rfl
  | x :: l, h => by
    rw [List.mapM_cons, h x List.mem_cons_self, mapM_of_forall fun y hy => h y (List.mem_cons_of_mem _ hy)]
    rfl

/-- Where the kernel finds what `through` says, `split` does not refuse, and gives the bodies of `splitAs`. -/
theorem Bodies.split_eq_splitAs {b : Bodies} {tool : Solid} {f : String} {through : List String}
    (h : b.cutBy tool f through = true) : b.split tool [] f = .ok (b.splitAs tool f through) := by
  simp only [cutBy, Bool.and_eq_true, List.any_eq_true, List.all_eq_true] at h
  obtain ⟨⟨hn, x, hx, hxt⟩, ha⟩ := h
  have c : tool.called f = tool := by unfold Solid.called; rw [ite_eq_left hn]
  let g : Body → List Body := fun x => if through.contains x.name then x.halves tool f else [x]
  have step : ∀ x ∈ b.list, (do
      if !([] : List String).isEmpty && !([] : List String).contains x.name then return [x]
      let l := x.halves (tool.called f) f
      if ← l.anyM (·.isEmpty) then return [x] else return l : Res (List Body)) = .ok (g x) := by
    intro x hx
    have k := ha x hx
    rw [c]
    change ((x.halves tool f).anyM (·.isEmpty) >>= fun e =>
      if e = true then .ok [x] else .ok (x.halves tool f)) = Except.ok (g x)
    dsimp only [g]
    by_cases t : through.contains x.name = true
    · rw [ite_eq_left t] at k ⊢
      obtain ⟨p, q, hl⟩ : ∃ p q, x.halves tool f = [p, q] := ⟨_, _, rfl⟩
      rw [hl] at k ⊢
      simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at k
      have hp : p.isEmpty = .ok false := by
        have := k.1; split at this
        · assumption
        · cases this
      have hq : q.isEmpty = .ok false := by
        have := k.2; split at this
        · assumption
        · cases this
      simp only [List.anyM, hp, hq]
      rfl
    · rw [ite_eq_right t] at k ⊢
      have hp : (x.halves tool f).anyM (·.isEmpty) = .ok true := by
        split at k
        · assumption
        · cases k
      rw [hp]
      rfl
  have two : ((b.list.map g).all (·.length = 1)) = false := by
    rw [Bool.eq_false_iff]
    intro n
    have := List.all_eq_true.1 n (g x) (List.mem_map_of_mem hx)
    have gx : g x = x.halves tool f := ite_eq_left hxt
    simp [gx, Body.halves] at this
  unfold Bodies.split Res.during
  simp only [refuseUnknown, List.forIn_nil]
  change Except.mapError _ ((b.list.mapM _) >>= _) = _
  rw [mapM_of_forall step]
  change Except.mapError _ (if ((b.list.map g).all (·.length = 1)) = true then _ else _) = _
  rw [two]
  change Except.ok (Bodies.mk (b.list.map g).flatten) = _
  rw [← List.flatMap_def]
  rfl

/-- The same for a feature of a file: `feature do (← x).split (← knife)`. -/
theorem feature_split_eq {x y : Res Bodies} {knife : Res Solid} {f : String} {through : List String} (e : x = y)
    (h : (do return (← y).cutBy (← knife) f through : Res Bool).toOption = some true) (name : String) :
    feature (do (← x).split (← knife) [] f) name = feature (do return (← y).splitAs (← knife) f through) name := by
  subst e
  cases x with
  | error _ => cases h
  | ok b =>
    cases knife with
    | error _ => cases h
    | ok t => exact congrArg (feature · name) (Bodies.split_eq_splitAs (Option.some.inj h))

/-! ### Chains, as a file writes them -/

namespace Bodies

/-- `x.Come s` says that the part `x`, if it is not refused, comes from the solid `s` by splits. The theorems below follow
the features of a file: each takes the part before it. -/
def _root_.LeanKernel.Res.Come (x : Res Bodies) (s : Solid) : Prop := ∀ b, x = .ok b → b.From s

/-- What a feature gives where it is not refused, from the step in it. -/
private theorem come_feature {x : Res Bodies} {s : Solid} (h : x.Come s) (name : String) :
    Res.Come (LeanKernel.feature x name) s := by
  intro c e
  obtain ⟨b, rfl, -⟩ := exists_of_bind (ok_of_mapError e)
  exact (h b rfl).feature name e

/-- The first split: `feature do (← base).split (← knife)`. -/
theorem come_first {base knife : Res Solid} {s : Solid} (hs : base = .ok s) (hk : ∀ t, knife = .ok t → t.Tame)
    (split name : String) :
    Res.Come (LeanKernel.feature (do (← base).split (← knife) split) name) s := by
  refine come_feature (fun c e => ?_) name
  obtain ⟨u, hu, e⟩ := exists_of_bind e
  obtain ⟨t, ht, e⟩ := exists_of_bind e
  obtain rfl := Except.ok.inj (hs.symm.trans hu)
  exact .split _ _ _ (.one "") (fun _ u hu => by cases hu; exact hk t ht) e

/-- A further split: `feature do (← bodies).split (← knife) only`. -/
theorem come_split {x : Res Bodies} {knife : Res Solid} {s : Solid} (h : x.Come s)
    (hk : ∀ t, knife = .ok t → t.Tame) (only : List String) (split name : String) :
    Res.Come (LeanKernel.feature (do (← x).split (← knife) only split) name) s := by
  refine come_feature (fun c e => ?_) name
  obtain ⟨b, hb, e⟩ := exists_of_bind e
  obtain ⟨t, ht, e⟩ := exists_of_bind e
  exact .split _ _ _ (h b hb) (fun _ u hu => by cases hu; exact hk t ht) e

/-- A split that says itself which bodies the tool goes through:
`feature do return (← bodies).splitAs (← knife) "top" through`. -/
theorem come_splitAs {x : Res Bodies} {knife : Res Solid} {s : Solid} (h : x.Come s)
    (hk : ∀ t, knife = .ok t → t.Tame) (split : String) (through : List String) (name : String) :
    Res.Come (LeanKernel.feature (do return (← x).splitAs (← knife) split through) name) s := by
  refine come_feature (fun c e => ?_) name
  obtain ⟨b, hb, e⟩ := exists_of_bind e
  obtain ⟨t, ht, e⟩ := exists_of_bind e
  obtain rfl := Except.ok.inj e
  exact .splitAs _ _ _ (h b hb) (hk t ht)

/-- A part of one body, before any split: `feature do return ⟨[.of "" (← base)]⟩`. -/
theorem come_one {base : Res Solid} {s : Solid} (hs : base = .ok s) (body name : String) :
    Res.Come (LeanKernel.feature (do return ⟨[.of body (← base)]⟩) name) s := by
  refine come_feature (fun c e => ?_) name
  obtain ⟨u, hu, e⟩ := exists_of_bind e
  obtain rfl := Except.ok.inj (hs.symm.trans hu)
  obtain rfl := Except.ok.inj e
  exact .one body

end Bodies

end LeanKernel
