import LeanKernel.Cutting
import Proofs.Split.Bodies

/-!
# Which bodies a split gives

`Bodies.split` finds out itself which bodies the tool goes through. In this file we name what it finds, as tests that Lean's
kernel can work out one body at a time, and prove that `split` then gives the bodies that `Bodies.splitAs` would, being told.

The tests are for Lean's kernel to work out where boxes tell on which side of the tool each body is. Where they do not,
`split` builds a boundary. That can take functions of floating-point numbers that Lean's kernel does not work out, such as the
sine.

## Main definitions

* `LeanKernel.Res.told`: a part with the bodies split that a list names.
* `LeanKernel.Res.hasTool`, `LeanKernel.Res.cutsAt`: the tests.

## Main statements

* `LeanKernel.split_eq_told`: where the tests pass, `split` gives the part `told`.

## Tags

split, box, decision procedure
-/

namespace LeanKernel

private theorem mapM_of_forall {ε α β : Type*} {f : α → Except ε β} {g : α → β} :
    ∀ {l : List α}, (∀ x ∈ l, f x = .ok (g x)) → l.mapM f = .ok (l.map g)
  | [], _ => rfl
  | x :: l, h => by
    rw [List.mapM_cons, h x List.mem_cons_self, mapM_of_forall fun y hy => h y (List.mem_cons_of_mem _ hy)]
    rfl

namespace Bodies

/-- A box that holds the bodies, where they have one, as `split` gives it to a cutter. -/
def box? (b : Bodies) : Option Box := (b.list.mapM Body.box?).bind Solid.joinBoxes

/-- The solid that splits the bodies `b` by `tool` in the feature `f`. -/
def toolOf (b : Bodies) (tool : Cutter) (f : String) : Res Solid := (tool.solidFor b.box?).map (b.knife · f)

end Bodies

/-- `x.told tool f through` is the part `x` with each body that `through` names split by `tool` in the feature `f`. -/
def Res.told (x : Res Bodies) (tool : Cutter) (f : String) (through : List String) : Res Bodies :=
  feature (do let b ← x; return b.splitAs (← b.toolOf tool f) f through) f

/-- Whether the kernel accepts the solid that splits the part `x` by `tool`, and that solid has no face that may cut no
body, and every body is an exact solid with an exact box, and one at least is named by `through`. -/
def Res.hasTool (x : Res Bodies) (tool : Cutter) (f : String) (through : List String) : Bool := match x with
  | .error _ => false
  | .ok b => b.list.all (·.boundMark == .exact) && b.list.all (·.shown.isNone) && (tool.carried b.box?).isEmpty && b.list.any (through.contains ·.name) && match b.toolOf tool f with
    | .error _ => false
    | .ok t => t.no.isNone

/-- Whether the kernel finds, by what is exact, that the body `x` is on one side of `tool` if `whole` says so, and that `tool` goes through
it if not. -/
def Body.goes (x : Body) (tool : Solid) (f : String) (whole : Bool) : Bool := match x.box?.bind (x.solid.seenBy tool) with
  | some s => x.boxMark tool == .exact && (s != .through) == whole
  | none => x.cutMark tool [] (x.halves tool f) == .exact && match (x.halves tool f).anyM (·.isEmpty) with
    | .error _ => false
    | .ok w => w == whole

/-- Whether the kernel finds of each body of the part `x` with its place in `l` that `tool` goes through it if `through` names
it, and that it is on one side of `tool` if not. -/
def Res.cutsAt (x : Res Bodies) (tool : Cutter) (f : String) (through : List String) (l : List ℕ) : Bool := match x with
  | .error _ => false
  | .ok b => match b.toolOf tool f with
    | .error _ => false
    | .ok t => l.all fun i => match b.list[i]? with
      | none => true
      | some y => y.goes t f (!through.contains y.name)

private theorem eq_exact {m : Exactness} (h : (m == .exact) = true) : m = .exact := by
  cases m <;> first | rfl | cases h

private theorem of_goes {x : Body} {tool : Solid} {f : String} {w : Bool} (h : x.goes tool f w = true) :
    x.isWhole tool f = .ok w ∧ x.cutMark tool [] (x.halves tool f) = .exact := by
  unfold Body.goes at h
  unfold Body.isWhole
  cases k : x.box?.bind (x.solid.seenBy tool) with
  | some s =>
    rw [k] at h
    obtain ⟨m, h⟩ := Bool.and_eq_true_iff.1 h
    refine ⟨congrArg _ (eq_of_beq h), ?_⟩
    unfold Body.cutMark
    simp [k, eq_exact m]
  | none =>
    rw [k] at h
    dsimp only at h ⊢
    obtain ⟨m, h⟩ := Bool.and_eq_true_iff.1 h
    refine ⟨?_, eq_exact m⟩
    cases e : (x.halves tool f).anyM (·.isEmpty) with
    | error _ => rw [e] at h; cases h
    | ok v => rw [e] at h; exact congrArg _ (eq_of_beq h)

private theorem foldl_exact : ∀ {l : List Body}, (∀ x ∈ l, x.boundMark = .exact) → l.foldl (fun m y => m.min y.boundMark) Exactness.exact = Exactness.exact
  | [], _ => rfl
  | x :: l, h => by
    rw [List.foldl_cons, h x List.mem_cons_self]
    exact foldl_exact fun y hy => h y (List.mem_cons_of_mem _ hy)

private theorem map_marked (l : List Body) : l.map (·.marked .exact) = l := by
  have e : (fun x : Body => x.marked .exact) = id := rfl
  rw [e, List.map_id]

private theorem cut_of_isWhole {x : Body} {tool : Solid} {f : String} {w : Bool} (h : x.isWhole tool f = .ok w) :
    x.cut tool [] f = .ok (if w = true then [x] else x.halves tool f) := by
  unfold Body.cut
  dsimp only
  unfold Body.isWhole at h
  cases k : x.box?.bind (x.solid.seenBy tool) with
  | some s =>
    rw [k] at h
    obtain rfl := Except.ok.inj h
    dsimp only
    cases s != Solid.Seen.through <;> rfl
  | none =>
    rw [k] at h
    dsimp only at h ⊢
    rw [h]
    cases w <;> rfl

/-- Where the kernel finds of every body what `through` says, `split` does not refuse, and gives the bodies of `told`. -/
theorem split_eq_told {x : Res Bodies} {tool : Cutter} {f : String} {through : List String} {n : ℕ}
    (ht : x.hasTool tool f through = true) (hn : x.toOption.all (·.list.length ≤ n) = true)
    (hl : ∀ i, i < n → x.cutsAt tool f through [i] = true) :
    feature (do (← x).split tool [] f) f = x.told tool f through := by
  cases x with
  | error _ => cases ht
  | ok b =>
    unfold Res.hasTool at ht
    unfold Res.cutsAt at hl
    unfold Res.told
    dsimp only at ht hl
    cases hs : tool.solidFor b.box? with
    | error e => simp [Bodies.toolOf, hs, Except.map] at ht
    | ok s =>
    have made : b.toolOf tool f = .ok (b.knife s f) := by unfold Bodies.toolOf; rw [hs]; rfl
    rw [made] at ht hl
    simp only [Bool.and_eq_true, List.isEmpty_iff, List.any_eq_true, List.all_eq_true] at ht
    obtain ⟨⟨⟨⟨hm, hx⟩, hc⟩, y, hy, hyt⟩, no⟩ := ht
    replace hm : ∀ x ∈ b.list, x.boundMark = .exact := fun x h => eq_exact (hm x h)
    replace no := Option.isNone_iff_eq_none.1 no
    have exact : b.list.filter (·.shown.isNone) = b.list := List.filter_eq_self.2 hx
    refine congrArg (feature · f) ?_
    change b.split tool [] f = (do return b.splitAs (← b.toolOf tool f) f through)
    rw [made]
    let g : Body → List Body := fun x => if through.contains x.name then x.halves (b.knife s f) f else [x]
    let named : List Carried → Solid → Body → Res (List Body) := fun l t x => (x.cut t l f).map fun r =>
      let mark := (b.list.foldl (fun m y => m.min y.boundMark) Exactness.exact).min (x.cutMark t l (if r.length = 1 then x.halves t f else r))
      r.map (·.marked mark)
    have step : ∀ x ∈ b.list, named [] (b.knife s f) x = .ok (g x) := by
      intro x hx
      obtain ⟨i, hi, e⟩ := List.getElem_of_mem hx
      have k := hl i (Nat.lt_of_lt_of_le hi (by simpa [Except.toOption] using hn))
      simp only [List.all_cons, List.all_nil, Bool.and_true, List.getElem?_eq_getElem hi, e] at k
      obtain ⟨w, m⟩ := of_goes k
      dsimp only [named]
      rw [cut_of_isWhole w, foldl_exact hm]
      dsimp only [Except.map, g]
      cases through.contains x.name
      · simp only [Bool.not_false, ite_true, List.length_singleton, m]
        exact congrArg _ (map_marked _)
      · have pair : (x.halves (b.knife s f) f).length ≠ 1 := by simp [Body.halves]
        simp only [Bool.not_true, Bool.false_eq_true, ite_false, pair, m]
        exact congrArg _ (map_marked _)
    have two : ((b.list.map g).all (·.length = 1)) = false := by
      rw [Bool.eq_false_iff]
      intro n
      have := List.all_eq_true.1 n (g y) (List.mem_map_of_mem hy)
      have gx : g y = y.halves (b.knife s f) f := ite_eq_left hyt
      simp [gx, Body.halves] at this
    unfold Bodies.split Res.during
    simp only [Bodies.refuseUnknown, List.forIn_nil]
    rw [exact]
    let only : List String := []
    let go : List Carried → Solid → Body → Task (Res (List Body)) := fun l t x =>
      if only.isEmpty && x.shown.isSome || !only.isEmpty && !only.contains x.name then .pure (.ok [x])
      else Task.spawn fun _ => named l t x
    change Except.mapError _ (do
      let solid ← tool.solidFor b.box?
      if let some why := solid.no then throwThe Refusal why
      let l ← ((b.list.map (go (tool.carried b.box?) (b.knife solid f))).map Task.get).mapM id
      if l.all (·.length = 1) then refuse .invalid "the tool goes through no body"
      return ⟨l.flatten⟩ : Res Bodies) = _
    rw [hs, hc]
    dsimp only [bind, Except.bind]
    split
    · rename_i why e
      rw [← Solid.no_knife b s f, no] at e; cases e
    rw [List.mapM_map, List.mapM_map]
    have run : b.list.mapM ((id ∘ Task.get) ∘ go [] (b.knife s f)) = .ok (b.list.map g) := mapM_of_forall fun x h => by
      have exactly := Option.isNone_iff_eq_none.1 (hx x h)
      simp only [Function.comp_apply, id_eq, go, only, exactly, List.isEmpty_nil, Option.isSome_none, Bool.and_false, Bool.not_true,
        Bool.false_and, Bool.or_false, Bool.false_eq_true, ite_false]
      exact step x h
    rw [run]
    dsimp only
    rw [two]
    change Except.ok (Bodies.mk (b.list.map g).flatten) = _
    rw [← List.flatMap_def]
    rfl

/-- What the kernel finds of a list of bodies it finds of each. -/
theorem Res.cutsAt_of_mem {x : Res Bodies} {tool : Cutter} {f : String} {through : List String} {l : List ℕ}
    (h : x.cutsAt tool f through l = true) {i : ℕ} (hi : i ∈ l) : x.cutsAt tool f through [i] = true := by
  cases x with
  | error _ => cases h
  | ok b =>
    unfold Res.cutsAt at h ⊢
    dsimp only at h ⊢
    cases e : b.toolOf tool f with
    | error _ => rw [e] at h; cases h
    | ok t =>
      rw [e] at h
      dsimp only at h ⊢
      rw [List.all_cons, List.all_nil, Bool.and_true]
      exact List.all_eq_true.1 h i hi

/-- The bodies can be looked at in several lists. -/
theorem Res.cutsAt_of_lists {x : Res Bodies} {tool : Cutter} {f : String} {through : List String} {n : ℕ}
    (ls : List (List ℕ)) (hc : ((List.range n).all fun i => ls.any (·.contains i)) = true)
    (h : ∀ l ∈ ls, x.cutsAt tool f through l = true) : ∀ i, i < n → x.cutsAt tool f through [i] = true := fun i hi => by
  obtain ⟨l, hl, m⟩ := List.any_eq_true.1 (List.all_eq_true.1 hc i (List.mem_range.2 hi))
  exact Res.cutsAt_of_mem (h l hl) (List.contains_iff_mem.1 m)

/-- The part `told` comes from the solid that `x` does. -/
theorem Bodies.come_told {x : Res Bodies} {s : Solid} (h : x.Come s) {tool : Cutter} (ht : tool.Tame) {f : String}
    {through : List String} (hh : x.hasTool tool f through = true) : (x.told tool f through).Come s := by
  cases x with
  | error _ => cases hh
  | ok b =>
    unfold Res.hasTool at hh
    dsimp only at hh
    cases hs : tool.solidFor b.box? with
    | error e => simp [Bodies.toolOf, hs, Except.map] at hh
    | ok t =>
    have made : b.toolOf tool f = .ok (b.knife t f) := by unfold Bodies.toolOf; rw [hs]; rfl
    rw [made] at hh
    have no : t.no = none := by
      rw [← Solid.no_knife b t f]
      simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hh
      exact hh.2
    intro c e
    unfold Res.told at e
    replace e : feature (do return b.splitAs (← b.toolOf tool f) f through) f = .ok c := e
    rw [made] at e
    exact .feature f (.splitAs _ f through (h b rfl) ((ht _ t hs no).knife b f)) e

end LeanKernel
