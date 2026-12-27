import LeanKernel.Cutting
import Proofs.Names
import Proofs.Split.Steps

/-!
# Which bodies a split gives

`Bodies.split` finds out itself which bodies the tool goes through. In this file we name what it finds, as tests that Lean's
kernel can work out one body at a time, and prove that `split` then gives the bodies that `Bodies.splitAs` would, being told.

The tests pass where cells of a box tell on which side of the tool each body is. Where they do not, `split` builds a boundary, which can
take functions of floating-point numbers that Lean's kernel does not work out, such as the sine, and the tests fail. What cells tell
depends on the recipes without their names, so that it also holds of a part whose bodies and faces have other names.

## Main definitions

* `LeanKernel.Res.told`: a part with the bodies split that a list names.
* `LeanKernel.Res.hasTool`, `LeanKernel.Res.cutsAt`: the tests.
* `LeanKernel.Bodies.Passes`: what they say of a part and a cutter.
* `LeanKernel.Bodies.Alike`: parts that differ only in names.

## Main statements

* `LeanKernel.Bodies.split_of_passes`: which bodies `split` gives where the tests pass.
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

/-! ### What names do not change -/

namespace Solid

theorem extent_bare (s : Solid) : s.bare.extent = s.extent := by
  induction s with
  | prim | refused => rfl
  | union a b ha hb | inter a b ha hb => simp only [bare, extent, ha, hb]
  | diff a b ha _ => simpa only [bare, extent] using ha
  | note _ _ ih => exact ih

theorem refusal?_bare (s : Solid) : s.bare.refusal? = s.refusal? := by
  induction s with
  | prim | refused => rfl
  | union a b ha hb | inter a b ha hb | diff a b ha hb => simp only [bare, refusal?, ha, hb]
  | note _ _ ih => exact ih

theorem exactness_called (s : Solid) (f : String) : (s.called f).exactness = s.exactness := by
  have go : ∀ (s : Solid) count turned before path around,
      (called.go f count turned before path around s).exactness = s.exactness := by
    intro s
    induction s with
    | prim | refused => intros; rfl
    | union a b ha hb | inter a b ha hb | diff a b ha hb => intros; simp only [called.go, exactness, ha, hb]
    | note n s h =>
      intro count turned before path around
      simp only [called.go]
      split
      · rfl
      · split
        · rename_i k
          rw [h, exactness, of_decide_eq_true (Bool.and_eq_true_iff.1 k).1, Exactness.exact_min]
        · simp only [exactness, h]
  unfold called
  split
  · rfl
  · dsimp only
    split
    · exact go s _ false [] [] []
    · refine Eq.trans ?_ (go s (s.pieces []).isSome false [] [] [])
      refine exactness_renoted ?_ _
      exact fun _ => rfl

/-- A recipe that the kernel accepts has no refused part. -/
theorem refusal?_of_no {s : Solid} (h : s.no = none) : s.refusal? = none := by
  induction s with
  | prim => rfl
  | refused => cases h
  | union a b ha hb | inter a b ha hb | diff a b ha hb =>
    unfold no at h
    cases k : a.no with
    | some _ => rw [k] at h; cases h
    | none =>
      rw [k] at h
      unfold refusal?
      rw [ha k, hb h]
      rfl
  | note _ _ ih => exact ih h

theorem treeOf_bare (s : Solid) : ∀ l, Tight.treeOf s.bare l = Tight.treeOf s l := by
  induction s with
  | prim | refused => intro; rfl
  | union a b ha hb | inter a b ha hb | diff a b ha hb => intro; simp only [bare, Tight.treeOf, ha, hb]
  | note _ _ ih => exact ih

theorem seenBy_bare (s t : Solid) (b : Box) : s.bare.seenBy t.bare b = s.seenBy t b := by
  unfold seenBy
  simp only [treeOf_bare]

end Solid

theorem Bodies.exactness_knife (b : Bodies) (s : Solid) (f : String) : (b.knife s f).exactness = s.exactness := by
  unfold Bodies.knife
  split
  · refine Eq.trans ?_ (Solid.exactness_called s f)
    unfold Solid.under
    refine Solid.exactness_renoted ?_ _
    exact fun _ => rfl
  · exact Solid.exactness_called s f

/-- On which side of `t` cells of the box that the recipe of `x` has show the body `x` to be. -/
def Body.side (x : Body) (t : Solid) : Option Solid.Seen := x.solid.extent.bind (x.solid.seenBy t)

/-- Whether such cells show that `t` goes through the body `x`. -/
def Body.through (x : Body) (t : Solid) : Bool := x.side t matches some .through

theorem Body.side_congr {x y : Body} {t u : Solid} (h : x.solid.bare = y.solid.bare) (k : t.bare = u.bare) : x.side t = y.side u := by
  unfold Body.side
  rw [← Solid.extent_bare x.solid, h, Solid.extent_bare]
  refine congrArg _ (funext fun b => ?_)
  rw [← Solid.seenBy_bare, h, k, Solid.seenBy_bare]

theorem Body.through_congr {x y : Body} {t u : Solid} (h : x.solid.bare = y.solid.bare) (k : t.bare = u.bare) :
    x.through t = y.through u := by
  unfold Body.through
  rw [side_congr h k]

private theorem box?_eq {x : Body} (h : x.solid.extent.isSome = true) : x.box? = x.solid.extent := by
  obtain ⟨b, e⟩ := Option.isSome_iff_exists.1 h
  unfold Body.box?
  rw [e]
  rfl

/-! ### What a split gives -/

namespace Bodies

/-- The box that a cutter is made for. -/
def box? (b : Bodies) : Option Box := (b.list.mapM Body.box?).bind Solid.joinBoxes

/-- The solid that splits the bodies `b` by `tool` in the feature `f`. -/
def toolOf (b : Bodies) (tool : Cutter) (f : String) : Res Solid := (tool.solidFor b.box?).map (b.knife · f)

/-- What the kernel finds of the bodies `b` and the cutter `c`, where `c` gives the solid `t`: it accepts `t`, whose recipe is exact, and
which has no face that may cut no body. Every body is a solid with an exact recipe and an exact box, and cells of it tell on which side of `t` the body is. The solid goes through
one body at least. -/
structure Passes (b : Bodies) (c : Cutter) (t : Solid) : Prop where
  made : c.solidFor b.box? = .ok t
  no : t.no = none
  exact : t.exactness = .exact
  carried : c.carried b.box? = []
  boxed : ∀ x ∈ b.list, x.shown = none ∧ x.solid.extent.isSome = true
  exacts : ∀ x ∈ b.list, x.solid.exactness = .exact
  seen : ∀ x ∈ b.list, (x.side t).isSome = true
  one : ∃ x ∈ b.list, x.through t = true

/-- The bodies `b`, with those split by `t` in the feature `f` that `t` goes through. -/
def parted (b : Bodies) (t : Solid) (f : String) : Bodies :=
  ⟨cutList b.names (b.list.map fun x => if x.through t then x.halves (b.knife t f) f else [x])⟩

private theorem foldl_exact : ∀ {l : List Body}, (∀ x ∈ l, x.boundMark = .exact) →
    l.foldl (fun m y => m.min y.boundMark) Exactness.exact = Exactness.exact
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

/-- Where the tests pass, the cut returns the part and its flags. -/
theorem step_of_passes {b : Bodies} {c : Cutter} {t : Solid} (h : b.Passes c t)
    {only : List String} (f : String)
    (ho : b.refuseUnknown only = .ok ()) (hc : only = [] ∨ ∀ x ∈ b.list, x.name ∈ only) :
    ∃ flags, b.splitStep c only f = .ok (b.parted t f, flags) := by
  have hm : ∀ x ∈ b.list, x.boundMark = .exact := fun x hx => by
    unfold Body.boundMark
    exact ite_eq_left (h.boxed x hx).2
  have exact : b.list.filter (·.shown.isNone) = b.list :=
    List.filter_eq_self.2 fun x hx => by rw [(h.boxed x hx).1]; rfl
  let g : Body → List Body := fun x => if x.through t then x.halves (b.knife t f) f else [x]
  let named : List Carried → Solid → Body → Res (List Body) := fun l t x => (x.cut t l f).map fun r =>
    let mark := (b.list.foldl (fun m y => m.min y.boundMark) Exactness.exact).min (x.cutMark t l (if r.length = 1 then x.halves t f else r))
    r.map (·.marked mark)
  have step : ∀ x ∈ b.list, named [] (b.knife t f) x = .ok (g x) := by
    intro x hx
    obtain ⟨s, hs⟩ := Option.isSome_iff_exists.1 (h.seen x hx)
    have k : x.box?.bind (x.solid.seenBy (b.knife t f)) = some s := by
      rw [box?_eq (h.boxed x hx).2]
      exact (Body.side_congr rfl (b.bare_knife t f)).trans hs
    have w : x.isWhole (b.knife t f) f = .ok (s != .through) := by
      unfold Body.isWhole
      rw [k]
    have m : ∀ l, x.cutMark (b.knife t f) [] l = .exact := fun l => by
      have e : x.solid.exactness.min (b.knife t f).exactness = .exact := by
        rw [h.exacts x hx, Bodies.exactness_knife, h.exact]
        rfl
      have z : x.boxMark (b.knife t f) = .exact := by
        unfold Body.boxMark
        simp [e, hm x hx]
      unfold Body.cutMark
      simp [k, z]
    have u : x.through t = !(s != .through) := by
      unfold Body.through
      rw [hs]
      cases s <;> rfl
    dsimp only [named]
    rw [cut_of_isWhole w, foldl_exact hm]
    dsimp only [Except.map, g]
    rw [u, m]
    cases s != Solid.Seen.through <;> exact congrArg _ (map_marked _)
  have two : ((b.list.map g).all (·.length = 1)) = false := by
    obtain ⟨y, hy, hyt⟩ := h.one
    rw [Bool.eq_false_iff]
    intro n
    have := List.all_eq_true.1 n (g y) (List.mem_map_of_mem hy)
    have gx : g y = y.halves (b.knife t f) f := ite_eq_left hyt
    simp [gx, Body.halves] at this
  let go : List Carried → Solid → Body → Task (Res (List Body)) := fun l t x =>
    if !(if only.isEmpty then x.shown.isNone else only.contains x.name) then .pure (.ok [x])
    else Task.spawn fun _ => named l t x
  refine ⟨(b.list.map g).map (·.length != 1), ?_⟩
  unfold Bodies.splitStep Bodies.splitMask Res.during
  rw [ho, exact, Bodies.zip_choices]
  conv_lhs => simp only [List.length_map, ne_eq, not_true_eq_false, ite_false, List.map_map]
  change Except.mapError _ (do
    let solid ← c.solidFor b.box?
    if let some why := solid.no then throwThe Refusal why
    let l ← (b.list.map (Task.get ∘ go (c.carried b.box?) (b.knife solid f))).mapM id
    if l.all (·.length = 1) then refuse .invalid "the tool goes through no body"
    return (⟨cutList b.names l⟩, l.map (·.length != 1)) : Res (Bodies × List Bool)) = _
  rw [h.made, h.carried]
  dsimp only [bind, Except.bind]
  split
  · rename_i why e
    rw [h.no] at e; cases e
  rw [List.mapM_map]
  have run : b.list.mapM (id ∘ Task.get ∘ go [] (b.knife t f)) = .ok (b.list.map g) := mapM_of_forall fun x hx => by
    have o : (!(if only.isEmpty then x.shown.isNone else only.contains x.name)) = false := by
      rcases hc with rfl | hc
      · simp [(h.boxed x hx).1]
      · simp [(h.boxed x hx).1, hc x hx]
    simp only [Function.comp_apply, id_eq, go, o, Bool.false_eq_true, ite_false]
    exact step x hx
  rw [run]
  dsimp only
  rw [two]
  rfl

/-- Where the tests pass, `split` does not refuse, and splits the bodies that the tool goes through.
It may name none of the bodies, or all of them. -/
theorem split_of_passes {b : Bodies} {c : Cutter} {t : Solid} (h : b.Passes c t)
    {only : List String} (f : String)
    (ho : b.refuseUnknown only = .ok ()) (hc : only = [] ∨ ∀ x ∈ b.list, x.name ∈ only) :
    b.split c only f = .ok (b.parted t f) := by
  obtain ⟨_, e⟩ := step_of_passes h f ho hc
  exact split_of_step e

end Bodies

/-! ### The tests -/

private theorem eq_exact {m : Exactness} (h : (m == .exact) = true) : m = .exact := by
  cases m <;> first | rfl | cases h

/-- The part `x` with the bodies split by `tool` that `through` names, as `Bodies.splitAs` does, in the feature `f`. -/
def Res.told (x : Res Bodies) (tool : Cutter) (f : String) (through : List String) : Res Bodies :=
  feature (do let b ← x; return b.splitAs (← b.toolOf tool f) f through) f

/-- Whether the kernel accepts the solid that splits the part `x` by `tool`, and that solid has no face that may cut no
body, and it and every body have exact recipes and boxes, and one body at least is named by `through`. -/
def Res.hasTool (x : Res Bodies) (tool : Cutter) (f : String) (through : List String) : Bool := match x with
  | .error _ => false
  | .ok b => b.list.all (·.solid.exactness == .exact) && b.list.all (·.solid.extent.isSome) && b.list.all (·.shown.isNone) && (tool.carried b.box?).isEmpty &&
    b.list.any (through.contains ·.name) && match b.toolOf tool f with
      | .error _ => false
      | .ok t => t.exactness == .exact && t.no.isNone

/-- Whether cells of a box show that the body `x` is on one side of `tool` if `whole` says so, and that `tool` goes through it if not. -/
def Body.goes (x : Body) (tool : Solid) (whole : Bool) : Bool := match x.side tool with
  | some s => (s != .through) == whole
  | none => false

/-- Whether the kernel finds of each body of the part `x` with its place in `l` that `tool` goes through it if `through` names
it, and that it is on one side of `tool` if not. -/
def Res.cutsAt (x : Res Bodies) (tool : Cutter) (f : String) (through : List String) (l : List ℕ) : Bool := match x with
  | .error _ => false
  | .ok b => match b.toolOf tool f with
    | .error _ => false
    | .ok t => l.all fun i => match b.list[i]? with
      | none => true
      | some y => y.goes t (!through.contains y.name)

/-- What the tests say, where they pass. -/
theorem Res.passes {b : Bodies} {tool : Cutter} {f : String} {through : List String} {n : ℕ}
    (ht : Res.hasTool (.ok b) tool f through = true) (hn : b.list.length ≤ n)
    (hl : ∀ i, i < n → Res.cutsAt (.ok b) tool f through [i] = true) :
    ∃ t, b.Passes tool t ∧ ∀ x ∈ b.list, x.through t = through.contains x.name := by
  unfold Res.hasTool at ht
  unfold Res.cutsAt at hl
  dsimp only at ht hl
  cases hs : tool.solidFor b.box? with
  | error e => simp [Bodies.toolOf, hs, Except.map] at ht
  | ok t =>
  have made : b.toolOf tool f = .ok (b.knife t f) := by unfold Bodies.toolOf; rw [hs]; rfl
  rw [made] at ht hl
  simp only [Bool.and_eq_true, List.isEmpty_iff, List.any_eq_true, List.all_eq_true] at ht
  obtain ⟨⟨⟨⟨⟨hz, hm⟩, hx⟩, hc⟩, y, hy, hyt⟩, zt, no⟩ := ht
  have seen : ∀ x ∈ b.list, ∃ s, x.side t = some s ∧ (s != .through) = !through.contains x.name := by
    intro x hx
    obtain ⟨i, hi, e⟩ := List.getElem_of_mem hx
    have k := hl i (Nat.lt_of_lt_of_le hi hn)
    simp only [List.all_cons, List.all_nil, Bool.and_true, List.getElem?_eq_getElem hi, e] at k
    unfold Body.goes at k
    rw [Body.side_congr rfl (b.bare_knife t f)] at k
    cases e : x.side t with
    | none => rw [e] at k; cases k
    | some s => rw [e] at k; exact ⟨s, rfl, eq_of_beq k⟩
  have names : ∀ x ∈ b.list, x.through t = through.contains x.name := by
    intro x hx
    obtain ⟨s, e, k⟩ := seen x hx
    rw [← Bool.not_not (through.contains x.name), ← k]
    unfold Body.through
    rw [e]
    cases s <;> rfl
  refine ⟨t, ⟨hs, ?_, (b.exactness_knife t f).symm.trans (eq_exact zt), hc, fun x h => ⟨Option.isNone_iff_eq_none.1 (hx x h), hm x h⟩,
    fun x h => eq_exact (hz x h), fun x h => ?_, y, hy, ?_⟩, names⟩
  · rw [← Solid.no_knife b t f]
    exact Option.isNone_iff_eq_none.1 no
  · obtain ⟨s, e, -⟩ := seen x h
    rw [e]; rfl
  · rw [names y hy, hyt]

private theorem parted_eq {b : Bodies} {t : Solid} {through : List String} (h : ∀ x ∈ b.list, x.through t = through.contains x.name)
    (f : String) : b.parted t f = b.splitAs (b.knife t f) f through := by
  unfold Bodies.parted Bodies.splitAs
  exact congrArg (fun l => Bodies.mk (Bodies.cutList b.names l))
    (List.map_congr_left fun x hx => by rw [h x hx])

/-- What `told` gives, in the words of the tests. -/
theorem Res.told_eq {b : Bodies} {tool : Cutter} {t : Solid} (h : b.Passes tool t) {f : String} {through : List String}
    (hn : ∀ x ∈ b.list, x.through t = through.contains x.name) :
    Res.told (.ok b) tool f through = feature (.ok (b.parted t f)) f := by
  have made : b.toolOf tool f = .ok (b.knife t f) := by unfold Bodies.toolOf; rw [h.made]; rfl
  rw [parted_eq hn]
  change feature (do return b.splitAs (← b.toolOf tool f) f through) f = _
  rw [made]
  rfl

/-- Where the kernel finds of every body what `through` says, `split` does not refuse, and gives the bodies of `told`. -/
theorem split_eq_told {x : Res Bodies} {tool : Cutter} {f : String} {through : List String} {n : ℕ}
    (ht : x.hasTool tool f through = true) (hn : x.toOption.all (·.list.length ≤ n) = true)
    (hl : ∀ i, i < n → x.cutsAt tool f through [i] = true) :
    feature (do (← x).split tool [] f) f = x.told tool f through := by
  cases x with
  | error _ => cases ht
  | ok b =>
    obtain ⟨t, p, names⟩ := Res.passes ht (by simpa [Except.toOption] using hn) hl
    rw [Res.told_eq p names]
    exact congrArg (feature · f) (Bodies.split_of_passes p f rfl (.inl rfl))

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

/-! ### Parts that differ only in names -/

namespace Bodies

/-- What two bodies have in common that differ only in names: their recipes without names, and how exact these are. -/
structure _root_.LeanKernel.Body.Alike (x y : Body) : Prop where
  bare : x.solid.bare = y.solid.bare
  exactness : x.solid.exactness = y.solid.exactness
  shown : x.shown.isSome = y.shown.isSome

/-- The bodies of `b` and of `c` have, in order, the same recipes but for names. -/
def Alike (b c : Bodies) : Prop := List.Forall₂ Body.Alike b.list c.list

theorem Alike.refl (b : Bodies) : b.Alike b := List.forall₂_same.2 fun _ _ => ⟨rfl, rfl, rfl⟩

theorem Alike.symm {b c : Bodies} (h : b.Alike c) : c.Alike b := h.flip.imp fun _ _ k => ⟨k.1.symm, k.2.symm, k.3.symm⟩

theorem Alike.trans {b c d : Bodies} (h : b.Alike c) (k : c.Alike d) : b.Alike d := by
  unfold Alike at h k ⊢
  generalize b.list = l, c.list = m, d.list = n at h k
  induction h generalizing n with
  | nil => exact k
  | cons a _ ih =>
    cases k with
    | cons a' k => exact .cons ⟨a.1.trans a'.1, a.2.trans a'.2, a.3.trans a'.3⟩ (ih _ k)

theorem Alike.exists_of_mem {b c : Bodies} (h : b.Alike c) {x : Body} (hx : x ∈ b.list) :
    ∃ y ∈ c.list, x.Alike y := by
  unfold Alike at h
  generalize b.list = l, c.list = m at h hx
  induction h with
  | nil => cases hx
  | cons a _ ih =>
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨_, List.mem_cons_self, a⟩
    · obtain ⟨y, hy, k⟩ := ih hx
      exact ⟨y, List.mem_cons_of_mem _ hy, k⟩

theorem Alike.map_eq {b c : Bodies} (h : b.Alike c) {α : Type*} {f : Body → α}
    (hf : ∀ x y : Body, x.solid.bare = y.solid.bare → f x = f y) : b.list.map f = c.list.map f := by
  unfold Alike at h
  generalize b.list = l, c.list = m at h
  induction h with
  | nil => rfl
  | cons a _ ih => rw [List.map_cons, List.map_cons, hf _ _ a.1, ih]

theorem Alike.divide {b c : Bodies} (h : b.Alike c) {A : Set Space} (k : c.Divide A) : b.Divide A :=
  k.congr (h.map_eq (f := fun x : Body => x.solid.regular) fun _ _ => Solid.regular_congr)

private theorem box?_of_boxed {b : Bodies} (h : ∀ x ∈ b.list, x.solid.extent.isSome = true) :
    b.box? = ((b.list.map fun x : Body => x.solid.extent).mapM id).bind Solid.joinBoxes := by
  have e : b.list.map Body.box? = b.list.map fun x => x.solid.extent := List.map_congr_left fun x hx => box?_eq (h x hx)
  rw [← e, List.mapM_map]
  rfl

/-- What the kernel finds of a part it finds of one that differs in names. -/
theorem Passes.congr {b c : Bodies} {k : Cutter} {t : Solid} (h : c.Passes k t) (e : b.Alike c) : b.Passes k t := by
  have boxed : ∀ x ∈ b.list, x.shown = none ∧ x.solid.extent.isSome = true := fun x hx => by
    obtain ⟨y, hy, a, -, s⟩ := e.exists_of_mem hx
    obtain ⟨n, z⟩ := h.boxed y hy
    refine ⟨?_, ?_⟩
    · rw [n] at s
      exact Option.isNone_iff_eq_none.1 (Option.isSome_eq_false_iff.1 s)
    · rw [← Solid.extent_bare, a, Solid.extent_bare, z]
  have box : b.box? = c.box? := by
    rw [box?_of_boxed fun x hx => (boxed x hx).2, box?_of_boxed fun x hx => (h.boxed x hx).2,
      e.map_eq (f := fun x : Body => x.solid.extent) fun x y a => by rw [← Solid.extent_bare, a, Solid.extent_bare]]
  refine ⟨box ▸ h.made, h.no, h.exact, box ▸ h.carried, boxed, fun x hx => ?_, fun x hx => ?_, ?_⟩
  · obtain ⟨y, hy, a⟩ := e.exists_of_mem hx
    exact a.exactness.trans (h.exacts y hy)
  · obtain ⟨y, hy, a, -⟩ := e.exists_of_mem hx
    rw [Body.side_congr a rfl]
    exact h.seen y hy
  · obtain ⟨y, hy, z⟩ := h.one
    obtain ⟨x, hx, a, -⟩ := e.symm.exists_of_mem hy
    exact ⟨x, hx, (Body.through_congr a rfl).symm.trans z⟩

/-- Choosing fresh names does not change the order or the solids. -/
theorem alike_cutList (old : List String) (gs : List (List Body)) :
    (Bodies.mk gs.flatten).Alike ⟨cutList old gs⟩ :=
  (cutList_order old gs).imp fun x y h => by rw [h]; exact ⟨rfl, rfl, rfl⟩

/-- Parts that differ only in names are split into parts that do. -/
theorem Alike.parted {b c : Bodies} (h : b.Alike c) (t : Solid) (f g : String) : (b.parted t f).Alike (c.parted t g) := by
  have k : (b.knife t f).bare = (c.knife t g).bare := (b.bare_knife t f).trans (c.bare_knife t g).symm
  have e : (b.knife t f).exactness = (c.knife t g).exactness := (b.exactness_knife t f).trans (c.exactness_knife t g).symm
  unfold Bodies.parted
  refine (alike_cutList _ _).symm.trans (Alike.trans ?_ (alike_cutList _ _))
  unfold Alike at *
  dsimp only
  rw [← List.flatMap_def, ← List.flatMap_def]
  generalize b.knife t f = u, c.knife t g = v at k e
  generalize b.list = l, c.list = m at h
  induction h with
  | nil => exact .nil
  | cons a _ ih =>
    rw [List.flatMap_cons, List.flatMap_cons]
    refine List.rel_append ?_ ih
    rw [Body.through_congr a.1 rfl]
    split
    · exact .cons ⟨congrArg₂ Solid.inter a.1 k, congrArg₂ Exactness.min a.2 e, rfl⟩
        (.cons ⟨congrArg₂ Solid.diff a.1 k, congrArg₂ Exactness.min a.2 e, rfl⟩ .nil)
    · exact .cons a .nil

private theorem forall₂_of_mapM {ε α β : Type*} {f : α → Except ε β} {R : α → β → Prop} :
    ∀ {l : List α} {m : List β}, l.mapM f = .ok m → (∀ x r, f x = .ok r → R x r) → List.Forall₂ R l m
  | [], m, h, _ => by
    rw [List.mapM_nil] at h
    obtain rfl := Except.ok.inj h
    exact .nil
  | x :: l, m, h, k => by
    rw [List.mapM_cons] at h
    cases hr : f x with
    | error _ => rw [hr] at h; cases h
    | ok r =>
      rw [hr] at h
      cases hm : l.mapM f with
      | error _ => rw [hm] at h; cases h
      | ok m' =>
        rw [hm] at h
        obtain rfl := Except.ok.inj h
        exact .cons (k x r hr) (forall₂_of_mapM hm k)

/-- What a feature changes, where it is not refused: the names of faces. -/
theorem of_feature {b c : Bodies} {f : String} (h : feature (.ok b) f = .ok c) :
    List.Forall₂ (fun x y : Body => x.name = y.name ∧ x.Alike y) b.list c.list := by
  unfold feature at h
  cases hl : (Named.called f b : Res Bodies) with
  | error _ => simp [Except.bind, hl, Except.mapError] at h
  | ok d =>
    obtain rfl : d = c := by simpa [Except.bind, hl, Except.mapError] using h
    change (do return ⟨← b.list.mapM _⟩ : Res Bodies) = _ at hl
    cases hm : b.list.mapM (fun x : Body => do
      if x.shown.isSome then return x
      let s ← x.solid.sound x.name
      if s.isNamed then return x else return .of x.name (s.called f) : Body → Res Body) with
    | error _ => rw [hm] at hl; cases hl
    | ok l =>
      rw [hm] at hl
      obtain rfl := Except.ok.inj hl
      refine forall₂_of_mapM hm fun x y hy => ?_
      split at hy
      · obtain rfl := Except.ok.inj hy
        exact ⟨rfl, rfl, rfl, rfl⟩
      · rename_i s
        unfold Solid.sound at hy
        cases r : x.solid.refusal? with
        | some _ => rw [r] at hy; cases hy
        | none =>
          rw [r] at hy
          have s' : x.shown.isSome = false := Bool.eq_false_iff.2 s
          change (if x.solid.isNamed then pure x else pure (.of x.name (x.solid.called f)) : Res Body) = _ at hy
          split at hy
          · obtain rfl := Except.ok.inj hy
            exact ⟨rfl, rfl, rfl, rfl⟩
          · obtain rfl := Except.ok.inj hy
            exact ⟨rfl, (Solid.bare_called _ _).symm, (Solid.exactness_called _ _).symm, s'⟩

theorem alike_feature {b c : Bodies} {f : String} (h : feature (.ok b) f = .ok c) : b.Alike c :=
  (of_feature h).imp fun _ _ k => k.2

theorem names_feature {b c : Bodies} {f : String} (h : feature (.ok b) f = .ok c) : c.names = b.names := by
  have k := of_feature h
  unfold names
  generalize b.list = l, c.list = m at k
  induction k with
  | nil => rfl
  | cons a _ ih => rw [List.map_cons, List.map_cons, ih, a.1]

/-- A feature is not refused where no body has a refused part. -/
theorem exists_feature {b : Bodies} (h : ∀ x ∈ b.list, x.solid.refusal? = none) (f : String) : ∃ c, feature (.ok b) f = .ok c := by
  let g : Body → Body := fun x => if x.shown.isSome then x else if x.solid.isNamed then x else .of x.name (x.solid.called f)
  have e : b.list.mapM (fun x : Body => (do
      if x.shown.isSome then return x
      let s ← x.solid.sound x.name
      if s.isNamed then return x else return .of x.name (s.called f) : Res Body)) = .ok (b.list.map g) :=
    mapM_of_forall fun x hx => by
      dsimp only [g]
      unfold Solid.sound
      rw [h x hx]
      split
      · rfl
      · change (if x.solid.isNamed then pure x else pure (.of x.name (x.solid.called f)) : Res Body) = _
        split <;> rfl
  refine ⟨⟨b.list.map g⟩, ?_⟩
  unfold feature
  change Except.mapError _ (do return ⟨← b.list.mapM _⟩ : Res Bodies) = _
  rw [e]
  rfl

end Bodies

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
      exact hh.2.2
    intro c e
    unfold Res.told at e
    replace e : feature (do return b.splitAs (← b.toolOf tool f) f through) f = .ok c := e
    rw [made] at e
    exact .feature f (.splitAs _ f through (h b rfl) ((ht _ t hs no).knife b f)) e

end LeanKernel
