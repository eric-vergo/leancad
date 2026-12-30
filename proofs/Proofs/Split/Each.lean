import Batteries.Tactic.OpenPrivate
import Proofs.Split.Runs

/-!
# Splits by several tools in one step

`Bodies.splitEach` splits by the tools of a list, one after another, and names the bodies after the tools that they lie in. In this file
we prove that it is not refused, and gives the bodies of a chain of splits by these tools but for names, where Lean's kernel finds on
which side of each tool each body is, and the names of the bodies tell them apart.

## Main definitions

* `LeanKernel.Bodies.Splits`: a chain of splits in which the tests of `Bodies.Passes` pass.
* `LeanKernel.Bodies.tells`: whether the names that `splitEach` gives in between tell the bodies apart.

## Main statements

* `LeanKernel.Bodies.splitEach_of_splits`: `splitEach` gives the bodies of the chain.

## Tags

split, body, several tools
-/

namespace LeanKernel

namespace Bodies

/-- `b.Splits tools flags d` says that splits by `tools`, one after another, make `d` of `b` but for names. The kernel finds of each
body on which side of each tool it is; the lists of `flags` say, for each tool, through which bodies it goes. -/
inductive Splits : Bodies → List Cutter → List (List Bool) → Bodies → Prop
  | nil (b : Bodies) : Splits b [] [] b
  | cons {b c d : Bodies} {k : Cutter} {t : Solid} {ks : List Cutter} {ls : List (List Bool)} (f : String) :
    b.Passes k t → (b.parted t f).Alike c → Splits c ks ls d → Splits b (k :: ks) (b.list.map (·.through t) :: ls) d

/-- The name under which the feature `f` puts the two halves of the body `n`. -/
def under (n f : String) : String := if n.isEmpty then f else s!"{n}.{f}"

/-- The names after a split in the feature `f` of the bodies with the names `l` that `flags` says. -/
def partedNames (f : String) (l : List String) (flags : List Bool) : List String :=
  issued l <| (l.zip flags).flatMap fun (n, w) =>
    if w then [(s!"{under n f}.inside", true), (s!"{under n f}.outside", true)] else [(n, false)]

/-- Whether the names in between, from `l` on, tell the bodies apart, for tools of the ways `ways` that go through the bodies that
`flags` says. -/
def tellsApart (name : String) : (ways l : List String) → (flags : List (List Bool)) → Bool
  | w :: ways, l, m :: flags =>
    let f := s!"{name}.{w}"
    let next := partedNames f l m
    decide l.Nodup && tellsApart name ways next flags
  | _, _, _ => true

/-- Whether `splitEach` takes the ways `ways`, and its names tell the bodies apart (`tellsApart`). -/
def tells (name : String) (ways l : List String) (flags : List (List Bool)) : Bool :=
  !ways.isEmpty && !(ways.any fun w => w.isEmpty || w == "core" || decide ('.' ∈ w.toList) || ways.count w > 1) && tellsApart name ways l flags

private theorem names_parted (b : Bodies) (t : Solid) (f : String) :
    (b.parted t f).names = partedNames f b.names (b.list.map (·.through t)) := by
  unfold names parted partedNames cutList
  dsimp only
  rw [List.map_map]
  refine ((resolve_spec _ _).1).trans ?_
  apply congrArg (issued _)
  rw [List.flatMap_map]
  induction b.list with
  | nil => rfl
  | cons x l ih =>
    rw [List.flatMap_cons, List.map_append, ih, List.map_cons, List.map_cons, List.zip_cons_cons, List.flatMap_cons]
    refine congrArg (· ++ _) ?_
    dsimp only
    cases x.through t <;> rfl

/-- The names after a step of `told`. -/
theorem names_told {b d : Bodies} {t : Solid} {f : String} (h : feature (.ok (b.parted t f)) f = .ok d) :
    d.names = partedNames f b.names (b.list.map (·.through t)) := (names_feature h).trans (names_parted b t f)

open private Piece advance splitWay from LeanKernel.Parting

private theorem advance_all {ps : List (Option Piece)} (way : String) (flags : List Bool)
    (all : ∀ p ∈ ps, p.isSome = true) : ∀ p ∈ advance way ps flags, p.isSome = true := by
  intro p hp
  obtain ⟨⟨q, cut⟩, hq, hp⟩ := List.mem_flatMap.mp hp
  have yes := all q (List.of_mem_zip hq).1
  cases cut
  · obtain rfl := List.mem_singleton.mp hp
    exact yes
  · rcases List.mem_cons.mp hp with rfl | h
    · simpa using yes
    · obtain rfl := List.mem_singleton.mp h
      simpa using yes

private abbrev Tracked := Bodies × List (Option Piece)

private theorem loop {name : String} {body : String × Cutter → Tracked → Res (ForInStep Tracked)}
    (hb : ∀ (p : String × Cutter) (s : Tracked) n flags,
      s.1.names.Nodup → s.2.any Option.isSome = true →
      s.1.splitMask p.2 (s.2.map Option.isSome) s!"{name}.{p.1}" = .ok (n, flags) →
      body p s = .ok (.yield (n, advance p.1 s.2 flags))) :
    ∀ {tools : List (String × Cutter)} {ls : List (List Bool)} {b d now : Bodies}
      {ps : List (Option Piece)}, b.Splits (tools.map (·.2)) ls d → now.Alike b →
      ps.length = now.list.length → (∀ p ∈ ps, p.isSome = true) →
      tellsApart name (tools.map (·.1)) now.names ls = true →
      ∃ r, forIn tools (now, ps) body = .ok r ∧ r.1.Alike d ∧ r.2.length = r.1.list.length
  | [], _, _, _, now, ps, h, a, len, _, _ => by
    cases h
    exact ⟨(now, ps), rfl, a, len⟩
  | p :: tools, _, b, d, now, ps, h, a, len, all, n => by
    rw [List.map_cons] at h
    cases h with
    | @cons _ c _ _ t _ ls f hp hc h =>
    have hp' := hp.congr a
    have flags : b.list.map (·.through t) = now.list.map (·.through t) := (a.map_eq fun _ _ k => Body.through_congr k rfl).symm
    rw [flags, List.map_cons] at n
    unfold tellsApart at n
    simp only [Bool.and_eq_true, decide_eq_true_eq] at n
    obtain ⟨apart, n⟩ := n
    have live : ps.any Option.isSome = true := by
      obtain ⟨x, hx, _⟩ := hp'.one
      have ne : ps ≠ [] := by
        intro e
        rw [e, List.length_nil, eq_comm, List.length_eq_zero_iff] at len
        exact List.ne_nil_of_mem hx len
      cases ps with
      | nil => exact (ne rfl).elim
      | cons q _ => exact List.any_eq_true.mpr ⟨q, List.mem_cons_self, all q List.mem_cons_self⟩
    obtain ⟨fs, s⟩ := step_of_passes hp' (only := []) s!"{name}.{p.1}" rfl (.inl rfl)
    have mask : ps.map Option.isSome = now.list.map (·.shown.isNone) := by
      rw [List.map_eq_replicate_iff.mpr all, len]
      symm
      apply List.map_eq_replicate_iff.mpr
      intro x hx
      rw [(hp'.boxed x hx).1]
      rfl
    have hs : now.splitMask p.2 (ps.map Option.isSome) s!"{name}.{p.1}" =
        .ok (now.parted t s!"{name}.{p.1}", fs) := by
      rw [mask]
      exact s
    have k := names_parted now t s!"{name}.{p.1}"
    rw [List.forIn_cons, hb p (now, ps) _ fs apart live hs]
    rw [← k] at n
    exact loop hb h ((a.parted t _ f).trans hc) (advance_length s _ len)
      (advance_all _ _ all) n

private theorem ok_bind {α β : Type} (a : α) (f : α → Res β) : ((.ok a : Res α) >>= f) = f a := rfl

private theorem exists_bind {α β : Type} {x : Res α} {f : α → Res β} {P : α → Prop} {Q : β → Prop} (h : ∃ r, x = .ok r ∧ P r)
    (k : ∀ r, P r → ∃ c, f r = .ok c ∧ Q c) : ∃ c, (x >>= f) = .ok c ∧ Q c := by
  obtain ⟨r, rfl, p⟩ := h
  exact k r p

private theorem named_alike (old : List String) (l : List (Body × Bool)) :
    (Bodies.mk ((distinguish old l).map Prod.fst)).Alike ⟨l.map Prod.fst⟩ := by
  unfold Alike
  rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
  exact (distinguish_order old l).flip.imp fun x y k => by
    change x.1 = { y.1 with name := x.1.name } at k
    rw [k]
    exact ⟨rfl, rfl, rfl⟩

/-- **Several tools in one step.** Where the kernel finds on which side of each tool each body is, and the names tell the bodies apart,
`splitEach` is not refused, and gives the bodies of the splits one after another but for names. -/
theorem splitEach_of_splits {b d : Bodies} {tools : List (String × Cutter)} {ls : List (List Bool)} {name : String}
    (h : b.Splits (tools.map (·.2)) ls d) (n : tells name (tools.map (·.1)) b.names ls = true) :
    ∃ c, b.splitEach tools [] name = .ok c ∧ c.Alike d := by
  unfold tells at n
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at n
  obtain ⟨⟨some', ways⟩, n⟩ := n
  have more : tools.map (·.2) ≠ [] := fun e => by
    rw [List.map_eq_nil_iff.1 e] at some'
    cases some'
  have boxed : ∀ x ∈ b.list, x.shown = none := by
    generalize tools.map (·.2) = ks at h more
    cases h with
    | nil => exact absurd rfl more
    | cons _ hp => exact fun x hx => (hp.boxed x hx).1
  rw [List.isEmpty_map] at some'
  unfold splitEach
  simp only [show b.refuseUnknown [] = .ok () from rfl, ok_bind, List.isEmpty_nil, ite_true,
    some', ways, Bool.false_eq_true, ite_false]
  refine exists_bind (loop ?_ h (.refl b) (List.length_map _) ?_ n) fun r a => ⟨_, rfl, ?_⟩
  · intro p s n flags apart live hs
    unfold splitWay
    simp only [live, Bool.not_true, Bool.false_eq_true, ite_false, apart,
      not_true_eq_false, hs]
    rfl
  · intro p hp
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp
    rw [boxed x hx]
    rfl
  · refine (named_alike _ _).trans (Alike.trans ?_ a.1)
    unfold Alike
    rw [List.map_map]
    conv_rhs => rw [← List.map_fst_zip a.2.symm.le]
    rw [List.forall₂_map_right_iff]
    refine List.forall₂_map_left_iff.2 (List.forall₂_same.2 fun x _ => ?_)
    obtain ⟨x, p⟩ := x
    dsimp only [Function.comp_apply]
    cases p with
    | none => exact ⟨rfl, rfl, rfl⟩
    | some _ =>
      dsimp only
      split <;> exact ⟨rfl, rfl, rfl⟩

end Bodies

end LeanKernel
