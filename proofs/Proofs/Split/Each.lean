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
  (l.zip flags).flatMap fun (n, w) => if w then [s!"{under n f}.inside", s!"{under n f}.outside"] else [n]

/-- Whether the names in between, from `l` on, tell the bodies apart, for tools of the ways `ways` that go through the bodies that
`flags` says. -/
def tellsApart (name : String) : (ways l : List String) → (flags : List (List Bool)) → Bool
  | w :: ways, l, m :: flags =>
    let f := s!"{name}.{w}"
    let next := partedNames f l m
    decide l.Nodup && (l.zip m).all (fun (n, w) => next.contains s!"{under n f}.inside" == w) && tellsApart name ways next flags
  | _, _, _ => true

/-- Whether `splitEach` takes the ways `ways`, and its names tell the bodies apart (`tellsApart`). -/
def tells (name : String) (ways l : List String) (flags : List (List Bool)) : Bool :=
  !ways.isEmpty && !(ways.any fun w => w.isEmpty || w == "core" || decide ('.' ∈ w.toList) || ways.count w > 1) && tellsApart name ways l flags

private theorem names_parted (b : Bodies) (t : Solid) (f : String) :
    (b.parted t f).names = partedNames f b.names (b.list.map (·.through t)) := by
  unfold names parted partedNames
  dsimp only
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

private theorem refuseUnknown_ok {b : Bodies} (h : b.names.Nodup) : ∀ {l : List String}, (∀ n ∈ l, n ∈ b.names) →
    b.refuseUnknown l = .ok ()
  | [], _ => rfl
  | n :: l, k => by
    have one : b.names.count n = 1 := List.count_eq_one_of_mem h (k n List.mem_cons_self)
    have ih := refuseUnknown_ok h (l := l) fun m hm => k m (List.mem_cons_of_mem _ hm)
    unfold refuseUnknown at ih ⊢
    rw [List.forIn_cons]
    simp only [one, one_ne_zero, ite_false, lt_irrefl, gt_iff_lt]
    exact ih

open private Piece Piece.now Piece.after from LeanKernel.Parting

private theorem names_after {f way : String} {m : List String} : ∀ {ps : List Piece} {flags : List Bool}, ps.length = flags.length →
    (((ps.map Piece.now).zip flags).all fun (n, w) => m.contains s!"{under n f}.inside" == w) = true →
    (ps.flatMap (Piece.after · f way m)).map Piece.now = partedNames f (ps.map Piece.now) flags
  | [], [], _, _ => rfl
  | p :: ps, w :: flags, e, h => by
    rw [List.map_cons, List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at h
    have ih := names_after (way := way) (Nat.succ.inj e) h.2
    have k : m.contains s!"{under (Piece.now p) f}.inside" = w := eq_of_beq h.1
    unfold partedNames at ih ⊢
    rw [List.flatMap_cons, List.map_append, ih, List.map_cons, List.zip_cons_cons, List.flatMap_cons]
    refine congrArg (· ++ _) ?_
    unfold Piece.after
    unfold under at k ⊢
    dsimp only at k ⊢
    rw [k]
    cases w <;> rfl

private theorem loop {name : String} {body : String × Cutter → Bodies × List Piece → Res (ForInStep (Bodies × List Piece))}
    (hb : ∀ p s n, s.1.split p.2 (s.2.map Piece.now) s!"{name}.{p.1}" = .ok n →
      body p s = .ok (.yield (n, s.2.flatMap (Piece.after · s!"{name}.{p.1}" p.1 n.names)))) :
    ∀ {tools : List (String × Cutter)} {ls : List (List Bool)} {b d now : Bodies} {ps : List Piece},
      b.Splits (tools.map (·.2)) ls d → now.Alike b → ps.map Piece.now = now.names →
      tellsApart name (tools.map (·.1)) now.names ls = true → ∃ r, forIn tools (now, ps) body = .ok r ∧ r.1.Alike d
  | [], _, _, _, now, ps, h, a, _, _ => by
    cases h
    exact ⟨(now, ps), rfl, a⟩
  | p :: tools, _, b, d, now, ps, h, a, e, n => by
    rw [List.map_cons] at h
    cases h with
    | @cons _ c _ _ t _ ls f hp hc h =>
    have hp' := hp.congr a
    have flags : b.list.map (·.through t) = now.list.map (·.through t) := (a.map_eq fun _ _ k => Body.through_congr k rfl).symm
    rw [flags, List.map_cons] at n
    unfold tellsApart at n
    simp only [Bool.and_eq_true, decide_eq_true_eq] at n
    obtain ⟨⟨apart, told⟩, n⟩ := n
    have s := split_of_passes hp' (only := ps.map Piece.now) s!"{name}.{p.1}"
      (by rw [e]; exact refuseUnknown_ok apart fun _ k => k) (.inr fun x hx => e ▸ List.mem_map_of_mem hx)
    have k := names_parted now t s!"{name}.{p.1}"
    rw [List.forIn_cons, hb p (now, ps) _ s]
    rw [← k] at told n
    refine loop hb h ((a.parted t _ f).trans hc) ?_ n
    rw [names_after (flags := now.list.map (·.through t)) ?_ (by rw [e]; exact told), e, k]
    rw [← List.length_map (f := Piece.now), e, List.length_map]
    unfold names
    rw [List.length_map]

private theorem ok_bind {α β : Type} (a : α) (f : α → Res β) : ((.ok a : Res α) >>= f) = f a := rfl

private theorem exists_bind {α β : Type} {x : Res α} {f : α → Res β} {P : α → Prop} {Q : β → Prop} (h : ∃ r, x = .ok r ∧ P r)
    (k : ∀ r, P r → ∃ c, f r = .ok c ∧ Q c) : ∃ c, (x >>= f) = .ok c ∧ Q c := by
  obtain ⟨r, rfl, p⟩ := h
  exact k r p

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
  obtain ⟨boxed, filled⟩ : (∀ x ∈ b.list, x.shown = none) ∧ b.list.isEmpty = false := by
    generalize tools.map (·.2) = ks at h more
    cases h with
    | nil => exact absurd rfl more
    | cons _ hp =>
      obtain ⟨x, hx, -⟩ := hp.one
      exact ⟨fun x hx => (hp.boxed x hx).1, List.isEmpty_eq_false_iff.2 (List.ne_nil_of_mem hx)⟩
  have all : b.list.filter (·.shown.isNone) = b.list := List.filter_eq_self.2 fun x hx => by rw [boxed x hx]; rfl
  rw [List.isEmpty_map] at some'
  unfold splitEach
  simp only [String.contains_char_eq, show b.refuseUnknown [] = .ok () from rfl, ok_bind, List.isEmpty_nil, ite_true, all, some', ways, List.isEmpty_map, filled,
    Bool.false_eq_true, ite_false]
  refine exists_bind (loop ?_ h (.refl b) (by rw [List.map_map]; rfl) n) fun r a => ⟨_, rfl, ?_⟩
  · intro p s n hs
    rw [hs]
    rfl
  · unfold Alike at a ⊢
    refine List.forall₂_map_left_iff.2 (a.imp fun x y k => ?_)
    split <;> exact ⟨k.1, k.2, k.3⟩

end Bodies

end LeanKernel
