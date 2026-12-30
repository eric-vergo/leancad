import LeanKernel.Parting
import Batteries.Tactic.OpenPrivate
import Proofs.Split.Bodies

/-!
# What several cuts in one feature give, and bodies left out

In this file we state and prove which bodies `Bodies.splitEach`, `Bodies.keep` and `Bodies.without` give. They choose by boundaries,
through `Bodies.split`, and put nothing of these into a recipe.

## Main definitions

* `LeanKernel.Bodies.Cuts`: the parts that splits by the tools of a list make of a part.

## Main statements

* `LeanKernel.Spec.splitEachBodies`: `splitEach` gives the recipes that splits by its tools, one after another, do.
* `LeanKernel.Spec.splitEachDivide`: the bodies that it gives divide what the bodies before did.
* `LeanKernel.Spec.keepBodies`, `LeanKernel.Spec.withoutBodies`: the bodies that are named, and the others, as they are.

## Tags

bodies, split, partition
-/

namespace LeanKernel

/-- `b.Cuts tools c` says that `c` is the part `b` after some splits, each by a tool of `tools`. -/
inductive Bodies.Cuts (b : Bodies) (tools : List Cutter) : Bodies → Prop
  | none : Cuts b tools b
  | split {c d : Bodies} (tool : Cutter) (only : List String) (name : String) :
    Cuts b tools c → tool ∈ tools → c.split tool only name = .ok d → Cuts b tools d

namespace Spec

/-- `splitEach` gives, in order, the recipes of a part that splits by its tools make. Only the names of the bodies are other ones. -/
def splitEachBodies : Prop := ∀ (b t : Bodies) (tools : List (String × Cutter)) (only : List String) (f : String),
  b.splitEach tools only f = .ok t → ∃ c, b.Cuts (tools.map (·.2)) c ∧ t.list.map (·.solid) = c.list.map (·.solid)

/-- The same of one solid. -/
def splitEachSolid : Prop := ∀ (s : Solid) (t : Bodies) (tools : List (String × Cutter)) (f : String),
  s.splitEach tools f = .ok t → ∃ c, (Bodies.mk [.of "" s]).Cuts (tools.map (·.2)) c ∧ t.list.map (·.solid) = c.list.map (·.solid)

/-- What `splitEach` gives divides what the bodies before did, if the tools are tame: together they are the same set, no two have an
interior point in common, and the volumes add up. -/
def splitEachDivide : Prop := ∀ (b t : Bodies) (A : Set Space) (tools : List (String × Cutter)) (only : List String) (f : String),
  b.Divide A → (∀ c ∈ tools, c.2.Tame) → b.splitEach tools only f = .ok t → t.Divide A

/-- `keep` gives the bodies that are named, as they are and in order, and there is one. -/
def keepBodies : Prop := ∀ (b t : Bodies) (l : List String), b.keep l = .ok t → t.list = b.list.filter (·.name ∈ l) ∧ l ≠ []

/-- `without` gives the bodies that are not named, as they are and in order, and there is one. -/
def withoutBodies : Prop := ∀ (b t : Bodies) (l : List String), b.without l = .ok t → t.list = b.list.filter (·.name ∉ l) ∧ t.list ≠ []

end Spec

private theorem bind_eq_ok {ε α β : Type} {m : Except ε α} {f : α → Except ε β} {t : β} :
    m >>= f = .ok t ↔ ∃ x, m = .ok x ∧ f x = .ok t := by
  cases m <;> simp [bind, Except.bind]

/-- What holds before a loop and is kept by each round that does not refuse holds after it. -/
private theorem forIn_eq_ok {α β : Type} {f : α → β → Res (ForInStep β)} {P : β → Prop} : ∀ {l : List α} {s t : β},
    (∀ a ∈ l, ∀ s r, P s → f a s = .ok r → ∃ u, r = .yield u ∧ P u) → P s → forIn l s f = .ok t → P t
  | [], _, _, _, hs, h => by cases h; exact hs
  | a :: l, s, t, hf, hs, h => by
    rw [List.forIn_cons] at h
    obtain ⟨r, hr, h⟩ := bind_eq_ok.1 h
    obtain ⟨u, rfl, hu⟩ := hf a List.mem_cons_self s r hs hr
    exact forIn_eq_ok (fun b hb => hf b (List.mem_cons_of_mem _ hb)) hu h

private theorem of_mapError {ε ε' α : Type} {x : Except ε α} {f : ε → ε'} {a : α} (h : x.mapError f = .ok a) : x = .ok a := by
  cases x with
  | error _ => cases h
  | ok _ => exact congrArg _ (Except.ok.inj h)

private theorem named_solids (old : List String) (xs : List (Body × Bool)) :
    ((Bodies.distinguish old xs).map Prod.fst).map Body.solid = xs.map (·.1.solid) := by
  rw [List.map_map]
  symm
  rw [← List.forall₂_eq_eq_eq, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
  exact (Bodies.distinguish_order old xs).imp fun _ _ he => (congrArg Body.solid he).symm

namespace Bodies

open private Piece advance splitWay selected from LeanKernel.Parting

private theorem selected_mem {ns : List String} {ps : List (Option Piece)} {n : String}
    (m : n ∈ selected ns ps) : n ∈ ns := by
  obtain ⟨⟨y, p⟩, hp, eq⟩ := List.mem_filterMap.mp m
  dsimp only at eq
  split at eq
  · obtain rfl := Option.some.inj eq
    exact (List.of_mem_zip hp).1
  · cases eq

private theorem check_iff {b : Bodies} {l : List String} :
    b.refuseUnknown l = .ok () ↔ ∀ n ∈ l, b.names.count n = 1 := by
  induction l with
  | nil =>
    simp [refuseUnknown]
    rfl
  | cons n l ih =>
    unfold refuseUnknown at ih ⊢
    rw [List.forIn_cons]
    by_cases h : b.names.count n = 1
    · simp only [h, one_ne_zero, ite_false, lt_irrefl, gt_iff_lt, List.forall_mem_cons,
        true_and]
      exact ih
    · constructor
      · intro run
        by_cases z : b.names.count n = 0
        · simp only [z, ite_true] at run
          cases run
        · have many : b.names.count n > 1 := by omega
          simp only [z, many, ite_false, ite_true] at run
          cases run
      · exact fun k => (h (k n List.mem_cons_self)).elim

private theorem chosen_iff {ns : List String} {ps : List (Option Piece)} {n : String}
    {p : Option Piece} (m : (n, p) ∈ ns.zip ps)
    (one : ∀ k ∈ selected ns ps, ns.count k = 1) (len : ns.length = ps.length) :
    (selected ns ps).contains n = p.isSome := by
  apply Bool.eq_iff_iff.mpr
  rw [List.contains_iff_mem]
  constructor
  · intro hn
    have count := one n hn
    rw [← List.map_fst_zip len.le, List.count_eq_countP, List.countP_map,
      List.countP_eq_length_filter] at count
    obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp count
    have unique : ∀ q, (n, q) ∈ ns.zip ps → (n, q) = a := by
      intro q hq
      apply List.mem_singleton.mp
      rw [← ha]
      exact List.mem_filter.mpr ⟨hq, by simp⟩
    obtain ⟨⟨y, q⟩, hq, eq⟩ := List.mem_filterMap.mp hn
    dsimp only at eq
    split at eq
    · rename_i yes
      have yn : y = n := Option.some.inj eq
      subst y
      have same := (unique p m).trans (unique q hq).symm
      rwa [(Prod.mk.inj same).2]
    · cases eq
  · intro yes
    exact List.mem_filterMap.mpr ⟨(n, p), m, by simp [yes]⟩

/-- The proof translates valid places into an equivalent argument for the named API. -/
private theorem named_mask {b : Bodies} {ps : List (Option Piece)}
    (len : ps.length = b.list.length) (live : ps.any Option.isSome = true)
    (check : b.refuseUnknown (selected b.names ps) = .ok ()) :
    (selected b.names ps).isEmpty = false ∧
    b.list.map (fun x => (selected b.names ps).contains x.name) = ps.map Option.isSome := by
  have l : b.names.length = ps.length := by rw [names, List.length_map, len]
  have left := List.map_fst_zip l.le
  have right := List.map_snd_zip l.symm.le
  constructor
  · obtain ⟨p, hp, yes⟩ := List.any_eq_true.mp live
    rw [← right] at hp
    obtain ⟨⟨n, q⟩, hq, e⟩ := List.mem_map.mp hp
    change q = p at e
    subst p
    exact List.isEmpty_eq_false_iff.mpr (List.ne_nil_of_mem
      (show n ∈ selected b.names ps from List.mem_filterMap.mpr ⟨(n, q), hq, by simp [yes]⟩))
  · let pick := fun n => (selected b.names ps).contains n
    have e : b.names.map pick = ps.map Option.isSome := by
      calc
        _ = ((b.names.zip ps).map Prod.fst).map pick := congrArg (List.map pick) left.symm
        _ = ((b.names.zip ps).map Prod.snd).map Option.isSome := by
          rw [List.map_map, List.map_map]
          apply List.map_congr_left
          rintro ⟨n, p⟩ hp
          exact chosen_iff hp (check_iff.mp check) l
        _ = _ := congrArg (List.map Option.isSome) right
    rw [names, List.map_map] at e
    exact e

/-- The way, cutter, flags and records all come from the same successful loop step. -/
theorem way_step {b d : Bodies} {ps qs : List (Option Piece)} {a : String × Cutter}
    {f : String} (h : splitWay f a (b, ps) = .ok (d, qs)) :
    (selected b.names ps).isEmpty = false ∧
    ∃ flags, b.splitMask a.2 (ps.map Option.isSome) s!"{f}.{a.1}" = .ok (d, flags) ∧
      b.splitStep a.2 (selected b.names ps) s!"{f}.{a.1}" = .ok (d, flags) ∧
      qs = advance a.1 ps flags := by
  unfold splitWay at h
  dsimp only at h
  split at h
  · cases h
  rename_i live
  have any : ps.any Option.isSome = true := by
    simpa only [Bool.not_eq_true', Bool.not_eq_false] using live
  have result :
      b.refuseUnknown (selected b.names ps) = .ok () ∧
      ∃ flags, b.splitMask a.2 (ps.map Option.isSome) s!"{f}.{a.1}" = .ok (d, flags) ∧
        qs = advance a.1 ps flags := by
    split at h
    · obtain ⟨u, hu, h⟩ := bind_eq_ok.mp h
      cases u
      have check := of_mapError (of_mapError hu)
      obtain ⟨⟨_, flags⟩, hs, h⟩ := bind_eq_ok.mp h
      cases h
      exact ⟨check, flags, of_mapError hs, rfl⟩
    · rename_i nd
      have check : b.refuseUnknown (selected b.names ps) = .ok () :=
        check_iff.mpr fun _ hm => List.count_eq_one_of_mem (not_not.mp nd) (selected_mem hm)
      obtain ⟨⟨_, flags⟩, hs, h⟩ := bind_eq_ok.mp h
      cases h
      exact ⟨check, flags, of_mapError hs, rfl⟩
  obtain ⟨check, flags, run, eq⟩ := result
  have len := (Spec.splitMaskRuns_holds _ _ _ _ _ _ run).1
  rw [List.length_map] at len
  obtain ⟨some', active⟩ := named_mask len any check
  refine ⟨some', flags, run, ?_, eq⟩
  unfold splitStep Res.during
  rw [check]
  simp only [some', Bool.false_eq_true, ite_false]
  rw [active]
  exact run

private theorem advance_size (way : String) :
    ∀ (ps : List (Option Piece)) (gs : List (List Body)), ps.length = gs.length →
      (∀ g ∈ gs, g.length = 1 ∨ g.length = 2) →
      (advance way ps (gs.map (·.length != 1))).length = gs.flatten.length
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ | _ :: _, [], h, _ => by cases h
  | p :: ps, g :: gs, h, hg => by
    have ih := advance_size way ps gs (Nat.succ.inj h) (fun x m => hg x (List.mem_cons_of_mem _ m))
    unfold advance at ih ⊢
    rcases hg g List.mem_cons_self with l | l <;>
      simp only [List.map_cons, List.zip_cons_cons, List.flatMap_cons, List.length_append, ih,
        List.flatten_cons, l] <;> simp

/-- The position records and the returned bodies remain aligned after each successful step. -/
theorem advance_length {b d : Bodies} {tool : Cutter} {only : List String} {name : String}
    {flags : List Bool} (h : b.splitStep tool only name = .ok (d, flags)) (way : String)
    {ps : List (Option Piece)} (len : ps.length = b.list.length) :
    (advance way ps flags).length = d.list.length := by
  obtain ⟨_, t, gs, _, _, e, u, shape⟩ := Spec.splitStepRuns_holds _ _ _ _ _ _ h
  rw [u, e, ← (Bodies.cutList_order _ _).length_eq]
  refine advance_size way ps gs (len.trans shape.length_eq) fun g hg => ?_
  obtain ⟨x, _, hx⟩ := Bodies.input_of_mem shape hg
  by_cases a : (if only.isEmpty then x.shown.isNone else only.contains x.name) = true
  · rw [ite_eq_left a] at hx
    obtain ⟨_, rfl | rfl⟩ := hx <;> simp [Body.halves]
  · rw [ite_eq_right a] at hx
    rw [hx]
    exact .inl rfl

/-- Discarding the flags gives the single-tool operation. -/
theorem split_of_step {b d : Bodies} {tool : Cutter} {only : List String} {name : String}
    {flags : List Bool} (h : b.splitStep tool only name = .ok (d, flags)) :
    b.split tool only name = .ok d := by
  unfold split
  rw [h]
  rfl

end Bodies

theorem Spec.splitEachBodies_holds : Spec.splitEachBodies := fun b t tools only f h => by
  unfold Bodies.splitEach at h
  obtain ⟨_, _, h⟩ := bind_eq_ok.1 h
  dsimp only at h
  split at h
  · cases h
  split at h
  · cases h
  obtain ⟨s, hs, h⟩ := bind_eq_ok.1 h
  cases h
  suffices info : b.Cuts (tools.map (·.2)) s.1 ∧ s.2.length = s.1.list.length by
    refine ⟨s.1, info.1, ?_⟩
    rw [named_solids, List.map_map]
    have unpair := congrArg (List.map Body.solid) (List.map_fst_zip info.2.symm.le)
    rw [List.map_map] at unpair
    refine Eq.trans ?_ unpair
    apply List.map_congr_left
    rintro ⟨x, p⟩ _
    dsimp only [Function.comp_apply]
    cases p with
    | none => rfl
    | some _ =>
      dsimp only
      split <;> rfl
  refine forIn_eq_ok (P := fun s => b.Cuts (tools.map (·.2)) s.1 ∧ s.2.length = s.1.list.length)
    (fun a ha s r hp hr => ?_) ?_ hs
  · obtain ⟨now, ps⟩ := s
    obtain ⟨⟨d, qs⟩, hd, hr⟩ := bind_eq_ok.1 hr
    cases hr
    obtain ⟨_, _, _, step, rfl⟩ := Bodies.way_step hd
    exact ⟨_, rfl, .split a.2 _ _ hp.1 (List.mem_map_of_mem ha) (Bodies.split_of_step step),
      Bodies.advance_length step a.1 hp.2⟩
  · exact ⟨.none, List.length_map _⟩

theorem Spec.splitEachSolid_holds : Spec.splitEachSolid := fun _ _ tools f h =>
  Spec.splitEachBodies_holds _ _ tools [] f h

theorem Bodies.Cuts.divide {b c : Bodies} {tools : List Cutter} (h : b.Cuts tools c) {A : Set Space} (hb : b.Divide A)
    (ht : ∀ t ∈ tools, t.Tame) : c.Divide A := by
  induction h with
  | none => exact hb
  | split _ _ _ _ m e ih => exact ih.split (ht _ m) e

theorem Spec.splitEachDivide_holds : Spec.splitEachDivide := fun b t A tools only f hb ht h => by
  obtain ⟨c, hc, e⟩ := Spec.splitEachBodies_holds b t tools only f h
  have d := hc.divide hb fun t m => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 m
    exact ht a ha
  refine d.congr ?_
  simpa [Function.comp_def] using congrArg (List.map Solid.regular) e

theorem Spec.keepBodies_holds : Spec.keepBodies := fun b t l h => by
  simp only [Bodies.keep, Res.during_eq_ok] at h
  obtain ⟨_, _, h⟩ := bind_eq_ok.1 h
  split at h
  · cases h
  rename_i n
  cases h
  exact ⟨by simp, by simpa using n⟩

theorem Spec.withoutBodies_holds : Spec.withoutBodies := fun b t l h => by
  simp only [Bodies.without, Res.during_eq_ok] at h
  obtain ⟨_, _, h⟩ := bind_eq_ok.1 h
  split at h
  · cases h
  rename_i n
  cases h
  exact ⟨by simp, by simpa using n⟩

end LeanKernel
