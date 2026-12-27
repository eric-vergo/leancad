import LeanKernel.Brep
import Proofs.TightTree

/-!
# Sharing a search for irrelevant pairs

The larger search visits each cell once on behalf of the pairs still active there.
For each pair the number of charged cells bounds the cost of a search for that pair alone
(`Brep.apart`), including both subtrees. So a pair that the shared search covers within the
budget of one place passes the search for that pair alone, with the same budget.

## Main statements

* `LeanKernel.Brep.Pairs.still_idle`: reducing a recipe can dismiss only a side
  that the exhaustive test would dismiss.
* `LeanKernel.Brep.Pairs.marked_sound`: every covered pair passes its place checks.
* `LeanKernel.Brep.Pairs.floats_eq`: the decision on the leftover pairs is that of testing each pair alone.
-/

namespace LeanKernel.Brep.Pairs

private theorem tree_all (l : List (ℕ × Bool)) (f : ℕ → Bool) :
    (Rule.tree (.all l)).eval f = (Rule.all l).eval f := by
  induction l with
  | nil => rfl
  | cons q l ih =>
    rcases q with ⟨i, b⟩
    simp only [Rule.tree, Rule.eval, List.foldr_cons, Tight.Tree.eval_both, List.all_cons] at *
    rw [ih]
    rfl

private theorem tree_eval (rule : Rule) (f : ℕ → Bool) :
    rule.tree.eval f = rule.eval f := by
  induction rule with
  | lit => rfl
  | all l => exact tree_all l f
  | and _ _ ih jh => rw [Rule.tree, Tight.Tree.eval_both, ih, jh]; rfl
  | or _ _ ih jh => rw [Rule.tree, Tight.Tree.eval_either, ih, jh]; rfl
  | but _ _ ih jh => rw [Rule.tree, Tight.Tree.eval_but, ih, jh]; rfl

private theorem reduced_eval {known : ℕ → Option Bool} {f : ℕ → Bool}
    (agree : ∀ j, (known j).getD (f j) = f j) (rule : Rule) :
    (rule.tree.cut known).eval f = rule.eval f := by
  rw [Tight.Tree.eval_cut, tree_eval, funext agree]

private theorem all_idle {known : ℕ → Option Bool} {i : ℕ} {rule : Rule}
    (missing : known i = none) (absent : i ∉ (rule.tree.cut known).used)
    (l : List ℕ) (free : ∀ j ∈ l, known j = none) (f : ℕ → Bool)
    (agree : ∀ j, (known j).getD (f j) = f j) : Brep.idle.go rule i l f = true := by
  have extend (k : ℕ) (hk : known k = none) (b : Bool) (g : ℕ → Bool)
      (eg : ∀ j, (known j).getD (g j) = g j) (j : ℕ) :
      (known j).getD (if j = k then b else g j) = (if j = k then b else g j) := by
    by_cases e : j = k
    · subst j; simp [hk]
    · simp only [ite_eq_right e]; exact eg j
  induction l generalizing f with
  | nil =>
    simp only [Brep.idle.go, decide_eq_true_eq]
    rw [← reduced_eval (f := fun j => if j = i then true else f j) (extend i missing true f agree),
      ← reduced_eval (f := fun j => if j = i then false else f j) (extend i missing false f agree)]
    apply Tight.Tree.eval_congr
    intro j hj
    have e : j ≠ i := by
      intro h
      exact absent (h ▸ Tight.Tree.mem_used.mpr hj)
    simp [e]
  | cons k l ih =>
    have hk := free k (by simp)
    have hl : ∀ j ∈ l, known j = none := fun j hj => free j (List.mem_cons_of_mem k hj)
    rw [Brep.idle.go, Bool.and_eq_true]
    exact ⟨ih hl _ (extend k hk true f agree), ih hl _ (extend k hk false f agree)⟩

/-- The reduced recipe can only dismiss a side the exhaustive decision would dismiss. -/
theorem still_idle {known : Array (Option Bool)} {i n : ℕ} {rule : Rule}
    (h : still n rule.tree known i = true) :
    Brep.idle rule (fun k => (known[k]?).join) n i = true := by
  let within := fun (k : ℕ) => (known[k]?).join
  change Brep.idle rule within n i = true
  unfold Brep.idle
  split
  · rfl
  · rename_i miss
    have missing : within i = none := by simpa using miss
    change ((within i).isSome || (!(rule.tree.cut within).used.contains i &&
      (((List.range n).filter fun j => (within j).isNone).filter fun j => j != i).length ≤ 6)) = true at h
    simp [missing] at h
    apply Bool.and_eq_true_iff.mpr
    constructor
    · apply decide_eq_true
      simpa [bne, decide_not, Bool.beq_eq_decide_eq] using h.2
    · apply all_idle (known := within) missing h.1
      · intro j hj
        simpa using (Bool.and_eq_true_iff.mp (List.mem_filter.mp hj).2).2
      · intro j; cases within j <;> rfl

variable {tab : List Surf} {rule : Rule} {fuel cap : ℕ}
  {b : Box} {known : Array (Option Bool)} {jobs : List Job}
  {i j : ℕ} {planes : List (P3 × Surd)} {c : Cost}

/-- `Pays` accounts for the budget that the search for one pair alone (`Brep.apart.go`) returns. -/
private def Pays (tab : List Surf) (rule : Rule) (surfs : List Surf) (planes : List (P3 × Surd))
    (i j fuel : ℕ) (known : Array (Option Bool)) (b : Box) (spent : ℕ) : Prop :=
  ∀ n, spent ≤ n → ∃ left,
    Brep.apart.go tab rule surfs planes tab.length [i, j] [] fuel n known b = some left ∧
    spent + left ≥ n

private theorem pays_node {surfs : List Surf} {spent : ℕ} (pos : 0 < spent)
    (cont : (still tab.length rule.tree (update tab known b) i ||
          still tab.length rule.tree (update tab known b) j) = false →
        ∀ n, spent ≤ n + 1 → ∃ left,
          (b.halves.foldl (fun cur box => cur.bind fun k =>
            Brep.apart.go tab rule surfs planes tab.length [i, j] [] fuel k
              (update tab known b) box) (some n)) = some left ∧ spent + left ≥ n + 1) :
    Pays tab rule surfs planes i j (fuel + 1) known b spent := by
  rintro (_|n) size
  · omega
  rw [Brep.apart.go]
  split
  · exact ⟨n, rfl, by omega⟩
  dsimp only
  split
  · exact ⟨n, rfl, by omega⟩
  rename_i h
  refine cont ?_ n size
  by_cases e : (still tab.length rule.tree (update tab known b) i ||
    still tab.length rule.tree (update tab known b) j) = true
  · apply False.elim
    apply h
    apply Bool.or_eq_true_iff.mpr
    left
    change [i, j].any (Brep.idle rule (fun k => ((update tab known b)[k]?).join) tab.length) = true
    rcases Bool.or_eq_true_iff.mp e with l | r
    · simp [still_idle l]
    · simp [still_idle r]
  · simpa using e

private theorem absent {surfs : List Surf}
    (mem : (i, j) ∈ jobs)
    (no : (i, j) ∉ jobs.filter fun (u, v) =>
      !(still tab.length rule.tree (update tab known b) u ||
        still tab.length rule.tree (update tab known b) v)) :
    Pays tab rule surfs planes i j (fuel + 1) known b 1 := by
  apply pays_node (by decide)
  intro e
  exact False.elim (no (List.mem_filter.mpr ⟨mem, by simp [e]⟩))

private theorem both {surfs : List Surf} {l r : Box} {x y : ℕ}
    (halves : b.halves = [l, r])
    (hl : Pays tab rule surfs planes i j fuel (update tab known b) l x)
    (hr : Pays tab rule surfs planes i j fuel (update tab known b) r y) :
    Pays tab rule surfs planes i j (fuel + 1) known b (1 + x + y) := by
  apply pays_node (by omega)
  intro _ n size
  obtain ⟨m, hx, ex⟩ := hl n (by omega)
  obtain ⟨k, hy, ey⟩ := hr m (by omega)
  refine ⟨k, ?_, by omega⟩
  rw [halves]
  simp [hx, hy]

private theorem bind_some {α β : Type} {x : Option α} {f : α → Option β} {y : β}
    (h : (x >>= f) = some y) : ∃ z, x = some z ∧ f z = some y := by
  cases x with
  | none => contradiction
  | some z => exact ⟨z, rfl, h⟩

private theorem visit_pays {surfs : List Surf}
    (h : visit tab rule.tree fuel cap known b jobs = some c) (mem : (i, j) ∈ jobs) :
    Pays tab rule surfs planes i j fuel known b (c.spent (i, j)) := by
  induction fuel generalizing cap known b jobs c with
  | zero => simp [visit] at h
  | succ fuel ih =>
    cases cap with
    | zero => simp [visit] at h
    | succ cap =>
      let k := update tab known b
      let next := jobs.filter fun (u, v) =>
        !(still tab.length rule.tree k u || still tab.length rule.tree k v)
      rw [visit] at h
      dsimp only at h
      split at h
      · rename_i empty
        have no : (i, j) ∉ next := by
          have en : next.isEmpty = true := empty
          simp [List.isEmpty_iff.mp en]
        cases Option.some.inj h
        exact absent mem no
      split at h
      · rename_i l r halves
        obtain ⟨x, hx, h⟩ := bind_some h
        obtain ⟨y, hy, h⟩ := bind_some h
        change visit tab rule.tree fuel cap k l next = some x at hx
        change visit tab rule.tree fuel x.spare k r next = some y at hy
        have eq : c = ⟨y.spare, fun j => if next.contains j then 1 + x.spent j + y.spent j else 1⟩ :=
          (Option.some.inj h).symm
        rw [eq]
        by_cases e : (i, j) ∈ next
        · simp only [List.contains_iff_mem, ite_eq_left e]
          exact both halves (ih hx e) (ih hy e)
        · simp only [List.contains_iff_mem, ite_eq_right e]
          exact absent mem e
      · contradiction

private theorem marks_visit {tab : List Surf} {rule : Rule} {todo : List Test}
    {box : Box} {jobs : List Job} {cost : Cost}
    (h : marks? tab rule todo = some (box, jobs, cost)) :
    visit tab rule.tree 40 8192 (Array.replicate tab.length none) box jobs = some cost := by
  unfold marks? at h
  split at h
  · dsimp only at h
    split at h
    · contradiction
    obtain ⟨x, hx, h⟩ := bind_some h
    cases Option.some.inj h
    exact hx
  · contradiction

private theorem job_shape {tab : List Surf} {x : Test} {b : Box} {i j : ℕ}
    (h : job? tab b x = some (i, j)) :
    (∃ p : Place, x.2.2 = [p] ∧ p.box = some b) ∧ turns tab [x.1, x.2.1] = [i, j] := by
  unfold job? at h
  obtain ⟨_, g, h⟩ := bind_some h
  have s : single x = some b := by
    by_cases e : single x = some b
    · exact e
    · simp [guard, e] at g
  refine ⟨?_, ?_⟩
  · unfold single at s
    split at s
    · exact ⟨_, rfl, s⟩
    · contradiction
  · split at h
    · cases Option.some.inj h
      assumption
    · contradiction

/-- Every test that the shared search covers passes `quiet`, the check of each place alone. -/
theorem marked_sound {tab : List Surf} {rule : Rule} {todo : List Test} {x : Test}
    {box : Box} {jobs : List Job} {cost : Cost}
    (h : marks? tab rule todo = some (box, jobs, cost))
    (yes : marked tab box jobs cost x = true) : quiet tab rule x = true := by
  unfold marked at yes
  cases e : job? tab box x with
  | none => simp [e] at yes
  | some j =>
    obtain ⟨u, v⟩ := j
    simp [e] at yes
    obtain ⟨⟨p, places, eq⟩, hit⟩ := job_shape e
    obtain ⟨n, search, _⟩ := visit_pays (surfs := [x.1, x.2.1]) (planes := p.planes)
      (marks_visit h) yes.1 4096 yes.2
    unfold quiet
    rw [places]
    simp only [List.all_cons, List.all_nil, Bool.and_true, eq, Option.any_some]
    have no : turns tab [] = [] := by
      unfold turns
      apply List.filterMap_eq_nil_iff.mpr
      rintro ⟨_, _⟩ _
      rfl
    change (Brep.apart.go tab rule [x.1, x.2.1] p.planes tab.length (turns tab [x.1, x.2.1])
      (turns tab []) 40 4096 (Array.replicate tab.length none) box).isSome = true
    rw [hit, no, search]
    rfl

private theorem tests_eq (tab : List Surf) (rule : Rule) (left : List Pair) :
    batched tab rule left =
      (((left.filter ready).map test).any fun x => !quiet tab rule x) := by
  unfold batched
  dsimp only
  split
  · rfl
  · rename_i box jobs cost h
    have aux : (fun x => !(marked tab box jobs cost x || quiet tab rule x)) =
        (fun x => !quiet tab rule x) := by
      funext x
      cases e : marked tab box jobs cost x
      · rfl
      · rw [marked_sound h e]; rfl
    rw [aux]

private theorem batched_eq (tab : List Surf) (rule : Rule) (left : List Pair) :
    batched tab rule left =
    (left.any fun ((a, l), (b, m)) =>
      !(crossings a b matches .ok (some _)) &&
      !(Surf.crossed a b matches .ok _) && !(Surf.crossed b a matches .ok _) &&
      !(Surf.ringed a b matches .ok _) && !(Surf.ringed b a matches .ok _) &&
      !((l.flatMap fun p => m.filterMap p.meet).all fun p =>
        p.box.any (Brep.apart tab rule [a, b] [a, b] p.planes 4096))) := by
  rw [tests_eq]
  induction left with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨⟨a, l⟩,⟨b, m⟩⟩ := x
    change _ = ((ready ((a, l), (b, m)) && !quiet tab rule (test ((a, l), (b, m)))) || _)
    rw [List.filter_cons]
    split
    · rename_i h
      simp only [List.map_cons, List.any_cons, ih, h, Bool.true_and]
    · rename_i h
      simp [ih, h]

/-- `floats` holds exactly where a pair that the analytic intersection tests leave open has a common place at which
`Brep.apart` does not show that the two surfaces give no edge. -/
theorem floats_eq (tab : List Surf) (rule : Rule) (left : List Pair) :
    floats tab rule left =
    (left.any fun ((a, l), (b, m)) =>
      !(crossings a b matches .ok (some _)) &&
      !(Surf.crossed a b matches .ok _) && !(Surf.crossed b a matches .ok _) &&
      !(Surf.ringed a b matches .ok _) && !(Surf.ringed b a matches .ok _) &&
      !((l.flatMap fun p => m.filterMap p.meet).all fun p =>
        p.box.any (Brep.apart tab rule [a, b] [a, b] p.planes 4096))) := by
  unfold floats
  split
  · exact batched_eq tab rule left
  · apply congrArg (List.any left)
    funext p
    obtain ⟨⟨a, l⟩,⟨b, m⟩⟩ := p
    rfl

/-! The six-other-sides cutoff is part of the decision. -/

example : still 7 (Rule.all []).tree (Array.replicate 7 none) 0 = true := by decide
example : still 8 (Rule.all []).tree (Array.replicate 8 none) 0 = false := by decide
example : Brep.idle (.all []) (fun _ => none) 7 0 = true := by decide
example : Brep.idle (.all []) (fun _ => none) 8 0 = false := by decide

example (a d : Surf) : quiet [] (.all []) (a, d, []) = true := rfl
example (a d : Surf) : quiet [] (.all []) (a, d, [⟨none, []⟩]) = false := rfl
example (a d : Surf) : fits [] [((a, List.replicate 9 ⟨none, []⟩), (d, []))] = false := rfl

end LeanKernel.Brep.Pairs
