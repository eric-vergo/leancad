import LeanKernel.Several
import Mathlib.Data.List.Forall2
import Mathlib.Data.List.Nodup

/-!
# Assigning generated names

A false flag marks a retained body. A true flag marks a generated body.
The name is the only field that may change.
-/

namespace LeanKernel.Bodies

/-- A choice computed on the input at each place stays with that input. -/
theorem zip_choices (xs : List Body) (f : Body → Bool) :
    xs.zip (xs.map f) = xs.map (fun x => (x, f x)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.map_cons, List.zip_cons_cons, ih, List.map_cons]

/-- Distinct requests are unchanged. A body that keeps its name has priority over
a generated name. All bodies, in order, keep their recipes and flags. -/
def Resolves (resolve : List (Body × Bool) → List (Body × Bool)) : Prop :=
  ∀ l : List (Body × Bool),
    (((l.filter (fun p => !p.2)).map (·.1.name)).Nodup →
      ((resolve l).map (·.1.name)).Nodup) ∧
    ((l.map (·.1.name)).Nodup → resolve l = l) ∧
    List.Forall₂ (fun x y => y.2 = x.2 ∧ y.1 = { x.1 with name := y.1.name } ∧
      (x.2 = false → y.1.name = x.1.name)) l (resolve l)

/-- Even if every shorter extension has been used, one candidate is fresh. -/
theorem unused_fresh (taken : List String) (n : String) : unused taken n ∉ taken := by
  let suffix := fun i : ℕ => n ++ String.ofList (List.replicate (i + 1) '_')
  let candidates := List.range (taken.length + 1)
  change (((candidates.find? fun i => !taken.contains (suffix i)).map suffix).getD n) ∉ taken
  cases e : candidates.find? fun i => !taken.contains (suffix i) with
  | some i =>
    have h := List.find?_some e
    simpa using h
  | none =>
    have inj : Function.Injective suffix := by
      intro i j h
      simpa [suffix] using congrArg String.length h
    have sub : candidates.map suffix ⊆ taken := by
      intro s hs
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hs
      simpa using List.find?_eq_none.mp e i hi
    have nodup : candidates.Nodup := List.nodup_range
    have le := (nodup.map inj).length_le_of_subset sub
    simp [candidates] at le
    exact (Nat.not_succ_le_self _ le).elim

private theorem fresh_step (reserved used : List String) (n : String) :
    (if used.contains n then unused (reserved ++ used) n else n) ∉ used := by
  split
  · exact fun h => unused_fresh (reserved ++ used) n (List.mem_append_right _ h)
  · rename_i h
    simpa using h

private theorem issue_nodup (reserved : List String) (used : List String)
    (l : List (String × Bool)) (h : (held l).Nodup) (hu : held l ⊆ used) :
    (issue reserved used l).Nodup ∧
    ∀ n ∈ issue reserved used l, n ∈ used → n ∈ held l := by
  induction l generalizing used with
  | nil => simp [issue]
  | cons p l ih =>
    obtain ⟨n, made⟩ := p
    cases made
    · have he : held ((n, false) :: l) = n :: held l := rfl
      rw [he, List.nodup_cons] at h
      rw [he] at hu
      have sub : held l ⊆ n :: used :=
        fun _ m => List.mem_cons_of_mem _ (hu (List.mem_cons_of_mem _ m))
      obtain ⟨nd, back⟩ := ih _ h.2 sub
      change (n :: issue reserved (n :: used) l).Nodup ∧
        ∀ t ∈ n :: issue reserved (n :: used) l, t ∈ used → t ∈ n :: held l
      refine ⟨List.nodup_cons.mpr ⟨fun m => h.1 (back _ m List.mem_cons_self), nd⟩, ?_⟩
      intro t ht u
      rcases List.mem_cons.mp ht with rfl | m
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (back _ m (List.mem_cons_of_mem _ u))
    · let t := if used.contains n then unused (reserved ++ used) n else n
      have fresh : t ∉ used := fresh_step reserved used n
      change held l ⊆ used at hu
      obtain ⟨nd, back⟩ := ih (t :: used) h (fun _ m => List.mem_cons_of_mem _ (hu m))
      change (t :: issue reserved (t :: used) l).Nodup ∧
        ∀ x ∈ t :: issue reserved (t :: used) l, x ∈ used → x ∈ held l
      refine ⟨List.nodup_cons.mpr ⟨fun m => fresh (hu (back _ m List.mem_cons_self)), nd⟩, ?_⟩
      intro x hx u
      rcases List.mem_cons.mp hx with rfl | m
      · exact (fresh u).elim
      · exact back _ m (List.mem_cons_of_mem _ u)

private theorem issued_nodup (old : List String) (l : List (String × Bool))
    (h : (held l).Nodup) : (issued old l).Nodup := by
  unfold issued
  dsimp only
  split
  · assumption
  · exact (issue_nodup _ _ l h (fun _ m => m)).1

private theorem zip_self (l : List (Body × Bool)) :
    l.zipWith (fun x n => ({ x.1 with name := n }, x.2)) ((l.map request).map Prod.fst) = l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.zipWith_cons_cons, ih]
    rfl

/-- All distinct names pass through exactly, including the order of the bodies. -/
theorem resolve_eq (old : List String) {l : List (Body × Bool)}
    (h : (l.map (·.1.name)).Nodup) : resolve old l = l := by
  have hd : ((l.map request).map Prod.fst).Nodup := by rw [List.map_map]; exact h
  unfold resolve issued
  rw [ite_eq_left hd]
  exact zip_self l

private def NamedAs (x y : Body × Bool) : Prop :=
  y.2 = x.2 ∧ y.1 = { x.1 with name := y.1.name } ∧ (x.2 = false → y.1.name = x.1.name)

private theorem zipped (reserved used : List String) (l : List (Body × Bool)) :
    let ns := issue reserved used (l.map request)
    let out := l.zipWith (fun x n => ({ x.1 with name := n }, x.2)) ns
    out.map (·.1.name) = ns ∧ List.Forall₂ NamedAs l out := by
  induction l generalizing used with
  | nil => exact ⟨rfl, .nil⟩
  | cons p l ih =>
    obtain ⟨x, made⟩ := p
    let t := if made && used.contains x.name then unused (reserved ++ used) x.name else x.name
    obtain ⟨e, h⟩ := ih (t :: used)
    refine ⟨congrArg (t :: ·) e, .cons ⟨rfl, rfl, ?_⟩ h⟩
    intro hem
    change made = false at hem
    change t = x.name
    simp [t, hem]

/-- The tags and the recipes survive the assignment. A retained body always keeps its name. -/
theorem resolve_spec (old : List String) (l : List (Body × Bool)) :
    (resolve old l).map (·.1.name) = issued old (l.map request) ∧
    List.Forall₂ (fun x y => y.2 = x.2 ∧ y.1 = { x.1 with name := y.1.name } ∧
      (x.2 = false → y.1.name = x.1.name)) l (resolve old l) := by
  unfold resolve issued
  dsimp only
  split
  · rw [zip_self]
    exact ⟨by rw [List.map_map]; rfl, List.forall₂_same.mpr fun _ _ => ⟨rfl, rfl, fun _ => rfl⟩⟩
  · exact zipped _ _ _

/-- Generated names cannot collide with retained names or with one another. -/
theorem resolves (old : List String) : Resolves (resolve old) := by
  intro l
  refine ⟨fun h => ?_, resolve_eq old, (resolve_spec old l).2⟩
  rw [(resolve_spec old l).1]
  apply issued_nodup
  unfold held
  rw [List.filter_map, List.map_map]
  exact h

/-- The inside and outside of one body always have different proposed names. -/
theorem halves_nodup (x : Body) (c : Solid) (f : String) :
    ((x.halves c f).map Body.name).Nodup := by
  let n := if x.name.isEmpty then f else s!"{x.name}.{f}"
  change [n ++ ".inside", n ++ ".outside"].Nodup
  simp

/-- Recover the input of a given element of the result of an ordered operation. -/
theorem input_of_mem {α β : Type} {r : α → β → Prop} {xs : List α} {ys : List β}
    (h : List.Forall₂ r xs ys) {y : β} (hy : y ∈ ys) : ∃ x ∈ xs, r x y := by
  induction h with
  | nil => cases hy
  | cons k _ ih =>
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨_, List.mem_cons_self, k⟩
    · obtain ⟨x, hx, a⟩ := ih hy
      exact ⟨x, List.mem_cons_of_mem _ hx, a⟩

private theorem untag (gs : List (List Body)) :
    (gs.flatMap tagCut).map Prod.fst = gs.flatten := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    rw [List.flatMap_cons, List.map_append, ih]
    simp [tagCut, Function.comp_def]

/-- If no requested name is repeated, the list of split bodies passes through unchanged. -/
theorem cutList_eq (old : List String) (gs : List (List Body))
    (h : (gs.flatten.map (·.name)).Nodup) : cutList old gs = gs.flatten := by
  unfold cutList
  rw [resolve_eq old, untag]
  rw [← untag, List.map_map] at h
  exact h

/-- Every output has the recipe of the body in its position, including its notes. -/
theorem cutList_order (old : List String) (gs : List (List Body)) :
    List.Forall₂ (fun x y => y = { x with name := y.name }) gs.flatten (cutList old gs) := by
  rw [← untag]
  exact List.forall₂_map_left_iff.mpr (List.forall₂_map_right_iff.mpr
    ((resolve_spec old _).2.imp fun _ _ h => h.2.1))

/-- Removing names from the result leaves exactly the requested solids. -/
theorem cutList_solids (old : List String) (gs : List (List Body)) :
    (cutList old gs).map Body.solid = gs.flatten.map Body.solid := by
  symm
  rw [← List.forall₂_eq_eq_eq, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
  exact (cutList_order old gs).imp fun x y h => by rw [h]

/-- A selected output comes from one group. For a single body the name stays too. -/
theorem mem_cutList {old : List String} {gs : List (List Body)} {y : Body}
    (h : y ∈ cutList old gs) :
    ∃ g ∈ gs, ∃ x ∈ g, y.solid = x.solid ∧ (g.length = 1 → y.name = x.name) := by
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h
  obtain ⟨q, hq, _, eq, hn⟩ := input_of_mem (resolve_spec old _).2 hp
  obtain ⟨g, hg, hq⟩ := List.mem_flatMap.mp hq
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hq
  have same := congrArg Body.solid eq
  exact ⟨g, hg, x, hx, same, fun e => hn (by simp [e])⟩

/-- The bodies that stay are a subsequence of the input. -/
private theorem retained_sublist {xs : List Body} {gs : List (List Body)}
    (h : List.Forall₂ (fun x g => g.length = 1 → g.map Body.name = [x.name]) xs gs) :
    (((gs.flatMap tagCut).filter fun p => !p.2).map (·.1.name)).Sublist (xs.map Body.name) := by
  induction h with
  | nil => exact .slnil
  | @cons x g _ _ h _ ih =>
    rw [List.flatMap_cons, List.filter_append, List.map_append, List.map_cons]
    by_cases he : g.length = 1
    · have e : ((tagCut g).filter fun p => !p.2).map (·.1.name) = [x.name] := by
        simpa [tagCut, List.filter_map, he, Function.comp_def] using h he
      rw [e, List.singleton_append]
      exact ih.cons_cons _
    · have e : ((tagCut g).filter fun p => !p.2) = [] := by
        simp [tagCut, List.filter_map, he, Function.comp_def]
      rw [e]
      exact ih.cons _

/-- Half names are distinct when the bodies left intact have their input names. -/
theorem cutList_nodup (old : List String) {xs : List Body} {gs : List (List Body)}
    (nd : (xs.map Body.name).Nodup)
    (h : List.Forall₂ (fun x g => g.length = 1 → g.map Body.name = [x.name]) xs gs) :
    ((cutList old gs).map Body.name).Nodup := by
  unfold cutList
  rw [List.map_map]
  exact (resolves old _).1 (nd.sublist (retained_sublist h))

/-- All names are distinct even for a malformed input with repeated retained names. -/
theorem distinguish_nodup (old : List String) (l : List (Body × Bool)) :
    ((distinguish old l).map (·.1.name)).Nodup := by
  unfold distinguish
  apply (resolves old _).1
  split
  · assumption
  · simp [List.filter_map, Function.comp_def]

/-- A list with distinct proposed names passes unchanged. -/
theorem distinguish_eq (old : List String) {l : List (Body × Bool)}
    (h : (l.map (·.1.name)).Nodup) : distinguish old l = l := by
  unfold distinguish
  have held : ((l.filter fun p => !p.2).map (·.1.name)).Nodup :=
    h.sublist ((List.filter_sublist ..).map _)
  rw [ite_eq_left held, resolve_eq old h]

/-- No assignment of names changes the order, the solids or the marks. -/
theorem distinguish_order (old : List String) (l : List (Body × Bool)) :
    List.Forall₂ (fun x y => y.1 = { x.1 with name := y.1.name }) l (distinguish old l) := by
  unfold distinguish
  split
  · exact (resolve_spec old _).2.imp fun _ _ h => h.2.1
  · have e := (resolve_spec old (l.map fun p => (p.1, true))).2
    exact (List.forall₂_map_left_iff.mp e).imp fun _ _ h => h.2.1

end LeanKernel.Bodies
