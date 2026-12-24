import LeanKernel.Brep

/-!
# A memo of curves changes no boundary

`Brep.makeWith` builds a boundary as `Brep.make` does, but reads the curves of a pair of surfaces from a memo where the
memo holds them. In this file we state that, from a sound memo, it gives what `make` gives, and that the memo it
returns is sound again, so that a caller can keep it from one boundary to the next.

## Main statements

* `LeanKernel.Spec.makeWithMake`: from a sound memo, `makeWith` gives the boundary, or the refusal, that `make` gives.
* `LeanKernel.Spec.makeWithSound`: the memo that `makeWith` returns with a boundary is sound.

Both are proved here, as `Brep.makeWith_fst` and `Brep.makeWith_sound`, from `Brep.makeWith_eq`: from a sound memo,
`makeWith` gives what `make` gives, paired with a sound memo.

## Tags

memo, cache, boundary
-/

namespace LeanKernel

namespace Spec

/-- From a sound memo `m`, `Brep.makeWith m s` gives the boundary of `s`, or the refusal, that `Brep.make s` gives. -/
def makeWithMake : Prop := ∀ (m : Brep.Memo) (s : Solid), m.Sound → (Brep.makeWith m s).map Prod.fst = Brep.make s

/-- From a sound memo `m`, the memo that `Brep.makeWith m s` returns with a boundary is sound. -/
def makeWithSound : Prop := ∀ (m m' : Brep.Memo) (s : Solid) (b : Brep), m.Sound →
  Brep.makeWith m s = .ok (b, m') → m'.Sound

end Spec

/-- The hypothesis of both statements can be met: an empty memo is sound. -/
example : ({ limit := 64 } : Brep.Memo).Sound := fun _ _ _ h => by simp at h

namespace Brep

/-- What `curvesOf` gives does not depend on the table and the rule it is given. -/
theorem curvesOf_eq (t t' : List Surf) (r r' : Rule) (a b : Surf × List Place) :
    curvesOf t r a b = curvesOf t' r' a b := rfl

/-- A lookup in a sound memo gives what `curvesOf` gives. -/
theorem Memo.find_get {m : Memo} (hm : m.Sound) (surfs : List Surf) (rule : Rule) (k : Memo.Key) :
    (m.find surfs rule k).get = curvesOf surfs rule k.a k.b := by
  unfold Memo.find
  split
  · rename_i n v h
    exact hm k n v h
  · rfl

/-- A sound memo with answers that `curvesOf` gives is sound. -/
theorem Memo.keep_sound {m : Memo} (hm : m.Sound) (l : List (Memo.Key × Curves))
    (hl : ∀ x ∈ l, x.2 = curvesOf [] (.all []) x.1.a x.1.b) : (m.keep l).Sound := by
  let P := fun (map : Std.HashMap Memo.Key (Nat × Curves)) =>
    ∀ (k : Memo.Key) (n : Nat) (v : Curves), map[k]? = some (n, v) → v = curvesOf [] (.all []) k.a k.b
  have fold : ∀ (l : List (Memo.Key × Curves)) (map : Std.HashMap Memo.Key (Nat × Curves)) (step : Nat),
      P map → (∀ x ∈ l, x.2 = curvesOf [] (.all []) x.1.a x.1.b) →
      P (l.foldl (fun (map, step) (k, v) => (map.insert k (step, v), step + 1)) (map, step)).1 := by
    intro l
    induction l with
    | nil => intro map step h _; exact h
    | cons x l ih =>
      intro map step h hx
      obtain ⟨k, v⟩ := x
      refine ih _ _ ?_ fun y hy => hx y (List.mem_cons_of_mem _ hy)
      intro k' n v' h'
      rw [Std.HashMap.getElem?_insert] at h'
      split at h'
      · rename_i hk
        cases h'
        have := hx (k, v) (List.mem_cons_self ..)
        rw [eq_of_beq hk] at this
        exact this
      · exact h k' n v' h'
  unfold Memo.keep
  split
  rename_i map step heq
  have hf : P map := by
    have := fold l m.map m.step hm hl
    rw [heq] at this
    exact this
  split
  · exact hf
  · intro k n v h
    rw [Std.HashMap.getElem?_filter'] at h
    exact hf k n v (Option.eq_some_of_filter_eq_some h)

/-- Where `l.mapM f` gives `r` in `Except`, each pair of `(l.map g).zip (r.map .ok)` is `g a` with what `f` gives
for some `a` in `l`. -/
private theorem mem_zip_of_mapM {α β γ ε : Type} {f : α → Except ε β} {g : α → γ} :
    ∀ {l : List α} {r : List β}, l.mapM f = .ok r →
      ∀ {x : γ × Except ε β}, x ∈ (l.map g).zip (r.map .ok) → ∃ a ∈ l, x = (g a, f a)
  | [], r, h, x, hx => by
    simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at h
    subst h
    simp at hx
  | a :: l, r, h, x, hx => by
    rw [List.mapM_cons] at h
    cases ha : f a with
    | error e => rw [ha] at h; cases h
    | ok b =>
      cases hl : l.mapM f with
      | error e => simp [ha, hl, bind, Except.bind] at h
      | ok r' =>
        simp only [ha, hl, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
        subst h
        simp only [List.map_cons, List.zip_cons_cons, List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact ⟨a, List.mem_cons_self .., by rw [ha]⟩
        · obtain ⟨c, hc, rfl⟩ := mem_zip_of_mapM hl hx
          exact ⟨c, List.mem_cons_of_mem _ hc, rfl⟩

/-- From a sound memo, `makeAsWith` gives what `makeAs` gives, with a sound memo. -/
theorem makeAsWith_eq {m : Memo} (hm : m.Sound) (s : Solid) :
    ∃ m' : Memo, m'.Sound ∧ makeAsWith m s = (makeAs s).map (·, m') := by
  unfold makeAsWith makeAs
  generalize tabled s = p
  obtain ⟨tab, rule, asked, left⟩ := p
  have spawn : ∀ f : Unit → Curves, (Task.spawn f).get = f () := fun _ => rfl
  simp only [List.map_map, List.mapM_map, Function.comp_def, Memo.find_get hm, spawn]
  cases hmet : asked.mapM fun x => curvesOf (tab.map (·.1)) rule x.1 x.2 with
  | error e => exact ⟨m, hm, rfl⟩
  | ok met =>
    refine ⟨m.keep ((asked.map fun x => (⟨x.1, x.2⟩ : Memo.Key)).zip (met.map .ok)), ?_, ?_⟩
    · refine Memo.keep_sound hm _ fun x hx => ?_
      obtain ⟨⟨a, c⟩, _, rfl⟩ := mem_zip_of_mapM hmet hx
      rfl
    · show (do let b ← assemble tab rule asked left met; pure (b, _)) = Except.map _ (assemble tab rule asked left met)
      cases assemble tab rule asked left met <;> rfl

/-- From a sound memo, `makeSizedWith` gives what `makeSized` gives, with a sound memo. -/
theorem makeSizedWith_eq {m : Memo} (hm : m.Sound) (s : Solid) :
    ∃ m' : Memo, m'.Sound ∧ makeSizedWith m s = (makeSized s).map (·, m') := by
  unfold makeSizedWith makeSized
  cases s.no with
  | some why => exact ⟨m, hm, rfl⟩
  | none =>
    simp only
    cases s.boxes with
    | nil => exact makeAsWith_eq hm s
    | cons b more =>
      simp only
      split
      · obtain ⟨m', hm', he⟩ := makeAsWith_eq hm s
        refine ⟨m', hm', ?_⟩
        rw [he]
      · cases s.scaled (Surd.ofRat (1 / _)) with
        | error e => exact ⟨m, hm, rfl⟩
        | ok s' =>
          obtain ⟨m', hm', he⟩ := makeAsWith_eq hm s'
          refine ⟨m', hm', ?_⟩
          dsimp only [bind, Except.bind]
          rw [he]
          cases makeAs s' with
          | error e => rfl
          | ok c =>
            dsimp only [Except.mapError, Except.map]
            cases c.scaledBack _ <;> rfl

/-- From a sound memo, `makeScaledWith` gives what `makeScaled` gives, with a sound memo. -/
theorem makeScaledWith_eq {m : Memo} (hm : m.Sound) (s : Solid) :
    ∃ m' : Memo, m'.Sound ∧ makeScaledWith m s = (makeScaled s).map (·, m') := by
  obtain ⟨m', hm', he⟩ := makeSizedWith_eq hm s
  unfold makeScaledWith makeScaled
  dsimp only
  by_cases h : s.owned.boxes = s.boxes
  · simp only [h, ↓reduceIte]
    exact ⟨m', hm', he⟩
  · simp only [h, ↓reduceIte]
    by_cases k : s.owned.bounded = true
    · obtain ⟨n, hn, hf⟩ := makeSizedWith_eq hm s.owned
      simp only [k, ↓reduceIte]
      rw [he, hf]
      cases makeSized s.owned with
      | ok b => exact ⟨n, hn, rfl⟩
      | error e => exact ⟨m', hm', by cases makeSized s <;> rfl⟩
    · simp only [k]
      rw [he]
      exact ⟨m', hm', by cases makeSized s <;> rfl⟩

/-- From a sound memo, `makeWith` gives what `make` gives, with a sound memo. -/
theorem makeWith_eq {m : Memo} (hm : m.Sound) (s : Solid) :
    ∃ m' : Memo, m'.Sound ∧ makeWith m s = (make s).map (·, m') := by
  obtain ⟨m', hm', he⟩ := makeScaledWith_eq hm s.bare
  refine ⟨m', hm', ?_⟩
  unfold makeWith make makeUnbounded
  rw [he]
  cases checked s <;> cases makeScaled s.bare <;> rfl

/-- From a sound memo, `makeWith` gives what `make` gives. -/
theorem makeWith_fst {m : Memo} (hm : m.Sound) (s : Solid) : (makeWith m s).map Prod.fst = make s := by
  obtain ⟨m', _, he⟩ := makeWith_eq hm s
  rw [he]
  cases make s <;> rfl

/-- From a sound memo, the memo that `makeWith` returns with a boundary is sound. -/
theorem makeWith_sound {m m' : Memo} (hm : m.Sound) {s : Solid} {b : Brep} (h : makeWith m s = .ok (b, m')) :
    m'.Sound := by
  obtain ⟨m'', hm'', he⟩ := makeWith_eq hm s
  rw [he] at h
  cases hs : make s with
  | error e => rw [hs] at h; cases h
  | ok c => rw [hs] at h; cases h; exact hm''

end Brep

theorem Spec.makeWithMake_holds : Spec.makeWithMake := fun _ s hm => Brep.makeWith_fst hm s

theorem Spec.makeWithSound_holds : Spec.makeWithSound := fun _ _ _ _ hm h => Brep.makeWith_sound hm h

end LeanKernel
