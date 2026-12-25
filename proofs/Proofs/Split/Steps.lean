import Proofs.Parting

/-!
# Splits, one after another

In this file we prove that the bodies that any number of splits make of a solid divide it, and what is left of this where bodies are
left out. A step can split by one tool or by several.

## Main statements

* `LeanKernel.Spec.splitChain_holds`: the bodies of a chain of splits divide the solid.
* `LeanKernel.Spec.splitKept_holds`: bodies that are kept, and those that are left where others are not, lie in what all of them
  divide, and no two have an interior point in common.

## Tags

split, body, volume, partition
-/

open MeasureTheory Set

namespace LeanKernel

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

theorem Spec.splitChain_holds : Spec.splitChain := by
  intro s b h
  have d : b.Divide s.regular := by
    induction h with
    | one name => exact Bodies.divide_one name s
    | split tool only name _ ht e ih => exact ih.split ht e
    | splitAs tool name through _ ht ih => exact ih.splitAs ht name through
    | splitEach tools only name _ ht e ih => exact Spec.splitEachDivide_holds _ _ _ _ _ _ ih ht e
    | feature name _ e ih => exact ih.feature e
  exact ⟨d, fun hb => ⟨Solid.volume_lt_top hb, fun x hx => (d.volume_le hx).trans_lt (Solid.volume_lt_top hb)⟩⟩

/-! ### Bodies that are left out -/

namespace Bodies

/-- Bodies that divide a set are within it. -/
theorem Divide.within {b : Bodies} {A : Set Space} (h : b.Divide A) : b.Within A :=
  ⟨h.whole.subset, h.apart, h.volume.le⟩

/-- Some of the bodies are within what all of them are. -/
theorem Within.of_sublist {b c : Bodies} {A : Set Space} (h : b.Within A) (e : c.list.Sublist b.list) : c.Within A :=
  ⟨(iUnion₂_mono' fun x hx => ⟨x, e.subset hx, Subset.rfl⟩).trans h.inside, h.apart.sublist e,
    ((e.map _).sum_le_sum fun _ _ => zero_le).trans h.volume⟩

/-- The names that a feature gives change nothing in what the bodies are. -/
theorem Within.feature {b c : Bodies} {A : Set Space} (h : b.Within A) {name : String}
    (e : LeanKernel.feature (.ok b) name = .ok c) : c.Within A := by
  have m := regular_feature e
  have key : ∀ d : Bodies, d.Within A ↔ (⋃ P ∈ d.list.map (fun x => x.solid.regular), P ⊆ A) ∧
      (d.list.map fun x => x.solid.regular).Pairwise (fun P Q => Disjoint (interior P) (interior Q)) ∧
      ((d.list.map fun x => x.solid.regular).map fun P => MeasureTheory.volume P).sum ≤ MeasureTheory.volume A := fun d => by
    rw [List.pairwise_map, List.map_map]
    have u : ⋃ P ∈ d.list.map (fun x => x.solid.regular), P = ⋃ x ∈ d.list, x.solid.regular := by
      ext p; simp
    rw [u]
    exact ⟨fun k => ⟨k.inside, k.apart, k.volume⟩, fun k => ⟨k.1, k.2.1, k.2.2⟩⟩
  rw [key, m, ← key]
  exact h

end Bodies

theorem Spec.splitKept_holds : Spec.splitKept := fun s b c l h e => by
  have w := (Spec.splitChain_holds s b h).1.within
  rcases e with e | e
  · exact w.of_sublist ((Spec.keepBodies_holds _ _ _ e).1 ▸ List.filter_sublist)
  · exact w.of_sublist ((Spec.withoutBodies_holds _ _ _ e).1 ▸ List.filter_sublist)

/-! ### Chains, as a file writes them -/

namespace Bodies

/-- `x.Come s` says that the part `x`, if it is not refused, comes from the solid `s` by splits. The theorems below follow
the features of a file: each takes the part before it. -/
def _root_.LeanKernel.Res.Come (x : Res Bodies) (s : Solid) : Prop := ∀ b, x = .ok b → b.From s

/-- What a feature gives where it is not refused, from the step in it. -/
theorem come_feature {x : Res Bodies} {s : Solid} (h : x.Come s) (name : String) :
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
  exact .split _ _ _ (.one "") (fun _ u hu _ => by cases hu; exact hk t ht) e

/-- A further split: `feature do (← bodies).split (← knife) only`. -/
theorem come_split {x : Res Bodies} {knife : Res Solid} {s : Solid} (h : x.Come s)
    (hk : ∀ t, knife = .ok t → t.Tame) (only : List String) (split name : String) :
    Res.Come (LeanKernel.feature (do (← x).split (← knife) only split) name) s := by
  refine come_feature (fun c e => ?_) name
  obtain ⟨b, hb, e⟩ := exists_of_bind e
  obtain ⟨t, ht, e⟩ := exists_of_bind e
  exact .split _ _ _ (h b hb) (fun _ u hu _ => by cases hu; exact hk t ht) e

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

/-- A step that splits a solid by several tools. -/
theorem come_eachSolid {s : Solid} {tools : List (String × Cutter)} (h : Cutter.AllTame tools) (name : String) :
    Res.Come (s.splitEach tools name) s := fun _ e => .splitEach tools [] name (.one "") h e

/-- A step that splits bodies by several tools. -/
theorem come_each {b : Bodies} {s : Solid} (h : b.From s) {tools : List (String × Cutter)} (ht : Cutter.AllTame tools)
    (only : List String) (name : String) : Res.Come (b.splitEach tools only name) s := fun _ e => .splitEach tools only name h ht e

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
