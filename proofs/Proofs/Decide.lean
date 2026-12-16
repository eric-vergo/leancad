import LeanKernel.Brep
import Mathlib.Topology.Closure
import Mathlib.Topology.Neighborhoods
import Mathlib.Topology.NhdsWithin
import Mathlib.Tactic

/-!
# Deciding a recipe from known sides

This file proves that what the kernel decides about a recipe from the known sides (`Brep.tell`, `settle`, `idle`,
`faceAt`) holds for the recipe's point set, whatever the unknown sides are. It also holds as a statement about the
point set's frontier.

## Main definitions

* `LeanKernel.Brep.Fills f within`: `f` is an assignment of sides consistent with everything known about them.
* `LeanKernel.Brep.body sides r`: the point set of a recipe.

## Main statements

* `LeanKernel.Brep.tell_spec`, `LeanKernel.Brep.settle_spec`: what `tell` and `settle` return holds for any
  assignment of the unknown sides.
* `LeanKernel.Brep.idle_spec`: where a surface is idle, its side makes no difference to the recipe.
* `LeanKernel.Brep.faceAt_none`: where `faceAt` finds no face, the surface is not a boundary.
* `LeanKernel.Brep.faceAt_some`: where `faceAt` finds a face, the solid's boundary is the surface.

## Tags

recipe, CSG, Boolean formula, frontier, face classification
-/

open Topology

namespace LeanKernel

/-- The surfaces a recipe refers to. -/
def Rule.uses : Rule → Set ℕ
  | .lit i _ => {i}
  | .all l => {i | ∃ t ∈ l, t.1 = i}
  | .or a b | .and a b | .but a b => a.uses ∪ b.uses

theorem Rule.eval_congr {f g : ℕ → Bool} : ∀ {r : Rule}, (∀ i ∈ r.uses, f i = g i) → r.eval f = r.eval g
  | .lit i _, h => by simp [Rule.eval, h i rfl]
  | .all l, h => by
    simp only [Rule.eval]
    rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
    exact forall₂_congr fun t m => by rw [h t.1 ⟨t, m, rfl⟩]
  | .or a b, h => by
    simp only [Rule.eval, eval_congr (r := a) fun i m => h i (.inl m), eval_congr (r := b) fun i m => h i (.inr m)]
  | .and a b, h => by
    simp only [Rule.eval, eval_congr (r := a) fun i m => h i (.inl m), eval_congr (r := b) fun i m => h i (.inr m)]
  | .but a b, h => by
    simp only [Rule.eval, eval_congr (r := a) fun i m => h i (.inl m), eval_congr (r := b) fun i m => h i (.inr m)]

namespace Brep

/-- `f` is an assignment of sides consistent with everything known about them. -/
def Fills (f : ℕ → Bool) (within : ℕ → Option Bool) : Prop := ∀ i x, within i = some x → f i = x

theorem tell_all {f : ℕ → Bool} {within : ℕ → Option Bool} (h : Fills f within) :
    ∀ {l : List (ℕ × Bool)} {x : Bool}, tell.all within l = some x → (Rule.all l).eval f = x
  | [], x, e => by simp [tell.all] at e; simp [Rule.eval, ← e]
  | (i, flip) :: rest, x, e => by
    have ih := @tell_all f within h rest
    simp only [Rule.eval, List.all_cons] at ih ⊢
    rw [tell.all] at e
    cases w : within i with
    | some v =>
      rw [w] at e; dsimp only at e
      rw [h i v w]
      split_ifs at e with c
      · rw [ih e, c]; rfl
      · obtain rfl := Option.some.inj e; simp [Bool.eq_false_iff.2 c]
    | none =>
      rw [w] at e; dsimp only at e
      split at e
      · rename_i t; obtain rfl := Option.some.inj e; rw [ih t, Bool.and_false]
      · simp at e

/-- What `tell` returns holds for any assignment of the unknown sides. -/
theorem tell_spec {f : ℕ → Bool} {within : ℕ → Option Bool} (h : Fills f within) :
    ∀ {r : Rule} {x : Bool}, tell within r = some x → r.eval f = x
  | .lit i flip, x, e => by
    simp only [tell, Option.map_eq_some_iff] at e
    obtain ⟨v, w, rfl⟩ := e
    simp [Rule.eval, h i v w]
  | .all l, x, e => tell_all h e
  | .or a b, x, e => by
    have iha := @tell_spec f within h a
    have ihb := @tell_spec f within h b
    simp only [tell] at e
    simp only [Rule.eval]
    cases ha : tell within a with
    | none => cases hb : tell within b with
      | none => simp [ha, hb] at e
      | some v => cases v <;> simp [ha, hb] at e; simp [ihb hb, ← e]
    | some u => cases u with
      | true => simp [ha] at e; simp [iha ha, ← e]
      | false => cases hb : tell within b with
        | none => simp [ha, hb] at e
        | some v => cases v <;> simp [ha, hb] at e <;> simp [iha ha, ihb hb, ← e]
  | .and a b, x, e => by
    have iha := @tell_spec f within h a
    have ihb := @tell_spec f within h b
    simp only [tell] at e
    simp only [Rule.eval]
    cases ha : tell within a with
    | none => cases hb : tell within b with
      | none => simp [ha, hb] at e
      | some v => cases v <;> simp [ha, hb] at e; simp [ihb hb, ← e]
    | some u => cases u with
      | false => simp [ha] at e; simp [iha ha, ← e]
      | true => cases hb : tell within b with
        | none => simp [ha, hb] at e
        | some v => cases v <;> simp [ha, hb] at e <;> simp [iha ha, ihb hb, ← e]
  | .but a b, x, e => by
    have iha := @tell_spec f within h a
    have ihb := @tell_spec f within h b
    simp only [tell] at e
    simp only [Rule.eval]
    cases ha : tell within a with
    | none => cases hb : tell within b with
      | none => simp [ha, hb] at e
      | some v => cases v <;> simp [ha, hb] at e; simp [ihb hb, ← e]
    | some u => cases u with
      | false => simp [ha] at e; simp [iha ha, ← e]
      | true => cases hb : tell within b with
        | none => simp [ha, hb] at e
        | some v => cases v <;> simp [ha, hb] at e <;> simp [iha ha, ihb hb, ← e]

/-- `go` has tried every assignment of the sides in its list, with the other sides as `g` gives them. -/
theorem settle_go {r : Rule} {x : Bool} {f : ℕ → Bool} :
    ∀ {l : List ℕ} {g : ℕ → Bool}, settle.go r l g = some x → (∀ i ∈ r.uses, i ∉ l → g i = f i) → r.eval f = x
  | [], g, e, h => by
    simp only [settle.go, Option.some.injEq] at e
    rw [← e]; exact Rule.eval_congr fun i m => (h i m (by simp)).symm
  | k :: rest, g, e, h => by
    have ih := fun v => @settle_go r x f rest (fun j => if j = k then v else g j)
    have ok : ∀ i ∈ r.uses, i ∉ rest → (if i = k then f k else g i) = f i := by
      intro i m n
      split_ifs with c
      · rw [c]
      · exact h i m (by simp [c, n])
    rw [settle.go] at e
    split at e
    · rename_i a b ha hb
      split_ifs at e with c
      obtain rfl := Option.some.inj e
      cases v : f k with
      | true => exact ih true ha (v ▸ ok)
      | false => exact ih false (c ▸ hb) (v ▸ ok)
    · simp at e

/-- For a recipe over the first `n` surfaces, what `settle` returns holds for any assignment of the unknown sides. -/
theorem settle_spec {r : Rule} {n : ℕ} {within : ℕ → Option Bool} {f : ℕ → Bool} {x : Bool} (hn : ∀ i ∈ r.uses, i < n)
    (h : Fills f within) (e : settle r within n = some x) : r.eval f = x := by
  unfold settle at e
  cases t : tell within r with
  | some y => rw [t] at e; obtain rfl : y = x := by simpa using e
              exact tell_spec h t
  | none =>
    rw [t, Option.orElse_none] at e
    dsimp only at e
    split_ifs at e
    refine settle_go e fun i m k => ?_
    cases w : within i with
    | some v => simp [h i v w]
    | none => exact absurd (List.mem_filter.2 ⟨List.mem_range.2 (hn i m), by simp [w]⟩) k

theorem idle_go {r : Rule} {i : ℕ} {f : ℕ → Bool} :
    ∀ {l : List ℕ} {g : ℕ → Bool}, idle.go r i l g = true → (∀ j ∈ r.uses, j ≠ i → j ∉ l → g j = f j) →
      r.eval (fun j => if j = i then true else f j) = r.eval (fun j => if j = i then false else f j)
  | [], g, e, h => by
    simp only [idle.go, decide_eq_true_eq] at e
    have c : ∀ v, r.eval (fun j => if j = i then v else f j) = r.eval (fun j => if j = i then v else g j) := fun v =>
      Rule.eval_congr fun j m => by split_ifs with k; · rfl
                                    · exact (h j m k (by simp)).symm
    rw [c, c, e]
  | k :: rest, g, e, h => by
    rw [idle.go, Bool.and_eq_true] at e
    have ih := fun v => @idle_go r i f rest (fun j => if j = k then v else g j)
    have ok : ∀ j ∈ r.uses, j ≠ i → j ∉ rest → (if j = k then f k else g j) = f j := by
      intro j m n p
      split_ifs with c
      · rw [c]
      · exact h j m n (by simp [c, p])
    cases v : f k with
    | true => exact ih true e.1 (v ▸ ok)
    | false => exact ih false e.2 (v ▸ ok)

/-- Where a surface is idle, its side makes no difference to the recipe. -/
theorem idle_spec {r : Rule} {n i : ℕ} {within : ℕ → Option Bool} {f : ℕ → Bool} (hn : ∀ i ∈ r.uses, i < n)
    (hi : within i = none) (h : ∀ j x, j ≠ i → within j = some x → f j = x) (e : idle r within n i = true) :
    r.eval (fun j => if j = i then true else f j) = r.eval (fun j => if j = i then false else f j) := by
  unfold idle at e
  simp only [hi, Option.isSome_none, Bool.false_eq_true, if_false, Bool.and_eq_true] at e
  refine idle_go e.2 fun j m n k => ?_
  cases w : within j with
  | some v => simp [h j v n w]
  | none => exact absurd (List.mem_filter.2 ⟨List.mem_range.2 (hn j m), by simp [w, n]⟩) k

/-! ### The point set -/

variable {X : Type*} [TopologicalSpace X]

open Classical in
/-- The point set of a recipe, where `sides i` is the inside of surface `i`. -/
noncomputable def body (sides : ℕ → Set X) (r : Rule) : Set X := {x | r.eval (fun i => decide (x ∈ sides i)) = true}

theorem body_lit (sides : ℕ → Set X) (i : ℕ) : body sides (.lit i false) = sides i := by ext; simp [body, Rule.eval]
theorem body_lit_flip (sides : ℕ → Set X) (i : ℕ) : body sides (.lit i true) = (sides i)ᶜ := by ext; simp [body, Rule.eval]
theorem body_or (sides : ℕ → Set X) (a b : Rule) : body sides (.or a b) = body sides a ∪ body sides b := by
  ext; simp [body, Rule.eval]
theorem body_and (sides : ℕ → Set X) (a b : Rule) : body sides (.and a b) = body sides a ∩ body sides b := by
  ext; simp [body, Rule.eval]
theorem body_but (sides : ℕ → Set X) (a b : Rule) : body sides (.but a b) = body sides a \ body sides b := by
  ext; simp [body, Rule.eval]

theorem frontier_congr {A B : Set X} {x : X} (h : ∀ᶠ y in 𝓝 x, (y ∈ A ↔ y ∈ B)) : x ∈ frontier A ↔ x ∈ frontier B := by
  have g : ∀ {A B : Set X}, (∀ᶠ y in 𝓝 x, (y ∈ A ↔ y ∈ B)) → x ∈ frontier A → x ∈ frontier B := by
    intro A B h m
    rw [frontier_eq_closure_inter_closure, Set.mem_inter_iff, mem_closure_iff_frequently, mem_closure_iff_frequently] at m ⊢
    exact ⟨(m.1.and_eventually h).mono fun y k => k.2.1 k.1, (m.2.and_eventually h).mono fun y k n => k.1 (k.2.2 n)⟩
  exact ⟨g h, g (h.mono fun _ k => k.symm)⟩

/-- Near `x`, the sides of every surface except `i` are as `within` records. -/
def Near (sides : ℕ → Set X) (within : ℕ → Option Bool) (i : ℕ) (x : X) : Prop :=
  ∀ᶠ y in 𝓝 x, ∀ j v, j ≠ i → within j = some v → (y ∈ sides j ↔ v = true)

open Classical in
theorem fills_near {sides : ℕ → Set X} {i : ℕ} {within : ℕ → Option Bool} {y : X}
    (hy : ∀ j v, j ≠ i → within j = some v → (y ∈ sides j ↔ v = true)) {v : Bool} (hv : decide (y ∈ sides i) = v) :
    Fills (fun j => decide (y ∈ sides j)) (fun j => if j = i then some v else within j) := by
  intro j w k
  dsimp only at k ⊢
  split_ifs at k with c
  · rw [c, hv]; exact Option.some.inj k
  · rw [Bool.eq_iff_iff, decide_eq_true_iff]; exact hy j w c k

/-- `faceAt` decides from the recipe's value on either side of the surface, or from the fact that the side makes no
difference. -/
theorem faceAt_cases {r : Rule} {n i : ℕ} {within : ℕ → Option Bool} {o : Option Bool} (e : faceAt r n i within = some o) :
    (∃ a b : Bool, (o = if a = b then none else some a) ∧ settle r (fun j => if j = i then some true else within j) n = some a ∧
      settle r (fun j => if j = i then some false else within j) n = some b) ∨
    (o = none ∧ idle r (fun j => if j = i then none else within j) n i = true) := by
  unfold faceAt at e
  split at e
  · next a b ha hb => exact .inl ⟨a, b, (Option.some.inj e).symm, ha, hb⟩
  · split_ifs at e with k
    exact .inr ⟨(Option.some.inj e).symm, k⟩

open Classical in
theorem faceAt_near {sides : ℕ → Set X} {r : Rule} {n i : ℕ} {within : ℕ → Option Bool} {x : X} {a b : Bool}
    (hn : ∀ i ∈ r.uses, i < n) (h : Near sides within i x) (ha : settle r (fun j => if j = i then some true else within j) n = some a)
    (hb : settle r (fun j => if j = i then some false else within j) n = some b) :
    ∀ᶠ y in 𝓝 x, (y ∈ body sides r ↔ (if y ∈ sides i then a else b) = true) := by
  refine h.mono fun y hy => ?_
  change Rule.eval _ r = true ↔ _
  split_ifs with m
  · rw [settle_spec hn (fills_near hy (by simp [m])) ha]
  · rw [settle_spec hn (fills_near hy (by simp [m])) hb]

open Classical in
/-- Where `faceAt` finds no face, the surface is not a boundary. Near that point, the solid is the same whichever side
of the surface is taken. -/
theorem faceAt_none {sides : ℕ → Set X} {r : Rule} {n i : ℕ} {within : ℕ → Option Bool} {x : X}
    (hn : ∀ i ∈ r.uses, i < n) (h : Near sides within i x) (e : faceAt r n i within = some none) :
    ∀ᶠ y in 𝓝 x, r.eval (fun j => if j = i then true else decide (y ∈ sides j)) =
      r.eval (fun j => if j = i then false else decide (y ∈ sides j)) := by
  refine h.mono fun y hy => ?_
  rcases faceAt_cases e with ⟨a, b, o, ha, hb⟩ | ⟨-, k⟩
  · have fills : ∀ v, Fills (fun j => if j = i then v else decide (y ∈ sides j)) (fun j => if j = i then some v else within j) := by
      intro v j w k
      dsimp only at k ⊢
      split_ifs at k ⊢ with c
      · exact Option.some.inj k
      · rw [Bool.eq_iff_iff, decide_eq_true_iff]; exact hy j w c k
    split_ifs at o with c
    rw [settle_spec hn (fills true) ha, settle_spec hn (fills false) hb, c]
  · refine idle_spec hn (by simp) (fun j v c w => ?_) k
    rw [if_neg c] at w
    rw [Bool.eq_iff_iff, decide_eq_true_iff]; exact hy j v c w

open Classical in
/-- If, in addition, the sides of all the other surfaces are known, the solid has no boundary there. -/
theorem faceAt_none_told {sides : ℕ → Set X} {r : Rule} {n i : ℕ} {within : ℕ → Option Bool} {x : X}
    (hn : ∀ i ∈ r.uses, i < n) (h : Near sides within i x) (all : ∀ j ∈ r.uses, j ≠ i → (within j).isSome)
    (e : faceAt r n i within = some none) : x ∉ frontier (body sides r) := by
  have k : ∀ᶠ y in 𝓝 x, (y ∈ body sides r ↔ r.eval (fun j => if j = i then true else (within j).getD false) = true) := by
    filter_upwards [faceAt_none hn h e, h] with y one hy
    have own : ∀ v, r.eval (fun j => if j = i then v else decide (y ∈ sides j)) = r.eval (fun j => if j = i then v else (within j).getD false) :=
      fun v => Rule.eval_congr fun j m => by
        split_ifs with c
        · rfl
        · obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 (all j m c)
          rw [hw, Option.getD_some, Bool.eq_iff_iff, decide_eq_true_iff]; exact hy j w c hw
    have here : r.eval (fun j => decide (y ∈ sides j)) = r.eval (fun j => if j = i then decide (y ∈ sides i) else decide (y ∈ sides j)) :=
      Rule.eval_congr fun j _ => by split_ifs with c <;> simp [*]
    change Rule.eval _ r = true ↔ _
    rw [here, ← own]
    cases decide (y ∈ sides i) with
    | true => rfl
    | false => rw [one]
  cases v : r.eval (fun j => if j = i then true else (within j).getD false) with
  | true => rw [v] at k; rw [frontier_congr (B := Set.univ) (k.mono fun y z => by simpa using z)]; simp
  | false => rw [v] at k; rw [frontier_congr (B := ∅) (k.mono fun y z => by simpa using z)]; simp

/-- Where `faceAt` finds a face, the solid's boundary is the surface, with the solid inside or outside it as
`faceAt` determines. -/
theorem faceAt_some {sides : ℕ → Set X} {r : Rule} {n i : ℕ} {within : ℕ → Option Bool} {x : X} {v : Bool}
    (hn : ∀ i ∈ r.uses, i < n) (h : Near sides within i x) (e : faceAt r n i within = some (some v)) :
    (x ∈ frontier (body sides r) ↔ x ∈ frontier (sides i)) ∧ ∀ᶠ y in 𝓝 x, (y ∈ body sides r ↔ (y ∈ sides i ↔ v = true)) := by
  rcases faceAt_cases e with ⟨a, b, o, ha, hb⟩ | ⟨o, -⟩
  swap; · cases o
  have k := faceAt_near hn h ha hb
  split_ifs at o with c
  obtain rfl := Option.some.inj o
  have k : ∀ᶠ y in 𝓝 x, (y ∈ body sides r ↔ (y ∈ sides i ↔ v = true)) := k.mono fun y z => by
    rw [z]; split_ifs with m <;> cases v <;> cases b <;> simp_all
  refine ⟨?_, k⟩
  cases v with
  | true => exact frontier_congr (k.mono fun y z => by simpa using z)
  | false => rw [← frontier_compl (sides i)]; exact frontier_congr (k.mono fun y z => by simpa using z)

end Brep
end LeanKernel
