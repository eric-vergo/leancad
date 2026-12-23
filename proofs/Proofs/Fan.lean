import Proofs.ChordParts
import Proofs.Profiles

/-!
# Inside an odd number

In this file we prove the parity rule by which the kernel puts an outline together where its caps are not clear of its
chords (`Solid.within`). A point is inside a polygon that does not cross itself just when it is in an odd number of the
triangles from one corner to each side. The parity of the winding number does not mind how the triangles lie. So it also
does not mind caps that lie across each other or across chords.

## Main definitions

* `LeanKernel.Planar.fan`: the triangles from the first corner of an outline to each side, each made to go round
  counter-clockwise, without those of no area.
* `LeanKernel.Planar.tally`: how many of a list of sets hold a point.

## Main statements

* `LeanKernel.Planar.winding_fan`: the winding number about a point is odd just when an odd number of the triangles hold
  the point, off a thin set.
* `LeanKernel.Solid.points_odd`: the solid that `Solid.odd` makes of a list holds the points that an odd number of them
  hold.

## Tags

even-odd rule, winding number, triangle fan
-/

open Set Filter Topology

namespace LeanKernel.Planar

open Spec
open Solid (P2)

/-! ### How many hold a point -/

open Classical in
/-- How many of the sets of a list hold a point. -/
noncomputable def tally {X : Type*} (L : List (Set X)) (x : X) : ℕ := (L.map fun s => if x ∈ s then 1 else 0).sum

theorem tally_nil {X : Type*} (x : X) : tally [] x = 0 := rfl

theorem tally_cons_of_mem {X : Type*} {s : Set X} (L : List (Set X)) {x : X} (h : x ∈ s) :
    tally (s :: L) x = tally L x + 1 := by simp [tally, h, add_comm]

theorem tally_cons_of_notMem {X : Type*} {s : Set X} (L : List (Set X)) {x : X} (h : x ∉ s) :
    tally (s :: L) x = tally L x := by simp [tally, h]

theorem tally_append {X : Type*} (L M : List (Set X)) (x : X) : tally (L ++ M) x = tally L x + tally M x := by
  simp [tally]

theorem tally_congr {X Y ι : Type*} {L : List ι} {f : ι → Set X} {g : ι → Set Y} {x : X} {y : Y}
    (h : ∀ i ∈ L, (x ∈ f i ↔ y ∈ g i)) : tally (L.map f) x = tally (L.map g) y := by
  induction L with
  | nil => rfl
  | cons i L ih =>
    have ih := ih fun i m => h i (List.mem_cons_of_mem _ m)
    have h := h i (List.mem_cons_self ..)
    rw [List.map_cons, List.map_cons]
    by_cases k : x ∈ f i
    · rw [tally_cons_of_mem _ k, tally_cons_of_mem _ (h.1 k), ih]
    · rw [tally_cons_of_notMem _ k, tally_cons_of_notMem _ (mt h.2 k), ih]

theorem tally_eq_zero {X ι : Type*} {L : List ι} {f : ι → Set X} {x : X} (h : ∀ i ∈ L, x ∉ f i) :
    tally (L.map f) x = 0 := by
  induction L with
  | nil => rfl
  | cons i L ih =>
    rw [List.map_cons, tally_cons_of_notMem _ (h i (List.mem_cons_self ..)),
      ih fun i m => h i (List.mem_cons_of_mem _ m)]

/-! ### Triangles -/

/-- About a point off the edge of a triangle that goes round counter-clockwise, the triangle goes once where it holds
the point, and not at all where it does not. -/
theorem winding_triangle {a b c : P2} (W : 0 < cross2 (pt2 a) (pt2 b) (pt2 c)) {z : ℝ × ℝ}
    (off : z ∉ frontier (leftOf pt2 [a, b, c])) :
    (z ∈ leftOf pt2 [a, b, c] → winding pt2 [a, b, c] z = 1) ∧ (z ∉ leftOf pt2 [a, b, c] → winding pt2 [a, b, c] z = 0) := by
  have S : Solid.sides [a, b, c] = [(a, b), (b, c), (c, a)] := rfl
  have conv : ∀ s ∈ Solid.sides [a, b, c], ∀ p ∈ [a, b, c], 0 ≤ cross2 (pt2 s.1) (pt2 s.2) (pt2 p) := by
    intro s ms p mp
    rw [S] at ms
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ms mp
    rcases ms with rfl | rfl | rfl <;> rcases mp with rfl | rfl | rfl <;> simp only [cross2] at W ⊢ <;> nlinarith
  refine ⟨fun h => ?_, winding_eq_zero_of_notMem conv⟩
  have hi : z ∈ interior (leftOf pt2 [a, b, c]) := by
    by_contra n
    exact off ⟨subset_closure h, n⟩
  have p := winding_pos conv ⟨a, by simp, b, by simp, c, by simp, W.ne'⟩ hi
  have e : winding pt2 [a, b, c] z = crossing z (pt2 a) (pt2 b) + crossing z (pt2 b) (pt2 c) + crossing z (pt2 c) (pt2 a) := by
    simp only [winding, loop, S, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; ring
  have := crossing_core_le (pt2 a) (pt2 b) (pt2 c) z
  omega

/-- The triangles from the first corner of an outline to each side that the kernel takes. -/
def fan : List P2 → List (List P2)
  | hub :: rest => (rest.zip (rest.drop 1)).filterMap fun (a, b) =>
    if Solid.left hub a b = 0 then none else some (Solid.ccw [hub, a, b])
  | [] => []

theorem ccw_triangle {a b c : P2} (fa : FitP a) (fb : FitP b) (fc : FitP c) :
    0 ≤ cross2 (pt2 a) (pt2 b) (pt2 c) ∧ Solid.ccw [a, b, c] = [a, b, c] ∨
      cross2 (pt2 a) (pt2 b) (pt2 c) < 0 ∧ Solid.ccw [a, b, c] = [c, b, a] := by
  have fit : ∀ p ∈ [a, b, c], FitP p := by
    intro p m
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl <;> assumption
  have v : (Solid.twiceArea [a, b, c]).val = cross2 (pt2 a) (pt2 b) (pt2 c) := by
    rw [twiceArea_val fit]
    have S : Solid.sides [a, b, c] = [(a, b), (b, c), (c, a)] := rfl
    simp only [loop, S, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, area2, cross2]; ring
  have s : (Solid.twiceArea [a, b, c]).sign < 0 ↔ cross2 (pt2 a) (pt2 b) (pt2 c) < 0 := by
    rw [← v]; exact sign_lt (twiceArea_spec fit).1
  unfold Solid.ccw
  split_ifs with k
  · exact .inr ⟨s.1 k, rfl⟩
  · exact .inl ⟨not_lt.1 (mt s.2 k), rfl⟩

/-- A triangle of the fan, with its corners in their order. -/
theorem fan_spec {l : List P2} (fit : ∀ p ∈ l, FitP p) : ∀ t ∈ fan l, ∃ a b c : P2, t = [a, b, c] ∧
    (a ∈ l ∧ b ∈ l ∧ c ∈ l) ∧ 0 < cross2 (pt2 a) (pt2 b) (pt2 c) := by
  intro t mt
  match l, mt with
  | hub :: rest, mt =>
    obtain ⟨⟨a, b⟩, mab, e⟩ := List.mem_filterMap.1 mt
    have ma := List.mem_cons_of_mem hub (List.of_mem_zip mab).1
    have mb := List.mem_cons_of_mem hub (List.mem_of_mem_drop (List.of_mem_zip mab).2)
    have mh : hub ∈ hub :: rest := List.mem_cons_self ..
    dsimp only at e
    split_ifs at e with k
    obtain rfl := Option.some.inj e
    have ne : cross2 (pt2 hub) (pt2 a) (pt2 b) ≠ 0 := fun z =>
      k ((left_eq_zero (fit _ mh) (fit _ ma) (fit _ mb)).2 z)
    rcases ccw_triangle (fit _ mh) (fit _ ma) (fit _ mb) with ⟨p, e⟩ | ⟨p, e⟩
    · exact ⟨hub, a, b, e, ⟨mh, ma, mb⟩, lt_of_le_of_ne p ne.symm⟩
    · refine ⟨b, a, hub, e, ⟨mb, ma, mh⟩, ?_⟩
      have : cross2 (pt2 b) (pt2 a) (pt2 hub) = -cross2 (pt2 hub) (pt2 a) (pt2 b) := by simp only [cross2]; ring
      linarith

/-- The winding number of an outline is odd about a point just where an odd number of the triangles from its first corner
hold the point, off a thin set. -/
theorem winding_fan {l : List P2} (fit : ∀ p ∈ l, FitP p) : ∃ N : Set (ℝ × ℝ), Thin N ∧ ∀ z ∉ N,
    (Odd (winding pt2 l z) ↔ Odd (tally ((fan l).map (leftOf pt2)) z)) := by
  refine ⟨⋃ t ∈ fan l, frontier (leftOf pt2 t), Thin.biUnion fun t _ => thin_frontier isClosed_leftOf, fun z hz => ?_⟩
  simp only [mem_iUnion, not_exists] at hz
  match l, fit, hz with
  | [], _, _ => simp [fan, winding, loop_nil, tally_nil]
  | hub :: rest, fit, hz =>
    have fh := fit hub (List.mem_cons_self ..)
    -- The outline is as many triangles as it has sides off the first corner.
    have St := steps_crossing z
    have key : ∀ (rest : List P2) (a : P2), FitP a → (∀ p ∈ rest, FitP p) →
        (∀ t ∈ ((a :: rest).zip rest).filterMap fun (a, b) => if Solid.left hub a b = 0 then none else
          some (Solid.ccw [hub, a, b]), z ∉ frontier (leftOf pt2 t)) →
        (Odd (crossing z (pt2 hub) (pt2 a) + along (fun a b => crossing z (pt2 a) (pt2 b)) a rest hub) ↔
          Odd (tally ((((a :: rest).zip rest).filterMap fun (a, b) => if Solid.left hub a b = 0 then none else
            some (Solid.ccw [hub, a, b])).map (leftOf pt2)) z)) := by
      intro rest
      induction rest with
      | nil =>
        intro a fa _ _
        have : crossing z (pt2 hub) (pt2 a) + along (fun a b => crossing z (pt2 a) (pt2 b)) a [] hub = 0 := St.back _ _
        rw [this]
        simp [tally_nil]
      | cons b rest ih =>
        intro a fa fr off
        have fb := fr b (List.mem_cons_self ..)
        have ih := ih b fb (fun p m => fr p (List.mem_cons_of_mem _ m))
        have split : crossing z (pt2 hub) (pt2 a) + along (fun a b => crossing z (pt2 a) (pt2 b)) a (b :: rest) hub =
            (crossing z (pt2 hub) (pt2 a) + crossing z (pt2 a) (pt2 b) + crossing z (pt2 b) (pt2 hub)) +
              (crossing z (pt2 hub) (pt2 b) + along (fun a b => crossing z (pt2 a) (pt2 b)) b rest hub) := by
          have e : along (fun a b => crossing z (pt2 a) (pt2 b)) a (b :: rest) hub =
            crossing z (pt2 a) (pt2 b) + along (fun a b => crossing z (pt2 a) (pt2 b)) b rest hub := rfl
          have := St.back (pt2 b) (pt2 hub)
          rw [e]; linarith
        rw [split]
        rw [List.zip_cons_cons] at off ⊢
        by_cases k : Solid.left hub a b = 0
        · rw [List.filterMap_cons_none (by simp [k])] at off ⊢
          have z0 := (left_eq_zero fh fa fb).1 k
          rw [St.line _ _ _ z0, St.back, zero_add]
          exact ih off
        · rw [List.filterMap_cons_some (b := Solid.ccw [hub, a, b]) (by simp [k])] at off ⊢
          have ih := ih fun t mt => off t (List.mem_cons_of_mem _ mt)
          have o := off _ (List.mem_cons_self ..)
          have ne : cross2 (pt2 hub) (pt2 a) (pt2 b) ≠ 0 := mt (left_eq_zero fh fa fb).2 k
          rw [List.map_cons]
          -- About the point the triangle goes once, one way or the other, or not at all.
          have once : (z ∈ leftOf pt2 (Solid.ccw [hub, a, b]) → Odd (crossing z (pt2 hub) (pt2 a) +
              crossing z (pt2 a) (pt2 b) + crossing z (pt2 b) (pt2 hub))) ∧ (z ∉ leftOf pt2 (Solid.ccw [hub, a, b]) →
                crossing z (pt2 hub) (pt2 a) + crossing z (pt2 a) (pt2 b) + crossing z (pt2 b) (pt2 hub) = 0) := by
            have e : ∀ a b c : P2, winding pt2 [a, b, c] z =
                crossing z (pt2 a) (pt2 b) + crossing z (pt2 b) (pt2 c) + crossing z (pt2 c) (pt2 a) := fun a b c => by
              have S : Solid.sides [a, b, c] = [(a, b), (b, c), (c, a)] := rfl
              simp only [winding, loop, S, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; ring
            rcases ccw_triangle fh fa fb with ⟨p, c⟩ | ⟨p, c⟩ <;> rw [c] at o ⊢
            · have w := winding_triangle (lt_of_le_of_ne p ne.symm) o
              rw [e] at w
              exact ⟨fun h => by rw [w.1 h]; exact odd_one, w.2⟩
            · have q : 0 < cross2 (pt2 b) (pt2 a) (pt2 hub) := by
                have : cross2 (pt2 b) (pt2 a) (pt2 hub) = -cross2 (pt2 hub) (pt2 a) (pt2 b) := by simp only [cross2]; ring
                linarith
              have w := winding_triangle q o
              rw [e] at w
              have b1 := St.back (pt2 hub) (pt2 a)
              have b2 := St.back (pt2 a) (pt2 b)
              have b3 := St.back (pt2 b) (pt2 hub)
              refine ⟨fun h => ⟨-1, ?_⟩, fun h => ?_⟩
              · have := w.1 h; omega
              · have := w.2 h; omega
          by_cases h : z ∈ leftOf pt2 (Solid.ccw [hub, a, b])
          · rw [tally_cons_of_mem _ h, Int.odd_add', Nat.odd_add_one, ← ih, ← Int.not_odd_iff_even]
            simp [once.1 h]
          · rw [tally_cons_of_notMem _ h, once.2 h, zero_add]
            exact ih
    cases rest with
    | nil =>
      have : winding pt2 [hub] z = 0 := by
        have : winding pt2 [hub] z = crossing z (pt2 hub) (pt2 hub) + 0 := rfl
        rw [this, St.self, add_zero]
      rw [this]
      simp [fan, tally_nil]
    | cons a rest =>
      have w : winding pt2 (hub :: a :: rest) z =
          crossing z (pt2 hub) (pt2 a) + along (fun a b => crossing z (pt2 a) (pt2 b)) a rest hub := by
        unfold winding
        rw [loop_cons]; rfl
      rw [w]
      exact key rest a (fit a (by simp)) (fun p m => fit p (by simp [m])) hz

end LeanKernel.Planar

namespace LeanKernel.Solid

open Planar

/-! ### The solid that an odd number hold -/

theorem no_unions : ∀ {l : List Solid}, (unions l).no = none → ∀ s ∈ l, s.no = none
  | [], _, _, h => by cases h
  | [a], h, s, m => by rw [List.mem_singleton.1 m]; exact h
  | a :: b :: l, h, s, m => by
    have h : (a.no <|> (unions (b :: l)).no) = none := h
    have k : a.no = none ∧ (unions (b :: l)).no = none := by
      revert h; cases a.no <;> simp
    rcases List.mem_cons.1 m with rfl | m
    · exact k.1
    · exact no_unions k.2 s m

theorem no_odd : ∀ {fuel : ℕ} {l : List Solid}, (odd fuel l).no = none → ∀ s ∈ l, s.no = none
  | 0, _, h => no_unions h
  | fuel + 1, l, h => by
    unfold odd at h
    split_ifs at h with k
    · exact no_unions h
    · dsimp only at h
      generalize ha : odd fuel (l.take (l.length / 2)) = a at h
      generalize hb : odd fuel (l.drop (l.length / 2)) = b at h
      have h : ((a.no <|> b.no) <|> (b.no <|> a.no)) = none := h
      have k : a.no = none ∧ b.no = none := by revert h; cases a.no <;> cases b.no <;> simp
      intro s m
      rw [← List.take_append_drop (l.length / 2) l] at m
      rcases List.mem_append.1 m with m | m
      · exact no_odd (ha ▸ k.1) s m
      · exact no_odd (hb ▸ k.2) s m

/-- The solid that `Solid.odd` makes of a list holds the points that an odd number of them hold. -/
theorem points_odd : ∀ {fuel : ℕ} {l : List Solid}, l.length ≤ fuel → ∀ x : Space,
    (x ∈ (odd fuel l).points ↔ Odd (tally (l.map points) x))
  | 0, l, h, x => by
    obtain rfl := List.length_eq_zero_iff.1 (Nat.le_zero.1 h)
    unfold odd
    rw [points_unions]
    simp [tally_nil]
  | fuel + 1, l, h, x => by
    unfold odd
    split_ifs with k
    · rw [points_unions]
      match l, k with
      | [], _ => simp [tally_nil]
      | [s], _ =>
        by_cases m : x ∈ s.points
        · simp [tally_cons_of_mem _ m, tally_nil, m]
        · simp [tally_cons_of_notMem _ m, tally_nil, m]
    · dsimp only
      have a := points_odd (fuel := fuel) (l := l.take (l.length / 2)) (by rw [List.length_take]; omega) x
      have b := points_odd (fuel := fuel) (l := l.drop (l.length / 2)) (by rw [List.length_drop]; omega) x
      have e : tally (l.map points) x = tally ((l.take (l.length / 2)).map points) x +
          tally ((l.drop (l.length / 2)).map points) x := by
        rw [← tally_append, ← List.map_append, List.take_append_drop]
      rw [e, Nat.odd_add', ← Nat.not_odd_iff_even]
      change (x ∈ (odd fuel _).points ∧ x ∉ (odd fuel _).points) ∨ (x ∈ (odd fuel _).points ∧ x ∉ (odd fuel _).points) ↔ _
      rw [a, b]
      tauto

end LeanKernel.Solid
