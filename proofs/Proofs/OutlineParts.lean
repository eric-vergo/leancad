import Proofs.OutlineArea

/-!
# The convex parts of an outline fill it

The kernel splits a simple outline into convex parts (`Solid.convexParts`) and tests that they enclose some area each
and as much as the outline together (`Solid.cutWhole`). In this file we prove that the parts then make up the region
that the outline encloses.

The winding number of the outline about a point is the sum of those of its parts. That of a convex part is positive
inside the part and zero outside it. So where the winding number of the outline is not zero the point is in a part, and
inside a part it is not zero. By the Jordan curve theorem the points off the outline that it cuts off from far away are
those about which its winding number is not zero (`Proofs/Outline.lean`).

Where the kernel cuts off ears and stops early, an outline is left over. It is a simple polygon with no signed area, so
its winding number is zero (`Proofs/OutlineArea.lean`).

## Main statements

* `LeanKernel.Planar.closure_inside_eq`: the region of a simple polygon is the union of convex parts whose winding
  numbers add up to its own.
* `LeanKernel.Planar.earParts_rest`: what is left of a simple polygon when the kernel cuts off ears.
* `LeanKernel.Planar.outline_parts`: the parts of an outline that the kernel accepts make up the region that it
  encloses.

## Tags

polygon decomposition, ear clipping, winding number, simple polygon
-/

open Set Filter Topology MeasureTheory

namespace LeanKernel.Planar

open Spec

/-! ### Parts whose winding numbers add up -/

/-- Let the winding number of a simple polygon be the sum of those of convex parts that turn to the left, about each
point that is not in a closed set of no area. Then the region that the polygon encloses is the union of the parts. -/
theorem closure_inside_eq {v : ℕ → ℝ × ℝ} {n : ℕ} (h : SimplePolygon v n) {l : List Solid.P2}
    (e : trace pt2 l = polygon v n) {parts : List (List Solid.P2)} {N : Set (ℝ × ℝ)} (hN : IsClosed N)
    (N0 : volume N = 0) (some_ : parts ≠ [])
    (conv : ∀ part ∈ parts, ∀ s ∈ Solid.sides part, ∀ c ∈ part, 0 ≤ cross2 (pt2 s.1) (pt2 s.2) (pt2 c))
    (turn : ∀ part ∈ parts, ∃ a ∈ part, ∃ b ∈ part, ∃ c ∈ part, cross2 (pt2 a) (pt2 b) (pt2 c) ≠ 0)
    (add : ∀ y ∉ N, winding pt2 l y = (parts.map fun part => winding pt2 part y).sum) :
    closure {x | x ∉ trace pt2 l ∧ Bornology.IsBounded (connectedComponentIn (trace pt2 l)ᶜ x)} =
      ⋃ part ∈ parts, leftOf pt2 part := by
  have T0 : volume (trace pt2 l) = 0 := volume_trace
  have cl : IsClosed (N ∪ trace pt2 l) := hN.union isClosed_trace
  have null : volume (N ∪ trace pt2 l) = 0 := measure_union_null N0 T0
  -- Inside a part, off the outline, the winding number is positive.
  have inner : ∀ part ∈ parts, ∀ y ∈ interior (leftOf pt2 part) \ (N ∪ trace pt2 l), winding pt2 l y ≠ 0 := by
    intro part mp y hy
    rw [Set.mem_sdiff, mem_union, not_or] at hy
    rw [add y hy.2.1]
    have pos := winding_pos (conv part mp) (turn part mp) hy.1
    have le : winding pt2 part y ≤ (parts.map fun part => winding pt2 part y).sum :=
      List.single_le_sum (fun x hx => by
        obtain ⟨p, m, rfl⟩ := List.mem_map.1 hx
        exact winding_nonneg (conv p m)) _ (List.mem_map_of_mem (f := fun part => winding pt2 part y) mp)
    omega
  obtain ⟨x₀, h₀, w₀⟩ : ∃ x₀, x₀ ∉ trace pt2 l ∧ winding pt2 l x₀ ≠ 0 := by
    obtain ⟨part, mp⟩ := List.exists_mem_of_ne_nil _ some_
    obtain ⟨y, hy⟩ := interior_leftOf_nonempty (conv part mp) (turn part mp)
    obtain ⟨x, hx⟩ := closure_nonempty_iff.1 ⟨y, subset_closure_sdiff isOpen_interior null hy⟩
    exact ⟨x, fun m => hx.2 (.inr m), inner part mp x hx⟩
  have E : {x | x ∉ trace pt2 l ∧ Bornology.IsBounded (connectedComponentIn (trace pt2 l)ᶜ x)} =
      {x | x ∉ trace pt2 l ∧ winding pt2 l x ≠ 0} :=
    Set.ext fun x => and_congr_right fun hx => h.isBounded_iff e h₀ w₀ hx
  rw [E]
  have open_ : IsOpen {x | x ∉ trace pt2 l ∧ winding pt2 l x ≠ 0} := isOpen_iff_mem_nhds.2 fun x hx => by
    filter_upwards [winding_eventuallyEq hx.1, isClosed_trace.isOpen_compl.mem_nhds hx.1] with z hz hz'
    exact ⟨hz', hz ▸ hx.2⟩
  have closed : IsClosed (⋃ part ∈ parts, leftOf pt2 part) :=
    (List.finite_toSet parts).isClosed_biUnion fun _ _ => isClosed_leftOf
  refine subset_antisymm ?_ (iUnion₂_subset fun part mp => ?_)
  · refine closure_minimal ((subset_closure_sdiff open_ N0).trans (closure_minimal (fun x hx => ?_) closed)) closed
    have w := hx.1.2
    rw [add x hx.2] at w
    by_contra out
    refine w (List.sum_eq_zero fun z hz => ?_)
    obtain ⟨part, mp, rfl⟩ := List.mem_map.1 hz
    exact winding_eq_zero_of_notMem (conv part mp) fun m => out (mem_iUnion₂.2 ⟨part, mp, m⟩)
  · rw [← closure_interior_leftOf (conv part mp) (turn part mp)]
    refine closure_minimal ((subset_closure_sdiff isOpen_interior null).trans (closure_mono fun x hx => ?_))
      isClosed_closure
    exact ⟨fun m => hx.2 (.inr m), inner part mp x hx⟩

/-! ### An outline read from another corner, or the other way round -/

/-- An outline whose corners are those of a simple polygon in their order. -/
def IsSimple (l : List Solid.P2) : Prop := ∃ h : 0 < l.length, SimplePolygon (corner l h) l.length

theorem corner_add_length (l : List Solid.P2) (h : 0 < l.length) (i : ℕ) :
    corner l h (i + l.length) = corner l h i := by
  simp only [corner, Nat.add_mod_right]

theorem IsSimple.of_corner {l l' : List Solid.P2} (len : l'.length = l.length) (h0 : 0 < l'.length) {v : ℕ → ℝ × ℝ}
    (h : SimplePolygon v l.length) (e : ∀ i ≤ l.length, corner l' h0 i = v i) : IsSimple l' :=
  ⟨h0, len.symm ▸ h.congr e⟩

theorem IsSimple.rotate {l : List Solid.P2} (h : IsSimple l) (k : ℕ) : IsSimple (l.rotate k) := by
  obtain ⟨h0, h⟩ := h
  refine .of_corner (List.length_rotate ..) (by rwa [List.length_rotate]) (h.shift (corner_add_length l h0) k)
    fun i _ => ?_
  simp only [corner, List.getElem_rotate, List.length_rotate, Nat.mod_add_mod]

theorem IsSimple.reverse {l : List Solid.P2} (h : IsSimple l) : IsSimple l.reverse := by
  obtain ⟨h0, h⟩ := h
  refine .of_corner List.length_reverse (by rwa [List.length_reverse])
    ((h.shift (corner_add_length l h0) (l.length - 1)).reverse) fun i hi => ?_
  simp only [corner, List.getElem_reverse, List.length_reverse]
  congr 2
  rcases Nat.lt_or_ge i l.length with k | k
  · rw [Nat.mod_eq_of_lt k, show l.length - i + (l.length - 1) = l.length - 1 - i + l.length by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · obtain rfl : i = l.length := by omega
    rw [Nat.mod_self, Nat.sub_self, Nat.zero_add, Nat.mod_eq_of_lt (by omega), Nat.sub_zero]

section Steps

variable {M : Type*} [AddCommGroup M] {F : ℝ × ℝ → ℝ × ℝ → M}

/-- The sum round an outline read the other way round. -/
theorem loop_reverse (h : Steps F) (l : List Solid.P2) :
    loop (fun a b => F (pt2 a) (pt2 b)) l.reverse = -loop (fun a b => F (pt2 a) (pt2 b)) l := by
  have key : ∀ (l : List Solid.P2) (a z : Solid.P2), along (fun a b => F (pt2 a) (pt2 b)) z l.reverse a =
      -along (fun a b => F (pt2 a) (pt2 b)) a l z := by
    intro l
    induction l with
    | nil => intro a z; exact eq_neg_of_add_eq_zero_left (h.back _ _)
    | cons b l ih =>
      intro a z
      rw [List.reverse_cons, along_append, ih]
      simp only [along]
      rw [eq_neg_of_add_eq_zero_left (h.back (pt2 b) (pt2 a))]
      abel
  cases l with
  | nil => simp [loop_nil]
  | cons a l => rw [List.reverse_cons, loop_append_comm, List.singleton_append, loop_cons, loop_cons, key]

end Steps

theorem swap_mem_sides_reverse {α : Type} {l : List α} {s : α × α} (h : s ∈ Solid.sides l.reverse) :
    s.swap ∈ Solid.sides l := by
  have len : ∀ l : List α, (Solid.sides l).length = l.length := fun l => by simp [Solid.sides]; omega
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 h
  have hi' : i < l.length := by rwa [len, List.length_reverse] at hi
  have l0 : 0 < l.length := by omega
  have e := sides_getElem? (l := l.reverse) (i := i) (by rwa [List.length_reverse]) (by rwa [List.length_reverse])
  rw [List.getElem?_eq_getElem hi, Option.some.injEq] at e
  rw [e]
  have m := getElem_sides l (l.length - 1 - (i + 1) % l.length) (by omega)
  simp only [List.getElem_reverse, List.length_reverse, Prod.swap_prod_mk]
  convert m using 3
  rcases Nat.lt_or_ge (i + 1) l.length with k | k
  · rw [Nat.mod_eq_of_lt hi', Nat.mod_eq_of_lt k, Nat.mod_eq_of_lt (by omega)]
    omega
  · obtain k : i + 1 = l.length := by omega
    rw [Nat.mod_eq_of_lt hi', k, Nat.mod_self, Nat.sub_zero, Nat.sub_add_cancel (by omega), Nat.mod_self]
    omega

theorem trace_reverse (l : List Solid.P2) : trace pt2 l.reverse = trace pt2 l := by
  have key : ∀ l : List Solid.P2, trace pt2 l.reverse ⊆ trace pt2 l := fun l y hy => by
    obtain ⟨s, ms, hs⟩ := mem_trace.1 hy
    exact mem_trace.2 ⟨s.swap, swap_mem_sides_reverse ms, by rwa [segment_symm] at hs⟩
  refine subset_antisymm (key l) ?_
  have := key l.reverse
  rwa [List.reverse_reverse] at this

/-! ### Cutting off ears -/

/-- A simple polygon with a corner cut off, of more than three, is a simple polygon where the triangle cut off holds no
other corner. -/
theorem IsSimple.ear {a b c d : Solid.P2} {r : List Solid.P2} (fit : ∀ p ∈ a :: b :: c :: d :: r, FitP p)
    (h : IsSimple (a :: b :: c :: d :: r)) (W : 0 < Solid.left a b c)
    (out : ∀ p ∈ d :: r, ¬(0 ≤ Solid.left a b p ∧ 0 ≤ Solid.left b c p ∧ 0 ≤ Solid.left c a p)) :
    IsSimple (a :: c :: d :: r) := by
  obtain ⟨h0, h⟩ := h
  have fa := fit a (by simp)
  have fb := fit b (by simp)
  have fc := fit c (by simp)
  have W' : 0 < cross2 (pt2 a) (pt2 b) (pt2 c) := by
    by_contra n
    exact absurd W (not_lt.2 (left_spec fa fb fc ▸ sign_cast_nonpos_iff.2 (not_lt.1 n)))
  have e0 : corner (a :: b :: c :: d :: r) h0 0 = pt2 a := by
    simp only [corner, Nat.mod_eq_of_lt h0, List.getElem_cons_zero]
  have e1 : corner (a :: b :: c :: d :: r) h0 1 = pt2 b := by
    simp only [corner, Nat.mod_eq_of_lt (show 1 < (a :: b :: c :: d :: r).length by simp), List.getElem_cons_succ,
      List.getElem_cons_zero]
  have e2 : corner (a :: b :: c :: d :: r) h0 2 = pt2 c := by
    simp only [corner, Nat.mod_eq_of_lt (show 2 < (a :: b :: c :: d :: r).length by simp), List.getElem_cons_succ,
      List.getElem_cons_zero]
  refine ⟨by simp, SimplePolygon.cut (v := corner _ h0) (n := (a :: c :: d :: r).length) h (by simp)
    (by simp [corner]) (fun i i1 hi => ?_) (by rw [e0, e1, e2]; exact W') fun i i3 hi => ?_⟩
  · rcases Nat.lt_or_ge i (a :: c :: d :: r).length with k | k
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      have k' : j + 1 + 1 < (a :: b :: c :: d :: r).length := by simpa using k
      simp only [corner, Nat.mod_eq_of_lt k, Nat.mod_eq_of_lt k', List.getElem_cons_succ]
    · obtain rfl : i = (a :: c :: d :: r).length := by omega
      have : (a :: c :: d :: r).length + 1 = (a :: b :: c :: d :: r).length := rfl
      simp only [corner, this, Nat.mod_self, List.getElem_cons_zero]
  · obtain ⟨j, rfl⟩ : ∃ j, i = j + 3 := ⟨i - 3, by omega⟩
    have k' : j + 3 < (a :: b :: c :: d :: r).length := by simp only [List.length_cons] at hi ⊢; omega
    have kj : j < (d :: r).length := by simp only [List.length_cons] at hi ⊢; omega
    have mem : (d :: r)[j] ∈ d :: r := List.getElem_mem kj
    have o := out _ mem
    have fp := fit (d :: r)[j] (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ mem)))
    have e : corner (a :: b :: c :: d :: r) h0 (j + 3) = pt2 (d :: r)[j] := by
      simp only [corner, Nat.mod_eq_of_lt k', List.getElem_cons_succ]
    rw [left_spec fa fb fp, left_spec fb fc fp, left_spec fc fa fp, sign_cast_nonneg_iff, sign_cast_nonneg_iff,
      sign_cast_nonneg_iff] at o
    rwa [e, e0, e1, e2]

/-- What is left of a simple polygon when the kernel cuts off ears is a simple polygon or has no sides that enclose
anything, and with the parts it makes up the outline. -/
theorem earParts_rest : ∀ (fuel : ℕ) {l : List Solid.P2}, (∀ p ∈ l, FitP p) → (l.length < 3 ∨ IsSimple l) →
    ∃ r : List Solid.P2, (∀ p ∈ r, FitP p) ∧ (r.length < 3 ∨ IsSimple r) ∧
      ∀ {M : Type} [AddCommGroup M] {F : ℝ × ℝ → ℝ × ℝ → M}, Steps F →
        loop (fun a b => F (pt2 a) (pt2 b)) l =
          ((Solid.earParts fuel l).map (loop fun a b => F (pt2 a) (pt2 b))).sum +
            loop (fun a b => F (pt2 a) (pt2 b)) r
  | 0, l, fit, hl => ⟨l, fit, hl, fun _ => by simp [Solid.earParts]⟩
  | fuel + 1, l, fit, hl => by
    have whole : Solid.earParts (fuel + 1) l = [] → ∃ r : List Solid.P2, (∀ p ∈ r, FitP p) ∧
        (r.length < 3 ∨ IsSimple r) ∧ ∀ {M : Type} [AddCommGroup M] {F : ℝ × ℝ → ℝ × ℝ → M}, Steps F →
          loop (fun a b => F (pt2 a) (pt2 b)) l =
            ((Solid.earParts (fuel + 1) l).map (loop fun a b => F (pt2 a) (pt2 b))).sum +
              loop (fun a b => F (pt2 a) (pt2 b)) r := fun e => ⟨l, fit, hl, fun _ => by simp [e]⟩
    unfold Solid.earParts at whole ⊢
    split_ifs with short conv
    · exact ⟨l, fit, hl, fun _ => by simp⟩
    · exact ⟨[], by simp, .inl (by simp), fun _ => by simp [loop_nil]⟩
    rw [ite_eq_right short, ite_eq_right conv] at whole
    dsimp only at whole ⊢
    split at whole
    swap
    · exact whole rfl
    clear whole
    rename_i t rest ear
    obtain ⟨q, mq, hq⟩ := List.exists_of_findSome?_eq_some ear
    obtain ⟨k, mk, rfl⟩ := List.mem_map.1 mq
    have kl : k ≤ l.length := (List.mem_range.1 mk).le
    have hr := hl.resolve_left short |>.rotate k
    have fr : ∀ p ∈ l.rotate k, FitP p := fun p m => fit p (List.mem_rotate.1 m)
    have sum : ∀ {M : Type} [AddCommGroup M] (F : Solid.P2 → Solid.P2 → M), loop F l = loop F (l.rotate k) := by
      intro M _ F
      rw [List.rotate_eq_drop_append_take kl, ← loop_append_comm, List.take_append_drop]
    rw [← List.rotate_eq_drop_append_take kl] at hq
    revert hr fr sum
    generalize l.rotate k = l' at hq
    intro hr fr sum
    split at hq
    swap
    · cases hq
    rename_i a b c r
    split_ifs at hq with test
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hq)
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
      decide_eq_false_iff_not] at test
    have fr' : ∀ p ∈ a :: c :: r, FitP p := fun p m => fr p (by
      rcases List.mem_cons.1 m with rfl | m
      · simp
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m))
    have next : (a :: c :: r).length < 3 ∨ IsSimple (a :: c :: r) := by
      cases r with
      | nil => exact .inl (by simp)
      | cons d r =>
        refine .inr (hr.ear fr test.1 fun p mp o => ?_)
        have := test.2 p mp
        simp only [ge_iff_le, o.1, o.2.1, o.2.2, not_true_eq_false, or_self] at this
    obtain ⟨s, fs, hs, add⟩ := earParts_rest fuel fr' next
    refine ⟨s, fs, hs, fun {M} _ {F} h => ?_⟩
    rw [sum, List.map_cons, List.sum_cons, add_assoc, ← add h, loop_cons, loop_cons, loop_cons]
    simp only [along]
    rw [eq_neg_of_add_eq_zero_left (h.back (pt2 c) (pt2 a))]
    abel

/-- What the kernel leaves out when it splits a simple polygon into convex parts is a simple polygon or has no sides
that enclose anything, and with the parts it makes up the outline. -/
theorem convexParts_rest {fuel : ℕ} {l : List Solid.P2} (fit : ∀ p ∈ l, FitP p) (hl : IsSimple l) :
    ∃ r : List Solid.P2, (∀ p ∈ r, FitP p) ∧ (r.length < 3 ∨ IsSimple r) ∧
      ∀ {M : Type} [AddCommGroup M] {F : ℝ × ℝ → ℝ × ℝ → M}, Steps F →
        loop (fun a b => F (pt2 a) (pt2 b)) l =
          ((Solid.convexParts fuel l).map (loop fun a b => F (pt2 a) (pt2 b))).sum +
            loop (fun a b => F (pt2 a) (pt2 b)) r := by
  unfold Solid.convexParts
  cases e : Solid.slicedParts [] (2 * fuel) l with
  | none => exact earParts_rest fuel fit (.inr hl)
  | some parts =>
    exact ⟨[], by simp, .inl (by simp), fun h => by rw [loop_slicedParts h _ fit e, Option.getD_some, loop_nil,
      add_zero]⟩

/-! ### The outline as the kernel reads it -/

/-- The points on a path of segments, from a point through a list to a point. -/
noncomputable def path : Solid.P2 → List Solid.P2 → Solid.P2 → Set (ℝ × ℝ)
  | a, [], z => segment ℝ (pt2 a) (pt2 z)
  | a, b :: l, z => segment ℝ (pt2 a) (pt2 b) ∪ path b l z

theorem start_mem_path : ∀ (a : Solid.P2) (l : List Solid.P2) (z : Solid.P2), pt2 a ∈ path a l z
  | _, [], _ => left_mem_segment ..
  | _, _ :: _, _ => .inl (left_mem_segment ..)

theorem stop_mem_path : ∀ (a : Solid.P2) (l : List Solid.P2) (z : Solid.P2), pt2 z ∈ path a l z
  | _, [], _ => right_mem_segment ..
  | _, b :: l, z => .inr (stop_mem_path b l z)

theorem path_append (e z : Solid.P2) : ∀ (a : Solid.P2) (l : List Solid.P2),
    path a (l ++ [e]) z = path a l e ∪ segment ℝ (pt2 e) (pt2 z)
  | _, [] => rfl
  | _, b :: l => by simp only [List.cons_append, path, path_append e z b l, union_assoc]

theorem path_congr {z z' : Solid.P2} (h : pt2 z = pt2 z') : ∀ (a : Solid.P2) (l : List Solid.P2),
    path a l z = path a l z'
  | _, [] => by simp only [path, h]
  | _, b :: l => by simp only [path, path_congr h b l]

theorem trace_cons (a : Solid.P2) (l : List Solid.P2) : trace pt2 (a :: l) = path a l a := by
  have key : ∀ (l : List Solid.P2) (a z : Solid.P2),
      ⋃ s ∈ (a :: l).zip (l ++ [z]), segment ℝ (pt2 s.1) (pt2 s.2) = path a l z := by
    intro l
    induction l with
    | nil => intro a z; simp [path]
    | cons b l ih =>
      intro a z
      rw [path, ← ih b z]
      simp only [List.cons_append, List.zip_cons_cons, List.mem_cons, iUnion_iUnion_eq_or_left]
  rw [trace, sides_cons, key]

/-- The sides of a closed outline of points are the points on its path. -/
theorem iUnion_pieces (z : Solid.P2) : ∀ (rest : List Solid.P2) (a : Solid.P2),
    ⋃ P ∈ pieces a (rest.map .to ++ [.to z]), P = path a rest z
  | [], a => by simp [pieces, path, legPoints]
  | b :: rest, a => by
    have e : pieces a ((b :: rest).map .to ++ [.to z]) =
        segment ℝ (pt2 a) (pt2 b) :: pieces b (rest.map .to ++ [.to z]) := rfl
    rw [e, path, ← iUnion_pieces z rest b]
    simp only [List.mem_cons, iUnion_iUnion_eq_or_left]

theorem region_eq_trace (p : Solid.P2) (rest : List Solid.P2) : region p (rest.map .to ++ [.to p]) =
    closure {x | x ∉ trace pt2 (p :: rest) ∧
      Bornology.IsBounded (connectedComponentIn (trace pt2 (p :: rest))ᶜ x)} := by
  rw [region, iUnion_pieces, trace_cons]

/-- The first step of `Solid.tidied`: each point that repeats the one after it is left out. -/
private def kept (l : List Solid.P2) : List Solid.P2 :=
  l.foldr (fun p acc => if acc.head? == some p then acc else p :: acc) []

/-- What the first step of `Solid.tidied` gives: a path along the same points with the same sums, no two points of which
that follow each other are one. -/
private theorem kept_cons : ∀ (l : List Solid.P2) (a : Solid.P2), (∀ p ∈ a :: l, FitP p) →
    ∃ a' m, kept (a :: l) = a' :: m ∧ (∀ p ∈ a' :: m, FitP p) ∧ pt2 a' = pt2 a ∧
      (∀ z, path a' m z = path a l z) ∧
      (∀ z, pt2 ((a' :: m).getLast (by simp)) ≠ pt2 z → Moves a' m z) ∧
      ∀ {M : Type} [AddCommGroup M] {F : ℝ × ℝ → ℝ × ℝ → M}, Steps F → ∀ z,
        along (fun a b => F (pt2 a) (pt2 b)) a' m z = along (fun a b => F (pt2 a) (pt2 b)) a l z
  | [], a, fit => ⟨a, [], rfl, fit, rfl, fun _ => rfl, fun _ h => h, fun _ _ => rfl⟩
  | b :: l, a, fit => by
    obtain ⟨b', m, e, fb, eb, pb, mb, ab⟩ := kept_cons l b fun p mp => fit p (List.mem_cons_of_mem _ mp)
    have fa := fit a (List.mem_cons_self ..)
    have form : kept (a :: b :: l) = if (b' == a) = true then b' :: m else a :: b' :: m := by
      change (if (kept (b :: l)).head? == some a then kept (b :: l) else a :: kept (b :: l)) = _
      rw [e]
      rfl
    by_cases h : (b' == a) = true
    · have h' := (p2_beq (fb b' (List.mem_cons_self ..)) fa).1 h
      refine ⟨b', m, by rw [form, ite_eq_left h], fb, h', fun z => ?_, mb, fun {M} _ {F} hF z => ?_⟩
      · rw [path, pb, ← eb, h', segment_same, singleton_union, insert_eq_of_mem]
        rw [← h', eb]
        exact start_mem_path b l z
      · rw [ab hF, along, ← eb, h', hF.self, zero_add]
    · have h' := fun k => h ((p2_beq (fb b' (List.mem_cons_self ..)) fa).2 k)
      refine ⟨a, b' :: m, by rw [form, ite_eq_right h], fun p mp => ?_, rfl, fun z => ?_, fun z hz => ?_,
        fun {M} _ {F} hF z => ?_⟩
      · rcases List.mem_cons.1 mp with rfl | mp
        · exact fa
        · exact fb p mp
      · rw [path, path, pb, eb]
      · exact ⟨fun k => h' k.symm, mb z (by rwa [List.getLast_cons (by simp)] at hz)⟩
      · rw [along, along, ab hF, eb]

private theorem moves_sides : ∀ (l : List Solid.P2) (a z : Solid.P2), Moves a l z →
    ∀ s ∈ (a :: l).zip (l ++ [z]), pt2 s.1 ≠ pt2 s.2
  | [], a, z, h, s, ms => by
    obtain rfl := List.mem_singleton.1 ms
    exact h
  | b :: l, a, z, h, s, ms => by
    rcases List.mem_cons.1 ms with rfl | ms
    · exact h.1
    · exact moves_sides l b z h.2 s ms

private theorem moves_append {e z : Solid.P2} : ∀ (l : List Solid.P2) (a : Solid.P2), Moves a (l ++ [e]) z → Moves a l e
  | [], _, h => h.1
  | b :: l, _, h => ⟨h.1, moves_append l b h.2⟩

private theorem moves_congr {z z' : Solid.P2} (e : pt2 z = pt2 z') : ∀ (l : List Solid.P2) (a : Solid.P2), Moves a l z →
    Moves a l z'
  | [], _, h => fun k => h (k.trans e.symm)
  | b :: l, _, h => ⟨h.1, moves_congr e l b h.2⟩

/-- The outline as the kernel reads it has the same points on its sides and the same sums round it, and each of its
sides has a length where it has more than one point. -/
theorem tidied_spec {p : Solid.P2} {rest : List Solid.P2} (fit : ∀ q ∈ p :: rest, FitP q) :
    trace pt2 (Solid.tidied (p :: rest)) = trace pt2 (p :: rest) ∧
      (1 < (Solid.tidied (p :: rest)).length →
        ∀ s ∈ Solid.sides (Solid.tidied (p :: rest)), pt2 s.1 ≠ pt2 s.2) ∧
      ∀ {M : Type} [AddCommGroup M] {F : ℝ × ℝ → ℝ × ℝ → M}, Steps F →
        loop (fun a b => F (pt2 a) (pt2 b)) (Solid.tidied (p :: rest)) =
          loop (fun a b => F (pt2 a) (pt2 b)) (p :: rest) := by
  obtain ⟨a, m, e, fa, ea, pa, ma, la⟩ := kept_cons rest p fit
  have form : Solid.tidied (p :: rest) =
      if (decide ((a :: m).length > 1) && (a :: m).getLast? == (a :: m).head?) = true then (a :: m).dropLast
        else a :: m := by
    change (if (decide ((kept (p :: rest)).length > 1) &&
        (kept (p :: rest)).getLast? == (kept (p :: rest)).head?) = true
      then (kept (p :: rest)).dropLast else kept (p :: rest)) = _
    rw [e]
  have ends : ∀ {M : Type} [AddCommGroup M] {F : ℝ × ℝ → ℝ × ℝ → M}, Steps F →
      along (fun a b => F (pt2 a) (pt2 b)) a m a = loop (fun a b => F (pt2 a) (pt2 b)) (p :: rest) :=
    fun {M} _ {F} hF => by rw [la hF, along_congr_right F ea, loop_cons]
  rcases List.eq_nil_or_concat' m with rfl | ⟨m, z, rfl⟩
  · have : Solid.tidied (p :: rest) = [a] := by rw [form]; simp
    rw [this]
    refine ⟨by rw [trace_cons, trace_cons, pa, path_congr ea], fun h => by simp at h, fun hF => ?_⟩
    rw [loop_cons]
    exact ends hF
  have fz := fa z (by simp)
  have last : (a :: (m ++ [z])).getLast (by simp) = z := by simp
  by_cases h : (z == a) = true
  · have h' := (p2_beq fz (fa a (List.mem_cons_self ..))).1 h
    have : Solid.tidied (p :: rest) = a :: m := by
      rw [form, ite_eq_left]
      · rw [← List.cons_append, List.dropLast_concat]
      · simp only [Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨by simp, ?_⟩
        rw [← List.cons_append, List.getLast?_concat]
        exact h
    rw [this]
    refine ⟨?_, fun two s ms => ?_, fun {M} _ {F} hF => ?_⟩
    · rw [trace_cons, trace_cons, ← path_congr ea, ← pa, path_append, h', segment_same, union_singleton,
        insert_eq_of_mem, path_congr h']
      rw [← h']
      exact stop_mem_path ..
    · -- The point that is left out is a point other than the one before it.
      obtain ⟨y, hy⟩ : ∃ y : Solid.P2, pt2 z ≠ pt2 y := by
        by_contra n
        push Not at n
        have := (n (0, 0)).symm.trans (n (1, 0))
        have := congrArg Prod.fst this
        simp [pt2, Surd.val_nil, Surd.val_one] at this
      have k := moves_append m a (ma y (by rw [last]; exact hy))
      rw [sides_cons] at ms
      exact moves_sides m a a (moves_congr h' m a k) s ms
    · rw [loop_cons, ← ends hF, along_append]
      simp only [along]
      rw [h', hF.self, add_zero, along_congr_right F h']
  · have h' := fun k => h ((p2_beq fz (fa a (List.mem_cons_self ..))).2 k)
    have : Solid.tidied (p :: rest) = a :: (m ++ [z]) := by
      rw [form, ite_eq_right]
      simp only [Bool.and_eq_true, decide_eq_true_eq, not_and]
      intro _ q
      rw [← List.cons_append, List.getLast?_concat] at q
      exact h q
    rw [this]
    refine ⟨?_, fun _ s ms => ?_, fun hF => ?_⟩
    · rw [trace_cons, trace_cons, pa, path_congr ea]
    · rw [sides_cons] at ms
      exact moves_sides _ a a (ma a (by rw [last]; exact h')) s ms
    · rw [loop_cons]
      exact ends hF

/-! ### The outlines that the kernel accepts -/

theorem steps_area2 : Steps area2 :=
  ⟨fun a => by simp only [area2]; ring, fun a b c h => by simp only [cross2] at h; simp only [area2]; linarith⟩

theorem twiceArea_val {l : List Solid.P2} (fit : ∀ p ∈ l, FitP p) :
    (Solid.twiceArea l).val = loop (fun a b => area2 (pt2 a) (pt2 b)) l :=
  (twiceArea_spec fit).2

/-- An outline whose signed area is not zero and that passes the kernel's test is a simple polygon, as the kernel reads
it. -/
theorem isSimple_tidied {p : Solid.P2} {rest : List Solid.P2} (fit : ∀ q ∈ p :: rest, FitP q)
    (area : (Solid.twiceArea (p :: rest)).isZero = false)
    (simple : Solid.crossed (Solid.tidied (p :: rest)) = none) : IsSimple (Solid.tidied (p :: rest)) := by
  obtain ⟨-, sides, sum⟩ := tidied_spec fit
  have fit' : ∀ q ∈ Solid.tidied (p :: rest), FitP q := fun q m => fit q (mem_of_mem_tidied m)
  have two : 2 < (Solid.tidied (p :: rest)).length := by
    by_contra n
    have z := loop_short steps_area2 (l := Solid.tidied (p :: rest)) (by omega)
    rw [sum steps_area2, ← twiceArea_val fit, ← Surd.isZero_spec (twiceArea_spec fit).1, area] at z
    cases z
  exact ⟨_, simplePolygon_of_crossed fit' two (sides (by omega)) simple⟩

/-- The convex parts of an outline that the kernel accepts make up the region that the outline encloses. -/
theorem outline_parts {p : Solid.P2} {rest : List Solid.P2} (fit : ∀ q ∈ p :: rest, FitP q)
    (area : (Solid.twiceArea (p :: rest)).isZero = false)
    (simple : Solid.crossed (Solid.tidied (p :: rest)) = none)
    (cut : Solid.cutWhole (Solid.ccw (Solid.tidied (p :: rest))) (Solid.convexParts (Solid.tidied (p :: rest)).length
      (Solid.ccw (Solid.tidied (p :: rest)))) = true) :
    region p (rest.map .to ++ [.to p]) =
      ⋃ part ∈ Solid.convexParts (Solid.tidied (p :: rest)).length (Solid.ccw (Solid.tidied (p :: rest))),
        leftOf pt2 part := by
  obtain ⟨tr, -, sum⟩ := tidied_spec fit
  have hs := isSimple_tidied fit area simple
  have a0 : (Solid.twiceArea (p :: rest)).val ≠ 0 := fun z => by
    rw [← Surd.isZero_spec (twiceArea_spec fit).1, area] at z
    cases z
  rw [twiceArea_val fit, ← sum steps_area2] at a0
  have fit' : ∀ q ∈ Solid.tidied (p :: rest), FitP q := fun q m => fit q (mem_of_mem_tidied m)
  rw [region_eq_trace, ← tr]
  revert cut hs a0 fit'
  generalize Solid.tidied (p :: rest) = t
  intro cut hs a0 fit'
  -- The outline, made to go round counter-clockwise.
  obtain ⟨tu, su, au⟩ : trace pt2 (Solid.ccw t) = trace pt2 t ∧ IsSimple (Solid.ccw t) ∧
      loop (fun a b => area2 (pt2 a) (pt2 b)) (Solid.ccw t) ≠ 0 := by
    unfold Solid.ccw
    split_ifs
    · exact ⟨trace_reverse t, hs.reverse, by rw [loop_reverse steps_area2]; exact neg_ne_zero.2 a0⟩
    · exact ⟨rfl, hs, a0⟩
  have fu : ∀ q ∈ Solid.ccw t, FitP q := fun q m => fit' q (mem_of_mem_ccw m)
  rw [← tu]
  revert cut tu su au fu
  generalize Solid.ccw t = u
  generalize t.length = fuel
  intro cut tu su au fu
  obtain ⟨r, fr, hr, add⟩ := convexParts_rest (fuel := fuel) fu su
  have parts := convexParts_spec kept_fit (fuel := fuel) (hubs := []) fu
  revert cut add parts
  generalize Solid.convexParts fuel u = parts
  intro cut add spec
  have pos := twiceArea_pos_of_cutWhole cut
  have conv : ∀ part ∈ parts, ∀ s ∈ Solid.sides part, ∀ c ∈ part, 0 ≤ cross2 (pt2 s.1) (pt2 s.2) (pt2 c) :=
    fun part mp s ms c mc => cross2_nonneg_of_turns (spec part mp).1 (spec part mp).2 ms mc
  have turn : ∀ part ∈ parts, ∃ a ∈ part, ∃ b ∈ part, ∃ c ∈ part, cross2 (pt2 a) (pt2 b) (pt2 c) ≠ 0 :=
    fun part mp => by
      have f := (spec part mp).1
      obtain ⟨a, ma, b, mb, c, mc, ne⟩ := exists_left_ne_zero_of_twiceArea f (pos part mp).ne'
      exact ⟨a, ma, b, mb, c, mc, cross2_ne_zero_of_left (f a ma) (f b mb) (f c mc) ne⟩
  -- The signed areas of the parts add up to that of the outline, so none is left over.
  have total : loop (fun a b => area2 (pt2 a) (pt2 b)) u =
      (parts.map (loop fun a b => area2 (pt2 a) (pt2 b))).sum := by
    have fold : ∀ (L : List (List Solid.P2)) (acc : Surd), acc.Fit → (∀ part ∈ L, ∀ q ∈ part, FitP q) →
        (L.foldl (fun acc p => acc + Solid.twiceArea p) acc).Fit ∧
          (L.foldl (fun acc p => acc + Solid.twiceArea p) acc).val =
            acc.val + (L.map (loop fun a b => area2 (pt2 a) (pt2 b))).sum := by
      intro L
      induction L with
      | nil => intro acc h _; exact ⟨h, by simp⟩
      | cons q L ih =>
        intro acc h hL
        have fq := hL q (List.mem_cons_self ..)
        obtain ⟨f, v⟩ := ih _ (Surd.add_fit h (twiceArea_spec fq).1).1 fun part m => hL part (List.mem_cons_of_mem _ m)
        refine ⟨f, ?_⟩
        rw [List.foldl_cons, v, Surd.val_add, twiceArea_val fq, List.map_cons, List.sum_cons, add_assoc]
    obtain ⟨f, v⟩ := fold parts 0 (Surd.fit_ofRat 0) fun part mp => (spec part mp).1
    unfold Solid.cutWhole at cut
    rw [Bool.and_eq_true] at cut
    have := (Surd.beq_spec f (twiceArea_spec fu).1).1 cut.2
    rw [← twiceArea_val fu, ← this, v, Surd.val_nil, zero_add]
  have r0 : loop (fun a b => area2 (pt2 a) (pt2 b)) r = 0 := by
    have := add steps_area2
    rw [total] at this
    exact (left_eq_add.1 this)
  have rw0 : ∀ y ∉ trace pt2 r, winding pt2 r y = 0 := fun y hy => by
    rcases hr with short | ⟨h0, h⟩
    · exact loop_short (steps_crossing y) short
    · exact h.winding_eq_zero (trace_eq_polygon h0) r0 hy
  obtain ⟨h0, h⟩ := su
  refine closure_inside_eq h (trace_eq_polygon h0) (N := trace pt2 r) isClosed_trace volume_trace ?_ conv turn
    fun y hy => ?_
  · rintro rfl
    exact au (by simpa using total)
  · have := add (steps_crossing y)
    unfold winding at rw0 ⊢
    rw [this, rw0 y hy, add_zero]

end LeanKernel.Planar
