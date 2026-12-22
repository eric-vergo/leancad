import Proofs.Parts

/-!
# Sums round an outline, and the kernel's cuts

The kernel splits an outline into convex parts (`Solid.convexParts`). In this file we prove that a sum over the sides
of an outline is the sum of the same sums over its parts, for a function of the two ends of a side that adds up along
a line (`Steps`). The two functions we use it for are the crossing number of a side with a ray
(`Proofs/Winding.lean`), whose sum is the winding number, and twice the signed area of the triangle from the origin.

A part's side is a piece of a side of the outline or a piece of a cut, and each cut is gone along once each way, so its
two sums cancel.

## Main definitions

* `LeanKernel.Steps`: a function of two points of the plane that adds up along a line.
* `LeanKernel.along`: the sum of a function of two points along a path.
* `LeanKernel.loop`: the sum of a function of two points over the sides of a closed outline.

## Main statements

* `LeanKernel.loop_cutIn`: the sum round an outline is the sum of those round the two outlines of a cut.
* `LeanKernel.loop_slicedParts`: the sum round an outline is the sum of those round the parts it is sliced into.

## Tags

polygon decomposition, cocycle, winding number
-/

namespace LeanKernel

open Spec

/-! ### Sums along a path and round an outline -/

section Along

variable {α M : Type*} [AddCommGroup M]

/-- The sum of `F` over the steps of the path from `a` through the points of a list to `z`. -/
def along (F : α → α → M) : α → List α → α → M
  | a, [], z => F a z
  | a, b :: l, z => F a b + along F b l z

theorem along_append (F : α → α → M) (b z : α) (m : List α) :
    ∀ (a : α) (l : List α), along F a (l ++ b :: m) z = along F a l b + along F b m z
  | a, [] => rfl
  | a, c :: l => by simp only [List.cons_append, along, along_append F b z m c l, add_assoc]

/-- The sum of `F` over the sides of the closed outline through the points of a list. -/
def loop {α : Type} (F : α → α → M) (l : List α) : M := ((Solid.sides l).map fun s => F s.1 s.2).sum

theorem loop_nil {α : Type} (F : α → α → M) : loop F [] = 0 := rfl

theorem sides_cons {α : Type} (a : α) (l : List α) : Solid.sides (a :: l) = (a :: l).zip (l ++ [a]) := by
  simp [Solid.sides]

theorem loop_cons {α : Type} (F : α → α → M) (a : α) (l : List α) : loop F (a :: l) = along F a l a := by
  have key : ∀ (l : List α) (a z : α), (((a :: l).zip (l ++ [z])).map fun s => F s.1 s.2).sum = along F a l z := by
    intro l
    induction l with
    | nil => intro a z; simp [along]
    | cons b l ih => intro a z; simpa [along] using ih b z
  rw [loop, sides_cons, key]

/-- The sum round an outline does not depend on where the outline starts. -/
theorem loop_append_comm {α : Type} (F : α → α → M) (u v : List α) : loop F (u ++ v) = loop F (v ++ u) := by
  cases u with
  | nil => simp
  | cons a u =>
    cases v with
    | nil => simp
    | cons b v =>
      rw [List.cons_append, List.cons_append, loop_cons, loop_cons, along_append, along_append, add_comm]

end Along

/-! ### Functions that add up along a line -/

/-- A function of two points of the plane that is zero from a point to itself and adds up along a line, whatever the
order of the three points on it. -/
structure Steps {M : Type*} [AddCommGroup M] (F : ℝ × ℝ → ℝ × ℝ → M) : Prop where
  self : ∀ a, F a a = 0
  line : ∀ a b c, cross2 a b c = 0 → F a b + F b c = F a c

section Steps

variable {M : Type*} [AddCommGroup M] {F : ℝ × ℝ → ℝ × ℝ → M}

theorem Steps.back (h : Steps F) (a b : ℝ × ℝ) : F a b + F b a = 0 := by
  rw [h.line a b a (by simp only [cross2]; ring), h.self]

/-- Three points on a line: `q` and `c` on the line through two different points `p` and `b`. -/
theorem cross2_eq_zero_of_mem_line {p b q c : ℝ × ℝ} (ne : p ≠ b) (hq : cross2 q p b = 0) (hc : cross2 p b c = 0) :
    cross2 q b c = 0 := by
  have hq' : cross2 p b q = 0 := by simp only [cross2] at hq ⊢; linarith
  exact cross2_eq_zero_of_line ne hq' (by simp only [cross2]; ring) hc

/-- Points with fit numbers. -/
def FitP (p : Solid.P2) : Prop := p.1.Fit ∧ p.2.Fit

/-- Points with fit numbers are one to the kernel just when they are one point of the plane. -/
theorem p2_beq {a b : Solid.P2} (ha : FitP a) (hb : FitP b) : (a == b) = true ↔ pt2 a = pt2 b := by
  change (a.1 == b.1 && a.2 == b.2) = true ↔ _
  rw [Bool.and_eq_true, Surd.beq_spec ha.1 hb.1, Surd.beq_spec ha.2 hb.2, pt2, pt2, Prod.mk.injEq]

/-- The kernel's `left` is zero just when the three points are on one line. -/
theorem left_eq_zero {a b c : Solid.P2} (ha : FitP a) (hb : FitP b) (hc : FitP c) :
    Solid.left a b c = 0 ↔ cross2 (pt2 a) (pt2 b) (pt2 c) = 0 := by
  rw [left_spec ha hb hc]
  constructor
  · intro h
    exact le_antisymm (sign_cast_nonpos_iff.1 h.le) (sign_cast_nonneg_iff.1 h.ge)
  · intro h; simp [h]

/-! ### Leaving out points that repeat, and points where the outline does not turn -/

/-- The sides of a path that have a length, each by its first end. -/
private def spread : Solid.P2 → List Solid.P2 → Solid.P2 → List Solid.P2
  | a, [], z => if a == z then [] else [a]
  | a, b :: l, z => (if a == b then [] else [a]) ++ spread b l z

private theorem spread_eq (l : List Solid.P2) : ∀ a z : Solid.P2,
    ((a :: l).zip (l ++ [z])).filterMap (fun (a, b) => if a == b then none else some a) = spread a l z := by
  induction l with
  | nil =>
    intro a z
    by_cases h : (a == z) = true <;> simp [spread, h]
  | cons b l ih =>
    intro a z
    rw [List.cons_append, List.zip_cons_cons, List.filterMap_cons, ih, spread]
    by_cases h : (a == b) = true
    · simp [h]
    · simp [h]

private theorem mem_spread {l : List Solid.P2} : ∀ {a z p : Solid.P2}, p ∈ spread a l z → p ∈ a :: l := by
  induction l with
  | nil => intro a z p h; unfold spread at h; split_ifs at h <;> simp_all
  | cons b l ih =>
    intro a z p h
    rcases List.mem_append.1 h with h | h
    · split_ifs at h <;> simp_all
    · exact List.mem_cons_of_mem _ (ih h)

private theorem along_spread (h : Steps F) {l : List Solid.P2} : ∀ {a z : Solid.P2}, FitP a → (∀ p ∈ l, FitP p) →
    FitP z → ∀ p, along (fun a b => F (pt2 a) (pt2 b)) p (spread a l z) z =
      F (pt2 p) (pt2 a) + along (fun a b => F (pt2 a) (pt2 b)) a l z := by
  induction l with
  | nil =>
    intro a z ha _ hz p
    unfold spread
    split_ifs with e
    · simp only [along, (p2_beq ha hz).1 e, h.self, add_zero]
    · rfl
  | cons b l ih =>
    intro a z ha hl hz p
    have hb := hl b (List.mem_cons_self ..)
    have hl' := fun p m => hl p (List.mem_cons_of_mem _ m)
    unfold spread
    split_ifs with e
    · rw [List.nil_append, ih hb hl' hz p]
      simp only [along, (p2_beq ha hb).1 e, h.self, zero_add]
    · rw [List.singleton_append]
      simp only [along, ih hb hl' hz a]

private theorem head_spread {l : List Solid.P2} : ∀ {a z k : Solid.P2} {ks : List Solid.P2}, FitP a →
    (∀ p ∈ l, FitP p) → spread a l z = k :: ks → pt2 k = pt2 a := by
  induction l with
  | nil => intro a z k ks _ _ h; unfold spread at h; split_ifs at h; simp_all
  | cons b l ih =>
    intro a z k ks ha hl h
    have hb := hl b (List.mem_cons_self ..)
    unfold spread at h
    split_ifs at h with e
    · rw [ih hb (fun p m => hl p (List.mem_cons_of_mem _ m)) h, (p2_beq ha hb).1 e]
    · rw [(List.cons.inj h).1]

theorem along_congr_right (F : ℝ × ℝ → ℝ × ℝ → M) {z z' : Solid.P2} (e : pt2 z = pt2 z') : ∀ (l : List Solid.P2)
    (a : Solid.P2), along (fun a b => F (pt2 a) (pt2 b)) a l z = along (fun a b => F (pt2 a) (pt2 b)) a l z'
  | [], a => by simp only [along, e]
  | b :: l, a => by simp only [along, along_congr_right F e l b]

/-- The sum round an outline does not change where the points that the next one repeats are left out. -/
theorem loop_spread (h : Steps F) {l : List Solid.P2} (fit : ∀ p ∈ l, FitP p) :
    loop (fun a b => F (pt2 a) (pt2 b)) ((Solid.sides l).filterMap fun (a, b) => if a == b then none else some a) =
      loop (fun a b => F (pt2 a) (pt2 b)) l := by
  cases l with
  | nil => rfl
  | cons a l =>
    have ha := fit a (List.mem_cons_self ..)
    have hl := fun p m => fit p (List.mem_cons_of_mem a m)
    rw [sides_cons, spread_eq, loop_cons]
    cases e : spread a l a with
    | nil =>
      have k := along_spread h ha hl ha a
      rw [e] at k
      simp only [along, h.self, zero_add] at k
      rw [loop_nil, ← k]
    | cons k ks =>
      have hk := head_spread ha hl e
      have c := along_spread h ha hl ha a
      rw [e] at c
      simp only [along, h.self, zero_add, hk] at c
      rw [loop_cons, along_congr_right F hk, ← c]

/-- The points of a path from `b`, after `p` and before `z`, where the path turns. -/
private def corners : Solid.P2 → Solid.P2 → List Solid.P2 → Solid.P2 → List Solid.P2
  | p, b, [], z => if Solid.left p b z ≠ 0 then [b] else []
  | p, b, c :: l, z => (if Solid.left p b c ≠ 0 then [b] else []) ++ corners b c l z

private theorem corners_eq (l : List Solid.P2) : ∀ (p b z : Solid.P2) (t : List Solid.P2),
    (((p :: b :: l ++ t).zip ((b :: l).zip (l ++ [z]))).filter fun (a, b, c) => Solid.left a b c ≠ 0).map (·.2.1) =
      corners p b l z := by
  induction l with
  | nil =>
    intro p b z t
    by_cases h : Solid.left p b z = 0 <;> simp [corners, h]
  | cons c l ih =>
    intro p b z t
    have k := ih b c z t
    simp only [List.cons_append, List.zip_cons_cons, List.filter_cons] at k ⊢
    unfold corners
    rw [← k]
    by_cases h : Solid.left p b c = 0 <;> simp [h]

/-- No two points that follow each other on the path from `p` through a list to `z` are one point. -/
def Moves : Solid.P2 → List Solid.P2 → Solid.P2 → Prop
  | p, [], z => pt2 p ≠ pt2 z
  | p, b :: l, z => pt2 p ≠ pt2 b ∧ Moves b l z

private theorem along_corners (h : Steps F) {l : List Solid.P2} : ∀ {p b z q : Solid.P2}, FitP p → FitP b →
    (∀ p ∈ l, FitP p) → FitP z → pt2 p ≠ pt2 b → Moves b l z → cross2 (pt2 q) (pt2 p) (pt2 b) = 0 →
    along (fun a b => F (pt2 a) (pt2 b)) q (corners p b l z) z =
      F (pt2 q) (pt2 b) + along (fun a b => F (pt2 a) (pt2 b)) b l z := by
  induction l with
  | nil =>
    intro p b z q hp hb _ hz ne _ hq
    unfold corners
    split_ifs with t
    · rfl
    · rw [not_not, left_eq_zero hp hb hz] at t
      exact (h.line _ _ _ (cross2_eq_zero_of_mem_line ne hq t)).symm
  | cons c l ih =>
    intro p b z q hp hb hl hz ne mv hq
    have hc := hl c (List.mem_cons_self ..)
    have hl' := fun p m => hl p (List.mem_cons_of_mem c m)
    unfold corners
    split_ifs with t
    · rw [List.singleton_append]
      simp only [along]
      rw [ih hb hc hl' hz mv.1 mv.2 (by simp only [cross2]; ring)]
    · rw [not_not, left_eq_zero hp hb hc] at t
      have k := cross2_eq_zero_of_mem_line ne hq t
      rw [List.nil_append, ih hb hc hl' hz mv.1 mv.2 k]
      simp only [along]
      rw [← add_assoc, h.line _ _ _ k]

private theorem last_corners {l : List Solid.P2} : ∀ {p b z q : Solid.P2}, FitP p → FitP b →
    (∀ p ∈ l, FitP p) → FitP z → pt2 p ≠ pt2 b → Moves b l z → cross2 (pt2 q) (pt2 p) (pt2 b) = 0 →
    cross2 (pt2 ((corners p b l z).getLastD q)) (pt2 ((b :: l).getLast (by simp))) (pt2 z) = 0 := by
  induction l with
  | nil =>
    intro p b z q hp hb _ hz ne _ hq
    unfold corners
    split_ifs with t
    · simp only [List.getLastD_cons, List.getLastD_nil, List.getLast_singleton, cross2]; ring
    · rw [not_not, left_eq_zero hp hb hz] at t
      simpa using cross2_eq_zero_of_mem_line ne hq t
  | cons c l ih =>
    intro p b z q hp hb hl hz ne mv hq
    have hc := hl c (List.mem_cons_self ..)
    have hl' := fun p m => hl p (List.mem_cons_of_mem c m)
    rw [List.getLast_cons (by simp)]
    unfold corners
    split_ifs with t
    · rw [List.singleton_append, List.getLastD_cons]
      exact ih hb hc hl' hz mv.1 mv.2 (by simp only [cross2]; ring)
    · rw [not_not, left_eq_zero hp hb hc] at t
      rw [List.nil_append]
      exact ih hb hc hl' hz mv.1 mv.2 (cross2_eq_zero_of_mem_line ne hq t)

private theorem moves_spread {l : List Solid.P2} : ∀ {a z b : Solid.P2} {ks : List Solid.P2}, FitP a →
    (∀ p ∈ l, FitP p) → FitP z → spread a l z = b :: ks → Moves b ks z := by
  induction l with
  | nil =>
    intro a z b ks ha _ hz h
    unfold spread at h
    split_ifs at h with e
    obtain ⟨rfl, rfl⟩ := List.cons.inj h
    exact fun k => e ((p2_beq ha hz).2 k)
  | cons c l ih =>
    intro a z b ks ha hl hz h
    have hc := hl c (List.mem_cons_self ..)
    have hl' := fun p m => hl p (List.mem_cons_of_mem c m)
    unfold spread at h
    split_ifs at h with e
    · exact ih hc hl' hz h
    · obtain ⟨rfl, rfl⟩ := List.cons.inj h
      cases k : spread c l z with
      | nil =>
        have nil : ∀ {l : List Solid.P2} {a : Solid.P2}, FitP a → (∀ p ∈ l, FitP p) → spread a l z = [] →
            pt2 a = pt2 z := by
          intro l
          induction l with
          | nil => intro a ha _ h; unfold spread at h; split_ifs at h with e; exact (p2_beq ha hz).1 e
          | cons b l ih =>
            intro a ha hl h
            have hb := hl b (List.mem_cons_self ..)
            unfold spread at h
            split_ifs at h with e
            · exact ((p2_beq ha hb).1 e).trans (ih hb (fun p m => hl p (List.mem_cons_of_mem b m)) h)
            · exact absurd h (by simp)
        exact fun q => e ((p2_beq ha hc).2 (q.trans (nil hc hl' k).symm))
      | cons d ds =>
        exact ⟨fun q => e ((p2_beq ha hc).2 (q.trans (head_spread hc hl' k))), ih hc hl' hz k⟩

private theorem Moves.last {l : List Solid.P2} : ∀ {b z : Solid.P2}, Moves b l z →
    pt2 ((b :: l).getLast (by simp)) ≠ pt2 z := by
  induction l with
  | nil => intro b z h; exact h
  | cons c l ih => intro b z h; rw [List.getLast_cons (by simp)]; exact ih h.2

private theorem Moves.congr {l : List Solid.P2} : ∀ {b z z' : Solid.P2}, pt2 z = pt2 z' → Moves b l z →
    Moves b l z' := by
  induction l with
  | nil => intro b z z' e h; exact fun k => h (k.trans e.symm)
  | cons c l ih => intro b z z' e h; exact ⟨h.1, ih e h.2⟩

/-- The kernel's tidying of an outline does not change the sum round it: it leaves out the points that the next one
repeats, and then those where the outline does not turn. -/
theorem loop_tidy (h : Steps F) {L : List Solid.P2} (fit : ∀ p ∈ L, FitP p) :
    loop (fun a b => F (pt2 a) (pt2 b))
      (let l := (Solid.sides L).filterMap fun (a, b) => if a == b then none else some a
       (((l.drop (l.length - 1) ++ l).zip (l.zip (l.drop 1 ++ l.take 1))).filter
        fun (a, b, c) => Solid.left a b c ≠ 0).map (·.2.1)) = loop (fun a b => F (pt2 a) (pt2 b)) L := by
  rw [← loop_spread h fit]
  cases L with
  | nil => rfl
  | cons a l =>
    have ha := fit a (List.mem_cons_self ..)
    have hl := fun p m => fit p (List.mem_cons_of_mem a m)
    simp only [sides_cons, spread_eq]
    cases e : spread a l a with
    | nil => rfl
    | cons k ks =>
      have fk : ∀ p ∈ k :: ks, FitP p := fun p m => fit p (mem_spread (e ▸ m))
      have hk := fk k (List.mem_cons_self ..)
      have hks := fun p m => fk p (List.mem_cons_of_mem k m)
      have mv : Moves k ks k := (moves_spread ha hl ha e).congr (head_spread ha hl e).symm
      set t := (k :: ks).getLast (by simp) with ht
      have ft : FitP t := fk t (List.getLast_mem _)
      have dr : (k :: ks).drop ((k :: ks).length - 1) = [t] := by
        rw [List.drop_length_sub_one (by simp)]
      rw [dr, loop_cons]
      have ce := corners_eq ks t k k []
      simp only [List.append_nil] at ce
      simp only [List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero, List.singleton_append]
      rw [ce]
      cases c : corners t k ks k with
      | nil =>
        have z := along_corners (q := k) h ft hk hks hk mv.last mv (by simp only [cross2]; ring)
        rw [c] at z
        simp only [along, h.self, zero_add] at z
        rw [loop_nil, ← z]
      | cons d ds =>
        have la := last_corners (q := k) ft hk hks hk mv.last mv (by simp only [cross2]; ring)
        rw [c, ← ht] at la
        set s := (d :: ds).getLastD k with hs
        have z := along_corners (q := s) h ft hk hks hk mv.last mv la
        rw [c] at z
        simp only [along] at z
        have swap : ∀ (l : List Solid.P2) (d x y : Solid.P2),
            along (fun a b => F (pt2 a) (pt2 b)) d l x + F (pt2 ((d :: l).getLastD k)) (pt2 y) =
            along (fun a b => F (pt2 a) (pt2 b)) d l y + F (pt2 ((d :: l).getLastD k)) (pt2 x) := by
          intro l
          induction l with
          | nil => intro d x y; simp only [along, List.getLastD_cons, List.getLastD_nil, add_comm]
          | cons c l ih =>
            intro d x y
            have := ih c x y
            simp only [along, List.getLastD_cons] at this ⊢
            rw [add_assoc, this, add_assoc]
        have w := swap ds d d k
        rw [← hs] at w
        rw [loop_cons]
        have : F (pt2 s) (pt2 k) + along (fun a b => F (pt2 a) (pt2 b)) d ds d =
            F (pt2 s) (pt2 k) + along (fun a b => F (pt2 a) (pt2 b)) k ks k := by
          rw [← z, add_comm, w, add_comm]
        exact add_left_cancel this

/-! ### The kernel's cuts -/

/-- Where a list has a pair of entries that follow each other. -/
theorem pair_place {α : Type*} {l : List α} {x y : α} {j : ℕ} (h : ((x, y), j) ∈ (l.zip (l.drop 1)).zipIdx) :
    ∃ A B, l = A ++ x :: y :: B ∧ A.length = j := by
  have k := List.mem_zipIdx_iff_getElem?.1 h
  simp only [List.getElem?_zip_eq_some, List.getElem?_drop] at k
  obtain ⟨l1, e1⟩ := List.getElem?_eq_some_iff.1 k.1
  obtain ⟨l2, e2⟩ := List.getElem?_eq_some_iff.1 k.2
  refine ⟨l.take j, l.drop (1 + j + 1), ?_, by simp; omega⟩
  rw [← e1, ← e2, List.getElem_cons_drop]
  simp only [Nat.add_comm 1 j, List.getElem_cons_drop, List.take_append_drop]

/-- The sum round an outline is the sum of those round the two outlines that the kernel cuts it into. -/
theorem loop_cutIn (h : Steps F) {hubs l u w : List Solid.P2} (fit : ∀ p ∈ l, FitP p)
    (e : Solid.cutIn hubs l = some (u, w)) : loop (fun a b => F (pt2 a) (pt2 b)) l =
      loop (fun a b => F (pt2 a) (pt2 b)) u + loop (fun a b => F (pt2 a) (pt2 b)) w := by
  unfold Solid.cutIn at e
  dsimp only at e
  obtain ⟨a, ha, e⟩ := Option.map_eq_some_iff.1 e
  have ma := (mem_of_foldl_pick (fun acc h => by
    cases acc with
    | none => exact .inl rfl
    | some k => dsimp only; split_ifs <;> simp) ha).resolve_right (by simp)
  obtain ⟨rot, mrot, ma⟩ := List.mem_flatMap.1 ma
  obtain ⟨k, -, hk⟩ := List.mem_map.1 mrot
  have hrot : ∀ p ∈ rot, FitP p := fun p mp => by
    rw [← hk] at mp
    rcases List.mem_append.1 mp with m | m
    · exact fit p (List.mem_of_mem_drop m)
    · exact fit p (List.mem_of_mem_take m)
  have turn : loop (fun a b => F (pt2 a) (pt2 b)) l = loop (fun a b => F (pt2 a) (pt2 b)) rot := by
    rw [← hk, loop_append_comm, List.take_append_drop]
  rw [turn]
  clear hk mrot ha turn
  cases rot with
  | nil => simp at ma
  | cons b rest =>
    have hb := hrot b (List.mem_cons_self ..)
    have hrest : ∀ p ∈ rest, FitP p := fun p mp => hrot p (List.mem_cons_of_mem _ mp)
    dsimp only at ma
    split at ma
    · rename_i a' c' ea ec
      split_ifs at ma with conv
      · simp at ma
      obtain ⟨from_, mf, mo⟩ := List.mem_filterMap.1 ma
      have hfrom : FitP from_ := by
        rcases List.mem_cons.1 mf with r | r
        · exact r ▸ hrest _ (List.mem_of_getLast? ea)
        · rw [List.mem_singleton] at r
          exact r ▸ hrest _ (List.mem_of_mem_head? ec)
      obtain ⟨⟨t, i, hit⟩, hfold, ea⟩ := Option.map_eq_some_iff.1 mo
      have mh := (mem_of_foldl_pick (fun acc h => by
        cases acc with
        | none => exact .inl rfl
        | some k => dsimp only; split_ifs <;> simp) hfold).resolve_right (by simp)
      obtain ⟨⟨⟨x, y⟩, j⟩, mz, cond⟩ := List.mem_filterMap.1 mh
      have mxy := List.of_mem_zip (List.fst_mem_of_mem_zipIdx mz)
      have hx := hrest x mxy.1
      have hy := hrest y (List.mem_of_mem_drop mxy.2)
      -- The edge that the cut meets is the one from the entry `j` of the rest to the next.
      have place : ∃ A B, rest = A ++ x :: y :: B ∧ A.length = j := by
        exact pair_place mz
      dsimp only at cond
      have hhit : FitP hit ∧ cross2 (pt2 x) (pt2 hit) (pt2 y) = 0 ∧ i = j := by
        split_ifs at cond with dz ok z1 z2
        · obtain ⟨-, e2, e3⟩ : _ ∧ _ ∧ _ := by simpa using cond
          exact ⟨e3 ▸ hx, by rw [← e3]; simp only [cross2]; ring, e2.symm⟩
        · obtain ⟨-, e2, e3⟩ : _ ∧ _ ∧ _ := by simpa using cond
          exact ⟨e3 ▸ hy, by rw [← e3]; simp only [cross2]; ring, e2.symm⟩
        · obtain ⟨-, e2, e3⟩ := (fun k => ⟨(Prod.mk.inj k).1, Prod.mk.inj (Prod.mk.inj k).2⟩ :
            _ → _ ∧ _ ∧ _) (Option.some.inj cond)
          have fs := (Surd.div_spec
            (Surd.sub_fit (Surd.mul_fit (Surd.sub_fit hx.1 hb.1).1 (Surd.sub_fit hb.2 hfrom.2).1).1
              (Surd.mul_fit (Surd.sub_fit hx.2 hb.2).1 (Surd.sub_fit hb.1 hfrom.1).1).1).1
            (Surd.sub_fit (Surd.mul_fit (Surd.sub_fit hb.1 hfrom.1).1 (Surd.sub_fit hy.2 hx.2).1).1
              (Surd.mul_fit (Surd.sub_fit hb.2 hfrom.2).1 (Surd.sub_fit hy.1 hx.1).1).1).1).1
          have f1 := (Surd.sub_fit hy.1 hx.1).1
          have f2 := (Surd.sub_fit hy.2 hx.2).1
          refine ⟨?_, ?_, e2.symm⟩
          · rw [← e3]
            exact ⟨(Surd.add_fit hx.1 (Surd.mul_fit f1 fs).1).1, (Surd.add_fit hx.2 (Surd.mul_fit f2 fs).1).1⟩
          rw [← e3]
          simp only [cross2, pt2, Surd.val_add, Surd.val_mul f1.real fs.real, Surd.val_mul f2.real fs.real,
            Surd.val_sub]
          ring
      obtain ⟨fh, line, rfl⟩ := hhit
      obtain ⟨A, B, rfl, hA⟩ := place
      rw [← ea] at e
      dsimp only at e
      obtain ⟨eu, ew⟩ := Prod.mk.inj e
      have tk : (A ++ x :: y :: B).take (i + 1) = A ++ [x] := by
        rw [← hA, List.take_length_add_append]; rfl
      have dk : (A ++ x :: y :: B).drop (i + 1) = y :: B := by
        rw [← hA, List.drop_length_add_append]; rfl
      rw [tk] at eu
      rw [dk] at ew
      have fA : ∀ p ∈ A, FitP p := fun p m => hrest p (List.mem_append_left _ m)
      have fB : ∀ p ∈ B, FitP p := fun p m => hrest p (List.mem_append_right _ (by simp [m]))
      have tu := loop_tidy h (L := b :: (A ++ [x]) ++ [hit]) (by
        intro p m
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at m
        rcases m with (rfl | m | rfl) | rfl
        exacts [hb, fA _ m, hx, fh])
      have tw := loop_tidy h (L := b :: hit :: y :: B) (by
        intro p m
        simp only [List.mem_cons] at m
        rcases m with rfl | rfl | rfl | m
        exacts [hb, fh, hy, fB _ m])
      dsimp only at tu tw
      rw [eu] at tu
      rw [ew] at tw
      rw [tu, tw]
      have s1 : b :: (A ++ [x]) ++ [hit] = b :: (A ++ x :: [hit]) := by simp
      rw [s1, loop_cons, loop_cons, loop_cons, along_append, along_append]
      simp only [along]
      have k1 := h.line _ _ _ line
      have k2 := eq_neg_of_add_eq_zero_left (h.back (pt2 hit) (pt2 b))
      rw [← k1, k2]
      abel
    · simp at ma

/-- A sum over the entries of a list that is two lists. -/
theorem sum_map_append {α : Type*} (f : α → M) (u v : List α) :
    ((u ++ v).map f).sum = (u.map f).sum + (v.map f).sum := by
  rw [List.map_append, List.sum_append]

/-- An outline of fewer than three points has no sum round it. -/
theorem loop_short (h : Steps F) : ∀ {l : List Solid.P2}, l.length < 3 → loop (fun a b => F (pt2 a) (pt2 b)) l = 0
  | [], _ => rfl
  | [a], _ => by rw [loop_cons]; exact h.self _
  | [a, b], _ => by rw [loop_cons]; exact h.back _ _
  | _ :: _ :: _ :: _, k => by simp at k; omega

/-- The sum round an outline is the sum of those round the parts that the kernel slices it into. -/
theorem loop_slicedParts (h : Steps F) {hubs : List Solid.P2} :
    ∀ (fuel : ℕ) {l : List Solid.P2} {parts : List (List Solid.P2)}, (∀ p ∈ l, FitP p) →
      Solid.slicedParts hubs fuel l = some parts →
      loop (fun a b => F (pt2 a) (pt2 b)) l = (parts.map (loop fun a b => F (pt2 a) (pt2 b))).sum
  | 0, _, _, _, e => by simp [Solid.slicedParts] at e
  | fuel + 1, l, parts, fit, e => by
    unfold Solid.slicedParts at e
    split_ifs at e with short conv
    · obtain rfl := Option.some.inj e
      simpa using loop_short h short
    · obtain rfl := Option.some.inj e
      simp
    · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.exists] at e
      obtain ⟨x, y, hc, a, ha, b, hb, rfl⟩ := e
      obtain ⟨hx, hy⟩ := cutIn_spec kept_fit fit hc
      rw [loop_cutIn h fit hc, sum_map_append, loop_slicedParts h fuel hx ha, loop_slicedParts h fuel hy hb]

end Steps
end LeanKernel
