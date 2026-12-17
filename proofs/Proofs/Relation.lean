import LeanKernel.Plainer
import Proofs.Circled

/-!
# Linear relations by exact Gaussian elimination

This file proves that `relation` finds a linear relation satisfied by all the rows it is given. It is Gaussian
elimination in exact arithmetic. Each row it keeps is 1 at a pivot position of its own and zero at the pivots of the
others, and a linear form that vanishes on every kept row vanishes on every row it was given.

## Main definitions

* `LeanKernel.V r i`: the real value of the `i`th entry of `r`, zero past its end.
* `LeanKernel.ev n v r`: the linear form `v` applied to the first `n` entries of `r`.
* `LeanKernel.Row n r`: `r` is a row of `n` well-formed values.
* `LeanKernel.Kept n kept`: each row of `kept` is 1 at its own pivot position and zero at the pivots of the others.

## Main statements

* `LeanKernel.step_spec`: one elimination step preserves `Kept`.
* `LeanKernel.relation_spec`: `relation` gives a row of `n` well-formed values, 1 at some position, whose weighted sum
  with every given row is zero.

## Tags

Gaussian elimination, linear relation, null space, pivot, exact arithmetic
-/

namespace LeanKernel
open Surd

/-- `V r i` is the real value of the `i`th entry of `r`, and zero past its end. -/
noncomputable def V (r : List Surd) (i : ℕ) : ℝ := (r.getD i 0).val

/-- `ev n v r` is the linear form `v` applied to the first `n` entries of `r`. -/
noncomputable def ev (n : ℕ) (v : ℕ → ℝ) (r : List Surd) : ℝ := ∑ i ∈ Finset.range n, v i * V r i

/-- `Row n r` holds when `r` is a row of `n` well-formed values. -/
def Row (n : ℕ) (r : List Surd) : Prop := r.length = n ∧ ∀ a ∈ r, a.Fit

theorem zero_fit : (0 : Surd).Fit := Surd.fit_ofRat 0
theorem val_zero' : (0 : Surd).val = 0 := by rw [show (0 : Surd) = Surd.ofRat 0 from rfl, Surd.val_ofRat]; simp

theorem getD_fit {r : List Surd} (h : ∀ a ∈ r, a.Fit) (i : ℕ) : (r.getD i 0).Fit := by
  rw [List.getD_eq_getElem?_getD]
  cases e : r[i]? with
  | none => exact zero_fit
  | some a => exact h a (List.mem_of_getElem? e)

theorem V_past {r : List Surd} {i : ℕ} (h : r.length ≤ i) : V r i = 0 := by
  rw [V, List.getD_eq_default _ _ h, val_zero']

theorem V_zipWith {x y : List Surd} {n : ℕ} (hx : x.length = n) (hy : y.length = n) (f : Surd → Surd → Surd) {i : ℕ}
    (hi : i < n) : V (List.zipWith f x y) i = (f (x.getD i 0) (y.getD i 0)).val := by
  simp only [V, List.getD_eq_getElem?_getD, List.getElem?_zipWith]
  rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)]; rfl

theorem zipWith_all {P : Surd → Prop} {f : Surd → Surd → Surd} (hf : ∀ a b, P a → P b → P (f a b)) :
    ∀ {x y : List Surd}, (∀ a ∈ x, P a) → (∀ b ∈ y, P b) → ∀ c ∈ List.zipWith f x y, P c
  | [], _, _, _, _, m => by simp at m
  | _ :: _, [], _, _, _, m => by simp at m
  | a :: x, b :: y, hx, hy, c, m => by
    simp only [List.zipWith_cons_cons, List.mem_cons] at m
    rcases m with rfl | m
    · exact hf a b (hx a (by simp)) (hy b (by simp))
    · exact zipWith_all hf (fun a k => hx a (by simp [k])) (fun b k => hy b (by simp [k])) c m

/-- `less x y p` is `x` minus `y` times the entry of `x` at position `p`. -/
def less (x y : List Surd) (p : ℕ) : List Surd :=
  let k := x.getD p 0
  if k.isZero then x else List.zipWith (fun a b => a - k * b) x y

theorem less_spec {n : ℕ} {x y : List Surd} (hx : Row n x) (hy : Row n y) (p : ℕ) :
    Row n (less x y p) ∧ ∀ i, V (less x y p) i = V x i - V x p * V y i := by
  have fk := getD_fit hx.2 p
  unfold less; simp only
  split_ifs with z
  · refine ⟨hx, fun i => ?_⟩
    rw [show V x p = 0 from (isZero_spec fk).1 z]; ring
  · refine ⟨⟨by simp [hx.1, hy.1], fun a m => ?_⟩, fun i => ?_⟩
    · exact zipWith_all (fun a b ha hb => (sub_fit ha (mul_fit fk hb).1).1) hx.2 hy.2 a m
    · rcases lt_or_ge i n with l | l
      · rw [V_zipWith hx.1 hy.1 _ l, val_sub, val_mul fk.real (getD_fit hy.2 i).real]; rfl
      · rw [V_past (by simp [hx.1, hy.1, l]), V_past (r := x) (i := i) (by rw [hx.1]; omega), V_past (r := y) (i := i) (by rw [hy.1]; omega)]; ring

theorem ev_less {n : ℕ} {x y : List Surd} (hx : Row n x) (hy : Row n y) (p : ℕ) (v : ℕ → ℝ) :
    ev n v (less x y p) = ev n v x - V x p * ev n v y := by
  simp only [ev, (less_spec hx hy p).2, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- `Kept n kept` holds when each row of `kept` has `n` well-formed values, its pivot position is below `n`, and it is
1 at its own pivot and zero at the pivots of the others. -/
def Kept (n : ℕ) (kept : List (ℕ × List Surd)) : Prop :=
  ∀ e ∈ kept, Row n e.2 ∧ e.1 < n ∧ ∀ e' ∈ kept, V e.2 e'.1 = if e'.1 = e.1 then 1 else 0

/-- Subtracting from a row each kept row, times the row's entry at that kept row's pivot, makes the row zero at those
pivots and leaves unchanged its value under any linear form that vanishes on them. -/
theorem reduce_spec {n : ℕ} {kept : List (ℕ × List Surd)} (G : Kept n kept) :
    ∀ (l : List (ℕ × List Surd)), (∀ e ∈ l, e ∈ kept) → ∀ r, Row n r →
    Row n (l.foldl (fun r (p, b) => less r b p) r) ∧
    (∀ e ∈ kept, V (l.foldl (fun r (p, b) => less r b p) r) e.1 = if e.1 ∈ l.map (·.1) then 0 else V r e.1) ∧
    ∀ v, (∀ e ∈ l, ev n v e.2 = 0) → ev n v (l.foldl (fun r (p, b) => less r b p) r) = ev n v r
  | [], _, r, hr => ⟨hr, fun e _ => by simp, fun _ _ => rfl⟩
  | (p, b) :: l, sub, r, hr => by
    have mb := sub _ (List.mem_cons_self ..)
    obtain ⟨hb, -, eb⟩ := G _ mb
    have L := less_spec hr hb p
    obtain ⟨R, Z, E⟩ := reduce_spec G l (fun e m => sub e (List.mem_cons_of_mem _ m)) (less r b p) L.1
    simp only [List.foldl_cons]
    refine ⟨R, fun e me => ?_, fun v o => ?_⟩
    · rw [Z e me, L.2, eb e me]
      simp only [List.map_cons, List.mem_cons]
      by_cases q : e.1 = p
      · simp only [q, if_true, true_or]; split_ifs <;> simp [q]
      · simp only [q, false_or, if_false, mul_zero, sub_zero]
    · rw [E v (fun e m => o e (List.mem_cons_of_mem _ m)), ev_less hr hb, o _ (List.mem_cons_self ..), mul_zero, sub_zero]

theorem V_map {n : ℕ} {r : List Surd} (hr : Row n r) {k : Surd} (hk : k.Fit) :
    Row n (r.map (k * ·)) ∧ ∀ i, V (r.map (k * ·)) i = k.val * V r i := by
  refine ⟨⟨by simp [hr.1], fun a m => ?_⟩, fun i => ?_⟩
  · obtain ⟨b, mb, rfl⟩ := List.mem_map.1 m; exact (mul_fit hk (hr.2 b mb)).1
  · rcases lt_or_ge i n with l | l
    · simp only [V, List.getD_eq_getElem?_getD, List.getElem?_map]
      rw [List.getElem?_eq_getElem (by rw [hr.1]; exact l)]
      exact val_mul hk.real (hr.2 _ (List.getElem_mem _)).real
    · rw [V_past (by simp [hr.1, l]), V_past (by rw [hr.1]; exact l), mul_zero]

theorem ev_map {n : ℕ} {r : List Surd} (hr : Row n r) {k : Surd} (hk : k.Fit) (v : ℕ → ℝ) :
    ev n v (r.map (k * ·)) = k.val * ev n v r := by
  simp only [ev, (V_map hr hk).2, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring

/-- `step n row kept x` is the elimination step of `relation` that adds the row `row x`. -/
def step {α : Type} (n : ℕ) (row : α → List Surd) (kept : List (ℕ × List Surd)) (x : α) : List (ℕ × List Surd) :=
  if kept.length = n then kept else
    let r := kept.foldl (fun r (p, b) => less r b p) (row x)
    match r.findIdx? (!·.isZero) with
    | none => kept
    | some p =>
      let k := (r.getD p 0).inv
      let r := r.map (k * ·)
      (p, r) :: kept.map fun (q, b) => (q, less b r p)

theorem step_spec {α : Type} {n : ℕ} {row : α → List Surd} {kept : List (ℕ × List Surd)} {x : α} (G : Kept n kept)
    (N : (kept.map (·.1)).Nodup) (hx : Row n (row x)) :
    Kept n (step n row kept x) ∧ ((step n row kept x).map (·.1)).Nodup ∧ (kept.length = n → step n row kept x = kept) ∧
    ∀ v, (∀ e ∈ step n row kept x, ev n v e.2 = 0) → (∀ e ∈ kept, ev n v e.2 = 0) ∧ (kept.length ≠ n → ev n v (row x) = 0) := by
  unfold step
  by_cases full : kept.length = n
  · rw [if_pos full]; exact ⟨G, N, fun _ => rfl, fun v o => ⟨o, fun c => absurd full c⟩⟩
  rw [if_neg full]
  obtain ⟨R, Z, E⟩ := reduce_spec G kept (fun e m => m) (row x) hx
  generalize hr : kept.foldl (fun r (p, b) => less r b p) (row x) = r at R Z E
  have Z' : ∀ e ∈ kept, V r e.1 = 0 := fun e m => by rw [Z e m, if_pos (List.mem_map_of_mem m)]
  simp only
  cases fi : r.findIdx? (!·.isZero) with
  | none =>
    refine ⟨G, N, fun c => absurd c full, fun v o => ⟨o, fun _ => ?_⟩⟩
    rw [← E v o]
    have all := List.findIdx?_eq_none_iff.1 fi
    refine Finset.sum_eq_zero fun i _ => ?_
    rcases lt_or_ge i r.length with l | l
    · have a := all _ (List.getElem_mem l)
      simp only [Bool.not_eq_false'] at a
      rw [V, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem l, Option.getD_some,
        (isZero_spec (R.2 _ (List.getElem_mem l))).1 a, mul_zero]
    · rw [V_past l, mul_zero]
  | some p =>
  obtain ⟨pl, pz, -⟩ := List.findIdx?_eq_some_iff_getElem.1 fi
  have fp := getD_fit R.2 p
  have gp : r.getD p 0 = r[p] := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem pl]; rfl
  have pz' : r[p].isZero = false := by simpa using pz
  have vp : V r p ≠ 0 := fun z => by
    rw [V, gp] at z; rw [(isZero_spec (gp ▸ fp)).2 z] at pz'; cases pz'
  have np : ∀ e ∈ kept, e.1 ≠ p := fun e m q => vp (by rw [← q]; exact Z' e m)
  have ik := inv_spec fp
  obtain ⟨RN, VN⟩ := V_map R ik.1
  have one : V (r.map ((r.getD p 0).inv * ·)) p = 1 := by rw [VN, ik.2, ← V, inv_mul_cancel₀ vp]
  have zq : ∀ e ∈ kept, V (r.map ((r.getD p 0).inv * ·)) e.1 = 0 := fun e m => by rw [VN, Z' e m, mul_zero]
  have pn : p < n := by rw [← R.1]; exact pl
  simp only
  generalize hrn : r.map ((r.getD p 0).inv * ·) = rn at RN VN one zq
  have LS := fun {f : ℕ × List Surd} (m : f ∈ kept) => less_spec (G f m).1 RN p
  have mem : ∀ e ∈ (p, rn) :: kept.map (fun (q, b) => (q, less b rn p)),
      e = (p, rn) ∨ ∃ f ∈ kept, e = (f.1, less f.2 rn p) := by
    intro e m
    rcases List.mem_cons.1 m with rfl | m
    · exact .inl rfl
    · obtain ⟨f, mf, rfl⟩ := List.mem_map.1 m; exact .inr ⟨f, mf, rfl⟩
  refine ⟨fun e me => ?_, ?_, fun c => absurd c full, fun v o => ?_⟩
  · rcases mem e me with rfl | ⟨f, mf, rfl⟩
    · refine ⟨RN, pn, fun e' me' => ?_⟩
      rcases mem e' me' with rfl | ⟨f', mf', rfl⟩
      · simp [one]
      · simp [zq f' mf', np f' mf']
    · obtain ⟨Rf, fl, Vf⟩ := G f mf
      refine ⟨(LS mf).1, fl, fun e' me' => ?_⟩
      rcases mem e' me' with rfl | ⟨f', mf', rfl⟩
      · simp only [(LS mf).2, one, mul_one, sub_self]; rw [if_neg (np f mf).symm]
      · simp only [(LS mf).2, zq f' mf', mul_zero, sub_zero]; exact Vf f' mf'
  · simp only [List.map_cons, List.map_map]
    refine List.nodup_cons.2 ⟨fun m => ?_, by convert N using 2; rfl⟩
    obtain ⟨f, mf, e⟩ := List.mem_map.1 m
    exact np f mf e
  · have ik0 : ((r.getD p 0).inv).val ≠ 0 := by rw [ik.2]; exact inv_ne_zero vp
    have er : ev n v r = 0 := by
      have := o _ (List.mem_cons_self ..)
      rw [← hrn, ev_map R ik.1] at this
      exact (mul_eq_zero.1 this).resolve_left ik0
    have old : ∀ e ∈ kept, ev n v e.2 = 0 := fun f mf => by
      have := o _ (List.mem_cons_of_mem _ (List.mem_map_of_mem (f := fun (q, b) => (q, less b rn p)) mf))
      rw [ev_less (G f mf).1 RN, show ev n v rn = 0 from by rw [← hrn, ev_map R ik.1, er, mul_zero], mul_zero, sub_zero] at this
      exact this
    exact ⟨old, fun _ => by rw [← E v old, er]⟩

/-- The elimination steps of all the rows, one by one. -/
theorem fold_spec {α : Type} {n : ℕ} {row : α → List Surd} : ∀ (l : List α) (kept : List (ℕ × List Surd)), Kept n kept →
    (kept.map (·.1)).Nodup → (∀ x ∈ l, Row n (row x)) →
    Kept n (l.foldl (step n row) kept) ∧ ((l.foldl (step n row) kept).map (·.1)).Nodup ∧
    (kept.length = n → l.foldl (step n row) kept = kept) ∧
    ∀ v, (∀ e ∈ l.foldl (step n row) kept, ev n v e.2 = 0) → (∀ e ∈ kept, ev n v e.2 = 0) ∧
      ((l.foldl (step n row) kept).length ≠ n → ∀ x ∈ l, ev n v (row x) = 0)
  | [], kept, G, N, _ => ⟨G, N, fun _ => rfl, fun _ o => ⟨o, fun _ x m => by simp at m⟩⟩
  | x :: l, kept, G, N, hl => by
    obtain ⟨G1, N1, I1, O1⟩ := step_spec (row := row) (x := x) G N (hl x (List.mem_cons_self ..))
    obtain ⟨G', N', I', O'⟩ := fold_spec l _ G1 N1 fun y m => hl y (List.mem_cons_of_mem _ m)
    simp only [List.foldl_cons]
    refine ⟨G', N', fun c => by rw [I' (by rw [I1 c]; exact c), I1 c], fun v o => ?_⟩
    obtain ⟨o1, ol⟩ := O' v o
    obtain ⟨o0, ox⟩ := O1 v o1
    refine ⟨o0, fun c y m => ?_⟩
    rcases List.mem_cons.1 m with rfl | m
    · exact ox fun k => c (by rw [I' (by rw [I1 k]; exact k), I1 k, k])
    · exact ol c y m

/-- `n` distinct natural numbers below `n` are all the numbers below `n`. -/
theorem all_places {n : ℕ} {l : List ℕ} (N : l.Nodup) (b : ∀ i ∈ l, i < n) (c : l.length = n) : ∀ i < n, i ∈ l := by
  have s : l.toFinset = Finset.range n := Finset.eq_of_subset_of_card_le (fun i m => by simpa using b i (by simpa using m))
    (by rw [Finset.card_range, List.toFinset_card_of_nodup N, c])
  intro i h
  have : i ∈ l.toFinset := by rw [s]; exact Finset.mem_range.2 h
  exact List.mem_toFinset.1 this

/-- `relation` gives a row `w` of `n` well-formed values that is 1 at some position, and whose weighted sum with every
given row is zero. -/
theorem relation_spec {α : Type} {n : ℕ} {l : List α} {row : α → List Surd} (hl : ∀ x ∈ l, Row n (row x)) {w : List Surd}
    (h : relation n l row = some w) : Row n w ∧ (∃ i < n, V w i = 1) ∧ ∀ x ∈ l, ev n (V w) (row x) = 0 := by
  unfold relation at h
  change (match (List.range n).filter fun i => (l.foldl (step n row) []).all fun (p, _) => p != i with
    | [free] => some ((List.range n).map fun i => match (l.foldl (step n row) []).find? (·.1 = i) with
      | some (_, b) => -(b.getD free 0)
      | none => 1)
    | _ => none) = some w at h
  obtain ⟨G, N, -, O⟩ := fold_spec l [] (fun e m => by simp at m) List.nodup_nil hl
  generalize l.foldl (step n row) [] = kept at G N O h
  split at h
  rotate_left
  · cases h
  rename_i free e
  cases h
  have inj := List.inj_on_of_nodup_map N
  have mf : free ∈ (List.range n).filter fun i => kept.all fun (p, _) => p != i := by rw [e]; simp
  simp only [List.mem_filter, List.mem_range, List.all_eq_true, bne_iff_ne, ne_eq] at mf
  obtain ⟨fn, np⟩ := mf
  have np' : ∀ f ∈ kept, f.1 ≠ free := fun f m => np f m
  have only : ∀ i < n, (∀ f ∈ kept, f.1 ≠ i) → i = free := fun i h q => by
    have : i ∈ (List.range n).filter fun i => kept.all fun (p, _) => p != i := by
      simp only [List.mem_filter, List.mem_range, List.all_eq_true, bne_iff_ne, ne_eq]; exact ⟨h, fun f m => q f m⟩
    rw [e] at this; simpa using this
  have gp : ∀ f ∈ kept, (match kept.find? (fun g : ℕ × List Surd => g.1 = f.1) with | some (_, b) => -(b.getD free 0) | none => 1) =
      -(f.2.getD free 0) := fun f m => by
    cases c : kept.find? (fun g : ℕ × List Surd => g.1 = f.1) with
    | none => exact absurd (List.find?_eq_none.1 c f m) (by simp)
    | some f' =>
      have := inj (List.mem_of_find?_eq_some c) m (by simpa using List.find?_some c)
      subst this; rfl
  have gf : (match kept.find? (fun g : ℕ × List Surd => g.1 = free) with | some (_, b) => -(b.getD free 0) | none => 1) = 1 := by
    rw [List.find?_eq_none.2 fun f m => by simpa using np' f m]
  have one : (1 : Surd).Fit := Surd.fit_ofRat 1
  have Vw : ∀ i < n, V ((List.range n).map fun i => match kept.find? (fun g : ℕ × List Surd => g.1 = i) with
      | some (_, b) => -(b.getD free 0) | none => 1) i =
      (match kept.find? (fun g : ℕ × List Surd => g.1 = i) with | some (_, b) => -(b.getD free 0) | none => 1).val := fun i h => by
    simp only [V, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range h]; rfl
  refine ⟨⟨by simp, fun a m => ?_⟩, ⟨free, fn, by rw [Vw free fn, gf, val_one]⟩, fun x m => ?_⟩
  · obtain ⟨i, -, rfl⟩ := List.mem_map.1 m
    split
    · rename_i f' c; exact (neg_fit (getD_fit (G _ (List.mem_of_find?_eq_some c)).1.2 free)).1
    · exact one
  · refine (O _ (fun f mf => ?_)).2 (fun c => ?_) x m
    · have t : ∀ i ∈ Finset.range n, V ((List.range n).map fun i => match kept.find? (fun g : ℕ × List Surd => g.1 = i) with
          | some (_, b) => -(b.getD free 0) | none => 1) i * V f.2 i =
          (if i = f.1 then -V f.2 free else 0) + (if i = free then V f.2 free else 0) := fun i hi => by
        have hi := Finset.mem_range.1 hi
        rw [Vw i hi]
        by_cases q : ∃ f' ∈ kept, f'.1 = i
        · obtain ⟨f', mf', rfl⟩ := q
          rw [gp f' mf', val_neg, if_neg (np' f' mf'), add_zero, (G f mf).2.2 f' mf']
          by_cases r : f'.1 = f.1
          · rw [if_pos r, if_pos r, inj mf' mf r, mul_one]; rfl
          · rw [if_neg r, if_neg r, mul_zero]
        · push_neg at q
          have := only i hi q; subst this
          rw [gf, val_one, one_mul, if_neg (fun k => q f mf k.symm), if_pos rfl, zero_add]
      rw [ev, Finset.sum_congr rfl t, Finset.sum_add_distrib, Finset.sum_ite_eq' _ _ (fun _ => -V f.2 free),
        Finset.sum_ite_eq' _ _ (fun _ => V f.2 free), if_pos (Finset.mem_range.2 (G f mf).2.1), if_pos (Finset.mem_range.2 fn)]
      ring
    · have := all_places N (fun i m => by obtain ⟨f, mf, rfl⟩ := List.mem_map.1 m; exact (G f mf).2.1) (by simp [c]) free fn
      obtain ⟨f, mf, k⟩ := List.mem_map.1 this
      exact np' f mf k

end LeanKernel
