import Proofs.Turns
import Proofs.Closed

/-!
# Soundness of the exact zero test for measures

This file proves that a measure `Val.isZero` decides is zero is zero. A measure is a sum of exact numbers times powers
of `π`, arc cosines, inverse hyperbolic cosines and integrals (`Val.val`, `Proofs.Closed`). It is decided to be zero
part by part: first the terms with one product of integrals, then those with one total power of `π` and arcs, then the
coefficients of one product of square roots. Each part must be zero by itself, either as an exact sum or as a
combination of arcs whose relations `related` proves (`Proofs.Turns`).

It suffices that each part being zero makes the whole zero, so the parts may be separated as finely as they are
written: one number written in two ways gives two parts, and each is checked.

## Main definitions

* `LeanKernel.Val.rootsVal`: the value of a product of square roots.
* `LeanKernel.Val.headVal`: the value of an arc, or `π`, as a term stores it.

## Main statements

* `LeanKernel.regroup`: a sum is the sum of its groups of terms with a common key.
* `LeanKernel.Val.part_zero`: the arcs and `π` of one power, times one product of roots, sum to zero.
* `LeanKernel.Val.isZero_spec`: when `Val.isZero` holds, the measure is zero.
* `LeanKernel.Val.eq_of_isZero`: when `(a - b).isZero` holds, `a` and `b` are equal.

## Tags

exact arithmetic, zero test, arc cosine, measure, volume, area
-/

namespace LeanKernel

/-! ### Sums by groups -/

theorem sum_filter {α : Type} (P : α → Bool) (f : α → ℝ) :
    ∀ l : List α, ((l.filter P).map f).sum = (l.map fun x => if P x then f x else 0).sum
  | [] => rfl
  | x :: l => by
    have := sum_filter P f l
    by_cases p : P x <;> simp [List.filter_cons, p, this]

theorem sum_ite_mem {β : Type} [DecidableEq β] (a : β) (v : ℝ) :
    ∀ K : List β, K.Nodup → (K.map fun k => if decide (a = k) then v else 0).sum = if a ∈ K then v else 0
  | [], _ => by simp
  | k :: K, nd => by
    have ih := sum_ite_mem a v K (List.nodup_cons.1 nd).2
    simp only [List.map_cons, List.sum_cons, ih, List.mem_cons]
    by_cases e : a = k
    · subst e; have := (List.nodup_cons.1 nd).1; simp [this]
    · simp [e]

/-- A sum equals the sum over the keys in `K` of the terms with that key, when each key occurs in `K` once and every
term's key is in `K`. -/
theorem regroup {α β : Type} [DecidableEq β] (key : α → β) (f : α → ℝ) (K : List β) (nd : K.Nodup) :
    ∀ l : List α, (∀ x ∈ l, key x ∈ K) →
      (l.map f).sum = (K.map fun k => ((l.filter fun x => decide (key x = k)).map f).sum).sum
  | [], _ => by simp
  | x :: l, h => by
    have ih := regroup key f K nd l fun y m => h y (List.mem_cons_of_mem _ m)
    have e : ∀ k, ((List.filter (fun y => decide (key y = k)) (x :: l)).map f).sum =
        (if decide (key x = k) then f x else 0) + ((l.filter fun y => decide (key y = k)).map f).sum := by
      intro k; by_cases p : key x = k <;> simp [List.filter_cons, p]
    simp only [e, List.map_cons, List.sum_cons]
    rw [List.sum_map_add, sum_ite_mem _ _ _ nd, if_pos (h x (List.mem_cons_self ..)), ih]

namespace Val

theorem once_cons {α : Type} [DecidableEq α] (x : α) (l : List α) :
    once (x :: l) = if x ∈ once l then once l else x :: once l := rfl

theorem mem_once {α : Type} [DecidableEq α] {x : α} : ∀ {l : List α}, x ∈ once l ↔ x ∈ l
  | [] => by simp [once]
  | y :: l => by
    rw [once_cons]
    split_ifs with h
    · rw [mem_once] at h ⊢; simp only [List.mem_cons]; constructor
      · exact Or.inr
      · rintro (rfl | m) <;> assumption
    · simp only [List.mem_cons, mem_once]

theorem nodup_once {α : Type} [DecidableEq α] : ∀ l : List α, (once l).Nodup
  | [] => List.nodup_nil
  | y :: l => by
    rw [once_cons]
    split_ifs with h
    · exact nodup_once l
    · exact List.nodup_cons.2 ⟨h, nodup_once l⟩

/-- A sum is zero when the terms with each key sum to zero. -/
theorem groups_zero {α β : Type} [DecidableEq β] (key : α → β) (f : α → ℝ) (l : List α)
    (h : ∀ k ∈ once (l.map key), ((l.filter fun x => decide (key x = k)).map f).sum = 0) : (l.map f).sum = 0 := by
  rw [regroup key f _ (nodup_once _) l fun x m => mem_once.2 (List.mem_map_of_mem m)]
  exact List.sum_eq_zero fun v m => by
    obtain ⟨k, mk, rfl⟩ := List.mem_map.1 m
    exact h k mk

/-! ### The value of a measure -/

/-- `rootsVal m` is the value of the product of square roots `m`. -/
noncomputable def rootsVal (m : ℕ × List Surd) : ℝ := √(m.1 : ℝ) * (m.2.map fun r => √r.val).prod

theorem parts_spec : ∀ c : Surd, c.val = (c.parts.map fun p => (p.2 : ℝ) * rootsVal p.1).sum
  | .flat x => by
    simp only [Surd.val, Surd.parts, Flat.val, termsVal, List.map_map]
    congr 1; apply List.map_congr_left; intro t _; simp [rootsVal]
  | .ext a b r => by
    rw [Surd.val, parts_spec a, parts_spec b]
    simp only [Surd.parts, List.map_append, List.sum_append, List.map_map]
    congr 1
    rw [← List.sum_map_mul_right]
    congr 1; apply List.map_congr_left; intro t _
    simp only [Function.comp, rootsVal, List.map_cons, List.prod_cons]; ring

theorem coeff_spec (c : Surd) (K : List (ℕ × List Surd)) (nd : K.Nodup) (h : ∀ p ∈ c.parts, p.1 ∈ K) :
    c.val = (K.map fun m => (coeff c m : ℝ) * rootsVal m).sum := by
  rw [parts_spec, regroup (·.1) _ K nd _ h]
  congr 1; apply List.map_congr_left; intro m _
  have e : ∀ p ∈ c.parts.filter (fun p => decide (p.1 = m)), (p.2 : ℝ) * rootsVal p.1 = (p.2 : ℝ) * rootsVal m := by
    intro p hp; rw [(by simpa using (List.mem_filter.1 hp).2 : p.1 = m)]
  rw [List.map_congr_left e, List.sum_map_mul_right]
  simp [coeff, Rat.cast_list_sum, List.map_map, Function.comp_def]

theorem foldSum_spec : ∀ (ts : List (Mono × Surd)) (acc : Surd), acc.Fit → (∀ t ∈ ts, t.2.Fit) →
    (ts.foldl (fun (s : Surd) t => s + t.2) acc).Fit ∧
      (ts.foldl (fun (s : Surd) t => s + t.2) acc).val = acc.val + (ts.map fun t => t.2.val).sum
  | [], acc, h, _ => by simp [h]
  | t :: ts, acc, h, f => by
    have := foldSum_spec ts (acc + t.2) (Surd.add_fit h (f t (List.mem_cons_self ..))).1
      (fun u m => f u (List.mem_cons_of_mem _ m))
    simp only [List.foldl_cons, List.map_cons, List.sum_cons] at this ⊢
    rw [this.2, Surd.val_add]; exact ⟨this.1, by ring⟩

theorem sum_swap {α β : Type} (F : α → β → ℝ) (K : List β) :
    ∀ l : List α, (l.map fun t => (K.map (F t)).sum).sum = (K.map fun m => (l.map fun t => F t m).sum).sum
  | [] => by simp
  | t :: l => by simp only [List.map_cons, List.sum_cons, sum_swap F K l, ← List.sum_map_add]

/-- `headVal x` is the value of the arc `x` as a term stores it, or `π` when there is none. -/
noncomputable def headVal : Option Surd → ℝ
  | none => Real.pi
  | some x => arc x

/-- The arcs and `π` of one power, times one product of roots, sum to zero. This is proved by `related`, separately for
arc cosines and inverse hyperbolic cosines. -/
theorem part_zero (l : List (Option Surd × ℚ)) (g : ∀ q ∈ l, ∀ x, q.1 = some x → x.Fit ∧ 0 ≤ x.val)
    (h : (related true (l.filter (·.1.any wide)) && related false (l.filter (!·.1.any wide))) = true) :
    (l.map fun q => (q.2 : ℝ) * headVal q.1).sum = 0 := by
  rw [Bool.and_eq_true] at h
  have split : (l.map fun q => (q.2 : ℝ) * headVal q.1).sum =
      ((l.filter (·.1.any wide)).map fun q => (q.2 : ℝ) * arcOf true q.1).sum +
        ((l.filter (!·.1.any wide)).map fun q => (q.2 : ℝ) * arcOf false q.1).sum := by
    rw [sum_filter, sum_filter, ← List.sum_map_add]
    congr 1; apply List.map_congr_left; intro q mq
    rcases q with ⟨_ | x, c⟩
    · simp [headVal, arcOf]
    · obtain ⟨f, _⟩ := g _ mq x rfl
      by_cases w : wide x
      · have := (wide_spec f).1 w; simp [w, headVal, arc, arcOf, this]
      · have : ¬ 1 < x.val := fun lt => w ((wide_spec f).2 lt)
        simp [w, headVal, arc, arcOf, this]
  rw [split]
  have up := related_spec (wide := true) (l := l.filter (·.1.any wide)) ?_ h.1
  have round := related_spec (wide := false) (l := l.filter (!·.1.any wide)) ?_ h.2
  · rw [up, round, add_zero]
  · intro q mq
    obtain ⟨m, k⟩ := List.mem_filter.1 mq
    rcases q with ⟨_ | x, c⟩
    · rfl
    · obtain ⟨f, z⟩ := g _ m x rfl
      simp only [Option.any_some, Bool.not_eq_true'] at k
      have : ¬ 1 < x.val := fun lt => by rw [(wide_spec f).2 lt] at k; exact absurd k (by decide)
      exact ⟨f, by simp only [Bool.false_eq_true, ite_false]; exact ⟨z, not_lt.1 this⟩⟩
  · intro q mq
    obtain ⟨m, k⟩ := List.mem_filter.1 mq
    rcases q with ⟨_ | x, c⟩
    · simp at k
    · obtain ⟨f, _⟩ := g _ m x rfl
      simp only [Option.any_some] at k
      exact ⟨f, by simp only [ite_true]; exact ((wide_spec f).1 k).le⟩

/-- When `Val.isZero` holds for a well-formed measure, its value is zero. -/
theorem isZero_spec {a : Val} (wf : a.Fit) (h : a.isZero = true) : a.val = 0 := by
  unfold isZero at h
  rw [List.all_eq_true] at h
  unfold val total
  apply groups_zero (fun t : Mono × Surd => t.1.swings)
  intro own mown
  have h := h own mown
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨short, h⟩ := h
  apply groups_zero (fun t : Mono × Surd => t.1.pow + t.1.arcs.length)
  intro p mp
  have h := h p mp
  -- What is known of each term of the part.
  have mem : ∀ t ∈ (a.terms.filter fun x => decide (x.1.swings = own)).filter
      (fun x => decide (x.1.pow + x.1.arcs.length = p)),
      t ∈ a.terms ∧ t.1.swings = own ∧ t.1.arcs.length ≤ 1 ∧ t.1.pow + t.1.arcs.length = p := by
    intro t mt
    obtain ⟨m1, e1⟩ := List.mem_filter.1 mt
    obtain ⟨m2, e2⟩ := List.mem_filter.1 m1
    exact ⟨m2, by simpa using e2, short t m1, by simpa using e1⟩
  generalize (a.terms.filter fun x => decide (x.1.swings = own)).filter
      (fun x => decide (x.1.pow + x.1.arcs.length = p)) = us at mem h
  split_ifs at h with empty
  · -- No arcs: a sum of exact numbers times `π^p` and the integrals.
    try simp only [List.all_eq_true] at empty
    have e : ∀ t ∈ us, t.2.val * Mono.val t.1 = t.2.val * (Real.pi ^ p * (own.map Swing.val).prod) := by
      intro t mt
      obtain ⟨_, sw, _, pw⟩ := mem t mt
      have := empty t mt
      simp only [List.isEmpty_iff] at this
      simp [Mono.val, this, sw, ← pw]
    rw [List.map_congr_left e, List.sum_map_mul_right]
    obtain ⟨_, v⟩ := foldSum_spec us 0 (Surd.fit_ofRat 0) fun t mt => (wf t (mem t mt).1).1
    rw [(Surd.isZero_spec (foldSum_spec us 0 (Surd.fit_ofRat 0) fun t mt => (wf t (mem t mt).1).1).1).1 h,
      Surd.val_nil, zero_add] at v
    rw [← v, zero_mul]
  · -- Arcs: one lower power of `π`, times each term's arc or `π`, then grouped by products of roots.
    try simp only [List.all_eq_true] at h
    simp only [List.all_eq_true, not_forall] at empty
    obtain ⟨t0, m0, n0⟩ := empty
    have p1 : 1 ≤ p := by
      obtain ⟨_, _, _, pw⟩ := mem t0 m0
      have : t0.1.arcs ≠ [] := by simpa [List.isEmpty_iff] using n0
      have := List.length_pos_of_ne_nil this
      omega
    have e : ∀ t ∈ us, t.2.val * Mono.val t.1 =
        t.2.val * headVal t.1.arcs.head? * (Real.pi ^ (p - 1) * (own.map Swing.val).prod) := by
      intro t mt
      obtain ⟨_, sw, sh, pw⟩ := mem t mt
      rcases t with ⟨⟨pow, arcs, swings⟩, c⟩
      simp only at sw sh pw ⊢
      subst sw
      match arcs, sh, pw with
      | [], _, pw =>
        simp only [List.length_nil, add_zero] at pw; subst pw
        simp only [Mono.val, List.map_nil, List.prod_nil, mul_one, List.head?_nil, headVal]
        rw [show pow = pow - 1 + 1 by omega, pow_succ]; simp only [Nat.add_sub_cancel]; ring
      | [x], _, pw =>
        simp only [List.length_singleton] at pw; subst pw
        simp only [Mono.val, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, List.head?_cons,
          headVal, Nat.add_sub_cancel]; ring
      | _ :: _ :: _, sh, _ => simp at sh
    rw [List.map_congr_left e, List.sum_map_mul_right]
    convert zero_mul _ using 2
    -- We group by products of roots.
    set K := once (us.flatMap fun t => t.2.parts.map (·.1))
    have byRoots : ∀ t ∈ us, t.2.val * headVal t.1.arcs.head? =
        (K.map fun m => (coeff t.2 m : ℝ) * headVal t.1.arcs.head? * rootsVal m).sum := by
      intro t mt
      rw [coeff_spec t.2 K (nodup_once _) fun q mq => mem_once.2 (List.mem_flatMap.2 ⟨t, mt, List.mem_map_of_mem mq⟩),
        ← List.sum_map_mul_right]
      congr 1; apply List.map_congr_left; intro m _; ring
    rw [List.map_congr_left byRoots, sum_swap]
    refine List.sum_eq_zero fun v mv => ?_
    obtain ⟨m, mk, rfl⟩ := List.mem_map.1 mv
    have hm := h m mk
    rw [List.sum_map_mul_right]
    convert zero_mul _ using 2
    have z := part_zero _ ?_ hm
    · rw [sum_filter] at z
      rw [← z, List.map_map]
      congr 1; apply List.map_congr_left; intro t _
      simp only [Function.comp, ne_eq, decide_not]
      by_cases c0 : coeff t.2 m = 0 <;> simp [c0]
    · intro q mq x e
      obtain ⟨mq, _⟩ := List.mem_filter.1 mq
      obtain ⟨t, mt, rfl⟩ := List.mem_map.1 mq
      have hx : x ∈ t.1.arcs := List.mem_of_mem_head? e
      exact (wf t (mem t mt).1).2.1 x hx

/-- Every test of a volume or an area against its formula checks `(got - want).isZero`, and this proves that the two
are equal. The measures the kernel makes are well-formed: sums, products and `π` by `Proofs.Closed`, and its arcs by
`acos_eq` and `acosh_eq` in `Proofs.Slant`. -/
theorem eq_of_isZero {a b : Val} (ha : a.Fit) (hb : b.Fit) (h : (a - b).isZero = true) : a.val = b.val := by
  have d := sub_spec ha hb
  have := isZero_spec d.1 h
  rw [d.2] at this; linarith

end Val
end LeanKernel
