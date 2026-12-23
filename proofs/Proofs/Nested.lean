import Proofs.Sign

/-!
# Nested square roots

This file proves that the sign of a number with nested square roots is the sign of the real number it denotes.

## Main definitions

* `LeanKernel.Surd.roots`: the numbers under the square roots of a number, including those under nested ones.
* `LeanKernel.Surd.Fit`: the square roots of a number are ordered, each is of a positive number, and no integer under
  a square root is zero.

## Main statements

* `LeanKernel.Surd.sign_spec`: the sign test is correct, however deeply the square roots are nested.
* `LeanKernel.Surd.sign_pos_iff`, `sign_neg_iff`, `sign_nonneg_iff`, `sign_nonpos_iff`: a test of the sign of a
  well-formed number is the comparison of its value with zero.
* `LeanKernel.Surd.beq_spec`: two numbers compare equal exactly when they are equal.
* `LeanKernel.Surd.inv_spec`: the reciprocal of a number is the reciprocal of the real it denotes.
* `LeanKernel.Surd.sqrt_spec`, `LeanKernel.Surd.root_spec`: square roots are true square roots.

## Implementation notes

The square roots of a number are ordered, and each is of numbers whose roots come before it. So the last of them
appears in none of the coefficients beside it, and $a^2 - b^2 r$ has one root fewer than $a + b\sqrt{r}$. Most of this
file shows that sums and products preserve the ordering.

## Tags

nested radical, square root, sign, field tower, exact arithmetic
-/

namespace LeanKernel.Surd

open scoped Quick

/-! ### The ordering -/

theorem flatOrder_eq : ∀ {x y : List (ℕ × ℚ)}, flatOrder x y = .eq → x = y
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [flatOrder] at h
  | _ :: _, [], h => by simp [flatOrder] at h
  | (n, p) :: a, (m, q) :: b, h => by
    simp only [flatOrder, Ordering.then_eq_eq, compare_eq_iff_eq] at h
    rw [h.1, Rat.ext h.2.1 h.2.2.1, flatOrder_eq h.2.2.2]

theorem flatOrder_swap : ∀ x y : List (ℕ × ℚ), (flatOrder x y).swap = flatOrder y x
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | (n, p) :: a, (m, q) :: b => by
    simp only [flatOrder, Ordering.swap_then, flatOrder_swap a b, ← Std.OrientedCmp.eq_swap]

theorem flatOrder_trans : ∀ {x y z : List (ℕ × ℚ)}, flatOrder x y = .lt → flatOrder y z = .lt → flatOrder x z = .lt
  | [], [], _, h, _ => by simp [flatOrder] at h
  | _ :: _, [], _, h, _ => by simp [flatOrder] at h
  | _, _ :: _, [], _, h => by simp [flatOrder] at h
  | [], _ :: _, _ :: _, _, _ => rfl
  | (n, p) :: a, (m, q) :: b, (k, r) :: c, h1, h2 => by
    simp only [flatOrder, Ordering.then_eq_lt, compare_lt_iff_lt, compare_eq_iff_eq] at h1 h2 ⊢
    rcases h1 with h1 | ⟨e1, h1 | ⟨e2, h1 | ⟨e3, h1⟩⟩⟩ <;> rcases h2 with h2 | ⟨f1, h2 | ⟨f2, h2 | ⟨f3, h2⟩⟩⟩
    all_goals first
      | exact .inl (by omega)
      | exact .inr ⟨by omega, .inl (by omega)⟩
      | exact .inr ⟨by omega, .inr ⟨by omega, .inl (by omega)⟩⟩
      | exact .inr ⟨by omega, .inr ⟨by omega, .inr ⟨by omega, flatOrder_trans h1 h2⟩⟩⟩

theorem order_eq {x y : Surd} (h : order x y = .eq) : x = y := by
  induction x generalizing y with
  | flat x => cases y with
    | flat y => simp only [order] at h; congr 1; cases x; cases y; congr 1; exact flatOrder_eq h
    | ext => simp [order] at h
  | ext a b r iha ihb ihr => cases y with
    | flat => simp [order] at h
    | ext c d s =>
      simp only [order, Ordering.then_eq_eq] at h
      rw [ihr h.1, iha h.2.1, ihb h.2.2]

theorem order_swap (x y : Surd) : (order x y).swap = order y x := by
  induction x generalizing y with
  | flat x => cases y <;> simp [order, flatOrder_swap]
  | ext a b r iha ihb ihr => cases y with
    | flat => simp [order]
    | ext c d s => simp only [order, Ordering.swap_then, iha, ihb, ihr]

theorem order_self (x : Surd) : order x x = .eq := by
  have h := order_swap x x
  cases e : order x x <;> simp [e] at h ⊢

theorem order_trans {x y z : Surd} (h1 : order x y = .lt) (h2 : order y z = .lt) : order x z = .lt := by
  induction x generalizing y z with
  | flat x => cases y with
    | flat y => cases z with
      | flat z => exact flatOrder_trans h1 h2
      | ext => rfl
    | ext => cases z with
      | flat => simp [order] at h2
      | ext => rfl
  | ext a b r iha ihb ihr => cases y with
    | flat => simp [order] at h1
    | ext c d s => cases z with
      | flat => simp [order] at h2
      | ext e f t =>
        simp only [order, Ordering.then_eq_lt] at h1 h2 ⊢
        rcases h1 with h1 | ⟨e1, h1 | ⟨e2, h1⟩⟩ <;> rcases h2 with h2 | ⟨f1, h2 | ⟨f2, h2⟩⟩
        · exact .inl (ihr h1 h2)
        · rw [← order_eq f1]; exact .inl h1
        · rw [← order_eq f1]; exact .inl h1
        · rw [order_eq e1]; exact .inl h2
        · rw [order_eq e1, order_eq f1]; exact .inr ⟨order_self _, .inl (iha h1 h2)⟩
        · rw [order_eq e1, order_eq f1, ← order_eq f2]; exact .inr ⟨order_self _, .inl h1⟩
        · rw [order_eq e1]; exact .inl h2
        · rw [order_eq e1, order_eq f1, order_eq e2]; exact .inr ⟨order_self _, .inl h2⟩
        · rw [order_eq e1, order_eq f1, order_eq e2, order_eq f2]; exact .inr ⟨order_self _, .inr ⟨order_self _, ihb h1 h2⟩⟩

theorem before_iff {r s : Surd} : before r s = true ↔ r.depth < s.depth ∨ r.depth = s.depth ∧ order r s = .lt := by
  simp [before]

theorem before_irrefl (r : Surd) : ¬ before r r = true := by simp [before_iff, order_self]

theorem before_trans {r s t : Surd} (h1 : before r s = true) (h2 : before s t = true) : before r t = true := by
  rw [before_iff] at *
  rcases h1 with h1 | ⟨e, h1⟩ <;> rcases h2 with h2 | ⟨f, h2⟩
  · left; omega
  · left; omega
  · left; omega
  · exact .inr ⟨by omega, order_trans h1 h2⟩

theorem before_total {r s : Surd} (h : r ≠ s) (n : ¬ before r s = true) : before s r = true := by
  rw [before_iff] at *
  push Not at n
  rcases lt_or_eq_of_le n.1 with d | d
  · exact .inl d
  · refine .inr ⟨d, ?_⟩
    have o := n.2 d.symm
    cases e : order r s with
    | lt => exact absurd e o
    | eq => exact absurd (order_eq e) h
    | gt => rw [← order_swap, e]; rfl

/-! ### The square roots of a number -/

/-- The numbers under the square roots of a number, including those under nested ones. -/
def roots : Surd → Finset Surd
  | flat _ => ∅
  | ext a b r => insert r (a.roots ∪ b.roots ∪ r.roots)

theorem card_roots (x : Surd) : x.roots.card ≤ x.count := by
  induction x with
  | flat => simp [roots]
  | ext a b r iha ihb ihr =>
    have h1 := Finset.card_insert_le r (a.roots ∪ b.roots ∪ r.roots)
    have h2 := Finset.card_union_le (a.roots ∪ b.roots) r.roots
    have h3 := Finset.card_union_le a.roots b.roots
    simp only [roots, count]; omega

theorem depth_roots {x g : Surd} (h : g ∈ x.roots) : g.depth < x.depth := by
  induction x with
  | flat => simp [roots] at h
  | ext a b r iha ihb ihr =>
    simp only [roots, Finset.mem_insert, Finset.mem_union] at h
    simp only [depth]
    rcases h with rfl | (h | h) | h
    · omega
    · have := iha h; omega
    · have := ihb h; omega
    · have := ihr h; omega

theorem before_of_root {r g : Surd} (h : g ∈ r.roots) : before g r = true := before_iff.2 (.inl (depth_roots h))

/-- A number is fit when its square roots are ordered, each is of a positive number, and no integer under a square
root is zero. -/
def Fit : Surd → Prop
  | flat x => x.Fit
  | ext a b r => a.Fit ∧ b.Fit ∧ r.Fit ∧ 0 < r.val ∧ ∀ g ∈ a.roots ∪ b.roots, before g r = true

theorem Fit.real {x : Surd} (h : x.Fit) : x.Real := by
  induction x with
  | flat => trivial
  | ext a b r iha ihb ihr => exact ⟨iha h.1, ihb h.2.1, ihr h.2.2.1, h.2.2.2.1.le⟩

theorem roots_join (a b r : Surd) : (join a b r).roots ⊆ insert r (a.roots ∪ b.roots ∪ r.roots) := by
  unfold join
  split_ifs
  · exact fun g h => by simp [h]
  · exact subset_rfl

theorem fit_join {a b r : Surd} (ha : a.Fit) (hb : b.Fit) (hr : r.Fit) (h : 0 < r.val)
    (o : ∀ g ∈ a.roots ∪ b.roots, before g r = true) : (join a b r).Fit := by
  unfold join
  split_ifs
  · exact ha
  · exact ⟨ha, hb, hr, h, o⟩

/-- All the roots of `a + b√r` come before `√s`, if `√r` does. -/
theorem before_ext {a b r s : Surd} (h : (ext a b r).Fit) (k : before r s = true) :
    ∀ g ∈ (ext a b r).roots, before g s = true := by
  intro g hg
  simp only [roots, Finset.mem_insert, Finset.mem_union] at hg
  rcases hg with rfl | hg | hg
  · exact k
  · exact before_trans (h.2.2.2.2 g (Finset.mem_union.2 hg)) k
  · exact before_trans (before_of_root hg) k

theorem addIn_fit (x y : Surd) (hx : x.Fit) (hy : y.Fit) : (addIn x y).Fit ∧ (addIn x y).roots ⊆ x.roots ∪ y.roots := by
  induction x, y using addIn_induct with
  | case1 x y => change (flat (x + y)).Fit ∧ (flat (x + y)).roots ⊆ _; exact ⟨Flat.fit_add hx hy, by simp [roots]⟩
  | case2 x c d s ih =>
    have i := ih hx hy.1
    rw [show addIn (flat x) (ext c d s) = ext (addIn (flat x) c) d s from rfl]
    refine ⟨⟨i.1, hy.2.1, hy.2.2.1, hy.2.2.2.1, fun g hg => ?_⟩, ?_⟩
    · rcases Finset.mem_union.1 hg with hg | hg
      · have := i.2 hg; simp only [roots, Finset.empty_union] at this
        exact hy.2.2.2.2 g (Finset.mem_union_left _ this)
      · exact hy.2.2.2.2 g (Finset.mem_union_right _ hg)
    · have := i.2; simp only [roots, Finset.empty_union] at this ⊢
      gcongr
  | case3 a b r y ih =>
    have i := ih hx.1 hy
    rw [show addIn (ext a b r) (flat y) = ext (addIn a (flat y)) b r from rfl]
    refine ⟨⟨i.1, hx.2.1, hx.2.2.1, hx.2.2.2.1, fun g hg => ?_⟩, ?_⟩
    · rcases Finset.mem_union.1 hg with hg | hg
      · have := i.2 hg; simp only [roots, Finset.union_empty] at this
        exact hx.2.2.2.2 g (Finset.mem_union_left _ this)
      · exact hx.2.2.2.2 g (Finset.mem_union_right _ hg)
    · have := i.2; simp only [roots, Finset.union_empty] at this ⊢
      gcongr
  | case4 a b r c d ih1 ih2 =>
    have i := ih1 hx.1 hy.1
    have j := ih2 hx.2.1 hy.2.1
    rw [addIn_ext, ite_eq_left rfl]
    refine ⟨fit_join i.1 j.1 hx.2.2.1 hx.2.2.2.1 fun g hg => ?_, (roots_join ..).trans fun g hg => ?_⟩
    · rcases Finset.mem_union.1 hg with hg | hg
      · rcases Finset.mem_union.1 (i.2 hg) with h | h
        · exact hx.2.2.2.2 g (Finset.mem_union_left _ h)
        · exact hy.2.2.2.2 g (Finset.mem_union_left _ h)
      · rcases Finset.mem_union.1 (j.2 hg) with h | h
        · exact hx.2.2.2.2 g (Finset.mem_union_right _ h)
        · exact hy.2.2.2.2 g (Finset.mem_union_right _ h)
    · have i2 := @i.2 g; have j2 := @j.2 g
      simp only [roots, Finset.mem_insert, Finset.mem_union] at hg i2 j2 ⊢
      rcases hg with h | (h | h) | h
      · exact .inl (.inl h)
      · rcases i2 h with h | h
        · exact .inl (.inr (.inl (.inl h)))
        · exact .inr (.inr (.inl (.inl h)))
      · rcases j2 h with h | h
        · exact .inl (.inr (.inl (.inr h)))
        · exact .inr (.inr (.inl (.inr h)))
      · exact .inl (.inr (.inr h))
  | case5 a b r c d s h1 h2 ih =>
    have i := ih hx hy.1
    rw [addIn_ext, ite_eq_right h1, ite_eq_left h2]
    refine ⟨⟨i.1, hy.2.1, hy.2.2.1, hy.2.2.2.1, fun g hg => ?_⟩, fun g hg => ?_⟩
    · rcases Finset.mem_union.1 hg with hg | hg
      · rcases Finset.mem_union.1 (i.2 hg) with h | h
        · exact before_ext hx h2 g h
        · exact hy.2.2.2.2 g (Finset.mem_union_left _ h)
      · exact hy.2.2.2.2 g (Finset.mem_union_right _ hg)
    · have i2 := @i.2 g
      simp only [roots, Finset.mem_insert, Finset.mem_union] at hg i2 ⊢; tauto
  | case6 a b r c d s h1 h2 ih =>
    have i := ih hx.1 hy
    rw [addIn_ext, ite_eq_right h1, ite_eq_right h2]
    refine ⟨⟨i.1, hx.2.1, hx.2.2.1, hx.2.2.2.1, fun g hg => ?_⟩, fun g hg => ?_⟩
    · rcases Finset.mem_union.1 hg with hg | hg
      · rcases Finset.mem_union.1 (i.2 hg) with h | h
        · exact hx.2.2.2.2 g (Finset.mem_union_left _ h)
        · exact before_ext hy (before_total h1 h2) g h
      · exact hx.2.2.2.2 g (Finset.mem_union_right _ hg)
    · have i2 := @i.2 g
      simp only [roots, Finset.mem_insert, Finset.mem_union] at hg i2 ⊢; tauto

theorem add_fit {x y : Surd} (hx : x.Fit) (hy : y.Fit) : (x + y).Fit ∧ (x + y).roots ⊆ x.roots ∪ y.roots := by
  change (add x y).Fit ∧ (add x y).roots ⊆ _
  cases x <;> cases y
  · exact ⟨Flat.fit_add hx hy, by simp [add, roots]⟩
  all_goals exact addIn_fit _ _ hx hy

theorem neg_fit {x : Surd} (hx : x.Fit) : (-x).Fit ∧ (-x).roots = x.roots := by
  change (neg x).Fit ∧ (neg x).roots = _
  induction x with
  | flat x => exact ⟨Flat.fit_neg hx, rfl⟩
  | ext a b r iha ihb _ =>
    have i := iha hx.1; have j := ihb hx.2.1
    exact ⟨⟨i.1, j.1, hx.2.2.1, hx.2.2.2.1, by rw [i.2, j.2]; exact hx.2.2.2.2⟩, by simp only [neg, roots, i.2, j.2]⟩

theorem sub_fit {x y : Surd} (hx : x.Fit) (hy : y.Fit) : (x - y).Fit ∧ (x - y).roots ⊆ x.roots ∪ y.roots := by
  have n := neg_fit hy
  have a := add_fit hx n.1
  rw [n.2] at a; exact a

/-! ### Products -/

/-- The roots left after one step are fewer. `√r` drops out, and no remaining root comes after it. -/
theorem card_below {U V : Finset Surd} {r : Surd} (n : ℕ) (hr : r ∈ U) (hV : V ⊆ U) (o : ∀ g ∈ V, before g r = true)
    (h : U.card ≤ n + 1) : V.card ≤ n := by
  have : V ⊂ U := ⟨hV, fun k => before_irrefl r (o r (k hr))⟩
  have := Finset.card_lt_card this
  omega

theorem mem_ext {a b r g : Surd} : g ∈ (ext a b r).roots ↔ g = r ∨ g ∈ a.roots ∨ g ∈ b.roots ∨ g ∈ r.roots := by
  simp only [roots, Finset.mem_insert, Finset.mem_union]; tauto

theorem mulIn_fit (n : ℕ) (x y : Surd) (hx : x.Fit) (hy : y.Fit) (h : (x.roots ∪ y.roots).card ≤ n) :
    (mulIn n x y).Fit ∧ (mulIn n x y).roots ⊆ x.roots ∪ y.roots := by
  induction n generalizing x y with
  | zero =>
    have e : x.roots ∪ y.roots = ∅ := Finset.card_eq_zero.1 (by omega)
    cases x with
    | flat x => cases y with
      | flat y => exact ⟨Flat.fit_mul hx hy, by simp [mulIn, roots]⟩
      | ext c d s => exact absurd (e ▸ Finset.mem_union_right _ (mem_ext.2 (.inl rfl))) (Finset.notMem_empty s)
    | ext a b r => exact absurd (e ▸ Finset.mem_union_left _ (mem_ext.2 (.inl rfl))) (Finset.notMem_empty r)
  | succ n ih =>
    -- When `√s` is the last root, each coefficient beside it is multiplied by the whole of the other factor.
    have last : ∀ {x c d s : Surd}, x.Fit → (ext c d s).Fit → (∀ g ∈ x.roots, before g s = true) →
        (x.roots ∪ (ext c d s).roots).card ≤ n + 1 → ∀ {l m : Surd},
        ((x.roots ∪ c.roots).card ≤ n → l.Fit ∧ l.roots ⊆ x.roots ∪ c.roots) →
        ((x.roots ∪ d.roots).card ≤ n → m.Fit ∧ m.roots ⊆ x.roots ∪ d.roots) →
        (join l m s).Fit ∧ (join l m s).roots ⊆ x.roots ∪ (ext c d s).roots := by
      intro x c d s hx hy o h l m hl hm
      have ms : s ∈ x.roots ∪ (ext c d s).roots := Finset.mem_union_right _ (mem_ext.2 (.inl rfl))
      have oc : ∀ g ∈ x.roots ∪ c.roots, before g s = true := fun g hg => (Finset.mem_union.1 hg).elim (o g)
        fun k => hy.2.2.2.2 g (Finset.mem_union_left _ k)
      have od : ∀ g ∈ x.roots ∪ d.roots, before g s = true := fun g hg => (Finset.mem_union.1 hg).elim (o g)
        fun k => hy.2.2.2.2 g (Finset.mem_union_right _ k)
      have uc : x.roots ∪ c.roots ⊆ x.roots ∪ (ext c d s).roots :=
        Finset.union_subset_union_right fun g k => mem_ext.2 (.inr (.inl k))
      have ud : x.roots ∪ d.roots ⊆ x.roots ∪ (ext c d s).roots :=
        Finset.union_subset_union_right fun g k => mem_ext.2 (.inr (.inr (.inl k)))
      have hl := hl (card_below n ms uc oc h)
      have hm := hm (card_below n ms ud od h)
      refine ⟨fit_join hl.1 hm.1 hy.2.2.1 hy.2.2.2.1 fun g hg => ?_, (roots_join ..).trans fun g hg => ?_⟩
      · rcases Finset.mem_union.1 hg with hg | hg
        · exact oc g (hl.2 hg)
        · exact od g (hm.2 hg)
      · rcases Finset.mem_insert.1 hg with rfl | hg
        · exact ms
        · rcases Finset.mem_union.1 hg with hg | hg
          · rcases Finset.mem_union.1 hg with hg | hg
            · exact uc (hl.2 hg)
            · exact ud (hm.2 hg)
          · exact Finset.mem_union_right _ (mem_ext.2 (.inr (.inr (.inr hg))))
    cases x with
    | flat x => cases y with
      | flat y => exact ⟨Flat.fit_mul hx hy, by simp [mulIn, roots]⟩
      | ext c d s =>
        rw [mulIn]
        exact last hx hy (by simp [roots]) h (ih _ _ hx hy.1) (ih _ _ hx hy.2.1)
    | ext a b r => cases y with
      | flat y =>
        rw [mulIn, Finset.union_comm]
        rw [Finset.union_comm] at h
        refine last (x := flat y) hy hx (by simp [roots]) h ?_ ?_
        · rw [Finset.union_comm]; exact ih _ _ hx.1 hy
        · rw [Finset.union_comm]; exact ih _ _ hx.2.1 hy
      | ext c d s =>
        rw [mulIn]
        split_ifs with e k
        · subst e
          have mr : r ∈ (ext a b r).roots ∪ (ext c d r).roots := Finset.mem_union_left _ (mem_ext.2 (.inl rfl))
          -- We collect everything in the coefficients of `√r`, and everything under it.
          have all : ∀ V : Finset Surd, V ⊆ a.roots ∪ b.roots ∪ (c.roots ∪ d.roots) ∪ r.roots →
              (∀ g ∈ V, before g r = true) ∧ V ⊆ (ext a b r).roots ∪ (ext c d r).roots := by
            intro V hV
            constructor
            · intro g hg
              rcases Finset.mem_union.1 (hV hg) with k | k
              · rcases Finset.mem_union.1 k with k | k
                · exact hx.2.2.2.2 g k
                · exact hy.2.2.2.2 g k
              · exact before_of_root k
            · refine hV.trans fun g hg => ?_
              simp only [Finset.mem_union, mem_ext] at hg ⊢
              rcases hg with ((k | k) | (k | k)) | k
              · exact .inl (.inr (.inl k))
              · exact .inl (.inr (.inr (.inl k)))
              · exact .inr (.inr (.inl k))
              · exact .inr (.inr (.inr (.inl k)))
              · exact .inl (.inr (.inr (.inr k)))
          have go : ∀ x y : Surd, x.Fit → y.Fit →
              x.roots ⊆ a.roots ∪ b.roots ∪ (c.roots ∪ d.roots) ∪ r.roots →
              y.roots ⊆ a.roots ∪ b.roots ∪ (c.roots ∪ d.roots) ∪ r.roots →
              (mulIn n x y).Fit ∧ (mulIn n x y).roots ⊆ a.roots ∪ b.roots ∪ (c.roots ∪ d.roots) ∪ r.roots := by
            intro x y hx hy ux uy
            have u := Finset.union_subset ux uy
            have i := ih x y hx hy (card_below n mr (all _ u).2 (all _ u).1 h)
            exact ⟨i.1, i.2.trans u⟩
          have ua : a.roots ⊆ a.roots ∪ b.roots ∪ (c.roots ∪ d.roots) ∪ r.roots := fun g k => by simp [k]
          have ub : b.roots ⊆ a.roots ∪ b.roots ∪ (c.roots ∪ d.roots) ∪ r.roots := fun g k => by simp [k]
          have uc : c.roots ⊆ a.roots ∪ b.roots ∪ (c.roots ∪ d.roots) ∪ r.roots := fun g k => by simp [k]
          have ud : d.roots ⊆ a.roots ∪ b.roots ∪ (c.roots ∪ d.roots) ∪ r.roots := fun g k => by simp [k]
          have ur : r.roots ⊆ a.roots ∪ b.roots ∪ (c.roots ∪ d.roots) ∪ r.roots := fun g k => by simp [k]
          have ac := go a c hx.1 hy.1 ua uc
          have bd := go b d hx.2.1 hy.2.1 ub ud
          have bdr := go _ r bd.1 hx.2.2.1 bd.2 ur
          have ad := go a d hx.1 hy.2.1 ua ud
          have bc := go b c hx.2.1 hy.1 ub uc
          have l : (add (mulIn n a c) (mulIn n (mulIn n b d) r)).Fit ∧ _ := add_fit ac.1 bdr.1
          have m : (add (mulIn n a d) (mulIn n b c)).Fit ∧ _ := add_fit ad.1 bc.1
          have lu := l.2.trans (Finset.union_subset ac.2 bdr.2)
          have mu := m.2.trans (Finset.union_subset ad.2 bc.2)
          have lm := Finset.union_subset lu mu
          refine ⟨fit_join l.1 m.1 hx.2.2.1 hx.2.2.2.1 (all _ lm).1, (roots_join ..).trans ?_⟩
          exact Finset.insert_subset mr (Finset.union_subset (all _ lm).2 (all _ ur).2)
        · exact last hx hy (before_ext hx k) h (ih _ _ hx hy.1) (ih _ _ hx hy.2.1)
        · rw [Finset.union_comm]
          rw [Finset.union_comm] at h
          refine last hy hx (before_ext hy (before_total e k)) h ?_ ?_
          · rw [Finset.union_comm]; exact ih _ _ hx.1 hy
          · rw [Finset.union_comm]; exact ih _ _ hx.2.1 hy

theorem mul_fit {x y : Surd} (hx : x.Fit) (hy : y.Fit) : (x * y).Fit ∧ (x * y).roots ⊆ x.roots ∪ y.roots := by
  change (mul x y).Fit ∧ (mul x y).roots ⊆ _
  rw [mul_eq]
  exact mulIn_fit _ x y hx hy ((Finset.card_union_le ..).trans (Nat.add_le_add (card_roots x) (card_roots y)))

/-! ### The sign at a given number of bits -/

theorem ends_spec (w x y z : ℤ) :
    ([w, x, y, z].foldl min w ≤ w ∧ [w, x, y, z].foldl min w ≤ x ∧ [w, x, y, z].foldl min w ≤ y ∧ [w, x, y, z].foldl min w ≤ z) ∧
    (w ≤ [w, x, y, z].foldl max w ∧ x ≤ [w, x, y, z].foldl max w ∧ y ≤ [w, x, y, z].foldl max w ∧ z ≤ [w, x, y, z].foldl max w) := by
  simp only [List.foldl_cons, List.foldl_nil]; omega

theorem between_spec (p : ℕ) {x : Surd} (h : x.Real) :
    ((x.between p).1 : ℝ) ≤ x.val * 2 ^ p ∧ x.val * 2 ^ p ≤ ((x.between p).2 : ℝ) := by
  induction x with
  | flat x =>
    simp only [between, val, Flat.val]
    suffices ∀ (l : List (ℕ × ℚ)) (lo hi : ℤ) (v : ℝ), (lo : ℝ) ≤ v → v ≤ hi →
        ((l.foldl (fun (z : ℤ × ℤ) (t : ℕ × ℚ) => let a : Int := Flat.about p t.1 t.2
          if t.2.num < 0 then (z.1 - a - 2, z.2 - a) else (z.1 + a, z.2 + a + 2)) (lo, hi)).1 : ℝ) ≤ v + termsVal l * 2 ^ p ∧
        v + termsVal l * 2 ^ p ≤ ((l.foldl (fun (z : ℤ × ℤ) (t : ℕ × ℚ) => let a : Int := Flat.about p t.1 t.2
          if t.2.num < 0 then (z.1 - a - 2, z.2 - a) else (z.1 + a, z.2 + a + 2)) (lo, hi)).2 : ℝ) by
      simpa using this x.terms 0 0 0 (by simp) (by simp)
    intro l
    induction l with
    | nil => intro lo hi v h1 h2; simpa using ⟨h1, h2⟩
    | cons t l ih =>
      intro lo hi v h1 h2
      have a := Flat.about_spec p t.1 t.2
      rw [zpow_natCast] at a
      rw [List.foldl_cons, termsVal_cons]
      dsimp only at ih ⊢
      split_ifs with c
      · have e : |(t.2 : ℝ)| = -t.2 := abs_of_neg (by exact_mod_cast Rat.num_neg.1 c)
        rw [e] at a
        have i := ih (lo - Flat.about p t.1 t.2 - 2) (hi - Flat.about p t.1 t.2) (v + t.2 * √(t.1 : ℝ) * 2 ^ p)
          (by push_cast; linarith [a.2]) (by push_cast; linarith [a.1])
        constructor
        · linarith [i.1]
        · linarith [i.2]
      · have e : |(t.2 : ℝ)| = t.2 := abs_of_nonneg (by exact_mod_cast Rat.num_nonneg.1 (not_lt.1 c))
        rw [e] at a
        have i := ih (lo + Flat.about p t.1 t.2) (hi + Flat.about p t.1 t.2 + 2) (v + t.2 * √(t.1 : ℝ) * 2 ^ p)
          (by push_cast; linarith [a.1]) (by push_cast; linarith [a.2])
        constructor
        · linarith [i.1]
        · linarith [i.2]
  | ext a b r iha ihb ihr =>
    have ha := iha h.1; have hb := ihb h.2.1; have hr := ihr h.2.2.1
    simp only [between, val]
    have P : (0 : ℝ) < 2 ^ p := by positivity
    -- The square root, scaled by `2 ^ p`, lies between the two integer square roots.
    have root : ((Flat.isqrt ((r.between p).1.toNat <<< p) : ℕ) : ℝ) ≤ √r.val * 2 ^ p ∧
        √r.val * 2 ^ p ≤ (Flat.isqrt ((r.between p).2.toNat <<< p) : ℕ) + 1 := by
      have sq : (√r.val * 2 ^ p) * (√r.val * 2 ^ p) = r.val * 2 ^ p * 2 ^ p := by
        have := Real.mul_self_sqrt h.2.2.2
        linear_combination (2 ^ p * 2 ^ p) * this
      have v0 : 0 ≤ r.val * 2 ^ p := mul_nonneg h.2.2.2 P.le
      have s0 : 0 ≤ √r.val * 2 ^ p := by positivity
      constructor
      · have i : ((Flat.isqrt ((r.between p).1.toNat <<< p) : ℕ) : ℝ) * (Flat.isqrt ((r.between p).1.toNat <<< p) : ℕ) ≤
            ((r.between p).1.toNat : ℝ) * 2 ^ p := by
          exact_mod_cast (Flat.isqrt_spec ((r.between p).1.toNat <<< p)).1.trans_eq (Nat.shiftLeft_eq ..)
        have t : ((r.between p).1.toNat : ℝ) ≤ r.val * 2 ^ p := by
          rcases le_total 0 (r.between p).1 with k | k
          · have : (((r.between p).1.toNat : ℤ) : ℝ) = (r.between p).1 := by rw [Int.toNat_of_nonneg k]
            rw [Int.cast_natCast] at this; rw [this]; exact hr.1
          · rw [Int.toNat_of_nonpos k]; simpa using v0
        by_contra n; push Not at n
        nlinarith [mul_le_mul_of_nonneg_right t P.le]
      · have i : ((r.between p).2.toNat : ℝ) * 2 ^ p < ((Flat.isqrt ((r.between p).2.toNat <<< p) : ℕ) + 1) *
            ((Flat.isqrt ((r.between p).2.toNat <<< p) : ℕ) + 1) := by
          exact_mod_cast (Nat.shiftLeft_eq ..).symm.trans_lt (Flat.isqrt_spec ((r.between p).2.toNat <<< p)).2
        have t : r.val * 2 ^ p ≤ ((r.between p).2.toNat : ℝ) :=
          hr.2.trans (by exact_mod_cast Int.self_le_toNat _)
        by_contra n; push Not at n
        have z : (0 : ℝ) ≤ (Flat.isqrt ((r.between p).2.toNat <<< p) : ℕ) := by positivity
        nlinarith [mul_le_mul_of_nonneg_right t P.le]
    generalize hu : (Flat.isqrt ((r.between p).1.toNat <<< p) : ℕ) = u at root
    generalize hv : (Flat.isqrt ((r.between p).2.toNat <<< p) : ℕ) = v at root
    generalize (b.between p).1 = c at hb
    generalize (b.between p).2 = d at hb
    generalize (a.between p).1 = e at ha
    generalize (a.between p).2 = f at ha
    -- A product of two numbers, each in an interval, lies between the least and greatest of the four endpoint
    -- products.
    have corner : ∀ (x y c d u v lo hi : ℝ), c ≤ x → x ≤ d → u ≤ y → y ≤ v → lo ≤ c * u → lo ≤ c * v → lo ≤ d * u →
        lo ≤ d * v → c * u ≤ hi → c * v ≤ hi → d * u ≤ hi → d * v ≤ hi → lo ≤ x * y ∧ x * y ≤ hi := by
      intro x y c d u v lo hi h1 h2 h3 h4 l1 l2 l3 l4 m1 m2 m3 m4
      constructor
      · rcases le_total 0 y with k | k
        · rcases le_total 0 c with j | j <;> nlinarith
        · rcases le_total 0 d with j | j <;> nlinarith
      · rcases le_total 0 y with k | k
        · rcases le_total 0 d with j | j <;> nlinarith
        · rcases le_total 0 c with j | j <;> nlinarith
    have en := ends_spec (c * (u : ℤ)) (c * ((v : ℤ) + 1)) (d * (u : ℤ)) (d * ((v : ℤ) + 1))
    generalize [c * (u : ℤ), c * ((v : ℤ) + 1), d * (u : ℤ), d * ((v : ℤ) + 1)].foldl min (c * (u : ℤ)) = m at en ⊢
    generalize [c * (u : ℤ), c * ((v : ℤ) + 1), d * (u : ℤ), d * ((v : ℤ) + 1)].foldl max (c * (u : ℤ)) = M at en ⊢
    have co := corner (b.val * 2 ^ p) (√r.val * 2 ^ p) c d u (v + 1) m M hb.1 hb.2 root.1 root.2
      (by exact_mod_cast en.1.1) (by exact_mod_cast en.1.2.1) (by exact_mod_cast en.1.2.2.1) (by exact_mod_cast en.1.2.2.2)
      (by exact_mod_cast en.2.1) (by exact_mod_cast en.2.2.1) (by exact_mod_cast en.2.2.2.1) (by exact_mod_cast en.2.2.2.2)
    have fl : ∀ k : ℤ, ((k.fdiv ((1 <<< p : ℕ) : ℤ) : ℤ) : ℝ) * 2 ^ p ≤ k := by
      intro k
      have o : ((1 <<< p : ℕ) : ℤ) = 2 ^ p := by rw [Nat.shiftLeft_eq]; push_cast; ring
      rw [o, Int.fdiv_eq_ediv_of_nonneg _ (by positivity)]
      exact_mod_cast Int.ediv_mul_le k (show (2 : ℤ) ^ p ≠ 0 by positivity)
    have lo := fl m
    have hi := fl (-M)
    push_cast at hi ⊢
    have w : b.val * √r.val * 2 ^ p * 2 ^ p = b.val * 2 ^ p * (√r.val * 2 ^ p) := by ring
    constructor
    · have : ((m.fdiv ((1 <<< p : ℕ) : ℤ) : ℤ) : ℝ) ≤ b.val * √r.val * (2 : ℝ) ^ p :=
        le_of_mul_le_mul_right (by rw [w]; exact lo.trans co.1) P
      push_cast at this
      linarith [ha.1]
    · have : b.val * √r.val * (2 : ℝ) ^ p ≤ -(((-M).fdiv ((1 <<< p : ℕ) : ℤ) : ℤ) : ℝ) :=
        le_of_mul_le_mul_right (by rw [w]; push_cast; linarith [co.2]) P
      push_cast at this
      linarith [ha.2]

/-- Whatever sign is determined with `p` bits is correct. -/
theorem signBy_spec (p : ℕ) {x : Surd} {s : ℤ} (hx : x.Real) (h : signBy p x = some s) :
    s = (SignType.sign x.val : ℤ) := by
  have b := between_spec p hx
  have P : (0 : ℝ) < 2 ^ p := by positivity
  unfold signBy at h
  dsimp only at h
  split_ifs at h with c d
  · obtain rfl := Option.some.inj h
    have c : (0 : ℝ) < (x.between p).1 := by exact_mod_cast c
    rw [sign_pos (pos_of_mul_pos_left (c.trans_le b.1) P.le)]; rfl
  · obtain rfl := Option.some.inj h
    have d : ((x.between p).2 : ℝ) < 0 := by exact_mod_cast d
    rw [sign_neg (neg_of_mul_neg_left (b.2.trans_lt d) P.le)]; rfl

/-! ### The sign -/

theorem norm_fit {a b r : Surd} (h : (ext a b r).Fit) :
    (a * a - b * b * r).Fit ∧ (a * a - b * b * r).val = a.val * a.val - √r.val * √r.val * b.val * b.val ∧
      (a * a - b * b * r).roots ⊆ a.roots ∪ b.roots ∪ r.roots := by
  have aa := mul_fit h.1 h.1
  have bb := mul_fit h.2.1 h.2.1
  have bbr := mul_fit bb.1 h.2.2.1
  have n := sub_fit aa.1 bbr.1
  refine ⟨n.1, ?_, n.2.trans fun g hg => ?_⟩
  · rw [val_sub, val_mul h.1.real h.1.real, val_mul bb.1.real h.2.2.1.real, val_mul h.2.1.real h.2.1.real,
      Real.mul_self_sqrt h.2.2.2.1.le]; ring
  · simp only [Finset.mem_union]
    rcases Finset.mem_union.1 hg with k | k
    · have := aa.2 k; simp at this; exact .inl (.inl this)
    · rcases Finset.mem_union.1 (bbr.2 k) with k | k
      · have := bb.2 k; simp at this; exact .inl (.inr this)
      · exact .inr k

theorem signIn_spec (n : ℕ) {x : Surd} (hx : x.Fit) (h : x.roots.card ≤ n) :
    signIn n x = (SignType.sign x.val : ℤ) := by
  induction n generalizing x with
  | zero => cases x with
    | flat x => exact Flat.sign_spec hx
    | ext a b r => simp [roots] at h
  | succ n ih => cases x with
    | flat x => exact Flat.sign_spec hx
    | ext a b r =>
      have mr : r ∈ (ext a b r).roots := mem_ext.2 (.inl rfl)
      have o : ∀ g ∈ a.roots ∪ b.roots ∪ r.roots, before g r = true := fun g hg =>
        (Finset.mem_union.1 hg).elim (hx.2.2.2.2 g) before_of_root
      have below : ∀ V : Finset Surd, V ⊆ a.roots ∪ b.roots ∪ r.roots → V.card ≤ n := fun V hV =>
        card_below n mr (hV.trans (Finset.subset_insert _ _)) (fun g hg => o g (hV hg)) h
      have nf := norm_fit hx
      rw [signIn]
      cases e : signBy 64 (ext a b r) with
      | some s => simpa using signBy_spec 64 hx.real e
      | none => cases e2 : signBy 256 (ext a b r) with
        | some s => simpa using signBy_spec 256 hx.real e2
        | none =>
          simp only [Option.orElse_none, Option.getD_none]
          rw [ih hx.1 (below _ fun g k => by simp [k]), ih hx.2.1 (below _ fun g k => by simp [k]),
            ih nf.1 (below _ nf.2.2), nf.2.1]
          exact (Flat.sign_two _ _ _ (Real.sqrt_pos.2 hx.2.2.2.1)).symm

/-- The sign test is correct, however deeply the square roots are nested. -/
theorem sign_spec {x : Surd} (h : x.Fit) : sign x = (SignType.sign x.val : ℤ) := signIn_spec _ h (card_roots x)

/-- The sign of a well-formed number is `-1`, `0` or `1` as its value is below, at or above zero. -/
theorem sign_cases {x : Surd} (h : x.Fit) :
    (x.sign = -1 ∧ x.val < 0) ∨ (x.sign = 0 ∧ x.val = 0) ∨ (x.sign = 1 ∧ 0 < x.val) := by
  simpa only [sign_spec h, and_comm] using sign_cast_cases x.val

theorem sign_pos_iff {x : Surd} (h : x.Fit) : 0 < x.sign ↔ 0 < x.val := by rw [sign_spec h, sign_cast_pos_iff]

theorem sign_neg_iff {x : Surd} (h : x.Fit) : x.sign < 0 ↔ x.val < 0 := by rw [sign_spec h, sign_cast_neg_iff]

theorem sign_nonneg_iff {x : Surd} (h : x.Fit) : 0 ≤ x.sign ↔ 0 ≤ x.val := by rw [sign_spec h, sign_cast_nonneg_iff]

theorem sign_nonpos_iff {x : Surd} (h : x.Fit) : x.sign ≤ 0 ↔ x.val ≤ 0 := by rw [sign_spec h, sign_cast_nonpos_iff]

theorem sign_eq_zero {x : Surd} (h : x.Fit) : sign x = 0 ↔ x.val = 0 := by rw [sign_spec h, sign_cast_eq_zero_iff]

theorem isZero_spec {x : Surd} (h : x.Fit) : isZero x = true ↔ x.val = 0 := by
  cases x with
  | flat x => exact Flat.isZero_spec h
  | ext a b r => rw [isZero, beq_iff_eq]; exact sign_eq_zero h; simp

theorem lt_spec {x y : Surd} (hx : x.Fit) (hy : y.Fit) : lt x y = true ↔ x.val < y.val := by
  unfold lt
  rw [decide_eq_true_iff, sign_neg_iff (sub_fit hx hy).1, val_sub, sub_neg]

theorem le_spec {x y : Surd} (hx : x.Fit) (hy : y.Fit) : le x y = true ↔ x.val ≤ y.val := by
  unfold le
  rw [decide_eq_true_iff, sign_nonpos_iff (sub_fit hx hy).1, val_sub, sub_nonpos]

/-- Two numbers compare equal exactly when they are equal. -/
theorem beq_spec {x y : Surd} (hx : x.Fit) (hy : y.Fit) : (x == y) = true ↔ x.val = y.val := by
  have flat_beq : ∀ a b : Flat, a.Fit → b.Fit → ((a == b) = true ↔ a.val = b.val) := by
    intro a b ha hb
    change (a.terms == b.terms || (a - b).isZero) = true ↔ _
    rw [Bool.or_eq_true, beq_iff_eq, Flat.isZero_spec (Flat.fit_sub ha hb), Flat.val_sub, sub_eq_zero]
    exact ⟨fun h => h.elim (fun h => by simp [Flat.val, h]) id, .inr⟩
  have deep : ((decide (x = y) || (x - y).isZero) = true ↔ x.val = y.val) := by
    rw [Bool.or_eq_true, decide_eq_true_iff, isZero_spec (sub_fit hx hy).1, val_sub, sub_eq_zero]
    exact ⟨fun h => h.elim (fun h => by rw [h]) id, .inr⟩
  cases x <;> cases y
  · exact flat_beq _ _ hx hy
  all_goals exact deep

/-! ### The reciprocal -/

theorem fit_ofRat (q : ℚ) : (ofRat q).Fit := Flat.fit_ofRat q

theorem invIn_spec (n : ℕ) {x : Surd} (hx : x.Fit) (h : x.roots.card ≤ n) :
    (invIn n x).Fit ∧ (invIn n x).val = x.val⁻¹ ∧ (invIn n x).roots ⊆ x.roots := by
  induction n generalizing x with
  | zero => cases x with
    | flat x => exact ⟨Flat.fit_inv hx, Flat.inv_spec hx, by simp [invIn, roots]⟩
    | ext a b r => simp [roots] at h
  | succ n ih => cases x with
    | flat x => exact ⟨Flat.fit_inv hx, Flat.inv_spec hx, by simp [invIn, roots]⟩
    | ext a b r =>
      have mr : r ∈ (ext a b r).roots := mem_ext.2 (.inl rfl)
      have o : ∀ g ∈ a.roots ∪ b.roots ∪ r.roots, before g r = true := fun g hg =>
        (Finset.mem_union.1 hg).elim (hx.2.2.2.2 g) before_of_root
      have below : ∀ V : Finset Surd, V ⊆ a.roots ∪ b.roots ∪ r.roots → V.card ≤ n := fun V hV =>
        card_below n mr (hV.trans (Finset.subset_insert _ _)) (fun g hg => o g (hV hg)) h
      have nf := norm_fit hx
      have s0 := Real.sqrt_pos.2 hx.2.2.2.1
      have f : (a.val - b.val * √r.val) * (ext a b r).val = (a * a - b * b * r).val := by
        rw [nf.2.1]; simp only [val]; ring
      rw [invIn]
      split_ifs with n0 x0
      · rw [sign_eq_zero hx] at x0
        refine ⟨fit_ofRat _, ?_, by simp [ofRat, roots, OfNat.ofNat]⟩
        rw [x0, inv_zero]; exact (val_ofRat _).trans (by simp)
      · rw [sign_eq_zero hx] at x0
        rw [isZero_spec nf.1, ← f] at n0
        have e : a.val = b.val * √r.val := by
          rcases mul_eq_zero.1 n0 with h | h
          · linarith
          · exact absurd h x0
        have d := add_fit hx.1 hx.1
        have da : (a + a).roots ⊆ a.roots := d.2.trans (by simp)
        have i := ih d.1 (below _ (da.trans fun g k => by simp [k]))
        refine ⟨i.1, ?_, i.2.2.trans (da.trans fun g k => mem_ext.2 (.inr (.inl k)))⟩
        rw [i.2.1, val_add]; simp only [val]; rw [← e]
      · rw [isZero_spec nf.1, ← f] at n0
        have i := ih nf.1 (below _ nf.2.2)
        have nb := neg_fit hx.2.1
        have c : (ext a (-b) r).Fit := ⟨hx.1, nb.1, hx.2.2.1, hx.2.2.2.1, by rw [nb.2]; exact hx.2.2.2.2⟩
        have cr : (ext a (-b) r).roots = (ext a b r).roots := by simp only [roots, nb.2]
        have m := mul_fit c i.1
        refine ⟨m.1, ?_, m.2.trans (Finset.union_subset cr.subset
          ((i.2.2.trans nf.2.2).trans (Finset.subset_insert _ _)))⟩
        rw [val_mul c.real i.1.real, i.2.1, ← f]
        have x0 := right_ne_zero_of_mul n0
        have l0 := left_ne_zero_of_mul n0
        have cv : (ext a (-b) r).val = a.val - b.val * √r.val := by simp only [val, val_neg]; ring
        rw [cv]; field_simp

/-- The reciprocal of a number is the reciprocal of the real it denotes, and it is zero for zero. -/
theorem inv_spec {x : Surd} (h : x.Fit) : x.inv.Fit ∧ x.inv.val = x.val⁻¹ :=
  let i := invIn_spec _ h (card_roots x); ⟨i.1, i.2.1⟩

theorem div_spec {x y : Surd} (hx : x.Fit) (hy : y.Fit) : (x / y).Fit ∧ (x / y).val = x.val / y.val := by
  have i := inv_spec hy
  change (x * y.inv).Fit ∧ (x * y.inv).val = _
  exact ⟨(mul_fit hx i.1).1, by rw [val_mul hx.real i.1.real, i.2, div_eq_mul_inv]⟩

theorem abs_spec {x : Surd} (hx : x.Fit) : x.abs.Fit ∧ x.abs.val = |x.val| := by
  unfold abs
  split_ifs with h <;> rw [sign_neg_iff hx] at h
  · exact ⟨(neg_fit hx).1, by rw [val_neg, abs_of_neg h]⟩
  · exact ⟨hx, (abs_of_nonneg (not_lt.1 h)).symm⟩

/-! ### Square roots -/

theorem sqrtRat_spec {q : ℚ} {y : Flat} (h : Flat.sqrtRat? q = some y) : y.Fit ∧ y.val = √(q : ℝ) ∧ 0 ≤ q := by
  unfold Flat.sqrtRat? at h
  split_ifs at h with h0 h1
  · obtain rfl := Option.some.inj h
    exact ⟨fun t m => by simp at m, by simp [h1, Flat.val], h1.ge⟩
  · have q0 : 0 < q := lt_of_le_of_ne (not_lt.1 h0) (Ne.symm h1)
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists, Option.pure_def, Option.some.injEq] at h
    obtain ⟨s, m, hn, t, k, hd, rfl⟩ := h
    have en := rootParts_spec hn
    have ed := rootParts_spec hd
    have n0 : q.num.toNat ≠ 0 := by have := Rat.num_pos.2 q0; omega
    have d0 := q.den_ne_zero
    have m0 : m ≠ 0 := by rintro rfl; simp at en; omega
    have k0 : k ≠ 0 := by rintro rfl; simp at ed; omega
    have t0 : t ≠ 0 := by rintro rfl; simp at ed; omega
    refine ⟨fun u hu => by rw [List.mem_singleton.1 hu]; exact mul_ne_zero m0 k0, ?_, q0.le⟩
    have qe : (q : ℝ) = (s ^ 2 * m : ℝ) / (t ^ 2 * k) := by
      have a : ((q.num.toNat : ℕ) : ℝ) = s ^ 2 * m := by exact_mod_cast en.symm
      have b : ((q.den : ℕ) : ℝ) = t ^ 2 * k := by exact_mod_cast ed.symm
      have c : ((q.num.toNat : ℕ) : ℝ) = q.num := by
        exact_mod_cast congrArg (fun z : ℤ => (z : ℝ)) (Int.toNat_of_nonneg (Rat.num_pos.2 q0).le)
      rw [← a, ← b, c]; exact_mod_cast (Rat.num_div_den q).symm
    have kp : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero k0
    have tp : (0 : ℝ) < t := by exact_mod_cast Nat.pos_of_ne_zero t0
    symm
    rw [Real.sqrt_eq_iff_mul_self_eq (by rw [qe]; positivity) (by
      simp only [Flat.val, termsVal_cons, termsVal_nil, add_zero, Rat.mkRat_eq_div]; push_cast; positivity)]
    have w : √((m : ℝ) * k) * √((m : ℝ) * k) = m * k := Real.mul_self_sqrt (by positivity)
    simp only [Flat.val, termsVal_cons, termsVal_nil, add_zero, Rat.mkRat_eq_div]
    push_cast
    rw [qe]
    field_simp
    nlinarith [w]

theorem flat_rat_spec {x : Flat} {q : ℚ} (h : x.rat? = some q) : x.val = q := by
  unfold Flat.rat? at h
  split at h
  · rename_i e; obtain rfl := Option.some.inj h; simp [Flat.val, e]
  · rename_i p e; obtain rfl := Option.some.inj h; simp [Flat.val, e]
  · simp at h

theorem sqrt_of_sq {x y : ℝ} (h0 : 0 ≤ y) (h : y * y = x) : y = √x ∧ 0 ≤ x :=
  ⟨by rw [← h, Real.sqrt_mul_self h0], by rw [← h]; exact mul_self_nonneg y⟩

theorem flat_sqrt_spec {x y : Flat} (h : Flat.sqrt? x = some y) : y.Fit ∧ y.val = √x.val ∧ 0 ≤ x.val := by
  unfold Flat.sqrt? at h
  split at h
  · rename_i q e
    have s := sqrtRat_spec h
    rw [flat_rat_spec e]
    exact ⟨s.1, s.2.1, by exact_mod_cast s.2.2⟩
  · split_ifs at h
    split at h
    · rename_i a d b e
      dsimp only at h
      split_ifs at h with c bn
      all_goals
        simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
        obtain ⟨r', hr, r, er, s, hs, t, ht, rfl⟩ := h
        have R := sqrtRat_spec hr
        have S := sqrtRat_spec hs
        have T := sqrtRat_spec ht
        have rv : (r : ℝ) = √((a * a - b * b * d : ℚ) : ℝ) := by rw [← flat_rat_spec er]; exact R.2.1
        have r0 : (0 : ℝ) ≤ r := rv ▸ Real.sqrt_nonneg _
        have rr : (r : ℝ) * r = a * a - b * b * d := by
          rw [rv, Real.mul_self_sqrt (by exact_mod_cast R.2.2)]; push_cast; ring
        have sp : (0 : ℝ) ≤ (a + r) / 2 := by exact_mod_cast S.2.2
        have tp : (0 : ℝ) ≤ (a - r) / 2 := by exact_mod_cast T.2.2
        have sv : s.val = √((a + r : ℝ) / 2) := by rw [S.2.1]; push_cast; rfl
        have tv : t.val = √((a - r : ℝ) / 2) := by rw [T.2.1]; push_cast; rfl
        have ss : s.val * s.val = (a + r) / 2 := by rw [sv, Real.mul_self_sqrt sp]
        have tt : t.val * t.val = (a - r) / 2 := by rw [tv, Real.mul_self_sqrt tp]
        have s0 : 0 ≤ s.val := sv ▸ Real.sqrt_nonneg _
        have t0 : 0 ≤ t.val := tv ▸ Real.sqrt_nonneg _
        have xv : x.val = a + b * √(d : ℝ) := by simp [Flat.val, e]
        have d0 := Real.sqrt_nonneg (d : ℝ)
        have dd := Real.mul_self_sqrt (Nat.cast_nonneg d : (0 : ℝ) ≤ d)
        -- `2 s t` is `|b| √d`.
        have st : 2 * (s.val * t.val) = |(b : ℝ)| * √(d : ℝ) := by
          refine (mul_self_inj (by positivity) (by positivity)).1 ?_
          have bb := abs_mul_abs_self (b : ℝ)
          linear_combination 4 * (t.val * t.val) * ss + 2 * (a + r) * tt - rr - (√(d : ℝ) * √(d : ℝ)) * bb - (b : ℝ) * b * dd
      · refine ⟨Flat.fit_sub S.1 T.1, ?_⟩
        have : |(b : ℝ)| = -b := abs_of_neg (by exact_mod_cast bn)
        rw [this] at st
        rw [Flat.val_sub, xv]
        refine sqrt_of_sq ?_ (by linear_combination ss + tt - st)
        rw [sv, tv, sub_nonneg]; exact Real.sqrt_le_sqrt (by linarith)
      · refine ⟨Flat.fit_add S.1 T.1, ?_⟩
        have : |(b : ℝ)| = b := abs_of_nonneg (by exact_mod_cast not_lt.1 bn)
        rw [this] at st
        rw [Flat.val_add, xv]
        exact sqrt_of_sq (by positivity) (by linear_combination ss + tt + st)
    · simp at h

theorem rat_spec {x : Surd} {q : ℚ} (h : x.rat? = some q) : x.val = q := by
  cases x with
  | flat x => exact flat_rat_spec h
  | ext => simp [rat?] at h

theorem rat?_ofRat (q : ℚ) : (Surd.ofRat q).rat? = some q := by
  change (Flat.ofRat q).rat? = _
  by_cases h : q = 0 <;> simp [Flat.ofRat, Flat.rat?, h]

theorem rat?_neg_ofRat (q : ℚ) : (-Surd.ofRat q).rat? = some (-q) := by
  change (Flat.neg (Flat.ofRat q)).rat? = _
  by_cases h : q = 0 <;> simp [Flat.ofRat, Flat.neg, Flat.rat?, h]

theorem last_spec {x a b r : Surd} (hx : x.Fit) (h : x.last? = some (a, b, r)) :
    a.Fit ∧ b.Fit ∧ r.Fit ∧ 0 < r.val ∧ x.val = a.val + b.val * √r.val := by
  cases x with
  | flat x =>
    simp only [last?, Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨p, hp, rfl, rfl, rfl⟩ := h
    obtain ⟨S, hS, -⟩ := Flat.over_of_fit hx
    have s := Flat.prime_some hS hp
    have c := Flat.part_spec hS s.2.2
    refine ⟨Flat.fit_iff.2 ⟨_, c.2.1⟩, Flat.fit_iff.2 ⟨_, c.2.2⟩, fit_ofRat _, ?_, ?_⟩
    · rw [val_ofRat]; have := s.1; push_cast; positivity
    · rw [val_ofRat]; push_cast; exact c.1
  | ext c d s =>
    simp only [last?, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1, rfl⟩

theorem sqrtRat_spec' {q : ℚ} {y : Surd} (h : sqrtRat? q = some y) : y.Fit ∧ y.val = √(q : ℝ) ∧ 0 ≤ q := by
  obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.1 h
  exact sqrtRat_spec hz

theorem val_one : (1 : Surd).val = 1 := (val_ofRat _).trans (by simp)
theorem val_nil : (0 : Surd).val = 0 := (val_ofRat _).trans (by simp)

theorem rootIn_spec (n : ℕ) {x y : Surd} (hx : x.Fit) (h : rootIn n x = some y) : y.Fit ∧ y.val = √x.val ∧ 0 ≤ x.val := by
  have whole : ∀ {q : ℚ}, x.rat? = some q → sqrtRat? q = some y → y.Fit ∧ y.val = √x.val ∧ 0 ≤ x.val := by
    intro q e h
    have s := sqrtRat_spec' h
    rw [rat_spec e]; exact ⟨s.1, s.2.1, by exact_mod_cast s.2.2⟩
  induction n generalizing x y with
  | zero =>
    rw [rootIn] at h
    obtain ⟨q, e, h⟩ := Option.bind_eq_some_iff.1 h
    exact whole e h
  | succ n ih =>
    have ih : ∀ {x y : Surd}, x.Fit → rootIn n x = some y → y.Fit ∧ y.val = √x.val ∧ 0 ≤ x.val := by
      intro x y hx h
      refine ih hx h fun e h => ?_
      have s := sqrtRat_spec' h
      rw [rat_spec e]; exact ⟨s.1, s.2.1, by exact_mod_cast s.2.2⟩
    rw [rootIn] at h
    cases e1 : x.rat? with
    | some q => rw [e1] at h; exact whole e1 h
    | none =>
    rw [e1] at h
    cases e2 : x.last? with
    | none => rw [e2] at h; simp at h
    | some z =>
      obtain ⟨a, b, r⟩ := z
      rw [e2] at h
      have l := last_spec hx e2
      dsimp only at h
      split_ifs at h with neg
      · simp at h
      obtain ⟨m, hm, h⟩ := Option.bind_eq_some_iff.1 h
      have N := sub_fit (mul_fit l.1 l.1).1 (mul_fit (mul_fit l.2.1 l.2.1).1 l.2.2.1).1
      have M := ih N.1 hm
      have nv : (a * a - b * b * r).val = a.val * a.val - b.val * b.val * r.val := by
        rw [val_sub, val_mul l.1.real l.1.real, val_mul (mul_fit l.2.1 l.2.1).1.real l.2.2.1.real, val_mul l.2.1.real l.2.1.real]
      have mm : m.val * m.val = a.val * a.val - b.val * b.val * r.val := by
        rw [M.2.1, Real.mul_self_sqrt M.2.2, nv]
      have hf : (ofRat (1 / 2)).val = 1 / 2 := by rw [val_ofRat]; norm_num
      obtain ⟨t, tm, ht⟩ := List.exists_of_findSome?_eq_some h
      have T : t.Fit ∧ ∃ e : ℝ, e * e = m.val * m.val ∧ t.val = (a.val + e) / 2 := by
        have p := mul_fit (add_fit l.1 M.1).1 (fit_ofRat (1 / 2))
        have q := mul_fit (sub_fit l.1 M.1).1 (fit_ofRat (1 / 2))
        rcases List.mem_cons.1 tm with rfl | tm
        · exact ⟨p.1, m.val, rfl, by rw [val_mul (add_fit l.1 M.1).1.real (fit_ofRat _).real, val_add, hf]; ring⟩
        · rw [List.mem_singleton.1 tm]
          exact ⟨q.1, -m.val, by ring, by rw [val_mul (sub_fit l.1 M.1).1.real (fit_ofRat _).real, val_sub, hf]; ring⟩
      split_ifs at ht with tn
      obtain ⟨s, hs, ht⟩ := Option.bind_eq_some_iff.1 ht
      obtain ⟨w, hw, ht⟩ := Option.bind_eq_some_iff.1 ht
      obtain rfl := Option.some.inj ht
      have tp : 0 < t.val := by rwa [sign_nonpos_iff T.1, not_le] at tn
      have S := ih T.1 hs
      have W : w.Fit ∧ w.val = √r.val := by
        unfold bare at hw
        split at hw
        · rename_i p e; have q := sqrtRat_spec' hw; rw [rat_spec e]; exact ⟨q.1, q.2.1⟩
        · split_ifs at hw
          obtain rfl := Option.some.inj hw
          refine ⟨⟨fit_ofRat _, fit_ofRat _, l.2.2.1, l.2.2.2.1, by simp [roots, ofRat, OfNat.ofNat]⟩, ?_⟩
          simp only [val]; rw [val_one, val_nil]; ring
      have b2 := mul_fit l.2.1 (fit_ofRat (1 / 2))
      have q := div_spec b2.1 S.1
      have qw := mul_fit q.1 W.1
      have all := add_fit S.1 qw.1
      have A := abs_spec all.1
      have s0 : 0 < s.val := by rw [S.2.1]; exact Real.sqrt_pos.2 tp
      have ss : s.val * s.val = t.val := by rw [S.2.1, Real.mul_self_sqrt tp.le]
      have v : (s + b * ofRat (1 / 2) / s * w).val = s.val + b.val / 2 / s.val * √r.val := by
        rw [val_add, val_mul q.1.real W.1.real, q.2, val_mul l.2.1.real (fit_ofRat _).real, hf, W.2]; ring
      refine ⟨A.1, sqrt_of_sq (by rw [A.2]; exact abs_nonneg _) ?_⟩
      rw [A.2, abs_mul_abs_self, v, l.2.2.2.2]
      obtain ⟨e, ee, te⟩ := T.2
      have rr := Real.mul_self_sqrt l.2.2.2.1.le
      have sn := s0.ne'
      have key : b.val * b.val * r.val = 4 * t.val * (t.val - e) := by rw [te]; linear_combination mm + ee
      have g : (s.val + b.val / 2 / s.val * √r.val) * (s.val + b.val / 2 / s.val * √r.val) =
          s.val * s.val + b.val * √r.val + b.val * b.val * (√r.val * √r.val) / (4 * (s.val * s.val)) := by field_simp; ring
      rw [g, rr, ss, key]
      field_simp
      rw [te]; ring

/-- A square root that the kernel finds is the true square root, and it is of a nonnegative number. -/
theorem sqrt_spec {x y : Surd} (hx : x.Fit) (h : x.sqrt? = some y) : y.Fit ∧ y.val = √x.val ∧ 0 ≤ x.val := by
  cases x with
  | flat x =>
    simp only [sqrt?] at h
    cases e : x.sqrt? with
    | some z => rw [e] at h; obtain rfl : flat z = y := by simpa using h
                exact flat_sqrt_spec e
    | none =>
      rw [e] at h
      simp only [Option.map_none, Option.orElse_none] at h
      split_ifs at h
      exact rootIn_spec _ hx h
  | ext a b r =>
    simp only [sqrt?] at h
    split at h
    · rename_i e
      obtain rfl := Option.some.inj h
      rw [sign_eq_zero hx] at e
      rw [e, val_nil]; exact ⟨fit_ofRat _, by simp, le_rfl⟩
    · exact rootIn_spec _ hx h
    · simp at h

/-! ### Introducing a new square root -/

theorem gcd_mkRat_zero {p q : ℚ} (h : mkRat (p.num.natAbs.gcd q.num.natAbs) (p.den.lcm q.den) = 0) : p = 0 ∧ q = 0 := by
  rw [Rat.mkRat_eq_zero (Nat.lcm_ne_zero p.den_ne_zero q.den_ne_zero)] at h
  have g : p.num.natAbs.gcd q.num.natAbs = 0 := by exact_mod_cast h
  rw [Nat.gcd_eq_zero_iff, Int.natAbs_eq_zero, Int.natAbs_eq_zero, Rat.num_eq_zero, Rat.num_eq_zero] at g
  exact g

/-- A number has nothing to factor out only if it is zero. -/
theorem content_spec {x : Surd} (h : x.content = 0) : x.val = 0 := by
  induction x with
  | flat x =>
    simp only [content] at h
    have key : ∀ (l : List (ℕ × ℚ)) (c : ℚ),
        l.foldl (fun c t => mkRat (c.num.natAbs.gcd t.2.num.natAbs) (c.den.lcm t.2.den)) c = 0 → c = 0 ∧ termsVal l = 0 := by
      intro l
      induction l with
      | nil => intro c h; exact ⟨h, by simp⟩
      | cons t l ih =>
        intro c h
        have i := ih _ h
        have g := gcd_mkRat_zero i.1
        exact ⟨g.1, by rw [termsVal_cons, i.2, g.2]; simp⟩
    exact (key _ _ h).2
  | ext a b r iha ihb _ =>
    simp only [content] at h
    have g := gcd_mkRat_zero h
    simp only [val]; rw [iha g.1, ihb g.2]; ring

/-- Where there is no other way to write a square root, it is kept as a new root. It is still the square root of the
real. -/
theorem root_spec {x y : Surd} (hx : x.Fit) (h : x.root? = some y) : y.Fit ∧ y.val = √x.val ∧ 0 ≤ x.val := by
  unfold root? at h
  cases e : x.sqrt? with
  | some z => rw [e] at h; obtain rfl : z = y := by simpa using h
              exact sqrt_spec hx e
  | none =>
    rw [e, Option.orElse_none] at h
    split at h
    · rename_i e0
      obtain rfl := Option.some.inj h
      rw [sign_eq_zero hx] at e0
      rw [e0, val_nil]; exact ⟨fit_ofRat _, by simp, le_rfl⟩
    · rename_i e1
      rw [sign_spec hx, sign_cast_eq_one_iff] at e1
      obtain ⟨c, hc, h⟩ := Option.bind_eq_some_iff.1 h
      obtain rfl := Option.some.inj h
      have C := sqrtRat_spec' hc
      have c0 : x.content ≠ 0 := fun k => e1.ne' (content_spec k)
      have cp : (0 : ℝ) < x.content := by exact_mod_cast lt_of_le_of_ne C.2.2 (Ne.symm c0)
      have m := mul_fit hx (fit_ofRat x.content⁻¹)
      have mv : (x * ofRat x.content⁻¹).val = x.val * (x.content : ℝ)⁻¹ := by
        rw [val_mul hx.real (fit_ofRat _).real, val_ofRat]; push_cast; rfl
      have flat : c.roots = ∅ := by
        obtain ⟨w, -, rfl⟩ := Option.map_eq_some_iff.1 hc; rfl
      refine ⟨⟨fit_ofRat _, C.1, m.1, by rw [mv]; positivity, ?_⟩, ?_, e1.le⟩
      · rw [flat]; simp [roots, OfNat.ofNat, ofRat]
      · simp only [val]
        rw [val_nil, C.2.1, mv, zero_add, ← Real.sqrt_mul cp.le]
        congr 1; field_simp
    · simp at h

end LeanKernel.Surd
