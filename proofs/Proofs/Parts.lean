import Proofs.Specs

/-!
# The convex parts of an outline

The kernel splits an outline into parts before it extrudes or revolves it (`Solid.convexParts`). In this file we
prove what the boxes of those constructors need of a part: it passes the kernel's test that each of its points is on
the left of each of its sides, or on it, and its numbers are fit. That the parts fill the outline is proved in
`Proofs/OutlineParts.lean`. A part that encloses some area, as the kernel's check of its cut asks (`Solid.cutWhole`), has three points
that are not on one line (`exists_left_ne_zero_of_twiceArea`).

We also prove the fact of plane geometry that gives a part its box. Let each point of an outline be on the left of
each side, or on it, and let three points of it not be on one line. Then a point on the left of each side, or on it,
is in each half-plane that holds the outline. Without the three points the statement is false: an outline on one line
has a whole line on the left of each side, or on it.

## Main definitions

* `LeanKernel.cross2`: twice the signed area of a triangle in the plane.
* `LeanKernel.Solid.Turns`: the kernel's test of a convex part.
* `LeanKernel.Solid.Kept`: a set of points that the kernel's cuts stay in.

## Main statements

* `LeanKernel.convex_below`: the fact of plane geometry.
* `LeanKernel.cutIn_spec`: the two outlines of a cut have their points in each set that the cuts stay in.
* `LeanKernel.convexParts_spec`: each part passes the test and has its points in such a set.
* `LeanKernel.part_below`, `LeanKernel.part_in_box`: the fact of plane geometry for a part of the kernel.
* `LeanKernel.exists_left_ne_zero_of_twiceArea`: an outline that encloses some area has three points that are not on
  one line.
* `LeanKernel.mem_of_mem_tidied`: the outline that the kernel reads has only points of the outline given.

## Tags

convex polygon, supporting line, polygon decomposition
-/

namespace LeanKernel

/-! ### Sides of an outline that turns one way -/

/-- `cross2 a b c` is twice the signed area of the triangle `a b c`: it is positive where `c` is on the left of the line
from `a` to `b`. -/
def cross2 (a b c : ℝ × ℝ) : ℝ := (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)

/-- Three points on one line through two different points span no area. -/
theorem cross2_eq_zero_of_line {a b c₁ c₂ c₃ : ℝ × ℝ} (ne : a ≠ b) (h₁ : cross2 a b c₁ = 0) (h₂ : cross2 a b c₂ = 0)
    (h₃ : cross2 a b c₃ = 0) : cross2 c₁ c₂ c₃ = 0 := by
  simp only [cross2] at *
  have e₁ : (b.1 - a.1) * ((c₂.1 - c₁.1) * (c₃.2 - c₁.2) - (c₂.2 - c₁.2) * (c₃.1 - c₁.1)) = 0 := by
    linear_combination (c₃.1 - c₂.1) * h₁ + (c₁.1 - c₃.1) * h₂ + (c₂.1 - c₁.1) * h₃
  have e₂ : (b.2 - a.2) * ((c₂.1 - c₁.1) * (c₃.2 - c₁.2) - (c₂.2 - c₁.2) * (c₃.1 - c₁.1)) = 0 := by
    linear_combination (c₃.2 - c₂.2) * h₁ + (c₁.2 - c₃.2) * h₂ + (c₂.2 - c₁.2) * h₃
  rcases mul_eq_zero.1 e₁ with z₁ | z
  · rcases mul_eq_zero.1 e₂ with z₂ | z
    · exact absurd (Prod.ext (by linarith) (by linarith)) ne
    · exact z
  · exact z

/-- Let a linear function take its greatest value on some points at two different points `a` and `b` of them, and a
smaller value at a point `c` on the left of the line from `a` to `b`, or on it. Then the function is no greater at any
point `y` on the left of that line, or on it. -/
theorem le_of_flat_top {a b c y : ℝ × ℝ} {α β M : ℝ} (ha : α * a.1 + β * a.2 = M) (hb : α * b.1 + β * b.2 = M)
    (ne : a ≠ b) (hc : α * c.1 + β * c.2 < M) (lc : 0 ≤ cross2 a b c) (ly : 0 ≤ cross2 a b y) :
    α * y.1 + β * y.2 ≤ M := by
  by_contra hy
  have hy := not_le.1 hy
  have e : α * (b.1 - a.1) + β * (b.2 - a.2) = 0 := by linarith
  have key : ∀ z : ℝ × ℝ, (α * α + β * β) * cross2 a b z =
      (β * (b.1 - a.1) - α * (b.2 - a.2)) * (α * z.1 + β * z.2 - M) := fun z => by
    simp only [cross2]
    linear_combination (-(β * (z.1 - a.1) - α * (z.2 - a.2))) * e - (β * (b.1 - a.1) - α * (b.2 - a.2)) * ha
  have s0 : 0 ≤ α * α + β * β := add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
  have k1 := key c
  have k2 := key y
  have κ0 : β * (b.1 - a.1) - α * (b.2 - a.2) = 0 := by
    have p1 : 0 ≤ (β * (b.1 - a.1) - α * (b.2 - a.2)) * (α * c.1 + β * c.2 - M) := k1 ▸ mul_nonneg s0 lc
    have p2 : 0 ≤ (β * (b.1 - a.1) - α * (b.2 - a.2)) * (α * y.1 + β * y.2 - M) := k2 ▸ mul_nonneg s0 ly
    nlinarith
  have d1 : (α * α + β * β) * (b.1 - a.1) = 0 := by linear_combination α * e + β * κ0
  have d2 : (α * α + β * β) * (b.2 - a.2) = 0 := by linear_combination β * e - α * κ0
  have s : α * α + β * β = 0 := by
    rcases mul_eq_zero.1 d1 with s | z₁
    · exact s
    · rcases mul_eq_zero.1 d2 with s | z₂
      · exact s
      · exact absurd (Prod.ext (by linarith) (by linarith)) ne
  have α0 : α = 0 := by nlinarith [mul_self_nonneg α, mul_self_nonneg β]
  have β0 : β = 0 := by nlinarith [mul_self_nonneg α, mul_self_nonneg β]
  rw [α0, β0] at hc hy
  linarith

/-- Let a linear function be smaller at `a` and at `e` than at `b`, and greater at `y`, with `e` and `y` on the left of
the line from `a` to `b`, or on it, and `y` on the left of the line from `b` to `e`, or on it. Then each point that is
on the left of both lines, or on them, is on the first line. -/
theorem cross2_eq_zero_of_peak {a b e y : ℝ × ℝ} {α β : ℝ} (ha : α * a.1 + β * a.2 < α * b.1 + β * b.2)
    (he : α * e.1 + β * e.2 < α * b.1 + β * b.2) (hy : α * b.1 + β * b.2 < α * y.1 + β * y.2)
    (abe : 0 ≤ cross2 a b e) (aby : 0 ≤ cross2 a b y) (bey : 0 ≤ cross2 b e y) {c : ℝ × ℝ} (abc : 0 ≤ cross2 a b c)
    (bec : 0 ≤ cross2 b e c) : cross2 a b c = 0 := by
  have i1 : cross2 a b e * (α * y.1 + β * y.2 - (α * b.1 + β * b.2)) =
      -(cross2 b e y * (α * b.1 + β * b.2 - (α * a.1 + β * a.2))) +
        cross2 a b y * (α * e.1 + β * e.2 - (α * b.1 + β * b.2)) := by
    simp only [cross2]; ring
  have S : cross2 a b e = 0 := by
    have p1 := mul_nonneg bey (sub_pos.2 ha).le
    have p2 := mul_nonneg aby (sub_pos.2 he).le
    have p3 := mul_nonneg abe (sub_pos.2 hy).le
    have z : cross2 a b e * (α * y.1 + β * y.2 - (α * b.1 + β * b.2)) = 0 := by nlinarith
    exact (mul_eq_zero.1 z).resolve_right (sub_pos.2 hy).ne'
  have i2 : (α * b.1 + β * b.2 - (α * a.1 + β * a.2)) * cross2 b e c -
      (α * e.1 + β * e.2 - (α * b.1 + β * b.2)) * cross2 a b c =
        -(cross2 a b e * (α * c.1 + β * c.2 - (α * b.1 + β * b.2))) := by
    simp only [cross2]; ring
  rw [S, zero_mul, neg_zero] at i2
  have p1 := mul_nonneg (sub_pos.2 ha).le bec
  have p2 := mul_nonneg (sub_pos.2 he).le abc
  have z : (α * b.1 + β * b.2 - (α * e.1 + β * e.2)) * cross2 a b c = 0 := by nlinarith
  exact (mul_eq_zero.1 z).resolve_left (sub_pos.2 he).ne'

/-- The side from an entry of a list to the next, and from its last entry to its first, is one of its sides. -/
theorem getElem_sides {α : Type} (l : List α) (i : ℕ) (h : i < l.length) :
    (l[i], l[(i + 1) % l.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt h))) ∈ Solid.sides l := by
  have len : (Solid.sides l).length = l.length := by simp [Solid.sides]; omega
  refine List.mem_iff_getElem.2 ⟨i, len ▸ h, ?_⟩
  simp only [Solid.sides, List.getElem_zip, Prod.mk.injEq, true_and]
  by_cases k : i + 1 < l.length
  · rw [List.getElem_append_left (by simp; omega)]
    simp [Nat.mod_eq_of_lt k]
  · have e : i + 1 = l.length := by omega
    rw [List.getElem_append_right (by simp; omega)]
    simp [← e]

open Classical in
/-- Let a sequence that repeats pass through a set and leave it, and let it not move while it stays in the set. Then
it enters the set at a point from which it later leaves the set. -/
theorem exists_peak {α : Type*} (v : ℕ → α) {n : ℕ} (per : ∀ i, v (i + n) = v i) (hn : 0 < n) (T : α → Prop)
    (top : ∃ i, T (v i)) (low : ∃ i, ¬ T (v i)) (stay : ∀ i, T (v i) → T (v (i + 1)) → v (i + 1) = v i) :
    ∃ i j, ¬ T (v i) ∧ T (v (i + 1)) ∧ v j = v (i + 1) ∧ ¬ T (v (j + 1)) := by
  have per' : ∀ m i, v (i + n * m) = v i := by
    intro m
    induction m with
    | zero => intro i; simp
    | succ m ih => intro i; rw [Nat.mul_succ, ← Nat.add_assoc, per, ih]
  have far : ∀ s t : ℕ, s < t + n * (s + 1) := fun s t =>
    Nat.lt_of_lt_of_le (Nat.lt_succ_self s) (le_trans (Nat.le_mul_of_pos_left _ hn) (Nat.le_add_left _ _))
  obtain ⟨t, ht⟩ := top
  obtain ⟨s, hs⟩ := low
  have top' : ∃ k, s < k ∧ T (v k) := ⟨t + n * (s + 1), far s t, by rw [per']; exact ht⟩
  obtain ⟨m, ⟨sm, Tm⟩, mmin⟩ : ∃ m, (s < m ∧ T (v m)) ∧ ∀ k < m, ¬(s < k ∧ T (v k)) :=
    ⟨Nat.find top', Nat.find_spec top', fun k hk => Nat.find_min top' hk⟩
  have lowi : ¬ T (v (m - 1)) := by
    intro h
    by_cases e : s < m - 1
    · exact mmin (m - 1) (by omega) ⟨e, h⟩
    · have : m - 1 = s := by omega
      exact hs (this ▸ h)
  have low' : ∃ k, m < k ∧ ¬ T (v k) := ⟨s + n * (m + 1), far m s, by rw [per']; exact hs⟩
  obtain ⟨j, ⟨mj, Lj⟩, jmin⟩ : ∃ j, (m < j ∧ ¬ T (v j)) ∧ ∀ k < j, ¬(m < k ∧ ¬ T (v k)) :=
    ⟨Nat.find low', Nat.find_spec low', fun k hk => Nat.find_min low' hk⟩
  have const : ∀ d, m + d < j → T (v (m + d)) ∧ v (m + d) = v m := by
    intro d
    induction d with
    | zero => intro _; exact ⟨Tm, rfl⟩
    | succ d ih =>
      intro h
      obtain ⟨Td, ed⟩ := ih (by omega)
      have Tn : T (v (m + (d + 1))) := by
        by_contra c
        exact jmin _ h ⟨by omega, c⟩
      exact ⟨Tn, (stay _ Td Tn).trans ed⟩
  have last := (const (j - 1 - m) (by omega)).2
  rw [show m + (j - 1 - m) = j - 1 by omega] at last
  refine ⟨m - 1, j - 1, lowi, ?_, ?_, ?_⟩
  · rwa [Nat.sub_add_cancel (by omega)]
  · rwa [Nat.sub_add_cancel (by omega)]
  · rwa [Nat.sub_add_cancel (by omega)]

/-- Let each point of an outline be on the left of each of its sides, or on it, and let three of its points not be
on one line. Then a linear function is no greater at a point that is on the left of each side, or on it, than at
every point of the outline. So such a point is in each box that holds the outline. -/
theorem convex_below {ι : Type} {l : List ι} {pos : ι → ℝ × ℝ} {y : ℝ × ℝ}
    (conv : ∀ s ∈ Solid.sides l, ∀ c ∈ l, 0 ≤ cross2 (pos s.1) (pos s.2) (pos c))
    (turn : ∃ a ∈ l, ∃ b ∈ l, ∃ c ∈ l, cross2 (pos a) (pos b) (pos c) ≠ 0)
    (hy : ∀ s ∈ Solid.sides l, 0 ≤ cross2 (pos s.1) (pos s.2) y)
    {α β M : ℝ} (below : ∀ c ∈ l, α * (pos c).1 + β * (pos c).2 ≤ M) : α * y.1 + β * y.2 ≤ M := by
  by_contra above
  have above := not_le.1 above
  obtain ⟨c₁, h₁, c₂, h₂, c₃, h₃, ne⟩ := turn
  have hn : 0 < l.length := List.length_pos_of_mem h₁
  -- The greatest value of the function on the outline, and the outline as a sequence that repeats.
  obtain ⟨t, ht, tmax⟩ := Set.exists_max_image {c | c ∈ l} (fun c => α * (pos c).1 + β * (pos c).2) l.finite_toSet
    ⟨c₁, h₁⟩
  have tM := below t ht
  let v : ℕ → ι := fun i => l[i % l.length]'(Nat.mod_lt i hn)
  have vmem : ∀ i, v i ∈ l := fun i => List.getElem_mem _
  have vof : ∀ c ∈ l, ∃ i, v i = c := fun c hc => by
    obtain ⟨i, hi, e⟩ := List.mem_iff_getElem.1 hc
    exact ⟨i, by simp only [v, Nat.mod_eq_of_lt hi, e]⟩
  have vside : ∀ i, (v i, v (i + 1)) ∈ Solid.sides l := fun i => by
    have := getElem_sides l (i % l.length) (Nat.mod_lt i hn)
    simpa only [v, Nat.mod_add_mod] using this
  have per : ∀ i, v (i + l.length) = v i := fun i => by simp only [v, Nat.add_mod_right]
  obtain ⟨i₀, e₀⟩ := vof t ht
  by_cases low : ∃ i, ¬ α * (pos (v i)).1 + β * (pos (v i)).2 = α * (pos t).1 + β * (pos t).2
  · by_cases flat : ∃ i, α * (pos (v i)).1 + β * (pos (v i)).2 = α * (pos t).1 + β * (pos t).2 ∧
        α * (pos (v (i + 1))).1 + β * (pos (v (i + 1))).2 = α * (pos t).1 + β * (pos t).2 ∧
          pos (v (i + 1)) ≠ pos (v i)
    · -- A side along the line where the function is greatest.
      obtain ⟨i, ti, ti1, d⟩ := flat
      obtain ⟨j, lj⟩ := low
      have := le_of_flat_top ti ti1 d.symm (lt_of_le_of_ne (tmax _ (vmem j)) lj) (conv _ (vside i) _ (vmem j))
        (hy _ (vside i))
      linarith
    · -- A point where the function is greatest, between a side that comes up to it and one that goes down.
      push Not at flat
      obtain ⟨i, j, li, ti, eq, lj⟩ := exists_peak (fun k => pos (v k)) (n := l.length)
        (fun k => by simp only [per]) hn (fun p => α * p.1 + β * p.2 = α * (pos t).1 + β * (pos t).2)
        ⟨i₀, by rw [e₀]⟩ low flat
      have bey := hy _ (vside j)
      rw [eq] at bey
      have ai := lt_of_le_of_ne (tmax _ (vmem i)) li
      have line : ∀ c ∈ l, cross2 (pos (v i)) (pos (v (i + 1))) (pos c) = 0 := fun c hc => by
        have bec := conv _ (vside j) c hc
        rw [eq] at bec
        exact cross2_eq_zero_of_peak (ti ▸ ai) (ti ▸ lt_of_le_of_ne (tmax _ (vmem (j + 1))) lj)
          (ti ▸ lt_of_le_of_lt tM above) (conv _ (vside i) _ (vmem (j + 1))) (hy _ (vside i)) bey
          (conv _ (vside i) c hc) bec
      refine ne (cross2_eq_zero_of_line (fun e => ?_) (line c₁ h₁) (line c₂ h₂) (line c₃ h₃))
      rw [e, ti] at ai
      exact lt_irrefl _ ai
  · -- The function has one value on the outline: it is zero, because the outline is not on one line.
    push Not at low
    have all : ∀ c ∈ l, α * (pos c).1 + β * (pos c).2 = α * (pos t).1 + β * (pos t).2 := fun c hc => by
      obtain ⟨i, rfl⟩ := vof c hc
      exact low i
    have f₁ := all c₁ h₁
    have f₂ := all c₂ h₂
    have f₃ := all c₃ h₃
    have a0 : α * cross2 (pos c₁) (pos c₂) (pos c₃) = 0 := by
      simp only [cross2]
      linear_combination ((pos c₃).2 - (pos c₁).2) * (f₂ - f₁) - ((pos c₂).2 - (pos c₁).2) * (f₃ - f₁)
    have b0 : β * cross2 (pos c₁) (pos c₂) (pos c₃) = 0 := by
      simp only [cross2]
      linear_combination ((pos c₂).1 - (pos c₁).1) * (f₃ - f₁) - ((pos c₃).1 - (pos c₁).1) * (f₂ - f₁)
    rw [(mul_eq_zero.1 a0).resolve_right ne, (mul_eq_zero.1 b0).resolve_right ne] at above tM
    linarith

/-! ### The kernel's convex parts -/

/-- A sign is not negative exactly where the number is not negative. -/
theorem sign_cast_nonneg_iff {v : ℝ} : 0 ≤ ((SignType.sign v : SignType) : ℤ) ↔ 0 ≤ v := by
  rcases lt_trichotomy v 0 with h | h | h
  · simp [_root_.sign_neg h, h.not_ge]
  · simp [h]
  · simp [_root_.sign_pos h, h.le]

/-- A sign is not positive exactly where the number is not positive. -/
theorem sign_cast_nonpos_iff {v : ℝ} : ((SignType.sign v : SignType) : ℤ) ≤ 0 ↔ v ≤ 0 := by
  rcases lt_trichotomy v 0 with h | h | h
  · simp [_root_.sign_neg h, h.le]
  · simp [h]
  · simp [_root_.sign_pos h, h.not_ge]

open Spec in
/-- The kernel's `left` is the sign of `cross2` at the points that fit numbers denote. -/
theorem left_spec {a b c : Solid.P2} (ha : a.1.Fit ∧ a.2.Fit) (hb : b.1.Fit ∧ b.2.Fit) (hc : c.1.Fit ∧ c.2.Fit) :
    Solid.left a b c = ((SignType.sign (cross2 (pt2 a) (pt2 b) (pt2 c)) : SignType) : ℤ) := by
  have f1 := (Surd.sub_fit hb.1 ha.1).1
  have f2 := (Surd.sub_fit hc.2 ha.2).1
  have f3 := (Surd.sub_fit hb.2 ha.2).1
  have f4 := (Surd.sub_fit hc.1 ha.1).1
  rw [Solid.left, Surd.sign_spec (Surd.sub_fit (Surd.mul_fit f1 f2).1 (Surd.mul_fit f3 f4).1).1, Surd.val_sub,
    Surd.val_mul f1.real f2.real, Surd.val_mul f3.real f4.real, Surd.val_sub, Surd.val_sub, Surd.val_sub, Surd.val_sub]
  rfl

/-- A fold that at each step keeps what it has or takes the new entry gives an entry of its list, or what it began
with. -/
theorem mem_of_foldl_pick {α : Type} {step : Option α → α → Option α}
    (hs : ∀ acc h, step acc h = some h ∨ step acc h = acc) :
    ∀ {l : List α} {acc : Option α} {r : α}, l.foldl step acc = some r → r ∈ l ∨ acc = some r
  | [], _, _, h => .inr h
  | x :: l, acc, r, h => by
    rw [List.foldl_cons] at h
    rcases mem_of_foldl_pick hs h with m | e
    · exact .inl (List.mem_cons_of_mem _ m)
    · rcases hs acc x with k | k
      · rw [k] at e
        exact .inl (Option.some.inj e ▸ List.mem_cons_self ..)
      · exact .inr (k ▸ e)

/-- The entries that are kept of the sides of a list, each by its first end, are entries of the list. -/
theorem mem_of_mem_tidy {L A B : List Solid.P2} {f : Solid.P2 × Solid.P2 → Option Solid.P2}
    (hf : ∀ s a, f s = some a → a = s.1) {keep : Solid.P2 × Solid.P2 × Solid.P2 → Bool} {p : Solid.P2}
    (h : p ∈ ((A.zip (((Solid.sides L).filterMap f).zip B)).filter keep).map (·.2.1)) : p ∈ L := by
  obtain ⟨⟨a, b, c⟩, m, rfl⟩ := List.mem_map.1 h
  have m := (List.of_mem_zip (List.of_mem_zip (List.mem_filter.1 m).1).2).1
  obtain ⟨s, ms, e⟩ := List.mem_filterMap.1 m
  obtain ⟨s1, s2⟩ := s
  rw [hf _ _ e]
  exact (List.of_mem_zip ms).1

/-- A set of points of the plane that the kernel's cuts stay in: its points have fit numbers, and it holds each point
of the segment between two of its points, where the kernel computes one. -/
structure Solid.Kept (Q : Solid.P2 → Prop) : Prop where
  fit : ∀ p, Q p → p.1.Fit ∧ p.2.Fit
  seg : ∀ (x y : Solid.P2) (s : Surd), Q x → Q y → s.Fit → 0 ≤ s.val → s.val ≤ 1 →
    Q (x.1 + (y.1 - x.1) * s, x.2 + (y.2 - x.2) * s)

/-- The two outlines that the kernel cuts an outline into have their points in each set that the kernel's cuts stay
in and that holds the points of the outline. -/
theorem cutIn_spec {Q : Solid.P2 → Prop} (good : Solid.Kept Q) {hubs l u w : List Solid.P2} (hl : ∀ p ∈ l, Q p)
    (h : Solid.cutIn hubs l = some (u, w)) : (∀ p ∈ u, Q p) ∧ ∀ p ∈ w, Q p := by
  unfold Solid.cutIn at h
  dsimp only at h
  obtain ⟨a, ha, e⟩ := Option.map_eq_some_iff.1 h
  have ma := (mem_of_foldl_pick (fun acc h => by
    cases acc with
    | none => exact .inl rfl
    | some k => dsimp only; split_ifs <;> simp) ha).resolve_right (by simp)
  obtain ⟨rot, mrot, ma⟩ := List.mem_flatMap.1 ma
  obtain ⟨k, -, hk⟩ := List.mem_map.1 mrot
  have hrot : ∀ p ∈ rot, Q p := fun p mp => by
    rw [← hk] at mp
    rcases List.mem_append.1 mp with m | m
    · exact hl p (List.mem_of_mem_drop m)
    · exact hl p (List.mem_of_mem_take m)
  clear hk mrot ha h
  cases rot with
  | nil => simp at ma
  | cons b rest =>
    have hb := hrot b (List.mem_cons_self ..)
    have hrest : ∀ p ∈ rest, Q p := fun p mp => hrot p (List.mem_cons_of_mem _ mp)
    dsimp only at ma
    split at ma
    · rename_i a' c' ea ec
      split_ifs at ma with conv
      · simp at ma
      obtain ⟨from_, mf, mo⟩ := List.mem_filterMap.1 ma
      have hfrom : Q from_ := by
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
      dsimp only at cond
      have hhit : Q hit := by
        split_ifs at cond with dz ok z1 z2
        · exact (Prod.mk.inj (Prod.mk.inj (Option.some.inj cond)).2).2 ▸ hx
        · exact (Prod.mk.inj (Prod.mk.inj (Option.some.inj cond)).2).2 ▸ hy
        · have fx := good.fit _ hx
          have fy := good.fit _ hy
          have fb := good.fit _ hb
          have ff := good.fit _ hfrom
          have sv := Surd.div_spec
            (Surd.sub_fit (Surd.mul_fit (Surd.sub_fit fx.1 fb.1).1 (Surd.sub_fit fb.2 ff.2).1).1
              (Surd.mul_fit (Surd.sub_fit fx.2 fb.2).1 (Surd.sub_fit fb.1 ff.1).1).1).1
            (Surd.sub_fit (Surd.mul_fit (Surd.sub_fit fb.1 ff.1).1 (Surd.sub_fit fy.2 fx.2).1).1
              (Surd.mul_fit (Surd.sub_fit fb.2 ff.2).1 (Surd.sub_fit fy.1 fx.1).1).1).1
          rw [← (Prod.mk.inj (Prod.mk.inj (Option.some.inj cond)).2).2]
          simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
          refine good.seg x y _ hx hy sv.1 ?_ ?_
          · exact sign_cast_nonneg_iff.1 (Surd.sign_spec sv.1 ▸ ok.1.2)
          · have one : (1 : Surd).Fit := Surd.fit_ofRat 1
            have := sign_cast_nonpos_iff.1 (Surd.sign_spec (Surd.sub_fit sv.1 one).1 ▸ ok.2)
            rw [Surd.val_sub, Surd.val_one] at this
            linarith
      rw [← ea] at e
      dsimp only at e
      obtain ⟨eu, ew⟩ := Prod.mk.inj e
      refine ⟨fun p mp => ?_, fun p mp => ?_⟩
      · rw [← eu] at mp
        have m := mem_of_mem_tidy (fun s a h => by
          split_ifs at h
          exact (Option.some.inj h).symm) mp
        rcases List.mem_append.1 m with m | m
        · rcases List.mem_cons.1 m with r | m
          · exact r ▸ hb
          · exact hrest p (List.mem_of_mem_take m)
        · exact List.mem_singleton.1 m ▸ hhit
      · rw [← ew] at mp
        have m := mem_of_mem_tidy (fun s a h => by
          split_ifs at h
          exact (Option.some.inj h).symm) mp
        rcases List.mem_cons.1 m with r | m
        · exact r ▸ hb
        · rcases List.mem_cons.1 m with r | m
          · exact r ▸ hhit
          · exact hrest p (List.mem_of_mem_drop m)
    · simp at ma

/-- Each point of the outline is on the left of each of its sides, or on it. This is what the kernel tests before it
takes an outline as one convex part. -/
def Solid.Turns (l : List Solid.P2) : Prop := ∀ s ∈ Solid.sides l, ∀ c ∈ l, 0 ≤ Solid.left s.1 s.2 c

/-- An outline that passes the kernel's test turns one way. -/
theorem turns_of_test {l : List Solid.P2}
    (h : ((Solid.sides l).all fun (a, b) => l.all fun c => Solid.left a b c ≥ 0) = true) : Solid.Turns l := by
  simp only [List.all_eq_true, decide_eq_true_eq] at h
  exact fun s ms c mc => h s ms c mc

/-- The two ends of a side of a list are entries of the list. -/
theorem mem_of_mem_sides {α : Type} {l : List α} {s : α × α} (h : s ∈ Solid.sides l) : s.1 ∈ l ∧ s.2 ∈ l := by
  have m := List.of_mem_zip (a := s.1) (b := s.2) h
  refine ⟨m.1, ?_⟩
  rcases List.mem_append.1 m.2 with k | k
  · exact List.mem_of_mem_drop k
  · exact List.mem_of_mem_take k

open Spec in
/-- A triangle that goes round counter-clockwise passes the kernel's test. -/
theorem turns_triangle {a b c : Solid.P2} (ha : a.1.Fit ∧ a.2.Fit) (hb : b.1.Fit ∧ b.2.Fit) (hc : c.1.Fit ∧ c.2.Fit)
    (h : 0 < Solid.left a b c) : Solid.Turns [a, b, c] := by
  rw [left_spec ha hb hc] at h
  have W : 0 < cross2 (pt2 a) (pt2 b) (pt2 c) := by
    by_contra n
    exact absurd h (not_lt.2 (sign_cast_nonpos_iff.2 (not_lt.1 n)))
  intro s ms p mp
  rw [show Solid.sides [a, b, c] = [(a, b), (b, c), (c, a)] from rfl] at ms
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ms mp
  simp only [cross2] at W
  rcases ms with rfl | rfl | rfl <;> rcases mp with rfl | rfl | rfl <;>
    first
    | (rw [left_spec ha hb ha]; refine sign_cast_nonneg_iff.2 ?_; simp only [cross2]; linarith)
    | (rw [left_spec ha hb hb]; refine sign_cast_nonneg_iff.2 ?_; simp only [cross2]; linarith)
    | (rw [left_spec ha hb hc]; refine sign_cast_nonneg_iff.2 ?_; simp only [cross2]; linarith)
    | (rw [left_spec hb hc ha]; refine sign_cast_nonneg_iff.2 ?_; simp only [cross2]; linarith)
    | (rw [left_spec hb hc hb]; refine sign_cast_nonneg_iff.2 ?_; simp only [cross2]; linarith)
    | (rw [left_spec hb hc hc]; refine sign_cast_nonneg_iff.2 ?_; simp only [cross2]; linarith)
    | (rw [left_spec hc ha ha]; refine sign_cast_nonneg_iff.2 ?_; simp only [cross2]; linarith)
    | (rw [left_spec hc ha hb]; refine sign_cast_nonneg_iff.2 ?_; simp only [cross2]; linarith)
    | (rw [left_spec hc ha hc]; refine sign_cast_nonneg_iff.2 ?_; simp only [cross2]; linarith)

/-- The parts that the kernel slices an outline into pass its test, and have their points in each set that the
kernel's cuts stay in and that holds the points of the outline. -/
theorem slicedParts_spec {Q : Solid.P2 → Prop} (good : Solid.Kept Q) {hubs : List Solid.P2} :
    ∀ (fuel : ℕ) {l : List Solid.P2} {parts : List (List Solid.P2)}, (∀ p ∈ l, Q p) →
      Solid.slicedParts hubs fuel l = some parts → ∀ part ∈ parts, (∀ p ∈ part, Q p) ∧ Solid.Turns part
  | 0, _, _, _, h => by simp [Solid.slicedParts] at h
  | fuel + 1, l, parts, hl, h => by
    unfold Solid.slicedParts at h
    split_ifs at h with short conv
    · obtain rfl := Option.some.inj h
      intro part m
      simp at m
    · obtain rfl := Option.some.inj h
      intro part m
      rw [List.mem_singleton] at m
      subst m
      exact ⟨hl, turns_of_test conv⟩
    · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.exists] at h
      obtain ⟨x, y, hc, a, ha, b, hb, rfl⟩ := h
      obtain ⟨hx, hy⟩ := cutIn_spec good hl hc
      intro part m
      rcases List.mem_append.1 m with m | m
      · exact slicedParts_spec good fuel hx ha part m
      · exact slicedParts_spec good fuel hy hb part m

/-- The parts that the kernel cuts from an outline ear by ear pass its test, and their points are points of the
outline. -/
theorem earParts_spec {Q : Solid.P2 → Prop} (fitQ : ∀ p, Q p → p.1.Fit ∧ p.2.Fit) :
    ∀ (fuel : ℕ) {l : List Solid.P2}, (∀ p ∈ l, Q p) →
      ∀ part ∈ Solid.earParts fuel l, (∀ p ∈ part, Q p) ∧ Solid.Turns part
  | 0, _, _, part, m => by simp [Solid.earParts] at m
  | fuel + 1, l, hl, part, m => by
    unfold Solid.earParts at m
    split_ifs at m with short conv
    · simp at m
    · rw [List.mem_singleton] at m
      subst m
      exact ⟨hl, turns_of_test conv⟩
    · dsimp only at m
      split at m
      · rename_i t rest he
        obtain ⟨rot, mrot, hr⟩ := List.exists_of_findSome?_eq_some he
        obtain ⟨k, -, hk⟩ := List.mem_map.1 mrot
        have hrot : ∀ p ∈ rot, Q p := fun p mp => by
          rw [← hk] at mp
          rcases List.mem_append.1 mp with m | m
          · exact hl p (List.mem_of_mem_drop m)
          · exact hl p (List.mem_of_mem_take m)
        split at hr
        · rename_i a b c tail
          split_ifs at hr with ok
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hr)
          have qa := hrot a (by simp)
          have qb := hrot b (by simp)
          have qc := hrot c (by simp)
          rcases List.mem_cons.1 m with rfl | m
          · simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
            refine ⟨fun p mp => ?_, turns_triangle (fitQ _ qa) (fitQ _ qb) (fitQ _ qc) ok.1⟩
            simp only [List.mem_cons, List.not_mem_nil, or_false] at mp
            rcases mp with rfl | rfl | rfl <;> assumption
          · refine earParts_spec fitQ fuel (fun p mp => ?_) part m
            rcases List.mem_cons.1 mp with rfl | mp
            · exact qa
            · rcases List.mem_cons.1 mp with rfl | mp
              · exact qc
              · exact hrot p (by simp [mp])
        · cases hr
      · simp at m

/-- Each convex part that the kernel makes of an outline passes its test, and has its points in each set that the
kernel's cuts stay in and that holds the points of the outline. -/
theorem convexParts_spec {Q : Solid.P2 → Prop} (good : Solid.Kept Q) {fuel : ℕ} {l hubs : List Solid.P2}
    (hl : ∀ p ∈ l, Q p) : ∀ part ∈ Solid.convexParts fuel l hubs, (∀ p ∈ part, Q p) ∧ Solid.Turns part := by
  intro part m
  unfold Solid.convexParts at m
  cases h : Solid.slicedParts hubs (2 * fuel) l with
  | none =>
    rw [h] at m
    exact earParts_spec good.fit fuel hl part m
  | some parts =>
    rw [h] at m
    exact slicedParts_spec good _ hl h part m

/-- The outline that goes round counter-clockwise has the points of the outline. -/
theorem mem_of_mem_ccw {l : List Solid.P2} {p : Solid.P2} (h : p ∈ Solid.ccw l) : p ∈ l := by
  unfold Solid.ccw at h
  split_ifs at h
  · exact List.mem_reverse.1 h
  · exact h

/-- The kernel's cuts stay in the points with fit numbers. -/
theorem kept_fit : Solid.Kept fun p => p.1.Fit ∧ p.2.Fit :=
  ⟨fun _ h => h, fun _ _ _ hx hy hs _ _ => ⟨(Surd.add_fit hx.1 (Surd.mul_fit (Surd.sub_fit hy.1 hx.1).1 hs).1).1,
    (Surd.add_fit hx.2 (Surd.mul_fit (Surd.sub_fit hy.2 hx.2).1 hs).1).1⟩⟩

/-- The kernel's cuts stay in the points with fit numbers of which the first is not negative. -/
theorem kept_nonneg : Solid.Kept fun p => (p.1.Fit ∧ p.2.Fit) ∧ 0 ≤ p.1.val := by
  refine ⟨fun _ h => h.1, fun x y s hx hy hs s0 s1 => ⟨kept_fit.seg x y s hx.1 hy.1 hs s0 s1, ?_⟩⟩
  have f := (Surd.sub_fit hy.1.1 hx.1.1).1
  rw [Surd.val_add, Surd.val_mul f.real hs.real, Surd.val_sub]
  linarith [mul_nonneg s0 hy.2, mul_nonneg (sub_nonneg.2 s1) hx.2]

open Spec in
/-- In a part that passes the kernel's test, each point is on the left of each side, or on it. -/
theorem cross2_nonneg_of_turns {part : List Solid.P2} (fit : ∀ p ∈ part, p.1.Fit ∧ p.2.Fit) (conv : Solid.Turns part)
    {s : Solid.P2 × Solid.P2} (ms : s ∈ Solid.sides part) {c : Solid.P2} (mc : c ∈ part) :
    0 ≤ cross2 (pt2 s.1) (pt2 s.2) (pt2 c) :=
  have m := mem_of_mem_sides ms
  sign_cast_nonneg_iff.1 (left_spec (fit _ m.1) (fit _ m.2) (fit _ mc) ▸ conv s ms c mc)

open Spec in
/-- Three points that the kernel finds not to be on one line span an area. -/
theorem cross2_ne_zero_of_left {a b c : Solid.P2} (ha : a.1.Fit ∧ a.2.Fit) (hb : b.1.Fit ∧ b.2.Fit)
    (hc : c.1.Fit ∧ c.2.Fit) (ne : Solid.left a b c ≠ 0) : cross2 (pt2 a) (pt2 b) (pt2 c) ≠ 0 := fun z => by
  rw [left_spec ha hb hc, z] at ne
  simp at ne

open Spec in
/-- Let a part pass the kernel's test, with fit numbers and three points that are not on one line. Then a linear
function is no greater at a point that is on the left of each side of the part, or on it, than at every point of the
part. -/
theorem part_below {part : List Solid.P2} (fit : ∀ p ∈ part, p.1.Fit ∧ p.2.Fit) (conv : Solid.Turns part)
    (turn : ∃ a ∈ part, ∃ b ∈ part, ∃ c ∈ part, Solid.left a b c ≠ 0) {y : ℝ × ℝ}
    (hy : ∀ s ∈ Solid.sides part, 0 ≤ cross2 (pt2 s.1) (pt2 s.2) y) {α β M : ℝ}
    (below : ∀ c ∈ part, α * c.1.val + β * c.2.val ≤ M) : α * y.1 + β * y.2 ≤ M := by
  obtain ⟨a, ma, b, mb, c, mc, ne⟩ := turn
  exact convex_below (pos := pt2) (fun s ms c mc => cross2_nonneg_of_turns fit conv ms mc)
    ⟨a, ma, b, mb, c, mc, cross2_ne_zero_of_left (fit _ ma) (fit _ mb) (fit _ mc) ne⟩ hy below

open Spec in
/-- Let a part pass the kernel's test, with fit numbers and three points that are not on one line. Then a point that
is on the left of each side of the part, or on it, is in each rectangle that holds the points of the part. -/
theorem part_in_box {part : List Solid.P2} (fit : ∀ p ∈ part, p.1.Fit ∧ p.2.Fit) (conv : Solid.Turns part)
    (turn : ∃ a ∈ part, ∃ b ∈ part, ∃ c ∈ part, Solid.left a b c ≠ 0) {y : ℝ × ℝ}
    (hy : ∀ s ∈ Solid.sides part, 0 ≤ cross2 (pt2 s.1) (pt2 s.2) y) {x₀ x₁ y₀ y₁ : ℝ}
    (box : ∀ p ∈ part, (x₀ ≤ p.1.val ∧ p.1.val ≤ x₁) ∧ y₀ ≤ p.2.val ∧ p.2.val ≤ y₁) :
    (x₀ ≤ y.1 ∧ y.1 ≤ x₁) ∧ y₀ ≤ y.2 ∧ y.2 ≤ y₁ := by
  have a := part_below fit conv turn hy (α := -1) (β := 0) (M := -x₀) fun p mp => by linarith [(box p mp).1.1]
  have b := part_below fit conv turn hy (α := 1) (β := 0) (M := x₁) fun p mp => by linarith [(box p mp).1.2]
  have c := part_below fit conv turn hy (α := 0) (β := -1) (M := -y₀) fun p mp => by linarith [(box p mp).2.1]
  have d := part_below fit conv turn hy (α := 0) (β := 1) (M := y₁) fun p mp => by linarith [(box p mp).2.2]
  exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

/-! ### Outlines that enclose some area -/

/-- Along the sides of a list, the changes of a function from the first end of each side to its second add up to zero:
each entry is where one side ends and where another starts. -/
theorem sum_sides_sub {α : Type} (l : List α) (f : α → ℝ) :
    ((Solid.sides l).map fun s => f s.2 - f s.1).sum = 0 := by
  have len : (l.drop 1 ++ l.take 1).length = l.length := by cases l <;> simp
  have perm := @List.perm_append_comm _ (l.drop 1) (l.take 1)
  rw [List.take_append_drop] at perm
  have sub : ∀ L : List (α × α),
      (L.map fun s => f s.2 - f s.1).sum = ((L.map Prod.snd).map f).sum - ((L.map Prod.fst).map f).sum := by
    intro L
    induction L with
    | nil => simp
    | cons s L ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      ring
  rw [Solid.sides, sub, List.map_snd_zip len.le, List.map_fst_zip len.ge, (perm.map f).sum_eq, sub_self]

open Spec in
/-- The kernel's twice the signed area of an outline with fit numbers is fit, and it is the sum over the sides of the
outline of the cross products of their ends. -/
theorem twiceArea_spec {l : List Solid.P2} (fit : ∀ p ∈ l, p.1.Fit ∧ p.2.Fit) :
    (Solid.twiceArea l).Fit ∧
      (Solid.twiceArea l).val = ((Solid.sides l).map fun s => s.1.1.val * s.2.2.val - s.1.2.val * s.2.1.val).sum := by
  have step : ∀ (L : List (Solid.P2 × Solid.P2)) (acc : Surd), acc.Fit →
      (∀ s ∈ L, (s.1.1.Fit ∧ s.1.2.Fit) ∧ s.2.1.Fit ∧ s.2.2.Fit) →
      (L.foldl (fun acc ((a, b) : Solid.P2 × Solid.P2) => acc + (a.1 * b.2 - a.2 * b.1)) acc).Fit ∧
      (L.foldl (fun acc ((a, b) : Solid.P2 × Solid.P2) => acc + (a.1 * b.2 - a.2 * b.1)) acc).val =
        acc.val + (L.map fun s => s.1.1.val * s.2.2.val - s.1.2.val * s.2.1.val).sum := by
    intro L
    induction L with
    | nil => intro acc h _; exact ⟨h, by simp⟩
    | cons s L ih =>
      intro acc h hL
      obtain ⟨a, b⟩ := s
      obtain ⟨⟨a1, a2⟩, b1, b2⟩ := hL (a, b) (List.mem_cons_self ..)
      have d := (Surd.sub_fit (Surd.mul_fit a1 b2).1 (Surd.mul_fit a2 b1).1).1
      obtain ⟨f, v⟩ := ih _ (Surd.add_fit h d).1 fun t m => hL t (List.mem_cons_of_mem _ m)
      refine ⟨f, ?_⟩
      rw [List.foldl_cons, v, Surd.val_add, Surd.val_sub, Surd.val_mul a1.real b2.real, Surd.val_mul a2.real b1.real,
        List.map_cons, List.sum_cons]
      ring
  have k := step (Solid.sides l) 0 (Surd.fit_ofRat 0) fun s m =>
    ⟨fit _ (mem_of_mem_sides m).1, fit _ (mem_of_mem_sides m).2⟩
  rw [Surd.val_nil, zero_add] at k
  exact k

open Spec in
/-- An outline with fit numbers whose twice signed area, as the kernel finds it, is not zero has three points that are
not on one line. -/
theorem exists_left_ne_zero_of_twiceArea {l : List Solid.P2} (fit : ∀ p ∈ l, p.1.Fit ∧ p.2.Fit)
    (h : (Solid.twiceArea l).sign ≠ 0) : ∃ a ∈ l, ∃ b ∈ l, ∃ c ∈ l, Solid.left a b c ≠ 0 := by
  by_contra n
  simp only [not_exists, not_and, ne_eq, not_not] at n
  obtain ⟨f, v⟩ := twiceArea_spec fit
  have zero : ((Solid.sides l).map fun s => s.1.1.val * s.2.2.val - s.1.2.val * s.2.1.val).sum = 0 := by
    cases l with
    | nil => simp [Solid.sides]
    | cons p rest =>
      have fp := fit p (List.mem_cons_self ..)
      have each : ∀ s ∈ Solid.sides (p :: rest), s.1.1.val * s.2.2.val - s.1.2.val * s.2.1.val =
          (p.1.val * s.2.2.val - p.2.val * s.2.1.val) - (p.1.val * s.1.2.val - p.2.val * s.1.1.val) := by
        intro s ms
        have m := mem_of_mem_sides ms
        have k := n p (List.mem_cons_self ..) s.1 m.1 s.2 m.2
        rw [left_spec fp (fit _ m.1) (fit _ m.2)] at k
        have c : cross2 (pt2 p) (pt2 s.1) (pt2 s.2) = 0 :=
          le_antisymm (sign_cast_nonpos_iff.1 k.le) (sign_cast_nonneg_iff.1 k.ge)
        simp only [cross2, pt2] at c
        linear_combination c
      rw [List.map_congr_left each]
      exact sum_sides_sub _ fun x : Solid.P2 => p.1.val * x.2.val - p.2.val * x.1.val
  refine h ?_
  rw [Surd.sign_spec f, v, zero]
  simp

/-- Each part that `Solid.cutWhole` passes encloses some area, as the kernel finds it. -/
theorem twiceArea_pos_of_cutWhole {l : List Solid.P2} {parts : List (List Solid.P2)}
    (h : Solid.cutWhole l parts = true) : ∀ part ∈ parts, 0 < (Solid.twiceArea part).sign := by
  unfold Solid.cutWhole at h
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  exact h.1

/-- Each point of the outline as the kernel reads it (`Solid.tidied`) is a point of the outline given. -/
theorem mem_of_mem_tidied {l : List Solid.P2} {p : Solid.P2} (h : p ∈ Solid.tidied l) : p ∈ l := by
  have kept : ∀ l : List Solid.P2,
      ∀ p ∈ l.foldr (fun p acc => if acc.head? == some p then acc else p :: acc) [], p ∈ l := by
    intro l
    induction l with
    | nil => simp
    | cons q l ih =>
      intro p m
      rw [List.foldr_cons] at m
      split_ifs at m
      · exact List.mem_cons_of_mem _ (ih p m)
      · rcases List.mem_cons.1 m with rfl | m
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (ih p m)
  unfold Solid.tidied at h
  dsimp only at h
  split_ifs at h
  · exact kept l p (List.dropLast_subset _ h)
  · exact kept l p h

end LeanKernel
