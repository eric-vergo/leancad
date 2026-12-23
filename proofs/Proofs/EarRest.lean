import Proofs.ArchRegion
import Proofs.Ears
import Proofs.OutlineParts

/-!
# What is left when ears are cut off

Where the kernel cuts ears off a polygon beside each of whose sides there is room (`Room`), and whose winding number is
nowhere negative, we prove that the winding number of what is left is nowhere negative either, but for the points of a
thin set. For the winding number is constant in an ear, and just outside one of its two sides it is by one less.

## Main definitions

* `LeanKernel.Planar.Roomy`: there is room beside each side of an outline.
* `LeanKernel.Planar.NoLess`: the winding number of an outline is nowhere negative, but for a thin set.

## Main statements

* `LeanKernel.Planar.earParts_left`: what the kernel leaves over when it cuts off ears.

## Tags

ear clipping, weakly simple polygon, winding number
-/

open Set Filter Topology

namespace LeanKernel.Planar

open Spec

/-! ### Straight sides -/

theorem isClosed_segment (a b : ℝ × ℝ) : IsClosed (segment ℝ a b) := by
  rw [← convexHull_pair]; exact (Set.toFinite {a, b}).isClosed_convexHull ℝ

theorem thin_segment (a b : ℝ × ℝ) : Thin (segment ℝ a b) := by
  by_cases h : a = b
  · subst h
    rw [segment_same]
    refine thin_of_ray isClosed_singleton fun z hz => ⟨(1, 0), ?_⟩
    have f : ∃ᶠ t : ℝ in 𝓝 0, t ≠ 0 := (frequently_nhdsWithin_iff (s := {0}ᶜ) (p := fun _ => True)).1
      (Eventually.frequently (by simp)) |>.mono fun _ h => h.2
    refine f.mono fun t t0 e => t0 ?_
    rw [mem_singleton_iff] at hz e
    have := congrArg Prod.fst (e.trans hz.symm)
    simpa using this
  · exact (thin_line h).mono (fun z hz => cross2_eq_zero_of_mem hz) (isClosed_segment a b)

/-- A straight side. -/
def straight (s : (ℝ × ℝ) × (ℝ × ℝ)) : Arch := ⟨s.1, s.2, segment ℝ s.1 s.2, ∅, 0⟩

theorem good_straight (s : (ℝ × ℝ) × (ℝ × ℝ)) : (straight s).Good where
  start_mem := left_mem_segment ..
  stop_mem := right_mem_segment ..
  thin := thin_segment _ _
  edge := by simp [straight]
  beside := fun _ h n => absurd h n
  bounded := by simp [straight]

theorem count_straight (s : (ℝ × ℝ) × (ℝ × ℝ)) (z : ℝ × ℝ) : (straight s).count z = crossing z s.1 s.2 := by
  simp [Arch.count, straight]

/-- The sides of an outline of points. -/
noncomputable def ends (l : List Solid.P2) : List ((ℝ × ℝ) × (ℝ × ℝ)) := (Solid.sides l).map fun s => (pt2 s.1, pt2 s.2)

theorem winding_eq_turns (l : List Solid.P2) (z : ℝ × ℝ) : winding pt2 l z = turns ((ends l).map straight) z := by
  simp only [winding, loop, turns, ends, List.map_map, Function.comp_def, count_straight]

theorem round_straight (l : List Solid.P2) : Round ((ends l).map straight) := fun f => by
  simp only [ends, List.map_map]
  exact loop_sub (fun p => f (pt2 p)) l

theorem good_ends (E : List ((ℝ × ℝ) × (ℝ × ℝ))) : ∀ p ∈ E.map straight, p.Good := fun p m => by
  obtain ⟨s, -, rfl⟩ := List.mem_map.1 m
  exact good_straight s

/-! ### Beside an ear -/

theorem cross2_combo {a b p q : ℝ × ℝ} {u v : ℝ} (uv : u + v = 1) :
    cross2 a b (u • p + v • q) = u * cross2 a b p + v * cross2 a b q := by
  simp only [cross2, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  linear_combination ((b.1 - a.1) * a.2 - (b.2 - a.2) * a.1) * uv

theorem convex_core (a b c : ℝ × ℝ) : Convex ℝ (core a b c) := by
  have k : ∀ p q : ℝ × ℝ, Convex ℝ {z | 0 < cross2 p q z} := by
    intro p q x hx y hy u v u0 v0 uv
    simp only [mem_ofPred_eq] at hx hy ⊢
    rw [cross2_combo uv]
    rcases eq_or_lt_of_le u0 with e | e
    · obtain rfl : v = 1 := by linarith
      rw [← e]; linarith
    · exact add_pos_of_pos_of_nonneg (mul_pos e hx) (mul_nonneg v0 hy.le)
  exact (k a b).inter ((k b c).inter (k c a))

theorem isOpen_left (a b : ℝ × ℝ) (σ : ℝ) : IsOpen {z | 0 < σ * cross2 a b z} :=
  isOpen_lt continuous_const (continuous_const.mul (continuous_cross2 a b))

/-- A point of a line is in the closure of each side of the line. -/
theorem mem_closure_left {a b y : ℝ × ℝ} (ne : a ≠ b) (h : cross2 a b y = 0) {σ : ℝ} (s : σ ≠ 0) :
    y ∈ closure {z | 0 < σ * cross2 a b z} := by
  have p : 0 < (b.1 - a.1) * (b.1 - a.1) + (b.2 - a.2) * (b.2 - a.2) := by
    refine lt_of_le_of_ne (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) fun z => ne ?_
    have h1 := mul_self_nonneg (b.1 - a.1)
    have h2 := mul_self_nonneg (b.2 - a.2)
    have e1 := mul_self_eq_zero.1 (by linarith : (b.1 - a.1) * (b.1 - a.1) = 0)
    have e2 := mul_self_eq_zero.1 (by linarith : (b.2 - a.2) * (b.2 - a.2) = 0)
    exact Prod.ext (by linarith) (by linarith)
  refine mem_closure_iff_frequently.2 ((frequently_leave (e := y + σ • (-(b.2 - a.2), b.1 - a.1)) h ?_).mono
    fun z hz => hz.1)
  rw [cross2_add_smul, h, zero_add]
  have := mul_pos (mul_self_pos.2 s) p
  linarith

/-- Of the two sides of an ear one has an inner point that is on no other side. -/
theorem exists_alone {a b c : ℝ × ℝ} {K : Set (ℝ × ℝ)} (W : 0 < cross2 a b c) {E : List ((ℝ × ℝ) × (ℝ × ℝ))}
    (h : ∀ f ∈ E, f.1 ≠ b ∧ f.2 ≠ b ∧ f.1 ≠ f.2 ∧ Room f.1 f.2 K ∧ segment ℝ f.1 f.2 ⊆ K) :
    (∃ y ∈ openSegment ℝ a b, y ∉ segment ℝ b c ∧ ∀ f ∈ E, y ∉ segment ℝ f.1 f.2) ∨
      ∃ y ∈ openSegment ℝ b c, y ∉ segment ℝ a b ∧ ∀ f ∈ E, y ∉ segment ℝ f.1 f.2 := by
  have near : ∀ e p q : ℝ × ℝ, (b ∈ segment ℝ p q → cross2 p q e ≠ 0) →
      ∀ᶠ t : ℝ in 𝓝[>] 0, b + t • (e - b) ∉ segment ℝ p q := by
    intro e p q k
    by_cases m : b ∈ segment ℝ p q
    · filter_upwards [self_mem_nhdsWithin] with t ht n
      have := cross2_eq_zero_of_mem n
      rw [cross2_step, cross2_eq_zero_of_mem m, zero_sub, zero_sub, mul_neg, neg_neg] at this
      exact mul_ne_zero (ne_of_gt ht) (k m) this
    · have c : Tendsto (fun t : ℝ => b + t • (e - b)) (𝓝[>] 0) (𝓝 b) :=
        (Continuous.tendsto' (by fun_prop) 0 b (by simp)).mono_left nhdsWithin_le_nhds
      exact c.eventually ((isClosed_segment p q).isOpen_compl.mem_nhds m)
  have go : ∀ e p q : ℝ × ℝ, cross2 p q e ≠ 0 → (∀ f ∈ E, b ∈ segment ℝ f.1 f.2 → cross2 f.1 f.2 e ≠ 0) →
      ∃ y ∈ openSegment ℝ b e, y ∉ segment ℝ p q ∧ ∀ f ∈ E, y ∉ segment ℝ f.1 f.2 := by
    intro e p q k hE
    have all : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ f ∈ {f | f ∈ E}, b + t • (e - b) ∉ segment ℝ f.1 f.2 :=
      ((List.finite_toSet E).eventually_all).2 fun f m => near e _ _ (hE f m)
    obtain ⟨t, h1, h2, h3⟩ := ((near e p q fun _ => k).and (all.and (Ioo_mem_nhdsGT (zero_lt_one' ℝ)))).exists
    exact ⟨_, openSegment_eq_image' ℝ b e ▸ ⟨t, h3, rfl⟩, h1, h2⟩
  by_cases flat : ∀ f ∈ E, b ∈ segment ℝ f.1 f.2 → cross2 f.1 f.2 a ≠ 0
  · obtain ⟨y, h1, h2⟩ := go a b c (by simp only [cross2] at W ⊢; linarith) flat
    exact .inl ⟨y, openSegment_symm ℝ b a ▸ h1, h2⟩
  · push Not at flat
    obtain ⟨f, mf, fb, fa⟩ := flat
    obtain ⟨f1, f2, f0, r, -⟩ := h f mf
    refine .inr (go c a b W.ne' fun g mg gb gc => ?_)
    obtain ⟨g1, g2, g0, -, sg⟩ := h g mg
    obtain ⟨σ, s, r⟩ := r
    have fb0 := cross2_eq_zero_of_mem fb
    have gb0 := cross2_eq_zero_of_mem gb
    have off : cross2 f.1 f.2 g.1 ≠ 0 := fun k => by
      have l1 : cross2 g.1 b f.1 = 0 := cross2_eq_zero_of_line f0 k fb0 (by simp only [cross2]; ring)
      have l2 : cross2 g.1 b f.2 = 0 := cross2_eq_zero_of_line f0 k fb0 (by simp only [cross2]; ring)
      have l3 : cross2 g.1 b c = 0 := cross2_eq_zero_of_line g0 (by simp only [cross2]; ring) gb0 gc
      exact W.ne' (cross2_eq_zero_of_line f0 fa fb0 (cross2_eq_zero_of_line g1 l1 l2 l3))
    obtain ⟨z, h1, h2, h3⟩ := ((r b (mem_openSegment_of_ne_left_right f1 f2 fb)).and_frequently
      (frequently_pass (mem_openSegment_of_ne_left_right g1 g2 gb) fb0 (left_mem_segment ..) off (σ := σ)
        (by rcases s with rfl | rfl <;> norm_num))).exists
    exact h1 h2 (sg h3)

/-- Let the outline of straight sides `a b`, `b c` and `E` have a winding number that is nowhere negative, and let no
other side enter the ear `a b c`. Then the number is positive in the ear, but for the points of a thin set. -/
theorem one_le_turns {a b c : ℝ × ℝ} {K : Set (ℝ × ℝ)} (W : 0 < cross2 a b c) {E : List ((ℝ × ℝ) × (ℝ × ℝ))}
    (h : ∀ f ∈ E, f.1 ≠ b ∧ f.2 ≠ b ∧ f.1 ≠ f.2 ∧ Room f.1 f.2 K ∧ segment ℝ f.1 f.2 ⊆ K)
    (free : ∀ f ∈ E, ∀ x ∈ segment ℝ f.1 f.2, x ∉ core a b c)
    (r : Round (((a, b) :: (b, c) :: E).map straight)) {N : Set (ℝ × ℝ)} (hN : Thin N)
    (pos : ∀ z ∉ N, 0 ≤ turns (((a, b) :: (b, c) :: E).map straight) z) {x : ℝ × ℝ} (hx : x ∈ core a b c)
    (ox : x ∉ web (((a, b) :: (b, c) :: E).map straight)) :
    1 ≤ turns (((a, b) :: (b, c) :: E).map straight) x := by
  have good := good_ends ((a, b) :: (b, c) :: E)
  have ab : a ≠ b := fun e => W.ne' (by rw [e]; simp only [cross2]; ring)
  have bc : b ≠ c := fun e => W.ne' (by rw [e]; simp only [cross2]; ring)
  have thin := hN.union (thin_web good)
  have out : ∀ z ∈ core a b c, z ∉ curves (((a, b) :: (b, c) :: E).map straight) := by
    intro z hz k
    obtain ⟨p, mp, k⟩ := mem_iUnion₂.1 k
    obtain ⟨f, mf, rfl⟩ := List.mem_map.1 mp
    simp only [List.mem_cons] at mf
    rcases mf with rfl | rfl | mf
    · exact hz.1.ne' (cross2_eq_zero_of_mem k)
    · exact hz.2.1.ne' (cross2_eq_zero_of_mem k)
    · exact free f mf z k hz
  suffices k : ∃ w ∈ core a b c, w ∉ web (((a, b) :: (b, c) :: E).map straight) ∧
      1 ≤ turns (((a, b) :: (b, c) :: E).map straight) w by
    obtain ⟨w, hw, ow, k⟩ := k
    rwa [turns_eq_of_component good r ow ox
      ((convex_core a b c).isPreconnected.subset_connectedComponentIn hw (fun z hz => out z hz) hx)]
  -- Across an inner point of a side that is on no other the number is by one less.
  have step : ∀ p q y : ℝ × ℝ, p ≠ q → cross2 p q y = 0 → (∃ k : ℤ, ∀ᶠ z in 𝓝 y,
      z ∉ web (((a, b) :: (b, c) :: E).map straight) → turns (((a, b) :: (b, c) :: E).map straight) z =
        k + if 0 < cross2 p q z then 1 else 0) → (∀ᶠ z in 𝓝 y, 0 < cross2 p q z → z ∈ core a b c) →
      ∃ w ∈ core a b c, w ∉ web (((a, b) :: (b, c) :: E).map straight) ∧
        1 ≤ turns (((a, b) :: (b, c) :: E).map straight) w := by
    intro p q y ne h0 ⟨k, hk⟩ near
    obtain ⟨z, hz, e1, oz⟩ := thin.exists_of_mem_closure (isOpen_left p q (-1))
      (mem_closure_left ne h0 (by norm_num)) hk
    obtain ⟨w, hw, ⟨e2, cw⟩, ow⟩ := thin.exists_of_mem_closure (isOpen_left p q 1)
      (mem_closure_left ne h0 (by norm_num)) (hk.and near)
    rw [mem_union, not_or] at oz ow
    have hz : ¬ 0 < cross2 p q z := by simp only [mem_ofPred_eq] at hz; linarith
    have hw : 0 < cross2 p q w := by simp only [mem_ofPred_eq] at hw; linarith
    have e1 := e1 oz.2
    have e2 := e2 ow.2
    rw [ite_eq_right hz] at e1
    rw [ite_eq_left hw] at e2
    have := pos z oz.1
    exact ⟨w, cw hw, ow.2, by omega⟩
  have nearby : ∀ (p q : ℝ × ℝ) {y : ℝ × ℝ}, 0 < cross2 p q y → ∀ᶠ z in 𝓝 y, 0 < cross2 p q z := fun p q y hy =>
    (isOpen_lt continuous_const (continuous_cross2 p q)).mem_nhds hy
  rcases exists_alone W h with ⟨y, hy, o1, o2⟩ | ⟨y, hy, o1, o2⟩
  · have m := openSegment_subset_segment ℝ a b hy
    have y0 := cross2_eq_zero_of_mem m
    refine step a b y ab y0 (turns_beside_straight (l := []) (p := straight (a, b))
      (m := ((b, c) :: E).map straight) (good_ends ((b, c) :: E)) r rfl ?_ m ?_ ?_) ?_
    · intro q mq
      obtain ⟨f, mf, rfl⟩ := List.mem_map.1 mq
      rcases List.mem_cons.1 mf with rfl | mf
      exacts [o1, o2 f mf]
    · rintro rfl; exact ab (left_mem_openSegment_iff.1 hy)
    · rintro rfl; exact ab (right_mem_openSegment_iff.1 hy)
    · obtain ⟨u, v, u0, v0, uv, rfl⟩ := hy
      have e2 : 0 < cross2 b c (u • a + v • b) := by
        rw [cross2_combo uv, show cross2 b c b = 0 by simp only [cross2]; ring,
          show cross2 b c a = cross2 a b c by simp only [cross2]; ring]
        nlinarith [mul_pos u0 W]
      have e3 : 0 < cross2 c a (u • a + v • b) := by
        rw [cross2_combo uv, show cross2 c a a = 0 by simp only [cross2]; ring,
          show cross2 c a b = cross2 a b c by simp only [cross2]; ring]
        nlinarith [mul_pos v0 W]
      filter_upwards [nearby _ _ e2, nearby _ _ e3] with z z2 z3 z1 using ⟨z1, z2, z3⟩
  · have m := openSegment_subset_segment ℝ b c hy
    have y0 := cross2_eq_zero_of_mem m
    refine step b c y bc y0 (turns_beside_straight (l := [straight (a, b)]) (p := straight (b, c))
      (m := E.map straight) (good_ends ((a, b) :: E)) r rfl ?_ m ?_ ?_) ?_
    · intro q mq
      obtain ⟨f, mf, rfl⟩ := List.mem_map.1 (show q ∈ ((a, b) :: E).map straight from mq)
      rcases List.mem_cons.1 mf with rfl | mf
      exacts [o1, o2 f mf]
    · rintro rfl; exact bc (left_mem_openSegment_iff.1 hy)
    · rintro rfl; exact bc (right_mem_openSegment_iff.1 hy)
    · obtain ⟨u, v, u0, v0, uv, rfl⟩ := hy
      have e2 : 0 < cross2 a b (u • b + v • c) := by
        rw [cross2_combo uv, show cross2 a b b = 0 by simp only [cross2]; ring]
        nlinarith [mul_pos v0 W]
      have e3 : 0 < cross2 c a (u • b + v • c) := by
        rw [cross2_combo uv, show cross2 c a c = 0 by simp only [cross2]; ring,
          show cross2 c a b = cross2 a b c by simp only [cross2]; ring]
        nlinarith [mul_pos u0 W]
      filter_upwards [nearby _ _ e2, nearby _ _ e3] with z z2 z3 z1 using ⟨z2, z1, z3⟩

/-! ### The ear itself -/

/-- About a point strictly inside a triangle its three sides count one at most. -/
theorem crossing_core_le (a b c z : ℝ × ℝ) : crossing z a b + crossing z b c + crossing z c a ≤ 1 := by
  have val : ∀ p, above z p = 0 ∨ above z p = 1 := fun p => by unfold above; split_ifs <;> simp
  have k : ∀ p q, crossing z p q = above z q - above z p ∨ crossing z p q = 0 := fun p q => by
    unfold crossing; split_ifs <;> simp
  have := val a; have := val b; have := val c
  have := k a b; have := k b c; have := k c a
  omega

/-- About a point outside a triangle its three sides count zero. -/
theorem crossing_out {a b c z : ℝ × ℝ} (W : 0 < cross2 a b c) (h : z ∉ tri a b c) :
    crossing z a b + crossing z b c + crossing z c a = 0 := by
  have S : Solid.sides [a, b, c] = [(a, b), (b, c), (c, a)] := rfl
  have e : winding id [a, b, c] z = crossing z a b + crossing z b c + crossing z c a := by
    simp only [winding, loop, S, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, id]; ring
  rw [← e]
  refine winding_eq_zero_of_notMem (fun s ms p mp => ?_) fun k => h ?_
  · rw [S] at ms
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ms mp
    rcases ms with rfl | rfl | rfl <;> rcases mp with rfl | rfl | rfl <;> simp only [cross2, id] at W ⊢ <;> nlinarith
  · have k : ∀ s ∈ Solid.sides [a, b, c], 0 ≤ cross2 s.1 s.2 z := k
    rw [S] at k
    exact ⟨k (a, b) (by simp), k (b, c) (by simp), k (c, a) (by simp)⟩

/-! ### Outlines beside whose sides there is room -/

/-- There is room beside each side of the outline. -/
def Roomy (l : List Solid.P2) : Prop := ∀ f ∈ ends l, Room f.1 f.2 (trace pt2 l)

/-- The winding number of the outline is nowhere negative, but for the points of a thin set. -/
def NoLess (l : List Solid.P2) : Prop := ∃ N : Set (ℝ × ℝ), Thin N ∧ ∀ z ∉ N, 0 ≤ winding pt2 l z

theorem trace_eq_ends (l : List Solid.P2) : trace pt2 l = ⋃ f ∈ ends l, segment ℝ f.1 f.2 := by
  ext z
  simp only [mem_trace, ends, mem_iUnion, List.mem_map, exists_prop]
  constructor
  · rintro ⟨s, ms, hz⟩; exact ⟨_, ⟨s, ms, rfl⟩, hz⟩
  · rintro ⟨_, ⟨s, ms, rfl⟩, hz⟩; exact ⟨s, ms, hz⟩

theorem sides_rotate {α : Type} (l : List α) (k : ℕ) : Solid.sides (l.rotate k) = (Solid.sides l).rotate k := by
  have e : ∀ l : List α, Solid.sides l = l.zip (l.rotate 1) := fun l => by
    cases l with
    | nil => rfl
    | cons a l => rw [List.rotate_eq_drop_append_take (by simp)]; rfl
  rw [e, e, List.rotate_rotate, Nat.add_comm k 1, ← List.rotate_rotate]
  exact (List.zipWith_rotate_distrib _ _ _ k (by simp)).symm

theorem ends_rotate (l : List Solid.P2) (k : ℕ) : ends (l.rotate k) = (ends l).rotate k := by
  rw [ends, sides_rotate, List.map_rotate]; rfl

theorem trace_rotate (l : List Solid.P2) (k : ℕ) : trace pt2 (l.rotate k) = trace pt2 l := by
  simp only [trace_eq_ends, ends_rotate, List.mem_rotate]

theorem Roomy.rotate {l : List Solid.P2} (h : Roomy l) (k : ℕ) : Roomy (l.rotate k) := fun f m => by
  rw [ends_rotate, List.mem_rotate] at m
  rw [trace_rotate]
  exact h f m

theorem NoLess.of_loop {l l' : List Solid.P2} (h : NoLess l) (e : ∀ z, winding pt2 l' z = winding pt2 l z) :
    NoLess l' := by
  obtain ⟨N, hN, k⟩ := h
  exact ⟨N, hN, fun z hz => e z ▸ k z hz⟩

private theorem zip_ne {z : Solid.P2} : ∀ {l : List Solid.P2} {x : Solid.P2}, ((x :: l).map pt2).Nodup →
    pt2 z ∉ (x :: l).map pt2 → ∀ s ∈ (x :: l).zip (l ++ [z]), pt2 s.1 ≠ pt2 s.2
  | [], x, _, hz, s, ms => by
    obtain rfl := List.mem_singleton.1 ms
    exact fun e => hz (by simp [e])
  | y :: l, x, nd, hz, s, ms => by
    rw [List.map_cons, List.nodup_cons] at nd
    rcases List.mem_cons.1 ms with rfl | ms
    · exact fun e => nd.1 (by simp [e])
    · exact zip_ne nd.2 (fun k => hz (List.mem_cons_of_mem _ k)) s ms

/-- An outline of more than three points beside whose sides there is room, and whose winding number is nowhere negative,
is again such an outline when an ear that holds no other corner is cut off. -/
theorem Roomy.ear {a b c d : Solid.P2} {r : List Solid.P2} (fit : ∀ p ∈ a :: b :: c :: d :: r, FitP p)
    (nd : ((a :: b :: c :: d :: r).map pt2).Nodup) (h : Roomy (a :: b :: c :: d :: r))
    (pos : NoLess (a :: b :: c :: d :: r)) (W : 0 < Solid.left a b c)
    (out : ∀ p ∈ d :: r, ¬(0 ≤ Solid.left a b p ∧ 0 ≤ Solid.left b c p ∧ 0 ≤ Solid.left c a p)) :
    ((a :: c :: d :: r).map pt2).Nodup ∧ Roomy (a :: c :: d :: r) ∧ NoLess (a :: c :: d :: r) := by
  have fa := fit a (by simp)
  have fb := fit b (by simp)
  have fc := fit c (by simp)
  have W' : 0 < cross2 (pt2 a) (pt2 b) (pt2 c) := by
    by_contra n
    exact absurd W (not_lt.2 (left_spec fa fb fc ▸ sign_cast_nonpos_iff.2 (not_lt.1 n)))
  have out' : ∀ p ∈ d :: r, pt2 p ∉ tri (pt2 a) (pt2 b) (pt2 c) := fun p mp k => by
    have fp := fit p (by simp only [List.mem_cons] at mp ⊢; tauto)
    refine out p mp ?_
    rw [left_spec fa fb fp, left_spec fb fc fp, left_spec fc fa fp, sign_cast_nonneg_iff, sign_cast_nonneg_iff,
      sign_cast_nonneg_iff]
    exact k
  generalize hE : ((c :: d :: r).zip (d :: r ++ [a])).map (fun s => (pt2 s.1, pt2 s.2)) = E
  have e1 : ends (a :: b :: c :: d :: r) = (pt2 a, pt2 b) :: (pt2 b, pt2 c) :: E := by
    rw [← hE, ends, sides_cons]; rfl
  have e2 : ends (a :: c :: d :: r) = (pt2 a, pt2 c) :: E := by rw [← hE, ends, sides_cons]; rfl
  have r1 := round_straight (a :: b :: c :: d :: r)
  have w1 := winding_eq_turns (a :: b :: c :: d :: r)
  have w2 := winding_eq_turns (a :: c :: d :: r)
  have t1 := trace_eq_ends (a :: b :: c :: d :: r)
  have t2 := trace_eq_ends (a :: c :: d :: r)
  unfold Roomy at h ⊢
  rw [e1] at h r1 w1 t1
  rw [e2] at w2 t2 ⊢
  obtain ⟨N, hN, pos⟩ := pos
  have nd1 := nd
  rw [List.map_cons, List.nodup_cons, List.map_cons, List.nodup_cons] at nd
  obtain ⟨na, nb, nc⟩ := nd
  have seg : ∀ f ∈ (pt2 a, pt2 b) :: (pt2 b, pt2 c) :: E, segment ℝ f.1 f.2 ⊆ trace pt2 (a :: b :: c :: d :: r) :=
    fun f m => by rw [t1]; exact subset_iUnion₂_of_subset f m subset_rfl
  generalize trace pt2 (a :: b :: c :: d :: r) = K at h seg
  -- Each other side has an end outside the ear, and none at its tip.
  have at_ : ∀ f ∈ E, f.1 ≠ pt2 b ∧ f.2 ≠ pt2 b ∧ f.1 ≠ f.2 ∧ (f.1 ∉ tri (pt2 a) (pt2 b) (pt2 c) ∧
      (f.2 ∉ tri (pt2 a) (pt2 b) (pt2 c) ∨ f.2 = pt2 a ∨ f.2 = pt2 c) ∨ f.2 ∉ tri (pt2 a) (pt2 b) (pt2 c) ∧
      (f.1 ∉ tri (pt2 a) (pt2 b) (pt2 c) ∨ f.1 = pt2 a ∨ f.1 = pt2 c)) := by
    intro f mf
    rw [← hE] at mf
    obtain ⟨s, ms, rfl⟩ := List.mem_map.1 mf
    have ne := zip_ne nc (fun k => na (List.mem_cons_of_mem _ k)) s ms
    have ob : ∀ p ∈ c :: d :: r, pt2 p ≠ pt2 b := fun p mp e => nb (e ▸ List.mem_map_of_mem mp)
    have ab : pt2 a ≠ pt2 b := fun e => na (by simp [e])
    have m := List.of_mem_zip (a := s.1) (b := s.2) ms
    refine ⟨ob _ m.1, ?_, ne, ?_⟩
    · rcases List.mem_append.1 m.2 with k | k
      · exact ob _ (List.mem_cons_of_mem _ k)
      · rw [List.mem_singleton.1 k]; exact ab
    · rcases List.mem_cons.1 ms with rfl | ms
      · exact .inr ⟨out' d (by simp), .inr (.inr rfl)⟩
      · have m := List.of_mem_zip (a := s.1) (b := s.2) ms
        refine .inl ⟨out' _ m.1, ?_⟩
        rcases List.mem_append.1 m.2 with k | k
        · exact .inl (out' _ (List.mem_cons_of_mem _ k))
        · exact .inr (.inl (by rw [List.mem_singleton.1 k]))
  have rab := h (pt2 a, pt2 b) (by simp)
  have rbc := h (pt2 b, pt2 c) (by simp)
  have sab := seg (pt2 a, pt2 b) (by simp)
  have sbc := seg (pt2 b, pt2 c) (by simp)
  have inE : ∀ f ∈ E, f ∈ (pt2 a, pt2 b) :: (pt2 b, pt2 c) :: E := fun f m => by simp [m]
  have free : ∀ f ∈ E, ∀ x ∈ segment ℝ f.1 f.2, x ∉ core (pt2 a) (pt2 b) (pt2 c) := fun f m x hx k => by
    obtain ⟨-, -, -, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := at_ f m
    · exact Room.not_enter W' rab rbc (h f (inE f m)) sab sbc (seg f (inE f m)) h1 h2 hx k
    · exact Room.not_enter W' rab rbc (h f (inE f m)).symm sab sbc (segment_symm ℝ f.1 f.2 ▸ seg f (inE f m)) h1 h2
        (segment_symm ℝ f.1 f.2 ▸ hx) k
  have all : ∀ f ∈ E, f.1 ≠ pt2 b ∧ f.2 ≠ pt2 b ∧ f.1 ≠ f.2 ∧ Room f.1 f.2 K ∧ segment ℝ f.1 f.2 ⊆ K :=
    fun f m => ⟨(at_ f m).1, (at_ f m).2.1, (at_ f m).2.2.1, h f (inE f m), seg f (inE f m)⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [List.map_cons, List.nodup_cons]
    exact ⟨fun k => na (List.mem_cons_of_mem _ k), nc⟩
  · have sub : trace pt2 (a :: c :: d :: r) = (⋃ f ∈ E, segment ℝ f.1 f.2) ∪ segment ℝ (pt2 a) (pt2 c) := by
      rw [t2]; simp only [List.mem_cons, iUnion_iUnion_eq_or_left, union_comm]
    intro f mf
    rcases List.mem_cons.1 mf with rfl | mf
    · rw [sub]
      refine room_new W' fun x hx k => ?_
      obtain ⟨f, mf, hx⟩ := mem_iUnion₂.1 hx
      exact free f mf x hx k
    · obtain ⟨-, -, ne, k⟩ := at_ f mf
      refine ((h f (inE f mf)).across_ear W' sab sbc ne ?_ ?_ (free f mf)).mono ?_
      · exact k.elim (fun k => .inl k.1) fun k => k.2
      · exact k.elim (fun k => k.2) fun k => .inl k.1
      · rw [sub]
        exact union_subset_union_left _ (iUnion₂_subset fun f m => seg f (inE f m))
  · have ab : pt2 a ≠ pt2 b := fun e => na (by simp [e])
    have bc : pt2 b ≠ pt2 c := fun e => nb (by simp [e])
    have ca : pt2 c ≠ pt2 a := fun e => na (by simp [e])
    refine ⟨N ∪ web (((pt2 a, pt2 b) :: (pt2 b, pt2 c) :: E).map straight) ∪ {z | cross2 (pt2 c) (pt2 a) z = 0},
      (hN.union (thin_web (good_ends _))).union (thin_line ca), fun z hz => ?_⟩
    simp only [mem_union, not_or] at hz
    obtain ⟨⟨oN, ow⟩, o3⟩ := hz
    have p0 := pos z oN
    rw [w1] at p0
    have sum : winding pt2 (a :: c :: d :: r) z =
        turns (((pt2 a, pt2 b) :: (pt2 b, pt2 c) :: E).map straight) z -
          (crossing z (pt2 a) (pt2 b) + crossing z (pt2 b) (pt2 c) + crossing z (pt2 c) (pt2 a)) := by
      rw [w2]
      simp only [turns, List.map_cons, List.sum_cons, count_straight]
      rw [crossing_swap z (pt2 a) (pt2 c)]
      ring
    rw [sum]
    by_cases t : z ∈ tri (pt2 a) (pt2 b) (pt2 c)
    · have o1 : cross2 (pt2 a) (pt2 b) z ≠ 0 := fun e =>
        ow (mem_iUnion₂.2 ⟨straight (pt2 a, pt2 b), by simp, .inr ⟨ab, e⟩⟩)
      have o2 : cross2 (pt2 b) (pt2 c) z ≠ 0 := fun e =>
        ow (mem_iUnion₂.2 ⟨straight (pt2 b, pt2 c), by simp, .inr ⟨bc, e⟩⟩)
      have := one_le_turns W' all free r1 hN (fun z hz => w1 z ▸ pos z hz)
        (x := z) ⟨lt_of_le_of_ne t.1 o1.symm, lt_of_le_of_ne t.2.1 o2.symm, lt_of_le_of_ne t.2.2 (Ne.symm o3)⟩ ow
      have := crossing_core_le (pt2 a) (pt2 b) (pt2 c) z
      omega
    · rw [crossing_out W' t, sub_zero]
      exact p0

theorem noLess_short {l : List Solid.P2} (h : l.length < 3) : NoLess l :=
  ⟨∅, Thin.empty, fun z _ => (loop_short (steps_crossing z) h).ge⟩

/-- What is left when the kernel cuts ears off an outline beside whose sides there is room, and whose winding number is
nowhere negative: an outline whose winding number is nowhere negative. With the parts it makes up the outline. -/
theorem earParts_left : ∀ (fuel : ℕ) {l : List Solid.P2}, (∀ p ∈ l, FitP p) →
    (l.length < 3 ∨ (l.map pt2).Nodup ∧ Roomy l ∧ NoLess l) →
    ∃ r : List Solid.P2, (∀ p ∈ r, FitP p) ∧ NoLess r ∧
      ∀ {M : Type} [AddCommGroup M] {F : ℝ × ℝ → ℝ × ℝ → M}, Steps F →
        loop (fun a b => F (pt2 a) (pt2 b)) l =
          ((Solid.earParts fuel l).map (loop fun a b => F (pt2 a) (pt2 b))).sum +
            loop (fun a b => F (pt2 a) (pt2 b)) r
  | 0, l, fit, hl => ⟨l, fit, hl.elim noLess_short fun h => h.2.2, fun _ => by simp [Solid.earParts]⟩
  | fuel + 1, l, fit, hl => by
    have less : NoLess l := hl.elim noLess_short fun h => h.2.2
    have whole : Solid.earParts (fuel + 1) l = [] → ∃ r : List Solid.P2, (∀ p ∈ r, FitP p) ∧
        NoLess r ∧ ∀ {M : Type} [AddCommGroup M] {F : ℝ × ℝ → ℝ × ℝ → M}, Steps F →
          loop (fun a b => F (pt2 a) (pt2 b)) l =
            ((Solid.earParts (fuel + 1) l).map (loop fun a b => F (pt2 a) (pt2 b))).sum +
              loop (fun a b => F (pt2 a) (pt2 b)) r := fun e => ⟨l, fit, less, fun _ => by simp [e]⟩
    unfold Solid.earParts at whole ⊢
    split_ifs with short conv
    · exact ⟨l, fit, less, fun _ => by simp⟩
    · exact ⟨[], by simp, noLess_short (by simp), fun _ => by simp [loop_nil]⟩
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
    have fr : ∀ p ∈ l.rotate k, FitP p := fun p m => fit p (List.mem_rotate.1 m)
    have sum : ∀ {M : Type} [AddCommGroup M] (F : Solid.P2 → Solid.P2 → M), loop F l = loop F (l.rotate k) := by
      intro M _ F
      rw [List.rotate_eq_drop_append_take kl, ← loop_append_comm, List.take_append_drop]
    have hr : ((l.rotate k).map pt2).Nodup ∧ Roomy (l.rotate k) ∧ NoLess (l.rotate k) := by
      obtain ⟨h1, h2, h3⟩ := hl.resolve_left short
      exact ⟨by rw [List.map_rotate, List.nodup_rotate]; exact h1, h2.rotate k, h3.of_loop fun z => (sum _).symm⟩
    rw [← List.rotate_eq_drop_append_take kl] at hq
    revert hr fr sum
    generalize l.rotate k = l' at hq
    intro fr sum hr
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
    have next : (a :: c :: r).length < 3 ∨ ((a :: c :: r).map pt2).Nodup ∧ Roomy (a :: c :: r) ∧
        NoLess (a :: c :: r) := by
      cases r with
      | nil => exact .inl (by simp)
      | cons d r =>
        refine .inr (hr.2.1.ear fr hr.1 hr.2.2 test.1 fun p mp o => ?_)
        have := test.2 p mp
        simp only [ge_iff_le, o.1, o.2.1, o.2.2, not_true_eq_false, or_self] at this
    obtain ⟨s, fs, hs, add⟩ := earParts_left fuel fr' next
    refine ⟨s, fs, hs, fun {M} _ {F} h => ?_⟩
    rw [sum, List.map_cons, List.sum_cons, add_assoc, ← add h, loop_cons, loop_cons, loop_cons]
    simp only [along]
    rw [eq_neg_of_add_eq_zero_left (h.back (pt2 c) (pt2 a))]
    abel

end LeanKernel.Planar
