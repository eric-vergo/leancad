import Mathlib.Analysis.Convex.Topology
import Proofs.Loops

/-!
# The winding number of a polygon

In this file we define the winding number of a closed outline of straight sides about a point of the plane, by counting
the sides that cross the ray from the point along the first axis, and prove what the region of an outline needs of it.

A side counts where one of its ends is above the height of the point and the other is not, and it passes the ray to the
right of the point: with `1` where it goes up, and with `-1` where it goes down. So the count adds up along a line
(`steps_crossing`), and with it the winding number is the sum of those about the parts of a cut (`Proofs/Loops.lean`).

## Main definitions

* `LeanKernel.crossing`: the count of one side.
* `LeanKernel.winding`: the winding number of an outline about a point.
* `LeanKernel.trace`: the points on the sides of an outline.
* `LeanKernel.leftOf`: the points on the left of each side of an outline, or on it.

## Main statements

* `LeanKernel.winding_eventuallyEq`: off the outline, the winding number is locally constant.
* `LeanKernel.winding_eq_zero_of_lt`: it is zero about a point that a line separates from the outline.
* `LeanKernel.winding_nonneg`, `LeanKernel.winding_eq_zero_of_notMem`, `LeanKernel.winding_pos`: about a convex part
  that turns to the left, it is not negative, zero outside the part, and positive in its interior.
* `LeanKernel.interior_leftOf_nonempty`, `LeanKernel.closure_interior_leftOf`: a convex part that encloses some area has
  an interior, and is the closure of it.

## Tags

winding number, crossing number, polygon, convex polygon
-/

open Set Filter Topology

namespace LeanKernel

/-! ### The count of a side -/

/-- `1` where the point `p` is above the height of `y`, and `0` where it is not. -/
noncomputable def above (y p : ℝ × ℝ) : ℤ := if y.2 < p.2 then 1 else 0

/-- The count of the side from `a` to `b` about the point `y`: `1` where the side goes up through the ray from `y` along
the first axis, `-1` where it goes down through it, and `0` where it does not pass the ray. -/
noncomputable def crossing (y a b : ℝ × ℝ) : ℤ := if 0 < cross2 a b y * (b.2 - a.2) then above y b - above y a else 0

theorem crossing_eq_zero_of_above {y a b : ℝ × ℝ} (h : above y a = above y b) : crossing y a b = 0 := by
  simp [crossing, h]

theorem crossing_swap (y a b : ℝ × ℝ) : crossing y b a = -crossing y a b := by
  have e : cross2 b a y * (a.2 - b.2) = cross2 a b y * (b.2 - a.2) := by simp only [cross2]; ring
  simp only [crossing, e]
  split_ifs <;> ring

/-- A side whose ends are on two sides of the height of `y` has a point at that height, and on which side of `y`
that point is tells the sign that `crossing` asks for. -/
theorem exists_level {y a b : ℝ × ℝ} (h : above y a ≠ above y b) : b.2 - a.2 ≠ 0 ∧ ∃ t ∈ Icc (0 : ℝ) 1,
    y.2 = a.2 + t * (b.2 - a.2) ∧
      cross2 a b y * (b.2 - a.2) = (a.1 + t * (b.1 - a.1) - y.1) * ((b.2 - a.2) * (b.2 - a.2)) := by
  have ne : b.2 - a.2 ≠ 0 := fun e => h (by simp only [above, show b.2 = a.2 by linarith])
  have t : (y.2 - a.2) / (b.2 - a.2) * (b.2 - a.2) = y.2 - a.2 := div_mul_cancel₀ _ ne
  refine ⟨ne, (y.2 - a.2) / (b.2 - a.2), ?_, by linarith, ?_⟩
  · unfold above at h
    split_ifs at h with p q q
    · exact absurd rfl h
    · have : b.2 - a.2 < 0 := by linarith
      exact ⟨div_nonneg_of_nonpos (by linarith) this.le, (div_le_one_of_neg this).2 (by linarith)⟩
    · have : 0 < b.2 - a.2 := by linarith
      exact ⟨div_nonneg (by linarith) this.le, (div_le_one this).2 (by linarith)⟩
    · exact absurd rfl h
  · set s := (y.2 - a.2) / (b.2 - a.2)
    simp only [cross2, ← t]
    ring

/-- The count of a side about a point adds up along a line. -/
theorem steps_crossing (y : ℝ × ℝ) : Steps (crossing y) := by
  have pair : ∀ a b c : ℝ × ℝ, cross2 a b c = 0 → above y a ≠ above y b → above y b = above y c →
      crossing y a b = crossing y a c := by
    intro a b c l h e
    obtain ⟨n1, -⟩ := exists_level h
    obtain ⟨n2, -⟩ := exists_level (e ▸ h)
    have same : 0 < (b.2 - a.2) * (c.2 - a.2) := by
      unfold above at h e
      split_ifs at h e <;> try (exfalso; omega)
      · exact mul_pos_of_neg_of_neg (lt_of_le_of_ne (by linarith) n1) (lt_of_le_of_ne (by linarith) n2)
      · exact mul_pos (by linarith) (by linarith)
    have k : cross2 a b y * (b.2 - a.2) * ((c.2 - a.2) * (c.2 - a.2)) =
        cross2 a c y * (c.2 - a.2) * ((b.2 - a.2) * (b.2 - a.2)) := by
      simp only [cross2] at l ⊢
      linear_combination ((b.2 - a.2) * (c.2 - a.2) * (y.2 - a.2)) * l
    have iff : 0 < cross2 a b y * (b.2 - a.2) ↔ 0 < cross2 a c y * (c.2 - a.2) := by
      have p1 := mul_self_pos.2 n1
      have p2 := mul_self_pos.2 n2
      rw [← mul_pos_iff_of_pos_right p2, k, mul_pos_iff_of_pos_right p1]
    simp only [crossing, iff, e]
  refine ⟨fun a => crossing_eq_zero_of_above rfl, fun a b c l => ?_⟩
  have two : ∀ m n o : ℤ, (m = 0 ∨ m = 1) → (n = 0 ∨ n = 1) → (o = 0 ∨ o = 1) → m = n ∨ n = o ∨ m = o := by omega
  have val : ∀ p, above y p = 0 ∨ above y p = 1 := fun p => by unfold above; split_ifs <;> simp
  by_cases ab : above y a = above y b
  · by_cases bc : above y b = above y c
    · rw [crossing_eq_zero_of_above ab, crossing_eq_zero_of_above bc, crossing_eq_zero_of_above (ab.trans bc), add_zero]
    · rw [crossing_eq_zero_of_above ab, zero_add, ← neg_inj, ← crossing_swap, ← crossing_swap]
      exact pair c b a (by simp only [cross2] at l ⊢; linarith) (Ne.symm bc) ab.symm
  · by_cases bc : above y b = above y c
    · rw [crossing_eq_zero_of_above bc, add_zero]
      exact pair a b c l ab bc
    · have ac := ((two _ _ _ (val a) (val b) (val c)).resolve_left ab).resolve_left bc
      rw [crossing_eq_zero_of_above ac, crossing_swap y b a,
        pair b a c (by simp only [cross2] at l ⊢; linarith) (Ne.symm ab) ac, neg_add_cancel]

/-- About a point on the left of a side, or on it, the side does not count as negative. -/
theorem crossing_nonneg {y a b : ℝ × ℝ} (h : 0 ≤ cross2 a b y) : 0 ≤ crossing y a b := by
  unfold crossing
  split_ifs with k
  · have : 0 < b.2 - a.2 := by_contra fun n => by nlinarith [not_lt.1 n]
    unfold above
    split_ifs <;> first | (exfalso; linarith) | norm_num
  · exact le_rfl

/-! ### The winding number -/

variable {ι : Type} {pos : ι → ℝ × ℝ} {l : List ι}

/-- The winding number about `y` of the closed outline through the points of a list. -/
noncomputable def winding (pos : ι → ℝ × ℝ) (l : List ι) (y : ℝ × ℝ) : ℤ :=
  loop (fun a b => crossing y (pos a) (pos b)) l

/-- The points on the sides of the closed outline through the points of a list. -/
def trace (pos : ι → ℝ × ℝ) (l : List ι) : Set (ℝ × ℝ) := ⋃ s ∈ Solid.sides l, segment ℝ (pos s.1) (pos s.2)

theorem mem_trace {y : ℝ × ℝ} : y ∈ trace pos l ↔ ∃ s ∈ Solid.sides l, y ∈ segment ℝ (pos s.1) (pos s.2) := by
  simp [trace]

theorem isClosed_trace : IsClosed (trace pos l) :=
  (List.finite_toSet (Solid.sides l)).isClosed_biUnion fun s _ => by
    rw [← convexHull_pair]
    exact (Set.toFinite {pos s.1, pos s.2}).isClosed_convexHull ℝ

/-- The changes of a function along the sides of a closed outline add up to zero. -/
theorem loop_sub {M : Type*} [AddCommGroup M] (f : ι → M) (l : List ι) : loop (fun a b => f b - f a) l = 0 := by
  have k : ∀ (l : List ι) (a z : ι), along (fun a b => f b - f a) a l z = f z - f a := by
    intro l
    induction l with
    | nil => intro a z; rfl
    | cons b l ih => intro a z; simp only [along, ih]; abel
  cases l with
  | nil => rfl
  | cons a l => rw [loop_cons, k, sub_self]

/-- An outline and a point that a line separates from it have the winding number zero. -/
theorem winding_eq_zero_of_lt {y : ℝ × ℝ} {α β M : ℝ} (below : ∀ c ∈ l, α * (pos c).1 + β * (pos c).2 ≤ M)
    (hy : M < α * y.1 + β * y.2) : winding pos l y = 0 := by
  have side : ∀ s ∈ Solid.sides l, above y (pos s.1) ≠ above y (pos s.2) → ∃ X : ℝ, α * X < α * y.1 ∧
      (0 < cross2 (pos s.1) (pos s.2) y * ((pos s.2).2 - (pos s.1).2) ↔ y.1 < X) := by
    intro s ms h
    obtain ⟨ne, t, ht, e1, e2⟩ := exists_level h
    have b1 := below _ (mem_of_mem_sides ms).1
    have b2 := below _ (mem_of_mem_sides ms).2
    refine ⟨(pos s.1).1 + t * ((pos s.2).1 - (pos s.1).1), ?_, ?_⟩
    · have := mul_le_mul_of_nonneg_left b1 (sub_nonneg.2 ht.2)
      have := mul_le_mul_of_nonneg_left b2 ht.1
      rw [e1] at hy
      linarith
    · rw [e2, mul_pos_iff_of_pos_right (mul_self_pos.2 ne), sub_pos]
  rcases le_or_gt 0 α with a0 | a0
  · refine List.sum_eq_zero fun c hc => ?_
    obtain ⟨s, ms, rfl⟩ := List.mem_map.1 hc
    by_cases h : above y (pos s.1) = above y (pos s.2)
    · exact crossing_eq_zero_of_above h
    · obtain ⟨X, lt, i⟩ := side s ms h
      refine ite_eq_right fun k => ?_
      exact absurd (mul_le_mul_of_nonneg_left (i.1 k).le a0) (not_le.2 lt)
  · refine Eq.trans (congrArg List.sum (List.map_congr_left fun s ms => ?_)) (loop_sub (fun p => above y (pos p)) l)
    change crossing y (pos s.1) (pos s.2) = above y (pos s.2) - above y (pos s.1)
    by_cases h : above y (pos s.1) = above y (pos s.2)
    · rw [crossing_eq_zero_of_above h, h, sub_self]
    · obtain ⟨X, lt, i⟩ := side s ms h
      exact ite_eq_left (i.2 (by nlinarith))

/-- The points about which an outline has a winding number other than zero are bounded. -/
theorem isBounded_winding_ne_zero : Bornology.IsBounded {y | winding pos l y ≠ 0} := by
  obtain ⟨R, hR⟩ := ((l.finite_toSet.image pos).isBounded).subset_closedBall 0
  refine (Metric.isBounded_closedBall (x := (0 : ℝ × ℝ)) (r := R)).subset fun y hy => ?_
  have at_ : ∀ c ∈ l, |(pos c).1| ≤ R ∧ |(pos c).2| ≤ R := fun c hc => by
    have := hR ⟨c, hc, rfl⟩
    rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff] at this
    exact this
  by_contra n
  rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff, not_and_or, not_le, not_le, Real.norm_eq_abs,
    Real.norm_eq_abs, lt_abs, lt_abs] at n
  refine hy ?_
  rcases n with (n | n) | n | n
  · exact winding_eq_zero_of_lt (α := 1) (β := 0) (M := R) (fun c hc => by linarith [(abs_le.1 (at_ c hc).1).2])
      (by linarith)
  · exact winding_eq_zero_of_lt (α := -1) (β := 0) (M := R) (fun c hc => by linarith [(abs_le.1 (at_ c hc).1).1])
      (by linarith)
  · exact winding_eq_zero_of_lt (α := 0) (β := 1) (M := R) (fun c hc => by linarith [(abs_le.1 (at_ c hc).2).2])
      (by linarith)
  · exact winding_eq_zero_of_lt (α := 0) (β := -1) (M := R) (fun c hc => by linarith [(abs_le.1 (at_ c hc).2).1])
      (by linarith)

/-! ### The winding number off the outline -/

theorem above_eventuallyEq {y p : ℝ × ℝ} (h : p.2 ≠ y.2) : ∀ᶠ z in 𝓝 y, above z p = above y p := by
  rcases lt_or_gt_of_ne h with h | h
  · filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds h] with z hz
    simp only [above, not_lt.2 (le_of_lt hz), not_lt.2 h.le, ite_false]
  · filter_upwards [(isOpen_lt continuous_snd continuous_const).mem_nhds h] with z hz
    simp only [above, show z.2 < p.2 from hz, show y.2 < p.2 from h, ite_true]

/-- The height test of a point, counted only for the points to the right of `y`. -/
noncomputable def aboveRight (y z p : ℝ × ℝ) : ℤ := if y.1 < p.1 then above z p else 0

/-- Near a point `y` that is not on a side, the count of the side changes only as its ends to the right of `y` pass the
height of the point. -/
theorem crossing_eventuallyEq {y a b : ℝ × ℝ} (h : y ∉ segment ℝ a b) : ∀ᶠ z in 𝓝 y,
    crossing z a b - (aboveRight y z b - aboveRight y z a) =
      crossing y a b - (aboveRight y y b - aboveRight y y a) := by
  have on : ∀ t ∈ Icc (0 : ℝ) 1, y.2 = a.2 + t * (b.2 - a.2) → y.1 ≠ a.1 + t * (b.1 - a.1) := by
    intro t ht e2 e1
    refine h (segment_eq_image' ℝ a b ▸ ⟨t, ht, ?_⟩)
    exact Prod.ext (by simp [e1]) (by simp [e2])
  -- The sign that `crossing` asks for does not change near `y` where it is not zero there.
  have sgn : cross2 a b y * (b.2 - a.2) ≠ 0 → ∀ᶠ z in 𝓝 y,
      (0 < cross2 a b z * (b.2 - a.2) ↔ 0 < cross2 a b y * (b.2 - a.2)) := by
    intro ne
    have c : Continuous fun z => cross2 a b z * (b.2 - a.2) := by unfold cross2; fun_prop
    rcases lt_or_gt_of_ne ne with k | k
    · filter_upwards [(isOpen_lt c continuous_const).mem_nhds k] with z hz
      exact iff_of_false (not_lt.2 (le_of_lt hz)) (not_lt.2 k.le)
    · have m : y ∈ {z | 0 < cross2 a b z * (b.2 - a.2)} := k
      filter_upwards [(isOpen_lt continuous_const c).mem_nhds m] with z hz
      exact iff_of_true hz k
  by_cases ha : a.2 = y.2 <;> by_cases hb : b.2 = y.2
  · -- Both ends are at the height of `y`, and on the same side of it.
    have d : ∀ z, crossing z a b = 0 := fun z => crossing_eq_zero_of_above (by simp only [above, ha, hb])
    have s : y.1 < a.1 ↔ y.1 < b.1 := by
      by_contra n
      have ne : b.1 - a.1 ≠ 0 := fun e => n (by rw [show b.1 = a.1 by linarith])
      have t : (y.1 - a.1) / (b.1 - a.1) * (b.1 - a.1) = y.1 - a.1 := div_mul_cancel₀ _ ne
      refine on ((y.1 - a.1) / (b.1 - a.1)) ?_ (by rw [ha, hb]; ring) (by linarith)
      by_cases p : y.1 < a.1
      · have q : ¬ y.1 < b.1 := fun q => n (iff_of_true p q)
        have : b.1 - a.1 < 0 := by linarith
        exact ⟨div_nonneg_of_nonpos (by linarith) this.le, (div_le_one_of_neg this).2 (by linarith)⟩
      · have q : y.1 < b.1 := by_contra fun q => n (iff_of_false p q)
        have : 0 < b.1 - a.1 := by linarith
        exact ⟨div_nonneg (by linarith) this.le, (div_le_one this).2 (by linarith)⟩
    refine Eventually.of_forall fun z => ?_
    simp only [d, aboveRight, above, s, ha, hb, sub_self]
  · have ne : b.2 - a.2 ≠ 0 := fun e => hb (by linarith)
    have v : cross2 a b y * (b.2 - a.2) = (a.1 - y.1) * ((b.2 - a.2) * (b.2 - a.2)) := by
      simp only [cross2, ← ha]; ring
    have x : a.1 ≠ y.1 := fun e => on 0 ⟨le_rfl, zero_le_one⟩ (by linarith) (by linarith)
    have i : 0 < cross2 a b y * (b.2 - a.2) ↔ y.1 < a.1 := by
      rw [v, mul_pos_iff_of_pos_right (mul_self_pos.2 ne), sub_pos]
    filter_upwards [above_eventuallyEq hb, sgn (by rw [v]; exact mul_ne_zero (sub_ne_zero.2 x) (mul_self_pos.2 ne).ne')]
      with z z1 z2
    simp only [crossing, z2, i, aboveRight, z1]
    split_ifs <;> ring
  · have ne : b.2 - a.2 ≠ 0 := fun e => ha (by linarith)
    have v : cross2 a b y * (b.2 - a.2) = (b.1 - y.1) * ((b.2 - a.2) * (b.2 - a.2)) := by
      simp only [cross2, ← hb]; ring
    have x : b.1 ≠ y.1 := fun e => on 1 ⟨zero_le_one, le_rfl⟩ (by linarith) (by linarith)
    have i : 0 < cross2 a b y * (b.2 - a.2) ↔ y.1 < b.1 := by
      rw [v, mul_pos_iff_of_pos_right (mul_self_pos.2 ne), sub_pos]
    filter_upwards [above_eventuallyEq ha, sgn (by rw [v]; exact mul_ne_zero (sub_ne_zero.2 x) (mul_self_pos.2 ne).ne')]
      with z z1 z2
    simp only [crossing, z2, i, aboveRight, z1]
    split_ifs <;> ring
  · by_cases e : above y a = above y b
    · filter_upwards [above_eventuallyEq ha, above_eventuallyEq hb] with z z1 z2
      rw [crossing_eq_zero_of_above e, crossing_eq_zero_of_above (z1.trans (e.trans z2.symm))]
      simp only [aboveRight, z1, z2]
    · obtain ⟨ne, t, ht, e1, e2⟩ := exists_level e
      filter_upwards [above_eventuallyEq ha, above_eventuallyEq hb, sgn (by
        rw [e2]
        exact mul_ne_zero (sub_ne_zero.2 (on t ht e1).symm) (mul_self_pos.2 ne).ne')] with z z1 z2 z3
      simp only [crossing, z3, aboveRight, z1, z2]

theorem sum_map_sub {α M : Type*} [AddCommGroup M] (f g : α → M) (L : List α) :
    (L.map fun s => f s - g s).sum = (L.map f).sum - (L.map g).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp only [List.map_cons, List.sum_cons, ih]; abel

/-- Numbers that are not negative and add up to zero are zero. -/
theorem eq_zero_of_sum {α : Type*} {f : α → ℤ} {L : List α} (h : ∀ s ∈ L, 0 ≤ f s) (z : (L.map f).sum = 0) :
    ∀ s ∈ L, f s = 0 := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.map_cons, List.sum_cons] at z
    have h0 := h a (List.mem_cons_self ..)
    have hL := fun s m => h s (List.mem_cons_of_mem a m)
    have k : 0 ≤ (L.map f).sum := List.sum_nonneg fun c hc => by
      obtain ⟨s, ms, rfl⟩ := List.mem_map.1 hc
      exact hL s ms
    intro s ms
    rcases List.mem_cons.1 ms with rfl | ms
    · omega
    · exact ih hL (by omega) s ms

/-- Off the outline, the winding number is locally constant. -/
theorem winding_eventuallyEq {y : ℝ × ℝ} (h : y ∉ trace pos l) : ∀ᶠ z in 𝓝 y, winding pos l z = winding pos l y := by
  have k : ∀ᶠ z in 𝓝 y, ∀ s ∈ {s | s ∈ Solid.sides l}, _ :=
    ((List.finite_toSet (Solid.sides l)).eventually_all).2 fun s ms =>
      crossing_eventuallyEq (y := y) (a := pos s.1) (b := pos s.2) fun m => h (mem_trace.2 ⟨s, ms, m⟩)
  have form : ∀ z, winding pos l z = ((Solid.sides l).map fun s => crossing z (pos s.1) (pos s.2) -
      (aboveRight y z (pos s.2) - aboveRight y z (pos s.1))).sum := fun z => by
    have e := loop_sub (fun p => aboveRight y z (pos p)) l
    unfold loop at e
    rw [sum_map_sub, e, sub_zero]
    rfl
  filter_upwards [k] with z hz
  rw [form z, form y, List.map_congr_left hz]

/-- On a component of the points off the outline, the winding number has one value. -/
theorem winding_eq_of_mem_component {x y : ℝ × ℝ} (h : y ∈ connectedComponentIn (trace pos l)ᶜ x) :
    winding pos l y = winding pos l x := by
  have hx : x ∈ (trace pos l)ᶜ := connectedComponentIn_nonempty_iff.1 ⟨y, h⟩
  refine isPreconnected_connectedComponentIn.constant (fun z hz => ?_) h (mem_connectedComponentIn hx)
  have hz' := connectedComponentIn_subset _ _ hz
  exact (continuousAt_const.congr ((winding_eventuallyEq hz').mono fun _ e => e.symm)).continuousWithinAt

/-! ### A convex part -/

/-- The points on the left of each side of an outline, or on it. -/
def leftOf (pos : ι → ℝ × ℝ) (l : List ι) : Set (ℝ × ℝ) := {y | ∀ s ∈ Solid.sides l, 0 ≤ cross2 (pos s.1) (pos s.2) y}

theorem continuous_cross2 (a b : ℝ × ℝ) : Continuous (cross2 a b) := by unfold cross2; fun_prop

theorem isClosed_leftOf : IsClosed (leftOf pos l) := by
  have e : leftOf pos l = ⋂ s ∈ Solid.sides l, {y | 0 ≤ cross2 (pos s.1) (pos s.2) y} := by ext; simp [leftOf]
  rw [e]
  exact isClosed_iInter fun s => isClosed_iInter fun _ => isClosed_le continuous_const (continuous_cross2 _ _)

theorem convex_leftOf : Convex ℝ (leftOf pos l) := by
  intro x hx y hy a b ha hb ab s ms
  have k : cross2 (pos s.1) (pos s.2) (a • x + b • y) =
      a * cross2 (pos s.1) (pos s.2) x + b * cross2 (pos s.1) (pos s.2) y := by
    simp only [cross2, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    linear_combination (((pos s.2).1 - (pos s.1).1) * (pos s.1).2 - ((pos s.2).2 - (pos s.1).2) * (pos s.1).1) * ab
  rw [k]
  exact add_nonneg (mul_nonneg ha (hx s ms)) (mul_nonneg hb (hy s ms))

/-- About a point of the part, the winding number is not negative. -/
theorem winding_nonneg_of_mem {y : ℝ × ℝ} (h : y ∈ leftOf pos l) : 0 ≤ winding pos l y :=
  List.sum_nonneg fun c hc => by
    obtain ⟨s, ms, rfl⟩ := List.mem_map.1 hc
    exact crossing_nonneg (h s ms)

/-- About a point outside a convex part, the winding number is zero. -/
theorem winding_eq_zero_of_notMem {y : ℝ × ℝ}
    (conv : ∀ s ∈ Solid.sides l, ∀ c ∈ l, 0 ≤ cross2 (pos s.1) (pos s.2) (pos c)) (h : y ∉ leftOf pos l) :
    winding pos l y = 0 := by
  simp only [leftOf, mem_ofPred_eq, not_forall, not_le] at h
  obtain ⟨s, ms, lt⟩ := h
  refine winding_eq_zero_of_lt (α := (pos s.2).2 - (pos s.1).2) (β := -((pos s.2).1 - (pos s.1).1))
    (M := ((pos s.2).2 - (pos s.1).2) * (pos s.1).1 - ((pos s.2).1 - (pos s.1).1) * (pos s.1).2) (fun c hc => ?_) ?_
  · have := conv s ms c hc
    simp only [cross2] at this
    linarith
  · simp only [cross2] at lt
    linarith

theorem winding_nonneg {y : ℝ × ℝ} (conv : ∀ s ∈ Solid.sides l, ∀ c ∈ l, 0 ≤ cross2 (pos s.1) (pos s.2) (pos c)) :
    0 ≤ winding pos l y := by
  by_cases h : y ∈ leftOf pos l
  · exact winding_nonneg_of_mem h
  · exact (winding_eq_zero_of_notMem conv h).ge

/-- From a point in the interior of a set one can go a little way in each direction. -/
theorem exists_step {P : Set (ℝ × ℝ)} {y : ℝ × ℝ} (h : y ∈ interior P) (d : ℝ × ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ y + ε • d ∈ P := by
  have c : Tendsto (fun ε : ℝ => y + ε • d) (𝓝[>] 0) (𝓝 y) := by
    have : Continuous fun ε : ℝ => y + ε • d := by fun_prop
    exact (this.tendsto' 0 y (by simp)).mono_left nhdsWithin_le_nhds
  obtain ⟨ε, h1, h2⟩ := ((c.eventually (mem_interior_iff_mem_nhds.1 h)).and self_mem_nhdsWithin).exists
  exact ⟨ε, h2, h1⟩

/-- A function with one value at the two ends of each side has one value on the outline. -/
theorem eq_of_sides {β : Type*} (f : ι → β) {l : List ι} (h : ∀ s ∈ Solid.sides l, f s.1 = f s.2) :
    ∀ c ∈ l, ∀ d ∈ l, f c = f d := by
  have k : ∀ (l : List ι) (a z : ι), (∀ s ∈ (a :: l).zip (l ++ [z]), f s.1 = f s.2) → ∀ c ∈ a :: l, f c = f z := by
    intro l
    induction l with
    | nil => intro a z h c hc; obtain rfl := List.mem_singleton.1 hc; exact h (c, z) (by simp)
    | cons b l ih =>
      intro a z h c hc
      have r := ih b z fun s ms => h s (by simp [ms])
      rcases List.mem_cons.1 hc with rfl | hc
      · exact (h (c, b) (by simp)).trans (r b (by simp))
      · exact r c hc
  cases l with
  | nil => simp
  | cons a l =>
    rw [sides_cons] at h
    exact fun c hc d hd => (k l a a h c hc).trans (k l a a h d hd).symm

/-- A sum round an outline of numbers that are not negative is zero only where each of them is. -/
theorem eq_zero_of_loop {F : ι → ι → ℤ} (h : ∀ s ∈ Solid.sides l, 0 ≤ F s.1 s.2) (z : loop F l = 0) :
    ∀ s ∈ Solid.sides l, F s.1 s.2 = 0 := by
  unfold loop at z
  exact eq_zero_of_sum (f := fun s : ι × ι => F s.1 s.2) h z

/-- A function that does not go down along any side of a closed outline is flat along each. -/
theorem sides_flat {g : ι → ℤ} (h : ∀ s ∈ Solid.sides l, 0 ≤ g s.2 - g s.1) : ∀ s ∈ Solid.sides l, g s.1 = g s.2 :=
  fun s ms => (sub_eq_zero.1 (eq_zero_of_loop (F := fun a b => g b - g a) h (loop_sub g l) s ms)).symm

/-- A point in the interior of a convex part is strictly on the left of each side that goes up. -/
theorem cross2_pos_of_interior {y : ℝ × ℝ} (h : y ∈ interior (leftOf pos l)) {s : ι × ι} (ms : s ∈ Solid.sides l)
    (d : 0 < (pos s.2).2 - (pos s.1).2) : 0 < cross2 (pos s.1) (pos s.2) y := by
  obtain ⟨ε, ε0, k⟩ := exists_step h ((pos s.2).2 - (pos s.1).2, -((pos s.2).1 - (pos s.1).1))
  have k := k s ms
  have e : cross2 (pos s.1) (pos s.2) (y + ε • ((pos s.2).2 - (pos s.1).2, -((pos s.2).1 - (pos s.1).1))) =
      cross2 (pos s.1) (pos s.2) y - ε * (((pos s.2).2 - (pos s.1).2) * ((pos s.2).2 - (pos s.1).2)) -
        ε * (((pos s.2).1 - (pos s.1).1) * ((pos s.2).1 - (pos s.1).1)) := by
    simp only [cross2, Prod.fst_add, Prod.snd_add, Prod.smul_mk, smul_eq_mul]
    ring
  rw [e] at k
  linarith [mul_pos ε0 (mul_pos d d), mul_nonneg ε0.le (mul_self_nonneg ((pos s.2).1 - (pos s.1).1))]

/-- About a point in the interior of a convex part, a side that goes up past the height of the point counts one. -/
theorem crossing_of_up {y : ℝ × ℝ} (h : y ∈ interior (leftOf pos l)) {s : ι × ι} (ms : s ∈ Solid.sides l)
    (h1 : above y (pos s.1) < above y (pos s.2)) :
    crossing y (pos s.1) (pos s.2) = above y (pos s.2) - above y (pos s.1) := by
  have d : 0 < (pos s.2).2 - (pos s.1).2 := by
    unfold above at h1
    split_ifs at h1 with p q q
    · omega
    · omega
    · linarith
    · omega
  exact ite_eq_left (mul_pos (cross2_pos_of_interior h ms d) d)

/-- The corners of a convex part are not all on one side of the height of a point in its interior. -/
theorem not_level {y : ℝ × ℝ} (conv : ∀ s ∈ Solid.sides l, ∀ c ∈ l, 0 ≤ cross2 (pos s.1) (pos s.2) (pos c))
    (turn : ∃ a ∈ l, ∃ b ∈ l, ∃ c ∈ l, cross2 (pos a) (pos b) (pos c) ≠ 0) (h : y ∈ interior (leftOf pos l)) :
    (∃ c ∈ l, y.2 < (pos c).2) ∧ ∃ c ∈ l, ¬ y.2 < (pos c).2 := by
  constructor
  · by_contra n
    push Not at n
    obtain ⟨ε, ε0, k⟩ := exists_step h (0, 1)
    have b := convex_below conv turn k (α := 0) (β := 1) (M := y.2) fun c hc => by linarith [n c hc]
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_mk, smul_eq_mul] at b
    linarith
  · by_contra n
    push Not at n
    obtain ⟨ε, ε0, k⟩ := exists_step h (0, -1)
    have b := convex_below conv turn k (α := 0) (β := -1) (M := -y.2) fun c hc => by linarith [n c hc]
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_mk, smul_eq_mul] at b
    linarith

/-- About a point in the interior of a convex part that turns to the left, the winding number is positive. -/
theorem winding_pos {y : ℝ × ℝ} (conv : ∀ s ∈ Solid.sides l, ∀ c ∈ l, 0 ≤ cross2 (pos s.1) (pos s.2) (pos c))
    (turn : ∃ a ∈ l, ∃ b ∈ l, ∃ c ∈ l, cross2 (pos a) (pos b) (pos c) ≠ 0) (h : y ∈ interior (leftOf pos l)) :
    0 < winding pos l y := by
  refine lt_of_le_of_ne (winding_nonneg conv) fun z => ?_
  -- Each side counts zero, so none goes up past the height of `y`, and so none goes down past it.
  unfold winding at z
  have each := eq_zero_of_loop (F := fun a b => crossing y (pos a) (pos b))
    (fun s ms => crossing_nonneg (interior_subset h s ms)) z.symm
  have flat := sides_flat (g := fun p => -above y (pos p)) fun s ms => by
    by_contra n
    have k := crossing_of_up h ms (by omega)
    have e := each s ms
    omega
  obtain ⟨⟨a, ma, ha⟩, b, mb, hb⟩ := not_level conv turn h
  have := eq_of_sides (fun p => -above y (pos p)) flat a ma b mb
  simp only [above, ha, hb, ite_true, ite_false] at this
  omega

/-- A convex part with three points that are not on one line has an interior. -/
theorem interior_leftOf_nonempty (conv : ∀ s ∈ Solid.sides l, ∀ c ∈ l, 0 ≤ cross2 (pos s.1) (pos s.2) (pos c))
    (turn : ∃ a ∈ l, ∃ b ∈ l, ∃ c ∈ l, cross2 (pos a) (pos b) (pos c) ≠ 0) : (interior (leftOf pos l)).Nonempty := by
  obtain ⟨a, ma, b, mb, c, mc, ne⟩ := turn
  have at_ : ∀ p ∈ l, pos p ∈ leftOf pos l := fun p mp s ms => conv s ms p mp
  rw [convex_leftOf.interior_nonempty_iff_affineSpan_eq_top, eq_top_iff]
  intro y _
  have sub := subset_affineSpan ℝ (leftOf pos l)
  set A := affineSpan ℝ (leftOf pos l)
  have u : pos b - pos a ∈ A.direction := AffineSubspace.vsub_mem_direction (sub (at_ b mb)) (sub (at_ a ma))
  have v : pos c - pos a ∈ A.direction := AffineSubspace.vsub_mem_direction (sub (at_ c mc)) (sub (at_ a ma))
  have k := AffineSubspace.vadd_mem_of_mem_direction (add_mem
    (A.direction.smul_mem (cross2 (pos a) y (pos c) / cross2 (pos a) (pos b) (pos c)) u)
    (A.direction.smul_mem (cross2 (pos a) (pos b) y / cross2 (pos a) (pos b) (pos c)) v)) (sub (at_ a ma))
  convert k using 1
  have d := ne
  ext
  · simp only [vadd_eq_add, Prod.fst_add, Prod.smul_fst, Prod.fst_sub, smul_eq_mul]
    field_simp
    simp only [cross2]; ring
  · simp only [vadd_eq_add, Prod.snd_add, Prod.smul_snd, Prod.snd_sub, smul_eq_mul]
    field_simp
    simp only [cross2]; ring

/-- A convex part with three points that are not on one line is the closure of its interior. -/
theorem closure_interior_leftOf (conv : ∀ s ∈ Solid.sides l, ∀ c ∈ l, 0 ≤ cross2 (pos s.1) (pos s.2) (pos c))
    (turn : ∃ a ∈ l, ∃ b ∈ l, ∃ c ∈ l, cross2 (pos a) (pos b) (pos c) ≠ 0) :
    closure (interior (leftOf pos l)) = leftOf pos l := by
  rw [convex_leftOf.closure_interior_eq_closure_of_nonempty_interior (interior_leftOf_nonempty conv turn),
    isClosed_leftOf.closure_eq]

end LeanKernel
