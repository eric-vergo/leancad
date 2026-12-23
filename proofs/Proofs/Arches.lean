import Proofs.OutlineArea

/-!
# The winding number of an outline with curved sides

A curved side of an outline and its chord enclose a cap. In this file we count the winding number of a closed outline
with curved sides by its chords and its caps: it is that of the polygon of the chords, with `1` added in each cap of a
side that turns to the left, and `1` taken away in each cap of a side that turns to the right. On the chord of a cap the
two jumps cancel. So off the curved outline this count is locally constant, and we need no count of the points where a
ray meets a curved side.

It is so only away from a closed set with a dense complement (`Thin`), which holds the chords and the curves. That is
enough for regularized sets.

## Main definitions

* `LeanKernel.Planar.Thin`: a closed set that has points of its complement near each point.
* `LeanKernel.Planar.Arch`: a side of an outline with its two ends, its points, its cap and the way it turns.
* `LeanKernel.Planar.turns`: the winding number of an outline of such sides about a point.

## Main statements

* `LeanKernel.Planar.crossing_beside`: across a side the count of the side changes by one.
* `LeanKernel.Planar.turns_locally`: off the outline, the winding number is locally constant.
* `LeanKernel.Planar.turns_across`: across a curved side the winding number changes by one.

## Tags

winding number, crossing number, circular arc, regularized set
-/

open Set Filter Topology MeasureTheory

namespace LeanKernel.Planar

/-! ### Thin sets -/

/-- A closed set that has points of its complement near each point. -/
structure Thin {X : Type*} [TopologicalSpace X] (N : Set X) : Prop where
  closed : IsClosed N
  dense : Dense Nᶜ

section Thin

variable {X : Type*} [TopologicalSpace X] {N M S : Set X}

theorem Thin.empty : Thin (∅ : Set X) := ⟨isClosed_empty, by simp⟩

theorem Thin.union (h : Thin N) (k : Thin M) : Thin (N ∪ M) :=
  ⟨h.closed.union k.closed, by rw [compl_union]; exact h.dense.inter_of_isOpen_left k.dense h.closed.isOpen_compl⟩

theorem Thin.mono (h : Thin N) (k : M ⊆ N) (hM : IsClosed M) : Thin M := ⟨hM, h.dense.mono (compl_subset_compl.2 k)⟩

theorem Thin.biUnion {ι : Type*} {f : ι → Set X} : ∀ {l : List ι}, (∀ i ∈ l, Thin (f i)) → Thin (⋃ i ∈ l, f i)
  | [], _ => by simpa using Thin.empty
  | i :: l, h => by
    simp only [List.mem_cons, iUnion_iUnion_eq_or_left]
    exact (h i (List.mem_cons_self ..)).union (Thin.biUnion fun j m => h j (List.mem_cons_of_mem _ m))

/-- In each open set that is not empty there is a point off a thin set. -/
theorem Thin.exists_notMem (h : Thin N) {U : Set X} (hU : IsOpen U) (ne : U.Nonempty) : ∃ x ∈ U, x ∉ N :=
  h.dense.inter_open_nonempty U hU ne

theorem Thin.exists_of_eventually (h : Thin N) {y : X} {p : X → Prop} (hp : ∀ᶠ z in 𝓝 y, p z) : ∃ z, p z ∧ z ∉ N := by
  obtain ⟨U, sub, hU, m⟩ := eventually_nhds_iff.1 hp
  obtain ⟨x, hx, n⟩ := h.exists_notMem hU ⟨y, m⟩
  exact ⟨x, sub x hx, n⟩

/-- Near a point of the closure of an open set there are points of the open set off a thin set. -/
theorem Thin.exists_of_mem_closure (h : Thin N) {U : Set X} (hU : IsOpen U) {y : X} (hy : y ∈ closure U) {p : X → Prop}
    (hp : ∀ᶠ z in 𝓝 y, p z) : ∃ z ∈ U, p z ∧ z ∉ N := by
  obtain ⟨V, sub, hV, m⟩ := eventually_nhds_iff.1 hp
  obtain ⟨x, hx, n⟩ := h.exists_notMem (hV.inter hU) (mem_closure_iff.1 hy V hV m)
  exact ⟨x, hx.2, sub x hx.1, n⟩

/-- A function that has one value near each point of a connected set, but for the points of a thin set, has one value on
all of it, but for those points. -/
theorem Thin.exists_value (h : Thin N) (hS : IsPreconnected S) {f : X → ℤ}
    (loc : ∀ y ∈ S, ∃ k, ∀ᶠ z in 𝓝 y, z ∉ N → f z = k) : ∃ k, ∀ y ∈ S, ∀ᶠ z in 𝓝 y, z ∉ N → f z = k := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · exact ⟨0, by simp⟩
  have loc' : ∀ y, ∃ k, y ∈ S → ∀ᶠ z in 𝓝 y, z ∉ N → f z = k := fun y => by
    by_cases m : y ∈ S
    · exact (loc y m).imp fun _ k _ => k
    · exact ⟨0, fun k => absurd k m⟩
  choose g hg using loc'
  refine ⟨g x, fun y hy => ?_⟩
  have c : ContinuousOn g S := fun y hy => by
    have : ∀ᶠ z in 𝓝[S] y, g z = g y := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds (eventually_eventually_nhds.2 (hg y hy)), self_mem_nhdsWithin]
        with z hz hz'
      obtain ⟨w, ⟨h1, h2⟩, n⟩ := h.exists_of_eventually (hz.and (hg z hz'))
      exact (h2 n).symm.trans (h1 n)
    exact continuousWithinAt_const.congr_of_eventuallyEq this rfl
  rw [hS.constant c hx hy]
  exact hg y hy

end Thin

/-- A closed set of the plane is thin if from each of its points one can go straight out of it. -/
theorem thin_of_ray {S : Set (ℝ × ℝ)} (hS : IsClosed S) (h : ∀ z ∈ S, ∃ d : ℝ × ℝ, ∃ᶠ t : ℝ in 𝓝 0, z + t • d ∉ S) :
    Thin S := by
  refine ⟨hS, fun z => ?_⟩
  by_cases m : z ∈ S
  · obtain ⟨d, hd⟩ := h z m
    have c : Tendsto (fun t : ℝ => z + t • d) (𝓝 0) (𝓝 z) :=
      Continuous.tendsto' (by fun_prop) 0 z (by simp)
    exact mem_closure_iff_frequently.2 (c.frequently hd)
  · exact subset_closure m

/-- The line through two different points is thin. -/
theorem thin_line {a b : ℝ × ℝ} (ne : a ≠ b) : Thin {z | cross2 a b z = 0} := by
  refine thin_of_ray (isClosed_eq (continuous_cross2 a b) continuous_const) fun z hz =>
    ⟨(-(b.2 - a.2), b.1 - a.1), ?_⟩
  have p : 0 < (b.1 - a.1) * (b.1 - a.1) + (b.2 - a.2) * (b.2 - a.2) := by
    refine lt_of_le_of_ne (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) fun z => ne ?_
    have h1 := mul_self_nonneg (b.1 - a.1)
    have h2 := mul_self_nonneg (b.2 - a.2)
    have e1 := mul_self_eq_zero.1 (by linarith : (b.1 - a.1) * (b.1 - a.1) = 0)
    have e2 := mul_self_eq_zero.1 (by linarith : (b.2 - a.2) * (b.2 - a.2) = 0)
    exact Prod.ext (by linarith) (by linarith)
  have f : ∃ᶠ t : ℝ in 𝓝 0, t ≠ 0 := (frequently_nhdsWithin_iff (s := {0}ᶜ) (p := fun _ => True)).1
    (Eventually.frequently (by simp)) |>.mono fun _ h => h.2
  refine f.mono fun t t0 e => ?_
  simp only [mem_ofPred_eq, cross2, Prod.fst_add, Prod.snd_add, Prod.smul_mk, smul_eq_mul] at e hz
  refine mul_ne_zero t0 p.ne' ?_
  linear_combination e - hz

/-! ### The count of a side beside it -/

/-- Near a point of a side that is neither of its ends, the count of the side is by one larger on the left of the side
than on the right, but for the changes as its ends to the right of the point pass the height of the point. -/
theorem crossing_beside {y a b : ℝ × ℝ} (h : y ∈ segment ℝ a b) (ha : y ≠ a) (hb : y ≠ b) :
    ∃ k : ℤ, ∀ᶠ z in 𝓝 y, cross2 a b z ≠ 0 → crossing z a b - (aboveRight y z b - aboveRight y z a) =
      k + if 0 < cross2 a b z then 1 else 0 := by
  rw [segment_eq_image'] at h
  obtain ⟨t, ⟨t0, t1⟩, v⟩ := h
  have t0 : 0 < t := lt_of_le_of_ne t0 fun e => ha (by rw [← v, ← e]; simp)
  have t1 : t < 1 := lt_of_le_of_ne t1 fun e => hb (by rw [← v, e]; simp)
  have v1 : y.1 = a.1 + t * (b.1 - a.1) := by simp [← v]
  have v2 : y.2 = a.2 + t * (b.2 - a.2) := by simp [← v]
  rcases lt_trichotomy a.2 b.2 with e | e | e
  · have h1 : a.2 ≠ y.2 := by nlinarith
    have h2 : b.2 ≠ y.2 := by nlinarith
    refine ⟨-(if y.1 < b.1 then 1 else 0), ?_⟩
    filter_upwards [above_eventuallyEq h1, above_eventuallyEq h2] with z z1 z2 _
    have a1 : above y a = 0 := by unfold above; exact ite_eq_right (by nlinarith)
    have a2 : above y b = 1 := by unfold above; exact ite_eq_left (by nlinarith)
    simp only [crossing, aboveRight, z1, z2, a1, a2, mul_pos_iff_of_pos_right (sub_pos.2 e)]
    split_ifs <;> simp
  · have z0 : ∀ z, crossing z a b = 0 := fun z => crossing_eq_zero_of_above (by simp only [above, e])
    have c : ∀ z, cross2 a b z = (b.1 - a.1) * (z.2 - a.2) := fun z => by simp only [cross2, e]; ring
    simp only [z0, c, aboveRight, above, ← e]
    rcases lt_trichotomy a.1 b.1 with k | k | k
    · refine ⟨-1, Eventually.of_forall fun z hz => ?_⟩
      have ne : z.2 ≠ a.2 := fun q => hz (by rw [q]; ring)
      rw [ite_eq_left (by nlinarith : y.1 < b.1), ite_eq_right (by nlinarith : ¬ y.1 < a.1)]
      simp only [mul_pos_iff_of_pos_left (sub_pos.2 k), sub_pos]
      rcases lt_or_gt_of_ne ne with q | q
      · rw [ite_eq_left q, ite_eq_right q.not_gt]; simp
      · rw [ite_eq_right q.not_gt, ite_eq_left q]; simp
    · exact ⟨0, Eventually.of_forall fun z hz => absurd (by rw [k]; ring) hz⟩
    · refine ⟨0, Eventually.of_forall fun z hz => ?_⟩
      have ne : z.2 ≠ a.2 := fun q => hz (by rw [q]; ring)
      rw [ite_eq_right (by nlinarith : ¬ y.1 < b.1), ite_eq_left (by nlinarith : y.1 < a.1)]
      rcases lt_or_gt_of_ne ne with q | q
      · rw [ite_eq_left q, ite_eq_left (mul_pos_of_neg_of_neg (by linarith) (by linarith))]; simp
      · rw [ite_eq_right q.not_gt, ite_eq_right (by nlinarith)]; simp
  · have h1 : a.2 ≠ y.2 := by nlinarith
    have h2 : b.2 ≠ y.2 := by nlinarith
    refine ⟨(if y.1 < a.1 then 1 else 0) - 1, ?_⟩
    filter_upwards [above_eventuallyEq h1, above_eventuallyEq h2] with z z1 z2 ne
    have a1 : above y a = 1 := by unfold above; exact ite_eq_left (by nlinarith)
    have a2 : above y b = 0 := by unfold above; exact ite_eq_right (by nlinarith)
    simp only [crossing, aboveRight, z1, z2, a1, a2]
    have i : 0 < cross2 a b z * (b.2 - a.2) ↔ ¬ 0 < cross2 a b z := by
      have d := sub_neg.2 e
      rw [not_lt]
      refine ⟨fun q => ?_, fun q => mul_pos_of_neg_of_neg (lt_of_le_of_ne q ne) d⟩
      by_contra n
      nlinarith [not_le.1 n]
    simp only [i]
    split_ifs <;> simp

/-! ### Outlines with curved sides -/

/-- A side of an outline: its two ends, its points, the cap that it encloses with its chord, and the way it turns: `1`
where the cap is on the right of the chord, `-1` where it is on the left, and `0` for a straight side, which has no
cap. -/
structure Arch where
  a : ℝ × ℝ
  b : ℝ × ℝ
  curve : Set (ℝ × ℝ)
  cap : Set (ℝ × ℝ)
  turn : ℤ

namespace Arch

/-- What we ask of a side: its curve and its chord bound its cap, and beside the chord, off the curve, the cap is what
is on one side of the chord. -/
structure Good (p : Arch) : Prop where
  start_mem : p.a ∈ p.curve
  stop_mem : p.b ∈ p.curve
  thin : Thin p.curve
  edge : frontier p.cap ⊆ p.curve ∪ segment ℝ p.a p.b
  beside : ∀ y ∈ segment ℝ p.a p.b, y ∉ p.curve →
    (p.turn = 1 ∨ p.turn = -1) ∧ ∀ᶠ z in 𝓝 y, (z ∈ p.cap ↔ 0 ≤ -p.turn * cross2 p.a p.b z)
  bounded : Bornology.IsBounded p.cap

/-- The line of the chord of a side, where the side has two ends. -/
def line (p : Arch) : Set (ℝ × ℝ) := {z | p.a ≠ p.b ∧ cross2 p.a p.b z = 0}

theorem thin_line (p : Arch) : Thin p.line := by
  by_cases h : p.a = p.b
  · have : p.line = ∅ := by ext; simp [line, h]
    rw [this]; exact Thin.empty
  · have : p.line = {z | cross2 p.a p.b z = 0} := by ext; simp [line, h]
    rw [this]; exact Planar.thin_line h

open Classical in
/-- The count of a side about a point: that of its chord, and the way it turns where the point is in its cap. -/
noncomputable def count (p : Arch) (z : ℝ × ℝ) : ℤ := crossing z p.a p.b + if z ∈ p.cap then p.turn else 0

/-- The change of the count of a side as its ends to the right of `y` pass the height of `z`. -/
noncomputable def drift (p : Arch) (y z : ℝ × ℝ) : ℤ := aboveRight y z p.b - aboveRight y z p.a

open Classical in
/-- Off the curve of a side, its count is locally constant but for its drift. -/
theorem Good.count_locally {p : Arch} (h : p.Good) {y : ℝ × ℝ} (hy : y ∉ p.curve) :
    ∃ k, ∀ᶠ z in 𝓝 y, z ∉ p.line → p.count z - p.drift y z = k := by
  by_cases m : y ∈ segment ℝ p.a p.b
  · have ha : y ≠ p.a := fun e => hy (e ▸ h.start_mem)
    have hb : y ≠ p.b := fun e => hy (e ▸ h.stop_mem)
    have ne : p.a ≠ p.b := fun e => ha (by rw [← e, segment_same] at m; exact m)
    obtain ⟨k, hk⟩ := crossing_beside m ha hb
    obtain ⟨t, c⟩ := h.beside y m hy
    refine ⟨k + if p.turn = 1 then 1 else 0, ?_⟩
    filter_upwards [hk, c] with z h1 h2 hz
    have nz : cross2 p.a p.b z ≠ 0 := fun e => hz ⟨ne, e⟩
    have h1 := h1 nz
    unfold drift count
    rw [add_sub_right_comm, h1]
    simp only [h2]
    rcases t with t | t <;> rcases lt_or_gt_of_ne nz with q | q <;> simp [t, q, q.not_gt, q.le, not_le.2 q]
  · have c : ∀ᶠ z in 𝓝 y, (z ∈ p.cap ↔ y ∈ p.cap) := by
      have n : y ∉ frontier p.cap := fun k => (h.edge k).elim hy m
      by_cases i : y ∈ p.cap
      · have : y ∈ interior p.cap := by_contra fun q => n ⟨subset_closure i, q⟩
        filter_upwards [mem_interior_iff_mem_nhds.1 this] with z hz using iff_of_true hz i
      · have : y ∉ closure p.cap := fun q => n ⟨q, fun r => i (interior_subset r)⟩
        filter_upwards [isClosed_closure.isOpen_compl.mem_nhds this] with z hz
        exact iff_of_false (fun r => hz (subset_closure r)) i
    refine ⟨crossing y p.a p.b - (aboveRight y y p.b - aboveRight y y p.a) + if y ∈ p.cap then p.turn else 0, ?_⟩
    filter_upwards [crossing_eventuallyEq m, c] with z h1 h2 _
    unfold drift count
    rw [add_sub_right_comm, h1]
    simp only [h2]

end Arch

variable {ps : List Arch}

/-- The winding number of an outline of such sides about a point. -/
noncomputable def turns (ps : List Arch) (z : ℝ × ℝ) : ℤ := (ps.map (·.count z)).sum

/-- The points of an outline. -/
def curves (ps : List Arch) : Set (ℝ × ℝ) := ⋃ p ∈ ps, p.curve

/-- The points of an outline and of the lines of its chords. -/
def web (ps : List Arch) : Set (ℝ × ℝ) := ⋃ p ∈ ps, (p.curve ∪ p.line)

/-- The sides go round: the changes of a function from the start of a side to its end add up to zero. -/
def Round (ps : List Arch) : Prop := ∀ f : ℝ × ℝ → ℤ, (ps.map fun p => f p.b - f p.a).sum = 0

theorem thin_web (h : ∀ p ∈ ps, p.Good) : Thin (web ps) := Thin.biUnion fun p m => (h p m).thin.union p.thin_line

theorem curves_subset_web : curves ps ⊆ web ps := iUnion₂_mono fun _ _ => subset_union_left

theorem isClosed_curves (h : ∀ p ∈ ps, p.Good) : IsClosed (curves ps) := (Thin.biUnion fun p m => (h p m).thin).closed

theorem sum_locally {y : ℝ × ℝ} : ∀ {l : List Arch}, (∀ p ∈ l, p.Good ∧ y ∉ p.curve) →
    ∃ k, ∀ᶠ z in 𝓝 y, z ∉ web l → (l.map fun p => p.count z - p.drift y z).sum = k
  | [], _ => ⟨0, by simp⟩
  | p :: l, h => by
    obtain ⟨k, hk⟩ := sum_locally fun q m => h q (List.mem_cons_of_mem p m)
    obtain ⟨j, hj⟩ := (h p (List.mem_cons_self ..)).1.count_locally (h p (List.mem_cons_self ..)).2
    refine ⟨j + k, ?_⟩
    filter_upwards [hk, hj] with z h1 h2 hz
    simp only [web, List.mem_cons, iUnion_iUnion_eq_or_left, mem_union, not_or] at hz
    rw [List.map_cons, List.sum_cons, h1 hz.2, h2 hz.1.2]

theorem turns_eq_sum (r : Round ps) (y z : ℝ × ℝ) : turns ps z = (ps.map fun p => p.count z - p.drift y z).sum := by
  have e := r (aboveRight y z)
  have k := Multiset.sum_map_sub (m := (ps : Multiset Arch)) (f := fun p => p.count z) (g := fun p => p.drift y z)
  simp only [Multiset.map_coe, Multiset.sum_coe] at k
  rw [k]
  unfold Arch.drift turns
  rw [e, sub_zero]

/-- Off the outline, the winding number is locally constant, but for the points of the web. -/
theorem turns_locally (h : ∀ p ∈ ps, p.Good) (r : Round ps) {y : ℝ × ℝ} (hy : y ∉ curves ps) :
    ∃ k, ∀ᶠ z in 𝓝 y, z ∉ web ps → turns ps z = k := by
  simp only [turns_eq_sum r y]
  exact sum_locally fun p m => ⟨h p m, fun k => hy (mem_iUnion₂.2 ⟨p, m, k⟩)⟩

/-- Near a point of one side alone, the winding number changes as the count of that side does. -/
theorem turns_beside {p : Arch} {l m : List Arch} (h : ∀ q ∈ l ++ m, q.Good) (r : Round (l ++ p :: m)) {y : ℝ × ℝ}
    (hy : ∀ q ∈ l ++ m, y ∉ q.curve) :
    ∃ k, ∀ᶠ z in 𝓝 y, z ∉ web (l ++ p :: m) → turns (l ++ p :: m) z = k + (p.count z - p.drift y z) := by
  obtain ⟨k, hk⟩ := sum_locally fun q n => ⟨h q n, hy q n⟩
  refine ⟨k, hk.mono fun z hz n => ?_⟩
  have sub : web (l ++ m) ⊆ web (l ++ p :: m) := iUnion₂_subset fun q n => by
    refine subset_iUnion₂_of_subset q ?_ subset_rfl
    simp only [List.mem_append, List.mem_cons] at n ⊢
    tauto
  rw [turns_eq_sum r y, ← hz fun k => n (sub k)]
  simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons]
  abel

/-- Across a curved side the winding number changes by one: near a point of one curved side alone that is not on its
chord, it is by `turn` larger in the cap than outside it. -/
theorem turns_across {p : Arch} {l m : List Arch} (h : ∀ q ∈ l ++ p :: m, q.Good) (r : Round (l ++ p :: m)) {y : ℝ × ℝ}
    (hy : ∀ q ∈ l ++ m, y ∉ q.curve) (off : y ∉ segment ℝ p.a p.b) :
    ∃ k, ∀ᶠ z in 𝓝 y, z ∉ web (l ++ p :: m) →
      (z ∈ p.cap → turns (l ++ p :: m) z = k + p.turn) ∧ (z ∉ p.cap → turns (l ++ p :: m) z = k) := by
  obtain ⟨k, hk⟩ := turns_beside (fun q n => h q (by
    rcases List.mem_append.1 n with n | n
    · exact List.mem_append_left _ n
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ n))) r hy
  refine ⟨k + (crossing y p.a p.b - (aboveRight y y p.b - aboveRight y y p.a)), ?_⟩
  filter_upwards [hk, crossing_eventuallyEq off] with z h1 h2 n
  have h1 := h1 n
  have e : p.count z - p.drift y z = crossing z p.a p.b - (aboveRight y z p.b - aboveRight y z p.a) +
      (p.count z - crossing z p.a p.b) := by unfold Arch.drift; ring
  rw [e, h2] at h1
  constructor <;> intro c <;> rw [h1] <;> simp only [Arch.count, c, ite_true, ite_false] <;> ring

/-- Across a straight side the winding number changes by one: near a point of one straight side alone that is neither of
its ends, it is by one larger on the left than on the right. -/
theorem turns_beside_straight {p : Arch} {l m : List Arch} (h : ∀ q ∈ l ++ m, q.Good) (r : Round (l ++ p :: m))
    (cap : p.cap = ∅) {y : ℝ × ℝ} (hy : ∀ q ∈ l ++ m, y ∉ q.curve) (on : y ∈ segment ℝ p.a p.b) (ha : y ≠ p.a)
    (hb : y ≠ p.b) : ∃ k, ∀ᶠ z in 𝓝 y, z ∉ web (l ++ p :: m) →
      turns (l ++ p :: m) z = k + if 0 < cross2 p.a p.b z then 1 else 0 := by
  obtain ⟨k, hk⟩ := turns_beside h r hy
  obtain ⟨j, hj⟩ := crossing_beside on ha hb
  have ne : p.a ≠ p.b := fun e => ha (by rw [← e, segment_same] at on; exact on)
  refine ⟨k + j, ?_⟩
  filter_upwards [hk, hj] with z h1 h2 n
  have off : cross2 p.a p.b z ≠ 0 := fun e => n (mem_iUnion₂.2 ⟨p, by simp, .inr ⟨ne, e⟩⟩)
  rw [h1 n, add_assoc, ← h2 off]
  simp [Arch.count, Arch.drift, cap]

end LeanKernel.Planar
