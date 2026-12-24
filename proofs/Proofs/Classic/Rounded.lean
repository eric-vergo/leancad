import Proofs.Classic.Pappus
import Proofs.Classic.Ring
import Proofs.RevolvedCircle

/-!
# Two outlines with a round side, revolved

In this file we work out the volumes of two revolved outlines as numbers: half a disc with its straight side on the axis, which gives a
ball, and a washer whose inner side is round.

Each outline is the boundary of a convex region, which is given by a convex function `g` as the points where `g ≤ 0`. The boundary of such
a region is where `g = 0` (`Classic.frontier_convex_le`), and an outline that is the boundary of a convex region encloses it
(`Spec.region_eq_of_convex`). At each height the region goes from one distance from the axis to another, and the solid has for its
section there the annulus between the two (`Classic.volume_between`).

## Main statements

* `LeanKernel.Classic.volume_between`: the volume of the region between two curves, turned about the z axis.
* `LeanKernel.Classic.region_halfDisc`, `LeanKernel.Classic.region_washer`: what the two outlines enclose.
* `LeanKernel.Classic.volume_halfDisc`, `LeanKernel.Classic.volume_washer`: `32 / 3 * π`, and `92 / 3 * π + 3 * π ^ 2`.

## Tags

solid of revolution, volume, half disc, washer, convex function
-/

open MeasureTheory Set
open scoped RealInnerProductSpace

namespace LeanKernel.Classic

/-- The region between two curves `ρ = u z` and `ρ = v z`, from the height `lo` to the height `hi`, turned about the z axis. -/
theorem volume_between {lo hi : ℝ} (h : lo ≤ hi) {u v : ℝ → ℝ} (cu : Continuous u) (cv : Continuous v) (u0 : ∀ t ∈ Icc lo hi, 0 ≤ u t)
    (uv : ∀ t ∈ Icc lo hi, u t ≤ v t) : volume (Solid.axial ⁻¹' {p | p.2 ∈ Icc lo hi ∧ p.1 ∈ Icc (u p.2) (v p.2)}) =
      ENNReal.ofReal (Real.pi * ∫ t in lo..hi, (v t ^ 2 - u t ^ 2)) := by
  let P : Set (ℝ × ℝ) := {z | z.1 ∈ Icc lo hi ∧ √z.2 ∈ Icc (u z.1) (v z.1)}
  have hP : MeasurableSet P := by
    have h1 : IsClosed {z : ℝ × ℝ | z.1 ∈ Icc lo hi} := isClosed_Icc.preimage continuous_fst
    have h2 : IsClosed {z : ℝ × ℝ | u z.1 ≤ √z.2} := isClosed_le (by fun_prop) (by fun_prop)
    have h3 : IsClosed {z : ℝ × ℝ | √z.2 ≤ v z.1} := isClosed_le (by fun_prop) (by fun_prop)
    exact (h1.inter (h2.inter h3)).measurableSet
  have e : Solid.axial ⁻¹' {p | p.2 ∈ Icc lo hi ∧ p.1 ∈ Icc (u p.2) (v p.2)} =
      {x : Space | (⟪EuclideanSpace.single 2 1, x - 0⟫, ‖x - 0‖ ^ 2 - ⟪EuclideanSpace.single 2 1, x - 0⟫ ^ 2) ∈ P} := by
    ext x
    have n : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp only [Real.norm_eq_abs, sq_abs]
    simp only [mem_preimage, mem_ofPred_eq, Solid.axial, sub_zero, EuclideanSpace.inner_single_left, map_one, one_mul, n,
      add_sub_cancel_right, P]
  have slice : ∀ t ∈ Icc lo hi, Prod.mk t ⁻¹' (P ∩ {z | 0 ≤ z.2}) = Icc (u t ^ 2) (v t ^ 2) := fun t ht => by
    ext s
    have v0 := (u0 t ht).trans (uv t ht)
    constructor
    · rintro ⟨⟨-, h1, h2⟩, h0⟩
      have h0 : 0 ≤ s := h0
      rw [← Real.sq_sqrt h0]
      exact ⟨pow_le_pow_left₀ (u0 t ht) h1 2, pow_le_pow_left₀ (Real.sqrt_nonneg s) h2 2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨ht, Real.le_sqrt_of_sq_le h1, (Real.sqrt_le_left v0).2 h2⟩, (sq_nonneg _).trans h1⟩
  have n1 : ‖(EuclideanSpace.single 2 1 : Space)‖ = 1 := by simp
  have cf : ContinuousOn (fun t => v t ^ 2 - u t ^ 2) (Icc lo hi) := ((cv.pow 2).sub (cu.pow 2)).continuousOn
  have none : ∀ t ∉ Icc lo hi, Prod.mk t ⁻¹' (P ∩ {z | 0 ≤ z.2}) = ∅ := fun t ht => by
    refine eq_empty_of_forall_notMem fun y k => ht ?_
    have k : (t ∈ Icc lo hi ∧ √y ∈ Icc (u t) (v t)) ∧ 0 ≤ y := k
    exact k.1.1
  have area : volume (P ∩ {z | 0 ≤ z.2}) = ENNReal.ofReal (∫ t in lo..hi, (v t ^ 2 - u t ^ 2)) :=
    volume_eq_integral_slices (hP.inter (measurableSet_le measurable_const measurable_snd)) h cf
      (fun t ht => sub_nonneg.2 (pow_le_pow_left₀ (u0 t ht) (uv t ht) 2))
      (fun t ht => by rw [slice t ht, Real.volume_Icc]) (fun t ht => by rw [none t ht, measure_empty])
  rw [e, Slices.volume_round finrank_euclideanSpace_fin n1 0 hP, area, ← ENNReal.ofReal_mul Real.pi_pos.le]

/-- Where a continuous convex function is below zero somewhere, the boundary of the points where it is at most zero is where it is zero. -/
theorem frontier_convex_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : E → ℝ} (cg : Continuous g) (vg : ConvexOn ℝ univ g)
    {c : E} (hc : g c < 0) : frontier {x | g x ≤ 0} = {x | g x = 0} := by
  rw [(isClosed_le cg continuous_const).frontier_eq]
  ext x
  constructor
  · rintro ⟨h, k⟩
    refine le_antisymm h (not_lt.1 fun l => k ?_)
    exact interior_maximal (fun y hy => le_of_lt (show g y < 0 from hy)) (isOpen_lt cg continuous_const) l
  · intro h
    have h : g x = 0 := h
    refine ⟨h.le, fun k => ?_⟩
    -- A little farther from `c` than `x` the function would still be at most zero.
    have lim : Filter.Tendsto (fun e : ℝ => x + e • (x - c)) (nhdsWithin 0 (Ioi 0)) (nhds x) := by
      have : Continuous fun e : ℝ => x + e • (x - c) := by fun_prop
      have := this.tendsto 0
      rw [zero_smul, add_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    obtain ⟨e, he, e0⟩ := ((lim.eventually (isOpen_interior.mem_nhds k)).and self_mem_nhdsWithin).exists
    have e0 : 0 < e := e0
    have he : g (x + e • (x - c)) ≤ 0 := interior_subset he
    have p : 0 < 1 + e := by linarith
    have v := vg.2 (mem_univ c) (mem_univ (x + e • (x - c))) (show 0 ≤ e / (1 + e) by positivity) (show 0 ≤ 1 / (1 + e) by positivity)
      (by field_simp; ring)
    have eq : (e / (1 + e)) • c + (1 / (1 + e)) • (x + e • (x - c)) = x := by
      have w : 1 / (1 + e) * (1 + e) = 1 := one_div_mul_cancel p.ne'
      rw [div_eq_mul_one_div e]
      generalize 1 / (1 + e) = w' at w
      calc _ = (w' * (1 + e)) • x := by module
        _ = x := by rw [w, one_smul]
    rw [eq, h, smul_eq_mul, smul_eq_mul] at v
    have a : e / (1 + e) * g c < 0 := mul_neg_of_pos_of_neg (by positivity) hc
    have b : 1 / (1 + e) * g (x + e • (x - c)) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) he
    linarith

/-- Half a circle, drawn counterclockwise between the two points that are straight below and straight above its centre: `σ` is `-1` where it
starts below, and then it is the half farther from the axis, and `1` where it starts above. -/
theorem legPoints_half {a : ℝ × ℝ} {c b : Solid.P2} {r σ : ℝ} (hr : 0 < r) (hσ : σ ^ 2 = 1) (ha : a = Spec.pt2 c + (0, σ * r))
    (hb : Spec.pt2 b = Spec.pt2 c - (0, σ * r)) : Spec.legPoints a (.arc c true b) =
      {q | (q.1 - (Spec.pt2 c).1) ^ 2 + (q.2 - (Spec.pt2 c).2) ^ 2 = r ^ 2 ∧ σ * (q.1 - (Spec.pt2 c).1) ≤ 0} := by
  have σ0 : σ ≠ 0 := by rintro rfl; norm_num at hσ
  have turned : ∀ θ : ℝ, Spec.pt2 c + Spec.rot (1 * θ) (a - Spec.pt2 c) =
      ((Spec.pt2 c).1 - σ * r * Real.sin θ, (Spec.pt2 c).2 + σ * r * Real.cos θ) := fun θ => by
    rw [ha, add_sub_cancel_left, one_mul]
    ext <;> simp only [Spec.rot, Prod.fst_add, Prod.snd_add] <;> ring
  ext q
  simp only [Spec.legPoints, ite_true, turned, mem_ofPred_eq]
  constructor
  · rintro ⟨Θ, ⟨Θ0, Θ1⟩, stop, θ, ⟨θ0, θ1⟩, rfl⟩
    have half : Real.cos Θ = -1 := by
      rw [hb] at stop
      have := congrArg Prod.snd stop
      simp only [Prod.snd_sub] at this
      have : σ * r * (Real.cos Θ + 1) = 0 := by linarith
      rcases mul_eq_zero.1 this with z | z
      · exact absurd z (mul_ne_zero σ0 hr.ne')
      · linarith
    obtain ⟨k, hk⟩ := Real.cos_eq_neg_one_iff.1 half
    have k0 : k = 0 := by
      have a : (k : ℝ) < 1 := by nlinarith [Real.pi_pos]
      have b : (-1 : ℝ) < k := by nlinarith [Real.pi_pos]
      have a : k < 1 := by exact_mod_cast a
      have b : -1 < k := by exact_mod_cast b
      omega
    rw [k0, Int.cast_zero, zero_mul, add_zero] at hk
    have s := Real.sin_nonneg_of_nonneg_of_le_pi θ0 (hk ▸ θ1)
    refine ⟨?_, ?_⟩
    · linear_combination (r ^ 2 * (Real.sin θ ^ 2 + Real.cos θ ^ 2)) * hσ + r ^ 2 * Real.sin_sq_add_cos_sq θ
    · have : σ * ((Spec.pt2 c).1 - σ * r * Real.sin θ - (Spec.pt2 c).1) = -(r * Real.sin θ) := by linear_combination (-(r * Real.sin θ)) * hσ
      rw [this]
      exact neg_nonpos.2 (mul_nonneg hr.le s)
  · rintro ⟨on, side⟩
    refine ⟨Real.pi, ⟨Real.pi_pos, by linarith [Real.pi_pos]⟩, ?_, Real.arccos (σ * (q.2 - (Spec.pt2 c).2) / r),
      ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩, ?_⟩
    · rw [hb, Real.sin_pi, Real.cos_pi]
      ext <;> simp [sub_eq_add_neg]
    · have sq : (σ * (q.2 - (Spec.pt2 c).2) / r) ^ 2 ≤ 1 := by
        rw [div_pow, div_le_one (by positivity), mul_pow, hσ]
        nlinarith [sq_nonneg (q.1 - (Spec.pt2 c).1)]
      obtain ⟨l, l'⟩ := abs_le.1 ((sq_le_one_iff_abs_le_one _).1 sq)
      have s : √(1 - (σ * (q.2 - (Spec.pt2 c).2) / r) ^ 2) = -(σ * (q.1 - (Spec.pt2 c).1)) / r := by
        rw [Real.sqrt_eq_iff_mul_self_eq (by linarith) (div_nonneg (neg_nonneg.2 side) hr.le)]
        field_simp
        linear_combination -((q.1 - (Spec.pt2 c).1) ^ 2 * hσ + (q.2 - (Spec.pt2 c).2) ^ 2 * hσ + on)
      rw [Real.sin_arccos, Real.cos_arccos l l', s]
      ext
      · field_simp
        linear_combination (-(q.1 - (Spec.pt2 c).1)) * hσ
      · field_simp
        linear_combination (-(q.2 - (Spec.pt2 c).2)) * hσ

theorem segment_level {x y z : ℝ} (h : x ≤ y) : segment ℝ (x, z) (y, z) = {q : ℝ × ℝ | q.1 ∈ Icc x y ∧ q.2 = z} := by
  rw [← Prod.image_mk_segment_left, segment_eq_Icc h]
  ext ⟨a, b⟩
  simp only [mem_image, Prod.mk.injEq, mem_ofPred_eq]
  exact ⟨fun ⟨t, ht, e, f⟩ => ⟨e ▸ ht, f.symm⟩, fun ⟨h1, h2⟩ => ⟨a, h1, rfl, h2.symm⟩⟩

theorem segment_upright {x y z : ℝ} (h : y ≤ z) : segment ℝ (x, y) (x, z) = {q : ℝ × ℝ | q.1 = x ∧ q.2 ∈ Icc y z} := by
  rw [← Prod.image_mk_segment_right, segment_eq_Icc h]
  ext ⟨a, b⟩
  simp only [mem_image, Prod.mk.injEq, mem_ofPred_eq]
  exact ⟨fun ⟨t, ht, e, f⟩ => ⟨e.symm, f ▸ ht⟩, fun ⟨h1, h2⟩ => ⟨b, h2, h1.symm, rfl⟩⟩

theorem convexOn_fst : ConvexOn ℝ univ fun p : ℝ × ℝ => p.1 := (LinearMap.fst ℝ ℝ ℝ).convexOn convex_univ

theorem convexOn_snd_sq : ConvexOn ℝ univ fun p : ℝ × ℝ => p.2 ^ 2 :=
  (even_two.convexOn_pow (𝕜 := ℝ)).comp_linearMap (LinearMap.snd ℝ ℝ ℝ)

/-! ### Half a disc -/

/-- Half a disc of radius 2, beside the axis. -/
theorem region_halfDisc : Spec.region (0, -2) [.arc (0, 0) true (0, 2), .to (0, -2), .to (0, -2)] =
    {p | p.2 ∈ Icc (-2) 2 ∧ p.1 ∈ Icc 0 √(4 - p.2 ^ 2)} := by
  let g : ℝ × ℝ → ℝ := fun p => max (p.1 ^ 2 + p.2 ^ 2 - 4) (-p.1)
  have cg : Continuous g := by fun_prop
  have vg : ConvexOn ℝ univ g := by
    have h1 : ConvexOn ℝ univ fun p : ℝ × ℝ => p.1 ^ 2 := (even_two.convexOn_pow (𝕜 := ℝ)).comp_linearMap (LinearMap.fst ℝ ℝ ℝ)
    exact ((h1.add convexOn_snd_sq).sub (concaveOn_const 4 convex_univ)).sup ((-LinearMap.fst ℝ ℝ ℝ).convexOn convex_univ)
  have hc : g (1, 0) < 0 := by norm_num [g]
  have set_ : {p | g p ≤ 0} = {p | p.2 ∈ Icc (-2) 2 ∧ p.1 ∈ Icc 0 √(4 - p.2 ^ 2)} := by
    ext p
    simp only [g, mem_ofPred_eq, max_le_iff, mem_Icc]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨abs_le.1 (abs_le_of_sq_le_sq (by nlinarith [sq_nonneg p.1]) zero_le_two), by linarith, Real.le_sqrt_of_sq_le (by linarith)⟩
    · rintro ⟨h, h0, h1⟩
      have := pow_le_pow_left₀ h0 h1 2
      rw [Real.sq_sqrt (by nlinarith [mul_nonneg (sub_nonneg.2 h.1) (sub_nonneg.2 h.2)])] at this
      exact ⟨by linarith, by linarith⟩
  have v0 : (0 : Surd).val = 0 := Surd.val_nil
  have v2 : (2 : Surd).val = 2 := (Surd.val_ofRat 2).trans (by norm_num)
  have m2 : (-2 : Surd).val = -2 := (Surd.val_neg _).trans (by rw [v2])
  rw [← set_]
  refine Spec.region_eq_of_convex (by simpa using vg.convex_le 0) (isClosed_le cg continuous_const) ?_ ⟨(1, 0), ?_⟩ ?_
  · refine (Metric.isBounded_Icc ((0, -2) : ℝ × ℝ) (2, 2)).subset fun p hp => ?_
    obtain ⟨h1, h2⟩ := max_le_iff.1 (show g p ≤ 0 from hp)
    have a := abs_le.1 (abs_le_of_sq_le_sq (show p.1 ^ 2 ≤ 2 ^ 2 by nlinarith [sq_nonneg p.2]) zero_le_two)
    have b := abs_le.1 (abs_le_of_sq_le_sq (show p.2 ^ 2 ≤ 2 ^ 2 by nlinarith [sq_nonneg p.1]) zero_le_two)
    exact ⟨⟨by simp only; linarith, b.1⟩, ⟨a.2, b.2⟩⟩
  · exact interior_maximal (fun y hy => le_of_lt (show g y < 0 from hy)) (isOpen_lt cg continuous_const) hc
  · rw [frontier_convex_le cg vg hc]
    have e : Spec.pieces (0, -2) [.arc (0, 0) true (0, 2), .to (0, -2), .to (0, -2)] =
        [Spec.legPoints (Spec.pt2 (0, -2)) (.arc (0, 0) true (0, 2)), segment ℝ (Spec.pt2 (0, 2)) (Spec.pt2 (0, -2)),
          segment ℝ (Spec.pt2 (0, -2)) (Spec.pt2 (0, -2))] := rfl
    rw [e]
    simp only [List.mem_cons, List.not_mem_nil, or_false, iUnion_iUnion_eq_or_left, iUnion_iUnion_eq_left, segment_same]
    rw [legPoints_half (r := 2) (σ := -1) two_pos (by norm_num) (by simp [Spec.pt2, v0, m2]) (by simp [Spec.pt2, v0, v2]), segment_symm]
    simp only [Spec.pt2, v0, v2, m2]
    rw [segment_upright (by norm_num)]
    ext p
    simp only [mem_union, mem_ofPred_eq, mem_singleton_iff, g, mem_Icc]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | rfl)
      · rw [max_eq_left (by linarith)]; linarith
      · rw [h1, max_eq_right (by nlinarith [mul_nonneg (sub_nonneg.2 h2.1) (sub_nonneg.2 h2.2)]), neg_zero]
      · norm_num
    · intro h
      rcases max_choice (p.1 ^ 2 + p.2 ^ 2 - 4) (-p.1) with k | k
      · have l := le_max_right (p.1 ^ 2 + p.2 ^ 2 - 4) (-p.1)
        exact .inl ⟨by linarith, by linarith⟩
      · have l := le_max_left (p.1 ^ 2 + p.2 ^ 2 - 4) (-p.1)
        have z : p.1 = 0 := by linarith
        rw [z] at l
        exact .inr (.inl ⟨z, abs_le.1 (abs_le_of_sq_le_sq (by rw [z] at h; nlinarith) zero_le_two)⟩)

/-- Half a disc of radius 2, turned about its straight side: the volume of a ball of radius 2. -/
theorem volume_halfDisc : volume (Solid.axial ⁻¹' Spec.region (0, -2) [.arc (0, 0) true (0, 2), .to (0, -2), .to (0, -2)]) =
    ENNReal.ofReal (32 / 3 * Real.pi) := by
  rw [region_halfDisc, volume_between (u := fun _ => 0) (v := fun t => √(4 - t ^ 2)) (by norm_num) (by fun_prop) (by fun_prop)
    (fun _ _ => le_rfl) (fun _ _ => Real.sqrt_nonneg _)]
  have e : ∫ t in (-2 : ℝ)..2, (√(4 - t ^ 2) ^ 2 - 0 ^ 2) = ∫ t in (-2 : ℝ)..2, (4 - t ^ 2) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le (by norm_num)] at ht
    rw [Real.sq_sqrt (by nlinarith [mul_nonneg (sub_nonneg.2 ht.1) (sub_nonneg.2 ht.2)])]
    ring
  rw [e, intervalIntegral.integral_sub (by simp) (by simp), integral_pow]
  congr 1
  simp only [intervalIntegral.integral_const, smul_eq_mul]
  push_cast
  ring

/-! ### A washer with a round inner side -/

/-- The section of the washer: a rectangle from 3 to 5, with half a disc of radius 1 on its inner side. -/
theorem region_washer : Spec.region (3, -1) [.to (5, -1), .to (5, 1), .to (3, 1), .arc (3, 0) true (3, -1), .to (3, -1)] =
    {p | p.2 ∈ Icc (-1) 1 ∧ p.1 ∈ Icc (3 - √(1 - p.2 ^ 2)) 5} := by
  let g : ℝ × ℝ → ℝ := fun p => max (max (3 - p.1) 0 ^ 2 + p.2 ^ 2 - 1) (p.1 - 5)
  have cg : Continuous g := by fun_prop
  have vg : ConvexOn ℝ univ g := by
    have h0 : ConvexOn ℝ univ fun p : ℝ × ℝ => max (3 - p.1) 0 :=
      ((convexOn_const 3 convex_univ).sub ((LinearMap.fst ℝ ℝ ℝ).concaveOn convex_univ)).sup (convexOn_const 0 convex_univ)
    have h1 : ConvexOn ℝ univ fun p : ℝ × ℝ => max (3 - p.1) 0 ^ 2 := h0.pow (fun _ _ => le_max_right _ _) 2
    exact ((h1.add convexOn_snd_sq).sub (concaveOn_const 1 convex_univ)).sup (convexOn_fst.sub (concaveOn_const 5 convex_univ))
  have hc : g (4, 0) < 0 := by norm_num [g]
  have height : ∀ p : ℝ × ℝ, max (3 - p.1) 0 ^ 2 + p.2 ^ 2 - 1 ≤ 0 → p.2 ∈ Icc (-1) 1 := fun p h =>
    abs_le.1 (abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (max (3 - p.1) 0)]) zero_le_one)
  have set_ : {p | g p ≤ 0} = {p | p.2 ∈ Icc (-1) 1 ∧ p.1 ∈ Icc (3 - √(1 - p.2 ^ 2)) 5} := by
    ext p
    simp only [g, mem_ofPred_eq, max_le_iff]
    constructor
    · rintro ⟨h1, h2⟩
      have := Real.le_sqrt_of_sq_le (show max (3 - p.1) 0 ^ 2 ≤ 1 - p.2 ^ 2 by linarith)
      exact ⟨height p h1, by linarith [le_max_left (3 - p.1) 0], by linarith⟩
    · rintro ⟨h, h0, h1⟩
      have k : 0 ≤ 1 - p.2 ^ 2 := by nlinarith [mul_nonneg (sub_nonneg.2 h.1) (sub_nonneg.2 h.2)]
      have := pow_le_pow_left₀ (le_max_right (3 - p.1) 0) (max_le (by linarith) (Real.sqrt_nonneg (1 - p.2 ^ 2))) 2
      rw [Real.sq_sqrt k] at this
      exact ⟨by linarith, by linarith⟩
  have v : ∀ q : ℚ, (Surd.ofRat q).val = q := Surd.val_ofRat
  have v0 : (0 : Surd).val = 0 := Surd.val_nil
  have v1 : (1 : Surd).val = 1 := Surd.val_one
  have v3 : (3 : Surd).val = 3 := (v 3).trans (by norm_num)
  have v5 : (5 : Surd).val = 5 := (v 5).trans (by norm_num)
  have m1 : (-1 : Surd).val = -1 := (Surd.val_neg _).trans (by rw [v1])
  rw [← set_]
  refine Spec.region_eq_of_convex (by simpa using vg.convex_le 0) (isClosed_le cg continuous_const) ?_ ⟨(4, 0), ?_⟩ ?_
  · rw [set_]
    refine (Metric.isBounded_Icc ((2, -1) : ℝ × ℝ) (5, 1)).subset fun p hp => ?_
    have : √(1 - p.2 ^ 2) ≤ 1 := (Real.sqrt_le_left zero_le_one).2 (by nlinarith [sq_nonneg p.2])
    exact ⟨⟨by simp only; linarith [hp.2.1], hp.1.1⟩, ⟨hp.2.2, hp.1.2⟩⟩
  · exact interior_maximal (fun y hy => le_of_lt (show g y < 0 from hy)) (isOpen_lt cg continuous_const) hc
  · rw [frontier_convex_le cg vg hc]
    have e : Spec.pieces (3, -1) [.to (5, -1), .to (5, 1), .to (3, 1), .arc (3, 0) true (3, -1), .to (3, -1)] =
        [segment ℝ (Spec.pt2 (3, -1)) (Spec.pt2 (5, -1)), segment ℝ (Spec.pt2 (5, -1)) (Spec.pt2 (5, 1)),
          segment ℝ (Spec.pt2 (5, 1)) (Spec.pt2 (3, 1)), Spec.legPoints (Spec.pt2 (3, 1)) (.arc (3, 0) true (3, -1)),
          segment ℝ (Spec.pt2 (3, -1)) (Spec.pt2 (3, -1))] := rfl
    rw [e]
    simp only [List.mem_cons, List.not_mem_nil, or_false, iUnion_iUnion_eq_or_left, iUnion_iUnion_eq_left, segment_same]
    rw [legPoints_half (r := 1) (σ := 1) one_pos (by norm_num) (by simp [Spec.pt2, v0, v1, v3]) (by simp [Spec.pt2, v0, v3, m1]),
      segment_symm ℝ (Spec.pt2 (5, 1))]
    simp only [Spec.pt2, v0, v1, v3, v5, m1]
    rw [segment_level (by norm_num), segment_level (by norm_num), segment_upright (by norm_num)]
    ext p
    simp only [mem_union, mem_ofPred_eq, mem_singleton_iff, g]
    have flat : ∀ {q : ℝ × ℝ}, 3 ≤ q.1 → max (3 - q.1) 0 = 0 := fun h => max_eq_right (by linarith)
    have round : ∀ {q : ℝ × ℝ}, q.1 ≤ 3 → max (3 - q.1) 0 = 3 - q.1 := fun h => max_eq_left (by linarith)
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | rfl)
      · rw [flat h1.1, h2, max_eq_left (by linarith [h1.2])]; norm_num
      · rw [flat (by linarith), h1, max_eq_right (by nlinarith [mul_nonneg (sub_nonneg.2 h2.1) (sub_nonneg.2 h2.2)])]; norm_num
      · rw [flat h1.1, h2, max_eq_left (by linarith [h1.2])]; norm_num
      · rw [round (by linarith), max_eq_left (by nlinarith)]; linarith
      · norm_num
    · intro h
      have l := le_max_left (max (3 - p.1) 0 ^ 2 + p.2 ^ 2 - 1) (p.1 - 5)
      have m := le_max_right (max (3 - p.1) 0 ^ 2 + p.2 ^ 2 - 1) (p.1 - 5)
      rw [h] at l m
      rcases max_choice (max (3 - p.1) 0 ^ 2 + p.2 ^ 2 - 1) (p.1 - 5) with k | k <;> rw [h] at k
      · rcases le_total p.1 3 with s | s
        · rw [round s] at k
          exact .inr (.inr (.inr (.inl ⟨by linarith, by linarith⟩)))
        · rw [flat s] at k
          rcases mul_eq_zero.1 (show (p.2 - 1) * (p.2 + 1) = 0 by linarith) with z | z
          · exact .inr (.inr (.inl ⟨⟨s, by linarith⟩, by linarith⟩))
          · exact .inl ⟨⟨s, by linarith⟩, by linarith⟩
      · exact .inr (.inl ⟨by linarith, height p l⟩)

/-- The washer with a round inner side. -/
theorem volume_washer :
    volume (Solid.axial ⁻¹' Spec.region (3, -1) [.to (5, -1), .to (5, 1), .to (3, 1), .arc (3, 0) true (3, -1), .to (3, -1)]) =
      ENNReal.ofReal (92 / 3 * Real.pi + 3 * Real.pi ^ 2) := by
  have small : ∀ t : ℝ, √(1 - t ^ 2) ≤ 1 := fun t => (Real.sqrt_le_left zero_le_one).2 (by nlinarith [sq_nonneg t])
  rw [region_washer, volume_between (u := fun t => 3 - √(1 - t ^ 2)) (v := fun _ => 5) (by norm_num) (by fun_prop) (by fun_prop)
    (fun t _ => by linarith [small t]) (fun t _ => by linarith [Real.sqrt_nonneg (1 - t ^ 2)])]
  have e : ∫ t in (-1 : ℝ)..1, ((5 : ℝ) ^ 2 - (3 - √(1 - t ^ 2)) ^ 2) = ∫ t in (-1 : ℝ)..1, ((15 + t ^ 2) + 6 * √(1 - t ^ 2)) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le (by norm_num)] at ht
    have := Real.sq_sqrt (show 0 ≤ 1 - t ^ 2 by nlinarith [mul_nonneg (sub_nonneg.2 ht.1) (sub_nonneg.2 ht.2)])
    linear_combination -this
  have half : ∫ t in (-1 : ℝ)..1, √(1 - t ^ 2) = Real.pi / 2 := integral_sqrt_one_sub_sq
  have c : Continuous fun t : ℝ => 6 * √(1 - t ^ 2) := by fun_prop
  rw [e, intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop) (c.intervalIntegrable _ _),
    intervalIntegral.integral_add (by simp) (by simp), intervalIntegral.integral_const_mul, half, integral_pow]
  congr 1
  simp only [intervalIntegral.integral_const, smul_eq_mul]
  push_cast
  ring

end LeanKernel.Classic
