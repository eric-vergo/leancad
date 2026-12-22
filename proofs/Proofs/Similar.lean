import Proofs.RegularClosed
import Proofs.Placing

/-!
# Placements are similarities of space

In this file we prove `Spec.placedSimilar` and `Spec.placedRegular`: a recipe placed by a square
frame `i`, `j`, `k` at `o` is the image of the recipe by a similarity of Euclidean space whose
factor is the length of `i`, and so is its regularized point set.

The kernel accepts a frame only when its three vectors have one nonzero length and are mutually
perpendicular. Divided by that length they are an orthonormal basis, so the map
`x ↦ o + x₀ i + x₁ j + x₂ k` is a linear isometry, followed by a scaling and a translation. Each of
the three has a known effect on distances and on Hausdorff measures.

## Main definitions

* `LeanKernel.scaling`: the similarity `x ↦ o + r • U x`, for a linear isometry equivalence `U`.

## Main statements

* `LeanKernel.dist_scaling`, `LeanKernel.euclideanHausdorffMeasure_image_scaling`: a similarity of
  factor `r` multiplies distances by `|r|` and the `d`-dimensional Hausdorff measure by `|r| ^ d`.
* `LeanKernel.exists_scaling`: the map of a square frame is such a similarity.
* `LeanKernel.frame_of_placed`: the frames that the kernel accepts are square.
* `LeanKernel.Spec.placedSimilar_holds`, `LeanKernel.Spec.placedRegular_holds`.

## Tags

similarity, orthonormal basis, placement, Hausdorff measure, regularized set
-/

open MeasureTheory Set
open scoped Pointwise

namespace LeanKernel

/-! ### Similarities -/

section Scaling

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The similarity `x ↦ o + r • U x` of an inner product space, for a linear isometry equivalence
`U` and a factor `r` that is not zero. -/
noncomputable def scaling (U : E ≃ₗᵢ[ℝ] E) {r : ℝ} (hr : r ≠ 0) (o : E) : E ≃ᵃ[ℝ] E :=
  (U.toLinearEquiv.trans (LinearEquiv.smulOfNeZero ℝ E r hr)).toAffineEquiv.trans
    (AffineEquiv.constVAdd ℝ E o)

theorem scaling_apply (U : E ≃ₗᵢ[ℝ] E) {r : ℝ} (hr : r ≠ 0) (o x : E) :
    scaling U hr o x = o + r • U x := rfl

/-- The similarity `x ↦ o + r • U x` multiplies every distance by `|r|`. -/
theorem dist_scaling (U : E ≃ₗᵢ[ℝ] E) {r : ℝ} (hr : r ≠ 0) (o x y : E) :
    dist (scaling U hr o x) (scaling U hr o y) = |r| * dist x y := by
  rw [scaling_apply, scaling_apply, dist_add_left, dist_smul₀, U.dist_map, Real.norm_eq_abs]

/-- The similarity `x ↦ o + r • U x` carries a closed ball to the closed ball about the image of its
centre whose radius is `|r|` times as large. -/
theorem image_scaling_closedBall (U : E ≃ₗᵢ[ℝ] E) {r : ℝ} (hr : r ≠ 0) (o c : E) (ρ : ℝ) :
    scaling U hr o '' Metric.closedBall c ρ = Metric.closedBall (scaling U hr o c) (|r| * ρ) := by
  ext y
  obtain ⟨x, rfl⟩ := (scaling U hr o).surjective y
  rw [(scaling U hr o).injective.mem_set_image, Metric.mem_closedBall, Metric.mem_closedBall,
    dist_scaling, mul_le_mul_iff_right₀ (abs_pos.2 hr)]

/-- The similarity `x ↦ o + r • U x` multiplies the `d`-dimensional Hausdorff measure by
`|r| ^ d`. -/
theorem euclideanHausdorffMeasure_image_scaling [MeasurableSpace E] [BorelSpace E]
    (U : E ≃ₗᵢ[ℝ] E) {r : ℝ} (hr : r ≠ 0) (o : E) (d : ℕ) (A : Set E) :
    μHE[d] (scaling U hr o '' A) = ENNReal.ofReal (|r| ^ d) * μHE[d] A := by
  have e : scaling U hr o '' A = (fun x => o + x) '' (r • (U '' A)) := by
    rw [← image_smul, image_image, image_image]
    rfl
  rw [e, (isometry_add_left o).euclideanHausdorffMeasure_image,
    Measure.euclideanHausdorffMeasure_smul₀ d hr, U.isometry.euclideanHausdorffMeasure_image,
    ENNReal.smul_def, smul_eq_mul]
  congr 1
  rw [ENNReal.ofReal, ENNReal.coe_inj]
  ext
  simp

end Scaling

/-! ### Square frames -/

/-- Let `i`, `j` and `k` be mutually perpendicular vectors of space of one length, not zero. Then
the map `x ↦ o + x₀ i + x₁ j + x₂ k` is a similarity whose factor is that length. -/
theorem exists_scaling {i j k : EuclideanSpace ℝ (Fin 3)} (hi : ‖i‖ ≠ 0) (hj : ‖j‖ = ‖i‖)
    (hk : ‖k‖ = ‖i‖) (hij : inner ℝ i j = 0) (hjk : inner ℝ j k = 0) (hik : inner ℝ i k = 0)
    (o : EuclideanSpace ℝ (Fin 3)) :
    ∃ U : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3),
      ∀ x, scaling U hi o x = o + x 0 • i + x 1 • j + x 2 • k := by
  have n : ∀ v : EuclideanSpace ℝ (Fin 3), ‖v‖ = ‖i‖ → ‖(‖i‖⁻¹ • v)‖ = 1 := fun v h => by
    rw [norm_smul, norm_inv, norm_norm, h, inv_mul_cancel₀ hi]
  have on : Orthonormal ℝ ![‖i‖⁻¹ • i, ‖i‖⁻¹ • j, ‖i‖⁻¹ • k] := by
    refine ⟨fun a => ?_, fun a b hab => ?_⟩
    · fin_cases a
      exacts [n i rfl, n j hj, n k hk]
    · have hji := (real_inner_comm i j).trans hij
      have hkj := (real_inner_comm j k).trans hjk
      have hki := (real_inner_comm i k).trans hik
      fin_cases a <;> fin_cases b <;>
        simp [real_inner_smul_left, real_inner_smul_right, hij, hjk, hik, hji, hkj, hki] at hab ⊢
  let b := basisOfOrthonormalOfCardEqFinrank on (by simp)
  have hb : ⇑b = ![‖i‖⁻¹ • i, ‖i‖⁻¹ • j, ‖i‖⁻¹ • k] := coe_basisOfOrthonormalOfCardEqFinrank on _
  let B := b.toOrthonormalBasis (by rw [hb]; exact on)
  have hB : ⇑B = ![‖i‖⁻¹ • i, ‖i‖⁻¹ • j, ‖i‖⁻¹ • k] := by
    rw [← hb]; exact b.coe_toOrthonormalBasis _
  refine ⟨B.repr.symm, fun x => ?_⟩
  have e : ∀ (t : ℝ) (v : EuclideanSpace ℝ (Fin 3)), ‖i‖ • t • ‖i‖⁻¹ • v = t • v := fun t v => by
    rw [smul_comm, smul_inv_smul₀ hi]
  rw [scaling_apply, ← B.sum_repr_symm, Fin.sum_univ_three, hB]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, smul_add, e, add_assoc]

/-! ### Placements -/

/-- The inner product of two points of the kernel, read as vectors of space. -/
theorem inner_toSpace_toSpace (a b : P3) : inner ℝ a.toSpace b.toSpace = a.real.dot b.real := by
  rw [real_inner_comm, PiLp.inner_apply, Fin.sum_univ_three]
  rfl

/-- The three vectors of a frame by which the kernel places a recipe have one length, not zero, and
are mutually perpendicular. -/
theorem frame_of_placed {s s' : Solid} {o i j k : P3} (hi : i.Fit) (hj : j.Fit) (hk : k.Fit)
    (h : s.placed o i j k = .ok s') : ‖i.toSpace‖ ≠ 0 ∧ ‖j.toSpace‖ = ‖i.toSpace‖ ∧
      ‖k.toSpace‖ = ‖i.toSpace‖ ∧ inner ℝ i.toSpace j.toSpace = 0 ∧
      inner ℝ j.toSpace k.toSpace = 0 ∧ inner ℝ i.toSpace k.toSpace = 0 := by
  unfold Solid.placed at h
  simp only [bind, Except.bind] at h
  split_ifs at h with c1 c2
  simp only [bne, Bool.or_eq_true, not_or, Bool.not_eq_true, Bool.not_eq_false'] at c1
  obtain ⟨⟨⟨⟨cj, ck⟩, cij⟩, cjk⟩, cki⟩ := c1
  have fii := fit_dot hi hi
  have sq : ∀ {a : P3}, a.Fit → (V3.dot a a).val = ‖a.toSpace‖ ^ 2 := fun {a} ha => by
    rw [real_dot ha ha, ← inner_toSpace_toSpace, real_inner_self_eq_norm_sq]
  have len : ∀ {a : P3}, a.Fit → (V3.dot a a == V3.dot i i) = true → ‖a.toSpace‖ = ‖i.toSpace‖ :=
    fun {a} ha c => by
      have := (Surd.beq_spec (fit_dot ha ha) fii).1 c
      rw [sq ha, sq hi] at this
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 this
  refine ⟨fun e => c2 ((Surd.isZero_spec fii).2 (by rw [sq hi, e]; ring)), len hj cj, len hk ck,
    ?_, ?_, ?_⟩
  · rw [inner_toSpace_toSpace, ← real_dot hi hj]
    exact (Surd.isZero_spec (fit_dot hi hj)).1 cij
  · rw [inner_toSpace_toSpace, ← real_dot hj hk]
    exact (Surd.isZero_spec (fit_dot hj hk)).1 cjk
  · rw [real_inner_comm, inner_toSpace_toSpace, ← real_dot hk hi]
    exact (Surd.isZero_spec (fit_dot hk hi)).1 cki

/-- A placement is a similarity of space: the point set of the placed recipe is the image of that of
the recipe by the map of its frame. -/
theorem exists_scaling_of_placed {s s' : Solid} {o i j k : P3} (hs : s.Fit) (ho : o.Fit)
    (hi : i.Fit) (hj : j.Fit) (hk : k.Fit) (h : s.placed o i j k = .ok s') :
    ∃ (U : Space ≃ₗᵢ[ℝ] Space) (hr : ‖i.toSpace‖ ≠ 0),
      (∀ x, scaling U hr o.toSpace x =
        o.toSpace + x 0 • i.toSpace + x 1 • j.toSpace + x 2 • k.toSpace) ∧
      s'.points = scaling U hr o.toSpace '' s.points := by
  obtain ⟨hr, ej, ek, ij, jk, ik⟩ := frame_of_placed hi hj hk h
  obtain ⟨U, hU⟩ := exists_scaling hr ej ek ij jk ik o.toSpace
  refine ⟨U, hr, hU, ?_⟩
  have e : ∀ x : Space, (scaling U hr o.toSpace x).ofLp =
      Spec.pt o + x.ofLp 0 • Spec.pt i + x.ofLp 1 • Spec.pt j + x.ofLp 2 • Spec.pt k :=
    fun x => by rw [hU]; rfl
  rw [Solid.points_eq_preimage_body, Solid.points_eq_preimage_body,
    LeanKernel.placed_holds s s' o i j k hs ho hi hj hk h]
  ext y
  constructor
  · rintro ⟨x, hx, hxy⟩
    exact ⟨WithLp.toLp 2 x, hx, WithLp.ofLp_injective 2 ((e _).trans hxy)⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x.ofLp, hx, (e x).symm⟩

namespace Spec

theorem placedSimilar_holds : placedSimilar := by
  intro s s' o i j k hs ho hi hj hk h
  obtain ⟨U, hr, hU, hp⟩ := exists_scaling_of_placed hs ho hi hj hk h
  refine ⟨scaling U hr o.toSpace, hU, lt_of_le_of_ne (norm_nonneg _) hr.symm, fun x y => ?_, hp⟩
  rw [dist_scaling, abs_norm]

theorem placedRegular_holds : placedRegular := by
  intro s s' o i j k hs ho hi hj hk h
  obtain ⟨U, hr, hU, hp⟩ := exists_scaling_of_placed hs ho hi hj hk h
  have hreg : s'.regular = scaling U hr o.toSpace '' s.regular := by
    rw [Solid.regular, hp]
    exact ((scaling U hr o.toSpace).toContinuousAffineEquiv.toHomeomorph.image_closure_interior
      _).symm
  have hfr : frontier s'.regular = scaling U hr o.toSpace '' frontier s.regular := by
    rw [hreg]
    exact ((scaling U hr o.toSpace).toContinuousAffineEquiv.toHomeomorph.image_frontier _).symm
  refine ⟨scaling U hr o.toSpace, hU, hreg, hfr, ?_, ?_⟩
  · rw [hreg, ← EuclideanSpace.euclideanHausdorffMeasure_eq_volume,
      euclideanHausdorffMeasure_image_scaling, abs_norm]
  · rw [hfr, euclideanHausdorffMeasure_image_scaling, abs_norm]

end Spec

end LeanKernel
