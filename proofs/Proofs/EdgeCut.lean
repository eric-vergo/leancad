import Proofs.Arches
import Proofs.Features

/-!
# What is cut off along an edge

In this file we prove two facts about a cut along a straight convex edge that do not depend on the kernel. A recipe that
takes away what a change along the edge should, but for the points of a thin set, has the right regularized set. And the
points beside an edge have coordinates along the edge and along its two faces.

## Main statements

* `LeanKernel.Spec.reg_diff_of_cut`: what is left when a region is cut off, up to a thin set.
* `LeanKernel.Spec.exists_coords`: every point is beside the edge at some coordinates.
* `LeanKernel.Spec.mem_closure_chamferPrism`: the points on the plane of the chamfer belong to its closure.

## Tags

chamfer, regularized set, thin set, coordinates
-/

open Set Topology LeanKernel.Planar

namespace LeanKernel.Spec

/-- Let `P` be a part of the closure of `C`, and let `P` have every point that is both inside `A` and inside `C`, but
for those of a thin set. Then `A` less `P` is, up to regularization, `A` less `C`. -/
theorem reg_diff_of_cut {A P C N : Set Space} (hN : Thin N) (hC : C ⊆ closure (interior C)) (h1 : P ⊆ closure C)
    (h2 : ∀ z ∈ interior A, z ∈ interior C → z ∉ N → z ∈ P) : reg (A \ P) = reg (reg A \ C) := by
  refine Subset.antisymm (closure_mono (interior_maximal (fun z hz => ⟨?_, fun hc => ?_⟩) isOpen_interior))
    (closure_minimal (fun z hz => ?_) isClosed_closure)
  · exact subset_closure (interior_mono sdiff_subset hz)
  · obtain ⟨w, hw, hw'⟩ := mem_closure_iff.1 (hC hc) _ isOpen_interior hz
    obtain ⟨x, hx, hx'⟩ := hN.exists_notMem (isOpen_interior.inter isOpen_interior) ⟨w, hw, hw'⟩
    exact (interior_subset hx.1).2 (h2 x (interior_mono sdiff_subset hx.1) hx.2 hx')
  · refine mem_closure_iff.2 fun W hW hzW => ?_
    obtain ⟨w, ⟨hw, hwV⟩, hwA⟩ := mem_closure_iff.1 (interior_subset hz).1 _ (hW.inter isOpen_interior) ⟨hzW, hz⟩
    refine ⟨w, hw, mem_interior.2 ⟨interior (reg A \ C) ∩ interior A, fun y hy => ⟨interior_subset hy.2, fun hP => ?_⟩,
      isOpen_interior.inter isOpen_interior, hwV, hwA⟩⟩
    obtain ⟨u, hu, hu'⟩ := mem_closure_iff.1 (h1 hP) _ isOpen_interior hy.1
    exact (interior_subset hu).2 hu'

variable {p q u₁ u₂ : Space}

/-- The points of space have coordinates beside an edge, which depend on the point continuously, where the directions
into the faces are independent and square to the edge. -/
theorem exists_coords (ne : p ≠ q) (h1 : inner ℝ u₁ (q - p) = 0) (h2 : inner ℝ u₂ (q - p) = 0)
    (li : LinearIndependent ℝ ![u₁, u₂]) : ∃ T A B : Space → ℝ, Continuous T ∧ Continuous A ∧ Continuous B ∧
      (∀ z, z = beside p q u₁ u₂ (T z) (A z) (B z)) ∧
      ∀ τ α β, T (beside p q u₁ u₂ τ α β) = τ ∧ A (beside p q u₁ u₂ τ α β) = α ∧ B (beside p q u₁ u₂ τ α β) = β := by
  have li3 : LinearIndependent ℝ ![q - p, u₁, u₂] := by
    refine linearIndependent_finCons.2 ⟨li, fun hm => ?_⟩
    have : inner ℝ (q - p) (q - p) = 0 := by
      rw [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, union_empty, singleton_union] at hm
      obtain ⟨a, b, e⟩ := Submodule.mem_span_pair.1 hm
      generalize q - p = w at e h1 h2 ⊢
      nth_rw 1 [← e]
      rw [inner_add_left, inner_smul_left, inner_smul_left, h1, h2]
      simp
    exact ne (sub_eq_zero.1 (inner_self_eq_zero.1 this)).symm
  let b := basisOfLinearIndependentOfCardEqFinrank li3 (by simp)
  have hb : ∀ i, b i = ![q - p, u₁, u₂] i := fun i => by simp [b]
  have cont : ∀ i, Continuous fun z => b.coord i (z - p) := fun i =>
    (b.coord i).continuous_of_finiteDimensional.comp (by fun_prop)
  have co : ∀ i τ α β, b.coord i (beside p q u₁ u₂ τ α β - p) = ![τ, α, β] i := fun i τ α β => by
    have e : beside p q u₁ u₂ τ α β - p = τ • b 0 + α • b 1 + β • b 2 := by
      rw [hb, hb, hb]; simp only [beside, Matrix.cons_val]; abel
    rw [e]
    fin_cases i <;> simp
  refine ⟨_, _, _, cont 0, cont 1, cont 2, fun z => ?_, fun τ α β => ⟨co 0 _ _ _, co 1 _ _ _, co 2 _ _ _⟩⟩
  have := b.sum_repr (z - p)
  rw [Fin.sum_univ_three, hb, hb, hb] at this
  simp only [Matrix.cons_val] at this
  rw [beside, add_assoc, add_assoc, ← add_assoc (_ • (q - p))]
  exact (sub_eq_iff_eq_add'.1 this.symm)

theorem continuous_beside {f g h : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) (hh : Continuous h) :
    Continuous fun t => beside p q u₁ u₂ (f t) (g t) (h t) := by unfold beside; fun_prop

/-- The points on the plane of a chamfer and on the faces belong to the closure of what it takes. -/
theorem mem_closure_chamferPrism {d e τ α β : ℝ} (ha : 0 ≤ α) (hb : 0 ≤ β) (h : α / d + β / e ≤ 1) :
    beside p q u₁ u₂ τ α β ∈ closure (chamferPrism p q u₁ u₂ d e) := by
  have c : Continuous fun t : ℝ => beside p q u₁ u₂ τ ((1 - t) * α) ((1 - t) * β) :=
    continuous_beside continuous_const (by fun_prop) (by fun_prop)
  have l : Filter.Tendsto (fun t : ℝ => beside p q u₁ u₂ τ ((1 - t) * α) ((1 - t) * β)) (𝓝[>] 0)
      (𝓝 (beside p q u₁ u₂ τ α β)) := by
    have := (c.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simpa using this
  refine mem_closure_of_tendsto l ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
  refine ⟨τ, _, _, mul_nonneg (by linarith [ht.2]) ha, mul_nonneg (by linarith [ht.2]) hb, ?_, rfl⟩
  have : (1 - t) * α / d + (1 - t) * β / e = (1 - t) * (α / d + β / e) := by ring
  rw [this]
  nlinarith [ht.1, ht.2]

/-- Of what a chamfer takes, the points off the faces are inside it and near all of it. -/
theorem chamferPrism_subset (ne : p ≠ q) (h1 : inner ℝ u₁ (q - p) = 0) (h2 : inner ℝ u₂ (q - p) = 0)
    (li : LinearIndependent ℝ ![u₁, u₂]) {d e : ℝ} (hd : 0 < d) (he : 0 < e) :
    chamferPrism p q u₁ u₂ d e ⊆ closure (interior (chamferPrism p q u₁ u₂ d e)) := by
  obtain ⟨T, A, B, cT, cA, cB, hz, hc⟩ := exists_coords ne h1 h2 li
  rintro _ ⟨τ, α, β, ha, hb, h, rfl⟩
  have c : Continuous fun t : ℝ => beside p q u₁ u₂ τ ((1 - t) * α + t * (d / 4)) ((1 - t) * β + t * (e / 4)) :=
    continuous_beside continuous_const (by fun_prop) (by fun_prop)
  have l := (c.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  simp only [sub_zero, one_mul, zero_mul, add_zero] at l
  refine mem_closure_of_tendsto l ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
  have o : IsOpen {z | 0 < A z ∧ 0 < B z ∧ A z / d + B z / e < 1} :=
    (isOpen_lt continuous_const cA).and ((isOpen_lt continuous_const cB).and
      (isOpen_lt ((cA.div_const d).add (cB.div_const e)) continuous_const))
  have sub : {z | 0 < A z ∧ 0 < B z ∧ A z / d + B z / e < 1} ⊆ chamferPrism p q u₁ u₂ d e := fun z hz' =>
    ⟨T z, A z, B z, hz'.1.le, hz'.2.1.le, hz'.2.2, hz z⟩
  refine interior_maximal sub o ?_
  have t0 := ht.1
  have t1 : 0 < 1 - t := by linarith [ht.2]
  simp only [mem_ofPred_eq, (hc _ _ _).2.1, (hc _ _ _).2.2]
  refine ⟨by positivity, by positivity, ?_⟩
  have : ((1 - t) * α + t * (d / 4)) / d + ((1 - t) * β + t * (e / 4)) / e = (1 - t) * (α / d + β / e) + t / 2 := by
    field_simp; ring
  rw [this]
  nlinarith

/-- The points inside what a chamfer takes are off the faces of the edge. -/
theorem pos_of_mem_interior {τ α β : ℝ} (ne : p ≠ q) (h1 : inner ℝ u₁ (q - p) = 0) (h2 : inner ℝ u₂ (q - p) = 0)
    (li : LinearIndependent ℝ ![u₁, u₂]) (h : beside p q u₁ u₂ τ α β ∈ interior (corner p q u₁ u₂)) :
    0 < α ∧ 0 < β := by
  obtain ⟨T, A, B, -, -, -, -, hc⟩ := exists_coords ne h1 h2 li
  have c : Continuous fun t : ℝ => beside p q u₁ u₂ τ (α - t) (β - t) :=
    continuous_beside continuous_const (by fun_prop) (by fun_prop)
  have hm : ∀ᶠ t in 𝓝[>] (0 : ℝ), beside p q u₁ u₂ τ (α - t) (β - t) ∈ corner p q u₁ u₂ :=
    ((c.tendsto 0).mono_left nhdsWithin_le_nhds).eventually (by simpa using mem_interior_iff_mem_nhds.1 h)
  obtain ⟨t, ⟨τ', α', β', ha, hb, k⟩, ht⟩ := (hm.and self_mem_nhdsWithin).exists
  have e1 := (hc τ (α - t) (β - t)).2
  rw [k, (hc _ _ _).2.1, (hc _ _ _).2.2] at e1
  have : 0 < t := ht
  constructor <;> linarith [e1.1, e1.2]

end LeanKernel.Spec
