import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Module.Convex

/-!
# What the boundary of a convex body encloses

A closed curve of the plane encloses the points off it that it cuts off from far away. In this file
we prove that the boundary of a bounded closed convex set with an interior point encloses the
interior of the set, so that with the boundary it is the set (`Shapes.closure_enclosed_frontier`).

This file needs nothing of the kernel.

## Main statements

* `Shapes.enclosed_frontier`, `Shapes.closure_enclosed_frontier`: the statement above.

## Tags

convex body, frontier, connected component, enclosed region
-/

open Set Metric Topology Bornology

namespace Shapes

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The points off a set `K` that `K` cuts off from far away: the connected component of each in
the complement of `K` is bounded. -/
def enclosed (K : Set E) : Set E := {x | x ∉ K ∧ IsBounded (connectedComponentIn Kᶜ x)}

/-- The boundary of a bounded closed convex set with an interior point encloses its interior. -/
theorem enclosed_frontier {A : Set E} (hA : Convex ℝ A) (hc : IsClosed A) (hb : IsBounded A)
    (hi : (interior A).Nonempty) : enclosed (frontier A) = interior A := by
  have split : ∀ x, x ∉ frontier A → x ∈ interior A ∨ x ∈ Aᶜ := fun x hx => by
    by_contra n
    rw [not_or, notMem_compl_iff] at n
    exact hx (hc.frontier_eq ▸ ⟨n.2, n.1⟩)
  refine subset_antisymm (fun x hx => ?_) fun x hx => ?_
  · refine (split x hx.1).resolve_right fun out => ?_
    obtain ⟨p, hp⟩ := hi
    -- The ray from a point inside stays outside after `x`.
    have ray : (fun t : ℝ => p + t • (x - p)) '' Ici 1 ⊆ connectedComponentIn (frontier A)ᶜ x := by
      refine (isPreconnected_Ici.image _ (by fun_prop)).subset_connectedComponentIn
        ⟨1, mem_Ici.2 le_rfl, by simp⟩ ?_
      rintro _ ⟨t, ht, rfl⟩ m
      have ht : (1 : ℝ) ≤ t := ht
      refine out ?_
      have := hA.add_smul_sub_mem (interior_subset hp) (hc.frontier_subset m)
        (t := t⁻¹) ⟨by positivity, inv_le_one_of_one_le₀ ht⟩
      rwa [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ (by positivity), one_smul,
        add_sub_cancel] at this
    obtain ⟨M, hM⟩ := (hx.2.subset ray).exists_norm_le
    have ne : 0 < ‖x - p‖ := norm_pos_iff.2 fun e => out (by
      rw [sub_eq_zero.1 e]; exact interior_subset hp)
    obtain ⟨n, hn⟩ := exists_nat_gt ((M + ‖p‖) / ‖x - p‖)
    have far := hM _ ⟨n + 1, by simp, rfl⟩
    rw [div_lt_iff₀ ne] at hn
    have := norm_sub_le (p + ((n : ℝ) + 1) • (x - p)) p
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity)] at this
    nlinarith
  · have off : x ∉ frontier A := fun h => h.2 hx
    refine ⟨off, hb.subset fun y hy => interior_subset ?_⟩
    exact isPreconnected_connectedComponentIn.subset_left_of_subset_union isOpen_interior
      hc.isOpen_compl (disjoint_compl_right.mono_left interior_subset)
      (fun z hz => split z (connectedComponentIn_subset _ _ hz))
      ⟨x, mem_connectedComponentIn off, hx⟩ hy

/-- **What a convex curve encloses.** The boundary of a bounded closed convex set with an interior
point, and what it encloses, make up the set. -/
theorem closure_enclosed_frontier {A : Set E} (hA : Convex ℝ A) (hc : IsClosed A) (hb : IsBounded A)
    (hi : (interior A).Nonempty) : closure (enclosed (frontier A)) = A := by
  rw [enclosed_frontier hA hc hb hi, hA.closure_interior_eq_closure_of_nonempty_interior hi,
    hc.closure_eq]

end Shapes
