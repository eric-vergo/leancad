import Proofs.Dial

/-!
# Reading a polygonal extrusion

A planar region is defined by its enclosing boundary, independently of the dial.
The section theorem transfers that region to an actual window on the solid.
-/

namespace LeanKernel.Dial

variable {n : ℕ}

/-- A section of a Cartesian product. The argument does not unfold a recipe. -/
private theorem section_product (s : Solid) (region : Set (ℝ × ℝ))
    (h : s.points = {x : Space | (x 0, x 1) ∈ region ∧ (0 : Surd).val ≤ x 2 ∧
      x 2 ≤ (1 : Surd).val})
    (z : ℝ) (hz : 0 ≤ z) (hz' : z ≤ 1) : sectionAt s z = region := by
  refine Set.ext fun q => ?_
  unfold sectionAt
  rw [h]
  change q ∈ region ∧ (0 : Surd).val ≤ z ∧ z ≤ (1 : Surd).val ↔ q ∈ region
  rw [Surd.val_nil, Surd.val_one]
  exact ⟨And.left, fun hq => ⟨hq, hz, hz'⟩⟩

/-- Transfer a point-set theorem to horizontal sections before instantiating the recipe. -/
private theorem section_of_outline
    (extr : List Solid.P2 → Surd → Surd → Solid)
    (pointSet : ∀ {p : Solid.P2} {rest : List Solid.P2} {lo hi : Surd},
      (∀ q ∈ p :: rest, q.1.Fit ∧ q.2.Fit) →
      (extr (p :: rest) lo hi).no = none → (extr (p :: rest) lo hi).points =
      {x : Space | (x 0, x 1) ∈ Spec.region p (rest.map .to ++ [.to p]) ∧
        lo.val ≤ x 2 ∧ x 2 ≤ hi.val}) :
    ∀ (p : Solid.P2) (rest : List Solid.P2),
      (∀ q ∈ p :: rest, q.1.Fit ∧ q.2.Fit) → (extr (p :: rest) 0 1).no = none →
      ∀ z : ℝ, 0 ≤ z → z ≤ 1 →
        sectionAt (extr (p :: rest) 0 1) z = Spec.region p (rest.map .to ++ [.to p]) := by
  intro p rest fit ok
  exact section_product (extr (p :: rest) 0 1) _ (pointSet fit ok)

/-- The extrusion reads as its closed plane region. -/
theorem polygon_section : PolygonSection :=
  section_of_outline Solid.extrude @Solid.points_extrude

/-- A straight-sided outline reads as the region that its vertices enclose. -/
theorem outline_visible (g : Fin n → Solid.P2 × List Solid.P2) (d : Solid)
    (fit : ∀ i, ∀ p ∈ (g i).1 :: (g i).2, p.1.Fit ∧ p.2.Fit)
    (ok : ∀ i, (polygon (g i).1 (g i).2).no = none)
    (inside : ∀ i, InCell (polygon (g i).1 (g i).2))
    (made : fromOutlines g = .ok d) (k : Fin n) (z : ℝ) (hz : 0 < z) (hz' : z ≤ 1) :
    window d k z = Spec.region (g k).1 ((g k).2.map .to ++ [.to (g k).1]) := by
  exact (visible (fun i => polygon (g i).1 (g i).2) d
    (fun i => Solid.fit_of_no (ok i)) inside made k z hz hz').trans
    (polygon_section _ _ (fit k) (ok k) z hz.le hz')

end LeanKernel.Dial
