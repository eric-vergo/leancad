import LeanKernel.LoftBody
import Proofs.Series
import Proofs.Specs

/-!
# Lofts with a straight skin

This file states that the volume of a loft with a straight skin lies between the two numbers that the kernel gives.

The kernel holds each piece of an outline, a line or an arc, by enclosures of its numbers. We say what solid it stands
for with real pieces: closed curves of lines and arcs whose numbers are in these enclosures (`Loft.Fits`). At each height
between two outlines the cross-section is bounded by the curve that joins equal places on both, point by point
(`Loft.curveAt`). The solid is what these curves enclose (`Loft.body`).

## Main definitions

* `LeanKernel.Loft.Piece`: a line or an arc in the plane.
* `LeanKernel.Loft.Fits`: real pieces that the numbers of a loft hold.
* `LeanKernel.Loft.body`: the solid.

## Main statements

* `LeanKernel.Loft.body_prism`: between two equal outlines the solid is what the outline encloses, at all heights between.
* `LeanKernel.Spec.loftVolume`, `LeanKernel.Spec.loftFits`: goals, which are not proved.

## Tags

loft, ruled surface, volume, enclosure
-/

open Set MeasureTheory

namespace LeanKernel

namespace Loft

/-- A line from `p` to `q`, or the arc of radius `r` about `c` from the angle `a` to the angle `e`. -/
inductive Piece where
  | line (p q : ℝ × ℝ)
  | arc (c : ℝ × ℝ) (r a e : ℝ)

/-- The point of a piece at the share `s` of its length. -/
noncomputable def Piece.at_ : Piece → ℝ → ℝ × ℝ
  | line p q, s => (1 - s) • p + s • q
  | arc c r a e, s => c + (r * Real.cos (a + s * (e - a)), r * Real.sin (a + s * (e - a)))

/-- The numbers of the piece, with lengths divided by `2ᵏ`, lie in the enclosures of the kernel's piece. -/
def Piece.In (k : ℤ) : Piece → Span → Prop
  | line p q, .line p' q' => length p.1 p'.1 ∧ length p.2 p'.2 ∧ length q.1 q'.1 ∧ length q.2 q'.2
  | arc c r a e, .arc c' r' a' e' =>
    length c.1 c'.1 ∧ length c.2 c'.2 ∧ length r r' ∧ a'.Holds Outline.bits a ∧ e'.Holds Outline.bits e
  | _, _ => False
where
  length (x : ℝ) (i : Fix) : Prop := i.Holds Outline.bits (x / 2 ^ k)

/-- How many pieces each outline of a loft has. -/
def around (t : Loft) : ℕ := t.spans[0]!.size

/-- `t.Fits c`, where `c i j` is the piece `j` of the outline `i`: the pieces of each outline make a closed curve, and
their numbers lie in the enclosures of `t`. -/
def Fits (t : Loft) (c : ℕ → ℕ → Piece) : Prop :=
  ∀ i < t.heights.size, ∀ j < t.around,
    (c i j).In t.scale (t.spans[i]!)[j]! ∧ (c i j).at_ 1 = (c i ((j + 1) % t.around)).at_ 0

/-- The curve at the share `u` of the height from one outline of `n` pieces to the next: each point is on the line
between two points of these outlines, at the same share of pieces with the same number. -/
def curveAt (n : ℕ) (b c : ℕ → Piece) (u : ℝ) : Set (ℝ × ℝ) :=
  {x | ∃ j < n, ∃ s ∈ Icc (0 : ℝ) 1, x = (1 - u) • (b j).at_ s + u • (c j).at_ s}

/-- A curve in the plane with the points that it cuts off from far away. -/
def filled (K : Set (ℝ × ℝ)) : Set (ℝ × ℝ) := K ∪ {x | x ∉ K ∧ Bornology.IsBounded (connectedComponentIn Kᶜ x)}

/-- The solid between the outlines `c i`, each at its height: a point is in it where the curve at its height encloses it. -/
def body (t : Loft) (c : ℕ → ℕ → Piece) : Set R3 :=
  {x | ∃ i, i + 1 < t.heights.size ∧ ∃ u ∈ Icc (0 : ℝ) 1,
    x 2 = (1 - u) * (t.heights[i]! : ℝ) + u * (t.heights[i + 1]! : ℝ) ∧
      (x 0, x 1) ∈ filled (curveAt t.around (c i) (c (i + 1)) u)}

/-- Between two outlines that are the same the solid is the right prism over what the outline encloses. -/
theorem body_prism {t : Loft} {c : ℕ → ℕ → Piece} (two : t.heights.size = 2)
    (up : t.heights[0]! < t.heights[1]!) (same : c 1 = c 0) :
    t.body c = {x | (x 0, x 1) ∈ filled (curveAt t.around (c 0) (c 0) 0) ∧
      (t.heights[0]! : ℝ) ≤ x 2 ∧ x 2 ≤ (t.heights[1]! : ℝ)} := by
  have still : ∀ u, curveAt t.around (c 0) (c 0) u = curveAt t.around (c 0) (c 0) 0 := fun u => by
    simp only [curveAt, ← add_smul, sub_add_cancel]
  have up' : (0 : ℝ) < (t.heights[1]! : ℝ) - (t.heights[0]! : ℝ) := sub_pos.2 (by exact_mod_cast up)
  ext x
  constructor
  · rintro ⟨i, hi, u, ⟨h0, h1⟩, hz, hx⟩
    obtain rfl : i = 0 := by omega
    simp only [zero_add, same, still] at hz hx
    exact ⟨hx, by nlinarith, by nlinarith⟩
  · rintro ⟨hx, h0, h1⟩
    refine ⟨0, by omega, (x 2 - t.heights[0]!) / (t.heights[1]! - t.heights[0]!), ⟨div_nonneg (sub_nonneg.2 h0) up'.le,
      (div_le_one up').2 (by linarith)⟩, ?_, ?_⟩
    · simp only [zero_add]; field_simp; ring
    · simp only [zero_add, same, still]; exact hx

end Loft

namespace Spec

/-- The volume of a loft with a straight skin is finite and lies between the kernel's two numbers, for all closed outlines
that its enclosures hold. Tilted outlines are left out. This is a goal: it is not proved. -/
def loftVolume : Prop := ∀ (l : List Loft.Outline) (matching : Loft.Matching) (t : Loft), (∀ s ∈ l, s.tilt = none) →
  Loft.through l (skin := .straight) (matching := matching) = .ok t → ∀ c, t.Fits c →
  MeasureTheory.volume (t.body c) ≠ ⊤ ∧ (t.volume.lo : ℝ) ≤ MeasureTheory.volume.real (t.body c) ∧
    MeasureTheory.volume.real (t.body c) ≤ t.volume.hi

/-- The enclosures of a loft hold the outlines that were given: there are closed curves in them, at the outlines' heights,
whose points are those of the outlines. Which points of two outlines belong together is not said. This is a goal: it is not
proved. -/
def loftFits : Prop := ∀ (l : List Loft.Outline) (matching : Loft.Matching) (t : Loft), (∀ s ∈ l, s.tilt = none) →
  (∀ s ∈ l, s.start.1.Fit ∧ s.start.2.Fit ∧ ∀ g ∈ s.legs, legFit g) →
  Loft.through l (skin := .straight) (matching := matching) = .ok t →
  t.heights.toList = l.map (·.height) ∧ ∃ c, t.Fits c ∧ ∀ i < l.length, ∀ s ∈ l[i]?,
    {x | ∃ j < t.around, ∃ u ∈ Icc (0 : ℝ) 1, x = (c i j).at_ u} = ⋃ P ∈ pieces s.start (s.legs ++ [.to s.start]), P

end Spec

end LeanKernel
