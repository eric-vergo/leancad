import Examples.DialCell
import Proofs.Profiles
import Proofs.RegularPrimitives
import Proofs.Reported

/-!
# The local coordinates of a raised numeral

The outline is the cross section of the isolated relief. For an accepted polygonal
extrusion it agrees, including the boundary, with the plane region enclosed by the
input vertices. Clipping any relief to the cell enforces the aperture bounds.
-/

namespace LeanKernel.Dial

/-- The rectangular opening in local coordinates. -/
def aperture (p : ℝ × ℝ) : Prop := (0 ≤ p.1 ∧ p.1 ≤ 1) ∧ |p.2| ≤ 1

/-- All material lies over the aperture. -/
def InCell (s : Solid) : Prop := ∀ p ∈ s.points, (0 ≤ p 0 ∧ p 0 ≤ 1) ∧ |p 1| ≤ 1

/-- A horizontal section in the original coordinates of the glyph. -/
def sectionAt (s : Solid) (z : ℝ) : Set (ℝ × ℝ) :=
  {p | spot p.1 p.2 z ∈ s.points}

/-- The glyph of a character in the font, read halfway up the relief. -/
noncomputable def ink (font : Char → Solid) (c : Char) : Set (ℝ × ℝ) :=
  sectionAt (font c) (1 / 2)

/-- The cross section of a polygon is its planar region at every relief height. -/
def PolygonSection : Prop :=
  ∀ (p : Solid.P2) (rest : List Solid.P2),
    (∀ q ∈ p :: rest, q.1.Fit ∧ q.2.Fit) → (polygon p rest).no = none →
    ∀ z : ℝ, 0 ≤ z → z ≤ 1 →
      sectionAt (polygon p rest) z = Spec.region p (rest.map .to ++ [.to p])

theorem prism_ok : prism.no = none := by decide +kernel

theorem prism_points (p : Space) :
    p ∈ prism.points ↔ aperture (p 0, p 1) ∧ 0 ≤ p 2 ∧ p 2 ≤ 1 := by
  unfold prism
  rw [Solid.points_block _ _ prism_ok]
  have lo : Spec.pt (vec 0 (-1) 0) = ![0, -1, 0] := by
    simp [Spec.pt, vec, Surd.val_nil, Surd.val_neg, Surd.val_one]
  have hi : Spec.pt (vec 1 1 1) = ![1, 1, 1] := by
    simp [Spec.pt, vec, Surd.val_one]
  rw [lo, hi, Set.mem_preimage, Set.mem_Icc]
  constructor
  · rintro ⟨a, b⟩
    exact ⟨⟨⟨a 0, b 0⟩, abs_le.mpr ⟨a 1, b 1⟩⟩, a 2, b 2⟩
  · rintro ⟨⟨⟨x, x'⟩, y⟩, z, z'⟩
    obtain ⟨y, y'⟩ := abs_le.mp y
    constructor
    · intro i
      fin_cases i
      exacts [x, y, z]
    · intro i
      fin_cases i
      exacts [x', y', z']

theorem clip_inside (s : Solid) : InCell (clip s) := by
  intro p h
  change p ∈ s.points ∩ prism.points at h
  exact ((prism_points p).mp h.2).1

/-- A relief already within the opening retains every point at the reading height. -/
theorem section_clip {s : Solid} (h : InCell s) {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1) :
    sectionAt (clip s) z = sectionAt s z := by
  ext p
  let q := spot p.1 p.2 z
  change q ∈ s.points ∩ prism.points ↔ q ∈ s.points
  exact ⟨And.left, fun hs => ⟨hs, (prism_points q).mpr ⟨h q hs, hz, hz'⟩⟩⟩

theorem clip_height (s : Solid) (p : Space) (h : p ∈ (clip s).points) : p 2 ≤ 1 := by
  change p ∈ s.points ∩ prism.points at h
  exact ((prism_points p).mp h.2).2.2

end LeanKernel.Dial
