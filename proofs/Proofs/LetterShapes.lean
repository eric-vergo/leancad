import LeanKernel.Contours
import Proofs.Profiles
import Proofs.Reported
import Proofs.Within

/-!
# Sections of an extrusion with holes

Each polygon encloses its region in the real plane, including the polygon
itself. A cut removes the region of each hole, including its boundary.
An island in a hole has its own rim. We use the raw point set throughout.

## Main statements

* `component_section` identifies every slice of a checked component and
  bounds the whole region by the rectangle containing its vertices.

Authors: Eric Vergo and GPT-6.3 Astra (OpenAI)
-/

namespace LeanKernel.Lettering

open Solid (P2 Perforated)

/-- The rectangular patch in the coordinates of the face. -/
def window (w h : ℝ) : Set (ℝ × ℝ) :=
  {q | (0 ≤ q.1 ∧ q.1 ≤ w) ∧ 0 ≤ q.2 ∧ q.2 ≤ h}

/-- Each vertex has well-formed coordinates in the rectangle. -/
def Vertex (w h : ℝ) (p : P2) : Prop :=
  (p.1.Fit ∧ p.2.Fit) ∧ (p.1.val, p.2.val) ∈ window w h

/-- Close a polygon back to its first point and take the region it encloses. -/
noncomputable def enclosed : List P2 → Set (ℝ × ℝ)
  | [] => ∅
  | p :: rest => Spec.region p (rest.map .to ++ [.to p])

/-- The part of a rim that survives its own holes. -/
def shape (o : Perforated) : Set (ℝ × ℝ) :=
  {q | q ∈ enclosed o.rim ∧ ∀ hole ∈ o.holes, q ∉ enclosed hole}

/-- A component is fit for placement. Its plane region is in the patch and its
raw points form the precise vertical product of that region and the height interval. -/
def ComponentSection : Prop :=
  ∀ {w h : ℝ} {loops : List (List P2)} {os : List Perforated} {o : Perforated}
    {lo hi : Surd}, lo.Fit → hi.Fit → (∀ l ∈ loops, ∀ p ∈ l, Vertex w h p) →
    Solid.outlines loops = .ok os → o ∈ os → (o.extrude lo hi).no = none →
      (o.extrude lo hi).Fit ∧ shape o ⊆ window w h ∧
        ∀ x : Space, x ∈ (o.extrude lo hi).points ↔
          (x 0, x 1) ∈ shape o ∧ lo.val ≤ x 2 ∧ x 2 ≤ hi.val

end LeanKernel.Lettering
