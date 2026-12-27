import Proofs.Lettering
import Proofs.Primitives

/-!
# The half-depth section lies between the checked corner rectangles

For a linear functional, some corner maximizes its value on each rectangle.
The sample lies partway between them. A bound strict on the far rectangle
stays strict at the sample even if equality holds on the near rectangle.

## Main statements

* `sample_between` puts the reading point between the two checked rectangles.
* `across_ok` applies a plane or interval certificate to the point.

Authors: Eric Vergo and GPT-6.3 Astra (OpenAI)
-/

namespace LeanKernel.Lettering

/-- A supporting bound on both sets of corners holds at the point. If the
bound on the far corners is strict, the point satisfies it strictly. -/
structure BetweenFaces (near far : List P3) (x : Space) : Prop where
  fit : ∀ p ∈ near ++ far, p.Fit
  upper : ∀ (n : V3 ℝ) (d : ℝ), (∀ p ∈ near, n.dot p.real ≤ d) →
    (∀ p ∈ far, n.dot p.real ≤ d) → n.dot (coords x) ≤ d
  strict : ∀ (n : V3 ℝ) (d : ℝ), (∀ p ∈ near, n.dot p.real ≤ d) →
    (∀ p ∈ far, n.dot p.real < d) → n.dot (coords x) < d

/-- The far rectangle is on the back of the patch for a recess and at the
top of the relief for a raised character. -/
def limit (patch : Patch) (style : Style) : ℚ :=
  match style.role with
  | .cut => -patch.back
  | .raised => style.depth

/-- Both kinds of sample lie between the checked sets of corners. -/
def SampleBetween : Prop :=
  ∀ {p : Patch} {s : Style} {q : ℝ × ℝ},
    p.frame.o.Fit → p.frame.i.Fit → p.frame.j.Fit → p.frame.k.Fit →
    0 < s.depth → (s.role = .cut → s.depth < p.back) →
    q ∈ window p.width p.height →
    BetweenFaces (corners p 0) (corners p (limit p s)) (sample p s q)

/-- The sign required for one primitive side is valid at the sample. -/
def AcrossOK : Prop :=
  ∀ {near far : List P3} {x : Space}, BetweenFaces near far x →
    ∀ {s : Surf × Bool}, s.1.Fit → ∀ {openNear inside : Bool},
    across near far openNear inside s = true →
      ((if s.2 then x ∉ s.1.points else x ∈ s.1.points) ↔ inside = true)

end LeanKernel.Lettering
