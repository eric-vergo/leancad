import Examples.DialCut
import Proofs.DialExamples

/-!
# Reading an engraving

The visible mark is where material is absent inside the aperture. The entire cut
has the same shape from just above the floor through the face of the dial.
The results concern the point sets of the constructed recipes.

Authors: Eric Vergo and GPT-6.3 Astra
-/

namespace LeanKernel.Dial

variable {n : ℕ} {font : Char → Solid}

/-- Read the cut at half its depth, using only the final part and the chosen stop. -/
noncomputable def engravedView (d : Solid) (k : Fin n) : Set (ℝ × ℝ) :=
  {p | aperture p ∧ pose k (spot p.1 p.2 (1 / 4)) ∉ d.points}

/-- The floor and backing remain. The space above the face is clear. At each depth
in the cut, the absent material agrees with the image in both directions. -/
def EngravedRay (d : Solid) (k : Fin n) (image : Set (ℝ × ℝ)) : Prop :=
  ∀ p : ℝ × ℝ, aperture p →
    (∀ z : ℝ, -1 ≤ z → z ≤ 0 → pose k (spot p.1 p.2 z) ∈ d.points) ∧
    (∀ z : ℝ, 1 / 2 < z → pose k (spot p.1 p.2 z) ∉ d.points) ∧
    ∀ z : ℝ, 0 < z → z ≤ 1 / 2 →
      (pose k (spot p.1 p.2 z) ∉ d.points ↔ p ∈ image)

/-- Each such alphabet yields a checked decimal tool and an accepted engraved dial. -/
def DecimalCut : Prop :=
  ∀ {font : Char → Solid}, Alphabet font →
    ∃ d, checked (letters 10 font) = .ok d ∧ (engrave 10 d).no = none ∧
      ∀ k : Fin 10, engravedView (engrave 10 d) k = ink font k.val.digitChar ∧
        EngravedRay (engrave 10 d) k (ink font k.val.digitChar)

/-- The same tool construction and depth test work for the two binary positions. -/
def BinaryCut : Prop :=
  ∀ {font : Char → Solid}, Alphabet font →
    ∃ d, checked (letters 2 font) = .ok d ∧ (engrave 2 d).no = none ∧
      ∀ k : Fin 2, engravedView (engrave 2 d) k = ink font k.val.digitChar ∧
        EngravedRay (engrave 2 d) k (ink font k.val.digitChar)

/-- A rectangular stroke in each of two opposite seats. The test probes the face,
the middle of both cuts, uncut metal, the floor and the clearance above the metal. -/
private def cutExample : Bool :=
  let bar := Solid.block (vec 0 (.ofRat (-1 / 4)) 0) (vec 1 (.ofRat (1 / 4)) 1)
  match checked (fun _ : Fin 2 => bar) with
  | .error _ => false
  | .ok tool =>
    let d := engrave 2 tool
    let has (x y z : Rat) := d.holds (vec (.ofRat x) (.ofRat y) (.ofRat z))
    d.no.isNone && !has (5 / 2) 0 (1 / 2) && !has (5 / 2) 0 (1 / 4) &&
      !has (-5 / 2) 0 (1 / 4) && has (5 / 2) (3 / 4) (1 / 4) &&
      has (5 / 2) 0 0 && !has (5 / 2) (3 / 4) (3 / 4)

#guard cutExample

end LeanKernel.Dial
