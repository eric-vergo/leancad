import Proofs.LetterSupport

/-!
# Reading a word from the finished part

At half depth within the specified patch, a raised character consists of
material and a cut character consists of gaps. The measurement needs neither
the original solid nor the table of glyphs.

## Main statements

* `mark_observation` identifies the measured set with the complete ordered row.

Authors: Eric Vergo and GPT-6.3 Astra (OpenAI)
-/

namespace LeanKernel.Lettering

/-- Read only the finished part in the patch at the signed half depth. -/
def observed (result : Solid) (patch : Patch) (style : Style) : Set (ℝ × ℝ) :=
  {q | q ∈ window patch.width patch.height ∧
    match style.role with
    | .cut => sample patch style q ∉ result.points
    | .raised => sample patch style q ∈ result.points}

/-- Every point read on the marked part belongs to the ordered row of
glyphs, and every point of the row can be read there. -/
def MarkObservation : Prop :=
  ∀ (host : Solid) (patch : Patch) (style : Style) (table : Table) (word : String)
    (result : Solid), mark host patch style table word = .ok result →
    ∃ ss, Printed patch style table word ss ∧ observed result patch style = row ss

/-- A successful mark can be read directly on the finished solid. -/
theorem mark_observation : MarkObservation := by
  intro host patch style table word result made
  obtain ⟨ss, printed, eq⟩ := mark_section host patch style table word result made
  have support := supported_face host patch style table word result made
  refine ⟨ss, printed, ?_⟩
  ext q
  constructor
  · rintro ⟨hq, reading⟩
    have base := support hq
    rw [← eq]
    cases role : style.role <;>
      simp only [changed, available, Set.mem_ofPred_eq, role] at base reading ⊢
    · exact ⟨reading, base⟩
    · exact ⟨base, reading⟩
  · intro ink
    refine ⟨printed.2.2.2.2 ink, ?_⟩
    rw [← eq] at ink
    cases role : style.role <;> simp only [changed, Set.mem_ofPred_eq, role] at ink ⊢
    · exact ink.1
    · exact ink.2

end LeanKernel.Lettering
