import Proofs.DialBounds
import Proofs.DialExamples

/-!
# The complete raised glyph at each stop

`formula_window` relates the observed material at any reading height to the
untrimmed vertical extrusion. `raised_image` justifies the use of a single
horizontal section for the arithmetic readout in `formula_sum`.

Authors: Eric Vergo and GPT-6.3 Astra
-/

namespace LeanKernel.Dial

variable {n : ℕ} {font : Char → Solid}

/-- Read a raised character over the whole height band. A point counts only if
backing, clearance and material at every height agree. -/
def raisedImage (d : Solid) (k : Fin n) : Set (ℝ × ℝ) :=
  {p | aperture p ∧ pose k (spot p.1 p.2 (-1 / 2)) ∈ d.points ∧
    (∀ z : ℝ, 1 < z → pose k (spot p.1 p.2 z) ∉ d.points) ∧
    ∀ z : ℝ, 0 < z → z ≤ 1 → pose k (spot p.1 p.2 z) ∈ d.points}

/-- The half-height image used in the arithmetic proof is exactly the whole
raised image, including the backing and clearance tests. -/
theorem raised_image {d : Solid} (s : Sight n font d) (k : Fin n) :
    raisedImage d k = view d k := by
  ext p
  constructor
  · rintro ⟨hp, -, -, fill⟩
    exact ⟨hp, fill (1 / 2) (by norm_num) (by norm_num)⟩
  · intro h
    have hp : aperture p := h.1
    obtain ⟨base, clear⟩ := (s k).2.2 p hp
    refine ⟨hp, base, clear, ?_⟩
    intro z hz hz'
    have e : window d k z = view d k :=
      ((s k).2.1 z hz hz').trans ((s k).2.1 (1 / 2) (by norm_num) (by norm_num)).symm
    have hit : p ∈ window d k z := e.symm ▸ h
    exact hit.2

/-- At every seat and every height in the relief, the material in the window
agrees with the whole untrimmed section and with Lean's spelling of the seat. -/
theorem formula_window {d : Solid} (made : numerals 10 formula = .ok d)
    (k : Fin 10) (z : ℝ) (hz : 0 < z) (hz' : z ≤ 1) :
    window d k z = sectionAt (Numerals.columns k.val.digitChar) z ∧
      [window d k z] = (Nat.repr k.val).toList.map (ink formula) := by
  have h : window d k z = sectionAt (formula k.val.digitChar) z :=
    visible (letters 10 formula) d formula_fit formula_inside made k z hz hz'
  refine ⟨h.trans (formula_untrimmed k z hz.le hz'), ?_⟩
  rw [seat_spelling k, h, formula_section k z hz.le hz']
  rfl

end LeanKernel.Dial
