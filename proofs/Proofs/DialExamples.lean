import Proofs.DialAdder
import Proofs.DialDigits
import Proofs.DialFont
import Proofs.DialValidity

/-!
# Reading a constructed decimal and binary dial

The checks on a font concern the isolated reliefs. No property of the completed
dial is required of the font. Both dial recipes must succeed, and each window must
have an unobstructed view down to the tops of the strokes.

## Main statements

* `LeanKernel.Dial.formula_sum` shows and decodes the sum in the formula font.
* `LeanKernel.Dial.checked_success` checks every accepted placement and the full union.
* `LeanKernel.Dial.both_dials` builds both dials and proves their readouts.
* `LeanKernel.Dial.carry_example` reads 47 + 85, which carries twice.
* `LeanKernel.Dial.swapped` constructs a dial whose misplaced relief fails calibration.

Authors: Eric Vergo and GPT-6.3 Astra
-/

namespace LeanKernel.Dial

open DialRead

variable {n : ℕ} {font : Char → Solid}

/-- Tests on the decimal alphabet. Each digit is a nonempty constant section
throughout the height of its relief. The digit's identity can be recovered from it. -/
structure Alphabet (font : Char → Solid) : Prop where
  accepted : ∀ k : Fin 10, (font k.val.digitChar).no = none
  walls : ∀ k : Fin 10, PlanesWalls (font k.val.digitChar)
  inside : ∀ k : Fin 10, InCell (font k.val.digitChar)
  height : ∀ k : Fin 10, ∀ p ∈ (font k.val.digitChar).points, p 2 ≤ 1
  uniform : ∀ (k : Fin 10) (z : ℝ), 0 ≤ z → z ≤ 1 →
    sectionAt (font k.val.digitChar) z = ink font k.val.digitChar
  nonempty : ∀ k : Fin 10, (ink font k.val.digitChar).Nonempty
  distinct : Function.Injective (fun k : Fin 10 => ink font k.val.digitChar)

/-- Every window sees material, with the entire character visible up to the very top.
The disc backs the window and all space above the relief is clear. -/
def Sight (n : ℕ) (font : Char → Solid) (d : Solid) : Prop :=
  ∀ k : Fin n, (view d k).Nonempty ∧
    (∀ z : ℝ, 0 < z → z ≤ 1 → window d k z = ink font k.val.digitChar) ∧
    ∀ p : ℝ × ℝ, aperture p →
      pose k (spot p.1 p.2 (-1 / 2)) ∈ d.points ∧
      ∀ z : ℝ, 1 < z → pose k (spot p.1 p.2 z) ∉ d.points

/-- Two checked builds, each with a physical section and an arithmetic readout. -/
def BothDials (font : Char → Solid) : Prop :=
  (∃ d, checked (letters 10 font) = .ok d ∧ Sight 10 font d ∧ DecimalCertificate font d) ∧
  (∃ d, checked (letters 2 font) = .ok d ∧ Sight 2 font d ∧ BinaryCertificate font d)

/-- Every placed relief and the whole dial pass the surface checks. -/
theorem checked_success (g : Fin n → Solid) (ready : Ready n)
    (ok : ∀ i, (g i).no = none) (walls : ∀ i, PlanesWalls (g i)) :
    ∃ d, checked g = .ok d := by
  have valid (is : List (Fin n)) : ∃ d, lay g is = .ok d ∧ d.no = none := by
    induction is with
    | nil => exact ⟨disc n, rfl, ready.1⟩
    | cons i is ih =>
      obtain ⟨s, hs⟩ := place_success (ok i) (ready.2 i)
      obtain ⟨d, hd, accepted⟩ := ih
      refine ⟨s ∪ d, by rw [lay, hs, hd]; rfl, ?_⟩
      change (s.no <|> d.no) = none
      rw [place_valid (walls i) (ok i) hs, accepted]
      rfl
  obtain ⟨d, hd, accepted⟩ := valid (List.finRange n)
  refine ⟨d, (checked_iff g d).mpr ⟨ok, ?_, accepted⟩⟩
  unfold make
  rw [ready.1]
  exact hd

/-- The same view applies to any initial segment of the decimal alphabet. -/
theorem sight {d : Solid} (a : Alphabet font) (hn : n ≤ 10)
    (made : checked (letters n font) = .ok d) : Sight n font d := by
  let up : Fin n → Fin 10 := fun k => ⟨k.val, k.isLt.trans_le hn⟩
  have inside : ∀ k, InCell (letters n font k) := fun k => a.inside (up k)
  obtain ⟨ok, built, -⟩ := (checked_iff _ _).mp made
  intro k
  refine ⟨?_, ?_, ?_⟩
  · rw [all_seats made inside k]
    exact a.nonempty (up k)
  · intro z hz hz'
    exact (visible (letters n font) d (fun i => Solid.fit_of_no (ok i)) inside built k z hz
      hz').trans (a.uniform (up k) z hz.le hz')
  · intro p hp
    have r := ray _ d made inside (fun i => a.height (up i)) k p hp
    exact ⟨r.1, r.2.1⟩

/-- A single set of ten glyphs supplies both decimal and binary dials. -/
theorem both_dials (a : Alphabet font) : BothDials font := by
  constructor
  · obtain ⟨d, made⟩ := checked_success (letters 10 font) decimal_ready a.accepted a.walls
    exact ⟨d, made, sight a le_rfl made, decimal made a.inside a.distinct⟩
  · let up : Fin 2 → Fin 10 := fun k => ⟨k.val, by omega⟩
    obtain ⟨d, made⟩ := checked_success (letters 2 font) binary_ready
      (fun k => a.accepted (up k)) (fun k => a.walls (up k))
    refine ⟨d, made, sight a (by decide) made, binary made (fun k => a.inside (up k)) ?_⟩
    intro i j h
    have e : up i = up j := a.distinct h
    exact Fin.ext (congrArg (fun k : Fin 10 => k.val) e)

/-- Even an accepted dial with two distinct characters swapped fails calibration. -/
theorem swapped (a : Alphabet font) (i j : Fin 10) (ne : i ≠ j) :
    ∃ d, checked (letters 10 font ∘ Equiv.swap i j) = .ok d ∧
      view d i = ink font j.val.digitChar ∧ ¬ DecimalCertificate font d := by
  let g := letters 10 font ∘ Equiv.swap i j
  obtain ⟨d, made⟩ := checked_success g decimal_ready
    (fun k => a.accepted (Equiv.swap i j k)) (fun k => a.walls (Equiv.swap i j k))
  obtain ⟨ok, built, -⟩ := (checked_iff _ _).mp made
  have bad : view d i = ink font j.val.digitChar := by
    have s := visible g d (fun k => Solid.fit_of_no (ok k))
      (fun k => a.inside (Equiv.swap i j k)) built i (1 / 2) (by norm_num) (by norm_num)
    simpa only [g, Function.comp_apply, Equiv.swap_apply_left, letters, view, ink] using s
  exact ⟨d, made, bad, exchanged a.distinct i j ne bad⟩

/-- The lookup character is precisely Lean's decimal spelling of the seat. -/
theorem seat_spelling : ∀ k : Fin 10, (Nat.repr k.val).toList = [k.val.digitChar] := by
  decide +kernel

/-- The placed reliefs read one, three, two. Any padded decimal spelling with
the same glyphs represents exactly 132. -/
theorem carry_example {font : Char → Solid} {d : Solid}
    (made : checked (letters 10 font) = .ok d)
    (inside : ∀ k : Fin 10, InCell (font k.val.digitChar))
    (distinct : Function.Injective (fun k : Fin 10 => ink font k.val.digitChar)) :
    shown d 47 85 = [ink font '1', ink font '3', ink font '2'] ∧
      ∀ m : ℕ, (pad (Nat.repr m).toList).map (ink font) = shown d 47 85 → m = 132 := by
  have cert := decimal made inside distinct
  have he := (cert.2.2 47 85 (by decide) (by decide)).2.1
  have digits : pad (Nat.repr (47 + 85)).toList = ['1', '3', '2'] := by decide +kernel
  constructor
  · simpa only [digits, List.map_cons, List.map_nil] using he
  · exact fun m hm => decode cert 47 85 (by decide) (by decide) m hm

/-- The seven-segment digits supply every test used for reading a dial. -/
theorem segment_alphabet : Alphabet DialDigits.glyph :=
  ⟨DialDigits.ok, DialDigits.planesWalls, DialDigits.inCell, DialDigits.height,
   DialDigits.uniform, DialDigits.nonempty, DialDigits.injective⟩

/-- Decimal and binary readouts, with no hypotheses on the seven-segment font. -/
theorem segment_dials : BothDials DialDigits.glyph := both_dials segment_alphabet

/-- The decimal glyphs of the regular formula face meet the same tests. -/
theorem formula_alphabet : Alphabet formula :=
  ⟨formula_ok, formula_planesWalls, formula_inside, formula_height,
   formula_section, formula_nonempty, formula_injective⟩

/-- Decimal and binary readouts for the digits of the formula face. -/
theorem formula_dials : BothDials formula := both_dials formula_alphabet

/-- A specific checked dial carries 47 + 85. The formula glyphs read back as 132. -/
theorem formula_carry :
    ∃ d, checked (letters 10 formula) = .ok d ∧
      shown d 47 85 = [ink formula '1', ink formula '3', ink formula '2'] ∧
      ∀ m : ℕ, (pad (Nat.repr m).toList).map (ink formula) = shown d 47 85 → m = 132 := by
  obtain ⟨d, made, -⟩ := formula_dials.1
  exact ⟨d, made, carry_example made formula_inside formula_injective⟩

/-- The same checked decimal dial serves all pairs of two-digit inputs. Read the
formula glyphs in Lean's decimal spelling of the sum, padded on the left by zeroes.
Every decimal number whose padded spelling fits these windows equals that sum. -/
theorem formula_sum :
    ∃ d, numerals 10 formula = .ok d ∧ d.no = none ∧ Sight 10 formula d ∧
      ∀ a b : ℕ, a < 100 → b < 100 →
        AtRest (decimalAngles a b) (decimalStops a b) ∧
        shown d a b = (pad (Nat.repr (a + b)).toList).map (ink formula) ∧
        Reads 10 (ink formula) (shown d a b) (a + b) ∧
        ∀ m : ℕ, (pad (Nat.repr m).toList).map (ink formula) = shown d a b → m = a + b := by
  obtain ⟨d, built, seen, cert⟩ := formula_dials.1
  refine ⟨d, ((checked_iff _ _).mp built).2.1, cert.1, seen, ?_⟩
  intro a b ha hb
  obtain ⟨rest, written, read⟩ := cert.2.2 a b ha hb
  exact ⟨rest, written, read, decode cert a b ha hb⟩

end LeanKernel.Dial
