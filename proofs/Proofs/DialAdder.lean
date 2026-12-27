import Proofs.Dial
import Proofs.DialRead

/-!
# The glyphs of the sum

Read three copies of the same dial from the most significant place to the least.
All three windows are filled, with zeros on the left when necessary. An image is a
set of material points at half the height of the relief.

## Main statements

* `LeanKernel.Dial.decimal` relates the three sections to Lean's `Nat.repr`.
* `LeanKernel.Dial.binary` uses `Nat.toDigits 2`.
* `LeanKernel.Dial.decode` recovers the sum from any matching numeral.
* `LeanKernel.Dial.exchanged` rules out an interchange, even on an unused stop.
-/

namespace LeanKernel.Dial

open DialRead

variable {n : ℕ} {font : Char → Solid} {d : Solid}

/-- The character lookup is fixed before making the dial. -/
def letters (n : ℕ) (font : Char → Solid) (k : Fin n) : Solid :=
  font k.val.digitChar

/-- Only the finished dial and the stop determine this mask. -/
noncomputable def view (d : Solid) (k : Fin n) : Set (ℝ × ℝ) := window d k (1 / 2)

/-- Hundreds, tens and units in reading order. -/
noncomputable def shown (d : Solid) (a b : ℕ) : List (Set (ℝ × ℝ)) :=
  windows (fun _ => view d) (decimalStops a b)

/-- The places of weight four, two and one in reading order. -/
noncomputable def bitsShown (d : Solid) (a b : Fin 4) : List (Set (ℝ × ℝ)) :=
  windows (fun _ => view d) (binaryStops a b)

/-- Every seat is checked, even one that a pair of two-digit inputs cannot reach
on the hundreds wheel. Every reading of a displayed sum has the same value. -/
def DecimalCertificate (font : Char → Solid) (d : Solid) : Prop :=
  d.no = none ∧ (∀ k : Fin 10, view d k = ink font k.val.digitChar) ∧
    ∀ a b : ℕ, a < 100 → b < 100 →
      AtRest (decimalAngles a b) (decimalStops a b) ∧
      shown d a b = (pad (Nat.repr (a + b)).toList).map (ink font) ∧
      Reads 10 (ink font) (shown d a b) (a + b)

/-- Two binary digits per operand and three positions in the result. -/
def BinaryCertificate (font : Char → Solid) (d : Solid) : Prop :=
  d.no = none ∧ (∀ k : Fin 2, view d k = ink font k.val.digitChar) ∧
    ∀ a b : Fin 4, AtRest (binaryAngles a b) (binaryStops a b) ∧
      bitsShown d a b = (pad (Nat.toDigits 2 (a.val + b.val))).map (ink font) ∧
      Reads 2 (ink font) (bitsShown d a b) (a.val + b.val)

/-- Construction supplies every local equality of masks, before using arithmetic. -/
theorem all_seats (made : checked (letters n font) = .ok d)
    (inside : ∀ k : Fin n, InCell (font k.val.digitChar)) (k : Fin n) :
    view d k = ink font k.val.digitChar := by
  obtain ⟨ok, built, -⟩ := (checked_iff _ _).mp made
  exact visible _ d (fun i => Solid.fit_of_no (ok i)) inside built k _ (by norm_num) (by norm_num)

/-- Forward agreement needs no separation test between the characters of the font. -/
theorem display_sum (made : checked (letters 10 font) = .ok d)
    (inside : ∀ k : Fin 10, InCell (font k.val.digitChar))
    (a b : ℕ) (ha : a < 100) (hb : b < 100) :
    shown d a b = (pad (Nat.repr (a + b)).toList).map (ink font) :=
  (decimal_display (fun _ => view d) (ink font) (fun _ => all_seats made inside) a b ha hb).2

theorem decimal (made : checked (letters 10 font) = .ok d)
    (inside : ∀ k : Fin 10, InCell (font k.val.digitChar))
    (distinct : Function.Injective (fun k : Fin 10 => ink font k.val.digitChar)) :
    DecimalCertificate font d :=
  ⟨((checked_iff _ _).mp made).2.2, all_seats made inside,
    decimal_readout (fun _ => view d) (ink font) (fun _ => all_seats made inside) distinct⟩

theorem binary (made : checked (letters 2 font) = .ok d)
    (inside : ∀ k : Fin 2, InCell (font k.val.digitChar))
    (distinct : Function.Injective (fun k : Fin 2 => ink font k.val.digitChar)) :
    BinaryCertificate font d :=
  ⟨((checked_iff _ _).mp made).2.2, all_seats made inside,
    binary_readout (fun _ => view d) (ink font) (fun _ => all_seats made inside) distinct⟩

/-- A candidate number may have any length. Its matching images force its value. -/
theorem decode (cert : DecimalCertificate font d)
    (a b : ℕ) (ha : a < 100) (hb : b < 100) (m : ℕ)
    (read : (pad (Nat.repr m).toList).map (ink font) = shown d a b) : m = a + b :=
  (cert.2.2 a b ha hb).2.2.decimal_eq m read

/-- Even one misplaced distinct glyph contradicts full calibration. -/
theorem exchanged (distinct : Function.Injective (fun k : Fin 10 => ink font k.val.digitChar))
    (i j : Fin 10) (ne : i ≠ j) (bad : view d i = ink font j.val.digitChar) :
    ¬ DecimalCertificate font d :=
  fun cert => ne (distinct ((cert.2.1 i).symm.trans bad))

end LeanKernel.Dial
