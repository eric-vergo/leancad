import Init

/-!
# Reading the three windows of an adder

Two forward entries drive three wheels. At a rest the position of each wheel selects one
digit. Read the windows from the highest place to the lowest, including any leading zeros.

## Main statements

* `DialRead.decimal_readout` gives the glyphs of Lean's decimal notation for the sum.
* `DialRead.binary_readout` gives the corresponding result for two binary inputs.
* `DialRead.Reads.unique` says that the same images cannot give two different numbers.

The geometric premise concerns every stop of every wheel, including stops never visited by
these additions. A comparison uses only the glyphs of the digits in the chosen base.

## Tags

decimal, binary, carry, readout
-/

namespace DialRead

namespace Adder

/-- What three dials show. -/
structure Dials where
  units : Fin 10
  tens : Fin 10
  hundreds : Fin 10
deriving DecidableEq, Repr

namespace Dials

/-- Positional value of the displayed digits. -/
def value (d : Dials) : Nat := 100 * d.hundreds.val + 10 * d.tens.val + d.units.val

/-- Carry into the highest wheel. -/
def stepHundreds (d : Dials) : Dials := { d with hundreds := d.hundreds + 1 }

/-- The tens wheel advances once, carrying into the hundreds on rollover. -/
def stepTens (d : Dials) : Dials :=
  let e := { d with tens := d.tens + 1 }
  if d.tens = 9 then e.stepHundreds else e

/-- The units wheel advances once, carrying into the tens on rollover. -/
def stepUnits (d : Dials) : Dials :=
  let e := { d with units := d.units + 1 }
  if d.units = 9 then e.stepTens else e

/-- Initial position. -/
def zero : Dials := ⟨0, 0, 0⟩

/-- Enter the units first, then the tens. -/
def dial (n : Nat) (d : Dials) : Dials :=
  Nat.repeat stepTens (n / 10) (Nat.repeat stepUnits (n % 10) d)

theorem value_stepTens (d : Dials) : d.stepTens.value = (d.value + 10) % 1000 := by
  obtain ⟨⟨u, hu⟩, ⟨t, ht⟩, ⟨h, hh⟩⟩ := d
  simp only [stepTens, stepHundreds, value]
  split <;> rename_i e <;> simp only [Fin.ext_iff, Fin.val_add] at * <;> simp at * <;> omega

theorem value_stepUnits (d : Dials) : d.stepUnits.value = (d.value + 1) % 1000 := by
  obtain ⟨⟨u, hu⟩, ⟨t, ht⟩, ⟨h, hh⟩⟩ := d
  simp only [stepUnits, stepTens, stepHundreds, value]
  split <;> (try split) <;> simp only [Fin.ext_iff, Fin.val_add] at * <;> simp at * <;> omega

theorem value_lt (d : Dials) : d.value < 1000 := by simp only [value]; omega

theorem value_repeat {f : Dials → Dials} {k : Nat} (hf : ∀ d, (f d).value = (d.value + k) % 1000)
    (n : Nat) (d : Dials) : (Nat.repeat f n d).value = (d.value + k * n) % 1000 := by
  induction n with
  | zero => simp [Nat.repeat, Nat.mod_eq_of_lt d.value_lt]
  | succ n ih => simp only [Nat.repeat, hf, ih, Nat.mul_add]; omega

theorem value_dial (n : Nat) (d : Dials) : (d.dial n).value = (d.value + n) % 1000 := by
  simp only [dial, value_repeat value_stepTens, value_repeat value_stepUnits]; omega

/-- Starting from zero, two entries below 100 give their sum. -/
theorem adds (a b : Nat) (ha : a < 100) (hb : b < 100) : ((zero.dial a).dial b).value = a + b := by
  rw [value_dial, value_dial]
  have : zero.value = 0 := rfl
  omega

/-- The value fixes each stop. -/
theorem value_inj {d e : Dials} (h : d.value = e.value) : d = e := by
  obtain ⟨⟨u, hu⟩, ⟨t, ht⟩, ⟨h', hh⟩⟩ := d
  obtain ⟨⟨u', hu'⟩, ⟨t', ht'⟩, ⟨h'', hh'⟩⟩ := e
  simp only [value] at h
  simp only [Dials.mk.injEq, Fin.mk.injEq]; omega

end Dials

/-! ## Angles in decimal digit pitches -/

/-- The next wheel advances by one digit as this one goes from 9 to 10. -/
def carry (x : Rat) : Rat :=
  let turns : Int := (x / 10).floor
  turns + max 0 (x - 10 * turns - 9)

/-- Wheel angles after `u` units clicks and `t` tens clicks by hand. -/
def angles (u t : Rat) : Rat × Rat × Rat :=
  let tens := t + carry u
  (u, tens, carry tens)

theorem carry_rest (n : Nat) : carry n = (n / 10 : Nat) := by
  have h : ((n : Rat) / 10).floor = ((n / 10 : Nat) : Int) := by
    have a : ((n / 10 : Nat) : Int) ≤ ((n : Rat) / 10).floor := by
      rw [Rat.le_floor_iff]
      have : ((n / 10 : Nat) : Rat) * 10 ≤ n := by exact_mod_cast (by omega : n / 10 * 10 ≤ n)
      have e : (((n / 10 : Nat) : Int) : Rat) = ((n / 10 : Nat) : Rat) := rfl
      rw [e]; grind
    have b : ((n : Rat) / 10).floor < ((n / 10 : Nat) : Int) + 1 := by
      rw [Rat.floor_lt_iff]
      have : (n : Rat) < ((n / 10 : Nat) : Rat) * 10 + 10 := by
        exact_mod_cast (by omega : n < n / 10 * 10 + 10)
      have e : ((((n / 10 : Nat) : Int) + 1 : Int) : Rat) = ((n / 10 : Nat) : Rat) + 1 := by
        push_cast
        rfl
      rw [e]; grind
    omega
  have small : (n : Rat) ≤ 10 * ((n / 10 : Nat) : Rat) + 9 := by
    exact_mod_cast (by omega : n ≤ 10 * (n / 10) + 9)
  have e : (((n / 10 : Nat) : Int) : Rat) = ((n / 10 : Nat) : Rat) := rfl
  simp only [carry, h, e]
  have z : max (0 : Rat) ((n : Rat) - 10 * ((n / 10 : Nat) : Rat) - 9) = 0 := by grind
  rw [z]; grind

/-- At rest the angles are whole and the stops show their last digits. -/
theorem angles_rest (u t : Nat) :
    let d := Nat.repeat Dials.stepTens t (Nat.repeat Dials.stepUnits u Dials.zero)
    ∃ x y z : Nat, angles u t = ((x : Rat), (y : Rat), (z : Rat)) ∧
      d.units.val = x % 10 ∧ d.tens.val = y % 10 ∧ d.hundreds.val = z % 10 := by
  refine ⟨u, t + u / 10, (t + u / 10) / 10, ?_, ?_⟩
  · have e : (t : Rat) + ((u / 10 : Nat) : Rat) = ((t + u / 10 : Nat) : Rat) := by push_cast; rfl
    simp only [angles, carry_rest, e]
  · have v := Dials.value_repeat Dials.value_stepTens t (Nat.repeat Dials.stepUnits u Dials.zero)
    rw [Dials.value_repeat Dials.value_stepUnits u] at v
    have z : Dials.zero.value = 0 := rfl
    rw [z] at v
    simp only [Dials.value] at v
    omega

end Adder

/-- Positions of the three windows. -/
inductive Place where
  | low | middle | high
deriving DecidableEq

/-- Ordinary place values, with a leading zero when needed. -/
def digit (b n : Nat) : Place → Nat
  | .low => n % b
  | .middle => n / b % b
  | .high => n / b / b % b

/-- The same unwrapped angles, in digit pitches, drive all three stops. -/
def AtRest {b : Nat} (a : Rat × Rat × Rat) (k : Place → Fin b) : Prop :=
  ∃ x y z : Nat, a = ((x : Rat), (y : Rat), (z : Rat)) ∧
    (k .low).val = x % b ∧ (k .middle).val = y % b ∧ (k .high).val = z % b

open Adder

/-- Final decimal stops after the two entries, including carries. -/
def decimalStops (a b : Nat) : Place → Fin 10 :=
  let d := (Dials.zero.dial a).dial b
  fun r => match r with
    | .low => d.units
    | .middle => d.tens
    | .high => d.hundreds

/-- Cumulative decimal wheel angles for both entries. -/
def decimalAngles (a b : Nat) : Rat × Rat × Rat :=
  angles (↑(a % 10 + b % 10) : Rat) (↑(a / 10 + b / 10) : Rat)

/-- Three binary wheels. A falling bit advances the next wheel. -/
structure Bits where
  low : Fin 2
  middle : Fin 2
  high : Fin 2

/-- A hand click or incoming carry on the middle wheel. -/
def Bits.middleClick (d : Bits) : Bits :=
  ⟨d.low, d.middle + 1, if d.middle = 1 then d.high + 1 else d.high⟩

/-- A hand click on the lowest wheel. -/
def Bits.lowClick (d : Bits) : Bits :=
  let next := { d with low := d.low + 1 }
  if d.low = 1 then next.middleClick else next

/-- Enter the low bit before the middle bit, as in decimal. -/
def Bits.enter (d : Bits) (n : Fin 4) : Bits :=
  let next := if n.val % 2 = 1 then d.lowClick else d
  if n.val / 2 = 1 then next.middleClick else next

/-- Final binary stops after two entries. -/
def binaryStops (a b : Fin 4) : Place → Fin 2 :=
  let d := ((Bits.mk 0 0 0).enter a).enter b
  fun r => match r with
    | .low => d.low
    | .middle => d.middle
    | .high => d.high

/-- Ideal transfer over the second half revolution, in half turns. -/
def transfer (x : Rat) : Rat :=
  let turns : Int := (x / 2).floor
  turns + max 0 (x - 2 * turns - 1)

/-- Cumulative binary wheel angles, in half turns. -/
def binaryAngles (a b : Fin 4) : Rat × Rat × Rat :=
  let u : Rat := ↑(a.val % 2 + b.val % 2)
  let t : Rat := ↑(a.val / 2 + b.val / 2)
  let v := t + transfer u
  (u, v, transfer v)

/-- Link entered operands to accumulated turns without discarding the tens carry. -/
theorem decimal_rest (a b : Nat) : AtRest (decimalAngles a b) (decimalStops a b) := by
  have same : Nat.repeat Dials.stepTens (a / 10 + b / 10)
        (Nat.repeat Dials.stepUnits (a % 10 + b % 10) Dials.zero) =
      (Dials.zero.dial a).dial b := by
    apply Dials.value_inj
    rw [Dials.value_repeat Dials.value_stepTens, Dials.value_repeat Dials.value_stepUnits,
      Dials.value_dial, Dials.value_dial]
    omega
  have ha := angles_rest (a % 10 + b % 10) (a / 10 + b / 10)
  dsimp only at ha
  rw [same] at ha
  exact ha

/-- Every stop gives the corresponding decimal digit of the sum. -/
theorem decimal_digits (a b : Nat) (ha : a < 100) (hb : b < 100) (r : Place) :
    (decimalStops a b r).val = digit 10 (a + b) r := by
  have h := Dials.adds a b ha hb
  simp only [Dials.value] at h
  cases r <;> simp only [decimalStops, digit] <;> omega

/-- Each full turn advances the next wheel by one half turn. -/
theorem transfer_rest (n : Nat) : transfer n = ((n / 2 : Nat) : Rat) := by
  let q := n / 2
  have lo : (q : Rat) * 2 ≤ n := by exact_mod_cast (by dsimp [q]; omega : q * 2 ≤ n)
  have hi : (n : Rat) ≤ (q : Rat) * 2 + 1 := by
    exact_mod_cast (by dsimp [q]; omega : n ≤ q * 2 + 1)
  have cast : ((q : Int) : Rat) = (q : Rat) := rfl
  have succ : (((q : Int) + 1 : Int) : Rat) = (q : Rat) + 1 := by push_cast; rfl
  have floor : ((n : Rat) / 2).floor = (q : Int) := by
    have lower : (q : Int) ≤ ((n : Rat) / 2).floor := by
      rw [Rat.le_floor_iff, cast]
      grind
    have upper : ((n : Rat) / 2).floor < (q : Int) + 1 := by
      rw [Rat.floor_lt_iff, succ]
      grind
    omega
  have still : max (0 : Rat) ((n : Rat) - 2 * (q : Rat) - 1) = 0 := by grind
  simp only [transfer, floor, cast, still]
  change (q : Rat) + 0 = (q : Rat)
  grind

/-- Independent finite verification of the clicks, paired with the transfer law.
The witnesses are totals of hand turns and incoming carries. -/
theorem binary_spec (a b : Fin 4) :
    AtRest (binaryAngles a b) (binaryStops a b) ∧
      ∀ r, (binaryStops a b r).val = digit 2 (a.val + b.val) r := by
  let x := a.val % 2 + b.val % 2
  let y := a.val / 2 + b.val / 2 + x / 2
  have check : ∀ i j : Fin 4,
      let u := i.val % 2 + j.val % 2
      let v := i.val / 2 + j.val / 2 + u / 2
      let k := binaryStops i j
      (k .low).val = u % 2 ∧ (k .middle).val = v % 2 ∧ (k .high).val = v / 2 % 2 ∧
      (k .low).val = digit 2 (i.val + j.val) .low ∧
      (k .middle).val = digit 2 (i.val + j.val) .middle ∧
      (k .high).val = digit 2 (i.val + j.val) .high := by decide
  obtain ⟨lo, mid, hi, u, v, w⟩ := check a b
  have pose : binaryAngles a b = ((x : Rat), (y : Rat), (↑(y / 2) : Rat)) := by
    let t := a.val / 2 + b.val / 2
    have total : (t : Rat) + ((x / 2 : Nat) : Rat) = ((t + x / 2 : Nat) : Rat) := by
      push_cast
      rfl
    change ((x : Rat), (t : Rat) + transfer x, transfer ((t : Rat) + transfer x)) = _
    rw [transfer_rest, total, transfer_rest]
  refine ⟨⟨x, y, y / 2, pose, lo, mid, hi⟩, ?_⟩
  intro r
  cases r
  · exact u
  · exact v
  · exact w

/-! ## Reading the windows -/

/-- Pad a short string with leading zeros, without truncating a longer one. -/
def pad (chars : List Char) : List Char :=
  List.replicate (3 - chars.length) '0' ++ chars

/-- The windows in reading order, from highest place to lowest. -/
def windows {b : Nat} {α : Type} (view : Place → Fin b → α) (stops : Place → Fin b) : List α :=
  [view .high (stops .high), view .middle (stops .middle), view .low (stops .low)]

/-- At least one sequence of digits matches the images. Every such sequence yields `n`
when its characters are read with Lean's positional decoder. -/
def Reads {α : Type} (base : Nat) (glyph : Char → α) (images : List α) (n : Nat) : Prop :=
  (∃ ks : List (Fin base), ks.map (fun k => glyph k.val.digitChar) = images) ∧
    ∀ ks : List (Fin base), ks.map (fun k => glyph k.val.digitChar) = images →
      Nat.ofDigitChars base (ks.map (fun k => k.val.digitChar)) 0 = n

/-- The images determine the number without consulting the mechanism or its inputs. -/
theorem Reads.unique {α : Type} {b m n : Nat} {glyph : Char → α} {images : List α}
    (hm : Reads b glyph images m) (hn : Reads b glyph images n) : m = n := by
  obtain ⟨ks, hk⟩ := hm.1
  exact (hm.2 ks hk).symm.trans (hn.2 ks hk)

private theorem three_digits {b n : Nat} (hb : 1 < b) (hn : n / b / b < b) :
    pad (Nat.toDigits b n) =
      [(n / b / b % b).digitChar, (n / b % b).digitChar, (n % b).digitChar] := by
  by_cases h : n < b
  · rw [Nat.toDigits_of_lt_base h, Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h]
    simp only [Nat.zero_div, Nat.zero_mod]
    rfl
  rw [Nat.toDigits_of_base_le hb (Nat.le_of_not_lt h)]
  by_cases ht : n / b < b
  · rw [Nat.toDigits_of_lt_base ht, Nat.div_eq_of_lt ht, Nat.mod_eq_of_lt ht, Nat.zero_mod]
    rfl
  rw [Nat.toDigits_of_base_le hb (Nat.le_of_not_lt ht), Nat.toDigits_of_lt_base hn,
    Nat.mod_eq_of_lt hn]
  rfl

/-- Leading zeros have no effect on the reading. -/
theorem read_pad {b : Nat} (hb : 1 < b) (ht : b ≤ 10) (n : Nat) :
    Nat.ofDigitChars b (pad (Nat.toDigits b n)) 0 = n := by
  rw [pad, Nat.ofDigitChars_append, Nat.ofDigitChars_replicate_zero, Nat.mul_zero,
    Nat.ofDigitChars_toDigits hb ht]

private theorem digit_list {b : Nat} (hb : 1 < b) (m : Nat) :
    ∃ ks : List (Fin b), ks.map (fun k => k.val.digitChar) = Nat.toDigits b m := by
  induction m using Nat.base_induction b hb with
  | single m hm => exact ⟨[⟨m, hm⟩], (Nat.toDigits_of_lt_base hm).symm⟩
  | digit m k hk hm ih =>
    obtain ⟨ks, hks⟩ := ih
    refine ⟨ks ++ [⟨k, hk⟩], ?_⟩
    simp only [← Nat.toDigits_append_toDigits hb hm hk, Nat.toDigits_of_lt_base hk,
      List.map_append, hks, List.map_cons, List.map_nil]

private theorem padded_digits {b : Nat} (hb : 1 < b) (m : Nat) :
    ∃ ks : List (Fin b), ks.map (fun k => k.val.digitChar) = pad (Nat.toDigits b m) := by
  obtain ⟨ks, hks⟩ := digit_list hb m
  let zeros := List.replicate (3 - (Nat.toDigits b m).length) (⟨0, by omega⟩ : Fin b)
  have chars : (zeros ++ ks).map (fun k => k.val.digitChar) = pad (Nat.toDigits b m) := by
    simp only [zeros, List.map_append, List.map_replicate, hks, pad,
      show Nat.digitChar 0 = '0' from rfl]
  exact ⟨zeros ++ ks, chars⟩

/-- Any natural number whose padded digits give these images must equal the reading. -/
theorem Reads.digits_eq {α : Type} {glyph : Char → α} {images : List α} {b n : Nat}
    (h : Reads b glyph images n) (hb : 1 < b) (ht : b ≤ 10) (m : Nat)
    (eq : (pad (Nat.toDigits b m)).map glyph = images) : m = n := by
  obtain ⟨ks, chars⟩ := padded_digits hb m
  have matchImages : ks.map (fun k => glyph k.val.digitChar) = images := by
    rw [← chars, List.map_map] at eq
    exact eq
  have read := h.2 _ matchImages
  rw [chars, read_pad hb ht] at read
  exact read

/-- No second number has the same sequence of glyphs in padded decimal notation. -/
theorem Reads.decimal_eq {α : Type} {glyph : Char → α} {images : List α} {n : Nat}
    (h : Reads 10 glyph images n) (m : Nat)
    (eq : (pad (Nat.repr m).toList).map glyph = images) : m = n := by
  rw [Nat.toList_repr] at eq
  exact h.digits_eq (by decide) (by decide) m eq

/-- Pairwise distinct digit glyphs let us recover any number from its padded glyphs. -/
theorem Reads.of_display {α : Type} {b n : Nat} {images : List α} {glyph : Char → α}
    (hg : Function.Injective (fun k : Fin b => glyph k.val.digitChar))
    (hb : 1 < b) (ht : b ≤ 10) (he : images = (pad (Nat.toDigits b n)).map glyph) :
    Reads b glyph images n := by
  obtain ⟨digits, chars⟩ := padded_digits hb n
  have same : digits.map (fun k => glyph k.val.digitChar) = images := by
    rw [he, ← chars, List.map_map]
    rfl
  refine ⟨⟨digits, same⟩, ?_⟩
  intro ks hk
  have eq : ks = digits :=
    (List.map_inj_right (f := fun k : Fin b => glyph k.val.digitChar)
      (fun _ _ h => hg h)).mp (hk.trans same.symm)
  rw [eq, chars, read_pad hb ht]

private theorem display {α : Type} {b n : Nat} (view : Place → Fin b → α) (glyph : Char → α)
    (hv : ∀ r k, view r k = glyph k.val.digitChar)
    (hb : 1 < b) (hn : n / b / b < b)
    (stops : Place → Fin b) (hd : ∀ r, (stops r).val = digit b n r) :
    windows view stops = (pad (Nat.toDigits b n)).map glyph := by
  rw [three_digits hb hn]
  simp only [windows, hv, hd, digit, List.map_cons, List.map_nil]

/-- The windows show the padded decimal sum even if some shapes coincide. -/
theorem decimal_display {α : Type} (view : Place → Fin 10 → α) (glyph : Char → α)
    (hv : ∀ r k, view r k = glyph k.val.digitChar)
    (a b : Nat) (ha : a < 100) (hb : b < 100) :
    AtRest (decimalAngles a b) (decimalStops a b) ∧
      windows view (decimalStops a b) = (pad (Nat.repr (a + b)).toList).map glyph := by
  rw [Nat.toList_repr]
  exact ⟨decimal_rest a b, display view glyph hv (by decide) (by omega)
    (decimalStops a b) (decimal_digits a b ha hb)⟩

/-- The windows show the padded binary sum even if both shapes coincide. -/
theorem binary_display {α : Type} (view : Place → Fin 2 → α) (glyph : Char → α)
    (hv : ∀ r k, view r k = glyph k.val.digitChar) (a b : Fin 4) :
    AtRest (binaryAngles a b) (binaryStops a b) ∧
      windows view (binaryStops a b) = (pad (Nat.toDigits 2 (a.val + b.val))).map glyph := by
  obtain ⟨rest, hs⟩ := binary_spec a b
  exact ⟨rest, display view glyph hv (by decide) (by omega) (binaryStops a b) hs⟩

/-- The three windows show the sum in Lean's decimal notation with leading zeros.
Any reading of the three shapes as decimal digits gives that same sum. -/
theorem decimal_readout {α : Type} (view : Place → Fin 10 → α) (glyph : Char → α)
    (hv : ∀ r k, view r k = glyph k.val.digitChar)
    (hg : Function.Injective (fun k : Fin 10 => glyph k.val.digitChar))
    (a b : Nat) (ha : a < 100) (hb : b < 100) :
    AtRest (decimalAngles a b) (decimalStops a b) ∧
      windows view (decimalStops a b) = (pad (Nat.repr (a + b)).toList).map glyph ∧
      Reads 10 glyph (windows view (decimalStops a b)) (a + b) := by
  obtain ⟨rest, he⟩ := decimal_display view glyph hv a b ha hb
  refine ⟨rest, he, Reads.of_display hg (by decide) (by decide) ?_⟩
  rw [Nat.toList_repr] at he
  exact he

/-- With two stops per wheel the three windows give the binary sum with leading zeros.
Any reading of the shapes as bits gives that sum. -/
theorem binary_readout {α : Type} (view : Place → Fin 2 → α) (glyph : Char → α)
    (hv : ∀ r k, view r k = glyph k.val.digitChar)
    (hg : Function.Injective (fun k : Fin 2 => glyph k.val.digitChar))
    (a b : Fin 4) :
    AtRest (binaryAngles a b) (binaryStops a b) ∧
      windows view (binaryStops a b) = (pad (Nat.toDigits 2 (a.val + b.val))).map glyph ∧
      Reads 2 glyph (windows view (binaryStops a b)) (a.val + b.val) := by
  obtain ⟨rest, he⟩ := binary_display view glyph hv a b
  exact ⟨rest, he, Reads.of_display hg (by decide) (by decide) he⟩

end DialRead
