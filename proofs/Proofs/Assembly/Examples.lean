import Proofs.Assembly.Pegs
import Proofs.Assembly.Rings
import Proofs.Assembly.Tolerance
import Proofs.Assembly.Turning

/-!
# Parts that fit and move

Parts as they are written in a file, one definition each, with a theorem on how they fit: a bar that turns in a window, pegs and holes, two
links of a chain, and a shaft and a hole with tolerances. Each kind comes with a part that does not fit.

A theorem about parts says that the kernel accepts them and what holds of their solids. The solids are closed, so `Disjoint` says that they do not
even touch, and `Disjoint` of the interiors that they do not overlap.

## Main statements

* `Examples.Assembly.bar_turns`, `Examples.Assembly.bar_sticks`: a bar that turns freely, and one that fits as drawn and hits when it turns.
* `Examples.Assembly.peg_fits`, `Examples.Assembly.peg_too_large`: a square peg of side 7 goes through a round hole of diameter 10, and one of
  side 7.1 in no position.
* `Examples.Assembly.rod_fits`, `Examples.Assembly.rod_too_large`: the same for a round peg in a square hole.
* `Examples.Assembly.links_hold`: two links of a chain.
* `Examples.Assembly.shaft_runs`: a shaft of 10 mm in its hole, for every size in the tolerances.

## Tags

example, clearance, peg, hole, chain link, tolerance
-/

open LeanKernel Solid Assembly Metric Set

namespace Examples.Assembly

theorem val_nat (n : ℕ) [n.AtLeastTwo] : (ofNat(n) : Surd).val = ofNat(n) := (Surd.val_ofRat _).trans (Rat.cast_ofNat n)

theorem fit_nat (n : ℕ) : (OfNat.ofNat n : Surd).Fit := Surd.fit_ofRat _

/-- Works out the values of the numbers of a part and compares them. -/
local macro "vals" : tactic => `(tactic| (simp only [val_nat, val_zero, Surd.val_one, Surd.val_ofRat]; norm_num))

/-! ### A bar that turns -/

/-- A bar with the sides 6 and 8. -/
def bar : Res Solid := .ok (block (vec (-3) (-4) 0) (vec 3 4 2))

/-- A plate with a square window that is 12 wide. -/
def wide : Res Solid := .ok (block (vec (-8) (-8) 0) (vec 8 8 2) \ block (vec (-6) (-6) (-1)) (vec 6 6 (2 + 1)))

/-- A plate with a square window that is 9 wide. -/
def narrow : Res Solid :=
  .ok (block (vec (-8) (-8) 0) (vec 8 8 2) \ block (vec (-.ofRat (9 / 2)) (-.ofRat (9 / 2)) (-1)) (vec (.ofRat (9 / 2)) (.ofRat (9 / 2)) (2 + 1)))

/-- The bar turns in the wide window and touches it at no angle. -/
theorem bar_turns : ∃ s t, bar = .ok s ∧ wide = .ok t ∧
    ∀ θ, Disjoint (turn 0 (vec 0 0 1).toSpace θ '' s.regular) t.regular := by
  refine ⟨_, _, rfl, rfl, ((barInWindow_holds 3 4 0 2 8 2 6 (fit_nat 3) (fit_nat 4) (fit_nat 0) (fit_nat 2) (fit_nat 8) (fit_nat 2) (fit_nat 6)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_).2).2 ?_⟩ <;> vals

/-- In the narrow window the bar clears as it is drawn, and at some angle it does not. -/
theorem bar_sticks : ∃ s t, bar = .ok s ∧ narrow = .ok t ∧ Disjoint s.regular t.regular ∧
    ∃ θ, ¬ Disjoint (turn 0 (vec 0 0 1).toSpace θ '' s.regular) t.regular := by
  have h := barInWindow_holds 3 4 0 2 8 2 (.ofRat (9 / 2)) (fit_nat 3) (fit_nat 4) (fit_nat 0) (fit_nat 2) (fit_nat 8) (fit_nat 2) (Surd.fit_ofRat _)
    (by vals) (by vals) (by vals) (by vals)
    (by vals) (by vals) (by vals)
    (by vals)
  refine ⟨_, _, rfl, rfl, h.1.2 ?_, not_forall.1 fun k => absurd (h.2.1 k) ?_⟩ <;> vals

/-! ### Pegs and holes -/

/-- A plate, 2 thick, with a round hole of diameter 10. -/
def bored : Res Solid := .ok (block (vec (-8) (-8) 0) (vec 8 8 2) \ cylinder (vec 0 0 (-1)) (vec 0 0 (2 + 1)) 5)

/-- What the drill took out. -/
def drill : Solid := cylinder (vec 0 0 (-1)) (vec 0 0 (2 + 1)) 5

/-- A square peg of side 7. -/
def peg : Res Solid := .ok (block (vec 0 0 0) (vec 7 7 6))

/-- A square peg of side 7.1. -/
def bigPeg : Res Solid := .ok (block (vec 0 0 0) (vec (.ofRat (71 / 10)) (.ofRat (71 / 10)) 6))

/-- The peg of side 7 goes through the round hole. -/
theorem peg_fits : ∃ s t, peg = .ok s ∧ bored = .ok t ∧ ∃ g, GoesThrough g 6 2 s.regular t.regular drill.regular := by
  obtain ⟨g, h, -⟩ := (squarePegRoundHole_holds 7 6 8 2 5 (fit_nat 7) (fit_nat 6) (fit_nat 8) (fit_nat 2) (fit_nat 5)
    (by vals) (by vals) (by vals) (by vals)
    (by vals)).1 (by vals)
  simp only [val_nat] at h
  exact ⟨_, _, rfl, rfl, g, h⟩

/-- The peg of side 7.1 goes through it in no position. -/
theorem peg_too_large : ∃ s t, bigPeg = .ok s ∧ bored = .ok t ∧ ¬ ∃ g, GoesThrough g 6 2 s.regular t.regular drill.regular := by
  have h := (squarePegRoundHole_holds (.ofRat (71 / 10)) 6 8 2 5 (Surd.fit_ofRat _) (fit_nat 6) (fit_nat 8) (fit_nat 2) (fit_nat 5)
    (by vals) (by vals) (by vals) (by vals)
    (by vals)).2
  simp only [val_nat, Surd.val_ofRat] at h
  exact ⟨_, _, rfl, rfl, fun k => absurd (h k) (by norm_num)⟩

/-- A round peg of diameter 12. -/
def rod : Res Solid := .ok (cylinder (vec 0 0 0) (vec 0 0 6) 6)

/-- A round peg of diameter 12.02. -/
def bigRod : Res Solid := .ok (cylinder (vec 0 0 0) (vec 0 0 6) (.ofRat (601 / 100)))

/-- What was cut out of `wide`. -/
def punch : Solid := block (vec (-6) (-6) (-1)) (vec 6 6 (2 + 1))

/-- The round peg as wide as the square hole goes through it. -/
theorem rod_fits : ∃ s t, rod = .ok s ∧ wide = .ok t ∧ ∃ g, GoesThrough g 6 2 s.regular t.regular punch.regular := by
  obtain ⟨g, h, -⟩ := (roundPegSquareHole_holds 6 6 8 2 6 (fit_nat 6) (fit_nat 6) (fit_nat 8) (fit_nat 2) (fit_nat 6)
    (by vals) (by vals) (by vals) (by vals)
    (by vals)).1 le_rfl
  simp only [val_nat] at h
  exact ⟨_, _, rfl, rfl, g, h⟩

/-- The wider one goes through it in no position. -/
theorem rod_too_large : ∃ s t, bigRod = .ok s ∧ wide = .ok t ∧ ¬ ∃ g, GoesThrough g 6 2 s.regular t.regular punch.regular := by
  have h := (roundPegSquareHole_holds (.ofRat (601 / 100)) 6 8 2 6 (Surd.fit_ofRat _) (fit_nat 6) (fit_nat 8) (fit_nat 2) (fit_nat 6)
    (by vals) (by vals) (by vals) (by vals)
    (by vals)).2
  simp only [val_nat, Surd.val_ofRat] at h
  exact ⟨_, _, rfl, rfl, fun k => absurd (h k) (by norm_num)⟩

/-! ### Two links of a chain -/

/-- A round link: a tube of radius 1 about a circle of radius 4. -/
def link : Res Solid := .ok (ring (vec 0 0 0) (vec 0 0 1) 4 1)

/-- The next link, through the first. -/
def nextLink : Res Solid := .ok (ring (vec 4 0 0) (vec 0 1 0) 4 1)

/-- **The two links do not come apart.** The first is held still. However the second is moved, without a jump and without overlapping the first, there is at
no time a plane between them. -/
theorem links_hold : ∃ s t, link = .ok s ∧ nextLink = .ok t ∧ Disjoint (interior s.regular) (interior t.regular) ∧
    ∀ g : unitInterval → (Space ≃ᵃⁱ[ℝ] Space), Continuous (fun q : unitInterval × Space => g q.1 q.2) → (∀ x, g 0 x = x) →
      (∀ τ, Disjoint (interior s.regular) (interior (g τ '' t.regular))) → ∀ τ, ¬ Separated s.regular (g τ '' t.regular) :=
  ⟨_, _, rfl, rfl, chainLink_holds 4 1 (fit_nat 4) (fit_nat 1) (by vals) (by vals)⟩

/-! ### Tolerances -/

/-- **A shaft that runs in its hole**, both of nominal diameter 10 (H7/g6): the hole from 10 to 10.015, the shaft from 9.986 to 9.995. Every such shaft,
pushed in to any depth `z`, keeps a gap of at least 0.0025 all round in every such hole. -/
theorem shaft_runs : ∀ d ∈ Icc (9.986 : ℝ) 9.995, ∀ D ∈ Icc (10 : ℝ) 10.015, ∀ z : ℝ,
    Disjoint (interior (shaft d 30 z)) (interior (holed 20 12 D)) ∧ ∀ x ∈ shaft d 30 z, ∀ y ∈ holed 20 12 D, 0.0025 ≤ dist x y :=
  (fitWithinTolerance_holds 9.986 9.995 10 10.015 0.0025 30 20 12 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)).1 (by norm_num)

/-- A gap of 0.003 all round is not kept by every shaft and hole in these tolerances. -/
theorem shaft_not_more : ¬ ∀ d ∈ Icc (9.986 : ℝ) 9.995, ∀ D ∈ Icc (10 : ℝ) 10.015, ∀ z : ℝ,
    Disjoint (interior (shaft d 30 z)) (interior (holed 20 12 D)) ∧ ∀ x ∈ shaft d 30 z, ∀ y ∈ holed 20 12 D, 0.003 ≤ dist x y :=
  fun h => absurd ((fitWithinTolerance_holds 9.986 9.995 10 10.015 0.003 30 20 12 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2 h) (by norm_num)

end Examples.Assembly
