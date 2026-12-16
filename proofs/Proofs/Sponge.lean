/-
The Menger sponge in a ball (`../Examples/Sponge.lean`), stated in Mathlib's terms: the solid is a set of points in
`Fin 3 → ℝ`, and `volume` is Mathlib's measure.
-/
import Proofs.Recipe
import Examples.Sponge

open LeanKernel Solid MeasureTheory Filter Topology

namespace Examples

/-- Evaluated by the proof checker with 8 bisections of space. Every two more bisections bring the bounds about twice as
close together and take twice as long. -/
theorem bounds_run : ((spongeInBall 1).volumeBetween 8).any (fun b => 14 ≤ b.1 && b.2 ≤ 21) = true := by decide +kernel

/-- The volume after one step, which the kernel gives as `95/12·π - 7`, lies between bounds computed inside the proof. -/
theorem volume_in_ball : volume.real (spongeInBall 1).body ∈ Set.Icc (14 : ℝ) 21 := by
  have h := volume_mem (by unfold spongeInBall; fit) (by unfold spongeInBall; boxed) 8 bounds_run
  exact_mod_cast h

/-- Each step only removes material. -/
theorem sponge_shrinks (n : ℕ) : (sponge (n + 1)).body ⊆ (sponge n).body := by
  have cut : ∀ (l : List Solid) (s : Solid), (cuts s l).body ⊆ s.body := by
    intro l; induction l with
    | nil => exact fun s => subset_rfl
    | cons a l h => exact fun s => (h (s \ a)).trans Set.sdiff_subset
  exact cut _ _

/-- Keeping 20 of every 27 parts of a volume of 27, again and again, leaves nothing in the limit. -/
theorem fades : Tendsto (fun n : ℕ => 27 * (20 / 27 : ℝ) ^ n) atTop (𝓝 0) := by
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (20 / 27 : ℝ) < 1)).const_mul 27

end Examples
