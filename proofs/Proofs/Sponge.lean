import Proofs.Recipe
import Examples.Sponge

/-!
# The Menger sponge in a ball

In this file we state the Menger sponge in a ball (`../Examples/Sponge.lean`) in Mathlib's terms. The solid is a set
of points in `Fin 3 → ℝ`, and `volume` is Mathlib's measure.

## Main statements

* `Examples.volume_in_ball`: the volume after one step lies between 14 and 21.
* `Examples.sponge_shrinks`: each step only removes material.
* `Examples.fades`: keeping 20 of every 27 parts, again and again, leaves nothing in the limit.

## Tags

Menger sponge, fractal, volume, bounds
-/

open LeanKernel Solid MeasureTheory Filter Topology

namespace Examples

/-- The kernel's volume bounds for `spongeInBall 1` lie between 14 and 21. The proof checker evaluates them with 8
bisections of space. Every two more bisections bring the bounds about twice as close together and take twice as
long. -/
theorem bounds_run : ((spongeInBall 1).volumeBetween 8).any (fun b => 14 ≤ b.1 && b.2 ≤ 21) = true := by decide +kernel

/-- The volume after one step, which the kernel gives as `95/12·π - 7`, lies between bounds computed inside the
proof. -/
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

/-- Keeping 20 of every 27 parts of a volume of 27, again and again, leaves nothing in the limit:
$27 \cdot (20/27)^n \to 0$. -/
theorem fades : Tendsto (fun n : ℕ => 27 * (20 / 27 : ℝ) ^ n) atTop (𝓝 0) := by
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (20 / 27 : ℝ) < 1)).const_mul 27

end Examples
