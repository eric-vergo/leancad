import BrepBench.boolean.boxes_common
import BrepBench.boolean.boxes_cut
import BrepBench.boolean.boxes_sharing_a_face
import BrepBench.boolean.boxes_sharing_part_of_a_face
import BrepBench.boolean.boxes_union
import BrepBench.boolean.pin_fin_heat_sink
import BrepBench.primitives.box
import BrepBench.tangent.boxes_a_hair_apart_united
import BrepBench.tangent.hairline_slot
import BrepBench.tangent.small_box_widened_a_hundredth_cut
import BrepBench.tangent.small_cube_raised_a_hundredth_common
import BrepBench.tangent.small_cube_raised_a_hundredth_cut
import BrepBench.tangent.small_cube_raised_a_hundredth_united
import Proofs.Blocks

/-!
# Volumes of the brep-bench cases made from blocks

In this file we prove, for the cases of brep-bench that are Boolean combinations of blocks, that the
kernel reports the volume of the regularized point set. Each theorem names a case, the number that
the kernel reports for it, and the volume of the set of points (`Solid.VolumeIs`).

Each proof runs the kernel on one recipe inside Lean's proof checker (`block_volume`). So a theorem
here is about that recipe, and says nothing of another one.

`pin_fin_heat_sink_volume` says less than the others: it gives the volume of the set of points, and
nothing about the kernel's report.

## Tags

brep-bench, volume, block, CSG
-/

namespace LeanKernel.BlockCases

open BrepBench

theorem box : ∃ s, primitives.box.solid () = .ok s ∧ s.VolumeIs 6000 :=
  ⟨_, rfl, by block_volume⟩

theorem boxes_common : ∃ s, boolean.boxes_common.solid () = .ok s ∧ s.VolumeIs 250 :=
  ⟨_, rfl, by block_volume⟩

theorem boxes_cut : ∃ s, boolean.boxes_cut.solid () = .ok s ∧ s.VolumeIs 750 :=
  ⟨_, rfl, by block_volume⟩

-- The proof checker needs many steps to run the kernel on this recipe.
set_option maxHeartbeats 1000000 in
theorem boxes_union : ∃ s, boolean.boxes_union.solid () = .ok s ∧ s.VolumeIs 1750 :=
  ⟨_, rfl, by block_volume⟩

theorem boxes_sharing_a_face :
    ∃ s, boolean.boxes_sharing_a_face.solid () = .ok s ∧ s.VolumeIs 2000 :=
  ⟨_, rfl, by block_volume⟩

theorem boxes_sharing_part_of_a_face :
    ∃ s, boolean.boxes_sharing_part_of_a_face.solid () = .ok s ∧ s.VolumeIs 2000 :=
  ⟨_, rfl, by block_volume⟩

-- The proof checker needs many steps to run the kernel on this recipe.
set_option maxHeartbeats 1000000 in
theorem boxes_a_hair_apart_united :
    ∃ s, tangent.boxes_a_hair_apart_united.solid () = .ok s ∧
      s.VolumeIs (240 + (10 + 11 / 10 ^ 7) * (6 - 21 / 10 ^ 8) * (4 + 1005 / 10 ^ 8) -
        10 * (6 - 21 / 10 ^ 8) * 4) :=
  ⟨_, rfl, by block_volume⟩

theorem small_box_widened_a_hundredth_cut :
    ∃ s, tangent.small_box_widened_a_hundredth_cut.solid () = .ok s ∧
      s.VolumeIs (3 / 2000 * ((303 / 200000) ^ 2 - (3 / 2000) ^ 2)) :=
  ⟨_, rfl, by block_volume⟩

theorem hairline_slot :
    ∃ s, tangent.hairline_slot.solid () = .ok s ∧ s.VolumeIs (1000 - 50 / 10 ^ 6) :=
  ⟨_, rfl, by block_volume⟩

theorem small_cube_raised_a_hundredth_common :
    ∃ s, tangent.small_cube_raised_a_hundredth_common.solid () = .ok s ∧
      s.VolumeIs ((3 / 2000) ^ 2 * (3 / 2000 - 3 / 200000)) :=
  ⟨_, rfl, by block_volume⟩

theorem small_cube_raised_a_hundredth_cut :
    ∃ s, tangent.small_cube_raised_a_hundredth_cut.solid () = .ok s ∧
      s.VolumeIs ((3 / 2000) ^ 2 * (3 / 200000)) :=
  ⟨_, rfl, by block_volume⟩

theorem small_cube_raised_a_hundredth_united :
    ∃ s, tangent.small_cube_raised_a_hundredth_united.solid () = .ok s ∧
      s.VolumeIs ((3 / 2000) ^ 2 * (3 / 2000 + 3 / 200000)) :=
  ⟨_, rfl, by block_volume⟩

/-- The sweep of the recipe that a case makes gives the volume of its regularized point set. -/
theorem exists_volume_of_sweep {m : Res Solid} {q : ℚ}
    (h : (m.toOption.bind Solid.blocks?).map (·.volume) = some q) :
    ∃ s, m = .ok s ∧ MeasureTheory.volume s.regular = ENNReal.ofReal q := by
  cases m with
  | error _ => cases h
  | ok s =>
    obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.1 h
    exact ⟨s, rfl, (Solid.volume_of_blocks? ht).2.1⟩

/-- The regularized point set of brep-bench's heat sink with 150 pins has the volume `15600`. This is
about the set of points only. It does not say what the kernel reports. -/
theorem pin_fin_heat_sink_volume : ∃ s, boolean.pin_fin_heat_sink.solid () = .ok s ∧
    MeasureTheory.volume s.regular = ENNReal.ofReal (15600 : ℚ) :=
  exists_volume_of_sweep (by decide +kernel)

end LeanKernel.BlockCases
