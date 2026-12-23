import Proofs.LoftSection
import Proofs.RoundArea

/-!
# The area of a cross-section of a loft

In this file we prove that each cross-section of a loft with a straight skin through outlines of lines and arcs is a simple closed
curve of smooth pieces, and that the area of what it encloses is half the integral round it, up to its sign.

## Main definitions

* `LeanKernel.Loft.sect`: the pieces of a cross-section, and `LeanKernel.Loft.sect'` how their points move.

## Main statements

* `LeanKernel.Planar.closedCurve_of_same`: pieces with the same point only at the same place of the way round make a closed curve.
* `LeanKernel.Loft.track_sect`: the points of these pieces are the curve `Loft.curveAt` of the statements about lofts.
* `LeanKernel.Loft.Made.closedCurve_sect`: a cross-section is a simple closed curve.
* `LeanKernel.Loft.Made.volume_filled`: the area of what it encloses.
* `LeanKernel.Loft.volume_filled_of_through`: the same for each loft that `Loft.through` makes of outlines that are not tilted.

## Tags

loft, arc, simple closed curve, Green's theorem, area
-/

open Set MeasureTheory

namespace LeanKernel

namespace Planar

/-- Pieces that end where the next one starts, and have the same point only at the same place of the way round, make a simple
closed curve. -/
theorem closedCurve_of_same {γ : ℕ → ℝ → ℝ × ℝ} {n : ℕ} (n0 : 0 < n) (cont : ∀ i < n, ContinuousOn (γ i) (Icc 0 1))
    (closes : ∀ i < n, γ i 1 = γ ((i + 1) % n) 0)
    (same : ∀ i < n, ∀ j < n, ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, γ i x = γ j y → Loft.Same n i x j y) :
      ClosedCurve γ n where
  pos := n0
  cont := cont
  inj i hi x hx y hy e := by
    rcases same i hi i hi x ⟨hx.1, hx.2.le⟩ y ⟨hy.1, hy.2.le⟩ e with ⟨-, h⟩ | ⟨h, -⟩ | ⟨-, h, -⟩
    · exact h
    · exact absurd h hx.2.ne
    · exact absurd h hy.2.ne
  next i hi := by rw [closes i (by omega), Nat.mod_eq_of_lt hi]
  back := by rw [closes _ (by omega), show n - 1 + 1 = n by omega, Nat.mod_self]
  early n1 i hi s hs e := by
    rcases same i hi i hi s ⟨hs.1, hs.2.le⟩ 1 (by simp) e with ⟨-, h⟩ | ⟨h, -⟩ | ⟨-, -, h⟩
    · exact absurd h hs.2.ne
    · exact absurd h hs.2.ne
    · rcases Nat.lt_or_ge (i + 1) n with k | k
      · rw [Nat.mod_eq_of_lt k] at h; omega
      · rw [show i + 1 = n by omega, Nat.mod_self] at h; omega
  apart i j ij hj s hs t ht e := by
    rcases same i (ij.trans hj) j hj s hs t ht e with ⟨h, -⟩ | ⟨-, rfl, h⟩ | ⟨-, rfl, h⟩
    · omega
    · rw [Nat.mod_eq_of_lt (by omega)] at h
      exact .inl ⟨h, rfl⟩
    · rcases Nat.lt_or_ge (j + 1) n with k | k
      · rw [Nat.mod_eq_of_lt k] at h; omega
      · have k : j + 1 = n := by omega
        rw [k, Nat.mod_self] at h
        exact .inr ⟨h, k, by rw [closes j hj, k, Nat.mod_self]⟩

/-- What a simple closed curve of smooth pieces encloses, the curve itself with it, has the area of half the integral round it. -/
theorem ClosedCurve.volume_filled {γ γ' : ℕ → ℝ → ℝ × ℝ} {n : ℕ} (h : ClosedCurve γ n) (d : SmoothPieces γ γ' n) :
    MeasureTheory.volume (Loft.filled (track γ n)) = ENNReal.ofReal (|around γ γ' n| / 2) := by
  have e : Loft.filled (track γ n) = track γ n ∪ inside (track γ n) := rfl
  rw [← (h.volume_inside d).1, e]
  exact le_antisymm ((measure_union_le _ _).trans (by rw [d.volume_track, zero_add])) (measure_mono subset_union_right)

end Planar

namespace Loft

open Planar

/-- The piece `j` of the cross-section at the share `u` of the height from the outline `k` to the next, and how its point
moves. -/
noncomputable def sect (c : ℕ → ℕ → Piece) (k : ℕ) (u : ℝ) (j : ℕ) (x : ℝ) : ℝ × ℝ :=
  (1 - u) • (c k j).at_ x + u • (c (k + 1) j).at_ x
noncomputable def sect' (c : ℕ → ℕ → Piece) (k : ℕ) (u : ℝ) (j : ℕ) (x : ℝ) : ℝ × ℝ :=
  (1 - u) • (c k j).rate x + u • (c (k + 1) j).rate x

theorem Piece.hasDerivAt_at (p : Piece) (x : ℝ) : HasDerivAt p.at_ (p.rate x) x :=
  (p.hasDerivAt x).1.prodMk (p.hasDerivAt x).2

theorem hasDerivAt_sect (c : ℕ → ℕ → Piece) (k : ℕ) (u : ℝ) (j : ℕ) (x : ℝ) : HasDerivAt (sect c k u j) (sect' c k u j x) x :=
  (((c k j).hasDerivAt_at x).const_smul (1 - u)).add (((c (k + 1) j).hasDerivAt_at x).const_smul u)

theorem smoothPieces_sect (c : ℕ → ℕ → Piece) (k : ℕ) (u : ℝ) (n : ℕ) : SmoothPieces (sect c k u) (sect' c k u) n := fun j _ =>
  ⟨(((c k j).continuous_rate.const_smul (1 - u)).add ((c (k + 1) j).continuous_rate.const_smul u)).continuousOn,
    fun x _ => (hasDerivAt_sect c k u j x).hasDerivWithinAt⟩

/-- The points of these pieces are the curve of the statements about lofts. -/
theorem track_sect (c : ℕ → ℕ → Piece) (k : ℕ) (u : ℝ) (n : ℕ) : track (sect c k u) n = curveAt n (c k) (c (k + 1)) u := by
  ext x
  simp only [track, curveAt, mem_iUnion, Finset.mem_range, mem_image, mem_ofPred_eq, exists_prop, sect]
  exact exists_congr fun j => and_congr_right fun _ => exists_congr fun s => and_congr_right fun _ => eq_comm

variable {t : Loft} {c : ℕ → ℕ → Piece}

/-- There are pieces, as one of the outlines has an area. -/
theorem Made.around_pos (m : Made t) : 0 < t.around := by
  have two := m.two
  by_contra z
  have z : t.around = 0 := by omega
  have hr : (if t.tips.1 then 1 else 0) < t.spans.size := by rw [m.spans]; split_ifs <;> omega
  have e : (t.spans[if t.tips.1 then 1 else 0]!) = #[] := Array.eq_empty_of_size_eq_zero (by rw [m.even _ hr, z])
  have := m.real
  rw [m.forms, formsOf_at hr hr, e] at this
  simp [Outline.twiceArea, Fix.zero] at this

/-- A cross-section is a simple closed curve. -/
theorem Made.closedCurve_sect (m : Made t) (fits : t.Fits c) {k : ℕ} (hk : k + 1 < t.heights.size) {u : ℝ}
    (o : Open t.heights.size (t.tips.1 = true) (t.tips.2 = true) k u) : ClosedCurve (sect c k u) t.around :=
  closedCurve_of_same m.around_pos (fun j _ x _ => (hasDerivAt_sect c k u j x).continuousAt.continuousWithinAt)
    (fun j hj => by simp only [sect, fits.closes k (by omega) j hj, fits.closes (k + 1) hk j hj])
    fun _ hi _ hj _ hx _ hy e => m.section_simple fits hk o hi hj hx hy e

/-- What a cross-section encloses has the area of half the integral round it, up to its sign, and this is not zero. -/
theorem Made.volume_filled (m : Made t) (fits : t.Fits c) {k : ℕ} (hk : k + 1 < t.heights.size) {u : ℝ}
    (o : Open t.heights.size (t.tips.1 = true) (t.tips.2 = true) k u) :
    MeasureTheory.volume (filled (curveAt t.around (c k) (c (k + 1)) u)) =
      ENNReal.ofReal (|Planar.around (sect c k u) (sect' c k u) t.around| / 2) ∧
        Planar.around (sect c k u) (sect' c k u) t.around ≠ 0 := by
  have h := m.closedCurve_sect fits hk o
  have d := smoothPieces_sect c k u t.around
  rw [← track_sect]
  exact ⟨h.volume_filled d, (h.volume_inside d).2⟩

/-- The area of what a cross-section encloses, between two outlines of a loft with a straight skin that `Loft.through` makes of
outlines that are not tilted, for all closed outlines of lines and arcs that its enclosures hold. -/
theorem volume_filled_of_through {l : List Outline} {matching : Matching} (flat : ∀ s ∈ l, s.tilt = none)
    (made : Loft.through l (skin := .straight) (matching := matching) = .ok t) (fits : t.Fits c) {k : ℕ}
    (hk : k + 1 < t.heights.size) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    MeasureTheory.volume (filled (curveAt t.around (c k) (c (k + 1)) u)) =
      ENNReal.ofReal (|Planar.around (sect c k u) (sect' c k u) t.around| / 2) ∧
        Planar.around (sect c k u) (sect' c k u) t.around ≠ 0 :=
  (from_through flat made).1.volume_filled fits hk (open_of_mem hu)

end Loft

end LeanKernel
