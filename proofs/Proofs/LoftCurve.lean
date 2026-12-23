import Proofs.LoftSection
import Proofs.RoundArea

/-!
# The area of a cross-section of a loft

In this file we prove that each cross-section of a loft through untilted outlines of lines and arcs is a simple closed
curve of smooth pieces, and that the area of what it encloses is half the integral round it, up to its sign.

## Main statements

* `LeanKernel.Planar.closedCurve_of_same`: pieces with the same point only at the same place of the way round make a closed curve.
* `LeanKernel.Loft.Straight.track_sect`: the points of the pieces of a straight skin are the curve `Loft.curveAt` of the
statements about lofts.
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

theorem Piece.hasDerivAt_at (p : Piece) (x : ℝ) : HasDerivAt p.at_ (p.rate x) x :=
  (p.hasDerivAt x).1.prodMk (p.hasDerivAt x).2

variable {t : Loft} {c : ℕ → ℕ → Piece}

theorem hasDerivAt_sect (t : Loft) (c : ℕ → ℕ → Piece) (k : ℕ) (u : ℝ) (j : ℕ) (x : ℝ) :
    HasDerivAt (sect t c k u j) (sect' t c k u j x) x := by
  unfold sect sect' fig
  exact HasDerivAt.fun_sum fun i _ => ((c i j).hasDerivAt_at x).fun_const_smul _

theorem smoothPieces_sect (t : Loft) (c : ℕ → ℕ → Piece) (k : ℕ) (u : ℝ) (n : ℕ) :
    SmoothPieces (sect t c k u) (sect' t c k u) n := fun j _ => by
  refine ⟨Continuous.continuousOn ?_, fun x _ => (hasDerivAt_sect t c k u j x).hasDerivWithinAt⟩
  unfold sect' fig
  refine continuous_finsetSum _ fun i _ => ?_
  have := (c i j).continuous_rate
  fun_prop

/-- The points of the pieces of a straight skin are the curve of the statements about it. -/
theorem Straight.track_sect (s : Straight t) (m : Made t) (c : ℕ → ℕ → Piece) {k : ℕ} (hk : k + 1 < t.heights.size) (u : ℝ)
    (n : ℕ) :
    track (sect t c k u) n = curveAt n (c k) (c (k + 1)) u := by
  ext x
  simp only [track, curveAt, mem_iUnion, Finset.mem_range, mem_image, mem_ofPred_eq, exists_prop, sect, s.fig m hk]
  exact exists_congr fun j => and_congr_right fun _ => exists_congr fun s => and_congr_right fun _ => eq_comm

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
    (o : Open t.heights.size (t.tips.1 = true) (t.tips.2 = true) k u) : ClosedCurve (sect t c k u) t.around := by
  have w := m.rows k (by have := m.layers; omega)
  refine closedCurve_of_same m.around_pos (fun j _ x _ => (hasDerivAt_sect t c k u j x).continuousAt.continuousWithinAt)
    (fun j hj => ?_) fun _ hi _ hj _ hx _ hy e => m.section_simple fits hk o hi hj hx hy e
  simp only [sect, fig, w]
  exact Finset.sum_congr rfl fun i hi => by rw [fits.closes i (Finset.mem_range.1 hi) j hj]

/-- What a cross-section encloses has the area of half the integral round it, up to its sign, and this is not zero. -/
theorem Made.volume_filled (m : Made t) (fits : t.Fits c) {k : ℕ} (hk : k + 1 < t.heights.size) {u : ℝ}
    (o : Open t.heights.size (t.tips.1 = true) (t.tips.2 = true) k u) :
    MeasureTheory.volume (filled (track (sect t c k u) t.around)) =
      ENNReal.ofReal (|Planar.around (sect t c k u) (sect' t c k u) t.around| / 2) ∧
        Planar.around (sect t c k u) (sect' t c k u) t.around ≠ 0 := by
  have h := m.closedCurve_sect fits hk o
  have d := smoothPieces_sect t c k u t.around
  exact ⟨h.volume_filled d, (h.volume_inside d).2⟩

/-- The area of what a cross-section encloses, between two outlines of a loft with a straight skin that `Loft.through` makes of
outlines that are not tilted, for all closed outlines of lines and arcs that its enclosures hold. -/
theorem volume_filled_of_through {l : List Outline} {matching : Matching} (flat : ∀ s ∈ l, s.tilt = none)
    (made : Loft.through l (skin := .straight) (matching := matching) = .ok t) (fits : t.Fits c) {k : ℕ}
    (hk : k + 1 < t.heights.size) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    MeasureTheory.volume (filled (curveAt t.around (c k) (c (k + 1)) u)) =
      ENNReal.ofReal (|Planar.around (sect t c k u) (sect' t c k u) t.around| / 2) ∧
        Planar.around (sect t c k u) (sect' t c k u) t.around ≠ 0 := by
  obtain ⟨m, s, -⟩ := from_through flat made
  rw [← s.track_sect m c hk]
  exact m.volume_filled fits hk (open_of_mem hu)

end Loft

end LeanKernel
