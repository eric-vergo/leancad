import Proofs.Assembly.Plates

/-!
# A fit for every size within the tolerances

In this file we prove that a round shaft and a round hole, each of any size within its tolerance, keep a gap all round just when the largest shaft
and the smallest hole do (`Assembly.fitWithinTolerance`), and that the sets of that statement are the kernel's solids (`Assembly.sizedParts`).

## Main statements

* `LeanKernel.Assembly.sizedParts_holds`: the shaft and the plate with a hole, for the numbers of the kernel.
* `LeanKernel.Assembly.fitWithinTolerance_holds`.
* `LeanKernel.Assembly.fit_of_solids`: the fit, for the kernel's own solids of every size in the tolerances.

## Tags

tolerance, clearance, shaft, hole, fit, gap
-/

open Metric Set
open scoped RealInnerProductSpace

namespace LeanKernel.Assembly

/-- The gap between two points is no less than the difference of their distances from the axis. -/
theorem radial_sub_radial_le (x y : Space) : radial y - radial x ≤ dist x y := by
  have c : ∀ x : Space, radial x = ‖(⟨x 0, x 1⟩ : ℂ)‖ := fun x => by rw [Complex.norm_eq_sqrt_sq_add_sq]; rfl
  rw [c, c]
  refine (norm_sub_norm_le _ _).trans ?_
  rw [Complex.norm_eq_sqrt_sq_add_sq, dist_comm, EuclideanSpace.dist_eq, Fin.sum_univ_three]
  refine Real.sqrt_le_sqrt ?_
  simp only [Real.dist_eq, sq_abs, Complex.sub_re, Complex.sub_im]
  linarith [sq_nonneg (y 2 - x 2)]

theorem holed_eq {W T d : ℝ} (hd : 0 ≤ d) : holed W T d = plateSet radial W T (d / 2) := by
  ext x
  exact and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (le_radial_iff (by linarith)).symm))

theorem half_fit {d : Surd} (h : d.Fit) : (d * .ofRat (1 / 2)).Fit := (Surd.mul_fit h (Surd.fit_ofRat _)).1

theorem val_half {d : Surd} (h : d.Fit) : (d * .ofRat (1 / 2)).val = d.val / 2 := by
  rw [Surd.val_mul h.real (Surd.fit_ofRat _).real, Surd.val_ofRat]; push_cast; ring

theorem sizedParts_holds : sizedParts := by
  refine ⟨fun d L z fd fL fz d0 L0 => ?_, fun W T d fW fT fd T0 d0 dW => ?_⟩
  · have e : (z + L).val = z.val + L.val := Surd.val_add _ _
    rw [(represents_upright fz (Surd.add_fit fz fL).1 (half_fit fd) (by rw [val_half fd]; linarith) (by rw [e]; linarith)).regular_eq, e,
      val_half fd, shaft]
  · rw [regular_boredPlate fW fT (half_fit fd) T0 (by rw [val_half fd]; linarith) (by rwa [val_half fd]), val_half fd, holed_eq d0.le]

theorem fitWithinTolerance_holds : fitWithinTolerance := by
  intro s₀ s₁ b₀ b₁ g L W T s0 ss b0 bb g0 L0 T0 bW
  constructor
  · rintro fit s ⟨hs, hs'⟩ b ⟨hb, hb'⟩ z
    rw [holed_eq (by linarith)]
    have inn : ∀ x ∈ shaft s L z, radial x ≤ s / 2 := fun x hx => (radial_le_iff (by linarith)).2 hx.1
    refine ⟨gauge_radial.disjoint_interior (ρ := b / 2) (by linarith) (fun x hx => (inn x hx).trans (by linarith)) fun x hx => hx.2.2.2,
      fun x hx y hy => ?_⟩
    have := radial_sub_radial_le x y
    have := inn x hx
    have : b / 2 ≤ radial y := hy.2.2.2
    linarith
  · intro h
    obtain ⟨clear, gap⟩ := h s₁ ⟨ss, le_rfl⟩ b₀ ⟨le_rfl, bb⟩ 0
    -- The largest shaft is no thicker than the smallest hole: else some point would be inside both.
    have le : s₁ ≤ b₀ := by
      by_contra n
      have n := not_le.1 n
      obtain ⟨c, c1, c2⟩ := exists_between (lt_min (show b₀ / 2 < s₁ / 2 by linarith) (show b₀ / 2 < W by linarith))
      have cs := c2.trans_le (min_le_left _ _)
      have cW := c2.trans_le (min_le_right _ _)
      obtain ⟨m, m0, m1⟩ := exists_between (lt_min L0 T0)
      have mL := m1.trans_le (min_le_left _ _)
      have mT := m1.trans_le (min_le_right _ _)
      have c0 : 0 < c := by linarith
      refine Set.disjoint_left.1 clear (?_ : (!₂[c, 0, m] : Space) ∈ _) ?_
      · have o : IsOpen {x : Space | x 0 ^ 2 + x 1 ^ 2 < (s₁ / 2) ^ 2 ∧ x 2 ∈ Ioo 0 (0 + L)} :=
          (isOpen_lt (by fun_prop) continuous_const).and (isOpen_Ioo.preimage (by fun_prop : Continuous fun x : Space => x 2))
        refine interior_maximal (by rintro x ⟨hx, lo, hi⟩; exact ⟨hx.le, lo.le, hi.le⟩) o ⟨?_, ?_⟩
        · simp; nlinarith
        · simpa using ⟨m0, mL⟩
      · rw [holed_eq b0.le]
        refine gauge_radial.openPlate_subset_interior ⟨?_, ?_, ?_, ?_⟩
        · simpa [abs_of_pos c0] using cW
        · simpa using c0.trans cW
        · simpa using ⟨m0, mT⟩
        · simpa [radial, Real.sqrt_sq c0.le] using c1
    -- Side by side at the height 0 the two are half the difference of the diameters apart.
    have k := gap !₂[s₁ / 2, 0, 0] ⟨by simp, by simp [L0.le]⟩ !₂[b₀ / 2, 0, 0] ⟨by simp; rw [abs_of_pos (half_pos b0)]; linarith, by simp; linarith, by simp [T0.le], by simp⟩
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_three] at k
    simp [Real.dist_eq, sq_abs] at k
    rw [Real.sqrt_sq_eq_abs, abs_sub_comm, abs_of_nonneg (by linarith)] at k
    linarith

/-- **The fit, for the kernel's own solids.** The largest shaft is by `2 * g` or more thinner than the smallest hole. Then every shaft and every plate that
the kernel makes with diameters within the tolerances go together: however far the shaft is pushed in, the two do not overlap, and every point of the
shaft is at least `g` from every point of the plate. -/
theorem fit_of_solids {s₀ s₁ b₀ b₁ g : ℝ} {L W T : Surd} (fL : L.Fit) (fW : W.Fit) (fT : T.Fit) (s0 : 0 < s₀) (b0 : 0 < b₀)
    (g0 : 0 ≤ g) (L0 : 0 < L.val) (T0 : 0 < T.val) (bW : b₁ / 2 < W.val) (fit : s₁ + 2 * g ≤ b₀) {s b z : Surd} (fs : s.Fit)
    (fb : b.Fit) (fz : z.Fit) (hs : s.val ∈ Icc s₀ s₁) (hb : b.val ∈ Icc b₀ b₁) :
    let shaft := (Solid.cylinder (vec 0 0 z) (vec 0 0 (z + L)) (s * .ofRat (1 / 2))).regular
    let plate := (boredPlate W T (b * .ofRat (1 / 2))).regular
    Disjoint (interior shaft) (interior plate) ∧ ∀ x ∈ shaft, ∀ y ∈ plate, g ≤ dist x y := by
  dsimp only
  rw [sizedParts_holds.1 s L z fs fL fz (s0.trans_le hs.1) L0, sizedParts_holds.2 W T b fW fT fb T0 (b0.trans_le hb.1) (by linarith [hb.2])]
  exact (fitWithinTolerance_holds s₀ s₁ b₀ b₁ g L.val W.val T.val s0 (hs.1.trans hs.2) b0 (hb.1.trans hb.2) g0 L0 T0 bW).1 fit _ hs _ hb _

end LeanKernel.Assembly
