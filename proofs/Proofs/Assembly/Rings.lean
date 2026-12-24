import Proofs.Assembly.Linking
import Proofs.Assembly.Statements
import Proofs.RepresentsHolds

/-!
# Linked rings

In this file we prove that two linked rings of the kernel do not come apart (`Assembly.chainLink`, `Assembly.hookedRings`), from the theorem on
two linked circles in `Proofs/Assembly/Linking.lean`: the centre circle of a ring lies inside the ring.

## Main statements

* `LeanKernel.Assembly.separated_of_far`: two sets in balls that are far enough apart have a plane between them.
* `LeanKernel.Assembly.chainLink_holds`, `LeanKernel.Assembly.hookedRings_holds`.
* `LeanKernel.Assembly.chainLink_near`: the centres of the two rings of a chain are never farther apart than `2 * (R + r)`.
* `LeanKernel.Assembly.chainLink_both`: the same where both rings move.

## Tags

chain link, linked rings, torus, rigid motion, separation
-/

open Metric Set Filter Topology
open scoped RealInnerProductSpace

namespace LeanKernel.Assembly

/-! ### A plane between two sets -/

/-- Two sets that lie in balls whose centres are at least as far apart as the radii together have a plane between them. -/
theorem separated_of_far {A B : Set Space} {c c' : Space} {r r' : ℝ} (hA : A ⊆ closedBall c r) (hB : B ⊆ closedBall c' r') (ne : c ≠ c')
    (far : r + r' ≤ dist c c') : Separated A B := by
  have n0 : 0 < ‖c' - c‖ := norm_pos_iff.2 (sub_ne_zero.2 ne.symm)
  refine ⟨c' - c, ⟪c' - c, c⟫ + ‖c' - c‖ * r, sub_ne_zero.2 ne.symm, fun x hx => ?_, fun x hx => ?_⟩
  · have h := hA hx
    rw [mem_closedBall, dist_eq_norm] at h
    have e : ⟪c' - c, x⟫ = ⟪c' - c, c⟫ + ⟪c' - c, x - c⟫ := by rw [inner_sub_right]; ring
    rw [e]
    have := real_inner_le_norm (c' - c) (x - c)
    have := mul_le_mul_of_nonneg_left h n0.le
    linarith
  · have h := hB hx
    rw [mem_closedBall, dist_eq_norm] at h
    have e : ⟪c' - c, x⟫ = ⟪c' - c, c⟫ + ‖c' - c‖ ^ 2 + ⟪c' - c, x - c'⟫ := by
      rw [← real_inner_self_eq_norm_sq]; simp only [inner_sub_right]; ring
    rw [e]
    have a := abs_le.1 (abs_real_inner_le_norm (c' - c) (x - c'))
    have b := mul_le_mul_of_nonneg_left h n0.le
    rw [dist_comm, dist_eq_norm] at far
    nlinarith

/-! ### The centre circle of a ring -/

/-- The unit vector along `a`. -/
theorem norm_unit {a : Space} (ha : a ≠ 0) : ‖‖a‖⁻¹ • a‖ = 1 := by
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 ha)]

theorem circleIn_unit {a : Space} (ha : a ≠ 0) (c : Space) (R : ℝ) : circleIn c a R = circleIn c (‖a‖⁻¹ • a) R := by
  ext x
  simp only [circleIn, mem_inter_iff, mem_ofPred_eq, real_inner_smul_right]
  rw [mul_eq_zero_iff_left (inv_ne_zero (norm_ne_zero_iff.2 ha))]

/-- The centre circle of a solid torus is inside it. -/
theorem circleIn_subset_interior (c a : Space) (R : ℝ) {r : ℝ} (hr : 0 < r) : circleIn c a R ⊆ interior (solidTorus c a R r) :=
  (self_subset_thickening hr _).trans (interior_maximal (thickening_subset_cthickening _ _) isOpen_thickening)

/-- Two hooked rings, the second of which is moved by continuous maps that keep its centre circle off that of the first, have at no time a
plane between them. -/
theorem not_separated_of_hooked {c a c' a' : Space} {R r R' r' : ℝ} (ha : a ≠ 0) (ha' : a' ≠ 0) (hr : 0 < r) (hR' : 0 < R') (hr' : 0 < r')
    (hooked : Hooked c a R c' a' R') {f : unitInterval → Space → Space} (cf : Continuous fun q : unitInterval × Space => f q.1 q.2)
    (f0 : ∀ x, f 0 x = x) (off : ∀ t, ∀ x ∈ circleIn c' a' R', f t x ∉ circleIn c a R) (t : unitInterval) :
    ¬ Separated (solidTorus c a R r) (f t '' solidTorus c' a' R' r') := by
  rintro ⟨n, d, n0, hA, hB⟩
  obtain ⟨x, hx, y, hy, x0, y0, inn, out⟩ := hooked
  have flat : ∀ z : Space, ⟪z - c, a⟫ = 0 → ⟪‖a‖⁻¹ • a, z - c⟫ = 0 := fun z hz => by
    rw [real_inner_smul_left, real_inner_comm, hz, mul_zero]
  have hx : x ∈ circleIn c' a' R' := hx
  have hy : y ∈ circleIn c' a' R' := hy
  rw [circleIn_unit ha' c' R'] at hx hy
  simp only [circleIn_unit ha' c' R', circleIn_unit ha c R] at off
  refine circles_inseparable (K := {z | d ≤ ⟪n, z⟫}) (norm_unit ha') hR' hx hy (flat x x0)
    (flat y y0) inn out cf f0 off (convex_halfSpace_ge (innerSL ℝ n).toLinearMap.isLinear d) ?_ t fun z hz => ?_
  · -- The still circle is inside the still ring, so it does not reach the plane.
    rw [Set.disjoint_right, ← circleIn_unit ha c R]
    intro z hz hd
    have o := circleIn_subset_interior c a R hr hz
    have cl : Tendsto (fun e : ℝ => z + e • n) (𝓝[>] 0) (𝓝 z) := by
      have k : Continuous fun e : ℝ => z + e • n := by fun_prop
      have := k.tendsto 0
      rw [zero_smul, add_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    obtain ⟨e, he, e0⟩ := ((cl.eventually (isOpen_interior.mem_nhds o)).and self_mem_nhdsWithin).exists
    have e0 : 0 < e := e0
    have k := hA _ (interior_subset he)
    rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq] at k
    have := mul_pos e0 (pow_pos (norm_pos_iff.2 n0) 2)
    have hd : d ≤ ⟪n, z⟫ := hd
    linarith
  · rw [← circleIn_unit ha' c' R'] at hz
    exact hB _ (mem_image_of_mem _ (interior_subset (circleIn_subset_interior c' a' R' hr' hz)))

theorem hookedRings_holds : hookedRings := by
  intro c a c' a' R r R' r' fc fa fc' fa' fR fr fR' fr' a0 a0' R0 r0 R0' r0' hooked
  dsimp only
  rw [(Spec.torusRepresents_holds c a R r fc fa fR fr a0 R0 r0).regular_eq,
    (Spec.torusRepresents_holds c' a' R' r' fc' fa' fR' fr' a0' R0' r0').regular_eq]
  intro f cf f0 off t
  exact not_separated_of_hooked a0 a0' r0 R0' r0' hooked cf f0 (fun t x hx m => Set.disjoint_left.1 (off t)
    (interior_subset (circleIn_subset_interior _ _ _ r0 m))
    (mem_image_of_mem _ (interior_subset (circleIn_subset_interior _ _ _ r0' hx)))) t

/-! ### Two equal links -/

section

variable {R r : ℝ}

/-- The first ring of the chain. -/
noncomputable def linkA (R r : ℝ) : Set Space := solidTorus 0 (EuclideanSpace.single 2 1) R r

/-- The second ring of the chain, at the start. -/
noncomputable def linkB (R r : ℝ) : Set Space := solidTorus (EuclideanSpace.single 0 R) (EuclideanSpace.single 1 1) R r

theorem single_ne_zero' (i : Fin 3) : (EuclideanSpace.single i 1 : Space) ≠ 0 := fun h => by simpa using congrArg (· i) h

/-- A point of a solid torus is within `r` of its centre circle. -/
theorem exists_near {c a x : Space} (hr : 0 ≤ r) (h : x ∈ solidTorus c a R r) : ∃ y ∈ circleIn c a R, dist x y ≤ r := by
  have k : IsCompact (circleIn c a R) := (isCompact_sphere c R).inter_right
    (isClosed_eq (by fun_prop) continuous_const)
  have h : x ∈ cthickening r (circleIn c a R) := h
  rw [k.cthickening_eq_biUnion_closedBall hr] at h
  simpa using h

/-- The two rings of the chain have no more than points in one of two planes in common, where the tubes are together no thicker than the radius. -/
theorem flat_of_mem_links (hr : 0 < r) (rR : 2 * r ≤ R) {x : Space} (hA : x ∈ linkA R r) (hB : x ∈ linkB R r) : x 1 * x 2 = 0 := by
  have R0 : 0 < R := by linarith
  obtain ⟨p, ⟨p1, p2⟩, p3⟩ := exists_near hr.le hA
  obtain ⟨q, ⟨q1, q2⟩, q3⟩ := exists_near hr.le hB
  have p2 : p 2 = 0 := by simpa [EuclideanSpace.inner_single_right] using p2
  have q2 : q 1 = 0 := by simpa [EuclideanSpace.inner_single_right] using q2
  rw [mem_sphere, EuclideanSpace.dist_eq, Real.sqrt_eq_iff_mul_self_eq (by positivity) R0.le, Fin.sum_univ_three] at p1 q1
  rw [EuclideanSpace.dist_eq, Real.sqrt_le_left hr.le, Fin.sum_univ_three] at p3 q3
  simp [sq_abs, p2] at p1
  simp [Real.dist_eq, sq_abs, q2] at q1
  simp only [Real.dist_eq, sq_abs, p2, q2, sub_zero] at p3 q3
  have p0 : p 0 ≤ R := (abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg (p 1)]) R0.le).2
  have q0 : 0 ≤ q 0 := by nlinarith [sq_nonneg (q 2), sq_nonneg (q 0)]
  -- The two points of the circles are at least `R` apart, and `x` is no more than `r` from either.
  have far : (p 0 - q 0) ^ 2 + p 1 ^ 2 + q 2 ^ 2 = R ^ 2 + 2 * (q 0 * (R - p 0)) := by linear_combination p1 + q1
  have k := mul_nonneg q0 (sub_nonneg.2 p0)
  have rr : 4 * r ^ 2 ≤ R ^ 2 := by nlinarith
  have mid : (2 * x 0 - p 0 - q 0) ^ 2 + (2 * x 1 - p 1) ^ 2 + (2 * x 2 - q 2) ^ 2 + 2 * (q 0 * (R - p 0)) ≤ 0 := by
    nlinarith
  have x1 : 2 * x 1 - p 1 = 0 := by
    rw [← sq_eq_zero_iff]
    refine le_antisymm ?_ (sq_nonneg _)
    linarith [sq_nonneg (2 * x 0 - p 0 - q 0), sq_nonneg (2 * x 2 - q 2)]
  have x2 : 2 * x 2 - q 2 = 0 := by
    rw [← sq_eq_zero_iff]
    refine le_antisymm ?_ (sq_nonneg _)
    linarith [sq_nonneg (2 * x 0 - p 0 - q 0), sq_nonneg (2 * x 1 - p 1)]
  have z : q 0 * (R - p 0) = 0 :=
    le_antisymm (by linarith [sq_nonneg (2 * x 0 - p 0 - q 0), sq_nonneg (2 * x 1 - p 1), sq_nonneg (2 * x 2 - q 2)]) k
  rcases mul_eq_zero.1 z with h | h
  · have : q 2 = 0 := by rw [← sq_eq_zero_iff]; rw [h] at q1; linarith
    rw [show x 2 = 0 by linarith, mul_zero]
  · have : p 1 = 0 := by rw [← sq_eq_zero_iff]; rw [show p 0 = R by linarith] at p1; linarith
    rw [show x 1 = 0 by linarith, zero_mul]

/-- At the start the two rings of the chain do not overlap. -/
theorem disjoint_interior_links (hr : 0 < r) (rR : 2 * r ≤ R) : Disjoint (interior (linkA R r)) (interior (linkB R r)) := by
  rw [Set.disjoint_left]
  intro x hA hB
  have o := (isOpen_interior.inter isOpen_interior).mem_nhds ⟨hA, hB⟩
  have cl : Tendsto (fun e : ℝ => x + !₂[0, e, e]) (𝓝[>] 0) (𝓝 x) := by
    have k : Continuous fun e : ℝ => x + (!₂[0, e, e] : Space) := by
      refine continuous_const.add ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_))
      fin_cases i <;> simp <;> fun_prop
    have := k.tendsto 0
    have e0 : x + (!₂[0, 0, 0] : Space) = x := by ext i; fin_cases i <;> simp
    rw [e0] at this
    exact this.mono_left nhdsWithin_le_nhds
  -- Close to `x` there is a point of both that is in neither of the two planes.
  have away : ∀ t : ℝ, ∀ᶠ e : ℝ in 𝓝[>] 0, t + e ≠ 0 := fun t => by
    rcases eq_or_ne t 0 with rfl | h
    · filter_upwards [self_mem_nhdsWithin] with e he
      rw [zero_add]; exact (show 0 < e from he).ne'
    · have : Tendsto (fun e : ℝ => t + e) (𝓝[>] 0) (𝓝 t) := by
        have c : Continuous fun e : ℝ => t + e := by fun_prop
        have l : Tendsto (fun e : ℝ => t + e) (𝓝 0) (𝓝 (t + 0)) := c.tendsto 0
        rw [add_zero] at l
        exact l.mono_left nhdsWithin_le_nhds
      exact this.eventually_ne h
  obtain ⟨e, ⟨he, h1⟩, h2⟩ := (((cl.eventually o).and (away (x 1))).and (away (x 2))).exists
  have k := flat_of_mem_links hr rR (interior_subset he.1) (interior_subset he.2)
  simp at k
  exact k.elim h1 h2

/-- The two rings of the chain go through each other. -/
theorem hooked_links (hR : 0 < R) : Hooked 0 (EuclideanSpace.single 2 1) R (EuclideanSpace.single 0 R) (EuclideanSpace.single 1 1) R := by
  refine ⟨0, ⟨?_, ?_⟩, EuclideanSpace.single 0 (2 * R), ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · simp [abs_of_pos hR]
  · simp [EuclideanSpace.inner_single_right]
  · rw [mem_sphere, dist_eq_norm, ← PiLp.single_sub, PiLp.norm_single, Real.norm_eq_abs, abs_of_pos (by linarith)]
    ring
  · simp [EuclideanSpace.inner_single_right]
  · simp
  · simp [EuclideanSpace.inner_single_right]
  · simpa using hR
  · rw [dist_zero_right, PiLp.norm_single, Real.norm_eq_abs, abs_of_pos (by linarith)]
    linarith

/-- Rigid motions that do not make the rings overlap keep the centre circles apart. -/
theorem not_separated_links (hr : 0 < r) (hR : 0 < R) {g : unitInterval → (Space ≃ᵃⁱ[ℝ] Space)}
    (cg : Continuous fun q : unitInterval × Space => g q.1 q.2) (g0 : ∀ x, g 0 x = x)
    (off : ∀ t, Disjoint (interior (linkA R r)) (interior (g t '' linkB R r))) (t : unitInterval) :
    ¬ Separated (linkA R r) (g t '' linkB R r) := by
  refine not_separated_of_hooked (single_ne_zero' 2) (single_ne_zero' 1) hr hR hr (hooked_links hR) (f := fun t x => g t x) cg g0 (fun t x hx m => ?_) t
  refine Set.disjoint_left.1 (off t) (circleIn_subset_interior _ _ _ hr m) ?_
  have e : interior (g t '' linkB R r) = g t '' interior (linkB R r) := ((g t).toHomeomorph.image_interior _).symm
  rw [e]
  exact mem_image_of_mem _ (circleIn_subset_interior _ _ _ hr hx)

end

/-- The kernel's first ring. -/
theorem regular_linkA {R r : Surd} (fR : R.Fit) (fr : r.Fit) (R0 : 0 < R.val) (r0 : 0 < r.val) :
    (Solid.ring (vec 0 0 0) (vec 0 0 1) R r).regular = linkA R.val r.val := by
  have f0 := Surd.fit_ofRat 0
  have f1 := Surd.fit_ofRat 1
  have e0 : (vec 0 0 0).toSpace = 0 := by ext i; fin_cases i <;> exact Surd.val_nil
  have e1 : (vec 0 0 1).toSpace = EuclideanSpace.single 2 1 := by
    ext i; fin_cases i <;> [skip; skip; skip] <;> simp [V3.toSpace, vec, Surd.val_nil, Surd.val_one]
  rw [(Spec.torusRepresents_holds _ _ R r ⟨f0, f0, f0⟩ ⟨f0, f0, f1⟩ fR fr (e1 ▸ single_ne_zero' 2) R0 r0).regular_eq, e0, e1, linkA]

/-- The kernel's second ring. -/
theorem regular_linkB {R r : Surd} (fR : R.Fit) (fr : r.Fit) (R0 : 0 < R.val) (r0 : 0 < r.val) :
    (Solid.ring (vec R 0 0) (vec 0 1 0) R r).regular = linkB R.val r.val := by
  have f0 := Surd.fit_ofRat 0
  have f1 := Surd.fit_ofRat 1
  have e0 : (vec R 0 0).toSpace = EuclideanSpace.single 0 R.val := by
    ext i; fin_cases i <;> simp [V3.toSpace, vec, Surd.val_nil]
  have e1 : (vec 0 1 0).toSpace = EuclideanSpace.single 1 1 := by
    ext i; fin_cases i <;> simp [V3.toSpace, vec, Surd.val_nil, Surd.val_one]
  rw [(Spec.torusRepresents_holds _ _ R r ⟨fR, f0, f0⟩ ⟨f0, f1, f0⟩ fR fr (e1 ▸ single_ne_zero' 1) R0 r0).regular_eq, e0, e1, linkB]

theorem chainLink_holds : chainLink := by
  intro R r fR fr r0 rR
  have R0 : 0 < R.val := by linarith
  dsimp only
  rw [regular_linkA fR fr R0 r0, regular_linkB fR fr R0 r0]
  exact ⟨disjoint_interior_links r0 rR, fun g cg g0 off t => not_separated_links r0 R0 cg g0 off t⟩

/-- A solid torus lies in the ball of radius `R + r` about its centre. -/
theorem solidTorus_subset_closedBall {c a : Space} {R r : ℝ} (hr : 0 ≤ r) : solidTorus c a R r ⊆ closedBall c (R + r) := by
  intro x hx
  obtain ⟨y, ⟨hy, -⟩, h⟩ := exists_near hr hx
  have := dist_triangle x y c
  rw [mem_sphere] at hy
  rw [mem_closedBall]
  linarith

/-- **The centres of two links stay near each other**: in every motion of `chainLink` the centre of the second ring is at all times less than
`2 * (R + r)` from that of the first. -/
theorem chainLink_near {R r : Surd} (fR : R.Fit) (fr : r.Fit) (r0 : 0 < r.val) (rR : 2 * r.val ≤ R.val)
    {g : unitInterval → (Space ≃ᵃⁱ[ℝ] Space)} (cg : Continuous fun q : unitInterval × Space => g q.1 q.2) (g0 : ∀ x, g 0 x = x)
    (off : ∀ t, Disjoint (interior (Solid.ring (vec 0 0 0) (vec 0 0 1) R r).regular)
      (interior (g t '' (Solid.ring (vec R 0 0) (vec 0 1 0) R r).regular))) (t : unitInterval) :
    dist (vec 0 0 0).toSpace (g t (vec R 0 0).toSpace) < 2 * (R.val + r.val) := by
  have R0 : 0 < R.val := by linarith
  have k := (chainLink_holds R r fR fr r0 rR).2 g cg g0 off t
  by_contra n
  have n := not_lt.1 n
  have e0 : (vec 0 0 0).toSpace = 0 := by ext i; fin_cases i <;> exact Surd.val_nil
  have e1 : (vec R 0 0).toSpace = EuclideanSpace.single 0 R.val := by
    ext i; fin_cases i <;> simp [V3.toSpace, vec, Surd.val_nil]
  rw [e0, e1] at n
  rw [regular_linkA fR fr R0 r0, regular_linkB fR fr R0 r0] at k
  refine k (separated_of_far (solidTorus_subset_closedBall r0.le)
    (c' := g t (EuclideanSpace.single 0 R.val)) (r' := R.val + r.val) ?_ (fun e => ?_) (by linarith))
  · rintro _ ⟨x, hx, rfl⟩
    rw [mem_closedBall, (g t).dist_map]
    exact solidTorus_subset_closedBall r0.le hx
  · rw [← e, dist_self] at n
    linarith

/-- **Neither link need be held still.** Both rings of `chainLink` move, each by rigid motions that depend continuously on the time and begin with
the identity, and at no time overlap. Then at no time is there a plane between them. -/
theorem chainLink_both {R r : Surd} (fR : R.Fit) (fr : r.Fit) (r0 : 0 < r.val) (rR : 2 * r.val ≤ R.val)
    {g h : unitInterval → (Space ≃ᵃⁱ[ℝ] Space)} (cg : Continuous fun q : unitInterval × Space => g q.1 q.2)
    (ch : Continuous fun q : unitInterval × Space => h q.1 q.2) (g0 : ∀ x, g 0 x = x) (h0 : ∀ x, h 0 x = x)
    (off : ∀ t, Disjoint (interior (g t '' (Solid.ring (vec 0 0 0) (vec 0 0 1) R r).regular))
      (interior (h t '' (Solid.ring (vec R 0 0) (vec 0 1 0) R r).regular))) (t : unitInterval) :
    ¬ Separated (g t '' (Solid.ring (vec 0 0 0) (vec 0 0 1) R r).regular) (h t '' (Solid.ring (vec R 0 0) (vec 0 1 0) R r).regular) := by
  -- What the second ring does as seen from the first.
  let k : unitInterval → (Space ≃ᵃⁱ[ℝ] Space) := fun t => (h t).trans (g t).symm
  have ek : ∀ t x, k t x = (g t).symm (h t x) := fun t x => rfl
  have ck : Continuous fun q : unitInterval × Space => k q.1 q.2 := by
    refine continuous_iff_continuousAt.2 fun q => ?_
    rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
    have e : ∀ p : unitInterval × Space, dist (k p.1 p.2) (k q.1 q.2) = dist (h p.1 p.2) (g p.1 (k q.1 q.2)) := fun p => by
      rw [ek, ← (g p.1).dist_map, (g p.1).apply_symm_apply]
    simp only [e]
    have c : Continuous fun p : unitInterval × Space => dist (h p.1 p.2) (g p.1 (k q.1 q.2)) :=
      ch.dist (cg.comp (continuous_fst.prodMk continuous_const))
    have l := c.tendsto q
    rwa [ek q.1 q.2, (g q.1).apply_symm_apply, dist_self] at l
  have im : ∀ t (A : Set Space), h t '' A = g t '' (k t '' A) := fun t A => by
    rw [image_image]
    exact image_congr fun x _ => ((g t).apply_symm_apply _).symm
  have k0 : ∀ x, k 0 x = x := fun x => by rw [ek, h0, (g 0).symm_apply_eq, g0]
  have off' : ∀ t, Disjoint (interior (Solid.ring (vec 0 0 0) (vec 0 0 1) R r).regular)
      (interior (k t '' (Solid.ring (vec R 0 0) (vec 0 1 0) R r).regular)) := fun t => by
    have o := off t
    rw [im t] at o
    have e : ∀ A : Set Space, interior (g t '' A) = g t '' interior A := fun A => ((g t).toHomeomorph.image_interior A).symm
    rw [e, e] at o
    exact (disjoint_image_iff (g t).injective).1 o
  have main := (chainLink_holds R r fR fr r0 rR).2 k ck k0 off' t
  rintro ⟨n, d, n0, hA, hB⟩
  rw [im t] at hB
  -- The plane, seen from the first ring.
  have pull : ∀ x, ⟪n, g t x⟫ = ⟪(g t).linearIsometryEquiv.symm n, x⟫ + ⟪n, g t 0⟫ := fun x => by
    have e : g t x = (g t).linearIsometryEquiv x + g t 0 := by
      have := (g t).map_vsub x 0
      simp only [vsub_eq_sub, sub_zero] at this
      rw [this, sub_add_cancel]
    have i := (g t).linearIsometryEquiv.inner_map_map ((g t).linearIsometryEquiv.symm n) x
    rw [LinearIsometryEquiv.apply_symm_apply] at i
    rw [e, inner_add_right, i]
  refine main ⟨(g t).linearIsometryEquiv.symm n, d - ⟪n, g t 0⟫, fun e => n0 ?_, fun x hx => ?_, fun x hx => ?_⟩
  · simpa using e
  · have := hA _ (mem_image_of_mem _ hx)
    rw [pull] at this
    linarith
  · have := hB _ (mem_image_of_mem _ hx)
    rw [pull] at this
    linarith

end LeanKernel.Assembly
