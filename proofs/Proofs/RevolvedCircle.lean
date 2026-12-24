import Proofs.ArcTurned
import Proofs.Reported
import Proofs.RepresentsHolds
import Proofs.ShapeSpecs
import Proofs.Shapes.Enclosed
import Proofs.Similar

/-!
# A revolved circle is a solid torus just when it misses the axis

In this file we prove the statements of `Proofs/ShapeSpecs.lean`. The solid of an outline of
segments and arcs is known (`Spec.revolveArcs_holds`): the region that the outline encloses,
revolved. An arc that comes back to its start has the points of its whole circle, and a circle
encloses its disc, since the disc is convex. So the solid is the disc, revolved, and its shape is
that of `Proofs/Shapes/Torus.lean`. A placement is a similarity, which is a homeomorphism.

## Main statements

* `LeanKernel.Spec.revolvedCircle_holds`, `LeanKernel.Spec.revolvedCircleArcs_holds`,
  `LeanKernel.Spec.placedShape_holds`, `LeanKernel.Spec.revolvedCirclePlaced_holds`,
  `LeanKernel.Spec.ringShape_holds`: the statements of `Proofs/ShapeSpecs.lean`.
* `LeanKernel.Spec.region_eq_of_convex`: an outline whose points are the boundary of a convex body
  encloses the body.
* `LeanKernel.Spec.iUnion_pieces_circle`, `LeanKernel.Spec.iUnion_pieces_two_arcs`: the points of a
  circle drawn as one arc, and as two.
* `LeanKernel.solidTorus_homeomorph_iff`, `LeanKernel.frontier_solidTorus_homeomorph_iff`: the shape
  of the solid torus about any axis.

## Tags

solid of revolution, circle, torus, solid torus, homeomorphism, placement
-/

open Set Metric Topology Shapes

namespace LeanKernel

namespace Spec

/-! ### The points of a whole circle -/

/-- The direction of an arc as a sign. -/
def way (ccw : Bool) : ℝ := if ccw then 1 else -1

theorem rot_rot (s t : ℝ) (v : ℝ × ℝ) : rot s (rot t v) = rot (t + s) v := by
  ext <;> simp only [rot, Real.cos_add, Real.sin_add] <;> ring

theorem rot_whole (ccw : Bool) (v : ℝ × ℝ) : rot (way ccw * (2 * Real.pi)) v = v := by
  cases ccw <;> ext <;> simp [rot, way]

/-- Turning about the centre keeps a point on the circle. -/
theorem turn_mem {a c : ℝ × ℝ} {r : ℝ} (ha : a ∈ rim c r) (t : ℝ) :
    c + rot t (a - c) ∈ rim c r := by
  have ha : (a.1 - c.1) ^ 2 + (a.2 - c.2) ^ 2 = r ^ 2 := ha
  change (c.1 + _ - c.1) ^ 2 + (c.2 + _ - c.2) ^ 2 = r ^ 2
  simp only [rot, Prod.fst_sub, Prod.snd_sub]
  linear_combination ha + ((a.1 - c.1) ^ 2 + (a.2 - c.2) ^ 2) * Real.sin_sq_add_cos_sq t

/-- Every point of the circle is reached from `a`, either way round, in less than a whole turn. -/
theorem exists_turn {a c x : ℝ × ℝ} {r : ℝ} (hr : 0 < r) (ha : a ∈ rim c r)
    (hx : x ∈ rim c r) (ccw : Bool) :
    ∃ θ ∈ Ico (0 : ℝ) (2 * Real.pi), x = c + rot (way ccw * θ) (a - c) := by
  have ha : (a.1 - c.1) ^ 2 + (a.2 - c.2) ^ 2 = r ^ 2 := ha
  have hx : (x.1 - c.1) ^ 2 + (x.2 - c.2) ^ 2 = r ^ 2 := hx
  -- The cosine and the sine of the turn.
  obtain ⟨p, hp⟩ : ∃ p, p =
      ((x.1 - c.1) * (a.1 - c.1) + (x.2 - c.2) * (a.2 - c.2)) / r ^ 2 := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q =
      ((x.2 - c.2) * (a.1 - c.1) - (x.1 - c.1) * (a.2 - c.2)) / r ^ 2 := ⟨_, rfl⟩
  have pq : p ^ 2 + q ^ 2 = 1 := by
    rw [hp, hq]; field_simp
    linear_combination ((a.1 - c.1) ^ 2 + (a.2 - c.2) ^ 2) * hx + r ^ 2 * ha
  have e1 : p * (a.1 - c.1) - q * (a.2 - c.2) = x.1 - c.1 := by
    rw [hp, hq]; field_simp
    linear_combination (x.1 - c.1) * ha
  have e2 : q * (a.1 - c.1) + p * (a.2 - c.2) = x.2 - c.2 := by
    rw [hp, hq]; field_simp
    linear_combination (x.2 - c.2) * ha
  have ang : ∀ p q : ℝ, p ^ 2 + q ^ 2 = 1 →
      ∃ θ ∈ Ico (0 : ℝ) (2 * Real.pi), Real.cos θ = p ∧ Real.sin θ = q := by
    intro p q h
    have hn : ‖(⟨p, q⟩ : ℂ)‖ = 1 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← Complex.normSq_eq_norm_sq,
        Complex.normSq_apply]
      linarith
    have hc := Complex.norm_mul_cos_arg ⟨p, q⟩
    have hs := Complex.norm_mul_sin_arg ⟨p, q⟩
    rw [hn, one_mul] at hc hs
    have l := Complex.neg_pi_lt_arg ⟨p, q⟩
    have u := Complex.arg_le_pi ⟨p, q⟩
    by_cases s : 0 ≤ Complex.arg ⟨p, q⟩
    · exact ⟨_, ⟨s, by linarith [Real.pi_pos]⟩, hc, hs⟩
    · refine ⟨Complex.arg ⟨p, q⟩ + 2 * Real.pi, ⟨by linarith, by linarith⟩, ?_, ?_⟩
      · rw [Real.cos_add_two_pi, hc]
      · rw [Real.sin_add_two_pi, hs]
  cases ccw
  · obtain ⟨θ, ht, hc, hs⟩ := ang p (-q) (by linarith [neg_sq q])
    refine ⟨θ, ht, ?_⟩
    ext
    · simp [rot, way, hc, hs]; linarith
    · simp [rot, way, hc, hs]; linarith
  · obtain ⟨θ, ht, hc, hs⟩ := ang p q pq
    refine ⟨θ, ht, ?_⟩
    ext
    · simp [rot, way, hc, hs]; linarith
    · simp [rot, way, hc, hs]; linarith

/-- The points of an arc leg, with its direction as a sign. -/
theorem legPoints_arc (a : ℝ × ℝ) (c b : Solid.P2) (ccw : Bool) : legPoints a (.arc c ccw b) =
    {x | ∃ Θ ∈ Ioc (0 : ℝ) (2 * Real.pi), pt2 c + rot (way ccw * Θ) (a - pt2 c) = pt2 b ∧
      ∃ θ ∈ Icc (0 : ℝ) Θ, x = pt2 c + rot (way ccw * θ) (a - pt2 c)} := rfl

/-- An arc leg that comes back to its start has the points of the whole circle. -/
theorem legPoints_circle {a c : Solid.P2} {r : ℝ} (hr : 0 < r) (ccw : Bool)
    (ha : pt2 a ∈ rim (pt2 c) r) :
    legPoints (pt2 a) (.arc c ccw a) = rim (pt2 c) r := by
  rw [legPoints_arc]
  ext x
  constructor
  · rintro ⟨Θ, -, -, θ, -, rfl⟩
    exact turn_mem ha _
  · intro hx
    obtain ⟨θ, ht, e⟩ := exists_turn hr ha hx ccw
    exact ⟨2 * Real.pi, ⟨by positivity, le_rfl⟩, by rw [rot_whole, add_sub_cancel], θ,
      Ico_subset_Icc_self ht, e⟩

/-- Two arcs of one circle that go the same way round, from `a` to `b` and on to `a`, have the
points of the whole circle. -/
theorem legPoints_two {a b c : Solid.P2} {r : ℝ} (hr : 0 < r) (ccw : Bool)
    (ha : pt2 a ∈ rim (pt2 c) r)
    (hb : pt2 b ∈ rim (pt2 c) r) (ne : pt2 a ≠ pt2 b) :
    legPoints (pt2 a) (.arc c ccw b) ∪ legPoints (pt2 b) (.arc c ccw a) =
      rim (pt2 c) r := by
  rw [legPoints_arc, legPoints_arc]
  generalize pt2 a = a, pt2 b = b, pt2 c = c at *
  ext x
  constructor
  · rintro (⟨Θ, -, -, θ, -, rfl⟩ | ⟨Θ, -, -, θ, -, rfl⟩)
    · exact turn_mem ha _
    · exact turn_mem hb _
  · intro hx
    obtain ⟨θ, ht, e⟩ := exists_turn hr ha hx ccw
    obtain ⟨Θ, hT, E⟩ := exists_turn hr ha hb ccw
    have T0 : 0 < Θ := lt_of_le_of_ne hT.1 fun z => ne (by
      rw [E, ← z]; ext <;> simp [rot])
    rcases le_total θ Θ with h | h
    · exact .inl ⟨Θ, ⟨T0, hT.2.le⟩, E.symm, θ, ⟨ht.1, h⟩, e⟩
    · have on : ∀ t, rot (way ccw * (t - Θ)) (b - c) = rot (way ccw * t) (a - c) := fun t => by
        rw [E, add_sub_cancel_left, rot_rot]; congr 1; ring
      refine .inr ⟨2 * Real.pi - Θ, ⟨by linarith [hT.2], by linarith⟩, ?_, θ - Θ,
        ⟨by linarith, by linarith [ht.2]⟩, ?_⟩
      · rw [on, rot_whole, add_sub_cancel]
      · rw [on, e]

/-! ### The solid of a circle -/

/-- An outline whose points are the boundary of a bounded closed convex set with an interior point
encloses that set. -/
theorem region_eq_of_convex {start : Solid.P2} {legs : List Solid.Leg} {A : Set (ℝ × ℝ)}
    (hA : Convex ℝ A) (hc : IsClosed A) (hb : Bornology.IsBounded A) (hi : (interior A).Nonempty)
    (h : ⋃ P ∈ pieces start legs, P = frontier A) : region start legs = A := by
  unfold region
  rw [h]
  exact closure_enclosed_frontier hA hc hb hi

theorem mem_rim_radius (c a : Solid.P2) : pt2 a ∈ rim (pt2 c) (radius c a) :=
  (Real.sq_sqrt (by positivity)).symm

/-- The points of a circle drawn as one arc. -/
theorem iUnion_pieces_circle {a c : Solid.P2} (ccw : Bool) (hr : 0 < radius c a) :
    ⋃ P ∈ pieces a ([.arc c ccw a] ++ [.to a]), P = rim (pt2 c) (radius c a) := by
  have e : pieces a ([.arc c ccw a] ++ [.to a]) =
      [legPoints (pt2 a) (.arc c ccw a), segment ℝ (pt2 a) (pt2 a)] := rfl
  rw [e]
  simp only [List.mem_cons, List.not_mem_nil, or_false, iUnion_iUnion_eq_or_left,
    iUnion_iUnion_eq_left, segment_same, legPoints_circle hr ccw (mem_rim_radius c a)]
  exact union_eq_left.2 (singleton_subset_iff.2 (mem_rim_radius c a))

/-- The points of a circle drawn as two arcs, from `a` to `b` and on to `a'`. The two centres, and
the start and the last end, may be written with other numbers of the same value. -/
theorem iUnion_pieces_two_arcs {a b a' c c' : Solid.P2} (ccw : Bool) (hr : 0 < radius c a)
    (ec : pt2 c' = pt2 c) (ea : pt2 a' = pt2 a) (hb : pt2 b ∈ rim (pt2 c) (radius c a))
    (ne : pt2 a ≠ pt2 b) :
    ⋃ P ∈ pieces a ([.arc c ccw b, .arc c' ccw a'] ++ [.to a]), P = rim (pt2 c) (radius c a) := by
  have e : pieces a ([.arc c ccw b, .arc c' ccw a'] ++ [.to a]) =
      [legPoints (pt2 a) (.arc c ccw b), legPoints (pt2 b) (.arc c' ccw a'),
        segment ℝ (pt2 a') (pt2 a)] := rfl
  have e' : legPoints (pt2 b) (.arc c' ccw a') = legPoints (pt2 b) (.arc c ccw a) := by
    rw [legPoints_arc, legPoints_arc, ec, ea]
  rw [e, e', ea]
  simp only [List.mem_cons, List.not_mem_nil, or_false, iUnion_iUnion_eq_or_left,
    iUnion_iUnion_eq_left, segment_same]
  rw [← union_assoc, legPoints_two hr ccw (mem_rim_radius c a) hb ne]
  exact union_eq_left.2 (singleton_subset_iff.2 (mem_rim_radius c a))

/-- The kernel accepts no circular arc of radius zero as the first leg. -/
theorem radius_pos {a c b : Solid.P2} {ccw : Bool} {legs : List Solid.Leg} {s : Solid}
    (f1 : a.1.Fit) (f2 : a.2.Fit) (fl : ∀ l ∈ Solid.Leg.arc c ccw b :: legs, legFit l)
    (ok : Solid.revolvePath a (.arc c ccw b :: legs) = .ok s) : 0 < radius c a := by
  obtain ⟨simple, -⟩ := Planar.revolvePath_eq ok
  have h := (Planar.passed simple).2.1 (a, .arc c ccw b) (by
    rw [Planar.pieces_eq]
    refine List.mem_filter.2 ⟨?_, rfl⟩
    unfold Planar.closedLegs
    split_ifs <;> exact List.mem_cons_self ..)
  have := (Planar.arc_unfit ⟨f1, f2⟩ (fl _ (List.mem_cons_self ..)) h).1
  refine Real.sqrt_pos.2 ?_
  simpa [Planar.dsq, pow_two] using this

theorem revolvedCircleArcs_holds : revolvedCircleArcs := by
  intro start legs s c r f1 f2 fl ar hr circle ok
  have e : s.regular = revolved (disc c r) := by
    rw [revolveArcs_holds start legs s f1 f2 fl ar ok, region_eq_of_convex (convex_disc c r)
      (isClosed_disc c r) (isCompact_disc c hr).isBounded ⟨c, center_mem_interior_disc c hr⟩
      (circle.trans (frontier_disc c hr).symm)]
    rfl
  have le : r ≤ c.1 := by
    obtain ⟨simple, past, -⟩ := Planar.revolvePath_eq ok
    have m : (c.1 - r, c.2) ∈ rim c r := by
      rw [mem_rim]
      ring
    rw [← circle, Planar.pieces_eq_curves ⟨f1, f2⟩ fl ar simple] at m
    have := Planar.front_curves ⟨f1, f2⟩ fl ar simple past _ m
    linarith
  have h0 := hr.le.trans le
  rw [e]
  exact ⟨le, rfl, revolved_disc_homeomorph_iff h0 hr, frontier_revolved_disc_homeomorph_iff h0 hr⟩

theorem revolvedCircle_holds : revolvedCircle := by
  intro a c ccw s a1 a2 c1 c2 ok
  have fl : ∀ l ∈ [Solid.Leg.arc c ccw a], legFit l := by
    simpa [legFit] using ⟨c1, c2, a1, a2⟩
  have hr := radius_pos a1 a2 fl ok
  exact ⟨hr, revolvedCircleArcs_holds a _ s (pt2 c) _ a1 a2 fl (by simp [IsArc]) hr
    (iUnion_pieces_circle ccw hr) ok⟩

/-! ### Placement -/

theorem placedShape_holds : placedShape := by
  intro s s' o i j k hs ho hi hj hk h
  obtain ⟨f, -, e, e', -⟩ := placedRegular_holds s s' o i j k hs ho hi hj hk h
  let g : Space ≃ₜ Space := f.toContinuousAffineEquiv.toHomeomorph
  rw [e', e]
  exact ⟨⟨g.image _⟩, ⟨g.image _⟩⟩

theorem revolvedCirclePlaced_holds : revolvedCirclePlaced := by
  intro a c ccw s s' o i j k a1 a2 c1 c2 ho hi hj hk ok h
  obtain ⟨-, -, e, t, u⟩ := revolvedCircle_holds a c ccw s a1 a2 c1 c2 ok
  obtain ⟨-, -, no, -⟩ := Planar.revolvePath_eq ok
  have hs := Solid.fit_of_no no
  obtain ⟨f, hf, e', -⟩ := placedRegular_holds s s' o i j k hs ho hi hj hk h
  obtain ⟨⟨g⟩, ⟨g'⟩⟩ := placedShape_holds s s' o i j k hs ho hi hj hk h
  refine ⟨?_, ?_, ?_⟩
  · rw [e', e]
    exact image_congr fun x _ => hf x
  · rw [← t]
    exact ⟨fun ⟨e⟩ => ⟨g.trans e⟩, fun ⟨e⟩ => ⟨g.symm.trans e⟩⟩
  · rw [← u]
    exact ⟨fun ⟨e⟩ => ⟨g'.trans e⟩, fun ⟨e⟩ => ⟨g'.symm.trans e⟩⟩

end Spec

/-! ### The solid torus about any axis -/

theorem isCompact_circle (c a : Space) (R : ℝ) :
    IsCompact (sphere c R ∩ {x | inner ℝ (x - c) a = 0}) :=
  (isCompact_sphere c R).inter_right (isClosed_eq (by fun_prop) continuous_const)

theorem mem_solidTorus {c a : Space} {R r : ℝ} (hr : 0 ≤ r) {x : Space} :
    x ∈ solidTorus c a R r ↔ ∃ y : Space, dist y c = R ∧ inner ℝ (y - c) a = 0 ∧ dist x y ≤ r := by
  rw [solidTorus, (isCompact_circle c a R).cthickening_eq_biUnion_closedBall hr]
  simp only [mem_iUnion, mem_inter_iff, mem_sphere, mem_ofPred_eq, mem_closedBall,
    exists_prop, and_assoc]

/-- About the z axis the solid torus is the disc of radius `r` about `(R, 0)`, revolved. -/
theorem solidTorus_z {R r : ℝ} (hR : 0 ≤ R) (hr : 0 ≤ r) :
    solidTorus (0 : Space) (EuclideanSpace.single 2 1) R r = revolved (disc (R, 0) r) := by
  have sq := axial_fst_sq
  ext x
  rw [mem_solidTorus hr]
  have goal : x ∈ revolved (disc (R, 0) r) ↔ ((axial x).1 - R) ^ 2 + (x 2 - 0) ^ 2 ≤ r ^ 2 :=
    Iff.rfl
  have ρ0 : 0 ≤ (axial x).1 := Real.sqrt_nonneg _
  have d : ∀ y : Space, dist x y ≤ r ↔
      (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 + (x 2 - y 2) ^ 2 ≤ r ^ 2 := fun y => by
    rw [EuclideanSpace.dist_eq, Real.sqrt_le_left hr, Fin.sum_univ_three]
    simp only [Real.dist_eq, sq_abs]
  have n : ∀ y : Space, dist y 0 = R ↔ y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 = R ^ 2 := fun y => by
    rw [dist_zero_right, EuclideanSpace.norm_eq, Real.sqrt_eq_iff_mul_self_eq (by positivity) hR,
      Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs]
    constructor <;> intro h <;> linarith
  have i : ∀ y : Space, inner ℝ (y - 0) (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) = 0 ↔
      y 2 = 0 := fun y => by
    simp [EuclideanSpace.inner_single_right]
  rw [goal]
  have sx := sq x
  constructor
  · rintro ⟨y, h1, h2, h3⟩
    rw [n] at h1; rw [i] at h2; rw [d] at h3
    rw [h2] at h1 h3
    -- The Cauchy–Schwarz inequality in the plane.
    have cs : x 0 * y 0 + x 1 * y 1 ≤ (axial x).1 * R := by
      refine abs_le_of_sq_le_sq' ?_ (mul_nonneg ρ0 hR) |>.2
      have : ((axial x).1 * R) ^ 2 = (x 0 ^ 2 + x 1 ^ 2) * (y 0 ^ 2 + y 1 ^ 2) := by
        rw [mul_pow, sx]; congr 1; linarith
      rw [this]
      nlinarith [sq_nonneg (x 0 * y 1 - x 1 * y 0)]
    nlinarith
  · intro h
    by_cases z : (axial x).1 = 0
    · rw [z] at sx h
      have x0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
      have x1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
      refine ⟨!₂[R, 0, 0], (n _).2 (by simp), (i _).2 (by simp), (d _).2 ?_⟩
      simp only [x0, x1]
      simpa using h
    · have p : 0 < (axial x).1 := lt_of_le_of_ne ρ0 (Ne.symm z)
      refine ⟨!₂[R * (x 0 / (axial x).1), R * (x 1 / (axial x).1), 0], (n _).2 ?_,
        (i _).2 (by simp), (d _).2 ?_⟩
      · have : (R * (x 0 / (axial x).1)) ^ 2 + (R * (x 1 / (axial x).1)) ^ 2 + 0 ^ 2 = R ^ 2 := by
          field_simp
          linear_combination -R ^ 2 * sx
        exact this
      · simp
        have e : (x 0 - R * (x 0 / (axial x).1)) ^ 2 + (x 1 - R * (x 1 / (axial x).1)) ^ 2 =
            ((axial x).1 - R) ^ 2 := by
          have : ((axial x).1 - R) ^ 2 =
              (x 0 ^ 2 + x 1 ^ 2) * (((axial x).1 - R) / (axial x).1) ^ 2 := by
            rw [← sx]; field_simp
          rw [this]; field_simp
        rw [e]
        simpa using h

/-- Every solid torus is one about the z axis, moved. -/
theorem exists_move (c a : Space) (ha : a ≠ 0) (R : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    ∃ f : Space ≃ᵢ Space,
      f '' solidTorus 0 (EuclideanSpace.single 2 1) R r = solidTorus c a R r := by
  have hn : ‖a‖ ≠ 0 := norm_ne_zero_iff.2 ha
  obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq (𝕜 := ℝ) (E := Space)
    (ι := Fin 3) (by simp) (v := fun _ => ‖a‖⁻¹ • a) (s := {2}) (by
      refine ⟨fun i => ?_, fun i j hij => (hij (Subsingleton.elim i j)).elim⟩
      simp [norm_smul, hn])
  have hb : b 2 = ‖a‖⁻¹ • a := hb 2 rfl
  let g : Space ≃ₗᵢ[ℝ] Space := b.repr.symm
  have g2 : g (EuclideanSpace.single 2 1) = ‖a‖⁻¹ • a := by rw [← hb]; exact b.repr_symm_single 2
  let f : Space ≃ᵢ Space := g.toIsometryEquiv.trans (IsometryEquiv.addRight c)
  have fx : ∀ x, f x = g x + c := fun _ => rfl
  refine ⟨f, ?_⟩
  ext x
  obtain ⟨x, rfl⟩ := f.surjective x
  rw [f.injective.mem_set_image, mem_solidTorus hr, mem_solidTorus hr]
  refine Iff.trans (exists_congr fun y => ?_) f.surjective.exists.symm
  have e1 : dist (f y) c = dist y 0 := by
    rw [dist_eq_norm, fx, add_sub_cancel_right, g.norm_map, dist_zero_right]
  have e2 : inner ℝ (f y - c) a = 0 ↔
      inner ℝ (y - 0) (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) = 0 := by
    have : a = ‖a‖ • g (EuclideanSpace.single 2 1) := by
      rw [g2, smul_smul, mul_inv_cancel₀ hn, one_smul]
    rw [fx, add_sub_cancel_right, sub_zero, this, real_inner_smul_right, g.inner_map_map,
      mul_eq_zero_iff_left hn]
  rw [e1, e2, f.dist_eq]

/-- **The solid torus about any axis.** With `R > 0` it is homeomorphic to a closed disc times a
circle just when the tube is thinner than the circle is wide. -/
theorem solidTorus_homeomorph_iff {c a : Space} {R r : ℝ} (ha : a ≠ 0) (hR : 0 < R) (hr : 0 < r) :
    Nonempty (solidTorus c a R r ≃ₜ closedBall (0 : ℂ) 1 × Circle) ↔ r < R := by
  obtain ⟨f, hf⟩ := exists_move c a ha R hr.le
  rw [← revolved_disc_homeomorph_iff (c := (R, 0)) hR.le hr, ← hf, solidTorus_z hR.le hr.le]
  let g := f.toHomeomorph.image (revolved (disc (R, 0) r))
  exact ⟨fun ⟨e⟩ => ⟨g.trans e⟩, fun ⟨e⟩ => ⟨g.symm.trans e⟩⟩

/-- **The closed torus about any axis.** With `R > 0` the boundary of the solid torus is
homeomorphic to a circle times a circle just when the tube is thinner than the circle is wide. -/
theorem frontier_solidTorus_homeomorph_iff {c a : Space} {R r : ℝ} (ha : a ≠ 0) (hR : 0 < R)
    (hr : 0 < r) : Nonempty (frontier (solidTorus c a R r) ≃ₜ Circle × Circle) ↔ r < R := by
  obtain ⟨f, hf⟩ := exists_move c a ha R hr.le
  have fr : f '' frontier (revolved (disc (R, 0) r)) = frontier (f '' revolved (disc (R, 0) r)) :=
    f.toHomeomorph.image_frontier _
  rw [← frontier_revolved_disc_homeomorph_iff (c := (R, 0)) hR.le hr, ← hf,
    solidTorus_z hR.le hr.le, ← fr]
  let g := f.toHomeomorph.image (frontier (revolved (disc (R, 0) r)))
  exact ⟨fun ⟨e⟩ => ⟨g.trans e⟩, fun ⟨e⟩ => ⟨g.symm.trans e⟩⟩

theorem Spec.ringShape_holds : Spec.ringShape := by
  intro c a R r hc ha hR hr a0 R0 r0
  rw [(Spec.torusRepresents_holds c a R r hc ha hR hr a0 R0 r0).regular_eq]
  exact ⟨solidTorus_homeomorph_iff a0 R0 r0, frontier_solidTorus_homeomorph_iff a0 R0 r0⟩

end LeanKernel
