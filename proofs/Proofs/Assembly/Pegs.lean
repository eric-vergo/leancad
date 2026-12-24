import Mathlib.Analysis.Convex.PathConnected
import Proofs.Assembly.Plates

/-!
# Pegs and holes

In this file we prove which square peg can stand lengthwise through a round hole, one end on each side (`Assembly.squarePegRoundHole`), and
which round peg through a square one (`Assembly.roundPegSquareHole`), at whatever angle the peg stands. Pegs that pass on their side are the
matter of `Proofs/Assembly/Slides.lean`.

For a peg that stands so, take the plane at the height of a point of the peg that is in the hole. The section of the peg with that plane is
convex and does not meet the inside of the plate, so all of it is in the hole. Every line along the peg crosses the plane, since the ends of the
peg are on two sides of the plate. So each point of the base of the peg has a point above it in the section, and two of those are
no nearer to each other than the two points of the base.

## Main statements

* `LeanKernel.Assembly.section_within`: the section of a peg that stands through a hole is in the hole.
* `LeanKernel.Assembly.squarePegRoundHole_holds`, `LeanKernel.Assembly.roundPegSquareHole_holds`.

## Tags

peg, hole, fit, square peg, rigid motion
-/

open Metric Set Filter Topology
open scoped RealInnerProductSpace

namespace LeanKernel.Assembly

variable {ν : Space → ℝ} {W T L ρ : ℝ}

/-- A connected set at one height inside the plate that does not meet the plate's inside and has one point in the hole is in the hole. -/
theorem Gauge.within_of_isPreconnected (G : Gauge ν) (hW : ρ < W) {S : Set Space} (hS : IsPreconnected S) (height : ∀ x ∈ S, x 2 ∈ Ioo 0 T)
    (clear : Disjoint S (openPlate ν W T ρ)) {s : Space} (hs : s ∈ S) (h : ν s ≤ ρ) : ∀ x ∈ S, ν x ≤ ρ := by
  intro x hx
  by_contra n
  have n := not_le.1 n
  -- Between the two there would be a point in the plate, not far from the wall of the hole.
  obtain ⟨c, c1, c2⟩ := exists_between (lt_min hW n)
  have cW := c2.trans_le (min_le_left _ _)
  have cx := c2.trans_le (min_le_right _ _)
  obtain ⟨z, hz, e⟩ := hS.intermediate_value hs hx G.continuous.continuousOn ⟨h.trans c1.le, cx.le⟩
  exact Set.disjoint_left.1 clear hz ⟨(G.abs_zero_le z).trans_lt (e ▸ cW), (G.abs_one_le z).trans_lt (e ▸ cW), height z hz, by rw [e]; exact c1⟩

/-- **The section of a peg in a hole.** Let the convex peg `P`, moved by `g`, stand through a hole of the plate. Then at some height within the plate, every
point of the peg is in the hole, and above every point of the base of the peg there is one at that height. -/
theorem section_within (G : Gauge ν) (hL : 0 ≤ L) (hW : ρ < W) {g : Space ≃ᵃⁱ[ℝ] Space} {P Q H : Set Space}
    (cP : Convex ℝ P) (rP : P ⊆ closure (interior P)) (hQ : openPlate ν W T ρ ⊆ interior Q)
    (hH : ∀ x ∈ H, x 2 ∈ Ioo 0 T → ν x ≤ ρ) (h : StandsThrough g L T P Q H) :
    ∃ z ∈ Ioo 0 T, (∀ x ∈ P, g x 2 = z → ν (g x) ≤ ρ) ∧
      ∀ u v : ℝ, (∀ s ∈ Icc 0 L, (!₂[u, v, s] : Space) ∈ P) → ∃ s ∈ Icc 0 L, g !₂[u, v, s] 2 = z := by
  obtain ⟨s, hs, height, inH⟩ := h.within
  have cg : ∀ i, Continuous fun x => g x i := fun i => by
    have := g.continuous
    fun_prop
  refine ⟨_, height, fun x hx e => ?_, fun u v hP => ?_⟩
  · -- The points of the peg at that height.
    let S := g '' P ∩ {y | y 2 = g s 2}
    have cS : Convex ℝ S := by
      refine Convex.inter ?_ ?_
      · exact cP.affine_image g.toAffineEquiv.toAffineMap
      · exact convex_hyperplane (IsLinearMap.mk (fun x y => rfl) fun c x => rfl) _
    have off : Disjoint (g '' P) (openPlate ν W T ρ) := by
      have o : Disjoint (interior (g '' P)) (openPlate ν W T ρ) := h.clear.mono_right hQ
      refine (o.closure_left G.isOpen_openPlate).mono_left ?_
      have e1 : interior (g '' P) = g '' interior P := (g.toHomeomorph.image_interior P).symm
      have e2 : closure (g '' interior P) = g '' closure (interior P) := (g.toHomeomorph.image_closure _).symm
      rw [e1, e2]
      exact image_mono rP
    exact G.within_of_isPreconnected hW cS.isPreconnected (fun y hy => by rw [show y 2 = g s 2 from hy.2]; exact height)
      (off.mono_left inter_subset_left) (s := g s) ⟨mem_image_of_mem _ hs, rfl⟩ (hH _ inH height) _ ⟨mem_image_of_mem _ hx, e⟩
  · -- The line along the peg over a point of the base.
    have c : Continuous fun s : ℝ => g !₂[u, v, s] 2 := (cg 2).comp ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
      fin_cases i <;> simp <;> fun_prop))
    have a := h.below _ (hP 0 ⟨le_rfl, hL⟩) rfl
    have b := h.above _ (hP L ⟨hL, le_rfl⟩) rfl
    obtain ⟨s, hs, e⟩ := intermediate_value_Icc hL c.continuousOn ⟨a.trans height.1.le, height.2.le.trans b⟩
    exact ⟨s, hs, e⟩

/-- A peg that is moved sideways into the hole stands through it, and can be pushed along the axis without overlap. -/
theorem standsThrough_shift (G : Gauge ν) (h0 : 0 < ρ) (hT : 0 < T) (hL : T ≤ L) {P Q H : Set Space} (u v : ℝ)
    (hP : ∀ x ∈ P, ν ((!₂[u, v, 0] : Space) + x) ≤ ρ) (hQ : ∀ x ∈ Q, ρ ≤ ν x) (hs : (!₂[-u, -v, T / 2] : Space) ∈ P)
    (hH : (!₂[0, 0, T / 2] : Space) ∈ H) :
    ∃ g : Space ≃ᵃⁱ[ℝ] Space, StandsThrough g L T P Q H ∧
      ∀ z : ℝ, Disjoint (interior ((fun x => g x + EuclideanSpace.single 2 z) '' P)) (interior Q) := by
  let g : Space ≃ᵃⁱ[ℝ] Space := AffineIsometryEquiv.constVAdd ℝ Space (!₂[u, v, 0] : Space)
  have eg : ∀ x, g x = !₂[u, v, 0] + x := fun x => rfl
  have slide : ∀ z : ℝ, Disjoint (interior ((fun x => g x + EuclideanSpace.single 2 z) '' P)) (interior Q) := fun z => by
    refine G.disjoint_interior h0 ?_ hQ
    rintro _ ⟨x, hx, rfl⟩
    rw [G.scale (g x) _ 1 zero_le_one (by simp) (by simp), one_mul]
    exact hP x hx
  refine ⟨g, ⟨?_, fun x _ e => ?_, fun x _ e => ?_, _, hs, ?_, ?_⟩, slide⟩
  · have e : (fun x => g x + EuclideanSpace.single 2 (0 : ℝ)) = g := by
      funext x
      rw [show (EuclideanSpace.single 2 (0 : ℝ) : Space) = 0 from (PiLp.single_eq_zero_iff 2 2).2 rfl, add_zero]
    exact e ▸ slide 0
  · rw [eg]; simp [e]
  · rw [eg]; simpa [e] using hL
  · rw [eg]; simpa using hT
  · rw [eg]
    convert hH using 1
    ext i
    fin_cases i <;> simp

theorem squarePegRoundHole_holds : squarePegRoundHole := by
  intro a L W T r fa fL fW fT fr a0 T0 TL r0 rW
  dsimp only
  have L0 := T0.trans_le TL
  have rep := represents_block fit_zero fit_zero fit_zero fa fa fL (by rwa [val_zero]) (by rwa [val_zero]) (by rwa [val_zero])
  rw [val_zero] at rep
  have rQ := regular_boredPlate fW fT fr T0 r0 rW
  rw [rep.regular_eq, rQ, (represents_drill fT fr T0 r0).regular_eq]
  refine ⟨fun h => ?_, fun ⟨g, h⟩ => ?_⟩
  · refine standsThrough_shift gauge_radial r0 T0 TL (-(a.val / 2)) (-(a.val / 2)) ?_ (fun x hx => hx.2.2.2) ?_ ?_
    · rintro x ⟨⟨h0, h0'⟩, ⟨h1, h1'⟩, -⟩
      rw [radial_le_iff r0.le]
      simp only [PiLp.add_apply]
      simp
      nlinarith [mul_nonneg h0 (sub_nonneg.2 h0'), mul_nonneg h1 (sub_nonneg.2 h1')]
    · refine ⟨?_, ?_, ?_⟩ <;> simp <;> constructor <;> linarith
    · refine ⟨?_, ?_⟩
      · simp; positivity
      · simp; constructor <;> linarith
  · obtain ⟨z, -, on, ex⟩ := section_within gauge_radial L0.le rW (by
      exact ((convex_Icc _ _).is_linear_preimage (IsLinearMap.mk (fun _ _ => rfl) fun _ _ => rfl)).inter
        (((convex_Icc _ _).is_linear_preimage (IsLinearMap.mk (fun _ _ => rfl) fun _ _ => rfl)).inter
        ((convex_Icc _ _).is_linear_preimage (IsLinearMap.mk (fun _ _ => rfl) fun _ _ => rfl)))) rep.closure_interior.ge
      gauge_radial.openPlate_subset_interior (by intro x hx _; exact (radial_le_iff r0.le).2 hx.1) h
    -- Two opposite corners of the section.
    have m : ∀ t ∈ Icc 0 a.val, ∀ s ∈ Icc 0 L.val, (!₂[t, t, s] : Space) ∈
        {x : Space | x 0 ∈ Icc 0 a.val ∧ x 1 ∈ Icc 0 a.val ∧ x 2 ∈ Icc 0 L.val} := fun t ht s hs => ⟨ht, ht, hs⟩
    obtain ⟨s, hs, e⟩ := ex 0 0 (m 0 ⟨le_rfl, a0.le⟩)
    obtain ⟨s', hs', e'⟩ := ex a.val a.val (m a.val ⟨a0.le, le_rfl⟩)
    have k := (radial_le_iff r0.le).1 (on _ (m 0 ⟨le_rfl, a0.le⟩ s hs) e)
    have k' := (radial_le_iff r0.le).1 (on _ (m a.val ⟨a0.le, le_rfl⟩ s' hs') e')
    have d := g.dist_map !₂[0, 0, s] !₂[a.val, a.val, s']
    rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq, Real.sqrt_inj (by positivity) (by positivity), Fin.sum_univ_three,
      Fin.sum_univ_three] at d
    simp only [Real.dist_eq, sq_abs, e, e'] at d
    simp at d
    nlinarith [sq_nonneg (s - s'), sq_nonneg (g !₂[0, 0, s] 0 + g !₂[a.val, a.val, s'] 0),
      sq_nonneg (g !₂[0, 0, s] 1 + g !₂[a.val, a.val, s'] 1)]

/-- How much two points differ in a coordinate after a rigid motion, by the axis of that coordinate as it is seen from the peg. -/
theorem sub_apply_eq_inner (g : Space ≃ᵃⁱ[ℝ] Space) (x y : Space) (i : Fin 3) :
    g x i - g y i = ⟪g.linearIsometryEquiv.symm (EuclideanSpace.single i 1), x - y⟫ := by
  let G := g.linearIsometryEquiv
  have e : g x - g y = G (x - y) := (g.map_vsub x y).symm
  rw [← PiLp.sub_apply, e, ← G.inner_map_map, G.apply_symm_apply, EuclideanSpace.inner_single_left]
  simp

/-- Let `g` be a rigid motion that takes the direction of the peg to one that is not level. Then some direction in the base of the peg is one
along which points at one height are moved apart, along the first axis, by no less than their distance in the base. -/
theorem exists_direction (g : Space ≃ᵃⁱ[ℝ] Space) {s : ℝ} (hs : g !₂[0, 0, s] 2 ≠ g !₂[0, 0, 0] 2) :
    ∃ u v : ℝ, u ^ 2 + v ^ 2 = 1 ∧ ∀ (r t t' : ℝ), 0 ≤ r → g !₂[r * u, r * v, t] 2 = g !₂[-(r * u), -(r * v), t'] 2 →
      2 * r ≤ g !₂[r * u, r * v, t] 0 - g !₂[-(r * u), -(r * v), t'] 0 := by
  let G := g.linearIsometryEquiv
  have diff := sub_apply_eq_inner g
  obtain ⟨α, hα⟩ : ∃ α, α = G.symm (EuclideanSpace.single 0 1) := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β, β = G.symm (EuclideanSpace.single 2 1) := ⟨_, rfl⟩
  have αα : α 0 ^ 2 + α 1 ^ 2 + α 2 ^ 2 = 1 := by
    have : ‖α‖ = 1 := by rw [hα, G.symm.norm_map]; simp
    have := congrArg (· ^ 2) this
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at this
    simpa using this
  have αβ : α 0 * β 0 + α 1 * β 1 + α 2 * β 2 = 0 := by
    have : ⟪α, β⟫ = 0 := by rw [hα, hβ, G.symm.inner_map_map]; simp [EuclideanSpace.inner_single_left]
    rw [PiLp.inner_apply, Fin.sum_univ_three] at this
    simp at this
    linarith
  have β2 : β 2 ≠ 0 := fun h => hs (by
    have := diff !₂[0, 0, s] !₂[0, 0, 0] 2
    rw [← hβ, PiLp.inner_apply, Fin.sum_univ_three] at this
    simp [h] at this
    linarith)
  -- The first axis, seen from the peg, made level along the height: it is a vector of the base, no shorter than 1.
  obtain ⟨c, hc⟩ : ∃ c, c = α 2 / β 2 := ⟨_, rfl⟩
  have c2 : α 2 = c * β 2 := by rw [hc]; field_simp
  have ββ : β 0 ^ 2 + β 1 ^ 2 + β 2 ^ 2 = 1 := by
    have : ‖β‖ = 1 := by rw [hβ, G.symm.norm_map]; simp
    have := congrArg (· ^ 2) this
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at this
    simpa using this
  obtain ⟨n, hn⟩ : ∃ n, n = √((α 0 - c * β 0) ^ 2 + (α 1 - c * β 1) ^ 2) := ⟨_, rfl⟩
  have nn : n ^ 2 = (α 0 - c * β 0) ^ 2 + (α 1 - c * β 1) ^ 2 := by rw [hn, Real.sq_sqrt (by positivity)]
  have n2 : n ^ 2 = 1 + c ^ 2 := by
    rw [nn]
    rw [c2] at αα αβ
    linear_combination αα - 2 * c * αβ + c ^ 2 * ββ
  have n0 : 0 ≤ n := hn ▸ Real.sqrt_nonneg _
  have n1 : 1 ≤ n := by nlinarith [sq_nonneg c]
  refine ⟨(α 0 - c * β 0) / n, (α 1 - c * β 1) / n, by field_simp; linarith, fun r t t' hr h => ?_⟩
  have d0 := diff !₂[r * ((α 0 - c * β 0) / n), r * ((α 1 - c * β 1) / n), t]
    !₂[-(r * ((α 0 - c * β 0) / n)), -(r * ((α 1 - c * β 1) / n)), t'] 0
  have d2 := diff !₂[r * ((α 0 - c * β 0) / n), r * ((α 1 - c * β 1) / n), t]
    !₂[-(r * ((α 0 - c * β 0) / n)), -(r * ((α 1 - c * β 1) / n)), t'] 2
  rw [← hα, PiLp.inner_apply, Fin.sum_univ_three] at d0
  rw [← hβ, PiLp.inner_apply, Fin.sum_univ_three, h, sub_self] at d2
  simp at d0 d2
  have key : ((α 0 - c * β 0) * (α 0 - c * β 0) + (α 1 - c * β 1) * (α 1 - c * β 1)) / n = n := by
    rw [div_eq_iff (by linarith)]; linarith
  have : g !₂[r * ((α 0 - c * β 0) / n), r * ((α 1 - c * β 1) / n), t] 0 -
      g !₂[-(r * ((α 0 - c * β 0) / n)), -(r * ((α 1 - c * β 1) / n)), t'] 0 = 2 * r * n := by
    rw [d0]
    linear_combination (2 * r) * key - c * d2 + (t - t') * c2
  rw [this]
  nlinarith

/-- An upright cylinder about the z axis is convex. -/
theorem convex_upright (r L : ℝ) : Convex ℝ {x : Space | x 0 ^ 2 + x 1 ^ 2 ≤ r ^ 2 ∧ x 2 ∈ Icc 0 L} := by
  rintro x ⟨hx, hx2⟩ y ⟨hy, hy2⟩ p q hp hq pq
  obtain rfl : q = 1 - p := by linarith
  refine ⟨?_, convex_Icc _ _ hx2 hy2 hp hq pq⟩
  change (p * x 0 + (1 - p) * y 0) ^ 2 + (p * x 1 + (1 - p) * y 1) ^ 2 ≤ r ^ 2
  nlinarith [mul_le_mul_of_nonneg_left hx hp, mul_le_mul_of_nonneg_left hy hq,
    mul_nonneg (mul_nonneg hp hq) (add_nonneg (sq_nonneg (x 0 - y 0)) (sq_nonneg (x 1 - y 1)))]

theorem roundPegSquareHole_holds : roundPegSquareHole := by
  intro r L W T b fr fL fW fT fb r0 T0 TL b0 bW
  dsimp only
  have L0 := T0.trans_le TL
  have rep := represents_upright fit_zero fL fr r0 (by rwa [val_zero])
  rw [val_zero] at rep
  have rQ := regular_windowPlate fW fT fb T0 b0 bW
  rw [rep.regular_eq, rQ, (represents_punch fT fb T0 b0).regular_eq]
  refine ⟨fun h => ?_, fun ⟨g, h⟩ => ?_⟩
  · refine standsThrough_shift gauge_lateral b0 T0 TL 0 0 ?_ (fun x hx => hx.2.2.2) ?_ ?_
    · rintro x ⟨h1, -⟩
      have k0 := (gauge_radial.abs_zero_le x).trans (((radial_le_iff r0.le).2 h1).trans h)
      have k1 := (gauge_radial.abs_one_le x).trans (((radial_le_iff r0.le).2 h1).trans h)
      rw [lateral]
      simpa using ⟨k0, k1⟩
    · refine ⟨?_, ?_⟩
      · simp; positivity
      · simp; constructor <;> linarith
    · refine ⟨?_, ?_, ?_⟩ <;> simp <;> first | linarith | (constructor <;> linarith)
  · obtain ⟨z, -, on, ex⟩ := section_within gauge_lateral L0.le bW (convex_upright _ _) rep.closure_interior.ge
      gauge_lateral.openPlate_subset_interior (by intro x hx _; exact lateral_le_iff.2 ⟨hx.1, hx.2.1⟩) h
    have m0 : ∀ s ∈ Icc 0 L.val, (!₂[0, 0, s] : Space) ∈ {x : Space | x 0 ^ 2 + x 1 ^ 2 ≤ r.val ^ 2 ∧ x 2 ∈ Icc 0 L.val} := fun s hs =>
      ⟨by simp; positivity, hs⟩
    obtain ⟨u, v, uv, far⟩ := exists_direction g (s := L.val) (by
      have a := h.below _ (m0 0 ⟨le_rfl, L0.le⟩) rfl
      have b := h.above _ (m0 L.val ⟨L0.le, le_rfl⟩) rfl
      linarith)
    have e1 : (r.val * u) ^ 2 + (r.val * v) ^ 2 = r.val ^ 2 := by linear_combination r.val ^ 2 * uv
    have m : ∀ s ∈ Icc 0 L.val, (!₂[r.val * u, r.val * v, s] : Space) ∈
        {x : Space | x 0 ^ 2 + x 1 ^ 2 ≤ r.val ^ 2 ∧ x 2 ∈ Icc 0 L.val} := fun s hs => ⟨e1.le, hs⟩
    have m' : ∀ s ∈ Icc 0 L.val, (!₂[-(r.val * u), -(r.val * v), s] : Space) ∈
        {x : Space | x 0 ^ 2 + x 1 ^ 2 ≤ r.val ^ 2 ∧ x 2 ∈ Icc 0 L.val} := fun s hs => ⟨by
      change (-(r.val * u)) ^ 2 + (-(r.val * v)) ^ 2 ≤ _
      rw [neg_sq, neg_sq]; exact e1.le, hs⟩
    obtain ⟨s, hs, e⟩ := ex _ _ m
    obtain ⟨s', hs', e'⟩ := ex _ _ m'
    have k := lateral_le_iff.1 (on _ (m s hs) e)
    have k' := lateral_le_iff.1 (on _ (m' s' hs') e')
    have := far r.val s s' r0.le (e.trans e'.symm)
    linarith [k.1.2, k'.1.1]

end LeanKernel.Assembly
