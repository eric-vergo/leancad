import Proofs.Assembly.Pegs
import Proofs.Infinity

/-!
# Pushing a peg straight through a hole

In this file we prove which square pegs can be pushed straight through a round hole (`Assembly.squarePegStraight`) and which round pegs
through a square one (`Assembly.roundPegStraight`), in whatever position the peg is held. On the way the peg does not turn, tilt or move
sideways. Whether a peg that cannot be pushed so can be worked through by tilting it on the way is not treated here.

A peg that is pushed along the axis goes through the hole just when its shadow along the axis lies in the hole (`Gauge.slidesThrough_iff`).

For the square peg, look at the shadows of its four long diagonals. The mean of their squares is a mean of `2 a²` and `a² + L²`, with weights
that depend on how far the peg is tilted. So the longest shadow is no shorter than the diagonal of the square end or that of a long side,
and both of these are met: by the peg upright and by the peg on its side.

For the round peg, let its axis make with a side of the hole an angle of cosine `k`. Along that side the shadow is `2 r √(1 - k²) + L k`
wide, and for one of the two sides `k² ≤ 1 / 2`. Up to there, that width is no less than both of its values at the ends, `2 r` and
`(2 r + L) / √2`.

## Main statements

* `LeanKernel.Assembly.Gauge.slidesThrough_iff`: a peg slides straight through just when its shadow lies in the hole.
* `LeanKernel.Assembly.squarePegStraight_holds`, `LeanKernel.Assembly.roundPegStraight_holds`.
* `LeanKernel.Assembly.squarePeg_straight_iff_of_le`, `LeanKernel.Assembly.roundPeg_straight_iff_of_le`: a peg that is at least as long as it
  is wide slides straight through, held in any position, just when it does so upright.

## Tags

peg, hole, square peg, shadow, projection, rigid motion
-/

open Metric Set Filter Topology
open scoped RealInnerProductSpace

namespace LeanKernel.Assembly

variable {ν : Space → ℝ} {W T ρ : ℝ}

/-- **A peg slides straight through a hole just when its shadow along the axis lies in the hole.** -/
theorem Gauge.slidesThrough_iff (G : Gauge ν) (h0 : 0 < ρ) (hW : ρ < W) (hT : 0 < T) {g : Space ≃ᵃⁱ[ℝ] Space} {P Q H : Set Space}
    (cP : Convex ℝ P) (rP : P ⊆ closure (interior P)) (bP : Bornology.IsBounded P) (ne : P.Nonempty)
    (hQ : openPlate ν W T ρ ⊆ interior Q) (hQ' : ∀ x ∈ Q, ρ ≤ ν x) (hH : ∀ x : Space, x 2 ∈ Ioo 0 T → (x ∈ H ↔ ν x ≤ ρ)) :
    SlidesThrough g T P Q H ↔ ∀ x ∈ P, ν (g x) ≤ ρ := by
  have same : ∀ (x : Space) (z : ℝ), ν (g x + EuclideanSpace.single 2 z) = ν (g x) := fun x z => by
    rw [G.scale (g x) _ 1 zero_le_one (by simp) (by simp), one_mul]
  constructor
  · rintro ⟨low, high, above, below, clear, z, hz, s, hs, height, inH⟩
    -- The shadow, at half the height of the plate.
    let flat : Space → Space := fun x => !₂[g x 0, g x 1, T / 2]
    have cf : Continuous flat := by
      have := g.continuous
      refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
      fin_cases i <;> simp <;> fun_prop
    have νf : ∀ x, ν (flat x) = ν (g x) := fun x => by
      rw [G.scale (g x) (flat x) 1 zero_le_one (by simp [flat]) (by simp [flat]), one_mul]
    have half : T / 2 ∈ Ioo 0 T := ⟨by linarith, by linarith⟩
    have inner_ : Disjoint (flat '' interior P) (openPlate ν W T ρ) := by
      rw [Set.disjoint_left]
      rintro _ ⟨x, hx, rfl⟩ bad
      have a := above x (interior_subset hx)
      have b := below x (interior_subset hx)
      have e : g x + EuclideanSpace.single 2 (T / 2 - g x 2) = flat x := by
        ext i; fin_cases i <;> simp [flat]
      refine Set.disjoint_left.1 (clear (T / 2 - g x 2) ⟨by linarith, by linarith⟩) ?_ (e ▸ hQ bad)
      generalize (EuclideanSpace.single 2 (T / 2 - g x 2) : Space) = w
      have o : IsOpenMap fun y => g y + w := (g.toHomeomorph.trans (Homeomorph.addRight w)).isOpenMap
      exact interior_maximal (image_mono interior_subset) (o _ isOpen_interior) ⟨x, hx, rfl⟩
    have off : Disjoint (flat '' P) (openPlate ν W T ρ) :=
      (inner_.closure_left G.isOpen_openPlate).mono_left ((image_mono rP).trans (image_closure_subset_closure_image cf))
    have all := G.within_of_isPreconnected hW (cP.isPreconnected.image _ cf.continuousOn)
      (by rintro _ ⟨x, -, rfl⟩; exact half) off (mem_image_of_mem flat hs)
      (by rw [νf, ← same s z]; exact (hH _ (by simpa using height)).1 inH)
    exact fun x hx => νf x ▸ all _ (mem_image_of_mem _ hx)
  · intro h
    obtain ⟨M, hM⟩ := (g.isometry.lipschitzWith.isBounded_image bP).exists_norm_le
    have size : ∀ x ∈ P, |g x 2| ≤ M := fun x hx => (PiLp.norm_apply_le (g x) 2).trans (hM _ (mem_image_of_mem _ hx))
    obtain ⟨x, hx⟩ := ne
    have hx2 := abs_le.1 (size x hx)
    refine ⟨-M, T + M, fun y hy => by linarith [(abs_le.1 (size y hy)).1], fun y hy => by linarith [(abs_le.1 (size y hy)).2],
      fun z _ => G.disjoint_interior h0 ?_ hQ', T / 2 - g x 2, ⟨by linarith, by linarith⟩, x, hx, ⟨by linarith, by linarith⟩, ?_⟩
    · rintro _ ⟨y, hy, rfl⟩
      exact (same y z).trans_le (h y hy)
    · exact (hH _ (by simpa using hT)).2 ((same x _).trans_le (h x hx))

/-- The rigid motion that lays a peg on its side, its axis square to the z axis, and turns it about the z axis by the angle whose cosine is
`u` and whose sine is `v`. The point `(p, y, q)` of the peg comes to the axis. -/
theorem exists_lay {u v : ℝ} (h : u ^ 2 + v ^ 2 = 1) (p q : ℝ) :
    ∃ g : Space ≃ᵃⁱ[ℝ] Space, ∀ x, g x = !₂[u * (x 0 - p) + v * (x 2 - q), v * (x 0 - p) - u * (x 2 - q), x 1] := by
  let f : Space →ₗᵢ[ℝ] Space :=
    { toFun := fun x => !₂[u * x 0 + v * x 2, v * x 0 - u * x 2, x 1]
      map_add' := fun x y => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c x => by ext i; fin_cases i <;> simp <;> ring
      norm_map' := fun x => by
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three,
          Fin.sum_univ_three]
        simp
        linear_combination (x 0 ^ 2 + x 2 ^ 2) * h }
  refine ⟨(f.toLinearIsometryEquiv rfl).toAffineIsometryEquiv.trans
    (AffineIsometryEquiv.constVAdd ℝ Space (!₂[-(u * p + v * q), -(v * p - u * q), 0] : Space)), fun x => ?_⟩
  change (!₂[-(u * p + v * q), -(v * p - u * q), 0] : Space) + !₂[u * x 0 + v * x 2, v * x 0 - u * x 2, x 1] = _
  ext i
  fin_cases i <;> simp <;> ring

/-- A peg that is moved sideways, upright. -/
theorem exists_shift (p q : ℝ) : ∃ g : Space ≃ᵃⁱ[ℝ] Space, ∀ x, g x = !₂[x 0 - p, x 1 - q, x 2] :=
  ⟨AffineIsometryEquiv.constVAdd ℝ Space (!₂[-p, -q, 0] : Space), fun x => by
    change (!₂[-p, -q, 0] : Space) + x = _
    ext i
    fin_cases i <;> simp <;> ring⟩

/-! ### The square peg -/

/-- The square of the shadow, along the z axis, of the way between two points of a peg: `β` is the z axis as it is seen from the peg. -/
theorem exists_shadow (g : Space ≃ᵃⁱ[ℝ] Space) : ∃ β : Space, β 0 ^ 2 + β 1 ^ 2 + β 2 ^ 2 = 1 ∧ ∀ x y : Space,
    (g x 0 - g y 0) ^ 2 + (g x 1 - g y 1) ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 + (x 2 - y 2) ^ 2 -
      (β 0 * (x 0 - y 0) + β 1 * (x 1 - y 1) + β 2 * (x 2 - y 2)) ^ 2 := by
  refine ⟨g.linearIsometryEquiv.symm (EuclideanSpace.single 2 1), ?_, fun x y => ?_⟩
  · have := congrArg (· ^ 2) (g.linearIsometryEquiv.symm.norm_map (EuclideanSpace.single 2 1))
    simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs] at this
    simpa using this
  · have d := congrArg (· ^ 2) (g.dist_map x y)
    simp only [EuclideanSpace.dist_eq, Fin.sum_univ_three, Real.dist_eq, sq_abs] at d
    rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at d
    have d2 := sub_apply_eq_inner g x y 2
    rw [PiLp.inner_apply, Fin.sum_univ_three] at d2
    simp only [PiLp.sub_apply, RCLike.inner_apply, conj_trivial] at d2
    rw [d2] at d
    linear_combination d

/-- A block with a square section has a shadow in a disc of radius `r` just when it has it upright or on its side. -/
theorem exists_radial_le_iff {a L r : ℝ} (a0 : 0 ≤ a) (L0 : 0 ≤ L) (r0 : 0 ≤ r) :
    (∃ g : Space ≃ᵃⁱ[ℝ] Space, ∀ x ∈ {x : Space | x 0 ∈ Icc 0 a ∧ x 1 ∈ Icc 0 a ∧ x 2 ∈ Icc 0 L}, radial (g x) ≤ r) ↔
      a ^ 2 ≤ 2 * r ^ 2 ∨ a ^ 2 + L ^ 2 ≤ (2 * r) ^ 2 := by
  constructor
  · rintro ⟨g, h⟩
    obtain ⟨β, unit, shadow⟩ := exists_shadow g
    -- The shadow of a way between two points of the peg is no longer than the diameter of the disc.
    have far : ∀ x y : Space, x ∈ {x : Space | x 0 ∈ Icc 0 a ∧ x 1 ∈ Icc 0 a ∧ x 2 ∈ Icc 0 L} →
        y ∈ {x : Space | x 0 ∈ Icc 0 a ∧ x 1 ∈ Icc 0 a ∧ x 2 ∈ Icc 0 L} →
        (g x 0 - g y 0) ^ 2 + (g x 1 - g y 1) ^ 2 ≤ 4 * r ^ 2 := fun x y hx hy => by
      have k := (radial_le_iff r0).1 (h x hx)
      have l := (radial_le_iff r0).1 (h y hy)
      nlinarith [sq_nonneg (g x 0 + g y 0), sq_nonneg (g x 1 + g y 1)]
    have o : (0 : ℝ) ∈ Icc 0 a := ⟨le_rfl, a0⟩
    have i : a ∈ Icc 0 a := ⟨a0, le_rfl⟩
    have oL : (0 : ℝ) ∈ Icc 0 L := ⟨le_rfl, L0⟩
    have iL : L ∈ Icc 0 L := ⟨L0, le_rfl⟩
    have d1 := far !₂[a, a, L] !₂[0, 0, 0] ⟨i, i, iL⟩ ⟨o, o, oL⟩
    have d2 := far !₂[0, a, L] !₂[a, 0, 0] ⟨o, i, iL⟩ ⟨i, o, oL⟩
    have d3 := far !₂[a, 0, L] !₂[0, a, 0] ⟨i, o, iL⟩ ⟨o, i, oL⟩
    have d4 := far !₂[0, 0, L] !₂[a, a, 0] ⟨o, o, iL⟩ ⟨i, i, oL⟩
    rw [shadow] at d1 d2 d3 d4
    simp at d1 d2 d3 d4
    have mean : (1 - β 2 ^ 2) * (a ^ 2 + L ^ 2) + β 2 ^ 2 * (2 * a ^ 2) ≤ 4 * r ^ 2 := by
      have e : β 0 ^ 2 = 1 - β 1 ^ 2 - β 2 ^ 2 := by linarith
      nlinarith
    by_contra n
    obtain ⟨n1, n2⟩ := not_or.1 n
    have t1 : β 2 ^ 2 ≤ 1 := by nlinarith [sq_nonneg (β 0), sq_nonneg (β 1)]
    rcases (sq_nonneg (β 2)).eq_or_lt with z | z
    · rw [← z] at mean; linarith
    · nlinarith [mul_pos z (sub_pos.2 (not_le.1 n1)), mul_nonneg (sub_nonneg.2 t1) (sub_pos.2 (not_le.1 n2)).le]
  · rintro (h | h)
    · obtain ⟨g, e⟩ := exists_shift (a / 2) (a / 2)
      refine ⟨g, ?_⟩
      rintro x ⟨⟨x0, x0'⟩, ⟨x1, x1'⟩, -⟩
      rw [radial_le_iff r0, e]
      simp
      nlinarith [mul_nonneg x0 (sub_nonneg.2 x0'), mul_nonneg x1 (sub_nonneg.2 x1')]
    · obtain ⟨g, e⟩ := exists_lay (u := 1) (v := 0) (by norm_num) (a / 2) (L / 2)
      refine ⟨g, ?_⟩
      rintro x ⟨⟨x0, x0'⟩, -, ⟨x2, x2'⟩⟩
      rw [radial_le_iff r0, e]
      simp
      nlinarith [mul_nonneg x0 (sub_nonneg.2 x0'), mul_nonneg x2 (sub_nonneg.2 x2')]

theorem isBounded_of_represents {s : Solid} {A : Set Space} (h : s.Represents A) : Bornology.IsBounded A :=
  h.regular_eq ▸ (Solid.isCompact_regular (Spec.boundedPoints_holds s h.fit h.proper h.boxed h.bounded)).isBounded

theorem convex_slab (i : Fin 3) (s t : ℝ) : Convex ℝ {x : Space | x i ∈ Icc s t} :=
  (convex_Icc s t).is_linear_preimage (IsLinearMap.mk (fun _ _ => rfl) fun _ _ => rfl)

theorem squarePegStraight_holds : squarePegStraight := by
  intro a L W T r fa fL fW fT fr a0 L0 T0 r0 rW
  dsimp only
  have rep := represents_block fit_zero fit_zero fit_zero fa fa fL (by rwa [val_zero]) (by rwa [val_zero]) (by rwa [val_zero])
  rw [val_zero] at rep
  rw [rep.regular_eq, regular_boredPlate fW fT fr T0 r0 rW, (represents_drill fT fr T0 r0).regular_eq,
    ← exists_radial_le_iff a0.le L0.le r0.le]
  refine exists_congr fun g => gauge_radial.slidesThrough_iff r0 rW T0
    ((convex_slab 0 _ _).inter ((convex_slab 1 _ _).inter (convex_slab 2 _ _))) rep.closure_interior.ge (isBounded_of_represents rep)
    ⟨0, ⟨le_rfl, a0.le⟩, ⟨le_rfl, a0.le⟩, ⟨le_rfl, L0.le⟩⟩ gauge_radial.openPlate_subset_interior (fun x hx => hx.2.2.2) fun x hx => ?_
  rw [radial_le_iff r0.le]
  exact ⟨fun h => h.1, fun h => ⟨h, by linarith [hx.1], by linarith [hx.2]⟩⟩

/-- **A square peg that is at least as long as it is wide.** Held in any position, a push along the axis of the hole takes it through a round
hole just when the diagonal of its section is at most the diameter of the hole. -/
theorem squarePeg_straight_iff_of_le {a L W T r : Surd} (fa : a.Fit) (fL : L.Fit) (fW : W.Fit) (fT : T.Fit) (fr : r.Fit) (a0 : 0 < a.val)
    (T0 : 0 < T.val) (r0 : 0 < r.val) (rW : r.val < W.val) (aL : a.val ≤ L.val) :
    (∃ g, SlidesThrough g T.val (Solid.block (vec 0 0 0) (vec a a L)).regular (boredPlate W T r).regular
      (Solid.cylinder (vec 0 0 (-1)) (vec 0 0 (T + 1)) r).regular) ↔ a.val ^ 2 ≤ 2 * r.val ^ 2 := by
  refine (squarePegStraight_holds a L W T r fa fL fW fT fr a0 (a0.trans_le aL) T0 r0 rW).trans ⟨?_, Or.inl⟩
  rintro (h | h)
  · exact h
  · nlinarith [pow_le_pow_left₀ a0.le aL 2]

/-! ### The round peg -/

/-- Along a coordinate axis whose angle with the axis of a round peg has the cosine `k`, the shadow of the peg is at least
`2 r √(1 - k²) + L |k|` wide. -/
theorem width_le {r L b : ℝ} (L0 : 0 ≤ L) {g : Space ≃ᵃⁱ[ℝ] Space} {i : Fin 3}
    (h : ∀ x ∈ {x : Space | x 0 ^ 2 + x 1 ^ 2 ≤ r ^ 2 ∧ x 2 ∈ Icc 0 L}, |g x i| ≤ b) {α : Space}
    (hα : α = g.linearIsometryEquiv.symm (EuclideanSpace.single i 1)) : 2 * r * √(1 - α 2 ^ 2) + L * |α 2| ≤ 2 * b := by
  have unit : α 0 ^ 2 + α 1 ^ 2 + α 2 ^ 2 = 1 := by
    have := congrArg (· ^ 2) (g.linearIsometryEquiv.symm.norm_map (EuclideanSpace.single i 1))
    simp only [← hα, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs] at this
    rw [this]
    fin_cases i <;> simp
  obtain ⟨s, hs⟩ : ∃ s, s = √(1 - α 2 ^ 2) := ⟨_, rfl⟩
  have s2 : s ^ 2 = α 0 ^ 2 + α 1 ^ 2 := by
    rw [hs, Real.sq_sqrt (by nlinarith [sq_nonneg (α 0), sq_nonneg (α 1)])]; linarith
  rw [← hs]
  -- The direction in the base of the peg along which it is widest.
  obtain ⟨u, v, uv, w⟩ : ∃ u v : ℝ, u ^ 2 + v ^ 2 = 1 ∧ α 0 * u + α 1 * v = s := by
    rcases eq_or_ne s 0 with z | z
    · have a0 : α 0 = 0 := by nlinarith [sq_nonneg (α 0), sq_nonneg (α 1)]
      have a1 : α 1 = 0 := by nlinarith [sq_nonneg (α 0), sq_nonneg (α 1)]
      exact ⟨1, 0, by norm_num, by rw [a0, a1, z]; ring⟩
    · refine ⟨α 0 / s, α 1 / s, ?_, ?_⟩
      · rw [div_pow, div_pow, ← add_div, ← s2, div_self (pow_ne_zero 2 z)]
      · field_simp; linarith
  have mem : ∀ e t : ℝ, e ^ 2 = 1 → t ∈ Icc 0 L → (!₂[e * (r * u), e * (r * v), t] : Space) ∈
      {x : Space | x 0 ^ 2 + x 1 ^ 2 ≤ r ^ 2 ∧ x 2 ∈ Icc 0 L} := fun e t he ht =>
    ⟨le_of_eq (by change (e * (r * u)) ^ 2 + (e * (r * v)) ^ 2 = _; linear_combination r ^ 2 * (u ^ 2 + v ^ 2) * he + r ^ 2 * uv), ht⟩
  have wide : ∀ t ∈ Icc 0 L, ∀ t' ∈ Icc 0 L, 2 * r * s + α 2 * (t - t') ≤ 2 * b := fun t ht t' ht' => by
    have p := abs_le.1 (h _ (mem 1 t (by norm_num) ht))
    have q := abs_le.1 (h _ (mem (-1) t' (by norm_num) ht'))
    have d := sub_apply_eq_inner g !₂[1 * (r * u), 1 * (r * v), t] !₂[-1 * (r * u), -1 * (r * v), t'] i
    rw [← hα, PiLp.inner_apply, Fin.sum_univ_three] at d
    simp at d
    simp at p q
    have : 2 * r * s + α 2 * (t - t') = α 0 * (r * u + r * u) + α 1 * (r * v + r * v) + α 2 * (t - t') := by rw [← w]; ring
    linarith
  have oL : (0 : ℝ) ∈ Icc 0 L := ⟨le_rfl, L0⟩
  have iL : L ∈ Icc 0 L := ⟨L0, le_rfl⟩
  rcases abs_cases (α 2) with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e]
  · linarith [wide L iL 0 oL]
  · linarith [wide 0 oL L iL]

/-- A cylinder has a shadow in a square of side `2 * b` just when it has it upright or on its side along a diagonal. -/
theorem exists_lateral_le_iff {r L b : ℝ} (r0 : 0 ≤ r) (L0 : 0 ≤ L) :
    (∃ g : Space ≃ᵃⁱ[ℝ] Space, ∀ x ∈ {x : Space | x 0 ^ 2 + x 1 ^ 2 ≤ r ^ 2 ∧ x 2 ∈ Icc 0 L}, lateral (g x) ≤ b) ↔
      r ≤ b ∨ 2 * r + L ≤ 2 * √2 * b := by
  have m0 : 0 < √2 := by positivity
  have m2 : √2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  constructor
  · rintro ⟨g, h⟩
    have w0 := width_le (i := 0) L0 (fun x hx => (gauge_lateral.abs_zero_le _).trans (h x hx)) rfl
    have w1 := width_le (i := 1) L0 (fun x hx => (gauge_lateral.abs_one_le _).trans (h x hx)) rfl
    obtain ⟨α, hα⟩ : ∃ α, α = g.linearIsometryEquiv.symm (EuclideanSpace.single 0 1) := ⟨_, rfl⟩
    obtain ⟨γ, hγ⟩ : ∃ γ, γ = g.linearIsometryEquiv.symm (EuclideanSpace.single 1 1) := ⟨_, rfl⟩
    rw [← hα] at w0
    rw [← hγ] at w1
    -- One of the two sides of the hole makes no small angle with the axis of the peg.
    have two : α 2 ^ 2 + γ 2 ^ 2 ≤ 1 := by
      have e : ∀ i : Fin 3, g.linearIsometryEquiv.symm (EuclideanSpace.single i 1) 2 =
          g.linearIsometryEquiv (EuclideanSpace.single 2 1) i := fun i => by
        have := g.linearIsometryEquiv.inner_map_map (g.linearIsometryEquiv.symm (EuclideanSpace.single i 1)) (EuclideanSpace.single 2 1)
        rw [LinearIsometryEquiv.apply_symm_apply, EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right] at this
        simpa using this.symm
      rw [hα, hγ, e, e]
      have := congrArg (· ^ 2) (g.linearIsometryEquiv.norm_map (EuclideanSpace.single 2 1))
      simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs] at this
      simp at this
      nlinarith [sq_nonneg (g.linearIsometryEquiv (EuclideanSpace.single 2 1) 2)]
    have key : ∀ k : ℝ, k ^ 2 ≤ 1 / 2 → 2 * r * √(1 - k ^ 2) + L * |k| ≤ 2 * b → r ≤ b ∨ 2 * r + L ≤ 2 * √2 * b := fun k hk w => by
      obtain ⟨s, hs⟩ : ∃ s, s = √(1 - k ^ 2) := ⟨_, rfl⟩
      have s0 : 0 ≤ s := hs ▸ Real.sqrt_nonneg _
      have s2 : s ^ 2 = 1 - k ^ 2 := by rw [hs, Real.sq_sqrt (by linarith)]
      obtain ⟨c, hc⟩ : ∃ c, c = |k| := ⟨_, rfl⟩
      have c0 : 0 ≤ c := hc ▸ abs_nonneg k
      have c2 : c ^ 2 = k ^ 2 := by rw [hc, sq_abs]
      rw [← hs, ← hc] at w
      have cs : c ≤ s := (sq_le_sq₀ c0 s0).1 (by linarith)
      by_contra n
      obtain ⟨n1, n2⟩ := not_or.1 n
      have n1 := not_le.1 n1
      have n2 := not_le.1 n2
      have m1 : 1 < √2 := by nlinarith
      -- The two values at the ends, with the weights `s - c` and `√2 c`, whose sum is at least 1.
      have weights : 1 ≤ s - c + √2 * c := by
        have k0 : 0 ≤ s - c + √2 * c := by nlinarith
        have : 1 ≤ (s - c + √2 * c) ^ 2 := by
          nlinarith [mul_nonneg (sub_nonneg.2 m1.le) (mul_nonneg c0 (sub_nonneg.2 cs))]
        nlinarith
      have p : 0 ≤ (s - c) * (r - b) := mul_nonneg (sub_nonneg.2 cs) (by linarith)
      have q : 0 ≤ c * (2 * r + L - 2 * √2 * b) := mul_nonneg c0 (by linarith)
      have b0 : 0 ≤ b := by nlinarith [mul_nonneg r0 s0, mul_nonneg L0 c0]
      have t : 2 * r * s + L * c = 2 * ((s - c) * (r - b)) + c * (2 * r + L - 2 * √2 * b) + 2 * b * (s - c + √2 * c) := by ring
      have u : 2 * b ≤ 2 * b * (s - c + √2 * c) := le_mul_of_one_le_right (by linarith) weights
      rcases c0.eq_or_lt with z | z
      · have s1 : 0 < s - c := by nlinarith
        linarith [mul_pos s1 (sub_pos.2 n1)]
      · linarith [mul_pos z (sub_pos.2 n2)]
    rcases le_total (α 2 ^ 2) (1 / 2) with k | k
    · exact key _ k w0
    · exact key _ (by linarith) w1
  · rintro (h | h)
    · refine ⟨.refl ℝ Space, ?_⟩
      rintro x ⟨hx, -⟩
      have k := (radial_le_iff r0).2 hx
      exact max_le ((gauge_radial.abs_zero_le x).trans (k.trans h)) ((gauge_radial.abs_one_le x).trans (k.trans h))
    · obtain ⟨g, e⟩ := exists_lay (u := √2 / 2) (v := √2 / 2) (by rw [div_pow, m2]; norm_num) 0 (L / 2)
      refine ⟨g, fun x ⟨hx, x2, x2'⟩ => ?_⟩
      obtain ⟨l, l'⟩ := abs_le.1 (abs_le_of_sq_le_sq (show x 0 ^ 2 ≤ r ^ 2 by nlinarith [sq_nonneg (x 1)]) r0)
      have b2 : √2 / 2 * (r + L / 2) ≤ b := by nlinarith
      have n0 : 0 ≤ √2 / 2 := by positivity
      rw [e, lateral_le_iff]
      have p1 := mul_nonneg n0 (sub_nonneg.2 l)
      have p2 := mul_nonneg n0 (sub_nonneg.2 l')
      have p3 := mul_nonneg n0 x2
      have p4 := mul_nonneg n0 (sub_nonneg.2 x2')
      change (-b ≤ √2 / 2 * (x 0 - 0) + √2 / 2 * (x 2 - L / 2) ∧ √2 / 2 * (x 0 - 0) + √2 / 2 * (x 2 - L / 2) ≤ b) ∧
        -b ≤ √2 / 2 * (x 0 - 0) - √2 / 2 * (x 2 - L / 2) ∧ √2 / 2 * (x 0 - 0) - √2 / 2 * (x 2 - L / 2) ≤ b
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

theorem roundPegStraight_holds : roundPegStraight := by
  intro r L W T b fr fL fW fT fb r0 L0 T0 b0 bW
  dsimp only
  have rep := represents_upright fit_zero fL fr r0 (by rwa [val_zero])
  rw [val_zero] at rep
  rw [rep.regular_eq, regular_windowPlate fW fT fb T0 b0 bW, (represents_punch fT fb T0 b0).regular_eq]
  refine Iff.trans ?_ (exists_lateral_le_iff r0.le L0.le)
  have ne : {x : Space | x 0 ^ 2 + x 1 ^ 2 ≤ r.val ^ 2 ∧ x 2 ∈ Icc 0 L.val}.Nonempty :=
    ⟨0, by change (0 : ℝ) ^ 2 + 0 ^ 2 ≤ _; nlinarith [sq_nonneg r.val], ⟨le_rfl, L0.le⟩⟩
  have bd := isBounded_of_represents rep
  have cl := rep.closure_interior.ge
  refine exists_congr fun g => gauge_lateral.slidesThrough_iff b0 bW T0 (convex_upright _ _) cl bd ne
    gauge_lateral.openPlate_subset_interior (fun x hx => hx.2.2.2) fun x hx => ?_
  rw [lateral_le_iff]
  exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, by linarith [hx.1], by linarith [hx.2]⟩⟩

/-- **A round peg that is at least as long as it is wide.** Held in any position, a push along the axis of the hole takes it through a square
hole just when its diameter is at most the side of the hole. -/
theorem roundPeg_straight_iff_of_le {r L W T b : Surd} (fr : r.Fit) (fL : L.Fit) (fW : W.Fit) (fT : T.Fit) (fb : b.Fit) (r0 : 0 < r.val)
    (T0 : 0 < T.val) (b0 : 0 < b.val) (bW : b.val < W.val) (rL : 2 * r.val ≤ L.val) :
    (∃ g, SlidesThrough g T.val (Solid.cylinder (vec 0 0 0) (vec 0 0 L) r).regular (windowPlate W T b).regular
      (Solid.block (vec (-b) (-b) (-1)) (vec b b (T + 1))).regular) ↔ r.val ≤ b.val := by
  refine (roundPegStraight_holds r L W T b fr fL fW fT fb r0 (by linarith) T0 b0 bW).trans ⟨?_, Or.inl⟩
  rintro (h | h)
  · exact h
  · have : √2 ≤ 2 := (Real.sqrt_le_left zero_le_two).2 (by norm_num)
    nlinarith

end LeanKernel.Assembly
