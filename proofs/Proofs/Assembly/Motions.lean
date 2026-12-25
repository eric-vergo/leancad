import Proofs.Assembly.Slides

/-!
# Moving a peg through a hole

In this file we prove that no motion takes a peg through a hole that is too small for it, if the peg is at least as long as it is wide: a
square peg through a round hole (`Assembly.squarePegMotion`) and a round peg through a square one (`Assembly.roundPegMotion`). The peg may turn,
tilt and move sideways on the way.

At the start the centre of the peg is above the plate, and at the end below it, so at some time it is at half the height of the plate. The
section of the peg at this height is convex, so all of it is in the hole (`Gauge.exists_section_within`). But it is too large:

* The square peg holds a cube of side `a` about its centre, and every plane through the centre of the cube holds two opposite points of it that are
  at least `√2 a` apart (`exists_level`).
* The round peg holds a ball of radius `r` about its centre, so the section holds a disc of this radius.

A short peg can go through on its side, and then a push along the axis of the hole takes it through (`Gauge.movesThrough_of_slidesThrough`).

## Main statements

* `LeanKernel.Assembly.squarePegMotion_holds`, `LeanKernel.Assembly.roundPegMotion_holds`.

## Tags

peg, hole, square peg, rigid motion, intermediate value theorem
-/

open Metric Set
open scoped RealInnerProductSpace

namespace LeanKernel.Assembly

variable {ν : Space → ℝ} {W T ρ : ℝ}

/-- **The section through the middle of a peg.** If a motion takes the convex peg `P` through a hole of the plate, then for every point `m` of the
peg there is a time at which `m` is at half the height of the plate, and all points of the peg at that height are in the hole. -/
theorem Gauge.exists_section_within (G : Gauge ν) (hW : ρ < W) (hT : 0 < T) {P Q H : Set Space} (cP : Convex ℝ P)
    (rP : P ⊆ closure (interior P)) (hQ : openPlate ν W T ρ ⊆ interior Q) (hH : ∀ x ∈ H, x 2 ∈ Ioo 0 T → ν x ≤ ρ)
    (h : MovesThrough T P Q H) {m : Space} (hm : m ∈ P) :
    ∃ g : Space ≃ᵃⁱ[ℝ] Space, g m 2 = T / 2 ∧ ∀ x ∈ P, g x 2 = T / 2 → ν (g x) ≤ ρ := by
  obtain ⟨g, cg, above, below, clear, through⟩ := h
  have c : Continuous fun t : unitInterval => g t m 2 := by
    have : Continuous fun t : unitInterval => g t m := cg.comp (Continuous.prodMk_left m)
    fun_prop
  obtain ⟨t, ht⟩ : ∃ t, g t m 2 = T / 2 :=
    mem_range_of_exists_le_of_exists_ge c ⟨1, by linarith [below m hm]⟩ ⟨0, by linarith [above m hm]⟩
  have half : g t m 2 ∈ Ioo 0 T := ht ▸ ⟨by linarith, by linarith⟩
  obtain ⟨s, hs, height, inH⟩ := through t ⟨m, hm, half⟩
  refine ⟨g t, ht, fun x hx e => ?_⟩
  -- The part of the peg between the two sides of the plate.
  let S := g t '' P ∩ {y | y 2 ∈ Ioo 0 T}
  have cS : Convex ℝ S := (cP.affine_image (g t).toAffineEquiv.toAffineMap).inter
    ((convex_Ioo 0 T).is_linear_preimage (IsLinearMap.mk (fun _ _ => rfl) fun _ _ => rfl))
  have off : Disjoint (g t '' P) (openPlate ν W T ρ) := by
    refine (((clear t).mono_right hQ).closure_left G.isOpen_openPlate).mono_left ?_
    have e1 : interior (g t '' P) = g t '' interior P := ((g t).toHomeomorph.image_interior P).symm
    have e2 : closure (g t '' interior P) = g t '' closure (interior P) := ((g t).toHomeomorph.image_closure _).symm
    rw [e1, e2]
    exact image_mono rP
  exact G.within_of_isPreconnected hW cS.isPreconnected (fun y hy => hy.2) (off.mono_left inter_subset_left)
    ⟨mem_image_of_mem _ hs, height⟩ (hH _ inH height) _ ⟨mem_image_of_mem _ hx, show g t x 2 ∈ Ioo 0 T from e ▸ ht ▸ half⟩

/-- A peg that slides straight through a hole goes through it by a motion. -/
theorem Gauge.movesThrough_of_slidesThrough (G : Gauge ν) (h0 : 0 < ρ) (hW : ρ < W) (hT : 0 < T) {g : Space ≃ᵃⁱ[ℝ] Space}
    {P Q H : Set Space} (cP : Convex ℝ P) (rP : P ⊆ closure (interior P)) (bP : Bornology.IsBounded P) (ne : P.Nonempty)
    (hQ : openPlate ν W T ρ ⊆ interior Q) (hQ' : ∀ x ∈ Q, ρ ≤ ν x) (hH : ∀ x : Space, x 2 ∈ Ioo 0 T → (x ∈ H ↔ ν x ≤ ρ))
    (h : SlidesThrough g T P Q H) : MovesThrough T P Q H := by
  have shadow := (G.slidesThrough_iff h0 hW hT cP rP bP ne hQ hQ' hH).1 h
  obtain ⟨low, high, above, below, clear, z, hz, -⟩ := h
  have le : low ≤ high := hz.1.trans hz.2
  let way : unitInterval → Space := fun t => EuclideanSpace.single 2 (high + t * (low - high))
  have e : ∀ t x, (g.trans (AffineIsometryEquiv.constVAdd ℝ Space (way t))) x = g x + way t := fun t x => add_comm (way t) (g x)
  have e2 : ∀ t x, (g x + way t) 2 = g x 2 + (high + t * (low - high)) := fun t x => by simp [way]
  refine ⟨fun t => g.trans (AffineIsometryEquiv.constVAdd ℝ Space (way t)), ?_, fun x hx => ?_, fun x hx => ?_, fun t => ?_, ?_⟩
  · simp only [e]
    have cw : Continuous way := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
      fin_cases i <;> simp <;> fun_prop)
    exact (g.continuous.comp continuous_snd).add (cw.comp continuous_fst)
  · rw [e, e2]; simpa using above x hx
  · rw [e, e2]; simpa using below x hx
  · have im : (g.trans (AffineIsometryEquiv.constVAdd ℝ Space (way t))) '' P = (fun x => g x + way t) '' P := image_congr fun x _ => e t x
    rw [im]
    exact clear _ ⟨by nlinarith [t.2.1, t.2.2], by nlinarith [t.2.1, t.2.2]⟩
  · rintro t ⟨x, hx, k⟩
    refine ⟨x, hx, k, (hH _ k).2 ?_⟩
    rw [e, G.scale (g x) _ 1 zero_le_one (by simp [way]) (by simp [way]), one_mul]
    exact shadow x hx

/-! ### The square peg -/

/-- Two edges of a cube and the plane square to `(p, q, s)`, where `s` is the largest of the three: some point of the plane over a corner of
the square with the side `2 * c` is in the cube. -/
theorem exists_level_aux {p q s c : ℝ} (c0 : 0 ≤ c) (hp : |p| ≤ |s|) (hq : |q| ≤ |s|) :
    ∃ x y z : ℝ, |x| ≤ c ∧ |y| ≤ c ∧ |z| ≤ c ∧ p * x + q * y + s * z = 0 ∧ 2 * c ^ 2 ≤ x ^ 2 + y ^ 2 + z ^ 2 := by
  rcases eq_or_ne s 0 with rfl | s0
  · rw [abs_zero] at hp hq
    refine ⟨c, c, 0, (abs_of_nonneg c0).le, (abs_of_nonneg c0).le, by simpa using c0, ?_, by linarith⟩
    rw [abs_nonpos_iff.1 hp, abs_nonpos_iff.1 hq]; ring
  -- The sign of the second edge is chosen so that the two do not add up.
  obtain ⟨σ, σ2, hσ⟩ : ∃ σ : ℝ, σ ^ 2 = 1 ∧ |p + q * σ| ≤ |s| := by
    have small : ∀ {u v : ℝ}, |u| ≤ |s| → |v| ≤ |s| → u * v ≤ 0 → |u + v| ≤ |s| := fun {u v} hu hv uv => by
      rcases abs_cases u with ⟨a, _⟩ | ⟨a, _⟩ <;> rcases abs_cases v with ⟨b, _⟩ | ⟨b, _⟩ <;> rw [a] at hu <;> rw [b] at hv <;>
        rw [abs_le] <;> constructor <;> nlinarith
    rcases le_total (p * q) 0 with k | k
    · exact ⟨1, by norm_num, by rw [mul_one]; exact small hp hq k⟩
    · exact ⟨-1, by norm_num, by rw [mul_neg_one]; exact small hp (by rwa [abs_neg]) (by linarith)⟩
  have aσ : |σ| = 1 := (sq_eq_sq₀ (abs_nonneg σ) zero_le_one).1 (by rw [sq_abs, σ2, one_pow])
  refine ⟨c, c * σ, -(c * (p + q * σ) / s), (abs_of_nonneg c0).le, by rw [abs_mul, aσ, mul_one, abs_of_nonneg c0], ?_,
    by field_simp; ring, ?_⟩
  · rw [abs_neg, abs_div, abs_mul, abs_of_nonneg c0, div_le_iff₀ (abs_pos.2 s0)]
    exact mul_le_mul_of_nonneg_left hσ c0
  · nlinarith [sq_nonneg (-(c * (p + q * σ) / s))]

/-- **Every plane through the centre of a cube holds two opposite points of the cube that are far apart.** The cube has the side `2 * c` and its centre
at the origin, and the plane is square to `β`. Each of the points `d` and `-d` is at least `√2 c` from the centre. -/
theorem exists_level {c : ℝ} (c0 : 0 ≤ c) (β : Space) :
    ∃ d : Space, (∀ i, |d i| ≤ c) ∧ ⟪β, d⟫ = 0 ∧ 2 * c ^ 2 ≤ ‖d‖ ^ 2 := by
  have pack : ∀ x y z : ℝ, |x| ≤ c → |y| ≤ c → |z| ≤ c → β 0 * x + β 1 * y + β 2 * z = 0 → 2 * c ^ 2 ≤ x ^ 2 + y ^ 2 + z ^ 2 →
      ∃ d : Space, (∀ i, |d i| ≤ c) ∧ ⟪β, d⟫ = 0 ∧ 2 * c ^ 2 ≤ ‖d‖ ^ 2 := fun x y z hx hy hz h k => by
    refine ⟨!₂[x, y, z], fun i => by fin_cases i <;> assumption, ?_, ?_⟩
    · rw [PiLp.inner_apply, Fin.sum_univ_three]
      simp
      linarith
    · rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simpa using k
  have largest : (|β 0| ≤ |β 2| ∧ |β 1| ≤ |β 2|) ∨ (|β 0| ≤ |β 1| ∧ |β 2| ≤ |β 1|) ∨ (|β 1| ≤ |β 0| ∧ |β 2| ≤ |β 0|) := by
    rcases le_total |β 0| |β 1| with h | h
    · exact (le_total |β 1| |β 2|).imp (fun k => ⟨h.trans k, k⟩) fun k => .inl ⟨h, k⟩
    · exact (le_total |β 0| |β 2|).imp (fun k => ⟨k, h.trans k⟩) fun k => .inr ⟨h, k⟩
  rcases largest with ⟨h, k⟩ | ⟨h, k⟩ | ⟨h, k⟩ <;> obtain ⟨x, y, z, hx, hy, hz, e, n⟩ := exists_level_aux c0 h k
  · exact pack x y z hx hy hz e n
  · exact pack x z y hx hz hy (by linarith) (by linarith)
  · exact pack z x y hz hx hy (by linarith) (by linarith)

theorem squarePegMotion_holds : squarePegMotion := by
  intro a L W T r fa fL fW fT fr a0 L0 T0 r0 rW
  have straight := squarePegStraight_holds a L W T r fa fL fW fT fr a0 L0 T0 r0 rW
  dsimp only at straight ⊢
  have rep := represents_block fit_zero fit_zero fit_zero fa fa fL (by rwa [val_zero]) (by rwa [val_zero]) (by rwa [val_zero])
  rw [val_zero] at rep
  rw [rep.regular_eq, regular_boredPlate fW fT fr T0 r0 rW, (represents_drill fT fr T0 r0).regular_eq] at straight ⊢
  have cP : Convex ℝ {x : Space | x 0 ∈ Icc 0 a.val ∧ x 1 ∈ Icc 0 a.val ∧ x 2 ∈ Icc 0 L.val} :=
    (convex_slab 0 _ _).inter ((convex_slab 1 _ _).inter (convex_slab 2 _ _))
  generalize hM : MovesThrough T.val _ _ _ = M
  have moves : a.val ^ 2 ≤ 2 * r.val ^ 2 ∨ a.val ^ 2 + L.val ^ 2 ≤ (2 * r.val) ^ 2 → M := fun h => by
    rw [← hM]
    obtain ⟨g, k⟩ := straight.2 h
    refine gauge_radial.movesThrough_of_slidesThrough r0 rW T0 cP rep.closure_interior.ge (isBounded_of_represents rep)
      ⟨0, ⟨le_rfl, a0.le⟩, ⟨le_rfl, a0.le⟩, ⟨le_rfl, L0.le⟩⟩ gauge_radial.openPlate_subset_interior (fun x hx => hx.2.2.2)
      (fun x hx => ?_) k
    rw [radial_le_iff r0.le]
    exact ⟨fun h => h.1, fun h => ⟨h, by linarith [hx.1], by linarith [hx.2]⟩⟩
  refine ⟨moves, fun aL => ⟨fun h => ?_, fun h => moves (.inl h)⟩⟩
  rw [← hM] at h
  obtain ⟨g, mid, inside⟩ := gauge_radial.exists_section_within rW T0 cP rep.closure_interior.ge gauge_radial.openPlate_subset_interior
    (by intro x hx _; exact (radial_le_iff r0.le).2 hx.1) h (m := !₂[a.val / 2, a.val / 2, L.val / 2])
    ⟨by simp; constructor <;> linarith, by simp; constructor <;> linarith, by simp; constructor <;> linarith⟩
  -- Two opposite points of the cube about the centre, at the height of the centre.
  obtain ⟨d, small, level, far⟩ := exists_level (c := a.val / 2) (by linarith) (g.linearIsometryEquiv.symm (EuclideanSpace.single 2 1))
  have d0 := abs_le.1 (small 0)
  have d1 := abs_le.1 (small 1)
  have d2 := abs_le.1 (small 2)
  have ends : ∀ σ : ℝ, σ = 1 ∨ σ = -1 → radial (g (!₂[a.val / 2, a.val / 2, L.val / 2] + σ • d)) ≤ r.val := fun σ hσ => by
    refine inside _ ?_ ?_
    · rcases hσ with rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> simp <;> constructor <;> linarith
    · have := sub_apply_eq_inner g (!₂[a.val / 2, a.val / 2, L.val / 2] + σ • d) !₂[a.val / 2, a.val / 2, L.val / 2] 2
      rw [add_sub_cancel_left, inner_smul_right, level, mul_zero, mid] at this
      linarith
  have k := ends 1 (.inl rfl)
  have k' := ends (-1) (.inr rfl)
  rw [radial_le_iff r0.le] at k k'
  have apart : ‖g (!₂[a.val / 2, a.val / 2, L.val / 2] + (1 : ℝ) • d) - g (!₂[a.val / 2, a.val / 2, L.val / 2] + (-1 : ℝ) • d)‖ ^ 2 = 4 * ‖d‖ ^ 2 := by
    rw [← dist_eq_norm, g.dist_map, dist_eq_norm, show !₂[a.val / 2, a.val / 2, L.val / 2] + (1 : ℝ) • d -
      (!₂[a.val / 2, a.val / 2, L.val / 2] + (-1 : ℝ) • d) = (2 : ℝ) • d by module, norm_smul, mul_pow]
    norm_num
  have flat := sub_apply_eq_inner g (!₂[a.val / 2, a.val / 2, L.val / 2] + (1 : ℝ) • d) (!₂[a.val / 2, a.val / 2, L.val / 2] + (-1 : ℝ) • d) 2
  rw [show !₂[a.val / 2, a.val / 2, L.val / 2] + (1 : ℝ) • d - (!₂[a.val / 2, a.val / 2, L.val / 2] + (-1 : ℝ) • d) = (2 : ℝ) • d by module,
    inner_smul_right, level, mul_zero] at flat
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at apart
  simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs] at apart
  rw [flat] at apart
  generalize g (!₂[a.val / 2, a.val / 2, L.val / 2] + (1 : ℝ) • d) = x at *
  generalize g (!₂[a.val / 2, a.val / 2, L.val / 2] + (-1 : ℝ) • d) = y at *
  nlinarith [sq_nonneg (x 0 + y 0), sq_nonneg (x 1 + y 1)]

/-! ### The round peg -/

theorem roundPegMotion_holds : roundPegMotion := by
  intro r L W T b fr fL fW fT fb r0 L0 T0 b0 bW
  have straight := roundPegStraight_holds r L W T b fr fL fW fT fb r0 L0 T0 b0 bW
  dsimp only at straight ⊢
  have rep := represents_upright fit_zero fL fr r0 (by rwa [val_zero])
  rw [val_zero] at rep
  rw [rep.regular_eq, regular_windowPlate fW fT fb T0 b0 bW, (represents_punch fT fb T0 b0).regular_eq] at straight ⊢
  have ne : {x : Space | x 0 ^ 2 + x 1 ^ 2 ≤ r.val ^ 2 ∧ x 2 ∈ Icc 0 L.val}.Nonempty :=
    ⟨0, by change (0 : ℝ) ^ 2 + 0 ^ 2 ≤ _; nlinarith [sq_nonneg r.val], ⟨le_rfl, L0.le⟩⟩
  generalize hM : MovesThrough T.val _ _ _ = M
  have moves : r.val ≤ b.val ∨ 2 * r.val + L.val ≤ 2 * √2 * b.val → M := fun h => by
    rw [← hM]
    obtain ⟨g, k⟩ := straight.2 h
    refine gauge_lateral.movesThrough_of_slidesThrough b0 bW T0 (convex_upright _ _) rep.closure_interior.ge (isBounded_of_represents rep) ne
      gauge_lateral.openPlate_subset_interior (fun x hx => hx.2.2.2) (fun x hx => ?_) k
    rw [lateral_le_iff]
    exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, by linarith [hx.1], by linarith [hx.2]⟩⟩
  refine ⟨moves, fun rL => ⟨fun h => ?_, fun h => moves (.inl h)⟩⟩
  rw [← hM] at h
  obtain ⟨g, mid, inside⟩ := gauge_lateral.exists_section_within bW T0 (convex_upright _ _) rep.closure_interior.ge
    gauge_lateral.openPlate_subset_interior (by intro x hx _; exact lateral_le_iff.2 ⟨hx.1, hx.2.1⟩) h (m := !₂[0, 0, L.val / 2])
    ⟨by simp; positivity, by simp; constructor <;> linarith⟩
  -- The ends of the diameter of the ball about the centre that lies along the first axis.
  obtain ⟨α, hα⟩ : ∃ α, α = g.linearIsometryEquiv.symm (EuclideanSpace.single 0 1) := ⟨_, rfl⟩
  have unit : ‖α‖ ^ 2 = 1 := by rw [hα, LinearIsometryEquiv.norm_map]; simp
  have level : ⟪g.linearIsometryEquiv.symm (EuclideanSpace.single 2 1), α⟫ = 0 := by
    rw [hα, LinearIsometryEquiv.inner_map_map]; simp [EuclideanSpace.inner_single_left]
  have along : ⟪g.linearIsometryEquiv.symm (EuclideanSpace.single 0 1), α⟫ = 1 := by rw [← hα, real_inner_self_eq_norm_sq, unit]
  have sum := unit
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at sum
  simp only [Real.norm_eq_abs, sq_abs] at sum
  have a2 := abs_le.1 (abs_le_of_sq_le_sq (show α 2 ^ 2 ≤ 1 ^ 2 by nlinarith [sq_nonneg (α 0), sq_nonneg (α 1)]) zero_le_one)
  have ends : ∀ σ : ℝ, σ ^ 2 = 1 → |g !₂[0, 0, L.val / 2] 0 + σ * r.val| ≤ b.val := fun σ hσ => by
    have diff := fun i => sub_apply_eq_inner g (!₂[0, 0, L.val / 2] + (σ * r.val) • α) !₂[0, 0, L.val / 2] i
    simp only [add_sub_cancel_left, inner_smul_right] at diff
    have first := diff 0
    have height := diff 2
    rw [along, mul_one] at first
    rw [level, mul_zero, mid] at height
    rw [← first, add_sub_cancel]
    refine (gauge_lateral.abs_zero_le _).trans (inside _ ⟨?_, ?_⟩ (by linarith))
    · have e : (σ * r.val * α 0) ^ 2 + (σ * r.val * α 1) ^ 2 = r.val ^ 2 - r.val ^ 2 * α 2 ^ 2 := by
        linear_combination r.val ^ 2 * (α 0 ^ 2 + α 1 ^ 2) * hσ + r.val ^ 2 * sum
      simp
      linarith [mul_nonneg (sq_nonneg r.val) (sq_nonneg (α 2))]
    · have s1 : σ = 1 ∨ σ = -1 := mul_self_eq_one_iff.1 (by rw [← sq, hσ])
      rcases s1 with rfl | rfl <;> simp <;> constructor <;> nlinarith
  have p := abs_le.1 (ends 1 (by norm_num))
  have q := abs_le.1 (ends (-1) (by norm_num))
  linarith

end LeanKernel.Assembly
