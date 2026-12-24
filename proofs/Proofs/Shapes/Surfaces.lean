import Mathlib.Analysis.Convex.Contractible
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Topology.Covering.FundamentalGroupCircle
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# The torus is no sphere

Mathlib has no definition called a torus in space. Here the closed torus is the product
`Circle × Circle`, which `Shapes.torusHomeomorph` compares with Mathlib's `UnitAddTorus (Fin 2)`,
and the solid torus is `closedBall (0 : ℂ) 1 × Circle`.

This file has what tells the torus from other spaces: it is not homeomorphic to the sphere, and it
has no point near which a continuous real function vanishes at that point alone and takes both signs
as near to it as one likes.

This file needs nothing of the kernel.

## Main definitions

* `Shapes.torusHomeomorph`: `Circle × Circle` is Mathlib's two-dimensional `UnitAddTorus`.

## Main statements

* `Shapes.not_simplyConnectedSpace_circle`: the circle is not simply connected.
* `Shapes.simplyConnectedSpace_snd`, `Shapes.contractibleSpace_snd`: a factor of a simply connected
  product, or of a contractible one, is one too.
* `Shapes.isEmpty_sphere_homeomorph_torus`: the sphere is no torus.
* `Shapes.no_pinch`: a torus has no pinch.

## Tags

torus, sphere, circle, simply connected, contractible, homeomorphism
-/

open Set Metric Topology Filter

namespace Shapes

/-- The product of two circles is Mathlib's torus of two dimensions. -/
noncomputable def torusHomeomorph : Circle × Circle ≃ₜ UnitAddTorus (Fin 2) :=
  ((AddCircle.homeomorphCircle one_ne_zero).symm.prodCongr
    (AddCircle.homeomorphCircle one_ne_zero).symm).trans Homeomorph.finTwoArrow.symm

/-! ### Factors of a product -/

section Factors

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [Nonempty X]

/-- A factor of a contractible product is contractible. -/
theorem contractibleSpace_snd [ContractibleSpace (X × Y)] : ContractibleSpace Y := by
  rw [contractible_iff_id_nullhomotopic]
  have x : X := Classical.arbitrary X
  exact ((id_nullhomotopic (X × Y)).comp_right ⟨Prod.snd, continuous_snd⟩).comp_left
    ⟨fun y => (x, y), by fun_prop⟩

/-- A factor of a simply connected product is simply connected. -/
theorem simplyConnectedSpace_snd [SimplyConnectedSpace (X × Y)] : SimplyConnectedSpace Y := by
  have x : X := Classical.arbitrary X
  have : PathConnectedSpace Y :=
    (Prod.snd_surjective (α := X) (β := Y)).pathConnectedSpace continuous_snd
  rw [simply_connected_iff_paths_homotopic']
  refine ⟨this, fun {a b} p q => ?_⟩
  let i : C(Y, X × Y) := ⟨fun y => (x, y), by fun_prop⟩
  have h := SimplyConnectedSpace.paths_homotopic (p.map i.continuous) (q.map i.continuous)
  exact h.map ⟨Prod.snd, continuous_snd⟩

end Factors

/-! ### The circle -/

/-- The circle is not simply connected: its fundamental group is that of the integers. -/
theorem not_simplyConnectedSpace_circle : ¬ SimplyConnectedSpace Circle := by
  intro hc
  have : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩
  have : SimplyConnectedSpace (AddCircle (1 : ℝ)) :=
    (AddCircle.homeomorphCircle one_ne_zero).toHomotopyEquiv.simplyConnectedSpace
  have := (AddCircle.windingNumberIso (p := 1) 0).symm.injective.subsingleton
  exact not_subsingleton (Multiplicative ℤ) this

theorem not_contractibleSpace_circle : ¬ ContractibleSpace Circle := fun _ =>
  not_simplyConnectedSpace_circle inferInstance

/-! ### The sphere -/

/-- **The sphere is no torus.** Without one point the sphere is contractible, and a torus without
one point still has a circle that cannot be shrunk. -/
theorem isEmpty_sphere_homeomorph_torus :
    IsEmpty (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ Circle × Circle) := by
  refine ⟨fun e => ?_⟩
  let S := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
  let v : S := ⟨EuclideanSpace.single 2 1, mem_sphere_zero_iff_norm.2 (by simp)⟩
  have hv : ‖(v : EuclideanSpace ℝ (Fin 3))‖ = 1 := mem_sphere_zero_iff_norm.1 v.2
  have c : ContractibleSpace ({v}ᶜ : Set S) := by
    have h := (stereographic hv).toHomeomorphSourceTarget
    rw [stereographic_source, stereographic_target] at h
    exact (h.trans (Homeomorph.Set.univ _)).contractibleSpace
  obtain ⟨a, ha⟩ : ∃ a : Circle, a ≠ (e v).1 := ⟨-(e v).1, Circle.neg_ne_self _⟩
  -- A circle of the torus that misses the point.
  let i : C(Circle, ({v}ᶜ : Set S)) := ⟨fun u => ⟨e.symm (a, u), fun h => ha (by
    have h : e.symm (a, u) = v := h
    rw [← h, e.apply_symm_apply])⟩,
    Continuous.subtype_mk (e.symm.continuous.comp (by fun_prop)) _⟩
  let p : C(({v}ᶜ : Set S), Circle) :=
    ⟨fun x => (e x).2, continuous_snd.comp (e.continuous.comp continuous_subtype_val)⟩
  have id_ : (p.comp (ContinuousMap.id _)).comp i = ContinuousMap.id Circle := by
    ext u
    change ((e (e.symm (a, u))).2 : ℂ) = u
    rw [e.apply_symm_apply]
  refine not_contractibleSpace_circle ?_
  rw [contractible_iff_id_nullhomotopic, ← id_]
  exact ((id_nullhomotopic _).comp_right p).comp_left i

/-! ### No pinch -/

/-- A disc of the plane without its centre is connected. -/
theorem isPreconnected_punctured (ε : ℝ) : IsPreconnected {z : ℂ | z ≠ 0 ∧ ‖z‖ < ε} := by
  have e : {z : ℂ | z ≠ 0 ∧ ‖z‖ < ε} =
      (fun q : ℝ × Circle => (q.1 : ℂ) * (q.2 : ℂ)) '' (Ioo 0 ε ×ˢ univ) := by
    ext z
    constructor
    · rintro ⟨h0, h1⟩
      have p := norm_pos_iff.2 h0
      refine ⟨(‖z‖, ⟨z / ‖z‖, ?_⟩), ⟨⟨p, h1⟩, mem_univ _⟩, ?_⟩
      · change _ ∈ sphere (0 : ℂ) 1
        simp [h0]
      · change (‖z‖ : ℂ) * (z / ‖z‖) = z
        have : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 p.ne'
        field_simp
    · rintro ⟨⟨s, u⟩, ⟨⟨h0, h1⟩, -⟩, rfl⟩
      exact ⟨mul_ne_zero (Complex.ofReal_ne_zero.2 h0.ne') u.coe_ne_zero,
        by simpa [abs_of_pos h0] using h1⟩
  rw [e]
  have : PreconnectedSpace Circle := by
    have c : IsPreconnected (range Circle.exp) := isPreconnected_range Circle.exp.continuous
    rw [Circle.exp_surjective.range_eq] at c
    exact ⟨c⟩
  refine (isPreconnected_Ioo.prod isPreconnected_univ).image _ (Continuous.continuousOn ?_)
  exact (Complex.continuous_ofReal.comp continuous_fst).mul
    ((continuous_induced_dom : Continuous ((↑) : Circle → ℂ)).comp continuous_snd)

/-- **A torus has no pinch.** A continuous real function on it that, in a neighbourhood of a point,
is zero at that point alone does not take both signs as near to the point as one likes. -/
theorem no_pinch {X : Type*} [TopologicalSpace X] (e : X ≃ₜ Circle × Circle) {O : X} {f : X → ℝ}
    (cf : Continuous f) {V : Set X} (hV : V ∈ 𝓝 O) (hf : ∀ x ∈ V, f x = 0 → x = O) (f0 : f O = 0)
    (above : O ∈ closure {x | 0 < f x}) (below : O ∈ closure {x | f x < 0}) : False := by
  -- Coordinates on the torus about the point.
  obtain ⟨ψ, hψ⟩ : ∃ ψ : ℂ → Circle × Circle,
      ψ = fun z => ((e O).1 * Circle.exp z.re, (e O).2 * Circle.exp z.im) := ⟨_, rfl⟩
  have ψ0 : ψ 0 = e O := by simp [hψ]
  have cψ : Continuous ψ := hψ ▸
    (continuous_const.mul (Circle.exp.continuous.comp Complex.continuous_re)).prodMk
      (continuous_const.mul (Circle.exp.continuous.comp Complex.continuous_im))
  have oexp : IsOpenMap Circle.exp := isLocalHomeomorph_circleExp.isOpenMap
  have oψ : IsOpenMap ψ := by
    have := (((isOpenMap_mul_left (e O).1).comp oexp).prodMap
      ((isOpenMap_mul_left (e O).2).comp oexp)).comp Complex.equivRealProdCLM.toHomeomorph.isOpenMap
    rw [hψ]
    exact this
  obtain ⟨g, hg⟩ : ∃ g : ℂ → X, g = fun z => e.symm (ψ z) := ⟨_, rfl⟩
  have cg : Continuous g := hg ▸ e.symm.continuous.comp cψ
  have g0 : g 0 = O := by simp only [hg, ψ0, e.symm_apply_apply]
  have og : IsOpenMap g := hg ▸ e.symm.isOpenMap.comp oψ
  obtain ⟨ε, ε0, hε⟩ : ∃ ε > 0, ∀ z : ℂ, ‖z‖ < ε → g z ∈ V := by
    obtain ⟨ε, h1, h2⟩ := Metric.eventually_nhds_iff.1
      (cg.continuousAt.eventually (by rw [g0]; exact hV) : ∀ᶠ z in 𝓝 (0 : ℂ), g z ∈ V)
    exact ⟨ε, h1, fun z hz => h2 (by simpa using hz)⟩
  obtain ⟨δ, δ0, δε, δπ⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ ε ∧ δ ≤ Real.pi :=
    ⟨min ε Real.pi, lt_min ε0 Real.pi_pos, min_le_left _ _, min_le_right _ _⟩
  have one : ∀ t : ℝ, |t| < Real.pi → ∀ u : Circle, u * Circle.exp t = u → t = 0 := by
    intro t ht u hu
    obtain ⟨n, hn⟩ := Circle.exp_eq_one.1 (mul_eq_left.1 hu)
    have hp := Real.pi_pos
    rw [hn, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)] at ht
    have : |(n : ℝ)| < 1 := by nlinarith
    have : n = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast this)
    simp [hn, this]
  have inj : ∀ z : ℂ, ‖z‖ < δ → g z = O → z = 0 := by
    intro z hz hO
    have h : ψ z = e O := by rw [← hO, hg]; simp
    rw [hψ] at h
    have hπ := hz.trans_le δπ
    apply Complex.ext
    · exact one _ ((Complex.abs_re_le_norm z).trans_lt hπ) _ (congrArg Prod.fst h)
    · exact one _ ((Complex.abs_im_le_norm z).trans_lt hπ) _ (congrArg Prod.snd h)
  have nb : g '' ball 0 δ ∈ 𝓝 O := (og _ isOpen_ball).mem_nhds ⟨0, mem_ball_self δ0, g0⟩
  -- Off the centre the function is not zero, so there it has one sign.
  have pick : ∀ S : Set X, O ∉ S → O ∈ closure S → ∃ z ∈ {z : ℂ | z ≠ 0 ∧ ‖z‖ < δ}, g z ∈ S := by
    intro S hS hO
    obtain ⟨_, ⟨z, hz, rfl⟩, h⟩ := mem_closure_iff_nhds.1 hO _ nb
    exact ⟨z, ⟨fun z0 => hS (by rwa [z0, g0] at h), mem_ball_zero_iff.1 hz⟩, h⟩
  obtain ⟨a, ha, a1⟩ := pick _ (by simp [f0]) above
  obtain ⟨b, hb, b1⟩ := pick _ (by simp [f0]) below
  obtain ⟨z, hz, h⟩ := (isPreconnected_punctured δ).intermediate_value hb ha
    (cf.comp cg).continuousOn (show (0 : ℝ) ∈ Icc _ _ from ⟨le_of_lt b1, le_of_lt a1⟩)
  exact hz.1 (inj z hz.2 (hf _ (hε z (hz.2.trans_le δε)) h))

end Shapes
