import Proofs.Cases
import Proofs.EdgesRight
import Proofs.Extent
import Proofs.Features
import Proofs.Kinds
import Proofs.Primitives
import Proofs.RegularClosed
import Proofs.RegularPrimitives
import Proofs.Refusals
import Proofs.Reported
import Proofs.Slant
import Proofs.Solved
import Proofs.WellFormed

/-!
# A convex solid shrunk

In this file we prove `Spec.shrunkConvex`: for an intersection of half-spaces, balls and cylinders, `Solid.shrunk` gives
the points at least `t` from the outside of the solid. The kernel moves each surface inward by `t` and reads no
boundary, so nothing is assumed about the boundary that it builds.

A ball of radius `t` lies in an intersection when it lies in each of the sets, so it is enough to know which balls lie
in a half-space, in a ball and in a cylinder. The last two are the points `y` with `‖P (y - c)‖ ≤ R` for a projection
`P`, the identity for a ball and the projection along the axis for a cylinder.

## Main statements

* `LeanKernel.Spec.shrunkConvex_holds`: `Spec.shrunkConvex` is true.
* `LeanKernel.Spec.regular_shrunk_block`: a block shrunk is the block between the corners moved inward.
* `LeanKernel.Spec.exists_shrunk_block`: the block of 3 by 4 by 5 shrunk by 1 has volume 6.

## What is not covered

A recipe with a union or a difference in it, or a surface other than a plane, a ball or a cylinder; the outside of a
ball or a cylinder; and a ball or a cylinder of radius at most `t`, for which `Solid.shrunk` reads the boundary.

## Tags

offset, erosion, convex solid
-/

open Metric Set

namespace LeanKernel

section Erosion

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {x : E} {t : ℝ}

/-- A ball lies in a half-space when its centre is its radius away from the plane. -/
theorem closedBall_subset_halfSpace {v : E} (hv : v ≠ 0) (ht : 0 ≤ t) {d : ℝ} :
    closedBall x t ⊆ {y | inner ℝ v y ≤ d} ↔ inner ℝ v x + t * ‖v‖ ≤ d := by
  have v0 : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
  constructor
  · intro h
    have m : x + (t / ‖v‖) • v ∈ closedBall x t := by
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_div, abs_norm,
        abs_of_nonneg ht, div_mul_cancel₀ _ v0]
    have := h m
    rw [mem_ofPred_eq, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq] at this
    convert this using 2
    field_simp
  · intro h y hy
    rw [mem_closedBall, dist_eq_norm] at hy
    have e : inner ℝ v y = inner ℝ v x + inner ℝ v (y - x) := by rw [← inner_add_right, add_sub_cancel]
    have := real_inner_le_norm v (y - x)
    have := mul_le_mul_of_nonneg_left hy (norm_nonneg v)
    rw [mem_ofPred_eq, e]
    linarith

/-- Let `P` be linear, with `P (P y) = P y` and `‖P y‖ ≤ ‖y‖`. A ball of radius `t` lies in the points `y` with
`‖P (y - c)‖ ≤ R`, for `R` above `t`, when its centre has `‖P (x - c)‖ + t ≤ R`. -/
theorem closedBall_subset_tube (P : E →ₗ[ℝ] E) (idem : ∀ y, P (P y) = P y) (le : ∀ y, ‖P y‖ ≤ ‖y‖) {c : E} {R : ℝ}
    (ht : 0 ≤ t) (hR : t < R) : closedBall x t ⊆ {y | ‖P (y - c)‖ ≤ R} ↔ ‖P (x - c)‖ + t ≤ R := by
  constructor
  · intro h
    set w := P (x - c) with hw
    rcases eq_or_ne w 0 with w0 | w0
    · rw [w0, norm_zero, zero_add]; exact hR.le
    have n0 : 0 < ‖w‖ := norm_pos_iff.2 w0
    have m : x + (t / ‖w‖) • w ∈ closedBall x t := by
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_div, abs_norm,
        abs_of_nonneg ht, div_mul_cancel₀ _ n0.ne']
    have := h m
    have e : P (x + (t / ‖w‖) • w - c) = (1 + t / ‖w‖) • w := by
      rw [add_sub_right_comm, map_add, map_smul, ← hw, hw, idem, ← hw, add_smul, one_smul]
    rw [mem_ofPred_eq, e, norm_smul, Real.norm_of_nonneg (by positivity)] at this
    convert this using 1
    field_simp
  · intro h y hy
    rw [mem_closedBall, dist_eq_norm] at hy
    have e : P (y - c) = P (x - c) + P (y - x) := by rw [← map_add]; congr 1; abel
    rw [mem_ofPred_eq, e]
    linarith [norm_add_le (P (x - c)) (P (y - x)), le (y - x)]

/-- What is left of `y` without its part along `a`. -/
noncomputable def offAxis (a : E) : E →ₗ[ℝ] E :=
  LinearMap.id - (innerSL ℝ a).toLinearMap.smulRight ((‖a‖ ^ 2)⁻¹ • a)

theorem offAxis_apply (a y : E) : offAxis a y = y - (inner ℝ a y / ‖a‖ ^ 2) • a := by
  simp [offAxis, smul_smul, div_eq_mul_inv]

theorem inner_offAxis {a : E} (ha : a ≠ 0) (y : E) : inner ℝ a (offAxis a y) = 0 := by
  have a0 : ‖a‖ ≠ 0 := norm_ne_zero_iff.2 ha
  rw [offAxis_apply, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
  field_simp
  ring

theorem norm_offAxis_sq {a : E} (ha : a ≠ 0) (y : E) :
    ‖offAxis a y‖ ^ 2 = ‖y‖ ^ 2 - inner ℝ a y ^ 2 / ‖a‖ ^ 2 := by
  have a0 : ‖a‖ ≠ 0 := norm_ne_zero_iff.2 ha
  have h := inner_offAxis ha y
  rw [offAxis_apply] at h ⊢
  rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_smul_left, h, mul_zero, sub_zero, inner_sub_right,
    inner_smul_right, real_inner_self_eq_norm_sq, real_inner_comm a y]
  ring

theorem offAxis_offAxis {a : E} (ha : a ≠ 0) (y : E) : offAxis a (offAxis a y) = offAxis a y := by
  rw [offAxis_apply a (offAxis a y), inner_offAxis ha, zero_div, zero_smul, sub_zero]

theorem norm_offAxis_le {a : E} (ha : a ≠ 0) (y : E) : ‖offAxis a y‖ ≤ ‖y‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_offAxis_sq ha]
  have : 0 ≤ inner ℝ a y ^ 2 / ‖a‖ ^ 2 := by positivity
  linarith

end Erosion

namespace Surf

/-- The points inside a plane or on it. -/
theorem mem_points_plane {n : P3} {d : Surd} {x : Space} : x ∈ (plane n d).points ↔ inner ℝ n.toSpace x ≤ d.val := by
  rw [Surf.points, mem_ofPred_eq, plane_side, inner_toSpace, sign_nonpos_iff, sub_nonpos]

/-- The points inside a sphere or on it. -/
theorem mem_points_sphere {c : P3} {r2 : Surd} {x : Space} :
    x ∈ (sphere c r2).points ↔ ‖x - c.toSpace‖ ^ 2 ≤ r2.val := by
  rw [Surf.points, mem_ofPred_eq, sideAt_sphere, sign_nonpos_iff, sub_nonpos]

/-- The points inside a cylinder or on it. -/
theorem mem_points_cyl {c a : P3} {r2 : Surd} (hf : a.Fit) (ha : a.toSpace ≠ 0) {x : Space} :
    x ∈ (cyl c a r2).points ↔ ‖offAxis a.toSpace (x - c.toSpace)‖ ^ 2 ≤ r2.val := by
  have sub : coords x - c.real = coords (x - c.toSpace) := by
    refine V3.ext' ?_ ?_ ?_ <;> rfl
  have aa : a.real.dot a.real = ‖a.toSpace‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_toSpace]; rfl
  rw [Surf.points, mem_ofPred_eq, Spec.sideAt_cyl_nonpos, poly_cyl hf, norm_offAxis_sq ha, norm_sub_toSpace_sq,
    inner_toSpace, ← sub, ← aa]
  rw [show ∀ h A : ℝ, 1 / A * (h * h) = h ^ 2 / A from fun h A => by ring, sub_nonpos]
  exact Iff.rfl

/-- The length of a vector, as the kernel finds it. -/
theorem norm_of_rootOf {what : String} {n : P3} {r : Surd} (hn : n.Fit) (h : rootOf what (n.dot n) = .ok r) :
    r.Fit ∧ r.val = ‖n.toSpace‖ := by
  obtain ⟨rf, rv⟩ := rootOf_spec (fit_dot hn hn) h
  refine ⟨rf, ?_⟩
  rw [rv, real_dot hn hn, ← Real.sqrt_sq (norm_nonneg n.toSpace), ← real_inner_self_eq_norm_sq, inner_toSpace]
  rfl

/-- A plane moved inward by `t` has inside it the centres of the balls of radius `t` inside the plane. -/
theorem out_plane {n : P3} {d t : Surd} {o : Option Surf} (hf : (plane n d).Fit) (hn : n.toSpace ≠ 0) (ht : t.Fit)
    (t0 : 0 ≤ t.val) (h : Solid.Surf.out (.plane n d) (-t) = .ok o) :
    ∃ g, o = some g ∧ g.points = Spec.deep t.val (plane n d).points := by
  simp only [Solid.Surf.out] at h
  obtain ⟨r, hr, h⟩ := bind_ok h
  obtain ⟨rf, rv⟩ := norm_of_rootOf hf.1 hr
  cases h
  refine ⟨_, rfl, ?_⟩
  ext x
  have e : (plane n d).points = {y | inner ℝ n.toSpace y ≤ d.val} := ext fun _ => mem_points_plane
  rw [mem_points_plane, Spec.deep, mem_ofPred_eq, e, closedBall_subset_halfSpace hn t0, Surd.val_add,
    Surd.val_mul (Surd.neg_fit ht).1.real rf.real, Surd.val_neg, rv]
  constructor <;> intro h <;> linarith

/-- The radius of a ball or a cylinder that is moved inward by less than its radius. -/
theorem radius_in {what : String} {r2 t q : Surd} (hr : r2.Fit) (ht : t.Fit) (thin : t.val ^ 2 < r2.val)
    (h : rootOf what r2 = .ok q) : ¬ (q + -t).sign ≤ 0 ∧ t.val < √r2.val ∧
      ((q + -t) * (q + -t)).val = (√r2.val - t.val) ^ 2 := by
  obtain ⟨qf, qv⟩ := rootOf_spec hr h
  have l : t.val < √r2.val := Real.lt_sqrt_of_sq_lt thin
  have f : (q + -t).Fit := (Surd.add_fit qf (Surd.neg_fit ht).1).1
  have v : (q + -t).val = √r2.val - t.val := by rw [Surd.val_add, Surd.val_neg, qv, sub_eq_add_neg]
  refine ⟨?_, l, by rw [Surd.val_mul f.real f.real, v, sq]⟩
  rw [Surd.sign_nonpos_iff f, v]
  linarith

/-- A sphere moved inward by `t` has inside it the centres of the balls of radius `t` inside the sphere. -/
theorem out_sphere {c : P3} {r2 t : Surd} {o : Option Surf} (hf : (sphere c r2).Fit) (ht : t.Fit) (t0 : 0 ≤ t.val)
    (thin : t.val ^ 2 < r2.val) (h : Solid.Surf.out (.sphere c r2) (-t) = .ok o) :
    ∃ g, o = some g ∧ g.points = Spec.deep t.val (sphere c r2).points := by
  simp only [Solid.Surf.out] at h
  obtain ⟨q, hq, h⟩ := bind_ok h
  obtain ⟨n, l, v⟩ := radius_in hf.2 ht thin hq
  rw [ite_eq_right n] at h
  cases h
  refine ⟨_, rfl, ?_⟩
  ext x
  have e : (sphere c r2).points = {y | ‖LinearMap.id (R := ℝ) (y - c.toSpace)‖ ≤ √r2.val} := ext fun y => by
    rw [mem_points_sphere, mem_ofPred_eq, LinearMap.id_apply, Real.le_sqrt (norm_nonneg _)
      ((sq_nonneg _).trans thin.le)]
  rw [mem_points_sphere, Spec.deep, mem_ofPred_eq, e, closedBall_subset_tube _ (fun _ => rfl) (fun _ => le_rfl) t0 l, v,
    sq_le_sq₀ (norm_nonneg _) (by linarith), LinearMap.id_apply, le_sub_iff_add_le]

/-- A cylinder moved inward by `t` has inside it the centres of the balls of radius `t` inside the cylinder. -/
theorem out_cyl {c a : P3} {r2 t : Surd} {o : Option Surf} (hf : (cyl c a r2).Fit) (ha : a.toSpace ≠ 0) (ht : t.Fit)
    (t0 : 0 ≤ t.val) (thin : t.val ^ 2 < r2.val) (h : Solid.Surf.out (.cyl c a r2) (-t) = .ok o) :
    ∃ g, o = some g ∧ g.points = Spec.deep t.val (cyl c a r2).points := by
  simp only [Solid.Surf.out] at h
  obtain ⟨q, hq, h⟩ := bind_ok h
  obtain ⟨n, l, v⟩ := radius_in hf.2.2 ht thin hq
  rw [ite_eq_right n] at h
  cases h
  refine ⟨_, rfl, ?_⟩
  ext x
  have e : (cyl c a r2).points = {y | ‖offAxis a.toSpace (y - c.toSpace)‖ ≤ √r2.val} := ext fun y => by
    rw [mem_points_cyl hf.2.1 ha, mem_ofPred_eq, Real.le_sqrt (norm_nonneg _) ((sq_nonneg _).trans thin.le)]
  rw [mem_points_cyl hf.2.1 ha, Spec.deep, mem_ofPred_eq, e, closedBall_subset_tube _ (offAxis_offAxis ha)
    (norm_offAxis_le ha) t0 l, v, sq_le_sq₀ (norm_nonneg _) (by linarith), le_sub_iff_add_le]

end Surf

namespace Solid

/-- A side of a part as a surface that the part is inside of: the outside of a plane is the inside of the plane turned
round. -/
def turnedIn : Surf × Bool → Surf
  | (.plane n d, true) => .plane (-n) (-d)
  | (f, _) => f

/-- The points of a convex recipe with the planes of which it takes the outside. -/
def closedUp : Solid → Set Space
  | .prim sides _ => {x | ∀ f ∈ sides, x ∈ (turnedIn f).points}
  | .inter a b => a.closedUp ∩ b.closedUp
  | .note _ s => s.closedUp
  | _ => ∅

theorem mem_turned {n : P3} {d : Surd} {x : Space} :
    x ∈ (turnedIn (.plane n d, true)).points ↔ d.val ≤ inner ℝ n.toSpace x := by
  have e : (-n).toSpace = -n.toSpace := by ext i; fin_cases i <;> exact Surd.val_neg _
  rw [turnedIn, Surf.mem_points_plane, e, inner_neg_left, Surd.val_neg, neg_le_neg_iff]

theorem points_subset_closedUp : ∀ {s : Solid}, Spec.ConvexRecipe s → s.points ⊆ s.closedUp
  | .prim sides _, hc, x, hx => fun f hf => by
    have k := hx f hf
    rcases hc f hf with ⟨n, d, e⟩ | ⟨e, -⟩
    · obtain ⟨g, b⟩ := f
      obtain rfl : g = .plane n d := e
      cases b
      · exact k
      · rw [mem_turned]
        simp only [ite_true, Surf.mem_points_plane, not_le] at k
        exact k.le
    · obtain ⟨g, b⟩ := f
      obtain rfl : b = false := e
      cases g <;> simpa [turnedIn] using k
  | .inter _ _, hc, _, hx => ⟨points_subset_closedUp hc.1 hx.1, points_subset_closedUp hc.2 hx.2⟩
  | .note _ s, hc, _, hx => points_subset_closedUp (s := s) hc hx

theorem interior_closedUp_subset : ∀ {s : Solid}, Spec.ConvexRecipe s → s.Proper → interior s.closedUp ⊆ s.points
  | .prim sides _, hc, hp, x, hx => fun f hf => by
    have k := interior_subset hx f hf
    rcases hc f hf with ⟨n, d, e⟩ | ⟨e, -⟩
    · obtain ⟨g, b⟩ := f
      obtain rfl : g = .plane n d := e
      cases b
      · exact k
      · have n0 : n.toSpace ≠ 0 := hp _ (List.mem_map_of_mem hf)
        obtain ⟨ε, ε0, he⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (mem_interior_iff_mem_nhds.1 hx)
        have s : closedBall x ε ⊆ {y | inner ℝ (-n.toSpace) y ≤ -d.val} := fun y hy => by
          have := mem_turned.1 (he hy _ hf)
          rw [mem_ofPred_eq, inner_neg_left]
          linarith
        have := (closedBall_subset_halfSpace (neg_ne_zero.2 n0) ε0.le).1 s
        rw [inner_neg_left, norm_neg] at this
        have := mul_pos ε0 (norm_pos_iff.2 n0)
        simp only [ite_true, Surf.mem_points_plane, not_le]
        linarith
    · obtain ⟨g, b⟩ := f
      obtain rfl : b = false := e
      cases g <;> simpa [turnedIn] using k
  | .inter a b, hc, hp, x, hx => by
    rw [closedUp, interior_inter] at hx
    exact ⟨interior_closedUp_subset hc.1 (fun f hf => hp f (List.mem_append_left _ hf)) hx.1,
      interior_closedUp_subset hc.2 (fun f hf => hp f (List.mem_append_right _ hf)) hx.2⟩
  | .note _ s, hc, hp, _, hx => interior_closedUp_subset (s := s) hc hp hx

/-- The planes that are left out do not change the regularized point set. -/
theorem regular_eq_reg_closedUp {s : Solid} (hc : Spec.ConvexRecipe s) (hp : s.Proper) :
    s.regular = Spec.reg s.closedUp :=
  congrArg closure ((interior_mono (points_subset_closedUp hc)).antisymm
    (interior_maximal (interior_closedUp_subset hc hp) isOpen_interior))

theorem isClosed_closedUp : ∀ {s : Solid}, Spec.ConvexRecipe s → s.Fit → s.Proper → IsClosed s.closedUp
  | .prim sides _, hc, hs, hp => by
    rw [closedUp, show {x : Space | ∀ f ∈ sides, x ∈ (turnedIn f).points} = ⋂ f ∈ sides, (turnedIn f).points by
      ext; simp]
    refine isClosed_iInter fun f => isClosed_iInter fun hf => ?_
    obtain ⟨g, b⟩ := f
    have gf : g.Fit := hs _ hf
    have gp : g.Proper := hp _ (List.mem_map_of_mem hf)
    rcases hc _ hf with ⟨n, d, e⟩ | ⟨e, ⟨c, r2, e'⟩ | ⟨c, a, r2, e'⟩⟩
    · obtain rfl : g = .plane n d := e
      cases b
      · rw [show (turnedIn (.plane n d, false)).points = {x | inner ℝ n.toSpace x ≤ d.val} from
          ext fun _ => Surf.mem_points_plane]
        exact isClosed_le (by fun_prop) continuous_const
      · rw [show (turnedIn (.plane n d, true)).points = {x | d.val ≤ inner ℝ n.toSpace x} from ext fun _ => mem_turned]
        exact isClosed_le continuous_const (by fun_prop)
    · obtain rfl : g = .sphere c r2 := e'
      rw [turnedIn, show (Surf.sphere c r2).points = {x | ‖x - c.toSpace‖ ^ 2 ≤ r2.val} from
        ext fun _ => Surf.mem_points_sphere]
      · exact isClosed_le (by fun_prop) continuous_const
      · rintro _ _ ⟨⟩
    · obtain rfl : g = .cyl c a r2 := e'
      rw [turnedIn, show (Surf.cyl c a r2).points = {x | ‖offAxis a.toSpace (x - c.toSpace)‖ ^ 2 ≤ r2.val} from
        ext fun _ => Surf.mem_points_cyl gf.2.1 gp.1]
      · refine isClosed_le ?_ continuous_const
        simp only [offAxis_apply]
        fun_prop
      · rintro _ _ ⟨⟩
  | .inter _ _, hc, hs, hp =>
    (isClosed_closedUp hc.1 hs.1 fun f hf => hp f (List.mem_append_left _ hf)).inter
      (isClosed_closedUp hc.2 hs.2 fun f hf => hp f (List.mem_append_right _ hf))
  | .note _ s, hc, hs, hp => isClosed_closedUp (s := s) hc hs hp

/-- Balls that lie in a closed set lie in the closure of its interior. -/
theorem deep_reg {A : Set Space} (hA : IsClosed A) {t : ℝ} (ht : 0 < t) : Spec.deep t (Spec.reg A) = Spec.deep t A := by
  refine Subset.antisymm (fun x hx => Subset.trans hx (closure_minimal interior_subset hA)) fun x hx => ?_
  change closedBall x t ⊆ closure (interior A)
  rw [← closure_ball x ht.ne']
  exact closure_mono (interior_maximal (ball_subset_closedBall.trans hx) isOpen_ball)

/-- Sides each of which goes to a surface with the points `S f`, together, have the points in every `S f`. -/
theorem sides_moved {F : Surf × Bool → Res (Option (Surf × Bool))} {S : Surf × Bool → Set Space} :
    ∀ {sides : List (Surf × Bool)} {l : List (Option (Surf × Bool))}, List.Forall₂ (fun f g => F f = .ok g) sides l →
    (∀ f ∈ sides, ∀ g, F f = .ok g → ∃ k, g = some (k, false) ∧ k.points = S f) →
    l.all (·.isSome) = true ∧ ∀ x : Space,
      (∀ g ∈ l.filterMap id, if g.2 then x ∉ g.1.points else x ∈ g.1.points) ↔ ∀ f ∈ sides, x ∈ S f
  | _, _, .nil, _ => by simp
  | f :: _, g :: _, .cons hg R, key => by
    obtain ⟨k, rfl, hk⟩ := key f List.mem_cons_self g hg
    obtain ⟨i1, i2⟩ := sides_moved R fun f hf => key f (List.mem_cons_of_mem _ hf)
    refine ⟨by simpa using i1, fun x => ?_⟩
    rw [show (some (k, false) :: _).filterMap id = (k, false) :: _ from rfl, List.forall_mem_cons,
      List.forall_mem_cons, i2 x]
    simp only [hk, Bool.false_eq_true, ite_false]

/-- Each surface of a convex recipe is moved inward by `t`, and the result is the centres of the balls of radius `t` in
the recipe. -/
theorem points_each {t : Surd} (ht : t.Fit) (t0 : 0 ≤ t.val) : ∀ {s : Solid} {o : Option Solid}, Spec.ConvexRecipe s →
    s.Fit → s.Proper → (∀ c r2, .sphere c r2 ∈ s.surfsOf → t.val ^ 2 < r2.val) →
    (∀ c a r2, .cyl c a r2 ∈ s.surfsOf → t.val ^ 2 < r2.val) → shrunk.each t s = .ok o →
    ∃ u, o = some u ∧ u.points = Spec.deep t.val s.closedUp
  | .prim sides box, o, hc, hs, hp, h1, h2, h => by
    simp only [shrunk.each] at h
    obtain ⟨l, hl, h⟩ := bind_ok h
    have R := mapM_ok hl
    have key : ∀ f ∈ sides, ∀ g, (match f with
        | (s, flip) => match s with
          | .plane n d => do
            return (← Solid.Surf.out (if flip then .plane (-n) (-d) else s) (-t)).map (·, false)
          | .sphere .. | .cyl .. | .quad .. | .husk .. | .tube .. =>
            do return (← Solid.Surf.out s (if flip then t else -t)).map (·, flip)
          | .cone .. => if flip then return none else do return (← Solid.Surf.out s (-t)).map (·, false)
          | _ => return none : Res (Option (Surf × Bool))) = .ok g →
        ∃ k, g = some (k, false) ∧ k.points = Spec.deep t.val (turnedIn f).points := by
      rintro ⟨f, b⟩ hf g hg
      have gf : f.Fit := hs _ hf
      have gp : f.Proper := hp _ (List.mem_map_of_mem hf)
      have m : f ∈ (Solid.prim sides box).surfsOf := List.mem_map_of_mem hf
      rcases hc _ hf with ⟨n, d, e⟩ | ⟨e, ⟨c, r2, e'⟩ | ⟨c, a, r2, e'⟩⟩
      · obtain rfl : f = .plane n d := e
        have n0 : n.toSpace ≠ 0 := gp
        obtain ⟨w, hw, hg⟩ := bind_ok hg
        cases b
        · obtain ⟨k, rfl, hk⟩ := Surf.out_plane gf n0 ht t0 hw
          cases hg
          exact ⟨k, rfl, hk⟩
        · have e : (-n).toSpace ≠ 0 := by
            have : (-n).toSpace = -n.toSpace := by ext i; fin_cases i <;> exact Surd.val_neg _
            rw [this]; exact neg_ne_zero.2 n0
          obtain ⟨k, rfl, hk⟩ := Surf.out_plane ⟨fit_neg3 gf.1, (Surd.neg_fit gf.2).1⟩ e ht t0 hw
          cases hg
          exact ⟨k, rfl, hk⟩
      · obtain rfl : b = false := e
        obtain rfl : f = .sphere c r2 := e'
        obtain ⟨w, hw, hg⟩ := bind_ok hg
        obtain ⟨k, rfl, hk⟩ := Surf.out_sphere gf ht t0 (h1 _ _ m) hw
        cases hg
        exact ⟨k, rfl, hk⟩
      · obtain rfl : b = false := e
        obtain rfl : f = .cyl c a r2 := e'
        obtain ⟨w, hw, hg⟩ := bind_ok hg
        obtain ⟨k, rfl, hk⟩ := Surf.out_cyl gf gp.1 ht t0 (h2 _ _ _ m) hw
        cases hg
        exact ⟨k, rfl, hk⟩
    have sum := sides_moved R key
    rw [ite_eq_left sum.1] at h
    cases h
    refine ⟨_, rfl, ?_⟩
    ext x
    refine (sum.2 x).trans ?_
    simp only [Spec.deep, mem_ofPred_eq, closedUp, subset_def]
    exact ⟨fun h y hy f hf => h f hf y hy, fun h f hf y hy => h y hy f hf⟩
  | .inter a b, o, hc, hs, hp, h1, h2, h => by
    simp only [shrunk.each] at h
    obtain ⟨u, hu, h⟩ := bind_ok h
    obtain ⟨v, hv, h⟩ := bind_ok h
    obtain ⟨u, rfl, eu⟩ := points_each ht t0 hc.1 hs.1 (fun f hf => hp f (List.mem_append_left _ hf))
      (fun c r2 m => h1 c r2 (List.mem_append_left _ m)) (fun c a r2 m => h2 c a r2 (List.mem_append_left _ m)) hu
    obtain ⟨v, rfl, ev⟩ := points_each ht t0 hc.2 hs.2 (fun f hf => hp f (List.mem_append_right _ hf))
      (fun c r2 m => h1 c r2 (List.mem_append_right _ m)) (fun c a r2 m => h2 c a r2 (List.mem_append_right _ m)) hv
    cases h
    refine ⟨_, rfl, ?_⟩
    change u.points ∩ v.points = _
    rw [eu, ev]
    exact ext fun x => subset_inter_iff.symm
  | .note n s, o, hc, hs, hp, h1, h2, h => by
    simp only [shrunk.each] at h
    obtain ⟨u, hu, h⟩ := bind_ok h
    obtain ⟨u, rfl, eu⟩ := points_each (s := s) ht t0 hc hs hp h1 h2 hu
    cases h
    exact ⟨_, rfl, eu⟩

end Solid

/-- A convex solid shrunk is its points at least `t` from its outside. -/
theorem Spec.shrunkConvex_holds : Spec.shrunkConvex := fun s u t hc hs hp ht t0 h1 h2 h => by
  simp only [Solid.shrunk, Res.asked_eq_ok] at h
  obtain ⟨_, -, h⟩ := bind_ok h
  split at h
  · cases h
  obtain ⟨o, ho, h⟩ := bind_ok h
  obtain ⟨v, rfl, ev⟩ := Solid.points_each ht t0.le hc hs hp h1 h2 ho
  cases h
  rw [Solid.regular_eq_reg_closedUp hc hp, Solid.deep_reg (Solid.isClosed_closedUp hc hs hp) t0, ← ev]
  rfl

namespace Spec

/-- The points at least `t` from the outside of a box of coordinates are those at least `t` from each side. -/
theorem deep_boxOf {t : ℝ} (ht : 0 ≤ t) (lo hi : Fin 3 → ℝ) :
    deep t (boxOf lo hi) = boxOf (fun i => lo i + t) (fun i => hi i - t) := by
  have ab : |t| = t := abs_of_nonneg ht
  ext x
  constructor
  · intro h
    have k : ∀ i, lo i ≤ x i - t ∧ x i + t ≤ hi i := fun i => by
      have up : x + EuclideanSpace.single i t ∈ closedBall x t := by simp [ab]
      have down : x - EuclideanSpace.single i t ∈ closedBall x t := by simp [ab]
      have a := (h down).1 i
      have b := (h up).2 i
      simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.single_apply, ite_true] at a b
      exact ⟨a, b⟩
    exact ⟨fun i => by linarith [(k i).1], fun i => by linarith [(k i).2]⟩
  · intro h y hy
    have k : ∀ i, |y i - x i| ≤ t := fun i =>
      (PiLp.norm_apply_le (y - x) i).trans (by rwa [mem_closedBall, dist_eq_norm] at hy)
    exact ⟨fun i => by linarith [(abs_le.1 (k i)).1, h.1 i], fun i => by linarith [(abs_le.1 (k i)).2, h.2 i]⟩

/-- **A block shrunk** by `t` is the block between its corners moved inward by `t`, or nothing where that has no
inside. -/
theorem regular_shrunk_block {lo hi : P3} {u : Solid} {t : Surd} (hl : lo.Fit) (hh : hi.Fit)
    (no : (Solid.block lo hi).no = none) (ht : t.Fit) (t0 : 0 < t.val) (h : (Solid.block lo hi).shrunk t = .ok u) :
    u.regular = reg (boxOf (fun i => pt lo i + t.val) (fun i => pt hi i - t.val)) := by
  have planes : ∀ f ∈ (Solid.block lo hi).surfsOf, ∃ n d, f = .plane n d := fun f m => by
    rcases Solid.block_cases lo hi with ⟨why, e⟩ | e
    · simp [e, Solid.surfsOf] at m
    · simp only [e, Solid.surfsOf, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at m
      rcases m with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨_, _, rfl⟩
  have convex : ConvexRecipe (Solid.block lo hi) := by
    rcases Solid.block_cases lo hi with ⟨why, e⟩ | e
    · simp [e, Solid.no] at no
    · rw [e] at planes ⊢
      exact fun f hf => .inl (planes _ (List.mem_map_of_mem hf))
  rw [shrunkConvex_holds _ u t convex (Solid.fit_of_no no) (Solid.block_proper lo hi) ht t0
    (fun _ _ m => by obtain ⟨_, _, e⟩ := planes _ m; cases e)
    (fun _ _ _ m => by obtain ⟨_, _, e⟩ := planes _ m; cases e) h, regularBlock_holds lo hi hl hh no]
  exact congrArg reg (deep_boxOf t0.le _ _)

/-- The block of 3 by 4 by 5 shrunk by 1 is the block between `(1, 1, 1)` and `(2, 3, 4)`, of volume 6. -/
theorem exists_shrunk_block : ∃ u, (Solid.block (vec 0 0 0) (vec 3 4 5)).shrunk 1 = .ok u ∧
    u.regular = boxOf ![1, 1, 1] ![2, 3, 4] ∧ MeasureTheory.volume u.regular = 6 := by
  have run : (match (Solid.block (vec 0 0 0) (vec 3 4 5)).shrunk 1 with
      | .ok _ => (Solid.block (vec 0 0 0) (vec 3 4 5)).no.isNone && (Solid.block (vec 1 1 1) (vec 2 3 4)).no.isNone
      | .error _ => false) = true := by decide +kernel
  have v : ∀ n : ℕ, (Surd.ofRat n).val = n := fun n => by rw [Surd.val_ofRat]; norm_num
  have v1 : (1 : Surd).val = 1 := (v 1).trans Nat.cast_one
  match h : (Solid.block (vec 0 0 0) (vec 3 4 5)).shrunk 1, run with
  | .ok u, run =>
    simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at run
    have e : u.regular = boxOf ![1, 1, 1] ![2, 3, 4] := by
      have small := regularBlock_holds (vec 1 1 1) (vec 2 3 4) (by fit) (by fit) run.2
      have corners : pt (vec 1 1 1) = ![1, 1, 1] ∧ pt (vec 2 3 4) = ![2, 3, 4] := by
        constructor <;> ext i <;> fin_cases i <;>
          first | exact (v 1).trans (by norm_num) | exact (v 2).trans (by norm_num) |
            exact (v 3).trans (by norm_num) | exact (v 4).trans (by norm_num)
      rw [corners.1, corners.2] at small
      rw [regular_shrunk_block (t := 1) (by fit) (by fit) run.1 (Surd.fit_ofRat 1) (by rw [v1]; norm_num) h,
        show boxOf ![1, 1, 1] ![2, 3, 4] = _ from small.symm, ← Solid.closure_interior_regular, small]
      refine congrArg reg (congrArg₂ boxOf ?_ ?_) <;> ext i <;> rw [v1] <;> fin_cases i
      · exact (congrArg (· + 1) (v 0)).trans (by norm_num)
      · exact (congrArg (· + 1) (v 0)).trans (by norm_num)
      · exact (congrArg (· + 1) (v 0)).trans (by norm_num)
      · exact (congrArg (· - 1) (v 3)).trans (by norm_num)
      · exact (congrArg (· - 1) (v 4)).trans (by norm_num)
      · exact (congrArg (· - 1) (v 5)).trans (by norm_num)
    refine ⟨u, rfl, e, ?_⟩
    rw [e, boxOf, volume_between]
    simp only [Fin.prod_univ_three, Matrix.cons_val]
    norm_num [← ENNReal.ofReal_mul]

end Spec

end LeanKernel
