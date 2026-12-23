import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Proofs.Falsify
import Proofs.RegularLayer
import Proofs.RegularPrimitives
import Proofs.Represents
import Proofs.Spun

/-!
# The sets that recipes represent

In this file we prove the statements of `Proofs/Represents.lean`: each recipe there represents its
set. Then we say what follows for a represented set, about its volume and about sets that have no
recipe.

That the kernel accepts a recipe is proved from conditions on real numbers and points of space, such
as a radius above zero, and not by running the kernel. For the round and flat primitives the
regularized point set is known from `Proofs/RegularPrimitives.lean`. For a convex hull, the kernel's
half-spaces hold no point outside the hull (`hull_below`), by the separation of a point from a
closed convex set.

## Main statements

* `LeanKernel.Spec.ballRepresents_holds`, `boxRepresents_holds`, `cylinderRepresents_holds`,
  `frustumRepresents_holds`, `coneRepresents_holds`, `hullRepresents_holds`,
  `torusRepresents_holds`, `unionRepresents_holds`, `interRepresents_holds`,
  `diffRepresents_holds`.
* `LeanKernel.Solid.Represents.volume_eq`: the volume of a represented set is that of the point set
  of its recipe.
* `LeanKernel.Solid.Represents.abs_volume_sub_le`: how far a volume that the kernel reports for the
  recipe can be from the volume of the set, by the kernel's bounds.
* `LeanKernel.Solid.Represents.inter_of_convex`: the intersection of two convex represented sets
  that have an inner point in common is represented as it stands.
* `LeanKernel.not_represents_of_interior_eq_empty`: a set with no interior has no recipe, unless it
  is empty.

## Tags

regularized set, recipe, closed ball, box, convex hull, cylinder, cone, torus, volume
-/

open Metric Set MeasureTheory

namespace LeanKernel

/-! ### Vectors of the kernel -/

theorem V3.toSpace_sub (p q : P3) : (p - q).toSpace = p.toSpace - q.toSpace := by
  ext i
  fin_cases i <;> exact Surd.val_sub _ _

theorem V3.toSpace_neg (p : P3) : (-p).toSpace = -p.toSpace := by
  ext i
  fin_cases i <;> exact Surd.val_neg _

/-- The difference of two points of the kernel that denote two points of space is not its zero
vector. -/
theorem isZero_sub_eq_false {p q : P3} (hp : p.Fit) (hq : q.Fit) (h : p.toSpace ≠ q.toSpace) :
    (q - p).isZero = false := by
  rw [Bool.eq_false_iff]
  intro z
  refine (toSpace_ne_zero_iff (q - p)).1 ?_ ((isZero_dot (fit_sub3 hq hp)).1 z)
  rw [V3.toSpace_sub]
  exact sub_ne_zero.2 h.symm

/-- The kernel's sign of a number above zero is above zero. -/
theorem Surd.not_sign_nonpos {r : Surd} (hr : r.Fit) (h : 0 < r.val) : ¬ r.sign ≤ 0 := by
  rw [Surd.sign_spec hr, _root_.sign_pos h]
  decide

namespace Solid

/-- The kernel finds no fault with a part whose surfaces are fit and proper. -/
theorem no_prim {sides : List (Surf × Bool)} {b : Option Box} (hf : (Solid.prim sides b).Fit)
    (hp : (Solid.prim sides b).Proper) : (Solid.prim sides b).no = none := by
  simp only [Solid.no, Option.map_eq_none_iff, List.find?_eq_none]
  intro x hx
  have f : x.1.Fit := hf x hx
  simp [Surf.fits_iff.2 f, (hp x.1 (List.mem_map_of_mem hx)).proper_eq_true f]

/-- A part with a box, whose surfaces are fit and proper and which lies in its box, represents its
regularized point set. -/
theorem represents_of_prim {s : Solid} {A : Set Space} (e : ∃ sides b, s = .prim sides (some b))
    (hf : s.Fit) (hp : s.Proper) (hb : s.Boxed) (h : s.no = none → s.regular = A) :
    s.Represents A := by
  obtain ⟨sides, b, rfl⟩ := e
  have no := no_prim hf hp
  exact ⟨hf, hp, hb, no, rfl, h no⟩

end Solid

namespace Spec

open Solid

/-! ### Balls and boxes -/

theorem ballRepresents_holds : ballRepresents := fun c r hc hr h =>
  represents_of_prim ⟨_, _, ite_eq_right (Surd.not_sign_nonpos hr h)⟩ (ball_fit hc hr)
    (ball_proper c hr) (ball_boxed hc hr) (regularBall_holds c r hc hr)

theorem boxRepresents_holds : boxRepresents := by
  intro lo hi hl hh h
  have nz : ∀ {a b : Surd}, a.Fit → b.Fit → a.val < b.val → (b - a).isZero = false := by
    intro a b ha hb l
    rw [Bool.eq_false_iff]
    intro e
    rw [Surd.isZero_spec (Surd.sub_fit hb ha).1, Surd.val_sub] at e
    linarith
  have nl : ∀ {a b : Surd}, a.Fit → b.Fit → a.val < b.val → b.lt a = false := by
    intro a b ha hb l
    rw [Bool.eq_false_iff]
    exact fun e => l.not_gt ((Surd.lt_spec hb ha).1 e)
  have zx : (hi - lo).x.isZero = false := nz hl.1 hh.1 (h 0)
  have zy : (hi - lo).y.isZero = false := nz hl.2.1 hh.2.1 (h 1)
  have zz : (hi - lo).z.isZero = false := nz hl.2.2 hh.2.2 (h 2)
  have e : ∃ sides b, Solid.block lo hi = .prim sides (some b) := by
    simp [Solid.block, zx, zy, zz, List.find?, nl hl.1 hh.1 (h 0), nl hl.2.1 hh.2.1 (h 1),
      nl hl.2.2 hh.2.2 (h 2)]
  exact represents_of_prim e (block_fit hl hh) (block_proper lo hi) (block_boxed hl hh)
    (regularBlock_holds lo hi hl hh)

/-! ### Cylinders and cones -/

/-- The distance of a point from the line through two points is its distance from its foot on the
line. -/
theorem infDist_line {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {p q : E}
    (h : p ≠ q) (x : E) : infDist x line[ℝ, p, q] =
      dist x (p + (inner ℝ (x - p) (q - p) / ‖q - p‖ ^ 2) • (q - p)) := by
  have n : ‖q - p‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 (sub_ne_zero.2 h.symm))
  obtain ⟨t, ht⟩ : ∃ t, t = inner ℝ (x - p) (q - p) / ‖q - p‖ ^ 2 := ⟨_, rfl⟩
  rw [← ht]
  have o : inner ℝ (x - (p + t • (q - p))) (q - p) = 0 := by
    rw [← sub_sub, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, ht,
      div_mul_cancel₀ _ n, sub_self]
  have m : ∀ u : ℝ, p + u • (q - p) ∈ line[ℝ, p, q] := fun u => by
    rw [add_comm]
    exact AffineMap.lineMap_mem_affineSpan_pair u p q
  refine le_antisymm (infDist_le_dist_of_mem (m t)) ?_
  refine (le_infDist ⟨_, m 0⟩).2 fun y hy => ?_
  obtain ⟨u, hu⟩ := mem_vectorSpan_pair_rev.1
    (direction_affineSpan ℝ {p, q} ▸ AffineSubspace.vsub_mem_direction hy (m 0))
  have hy' : y = p + u • (q - p) := by
    rw [vsub_eq_sub, vsub_eq_sub, zero_smul, add_zero] at hu
    rw [hu, add_sub_cancel]
  have e : x - y = (x - (p + t • (q - p))) + (t - u) • (q - p) := by
    rw [hy']
    module
  rw [dist_eq_norm, dist_eq_norm, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), e,
    norm_add_sq_real, real_inner_smul_right, o]
  nlinarith [sq_nonneg ‖(t - u) • (q - p)‖]

/-- The truncated cone by the distance from the axis is the one by the foot on the axis. -/
theorem solidFrustum_eq_taper {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {p q : E}
    (h : p ≠ q) (r s : ℝ) : solidFrustum p q r s = taper p q r s := by
  have n : 0 < ‖q - p‖ ^ 2 := pow_pos (norm_pos_iff.2 (sub_ne_zero.2 h.symm)) 2
  rw [taper_eq h, solidFrustum]
  ext x
  simp only [mem_ofPred_eq, infDist_line h, AffineMap.lineMap_apply_module', smul_eq_mul, mem_Icc,
    div_le_one n, le_div_iff₀ n, zero_mul]
  rw [add_comm (_ * _) r]

/-- A cylinder is the truncated cone of one radius. -/
theorem solidFrustum_self {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (p q : E)
    (r : ℝ) : solidFrustum p q r r = solidCylinder p q r := by
  simp only [solidFrustum, solidCylinder, AffineMap.lineMap_same, AffineMap.const_apply]

theorem cylinderRepresents_holds : cylinderRepresents := by
  intro p q r hp hq hr n r0
  have hf := cylinder_fit hp hq hr
  have a0 : (q - p).toSpace ≠ 0 := by
    rw [V3.toSpace_sub]
    exact sub_ne_zero.2 n.symm
  have e : Solid.cylinder p q r = _ := ite_eq_right (by
    simp [Surd.not_sign_nonpos hr r0, isZero_sub_eq_false hp hq n])
  have hP : (Solid.cylinder p q r).Proper := by
    rw [e]
    simp only [Solid.Proper, Solid.surfsOf, List.map_cons, List.map_nil, List.forall_mem_cons,
      Surf.Proper, List.not_mem_nil, false_implies, implies_true, and_true, V3.toSpace_neg]
    refine ⟨⟨a0, ?_⟩, a0, neg_ne_zero.2 a0⟩
    rw [Surd.val_mul hr.real hr.real]
    exact mul_pos r0 r0
  refine represents_of_prim ⟨_, _, e⟩ hf hP (cylinder_boxed hp hq hr) fun no => ?_
  rw [Solid.regular, points_cylinder hp hq hr no, closure_interior_taper n (by linarith),
    ← solidFrustum_eq_taper n, solidFrustum_self]

theorem frustumRepresents_holds : frustumRepresents := by
  intro p q r s hp hq hr hs n r0 s0 rs
  by_cases h : r.val = s.val
  · have e : Solid.frustum p q r s = Solid.cylinder p q r :=
      ite_eq_left ((Surd.beq_spec hr hs).2 h)
    rw [e, ← h, solidFrustum_self]
    exact cylinderRepresents_holds p q r hp hq hr n (by linarith)
  have hf := frustum_fit hp hq hr hs
  -- The part that the kernel makes, with the wider end first, is proper.
  have key : ∀ {p q : P3} {r s : Surd} {tip : P3} {d d' : Surd} {b : Option Box}, p.Fit → q.Fit →
      r.Fit → s.Fit → p.toSpace ≠ q.toSpace → s.val < r.val →
      (Solid.prim [(.cone tip (-(q - p)) ((r - s) * (r - s) / (q - p).dot (q - p)), false),
        (.plane (q - p) d, false), (.plane (-(q - p)) d', false)] b).Proper := by
    intro p q r s tip d d' b hp hq hr hs n l
    have ha := fit_sub3 hq hp
    have a0 : (q - p).toSpace ≠ 0 := by
      rw [V3.toSpace_sub]
      exact sub_ne_zero.2 n.symm
    simp only [Solid.Proper, Solid.surfsOf, List.map_cons, List.map_nil, List.forall_mem_cons,
      Surf.Proper, List.not_mem_nil, false_implies, implies_true, and_true, V3.toSpace_neg]
    refine ⟨⟨neg_ne_zero.2 a0, ?_⟩, a0, neg_ne_zero.2 a0⟩
    have rf := (Surd.sub_fit hr hs).1
    rw [(Surd.div_spec (Surd.mul_fit rf rf).1 (fit_dot ha ha)).2, Surd.val_mul rf.real rf.real,
      Surd.val_sub, real_dot ha ha]
    have d0 : (q - p).real.dot (q - p).real ≠ 0 := (toSpace_ne_zero_iff _).1 a0
    have d1 : 0 ≤ (q - p).real.dot (q - p).real := by
      simp only [V3.dot]
      nlinarith [mul_self_nonneg (q - p).real.x, mul_self_nonneg (q - p).real.y,
        mul_self_nonneg (q - p).real.z]
    have l' := sub_pos.2 l
    exact div_pos (mul_pos l' l') (lt_of_le_of_ne d1 d0.symm)
  have sg : ∀ {x : Surd}, x.Fit → 0 ≤ x.val → ¬ x.sign < 0 := fun hx h l => by
    rw [Surd.sign_spec hx] at l
    rcases h.eq_or_lt with e | e
    · simp [← e] at l
    · simp [_root_.sign_pos e] at l
  have beq : (r == s) = false := by
    rw [Bool.eq_false_iff]
    exact fun e => h ((Surd.beq_spec hr hs).1 e)
  have e : (∃ sides b, Solid.frustum p q r s = .prim sides (some b)) ∧
      (Solid.frustum p q r s).Proper := by
    rcases lt_or_gt_of_ne h with l | l
    · have lt := (Surd.lt_spec hr hs).2 l
      simp only [Solid.frustum, beq, lt, sg hr r0, isZero_sub_eq_false hq hp n.symm,
        Bool.false_eq_true, ↓reduceIte, decide_false, Bool.or_self]
      exact ⟨⟨_, _, rfl⟩, key hq hp hs hr n.symm l⟩
    · have lt : r.lt s = false := by
        rw [Bool.eq_false_iff]
        exact fun e => l.not_gt ((Surd.lt_spec hr hs).1 e)
      simp only [Solid.frustum, beq, lt, sg hs s0, isZero_sub_eq_false hp hq n,
        Bool.false_eq_true, ↓reduceIte, decide_false, Bool.or_self]
      exact ⟨⟨_, _, rfl⟩, key hp hq hr hs n l⟩
  refine represents_of_prim e.1 hf e.2 (frustum_boxed hp hq hr hs) fun no => ?_
  rw [Solid.regular, points_frustum hp hq hr hs no, closure_interior_taper n rs,
    ← solidFrustum_eq_taper n]

theorem coneRepresents_holds : coneRepresents := by
  intro p q r hp hq hr n r0
  have z : (0 : Surd).val = 0 := Surd.val_nil
  have := frustumRepresents_holds p q r 0 hp hq hr (Surd.fit_ofRat 0) n r0.le z.ge
    (by rw [z, add_zero]; exact r0)
  rwa [z] at this

/-! ### Convex hulls -/

/-- The point set of the hull of points that do not lie in one plane is their convex hull. -/
theorem points_hull {l : List P3} (fit : ∀ p ∈ l, p.Fit) (hs : Solid.solidly l = true) :
    (Solid.hull l).points = convexHull ℝ (V3.toSpace '' {p | p ∈ l}) := by
  have fin : (V3.toSpace '' {p | p ∈ l}).Finite := (List.finite_toSet l).image _
  refine Subset.antisymm (fun y hy => ?_) ?_
  · by_contra hn
    obtain ⟨f, u, below, above⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ _)
      (fin.isClosed_convexHull ℝ) hn
    obtain ⟨n, rfl⟩ := (InnerProductSpace.toDual ℝ Space).surjective f
    simp only [InnerProductSpace.toDual_apply_apply] at below above
    have k : ∀ z : Space, inner ℝ n z = (coords n).dot (coords z) := fun z => by
      rw [← dot_ofLp, Spec.dot, Fin.sum_univ_three]
      rfl
    rw [points_eq_preimage_body] at hy
    have := hull_below fit hs hy (n := coords n) (d := u) fun p hp => by
      rw [← coords_toSpace, ← k]
      exact (below _ (subset_convexHull ℝ _ ⟨p, hp, rfl⟩)).le
    rw [k] at above
    exact above.not_ge this
  · obtain ⟨L, box, e, hL⟩ := hull_eq fit hs
    refine convexHull_min ?_ ?_
    · rintro _ ⟨p, hp, rfl⟩
      rw [points_eq_preimage_body]
      exact hull_holds fit hs (subset_convexHull ℝ _ ⟨p, hp, rfl⟩)
    · rw [points_eq_preimage_body]
      rw [e]
      have : (WithLp.ofLp : Space → R3) ⁻¹' (Solid.prim (L.map (·, false)) box).body =
          ⋂ pl ∈ L, pl.points := by
        ext x
        simp [Solid.body, Surf.points, coords, V3.at_]
      rw [this]
      refine convex_iInter₂ fun pl hpl => ?_
      obtain ⟨n, d, rfl, -⟩ := hL pl hpl
      have : (Surf.plane n d).points = {x : Space | inner ℝ n.toSpace x ≤ d.val} :=
        Set.ext fun x => (sideAt_plane_nonpos n d (coords x)).trans (by
          rw [mem_ofPred_eq, inner_toSpace]
          rfl)
      rw [this]
      exact convex_halfSpace_le (InnerProductSpace.toDual ℝ Space n.toSpace).toLinearMap.isLinear _

/-- The convex hull of points that do not lie in one plane has an interior point. -/
theorem interior_hull_nonempty {l : List P3} (fit : ∀ p ∈ l, p.Fit) (hs : Solid.solidly l = true) :
    (interior (convexHull ℝ (V3.toSpace '' {p | p ∈ l}))).Nonempty := by
  obtain ⟨a, ma, b, mb, c, mc, d, md, det⟩ := solidly_spec fit hs
  rw [interior_convexHull_nonempty_iff_affineSpan_eq_top]
  have m : ∀ {x}, x ∈ l → x.toSpace ∈ V3.toSpace '' {p | p ∈ l} := fun h => ⟨_, h, rfl⟩
  have li : LinearIndependent ℝ ![(b - a).toSpace, (c - a).toSpace, (d - a).toSpace] := by
    rw [linearIndependent_triple_iff, real_sub3, real_sub3, real_sub3]
    exact det
  have top := li.span_eq_top_of_card_eq_finrank (by simp)
  rw [← AffineSubspace.direction_eq_top_iff_of_nonempty
    ((affineSpan_nonempty ℝ).2 ⟨_, m ma⟩), eq_top_iff, ← top, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val] <;>
    rw [V3.toSpace_sub, SetLike.mem_coe, direction_affineSpan]
  exacts [vsub_mem_vectorSpan ℝ (m mb) (m ma), vsub_mem_vectorSpan ℝ (m mc) (m ma),
    vsub_mem_vectorSpan ℝ (m md) (m ma)]

/-- The hull of points that do not lie in one plane has a box, and its planes have normals that are
not zero. -/
theorem sides_of_hull {l : List P3} (fit : ∀ p ∈ l, p.Fit) (hs : Solid.solidly l = true) :
    ∃ (L : List (Surf × Bool)) (b : Box), Solid.hull l = .prim L (some b) ∧
      ∀ x ∈ L, ∃ n d, x.1 = Surf.plane n d ∧ n.Fit ∧ d.Fit ∧ n.toSpace ≠ 0 := by
  have form : Solid.hull l = _ := ite_eq_right (by simp [hs])
  set pts := l.foldl (fun acc p => if acc.any (fun q => decide (q = p)) then acc else p :: acc)
    ([] : List P3) with hpts
  have fit' : ∀ x ∈ pts, x.Fit := fun x m => fit x
    ((mem_keep (fun acc p => acc.any fun q => decide (q = p)) l [] m).resolve_left (by simp))
  obtain ⟨b, hb⟩ : ∃ b, Solid.joinBoxes (pts.map Box.point) = some b := by
    obtain ⟨a, ma, -⟩ := solidly_spec fit hs
    have : a ∈ pts := keep_all l [] (.inr ma)
    cases h : pts with
    | nil => simp [h] at this
    | cons x rest => exact ⟨_, rfl⟩
  refine ⟨_, b, form.trans (congrArg _ hb), ?_⟩
  intro x hx
  obtain ⟨pl, mpl, rfl⟩ := List.mem_map.1 hx
  rcases mem_keep (fun acc s => acc.any fun t : Surf => t.same s = some false) _ _ mpl with h | h
  · simp at h
  obtain ⟨⟨p, q⟩, mpq, h⟩ := List.mem_flatMap.1 h
  obtain ⟨r, mr, e⟩ := List.mem_filterMap.1 h
  have fp := fit' p (mem_pairs mpq).1
  have nf : ((q - p).cross (r - p)).Fit :=
    fit_cross (fit_sub3 (fit' q (mem_pairs mpq).2) fp) (fit_sub3 (fit' r mr) fp)
  have df := fit_dot nf fp
  simp only at e
  split_ifs at e with z below above
  all_goals
    obtain rfl := Option.some.inj e
    have n0 : ((q - p).cross (r - p)).toSpace ≠ 0 :=
      (toSpace_ne_zero_iff _).2 fun h => z ((isZero_dot nf).2 h)
  · exact ⟨_, _, rfl, nf, df, n0⟩
  · exact ⟨_, _, rfl, fit_neg3 nf, (Surd.neg_fit df).1, by
      rw [V3.toSpace_neg]
      exact neg_ne_zero.2 n0⟩

theorem hullRepresents_holds : hullRepresents := by
  intro l fit hs
  obtain ⟨L, b, e, hL⟩ := sides_of_hull fit hs
  have hf : (Solid.hull l).Fit := by
    rw [e]
    intro x hx
    obtain ⟨n, d, h, nf, df, -⟩ := hL x hx
    rw [h]
    exact ⟨nf, df⟩
  have hP : (Solid.hull l).Proper := by
    rw [e]
    intro f hf
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hf
    obtain ⟨n, d, h, -, -, n0⟩ := hL x hx
    rw [h]
    exact n0
  refine represents_of_prim ⟨L, b, e⟩ hf hP (hull_boxed fit hs) fun _ => ?_
  rw [Solid.regular, points_hull fit hs,
    (convex_convexHull ℝ _).closure_interior_eq_closure_of_nonempty_interior
      (interior_hull_nonempty fit hs),
    (((List.finite_toSet l).image _).isClosed_convexHull ℝ).closure_eq]

/-! ### Tori -/

/-- The centre circle of a ring, as the points of a sphere in a plane through its centre. -/
theorem centreCircle_eq {c a : Space} {R : ℝ} (hR : 0 < R) :
    centreCircle c a R = sphere c R ∩ {x | inner ℝ (x - c) a = 0} := by
  ext x
  simp only [centreCircle, mem_image, mem_ofPred_eq, mem_inter_iff, mem_sphere_iff_norm]
  constructor
  · rintro ⟨u, ⟨h0, h1⟩, rfl⟩
    rw [add_sub_cancel_left, norm_smul, h1, mul_one, Real.norm_of_nonneg hR.le,
      real_inner_smul_left, h0, mul_zero]
    exact ⟨rfl, rfl⟩
  · rintro ⟨h1, h0⟩
    refine ⟨R⁻¹ • (x - c), ⟨?_, ?_⟩, ?_⟩
    · rw [real_inner_smul_left, h0, mul_zero]
    · rw [norm_smul, h1, norm_inv, Real.norm_of_nonneg hR.le, inv_mul_cancel₀ hR.ne']
    · rw [smul_inv_smul₀ hR.ne', add_sub_cancel]

theorem torusRepresents_holds : torusRepresents := by
  intro c a R r hc ha hR hr a0 R0 r0
  have hf := ring_fit hc ha hR hr
  have za : a.isZero = false := by
    rw [Bool.eq_false_iff]
    exact fun z => (toSpace_ne_zero_iff a).1 a0 ((isZero_dot ha).1 z)
  have zR : R.isZero = false := by
    rw [Bool.eq_false_iff]
    exact fun z => R0.ne' ((Surd.isZero_spec hR).1 z)
  have e : Solid.ring c a R r = _ := ite_eq_right (by simp [Surd.not_sign_nonpos hr r0, za, zR])
  have hP : (Solid.ring c a R r).Proper := by
    rw [e]
    intro f hf
    rw [List.mem_singleton.1 hf]
    exact ⟨a0, r0, .inl R0⟩
  refine represents_of_prim ⟨_, _, e⟩ hf hP (ring_boxed hc ha hR hr) fun no => ?_
  have k : (Solid.ring c a R r).points = solidTorus c.toSpace a.toSpace R.val r.val := by
    rw [points_ring hc ha hR hr R0 no, solidTorus, ← centreCircle_eq R0,
      (isCompact_centreCircle _ _ _).cthickening_eq_biUnion_closedBall r0.le]
    ext x
    simp only [centreCircle, biUnion_image, mem_iUnion, mem_ofPred_eq, mem_closedBall,
      exists_prop, and_assoc]
  rw [Solid.regular, k, solidTorus, closure_interior_cthickening r0]

/-! ### Boolean operations -/

theorem unionRepresents_holds : unionRepresents := fun s t A B hs ht =>
  ⟨⟨hs.fit, ht.fit⟩, fun f hf => (List.mem_append.1 hf).elim (hs.proper f) (ht.proper f),
    ⟨hs.boxed, ht.boxed⟩, by
    change (s.no <|> t.no) = none
    rw [hs.accepted, ht.accepted]
    rfl, by
    change (s.bounded && t.bounded) = true
    rw [hs.bounded, ht.bounded, Bool.true_and], by
    rw [← hs.regular_eq, ← ht.regular_eq]
    exact (regularBooleans_holds s t (hs.proper.tame hs.fit) (ht.proper.tame ht.fit)).1⟩

theorem interRepresents_holds : interRepresents := fun s t A B hs ht =>
  ⟨⟨hs.fit, ht.fit⟩, fun f hf => (List.mem_append.1 hf).elim (hs.proper f) (ht.proper f),
    ⟨hs.boxed, ht.boxed⟩, by
    change (s.no <|> t.no) = none
    rw [hs.accepted, ht.accepted]
    rfl, by
    change (s.bounded || t.bounded || _) = true
    rw [hs.bounded, Bool.true_or, Bool.true_or], by
    rw [← hs.regular_eq, ← ht.regular_eq]
    exact (regularBooleans_holds s t (hs.proper.tame hs.fit) (ht.proper.tame ht.fit)).2.1⟩

theorem diffRepresents_holds : diffRepresents := fun s t A B hs ht =>
  ⟨⟨hs.fit, ht.fit⟩, fun f hf => (List.mem_append.1 hf).elim (hs.proper f) (ht.proper f),
    ⟨hs.boxed, ht.boxed⟩, by
    change (s.no <|> t.no) = none
    rw [hs.accepted, ht.accepted]
    rfl, hs.bounded, by
    rw [← hs.regular_eq, ← ht.regular_eq]
    exact (regularBooleans_holds s t (hs.proper.tame hs.fit) (ht.proper.tame ht.fit)).2.2⟩


end Spec

/-! ### What follows for a represented set -/

namespace Solid.Represents

variable {s t : Solid} {A B : Set Space}

/-- A represented set is the closure of its interior. -/
theorem closure_interior (h : s.Represents A) : closure (interior A) = A := by
  rw [← h.regular_eq, s.closure_interior_regular]

/-- A represented set is closed. -/
theorem isClosed (h : s.Represents A) : IsClosed A := by
  rw [← h.regular_eq]
  exact s.isClosed_regular

/-- The recipe is tame. -/
theorem tame (h : s.Represents A) : s.Tame := h.proper.tame h.fit

/-- The volume of a represented set is the volume of the point set of its recipe. -/
theorem volume_eq (h : s.Represents A) : volume A = volume s.points := by
  rw [← h.regular_eq, Spec.regularVolume_holds s h.tame]

/-- Let the kernel report a volume for the recipe, and let the volume lie within the kernel's bounds
for it. Then it differs from the volume of the set by no more than the bounds are apart, whatever
the mark of the report. -/
theorem abs_volume_sub_le (h : s.Represents A) {r : Report} {n : ℕ} {lo hi : ℚ}
    (hr : s.report = .ok r) (hb : s.volumeBetween n = some (lo, hi))
    (hv : r.volume.val ∈ Icc (lo : ℝ) hi) : |r.volume.val - volume.real A| ≤ hi - lo := by
  rw [← h.regular_eq]
  exact Spec.volumeChecked_holds s r n lo hi h.fit h.proper h.boxed hr hb hv

/-- The intersection of two convex represented sets with an inner point in common is represented as
it stands. -/
theorem inter_of_convex (hs : s.Represents A) (ht : t.Represents B) (hA : Convex ℝ A)
    (hB : Convex ℝ B) (h : (interior (A ∩ B)).Nonempty) : (s ∩ t).Represents (A ∩ B) := by
  have := Spec.interRepresents_holds s t A B hs ht
  rwa [(hA.inter hB).closure_interior_eq_closure_of_nonempty_interior h,
    (hs.isClosed.inter ht.isClosed).closure_eq] at this

end Solid.Represents

/-- No recipe represents a set that has points and no interior. -/
theorem not_represents_of_interior_eq_empty {A : Set Space} (h : interior A = ∅)
    (hA : A.Nonempty) (s : Solid) : ¬ s.Represents A := fun hs => by
  have := hs.closure_interior
  rw [h, closure_empty] at this
  exact hA.ne_empty this.symm

/-- No recipe represents a ball of radius zero. -/
theorem not_represents_closedBall_zero (c : Space) (s : Solid) :
    ¬ s.Represents (closedBall c 0) := by
  rw [closedBall_zero]
  exact not_represents_of_interior_eq_empty (interior_singleton c) (singleton_nonempty c) s

/-- No recipe represents the convex hull of points that lie in one plane. -/
theorem not_represents_convexHull {l : Set Space} (hl : l.Nonempty) (h : affineSpan ℝ l ≠ ⊤)
    (s : Solid) : ¬ s.Represents (convexHull ℝ l) := by
  refine not_represents_of_interior_eq_empty (not_nonempty_iff_eq_empty.1 fun k => h ?_)
    (convexHull_nonempty_iff.2 hl) s
  exact interior_convexHull_nonempty_iff_affineSpan_eq_top.1 k

/-- No recipe represents a box with a side of no length. -/
theorem not_represents_box {a b : R3} (hab : a ≤ b) {i : Fin 3} (h : a i = b i) (s : Solid) :
    ¬ s.Represents (WithLp.ofLp ⁻¹' Icc a b) := by
  refine not_represents_of_interior_eq_empty ?_ ⟨WithLp.toLp 2 a, mem_Icc.2 ⟨le_rfl, hab⟩⟩ s
  refine ((PiLp.homeomorph 2 fun _ : Fin 3 => ℝ).preimage_interior (Icc a b)).symm.trans ?_
  rw [← pi_univ_Icc, interior_pi_set finite_univ]
  simp only [interior_Icc]
  rw [univ_pi_eq_empty (i := i) (by rw [h, Ioo_self]), preimage_empty]

end LeanKernel
