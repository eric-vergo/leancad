import Proofs.RegularClosed
import Proofs.RegularShapes
import Proofs.Kinds
import Proofs.Primitives
import Proofs.Anchors

/-!
# The primitives as regularized sets

In this file we prove what the regularized point set of each round or flat primitive is, in
Mathlib's terms: a box of coordinates, a closed ball, a truncated cone, a cylinder, a ring and a
lemon. Each statement asks only that the numbers are fit and that the kernel does not refuse the
primitive, so what the kernel refuses is what makes it true.

Each proof has two steps. The point set of the primitive is written with the norm and the inner
product of Euclidean space, and it is closed. Then it is the closure of its interior:

* a box whose sides all have a length is the closure of its interior, and a box with a coordinate
  out of order has no points at all;
* a truncated cone and a lemon are convex and have an interior point;
* a ring is the points at most `r` from its centre circle, which are the closure of the points
  nearer than `r`. This needs no surface to be tame.

## Main statements

* `LeanKernel.Solid.points_block`, `points_cylinder`, `points_frustum`, `points_ring`,
  `points_lemon`: the point sets, before they are regularized.
* `LeanKernel.Spec.regularBlock_holds`, `regularBall_holds`, `regularCylinder_holds`,
  `regularFrustum_holds`, `regularRing_holds`, `regularLemon_holds`.

## Tags

regularized set, primitive, block, ball, cylinder, cone, torus, lemon
-/

open Set

namespace LeanKernel

/-! ### Coordinates and Euclidean space -/

/-- The product of two vectors of coordinates is the inner product of space. -/
theorem dot_ofLp (x y : Space) : Spec.dot x.ofLp y.ofLp = inner ℝ x y := by
  rw [real_inner_comm, PiLp.inner_apply]
  rfl

/-- The squared distance of two vectors of coordinates is the square of the distance of space. -/
theorem dist2_ofLp (x y : Space) : Spec.dist2 x.ofLp y.ofLp = dist x y ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  exact Finset.sum_congr rfl fun i _ => by rw [Real.dist_eq, sq_abs]

/-- A direction of space has a unit vector square to it. -/
theorem exists_unit_inner_eq_zero (a : Space) : ∃ u : Space, inner ℝ u a = 0 ∧ ‖u‖ = 1 := by
  obtain ⟨u0, u1, u2, h0, h1⟩ := Spec.perp3 (a 0) (a 1) (a 2)
  refine ⟨WithLp.toLp 2 ![u0, u1, u2], ?_, ?_⟩
  · rw [← dot_ofLp, Spec.dot, Fin.sum_univ_three]
    exact h0
  · rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← real_inner_self_eq_norm_sq, ← dot_ofLp,
      Spec.dot, Fin.sum_univ_three, one_pow]
    exact h1

namespace Solid

/-! ### What the kernel's refusals give -/

/-- Two points of the kernel whose difference is not its zero vector are two points of space. -/
theorem toSpace_ne_of_isZero {p q : P3} (hp : p.Fit) (hq : q.Fit) (h : ¬ (q - p).isZero = true) :
    p.toSpace ≠ q.toSpace := fun e =>
  (toSpace_ne_zero_iff (q - p)).2 (fun z => h ((isZero_dot (fit_sub3 hq hp)).2 z)) (by
    have : (q - p).toSpace = q.toSpace - p.toSpace := by
      ext i
      fin_cases i <;> exact Surd.val_sub _ _
    rw [this, e, sub_self])

set_option linter.unusedTactic false in
-- The proof takes any number of tests before the half-spaces, so a step can find nothing to do.
/-- `Solid.block` refuses its two corners, or they agree in no coordinate and it gives the six
half-spaces between them. -/
theorem refused_or_sides_of_block (lo hi : P3) : (∃ why, Solid.block lo hi = .refused why) ∨
    ¬ ((hi - lo).x.isZero || (hi - lo).y.isZero || (hi - lo).z.isZero) = true ∧
      ∃ b, Solid.block lo hi = .prim [(.plane (vec 1 0 0) hi.x, false),
        (.plane (vec 0 1 0) hi.y, false), (.plane (vec 0 0 1) hi.z, false),
        (.plane (vec (-1) 0 0) (-lo.x), false), (.plane (vec 0 (-1) 0) (-lo.y), false),
        (.plane (vec 0 0 (-1)) (-lo.z), false)] b := by
  unfold Solid.block
  repeat' first | split | dsimp only
  all_goals first
    | exact .inl ⟨_, rfl⟩
    | exact .inr ⟨by assumption, _, rfl⟩

/-- A block that the kernel does not refuse has six half-spaces, and two corners that agree in no
coordinate. -/
theorem sides_of_block {lo hi : P3} (h : (Solid.block lo hi).no = none) :
    ¬ ((hi - lo).x.isZero || (hi - lo).y.isZero || (hi - lo).z.isZero) = true ∧
      ∃ b, Solid.block lo hi = .prim [(.plane (vec 1 0 0) hi.x, false),
        (.plane (vec 0 1 0) hi.y, false), (.plane (vec 0 0 1) hi.z, false),
        (.plane (vec (-1) 0 0) (-lo.x), false), (.plane (vec 0 (-1) 0) (-lo.y), false),
        (.plane (vec 0 0 (-1)) (-lo.z), false)] b :=
  (refused_or_sides_of_block lo hi).resolve_left fun ⟨why, e⟩ => by simp [e, Solid.no] at h

/-- The kernel refuses a block two of whose corners agree in a coordinate. -/
theorem ne_of_block {lo hi : P3} (hl : lo.Fit) (hh : hi.Fit) (h : (Solid.block lo hi).no = none) :
    ∀ i, Spec.pt lo i ≠ Spec.pt hi i := by
  have c := (sides_of_block h).1
  simp only [Bool.or_eq_true, not_or] at c
  have f := fit_sub3 hh hl
  have k : ∀ {a b : Surd}, (b - a).Fit → ¬ (b - a).isZero = true → a.val ≠ b.val :=
    fun fd n e => n ((Surd.isZero_spec fd).2 (by rw [Surd.val_sub, e, sub_self]))
  intro i
  fin_cases i
  exacts [k f.1 c.1.1, k f.2.1 c.1.2, k f.2.2 c.2]

/-- The kernel refuses a cylinder of no radius or with one end. -/
theorem pos_and_ne_of_cylinder {p q : P3} {r : Surd} (hp : p.Fit) (hq : q.Fit) (hr : r.Fit)
    (h : (Solid.cylinder p q r).no = none) : 0 < r.val ∧ p.toSpace ≠ q.toSpace := by
  unfold Solid.cylinder at h
  dsimp only at h
  split_ifs at h with c
  · simp [Solid.no] at h
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at c
  exact ⟨Solid.not_sign_le hr c.1, toSpace_ne_of_isZero hp hq c.2⟩

/-- The kernel refuses a truncated cone with a radius below zero, with two radii of zero, or with
one end. -/
theorem nonneg_and_ne_of_frustum {p q : P3} {r s : Surd} (hp : p.Fit) (hq : q.Fit) (hr : r.Fit)
    (hs : s.Fit) (h : (Solid.frustum p q r s).no = none) :
    0 ≤ r.val ∧ 0 ≤ s.val ∧ 0 < r.val + s.val ∧ p.toSpace ≠ q.toSpace := by
  have sg : ∀ {x : Surd}, x.Fit → ¬ x.sign < 0 → 0 ≤ x.val := fun hx n =>
    not_lt.1 fun l => n (by rw [Surd.sign_spec hx, sign_neg l]; decide)
  unfold Solid.frustum at h
  dsimp only at h
  split_ifs at h with e l c c
  · obtain ⟨p0, n⟩ := pos_and_ne_of_cylinder hp hq hr h
    have := (Surd.beq_spec hr hs).1 e
    exact ⟨p0.le, this ▸ p0.le, by linarith, n⟩
  · simp [Solid.no] at h
  · simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at c
    have l' := (Surd.lt_spec hr hs).1 l
    have r0 := sg hr c.1
    exact ⟨r0, by linarith, by linarith, (toSpace_ne_of_isZero hq hp c.2).symm⟩
  · simp [Solid.no] at h
  · simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at c
    have ne : r.val ≠ s.val := fun e' => e ((Surd.beq_spec hr hs).2 e')
    have le : s.val ≤ r.val := not_lt.1 fun h' => l ((Surd.lt_spec hr hs).2 h')
    have s0 := sg hs c.1
    have := lt_of_le_of_ne le (Ne.symm ne)
    exact ⟨by linarith, s0, by linarith, toSpace_ne_of_isZero hp hq c.2⟩

/-- The kernel refuses a ring with no tube or no axis, and a lemon with nothing in it. -/
theorem proper_of_ring {c a : P3} {R r : Surd} (hc : c.Fit) (ha : a.Fit) (hR : R.Fit) (hr : r.Fit)
    (h : (Solid.ring c a R r).no = none) :
    a.toSpace ≠ 0 ∧ 0 < r.val ∧ (0 < R.val ∨ R.val < 0 ∧ -R.val < r.val) := by
  have e : ∃ b, Solid.ring c a R r = .prim [(.torus c a R r, false)] b := by
    unfold Solid.ring at h ⊢
    dsimp only at h ⊢
    split_ifs at h ⊢
    · simp [Solid.no] at h
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
  obtain ⟨b, e⟩ := e
  have hf : (Solid.ring c a R r).Fit := by
    rw [e]
    intro x hx
    rw [List.mem_singleton.1 hx]
    exact ⟨hc, ha, hR, hr⟩
  exact Spec.acceptedProper_holds _ hf h (.torus c a R r) (by simp [e, Solid.surfsOf]) trivial

/-! ### Point sets -/

/-- The point set of a block that the kernel does not refuse is a box of coordinates. Nothing is
asked of the order of the corners: a box with a coordinate out of order has no points. -/
theorem points_block (lo hi : P3) (h : (Solid.block lo hi).no = none) :
    (Solid.block lo hi).points = (WithLp.ofLp : Space → R3) ⁻¹' Icc (Spec.pt lo) (Spec.pt hi) := by
  obtain ⟨-, b, e⟩ := sides_of_block h
  have o : (1 : Surd).val = 1 := Surd.val_one
  have z : (0 : Surd).val = 0 := Surd.val_nil
  have m : (-1 : Surd).val = -1 := by rw [Surd.val_neg, o]
  rw [points_eq_preimage_body, e]
  refine congrArg _ (Set.ext fun x => ?_)
  simp only [Solid.body, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    Bool.false_eq_true, ↓reduceIte, Spec.sideAt_plane_nonpos, mem_ofPred_eq, vec, V3.of, V3.dot,
    V3.at_, Arith.of, o, z, m, Surd.val_neg, one_mul, zero_mul, add_zero, zero_add, neg_one_mul,
    neg_le_neg_iff, mem_Icc, Pi.le_def]
  constructor
  · rintro ⟨h0, h1, h2, l0, l1, l2⟩
    refine ⟨fun i => ?_, fun i => ?_⟩ <;> fin_cases i
    exacts [l0, l1, l2, h0, h1, h2]
  · rintro ⟨l, h⟩
    exact ⟨h 0, h 1, h 2, l 0, l 1, l 2⟩

/-- The two ways to write a truncated cone, by coordinates and in Euclidean space, agree. -/
theorem mem_taper_iff (p q : P3) {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (x : Space) :
    (∃ t ∈ Icc (0 : ℝ) 1, Spec.dot (x.ofLp - Spec.pt p - t • (Spec.pt q - Spec.pt p))
        (Spec.pt q - Spec.pt p) = 0 ∧
      Spec.dist2 x.ofLp (Spec.pt p + t • (Spec.pt q - Spec.pt p)) ≤ (r + t * (s - r)) ^ 2) ↔
      x ∈ taper p.toSpace q.toSpace r s := by
  refine exists_congr fun t => and_congr_right fun ht => ?_
  have e : 0 ≤ r + t * (s - r) := by nlinarith [ht.1, ht.2]
  rw [sub_sub]
  refine and_congr (Eq.congr (dot_ofLp (x - (p.toSpace + t • (q.toSpace - p.toSpace)))
    (q.toSpace - p.toSpace)) rfl) ?_
  rw [← sq_le_sq₀ dist_nonneg e]
  exact (congrArg (· ≤ _) (dist2_ofLp x (p.toSpace + t • (q.toSpace - p.toSpace)))).to_iff

/-- The point set of a truncated cone that the kernel does not refuse. -/
theorem points_frustum {p q : P3} {r s : Surd} (hp : p.Fit) (hq : q.Fit) (hr : r.Fit) (hs : s.Fit)
    (h : (Solid.frustum p q r s).no = none) :
    (Solid.frustum p q r s).points = taper p.toSpace q.toSpace r.val s.val := by
  obtain ⟨r0, s0, -, -⟩ := nonneg_and_ne_of_frustum hp hq hr hs h
  rw [points_eq_preimage_body, Spec.frustum_holds p q r s hp hq hr hs r0 s0 h]
  exact Set.ext (mem_taper_iff p q r0 s0)

/-- The point set of a cylinder that the kernel does not refuse. -/
theorem points_cylinder {p q : P3} {r : Surd} (hp : p.Fit) (hq : q.Fit) (hr : r.Fit)
    (h : (Solid.cylinder p q r).no = none) :
    (Solid.cylinder p q r).points = taper p.toSpace q.toSpace r.val r.val := by
  have r0 := (pos_and_ne_of_cylinder hp hq hr h).1.le
  rw [points_eq_preimage_body, Spec.cylinder_holds p q r hp hq hr h]
  ext x
  rw [← mem_taper_iff p q r0 r0 x]
  simp only [mem_preimage, mem_ofPred_eq, sub_self, mul_zero, add_zero]

/-- The centre circle of a ring: the circle of radius `|R|` about `c`, square to `a`. -/
def centreCircle (c a : Space) (R : ℝ) : Set Space :=
  (fun u => c + R • u) '' {u | inner ℝ u a = 0 ∧ ‖u‖ = 1}

/-- The centre circle of a ring is compact. -/
theorem isCompact_centreCircle (c a : Space) (R : ℝ) : IsCompact (centreCircle c a R) := by
  have h : {u : Space | inner ℝ u a = 0 ∧ ‖u‖ = 1} =
      Metric.sphere 0 1 ∩ {u | inner ℝ u a = 0} := by
    ext u
    simp only [mem_ofPred_eq, mem_inter_iff, mem_sphere_iff_norm, sub_zero, and_comm]
  rw [centreCircle, h]
  exact ((isCompact_sphere 0 1).inter_right (isClosed_eq (by fun_prop) continuous_const)).image
    (by fun_prop)

/-- The point set of a ring that the kernel does not refuse is the points at most `r` from its
centre circle. -/
theorem points_ring {c a : P3} {R r : Surd} (hc : c.Fit) (ha : a.Fit) (hR : R.Fit) (hr : r.Fit)
    (hR0 : 0 < R.val) (h : (Solid.ring c a R r).no = none) :
    (Solid.ring c a R r).points = {x | ∃ u : Space, inner ℝ u a.toSpace = 0 ∧ ‖u‖ = 1 ∧
      dist x (c.toSpace + R.val • u) ≤ r.val} := by
  have r0 := (proper_of_ring hc ha hR hr h).2.1.le
  rw [points_eq_preimage_body, Spec.ring_holds c a R r hc ha hR hr hR0 h]
  ext x
  refine ⟨fun ⟨u, h0, h1, h2⟩ => ⟨WithLp.toLp 2 u, ?_, ?_, ?_⟩,
    fun ⟨u, h0, h1, h2⟩ => ⟨u.ofLp, ?_, ?_, ?_⟩⟩
  · exact (dot_ofLp (WithLp.toLp 2 u) a.toSpace).symm.trans h0
  · rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← real_inner_self_eq_norm_sq, one_pow]
    exact (dot_ofLp (WithLp.toLp 2 u) (WithLp.toLp 2 u)).symm.trans h1
  · rw [← sq_le_sq₀ dist_nonneg r0]
    exact (dist2_ofLp x (c.toSpace + R.val • WithLp.toLp 2 u)).symm.le.trans h2
  · exact (dot_ofLp u a.toSpace).trans h0
  · exact (dot_ofLp u u).trans (by rw [real_inner_self_eq_norm_sq, h1, one_pow])
  · exact (dist2_ofLp x (c.toSpace + R.val • u)).le.trans ((sq_le_sq₀ dist_nonneg r0).2 h2)

/-- The point set of a lemon that the kernel does not refuse is the points at most `r` from every
point of its centre circle. -/
theorem points_lemon {c a : P3} {R r : Surd} (hc : c.Fit) (ha : a.Fit) (hR : R.Fit) (hr : r.Fit)
    (hR0 : R.val < 0) (h : (Solid.ring c a R r).no = none) :
    (Solid.ring c a R r).points = {x | ∀ u : Space, inner ℝ u a.toSpace = 0 → ‖u‖ = 1 →
      dist x (c.toSpace + R.val • u) ≤ r.val} := by
  obtain ⟨a0, r0, -⟩ := proper_of_ring hc ha hR hr h
  have e : ∃ b, Solid.ring c a R r = .prim [(.torus c a R r, false)] b := by
    unfold Solid.ring at h ⊢
    dsimp only at h ⊢
    split_ifs at h ⊢
    · simp [Solid.no] at h
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
  obtain ⟨b, e⟩ := e
  have d : ∀ x u : Space, dist x (c.toSpace + R.val • u) = dist (x - c.toSpace) (R.val • u) :=
    fun x u => by rw [dist_eq_norm, dist_eq_norm, sub_sub]
  ext x
  simp only [mem_ofPred_eq, d]
  rw [forall_dist_le_iff a0 hR0 r0.le (exists_unit_inner_eq_zero _), e]
  simp only [Solid.points, List.mem_singleton, forall_eq, Bool.false_eq_true, ↓reduceIte,
    Surf.points, mem_ofPred_eq]
  have w : ‖x - c.toSpace‖ ^ 2 = (coords x - c.real).dot (coords x - c.real) :=
    norm_sub_toSpace_sq c x
  have k : (R * R - r * r).val = R.val ^ 2 - r.val ^ 2 := by
    rw [Surd.val_sub, Surd.val_mul hR.real hR.real, Surd.val_mul hr.real hr.real, sq, sq]
  have aa : ‖a.toSpace‖ ^ 2 = a.real.dot a.real := by
    rw [← real_inner_self_eq_norm_sq, inner_toSpace]
    rfl
  have aw : inner ℝ a.toSpace (x - c.toSpace) = a.real.dot (coords x - c.real) := by
    rw [inner_toSpace]
    rfl
  have pol : (Surf.torus c a R r).poly (coords x) = (‖x - c.toSpace‖ ^ 2 +
      (R.val ^ 2 - r.val ^ 2)) ^ 2 - 4 * R.val ^ 2 * (‖x - c.toSpace‖ ^ 2 -
        inner ℝ a.toSpace (x - c.toSpace) ^ 2 / ‖a.toSpace‖ ^ 2) := by
    rw [poly_torus ha hR hr, w, aa, aw]
    ring
  have side : (Surf.torus c a R r).sideAt (coords x) =
      if ‖x - c.toSpace‖ ^ 2 + (R.val ^ 2 - r.val ^ 2) < 0 then
        -SignType.sign ((Surf.torus c a R r).poly (coords x))
      else if ‖x - c.toSpace‖ ^ 2 + (R.val ^ 2 - r.val ^ 2) = 0 ∧
        SignType.sign ((Surf.torus c a R r).poly (coords x)) = 0 then 0 else 1 := by
    rw [w, ← k]
    exact ite_eq_left hR0
  rw [side, ← sub_nonneg (b := 4 * R.val ^ 2 * _), ← pol]
  have cs := real_inner_mul_inner_self_le a.toSpace (x - c.toSpace)
  have at0 : ‖x - c.toSpace‖ ^ 2 + (R.val ^ 2 - r.val ^ 2) = 0 →
      (Surf.torus c a R r).poly (coords x) ≤ 0 := fun z => by
    rw [pol, z]
    have : inner ℝ a.toSpace (x - c.toSpace) ^ 2 / ‖a.toSpace‖ ^ 2 ≤ ‖x - c.toSpace‖ ^ 2 := by
      rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at cs
      rw [div_le_iff₀ (pow_pos (norm_pos_iff.2 a0) 2)]
      linarith
    nlinarith [mul_nonneg (sq_nonneg R.val) (sub_nonneg.2 this)]
  split_ifs with h1 h2
  · rw [(by decide : ∀ σ : SignType, -σ ≤ 0 ↔ 0 ≤ σ), sign_nonneg_iff]
    exact ⟨fun l => ⟨h1.le, l⟩, fun l => l.2⟩
  · exact ⟨fun _ => ⟨h2.1.le, (sign_eq_zero_iff.1 h2.2).ge⟩, fun _ => le_rfl⟩
  · refine ⟨fun l => absurd l (by decide), fun ⟨l0, l1⟩ => absurd ?_ h2⟩
    have z := l0.antisymm (not_lt.1 h1)
    exact ⟨z, sign_eq_zero_iff.2 ((at0 z).antisymm l1)⟩

end Solid

/-! ### Regularized sets -/

namespace Spec

open Solid

/-- A box of coordinates is the closure of its interior, where each side has a length or some
coordinate is out of order. -/
theorem closure_interior_box {a b : R3} (h : ∀ i, a i ≠ b i) :
    closure (interior ((WithLp.ofLp : Space → R3) ⁻¹' Icc a b)) = WithLp.ofLp ⁻¹' Icc a b := by
  refine ((PiLp.homeomorph 2 fun _ : Fin 3 => ℝ).preimage_closure_interior (Icc a b)).symm.trans ?_
  refine congrArg (WithLp.ofLp ⁻¹' ·) ?_
  rw [← pi_univ_Icc, interior_pi_set finite_univ, closure_pi_set]
  simp only [interior_Icc]
  by_cases l : ∀ i, a i < b i
  · exact congrArg _ (funext fun i => closure_Ioo (l i).ne)
  · obtain ⟨i, hi⟩ := not_forall.1 l
    have hi : b i < a i := lt_of_le_of_ne (not_lt.1 hi) (h i).symm
    rw [univ_pi_eq_empty (i := i) (by rw [Ioo_eq_empty hi.not_gt, closure_empty])]
    exact (univ_pi_eq_empty (t := fun i => Icc (a i) (b i)) (i := i) (Icc_eq_empty hi.not_ge)).symm

theorem regularBlock_holds : regularBlock := by
  intro lo hi hl hh h
  rw [Solid.regular, points_block lo hi h, closure_interior_box (ne_of_block hl hh h)]

theorem regularBall_holds : regularBall := by
  intro c r _ hr h
  have s : ¬ r.sign ≤ 0 := fun s => by
    rw [Solid.ball, ite_eq_left s] at h
    simp [Solid.no] at h
  have p := Solid.not_sign_le hr s
  rw [Solid.regular, points_ball c hr s, interior_closedBall _ p.ne', closure_ball _ p.ne']

theorem regularCylinder_holds : regularCylinder := by
  intro p q r hp hq hr h
  obtain ⟨r0, n⟩ := pos_and_ne_of_cylinder hp hq hr h
  rw [Solid.regular, points_cylinder hp hq hr h, closure_interior_taper n (by linarith)]
  simp only [taper, sub_self, mul_zero, add_zero]

theorem regularFrustum_holds : regularFrustum := by
  intro p q r s hp hq hr hs h
  obtain ⟨-, -, rs, n⟩ := nonneg_and_ne_of_frustum hp hq hr hs h
  rw [Solid.regular, points_frustum hp hq hr hs h, closure_interior_taper n rs]
  rfl

theorem regularRing_holds : regularRing := by
  intro c a R r hc ha hR hr hR0 h
  have r0 := (proper_of_ring hc ha hR hr h).2.1
  have e : {x : Space | ∃ u : Space, inner ℝ u a.toSpace = 0 ∧ ‖u‖ = 1 ∧
      dist x (c.toSpace + R.val • u) ≤ r.val} =
      Metric.cthickening r.val (centreCircle c.toSpace a.toSpace R.val) := by
    rw [(isCompact_centreCircle _ _ _).cthickening_eq_biUnion_closedBall r0.le]
    ext x
    simp only [centreCircle, biUnion_image, mem_iUnion, mem_ofPred_eq, Metric.mem_closedBall,
      exists_prop, and_assoc]
  rw [Solid.regular, points_ring hc ha hR hr hR0 h, e, closure_interior_cthickening r0]

theorem regularLemon_holds : regularLemon := by
  intro c a R r hc ha hR hr hR0 h
  obtain ⟨-, -, l⟩ := proper_of_ring hc ha hR hr h
  have hl : -R.val < r.val := (l.resolve_left (not_lt.2 hR0.le)).2
  have e : {x : Space | ∀ u : Space, inner ℝ u a.toSpace = 0 → ‖u‖ = 1 →
      dist x (c.toSpace + R.val • u) ≤ r.val} =
      ⋂ y ∈ centreCircle c.toSpace a.toSpace R.val, Metric.closedBall y r.val := by
    ext x
    simp only [centreCircle, biInter_image, mem_iInter, mem_ofPred_eq, Metric.mem_closedBall,
      and_imp]
  rw [Solid.regular, points_lemon hc ha hR hr hR0 h, e]
  refine closure_interior_biInter_closedBall hl (c := c.toSpace) ?_
  rintro _ ⟨u, ⟨-, h1⟩, rfl⟩
  rw [dist_self_add_right, norm_smul, h1, mul_one, Real.norm_of_nonpos hR0.le]

end Spec

end LeanKernel
