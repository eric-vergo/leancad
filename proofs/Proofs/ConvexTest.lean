import Proofs.Bare
import Proofs.Extent
import Proofs.Infinity
import Proofs.RepresentsHolds
import Proofs.Shapes.Hollow
import Proofs.Shrunk
import Proofs.TorusTest

/-!
# Tests that a part is a ball, or a hollow ball

In this file we prove theorems that apply to a part as it is written in a file, each with a
hypothesis that Lean's kernel decides by computing the recipe of the part:

    def crate : Res Solid := .ok (Solid.block (vec 0 0 0) (vec 4 2 1))

    theorem crate_ball : ∃ s, crate = .ok s ∧ s.no = none ∧
        Nonempty (s.regular ≃ₜ closedBall (0 : Space) 1) ∧
        Nonempty (frontier s.regular ≃ₜ sphere (0 : Space) 1) :=
      Solid.ball_of_isConvex (by decide +kernel)

The first test, `Solid.isConvex`, is of a recipe whose points are those inside some planes, spheres,
cylinders and cones, all at once. The inside of each of these is convex, so the part is. The test
asks further that the kernel can show that the sides bound the part, and that one of 27 points is
strictly inside all of them: those at one, two and three quarters of the length, the width and the
height of the box of the part. So a block, a ball, a cylinder, a cone, a truncated cone, a wedge, a
hull of points, and an intersection of such parts can pass.

The test fails for some convex parts, and then nothing is said of the part. It fails where none of
the 27 points is strictly inside, as can be in a thin needle that lies aslant in its box; where the
part is made by a union or a difference; and where a side is of another kind, as the side of an
ellipsoid. It reads the recipe as it is written: a note that says that a number was rounded is not
looked at.

The second, `Solid.isHollowBall`, is of a ball less a smaller one about the same point, and
`Solid.isInnerBlock` is of the corners of two blocks, one of them inside the other. For any two
convex sets that recipes represent, one inside the other, there is
`Solid.Represents.hollow_of_convex`.

## Main definitions

* `LeanKernel.Solid.isConvex`: whether a recipe passes the first test.
* `LeanKernel.Solid.isHollowBall`: whether a recipe passes the second.
* `LeanKernel.Solid.isInnerBlock`: whether one block is strictly inside another.

## Main statements

* `LeanKernel.Solid.convex_of_isConvex`: a recipe that passes the first test is a compact convex set
  with a point inside.
* `LeanKernel.Solid.ball_of_isConvex`: it is homeomorphic to a ball, and its boundary to a sphere.
* `LeanKernel.Solid.no_homeomorph_of_isTorus`: a part that is a torus is homeomorphic to none that
  passes the first test, and neither are their boundaries.
* `LeanKernel.Solid.spheres_of_isHollowBall`: the boundary of a hollow ball is two spheres that do
  not touch.
* `LeanKernel.Solid.spheres_of_isInnerBlock`: so is that of a block less one inside it.

## Tags

convex body, ball, sphere, void, decision procedure, recipe
-/

open Metric Set Shapes

namespace LeanKernel

namespace Surf

/-- Whether the inside of a surface is convex by its kind: a plane, a sphere, a cylinder or a
cone. -/
def isRound : Surf → Bool
  | .plane .. | .sphere .. | .cyl .. | .cone .. => true
  | _ => false

theorem lt_zero_of_sideAt {f : Surf} {x : Space} {y : ℝ} (h : f.sideAt (coords x) = -1)
    (e : f.sideAt (coords x) = SignType.sign y) : y < 0 :=
  sign_eq_neg_one_iff.1 (e ▸ h)

/-- The inside of a plane, a sphere, a cylinder or a cone is a convex closed set, and the points
that the side tells to be strictly inside are in its interior. -/
theorem convex_points {f : Surf} (hf : f.Fit) (hp : f.Proper) (h : f.isRound = true) :
    Convex ℝ f.points ∧ IsClosed f.points ∧
      ∀ x : Space, f.sideAt (coords x) = -1 → x ∈ interior f.points := by
  -- It is enough that the inside is where some continuous convex function is at most 0.
  suffices ∃ g : Space → ℝ, Continuous g ∧ ConvexOn ℝ univ g ∧ (∀ x, x ∈ f.points ↔ g x ≤ 0) ∧
      ∀ x, f.sideAt (coords x) = -1 → g x < 0 by
    obtain ⟨g, cg, vg, mem, lt⟩ := this
    have e : f.points = {x | g x ≤ 0} := ext mem
    refine ⟨?_, ?_, fun x hx => ?_⟩
    · rw [e]; simpa using vg.convex_le 0
    · rw [e]; exact isClosed_le cg continuous_const
    · rw [e]
      have sub : {y | g y < 0} ⊆ {y | g y ≤ 0} := fun y hy => le_of_lt (mem_ofPred_eq ▸ hy)
      exact interior_maximal sub (isOpen_lt cg continuous_const) (lt x hx)
  have sq : ∀ g : Space → ℝ, (∀ x, 0 ≤ g x) → ConvexOn ℝ univ g →
      ConvexOn ℝ univ fun x => g x ^ 2 := fun g g0 k => k.pow (fun x _ => g0 x) 2
  have less : ∀ (g : Space → ℝ) (d : ℝ), ConvexOn ℝ univ g → ConvexOn ℝ univ fun x => g x - d :=
    fun g d k => k.sub (concaveOn_const d convex_univ)
  cases f with
  | plane n d =>
    refine ⟨fun x => inner ℝ n.toSpace x - d.val, by fun_prop, ?_, fun x => ?_, fun x hx => ?_⟩
    · exact less _ _ ((innerₗ Space n.toSpace).convexOn convex_univ)
    · rw [mem_points_plane, sub_nonpos]
    · refine lt_zero_of_sideAt hx ?_
      change _ = SignType.sign (inner ℝ n.toSpace x - d.val)
      rw [plane_side, inner_toSpace]
  | sphere c r2 =>
    refine ⟨fun x => ‖x - c.toSpace‖ ^ 2 - r2.val, by fun_prop, ?_, fun x => ?_, fun x hx => ?_⟩
    · have k : ConvexOn ℝ univ fun x : Space => ‖x - c.toSpace‖ := by
        simpa [dist_eq_norm] using convexOn_dist c.toSpace (convex_univ (𝕜 := ℝ))
      exact less _ _ (sq _ (fun _ => norm_nonneg _) k)
    · rw [mem_points_sphere, sub_nonpos]
    · exact lt_zero_of_sideAt hx (sideAt_sphere c r2 x)
  | cyl c a r2 =>
    obtain ⟨-, ha, -⟩ := hf
    have a0 : a.toSpace ≠ 0 := hp.1
    have L : Continuous fun x : Space => offAxis a.toSpace (x - c.toSpace) :=
      (offAxis a.toSpace).continuous_of_finiteDimensional.comp (by fun_prop)
    refine ⟨fun x => ‖offAxis a.toSpace (x - c.toSpace)‖ ^ 2 - r2.val, by fun_prop, ?_,
      fun x => ?_, fun x hx => ?_⟩
    · have k : ConvexOn ℝ univ fun x : Space => ‖offAxis a.toSpace (x - c.toSpace)‖ := by
        refine ⟨convex_univ, fun x _ y _ s t hs ht st => ?_⟩
        have e : s • x + t • y - c.toSpace = s • (x - c.toSpace) + t • (y - c.toSpace) := by
          obtain rfl : t = 1 - s := by linarith
          module
        change ‖offAxis a.toSpace (s • x + t • y - c.toSpace)‖ ≤ _
        rw [e, map_add, map_smul, map_smul]
        refine (norm_add_le _ _).trans_eq ?_
        rw [norm_smul, norm_smul, Real.norm_of_nonneg hs, Real.norm_of_nonneg ht]
        rfl
      exact less _ _ (sq _ (fun _ => norm_nonneg _) k)
    · rw [mem_points_cyl ha a0, sub_nonpos]
    · -- A point strictly inside is inside, and it is not on the surface.
      refine lt_of_le_of_ne (sub_nonpos.2 ((mem_points_cyl ha a0).1 (hx.trans_le (by decide)))) ?_
      intro z
      change ‖offAxis a.toSpace (x - c.toSpace)‖ ^ 2 - r2.val = 0 at z
      have k : (cyl c a r2).poly (coords x) < 0 := sign_eq_neg_one_iff.1 hx
      have sub : coords x - c.real = coords (x - c.toSpace) := rfl
      have aa : a.real.dot a.real = ‖a.toSpace‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, inner_toSpace]; rfl
      rw [norm_offAxis_sq a0, norm_sub_toSpace_sq, inner_toSpace, ← sub, ← aa] at z
      rw [poly_cyl ha] at k
      have e : 1 / a.real.dot a.real * (a.real.dot (coords x - c.real) *
          a.real.dot (coords x - c.real)) =
          a.real.dot (coords x - c.real) ^ 2 / a.real.dot a.real := by ring
      rw [e] at k
      exact k.ne z
  | cone c a k2 =>
    obtain ⟨-, ha, hk⟩ := hf
    obtain ⟨a0, k0⟩ := hp
    have a1 : 0 < ‖a.toSpace‖ ^ 2 := by have := norm_pos_iff.2 a0; positivity
    have aa : a.real.dot a.real = ‖a.toSpace‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, inner_toSpace]; rfl
    have K0 : 0 < (1 + k2.val) / ‖a.toSpace‖ ^ 2 :=
      div_pos (by have : 0 < k2.val := k0; linarith) a1
    obtain ⟨K, hK⟩ : ∃ K, K = √((1 + k2.val) / ‖a.toSpace‖ ^ 2) := ⟨_, rfl⟩
    have K1 : 0 < K := hK ▸ Real.sqrt_pos.2 K0
    have K2 : K ^ 2 = (1 + k2.val) / ‖a.toSpace‖ ^ 2 := hK ▸ Real.sq_sqrt K0.le
    have poly : ∀ x : Space, (cone c a k2).poly (coords x) =
        ‖x - c.toSpace‖ ^ 2 - (K * inner ℝ a.toSpace (x - c.toSpace)) ^ 2 := fun x => by
      rw [poly_cone ha hk, norm_sub_toSpace_sq, inner_toSpace, mul_pow, K2, ← aa, ← pow_two]
      rfl
    have ahead : ∀ x : Space, (V3.of a : V3 ℝ).dot (coords x - V3.of c) =
        inner ℝ a.toSpace (x - c.toSpace) := fun x => by
      rw [inner_toSpace]; rfl
    refine ⟨fun x => ‖x - c.toSpace‖ - K * inner ℝ a.toSpace (x - c.toSpace), by fun_prop, ?_,
      fun x => ?_, fun x hx => ?_⟩
    · have k : ConvexOn ℝ univ fun x : Space => ‖x - c.toSpace‖ := by
        simpa [dist_eq_norm] using convexOn_dist c.toSpace (convex_univ (𝕜 := ℝ))
      have l : ConcaveOn ℝ univ fun x : Space => K * inner ℝ a.toSpace (x - c.toSpace) := by
        refine ⟨convex_univ, fun x _ y _ s t _ _ st => le_of_eq ?_⟩
        obtain rfl : t = 1 - s := by linarith
        simp only [inner_sub_right, inner_add_right, inner_smul_right, smul_eq_mul]
        ring
      exact k.sub l
    · rw [Surf.points, mem_ofPred_eq, Spec.sideAt_cone_nonpos, ahead, poly, not_lt, sub_nonpos,
        sub_nonpos]
      constructor
      · rintro ⟨h1, h2⟩
        exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg K1.le h1)).1 h2
      · intro h
        have h1 := (norm_nonneg _).trans h
        exact ⟨nonneg_of_mul_nonneg_right h1 K1, (sq_le_sq₀ (norm_nonneg _) h1).2 h⟩
    · have hx : (if (V3.of a : V3 ℝ).dot (coords x - V3.of c) < 0 then (1 : SignType)
          else SignType.sign ((cone c a k2).poly (coords x))) = -1 := hx
      rw [ahead] at hx
      by_cases h1 : inner ℝ a.toSpace (x - c.toSpace) < 0
      · rw [ite_eq_left h1] at hx
        exact absurd hx (by decide)
      · rw [ite_eq_right h1] at hx
        have h2 := sign_eq_neg_one_iff.1 hx
        rw [poly, sub_neg] at h2
        exact sub_neg.2 ((sq_lt_sq₀ (norm_nonneg _) (mul_nonneg K1.le (not_lt.1 h1))).1 h2)
  | _ => cases h

end Surf

namespace Solid

/-! ### Convex parts -/

/-- The sides whose insides, or outsides for those marked `true`, together are the points of a
recipe: those of a part, and those of both parts of an intersection. -/
def meetSides? : Solid → Option (List (Surf × Bool))
  | .prim sides _ => some sides
  | .inter a b => do return (← a.meetSides?) ++ (← b.meetSides?)
  | .note _ s => s.meetSides?
  | _ => none

theorem points_of_meetSides? : ∀ {s : Solid} {l : List (Surf × Bool)}, s.meetSides? = some l →
    s.points = (prim l none).points
  | .prim .., _, h => by cases h; rfl
  | .note _ s, _, h => points_of_meetSides? (s := s) h
  | .inter a b, l, h => by
    simp only [meetSides?, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨x, hx, y, hy, rfl⟩ := h
    change a.points ∩ b.points = _
    rw [points_of_meetSides? hx, points_of_meetSides? hy]
    ext p
    simp only [Solid.points, mem_inter_iff, mem_ofPred_eq, List.mem_append, or_imp, forall_and]
  | .union .., _, h | .diff .., _, h | .refused _, _, h => by cases h

/-- The box that the boxes of the parts of an intersection share, or that of a part. -/
def sharedBox? : Solid → Option Box
  | .prim _ box => box
  | .inter a b => match a.sharedBox?, b.sharedBox? with
    | some x, some y => x.meet y
    | some x, none => some x
    | none, y => y
  | .note _ s => s.sharedBox?
  | _ => none

/-- The 27 points of a box at one, two and three quarters of each of its sides, the middle first. -/
def quarters (b : Box) : List P3 :=
  let at_ := fun (lo hi k : Rat) => Surd.ofRat (lo + (hi - lo) * k)
  let parts : List Rat := [1 / 2, 1 / 4, 3 / 4]
  parts.flatMap fun i => parts.flatMap fun j => parts.map fun k =>
    vec (at_ b.lo.1 b.hi.1 i) (at_ b.lo.2.1 b.hi.2.1 j) (at_ b.lo.2.2 b.hi.2.2 k)

theorem fit_of_mem_quarters {b : Box} {p : P3} (h : p ∈ quarters b) : p.Fit := by
  simp only [quarters, List.mem_flatMap, List.mem_map] at h
  obtain ⟨i, -, j, -, k, -, rfl⟩ := h
  exact ⟨Surd.fit_ofRat _, Surd.fit_ofRat _, Surd.fit_ofRat _⟩

/-- Whether the points of the recipe `s` are those inside some planes, spheres, cylinders and cones,
where these are shown to bound a part and one of the points `quarters` of the box of `s`
(`sharedBox?`) is strictly inside them all. -/
def isConvex (s : Solid) : Bool :=
  match s.meetSides?, s.sharedBox? with
  | some sides, some b => boundedBy sides &&
      (sides.all fun (f, flip) => !flip && f.isRound && f.fits && f.proper) &&
      (quarters b).any fun p => sides.all fun (f, _) => f.side p == -1
  | _, _ => false

theorem no_of_meetSides? : ∀ {s : Solid} {l : List (Surf × Bool)}, s.meetSides? = some l →
    (∀ f ∈ l, f.1.fits = true ∧ f.1.proper = true) → s.no = none
  | .prim .., _, h, k => by
    cases h
    simp only [Solid.no, Option.map_eq_none_iff, List.find?_eq_none]
    intro f m
    simp [k f m]
  | .note _ s, _, h, k => no_of_meetSides? (s := s) h k
  | .inter a b, l, h, k => by
    simp only [meetSides?, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨x, hx, y, hy, rfl⟩ := h
    simp only [Solid.no, no_of_meetSides? hx fun f m => k f (List.mem_append_left _ m),
      no_of_meetSides? hy fun f m => k f (List.mem_append_right _ m)]
    rfl
  | .union .., _, h, _ | .diff .., _, h, _ | .refused _, _, h, _ => by cases h

/-- The kernel accepts a recipe that passes the test. -/
theorem no_of_isConvex {s : Solid} (h : s.isConvex = true) : s.no = none := by
  unfold isConvex at h
  split at h
  · next sides b e _ =>
    simp only [Bool.and_eq_true, List.all_eq_true] at h
    exact no_of_meetSides? e fun f m => ⟨(h.1.2 f m).1.2, (h.1.2 f m).2⟩
  · cases h

/-- A recipe that passes the test is a compact convex set with a point inside. -/
theorem convex_of_isConvex {s : Solid} (h : s.isConvex = true) :
    Convex ℝ s.regular ∧ IsCompact s.regular ∧ (interior s.regular).Nonempty := by
  unfold isConvex at h
  split at h
  · next sides b e _ =>
    simp only [Bool.and_eq_true, List.all_eq_true, List.any_eq_true, Bool.not_eq_true',
      Surf.fits_iff, beq_iff_eq] at h
    obtain ⟨⟨hb, h⟩, q, mq, inside⟩ := h
    have hp : ∀ f ∈ sides, f.1.Proper := fun f m => by
      obtain ⟨⟨⟨-, r⟩, hf⟩, p⟩ := h f m
      refine (Surf.proper_iff hf ?_).1 p
      cases k : f.1 <;> rw [k] at r <;> first | exact trivial | cases r
    have each := fun f m => Surf.convex_points (h f m).1.2 (hp f m) (h f m).1.1.2
    have pts : s.points = ⋂ f ∈ {f | f ∈ sides}, f.1.points := by
      rw [points_of_meetSides? e]
      ext x
      simp only [Solid.points, mem_ofPred_eq, mem_iInter]
      exact forall₂_congr fun f m => by rw [(h f m).1.1.1]; simp
    have c : Convex ℝ s.points := by
      rw [pts]; exact convex_iInter₂ fun f m => (each f m).1
    have cl : IsClosed s.points := by
      rw [pts]; exact isClosed_biInter fun f m => (each f m).2.1
    have ne : (interior s.points).Nonempty := by
      refine ⟨q.toSpace, ?_⟩
      rw [pts, (List.finite_toSet sides).interior_biInter]
      refine mem_iInter₂.2 fun f m => (each f m).2.2 _ ?_
      have k := inside f m
      rw [side_spec (h f m).1.2 (fit_of_mem_quarters mq)] at k
      change f.1.sideAt q.real = -1
      generalize f.1.sideAt q.real = t at k ⊢
      revert k
      cases t <;> decide
    have bd : Bornology.IsBounded s.points := by
      rw [points_of_meetSides? e]
      exact boundedBy_spec (fun f m => (h f m).1.2) hp hb
    have k : s.regular = s.points := by
      rw [Solid.regular, c.closure_interior_eq_closure_of_nonempty_interior ne, cl.closure_eq]
    rw [k]
    exact ⟨c, isCompact_of_isClosed_isBounded cl bd, ne⟩
  · cases h

/-- **A convex part is a ball, by computing its recipe.** The kernel accepts the part; its solid is
homeomorphic to a closed ball, and its boundary to a sphere. -/
theorem ball_of_isConvex {part : Res Solid} (h : part.toOption.any isConvex = true) :
    ∃ s, part = .ok s ∧ s.no = none ∧ Nonempty (s.regular ≃ₜ closedBall (0 : Space) 1) ∧
      Nonempty (frontier s.regular ≃ₜ sphere (0 : Space) 1) := by
  cases part with
  | error => cases h
  | ok s =>
    obtain ⟨c, k, i⟩ := convex_of_isConvex (s := s) h
    exact ⟨s, rfl, no_of_isConvex h, convex_homeomorph_ball c k i,
      frontier_convex_homeomorph_sphere c k i⟩

/-- **A ring is no convex part.** Let the kernel accept two parts, of which the first passes the
test of a torus and the second that of a convex part. Then there is no homeomorphism between the two
solids, and none between their boundaries. -/
theorem no_homeomorph_of_isTorus {ring body : Res Solid}
    (h : ring.toOption.any isTorus = true) (k : body.toOption.any isConvex = true) :
    ∃ s t, ring = .ok s ∧ body = .ok t ∧ s.no = none ∧ t.no = none ∧
      IsEmpty (s.regular ≃ₜ t.regular) ∧ IsEmpty (frontier s.regular ≃ₜ frontier t.regular) := by
  obtain ⟨s, hs, ns, ⟨e⟩, ⟨f⟩⟩ := torus_of_isTorus h
  obtain ⟨t, ht, nt, ⟨e'⟩, ⟨f'⟩⟩ := ball_of_isConvex k
  have : Nonempty (closedBall (0 : ℂ) 1) := ⟨⟨0, by simp⟩⟩
  exact ⟨s, t, hs, ht, ns, nt,
    ⟨fun g => (isEmpty_homeomorph_convex e (convex_closedBall (0 : Space) 1)).false (g.trans e')⟩,
    ⟨fun g => isEmpty_sphere_homeomorph_torus.false ((f'.symm.trans g.symm).trans f)⟩⟩

/-! ### Hollow parts -/

theorem Represents.isCompact {s : Solid} {A : Set Space} (h : s.Represents A) : IsCompact A := by
  rw [← h.regular_eq]
  exact isCompact_regular (Spec.boundedPoints_holds s h.fit h.proper h.boxed h.bounded)

/-- **A convex part with a convex void.** Let recipes represent two convex sets, of which the second
has a point and lies in the interior of the first. Then the boundary of their difference is
homeomorphic to two separate spheres, and it is not connected. -/
theorem Represents.hollow_of_convex {s t : Solid} {A B : Set Space} (hs : s.Represents A)
    (ht : t.Represents B) (cA : Convex ℝ A) (cB : Convex ℝ B) (ne : B.Nonempty)
    (h : B ⊆ interior A) :
    Nonempty (frontier (s \ t).regular ≃ₜ sphere (0 : Space) 1 ⊕ sphere (0 : Space) 1) ∧
      ¬ IsPreconnected (frontier (s \ t).regular) := by
  have iB : (interior B).Nonempty := by
    rw [← closure_nonempty_iff, ht.closure_interior]
    exact ne
  have iA : (interior A).Nonempty := (iB.mono interior_subset).mono h
  rw [(Spec.diffRepresents_holds s t A B hs ht).regular_eq,
    closure_interior_sdiff cA hs.isClosed iA ht.isClosed h]
  exact ⟨frontier_hollow_homeomorph cA hs.isCompact cB ht.isCompact iB h,
    not_isPreconnected_frontier_hollow cA hs.isCompact cB ht.isCompact iB h⟩

/-- Whether the recipe `s`, without its notes, is a ball less a ball of a smaller radius about the
same point. -/
def isHollowBall (s : Solid) : Bool :=
  match s.bare with
  | .diff (.prim [(.sphere c R2, false)] _) (.prim [(.sphere d r2, false)] _) =>
    c.fits && d.fits && R2.fits && r2.fits && (c - d).isZero && Surd.lt 0 r2 && Surd.lt r2 R2
  | _ => false

/-- A recipe that passes the test is the points at least `r` and at most `R` from some point. -/
theorem exists_of_isHollowBall {s : Solid} (h : s.isHollowBall = true) :
    ∃ (c : Space) (r R : ℝ), 0 < r ∧ r < R ∧ s.regular = closedBall c R \ Metric.ball c r := by
  unfold isHollowBall at h
  split at h
  · next c R2 b d r2 b' e =>
    simp only [Bool.and_eq_true, V3.fits_iff, Surd.fits_iff] at h
    obtain ⟨⟨⟨⟨⟨⟨hc, hd⟩, hR⟩, hr⟩, cd⟩, r0⟩, lt⟩ := h
    have r0 : 0 < r2.val := by
      have := (Surd.lt_spec (Surd.fit_ofRat 0) hr).1 r0
      rwa [Surd.val_ofRat, Rat.cast_zero] at this
    have lt := (Surd.lt_spec hr hR).1 lt
    have cd : d.toSpace = c.toSpace := by
      have z := (isZero_dot (fit_sub3 hc hd)).1 cd
      have z : (c - d).toSpace = 0 := by
        by_contra n
        exact (toSpace_ne_zero_iff _).1 n z
      have z0 := congrArg (· 0) z
      have z1 := congrArg (· 1) z
      have z2 := congrArg (· 2) z
      have e0 : (c.x - d.x).val = 0 := z0
      have e1 : (c.y - d.y).val = 0 := z1
      have e2 : (c.z - d.z).val = 0 := z2
      rw [Surd.val_sub, sub_eq_zero] at e0 e1 e2
      ext i
      fin_cases i
      · exact e0.symm
      · exact e1.symm
      · exact e2.symm
    have ball_ : ∀ (c : P3) (q : Surd) (b : Option Box), 0 < q.val →
        (prim [(.sphere c q, false)] b).points = closedBall c.toSpace √q.val := fun c q b q0 => by
      ext x
      simp only [Solid.points, List.mem_singleton, forall_eq, mem_ofPred_eq, Bool.false_eq_true,
        ite_false, Surf.mem_points_sphere, mem_closedBall, dist_eq_norm]
      exact (Real.le_sqrt (norm_nonneg _) q0.le).symm
    have r1 := Real.sqrt_pos.2 r0
    have lt1 : √r2.val < √R2.val := Real.sqrt_lt_sqrt r0.le lt
    refine ⟨c.toSpace, √r2.val, √R2.val, r1, lt1, ?_⟩
    have iA : (interior (closedBall c.toSpace √R2.val)).Nonempty := by
      rw [interior_closedBall _ (r1.trans lt1).ne']
      exact nonempty_ball.2 (r1.trans lt1)
    rw [← s.regular_bare, e, Solid.regular, Solid.points, ball_ _ _ _ (r0.trans lt),
      ball_ _ _ _ r0, cd, closure_interior_sdiff (convex_closedBall _ _) isClosed_closedBall iA
        isClosed_closedBall (by
          rw [interior_closedBall _ (r1.trans lt1).ne']
          exact closedBall_subset_ball lt1), interior_closedBall _ r1.ne']
  · cases h

/-- The kernel accepts a recipe that passes the test. -/
theorem no_of_isHollowBall {s : Solid} (h : s.isHollowBall = true) : s.no = none := by
  unfold isHollowBall at h
  split at h
  · next c R2 b d r2 b' e =>
    simp only [Bool.and_eq_true, V3.fits_iff, Surd.fits_iff] at h
    obtain ⟨⟨⟨⟨⟨⟨hc, hd⟩, hR⟩, hr⟩, -⟩, r0⟩, lt⟩ := h
    have r0 : 0 < r2.val := by
      have := (Surd.lt_spec (Surd.fit_ofRat 0) hr).1 r0
      rwa [Surd.val_ofRat, Rat.cast_zero] at this
    have R0 := r0.trans ((Surd.lt_spec hr hR).1 lt)
    have proper : ∀ (c : P3) (q : Surd), c.Fit → q.Fit → 0 < q.val →
        (Surf.sphere c q).fits = true ∧ (Surf.sphere c q).proper = true := fun c q fc fq q0 =>
      ⟨Surf.fits_iff.2 ⟨fc, fq⟩, (Surf.proper_iff (f := .sphere c q) ⟨fc, fq⟩ trivial).2 q0⟩
    rw [← no_bare, e]
    simp [Solid.no, proper c R2 hc hR R0, proper d r2 hd hr r0]
  · cases h

/-- **The boundary of a hollow ball is two spheres**, by computing its recipe. The kernel accepts
the part, and its boundary is homeomorphic to two separate spheres, so it is not connected. -/
theorem spheres_of_isHollowBall {part : Res Solid} (h : part.toOption.any isHollowBall = true) :
    ∃ s, part = .ok s ∧ s.no = none ∧
      Nonempty (frontier s.regular ≃ₜ sphere (0 : Space) 1 ⊕ sphere (0 : Space) 1) ∧
      ¬ IsPreconnected (frontier s.regular) := by
  cases part with
  | error => cases h
  | ok s =>
    obtain ⟨c, r, R, r0, lt, e⟩ := exists_of_isHollowBall (s := s) h
    have i : interior (closedBall c r) = Metric.ball c r := interior_closedBall _ r0.ne'
    have sub : closedBall c r ⊆ interior (closedBall c R) := by
      rw [interior_closedBall _ (r0.trans lt).ne']
      exact closedBall_subset_ball lt
    have ne : (interior (closedBall c r)).Nonempty := i ▸ nonempty_ball.2 r0
    rw [← i] at e
    have k := frontier_hollow_homeomorph (convex_closedBall c R) (isCompact_closedBall c R)
      (convex_closedBall c r) (isCompact_closedBall c r) ne sub
    rw [← e] at k
    exact ⟨s, rfl, no_of_isHollowBall h, k, k.elim not_isPreconnected_of_homeomorph⟩

/-- Whether the block from `c` to `d` has a size and lies strictly inside the block from `a` to
`b`. -/
def isInnerBlock (a b c d : P3) : Bool :=
  let within := fun a c d b : Surd => Surd.lt a c && Surd.lt c d && Surd.lt d b
  a.fits && b.fits && c.fits && d.fits && within a.x c.x d.x b.x && within a.y c.y d.y b.y &&
    within a.z c.z d.z b.z

/-- The kernel accepts a block that has a size in each direction. -/
theorem no_block {a b : P3} (ha : a.Fit) (hb : b.Fit) (h : ∀ i, a.toSpace i < b.toSpace i) :
    (block a b).no = none := by
  have rep := Spec.boxRepresents_holds a b ha hb h
  rcases block_cases a b with ⟨why, e⟩ | e
  · have k := rep.regular_eq
    have m : a.toSpace ∈ (WithLp.ofLp ⁻¹' Icc a.toSpace.ofLp b.toSpace.ofLp : Set Space) :=
      ⟨le_rfl, fun i => (h i).le⟩
    rw [← k, e] at m
    simp [Solid.regular, Solid.points] at m
  · have F := rep.fit
    have P := rep.proper
    rw [e] at F P ⊢
    simp only [Solid.no, Option.map_eq_none_iff, List.find?_eq_none]
    intro x hx
    have t : x.1.Tested := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> trivial
    have q := (Surf.proper_iff (F x hx) t).2 (P x.1 (List.mem_map_of_mem hx))
    simp [Surf.fits_iff.2 (F x hx), q]

/-- **The boundary of a block with a closed cavity is two spheres**, by computing with the corners
of the two blocks: it is homeomorphic to two separate spheres, so it is not connected. -/
theorem spheres_of_isInnerBlock {a b c d : P3} (h : isInnerBlock a b c d = true) :
    ∃ s, (.ok (block a b \ block c d) : Res Solid) = .ok s ∧ s.no = none ∧
      Nonempty (frontier s.regular ≃ₜ sphere (0 : Space) 1 ⊕ sphere (0 : Space) 1) ∧
      ¬ IsPreconnected (frontier s.regular) := by
  simp only [isInnerBlock, Bool.and_eq_true, V3.fits_iff] at h
  obtain ⟨⟨⟨⟨⟨⟨ha, hb⟩, hc⟩, hd⟩, hx⟩, hy⟩, hz⟩ := h
  have in_ : ∀ i : Fin 3, a.toSpace i < c.toSpace i ∧ c.toSpace i < d.toSpace i ∧
      d.toSpace i < b.toSpace i := fun i => by
    fin_cases i
    · exact ⟨(Surd.lt_spec ha.1 hc.1).1 hx.1.1, (Surd.lt_spec hc.1 hd.1).1 hx.1.2,
        (Surd.lt_spec hd.1 hb.1).1 hx.2⟩
    · exact ⟨(Surd.lt_spec ha.2.1 hc.2.1).1 hy.1.1, (Surd.lt_spec hc.2.1 hd.2.1).1 hy.1.2,
        (Surd.lt_spec hd.2.1 hb.2.1).1 hy.2⟩
    · exact ⟨(Surd.lt_spec ha.2.2 hc.2.2).1 hz.1.1, (Surd.lt_spec hc.2.2 hd.2.2).1 hz.1.2,
        (Surd.lt_spec hd.2.2 hb.2.2).1 hz.2⟩
  have conv : ∀ u v : Fin 3 → ℝ, Convex ℝ (WithLp.ofLp ⁻¹' Icc u v : Set Space) := fun u v =>
    (convex_Icc u v).linear_preimage (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).toLinearMap
  have no : (block a b \ block c d).no = none := by
    change ((block a b).no <|> (block c d).no) = none
    rw [no_block ha hb fun i => (in_ i).1.trans ((in_ i).2.1.trans (in_ i).2.2),
      no_block hc hd fun i => (in_ i).2.1]
    rfl
  refine ⟨_, rfl, no, (Spec.boxRepresents_holds a b ha hb fun i => (in_ i).1.trans
    ((in_ i).2.1.trans (in_ i).2.2)).hollow_of_convex
    (Spec.boxRepresents_holds c d hc hd fun i => (in_ i).2.1) (conv _ _) (conv _ _)
    ⟨c.toSpace, le_rfl, fun i => (in_ i).2.1.le⟩ ?_⟩
  -- The points strictly between the outer corners are an open set.
  have co : ∀ i : Fin 3, Continuous fun x : Space => x i := fun i => by fun_prop
  have o : IsOpen (⋂ i : Fin 3, {x : Space | a.toSpace i < x i} ∩ {x | x i < b.toSpace i}) :=
    isOpen_iInter_of_finite fun i =>
      (isOpen_lt continuous_const (co i)).inter (isOpen_lt (co i) continuous_const)
  have sub : (⋂ i : Fin 3, {x : Space | a.toSpace i < x i} ∩ {x | x i < b.toSpace i}) ⊆
      WithLp.ofLp ⁻¹' Icc a.toSpace.ofLp b.toSpace.ofLp := fun y hy =>
    ⟨fun i => le_of_lt (mem_iInter.1 hy i).1, fun i => le_of_lt (mem_iInter.1 hy i).2⟩
  exact fun x hx => interior_maximal sub o <| mem_iInter.2
    fun i => ⟨(in_ i).1.trans_le (hx.1 i), (hx.2 i).trans_lt (in_ i).2.2⟩

end Solid
end LeanKernel
