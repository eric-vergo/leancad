import Proofs.Facets
import Proofs.Kinds
import Proofs.Parts
import Proofs.Placing
import Proofs.Same
import Proofs.Spun

/-!
# The boxes of the constructors

A recipe is inside its boxes (`Solid.Boxed`) when each of its parts that is assigned a box lies in it. The volume
bounds (`Solid.volumeBetween_spec`) and the statements about reports ask for this. In this file we state it for
constructors of the kernel that assign a box, and prove it for a truncated cone, an elliptic cylinder, the
placements and the convex hull of points that are not all in one plane. The statements for `quadric`, `extrude`,
`revolve` and `boxed` are goals.

For `extrude` and `revolve` we prove the statement with one condition in place of a simple outline: each convex part
that the kernel makes of the outline has three points that are not on one line. For an outline of given numbers the
proof checker decides this condition. That it holds for each simple outline is the goal `Spec.partsTurn`, and the
two statements follow from it. A part is the region on the left of its sides, and a point of that region is in each
half-plane that holds the points of the part (`part_below`). A revolved part is such a region in the distance from
the axis and the height (`Solid.turnedSide_spec`).

The hull is the part that the planes through three of its points bound, each on the side of the points. A point
outside the box is beyond a plane that has all the points on one side, and so it is beyond a plane through three of
them (`exists_facet`), which the kernel keeps.

A constructor that assigns no box, such as `halfSpace`, `parabolic` or `sector`, is inside its boxes at once, or as
soon as the recipes it is given are.

## Main statements

* `LeanKernel.Spec.frustumBoxed`, `LeanKernel.Spec.ellipticCylinderBoxed`, `LeanKernel.Spec.placedBoxed`: proved
  (`frustumBoxed_holds`, `ellipticCylinderBoxed_holds`, `placedBoxed_holds`).
* `LeanKernel.Solid.moved_boxed`, `LeanKernel.Solid.scaled_boxed`, `LeanKernel.Solid.upright_boxed`,
  `LeanKernel.Solid.turned_boxed`: the placements keep a recipe inside its boxes.
* `LeanKernel.Spec.hullBoxed`, `LeanKernel.Spec.slidHullBoxed`: proved (`hullBoxed_holds`, `slidHullBoxed_holds`).
* `LeanKernel.hull_below`: a point of the hull is on the side of each plane that all the points are on.
* `LeanKernel.Solid.extrude_boxed`, `LeanKernel.Solid.revolve_boxed`: an extruded or revolved outline is inside its
  boxes, when no convex part of it is on one line.
* `LeanKernel.Spec.extrudeBoxed_of_partsTurn`, `LeanKernel.Spec.revolveBoxed_of_partsTurn`: the two statements
  follow from `LeanKernel.Spec.partsTurn`.
* `LeanKernel.Spec.quadricBoxed`, `LeanKernel.Spec.extrudeBoxed`, `LeanKernel.Spec.revolveBoxed`,
  `LeanKernel.Spec.partsTurn`, `LeanKernel.Spec.boxedBoxed`: goals, not proved.

## Tags

bounding box, recipe, frustum, elliptic cylinder, placement, convex hull, extrusion, solid of revolution
-/

open MeasureTheory Set

namespace LeanKernel

/-! ### The statements -/

namespace Spec

/-- The closed outline through the points `l`, as the outline of straight legs from its first point round to it
again, is simple (`Simple`): two of its sides meet at most where one ends and the other starts. -/
def SimpleOutline : List Solid.P2 → Prop
  | [] => False
  | p :: rest => Simple p (rest.map Solid.Leg.to ++ [Solid.Leg.to p])

/-- A truncated cone is inside its box. -/
def frustumBoxed : Prop := ∀ (p q : P3) (r s : Surd), p.Fit → q.Fit → r.Fit → s.Fit → (Solid.frustum p q r s).Boxed

/-- An elliptic cylinder is inside its box. -/
def ellipticCylinderBoxed : Prop := ∀ a b lo hi : Surd, a.Fit → b.Fit → lo.Fit → hi.Fit →
  (Solid.ellipticCylinder a b lo hi).Boxed

/-- Placing keeps a recipe inside its boxes. Let the recipe `s` be fit and inside its boxes, and let `s.placed o i j k`
give `s'`. Then `s'` is inside its boxes. So do `moved`, `scaled`, `upright` and `turned`, which are placements. -/
def placedBoxed : Prop := ∀ (s s' : Solid) (o i j k : P3), s.Fit → o.Fit → i.Fit → j.Fit → k.Fit →
  s.placed o i j k = .ok s' → s.Boxed → s'.Boxed

/-- A quadric of revolution between two heights is inside its box. This is a goal: it is not proved. -/
def quadricBoxed : Prop := ∀ p q s lo hi : Surd, p.Fit → q.Fit → s.Fit → lo.Fit → hi.Fit →
  (Solid.quadric p q s lo hi).Boxed

/-- An extruded outline is inside its boxes, when the outline is simple. This is a goal: it is not proved. It follows
from `partsTurn` (`extrudeBoxed_of_partsTurn`). It is false without the condition: the outline
`(2, 0), (0, 2), (1, 0), (0, 1), (0, 0)` touches itself at `(1, 0)`, the kernel accepts its extrusion, and one part
of that is a sheet without end in a box that ends. -/
def extrudeBoxed : Prop := ∀ (outline : List Solid.P2) (lo hi : Surd), (∀ p ∈ outline, p.1.Fit ∧ p.2.Fit) → lo.Fit →
  hi.Fit → SimpleOutline outline → (Solid.extrude outline lo hi).Boxed

/-- A revolved outline is inside its boxes, when the outline is simple and no point of it is behind the axis. This is
a goal: it is not proved. It follows from `partsTurn` (`revolveBoxed_of_partsTurn`). It is false without the second
condition: the kernel accepts the outline `(-2, 0), (-1, 0), (-1, 1), (-2, 1)`, which lies behind the axis, and its
part holds points without end in a box that ends. -/
def revolveBoxed : Prop := ∀ outline : List Solid.P2, (∀ p ∈ outline, p.1.Fit ∧ p.2.Fit) →
  (∀ p ∈ outline, 0 ≤ p.1.val) → SimpleOutline outline → (Solid.revolve outline).Boxed

/-- Each convex part that the kernel makes of a simple outline whose signed area is not zero has three points that
are not on one line. This is a goal: it is not proved. It is all that the statements for `extrude` and `revolve`
still need (`Solid.extrude_boxed`, `Solid.revolve_boxed`). A part on one line has a line without end on the left of
each of its sides, and a box that ends. -/
def partsTurn : Prop := ∀ outline : List Solid.P2, (∀ p ∈ outline, p.1.Fit ∧ p.2.Fit) → SimpleOutline outline →
  (Solid.twiceArea outline).isZero = false → ∀ part ∈ Solid.convexParts outline.length (Solid.ccw outline),
    ∃ a ∈ part, ∃ b ∈ part, ∃ c ∈ part, Solid.left a b c ≠ 0

/-- The convex hull of points that are not all in one plane (`Solid.solidly`) is inside its box. Without the
condition the kernel's hull is a part without end in a box that ends. -/
def hullBoxed : Prop := ∀ points : List P3, (∀ p ∈ points, p.Fit) → Solid.solidly points = true →
  (Solid.hull points).Boxed

/-- The hull of points and of their copies moved by `d`, when these are not all in one plane, is inside its box. -/
def slidHullBoxed : Prop := ∀ (points : List P3) (d : P3), (∀ p ∈ points, p.Fit) → d.Fit →
  Solid.solidly (points ++ points.map (· + d)) = true → (Solid.slidHull points d).Boxed

/-- The part that `Solid.boxed` makes is inside the box it computes, when the part is bounded and every boundary the
kernel builds for its surfaces is exact. This is a goal: it is not proved. Without the first condition it is false
(`Refuted.not_boxed_outside`): the box is that of the part's boundary, and a part without end can have a boundary
with a small box. The second condition is there because the box of a boundary traced in floating point is not known
to hold that boundary. -/
def boxedBoxed : Prop := ∀ (sides : List (Surf × Bool)) (s : Solid), (∀ x ∈ sides, x.1.Fit) →
  Solid.boxed sides = .ok s → Bornology.IsBounded s.points →
  (∀ (box : Option Box) (b : Brep), Brep.make (.prim sides box) = .ok b → b.exactness = .exact) → s.Boxed

end Spec

open Spec

/-! ### Placement -/

/-- Where a map of surfaces puts the image of each point on the side the point was, and the map of boxes puts the
image of each point of a box in the box's image, a recipe inside its boxes is mapped to one inside its boxes. -/
theorem mapped_boxed {G : Surf → Surf} {g : Box → Box} {φ : R3 → R3} (hφ : Function.Surjective φ)
    (hside : ∀ t : Surf, t.Fit → ∀ x, (G t).sideAt (V3.at_ (φ x)) = t.sideAt (V3.at_ x))
    (hbox : ∀ (b : Box) (x : R3), b.ivs.Rel Iv.Holds (V3.at_ x) → (g b).ivs.Rel Iv.Holds (V3.at_ (φ x))) :
    ∀ (s s' : Solid), s.Fit → s.mapped (fun t => .ok (G t, false)) g = .ok s' → s.Boxed → s'.Boxed := by
  intro s
  induction s with
  | prim sides box =>
    intro s' hs h hb
    have body := mapped_body (g := g) hside (.prim sides box) s' hs h
    simp [Solid.mapped] at h
    obtain ⟨a, ha, rfl⟩ := h
    intro x' hx' p hp
    obtain ⟨b, hbm, rfl⟩ := Option.mem_map.1 hx'
    obtain ⟨x, rfl⟩ := hφ p
    exact hbox b x (hb b hbm ((body x).1 hp))
  | union a b iha ihb | inter a b iha ihb | diff a b iha ihb =>
    intro s' hs h hb
    rcases ha : Solid.mapped (fun t => Except.ok (G t, false)) g a with _ | a'
    · simp only [Solid.mapped, ha, bind, Except.bind] at h; cases h
    rcases hb' : Solid.mapped (fun t => Except.ok (G t, false)) g b with _ | b' <;>
      simp only [Solid.mapped, ha, hb', bind, Except.bind] at h
    · cases h
    cases h
    exact ⟨iha a' hs.1 ha hb.1, ihb b' hs.2 hb' hb.2⟩
  | refused why => intro s' _ h; cases h
  | note n s ih =>
    intro s' hs h hb
    rcases e : Solid.mapped (fun t => Except.ok (G t, false)) g s with _ | t <;>
      simp only [Solid.mapped, e, bind, Except.bind, pure, Except.pure] at h
    · cases h
    cases h
    exact ih t hs e hb

/-- Placing keeps a recipe inside its boxes: the kernel maps each box to a box that holds its image. -/
theorem Solid.placed_boxed {s s' : Solid} {o i j k : P3} (hs : s.Fit) (ho : o.Fit) (hi : i.Fit) (hj : j.Fit)
    (hk : k.Fit) (h : s.placed o i j k = .ok s') (hb : s.Boxed) : s'.Boxed := by
  unfold Solid.placed at h
  simp only [bind, Except.bind] at h
  split_ifs at h with c1 c2
  split at h
  · cases h
  rename_i l hl
  simp only [bne, Bool.or_eq_true, not_or, Bool.not_eq_true, Bool.not_eq_false'] at c1
  obtain ⟨⟨⟨⟨cj, ck⟩, cij⟩, cjk⟩, cki⟩ := c1
  have fii := fit_dot hi hi
  have jj := (Surd.beq_spec (fit_dot hj hj) fii).1 cj
  have kk := (Surd.beq_spec (fit_dot hk hk) fii).1 ck
  have ij := (Surd.isZero_spec (fit_dot hi hj)).1 cij
  have jk := (Surd.isZero_spec (fit_dot hj hk)).1 cjk
  have ki := (Surd.isZero_spec (fit_dot hk hi)).1 cki
  have F : Frame i.real j.real k.real (V3.dot i i).val :=
    ⟨(real_dot hi hi).symm, (real_dot hj hj).symm.trans jj, (real_dot hk hk).symm.trans kk,
      (real_dot hi hj).symm.trans ij, (real_dot hj hk).symm.trans jk, (real_dot hk hi).symm.trans ki⟩
  have pos : 0 < (V3.dot i i).val := by
    have n : (V3.dot i i).val ≠ 0 := fun e => c2 ((Surd.isZero_spec fii).2 e)
    have : 0 ≤ (V3.dot i i).val := by
      rw [real_dot hi hi]; simp only [V3.dot]; nlinarith [mul_self_nonneg i.real.x, mul_self_nonneg i.real.y,
        mul_self_nonneg i.real.z]
    exact lt_of_le_of_ne this (Ne.symm n)
  obtain ⟨⟨lF, lv⟩, -⟩ := rootOf_eq fii hl
  refine mapped_boxed (G := fun t => t.placed o i j k (V3.dot i i) l)
    (φ := fun x => pt o + x 0 • pt i + x 1 • pt j + x 2 • pt k) (frame_bij F pos.ne' (pt o)).2
    (fun t ht x => by rw [at_place]; exact placed_spec ht ho hi hj hk fii lF F lv pos (V3.at_ x))
    (fun b x hx => ?_) s s' hs h hb
  rw [at_place]
  have S := fun {c : Surd} (hc : c.Fit) => Iv.ofSurd_spec Iv.bits hc.real
  have one : ∀ {a u v w : Surd}, a.Fit → u.Fit → v.Fit → w.Fit →
      (Iv.ofSurd a + b.ivs.x * Iv.ofSurd u + b.ivs.y * Iv.ofSurd v + b.ivs.z * Iv.ofSurd w).Holds
        (a.val + (x 0 * u.val + x 1 * v.val + x 2 * w.val)) := by
    intro a u v w ha hu hv hw
    have e : a.val + (x 0 * u.val + x 1 * v.val + x 2 * w.val) =
        a.val + x 0 * u.val + x 1 * v.val + x 2 * w.val := by ring
    rw [e]
    exact Iv.holds_add (Iv.holds_add (Iv.holds_add (S ha) (Iv.holds_mul hx.1 (S hu))) (Iv.holds_mul hx.2.1 (S hv)))
      (Iv.holds_mul hx.2.2 (S hw))
  exact ⟨one ho.1 hi.1 hj.1 hk.1, one ho.2.1 hi.2.1 hj.2.1 hk.2.1, one ho.2.2 hi.2.2 hj.2.2 hk.2.2⟩

namespace Solid

theorem moved_boxed {s s' : Solid} {o : P3} (hs : s.Fit) (ho : o.Fit) (h : s.moved o = .ok s') (hb : s.Boxed) :
    s'.Boxed :=
  have z : (0 : Surd).Fit := Surd.fit_ofRat 0
  placed_boxed hs ho ⟨fit_one, z, z⟩ ⟨z, fit_one, z⟩ ⟨z, z, fit_one⟩ h hb

theorem scaled_boxed {s s' : Solid} {k : Surd} (hs : s.Fit) (hk : k.Fit) (h : s.scaled k = .ok s') (hb : s.Boxed) :
    s'.Boxed :=
  have z : (0 : Surd).Fit := Surd.fit_ofRat 0
  placed_boxed hs ⟨z, z, z⟩ ⟨hk, z, z⟩ ⟨z, hk, z⟩ ⟨z, z, hk⟩ h hb

theorem upright_boxed {s s' : Solid} (hs : s.Fit) (h : s.upright = .ok s') (hb : s.Boxed) : s'.Boxed :=
  have z : (0 : Surd).Fit := Surd.fit_ofRat 0
  placed_boxed hs ⟨z, z, z⟩ ⟨fit_one, z, z⟩ ⟨z, z, fit_one⟩ ⟨z, (Surd.neg_fit fit_one).1, z⟩ h hb

theorem turned_boxed {s s' : Solid} {cos sin : Surd} (hs : s.Fit) (hc : cos.Fit) (hn : sin.Fit)
    (h : s.turned cos sin = .ok s') (hb : s.Boxed) : s'.Boxed :=
  have z : (0 : Surd).Fit := Surd.fit_ofRat 0
  placed_boxed hs ⟨z, z, z⟩ ⟨hc, hn, z⟩ ⟨(Surd.neg_fit hn).1, hc, z⟩ ⟨z, z, fit_one⟩ h hb

/-! ### Cones between two discs -/

/-- A point between the two ends of an axis, and no further from the axis than `r`, lies in the box of the tube of
radius `r` about the axis. -/
theorem tubeBox_spec {p q : P3} {r : Surd} (hp : p.Fit) (hq : q.Fit) (hr : r.Fit) (r0 : 0 ≤ r.val)
    (A : 0 < (q - p).real.dot (q - p).real) {P : V3 ℝ} {t : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1)
    (ht : (q - p).real.dot (P - p.real) = t * (q - p).real.dot (q - p).real)
    (len : (P - p.real).dot (P - p.real) - t * t * (q - p).real.dot (q - p).real ≤ r.val * r.val) :
    (tubeBox p q (q - p) r).ivs.Rel Iv.Holds P := by
  set a := q - p with ea
  have ha : a.Fit := fit_sub3 hq hp
  have ar : a.real = q.real - p.real := real_sub q p
  set w := P - p.real with ew
  have wx : w.x = P.x - p.real.x := rfl
  have wy : w.y = P.y - p.real.y := rfl
  have wz : w.z = P.z - p.real.z := rfl
  have qx : q.real.x = p.real.x + a.real.x := by rw [ar]; change _ = _ + (_ - _); ring
  have qy : q.real.y = p.real.y + a.real.y := by rw [ar]; change _ = _ + (_ - _); ring
  have qz : q.real.z = p.real.z + a.real.z := by rw [ar]; change _ = _ + (_ - _); ring
  let e : V3 ℝ := ⟨w.x - t * a.real.x, w.y - t * a.real.y, w.z - t * a.real.z⟩
  have sq : a.real.dot e = 0 := by
    have : a.real.dot e = a.real.dot w - t * a.real.dot a.real := by simp only [V3.dot, e]; ring
    rw [this, ht]; ring
  have len' : e.dot e ≤ r.val * r.val := by
    have i : e.dot e = w.dot w - 2 * t * a.real.dot w + t * t * a.real.dot a.real := by simp only [V3.dot, e]; ring
    rw [i, ht]; linarith
  obtain ⟨ex, ey, ez⟩ := square_reach r0 A sq len'
  have le : a.real.x * a.real.x ≤ a.real.dot a.real ∧ a.real.y * a.real.y ≤ a.real.dot a.real ∧
      a.real.z * a.real.z ≤ a.real.dot a.real := by
    simp only [V3.dot]
    refine ⟨?_, ?_, ?_⟩ <;> nlinarith [mul_self_nonneg a.real.x, mul_self_nonneg a.real.y, mul_self_nonneg a.real.z]
  have fx := abs_le.1 (ex.trans (reach_spec ha ha.1 hr r0 le.1))
  have fy := abs_le.1 (ey.trans (reach_spec ha ha.2.1 hr r0 le.2.1))
  have fz := abs_le.1 (ez.trans (reach_spec ha ha.2.2 hr r0 le.2.2))
  have Pp := point_spec hp
  have Q := point_spec hq
  exact ⟨mid t0 t1 Pp.1 (qx ▸ Q.1) fx (by simp only [e, wx]; ring),
    mid t0 t1 Pp.2.1 (qy ▸ Q.2.1) fy (by simp only [e, wy]; ring),
    mid t0 t1 Pp.2.2 (qz ▸ Q.2.2) fz (by simp only [e, wz]; ring)⟩

/-- The part of a cone between two discs across its axis, the larger of radius `r` about `p` and the smaller of radius
`s` about `q`, lies in the box of the tube of radius `r` from `p` to `q`. -/
theorem taper_boxed {p q : P3} {r s : Surd} (hp : p.Fit) (hq : q.Fit) (hr : r.Fit) (hs : s.Fit) (s0 : 0 ≤ s.val)
    (sr : s.val < r.val) (a0 : (q - p).isZero = false) :
    (prim [(.cone (p + (q - p).smul (r / (r - s))) (-(q - p)) ((r - s) * (r - s) / (q - p).dot (q - p)), false),
      (.plane (q - p) ((q - p).dot q), false), (.plane (-(q - p)) (-((q - p).dot p)), false)]
      (some (tubeBox p q (q - p) r))).Boxed := by
  set a := q - p with ea
  have ha : a.Fit := fit_sub3 hq hp
  have ar : a.real = q.real - p.real := real_sub q p
  have A : 0 < a.real.dot a.real := by
    simp only [V3.dot]
    by_contra n
    have x : a.real.x = 0 := by nlinarith [mul_self_nonneg a.real.x, mul_self_nonneg a.real.y, mul_self_nonneg a.real.z]
    have y : a.real.y = 0 := by nlinarith [mul_self_nonneg a.real.x, mul_self_nonneg a.real.y, mul_self_nonneg a.real.z]
    have z : a.real.z = 0 := by nlinarith [mul_self_nonneg a.real.x, mul_self_nonneg a.real.y, mul_self_nonneg a.real.z]
    have : a.isZero = true := by
      simp only [V3.isZero, Bool.and_eq_true]
      exact ⟨⟨(Surd.isZero_spec ha.1).2 x, (Surd.isZero_spec ha.2.1).2 y⟩, (Surd.isZero_spec ha.2.2).2 z⟩
    rw [a0] at this
    exact Bool.false_ne_true this
  have rs : r.val - s.val ≠ 0 := by linarith
  have frs : (r - s).Fit := (Surd.sub_fit hr hs).1
  have dv := Surd.div_spec hr frs
  have fk := Surd.div_spec (Surd.mul_fit frs frs).1 (fit_dot ha ha)
  have ft : (p + a.smul (r / (r - s))).Fit := fit_add3 hp (fit_smul dv.1 ha)
  have na : (-a).Fit := fit_neg3 ha
  rintro b ⟨⟩ x m
  simp only [body, List.forall_mem_cons, Bool.false_eq_true, ite_false, Set.mem_ofPred_eq] at m
  obtain ⟨m1, m2, m3, -⟩ := m
  set P := V3.at_ x with eP
  set w := P - p.real with ew
  have m2 : a.real.dot P - (a.dot q).val ≤ 0 := (sign_le _).1 m2
  rw [real_dot ha hq] at m2
  have m3 : (V3.real (-a)).dot P - (-(a.dot p)).val ≤ 0 := (sign_le _).1 m3
  rw [real_neg, Surd.val_neg, real_dot ha hp] at m3
  obtain ⟨t, ht⟩ : ∃ t, t = a.real.dot w / a.real.dot a.real := ⟨_, rfl⟩
  have ht' : a.real.dot w = t * a.real.dot a.real := by rw [ht, div_mul_cancel₀ _ A.ne']
  have wx : w.x = P.x - p.real.x := rfl
  have wy : w.y = P.y - p.real.y := rfl
  have wz : w.z = P.z - p.real.z := rfl
  have qx : q.real.x = p.real.x + a.real.x := by rw [ar]; change _ = _ + (_ - _); ring
  have qy : q.real.y = p.real.y + a.real.y := by rw [ar]; change _ = _ + (_ - _); ring
  have qz : q.real.z = p.real.z + a.real.z := by rw [ar]; change _ = _ + (_ - _); ring
  have t0 : 0 ≤ t := by
    have : 0 ≤ a.real.dot w := by simp only [V3.dot] at m3 ⊢; rw [wx, wy, wz]; linarith
    rw [ht]; exact div_nonneg this A.le
  have t1 : t ≤ 1 := by
    have : a.real.dot w ≤ a.real.dot a.real := by
      simp only [V3.dot, qx, qy, qz] at m2 ⊢; rw [wx, wy, wz]; linarith
    rw [ht]; exact div_le_one_of_le₀ this A.le
  -- The cone's polynomial at the point, in terms of its height `t` along the axis.
  have side : (Surf.cone (p + a.smul (r / (r - s))) (-a) ((r - s) * (r - s) / a.dot a)).sideAt P =
      if (-a).real.dot (P - (p + a.smul (r / (r - s))).real) < 0 then 1 else
        SignType.sign ((Surf.cone (p + a.smul (r / (r - s))) (-a) ((r - s) * (r - s) / a.dot a)).poly P) := rfl
  rw [side] at m1
  split_ifs at m1 with c
  · exact absurd m1 (by decide)
  have m1 := (sign_le _).1 m1
  have form : (Surf.cone (p + a.smul (r / (r - s))) (-a) ((r - s) * (r - s) / a.dot a)).poly P =
      (P - (p + a.smul (r / (r - s))).real).dot (P - (p + a.smul (r / (r - s))).real) -
        ((1 + (r - s) * (r - s) / a.dot a) / (-a).dot (-a)).val *
          ((-a).real.dot (P - (p + a.smul (r / (r - s))).real) * (-a).real.dot (P - (p + a.smul (r / (r - s))).real))
              := rfl
  have tipr : (p + a.smul (r / (r - s))).real = p.real + a.real.smul (r.val / (r.val - s.val)) := by
    rw [real_add, real_smul dv.1 ha, dv.2, Surd.val_sub]
  have kv : ((1 + (r - s) * (r - s) / a.dot a) / (-a).dot (-a)).val =
      (1 + (r.val - s.val) * (r.val - s.val) / a.real.dot a.real) / a.real.dot a.real := by
    rw [(Surd.div_spec (Surd.add_fit fit_one fk.1).1 (fit_dot na na)).2, Surd.val_add, Surd.val_one, fk.2,
      Surd.val_mul frs.real frs.real, Surd.val_sub, real_dot ha ha, real_dot na na, real_neg]
    simp only [V3.dot]
    ring_nf
  have hW : (P - (p.real + a.real.smul (r.val / (r.val - s.val)))).dot (P - (p.real + a.real.smul (r.val / (r.val -
      s.val)))) =
      w.dot w - 2 * (r.val / (r.val - s.val)) * a.real.dot w +
        r.val / (r.val - s.val) * (r.val / (r.val - s.val)) * a.real.dot a.real := by
    simp only [V3.dot, wx, wy, wz, sub_x, sub_y, sub_z, add_x, add_y, add_z, smul_x, smul_y, smul_z]
    ring
  have hH : (⟨-a.real.x, -a.real.y, -a.real.z⟩ : V3 ℝ).dot (P - (p.real + a.real.smul (r.val / (r.val - s.val)))) =
      -(a.real.dot w) + r.val / (r.val - s.val) * a.real.dot a.real := by
    simp only [V3.dot, wx, wy, wz, sub_x, sub_y, sub_z, add_x, add_y, add_z, smul_x, smul_y, smul_z]
    ring
  rw [form, kv, tipr, real_neg, hW, hH, ht'] at m1
  have len : w.dot w - t * t * a.real.dot a.real ≤ r.val * r.val := by
    have e : w.dot w - 2 * (r.val / (r.val - s.val)) * (t * a.real.dot a.real) +
        r.val / (r.val - s.val) * (r.val / (r.val - s.val)) * a.real.dot a.real -
        (1 + (r.val - s.val) * (r.val - s.val) / a.real.dot a.real) / a.real.dot a.real *
          ((-(t * a.real.dot a.real) + r.val / (r.val - s.val) * a.real.dot a.real) *
            (-(t * a.real.dot a.real) + r.val / (r.val - s.val) * a.real.dot a.real)) =
        w.dot w - t * t * a.real.dot a.real - (r.val - (r.val - s.val) * t) * (r.val - (r.val - s.val) * t) := by
      have A' := A.ne'
      field_simp
      ring
    rw [e] at m1
    have lo : 0 ≤ r.val - (r.val - s.val) * t := by
      have i : r.val - (r.val - s.val) * t = r.val * (1 - t) + s.val * t := by ring
      rw [i]
      exact add_nonneg (mul_nonneg (s0.trans sr.le) (sub_nonneg.2 t1)) (mul_nonneg s0 t0)
    have hi : r.val - (r.val - s.val) * t ≤ r.val := by
      linarith [mul_nonneg (sub_nonneg.2 sr.le) t0]
    linarith [mul_self_le_mul_self lo hi]
  exact tubeBox_spec hp hq hr (s0.trans sr.le) A t0 t1 ht' len

/-- A truncated cone lies inside its box. -/
theorem frustum_boxed {p q : P3} {r s : Surd} (hp : p.Fit) (hq : q.Fit) (hr : r.Fit) (hs : s.Fit) :
    (frustum p q r s).Boxed := by
  unfold frustum
  split_ifs with e l
  · exact cylinder_boxed hp hq hr
  · dsimp only
    split_ifs with c
    · trivial
    simp only [Bool.or_eq_true, decide_eq_true_iff, not_or, Bool.not_eq_true] at c
    exact taper_boxed hq hp hs hr (not_lt.1 fun n => c.1 ((sign_lt hr).2 n)) ((Surd.lt_spec hr hs).1 l) c.2
  · dsimp only
    split_ifs with c
    · trivial
    simp only [Bool.or_eq_true, decide_eq_true_iff, not_or, Bool.not_eq_true] at c
    have ne : r.val ≠ s.val := fun h => e ((Surd.beq_spec hr hs).2 h)
    exact taper_boxed hp hq hr hs (not_lt.1 fun n => c.1 ((sign_lt hs).2 n))
      (lt_of_le_of_ne (not_lt.1 fun n => l ((Surd.lt_spec hr hs).2 n)) ne.symm) c.2

/-- The numbers of the part of a cone between two discs are fit. -/
theorem taper_fit {p q : P3} {r s : Surd} (hp : p.Fit) (hq : q.Fit) (hr : r.Fit) (hs : s.Fit) {b : Option Box} :
    (prim [(.cone (p + (q - p).smul (r / (r - s))) (-(q - p)) ((r - s) * (r - s) / (q - p).dot (q - p)), false),
      (.plane (q - p) ((q - p).dot q), false), (.plane (-(q - p)) (-((q - p).dot p)), false)] b).Fit := by
  have a := fit_sub3 hq hp
  have frs : (r - s).Fit := (Surd.sub_fit hr hs).1
  simp only [Fit, List.forall_mem_cons]
  exact ⟨⟨fit_add3 hp (fit_smul (Surd.div_spec hr frs).1 a), fit_neg3 a,
    (Surd.div_spec (Surd.mul_fit frs frs).1 (fit_dot a a)).1⟩, ⟨a, fit_dot a hq⟩,
    ⟨fit_neg3 a, (Surd.neg_fit (fit_dot a hp)).1⟩, by simp⟩

theorem frustum_fit {p q : P3} {r s : Surd} (hp : p.Fit) (hq : q.Fit) (hr : r.Fit) (hs : s.Fit) :
    (frustum p q r s).Fit := by
  unfold frustum
  split_ifs with e l
  · exact cylinder_fit hp hq hr
  · dsimp only
    split_ifs with c
    · trivial
    exact taper_fit hq hp hs hr
  · dsimp only
    split_ifs with c
    · trivial
    exact taper_fit hp hq hr hs

/-! ### Elliptic cylinders -/

theorem ellipticCylinder_fit {a b lo hi : Surd} (ha : a.Fit) (hb : b.Fit) (hl : lo.Fit) (hh : hi.Fit) :
    (ellipticCylinder a b lo hi).Fit := by
  have z : (0 : Surd).Fit := Surd.fit_ofRat 0
  unfold ellipticCylinder
  split_ifs
  · trivial
  simp only [Fit, List.forall_mem_cons]
  exact ⟨⟨⟨z, z, z⟩, ⟨ha, z, z⟩, ⟨z, hb, z⟩⟩, ⟨⟨z, z, fit_one⟩, hh⟩,
    ⟨⟨z, z, (Surd.neg_fit fit_one).1⟩, (Surd.neg_fit hl).1⟩, by simp⟩

/-- A number is between the lower ends and the upper ends of the intervals of `a` and of `-a` when its absolute
value is at most that of `a`. -/
theorem holds_between {i j : Iv} {a x : ℝ} (I : i.Holds a) (J : j.Holds (-a)) (h : |x| ≤ |a|) :
    ((min i.lo j.lo : ℚ) : ℝ) ≤ x ∧ x ≤ ((max i.hi j.hi : ℚ) : ℝ) := by
  have k := abs_le.1 h
  push_cast
  rcases abs_cases a with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] at k
  · exact ⟨min_le_iff.2 (.inr (J.1.trans k.1)), le_max_iff.2 (.inl (k.2.trans I.2))⟩
  · exact ⟨min_le_iff.2 (.inl (I.1.trans (by linarith [k.1]))), le_max_iff.2 (.inr (k.2.trans J.2))⟩

/-- An elliptic cylinder lies inside its box. -/
theorem ellipticCylinder_boxed {a b lo hi : Surd} (ha : a.Fit) (hb : b.Fit) (hl : lo.Fit) (hh : hi.Fit) :
    (ellipticCylinder a b lo hi).Boxed := by
  have z : (0 : Surd).Fit := Surd.fit_ofRat 0
  have z0 : (0 : Surd).val = 0 := Surd.val_nil
  have o1 : (1 : Surd).val = 1 := Surd.val_one
  unfold ellipticCylinder
  split_ifs with h
  · trivial
  simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at h
  have a0 : a.val ≠ 0 := fun e => by simpa [(Surd.isZero_spec ha).2 e] using h.1.1
  have b0 : b.val ≠ 0 := fun e => by simpa [(Surd.isZero_spec hb).2 e] using h.1.2
  have fu : (vec a 0 0).Fit := ⟨ha, z, z⟩
  have fw : (vec 0 b 0).Fit := ⟨z, hb, z⟩
  rintro x ⟨⟩ p m
  simp only [body, List.forall_mem_cons, Bool.false_eq_true, ite_false, Set.mem_ofPred_eq] at m
  obtain ⟨m1, m2, m3, -⟩ := m
  have m1 : (Surf.flat (vec a 0 0) (vec 0 b 0) (V3.at_ p - (vec 0 0 0).real)).1 *
        (Surf.flat (vec a 0 0) (vec 0 b 0) (V3.at_ p - (vec 0 0 0).real)).1 +
      (Surf.flat (vec a 0 0) (vec 0 b 0) (V3.at_ p - (vec 0 0 0).real)).2 *
        (Surf.flat (vec a 0 0) (vec 0 b 0) (V3.at_ p - (vec 0 0 0).real)).2 - (1 : Surd).val ≤ 0 := (sign_le _).1 m1
  have m2 : (vec 0 0 1).real.dot (V3.at_ p) - hi.val ≤ 0 := (sign_le _).1 m2
  have m3 : (vec 0 0 (-1)).real.dot (V3.at_ p) - (-lo).val ≤ 0 := (sign_le _).1 m3
  rw [flat_eq fu fw] at m1
  simp only [V3.dot, V3.cross, V3.real, V3.at_, vec, sub_x, sub_y, sub_z, Surd.val_neg, z0, o1] at m1 m2 m3
  have m1 : p 0 / a.val * (p 0 / a.val) + p 1 / b.val * (p 1 / b.val) - 1 ≤ 0 := by
    refine le_of_eq_of_le ?_ m1
    field_simp
    ring
  have hx : |p 0| ≤ |a.val| := by
    have i : |p 0 / a.val| ≤ 1 := abs_le_one_iff_mul_self_le_one.2 (by nlinarith [mul_self_nonneg (p 1 / b.val)])
    rwa [abs_div, div_le_one (abs_pos.2 a0)] at i
  have hy : |p 1| ≤ |b.val| := by
    have i : |p 1 / b.val| ≤ 1 := abs_le_one_iff_mul_self_le_one.2 (by nlinarith [mul_self_nonneg (p 0 / a.val)])
    rwa [abs_div, div_le_one (abs_pos.2 b0)] at i
  have L := point_spec (c := vec a b lo) ⟨ha, hb, hl⟩
  have H := point_spec (c := vec (-a) (-b) hi) ⟨(Surd.neg_fit ha).1, (Surd.neg_fit hb).1, hh⟩
  have Hx : ((Box.point (vec (-a) (-b) hi)).ivs.x).Holds (-a.val) :=
    (Surd.val_neg a) ▸ H.1
  have Hy : ((Box.point (vec (-a) (-b) hi)).ivs.y).Holds (-b.val) :=
    (Surd.val_neg b) ▸ H.2.1
  have lz : lo.val ≤ p 2 := by linarith
  have hz : p 2 ≤ hi.val := by linarith
  refine ⟨holds_between L.1 Hx hx, holds_between L.2.1 Hy hy, ?_, ?_⟩
  · show ((min (Box.point (vec a b lo)).lo.2.2 (Box.point (vec (-a) (-b) hi)).lo.2.2 : ℚ) : ℝ) ≤ p 2
    push_cast
    exact min_le_iff.2 (.inl (L.2.2.1.trans lz))
  · show p 2 ≤ ((max (Box.point (vec a b lo)).hi.2.2 (Box.point (vec (-a) (-b) hi)).hi.2.2 : ℚ) : ℝ)
    push_cast
    exact le_max_iff.2 (.inr (hz.trans H.2.2.2))

/-! ### Constructors that assign no box -/

/-- A half-space is assigned no box. -/
theorem halfSpace_boxed (n : P3) (d : Surd) : (halfSpace n d).Boxed := fun _ h => nomatch h

/-- The region inside a parabola is assigned no box. -/
theorem parabolic_boxed (a b c : P2) : (parabolic a b c).Boxed := by
  unfold parabolic
  dsimp only
  split_ifs
  · trivial
  · exact fun _ h => nomatch h

/-- A sector of a recipe inside its boxes is inside its boxes. -/
theorem sector_boxed {s : Solid} (cos sin : Surd) (hb : s.Boxed) : (s.sector cos sin).Boxed := by
  unfold sector
  split_ifs
  · trivial
  · exact hb
  · exact ⟨hb, fun _ h => nomatch h⟩
  · exact ⟨hb, fun _ h => nomatch h⟩

/-- A union of recipes inside their boxes is inside its boxes. -/
theorem unions_boxed : ∀ {l : List Solid}, (∀ s ∈ l, s.Boxed) → (unions l).Boxed
  | [], _ => fun _ h => nomatch h
  | [a], h => h a (List.mem_singleton_self a)
  | a :: _ :: _, h => ⟨h a (List.mem_cons_self ..), unions_boxed fun s m => h s (List.mem_cons_of_mem _ m)⟩

/-- A recipe inside its boxes, less recipes inside their boxes, is inside its boxes. -/
theorem cuts_boxed {a : Solid} {l : List Solid} (ha : a.Boxed) (hl : ∀ s ∈ l, s.Boxed) : (cuts a l).Boxed := by
  unfold cuts
  induction l generalizing a with
  | nil => exact ha
  | cons b rest ih =>
    exact ih (a := a \ b) ⟨ha, hl b (List.mem_cons_self ..)⟩ fun s m => hl s (List.mem_cons_of_mem _ m)

end Solid

/-! ### Convex hulls -/

/-- A fold that keeps some elements of a list keeps all that it has. -/
theorem keep_subset {α : Type} (keep : List α → α → Bool) : ∀ (l acc : List α),
    acc ⊆ l.foldl (fun acc s => if keep acc s then acc else s :: acc) acc
  | [], _ => fun _ h => h
  | s :: l, acc => fun x h => by
    refine keep_subset keep l _ ?_
    dsimp only
    split_ifs
    · exact h
    · exact List.mem_cons_of_mem _ h

/-- A fold that keeps some elements of a list keeps each element, or passes it over at a list that it keeps. -/
theorem keep_or {α : Type} (keep : List α → α → Bool) : ∀ (l acc : List α) {x : α}, x ∈ l →
    x ∈ l.foldl (fun acc s => if keep acc s then acc else s :: acc) acc ∨
      ∃ seen, keep seen x = true ∧ seen ⊆ l.foldl (fun acc s => if keep acc s then acc else s :: acc) acc
  | s :: l, acc, x, h => by
    rcases List.mem_cons.1 h with rfl | h
    · by_cases k : keep acc x = true
      · refine .inr ⟨acc, k, fun y hy => keep_subset keep l _ ?_⟩
        simp only [k, ↓reduceIte]
        exact hy
      · refine .inl (keep_subset keep l _ ?_)
        simp only [k]
        exact List.mem_cons_self ..
    · exact keep_or keep l _ h

/-- Both orders of two different elements of a list cannot be missing from its pairs. -/
theorem pairs_mem {α : Type} {p q : α} (ne : p ≠ q) : ∀ {l : List α}, p ∈ l → q ∈ l →
    (p, q) ∈ Brep.pairs l ∨ (q, p) ∈ Brep.pairs l
  | x :: rest, hp, hq => by
    simp only [Brep.pairs, List.mem_append, List.mem_map, Prod.mk.injEq]
    rcases List.mem_cons.1 hp with e | hp' <;> rcases List.mem_cons.1 hq with f | hq'
    · exact absurd (e.trans f.symm) ne
    · exact .inl (.inl ⟨q, hq', e.symm, rfl⟩)
    · exact .inr (.inl ⟨p, hp', f.symm, rfl⟩)
    · exact (pairs_mem ne hp' hq').imp .inr .inr

/-- A point that one of the boxes holds is in the box that joins them. -/
theorem joinBoxes_spec {v : V3 ℝ} {b : Box} (k : b.ivs.Rel Iv.Holds v) {l : List Box} {B : Box} (m : b ∈ l)
    (h : Solid.joinBoxes l = some B) : B.ivs.Rel Iv.Holds v := by
  have fold : ∀ (rest : List Box) (b0 : Box), b0.ivs.Rel Iv.Holds v ∨ b ∈ rest →
      (rest.foldl Box.join b0).ivs.Rel Iv.Holds v := by
    intro rest
    induction rest with
    | nil => intro b0 h; exact h.resolve_right (by simp)
    | cons c rest ih =>
      intro b0 h
      refine ih _ ?_
      rcases h with h | h
      · exact .inl (Solid.join_spec (.inl h))
      · rcases List.mem_cons.1 h with rfl | h
        · exact .inl (Solid.join_spec (.inr k))
        · exact .inr h
  cases l with
  | nil => cases h
  | cons b0 rest =>
    simp only [Solid.joinBoxes, Option.some.injEq] at h
    subst h
    refine fold rest b0 ?_
    rcases List.mem_cons.1 m with rfl | m
    · exact .inl k
    · exact .inr m

/-- The sign of a real number that is at most zero is at most zero, as an integer. -/
theorem sign_cast_nonpos {v : ℝ} (h : v ≤ 0) : ((SignType.sign v : SignType) : ℤ) ≤ 0 := by
  rcases h.lt_or_eq with l | e
  · rw [sign_neg l]; simp
  · rw [e]; simp

/-- The sign of a real number that is at least zero is at least zero, as an integer. -/
theorem sign_cast_nonneg {v : ℝ} (h : 0 ≤ v) : 0 ≤ ((SignType.sign v : SignType) : ℤ) := by
  rcases h.lt_or_eq with l | e
  · rw [_root_.sign_pos l]; simp
  · rw [← e]; simp

/-- A point of the hull of points that are not all in one plane is on the side of each plane that all the points are
on. -/
theorem hull_below {points : List P3} (fit : ∀ p ∈ points, p.Fit) (hs : Solid.solidly points = true) {y : R3}
    (hy : y ∈ (Solid.hull points).body) {n : V3 ℝ} {d : ℝ} (below : ∀ p ∈ points, n.dot p.real ≤ d) :
    n.dot (V3.at_ y) ≤ d := by
  set pts := points.foldl (fun acc p => if acc.any (fun q => decide (q = p)) then acc else p :: acc) ([] : List P3)
    with hpts
  have sub : ∀ x ∈ pts, x ∈ points := fun x m =>
    (mem_keep (fun acc p => acc.any fun q => decide (q = p)) points [] m).resolve_left (by simp)
  have sup : ∀ x ∈ points, x ∈ pts := fun x m => keep_all points [] (.inr m)
  have fit' : ∀ x ∈ pts, x.Fit := fun x m => fit x (sub x m)
  have dsub : ∀ a b c : V3 ℝ, a.dot (b - c) = a.dot b - a.dot c := fun a b c => by
    simp only [V3.dot, sub_x, sub_y, sub_z]; ring
  -- No plane holds all the points.
  obtain ⟨a, ma, b, mb, c, mc, e, me, det⟩ := solidly_spec fit hs
  have nf : ∀ m c' : V3 ℝ, (∀ x ∈ pts.map V3.real, m.dot (x - c') = 0) → m.x = 0 ∧ m.y = 0 ∧ m.z = 0 := by
    intro m c' h
    have d : ∀ x ∈ points, m.dot (x.real - a.real) = 0 := fun x mx => by
      have h1 := h x.real (List.mem_map_of_mem (sup x mx))
      have h2 := h a.real (List.mem_map_of_mem (sup a ma))
      rw [dsub] at h1 h2 ⊢
      linarith
    exact eq_zero_of_dot_eq_zero det (d b mb) (d c mc) (d e me)
  -- The planes of the hull, before the kernel drops those it has already.
  set cand : P3 → P3 → P3 → Option Surf := fun p q r =>
    let n := (q - p).cross (r - p)
    if n.isZero then none else
      let d := n.dot p
      let s := pts.map fun x => (n.dot x - d).sign
      if s.all (· ≤ 0) then some (Surf.plane n d) else if s.all (· ≥ 0) then some (.plane (-n) (-d)) else none
    with hcand
  set planes := (Brep.pairs pts).flatMap fun (p, q) => pts.filterMap fun r => cand p q r with hplanes
  set kept := planes.foldl (fun acc s => if acc.any fun t => t.same s = some false then acc else s :: acc) []
    with hkept
  have form : Solid.hull points = .prim (kept.map (·, false)) (Solid.joinBoxes (pts.map Box.point)) := rfl
  rw [form] at hy
  have inside : ∀ t ∈ kept, t.sideAt (V3.at_ y) ≤ 0 := fun t mt => by
    have := hy (t, false) (List.mem_map_of_mem mt)
    simpa using this
  by_contra above
  obtain ⟨p, hp, q, hq, r, hr, N0, alt⟩ := exists_facet nf (fun x hx => by
    obtain ⟨x', mx', rfl⟩ := List.mem_map.1 hx
    exact below x' (sub x' mx')) (not_le.1 above)
  obtain ⟨p, mp, rfl⟩ := List.mem_map.1 hp
  obtain ⟨q, mq, rfl⟩ := List.mem_map.1 hq
  obtain ⟨r, mr, rfl⟩ := List.mem_map.1 hr
  -- A plane through three of the points, with the pair that spans it in the kernel's order, cuts the point off.
  have cut : ∀ p ∈ pts, ∀ q ∈ pts, (p, q) ∈ Brep.pairs pts →
      ((q.real - p.real).cross (r.real - p.real)).dot ((q.real - p.real).cross (r.real - p.real)) ≠ 0 →
      ((∀ x ∈ pts.map V3.real, ((q.real - p.real).cross (r.real - p.real)).dot (x - p.real) ≤ 0) ∧
          0 < ((q.real - p.real).cross (r.real - p.real)).dot (V3.at_ y - p.real) ∨
        (∀ x ∈ pts.map V3.real, 0 ≤ ((q.real - p.real).cross (r.real - p.real)).dot (x - p.real)) ∧
          ((q.real - p.real).cross (r.real - p.real)).dot (V3.at_ y - p.real) < 0) → False := by
    intro p mp q mq mpq N0 alt
    have fp := fit' p mp
    have nkf : ((q - p).cross (r - p)).Fit := fit_cross (fit_sub3 (fit' q mq) fp) (fit_sub3 (fit' r mr) fp)
    have nkr : ((q - p).cross (r - p)).real = (q.real - p.real).cross (r.real - p.real) := by
      rw [real_cross (fit_sub3 (fit' q mq) fp) (fit_sub3 (fit' r mr) fp), real_sub3, real_sub3]
    have dkf := fit_dot nkf fp
    have dkv : (((q - p).cross (r - p)).dot p).val = ((q.real - p.real).cross (r.real - p.real)).dot p.real := by
      rw [real_dot nkf fp, nkr]
    have v : ∀ x ∈ pts, ((((q - p).cross (r - p)).dot x - ((q - p).cross (r - p)).dot p).sign : ℤ) =
        ((SignType.sign (((q.real - p.real).cross (r.real - p.real)).dot (x.real - p.real)) : SignType) : ℤ) := by
      intro x mx
      rw [Surd.sign_spec (Surd.sub_fit (fit_dot nkf (fit' x mx)) dkf).1, Surd.val_sub, real_dot nkf (fit' x mx), dkv,
        nkr, dsub]
    have nz : ((q - p).cross (r - p)).isZero = false := by
      rw [Bool.eq_false_iff]
      intro z
      exact N0 (by rw [← nkr]; exact (isZero_dot nkf).1 z)
    -- The plane that the kernel makes for these three points.
    obtain ⟨n₀, d₀, fn, fd, mem, pos⟩ : ∃ (n₀ : P3) (d₀ : Surd), n₀.Fit ∧ d₀.Fit ∧ Surf.plane n₀ d₀ ∈ planes ∧
        0 < n₀.real.dot (V3.at_ y) - d₀.val := by
      rcases alt with ⟨le, lt⟩ | ⟨ge, gt⟩
      · have all : (pts.map fun x => (((q - p).cross (r - p)).dot x - ((q - p).cross (r - p)).dot p).sign).all
            (· ≤ 0) = true := by
          refine List.all_eq_true.2 fun s ms => ?_
          obtain ⟨x, mx, rfl⟩ := List.mem_map.1 ms
          rw [v x mx]
          exact decide_eq_true (sign_cast_nonpos (le _ (List.mem_map_of_mem mx)))
        refine ⟨_, _, nkf, dkf, List.mem_flatMap.2 ⟨(p, q), mpq, List.mem_filterMap.2 ⟨r, mr, ?_⟩⟩, ?_⟩
        · simp only [hcand, nz, Bool.false_eq_true, ↓reduceIte, all]
        · rw [dkv, nkr, ← dsub]; exact lt
      · have nall : (pts.map fun x => (((q - p).cross (r - p)).dot x - ((q - p).cross (r - p)).dot p).sign).all
            (· ≤ 0) = false := by
          rw [Bool.eq_false_iff]
          intro all
          refine N0 ?_
          obtain ⟨zx, zy, zz⟩ := nf _ p.real fun x hx => by
            obtain ⟨x, mx, rfl⟩ := List.mem_map.1 hx
            refine le_antisymm ?_ (ge _ (List.mem_map_of_mem mx))
            have := of_decide_eq_true (List.all_eq_true.1 all _ (List.mem_map_of_mem mx))
            rw [v x mx] at this
            exact sign_nonpos this
          simp only [V3.dot, zx, zy, zz]
          ring
        have all : (pts.map fun x => (((q - p).cross (r - p)).dot x - ((q - p).cross (r - p)).dot p).sign).all
            (· ≥ 0) = true := by
          refine List.all_eq_true.2 fun s ms => ?_
          obtain ⟨x, mx, rfl⟩ := List.mem_map.1 ms
          rw [v x mx]
          exact decide_eq_true (sign_cast_nonneg (ge _ (List.mem_map_of_mem mx)))
        refine ⟨_, _, fit_neg3 nkf, (Surd.neg_fit dkf).1, List.mem_flatMap.2 ⟨(p, q), mpq,
          List.mem_filterMap.2 ⟨r, mr, ?_⟩⟩, ?_⟩
        · simp only [hcand, nz, Bool.false_eq_true, ↓reduceIte, nall, all]
        · rw [real_neg3, Surd.val_neg, dkv, nkr]
          rw [dsub] at gt
          simp only [V3.dot] at gt ⊢
          linarith
    -- The kernel keeps that plane, or one with the same side.
    have out : ∀ t : Surf, t.sideAt (V3.at_ y) ≤ 0 → t ≠ .plane n₀ d₀ := by
      rintro _ h rfl
      rw [plane_side, Solid.sign_le] at h
      linarith
    rcases keep_or (fun acc s => acc.any fun t => t.same s = some false) planes [] mem with k | ⟨seen, k, ss⟩
    · exact out _ (inside _ k) rfl
    · obtain ⟨t, mt, same⟩ := List.any_eq_true.1 k
      have same := of_decide_eq_true same
      have mk := ss mt
      have mt' := (mem_keep (fun acc s => acc.any fun t => t.same s = some false) planes [] mk).resolve_left (by simp)
      obtain ⟨⟨p', q'⟩, mpq', h⟩ := List.mem_flatMap.1 mt'
      obtain ⟨r', mr', e'⟩ := List.mem_filterMap.1 h
      obtain ⟨n, d, rfl, nf', df', -⟩ := plane_of fit' (mem_pairs mpq').1 (mem_pairs mpq').2 mr' e'
      have side := same_plane nf' fn df' fd same (V3.at_ y)
      simp only [Bool.false_eq_true, ↓reduceIte, one_mul] at side
      have le := inside _ mk
      rw [← side, plane_side, Solid.sign_le] at le
      linarith
  have ne : p ≠ q := by
    rintro rfl
    refine N0 ?_
    simp only [V3.dot, V3.cross, sub_x, sub_y, sub_z]
    ring
  rcases pairs_mem ne mp mq with m | m
  · exact cut p mp q mq m N0 alt
  · refine cut q mq p mp m ?_ ?_
    · intro z
      refine N0 ?_
      simp only [V3.dot, V3.cross, sub_x, sub_y, sub_z] at z ⊢
      linear_combination z
    · simp only [facet_swap p.real q.real r.real]
      rcases alt with ⟨le, lt⟩ | ⟨ge, gt⟩
      · exact .inr ⟨fun x hx => by linarith [le x hx], by linarith⟩
      · exact .inl ⟨fun x hx => by linarith [ge x hx], by linarith⟩

/-- The convex hull of points that are not all in one plane lies inside its box. -/
theorem Solid.hull_boxed {points : List P3} (fit : ∀ p ∈ points, p.Fit) (hs : Solid.solidly points = true) :
    (Solid.hull points).Boxed := by
  have form : ∃ sides, Solid.hull points = .prim sides (Solid.joinBoxes
      ((points.foldl (fun acc p => if acc.any (fun q => decide (q = p)) then acc else p :: acc)
        ([] : List P3)).map Box.point)) := ⟨_, rfl⟩
  obtain ⟨sides, form⟩ := form
  have H := fun (y : R3) (hy : y ∈ (Solid.hull points).body) => @hull_below points fit hs y hy
  rw [form] at H ⊢
  intro B hB y hy
  have each : ∀ p ∈ points, B.ivs.Rel Iv.Holds p.real := fun p mp =>
    joinBoxes_spec (point_spec (fit p mp)) (List.mem_map_of_mem (keep_all points [] (.inr mp))) hB
  simp only [V3.Rel, Iv.Holds, Box.ivs] at each
  have x1 := H y hy (n := ⟨-1, 0, 0⟩) (d := -B.lo.1) fun p mp => by simp only [V3.dot]; linarith [(each p mp).1.1]
  have x2 := H y hy (n := ⟨1, 0, 0⟩) (d := B.hi.1) fun p mp => by simp only [V3.dot]; linarith [(each p mp).1.2]
  have y1 := H y hy (n := ⟨0, -1, 0⟩) (d := -B.lo.2.1) fun p mp => by
    simp only [V3.dot]; linarith [(each p mp).2.1.1]
  have y2 := H y hy (n := ⟨0, 1, 0⟩) (d := B.hi.2.1) fun p mp => by simp only [V3.dot]; linarith [(each p mp).2.1.2]
  have z1 := H y hy (n := ⟨0, 0, -1⟩) (d := -B.lo.2.2) fun p mp => by
    simp only [V3.dot]; linarith [(each p mp).2.2.1]
  have z2 := H y hy (n := ⟨0, 0, 1⟩) (d := B.hi.2.2) fun p mp => by simp only [V3.dot]; linarith [(each p mp).2.2.2]
  simp only [V3.dot] at x1 x2 y1 y2 z1 z2
  simp only [Set.mem_ofPred_eq, V3.Rel, Iv.Holds, Box.ivs]
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-! ### Extruded and revolved outlines -/

namespace Solid

/-- An extruded outline is inside its boxes, when each convex part that the kernel makes of the outline has three
points that are not on one line. -/
theorem extrude_boxed {outline : List P2} {lo hi : Surd} (fit : ∀ p ∈ outline, p.1.Fit ∧ p.2.Fit) (hl : lo.Fit)
    (hh : hi.Fit) (turn : ∀ part ∈ convexParts outline.length (ccw outline),
      ∃ a ∈ part, ∃ b ∈ part, ∃ c ∈ part, left a b c ≠ 0) : (extrude outline lo hi).Boxed := by
  have z : (0 : Surd).Fit := Surd.fit_ofRat 0
  have z0 : (0 : Surd).val = 0 := Surd.val_nil
  have o1 : (1 : Surd).val = 1 := Surd.val_one
  have o : (1 : Surd).Fit := Surd.fit_ofRat 1
  unfold extrude
  split_ifs
  · trivial
  · trivial
  refine unions_boxed fun s ms => ?_
  obtain ⟨part, mp, rfl⟩ := List.mem_map.1 ms
  obtain ⟨fp, conv⟩ := convexParts_spec kept_fit (fun p m => fit p (mem_of_mem_ccw m)) part mp
  intro B hB y hy
  have hB : joinBoxes (part.map fun p => (Box.point (vec p.1 p.2 lo)).join (Box.point (vec p.1 p.2 hi))) = some B := hB
  have each : ∀ p ∈ part, B.ivs.Rel Iv.Holds (vec p.1 p.2 lo).real ∧ B.ivs.Rel Iv.Holds (vec p.1 p.2 hi).real :=
    fun p m => ⟨joinBoxes_spec (join_spec (.inl (point_spec ⟨(fp p m).1, (fp p m).2, hl⟩)))
        (List.mem_map.2 ⟨p, m, rfl⟩) hB,
      joinBoxes_spec (join_spec (.inr (point_spec ⟨(fp p m).1, (fp p m).2, hh⟩))) (List.mem_map.2 ⟨p, m, rfl⟩) hB⟩
  simp only [V3.Rel, Iv.Holds, Box.ivs, V3.real, vec] at each
  have top : (vec 0 0 1).real.dot (V3.at_ y) - hi.val ≤ 0 :=
    (sign_le _).1 (hy (.plane (vec 0 0 1) hi, false) (by simp))
  have bot : (vec 0 0 (-1)).real.dot (V3.at_ y) - (-lo).val ≤ 0 :=
    (sign_le _).1 (hy (.plane (vec 0 0 (-1)) (-lo), false) (by simp))
  simp only [V3.dot, V3.real, vec, Surd.val_neg, z0, o1] at top bot
  have side : ∀ s ∈ sides part, 0 ≤ cross2 (pt2 s.1) (pt2 s.2) ((V3.at_ y).x, (V3.at_ y).y) := fun s ms => by
    obtain ⟨fa, fb⟩ := (fun m => (⟨fp _ m.1, fp _ m.2⟩ : (s.1.1.Fit ∧ s.1.2.Fit) ∧ s.2.1.Fit ∧ s.2.2.Fit))
      (mem_of_mem_sides ms)
    by_cases e : (s.1 != s.2) = true
    · have w : (vec (s.2.2 - s.1.2) (s.1.1 - s.2.1) 0).real.dot (V3.at_ y) -
          ((vec (s.2.2 - s.1.2) (s.1.1 - s.2.1) 0).dot (vec s.1.1 s.1.2 0)).val ≤ 0 :=
        (sign_le _).1 (hy (.plane (vec (s.2.2 - s.1.2) (s.1.1 - s.2.1) 0)
          ((vec (s.2.2 - s.1.2) (s.1.1 - s.2.1) 0).dot (vec s.1.1 s.1.2 0)), false)
          (List.mem_append_left _ (List.mem_map.2 ⟨s, List.mem_filter.2 ⟨ms, e⟩, rfl⟩)))
      rw [real_dot ⟨(Surd.sub_fit fb.2 fa.2).1, (Surd.sub_fit fa.1 fb.1).1, z⟩ ⟨fa.1, fa.2, z⟩] at w
      simp only [V3.dot, V3.real, vec, Surd.val_sub, z0] at w
      simp only [cross2, pt2]
      linarith
    · have e1 : (s.1 == s.2) = true := by
        cases h : s.1 == s.2
        · exact absurd (by simp [bne, h]) e
        · rfl
      have e2 : (s.1.1 == s.2.1 && s.1.2 == s.2.2) = true := e1
      rw [Bool.and_eq_true] at e2
      have h1 := (Surd.beq_spec fa.1 fb.1).1 e2.1
      have h2 := (Surd.beq_spec fa.2 fb.2).1 e2.2
      have : cross2 (pt2 s.1) (pt2 s.2) ((V3.at_ y).x, (V3.at_ y).y) = 0 := by
        simp only [cross2, pt2, h1, h2, sub_self, zero_mul]
      exact this.ge
  obtain ⟨a, ma, -⟩ := turn part mp
  have xy := part_in_box fp conv (turn part mp) side fun p m => ⟨(each p m).1.1, (each p m).1.2.1⟩
  have za := each a ma
  simp only [Set.mem_ofPred_eq, V3.Rel, Iv.Holds, Box.ivs]
  exact ⟨xy.1, xy.2, by linarith [za.1.2.2.1], by linarith [za.2.2.2.2]⟩

/-- A point in the region that the kernel revolves a side into is on the left of the side, or on it, when it is taken
to the half-plane of the outline by its distance `ρ` from the axis. The kernel makes no region of a vertical side
that is not in front of the axis. So we ask that such a side goes down. -/
theorem turnedSide_spec {a b : P2} (fa : a.1.Fit ∧ a.2.Fit) (fb : b.1.Fit ∧ b.2.Fit) {v : V3 ℝ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (e : ρ * ρ = v.x * v.x + v.y * v.y)
    (h : ∀ s, turnedSide a b = some s → if s.2 then ¬ s.1.sideAt v ≤ 0 else s.1.sideAt v ≤ 0)
    (up : a.1.val = b.1.val → a.1.val ≤ 0 → b.2.val ≤ a.2.val) : 0 ≤ cross2 (pt2 a) (pt2 b) (ρ, v.z) := by
  have z : (0 : Surd).Fit := Surd.fit_ofRat 0
  have z0 : (0 : Surd).val = 0 := Surd.val_nil
  have o1 : (1 : Surd).val = 1 := Surd.val_one
  have o : (1 : Surd).Fit := Surd.fit_ofRat 1
  have fα := (Surd.sub_fit fb.2 fa.2).1
  have fβ := (Surd.sub_fit fa.1 fb.1).1
  have vα : (b.2 - a.2).val = b.2.val - a.2.val := Surd.val_sub ..
  have vβ : (a.1 - b.1).val = a.1.val - b.1.val := Surd.val_sub ..
  have fγ := (Surd.add_fit (Surd.mul_fit fα fa.1).1 (Surd.mul_fit fβ fa.2).1).1
  have vγ : ((b.2 - a.2) * a.1 + (a.1 - b.1) * a.2).val =
      (b.2.val - a.2.val) * a.1.val + (a.1.val - b.1.val) * a.2.val := by
    rw [Surd.val_add, Surd.val_mul fα.real fa.1.real, Surd.val_mul fβ.real fa.2.real, vα, vβ]
  simp only [cross2, pt2]
  unfold turnedSide at h
  dsimp only at h
  by_cases α0 : (b.2 - a.2).isZero = true
  · have A := (Surd.isZero_spec fα).1 α0
    rw [vα] at A
    have hA : b.2.val = a.2.val := by linarith
    by_cases β0 : (a.1 - b.1).isZero = true
    · have B := (Surd.isZero_spec fβ).1 β0
      rw [vβ] at B
      have hB : b.1.val = a.1.val := by linarith
      rw [hA, hB]
      linarith
    · have w : (vec 0 0 (a.1 - b.1)).real.dot v - ((b.2 - a.2) * a.1 + (a.1 - b.1) * a.2).val ≤ 0 :=
        (sign_le _).1 (h (.plane (vec 0 0 (a.1 - b.1)) ((b.2 - a.2) * a.1 + (a.1 - b.1) * a.2), false)
          (by simp only [α0, β0, Bool.false_eq_true, ↓reduceIte]))
      simp only [V3.dot, V3.real, vec, z0, vγ, vβ] at w
      rw [hA] at w ⊢
      linarith
  · have A : b.2.val - a.2.val ≠ 0 := fun n => α0 ((Surd.isZero_spec fα).2 (vα ▸ n))
    by_cases β0 : (a.1 - b.1).isZero = true
    · have B := (Surd.isZero_spec fβ).1 β0
      rw [vβ] at B
      have hB : b.1.val = a.1.val := by linarith
      by_cases neg : a.1.sign ≤ 0
      · have n := sign_cast_nonpos_iff.1 (Surd.sign_spec fa.1 ▸ neg)
        have := mul_nonneg (sub_nonneg.2 (up hB.symm n)) (sub_nonneg.2 (n.trans hρ))
        rw [hB]
        linarith
      · have pos : 0 < a.1.val := by
          by_contra n
          exact neg (Surd.sign_spec fa.1 ▸ sign_cast_nonpos_iff.2 (not_lt.1 n))
        have P : (Surf.cyl (vec 0 0 0) (vec 0 0 1) (a.1 * a.1)).poly v = ρ * ρ - a.1.val * a.1.val := by
          rw [poly_cyl ⟨z, z, o⟩, Surd.val_mul fa.1.real fa.1.real, e]
          simp only [V3.dot, V3.real, vec, sub_x, sub_y, sub_z, z0, o1]
          ring
        have w := h (.cyl (vec 0 0 0) (vec 0 0 1) (a.1 * a.1), decide ((b.2 - a.2).sign < 0))
          (by simp only [α0, β0, neg, ↓reduceIte, Bool.false_eq_true])
        rw [hB]
        by_cases flag : (b.2 - a.2).sign < 0
        · have αn := (sign_lt fα).1 flag
          rw [vα] at αn
          simp only [flag, decide_true, ↓reduceIte] at w
          have w : 0 < ρ * ρ - a.1.val * a.1.val := P ▸ not_le.1 fun n => w ((sign_le _).2 n)
          have : a.1.val < ρ := by
            by_contra n
            linarith [mul_self_le_mul_self hρ (not_lt.1 n)]
          nlinarith [mul_pos (sub_pos.2 this) (neg_pos.2 αn)]
        · have αp : 0 < b.2.val - a.2.val :=
            lt_of_le_of_ne (not_lt.1 fun n => flag ((sign_lt fα).2 (vα ▸ n))) A.symm
          simp only [flag, decide_false, Bool.false_eq_true, ↓reduceIte] at w
          have w : ρ * ρ - a.1.val * a.1.val ≤ 0 := P ▸ (sign_le _).1 w
          have : ρ ≤ a.1.val := by
            by_contra n
            linarith [mul_self_lt_mul_self pos.le (not_le.1 n)]
          nlinarith [mul_nonneg (sub_nonneg.2 this) αp.le]
    · have B : a.1.val - b.1.val ≠ 0 := fun n => β0 ((Surd.isZero_spec fβ).2 (vβ ▸ n))
      have kv := Surd.div_spec fβ fα
      have gv := Surd.div_spec fγ fβ
      rw [vα, vβ] at kv
      rw [vγ, vβ] at gv
      obtain ⟨T, hT⟩ : ∃ T : ℝ, T = ((b.2.val - a.2.val) * a.1.val + (a.1.val - b.1.val) * a.2.val -
        (a.1.val - b.1.val) * v.z) / (b.2.val - a.2.val) := ⟨_, rfl⟩
      have Tα : T * (b.2.val - a.2.val) = (b.2.val - a.2.val) * a.1.val + (a.1.val - b.1.val) * a.2.val -
          (a.1.val - b.1.val) * v.z := by rw [hT, div_mul_cancel₀ _ A]
      have D : (vec 0 0 (-((a.1 - b.1) / (b.2 - a.2)))).real.dot
          (v - (vec 0 0 (((b.2 - a.2) * a.1 + (a.1 - b.1) * a.2) / (a.1 - b.1))).real) = T := by
        simp only [V3.dot, V3.real, vec, sub_x, sub_y, sub_z, z0, Surd.val_neg, kv.2, gv.2]
        rw [hT]
        field_simp
        ring
      have P : (Surf.cone (vec 0 0 (((b.2 - a.2) * a.1 + (a.1 - b.1) * a.2) / (a.1 - b.1)))
          (vec 0 0 (-((a.1 - b.1) / (b.2 - a.2)))) ((a.1 - b.1) / (b.2 - a.2) * ((a.1 - b.1) / (b.2 - a.2)))).poly v =
            ρ * ρ - T * T := by
        rw [poly_cone ⟨z, z, (Surd.neg_fit kv.1).1⟩ (Surd.mul_fit kv.1 kv.1).1, Surd.val_mul kv.1.real kv.1.real, e]
        simp only [V3.dot, V3.real, vec, sub_x, sub_y, sub_z, z0, Surd.val_neg, kv.2, gv.2]
        rw [hT]
        field_simp
        ring
      have S : (Surf.cone (vec 0 0 (((b.2 - a.2) * a.1 + (a.1 - b.1) * a.2) / (a.1 - b.1)))
          (vec 0 0 (-((a.1 - b.1) / (b.2 - a.2)))) ((a.1 - b.1) / (b.2 - a.2) * ((a.1 - b.1) / (b.2 - a.2)))).sideAt v =
            if T < 0 then 1 else SignType.sign (ρ * ρ - T * T) := by
        rw [← P, ← D]
        rfl
      have w := h (.cone (vec 0 0 (((b.2 - a.2) * a.1 + (a.1 - b.1) * a.2) / (a.1 - b.1)))
          (vec 0 0 (-((a.1 - b.1) / (b.2 - a.2)))) ((a.1 - b.1) / (b.2 - a.2) * ((a.1 - b.1) / (b.2 - a.2))),
          decide ((b.2 - a.2).sign < 0)) (by simp only [α0, β0, Bool.false_eq_true, ↓reduceIte])
      rw [S] at w
      by_cases flag : (b.2 - a.2).sign < 0
      · have αn := (sign_lt fα).1 flag
        rw [vα] at αn
        simp only [flag, decide_true, ↓reduceIte] at w
        have : T < ρ := by
          by_contra n
          have n := not_lt.1 n
          refine w ?_
          simp only [not_lt.2 (hρ.trans n), ↓reduceIte]
          exact (sign_le _).2 (by linarith [mul_self_le_mul_self hρ n])
        nlinarith [mul_pos (sub_pos.2 this) (neg_pos.2 αn)]
      · have αp : 0 < b.2.val - a.2.val :=
          lt_of_le_of_ne (not_lt.1 fun n => flag ((sign_lt fα).2 (vα ▸ n))) A.symm
        simp only [flag, decide_false, Bool.false_eq_true, ↓reduceIte] at w
        split_ifs at w with Tn
        · exact absurd w (by decide)
        have w := (sign_le _).1 w
        have : ρ ≤ T := by
          by_contra n
          linarith [mul_self_lt_mul_self (not_lt.1 Tn) (not_le.1 n)]
        nlinarith [mul_nonneg (sub_nonneg.2 this) αp.le]

/-- A revolved outline is inside its boxes, when no point of the outline is behind the axis and each convex part that
the kernel makes of the outline has three points that are not on one line. -/
theorem revolve_boxed {outline : List P2} (fit : ∀ p ∈ outline, p.1.Fit ∧ p.2.Fit)
    (front : ∀ p ∈ outline, 0 ≤ p.1.val) (turn : ∀ part ∈ convexParts outline.length (ccw outline),
      ∃ a ∈ part, ∃ b ∈ part, ∃ c ∈ part, left a b c ≠ 0) : (revolve outline).Boxed := by
  unfold revolve
  split_ifs
  · trivial
  refine unions_boxed fun s ms => ?_
  obtain ⟨part, mp, rfl⟩ := List.mem_map.1 ms
  obtain ⟨hp, conv⟩ := convexParts_spec kept_nonneg
    (fun p m => ⟨fit p (mem_of_mem_ccw m), front p (mem_of_mem_ccw m)⟩) part mp
  have fp : ∀ p ∈ part, p.1.Fit ∧ p.2.Fit := fun p m => (hp p m).1
  intro B hB y hy
  have each : ∀ p ∈ part, B.ivs.Rel Iv.Holds (vec p.1 p.1 p.2).real ∧
      B.ivs.Rel Iv.Holds (vec (-p.1) (-p.1) p.2).real := fun p m =>
    ⟨joinBoxes_spec (join_spec (.inl (point_spec ⟨(fp p m).1, (fp p m).1, (fp p m).2⟩)))
        (List.mem_map.2 ⟨p, m, rfl⟩) hB,
      joinBoxes_spec (join_spec (.inr (point_spec
        ⟨(Surd.neg_fit (fp p m).1).1, (Surd.neg_fit (fp p m).1).1, (fp p m).2⟩))) (List.mem_map.2 ⟨p, m, rfl⟩) hB⟩
  simp only [V3.Rel, Iv.Holds, Box.ivs, V3.real, vec, Surd.val_neg] at each
  -- The distance of the point from the axis.
  obtain ⟨ρ, hρ, e⟩ : ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ * ρ = (V3.at_ y).x * (V3.at_ y).x + (V3.at_ y).y * (V3.at_ y).y :=
    ⟨_, Real.sqrt_nonneg _, Real.mul_self_sqrt (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _))⟩
  have side : ∀ s ∈ sides part, 0 ≤ cross2 (pt2 s.1) (pt2 s.2) (ρ, (V3.at_ y).z) := fun s ms => by
    have m := mem_of_mem_sides ms
    refine turnedSide_spec (fp _ m.1) (fp _ m.2) hρ e (fun t ht => hy t (List.mem_filterMap.2 ⟨s, ms, ht⟩))
      fun e1 n => ?_
    -- A vertical side that goes up on the axis has the part on the axis.
    by_contra k
    have k := not_le.1 k
    obtain ⟨a, ma, b, mb, c, mc, ne⟩ := turn part mp
    have zero : ∀ c ∈ part, c.1.val = 0 := fun c mc => by
      have h := cross2_nonneg_of_turns fp conv ms mc
      simp only [cross2, pt2] at h
      rw [← e1] at h
      have le : c.1.val - s.1.1.val ≤ 0 := by
        by_contra q
        nlinarith [mul_pos (sub_pos.2 k) (not_le.1 q)]
      exact le_antisymm (by linarith) (hp c mc).2
    refine cross2_ne_zero_of_left (fp _ ma) (fp _ mb) (fp _ mc) ne ?_
    simp only [cross2, pt2, zero a ma, zero b mb, zero c mc]
    ring
  have r1 := part_below fp conv (turn part mp) side (α := 1) (β := 0) (M := B.hi.1) fun p m => by
    linarith [(each p m).1.1.2]
  have r2 := part_below fp conv (turn part mp) side (α := 1) (β := 0) (M := -B.lo.1) fun p m => by
    linarith [(each p m).2.1.1]
  have r3 := part_below fp conv (turn part mp) side (α := 1) (β := 0) (M := B.hi.2.1) fun p m => by
    linarith [(each p m).1.2.1.2]
  have r4 := part_below fp conv (turn part mp) side (α := 1) (β := 0) (M := -B.lo.2.1) fun p m => by
    linarith [(each p m).2.2.1.1]
  have z1 := part_below fp conv (turn part mp) side (α := 0) (β := -1) (M := -B.lo.2.2) fun p m => by
    linarith [(each p m).1.2.2.1]
  have z2 := part_below fp conv (turn part mp) side (α := 0) (β := 1) (M := B.hi.2.2) fun p m => by
    linarith [(each p m).1.2.2.2]
  have x1 : (V3.at_ y).x ≤ ρ := by
    by_contra q
    linarith [mul_self_lt_mul_self hρ (not_le.1 q), mul_self_nonneg (V3.at_ y).y]
  have x2 : -ρ ≤ (V3.at_ y).x := by
    by_contra q
    linarith [mul_self_lt_mul_self hρ (lt_neg_of_lt_neg (not_le.1 q)), mul_self_nonneg (V3.at_ y).y]
  have y1 : (V3.at_ y).y ≤ ρ := by
    by_contra q
    linarith [mul_self_lt_mul_self hρ (not_le.1 q), mul_self_nonneg (V3.at_ y).x]
  have y2 : -ρ ≤ (V3.at_ y).y := by
    by_contra q
    linarith [mul_self_lt_mul_self hρ (lt_neg_of_lt_neg (not_le.1 q)), mul_self_nonneg (V3.at_ y).x]
  simp only [Set.mem_ofPred_eq, V3.Rel, Iv.Holds, Box.ivs]
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, by linarith, by linarith⟩

/-- `revolve_boxed`, with the kernel's sign of a number as the condition that no point is behind the axis. This
form of the condition can be decided. -/
theorem revolve_boxed_of_sign {outline : List P2} (fit : ∀ p ∈ outline, p.1.Fit ∧ p.2.Fit)
    (front : ∀ p ∈ outline, 0 ≤ p.1.sign) (turn : ∀ part ∈ convexParts outline.length (ccw outline),
      ∃ a ∈ part, ∃ b ∈ part, ∃ c ∈ part, left a b c ≠ 0) : (revolve outline).Boxed :=
  revolve_boxed fit (fun p m => sign_cast_nonneg_iff.1 (Surd.sign_spec (fit p m).1 ▸ front p m)) turn

end Solid

namespace Spec

theorem frustumBoxed_holds : frustumBoxed := fun _ _ _ _ hp hq hr hs => Solid.frustum_boxed hp hq hr hs

theorem ellipticCylinderBoxed_holds : ellipticCylinderBoxed := fun _ _ _ _ ha hb hl hh =>
  Solid.ellipticCylinder_boxed ha hb hl hh

theorem placedBoxed_holds : placedBoxed := fun _ _ _ _ _ _ hs ho hi hj hk h hb =>
  Solid.placed_boxed hs ho hi hj hk h hb

theorem hullBoxed_holds : hullBoxed := fun _ hp hs => Solid.hull_boxed hp hs

/-- The statement for `slidHull` follows from that for `hull`: a slid hull is a hull. -/
theorem slidHullBoxed_of_hullBoxed (h : hullBoxed) : slidHullBoxed := fun points d hp hd hs =>
  h _ (fun p m => by
    rcases List.mem_append.1 m with m | m
    · exact hp p m
    · obtain ⟨q, mq, rfl⟩ := List.mem_map.1 m
      exact fit_add3 (hp q mq) hd) hs

theorem slidHullBoxed_holds : slidHullBoxed := slidHullBoxed_of_hullBoxed hullBoxed_holds

/-- The statement for `extrude` follows from that for the parts of an outline. -/
theorem extrudeBoxed_of_partsTurn (h : partsTurn) : extrudeBoxed := fun outline lo hi fit hl hh simple => by
  cases area : (Solid.twiceArea outline).isZero with
  | true =>
    unfold Solid.extrude
    simp only [area, ↓reduceIte]
    split_ifs <;> trivial
  | false => exact Solid.extrude_boxed fit hl hh (h outline fit simple area)

/-- The statement for `revolve` follows from that for the parts of an outline. -/
theorem revolveBoxed_of_partsTurn (h : partsTurn) : revolveBoxed := fun outline fit front simple => by
  cases area : (Solid.twiceArea outline).isZero with
  | true =>
    unfold Solid.revolve
    simp only [area, ↓reduceIte]
    trivial
  | false => exact Solid.revolve_boxed fit front (h outline fit simple area)

end Spec

end LeanKernel
