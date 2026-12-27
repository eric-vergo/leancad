import LeanKernel.Copies
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Proofs.Bare
import Proofs.Bodies
import Proofs.Degrees
import Proofs.Marks
import Proofs.Names
import Proofs.Regular
import Proofs.Rotations
import Proofs.Similar
import Proofs.Slant

/-!
# Mirrored parts and patterns of copies

In this file we prove what the features that repeat something make: a copy is the image of the part by an isometry of
space, which may be a reflection, so it has the volume of the part; the mirror image at a plane is the image by the
reflection in that plane; and copies that share no volume have together as many times the volume as there are copies.

That a placement by a left-handed frame is a mirror image is in `Spec.placedRegular_holds` (`Proofs/Similar.lean`), which
all of this rests on.

## Main definitions

* `LeanKernel.mirrorAt`: the reflection of space in the plane through a point square to a vector.
* `LeanKernel.Pattern.Fit`: the numbers of a pattern are fit.

## Main statements

* `LeanKernel.Spec.copyPlaced`: a copy is the image of the part by an isometry.
* `LeanKernel.Spec.mirrorImage`: the mirror image of a part is its image by the reflection, of the same volume.
* `LeanKernel.Spec.mirrorJoined`: a part joined to its mirror image is the union of the two sets.
* `LeanKernel.Spec.copiedVolume`: joined copies that share no volume have the volume of the part, times their number.
* `LeanKernel.Spec.cutCopiesPoints`: a part with copies of a tool cut away is the part less the images of the tool.
* `LeanKernel.Spec.copiedBodies`, `LeanKernel.Spec.mirroredBodies`: a pattern or a mirror of bodies gives these and copies of them.

Each is a `Prop`, proved by the theorem named after it with `_holds`.

## Tags

mirror, reflection, isometry, pattern, copy, volume
-/

open MeasureTheory Set

namespace LeanKernel

/-- The reflection of space in the plane through `o` square to `n`. -/
noncomputable def mirrorAt (o n x : Space) : Space := o + (ℝ ∙ n)ᗮ.reflection (x - o)

/-- The numbers of the frame of a copy are fit. -/
def Copy.Fit (c : Copy) : Prop := c.o.Fit ∧ c.i.Fit ∧ c.j.Fit ∧ c.k.Fit

/-- The numbers of a pattern are fit. -/
def Pattern.Fit : Pattern → Prop
  | .along dir distance _ dir2 distance2 _ => dir.Fit ∧ distance.Fit ∧ dir2.Fit ∧ distance2.Fit
  | .around axis _ _ => axis.point.Fit ∧ axis.dir.Fit
  | .mirror plane => plane.o.Fit ∧ plane.k.Fit
  | .sixWays centre => centre.Fit
  | .turns _ _ centre => centre.Fit

namespace Spec

/-- A copy is the image of the solid by an isometry of space, and so are its regularized set, and it has the same volume. -/
def copyPlaced : Prop := ∀ (c : Copy) (s t : Solid), c.Fit → s.Fit → c.place s = .ok t →
  ∃ e : Space ≃ᵢ Space, t.points = e '' s.points ∧ t.regular = e '' s.regular ∧
    MeasureTheory.volume t.regular = MeasureTheory.volume s.regular

/-- The mirror image of a part at a plane is its image by the reflection in the plane, and has the same volume. -/
def mirrorImage : Prop := ∀ (s t : Solid) (plane : FaceFrame) (f : String), s.Fit → plane.o.Fit → plane.k.Fit →
  s.mirrored plane false f = .ok t →
    t.points = mirrorAt plane.o.toSpace plane.k.toSpace '' s.points ∧
    t.regular = mirrorAt plane.o.toSpace plane.k.toSpace '' s.regular ∧
    MeasureTheory.volume t.regular = MeasureTheory.volume s.regular

/-- A part joined to its mirror image is the union of its set and the image of that by the reflection. For a tame recipe the
same holds of the regularized sets. -/
def mirrorJoined : Prop := ∀ (s t : Solid) (plane : FaceFrame) (f : String), s.Fit → plane.o.Fit → plane.k.Fit →
  s.mirrored plane true f = .ok t →
    t.points = s.points ∪ mirrorAt plane.o.toSpace plane.k.toSpace '' s.points ∧
    (s.Tame → t.Tame → t.regular = s.regular ∪ mirrorAt plane.o.toSpace plane.k.toSpace '' s.regular)

/-- Joined copies of a part are the union of its images by isometries of space, one for each copy that is not left out. Where no two
of them share volume, they have the MeasureTheory.volume of the part times their number. -/
def copiedVolume : Prop := ∀ (s t : Solid) (p : Pattern) (without : List String) (f : String), s.Fit → p.Fit →
  s.copied p without f = .ok t →
    ∃ (c : List Copy) (l : List (Space ≃ᵢ Space)), p.copiesFor s without = .ok c ∧ l.length = c.length ∧
      t.points = {x | ∃ e ∈ l, x ∈ e '' s.points} ∧
      (l.Pairwise (fun e g : Space ≃ᵢ Space => MeasureTheory.volume (e '' s.points ∩ g '' s.points) = 0) →
        MeasureTheory.volume t.points = l.length * MeasureTheory.volume s.points)

/-- A part with copies of a tool cut away is the part less the images of the tool by isometries of space, one for each copy that is
not left out. -/
def cutCopiesPoints : Prop := ∀ (s tool t : Solid) (p : Pattern) (without : List String) (f : String), tool.Fit → p.Fit →
  s.cutCopies tool p without f = .ok t →
    ∃ (c : List Copy) (l : List (Space ≃ᵢ Space)), p.copiesFor tool without = .ok c ∧ l.length = c.length ∧
      t.points = s.points \ {x | ∃ e ∈ l, x ∈ e '' tool.points}

/-- Whether `y` is a body of `b`, or a copy of one: its recipe is that of a body of `b`, or what a copy places of that, names and
marks aside. -/
def IsCopy (b : Bodies) (y : Body) : Prop := ∃ x ∈ b.list, y.solid.bare = x.solid.bare ∨
  ∃ (c : Copy) (s u : Solid), s.bare = x.solid.bare ∧ c.place s = .ok u ∧ y.solid.bare = u.bare

/-- A pattern of bodies gives these bodies and copies of them. -/
def copiedBodies : Prop := ∀ (b t : Bodies) (p : Pattern) (only without : List String) (f : String),
  b.copied p only without f = .ok t → ∀ y ∈ t.list, IsCopy b y

/-- A mirror of bodies gives these bodies and copies of them. -/
def mirroredBodies : Prop := ∀ (b t : Bodies) (plane : FaceFrame) (only : List String) (keep : Bool) (f : String),
  b.mirrored plane only keep f = .ok t → ∀ y ∈ t.list, IsCopy b y

/-- The bodies that `Bodies.apart` gives are those that it looks at, marks aside. -/
def apartBodies : Prop := ∀ (l : List (Body × Bool)) (remarks : List String) (r : List Body), Bodies.apart l remarks = .ok r →
  ∀ y ∈ r, ∃ x ∈ l, y.name = x.1.name ∧ y.solid.bare = x.1.solid.bare

/-- The copies of a solid as bodies, by a pattern. -/
def copiedApartBodies : Prop := ∀ (s : Solid) (t : Bodies) (p : Pattern) (without : List String) (f : String),
  s.copiedApart p without f = .ok t → ∀ y ∈ t.list, IsCopy ⟨[.of "" s]⟩ y

/-- A solid and its mirror image as bodies. -/
def mirroredApartBodies : Prop := ∀ (s : Solid) (t : Bodies) (plane : FaceFrame) (f : String),
  s.mirroredApart plane f = .ok t → ∀ y ∈ t.list, IsCopy ⟨[.of "" s]⟩ y

/-- The copies of a solid as bodies, along directions. -/
def apartAlongBodies : Prop := ∀ (s : Solid) (t : Bodies) (d e : P3) (x y : Surd) (m n : ℕ) (without : List String) (f : String),
  s.apartAlong d x m e y n without f = .ok t → ∀ y ∈ t.list, IsCopy ⟨[.of "" s]⟩ y

/-- The copies of a solid as bodies, round an axis. -/
def apartAroundBodies : Prop := ∀ (s : Solid) (t : Bodies) (axis : Axis) (n : ℕ) (a : ℚ) (without : List String) (f : String),
  s.apartAround axis n a without f = .ok t → ∀ y ∈ t.list, IsCopy ⟨[.of "" s]⟩ y

/-- The copies of bodies along directions. -/
def copiedAlongBodies : Prop := ∀ (b t : Bodies) (d e : P3) (x y : Surd) (m n : ℕ) (only without : List String) (f : String),
  b.copiedAlong d x m e y n only without f = .ok t → ∀ y ∈ t.list, IsCopy b y

/-- The copies of bodies round an axis. -/
def copiedAroundBodies : Prop := ∀ (b t : Bodies) (axis : Axis) (n : ℕ) (a : ℚ) (only without : List String) (f : String),
  b.copiedAround axis n a only without f = .ok t → ∀ y ∈ t.list, IsCopy b y

end Spec

/-! ### Names -/

namespace Solid

theorem bare_numberedBy (s : Solid) (f n : String) (tool : Bool) : (s.numberedBy f n tool).bare = s.bare := by
  unfold numberedBy
  exact (bare_renoted _ _).trans (bare_called s f)

theorem fit_iff_bare (s : Solid) : s.bare.Fit ↔ s.Fit := by
  induction s with
  | prim | refused => rfl
  | union a b ha hb | inter a b ha hb | diff a b ha hb => exact and_congr ha hb
  | note n s h => exact h

theorem points_of_bare {s t : Solid} (h : s.bare = t.bare) : s.points = t.points := by
  rw [← points_bare s, h, points_bare]

theorem regular_of_bare {s t : Solid} (h : s.bare = t.bare) : s.regular = t.regular := by
  rw [← regular_bare s, h, regular_bare]

theorem fit_of_bare {s t : Solid} (h : s.bare = t.bare) (ht : t.Fit) : s.Fit := by
  rw [← fit_iff_bare, h, fit_iff_bare]; exact ht

end Solid

/-! ### Copies -/

private theorem bind_eq_ok {ε α β : Type} {m : Except ε α} {f : α → Except ε β} {t : β} :
    m >>= f = .ok t ↔ ∃ x, m = .ok x ∧ f x = .ok t := by
  cases m <;> simp [bind, Except.bind]

private theorem mapM_forall₂ {α β : Type} {f : α → Res β} : ∀ {l : List α} {r : List β}, l.mapM f = .ok r →
    List.Forall₂ (fun x y => f x = .ok y) l r
  | [], _, h => by cases h; exact .nil
  | x :: l, r, h => by
    simp only [List.mapM_cons] at h
    obtain ⟨y, hy, h⟩ := bind_eq_ok.1 h
    obtain ⟨ys, hs, h⟩ := bind_eq_ok.1 h
    cases h
    exact .cons hy (mapM_forall₂ hs)

private theorem exists_of_mem {α β : Type} {R : α → β → Prop} {l : List α} {r : List β} (h : List.Forall₂ R l r) {y : β}
    (hy : y ∈ r) : ∃ x ∈ l, R x y := by
  induction h with
  | nil => simp at hy
  | cons h _ ih =>
    rcases List.mem_cons.1 hy with rfl | hy
    · exact ⟨_, List.mem_cons_self, h⟩
    · obtain ⟨x, hx, h⟩ := ih hy
      exact ⟨x, List.mem_cons_of_mem _ hx, h⟩

/-- The map of the frame of a copy. -/
noncomputable def Copy.map (c : Copy) (x : Space) : Space :=
  if c.first then x else c.o.toSpace + x 0 • c.i.toSpace + x 1 • c.j.toSpace + x 2 • c.k.toSpace

/-- The solid that a copy places is the image by the map of its frame, which is an isometry. -/
theorem Copy.place_spec {c : Copy} {s t : Solid} (hc : c.Fit) (hs : s.Fit) (h : c.place s = .ok t) :
    ∃ e : Space ≃ᵢ Space, (∀ x, e x = c.map x) ∧ t.points = e '' s.points ∧ t.regular = e '' s.regular ∧
      volume t.regular = volume s.regular := by
  unfold Copy.place at h
  by_cases hf : c.first = true
  · simp only [hf, ite_true] at h
    cases h
    exact ⟨.refl _, fun x => by rw [Copy.map, ite_eq_left hf]; rfl, (image_id _).symm, (image_id _).symm, rfl⟩
  · simp only [hf, Bool.false_eq_true, ite_false] at h
    by_cases hi : (c.i.dot c.i != 1) = true
    · simp [hi, bind, Except.bind] at h
    simp only [hi, Bool.false_eq_true, ite_false] at h
    obtain ⟨u, hu, h⟩ := bind_eq_ok.1 h
    cases h
    obtain ⟨ho, hi', hj, hk⟩ := hc
    have hb : ((u.withMark c.mark).withRemarks c.remarks).bare = u.bare := by
      rw [← Solid.bare_withMark u c.mark]; unfold Solid.withRemarks; split <;> rfl
    rw [Solid.points_of_bare hb, Solid.regular_of_bare hb]
    obtain ⟨U, hr, hU, hp⟩ := exists_scaling_of_placed hs ho hi' hj hk hu
    have one : ‖c.i.toSpace‖ = 1 := by
      have e : (c.i.dot c.i == 1) = true := by simpa [bne] using hi
      have e := (Surd.beq_spec (fit_dot hi' hi') (Surd.fit_ofRat 1)).1 e
      rw [real_dot hi' hi', ← inner_toSpace_toSpace, real_inner_self_eq_norm_sq] at e
      have e : ‖c.i.toSpace‖ ^ 2 = 1 := e.trans Surd.val_one
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 e
    let e : Space ≃ᵢ Space := IsometryEquiv.mk (scaling U hr c.o.toSpace).toEquiv
      (Isometry.of_dist_eq fun x y => by
        have := dist_scaling U hr c.o.toSpace x y
        exact this.trans (by rw [abs_norm, one, one_mul]))
    have he : ⇑e = scaling U hr c.o.toSpace := rfl
    have hreg : u.regular = e '' s.regular := by
      rw [Solid.regular, hp, ← he]
      exact (e.toHomeomorph.image_closure_interior _).symm
    refine ⟨e, fun x => by rw [he, hU, Copy.map, ite_eq_right hf], by rw [hp, he], hreg, ?_⟩
    rw [hreg, ← EuclideanSpace.euclideanHausdorffMeasure_eq_volume, e.isometry.euclideanHausdorffMeasure_image]

theorem Spec.copyPlaced_holds : Spec.copyPlaced := fun _ _ _ hc hs h =>
  let ⟨e, _, h⟩ := Copy.place_spec hc hs h
  ⟨e, h⟩

/-! ### The frames of the patterns are fit -/

theorem fit_zero3 : (vec 0 0 0).Fit := ⟨Surd.fit_ofRat 0, Surd.fit_ofRat 0, Surd.fit_ofRat 0⟩
theorem fit_x3 : (vec 1 0 0).Fit := ⟨Surd.fit_ofRat 1, Surd.fit_ofRat 0, Surd.fit_ofRat 0⟩
theorem fit_y3 : (vec 0 1 0).Fit := ⟨Surd.fit_ofRat 0, Surd.fit_ofRat 1, Surd.fit_ofRat 0⟩
theorem fit_z3 : (vec 0 0 1).Fit := ⟨Surd.fit_ofRat 0, Surd.fit_ofRat 0, Surd.fit_ofRat 1⟩

theorem Pattern.fit_step {dir d : P3} {x : Surd} {n : ℕ} (hd : dir.Fit) (hx : x.Fit) (h : Pattern.step dir x n = .ok d) :
    d.Fit := by
  unfold Pattern.step at h
  repeat' split at h
  all_goals simp only [bind, Except.bind, pure, Except.pure] at h
  all_goals try cases h
  · exact fit_zero3
  split at h
  · cases h
  · rename_i r hr
    cases h
    exact fit_smul (Surd.div_spec hx (rootOf_spec (fit_dot hd hd) hr).1).1 hd

/-- The cosine and the sine that `Angle.ofDegrees` gives are fit. -/
theorem Angle.fit_ofDegrees (a : ℚ) : (Angle.ofDegrees a).cos.Fit ∧ (Angle.ofDegrees a).sin.Fit := by
  have base : ∀ (r : ℚ) (d : Surd × Surd), (Prod.fst d).Fit ∧ (Prod.snd d).Fit →
      ((rooted r).getD d).1.Fit ∧ ((rooted r).getD d).2.Fit := by
    intro r d hd
    cases h : rooted r with
    | none => exact hd
    | some p => exact ⟨(rooted_spec h).1, (rooted_spec h).2.1⟩
  have key : (degrees a).1.Fit ∧ (degrees a).2.Fit := by
    unfold degrees
    dsimp only
    split
    · exact base _ (Surd.ofRat _, Surd.ofRat _) ⟨Surd.fit_ofRat _, Surd.fit_ofRat _⟩
    · exact ⟨(Surd.neg_fit (base _ (Surd.ofRat _, Surd.ofRat _) ⟨Surd.fit_ofRat _, Surd.fit_ofRat _⟩).2).1,
        (base _ (Surd.ofRat _, Surd.ofRat _) ⟨Surd.fit_ofRat _, Surd.fit_ofRat _⟩).1⟩
    · exact ⟨(Surd.neg_fit (base _ (Surd.ofRat _, Surd.ofRat _) ⟨Surd.fit_ofRat _, Surd.fit_ofRat _⟩).1).1,
        (Surd.neg_fit (base _ (Surd.ofRat _, Surd.ofRat _) ⟨Surd.fit_ofRat _, Surd.fit_ofRat _⟩).2).1⟩
    · exact ⟨(base _ (Surd.ofRat _, Surd.ofRat _) ⟨Surd.fit_ofRat _, Surd.fit_ofRat _⟩).2,
        (Surd.neg_fit (base _ (Surd.ofRat _, Surd.ofRat _) ⟨Surd.fit_ofRat _, Surd.fit_ofRat _⟩).1).1⟩
  exact key

theorem Pattern.fit_turn {axis : Axis} {t : Angle} {number : String} {c : Copy} (hp : axis.point.Fit) (ha : axis.dir.Fit)
    (hc : t.cos.Fit) (hs : t.sin.Fit) (h : Pattern.turn axis t number = .ok c) : c.Fit := by
  have go : ∀ s v : _, Surd.Fit s → V3.Fit v → (v.smul t.cos + (axis.dir.cross v).smul s +
      axis.dir.smul (axis.dir.dot v * (1 - t.cos) / axis.dir.dot axis.dir)).Fit := fun s v fs hv =>
    fit_add3 (fit_add3 (fit_smul hc hv) (fit_smul fs (fit_cross ha hv)))
      (fit_smul (Surd.div_spec (Surd.mul_fit (fit_dot ha hv) (Surd.sub_fit (Surd.fit_ofRat 1) hc).1).1 (fit_dot ha ha)).1 ha)
  have all : ∀ s, Surd.Fit s → _ := fun s fs =>
    And.intro (Solid.fit_sub3 hp (go s _ fs hp)) (And.intro (go s _ fs fit_x3) (And.intro (go s _ fs fit_y3) (go s _ fs fit_z3)))
  simp only [Pattern.turn] at h
  split at h
  · cases h
    exact all 0 (Surd.fit_ofRat 0)
  · obtain ⟨s, hs', h⟩ := bind_eq_ok.1 h
    cases h
    refine all s ?_
    cases hr : rootOf "the length of an axis" (axis.dir.dot axis.dir) with
    | error => rw [hr] at hs'; cases hs'
    | ok r => rw [hr] at hs'; cases hs'; exact (Surd.div_spec hs (rootOf_spec (fit_dot ha ha) hr).1).1

theorem Pattern.fit_reflection {p n : P3} (hp : p.Fit) (hn : n.Fit) (number : String) : (Pattern.reflection p n number).Fit := by
  have f2 : (2 : Surd).Fit := Surd.fit_ofRat 2
  have c : ∀ v : P3, v.Fit → (2 * n.dot v / n.dot n).Fit := fun v hv =>
    (Surd.div_spec (Surd.mul_fit f2 (fit_dot hn hv)).1 (fit_dot hn hn)).1
  have go : ∀ v : P3, v.Fit → (v - n.smul (2 * n.dot v / n.dot n)).Fit := fun v hv => Solid.fit_sub3 hv (fit_smul (c v hv) hn)
  exact ⟨fit_smul (c p hp) hn, go _ fit_x3, go _ fit_y3, go _ fit_z3⟩

theorem Pattern.fit_axesTo {centre i j : P3} (hc : centre.Fit) (hi : i.Fit) (hj : j.Fit) (number : String) :
    (Pattern.axesTo centre i j number).Fit := by
  have hk := fit_cross hi hj
  exact ⟨Solid.fit_sub3 hc (fit_add3 (fit_add3 (fit_smul hc.1 hi) (fit_smul hc.2.1 hj)) (fit_smul hc.2.2 hk)), hi, hj, hk⟩

theorem Pattern.fit_copies {p : Pattern} {l : List Copy} (hp : p.Fit) (h : p.copies = .ok l) : ∀ c ∈ l, c.Fit := by
  cases p with
  | along dir distance count dir2 distance2 count2 =>
    obtain ⟨hd, hx, hd2, hx2⟩ := hp
    simp only [Pattern.copies] at h
    obtain ⟨d, h1, h⟩ := bind_eq_ok.1 h
    obtain ⟨e, h2, h⟩ := bind_eq_ok.1 h
    split at h
    · simp [bind, Except.bind] at h
    cases h
    intro c hc
    simp only [List.mem_flatMap, List.mem_map] at hc
    obtain ⟨m, -, n, -, rfl⟩ := hc
    exact ⟨fit_add3 (fit_smul (Surd.fit_ofRat _) (fit_step hd hx h1)) (fit_smul (Surd.fit_ofRat _) (fit_step hd2 hx2 h2)),
      fit_x3, fit_y3, fit_z3⟩
  | around axis count angle =>
    simp only [Pattern.copies] at h
    split at h
    · simp [bind, Except.bind] at h
    split at h
    · simp [bind, Except.bind] at h
    intro c hc
    obtain ⟨n, -, hn⟩ := exists_of_mem (mapM_forall₂ h) hc
    split at hn
    · cases hn; exact ⟨fit_zero3, fit_x3, fit_y3, fit_z3⟩
    split at hn
    · simp [bind, Except.bind] at hn
    exact fit_turn hp.1 hp.2 (Angle.fit_ofDegrees _).1 (Angle.fit_ofDegrees _).2 hn
  | mirror plane =>
    simp only [Pattern.copies] at h
    split at h
    · simp [bind, Except.bind] at h
    cases h
    intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact ⟨fit_zero3, fit_x3, fit_y3, fit_z3⟩
    · exact fit_reflection hp.1 hp.2 _
  | sixWays centre =>
    simp only [Pattern.copies] at h
    cases h
    have neg : (-1 : Surd).Fit := (Surd.neg_fit (Surd.fit_ofRat 1)).1
    have o : (0 : Surd).Fit := Surd.fit_ofRat 0
    intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨fit_zero3, fit_x3, fit_y3, fit_z3⟩
    · exact fit_axesTo hp fit_y3 fit_z3 _
    · exact fit_axesTo hp fit_z3 fit_x3 _
    · exact fit_axesTo hp ⟨o, neg, o⟩ ⟨neg, o, o⟩ _
    · exact fit_axesTo hp ⟨neg, o, o⟩ ⟨o, o, neg⟩ _
    · exact fit_axesTo hp ⟨o, o, neg⟩ ⟨o, neg, o⟩ _
  | turns group dir centre =>
    simp only [Pattern.copies] at h
    split at h
    · simp [bind, Except.bind] at h
    cases h
    intro c hc
    obtain ⟨⟨g, n⟩, hq, rfl⟩ := List.mem_map.1 hc
    have hg : g ∈ group.all := by
      have hq := List.fst_mem_of_mem_zipIdx hq
      cases dir with
      | none => exact hq
      | some v =>
        obtain ⟨q, hv, e⟩ := List.mem_map.1 hq
        exact (show q.1 = g from e) ▸ group.mem_of_mem_toEach v q hv
    have hg := RotationGroup.fit hg
    exact ⟨Solid.fit_sub3 hp (Rotation.fit_on hg hp), hg⟩

/-- Leaving copies out takes a part of the list. -/
theorem Pattern.mem_of_left {m l : List Copy} {without : List String} {places : Bool} (h : Pattern.left m without places = .ok l) :
    ∀ c ∈ l, c ∈ m := by
  unfold Pattern.left at h
  dsimp only at h
  split at h
  · simp [bind, Except.bind] at h
  split at h
  · simp [bind, Except.bind] at h
  cases h
  exact fun c hc => List.mem_of_mem_filter hc

theorem Pattern.fit_copiesFor {p : Pattern} {thing : Solid} {without : List String} {l : List Copy} (hp : p.Fit)
    (h : p.copiesFor thing without = .ok l) : ∀ c ∈ l, c.Fit := by
  unfold Pattern.copiesFor at h
  obtain ⟨m, hm, h⟩ := bind_eq_ok.1 h
  have fit := fit_copies hp hm
  cases p with
  | turns group dir centre =>
    cases dir with
    | none => exact fun c hc => fit c (mem_of_left h c hc)
    | some dir =>
      dsimp only at h
      split at h
      · exact fun c hc => fit c (mem_of_left h c hc)
      have turn : ∀ (g : Rotation) {q : Rotation × ℕ → Bool}, g ∈ ((group.about dir).zipIdx.filter q).map (·.1) → g ∈ group.all := by
        intro g q hg
        obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hg
        exact (List.mem_filter.1 (List.fst_mem_of_mem_zipIdx (List.mem_filter.1 hx).1)).1
      intro c hc
      obtain ⟨b, hb, hc⟩ := List.mem_flatMap.1 (mem_of_left h c hc)
      rcases List.mem_cons.1 hc with rfl | hc
      · exact fit b hb
      · obtain ⟨⟨g, n⟩, hq, rfl⟩ := List.mem_map.1 hc
        have hg := RotationGroup.fit (turn g (List.fst_mem_of_mem_zipIdx hq))
        have ha := Rotation.fit_after hg (h := ⟨b.i, b.j, b.k⟩) (fit b hb).2
        exact ⟨Solid.fit_sub3 hp (Rotation.fit_on ha hp), ha⟩
  | _ => exact fun c hc => fit c (mem_of_left h c hc)

/-! ### Mirrors -/

/-- The reflection in a plane, written out. -/
theorem mirrorAt_apply (o n x : Space) : mirrorAt o n x = x - (2 * (inner ℝ n (x - o) / ‖n‖ ^ 2)) • n := by
  rw [mirrorAt, Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply]
  simp only [RCLike.ofReal_real_eq_id, id_eq, ← smul_assoc, nsmul_eq_mul, Nat.cast_ofNat]
  abel

/-- The frame of a mirror is that of the reflection in the plane. -/
theorem Pattern.map_reflection {p n : P3} (hp : p.Fit) (hn : n.Fit) (number : String) (x : Space) :
    (Pattern.reflection p n number).map x = mirrorAt p.toSpace n.toSpace x := by
  obtain ⟨f2, two⟩ := ofNat_fit_val 2
  have hv : ∀ v : P3, v.Fit → ((2 * n.dot v / n.dot n : Surd)).val = 2 * n.real.dot v.real / n.real.dot n.real := fun v hv => by
    rw [(Surd.div_spec (Surd.mul_fit f2 (fit_dot hn hv)).1 (fit_dot hn hn)).2,
      Surd.val_mul f2.real (fit_dot hn hv).real, real_dot hn hv, real_dot hn hn, two, Nat.cast_ofNat]
  have hf : ∀ v : P3, v.Fit → ((2 * n.dot v / n.dot n : Surd)).Fit := fun v hv =>
    (Surd.div_spec (Surd.mul_fit f2 (fit_dot hn hv)).1 (fit_dot hn hn)).1
  have sub : ∀ a b : P3, (a - b).real = a.real - b.real := fun a b => by apply V3.ext' <;> exact Surd.val_sub _ _
  have hr : ∀ v : P3, v.Fit → (v - n.smul (2 * n.dot v / n.dot n)).real =
      v.real - n.real.smul (2 * n.real.dot v.real / n.real.dot n.real) := fun v h => by
    rw [sub, real_smul (hf v h) hn, hv v h]
  have ho : (n.smul (2 * n.dot p / n.dot n)).real = n.real.smul (2 * n.real.dot p.real / n.real.dot n.real) := by
    rw [real_smul (hf p hp) hn, hv p hp]
  have nn : ‖n.toSpace‖ ^ 2 = n.real.dot n.real := by rw [← inner_toSpace_toSpace, real_inner_self_eq_norm_sq]
  have inn : inner ℝ n.toSpace (x - p.toSpace) =
      n.real.x * (x 0 - p.real.x) + n.real.y * (x 1 - p.real.y) + n.real.z * (x 2 - p.real.z) := by
    rw [real_inner_comm, PiLp.inner_apply, Fin.sum_univ_three]
    rfl
  have e1 : (vec 1 0 0).real = ⟨1, 0, 0⟩ := V3.ext' Surd.val_one Surd.val_nil Surd.val_nil
  have e2 : (vec 0 1 0).real = ⟨0, 1, 0⟩ := V3.ext' Surd.val_nil Surd.val_one Surd.val_nil
  have e3 : (vec 0 0 1).real = ⟨0, 0, 1⟩ := V3.ext' Surd.val_nil Surd.val_nil Surd.val_one
  have coord : ∀ (f : V3 ℝ → ℝ) (a : Fin 3), (∀ q : P3, q.toSpace a = f q.real) →
      ((Pattern.reflection p n number).map x) a = f (Pattern.reflection p n number).o.real +
        x 0 * f (Pattern.reflection p n number).i.real + x 1 * f (Pattern.reflection p n number).j.real +
        x 2 * f (Pattern.reflection p n number).k.real := fun f a h => by
    rw [Copy.map, ite_eq_right (by simp [Pattern.reflection]), ← h, ← h, ← h, ← h]
    rfl
  have right : ∀ a : Fin 3, (mirrorAt p.toSpace n.toSpace x) a =
      x a - 2 * (inner ℝ n.toSpace (x - p.toSpace) / ‖n.toSpace‖ ^ 2) * n.toSpace a := fun a => by
    rw [mirrorAt_apply]; rfl
  have fx := fit_x3; have fy := fit_y3; have fz := fit_z3
  ext a
  rw [right, inn, nn]
  fin_cases a
  · refine (coord V3.x 0 fun _ => rfl).trans ?_
    simp only [Pattern.reflection, hr _ fx, hr _ fy, hr _ fz, ho, e1, e2, e3]
    simp only [sub_x, smul_x, V3.dot]
    change _ = x 0 - _ * n.real.x
    ring
  · refine (coord V3.y 1 fun _ => rfl).trans ?_
    simp only [Pattern.reflection, hr _ fx, hr _ fy, hr _ fz, ho, e1, e2, e3]
    simp only [sub_y, smul_y, V3.dot]
    change _ = x 1 - _ * n.real.y
    ring
  · refine (coord V3.z 2 fun _ => rfl).trans ?_
    simp only [Pattern.reflection, hr _ fx, hr _ fy, hr _ fz, ho, e1, e2, e3]
    simp only [sub_z, smul_z, V3.dot]
    change _ = x 2 - _ * n.real.z
    ring

private theorem copies_mirror {plane : FaceFrame} {l : List Copy} (h : (Pattern.mirror plane).copies = .ok l) :
    l = [{ number := "1", first := true }, Pattern.reflection plane.o plane.k "2"] := by
  simp only [Pattern.copies] at h
  split at h
  · simp [bind, Except.bind] at h
  · cases h; rfl

/-- What the copy of a mirror places is the image by the reflection. -/
theorem Pattern.place_reflection {s t : Solid} {p n : P3} {number : String} (hs : s.Fit) (hp : p.Fit) (hn : n.Fit)
    (h : (Pattern.reflection p n number).place s = .ok t) :
    t.points = mirrorAt p.toSpace n.toSpace '' s.points ∧ t.regular = mirrorAt p.toSpace n.toSpace '' s.regular ∧
      MeasureTheory.volume t.regular = MeasureTheory.volume s.regular := by
  obtain ⟨e, he, h⟩ := Copy.place_spec (fit_reflection hp hn number) hs h
  have : ⇑e = mirrorAt p.toSpace n.toSpace := funext fun x => (he x).trans (map_reflection hp hn number x)
  rwa [this] at h

theorem Spec.mirrorImage_holds : Spec.mirrorImage := fun s t plane f hs ho hk h => by
  simp only [Solid.mirrored, Bool.false_eq_true, ite_false, Res.during_eq_ok] at h
  obtain ⟨l, hl, h⟩ := bind_eq_ok.1 h
  cases copies_mirror hl
  exact Pattern.place_reflection hs ho hk h

/-! ### Joined copies -/

namespace Solid

theorem points_foldl_union (l : List Solid) (a : Solid) :
    (l.foldl (· ∪ ·) a).points = {x | ∃ b ∈ a :: l, x ∈ b.points} := by
  induction l generalizing a with
  | nil => simp
  | cons b l ih =>
    rw [List.foldl_cons, ih]
    ext x
    simp only [List.mem_cons, exists_eq_or_imp, mem_ofPred_eq]
    exact or_assoc

theorem points_cuts (l : List Solid) (a : Solid) : (cuts a l).points = a.points \ {x | ∃ b ∈ l, x ∈ b.points} := by
  induction l generalizing a with
  | nil => simp [cuts]
  | cons b l ih =>
    have e : cuts a (b :: l) = cuts (a \ b) l := rfl
    rw [e, ih]
    ext x
    simp only [List.mem_cons, exists_eq_or_imp, mem_ofPred_eq, mem_sdiff, not_or, ← and_assoc]
    rfl

/-- Solids of which no two share volume have together the sum of their volumes. -/
theorem volume_foldl_union (l : List Solid) (a : Solid)
    (h : (a :: l).Pairwise fun b c => volume (b.points ∩ c.points) = 0) :
    volume (l.foldl (· ∪ ·) a).points = ((a :: l).map fun b => volume b.points).sum := by
  induction l generalizing a with
  | nil => simp
  | cons b l ih =>
    obtain ⟨ha, hb⟩ := List.pairwise_cons.1 h
    obtain ⟨hbl, hl⟩ := List.pairwise_cons.1 hb
    have ab : volume (a.points ∩ b.points) = 0 := ha b List.mem_cons_self
    rw [List.foldl_cons, ih (a ∪ b)]
    · have : volume (a ∪ b).points = volume a.points + volume b.points :=
        measure_union₀ b.measurableSet_points.nullMeasurableSet ab
      simp only [List.map_cons, List.sum_cons, this, add_assoc]
    · refine List.pairwise_cons.2 ⟨fun c hc => ?_, hl⟩
      have : (a ∪ b).points ∩ c.points = a.points ∩ c.points ∪ b.points ∩ c.points := union_inter_distrib_right _ _ _
      rw [this]
      exact measure_union_null (ha c (List.mem_cons_of_mem _ hc)) (hbl c hc)

end Solid

/-- Copies of a recipe, names aside, are its images by isometries. -/
private theorem images {s : Solid} {g : Copy → Solid} (hs : s.Fit) (hg : ∀ c, (g c).bare = s.bare) {c : List Copy}
    {r : List Solid} (hc : ∀ x ∈ c, x.Fit) (h : List.Forall₂ (fun x y => x.place (g x) = .ok y) c r) :
    ∃ l : List (Space ≃ᵢ Space), l.length = c.length ∧
      List.Forall₂ (fun (e : Space ≃ᵢ Space) y => y.points = e '' s.points) l r := by
  induction h with
  | nil => exact ⟨[], rfl, .nil⟩
  | @cons x y _ _ h _ ih =>
    obtain ⟨l, hl, hr⟩ := ih fun x hx => hc x (List.mem_cons_of_mem _ hx)
    obtain ⟨e, -, he, -⟩ := Copy.place_spec (hc x List.mem_cons_self) (Solid.fit_of_bare (hg x) hs) h
    rw [Solid.points_of_bare (hg x)] at he
    exact ⟨e :: l, by simp [hl], .cons he hr⟩

private theorem union_images {S : Set Space} {l : List (Space ≃ᵢ Space)} {r : List Solid}
    (h : List.Forall₂ (fun (e : Space ≃ᵢ Space) y => y.points = e '' S) l r) :
    {x | ∃ b ∈ r, x ∈ b.points} = {x | ∃ e ∈ l, x ∈ e '' S} := by
  induction h with
  | nil => simp
  | cons h _ ih =>
    ext x
    have := congrArg (x ∈ ·) ih
    simp only [mem_ofPred_eq, eq_iff_iff] at this
    simp only [List.mem_cons, exists_eq_or_imp, mem_ofPred_eq, h, this]

private theorem pairwise_images {S : Set Space} {l : List (Space ≃ᵢ Space)} {r : List Solid}
    (h : List.Forall₂ (fun (e : Space ≃ᵢ Space) y => y.points = e '' S) l r)
    (hd : l.Pairwise fun e g : Space ≃ᵢ Space => MeasureTheory.volume (e '' S ∩ g '' S) = 0) :
    r.Pairwise fun b c => MeasureTheory.volume (b.points ∩ c.points) = 0 := by
  induction h with
  | nil => exact .nil
  | cons h hr ih =>
    obtain ⟨h1, h2⟩ := List.pairwise_cons.1 hd
    refine List.pairwise_cons.2 ⟨fun y hy => ?_, ih h2⟩
    obtain ⟨g, hg, hy⟩ := exists_of_mem hr hy
    rw [h, hy]
    exact h1 g hg

private theorem sum_images {S : Set Space} {l : List (Space ≃ᵢ Space)} {r : List Solid}
    (h : List.Forall₂ (fun (e : Space ≃ᵢ Space) y => y.points = e '' S) l r) :
    (r.map fun b => MeasureTheory.volume b.points).sum = l.length * MeasureTheory.volume S := by
  induction h with
  | nil => simp
  | @cons e y l r h _ ih =>
    have : MeasureTheory.volume y.points = MeasureTheory.volume S := by
      rw [h, ← EuclideanSpace.euclideanHausdorffMeasure_eq_volume, e.isometry.euclideanHausdorffMeasure_image]
    rw [List.map_cons, List.sum_cons, ih, this, List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm]

theorem Spec.copiedVolume_holds : Spec.copiedVolume := fun s t p without f hs hp h => by
  simp only [Solid.copied, Res.during_eq_ok] at h
  obtain ⟨c, hc, h⟩ := bind_eq_ok.1 h
  obtain ⟨r, hr, h⟩ := bind_eq_ok.1 h
  obtain ⟨l, hl, he⟩ := images hs (g := fun c => if c.first then s else s.numberedBy f c.number false)
    (fun c => by split <;> first | rfl | exact Solid.bare_numberedBy ..) (Pattern.fit_copiesFor hp hc) (mapM_forall₂ hr)
  refine ⟨c, l, hc, hl, ?_⟩
  cases r with
  | nil => cases h
  | cons a r =>
    cases h
    refine ⟨(Solid.points_foldl_union r a).trans (union_images he), fun hd => ?_⟩
    rw [Solid.volume_foldl_union r a (pairwise_images he hd), sum_images he]

theorem Spec.cutCopiesPoints_holds : Spec.cutCopiesPoints := fun s tool t p without f ht hp h => by
  simp only [Solid.cutCopies, Res.during_eq_ok] at h
  obtain ⟨c, hc, h⟩ := bind_eq_ok.1 h
  obtain ⟨r, hr, h⟩ := bind_eq_ok.1 h
  cases h
  obtain ⟨l, hl, he⟩ := images ht (g := fun c => tool.numberedBy f c.number true)
    (fun c => Solid.bare_numberedBy ..) (Pattern.fit_copiesFor hp hc) (mapM_forall₂ hr)
  exact ⟨c, l, hc, hl, by rw [Solid.points_cuts, union_images he]⟩

theorem Spec.mirrorJoined_holds : Spec.mirrorJoined := fun s t plane f hs ho hk h => by
  simp only [Solid.mirrored, ite_true, Solid.copied, Res.during_eq_ok] at h
  obtain ⟨c, hc, h⟩ := bind_eq_ok.1 h
  obtain ⟨r, hr, h⟩ := bind_eq_ok.1 h
  have hc' : c = [{ number := "1", first := true }, Pattern.reflection plane.o plane.k "2"] := by
    unfold Pattern.copiesFor at hc
    obtain ⟨m, hm, hc⟩ := bind_eq_ok.1 hc
    cases copies_mirror hm
    unfold Pattern.left at hc
    simpa using (Except.ok.inj hc).symm
  subst hc'
  cases mapM_forall₂ hr with
  | cons h1 h2 =>
    cases h2 with
    | @cons _ u _ _ h2 h3 =>
      cases h3
      cases h1
      cases h
      have hb : (s.numberedBy f "2" false).bare = s.bare := Solid.bare_numberedBy ..
      obtain ⟨hp, hreg, -⟩ := Pattern.place_reflection (Solid.fit_of_bare hb hs) ho hk h2
      rw [Solid.points_of_bare hb] at hp
      rw [Solid.regular_of_bare hb] at hreg
      refine ⟨?_, fun hT hT' => ?_⟩
      · rw [← hp]; rfl
      · have hu : u.Tame := fun g hg => hT' g (List.mem_append_right _ hg)
        rw [← hreg]
        exact (Spec.regularBooleans_holds s u hT hu).1

/-! ### Bodies -/

theorem Spec.apartBodies_holds : Spec.apartBodies := fun l _ r h y hy => by
  simp only [Bodies.apart] at h
  obtain ⟨_, _, h⟩ := bind_eq_ok.1 h
  cases h
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
  refine ⟨x, hx, ?_⟩
  unfold Body.marked
  split
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, Solid.bare_withMark _ _⟩

theorem Spec.copiedBodies_holds : Spec.copiedBodies := fun b t p only without f h => by
  simp only [Bodies.copied, Res.during_eq_ok] at h
  obtain ⟨_, _, h⟩ := bind_eq_ok.1 h
  obtain ⟨c, _, h⟩ := bind_eq_ok.1 h
  obtain ⟨l, hl, h⟩ := bind_eq_ok.1 h
  obtain ⟨r, hr, h⟩ := bind_eq_ok.1 h
  cases h
  intro y hy
  obtain ⟨v, hv, -, e⟩ := Spec.apartBodies_holds _ _ _ hr y hy
  obtain ⟨⟨z, w⟩, hz, hvz⟩ := Bodies.input_of_mem (Bodies.distinguish_order _ _) hv
  rw [hvz] at e
  obtain ⟨m, hm, hz⟩ := List.mem_flatten.1 hz
  obtain ⟨x, hx, h⟩ := exists_of_mem (mapM_forall₂ hl) hm
  refine ⟨x, hx, ?_⟩
  split at h
  · cases h
    simp only [List.mem_singleton, Prod.mk.injEq] at hz
    exact .inl (e.trans (by rw [hz.1]))
  · obtain ⟨c, -, h⟩ := exists_of_mem (mapM_forall₂ h) hz
    split at h
    · cases h; exact .inl e
    · obtain ⟨u, hu, h⟩ := bind_eq_ok.1 h
      cases h
      refine .inr ⟨c, _, u, ?_, hu, e⟩
      split
      · rfl
      · exact Solid.bare_numberedBy ..

theorem Spec.mirroredBodies_holds : Spec.mirroredBodies := fun b t plane only keep f h => by
  cases keep with
  | true =>
    simp only [Bodies.mirrored, ite_true, Res.during_eq_ok] at h
    exact Spec.copiedBodies_holds b t _ _ _ _ h
  | false =>
    simp only [Bodies.mirrored, Bool.false_eq_true, ite_false, Res.during_eq_ok] at h
    intro y hy
    obtain ⟨x, hx, h⟩ := exists_of_mem (Spec.onEachBodies_holds _ _ _ _ h) hy
    refine ⟨x, hx, ?_⟩
    rcases h with ⟨-, rfl⟩ | ⟨-, u, hu, -, rfl⟩
    · exact .inl rfl
    · simp only [Solid.mirrored, Bool.false_eq_true, ite_false, Res.during_eq_ok] at hu
      obtain ⟨l, hl, hu⟩ := bind_eq_ok.1 hu
      cases copies_mirror hl
      exact .inr ⟨_, _, u, rfl, hu, rfl⟩

theorem Spec.copiedApartBodies_holds : Spec.copiedApartBodies := fun _ _ _ _ _ h => Spec.copiedBodies_holds _ _ _ _ _ _ h
theorem Spec.mirroredApartBodies_holds : Spec.mirroredApartBodies := fun _ _ _ _ h => Spec.copiedBodies_holds _ _ _ _ _ _ h
theorem Spec.apartAlongBodies_holds : Spec.apartAlongBodies := fun _ _ _ _ _ _ _ _ _ _ h => Spec.copiedBodies_holds _ _ _ _ _ _ h
theorem Spec.apartAroundBodies_holds : Spec.apartAroundBodies := fun _ _ _ _ _ _ _ h => Spec.copiedBodies_holds _ _ _ _ _ _ h
theorem Spec.copiedAlongBodies_holds : Spec.copiedAlongBodies := fun _ _ _ _ _ _ _ _ _ _ _ h => Spec.copiedBodies_holds _ _ _ _ _ _ h
theorem Spec.copiedAroundBodies_holds : Spec.copiedAroundBodies := fun _ _ _ _ _ _ _ _ h => Spec.copiedBodies_holds _ _ _ _ _ _ h

end LeanKernel
