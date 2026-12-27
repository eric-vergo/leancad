import LeanKernel.Moving
import Proofs.Copies

/-!
# Parts and bodies moved, turned and copied

In this file we prove what the features that put a part in another place make: a part that is shifted by a vector is its
translate by that vector, one that is turned is its image by an isometry of space, and both have the volume of the part. The
bodies that a move, a turn or a copy gives are those of the part and copies of them.

## Main statements

* `LeanKernel.Spec.translatedVector`: a part shifted by a vector is its translate.
* `LeanKernel.Spec.translatedImage`, `LeanKernel.Spec.rotatedImage`: a part shifted along a direction, or turned, is an isometric image.
* `LeanKernel.Spec.putAtBodies`, `LeanKernel.Spec.putBesideBodies` and those named after the features: the bodies are those of
  the part and copies of them.

Each is a `Prop`, proved by the theorem named after it with `_holds`.

## Tags

move, shift, turn, copy, isometry, volume
-/

open MeasureTheory Set

namespace LeanKernel

namespace Spec

/-- A part shifted by the vector `v` is its translate by `v`, and has the same volume. -/
def translatedVector : Prop := ∀ (s t : Solid) (v : P3) (f : String), s.Fit → v.Fit →
  s.translated (.vector v) false f = .ok t →
    t.points = (fun x => v.toSpace + x) '' s.points ∧ t.regular = (fun x => v.toSpace + x) '' s.regular ∧
    MeasureTheory.volume t.regular = MeasureTheory.volume s.regular

/-- A part shifted by a distance along a direction is its image by an isometry of space, and has the same volume. -/
def translatedImage : Prop := ∀ (s t : Solid) (dir : P3) (distance : Surd) (f : String), s.Fit → dir.Fit → distance.Fit →
  s.translated (.along dir distance) false f = .ok t →
    ∃ e : Space ≃ᵢ Space, t.points = e '' s.points ∧ t.regular = e '' s.regular ∧
      MeasureTheory.volume t.regular = MeasureTheory.volume s.regular

/-- A part turned about an axis is its image by an isometry of space, and has the same volume. -/
def rotatedImage : Prop := ∀ (s t : Solid) (axis : Axis) (angle : ℚ) (f : String), s.Fit → axis.point.Fit → axis.dir.Fit →
  s.rotated axis angle false f = .ok t →
    ∃ e : Space ≃ᵢ Space, t.points = e '' s.points ∧ t.regular = e '' s.regular ∧
      MeasureTheory.volume t.regular = MeasureTheory.volume s.regular

/-- Bodies with copies of some of them in another place are these bodies and copies of them. -/
def putBesideBodies : Prop := ∀ (b t : Bodies) (c : Copy) (only : List String) (f : String),
  b.putBeside c only f = .ok t → ∀ y ∈ t.list, IsCopy b y

/-- Bodies of which some are put in another place are these bodies and copies of them. -/
def putAtBodies : Prop := ∀ (b t : Bodies) (c : Copy) (only : List String) (keep : Bool) (f : String),
  b.putAt c only keep f = .ok t → ∀ y ∈ t.list, IsCopy b y

/-- A part and its shifted copy as bodies. -/
def translatedApartBodies : Prop := ∀ (s : Solid) (t : Bodies) (shift : Shift) (f : String),
  s.translatedApart shift f = .ok t → ∀ y ∈ t.list, IsCopy ⟨[.of "" s]⟩ y

/-- A part and its turned copy as bodies. -/
def rotatedApartBodies : Prop := ∀ (s : Solid) (t : Bodies) (axis : Axis) (a : ℚ) (f : String),
  s.rotatedApart axis a f = .ok t → ∀ y ∈ t.list, IsCopy ⟨[.of "" s]⟩ y

/-- A part and a shifted copy of it, by the feature that copies. -/
def duplicatedSolid : Prop := ∀ (s : Solid) (t : Bodies) (shift : Shift) (f : String),
  s.duplicated shift f = .ok t → ∀ y ∈ t.list, IsCopy ⟨[.of "" s]⟩ y

/-- A part and a turned copy of it, by the feature that copies. -/
def duplicatedAroundSolid : Prop := ∀ (s : Solid) (t : Bodies) (axis : Axis) (a : ℚ) (f : String),
  s.duplicatedAround axis a f = .ok t → ∀ y ∈ t.list, IsCopy ⟨[.of "" s]⟩ y

/-- Bodies that are shifted. -/
def translatedBodies : Prop := ∀ (b t : Bodies) (shift : Shift) (only : List String) (keep : Bool) (f : String),
  b.translated shift only keep f = .ok t → ∀ y ∈ t.list, IsCopy b y

/-- Bodies that are turned. -/
def rotatedBodies : Prop := ∀ (b t : Bodies) (axis : Axis) (a : ℚ) (only : List String) (keep : Bool) (f : String),
  b.rotated axis a only keep f = .ok t → ∀ y ∈ t.list, IsCopy b y

/-- Bodies with shifted copies. -/
def duplicatedBodies : Prop := ∀ (b t : Bodies) (shift : Shift) (only : List String) (f : String),
  b.duplicated shift only f = .ok t → ∀ y ∈ t.list, IsCopy b y

/-- Bodies with turned copies. -/
def duplicatedAroundBodies : Prop := ∀ (b t : Bodies) (axis : Axis) (a : ℚ) (only : List String) (f : String),
  b.duplicatedAround axis a only f = .ok t → ∀ y ∈ t.list, IsCopy b y

end Spec

private theorem bind_eq_ok {ε α β : Type} {m : Except ε α} {f : α → Except ε β} {t : β} :
    m >>= f = .ok t ↔ ∃ x, m = .ok x ∧ f x = .ok t := by
  cases m <;> simp [bind, Except.bind]

private theorem exists_of_mapM {α β : Type} {f : α → Res β} : ∀ {l : List α} {r : List β}, l.mapM f = .ok r →
    ∀ {y : β}, y ∈ r → ∃ x ∈ l, f x = .ok y
  | [], _, h, y, hy => by cases h; simp at hy
  | x :: l, r, h, y, hy => by
    simp only [List.mapM_cons] at h
    obtain ⟨z, hz, h⟩ := bind_eq_ok.1 h
    obtain ⟨zs, hs, h⟩ := bind_eq_ok.1 h
    cases h
    rcases List.mem_cons.1 hy with rfl | hy
    · exact ⟨x, List.mem_cons_self, hz⟩
    · obtain ⟨w, hw, h⟩ := exists_of_mapM hs hy
      exact ⟨w, List.mem_cons_of_mem _ hw, h⟩

private theorem exists_of_mem {α β : Type} {R : α → β → Prop} {l : List α} {r : List β} (h : List.Forall₂ R l r) {y : β}
    (hy : y ∈ r) : ∃ x ∈ l, R x y := by
  induction h with
  | nil => simp at hy
  | cons h _ ih =>
    rcases List.mem_cons.1 hy with rfl | hy
    · exact ⟨_, List.mem_cons_self, h⟩
    · obtain ⟨x, hx, h⟩ := ih hy
      exact ⟨x, List.mem_cons_of_mem _ hx, h⟩

/-! ### The places are fit -/

theorem Shift.fit_copy_along {dir : P3} {distance : Surd} {c : Copy} (hd : dir.Fit) (hx : distance.Fit)
    (h : (Shift.along dir distance).copy = .ok c) : c.Fit := by
  simp only [Shift.copy] at h
  split at h
  · simp [bind, Except.bind] at h
  obtain ⟨r, hr, h⟩ := bind_eq_ok.1 h
  cases h
  exact ⟨fit_smul (Surd.div_spec hx (rootOf_spec (fit_dot hd hd) hr).1).1 hd, fit_x3, fit_y3, fit_z3⟩

theorem Axis.fit_turn {a : Axis} {angle : ℚ} {c : Copy} (hp : a.point.Fit) (hd : a.dir.Fit) (h : a.turn angle = .ok c) :
    c.Fit := by
  simp only [Axis.turn] at h
  split at h
  · simp [bind, Except.bind] at h
  exact Pattern.fit_turn hp hd (Angle.fit_ofDegrees _).1 (Angle.fit_ofDegrees _).2 h

/-! ### Single parts -/

theorem Spec.translatedVector_holds : Spec.translatedVector := fun s t v f hs hv h => by
  simp only [Solid.translated, Res.during_eq_ok, Shift.copy] at h
  obtain ⟨c, hc, h⟩ := bind_eq_ok.1 h
  cases hc
  simp only [Solid.putAt, Bool.not_false, ite_true] at h
  obtain ⟨e, he, h⟩ := Copy.place_spec ⟨hv, fit_x3, fit_y3, fit_z3⟩ hs h
  have v0 : (0 : Surd).val = 0 := Surd.val_nil
  have v1 : (1 : Surd).val = 1 := (Surd.val_ofRat 1).trans Rat.cast_one
  have key : ⇑e = fun x => v.toSpace + x := by
    funext x
    rw [he, Copy.map, ite_eq_right (by simp)]
    ext i
    fin_cases i <;> simp [V3.toSpace, vec, v0, v1]
  rwa [key] at h

theorem Spec.translatedImage_holds : Spec.translatedImage := fun s t dir distance f hs hd hx h => by
  simp only [Solid.translated, Res.during_eq_ok] at h
  obtain ⟨c, hc, h⟩ := bind_eq_ok.1 h
  exact Spec.copyPlaced_holds c s t (Shift.fit_copy_along hd hx hc) hs h

theorem Spec.rotatedImage_holds : Spec.rotatedImage := fun s t axis angle f hs hp hd h => by
  simp only [Solid.rotated, Res.during_eq_ok] at h
  obtain ⟨c, hc, h⟩ := bind_eq_ok.1 h
  exact Spec.copyPlaced_holds c s t (Axis.fit_turn hp hd hc) hs h

/-! ### Bodies -/

theorem Spec.putBesideBodies_holds : Spec.putBesideBodies := fun b t c only f h => by
  simp only [Bodies.putBeside] at h
  obtain ⟨_, _, h⟩ := bind_eq_ok.1 h
  obtain ⟨_, _, h⟩ := bind_eq_ok.1 h
  obtain ⟨l, hl, h⟩ := bind_eq_ok.1 h
  obtain ⟨r, hr, h⟩ := bind_eq_ok.1 h
  cases h
  intro y hy
  obtain ⟨v, hv, -, e⟩ := Spec.apartBodies_holds _ _ _ hr y hy
  obtain ⟨⟨z, w⟩, hz, hvz⟩ := Bodies.input_of_mem (Bodies.distinguish_order _ _) hv
  rw [hvz] at e
  obtain ⟨m, hm, hz⟩ := List.mem_flatten.1 hz
  obtain ⟨x, hx, h⟩ := exists_of_mapM hl hm
  refine ⟨x, hx, ?_⟩
  split at h
  · cases h
    simp only [List.mem_singleton, Prod.mk.injEq] at hz
    exact .inl (e.trans (by rw [hz.1]))
  · obtain ⟨u, hu, h⟩ := bind_eq_ok.1 h
    cases h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with hz | hz
    · refine .inl (e.trans ?_)
      split at hz <;> cases hz <;> rfl
    · cases hz
      exact .inr ⟨c, _, u, Solid.bare_numberedBy .., hu, e⟩

theorem Spec.putAtBodies_holds : Spec.putAtBodies := fun b t c only keep f h => by
  cases keep with
  | true => exact Spec.putBesideBodies_holds b t c only f h
  | false =>
    simp only [Bodies.putAt, Bool.false_eq_true, ite_false] at h
    intro y hy
    obtain ⟨x, hx, h⟩ := exists_of_mem (Spec.onEachBodies_holds _ _ _ _ h) hy
    refine ⟨x, hx, ?_⟩
    rcases h with ⟨-, rfl⟩ | ⟨-, u, hu, -, rfl⟩
    · exact .inl rfl
    · exact .inr ⟨c, _, u, rfl, hu, rfl⟩

theorem Spec.translatedApartBodies_holds : Spec.translatedApartBodies := fun _ _ _ _ h => by
  simp only [Solid.translatedApart, Res.during_eq_ok] at h
  obtain ⟨_, _, h⟩ := bind_eq_ok.1 h
  exact Spec.putBesideBodies_holds _ _ _ _ _ h

theorem Spec.rotatedApartBodies_holds : Spec.rotatedApartBodies := fun _ _ _ _ _ h => by
  simp only [Solid.rotatedApart, Res.during_eq_ok] at h
  obtain ⟨_, _, h⟩ := bind_eq_ok.1 h
  exact Spec.putBesideBodies_holds _ _ _ _ _ h

theorem Spec.duplicatedSolid_holds : Spec.duplicatedSolid := fun _ _ _ _ h => by
  simp only [Solid.duplicated, Res.during_eq_ok] at h
  obtain ⟨_, _, h⟩ := bind_eq_ok.1 h
  exact Spec.putBesideBodies_holds _ _ _ _ _ h

theorem Spec.duplicatedAroundSolid_holds : Spec.duplicatedAroundSolid := fun _ _ _ _ _ h => by
  simp only [Solid.duplicatedAround, Res.during_eq_ok] at h
  obtain ⟨_, _, h⟩ := bind_eq_ok.1 h
  exact Spec.putBesideBodies_holds _ _ _ _ _ h

theorem Spec.translatedBodies_holds : Spec.translatedBodies := fun _ _ _ _ _ _ h => by
  simp only [Bodies.translated, Res.during_eq_ok] at h
  obtain ⟨_, _, h⟩ := bind_eq_ok.1 h
  exact Spec.putAtBodies_holds _ _ _ _ _ _ h

theorem Spec.rotatedBodies_holds : Spec.rotatedBodies := fun _ _ _ _ _ _ _ h => by
  simp only [Bodies.rotated, Res.during_eq_ok] at h
  obtain ⟨_, _, h⟩ := bind_eq_ok.1 h
  exact Spec.putAtBodies_holds _ _ _ _ _ _ h

theorem Spec.duplicatedBodies_holds : Spec.duplicatedBodies := fun _ _ _ _ _ h => by
  simp only [Bodies.duplicated, Res.during_eq_ok] at h
  obtain ⟨_, _, h⟩ := bind_eq_ok.1 h
  exact Spec.putBesideBodies_holds _ _ _ _ _ h

theorem Spec.duplicatedAroundBodies_holds : Spec.duplicatedAroundBodies := fun _ _ _ _ _ _ h => by
  simp only [Bodies.duplicatedAround, Res.during_eq_ok] at h
  obtain ⟨_, _, h⟩ := bind_eq_ok.1 h
  exact Spec.putBesideBodies_holds _ _ _ _ _ h

end LeanKernel
