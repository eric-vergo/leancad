import LeanKernel.Resized
import Proofs.Copies
import Proofs.Setback

/-!
# Parts and bodies scaled, and made thicker or thinner

In this file we prove that a part scaled about a point is its image by the similarity about that point, how exact an offset
is, and which bodies the two features give.

## Main statements

* `LeanKernel.Spec.scaledAboutPoints`: a scaled part is the image of the part under `x ↦ c + k (x - c)`.
* `LeanKernel.Spec.offsetByMark`: an offset is no more exact than the boundary it is made from.
* `LeanKernel.Spec.scaledAboutBodies`, `LeanKernel.Spec.offsetByBodies`: which bodies the features give.

Each is a `Prop`, proved by the theorem named after it with `_holds`.

## Tags

scale, similarity, offset, exactness, mark
-/

open Set

namespace LeanKernel

namespace Spec

/-- A part scaled by `k` about `c` is its image under the map that multiplies each distance from `c` by `k`. -/
def scaledAboutPoints : Prop := ∀ (s t : Solid) (k : Surd) (c : P3), s.Fit → k.Fit → c.Fit →
  s.scaledAbout k c = .ok t → t.points = (fun x => (1 - k.val) • c.toSpace + k.val • x) '' s.points

/-- An offset of a solid is no more exact than the boundary that its faces are found on. -/
def offsetByMark : Prop := ∀ (s t : Solid) (b : Brep) d rounded,
  Brep.make s = .ok b → s.offsetBy d rounded = .ok t → t.exactness ≤ b.exactness

/-- A scale of bodies gives in the place of each, in order, that body, or its recipe scaled under the same name. -/
def scaledAboutBodies : Prop := ∀ (b t : Bodies) (k : Surd) (c : P3) (only : List String), b.scaledAbout k c only = .ok t →
  List.Forall₂ (fun x y => y = x ∨ ∃ s, x.solid.scaledAbout k c = .ok s ∧ s.refusal? = none ∧ y = .of x.name s) b.list t.list

/-- An offset of bodies gives in the place of each, in order, that body, or the offset of its recipe under the same name. -/
def offsetByBodies : Prop := ∀ (b t : Bodies) (d : Surd) (only : List String) (rounded : Bool), b.offsetBy d only rounded = .ok t →
  List.Forall₂ (fun x y => y = x ∨ ∃ s, x.solid.offsetBy d rounded = .ok s ∧ s.refusal? = none ∧ y = .of x.name s) b.list t.list

end Spec

private theorem bind_eq_ok {ε α β : Type} {m : Except ε α} {f : α → Except ε β} {t : β} :
    m >>= f = .ok t ↔ ∃ x, m = .ok x ∧ f x = .ok t := by
  cases m <;> simp [bind, Except.bind]

theorem Spec.offsetByMark_holds : Spec.offsetByMark := fun s t b d rounded h1 h => by
  simp only [Solid.offsetBy, Res.asked_eq_ok] at h
  split at h
  · simp [bind, Except.bind] at h
  obtain ⟨b', hb, h⟩ := bind_eq_ok.1 h
  obtain rfl : b = b' := Except.ok.inj (h1.symm.trans hb)
  split at h <;>
  · obtain ⟨_, -, h⟩ := bind_eq_ok.1 h
    obtain ⟨_, -, h⟩ := bind_eq_ok.1 h
    split at h
    · simp [bind, Except.bind] at h
    · cases h; exact Solid.withMark_le _ _

private theorem onEach_mono {b t : Bodies} {l : List String} {change : Solid → Res Solid} (h : b.onEach l change = .ok t) :
    List.Forall₂ (fun x y => y = x ∨ ∃ s, change x.solid = .ok s ∧ s.refusal? = none ∧ y = .of x.name s) b.list t.list :=
  (Spec.onEachBodies_holds b t l change h).imp fun _ _ hx => hx.imp (·.2) (·.2)

theorem Spec.scaledAboutBodies_holds : Spec.scaledAboutBodies := fun _ _ _ _ _ h => onEach_mono h
theorem Spec.offsetByBodies_holds : Spec.offsetByBodies := fun _ _ _ _ _ h => onEach_mono h

theorem Spec.scaledAboutPoints_holds : Spec.scaledAboutPoints := fun s t k c hs hk hc h => by
  simp only [Solid.scaledAbout] at h
  split at h
  · simp [bind, Except.bind] at h
  have h0 : (0 : Surd).Fit := Surd.fit_ofRat 0
  have hp : s.placed (c - c.smul k) (vec k 0 0) (vec 0 k 0) (vec 0 0 k) = .ok t := by
    revert h
    cases s.placed (c - c.smul k) (vec k 0 0) (vec 0 k 0) (vec 0 0 k) <;> simp [Res.calledAs, Except.mapError]
  obtain ⟨U, hr, hU, hp⟩ := exists_scaling_of_placed hs (Solid.fit_sub3 hc (fit_smul hk hc)) ⟨hk, h0, h0⟩ ⟨h0, hk, h0⟩ ⟨h0, h0, hk⟩ hp
  have v0 : (0 : Surd).val = 0 := Surd.val_nil
  have sub : (c - c.smul k).real = c.real - c.real.smul k.val := by
    rw [← real_smul hk hc]
    apply V3.ext' <;> exact Surd.val_sub _ _
  rw [hp]
  congr 1
  funext x
  rw [hU]
  ext a
  have e : ∀ (q : P3) (f : V3 ℝ → ℝ) (a : Fin 3), q.toSpace a = f q.real → q.toSpace a = f q.real := fun _ _ _ h => h
  fin_cases a
  · change (c - c.smul k).real.x + x 0 * k.val + x 1 * (0 : Surd).val + x 2 * (0 : Surd).val = (1 - k.val) * c.real.x + k.val * x 0
    rw [sub, v0]
    change c.real.x - _ + _ + _ + _ = _
    simp only [smul_x]; ring
  · change (c - c.smul k).real.y + x 0 * (0 : Surd).val + x 1 * k.val + x 2 * (0 : Surd).val = (1 - k.val) * c.real.y + k.val * x 1
    rw [sub, v0]
    change c.real.y - _ + _ + _ + _ = _
    simp only [smul_y]; ring
  · change (c - c.smul k).real.z + x 0 * (0 : Surd).val + x 1 * (0 : Surd).val + x 2 * k.val = (1 - k.val) * c.real.z + k.val * x 2
    rw [sub, v0]
    change c.real.z - _ + _ + _ + _ = _
    simp only [smul_z]; ring

end LeanKernel
