import LeanKernel.Threading

/-!
# The mark of a threaded rod and of a tapped hole

A thread is a shape in floating point, so whatever is cut with one is approximate, also where the solid it is cut into is exact. In particular it is
no more exact than the boundary from which the edge and the diameter are read.

## Main statements

* `threadedMark` and `tappedMark` are the marks of `Solid.threaded` and `Solid.tapped`.

## Tags

thread, exactness, mark, boundary
-/

namespace LeanKernel.Spec

/-- A rod with a thread is approximate, and so no more exact than the boundary of the rod. -/
def threadedMark : Prop := ∀ (s : Solid) (t : Loft.Built) (edge : EdgePick) (diameter pitch length chamfer clearance : Surd) (hand : Approx.Hand),
  s.threaded edge diameter pitch length chamfer clearance hand = .ok t →
    t.mark = .approximate ∧ ∀ b, Brep.make s = .ok b → t.mark ≤ b.exactness

/-- A part with a tapped hole is approximate, and so no more exact than the boundary of the part. -/
def tappedMark : Prop := ∀ (s : Solid) (t : Loft.Built) (edge : EdgePick) (diameter pitch length chamfer clearance : Surd) (hand : Approx.Hand),
  s.tapped edge diameter pitch length chamfer clearance hand = .ok t →
    t.mark = .approximate ∧ ∀ b, Brep.make s = .ok b → t.mark ≤ b.exactness

private theorem least {t : Loft.Built} {s : Solid} (h : t.mark = .approximate) :
    t.mark = .approximate ∧ ∀ b, Brep.make s = .ok b → t.mark ≤ b.exactness := by
  refine ⟨h, fun b _ => ?_⟩
  rw [h]
  rfl

private theorem min_approximate (e : Exactness) : e.min .approximate = .approximate := by cases e <;> rfl

private theorem bound {α β : Type} {x : Res α} {f : α → Res β} {y : β} (h : x >>= f = .ok y) : ∃ a, x = .ok a ∧ f a = .ok y := by
  cases x
  · cases h
  · exact ⟨_, rfl, h⟩

private theorem thread_mark {diameter pitch length clearance depth : Surd} {hand : Approx.Hand} {side : Approx.Side} {f : FaceFrame}
    {t : Loft.Built} (h : Approx.thread diameter pitch length hand side clearance depth f = .ok t) : t.mark = .approximate := by
  unfold Approx.thread Res.during Approx.made at h
  dsimp only at h
  split at h
  · cases h
  · cases hs : (Approx.threadOf diameter pitch length hand side clearance depth).sheets {} <;> rw [hs] at h <;> cases h
    rfl

/-- What a rod is cut to, by the limit of its radius or by a chamfer, leaves the thread in the recipe. -/
theorem threadedMark_holds : threadedMark := by
  intro s t edge diameter pitch length chamfer clearance hand h
  obtain ⟨⟨f, r⟩, _, h⟩ := bound h
  obtain ⟨u, hu, h⟩ := bound h
  have hu := thread_mark hu
  refine least ?_
  dsimp only at h
  -- The thread stays the first part of the recipe, under at most two intersections with solids.
  have cut (x : Loft.Built) (c : Solid) (hx : x.mark = .approximate) : (x ∩ Loft.Built.solid c).mark = .approximate := by
    change Exactness.min x.mark _ = _
    rw [hx]
    rfl
  split at h <;> split at h <;> rw [← Except.ok.inj h]
  · exact cut _ _ hu
  · exact hu
  · exact cut _ _ (cut _ _ hu)
  · exact cut _ _ hu

/-- The thread is taken away from the part, and stays in its recipe. -/
theorem tappedMark_holds : tappedMark := by
  intro s t edge diameter pitch length chamfer clearance hand h
  obtain ⟨⟨f, r⟩, _, h⟩ := bound h
  obtain ⟨u, hu, h⟩ := bound h
  cases h
  refine least ?_
  change Exactness.min _ u.mark = _
  rw [thread_mark hu, min_approximate]

end LeanKernel.Spec
