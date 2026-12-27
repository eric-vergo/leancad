import LeanKernel.Contours
import Proofs.Profiles
import Proofs.Reported
import Proofs.Within

/-!
# Sections of an extrusion with holes

Each polygon encloses its region in the real plane, including the polygon
itself. A cut removes the region of each hole, including its boundary.
An island in a hole has its own rim. We use the raw point set throughout.

## Main statements

* `component_section` identifies every slice of a checked component and
  bounds the whole region by the rectangle containing its vertices.

Authors: Eric Vergo and GPT-6.3 Astra (OpenAI)
-/

namespace LeanKernel.Lettering

open Solid (P2 Perforated)

/-- The rectangular patch in the coordinates of the face. -/
def window (w h : ℝ) : Set (ℝ × ℝ) :=
  {q | (0 ≤ q.1 ∧ q.1 ≤ w) ∧ 0 ≤ q.2 ∧ q.2 ≤ h}

/-- Each vertex has well-formed coordinates in the rectangle. -/
def Vertex (w h : ℝ) (p : P2) : Prop :=
  (p.1.Fit ∧ p.2.Fit) ∧ (p.1.val, p.2.val) ∈ window w h

/-- Close a polygon back to its first point and take the region it encloses. -/
noncomputable def enclosed : List P2 → Set (ℝ × ℝ)
  | [] => ∅
  | p :: rest => Spec.region p (rest.map .to ++ [.to p])

/-- The part of a rim that survives its own holes. -/
def shape (o : Perforated) : Set (ℝ × ℝ) :=
  {q | q ∈ enclosed o.rim ∧ ∀ hole ∈ o.holes, q ∉ enclosed hole}

/-- A component is fit for placement. Its plane region is in the patch and its
raw points form the precise vertical product of that region and the height interval. -/
def ComponentSection : Prop :=
  ∀ {w h : ℝ} {loops : List (List P2)} {os : List Perforated} {o : Perforated}
    {lo hi : Surd}, lo.Fit → hi.Fit → (∀ l ∈ loops, ∀ p ∈ l, Vertex w h p) →
    Solid.outlines loops = .ok os → o ∈ os → (o.extrude lo hi).no = none →
      (o.extrude lo hi).Fit ∧ shape o ⊆ window w h ∧
        ∀ x : Space, x ∈ (o.extrude lo hi).points ↔
          (x 0, x 1) ∈ shape o ∧ lo.val ≤ x 2 ∧ x 2 ≤ hi.val

/-- Each coordinate of a point on a segment stays between the same limits
as the two endpoints. -/
private theorem between {a b t m : ℝ} (ha : 0 ≤ a ∧ a ≤ m) (hb : 0 ≤ b ∧ b ≤ m)
    (ht : 0 ≤ t) (ht' : t ≤ 1) : 0 ≤ a + (b - a) * t ∧ a + (b - a) * t ≤ m := by
  constructor
  · linarith only [mul_nonneg ht hb.1, mul_nonneg (sub_nonneg.mpr ht') ha.1]
  · linarith only [mul_nonneg ht (sub_nonneg.mpr hb.2),
      mul_nonneg (sub_nonneg.mpr ht') (sub_nonneg.mpr ha.2)]

private theorem kept_window (w h : ℝ) : Solid.Kept (Vertex w h) := by
  refine ⟨fun _ p => p.1, ?_⟩
  intro x y t hx hy ht t0 t1
  refine ⟨kept_fit.seg x y t hx.1 hy.1 ht t0 t1, ?_, ?_⟩
  · have f := (Surd.sub_fit hy.1.1 hx.1.1).1
    simp only [Surd.val_add, Surd.val_mul f.real ht.real, Surd.val_sub]
    exact between hx.2.1 hy.2.1 t0 t1
  · have f := (Surd.sub_fit hy.1.2 hx.1.2).1
    simp only [Surd.val_add, Surd.val_mul f.real ht.real, Surd.val_sub]
    exact between hx.2.2 hy.2.2 t0 t1

private theorem polygon {w h : ℝ} {l : List P2} {lo hi : Surd}
    (vertices : ∀ p ∈ l, Vertex w h p) (ok : (Solid.extrude l lo hi).no = none) :
    enclosed l ⊆ window w h ∧
      ∀ x : Space, x ∈ (Solid.extrude l lo hi).points ↔
        (x 0, x 1) ∈ enclosed l ∧ lo.val ≤ x 2 ∧ x 2 ≤ hi.val := by
  cases l with
  | nil =>
    have area := (Solid.extrude_eq ok).2.1
    exact absurd area (by decide +kernel)
  | cons p rest =>
    have fit := fun q m => (vertices q m).1
    obtain ⟨_, area, simple, cut, _, _⟩ := Solid.extrude_eq ok
    have parts := Solid.parts_turn (fun q m => fit q (mem_of_mem_tidied (mem_of_mem_ccw m))) cut
    constructor
    · rw [enclosed, Planar.outline_parts fit area simple cut]
      intro q hq
      obtain ⟨part, mp, inside⟩ := Set.mem_iUnion₂.mp hq
      obtain ⟨fs, conv, _, turn, _⟩ := parts part mp
      have bound := convexParts_spec (kept_window w h)
        (fun v mv => vertices v (mem_of_mem_tidied (mem_of_mem_ccw mv))) part mp
      exact part_in_box fs conv turn inside (fun v mv => (bound.1 v mv).2)
    · intro x
      rw [Solid.points_extrude fit ok]
      exact Iff.rfl

/-- Reversing or tidying an input loop and assigning it to a component
retain the same vertex bounds. -/
private theorem component_vertices {w h : ℝ} {loops : List (List P2)}
    {os : List Perforated} {o : Perforated}
    (vertices : ∀ l ∈ loops, ∀ p ∈ l, Vertex w h p)
    (made : Solid.outlines loops = .ok os) (member : o ∈ os) :
    (∀ p ∈ o.rim, Vertex w h p) ∧ ∀ l ∈ o.holes, ∀ p ∈ l, Vertex w h p := by
  have kept {l : List P2} (m : l ∈ loops.map Solid.tidied) (p : P2) (mp : p ∈ Solid.ccw l) :
      Vertex w h p := by
    obtain ⟨src, ms, rfl⟩ := List.mem_map.mp m
    exact vertices src ms p (mem_of_mem_tidied (mem_of_mem_ccw mp))
  obtain ⟨rims, assigned⟩ := Solid.fill_transitions loops os made
  constructor
  · have m := rims.mem_iff.mp (List.mem_map.mpr ⟨o, member, rfl⟩ :
        o.rim ∈ os.map Solid.Perforated.rim)
    obtain ⟨l, ml, eq⟩ := List.mem_map.mp m
    rw [← eq]
    exact kept (List.mem_filter.mp ml).1
  · intro l ml
    rw [(assigned.2.1 o member).2] at ml
    obtain ⟨src, ms, rfl⟩ := List.mem_map.mp (List.mem_filter.mp ml).1
    intro p mp
    exact kept (List.mem_filter.mp ms).1 p (List.mem_reverse.mp mp)

/-- Subtract exactly the regions enclosed by this component's holes. -/
theorem component_section : ComponentSection := by
  intro w h loops os o lo hi _ _ vertices made member ok
  obtain ⟨rim, holes⟩ := component_vertices vertices made member
  obtain ⟨outer, inner⟩ := Planar.no_cuts (l := o.holes.map fun l => Solid.extrude l lo hi)
    (a := Solid.extrude o.rim lo hi) ok
  obtain ⟨within, section_rim⟩ := polygon rim outer
  have hole := fun l m => polygon (holes l m)
    (inner _ (List.mem_map.mpr ⟨l, m, rfl⟩))
  refine ⟨Solid.fit_of_no ok, fun _ hq => within hq.1, ?_⟩
  intro x
  rw [Solid.Perforated.extrude, Planar.points_cuts, section_rim]
  constructor
  · rintro ⟨⟨outer, z⟩, clear⟩
    refine ⟨⟨outer, ?_⟩, z⟩
    intro l m hit
    exact clear _ (List.mem_map.mpr ⟨l, m, rfl⟩) (((hole l m).2 x).mpr ⟨hit, z⟩)
  · rintro ⟨⟨outer, clear⟩, z⟩
    refine ⟨⟨outer, z⟩, ?_⟩
    intro s hs hit
    obtain ⟨l, ml, rfl⟩ := List.mem_map.mp hs
    exact clear l ml (((hole l ml).2 x).mp hit).1

end LeanKernel.Lettering
