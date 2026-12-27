import LeanKernel.Polyhedron
import Proofs.ChamferTaken
import Proofs.Copies
import Proofs.Rotations

/-!
# The rotations of the polyhedra

In this file we prove that each of the 31 solids of `Solid.polyhedron` is the same set of points after each rotation of its group, the four with
rounded numbers too.

## Main statements

* `LeanKernel.Spec.polyhedronKept`: a polyhedron placed by a copy of the pattern `Pattern.turns` of its group has the points it had. It is a `Prop`, proved by
  `LeanKernel.Spec.polyhedronKept_holds`.

## Tags

polyhedron, rotation, symmetry, group
-/

open Set

namespace LeanKernel

/-- A polyhedron placed by any copy of the pattern of its own rotations has the points that it had. -/
def Spec.polyhedronKept : Prop := ∀ (kind : Polyhedron.Kind) (size : Polyhedron.Size) (f : String) (s t : Solid) (l : List Copy) (c : Copy),
  Solid.polyhedron kind size f = .ok s → s.Fit → (Pattern.turns kind.shape.group).copies = .ok l → c ∈ l → c.place s = .ok t →
    t.points = s.points

namespace Polyhedron

/-- The normals that the faces of each kind are made from are fit. -/
theorem fit_normals (kind : Kind) : ∀ f ∈ kind.shape.faces, ∀ n ∈ f.normals, n.Fit := by
  have : ∀ kind ∈ Kind.all, (kind.shape.faces.all fun f => f.normals.all V3.fits) = true := by decide +kernel
  have := this kind (by cases kind <;> decide)
  simp only [List.all_eq_true] at this
  exact fun f hf n hn => V3.fits_iff.1 (this f hf n hn)

/-- The points of a polyhedron, with its size: those inside the images of its faces by all rotations, each face at its distance in the shape times
the number that `Shape.factor` gives for the size. -/
theorem mem_points_factor {kind : Kind} {size : Size} {f : String} {s : Solid} (h : Solid.polyhedron kind size f = .ok s) (hs : s.Fit) :
    ∃ k : Surd, kind.shape.factor size = .ok k ∧ ∀ x : Space, x ∈ s.points ↔ ∀ a ∈ kind.shape.faces, ∀ n ∈ a.normals,
      ∀ g ∈ kind.shape.group.all, (g.map n.real).dot (coords x) ≤ (a.far * k).val := by
  unfold Solid.polyhedron at h
  simp only [Res.asked, bind, Except.bind] at h
  cases hk : kind.shape.factor size with
  | error e => rw [hk] at h; simp [Except.mapError] at h
  | ok k =>
    rw [hk] at h
    simp only [Except.mapError, pure, Except.pure, Except.ok.injEq] at h
    subst h
    refine ⟨k, rfl, fun x => ?_⟩
    have plane : ∀ a ∈ kind.shape.faces, ∀ m ∈ kind.shape.normals a, m.Fit ∧ (a.far * k).Fit := fun a ha m hm =>
      hs (.plane m (a.far * k), false) (List.mem_map.2 ⟨(a.name, .plane m (a.far * k)), List.mem_flatMap.2 ⟨a, ha, List.mem_map.2 ⟨m, hm, rfl⟩⟩, rfl⟩)
    refine Iff.trans (b := ∀ a ∈ kind.shape.faces, ∀ m ∈ kind.shape.normals a, m.real.dot (coords x) ≤ (a.far * k).val) ?_
      (forall₂_congr fun a ha => ⟨fun hx n hn g hg => ?_, fun hx m hm => ?_⟩)
    · constructor
      · intro hx a ha m hm
        have := hx (.plane m (a.far * k), false)
          (List.mem_map.2 ⟨(a.name, .plane m (a.far * k)), List.mem_flatMap.2 ⟨a, ha, List.mem_map.2 ⟨m, hm, rfl⟩⟩, rfl⟩)
        exact (Spec.sideAt_plane_nonpos _ _ _).1 this
      · intro hx q hq
        obtain ⟨⟨_, p⟩, hp, rfl⟩ := List.mem_map.1 hq
        obtain ⟨a, ha, hp⟩ := List.mem_flatMap.1 hp
        obtain ⟨m, hm, e⟩ := List.mem_map.1 hp
        cases e
        exact (Spec.sideAt_plane_nonpos _ _ _).2 (hx a ha m hm)
    · obtain ⟨p, hp, e⟩ := (kind.shape.group.toEach_spec (fit_normals kind a ha n hn) (g.map n.real)).2 ⟨g, hg, rfl⟩
      rw [← e]
      exact hx p (List.mem_flatMap.2 ⟨n, hn, hp⟩)
    · obtain ⟨n, hn, hp⟩ := List.mem_flatMap.1 hm
      obtain ⟨g, hg, e⟩ := (kind.shape.group.toEach_spec (fit_normals kind a ha n hn) m.real).1 ⟨m, hp, rfl⟩
      rw [← e]
      exact hx n hn g hg

/-- The points of a polyhedron: those inside the images of its faces by all rotations. `mem_points_factor` tells the number `k`. -/
theorem mem_points {kind : Kind} {size : Size} {f : String} {s : Solid} (h : Solid.polyhedron kind size f = .ok s) (hs : s.Fit) :
    ∃ k : Surd, ∀ x : Space, x ∈ s.points ↔ ∀ a ∈ kind.shape.faces, ∀ n ∈ a.normals, ∀ g ∈ kind.shape.group.all,
      (g.map n.real).dot (coords x) ≤ (a.far * k).val :=
  let ⟨k, _, hk⟩ := mem_points_factor h hs
  ⟨k, hk⟩

/-- A rotation of its group takes a polyhedron into itself. -/
theorem map_mem {kind : Kind} {size : Size} {f : String} {s : Solid} (h : Solid.polyhedron kind size f = .ok s) (hs : s.Fit)
    {g : Rotation} (hg : g ∈ kind.shape.group.all) {x y : Space} (hy : coords y = g.map (coords x)) (hx : x ∈ s.points) : y ∈ s.points := by
  obtain ⟨k, hk⟩ := mem_points h hs
  refine (hk y).2 fun a ha n hn r hr => ?_
  obtain ⟨closed, inverse⟩ := Spec.rotationsClosed_holds kind.shape.group
  obtain ⟨u, hu, e⟩ := inverse g hg
  obtain ⟨v, hv, e'⟩ := closed u hu r hr
  -- What undoes the rotation takes the product to that of `x` with another of the normals.
  rw [← RotationGroup.dot_map hu, hy, e, ← e']
  exact (hk x).1 hx a ha n hn v hv

end Polyhedron

theorem Spec.polyhedronKept_holds : Spec.polyhedronKept := by
  intro kind size f s t l c h hs hl hc ht
  -- The copy is that of a rotation, and its frame is at the origin.
  have ⟨g, hg, hmap⟩ : ∃ g ∈ kind.shape.group.all, ∀ x, coords (c.map x) = g.map (coords x) := by
    simp only [Pattern.copies, Option.any_none, Bool.false_eq_true, ite_false, pure, Except.pure, Except.ok.injEq] at hl
    subst hl
    obtain ⟨⟨g, n⟩, hq, rfl⟩ := List.mem_map.1 hc
    have hg : g ∈ kind.shape.group.all := List.fst_mem_of_mem_zipIdx hq
    refine ⟨g, hg, fun x => ?_⟩
    by_cases h0 : n = 0
    · subst h0
      have first : kind.shape.group.all[0]? = some .one := by cases kind.shape.group <;> decide +kernel
      have : g = .one := Option.some.inj ((List.mem_zipIdx_iff_getElem?.1 hq).symm.trans first)
      subst this
      simp only [Copy.map, decide_true, ite_true, Rotation.map_one]
    · have fg := RotationGroup.fit hg
      have o : (vec 0 0 0 - g.on (vec 0 0 0)).real = ⟨0, 0, 0⟩ := by
        have z : ((0 : Surd)).val = 0 := (Surd.val_ofRat 0).trans (by simp)
        rw [real_sub3, Rotation.real_on fg fit_zero3]
        apply V3.ext' <;> simp only [Rotation.map, vec, V3.real, V3.way, smul_x, smul_y, smul_z, add_x, add_y, add_z, sub_x, sub_y, sub_z, z] <;> ring
      simp only [Copy.map, h0, decide_false, Bool.false_eq_true, ite_false]
      have : ∀ u i j k : P3, u.real = ⟨0, 0, 0⟩ → coords (u.toSpace + x 0 • i.toSpace + x 1 • j.toSpace + x 2 • k.toSpace) =
          V3.way i.real j.real k.real (coords x) := fun u i j k hu => by
        have a := congrArg V3.x hu; have b := congrArg V3.y hu; have c := congrArg V3.z hu
        apply V3.ext'
        · change u.x.val + x 0 * i.x.val + x 1 * j.x.val + x 2 * k.x.val = x 0 * i.x.val + x 1 * j.x.val + x 2 * k.x.val
          rw [show u.x.val = 0 from a, zero_add]
        · change u.y.val + x 0 * i.y.val + x 1 * j.y.val + x 2 * k.y.val = x 0 * i.y.val + x 1 * j.y.val + x 2 * k.y.val
          rw [show u.y.val = 0 from b, zero_add]
        · change u.z.val + x 0 * i.z.val + x 1 * j.z.val + x 2 * k.z.val = x 0 * i.z.val + x 1 * j.z.val + x 2 * k.z.val
          rw [show u.z.val = 0 from c, zero_add]
      exact this _ _ _ _ o
  obtain ⟨e, he, hp, -⟩ := c.place_spec (Pattern.fit_copies (p := .turns kind.shape.group) fit_zero3 hl c hc) hs ht
  have into : ∀ x ∈ s.points, e x ∈ s.points := fun x hx => Polyhedron.map_mem h hs hg ((congrArg coords (he x)).trans (hmap x)) hx
  rw [hp]
  refine Subset.antisymm (image_subset_iff.2 into) fun y hy => ⟨e.symm y, ?_, e.apply_symm_apply y⟩
  obtain ⟨u, hu, one⟩ := (Spec.rotationsClosed_holds kind.shape.group).2 g hg
  refine Polyhedron.map_mem h hs hu (x := y) ?_ hy
  have : coords y = g.map (coords (e.symm y)) := by rw [← hmap, ← he, e.apply_symm_apply]
  rw [this, one]

end LeanKernel
