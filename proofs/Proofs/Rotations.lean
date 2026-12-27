import LeanKernel.Rotations
import Proofs.Placed
import Proofs.WellFormed

/-!
# The rotations of the regular solids

In this file we prove that the 12, 24 and 60 rotations that the kernel lists for the tetrahedron, the cube and the dodecahedron keep lengths and
angles, and are closed under one after the other.

## Main statements

* `LeanKernel.Spec.rotationsClosed`: one rotation of a group after another is a rotation of the group, and each has one that undoes it.
* `LeanKernel.RotationGroup.frame`: a rotation takes the axes to three vectors of length 1 square to each other.
* `LeanKernel.RotationGroup.toEach_spec`: the places that `RotationGroup.toEach` lists are the images of the vector by all rotations.

## Tags

rotation, symmetry, group
-/

namespace LeanKernel

namespace Rotation

/-- A rotation as a map of the points of space with real coordinates. -/
noncomputable def map (g : Rotation) (p : V3 ℝ) : V3 ℝ := V3.way g.i.real g.j.real g.k.real p

/-- The numbers of a rotation are fit. -/
def Fit (g : Rotation) : Prop := g.i.Fit ∧ g.j.Fit ∧ g.k.Fit

theorem real_on {g : Rotation} (hg : g.Fit) {p : P3} (hp : p.Fit) : (g.on p).real = g.map p.real := real_way hg.1 hg.2.1 hg.2.2 hp

theorem fit_on {g : Rotation} (hg : g.Fit) {p : P3} (hp : p.Fit) : (g.on p).Fit := fit_way hg.1 hg.2.1 hg.2.2 hp

theorem map_after {g h : Rotation} (hg : g.Fit) (hh : h.Fit) (p : V3 ℝ) : (h.after g).map p = h.map (g.map p) := by
  unfold map after
  rw [show (h.on g.i).real = _ from real_on hh hg.1, show (h.on g.j).real = _ from real_on hh hg.2.1,
    show (h.on g.k).real = _ from real_on hh hg.2.2]
  apply V3.ext' <;> simp only [map, V3.way, smul_x, smul_y, smul_z, add_x, add_y, add_z] <;> ring

theorem fit_after {g h : Rotation} (hg : g.Fit) (hh : h.Fit) : (h.after g).Fit := ⟨fit_on hh hg.1, fit_on hh hg.2.1, fit_on hh hg.2.2⟩

theorem map_one (p : V3 ℝ) : one.map p = p := by
  have o : ((1 : Surd)).val = 1 := Surd.val_one
  have z : ((0 : Surd)).val = 0 := (Surd.val_ofRat 0).trans (by simp)
  apply V3.ext' <;> simp only [map, one, vec, V3.real, V3.way, smul_x, smul_y, smul_z, add_x, add_y, add_z, o, z] <;> ring

/-- Whether two rotations are written with the same numbers (`Surd.same`). -/
def same (g h : Rotation) : Bool :=
  g.i.x.same h.i.x && g.i.y.same h.i.y && g.i.z.same h.i.z && g.j.x.same h.j.x && g.j.y.same h.j.y && g.j.z.same h.j.z &&
    g.k.x.same h.k.x && g.k.y.same h.k.y && g.k.z.same h.k.z

theorem eq_of_same {g h : Rotation} (e : g.same h = true) : g = h := by
  simp only [same, Bool.and_eq_true, Surd.same_iff] at e
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩, f⟩, i⟩, j⟩, k⟩ := e
  obtain ⟨⟨_, _, _⟩, ⟨_, _, _⟩, ⟨_, _, _⟩⟩ := g
  obtain ⟨⟨_, _, _⟩, ⟨_, _, _⟩, ⟨_, _, _⟩⟩ := h
  simp only at a b c d e f i j k
  subst a b c d e f i j k
  rfl

end Rotation

/-- One rotation of a group after another is a rotation of the group, and each has one that undoes it. -/
def Spec.rotationsClosed : Prop := ∀ G : RotationGroup,
  (∀ u ∈ G.all, ∀ g ∈ G.all, ∃ h ∈ G.all, ∀ p, h.map p = u.map (g.map p)) ∧ ∀ g ∈ G.all, ∃ h ∈ G.all, ∀ p, h.map (g.map p) = p

namespace RotationGroup

/-- The numbers of the rotations are fit, and the axes go to three vectors of length 1 square to each other. -/
theorem all_right (G : RotationGroup) : ∀ g ∈ G.all, (g.i.fits && g.j.fits && g.k.fits && g.i.dot g.i == 1 && g.j.dot g.j == 1 && g.k.dot g.k == 1 &&
    g.i.dot g.j == 0 && g.j.dot g.k == 0 && g.k.dot g.i == 0) = true := by
  cases G <;> decide +kernel

theorem fit {G : RotationGroup} {g : Rotation} (h : g ∈ G.all) : g.Fit := by
  have := G.all_right g h
  simp only [Bool.and_eq_true] at this
  exact ⟨V3.fits_iff.1 this.1.1.1.1.1.1.1.1, V3.fits_iff.1 this.1.1.1.1.1.1.1.2, V3.fits_iff.1 this.1.1.1.1.1.1.2⟩

theorem frame {G : RotationGroup} {g : Rotation} (h : g ∈ G.all) : Frame g.i.real g.j.real g.k.real 1 := by
  obtain ⟨fi, fj, fk⟩ := fit h
  have := G.all_right g h
  simp only [Bool.and_eq_true] at this
  obtain ⟨⟨⟨⟨⟨⟨-, ii⟩, jj⟩, kk⟩, ij⟩, jk⟩, ki⟩ := this
  have one : (1 : Surd).Fit := Surd.fit_ofRat 1
  have zero : (0 : Surd).Fit := Surd.fit_ofRat 0
  have z : ((0 : Surd)).val = 0 := (Surd.val_ofRat 0).trans (by simp)
  have told : ∀ {a b : P3} {x : Surd}, a.Fit → b.Fit → x.Fit → (a.dot b == x) = true → a.real.dot b.real = x.val := fun ha hb hx e => by
    rw [← real_dot ha hb]; exact (Surd.beq_spec (fit_dot ha hb) hx).1 e
  exact ⟨(told fi fi one ii).trans Surd.val_one, (told fj fj one jj).trans Surd.val_one, (told fk fk one kk).trans Surd.val_one,
    (told fi fj zero ij).trans z, (told fj fk zero jk).trans z, (told fk fi zero ki).trans z⟩

/-- Rotations keep the products of vectors. -/
theorem dot_map {G : RotationGroup} {g : Rotation} (h : g ∈ G.all) (a b : V3 ℝ) : (g.map a).dot (g.map b) = a.dot b :=
  ((frame h).dot a b).trans (one_mul _)

/-- The rotation `u` takes the group to itself: after each rotation of the group it is one of the group. -/
private def Keeps (G : RotationGroup) (u : Rotation) : Prop := u.Fit ∧ ∀ g ∈ G.all, ∃ h ∈ G.all, ∀ p, h.map p = u.map (g.map p)

private theorem keeps_one (G : RotationGroup) : G.Keeps .one :=
  ⟨⟨V3.fits_iff.1 (by decide +kernel), V3.fits_iff.1 (by decide +kernel), V3.fits_iff.1 (by decide +kernel)⟩,
    fun g hg => ⟨g, hg, fun p => (Rotation.map_one _).symm⟩⟩

private theorem Keeps.after {G : RotationGroup} {u v : Rotation} (hu : G.Keeps u) (hv : G.Keeps v) : G.Keeps (u.after v) := by
  refine ⟨Rotation.fit_after hv.1 hu.1, fun g hg => ?_⟩
  obtain ⟨h, hh, e⟩ := hv.2 g hg
  obtain ⟨k, hk, f⟩ := hu.2 h hh
  exact ⟨k, hk, fun p => by rw [f, e, Rotation.map_after hv.1 hu.1]⟩

private theorem Keeps.times {G : RotationGroup} {u : Rotation} (hu : G.Keeps u) : ∀ n, ∀ v ∈ u.times n, G.Keeps v
  | 0, _, h => by simp [Rotation.times] at h
  | n + 1, v, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact G.keeps_one
    · obtain ⟨w, hw, rfl⟩ := List.mem_map.1 h
      exact hu.after (hu.times n w hw)

/-- The turns that the group `G` is made from. -/
private def steps (G : RotationGroup) : List Rotation :=
  third :: halves ++ match G with | tetrahedron => [] | cube => [quarter] | dodecahedron => [fifth]

private theorem steps_keep (G : RotationGroup) :
    (G.steps.all fun u => u.i.fits && u.j.fits && u.k.fits && G.all.all fun g => G.all.any ((u.after g).same ·)) = true := by
  cases G <;> decide +kernel

private theorem keeps_step {G : RotationGroup} {u : Rotation} (h : u ∈ G.steps) : G.Keeps u := by
  have := List.all_eq_true.1 G.steps_keep u h
  simp only [Bool.and_eq_true, List.all_eq_true, List.any_eq_true] at this
  have fu : u.Fit := ⟨V3.fits_iff.1 this.1.1.1, V3.fits_iff.1 this.1.1.2, V3.fits_iff.1 this.1.2⟩
  refine ⟨fu, fun g hg => ?_⟩
  obtain ⟨h, hh, e⟩ := this.2 g hg
  exact ⟨h, hh, fun p => by rw [← Rotation.eq_of_same e, Rotation.map_after (fit hg) fu]⟩

private theorem keeps_twelve {G : RotationGroup} : ∀ u ∈ twelve, G.Keeps u := by
  intro u h
  obtain ⟨g, hg, h⟩ := List.mem_flatMap.1 h
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 h
  exact (keeps_step (by simp [steps, ht])).after ((keeps_step (by simp [steps])).times 3 g hg)

private theorem keeps_all {G : RotationGroup} : ∀ u ∈ G.all, G.Keeps u := by
  have more : ∀ {a : Rotation} {n : Nat}, G.Keeps a → ∀ u ∈ (a.times n).flatMap fun g => twelve.map (·.after g), G.Keeps u := by
    intro a n ha u h
    obtain ⟨g, hg, h⟩ := List.mem_flatMap.1 h
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 h
    exact (keeps_twelve t ht).after (ha.times n g hg)
  cases G with
  | tetrahedron => exact keeps_twelve
  | cube => exact more (keeps_step (by simp [steps]))
  | dodecahedron => exact more (keeps_step (by simp [steps]))

private theorem undone (G : RotationGroup) : (G.all.all fun g => G.all.any fun h => (h.after g).same .one) = true := by
  cases G <;> decide +kernel

/-- The places that `toEach` lists are the images of the vector by all rotations of the group. -/
theorem toEach_spec (G : RotationGroup) {v : P3} (hv : v.Fit) (x : V3 ℝ) :
    (∃ p ∈ (G.toEach v).map (·.2), p.real = x) ↔ ∃ g ∈ G.all, g.map v.real = x := by
  have go : ∀ (l : List Rotation) (acc : List (Rotation × P3)), (∀ g ∈ l, g.Fit) → (∀ q ∈ acc, q.2.Fit) →
      ((∃ q ∈ l.foldl (fun l g => let p := g.on v; if l.any (·.2 == p) then l else (g, p) :: l) acc, q.2.real = x) ↔
        (∃ q ∈ acc, q.2.real = x) ∨ ∃ g ∈ l, g.map v.real = x) := by
    intro l
    induction l with
    | nil => intro acc _ _; simp
    | cons g l ih =>
      intro acc hl ha
      have hg := hl g List.mem_cons_self
      have hon := Rotation.fit_on hg hv
      have hr := Rotation.real_on hg hv
      simp only [List.foldl_cons]
      by_cases h : (acc.any fun q => q.2 == g.on v) = true
      · rw [ite_eq_left h, ih acc (fun g h => hl g (List.mem_cons_of_mem _ h)) ha]
        obtain ⟨q, hq, e⟩ := List.any_eq_true.1 h
        clear h
        have e : q.2.real = g.map v.real := by
          rw [← hr]
          have fq := ha q hq
          have e : ((q.2.x == (g.on v).x) && ((q.2.y == (g.on v).y) && (q.2.z == (g.on v).z))) = true := e
          simp only [Bool.and_eq_true] at e
          exact V3.ext' ((Surd.beq_spec fq.1 hon.1).1 e.1) ((Surd.beq_spec fq.2.1 hon.2.1).1 e.2.1) ((Surd.beq_spec fq.2.2 hon.2.2).1 e.2.2)
        constructor
        · rintro (h | ⟨k, hk, h⟩)
          · exact .inl h
          · exact .inr ⟨k, List.mem_cons_of_mem _ hk, h⟩
        · rintro (h | ⟨k, hk, h⟩)
          · exact .inl h
          · rcases List.mem_cons.1 hk with rfl | hk
            · exact .inl ⟨q, hq, e.trans h⟩
            · exact .inr ⟨k, hk, h⟩
      · rw [ite_eq_right h, ih _ (fun g h => hl g (List.mem_cons_of_mem _ h))
          (fun q hq => by rcases List.mem_cons.1 hq with rfl | hq; exacts [hon, ha q hq])]
        simp only [List.mem_cons, exists_eq_or_imp, hr, or_assoc]
        exact or_left_comm
  have := go G.all [] (fun g h => fit h) (by simp)
  simp only [List.not_mem_nil, false_and, exists_false, false_or] at this
  rw [← this]
  simp only [toEach, List.map_reverse, List.mem_reverse, List.mem_map, Prod.exists, exists_eq_right]
  exact ⟨fun ⟨p, ⟨a, h⟩, e⟩ => ⟨a, p, h, e⟩, fun ⟨a, p, h, e⟩ => ⟨p, ⟨a, h⟩, e⟩⟩

/-- `toEach` picks rotations of the group. -/
theorem mem_of_mem_toEach (G : RotationGroup) (v : P3) : ∀ q ∈ G.toEach v, q.1 ∈ G.all := by
  have go : ∀ (l : List Rotation) (acc : List (Rotation × P3)), (∀ g ∈ l, g ∈ G.all) → (∀ q ∈ acc, q.1 ∈ G.all) →
      ∀ q ∈ l.foldl (fun l g => let p := g.on v; if l.any (·.2 == p) then l else (g, p) :: l) acc, q.1 ∈ G.all := by
    intro l
    induction l with
    | nil => intro acc _ ha; exact ha
    | cons g l ih =>
      intro acc hl ha
      refine ih _ (fun g h => hl g (List.mem_cons_of_mem _ h)) ?_
      dsimp only
      split
      · exact ha
      · intro q hq
        rcases List.mem_cons.1 hq with rfl | hq
        exacts [hl _ List.mem_cons_self, ha q hq]
  intro q hq
  exact go G.all [] (fun _ h => h) (by simp) q (List.mem_reverse.1 hq)

end RotationGroup

theorem Spec.rotationsClosed_holds : Spec.rotationsClosed := fun G => ⟨fun u hu => (RotationGroup.keeps_all u hu).2, fun g hg => by
  obtain ⟨h, hh, e⟩ := List.any_eq_true.1 (List.all_eq_true.1 G.undone g hg)
  exact ⟨h, hh, fun p => by rw [← Rotation.map_after (RotationGroup.fit hg) (RotationGroup.fit hh), Rotation.eq_of_same e, Rotation.map_one]⟩⟩

end LeanKernel
