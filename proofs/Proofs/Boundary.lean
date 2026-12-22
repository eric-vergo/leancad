import Proofs.BlockArea
import Proofs.Decide
import Proofs.WellFormed

/-!
# The boundary that the kernel builds

In this file we study two statements of `Proofs/Meaning.lean` about the faces that the kernel builds
for a recipe: that they make up the boundary of the regularized point set (`Spec.boundaryFaces`),
and that the loops of flat faces bound them (`Spec.flatFaces`). Both are goals: nothing here proves
them for every recipe. We prove what each of them says of one recipe, the unit block, so neither is
vacuous there, and we carry over to regularized sets the two theorems of `Proofs/Decide.lean` on the
kernel's local test for a face, on which a general proof rests.

For the unit block the kernel's own computation is run by the proof checker, and gives a list of
six planes, each with a side and four segments. That the list is right about the block is then a
statement about points: for a box, the part of the boundary that belongs to a side is the face of
the box on that side.

## Main statements

* `LeanKernel.eventually_mem_closure_interior_congr`: whether the points near a point are in the
  closure of the interior of a set depends only on the set near that point.
* `LeanKernel.Brep.faceAt_none_told_regular`, `LeanKernel.Brep.faceAt_some_regular`: what the
  kernel's local test for a face says of the regularized set.
* `LeanKernel.Face.patch_box`: the part of the boundary of a box that belongs to a side.
* `LeanKernel.Anchor.unitBlock_boundaryFaces`, `LeanKernel.Anchor.unitBlock_flatFaces`: the
  conclusions of the two statements hold for the unit block.

## Tags

boundary representation, face, loop, regularized set, block
-/

open Set Topology Filter

namespace LeanKernel

/-! ### Regularization is local -/

section Local

variable {X : Type*} [TopologicalSpace X]

/-- Two sets with the same points near `x` have closures of their interiors with the same points
near `x`. -/
theorem eventually_mem_closure_interior_congr {A B : Set X} {x : X}
    (h : ∀ᶠ y in 𝓝 x, y ∈ A ↔ y ∈ B) :
    ∀ᶠ y in 𝓝 x, y ∈ closure (interior A) ↔ y ∈ closure (interior B) := by
  filter_upwards [h.eventually_nhds.eventually_nhds] with y hy
  rw [mem_closure_iff_frequently, mem_closure_iff_frequently]
  refine frequently_congr (hy.mono fun z hz => ?_)
  rw [mem_interior_iff_mem_nhds, mem_interior_iff_mem_nhds]
  exact eventually_congr hz

/-- Two sets with the same points near `x` have closures of their interiors whose boundaries agree
at `x`. -/
theorem mem_frontier_closure_interior_congr {A B : Set X} {x : X}
    (h : ∀ᶠ y in 𝓝 x, y ∈ A ↔ y ∈ B) :
    x ∈ frontier (closure (interior A)) ↔ x ∈ frontier (closure (interior B)) :=
  Brep.frontier_congr (eventually_mem_closure_interior_congr h)

namespace Brep

open Classical in
/-- Where the kernel finds no face, and the sides of all other surfaces are known, the regularized
set has no boundary. -/
theorem faceAt_none_told_regular {sides : ℕ → Set X} {r : Rule} {n i : ℕ}
    {within : ℕ → Option Bool} {x : X} (hn : ∀ i ∈ r.uses, i < n) (h : Near sides within i x)
    (all : ∀ j ∈ r.uses, j ≠ i → (within j).isSome) (e : faceAt r n i within = some none) :
    x ∉ frontier (closure (interior (body sides r))) := fun hx =>
  faceAt_none_told hn h all e (frontier_closure_interior_subset hx)

/-- Where the kernel finds a face, the regularized set is, near the point, that of one side of the
surface: of the inside where `v` is `true`, and otherwise of the outside. -/
theorem faceAt_some_regular {sides : ℕ → Set X} {r : Rule} {n i : ℕ} {within : ℕ → Option Bool}
    {x : X} {v : Bool} (hn : ∀ i ∈ r.uses, i < n) (h : Near sides within i x)
    (e : faceAt r n i within = some (some v)) :
    ∀ᶠ y in 𝓝 x, y ∈ closure (interior (body sides r)) ↔
      y ∈ closure (interior (if v = true then sides i else (sides i)ᶜ)) := by
  refine eventually_mem_closure_interior_congr ((faceAt_some hn h e).2.mono fun y hy => ?_)
  rw [hy]
  cases v <;> simp

end Brep

end Local

/-! ### The parts of the boundary of a box -/

/-- The side of a plane whose normal is `k` times the direction of the coordinate `i`. -/
theorem sideAt_plane_coord {n : P3} {d : Surd} {i : Fin 3} {k c : ℝ}
    (hn : ∀ x : Space, inner ℝ n.toSpace x = k * x i) (hd : d.val = k * c) (x : Space) :
    (Surf.plane n d).sideAt (coords x) = SignType.sign (k * (x i - c)) := by
  rw [mul_sub, ← hn, ← hd, inner_toSpace]
  rfl

/-- The points of space with every coordinate but `i` strictly between two bounds are an open
set, near each of its points. -/
theorem eventually_forall_ne {a b : R3} {i : Fin 3} {x : Space}
    (hx : ∀ j ≠ i, a j < x j ∧ x j < b j) : ∀ᶠ y in 𝓝 x, ∀ j ≠ i, a j < y j ∧ y j < b j := by
  have c : ∀ j : Fin 3, Continuous fun y : Space => y j := fun j =>
    (EuclideanSpace.proj j).continuous
  refine eventually_all.2 fun j => ?_
  by_cases h : j = i
  · exact .of_forall fun _ n => absurd h n
  · have o : IsOpen {y : Space | a j < y j ∧ y j < b j} :=
      (isOpen_lt continuous_const (c j)).inter (isOpen_lt (c j) continuous_const)
    exact (o.eventually_mem (hx j h)).mono fun _ hy _ => hy

section Box

variable {a b : R3} {F : Face} {n : P3} {d : Surd} {i : Fin 3} {k c : ℝ}

/-- A point of a face of a box, off the edges of the face, is a clear point of a plane that carries
the face and points out of the box. -/
theorem Face.mem_clear_box (h : ∀ i, a i < b i) (hs : F.surf = .plane n d) (ho : F.out = true)
    (hn : ∀ x : Space, inner ℝ n.toSpace x = k * x i) (hd : d.val = k * c)
    (hk : 0 < k ∧ c = b i ∨ k < 0 ∧ c = a i) {x : Space} (hi : x i = c)
    (hx : ∀ j ≠ i, a j < x j ∧ x j < b j) :
    x ∈ F.clear ((WithLp.ofLp : Space → R3) ⁻¹' Icc a b) := by
  have ci : Continuous fun y : Space => y i := (EuclideanSpace.proj i).continuous
  refine ⟨by rw [hs, sideAt_plane_coord hn hd, hi, sub_self, mul_zero, sign_zero], ?_⟩
  have near : ∀ᶠ y : Space in 𝓝 x, (0 < k → a i < y i) ∧ (k < 0 → y i < b i) := by
    rcases hk with ⟨k0, rfl⟩ | ⟨k0, rfl⟩
    · have l : a i < x i := hi ▸ h i
      exact ((isOpen_lt continuous_const ci).eventually_mem l).mono
        fun y hy => ⟨fun _ => hy, fun k1 => absurd k1 k0.not_gt⟩
    · have l : x i < b i := hi ▸ h i
      exact ((isOpen_lt ci continuous_const).eventually_mem l).mono
        fun y hy => ⟨fun k1 => absurd k1 k0.not_gt, fun _ => hy⟩
  filter_upwards [near, eventually_forall_ne hx] with y hy hj
  rw [ho, ite_eq_left rfl, hs, sideAt_plane_coord hn hd, sign_nonpos_iff]
  have split : y ∈ (WithLp.ofLp : Space → R3) ⁻¹' Icc a b ↔ a i ≤ y i ∧ y i ≤ b i := by
    refine ⟨fun m => ⟨m.1 i, m.2 i⟩, fun m => ⟨fun j => ?_, fun j => ?_⟩⟩
    · rcases eq_or_ne j i with rfl | e
      exacts [m.1, (hj j e).1.le]
    · rcases eq_or_ne j i with rfl | e
      exacts [m.2, (hj j e).2.le]
  rw [split]
  rcases hk with ⟨k0, rfl⟩ | ⟨k0, rfl⟩
  · rw [show k * (y i - b i) ≤ 0 ↔ y i ≤ b i by constructor <;> intro _ <;> nlinarith]
    exact ⟨fun m => m.2, fun m => ⟨(hy.1 k0).le, m⟩⟩
  · rw [show k * (y i - a i) ≤ 0 ↔ a i ≤ y i by constructor <;> intro _ <;> nlinarith]
    exact ⟨fun m => m.1, fun m => ⟨m, (hy.2 k0).le⟩⟩

/-- The part of the boundary of a box that belongs to a plane which carries a face of the box, and
which points out of the box, is that face. -/
theorem Face.patch_box (h : ∀ i, a i < b i) (hs : F.surf = .plane n d) (ho : F.out = true)
    (hn : ∀ x : Space, inner ℝ n.toSpace x = k * x i) (hd : d.val = k * c)
    (hk : 0 < k ∧ c = b i ∨ k < 0 ∧ c = a i) :
    F.patch ((WithLp.ofLp : Space → R3) ⁻¹' Icc a b) = EuclideanSpace.face a b i c := by
  have k0 : k ≠ 0 := by rcases hk with ⟨h, -⟩ | ⟨h, -⟩ <;> [exact h.ne'; exact h.ne]
  refine (closure_minimal ?_ (EuclideanSpace.isClosed_face a b i c)).antisymm ?_
  · rintro x ⟨h0, hx⟩
    refine ⟨hx.self_of_nhds.2 ?_, ?_⟩
    · rw [ho, ite_eq_left rfl, h0]
    · rw [hs, sideAt_plane_coord hn hd, sign_eq_zero_iff, mul_eq_zero, sub_eq_zero] at h0
      exact h0.resolve_left k0
  · rintro x ⟨hx, hi⟩
    -- The point is a limit of points on the way to the middle of the face.
    let m : Space := WithLp.toLp 2 fun j => if j = i then c else (a j + b j) / 2
    have t : Tendsto (fun t : ℝ => x + t • (m - x)) (𝓝[>] 0) (𝓝 x) := by
      have : Tendsto (fun t : ℝ => x + t • (m - x)) (𝓝 0) (𝓝 (x + (0 : ℝ) • (m - x))) :=
        Continuous.tendsto (by fun_prop) 0
      rw [zero_smul, add_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    refine mem_closure_of_tendsto t ?_
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with s hs'
    refine Face.mem_clear_box h hs ho hn hd hk ?_ fun j hj => ?_
    · change x i + s * (m i - x i) = c
      rw [show m i = c from ite_eq_left rfl, hi, sub_self, mul_zero, add_zero]
    · change a j < x j + s * (m j - x j) ∧ x j + s * (m j - x j) < b j
      rw [show m j = (a j + b j) / 2 from ite_eq_right hj]
      have h1 : a j ≤ x j := hx.1 j
      have h2 : x j ≤ b j := hx.2 j
      have h3 := h j
      constructor <;> nlinarith [hs'.1, hs'.2]

end Box

/-! ### What the proof checker reads off a boundary -/

/-- The two ends of a straight edge whose numbers are fit, as points of the kernel. -/
def Edge.corners? (e : Edge) : Option (P3 × P3) :=
  match e.curve, e.ends with
  | .line p v, some (.t a, .t b) =>
    if p.fits && v.fits && a.fits && b.fits then some (p + v.smul a, p + v.smul b) else none
  | _, _ => none

/-- The ends that `Edge.corners?` computes are the ends of the edge as points of space. -/
theorem Edge.straight?_of_corners? {e : Edge} {P Q : P3} (h : e.corners? = some (P, Q)) :
    e.straight? = some (P.toSpace, Q.toSpace) := by
  have at_ : ∀ {p v : P3} {t : Surd}, v.Fit → t.Fit →
      (p + v.smul t).toSpace = p.toSpace + t.val • v.toSpace := fun {p v t} hv ht => by
    ext i
    fin_cases i
    · exact (Surd.val_add _ _).trans (congrArg _ (Surd.val_mul ht.real hv.1.real))
    · exact (Surd.val_add _ _).trans (congrArg _ (Surd.val_mul ht.real hv.2.1.real))
    · exact (Surd.val_add _ _).trans (congrArg _ (Surd.val_mul ht.real hv.2.2.real))
  unfold Edge.corners? at h
  unfold Edge.straight?
  split at h
  · rename_i p v a b hc he
    rw [hc, he]
    split_ifs at h with f
    simp only [Bool.and_eq_true, V3.fits_iff, Surd.fits_iff] at f
    obtain ⟨⟨⟨-, hv⟩, ha⟩, hb⟩ := f
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp only [at_ hv ha, at_ hv hb]
  · simp at h

/-- A flat face as numbers: its plane, its side and, for each edge, the direction and the ends. -/
def Face.facet? (F : Face) : Option (P3 × Surd × Bool × List (Bool × Option (P3 × P3))) :=
  match F.surf with
  | .plane n d => some (n, d, F.out, F.loops.flatten.map fun c => (c.fwd, c.edge.corners?))
  | _ => none

set_option synthInstance.maxSize 1000 in
-- The numbers of a face are a nested product, and the search for this instance meets many others.
/-- Whether two flat faces have the same numbers can be decided. -/
instance : DecidableEq (P3 × Surd × Bool × List (Bool × Option (P3 × P3))) := inferInstance

namespace Anchor

/-! ### The six faces of the unit block -/

/-- A face of the unit block as rational numbers: the coordinate `i` that is constant on it, whether
it is the upper of the two, and its edges with their directions and their ends. -/
structure Facet where
  /-- The coordinate that is constant on the face. -/
  i : Fin 3
  /-- Whether the constant is `1`, and not `0`. -/
  up : Bool
  /-- The edges: whether each runs forward, and its two ends. -/
  edges : List (Bool × (Fin 3 → ℚ) × (Fin 3 → ℚ))

namespace Facet

/-- The value of the constant coordinate. -/
def level (t : Facet) : ℚ := if t.up then 1 else 0

/-- The factor of the normal, which is a multiple of a coordinate direction and points out. -/
def factor (t : Facet) : ℚ := if t.up then 1 / 16 else -1 / 16

/-- The normal. -/
def normal (t : Facet) (j : Fin 3) : ℚ := if j = t.i then t.factor else 0

/-- The direction to the left of an edge from `P` to `Q`, seen from outside, where it runs forward,
and to the right of it where it runs backward. -/
def left (t : Facet) (f : Bool) (P Q : Fin 3 → ℚ) (j : Fin 3) : ℚ :=
  (if f then 1 else -1) * (t.normal (j + 1) * (Q (j + 2) - P (j + 2)) -
    t.normal (j + 2) * (Q (j + 1) - P (j + 1)))

/-- Whether a point is on the square that the face should be. -/
def On (t : Facet) (P : Fin 3 → ℚ) : Prop := (∀ j, 0 ≤ P j ∧ P j ≤ 1) ∧ P t.i = t.level

instance (t : Facet) (P : Fin 3 → ℚ) : Decidable (t.On P) := inferInstanceAs (Decidable (_ ∧ _))

/-- The conditions on the numbers under which the edges bound the square: each runs from one corner
to another with the square on its left, and each of the four sides of the square is an edge. -/
def Bounds (t : Facet) : Prop :=
  (∀ e ∈ t.edges, t.On e.2.1 ∧ t.On e.2.2 ∧ e.2.1 ≠ e.2.2 ∧
    t.On (e.2.1 + t.left e.1 e.2.1 e.2.2) ∧ t.On (e.2.2 + t.left e.1 e.2.1 e.2.2)) ∧
  ∀ j k : Fin 3, j ≠ t.i → k ≠ t.i → j ≠ k → ∀ z : Bool, ∃ e ∈ t.edges,
    e.2.1 j = (if z then 1 else 0) ∧ e.2.2 j = (if z then 1 else 0) ∧
      (e.2.1 k = 0 ∧ e.2.2 k = 1 ∨ e.2.1 k = 1 ∧ e.2.2 k = 0)

instance (t : Facet) : Decidable t.Bounds := inferInstanceAs (Decidable (_ ∧ _))

/-- A point with rational coordinates, as a point of the kernel. -/
def point (P : Fin 3 → ℚ) : P3 := vec (.ofRat (P 0)) (.ofRat (P 1)) (.ofRat (P 2))

/-- The numbers that the kernel should give for the face. -/
def numbers (t : Facet) : P3 × Surd × Bool × List (Bool × Option (P3 × P3)) :=
  (point t.normal, .ofRat (t.factor * t.level), true,
    t.edges.map fun e => (e.1, some (point e.2.1, point e.2.2)))

end Facet

/-- The six faces of the unit block, in the order in which the kernel gives them. -/
def unitFacets : List Facet :=
  [⟨0, true, [(true, ![1, 0, 0], ![1, 1, 0]), (true, ![1, 1, 0], ![1, 1, 1]),
      (true, ![1, 1, 1], ![1, 0, 1]), (true, ![1, 0, 1], ![1, 0, 0])]⟩,
    ⟨1, true, [(true, ![1, 1, 0], ![0, 1, 0]), (true, ![0, 1, 0], ![0, 1, 1]),
      (true, ![0, 1, 1], ![1, 1, 1]), (false, ![1, 1, 0], ![1, 1, 1])]⟩,
    ⟨2, true, [(true, ![0, 0, 1], ![1, 0, 1]), (false, ![1, 1, 1], ![1, 0, 1]),
      (false, ![0, 1, 1], ![1, 1, 1]), (true, ![0, 1, 1], ![0, 0, 1])]⟩,
    ⟨0, false, [(true, ![0, 1, 0], ![0, 0, 0]), (true, ![0, 0, 0], ![0, 0, 1]),
      (false, ![0, 1, 1], ![0, 0, 1]), (false, ![0, 1, 0], ![0, 1, 1])]⟩,
    ⟨1, false, [(true, ![0, 0, 0], ![1, 0, 0]), (false, ![1, 0, 1], ![1, 0, 0]),
      (false, ![0, 0, 1], ![1, 0, 1]), (false, ![0, 0, 0], ![0, 0, 1])]⟩,
    ⟨2, false, [(false, ![0, 0, 0], ![1, 0, 0]), (false, ![0, 1, 0], ![0, 0, 0]),
      (false, ![1, 1, 0], ![0, 1, 0]), (false, ![1, 0, 0], ![1, 1, 0])]⟩]

/-- The edges of each of the six faces bound its square. -/
theorem bounds_of_mem : ∀ t ∈ unitFacets, t.Bounds := by decide +kernel

/-- Each coordinate has a lower and an upper face. -/
theorem exists_facet : ∀ (i : Fin 3) (up : Bool), ∃ t ∈ unitFacets, t.i = i ∧ t.up = up := by
  decide +kernel

/-- What the kernel builds for the unit block, as numbers. -/
theorem facets_unitBlock :
    ((Brep.make unitBlock).toOption.bind fun b => b.faces.toOption).map (·.map Face.facet?) =
      some (unitFacets.map fun t => some t.numbers) := by
  decide +kernel

/-- The kernel builds a boundary for the unit block, marks it exact and gives its faces. -/
theorem unitBlock_makes : ∃ b faces, Brep.make unitBlock = .ok b ∧ b.exactness = .exact ∧
    b.faces = .ok faces := by
  have h : ((Brep.make unitBlock).toOption.map fun b =>
      (b.exactness, b.faces.toOption.isSome)) = some (.exact, true) := by decide +kernel
  cases e : Brep.make unitBlock with
  | error _ => simp [e, Except.toOption] at h
  | ok b =>
    cases f : b.faces with
    | error _ => simp [e, f, Except.toOption] at h
    | ok fs =>
      simp only [e, f, Except.toOption, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      exact ⟨b, fs, rfl, h.1, f⟩

/-- A point with rational coordinates, as a point of space. -/
theorem toSpace_point (P : Fin 3 → ℚ) (j : Fin 3) : (Facet.point P).toSpace j = P j := by
  fin_cases j <;> exact Surd.val_ofRat _

section

variable {b : Brep} {faces : List Face}

theorem map_facet?_eq (hb : Brep.make unitBlock = .ok b) (hf : b.faces = .ok faces) :
    faces.map Face.facet? = unitFacets.map fun t => some t.numbers := by
  have := facets_unitBlock
  rwa [hb, Except.toOption, Option.bind_some, hf, Except.toOption, Option.map_some,
    Option.some.injEq] at this

end

section

variable {t : Facet} {F : Face}

/-- The regularized point set of the unit block is the unit box of coordinates. -/
theorem regular_unitBlock : unitBlock.regular = (WithLp.ofLp : Space → R3) ⁻¹' Icc 0 1 := by
  rw [unitBlock, Spec.regularBlock_holds _ _ (by fit) (by fit) (by decide +kernel)]
  have z : (0 : Surd).val = 0 := Surd.val_nil
  have o : (1 : Surd).val = 1 := Surd.val_one
  congr 2 <;> · ext i; fin_cases i <;> first | exact z | exact o

/-- A face of the kernel with the numbers of `t` lies in a plane, and its part of the boundary of
the unit block is a side of the unit box. -/
theorem patch_eq (h : F.facet? = some t.numbers) :
    F.surf = .plane (Facet.point t.normal) (.ofRat (t.factor * t.level)) ∧ F.out = true ∧
      (F.clear unitBlock.regular).Nonempty ∧
      F.patch unitBlock.regular = EuclideanSpace.face 0 1 t.i t.level ∧
      ∀ y : Space, F.surf.sideAt (coords y) = 0 ↔ y t.i = t.level := by
  unfold Face.facet? at h
  split at h
  swap
  · simp at h
  rename_i n d hs
  simp only [Option.some.injEq, Facet.numbers, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, ho, -⟩ := h
  have hn : ∀ x : Space, inner ℝ (Facet.point t.normal).toSpace x = (t.factor : ℝ) * x t.i := by
    intro x
    rw [← dot_ofLp, Spec.dot]
    simp only [toSpace_point, Facet.normal]
    rw [Finset.sum_eq_single t.i (fun j _ hj => by rw [ite_eq_right hj, Rat.cast_zero, zero_mul])
      (fun h => absurd (Finset.mem_univ _) h), ite_eq_left rfl]
  have hd : (Surd.ofRat (t.factor * t.level)).val = (t.factor : ℝ) * (t.level : ℝ) := by
    rw [Surd.val_ofRat, Rat.cast_mul]
  have hk : 0 < (t.factor : ℝ) ∧ (t.level : ℝ) = (1 : R3) t.i ∨
      (t.factor : ℝ) < 0 ∧ (t.level : ℝ) = (0 : R3) t.i := by
    rcases t with ⟨i, _ | _, l⟩
    · exact .inr (by norm_num [Facet.factor, Facet.level])
    · exact .inl (by norm_num [Facet.factor, Facet.level])
  have k0 : (t.factor : ℝ) ≠ 0 := by rcases hk with ⟨h, -⟩ | ⟨h, -⟩ <;> [exact h.ne'; exact h.ne]
  have l : ∀ i, (0 : R3) i < (1 : R3) i := fun _ => zero_lt_one
  rw [regular_unitBlock]
  refine ⟨hs, ho, ⟨WithLp.toLp 2 fun j => if j = t.i then (t.level : ℝ) else 1 / 2, ?_⟩,
    Face.patch_box l hs ho hn hd hk, fun y => ?_⟩
  · refine Face.mem_clear_box l hs ho hn hd hk (ite_eq_left rfl) fun j hj => ?_
    change (0 : ℝ) < (if j = t.i then (t.level : ℝ) else 1 / 2) ∧
      (if j = t.i then (t.level : ℝ) else 1 / 2) < 1
    rw [ite_eq_right hj]
    norm_num
  · rw [hs, sideAt_plane_coord hn hd, sign_eq_zero_iff, mul_eq_zero, sub_eq_zero]
    exact or_iff_right k0

/-- A point with rational coordinates on the square of `t` is on the face of the unit box. -/
theorem mem_face_of_on {P : Fin 3 → ℚ} (h : t.On P) :
    (Facet.point P).toSpace ∈ EuclideanSpace.face 0 1 t.i t.level := by
  refine ⟨⟨fun j => ?_, fun j => ?_⟩, by rw [toSpace_point, h.2]⟩
  · change (0 : ℝ) ≤ (Facet.point P).toSpace j
    rw [toSpace_point]
    exact_mod_cast (h.1 j).1
  · change (Facet.point P).toSpace j ≤ (1 : ℝ)
    rw [toSpace_point]
    exact_mod_cast (h.1 j).2

/-- A face of a box is convex. -/
theorem convex_face (a b : R3) (i : Fin 3) (c : ℝ) :
    Convex ℝ (EuclideanSpace.face a b i c : Set Space) := by
  rintro x ⟨hx, hi⟩ y ⟨hy, hj⟩ u v hu hv huv
  refine ⟨convex_Icc a b hx hy hu hv huv, ?_⟩
  change u * x i + v * y i = c
  rw [hi, hj, ← add_mul, huv, one_mul]

/-- The points a little to the left of an edge of a face are on the part of the face. -/
theorem left_mem {e : Bool × (Fin 3 → ℚ) × (Fin 3 → ℚ)} (hP : t.On e.2.1) (hQ : t.On e.2.2)
    (hP' : t.On (e.2.1 + t.left e.1 e.2.1 e.2.2)) (hQ' : t.On (e.2.2 + t.left e.1 e.2.1 e.2.2))
    {l : Space} (hl : ∀ x, inner ℝ l x = (if true = e.1 then 1 else -1) *
      Matrix.det ![WithLp.ofLp (Facet.point t.normal).toSpace,
        WithLp.ofLp ((Facet.point e.2.2).toSpace - (Facet.point e.2.1).toSpace), WithLp.ofLp x])
    {m : Space} (hm : m ∈ segment ℝ (Facet.point e.2.1).toSpace (Facet.point e.2.2).toSpace) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), m + ε • l ∈ EuclideanSpace.face 0 1 t.i t.level := by
  have hl' : l = (Facet.point (t.left e.1 e.2.1 e.2.2)).toSpace := by
    ext j
    have := hl (EuclideanSpace.single j 1)
    rw [EuclideanSpace.inner_single_right, one_mul] at this
    rw [toSpace_point]
    refine ((show l j = _ from this).trans (congrArg _ (Matrix.det_fin_three _))).trans ?_
    rcases e with ⟨f, P, Q⟩
    cases f <;> fin_cases j <;>
      simp [Facet.left, toSpace_point] <;> ring
  have add : ∀ P L : Fin 3 → ℚ,
      (Facet.point (P + L)).toSpace = (Facet.point P).toSpace + (Facet.point L).toSpace :=
    fun P L => by
      ext j
      rw [PiLp.add_apply, toSpace_point, toSpace_point, toSpace_point, Pi.add_apply, Rat.cast_add]
  have cv := convex_face 0 1 t.i t.level
  have m0 := cv.segment_subset (mem_face_of_on hP) (mem_face_of_on hQ) hm
  have m1 : m + l ∈ EuclideanSpace.face 0 1 t.i t.level := by
    have p1 := mem_face_of_on hP'
    have q1 := mem_face_of_on hQ'
    rw [add, ← hl'] at p1 q1
    refine cv.segment_subset p1 q1 ?_
    obtain ⟨u, v, hu, hv, huv, rfl⟩ := hm
    refine ⟨u, v, hu, hv, huv, ?_⟩
    rw [smul_add, smul_add, add_add_add_comm, ← add_smul, huv, one_smul]
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with ε hε
  have := cv m0 m1 (sub_nonneg.2 hε.2.le) hε.1.le (sub_add_cancel _ _)
  rwa [smul_add, ← add_assoc, ← add_smul, sub_add_cancel, one_smul] at this

/-- A point of the square that is a limit of points of its plane off the square is on an edge. -/
theorem exists_edge (ht : t.Bounds) {x : Space} (hx : x ∈ EuclideanSpace.face 0 1 t.i t.level)
    (hc : x ∈ closure ({y : Space | y t.i = t.level} \ EuclideanSpace.face 0 1 t.i t.level)) :
    ∃ e ∈ t.edges, x ∈ segment ℝ (Facet.point e.2.1).toSpace (Facet.point e.2.2).toSpace := by
  obtain ⟨j, hj, z, hz⟩ : ∃ j ≠ t.i, ∃ z : Bool, x j = if z then 1 else 0 := by
    by_contra n
    push Not at n
    have o : ∀ j ≠ t.i, (0 : R3) j < x j ∧ x j < (1 : R3) j := fun j hj =>
      ⟨lt_of_le_of_ne (hx.1.1 j) (by simpa using (n j hj false).symm),
        lt_of_le_of_ne (hx.1.2 j) (by simpa using n j hj true)⟩
    obtain ⟨y, ⟨hy, hy'⟩, h⟩ :=
      ((mem_closure_iff_frequently.1 hc).and_eventually (eventually_forall_ne o)).exists
    refine hy' ⟨⟨fun l => ?_, fun l => ?_⟩, hy⟩ <;> rcases eq_or_ne l t.i with rfl | hl
    · exact (hx.1.1 t.i).trans_eq (hx.2.trans (show y t.i = _ from hy).symm)
    · exact (h l hl).1.le
    · exact ((show y t.i = _ from hy).trans hx.2.symm).trans_le (hx.1.2 t.i)
    · exact (h l hl).2.le
  obtain ⟨k, hk, hjk⟩ : ∃ k, k ≠ t.i ∧ j ≠ k :=
    (by decide : ∀ i j : Fin 3, j ≠ i → ∃ k, k ≠ i ∧ j ≠ k) t.i j hj
  have all : ∀ l, l = t.i ∨ l = j ∨ l = k :=
    (by decide : ∀ i j k : Fin 3, j ≠ i → k ≠ i → j ≠ k → ∀ l, l = i ∨ l = j ∨ l = k)
      t.i j k hj hk hjk
  obtain ⟨e, he, e1, e2, e3⟩ := ht.2 j k hj hk hjk z
  obtain ⟨hP, hQ, -⟩ := ht.1 e he
  have b0 : 0 ≤ x k := hx.1.1 k
  have b1 : x k ≤ 1 := hx.1.2 k
  refine ⟨e, he, ?_⟩
  rw [segment_eq_image']
  rcases e3 with ⟨p, q⟩ | ⟨p, q⟩
  · refine ⟨x k, ⟨b0, b1⟩, ?_⟩
    ext l
    rw [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, toSpace_point, toSpace_point, smul_eq_mul]
    rcases all l with rfl | rfl | rfl
    · rw [hP.2, hQ.2, sub_self, mul_zero, add_zero, hx.2]
    · rw [e1, e2, sub_self, mul_zero, add_zero, hz]
      split_ifs <;> simp
    · rw [p, q]
      simp
  · refine ⟨1 - x k, ⟨by linarith, by linarith⟩, ?_⟩
    ext l
    rw [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, toSpace_point, toSpace_point, smul_eq_mul]
    rcases all l with rfl | rfl | rfl
    · rw [hP.2, hQ.2, sub_self, mul_zero, add_zero, hx.2]
    · rw [e1, e2, sub_self, mul_zero, add_zero, hz]
      split_ifs <;> simp
    · rw [p, q]
      simp

end

/-- What `Spec.boundaryFaces` says of the unit block is true: each of its faces stands for a part of
the boundary, and the parts make up the boundary. -/
theorem unitBlock_boundaryFaces (b : Brep) (faces : List Face)
    (hb : Brep.make unitBlock = .ok b) (hf : b.faces = .ok faces) :
    (∀ F ∈ faces, (F.clear unitBlock.regular).Nonempty) ∧
      frontier unitBlock.regular = ⋃ F ∈ faces, F.patch unitBlock.regular := by
  have e := map_facet?_eq hb hf
  have there : ∀ F ∈ faces, ∃ t ∈ unitFacets, F.facet? = some t.numbers := fun F hF => by
    have := e ▸ List.mem_map_of_mem (f := Face.facet?) hF
    obtain ⟨t, ht, h⟩ := List.mem_map.1 this
    exact ⟨t, ht, h.symm⟩
  have back : ∀ t ∈ unitFacets, ∃ F ∈ faces, F.facet? = some t.numbers := fun t ht => by
    have := e.symm ▸ List.mem_map_of_mem (f := fun t : Facet => some t.numbers) ht
    exact List.mem_map.1 this
  refine ⟨fun F hF => ?_, ?_⟩
  · obtain ⟨t, -, h⟩ := there F hF
    exact (patch_eq h).2.2.1
  · rw [regular_unitBlock, EuclideanSpace.frontier_box, ← regular_unitBlock]
    have lv : ∀ t : Facet, (t.level : ℝ) = if t.up then (1 : R3) t.i else (0 : R3) t.i := by
      intro t
      rcases t with ⟨i, _ | _, l⟩ <;> simp [Facet.level]
    refine Subset.antisymm (iUnion_subset fun p => ?_) (iUnion₂_subset fun F hF => ?_)
    · obtain ⟨t, ht, hi, hu⟩ := exists_facet p.1 p.2
      obtain ⟨F, hF, h⟩ := back t ht
      refine subset_iUnion₂_of_subset F hF ?_
      rw [(patch_eq h).2.2.2.1, lv, hi, hu]
    · obtain ⟨t, -, h⟩ := there F hF
      rw [(patch_eq h).2.2.2.1, lv]
      exact subset_iUnion (fun p : Fin 3 × Bool =>
        EuclideanSpace.face (0 : R3) 1 p.1 (if p.2 then (1 : R3) p.1 else (0 : R3) p.1)) (t.i, t.up)

/-- What `Spec.flatFaces` says of the unit block is true: the loops of its faces bound them. -/
theorem unitBlock_flatFaces (b : Brep) (faces : List Face) (hb : Brep.make unitBlock = .ok b)
    (hf : b.faces = .ok faces) : ∀ F ∈ faces, ∃ (n : P3) (d : Surd), F.surf = .plane n d ∧
      (∀ c ∈ F.loops.flatten, ∃ (P Q : Space), c.edge.straight? = some (P, Q) ∧ P ≠ Q ∧
        segment ℝ P Q ⊆ F.patch unitBlock.regular ∧
        ∀ l : Space, (∀ x, inner ℝ l x = (if F.out = c.fwd then 1 else -1) *
            Matrix.det ![WithLp.ofLp n.toSpace, WithLp.ofLp (Q - P), WithLp.ofLp x]) →
          {m ∈ openSegment ℝ P Q |
            ¬ ∀ᶠ ε in 𝓝[>] (0 : ℝ), m + ε • l ∈ F.patch unitBlock.regular}.Finite) ∧
      ∀ x ∈ F.patch unitBlock.regular,
        x ∈ closure ({y | F.surf.sideAt (coords y) = 0} \ F.patch unitBlock.regular) →
        ∃ c ∈ F.loops.flatten, ∃ P Q, c.edge.straight? = some (P, Q) ∧ x ∈ segment ℝ P Q := by
  intro F hF
  have := map_facet?_eq hb hf ▸ List.mem_map_of_mem (f := Face.facet?) hF
  obtain ⟨t, ht, h⟩ := List.mem_map.1 this
  obtain ⟨hs, ho, -, hp, h0⟩ := patch_eq h.symm
  have bd := bounds_of_mem t ht
  have es : F.loops.flatten.map (fun c => (c.fwd, c.edge.corners?)) =
      t.edges.map fun e => (e.1, some (Facet.point e.2.1, Facet.point e.2.2)) := by
    rw [Face.facet?, hs] at h
    simp only [Option.some.injEq, Facet.numbers, Prod.mk.injEq] at h
    exact h.2.2.2.symm
  refine ⟨_, _, hs, fun c hc => ?_, fun x hx hx' => ?_⟩
  · have := es ▸ List.mem_map_of_mem (f := fun c : Coedge => (c.fwd, c.edge.corners?)) hc
    obtain ⟨e, he, ec⟩ := List.mem_map.1 this
    simp only [Prod.mk.injEq] at ec
    obtain ⟨hP, hQ, ne, hP', hQ'⟩ := bd.1 e he
    refine ⟨_, _, Edge.straight?_of_corners? ec.2.symm, fun k => ne ?_, ?_, fun l hl => ?_⟩
    · ext j
      have := congrArg (fun v : Space => v j) k
      simpa only [toSpace_point, Rat.cast_inj] using this
    · rw [hp]
      exact (convex_face _ _ _ _).segment_subset (mem_face_of_on hP) (mem_face_of_on hQ)
    · rw [ho, ← ec.1] at hl
      refine finite_empty.subset fun m hm => hm.2 ?_
      rw [hp]
      exact left_mem hP hQ hP' hQ' hl (openSegment_subset_segment _ _ _ hm.1)
  · simp only [h0] at hx'
    rw [hp] at hx hx'
    obtain ⟨e, he, k⟩ := exists_edge bd hx hx'
    have := es.symm ▸ List.mem_map_of_mem
      (f := fun e : Bool × (Fin 3 → ℚ) × (Fin 3 → ℚ) =>
        (e.1, some (Facet.point e.2.1, Facet.point e.2.2))) he
    obtain ⟨c, hc, ec⟩ := List.mem_map.1 this
    simp only [Prod.mk.injEq] at ec
    exact ⟨c, hc, _, _, Edge.straight?_of_corners? ec.2, k⟩

end Anchor

end LeanKernel
