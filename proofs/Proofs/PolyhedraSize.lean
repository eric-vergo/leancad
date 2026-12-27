import Proofs.PolyhedraShapes

/-!
# The sizes of the polyhedra

In this file we prove what the size of a polyhedron means, and for which kinds and sizes there is one.

`Solid.polyhedron kind size` is the shape `kind.shape` times a number `k`. This number is above 0, and the shape times `k` has the length that was
asked for (`Shape.Has`): its edges, the ball through its corners, the ball at its edges or at its faces, or the distance between two opposite faces.
The two snub solids and their duals have rounded numbers, and there the length is right to a part in `10¹⁷`.

## Main statements

* `LeanKernel.Spec.polyhedronSized`: the number `k` is that of `Shape.factor`, it is above 0, the shape times `k` has the size, and the points of the
  solid are those inside its faces times `k`.
* `LeanKernel.Spec.polyhedronGiven`: there is a polyhedron for a kind and a size just where the length is above 0 and the kind has such a size
  (`Kind.Takes`).

Each is a `Prop`, proved by the theorem named after it with `_holds`. The sizes are those of the edges and corners that a shape lists.

## What is not proved

Both speak of the recipe that `Solid.polyhedron` gives. No theorem here says that `Brep.make` builds its boundary, or tells how many faces, edges
and corners it has, its volume or its mark, or that the box of the recipe holds the solid. Nor is it proved that the edges and corners of a shape are
those of the set of points.

## Tags

polyhedron, size, edge, radius
-/

namespace LeanKernel

namespace Polyhedron

/-- The kinds with one sort of corner: the Platonic and the Archimedean solids. -/
def Kind.uniform (kind : Kind) : Bool := kind ∈ [.tetrahedron, .cube, .octahedron, .dodecahedron, .icosahedron,
  .truncatedTetrahedron, .cuboctahedron, .truncatedCube, .truncatedOctahedron, .rhombicuboctahedron, .truncatedCuboctahedron, .snubCube,
  .icosidodecahedron, .truncatedDodecahedron, .truncatedIcosahedron, .rhombicosidodecahedron, .truncatedIcosidodecahedron, .snubDodecahedron]

/-- The Platonic solids. -/
def Kind.regular (kind : Kind) : Bool := kind ∈ [.tetrahedron, .cube, .octahedron, .dodecahedron, .icosahedron]

/-- What `Size.across` may ask of a kind: the number of sides of the faces that are meant, or `none` where that need not be said. -/
def Kind.faced : Kind → List (Option Nat)
  | .tetrahedron | .triakisTetrahedron | .pentagonalIcositetrahedron | .pentagonalHexecontahedron => []
  | .cube | .rhombicDodecahedron | .deltoidalIcositetrahedron | .rhombicTriacontahedron | .deltoidalHexecontahedron => [none, some 4]
  | .octahedron | .icosahedron | .triakisOctahedron | .tetrakisHexahedron | .disdyakisDodecahedron | .triakisIcosahedron
  | .pentakisDodecahedron | .disdyakisTriacontahedron => [none, some 3]
  | .dodecahedron => [none, some 5]
  | .truncatedTetrahedron => [none, some 3, some 6]
  | .cuboctahedron | .rhombicuboctahedron | .snubCube => [some 3, some 4]
  | .truncatedCube => [some 3, some 8]
  | .truncatedOctahedron => [some 4, some 6]
  | .truncatedCuboctahedron => [some 4, some 6, some 8]
  | .icosidodecahedron | .snubDodecahedron => [some 3, some 5]
  | .truncatedDodecahedron => [some 3, some 10]
  | .truncatedIcosahedron => [some 5, some 6]
  | .rhombicosidodecahedron => [some 3, some 4, some 5]
  | .truncatedIcosidodecahedron => [some 4, some 6, some 10]

/-- The kind has such a size. -/
def Kind.Takes (kind : Kind) : Size → Prop
  | .edge _ => kind.uniform ∨ kind = .rhombicDodecahedron ∨ kind = .rhombicTriacontahedron
  | .shortEdge _ | .longEdge _ | .midradius _ => True
  | .circumradius _ => kind.uniform
  | .inradius _ => kind.regular ∨ ¬ kind.uniform
  | .across _ sides => sides ∈ kind.faced

instance (kind : Kind) (size : Size) : Decidable (kind.Takes size) := by cases size <;> unfold Kind.Takes <;> infer_instance

end Polyhedron

/-- The number by which the recipe of a polyhedron is scaled is above 0, gives the size that was asked for, and tells the points. -/
def Spec.polyhedronSized : Prop := ∀ (kind : Polyhedron.Kind) (size : Polyhedron.Size) (f : String) (s : Solid),
  Solid.polyhedron kind size f = .ok s → size.length.Fit →
    ∃ k : Surd, kind.shape.factor size = .ok k ∧ 0 < k.val ∧ kind.shape.Has k.val size ∧
    ∀ x : Space, x ∈ s.points ↔ ∀ a ∈ kind.shape.faces, ∀ n ∈ a.normals, ∀ g ∈ kind.shape.group.all,
      (g.map n.real).dot (coords x) ≤ a.far.val * k.val

/-- There is a recipe of a polyhedron just for a length above 0 of a sort that the kind has. Whether its boundary is built is not said. -/
def Spec.polyhedronGiven : Prop := ∀ (kind : Polyhedron.Kind) (size : Polyhedron.Size) (f : String), size.length.Fit →
  ((∃ s, Solid.polyhedron kind size f = .ok s) ↔ 0 < size.length.val ∧ kind.Takes size)

namespace Polyhedron

/-! ### What `Shape.factor` gives -/

/-- The numbers `(L, D)` from which a size of the shape is found, where it has that size: the shape is multiplied by the size times the root of `L`,
divided by `D`. For the distance between opposite faces see `Shape.opposite`. -/
def Shape.pair? (s : Shape) : Size → Option (Surd × Surd)
  | .edge _ => match s.lengths with
    | [e] => some (square e, square e)
    | _ => none
  | .shortEdge _ => match s.lengths with
    | e :: _ => some (square e, square e)
    | [] => none
  | .longEdge _ => match s.lengths with
    | e :: l => some (square (l.getLastD e), square (l.getLastD e))
    | [] => none
  | .circumradius _ => match s.corners with
    | p :: l => if l.all fun q => q.dot q == p.dot p then some (p.dot p, p.dot p) else none
    | [] => none
  | .midradius _ => match s.edges with
    | (h :: _) :: _ => some (reach h, reach h)
    | _ => none
  | .inradius _ => match s.faces with
    | [⟨_, _, n :: _, far⟩] => some (n.dot n, far)
    | _ => none
  | .across .. => none

/-- The number that the pair `(L, D)` gives for the size `a`. -/
def Shape.times (s : Shape) (a L D : Surd) : Res Surd := s.root L >>= fun r => .ok (a * r / D)

theorem factor_low {s : Shape} {size : Size} (h : size.length.sign ≤ 0) : ∃ x, s.factor size = .error x := by
  unfold Shape.factor
  simp only [h, ite_true]
  exact ⟨_, rfl⟩

theorem factor_eq {s : Shape} {size : Size} (h : ¬ size.length.sign ≤ 0) (no : ∀ a n, size ≠ .across a n) :
    ∃ x, s.factor size = match s.pair? size with
      | some (L, D) => s.times size.length L D
      | none => .error x := by
  unfold Shape.factor
  simp only [h, ite_false]
  cases size with
  | edge a =>
    unfold Shape.pair? Shape.lengths Shape.heads square
    generalize List.mergeSort _ _ = l
    match l with
    | [] => exact ⟨_, rfl⟩
    | [e] => exact ⟨default, rfl⟩
    | _ :: _ :: _ => exact ⟨_, rfl⟩
  | shortEdge a =>
    unfold Shape.pair? Shape.lengths Shape.heads square
    generalize List.mergeSort _ _ = l
    match l with
    | [] => exact ⟨_, rfl⟩
    | e :: l => exact ⟨default, rfl⟩
  | longEdge a =>
    unfold Shape.pair? Shape.lengths Shape.heads square
    generalize List.mergeSort _ _ = l
    match l with
    | [] => exact ⟨_, rfl⟩
    | e :: l => exact ⟨default, rfl⟩
  | circumradius a =>
    unfold Shape.pair?
    simp only
    generalize s.corners = l
    match l with
    | [] => exact ⟨_, rfl⟩
    | p :: l =>
      cases e : l.all fun q => q.dot q == p.dot p with
      | true => simp only [e]; exact ⟨default, rfl⟩
      | false => simp only [e]; exact ⟨_, rfl⟩
  | midradius a =>
    unfold Shape.pair?
    simp only
    generalize s.edges = l
    match l with
    | [] | [] :: _ => exact ⟨_, rfl⟩
    | (h :: _) :: _ => exact ⟨default, rfl⟩
  | inradius a =>
    unfold Shape.pair?
    simp only
    generalize s.faces = l
    match l with
    | [] | [⟨_, _, [], _⟩] | ⟨_, _, [], _⟩ :: _ :: _ | ⟨_, _, _ :: _, _⟩ :: _ :: _ => exact ⟨_, rfl⟩
    | [⟨_, _, n :: _, _⟩] => exact ⟨default, rfl⟩
  | across a n => exact absurd rfl (no a n)

/-- What `Shape.factor` finds for one of the faces that are asked for. -/
def Shape.over (s : Shape) (a : Surd) (f : Faces) : Res (Option Surd) := match s.opposite f with
  | none => .ok none
  | some (L, D) => (s.times a L D).map some

theorem factor_across {s : Shape} {a : Surd} {sides : Option Nat} (h : ¬ a.sign ≤ 0) :
    ∃ g : List Surd → Res Surd, s.factor (.across a sides) = ((s.asked sides).filterMapM (s.over a) >>= g) ∧ (∃ x, g [] = .error x) ∧
      ∀ k l, (l.all (· == k) = true → g (k :: l) = .ok k) ∧ (l.all (· == k) = false → ∃ x, g (k :: l) = .error x) := by
  have one : ∀ f : Faces, s.over a f = (do
      let some n := f.normals.head? | return none
      let some (m, far) := (s.faces.flatMap fun f => (s.normals f).map (·, f.far)).find? fun (m, _) => (m.dot n).sign < 0 && m.parallel n
        | return none
      return some (a * (← s.root (n.dot n)) / (f.far + far / (-(m.dot n) / n.dot n))) : Res (Option Surd)) := by
    intro f
    unfold Shape.over Shape.opposite Shape.times
    cases f.normals.head? with
    | none => rfl
    | some n =>
      simp only [Option.bind_eq_bind, Option.bind_some]
      cases (s.faces.flatMap fun f => (s.normals f).map (·, f.far)).find? fun (m, _) => (m.dot n).sign < 0 && m.parallel n with
      | none => rfl
      | some q =>
        obtain ⟨m, far⟩ := q
        simp only [Option.bind_some, pure]
        cases s.root (n.dot n) <;> rfl
  rw [show s.over a = _ from funext one]
  unfold Shape.factor
  simp only [show ¬ (Size.across a sides).length.sign ≤ 0 from h, ite_false]
  cases e : s.asked sides with
  | nil =>
    have e : s.faces.filter (fun f => sides.all (· == f.sides)) = [] := e
    simp only [e, List.isEmpty_nil, ite_true]
    exact ⟨fun | [] => .error _ | k :: l => if l.all (· == k) then .ok k else .error default, rfl, ⟨_, rfl⟩, fun k l =>
      ⟨fun h => by simp only [h, ite_true], fun h => ⟨default, by simp only [h, Bool.false_eq_true, ite_false]⟩⟩⟩
  | cons f l =>
    have e : s.faces.filter (fun f => sides.all (· == f.sides)) = f :: l := e
    simp only [e, List.isEmpty_cons, Bool.false_eq_true, ite_false]
    refine ⟨_, rfl, ⟨_, rfl⟩, fun k l => ⟨fun h => ?_, fun h => ?_⟩⟩
    · simp only [h]; rfl
    · simp only [h]; exact ⟨_, rfl⟩

/-! ### The table of sizes -/

/-- The root of `L` that `Shape.root` gives, where it gives one. -/
def Shape.rootD (s : Shape) (L : Surd) : Surd := (s.root L).toOption.getD 0

/-- Whether some of the faces that are asked for have opposite ones, all at one distance. -/
def Shape.agree (s : Shape) (sides : Option Nat) : Bool := match (s.asked sides).filterMap s.opposite with
  | [] => false
  | (L, D) :: l => l.all fun (L', D') => s.rootD L' * D == s.rootD L * D'

/-- What `Kind.Takes` says of the edges, corners and faces of a kind. -/
def Kind.tabled (kind : Kind) : Bool :=
  ((kind.shape.heads.length == 1) == (kind.uniform || kind == .rhombicDodecahedron || kind == .rhombicTriacontahedron)) &&
  ((match kind.shape.corners with
    | [] => false
    | p :: l => l.all fun q => q.dot q == p.dot p) == kind.uniform) &&
  ((kind.shape.faces.length == 1) == (kind.regular || !kind.uniform)) &&
  kind.faced.all fun n => n.all (· ∈ kind.shape.faces.map (·.sides))

theorem tabled (kind : Kind) : kind.tabled = true := by
  have : (Kind.all.all Kind.tabled) = true := by decide +kernel
  exact List.all_eq_true.1 this kind kind.mem_all

/-- `Kind.faced` is right about the numbers of sides that the faces of a kind have, and about `none`. -/
def Kind.facedRight (kind : Kind) : Bool :=
  (none :: kind.shape.faces.map (some ·.sides)).all fun n => kind.shape.agree n == decide (n ∈ kind.faced)

-- The kinds with most faces take longest, so they are checked one at a time.
private theorem faced_first : ((Kind.all.take 12).all Kind.facedRight) = true := by decide +kernel
private theorem faced_icosidodecahedron : Kind.icosidodecahedron.facedRight = true := by decide +kernel
private theorem faced_truncatedDodecahedron : Kind.truncatedDodecahedron.facedRight = true := by decide +kernel
private theorem faced_truncatedIcosahedron : Kind.truncatedIcosahedron.facedRight = true := by decide +kernel
private theorem faced_rhombicosidodecahedron : Kind.rhombicosidodecahedron.facedRight = true := by decide +kernel
private theorem faced_truncatedIcosidodecahedron : Kind.truncatedIcosidodecahedron.facedRight = true := by decide +kernel
private theorem faced_snubDodecahedron : Kind.snubDodecahedron.facedRight = true := by decide +kernel
private theorem faced_catalan : (((Kind.all.drop 18).take 7).all Kind.facedRight) = true := by decide +kernel
private theorem faced_rhombicTriacontahedron : Kind.rhombicTriacontahedron.facedRight = true := by decide +kernel
private theorem faced_triakisIcosahedron : Kind.triakisIcosahedron.facedRight = true := by decide +kernel
private theorem faced_pentakisDodecahedron : Kind.pentakisDodecahedron.facedRight = true := by decide +kernel
private theorem faced_deltoidalHexecontahedron : Kind.deltoidalHexecontahedron.facedRight = true := by decide +kernel
private theorem faced_disdyakisTriacontahedron : Kind.disdyakisTriacontahedron.facedRight = true := by decide +kernel
private theorem faced_pentagonalHexecontahedron : Kind.pentagonalHexecontahedron.facedRight = true := by decide +kernel

theorem faced_right : ∀ kind : Kind, kind.facedRight = true
  | .icosidodecahedron => faced_icosidodecahedron
  | .truncatedDodecahedron => faced_truncatedDodecahedron
  | .truncatedIcosahedron => faced_truncatedIcosahedron
  | .rhombicosidodecahedron => faced_rhombicosidodecahedron
  | .truncatedIcosidodecahedron => faced_truncatedIcosidodecahedron
  | .snubDodecahedron => faced_snubDodecahedron
  | .rhombicTriacontahedron => faced_rhombicTriacontahedron
  | .triakisIcosahedron => faced_triakisIcosahedron
  | .pentakisDodecahedron => faced_pentakisDodecahedron
  | .deltoidalHexecontahedron => faced_deltoidalHexecontahedron
  | .disdyakisTriacontahedron => faced_disdyakisTriacontahedron
  | .pentagonalHexecontahedron => faced_pentagonalHexecontahedron
  | .tetrahedron | .cube | .octahedron | .dodecahedron | .icosahedron | .truncatedTetrahedron | .cuboctahedron | .truncatedCube
  | .truncatedOctahedron | .rhombicuboctahedron | .truncatedCuboctahedron | .snubCube => List.all_eq_true.1 faced_first _ (by decide)
  | .triakisTetrahedron | .rhombicDodecahedron | .triakisOctahedron | .tetrakisHexahedron | .deltoidalIcositetrahedron | .disdyakisDodecahedron
  | .pentagonalIcositetrahedron => List.all_eq_true.1 faced_catalan _ (by decide)

theorem agree_iff (kind : Kind) (sides : Option Nat) : kind.shape.agree sides = true ↔ sides ∈ kind.faced := by
  by_cases h : sides ∈ none :: kind.shape.faces.map (some ·.sides)
  · have := List.all_eq_true.1 (faced_right kind) sides h
    rw [beq_iff_eq] at this
    rw [this, decide_eq_true_eq]
  · obtain _ | n := sides
    · exact absurd List.mem_cons_self h
    have no : n ∉ kind.shape.faces.map (·.sides) := fun hn => by
      obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hn
      exact h (List.mem_cons_of_mem _ (List.mem_map.2 ⟨f, hf, rfl⟩))
    have empty : kind.shape.asked (some n) = [] := List.filter_eq_nil_iff.2 fun f hf e => by
      simp only [Option.all_some, beq_iff_eq] at e
      exact no (List.mem_map.2 ⟨f, hf, e.symm⟩)
    constructor
    · intro e; simp [Shape.agree, empty] at e
    · intro e
      have t := tabled kind
      simp only [Kind.tabled, Bool.and_eq_true] at t
      have := List.all_eq_true.1 t.2 _ e
      simp only [Option.all_some, decide_eq_true_eq] at this
      exact absurd this no

/-! ### The edges in their order -/

theorem mem_getLastD {α : Type} : ∀ (e : α) (l : List α), l.getLastD e ∈ e :: l
  | _, [] => List.mem_cons_self
  | e, b :: l => by rw [List.getLastD_cons]; exact List.mem_cons_of_mem _ (mem_getLastD b l)

theorem le_getLastD {α : Type} {R : α → α → Prop} (refl : ∀ a, R a a) :
    ∀ (e : α) (l : List α), (e :: l).Pairwise R → ∀ x ∈ e :: l, R x (l.getLastD e)
  | e, [], _, x, hx => by rw [List.mem_singleton.1 hx]; exact refl e
  | e, b :: l, h, x, hx => by
    rw [List.getLastD_cons]
    rcases List.mem_cons.1 hx with rfl | hx
    · exact List.rel_of_pairwise_cons h (mem_getLastD b l)
    · exact le_getLastD refl b l h.of_cons x hx

theorem lengths_sorted {s : Shape} (h : ∀ e ∈ s.heads, (square e).Fit) : s.lengths.Pairwise fun a b => (square a).val ≤ (square b).val := by
  have m := List.map_mergeSort (r := fun a b => (square a).le (square b)) (s := fun x y : ℝ => decide (x ≤ y)) (f := fun e => (square e).val)
    (l := s.heads) fun a ha b hb => by rw [Bool.eq_iff_iff, Surd.le_spec (h a ha) (h b hb), decide_eq_true_eq]
  have p := List.pairwise_mergeSort (le := fun x y : ℝ => decide (x ≤ y)) 
    (fun a b c h k => by simp only [decide_eq_true_eq] at *; exact h.trans k)
    (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; exact le_total a b) (s.heads.map fun e => (square e).val)
  rw [← m, List.pairwise_map] at p
  exact p.imp fun h => by simpa only [decide_eq_true_eq] using h

theorem mem_lengths {s : Shape} {e : P3 × P3} : e ∈ s.lengths ↔ e ∈ s.heads := List.mem_mergeSort

/-! ### What the numbers mean -/

/-- What the pairs of a shape are good for: there is a root, and the number made with it gives the size. -/
def Shape.Gives (s : Shape) (L D : Surd) (size : Size) : Prop :=
  ∃ r, s.root L = .ok r ∧ r.Fit ∧ D.Fit ∧ 0 < r.val ∧ 0 < D.val ∧ (0 < size.length.val → s.Has (size.length * r / D).val size)

theorem gives {s : Shape} (h : s.sound = true) {size : Size} (fit : size.length.Fit) {L D : Surd} (hp : s.pair? size = some (L, D)) :
    s.Gives L D size := by
  simp only [Shape.sound, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨-, heads⟩, even⟩, one⟩, round⟩, mid⟩, inner⟩, -⟩ := h
  have heads : ∀ e ∈ s.heads, (square e).Fit ∧ s.good (square e) (square e) (square e) = true := fun e he => by
    have := List.all_eq_true.1 heads e he
    rwa [Bool.and_eq_true, Surd.fits_iff] at this
  have sorted := lengths_sorted fun e he => (heads e he).1
  have even : ∀ l ∈ s.edges, ∃ e ∈ s.heads, ∀ e' ∈ l, s.Near (√(square e').val) √(square e).val := fun l hl => by
    have := List.all_eq_true.1 even l hl
    match l, hl, this with
    | e :: l, hl, this => exact ⟨e, List.mem_filterMap.2 ⟨_, hl, rfl⟩, fun e' he' => even_spec (List.all_eq_true.1 this e' he')⟩
  cases size with
  | edge a =>
    simp only [Shape.pair?] at hp
    split at hp
    · next e el =>
      cases hp
      have len : s.heads.length = 1 := by
        have := congrArg List.length el
        rwa [Shape.lengths, List.length_mergeSort] at this
      have he : e ∈ s.heads := mem_lengths.1 (el ▸ List.mem_cons_self)
      have all : ∀ l ∈ s.edges, ∀ e' ∈ l, s.good (square e) (square e) (square e') = true := by
        simp only [len, bne_self_eq_false, Bool.false_or] at one
        exact fun l hl e' he' => List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 one e he) l hl) e' he'
      obtain ⟨r, hr, fr, fD, pr, pD, -⟩ := good_spec (heads e he).2
      refine ⟨r, hr, fr, fD, pr, pD, fun pa l hl e' he' => ?_⟩
      obtain ⟨r', hr', -, -, -, -, near⟩ := good_spec (all l hl e' he')
      cases hr.symm.trans hr'
      exact near a fit pa
    · cases hp
  | shortEdge a =>
    simp only [Shape.pair?] at hp
    split at hp
    · next e l el =>
      cases hp
      have he : e ∈ s.heads := mem_lengths.1 (el ▸ List.mem_cons_self)
      obtain ⟨r, hr, fr, fD, pr, pD, near⟩ := good_spec (heads e he).2
      refine ⟨r, hr, fr, fD, pr, pD, fun pa => ⟨⟨e, he, near a fit pa, fun e' he' => Real.sqrt_le_sqrt ?_⟩, even⟩⟩
      rw [el] at sorted
      have := mem_lengths.2 he'
      rw [el] at this
      rcases List.mem_cons.1 this with rfl | h
      · exact le_rfl
      · exact List.rel_of_pairwise_cons sorted h
    · cases hp
  | longEdge a =>
    simp only [Shape.pair?] at hp
    split at hp
    · next e l el =>
      cases hp
      have he : l.getLastD e ∈ s.heads := mem_lengths.1 (el ▸ mem_getLastD e l)
      obtain ⟨r, hr, fr, fD, pr, pD, near⟩ := good_spec (heads _ he).2
      refine ⟨r, hr, fr, fD, pr, pD, fun pa => ⟨⟨_, he, near a fit pa, fun e' he' => Real.sqrt_le_sqrt ?_⟩, even⟩⟩
      rw [el] at sorted
      exact le_getLastD (R := fun a b => (square a).val ≤ (square b).val) (fun _ => le_rfl) e l sorted e' (el ▸ mem_lengths.2 he')
    · cases hp
  | circumradius a =>
    simp only [Shape.pair?] at hp
    split at hp
    · next p l el =>
      split at hp
      · next same =>
        cases hp
        rw [el] at round
        simp only [same, Bool.not_true, Bool.false_or] at round
        have round := List.all_eq_true.1 round
        obtain ⟨r, hr, fr, fD, pr, pD, -⟩ := good_spec (round p List.mem_cons_self)
        refine ⟨r, hr, fr, fD, pr, pD, fun pa q hq => ?_⟩
        obtain ⟨r', hr', -, -, -, -, near⟩ := good_spec (round q (el ▸ hq))
        cases hr.symm.trans hr'
        exact near a fit pa
      · cases hp
    · cases hp
  | midradius a =>
    simp only [Shape.pair?] at hp
    split at hp
    · next e l t el =>
      cases hp
      rw [el] at mid
      have mid : ∀ l' ∈ s.edges, ∀ e' ∈ l', s.good (reach e) (reach e) (reach e') = true := fun l' hl e' he' =>
        List.all_eq_true.1 (List.all_eq_true.1 mid l' (el ▸ hl)) e' he'
      obtain ⟨r, hr, fr, fD, pr, pD, -⟩ := good_spec (mid _ (el ▸ List.mem_cons_self) e List.mem_cons_self)
      refine ⟨r, hr, fr, fD, pr, pD, fun pa l' hl e' he' => ?_⟩
      obtain ⟨r', hr', -, -, -, -, near⟩ := good_spec (mid l' hl e' he')
      cases hr.symm.trans hr'
      exact near a fit pa
    · cases hp
  | inradius a =>
    simp only [Shape.pair?] at hp
    split at hp
    · next name sides n l far el =>
      cases hp
      rw [el] at inner
      have inner : ∀ m ∈ n :: l, m.Fit ∧ s.good (n.dot n) D (D * D / m.dot m) = true := fun m hm => by
        have := List.all_eq_true.1 inner m hm
        rwa [Bool.and_eq_true, V3.fits_iff] at this
      obtain ⟨r, hr, fr, fD, pr, pD, -⟩ := good_spec (inner n List.mem_cons_self).2
      refine ⟨r, hr, fr, fD, pr, pD, fun pa f hf m hm => ?_⟩
      rw [el, List.mem_singleton] at hf
      subst hf
      obtain ⟨fm, good⟩ := inner m hm
      obtain ⟨r', hr', -, -, -, -, near⟩ := good_spec good
      cases hr.symm.trans hr'
      have near := near a fit pa
      rw [(Surd.div_spec (Surd.mul_fit fD fD).1 (fit_dot fm fm)).2, Surd.val_mul fD.real fD.real, Real.sqrt_div (by positivity),
        Real.sqrt_mul_self pD.le] at near
      exact near
    · cases hp
  | across a n => simp [Shape.pair?] at hp

/-! ### Opposite faces -/

theorem fit_toEach {G : RotationGroup} {v : P3} (hv : v.Fit) : ∀ q ∈ G.toEach v, q.2.Fit := by
  have go : ∀ (l : List Rotation) (acc : List (Rotation × P3)), (∀ g ∈ l, g.Fit) → (∀ q ∈ acc, q.2.Fit) →
      ∀ q ∈ l.foldl (fun l g => let p := g.on v; if l.any (·.2 == p) then l else (g, p) :: l) acc, q.2.Fit := by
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
        exacts [Rotation.fit_on (hl _ List.mem_cons_self) hv, ha q hq]
  intro q hq
  exact go G.all [] (fun _ h => RotationGroup.fit h) (by simp) q (List.mem_reverse.1 hq)

theorem gives_opposite {s : Shape} (h : s.sound = true) {a : Surd} (fit : a.Fit) {sides : Option Nat} {f : Faces} (hf : f ∈ s.asked sides)
    {L D : Surd} (hp : s.opposite f = some (L, D)) :
    ∃ r, s.root L = .ok r ∧ r.Fit ∧ D.Fit ∧ 0 < r.val ∧ 0 < D.val ∧ (0 < a.val → s.Spans (a * r / D).val a.val f) := by
  simp only [Shape.sound, Bool.and_eq_true] at h
  obtain ⟨-, faces⟩ := h
  have faces : ∀ f ∈ s.faces, f.far.Fit ∧ 0 < f.far.val ∧ ∀ n ∈ f.normals, n.Fit ∧ s.good (n.dot n) (n.dot n) (n.dot n) = true := by
    intro f hf
    have := List.all_eq_true.1 faces f hf
    simp only [Bool.and_eq_true, decide_eq_true_eq, Surd.fits_iff, List.all_eq_true, V3.fits_iff] at this
    exact ⟨this.1.1, (Surd.sign_pos_iff this.1.1).1 this.1.2, this.2⟩
  obtain ⟨ffar, pfar, normals⟩ := faces f (List.mem_filter.1 hf).1
  simp only [Shape.opposite, Option.bind_eq_bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq, Prod.exists] at hp
  obtain ⟨n, hn, m, far, found, rfl, rfl⟩ := hp
  have hn : n ∈ f.normals := List.mem_of_mem_head? hn
  obtain ⟨fn, good⟩ := normals n hn
  have test := List.find?_some found
  have mem := List.mem_of_find?_eq_some found
  obtain ⟨f', hf', mem⟩ := List.mem_flatMap.1 mem
  obtain ⟨m', hm, e⟩ := List.mem_map.1 mem
  cases e
  obtain ⟨ffar', pfar', normals'⟩ := faces f' hf'
  have fm : m.Fit := by
    obtain ⟨u, hu, hm⟩ := List.mem_flatMap.1 hm
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hm
    exact fit_toEach (normals' u hu).1 q hq
  simp only [Bool.and_eq_true, decide_eq_true_eq] at test
  have fmn := fit_dot fm fn
  have fnn := fit_dot fn fn
  have neg := (Surd.sign_neg_iff fmn).1 test.1
  obtain ⟨r, hr, fr, -, pr, pnn, near⟩ := good_spec good
  have par : n.parallel m = true := by
    have z := zero_parts (fit_cross fm fn) test.2
    rw [real_cross fm fn] at z
    simp only [V3.cross] at z
    have f := fit_cross fn fm
    have c := real_cross fn fm
    have cx : (n.cross m).x.val = 0 := (congrArg V3.x c).trans (by simp only [V3.cross]; linarith [z.1])
    have cy : (n.cross m).y.val = 0 := (congrArg V3.y c).trans (by simp only [V3.cross]; linarith [z.2.1])
    have cz : (n.cross m).z.val = 0 := (congrArg V3.z c).trans (by simp only [V3.cross]; linarith [z.2.2])
    simp only [V3.parallel, V3.isZero, Bool.and_eq_true]
    simp only [Surd.isZero_spec f.1, Surd.isZero_spec f.2.1, Surd.isZero_spec f.2.2, cx, cy, cz, and_self]
  have comm : n.real.dot m.real = (m.dot n).val := by rw [real_dot fm fn]; simp only [V3.dot]; ring
  have along := (along_spec fn fm (by rw [comm]; exact neg.ne) par).2
  rw [comm, ← real_dot fn fn] at along
  have fneg := (Surd.neg_fit fmn).1
  have long := Surd.div_spec fneg fnn
  have quot := Surd.div_spec ffar' long.1
  have fD := (Surd.add_fit ffar quot.1).1
  have pt : 0 < -(m.dot n).val / (n.dot n).val := div_pos (by linarith) pnn
  have vD : (f.far + f'.far / (-(m.dot n) / n.dot n)).val = f.far.val + f'.far.val / (-(m.dot n).val / (n.dot n).val) := by
    rw [Surd.val_add, quot.2, long.2, Surd.val_neg]
  have pD : 0 < (f.far + f'.far / (-(m.dot n) / n.dot n)).val := by rw [vD]; positivity
  refine ⟨r, hr, fr, fD, pr, pD, fun pa => ⟨n, hn, f', hf', m, hm, _, pt, ?_, ?_⟩⟩
  · rw [along]; congr 1; ring
  · have near := near a fit pa
    have far := (Surd.mul_fit fit fr).1
    have root := Real.sqrt_pos.2 pnn
    change s.Near ((a * r / _).val * _) a.val
    rw [(Surd.div_spec far fD).2, ← vD]
    rw [(Surd.div_spec far fnn).2] at near
    generalize (f.far + f'.far / (-(m.dot n) / n.dot n)).val = d at pD
    have e : (a * r).val / d * (d / √(n.dot n).val) = (a * r).val / (n.dot n).val * √(n.dot n).val := by
      rw [div_mul_div_cancel₀ pD.ne', div_mul_eq_mul_div, div_eq_div_iff root.ne' pnn.ne', mul_assoc, Real.mul_self_sqrt pnn.le]
    rwa [e]

/-! ### The number of a size -/

theorem rootD_of {s : Shape} {L r : Surd} (h : s.root L = .ok r) : s.rootD L = r := by simp [Shape.rootD, h, Except.toOption]

theorem filterMapM_ok {α β : Type} {g : α → Res (Option β)} {u : α → Option β} :
    ∀ {l : List α}, (∀ a ∈ l, g a = .ok (u a)) → l.filterMapM g = .ok (l.filterMap u)
  | [], _ => rfl
  | a :: l, h => by
    rw [List.filterMapM_cons, h a List.mem_cons_self]
    have ih := filterMapM_ok fun b hb => h b (List.mem_cons_of_mem _ hb)
    simp only [bind, Except.bind]
    cases e : u a <;> simp [ih, e, pure, Except.pure]

/-- What `Shape.factor` does, for a length above 0. -/
theorem factor_given (kind : Kind) (size : Size) (fit : size.length.Fit) (pos : 0 < size.length.val) :
    if kind.Takes size then ∃ L D, kind.shape.Gives L D size ∧ kind.shape.factor size = .ok (size.length * kind.shape.rootD L / D)
    else ∃ x, kind.shape.factor size = .error x := by
  have sign : ¬ size.length.sign ≤ 0 := by rw [not_le]; exact (Surd.sign_pos_iff fit).2 pos
  have snd := sound kind
  by_cases ac : ∃ a n, size = .across a n
  · obtain ⟨a, n, rfl⟩ := ac
    have fit : a.Fit := fit
    have pos : 0 < a.val := pos
    have sign : ¬ a.sign ≤ 0 := sign
    change if n ∈ kind.faced then _ else _
    obtain ⟨g, eq, none, some⟩ := factor_across (s := kind.shape) (sides := n) sign
    have ok : (kind.shape.asked n).filterMapM (kind.shape.over a) =
        .ok ((kind.shape.asked n).filterMap fun f => (kind.shape.opposite f).map fun q => a * kind.shape.rootD q.1 / q.2) := by
      refine filterMapM_ok fun f hf => ?_
      unfold Shape.over
      cases e : kind.shape.opposite f with
      | none => rfl
      | some q =>
        obtain ⟨r, hr, -⟩ := gives_opposite snd fit hf e
        simp only [Shape.times, hr, Option.map_some, rootD_of hr]; rfl
    rw [ok] at eq
    change _ = g _ at eq
    rw [← List.map_filterMap] at eq
    have all : ∀ q ∈ (kind.shape.asked n).filterMap kind.shape.opposite,
        ∃ r, kind.shape.root q.1 = .ok r ∧ r.Fit ∧ q.2.Fit ∧ 0 < r.val ∧ 0 < q.2.val := fun q hq => by
      obtain ⟨f, hf, e⟩ := List.mem_filterMap.1 hq
      obtain ⟨r, hr, fr, fD, pr, pD, -⟩ := gives_opposite snd fit hf e
      exact ⟨r, hr, fr, fD, pr, pD⟩
    have mem : ∀ q, q ∈ (kind.shape.asked n).filterMap kind.shape.opposite ↔
        ∃ f ∈ kind.shape.asked n, kind.shape.opposite f = Option.some q := fun q => List.mem_filterMap
    have agree := agree_iff kind n
    unfold Shape.agree at agree
    generalize (kind.shape.asked n).filterMap kind.shape.opposite = l at eq all agree mem
    match l with
    | [] =>
      rw [ite_eq_right (fun h => by simpa using agree.2 h)]
      obtain ⟨x, hx⟩ := none
      exact ⟨x, eq.trans hx⟩
    | (L, D) :: l =>
      obtain ⟨r, hr, fr, fD, pr, pD⟩ := all (L, D) List.mem_cons_self
      have u := Surd.div_spec (Surd.mul_fit fit fr).1 fD
      have same : (l.map fun q => a * kind.shape.rootD q.1 / q.2).all (· == a * kind.shape.rootD L / D) =
          l.all fun (L', D') => kind.shape.rootD L' * D == kind.shape.rootD L * D' := by
        rw [List.all_map, Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
        refine forall₂_congr fun q hq => ?_
        obtain ⟨L', D'⟩ := q
        obtain ⟨r', hr', fr', fD', pr', pD'⟩ := all (L', D') (List.mem_cons_of_mem _ hq)
        have v := Surd.div_spec (Surd.mul_fit fit fr').1 fD'
        simp only [Function.comp, rootD_of hr, rootD_of hr']
        rw [Surd.beq_spec v.1 u.1, Surd.beq_spec (Surd.mul_fit fr' fD).1 (Surd.mul_fit fr fD').1, u.2, v.2,
          Surd.val_mul fit.real fr.real, Surd.val_mul fit.real fr'.real, Surd.val_mul fr'.real fD.real, Surd.val_mul fr.real fD'.real,
          div_eq_div_iff pD'.ne' pD.ne', mul_assoc, mul_assoc, mul_right_inj' pos.ne']
      obtain ⟨yes, no⟩ := some (a * kind.shape.rootD L / D) (l.map fun q => a * kind.shape.rootD q.1 / q.2)
      rw [same] at yes no
      split
      · next h =>
        have h := agree.2 h
        refine ⟨L, D, ⟨r, hr, fr, fD, pr, pD, fun _ => ⟨?_, fun f hf some => ?_⟩⟩, eq.trans (yes h)⟩
        · obtain ⟨f, hf, e⟩ := (mem (L, D)).1 List.mem_cons_self
          exact ⟨f, hf, by rw [e]; rfl⟩
        · obtain ⟨⟨L', D'⟩, e⟩ := Option.isSome_iff_exists.1 some
          obtain ⟨r', hr', fr', fD', -, -, spans⟩ := gives_opposite snd fit hf e
          have spans := spans pos
          rcases List.mem_cons.1 ((mem _).2 ⟨f, hf, e⟩) with e' | hq
          · cases e'
            cases hr.symm.trans hr'
            exact spans
          · have := List.all_eq_true.1 (same.trans h) _ (List.mem_map.2 ⟨_, hq, rfl⟩)
            simp only [rootD_of hr, rootD_of hr'] at this
            rw [Surd.beq_spec (Surd.div_spec (Surd.mul_fit fit fr').1 fD').1 u.1] at this
            change kind.shape.Spans (a * r / D).val a.val f
            rwa [← this]
      · next h =>
        obtain ⟨x, hx⟩ := no (Bool.eq_false_iff.2 fun e => h (agree.1 e))
        exact ⟨x, eq.trans hx⟩
  · have some : (kind.shape.pair? size).isSome = true ↔ kind.Takes size := by
      have t := tabled kind
      simp only [Kind.tabled, Bool.and_eq_true, beq_iff_eq] at t
      obtain ⟨⟨⟨edge, circum⟩, inner⟩, -⟩ := t
      have snd := snd
      simp only [Shape.sound, Bool.and_eq_true] at snd
      obtain ⟨⟨⟨⟨⟨⟨⟨heads, -⟩, -⟩, -⟩, -⟩, mid⟩, faces⟩, -⟩ := snd
      have len : kind.shape.lengths.length = kind.shape.heads.length := List.length_mergeSort _
      cases size with
      | edge a =>
        rw [← len] at edge
        have : kind.Takes (.edge a) ↔ (kind.shape.lengths.length == 1) = true := by
          rw [edge]; simp only [Kind.Takes, Bool.or_eq_true, beq_iff_eq, or_assoc]
        rw [this]
        unfold Shape.pair?
        match kind.shape.lengths with
        | [] | [_] | _ :: _ :: _ => simp
      | shortEdge a | longEdge a =>
        simp only [Kind.Takes, iff_true]
        unfold Shape.pair?
        match e : kind.shape.lengths with
        | [] => rw [e] at len; rw [List.length_eq_zero_iff.1 len.symm] at heads; simp at heads
        | _ :: _ => rfl
      | circumradius a =>
        change _ ↔ kind.uniform = true
        rw [← circum]
        unfold Shape.pair?
        match kind.shape.corners with
        | [] => simp
        | p :: l => cases e : l.all fun q => q.dot q == p.dot p <;> simp [e]
      | midradius a =>
        simp only [Kind.Takes, iff_true]
        unfold Shape.pair?
        match kind.shape.edges, mid with
        | (_ :: _) :: _, _ => rfl
      | inradius a =>
        have : kind.Takes (.inradius a) ↔ (kind.shape.faces.length == 1) = true := by
          rw [inner]; simp only [Kind.Takes, Bool.or_eq_true, Bool.not_eq_true', Bool.not_eq_true]
        rw [this]
        unfold Shape.pair?
        match kind.shape.faces, faces with
        | [⟨_, _, _ :: _, _⟩], _ => simp
        | [], _ | ⟨_, _, [], _⟩ :: _ :: _, _ | ⟨_, _, _ :: _, _⟩ :: _ :: _, _ => simp
      | across a n => exact absurd ⟨a, n, rfl⟩ ac
    obtain ⟨x, eq⟩ := factor_eq (s := kind.shape) sign fun a n e => ac ⟨a, n, e⟩
    cases e : kind.shape.pair? size with
    | none =>
      rw [e] at eq some
      rw [ite_eq_right fun h => by simpa using some.2 h]
      exact ⟨x, eq⟩
    | some q =>
      rw [e] at eq some
      rw [ite_eq_left (some.1 rfl)]
      obtain ⟨r, hr, -⟩ := gives snd fit e
      refine ⟨q.1, q.2, gives snd fit e, eq.trans ?_⟩
      simp only [Shape.times, hr, rootD_of hr]; rfl

/-- The length is above 0 where there is a number. -/
theorem pos_of_factor {s : Shape} {size : Size} (fit : size.length.Fit) {k : Surd} (h : s.factor size = .ok k) : 0 < size.length.val := by
  rw [← Surd.sign_pos_iff fit]
  by_contra no
  obtain ⟨x, e⟩ := factor_low (s := s) (not_lt.1 no)
  cases h.symm.trans e

/-- A number that there is, is above 0 and gives the size. -/
theorem factor_spec {kind : Kind} {size : Size} (fit : size.length.Fit) {k : Surd} (h : kind.shape.factor size = .ok k) :
    k.Fit ∧ 0 < k.val ∧ kind.shape.Has k.val size := by
  have pos := pos_of_factor fit h
  have given := factor_given kind size fit pos
  split at given
  · obtain ⟨L, D, ⟨r, hr, fr, fD, pr, pD, has⟩, e⟩ := given
    cases h.symm.trans e
    rw [rootD_of hr]
    have far := (Surd.mul_fit fit fr).1
    have q := Surd.div_spec far fD
    refine ⟨q.1, ?_, has pos⟩
    rw [q.2, Surd.val_mul fit.real fr.real]
    positivity
  · obtain ⟨x, e⟩ := given
    cases h.symm.trans e

/-- There is a solid just where there is a number. -/
theorem polyhedron_ok {kind : Kind} {size : Size} {f : String} :
    (∃ s, Solid.polyhedron kind size f = .ok s) ↔ ∃ k, kind.shape.factor size = .ok k := by
  unfold Solid.polyhedron
  simp only [Res.asked, bind, Except.bind]
  cases kind.shape.factor size with
  | error e => simp [Except.mapError]
  | ok k => simp [Except.mapError, pure, Except.pure]

/-- The numbers of a polyhedron are fit where that of its size is. -/
theorem fit_polyhedron {kind : Kind} {size : Size} {f : String} {s : Solid} (h : Solid.polyhedron kind size f = .ok s) (fit : size.length.Fit) :
    s.Fit := by
  obtain ⟨k, hk⟩ := polyhedron_ok.1 ⟨s, h⟩
  have fk := (factor_spec fit hk).1
  have snd := sound kind
  simp only [Shape.sound, Bool.and_eq_true, List.all_eq_true, Surd.fits_iff] at snd
  unfold Solid.polyhedron at h
  simp only [Res.asked, bind, Except.bind, hk, Except.mapError, pure, Except.pure, Except.ok.injEq] at h
  subst h
  intro q hq
  obtain ⟨⟨_, p⟩, hp, rfl⟩ := List.mem_map.1 hq
  obtain ⟨a, ha, hp⟩ := List.mem_flatMap.1 hp
  obtain ⟨m, hm, e⟩ := List.mem_map.1 hp
  cases e
  obtain ⟨n, hn, hm⟩ := List.mem_flatMap.1 hm
  obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hm
  exact ⟨fit_toEach (fit_normals kind a ha n hn) g hg, (Surd.mul_fit (snd.2 a ha).1.1 fk).1⟩

end Polyhedron

open Polyhedron

theorem Spec.polyhedronSized_holds : Spec.polyhedronSized := fun kind size f s h fit => by
  obtain ⟨k, hk, points⟩ := mem_points_factor h (fit_polyhedron h fit)
  obtain ⟨fk, pos, has⟩ := factor_spec fit hk
  refine ⟨k, hk, pos, has, fun x => (points x).trans (forall₂_congr fun a ha => ?_)⟩
  have snd := sound kind
  simp only [Shape.sound, Bool.and_eq_true, List.all_eq_true, Surd.fits_iff] at snd
  rw [Surd.val_mul (snd.2 a ha).1.1.real fk.real]

theorem Spec.polyhedronGiven_holds : Spec.polyhedronGiven := fun kind size f fit => by
  rw [polyhedron_ok]
  constructor
  · rintro ⟨k, h⟩
    have pos := pos_of_factor fit h
    refine ⟨pos, ?_⟩
    have given := factor_given kind size fit pos
    split at given
    · assumption
    · obtain ⟨x, e⟩ := given
      cases h.symm.trans e
  · rintro ⟨pos, takes⟩
    have given := factor_given kind size fit pos
    rw [ite_eq_left takes] at given
    obtain ⟨L, D, -, e⟩ := given
    exact ⟨_, e⟩

end LeanKernel
