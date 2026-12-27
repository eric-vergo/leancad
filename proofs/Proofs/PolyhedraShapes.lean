import Proofs.Polyhedra

/-!
# The lengths of the shapes of the polyhedra

In this file we say what it means that a shape of `Polyhedron.Kind.shape` times a number has a size (`Shape.Has`), and check of all 31 shapes that the
roots that their sizes need are there and are right (`sound`).

A shape with rounded numbers has a length but for a part in `10¹⁷` (`Shape.slack`), and the others have it exactly.

## Tags

polyhedron, size, edge, radius
-/

namespace LeanKernel

namespace Polyhedron

/-- The square of the length of an edge. -/
def square (e : P3 × P3) : Surd := (e.1 - e.2).dot (e.1 - e.2)

/-- The square of the distance of the line through an edge from the origin. -/
def reach (e : P3 × P3) : Surd := (e.1.cross e.2).dot (e.1.cross e.2) / square e

/-- One edge of each length. -/
def Shape.heads (s : Shape) : List (P3 × P3) := s.edges.filterMap (·.head?)

/-- These from the shortest to the longest. -/
def Shape.lengths (s : Shape) : List (P3 × P3) := s.heads.mergeSort fun a b => (square a).le (square b)

/-- The root that `Shape.factor` takes: rounded for a shape with rounded numbers. -/
def Shape.root (s : Shape) (x : Surd) : Res Surd :=
  if s.rounded then pure (short (.ofRat (Iv.sqrtOfSquare (Iv.ofSurd x)).lo)) else rootOf "a length of it" x

/-- The share by which a length of the shape may miss: none, or a part in `10¹⁷` where its numbers are rounded. -/
def Shape.slack (s : Shape) : ℚ := if s.rounded then 1 / 10 ^ 17 else 0

/-- The first normal of the faces `f`, squared, and the distance of the plane opposite to its face, times the length of the normal, where there is
one. -/
def Shape.opposite (s : Shape) (f : Faces) : Option (Surd × Surd) := do
  let n ← f.normals.head?
  let (m, far) ← (s.faces.flatMap fun f => (s.normals f).map (·, f.far)).find? fun (m, _) => (m.dot n).sign < 0 && m.parallel n
  return (n.dot n, f.far + far / (-(m.dot n) / n.dot n))

/-- The faces that `Size.across` means. -/
def Shape.asked (s : Shape) (sides : Option Nat) : List Faces := s.faces.filter fun f => sides.all (· == f.sides)

/-- The length `x` is `a`, but for the slack of the shape. -/
def Shape.Near (s : Shape) (x a : ℝ) : Prop := |x - a| ≤ s.slack * a

/-- The faces `f` have one opposite to them, and in the shape times `k` the two are at the distance `a`. -/
def Shape.Spans (s : Shape) (k a : ℝ) (f : Faces) : Prop := ∃ n ∈ f.normals, ∃ f' ∈ s.faces, ∃ m ∈ s.normals f', ∃ t > 0,
  m.real = n.real.smul (-t) ∧ s.Near (k * ((f.far.val + f'.far.val / t) / √(n.dot n).val)) a

/-- The shape `s` times `k` has the size `size`. For the distance between opposite faces, some faces of those that are asked for have opposite
ones (`Shape.opposite`), and all that have are at that distance. -/
def Shape.Has (s : Shape) (k : ℝ) : Size → Prop
  | .edge a => ∀ l ∈ s.edges, ∀ e ∈ l, s.Near (k * √(square e).val) a.val
  | .shortEdge a => (∃ e ∈ s.heads, s.Near (k * √(square e).val) a.val ∧ ∀ e' ∈ s.heads, √(square e).val ≤ √(square e').val) ∧
      ∀ l ∈ s.edges, ∃ e ∈ s.heads, ∀ e' ∈ l, s.Near (√(square e').val) √(square e).val
  | .longEdge a => (∃ e ∈ s.heads, s.Near (k * √(square e).val) a.val ∧ ∀ e' ∈ s.heads, √(square e').val ≤ √(square e).val) ∧
      ∀ l ∈ s.edges, ∃ e ∈ s.heads, ∀ e' ∈ l, s.Near (√(square e').val) √(square e).val
  | .circumradius a => ∀ p ∈ s.corners, s.Near (k * √(p.dot p).val) a.val
  | .midradius a => ∀ l ∈ s.edges, ∀ e ∈ l, s.Near (k * √(reach e).val) a.val
  | .inradius a => ∀ f ∈ s.faces, ∀ n ∈ f.normals, s.Near (k * (f.far.val / √(n.dot n).val)) a.val
  | .across a sides => (∃ f ∈ s.asked sides, (s.opposite f).isSome) ∧ ∀ f ∈ s.asked sides, (s.opposite f).isSome → s.Spans k a.val f

/-! ### What is checked of each shape -/

/-- Whether `W` is the square of `D / r` for the root `r` of `L`, but for the slack of the shape, all of them fit and above zero. -/
def Shape.good (s : Shape) (L D W : Surd) : Bool :=
  match s.root L with
  | .error _ => false
  | .ok r => r.fits && D.fits && W.fits && decide (0 < r.sign) && decide (0 < D.sign) && decide (0 ≤ W.sign) &&
      (Surd.ofRat ((1 - s.slack) ^ 2) * (D * D)).le (r * r * W) && (r * r * W).le (Surd.ofRat ((1 + s.slack) ^ 2) * (D * D))

/-- Whether the squares `W` and `V` belong to one length, but for the slack of the shape. -/
def Shape.even (s : Shape) (V W : Surd) : Bool :=
  V.fits && W.fits && decide (0 < V.sign) && (Surd.ofRat ((1 - s.slack) ^ 2) * V).le W && W.le (Surd.ofRat ((1 + s.slack) ^ 2) * V)

theorem near_of {ε x a c : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (ha : 0 < a) (hx : x = a * c) (hc : 0 ≤ c) (lo : (1 - ε) ^ 2 ≤ c ^ 2)
    (hi : c ^ 2 ≤ (1 + ε) ^ 2) : |x - a| ≤ ε * a := by
  have lo := (sq_le_sq₀ (by linarith) hc).1 lo
  have hi := (sq_le_sq₀ hc (by linarith)).1 hi
  rw [hx, abs_le]
  constructor <;> nlinarith

theorem Shape.slack_nonneg (s : Shape) : (0 : ℝ) ≤ s.slack := by unfold Shape.slack; split <;> norm_num

theorem Shape.slack_le (s : Shape) : (s.slack : ℝ) ≤ 1 := by unfold Shape.slack; split <;> norm_num

theorem val_scaled {q : ℚ} {x : Surd} (hx : x.Fit) : (Surd.ofRat q * x).val = q * x.val := by
  rw [Surd.val_mul (Surd.fit_ofRat q).real hx.real, Surd.val_ofRat]

/-- A root that is there, with the length that it gives. -/
theorem good_spec {s : Shape} {L D W : Surd} (h : s.good L D W = true) :
    ∃ r, s.root L = .ok r ∧ r.Fit ∧ D.Fit ∧ 0 < r.val ∧ 0 < D.val ∧
      ∀ a : Surd, a.Fit → 0 < a.val → s.Near ((a * r / D).val * √W.val) a.val := by
  unfold Shape.good at h
  cases hr : s.root L with
  | error e => rw [hr] at h; simp at h
  | ok r =>
    rw [hr] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq, Surd.fits_iff] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨fr, fD⟩, fW⟩, pr⟩, pD⟩, pW⟩, lo⟩, hi⟩ := h
    have pr := (Surd.sign_pos_iff fr).1 pr
    have pD := (Surd.sign_pos_iff fD).1 pD
    have pW := (Surd.sign_nonneg_iff fW).1 pW
    have fDD := (Surd.mul_fit fD fD).1
    have frr := (Surd.mul_fit fr fr).1
    have fl := (Surd.mul_fit frr fW).1
    rw [Surd.le_spec (Surd.mul_fit (Surd.fit_ofRat _) fDD).1 fl, val_scaled fDD, Surd.val_mul frr.real fW.real, Surd.val_mul fr.real fr.real,
      Surd.val_mul fD.real fD.real] at lo
    rw [Surd.le_spec fl (Surd.mul_fit (Surd.fit_ofRat _) fDD).1, val_scaled fDD, Surd.val_mul frr.real fW.real, Surd.val_mul fr.real fr.real,
      Surd.val_mul fD.real fD.real] at hi
    push_cast at lo hi
    refine ⟨r, rfl, fr, fD, pr, pD, fun a fa pa => ?_⟩
    have fr' := (Surd.mul_fit fa fr).1
    have square : (r.val * √W.val / D.val) ^ 2 = r.val * r.val * W.val / (D.val * D.val) := by
      rw [div_pow, mul_pow, Real.sq_sqrt pW]; ring
    refine near_of (c := r.val * √W.val / D.val) s.slack_nonneg s.slack_le pa ?_ (by positivity) ?_ ?_
    · rw [(Surd.div_spec fr' fD).2, Surd.val_mul fa.real fr.real]; ring
    · rw [square, le_div_iff₀ (by positivity)]; exact lo
    · rw [square, div_le_iff₀ (by positivity)]; exact hi

theorem even_spec {s : Shape} {V W : Surd} (h : s.even V W = true) : s.Near √W.val √V.val := by
  simp only [Shape.even, Bool.and_eq_true, decide_eq_true_eq, Surd.fits_iff] at h
  obtain ⟨⟨⟨⟨fV, fW⟩, pV⟩, lo⟩, hi⟩ := h
  have pV := (Surd.sign_pos_iff fV).1 pV
  rw [Surd.le_spec (Surd.mul_fit (Surd.fit_ofRat _) fV).1 fW, val_scaled fV] at lo
  rw [Surd.le_spec fW (Surd.mul_fit (Surd.fit_ofRat _) fV).1, val_scaled fV] at hi
  push_cast at lo hi
  have pW : 0 ≤ W.val := le_trans (by positivity) lo
  have root : 0 < √V.val := Real.sqrt_pos.2 pV
  have square : (√W.val / √V.val) ^ 2 = W.val / V.val := by rw [div_pow, Real.sq_sqrt pW, Real.sq_sqrt pV.le]
  refine near_of (c := √W.val / √V.val) s.slack_nonneg s.slack_le root (by field_simp) (by positivity) ?_ ?_
  · rw [square, le_div_iff₀ pV]; exact lo
  · rw [square, div_le_iff₀ pV]; exact hi

theorem Kind.mem_all (kind : Kind) : kind ∈ Kind.all := by cases kind <;> decide

/-- What the shapes of all kinds have: the roots that their sizes need, and one length in each list of edges. -/
def Shape.sound (s : Shape) : Bool :=
  !s.heads.isEmpty &&
  (s.heads.all fun h => (square h).fits && s.good (square h) (square h) (square h)) &&
  (s.edges.all fun l => match l with | [] => false | h :: _ => l.all fun e => s.even (square h) (square e)) &&
  (s.heads.length != 1 || s.heads.all fun h => s.edges.all fun l => l.all fun e => s.good (square h) (square h) (square e)) &&
  (match s.corners with
    | [] => false
    | p :: l => !(l.all fun q => q.dot q == p.dot p) || (p :: l).all fun q => s.good (p.dot p) (p.dot p) (q.dot q)) &&
  (match s.edges with
    | (h :: _) :: _ => s.edges.all fun l => l.all fun e => s.good (reach h) (reach h) (reach e)
    | _ => false) &&
  (match s.faces with
    | [f] => match f.normals with
      | [] => false
      | n :: _ => f.normals.all fun m => m.fits && s.good (n.dot n) f.far (f.far * f.far / m.dot m)
    | l => l.length > 1) &&
  s.faces.all fun f => f.far.fits && decide (0 < f.far.sign) && f.normals.all fun n => n.fits && s.good (n.dot n) (n.dot n) (n.dot n)

private theorem all_sound : (Kind.all.all fun kind => kind.shape.sound) = true := by decide +kernel

theorem sound (kind : Kind) : kind.shape.sound = true := List.all_eq_true.1 all_sound kind kind.mem_all

end Polyhedron
end LeanKernel
