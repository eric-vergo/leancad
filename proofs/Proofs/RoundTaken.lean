import Proofs.Cusp
import Proofs.Kinds
import Proofs.Rounded
import Proofs.Swing

/-!
# A round takes away what it should

In this file we prove that `Solid.filleted` with one straight convex edge between flat faces takes away what no ball of
the radius in the corner reaches, and nothing else, for a solid of flat faces. The solid can have any number of faces,
and the edge any angle below half a turn. Past the edge's ends the solid has nothing in the changed part of the corner.

The conditions beside those of the chamfer can be tested by running the kernel: `Corner.readsRight` and
`Corner.outsRight` say yes for the one cross-section that the kernel takes, and the ball touches both faces before
another edge of theirs (`Corner.past`), so that it does not roll on. Rounds of several edges, those that roll on, those
that meet at a corner, and those of concave edges or of curved faces are not covered.

## Main statements

* `LeanKernel.Spec.round_of_readsRight`: the round of one edge.
* `LeanKernel.Spec.exists_round_tested`: a block's edge passes the tests.

## Tags

fillet, round, edge, rolling ball
-/

open Metric Set Topology

namespace LeanKernel.Solid

/-- Whether the directions of a cross-section are unit vectors, and the outward normals are square to their faces and
lean away from the other face, as at a convex edge. The arithmetic is exact. -/
def Corner.outsRight (c : Corner) : Bool :=
  let right := fun (s t : Side) => s.out.1.isPlainFit && s.out.2.isPlainFit && (dot2 s.into s.into - 1).isZero &&
    (dot2 s.out s.out - 1).isZero && (dot2 s.out s.into).isZero && decide ((dot2 s.out t.into).sign < 0)
  right c.first c.second && right c.second c.first

/-- The edges of the boundary `b` that `Solid.filleted` rounds where `pick` picks: those that it picks, and those that
run on from them. -/
def roundsOn (b : Brep) (pick : P3 → Bool) (chain : Rat) (e : Edge) : Bool :=
  let convex := fun (e : Edge) => match cornersOn b (·.is e) fun _ => false with
    | .ok [c] => some c.convex
    | _ => none
  (chained chain (fun e h => convex e == convex h) (b.edges.filter (pick ·.mark)) b.edges).any (·.is e)

/-- The disc that touches two flat sides of a convex edge, and where it touches them. -/
theorem touching_ok {s t : Side} {r : Surd} {o x y : P2} (c1 : s.centre = none) (c2 : t.centre = none)
    (h : touching (0, 0) s t r true = .ok (o, x, y)) :
    let d := dot2 s.out (0, 0) + -r
    let e := dot2 t.out (0, 0) + -r
    let det := s.out.1 * t.out.2 - s.out.2 * t.out.1
    det.isZero = false ∧ o = ((d * t.out.2 - s.out.2 * e) / det, (s.out.1 * e - d * t.out.1) / det) ∧
      x = add2 o s.out (-(-r)) ∧ y = add2 o t.out (-(-r)) := by
  intro d e det
  unfold touching at h
  simp only [c1, c2, ite_true, pure_bind] at h
  split at h
  · cases h
  rename_i hdet
  simp only [Bool.true_and, List.filter_cons, List.filter_nil] at h
  have one : ∀ (b : Bool) (o : P2), (if (!(if b = true then [o] else []).isEmpty) = true then
      if b = true then [o] else [] else [o]) = [o] := by rintro (_ | _) o <;> rfl
  rw [one] at h
  cases h
  exact ⟨by simpa using hdet, rfl, rfl, rfl⟩

/-- Where the disc touches both faces before another edge of theirs, it does not roll on. -/
theorem rolled_ok {c : Corner} {s : Solid} {b : Brep} {r : Surd} {o x y : P2} (ne : b.edges ≠ [])
    (h : touching c.at_ c.first c.second r c.convex = .ok (o, x, y))
    (h1 : c.past b c.uses.1 c.at_ c.first x = .ok none) (h2 : c.past b c.uses.2 c.at_ c.second y = .ok none) :
    c.rolled s b r = .ok (o, x, y, [], [], false, false) := by
  obtain ⟨n, hn⟩ : ∃ n, 2 * b.edges.length = n + 1 :=
    Nat.exists_eq_succ_of_ne_zero (by simpa using ne)
  unfold Corner.rolled
  rw [hn]
  unfold Corner.rolled.go
  simp only [List.getLast?_nil, Option.getD_none, h, h1, h2, List.reverse_nil, List.isEmpty_nil, Bool.not_true,
    Bool.and_false, Bool.false_and, Bool.false_eq_true, ite_false, ok_bind', Bool.and_self, Bool.not_false]
  rfl

theorem edges_ne_nil {b : Brep} {pick : Edge → Bool} {first : Surf → Bool} {c : Corner}
    (h : cornersOn b pick first = .ok [c]) : b.edges ≠ [] := by
  intro e
  unfold cornersOn at h
  rw [e] at h
  cases h

/-- What `filletedEdgesOnce` gives for one straight edge between flat faces, where the disc does not roll on: the solid less
what `Corner.piece` gives. -/
theorem filletedEdgesOnce_ok {s t : Solid} {b : Brep} {pick : Edge → Bool} {r : Surd} {c : Corner} {x y : Stop} {o u w : P2}
    (one : cornersOn b pick (fun _ => false) = .ok [c]) (ax : c.axis = none) (c1 : c.first.centre = none)
    (c2 : c.second.centre = none) (he : c.ends = some (x, y)) (ne : (x.at_ == y.at_) = false)
    (ne' : (y.at_ == x.at_) = false)
    (roll : c.rolled s b r = .ok (o, u, w, [], [], false, false)) (h : s.filletedEdgesOnce b pick r = .ok t) :
    ∃ f v, c.disc o r = .ok f ∧ c.piece (s, b) u w (some f) = .ok v ∧ t.points = (c.put s v).points := by
  unfold filletedEdgesOnce at h
  rw [one, ok_bind'] at h
  extract_lets named bare tips places at h
  simp only [List.mapM_cons, List.mapM_nil, roll, ok_bind', pure_bind] at h
  obtain ⟨made, hm, h⟩ := bind_ok h
  simp only [List.foldlM_cons, List.foldlM_nil] at hm
  obtain ⟨_, hu, hm⟩ := bind_ok hm
  obtain ⟨f, hf, hu⟩ := bind_ok hu
  obtain ⟨v, hv, hu⟩ := bind_ok hu
  cases hu
  cases hm
  refine ⟨f, v, hf, hv, ?_⟩
  obtain ⟨_, -, h⟩ := bind_ok h
  obtain ⟨balls, hb, h⟩ := bind_ok h
  have no : balls = [] := by
    refine List.eq_nil_iff_forall_not_mem.2 fun z hz => ?_
    obtain ⟨p, hp, h⟩ := filterMapM_ok hb z hz
    have two : p = x.at_ ∨ p = y.at_ := by
      revert hp
      simp only [places, tips, List.flatMap_cons, List.flatMap_nil, List.append_nil, he, ax, c1, c2, List.foldl_cons,
        List.foldl_nil, List.contains_nil, Bool.false_eq_true, ite_false]
      split
      · exact fun h => .inl (List.mem_singleton.1 h)
      · simp [or_comm]
    have few : ∀ l, tips.filter (fun (t, _) => t.at_ == p) = l → l.length ≤ 1 := by
      rintro _ rfl
      simp only [tips, List.flatMap_cons, List.flatMap_nil, List.append_nil, he, ax, c1, c2]
      rcases two with rfl | rfl
      · simp only [List.filter_cons, List.filter_nil, ne', Bool.false_eq_true, ite_false]
        split <;> simp
      · simp only [List.filter_cons, List.filter_nil, ne, Bool.false_eq_true, ite_false]
        split <;> simp
    split at h
    · next k => exact absurd (few _ k) (by simp)
    · next k => exact absurd (few _ k) (by simp)
    · cases h
  subst no
  repeat' split at h
  all_goals
    first
      | cases h
      | obtain ⟨_, -, h⟩ := bind_ok h
        cases h
    rw [points_withMark', ← points_bare, bare_carrying, points_bare]
    rfl

/-- What `filleted` gives where the edges that it rounds have one cross-section, which is of a convex edge: it rounds
them all at once. -/
theorem filleted_ok {s t : Solid} {b : Brep} {pick : P3 → Bool} {r : Surd} {chain : Rat} {c : Corner}
    (made : Brep.make s = .ok b) (one : cornersOn b (roundsOn b pick chain) (fun _ => false) = .ok [c])
    (cv : c.convex = true) (h : s.filleted pick r chain = .ok t) :
    s.filletedEdgesOnce b (roundsOn b pick chain) r = .ok t := by
  simp only [filleted, Res.asked_eq_ok] at h
  split at h
  · cases h
  simp only [made, ok_bind'] at h
  change (cornersOn b (roundsOn b pick chain) (fun _ => false) >>= _) = _ at h
  rw [one, ok_bind'] at h
  simp only [List.all_cons, List.all_nil, cv, Bool.and_true, Bool.true_or, ite_true] at h
  exact h

end LeanKernel.Solid

namespace LeanKernel.Spec

open Solid

/-! ### The disc in the plane -/

/-- A point of the plane whose products with two independent vectors are zero is the origin. -/
private theorem eq_zero_of_two {a b c d x y : ℝ} (h : a * d - b * c ≠ 0) (h1 : a * x + b * y = 0)
    (h2 : c * x + d * y = 0) : x = 0 ∧ y = 0 := by
  constructor <;> refine (mul_eq_zero.1 (?_ : (a * d - b * c) * _ = 0)).resolve_left h
  · linear_combination d * h1 - b * h2
  · linear_combination a * h2 - c * h1

/-- For unit vectors `(a, b)` and `(c, d)` along the faces, and unit normals `(m, n)` and `(m', n')` of the faces that
lean away from the other face, the disc of radius `r` that touches both lines from inside has its centre at `l` along
each face, where `r` is `l` times the sine of the angle, and it touches each face at `l (1 + a c + b d)`. -/
private theorem centre_eq {a b c d m n m' n' r o₁ o₂ : ℝ} (h1 : a ^ 2 + b ^ 2 = 1) (h2 : c ^ 2 + d ^ 2 = 1)
    (k1 : m ^ 2 + n ^ 2 = 1) (k2 : m' ^ 2 + n' ^ 2 = 1) (s1 : m * a + n * b = 0) (s2 : m' * c + n' * d = 0)
    (l1 : m * c + n * d < 0) (l2 : m' * a + n' * b < 0) (r0 : 0 < r) (e1 : m * o₁ + n * o₂ = -r)
    (e2 : m' * o₁ + n' * o₂ = -r) (hdet : m * n' - n * m' ≠ 0) : ∃ l S : ℝ, 0 < l ∧ 0 < S ∧
      S ^ 2 = 1 - (a * c + b * d) ^ 2 ∧ r = l * S ∧ (o₁ = l * a + l * c ∧ o₂ = l * b + l * d) ∧
      (o₁ + m * r = a * (l * (1 + (a * c + b * d))) ∧ o₂ + n * r = b * (l * (1 + (a * c + b * d)))) ∧
      (o₁ + m' * r = c * (l * (1 + (a * c + b * d))) ∧ o₂ + n' * r = d * (l * (1 + (a * c + b * d)))) := by
  -- The normal of a face is a quarter turn of its direction, one way or the other.
  have turn : ∀ {a b m n : ℝ}, a ^ 2 + b ^ 2 = 1 → m ^ 2 + n ^ 2 = 1 → m * a + n * b = 0 →
      ∃ σ : ℝ, σ ^ 2 = 1 ∧ m = -σ * b ∧ n = σ * a := fun {a b m n} h k s =>
    ⟨n * a - m * b, by linear_combination (m ^ 2 + n ^ 2) * h + k - (m * a + n * b) * s,
      by linear_combination -m * h + a * s, by linear_combination -n * h + b * s⟩
  obtain ⟨σ, σ1, rfl, rfl⟩ := turn h1 k1 s1
  obtain ⟨ρ, ρ1, rfl, rfl⟩ := turn h2 k2 s2
  obtain ⟨X, hX⟩ : ∃ X, X = a * d - b * c := ⟨_, rfl⟩
  have x1 : σ * X < 0 := by rw [hX]; linarith
  have x2 : 0 < ρ * X := by rw [hX]; linarith
  obtain rfl : ρ = -σ := by
    have : (ρ - σ) * (ρ + σ) = 0 := by linear_combination ρ1 - σ1
    rcases mul_eq_zero.1 this with h | h
    · rw [sub_eq_zero.1 h] at x2; linarith
    · linarith
  obtain ⟨S, hS⟩ : ∃ S, S = -σ * X := ⟨_, rfl⟩
  have S0 : 0 < S := by rw [hS]; linarith
  have SS : S ^ 2 = 1 - (a * c + b * d) ^ 2 := by
    have : X ^ 2 + (a * c + b * d) ^ 2 = 1 := by
      rw [hX]; linear_combination (c ^ 2 + d ^ 2) * h1 + h2
    rw [hS]; linear_combination X ^ 2 * σ1 + this
  obtain ⟨l, hl⟩ : ∃ l, l = r / S := ⟨_, rfl⟩
  have rl : r = l * S := by rw [hl]; field_simp
  rw [hX] at hS
  obtain ⟨z1, z2⟩ := eq_zero_of_two hdet (x := o₁ - (l * a + l * c)) (y := o₂ - (l * b + l * d))
    (by linear_combination e1 - rl - l * hS) (by linear_combination e2 - rl - l * hS)
  have p1 := sub_eq_zero.1 z1
  have p2 := sub_eq_zero.1 z2
  refine ⟨l, S, hl ▸ div_pos r0 S0, S0, SS, rl, ⟨p1, p2⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [p1, rl, hS]; linear_combination l * b * (a * d - b * c) * σ1 - l * c * h1
  · rw [p2, rl, hS]; linear_combination -l * a * (a * d - b * c) * σ1 - l * d * h1
  · rw [p1, rl, hS]; linear_combination -l * d * (a * d - b * c) * σ1 - l * a * h2
  · rw [p2, rl, hS]; linear_combination l * c * (a * d - b * c) * σ1 - l * b * h2

/-- The squared distance from the line through the origin square to two unit vectors square to each other. -/
private theorem cross_sq {a b c m n k x y z : ℝ} (h1 : a * a + b * b + c * c = 1) (h2 : m * m + n * n + k * k = 1)
    (h0 : a * m + b * n + c * k = 0) :
    let u := b * k - c * n
    let v := c * m - a * k
    let w := a * n - b * m
    x * x + y * y + z * z - 1 / (u * u + v * v + w * w) * ((u * x + v * y + w * z) * (u * x + v * y + w * z)) =
      (a * x + b * y + c * z) ^ 2 + (m * x + n * y + k * z) ^ 2 := by
  intro u v w
  have e : u * u + v * v + w * w = 1 := by
    simp only [u, v, w]
    linear_combination (m * m + n * n + k * k) * h1 + h2 - (a * m + b * n + c * k) * h0
  rw [e, div_one, one_mul]
  simp only [u, v, w] at e ⊢
  linear_combination -(x * x + y * y + z * z) * e + (a * x + b * y + c * z) ^ 2 * h2 +
    (m * x + n * y + k * z) ^ 2 * h1 - 2 * (a * x + b * y + c * z) * (m * x + n * y + k * z) * h0

/-- The points of the disc's cylinder, by their coordinates in the cross-section. -/
theorem mem_disc {c : Corner} {o : P2} {r : Surd} {f : Surf} (ax : c.axis = none) (ov : c.oval = none)
    (hc : c.frame.1.Fit ∧ c.frame.2.1.Fit ∧ c.frame.2.2.Fit) (hn : ‖c.frame.2.1.toSpace‖ = 1 ∧
      ‖c.frame.2.2.toSpace‖ = 1 ∧ inner ℝ c.frame.2.1.toSpace c.frame.2.2.toSpace = 0) (ho : o.1.Fit ∧ o.2.Fit)
    (hr : r.Fit) (h : c.disc o r = .ok f) (z : Space) : z ∈ f.points ↔
      (inner ℝ c.frame.2.1.toSpace (z - c.frame.1.toSpace) - o.1.val) ^ 2 +
        (inner ℝ c.frame.2.2.toSpace (z - c.frame.1.toSpace) - o.2.val) ^ 2 ≤ r.val ^ 2 := by
  obtain ⟨fp, fi, fn⟩ := hc
  obtain ⟨i1, n1, i0⟩ := hn
  unfold Corner.disc at h
  simp only [ax, ov] at h
  cases h
  have fx := fit_cross fi fn
  have i1 : inner ℝ c.frame.2.1.toSpace c.frame.2.1.toSpace = (1 : ℝ) := by
    rw [real_inner_self_eq_norm_sq, i1]; norm_num
  have n1 : inner ℝ c.frame.2.2.toSpace c.frame.2.2.toSpace = (1 : ℝ) := by
    rw [real_inner_self_eq_norm_sq, n1]; norm_num
  rw [Surf.points, mem_ofPred_eq, sideAt_cyl_nonpos, poly_cyl fx, Surd.val_mul hr.real hr.real, sub_nonpos,
    ← pow_two r.val, real_add, real_add, real_smul ho.1 fi, real_smul ho.2 fn, real_cross fi fn]
  rw [inner_toSpace, coords_toSpace] at i1 n1 i0
  rw [inner_toSpace, inner_toSpace]
  change (_ : ℝ) ≤ _ ↔ _
  generalize c.frame.2.1.real = I at *
  generalize c.frame.2.2.real = N at *
  have e : coords (z - c.frame.1.toSpace) = coords z - c.frame.1.real := rfl
  rw [e]
  generalize coords z = Z
  generalize c.frame.1.real = O
  generalize o.1.val = o₁
  generalize o.2.val = o₂
  obtain ⟨a, b, c⟩ := I
  obtain ⟨m, n, k⟩ := N
  obtain ⟨z0, z1, z2⟩ := Z
  obtain ⟨p0, p1, p2⟩ := O
  have key := cross_sq (x := z0 - (p0 + o₁ * a + o₂ * m)) (y := z1 - (p1 + o₁ * b + o₂ * n))
    (z := z2 - (p2 + o₁ * c + o₂ * k)) i1 n1 i0
  have i1 : a * a + b * b + c * c = 1 := i1
  have n1 : m * m + n * n + k * k = 1 := n1
  have i0 : a * m + b * n + c * k = 0 := i0
  refine iff_of_eq (congrArg (· ≤ r.val ^ 2) ?_)
  refine Eq.trans ?_ (key.trans ?_)
  · rfl
  have e1 : a * (z0 - (p0 + o₁ * a + o₂ * m)) + b * (z1 - (p1 + o₁ * b + o₂ * n)) + c * (z2 - (p2 + o₁ * c + o₂ * k)) =
      a * (z0 - p0) + b * (z1 - p1) + c * (z2 - p2) - o₁ := by linear_combination -o₁ * i1 - o₂ * i0
  have e2 : m * (z0 - (p0 + o₁ * a + o₂ * m)) + n * (z1 - (p1 + o₁ * b + o₂ * n)) + k * (z2 - (p2 + o₁ * c + o₂ * k)) =
      m * (z0 - p0) + n * (z1 - p1) + k * (z2 - p2) - o₂ := by linear_combination -o₁ * i0 - o₂ * n1
  rw [e1, e2]
  rfl

/-! ### The round -/

/-- What `Corner.outsRight` tells of one side, in real numbers. -/
private theorem out_spec {s t : Side} (fs : s.into.1.Fit ∧ s.into.2.Fit) (ft : t.into.1.Fit ∧ t.into.2.Fit)
    (h : (s.out.1.isPlainFit && s.out.2.isPlainFit && (dot2 s.into s.into - 1).isZero &&
      (dot2 s.out s.out - 1).isZero && (dot2 s.out s.into).isZero && decide ((dot2 s.out t.into).sign < 0)) = true) :
    (s.out.1.Fit ∧ s.out.2.Fit) ∧ s.into.1.val ^ 2 + s.into.2.val ^ 2 = 1 ∧ s.out.1.val ^ 2 + s.out.2.val ^ 2 = 1 ∧
      s.out.1.val * s.into.1.val + s.out.2.val * s.into.2.val = 0 ∧
      s.out.1.val * t.into.1.val + s.out.2.val * t.into.2.val < 0 := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨f1, f2⟩, h1⟩, h2⟩, h3⟩, h4⟩ := h
  have fo : s.out.1.Fit ∧ s.out.2.Fit := ⟨fit_of_isPlainFit f1, fit_of_isPlainFit f2⟩
  have D : ∀ {a b : P2}, (a.1.Fit ∧ a.2.Fit) → (b.1.Fit ∧ b.2.Fit) →
      (dot2 a b).Eq (a.1.val * b.1.val + a.2.val * b.2.val) := fun ha hb =>
    .add (.mul ⟨ha.1, rfl⟩ ⟨hb.1, rfl⟩) (.mul ⟨ha.2, rfl⟩ ⟨hb.2, rfl⟩)
  have one : (1 : Surd).Eq 1 := ⟨Surd.fit_ofRat 1, (Surd.val_ofRat 1).trans (by norm_num)⟩
  have neg : ∀ σ : SignType, ((σ : ℤ) < 0 ↔ σ = -1) := by decide
  rw [isZero_sub_iff (D fs fs).1 one.1, (D fs fs).2, one.2] at h1
  rw [isZero_sub_iff (D fo fo).1 one.1, (D fo fo).2, one.2] at h2
  rw [Surd.isZero_spec (D fo fs).1, (D fo fs).2] at h3
  rw [Surd.sign_spec (D fo ft).1, neg, sign_eq_neg_one_iff, (D fo ft).2] at h4
  exact ⟨fo, by linarith, by linarith, h3, h4⟩

/-- Where the disc that the kernel takes has its centre, and where it touches the two faces, in the directions along
them. -/
private theorem touch_spec {s t : Side} {r : Surd} {o u w : P2} (c1 : s.centre = none) (c2 : t.centre = none)
    (fs : s.into.1.Fit ∧ s.into.2.Fit) (ft : t.into.1.Fit ∧ t.into.2.Fit)
    (h1 : (s.out.1.isPlainFit && s.out.2.isPlainFit && (dot2 s.into s.into - 1).isZero &&
      (dot2 s.out s.out - 1).isZero && (dot2 s.out s.into).isZero && decide ((dot2 s.out t.into).sign < 0)) = true)
    (h2 : (t.out.1.isPlainFit && t.out.2.isPlainFit && (dot2 t.into t.into - 1).isZero &&
      (dot2 t.out t.out - 1).isZero && (dot2 t.out t.into).isZero && decide ((dot2 t.out s.into).sign < 0)) = true)
    (fr : r.Fit) (r0 : 0 < r.val) (touch : touching (0, 0) s t r true = .ok (o, u, w)) :
    s.into.1.val ^ 2 + s.into.2.val ^ 2 = 1 ∧ t.into.1.val ^ 2 + t.into.2.val ^ 2 = 1 ∧ ∃ l S : ℝ, 0 < l ∧ 0 < S ∧
      S ^ 2 = 1 - (s.into.1.val * t.into.1.val + s.into.2.val * t.into.2.val) ^ 2 ∧ r.val = l * S ∧
      (o.1.Eq (l * s.into.1.val + l * t.into.1.val) ∧ o.2.Eq (l * s.into.2.val + l * t.into.2.val)) ∧
      (u.1.Eq (s.into.1.val * (l * (1 + (s.into.1.val * t.into.1.val + s.into.2.val * t.into.2.val)))) ∧
        u.2.Eq (s.into.2.val * (l * (1 + (s.into.1.val * t.into.1.val + s.into.2.val * t.into.2.val))))) ∧
      (w.1.Eq (t.into.1.val * (l * (1 + (s.into.1.val * t.into.1.val + s.into.2.val * t.into.2.val)))) ∧
        w.2.Eq (t.into.2.val * (l * (1 + (s.into.1.val * t.into.1.val + s.into.2.val * t.into.2.val))))) := by
  obtain ⟨m1, v1, n1, q1, l1⟩ := out_spec fs ft h1
  obtain ⟨m2, v2, n2, q2, l2⟩ := out_spec ft fs h2
  obtain ⟨hd, eo, eu, ew⟩ := touching_ok c1 c2 touch
  have E0 : (0 : Surd).Eq 0 := ⟨Surd.fit_ofRat 0, PlaneEdges.zero_val⟩
  have self : ∀ {x : Surd}, x.Fit → x.Eq x.val := fun h => ⟨h, rfl⟩
  have ed : ∀ {a : P2}, a.1.Fit ∧ a.2.Fit → (dot2 a (0, 0) + -r).Eq (-r.val) := fun {a} ha => by
    have k : (dot2 a (0, 0) + -r).Eq (a.1.val * 0 + a.2.val * 0 + -r.val) :=
      ((Surd.Eq.mul (self ha.1) E0).add ((self ha.2).mul E0)).add (self fr).neg
    simpa only [mul_zero, zero_add] using k
  have edet := ((self m1.1).mul (self m2.2)).sub ((self m1.2).mul (self m2.1))
  have det0 : s.out.1.val * t.out.2.val - s.out.2.val * t.out.1.val ≠ 0 := fun h0 => by
    rw [(Surd.isZero_spec edet.1).2 (edet.2.trans h0)] at hd; cases hd
  obtain ⟨D, hD⟩ : ∃ D, D = s.out.1.val * t.out.2.val - s.out.2.val * t.out.1.val := ⟨_, rfl⟩
  rw [← hD] at edet det0
  have o1 : o.1.Eq ((-r.val * t.out.2.val - s.out.2.val * -r.val) / D) := by
    rw [eo]; exact (((ed m1).mul (self m2.2)).sub ((self m1.2).mul (ed m2))).div edet
  have o2 : o.2.Eq ((s.out.1.val * -r.val - -r.val * t.out.1.val) / D) := by
    rw [eo]; exact (((self m1.1).mul (ed m2)).sub ((ed m1).mul (self m2.1))).div edet
  obtain ⟨l, S, l0, S0, SS, rl, ⟨oa, ob⟩, ⟨ua, ub⟩, wa, wb⟩ := centre_eq v1 v2 n1 n2 q1 q2 l1 l2 r0
    (o₁ := o.1.val) (o₂ := o.2.val) (by rw [o1.2, o2.2]; field_simp; rw [hD]; ring)
    (by rw [o1.2, o2.2]; field_simp; rw [hD]; ring) (hD ▸ det0)
  have nn : (-(-r)).Eq r.val := by simpa only [neg_neg] using (self fr).neg.neg
  have tch : ∀ {a : P2}, a.1.Fit ∧ a.2.Fit → (add2 o a (-(-r))).1.Eq (o.1.val + a.1.val * r.val) ∧
      (add2 o a (-(-r))).2.Eq (o.2.val + a.2.val * r.val) := fun ha =>
    ⟨(self o1.1).add ((self ha.1).mul nn), (self o2.1).add ((self ha.2).mul nn)⟩
  have tu := tch m1
  have tw := tch m2
  rw [← eu, ua, ub] at tu
  rw [← ew, wa, wb] at tw
  exact ⟨v1, v2, l, S, l0, S0, SS, rl, ⟨⟨o1.1, oa⟩, o2.1, ob⟩, tu, tw⟩

/-- **The round of an edge that passes the test.** Let `s` be a solid of flat faces, and let `c` be the one
cross-section that the kernel takes of the edges that it rounds, for which `Corner.readsRight` and `Corner.outsRight`
say yes. Let the ball touch each of its two faces before another edge of that face. Then the round takes away what no
ball of radius `r` in the corner reaches, and nothing else. -/
theorem round_of_readsRight {s t : Solid} {b : Brep} {pick : P3 → Bool} {chain : Rat} {c : Corner} {x y : Stop}
    {r : Surd} {o u w : P2} (hs : s.Fit) (hp : s.Proper) (flat : Flat s) (fr : r.Fit) (r0 : 0 < r.val)
    (made : Brep.make s = .ok b) (one : cornersOn b (roundsOn b pick chain) (fun _ => false) = .ok [c])
    (he : c.ends = some (x, y)) (told : c.readsRight s b = true) (outs : c.outsRight = true)
    (touch : touching c.at_ c.first c.second r c.convex = .ok (o, u, w))
    (past₁ : c.past b c.uses.1 c.at_ c.first u = .ok none) (past₂ : c.past b c.uses.2 c.at_ c.second w = .ok none)
    (hC : interior s.regular ∩ cusp r.val (corner x.at_.toSpace y.at_.toSpace (across c c.first.into)
      (across c c.second.into)) ⊆ slabOf x.at_.toSpace y.at_.toSpace)
    (h : s.filleted pick r chain = .ok t) :
    t.regular = reg (s.regular \ cusp r.val (corner x.at_.toSpace y.at_.toSpace (across c c.first.into)
      (across c c.second.into))) := by
  obtain ⟨E, ne, s1, s2, li, mid⟩ := edgeRead_of_readsRight hs he told
  obtain ⟨at0, ov, k⟩ := cornersOn_line one List.mem_cons_self E.straight
  obtain ⟨-, -, f, bf, -, -, pf, -⟩ := E.face₁
  obtain ⟨-, -, g, bg, -, -, pg, -⟩ := E.face₂
  obtain ⟨-, k1, k2⟩ := k f g bf bg
  have c1 := k1 pf
  have c2 := k2 pg
  have atne : ∀ {v w : P3}, v.Fit → w.Fit → v.toSpace ≠ w.toSpace → (v == w) = false := fun {v w} fv fw hne => by
    by_contra h
    have h : (v.x == w.x && (v.y == w.y && v.z == w.z)) = true := Bool.of_not_eq_false h
    simp only [Bool.and_eq_true] at h
    refine hne ?_
    ext i
    fin_cases i
    · exact (Surd.beq_spec fv.1 fw.1).1 h.1
    · exact (Surd.beq_spec fv.2.1 fw.2.1).1 h.2.1
    · exact (Surd.beq_spec fv.2.2 fw.2.2).1 h.2.2
  have fx := E.end₁.fit.1
  have fy := E.end₂.fit.1
  have roll := rolled_ok (s := s) (edges_ne_nil one) touch past₁ past₂
  obtain ⟨K, v, hK, hv, ht⟩ := filletedEdgesOnce_ok one E.straight c1 c2 he (atne fx fy ne) (atne fy fx ne.symm) roll
    (filleted_ok made one E.kind h)
  rw [at0, E.kind] at touch
  obtain ⟨-, i1, i2⟩ := E.fit
  replace outs := Bool.and_eq_true_iff.1 outs
  obtain ⟨v1, v2, l, S, l0, S0, SS, rl, ⟨o1, o2⟩, tu, tw⟩ := touch_spec c1 c2 i1 i2 outs.1 outs.2 fr r0 touch
  have oa := o1.2
  have ob := o2.2
  obtain ⟨j1, j2, j0⟩ := E.unit
  set p := x.at_.toSpace
  set q := y.at_.toSpace
  have ii : inner ℝ c.frame.2.1.toSpace c.frame.2.1.toSpace = (1 : ℝ) := by
    rw [real_inner_self_eq_norm_sq, j1]; norm_num
  have jj : inner ℝ c.frame.2.2.toSpace c.frame.2.2.toSpace = (1 : ℝ) := by
    rw [real_inner_self_eq_norm_sq, j2]; norm_num
  have ij : inner ℝ c.frame.2.2.toSpace c.frame.2.1.toSpace = (0 : ℝ) := by rw [real_inner_comm, j0]
  have prod : ∀ a b : P2, inner ℝ (across c a) (across c b) = a.1.val * b.1.val + a.2.val * b.2.val := fun a b => by
    simp only [across, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, ii, jj, ij, j0,
      RCLike.conj_to_real]
    ring
  have unit : ∀ a : P2, a.1.val ^ 2 + a.2.val ^ 2 = 1 → ‖across c a‖ = 1 := fun a ha => by
    have : ‖across c a‖ ^ 2 = 1 := by rw [← real_inner_self_eq_norm_sq, prod]; linarith
    nlinarith [norm_nonneg (across c a)]
  have w1 := unit _ v1
  have w2 := unit _ v2
  have hc := prod c.first.into c.second.into
  set C := c.first.into.1.val * c.second.into.1.val + c.first.into.2.val * c.second.into.2.val with hCdef
  have mem := beside_mem_cusp ne s1 s2 li w1 w2 hc S0 SS l0
  have C0 : -1 < C := by nlinarith
  have m0 : 0 < l * (1 + C) := mul_pos l0 (by linarith)
  rw [rl] at hC ⊢
  -- The disc's cylinder, in the coordinates beside the edge.
  have disc : ∀ τ α β, beside p q (across c c.first.into) (across c c.second.into) τ α β ∈ K.points ↔
      crossSq C (α - l) (β - l) ≤ (l * S) ^ 2 := fun τ α β => by
    have e : beside p q (across c c.first.into) (across c c.second.into) τ α β - c.frame.1.toSpace =
        (τ - 1 / 2) • (q - p) + α • across c c.first.into + β • across c c.second.into := by
      rw [mid, midpoint_eq_smul_add, invOf_eq_inv, beside]; module
    rw [mem_disc E.straight ov E.fit.1 E.unit ⟨o1.1, o2.1⟩ fr hK, e, rl]
    simp only [across, inner_add_right, inner_smul_right, E.square.1, E.square.2, ii, jj, ij, j0, oa, ob, crossSq]
    refine iff_of_eq (congrArg (· ≤ (l * S) ^ 2) ?_)
    rw [hCdef]
    linear_combination (α - l) ^ 2 * v1 + (β - l) ^ 2 * v2
  have np := near_cusp ne s1 s2 li w1 w2 hc S0 SS l0 0
  have nq := near_cusp ne s1 s2 li w1 w2 hc S0 SS l0 1
  rw [beside_start] at np
  rw [beside_end] at nq
  have sub_corner : cusp (l * S) (corner p q (across c c.first.into) (across c c.second.into)) ⊆
      corner p q (across c c.first.into) (across c c.second.into) := fun z hz => hz.1
  obtain ⟨P, put, sub, sup⟩ := taken_of_read hs hp flat (no_of_make made) ⟨tu.1.1, tu.2.1⟩ ⟨tw.1.1, tw.2.1⟩
    ⟨tu.1.2, tu.2.2⟩ ⟨tw.1.2, tw.2.2⟩ m0 m0 ne s1 s2 li mid E at0 ov c1 c2 (fun z hz => by
      obtain ⟨τ, α, β, -, -, rfl⟩ := hz.1
      obtain ⟨a, b, k, -⟩ := (mem _ _ _).1 hz
      exact ⟨τ, α, β, a, b, by rwa [← add_div, div_lt_one m0], rfl⟩) np nq hC hv
  obtain ⟨T, A, B, -, -, -, hz, -⟩ := exists_coords ne s1 s2 li
  change reg t.points = _
  rw [ht, put]
  refine reg_diff_of_cut (thin_surfs hs hp) (cusp_subset ne s1 s2 li w1 w2 hc S0 SS l0)
    (fun z hzP => subset_closure ?_)
    fun z hzA hzC hzN => ⟨sup z hzA (interior_subset hzC) (interior_mono sub_corner hzC) hzN, fun hzK => ?_⟩
  · obtain ⟨hzP, hzK⟩ := hzP
    rw [hz z] at hzP hzK ⊢
    obtain ⟨a, b, k⟩ := sub _ _ _ hzP
    rw [disc, not_le] at hzK
    rw [← add_div, div_le_one m0] at k
    refine (mem _ _ _).2 ⟨a, b, k.lt_of_ne fun h => hzK.not_ge ?_, hzK⟩
    have e : B z = l * (1 + C) - A z := by linarith
    rw [e] at b ⊢
    exact chord_le SS l0 a b
  · have := interior_subset hzC
    rw [hz z] at this hzK
    exact ((mem _ _ _).1 this).2.2.2.not_ge ((disc _ _ _).1 hzK)

/-- What `round_of_readsRight` asks of the kernel's run, tested for the block of 4 by 2 by 3, its top front edge and the
radius 1. -/
private def runsRight : Bool :=
  match Brep.make plainBlock with
  | .error _ => false
  | .ok b => match cornersOn b (roundsOn b (· == edgeMiddle) 1) (fun _ => false) with
    | .ok [c] => c.ends.isSome && c.readsRight plainBlock b && c.outsRight &&
      match touching c.at_ c.first c.second 1 c.convex with
      | .ok (_, u, w) => (match c.past b c.uses.1 c.at_ c.first u with | .ok none => true | _ => false) &&
        match c.past b c.uses.2 c.at_ c.second w with | .ok none => true | _ => false
      | .error _ => false
    | _ => false

set_option maxRecDepth 100000 in
private theorem run_runsRight : runsRight = true := by decide +kernel

/-- The round of radius 1 of the top front edge of the block of 4 by 2 by 3 passes every test of
`round_of_readsRight`. `exists_rounded_block` tells what it is. -/
theorem exists_round_tested : ∃ b c x y o u w, Brep.make plainBlock = .ok b ∧
    cornersOn b (roundsOn b (· == edgeMiddle) 1) (fun _ => false) = .ok [c] ∧ c.ends = some (x, y) ∧
    c.readsRight plainBlock b = true ∧ c.outsRight = true ∧
    touching c.at_ c.first c.second 1 c.convex = .ok (o, u, w) ∧
    c.past b c.uses.1 c.at_ c.first u = .ok none ∧ c.past b c.uses.2 c.at_ c.second w = .ok none := by
  have run := run_runsRight
  unfold runsRight at run
  split at run
  · cases run
  rename_i b made
  split at run
  swap
  · cases run
  rename_i c one
  simp only [Bool.and_eq_true, Option.isSome_iff_exists] at run
  obtain ⟨⟨⟨⟨⟨x, y⟩, he⟩, told⟩, outs⟩, run⟩ := run
  split at run
  swap
  · cases run
  rename_i o u w touch
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 run
  refine ⟨b, c, x, y, o, u, w, made, one, he, told, outs, touch, ?_, ?_⟩
  · split at h1
    · assumption
    · cases h1
  · split at h2
    · assumption
    · cases h2

end LeanKernel.Spec
