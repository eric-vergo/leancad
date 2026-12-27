import LeanKernel.FoundAgain
import Proofs.At
import Proofs.Kinds
import Proofs.Same

/-!
# Faces and edges found again

In this file we say what `Brep.facesAgain` and `Brep.edgesAgain` find in a changed part, and what the pick that is written for it means.
A place is found exactly where one face or edge there, and no other, is the same as the one of before, and that one is the same as no
other one of before. Two sides of the surfaces of a boundary are never both the same as one side of another boundary, where no surface
is listed twice.

A boundary can list one face twice, so `Spec.foundEach` supposes that it does not. Turn the cubic with the radius `(t + 2)(t + 1)(t - 3)` at
the height `t²` about its axis, below a lid at the height 16. The surface it sweeps has a rim at the lid and another part with no rim, and
`Brep.make` gives it once as a face with edges and once as a whole one. Such a face is not found again: the search is refused for two.

Two things are not proved here. One is what `Brep.sameFace` says of the points of the two faces: that they are the same. The other is what
`Brep.sharesStrip` says of them: that the two faces have a piece in common.

## Main definitions

* `LeanKernel.IsOnly`: two things of two lists that are the same, and the same as no other one.

## Main statements

* `LeanKernel.Spec.foundAgain`: what is found.
* `LeanKernel.Spec.foundPick`: the pick that is written means just what was found.
* `LeanKernel.Spec.foundLeft`: what a pick no longer means.
* `LeanKernel.Spec.sameRelation`: `Surf.same` is symmetric and transitive, with the ways that the surfaces face.
* `LeanKernel.Spec.sameSideUnique`: a side of a surface is the same as at most one of another boundary, and the other way.
* `LeanKernel.Spec.foundEach`: faces are found exactly where each has one that is the same.

Each is a `Prop`, proved by the theorem named after it with `_holds`.

## Tags

face, edge, pick, search, surface equality
-/

namespace LeanKernel

/-- The thing at the place `k` of `old` and the one at the place `j` of `new` are the same by `same`, and neither is the same as another
one in the other list. -/
def IsOnly {α : Type} (same : α → α → Bool) (old new : List α) (k j : ℕ) : Prop :=
  ∃ x y, old[k]? = some x ∧ new[j]? = some y ∧ same x y ∧
    (∀ j' y', new[j']? = some y' → same x y' → j' = j) ∧ ∀ k' x', old[k']? = some x' → same x' y → k' = k

namespace Spec

/-- The search gives a place for each place asked for exactly where both boundaries are better than approximate and the two things are
the same, and the same as no other. -/
def foundAgain : Prop := ∀ (b c : Brep) (l js : List ℕ),
  let known := b.exactness ≠ .approximate ∧ c.exactness ≠ .approximate
  (b.facesAgain c l = .ok js ↔ known ∧ List.Forall₂ (IsOnly (b.sameFace c) b.faceSides c.faceSides) l js) ∧
  (b.facesKept c l = .ok js ↔ known ∧ List.Forall₂ (IsOnly (b.sharesStrip c) b.faceSides c.faceSides) l js) ∧
  (b.edgesAgain c l = .ok js ↔ known ∧ List.Forall₂ (IsOnly (Edge.again b c) b.edges c.edges) l js)

/-- A pick that is written means just the faces or edges that were found, by the search for picks that a recipe uses. It is of the
same kind as the old pick and asks for as many. -/
def foundPick : Prop := ∀ (b c : Brep) (t : Solid) (l : List ℕ),
  (∀ a also n q keeps, b.facePickAgain c t (.face a also n) l keeps = .ok q → (∃ a' also', q = .face a' also' n) ∧
    ∃ js js', (if keeps then b.facesKept c l else b.facesAgain c l) = .ok js ∧ c.pickFaces t [q] = .ok js' ∧ ∀ j, j ∈ js' ↔ j ∈ js) ∧
  (∀ p q, b.edgePickAgain c t p l = .ok q → (∀ a n, p = .around a n → ∃ a', q = .around a' n) ∧
    ∃ js js', b.edgesAgain c l = .ok js ∧ c.pickEdges t [q] = .ok js' ∧ ∀ j, j ∈ js' ↔ j ∈ js)

/-- A face or an edge is left by a pick exactly where the old one is found and is not one of those that the pick means now. -/
def foundLeft : Prop := ∀ (b c : Brep) (l now : List ℕ) (k j : ℕ),
  ((k, j) ∈ b.facesLeft c l now ↔ k ∈ l ∧ j ∉ now ∧ b.facesAgain c [k] = .ok [j]) ∧
  ((k, j) ∈ b.edgesLeft c l now ↔ k ∈ l ∧ j ∉ now ∧ b.edgesAgain c [k] = .ok [j])

/-- Equality of surfaces is symmetric and transitive. Where two surfaces are found equal to a third one, they are found equal, and
they face the same way where both face as the third one or neither does. The numbers of the surfaces are taken to be fit. -/
def sameRelation : Prop := ∀ r s t : Surf, r.Fit → s.Fit → t.Fit → ∀ x y,
  (r.same s = some x → s.same r = some x) ∧ (r.same s = some x → s.same t = some y → r.same t = some (x != y))

/-- Where no surface is listed twice in either boundary, a side of a surface of one is the same as at most one of the other. So a face
is the same as at most one face, and shares a strip with at most one. -/
def sameSideUnique : Prop := ∀ b c : Brep, (∀ s ∈ b.surfs, s.Fit) → (∀ s ∈ c.surfs, s.Fit) →
  b.surfs.Pairwise (fun s t => s.same t = none) → c.surfs.Pairwise (fun s t => s.same t = none) →
  ∀ i j i' j', b.sameSide c i j → b.sameSide c i' j' → (i = i' ↔ j = j')

/-- Where no surface and no face is listed twice in either boundary, each face that has one that is the same is found: no search is
refused for two. -/
def foundEach : Prop := ∀ b c : Brep, (∀ s ∈ b.surfs, s.Fit) → (∀ s ∈ c.surfs, s.Fit) →
  b.surfs.Pairwise (fun s t => s.same t = none) → c.surfs.Pairwise (fun s t => s.same t = none) →
  b.faceSides.Nodup → c.faceSides.Nodup → b.exactness ≠ .approximate → c.exactness ≠ .approximate → ∀ l js : List ℕ,
  (b.facesAgain c l = .ok js ↔ l.Forall₂ (fun k j => ∃ x y, b.faceSides[k]? = some x ∧ c.faceSides[j]? = some y ∧ b.sameFace c x y) js) ∧
  (b.facesKept c l = .ok js ↔ l.Forall₂ (fun k j => ∃ x y, b.faceSides[k]? = some x ∧ c.faceSides[j]? = some y ∧ b.sharesStrip c x y) js)

end Spec
/-! ### Equality of surfaces, by real numbers -/

section
open Surd

private theorem sign_neg_iff {x : Surd} (h : x.Fit) : x.sign < 0 ↔ x.val < 0 := by
  rw [sign_spec h]
  rcases lt_trichotomy x.val 0 with l | z | g
  · simp [sign_neg l, l]
  · simp [z]
  · simp [sign_pos g, g.le]

private theorem sign_pos_iff {x : Surd} (h : x.Fit) : 0 < x.sign ↔ 0 < x.val := by
  rw [sign_spec h]
  rcases lt_trichotomy x.val 0 with l | z | g
  · simp [sign_neg l, l.le]
  · simp [z]
  · simp [sign_pos g, g]

private theorem sign_ne_iff {x : Surd} (h : x.Fit) : x.sign ≠ 0 ↔ x.val ≠ 0 := by
  rw [sign_spec h]
  rcases lt_trichotomy x.val 0 with l | z | g
  · simp [sign_neg l, l.ne]
  · simp [z]
  · simp [sign_pos g, g.ne']

private theorem isZero3_iff {v : P3} (h : v.Fit) : v.isZero = true ↔ v.real = ⟨0, 0, 0⟩ :=
  (isZero_dot h).trans (dot_self.trans ⟨fun ⟨x, y, z⟩ => V3.ext' x y z, fun e => by rw [e]; exact ⟨rfl, rfl, rfl⟩⟩)

private theorem along_iff {a b : P3} (ha : a.Fit) (hb : b.Fit) :
    a.along b = true ↔ a.real.dot a.real ≠ 0 ∧ ∃ l : ℝ, l ≠ 0 ∧ b.real = a.real.smul l := by
  simp only [V3.along, Bool.and_eq_true, bne_iff_ne, sign_ne_iff (fit_dot ha hb), real_dot ha hb]
  constructor
  · rintro ⟨k, par⟩
    obtain ⟨A, e⟩ := along_spec ha hb k par
    exact ⟨A, _, div_ne_zero k A, e⟩
  · rintro ⟨A, l, hl, e⟩
    refine ⟨?_, (isZero3_iff (fit_cross ha hb)).2 ?_⟩
    · rw [e, show a.real.dot (a.real.smul l) = l * a.real.dot a.real by simp only [V3.dot, V3.smul]; ring]
      exact mul_ne_zero hl A
    · rw [real_cross ha hb, e]; apply V3.ext' <;> simp only [V3.cross, V3.smul] <;> ring

private theorem parallel_iff {a c c' : P3} (ha : a.Fit) (hc : c.Fit) (hc' : c'.Fit) (A : a.real.dot a.real ≠ 0) :
    a.parallel (c - c') = true ↔ ∃ μ : ℝ, c'.real = c.real + a.real.smul μ := by
  rw [V3.parallel, isZero3_iff (fit_cross ha (fit_sub3 hc hc')), real_cross ha (fit_sub3 hc hc'), real_sub3]
  constructor
  · intro e
    have x := congrArg V3.x e; have y := congrArg V3.y e; have z := congrArg V3.z e
    simp only [V3.cross] at x y z
    have := smul_of_cross A x y z
    refine ⟨-(a.real.dot (c.real - c'.real) / a.real.dot a.real), ?_⟩
    have x := congrArg V3.x this; have y := congrArg V3.y this; have z := congrArg V3.z this
    apply V3.ext' <;> simp only [V3.smul, add_x, add_y, add_z, sub_x, sub_y, sub_z] at x y z ⊢ <;> linarith
  · rintro ⟨μ, e⟩
    rw [e]; apply V3.ext' <;> simp only [V3.cross, V3.smul, add_x, add_y, add_z, sub_x, sub_y, sub_z] <;> ring

/-- The numbers of a conic, in order. -/
private noncomputable def nums (q : Conic) : List ℝ := q.list.map Surd.val

private theorem conic_list {q : Conic} (h : q.Fit) : ∀ x ∈ q.list, x.Fit := by
  obtain ⟨a, b, c, d, e, f⟩ := h
  simp only [Conic.list, List.mem_cons, List.not_mem_nil, or_false]
  rintro x (rfl | rfl | rfl | rfl | rfl | rfl) <;> assumption

private theorem conic_same {p q : Conic} (hp : p.Fit) (hq : q.Fit) {x : Bool} :
    p.same q = some x ↔ ∃ ν : ℝ, ν ≠ 0 ∧ nums q = (nums p).map (ν * ·) ∧ (∃ y ∈ nums p, y ≠ 0) ∧ x = decide (ν < 0) := by
  have len : p.list.length = q.list.length := rfl
  have fit : ∀ z ∈ p.list.zip q.list, z.1.Fit ∧ z.2.Fit := fun z hz =>
    ⟨conic_list hp _ (List.of_mem_zip hz).1, conic_list hq _ (List.of_mem_zip hz).2⟩
  have scaled (ν : ℝ) : nums q = (nums p).map (ν * ·) ↔ ∀ z ∈ p.list.zip q.list, z.2.val = ν * z.1.val := by
    simp only [nums, Conic.list, List.map_cons, List.map_nil, List.cons.injEq, and_true, List.zip_cons_cons, List.zip_nil_right,
      List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  have some_ne : (∃ y ∈ nums p, y ≠ 0) ↔ ∃ z ∈ p.list.zip q.list, z.1.val ≠ 0 := by
    simp only [nums, Conic.list, List.map_cons, List.map_nil, List.zip_cons_cons, List.zip_nil_right,
      List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]
  rcases e : (p.list.zip q.list).find? fun (a, b) => !(a.isZero && b.isZero) with _ | ⟨a, b⟩
  · simp only [Conic.same, bind, Option.bind, e, reduceCtorEq, false_iff, not_exists, not_and]
    intro ν _ _ ⟨y, hy⟩
    obtain ⟨z, hz, ne⟩ := some_ne.1 ⟨y, hy⟩
    have := List.find?_eq_none.1 e z hz
    simp only [Bool.not_eq_eq_eq_not, Bool.not_true, Bool.not_eq_false, Bool.and_eq_true] at this
    exact fun _ => ne ((Surd.isZero_spec (fit z hz).1).1 this.1)
  · have mem := List.mem_of_find?_eq_some e
    obtain ⟨fa, fb⟩ := fit _ mem
    have ne := List.find?_some e
    simp only [Bool.not_eq_eq_eq_not, Bool.not_true, Bool.and_eq_false_iff, isZero_eq_false fa, isZero_eq_false fb] at ne
    have fab := (mul_fit fa fb).1
    have vab : (a * b).val = a.val * b.val := val_mul fa.real fb.real
    simp only [Conic.same, bind, Option.bind, e]
    have cond : ((a * b).isZero || (p.list.zip q.list).any fun (x, y) => !(x * b - y * a).isZero) = false ↔
        a.val ≠ 0 ∧ b.val ≠ 0 ∧ ∀ z ∈ p.list.zip q.list, z.2.val = b.val / a.val * z.1.val := by
      rw [Bool.or_eq_false_iff, isZero_eq_false fab, vab, mul_ne_zero_iff, and_assoc]
      refine and_congr_right fun na => and_congr_right fun _ => ?_
      rw [List.any_eq_false]
      refine forall₂_congr fun z hz => ?_
      obtain ⟨f1, f2⟩ := fit z hz
      simp only [Bool.not_eq_eq_eq_not, Bool.not_true, Bool.not_eq_false]
      rw [Surd.isZero_spec (sub_fit (mul_fit f1 fb).1 (mul_fit f2 fa).1).1, val_sub, val_mul f1.real fb.real, val_mul f2.real fa.real]
      constructor
      · intro h; field_simp; linarith
      · intro h; rw [h]; field_simp; ring
    have neg (na : a.val ≠ 0) : (a * b).sign < 0 ↔ b.val / a.val < 0 := by
      rw [sign_neg_iff fab, vab, div_neg_iff, mul_neg_iff]; tauto
    split_ifs with c
    · simp only [false_iff, not_exists, not_and]
      intro ν hν hs _ _
      rw [scaled] at hs
      have ab := hs _ mem
      simp only at ab
      have na : a.val ≠ 0 := by
        rcases ne with h | h
        · exact h
        · exact fun z => h (by rw [ab, z, mul_zero])
      have : b.val / a.val = ν := by rw [ab]; field_simp
      rw [cond.2 ⟨na, by rw [ab]; exact mul_ne_zero hν na, by rw [this]; exact hs⟩] at c
      exact absurd c (by simp)
    · obtain ⟨na, nb, h⟩ := cond.1 (by simpa using c)
      simp only [Option.some.injEq]
      constructor
      · rintro rfl
        exact ⟨_, div_ne_zero nb na, (scaled _).2 h, some_ne.2 ⟨_, mem, na⟩, by simp only [neg na]⟩
      · rintro ⟨ν, hν, hs, _, rfl⟩
        have ab := (scaled ν).1 hs _ mem
        simp only at ab
        simp only [neg na]
        rw [show b.val / a.val = ν by rw [ab]; field_simp]
end

/-- Two vectors are equal or opposite. -/
private def IsOne (a b : V3 ℝ) : Prop := ∃ l : ℝ, l * l = 1 ∧ b = a.smul l

/-- The numbers of a surface of a kind that `Surf.same` compares number by number. -/
private noncomputable def plain : Surf → Option (ℕ × List (V3 ℝ) × List ℝ × Bool)
  | .egg c u v w => some (0, [c.real, u.real, v.real, w.real], [], false)
  | .lathe c a o v w b => some (1, [c.real, a.real], [o.1.val, o.2.val, v.1.val, v.2.val, w.1.val, w.2.val, b.val], false)
  | .saddle c u v w => some (2, [c.real, u.real, v.real, w.real], [], false)
  | .trough c u w => some (3, [c.real, u.real, w.real], [], false)
  | .wall c v w b => some (4, [c.real, v.real, w.real], [b.val], false)
  | .horn c u w m => some (5, [c.real, u.real, w.real, m.real], [], false)
  | .husk c u v w long s => some (6, [c.real, u.real, v.real, w.real], [s.val], long)
  | .plate c u w s => some (7, [c.real, u.real, w.real], [s.val], false)
  | .eave c u w a => some (8, [c.real, u.real, w.real, a.real], [], false)
  | _ => none

/-- What `Surf.same` says of two surfaces, by real numbers. -/
private inductive SameAs : Surf → Surf → Bool → Prop
  | plane {n m : P3} {d e : Surd} (l : ℝ) (A : n.real.dot n.real ≠ 0) (hl : l ≠ 0) (hm : m.real = n.real.smul l) (he : e.val = l * d.val) :
      SameAs (.plane n d) (.plane m e) (decide (l < 0))
  | sphere {c c' : P3} {r r' : Surd} (hc : c'.real = c.real) (hr : r'.val = r.val) : SameAs (.sphere c r) (.sphere c' r') false
  | cyl {c c' a a' : P3} {r r' : Surd} (l μ : ℝ) (A : a.real.dot a.real ≠ 0) (hl : l ≠ 0) (ha : a'.real = a.real.smul l)
      (hc : c'.real = c.real + a.real.smul μ) (hr : r'.val = r.val) : SameAs (.cyl c a r) (.cyl c' a' r') false
  | cone {c c' a a' : P3} {k k' : Surd} (l : ℝ) (A : a.real.dot a.real ≠ 0) (hl : 0 < l) (ha : a'.real = a.real.smul l)
      (hc : c'.real = c.real) (hk : k'.val = k.val) : SameAs (.cone c a k) (.cone c' a' k') false
  | torus {c c' a a' : P3} {R R' r r' : Surd} (l : ℝ) (A : a.real.dot a.real ≠ 0) (hl : l ≠ 0) (ha : a'.real = a.real.smul l)
      (hc : c'.real = c.real) (hR : R'.val = R.val) (hr : r'.val = r.val) : SameAs (.torus c a R r) (.torus c' a' R' r') false
  | quad {c c' a a' : P3} {p p' q q' s s' : Surd} (hc : c'.real = c.real) (ha : a'.real = a.real) (hp : p'.val = p.val)
      (hq : q'.val = q.val) (hs : s'.val = s.val) : SameAs (.quad c a p q s) (.quad c' a' p' q' s') false
  | tube {c c' u u' w w' : P3} (hu : (c.real - c'.real).dot u.real = 0) (hw : (c.real - c'.real).dot w.real = 0)
      (h : IsOne u.real u'.real ∧ IsOne w.real w'.real ∨ IsOne u.real w'.real ∧ IsOne w.real u'.real) :
      SameAs (.tube c u w) (.tube c' u' w') false
  | spun {c c' a a' : P3} {q q' : Conic} (l μ ν : ℝ) (A : a.real.dot a.real ≠ 0) (hl : l ≠ 0) (hν : ν ≠ 0)
      (ha : a'.real = a.real.smul l) (hc : c'.real = c.real + a.real.smul μ) (h : ∃ y ∈ nums q, y ≠ 0)
      (hxx : q'.xx.val = ν * q.xx.val) (hxy : q'.xy.val = ν * l * q.xy.val) (hyy : q'.yy.val = ν * l * l * q.yy.val)
      (hx : q'.x.val = ν * (q.x.val + q.xy.val * μ)) (hy : q'.y.val = ν * l * (q.y.val + 2 * q.yy.val * μ))
      (ho : q'.o.val = ν * (q.o.val + q.y.val * μ + q.yy.val * μ * μ)) : SameAs (.spun c a q) (.spun c' a' q') (decide (ν < 0))
  | bead {c c' u u' w w' a a' : P3} {out : Bool} (hc : c'.real = c.real) (hu : u'.real = u.real) (hw : w'.real = w.real)
      (ha : IsOne a.real a'.real) : SameAs (.bead c u w a out) (.bead c' u' w' a' out) false
  | plain {r s : Surf} {v : ℕ × List (V3 ℝ) × List ℝ × Bool} (hr : plain r = some v) (hs : plain s = some v) : SameAs r s false

section
open Surd

private theorem isOne_iff {a b : P3} (ha : a.Fit) (hb : b.Fit) : (a == b || a == -b) = true ↔ IsOne a.real b.real := by
  rw [Bool.or_eq_true, beq3_spec ha hb, beq3_spec ha (fit_neg3 hb), real_neg3]
  constructor
  · rintro (e | e)
    · exact ⟨1, by norm_num, by rw [e]; apply V3.ext' <;> simp [V3.smul]⟩
    · exact ⟨-1, by norm_num, by rw [e]; apply V3.ext' <;> simp [V3.smul]⟩
  · rintro ⟨l, hl, e⟩
    rcases mul_self_eq_one_iff.1 hl with rfl | rfl
    · left; rw [e]; apply V3.ext' <;> simp [V3.smul]
    · right; rw [e]; apply V3.ext' <;> simp [V3.smul]

private theorem beq3' {a b : P3} (ha : a.Fit) (hb : b.Fit) : (a == b) = true ↔ b.real = a.real := (beq3_spec ha hb).trans eq_comm
private theorem beq' {a b : Surd} (ha : a.Fit) (hb : b.Fit) : (a == b) = true ↔ b.val = a.val := (beq_spec ha hb).trans eq_comm

private theorem dot_smul_right (a : V3 ℝ) (l : ℝ) : a.dot (a.smul l) = l * a.dot a := by simp only [V3.dot, V3.smul]; ring

private theorem dot_pos {a : V3 ℝ} (A : a.dot a ≠ 0) : 0 < a.dot a := (dot_self_nonneg a).lt_of_ne' A

private theorem plane_iff {n m : P3} {d e : Surd} (hn : n.Fit) (hm : m.Fit) (hd : d.Fit) (he : e.Fit) {l : ℝ}
    (A : n.real.dot n.real ≠ 0) (hl : m.real = n.real.smul l) :
    ((m.smul d - n.smul e).isZero = true ↔ e.val = l * d.val) ∧ ((n.dot m).sign < 0 ↔ l < 0) := by
  constructor
  · rw [isZero3_iff (fit_sub3 (fit_smul hd hm) (fit_smul he hn)), real_sub3, real_smul hd hm, real_smul he hn, hl]
    constructor
    · intro h
      have x := congrArg V3.x h; have y := congrArg V3.y h; have z := congrArg V3.z h
      simp only [V3.smul, sub_x, sub_y, sub_z] at x y z
      have : (e.val - l * d.val) * n.real.dot n.real = 0 := by
        simp only [V3.dot]; linear_combination -n.real.x * x - n.real.y * y - n.real.z * z
      rcases mul_eq_zero.1 this with h | h
      · linarith
      · exact absurd h A
    · intro h; rw [h]; apply V3.ext' <;> simp only [V3.smul, sub_x, sub_y, sub_z] <;> ring
  · rw [sign_neg_iff (fit_dot hn hm), real_dot hn hm, hl, dot_smul_right]
    have := dot_pos A
    constructor
    · intro h; by_contra k; nlinarith [mul_nonneg (not_lt.1 k) this.le]
    · intro h; exact mul_neg_of_neg_of_pos h this

private theorem spun_numbers {c c' a a' : P3} (hc : c.Fit) (hc' : c'.Fit) (ha : a.Fit) (ha' : a'.Fit) {l μ : ℝ}
    (A : a.real.dot a.real ≠ 0) (hl : l ≠ 0) (e : a'.real = a.real.smul l) (e' : c'.real = c.real + a.real.smul μ) :
    (a.dot a' / a'.dot a').Fit ∧ (a.dot a' / a'.dot a').val = 1 / l ∧
      (a.dot (c' - c) / a.dot a).Fit ∧ (a.dot (c' - c) / a.dot a).val = μ := by
  have f := div_spec (fit_dot ha ha') (fit_dot ha' ha')
  have g := div_spec (fit_dot ha (fit_sub3 hc' hc)) (fit_dot ha ha)
  refine ⟨f.1, ?_, g.1, ?_⟩
  · rw [f.2, real_dot ha ha', real_dot ha' ha', e, dot_smul, dot_smul_right]; field_simp
  · rw [g.2, real_dot ha (fit_sub3 hc' hc), real_dot ha ha, real_sub3, e', div_eq_iff A]
    simp only [V3.dot, V3.smul, add_x, add_y, add_z, sub_x, sub_y, sub_z]; ring

private theorem along_nums {q : Conic} (hq : q.Fit) {k h : Surd} (hk : k.Fit) (hh : h.Fit) :
    (q.along k h).Fit ∧ nums (q.along k h) = [q.xx.val, q.xy.val * k.val, q.yy.val * k.val * k.val, q.x.val - q.xy.val * k.val * h.val,
      q.y.val * k.val - 2 * q.yy.val * k.val * k.val * h.val,
      q.o.val - q.y.val * k.val * h.val + q.yy.val * k.val * k.val * h.val * h.val] := by
  obtain ⟨a, b, c, d, e, f⟩ := hq
  have two : (2 : Surd).Fit := Surd.fit_ofRat 2
  have two' : (2 : Surd).val = 2 := (Surd.val_ofRat 2).trans (by norm_num)
  have b1 := (mul_fit b hk).1; have b2 := (mul_fit b1 hh).1
  have c1 := (mul_fit c hk).1; have c2 := (mul_fit c1 hk).1; have c3 := (mul_fit c2 hh).1; have c4 := (mul_fit c3 hh).1
  have e1 := (mul_fit e hk).1; have e2 := (mul_fit e1 hh).1
  have t1 := (mul_fit two c).1; have t2 := (mul_fit t1 hk).1; have t3 := (mul_fit t2 hk).1; have t4 := (mul_fit t3 hh).1
  refine ⟨⟨a, b1, c2, (sub_fit d b2).1, (sub_fit e1 t4).1, (add_fit (sub_fit f e2).1 c4).1⟩, ?_⟩
  have m := fun {x y : Surd} (h : x.Fit) (k : y.Fit) => val_mul h.real k.real
  simp only [nums, Conic.list, Conic.along, List.map_cons, List.map_nil, val_sub, val_add, m b hk, m b1 hh, m c hk, m c1 hk, m c2 hh,
    m c3 hh, m e hk, m e1 hh, m two c, m t1 hk, m t2 hk, m t3 hh, two']

private theorem spun_iff {c c' a a' : P3} {q q' : Conic} (hc : c.Fit) (hc' : c'.Fit) (ha : a.Fit) (ha' : a'.Fit) (hq : q.Fit)
    (hq' : q'.Fit) {l μ : ℝ} (A : a.real.dot a.real ≠ 0) (hl : l ≠ 0) (e : a'.real = a.real.smul l)
    (e' : c'.real = c.real + a.real.smul μ) {x : Bool} :
    q.same (q'.along (a.dot a' / a'.dot a') (a.dot (c' - c) / a.dot a)) = some x ↔ ∃ ν : ℝ, ν ≠ 0 ∧ (∃ y ∈ nums q, y ≠ 0) ∧
      x = decide (ν < 0) ∧ q'.xx.val = ν * q.xx.val ∧ q'.xy.val = ν * l * q.xy.val ∧ q'.yy.val = ν * l * l * q.yy.val ∧
      q'.x.val = ν * (q.x.val + q.xy.val * μ) ∧ q'.y.val = ν * l * (q.y.val + 2 * q.yy.val * μ) ∧
      q'.o.val = ν * (q.o.val + q.y.val * μ + q.yy.val * μ * μ) := by
  obtain ⟨fk, vk, fh, vh⟩ := spun_numbers hc hc' ha ha' A hl e e'
  obtain ⟨f, n⟩ := along_nums hq' fk fh
  rw [conic_same hq f, n, vk, vh]
  refine exists_congr fun ν => ?_
  simp only [nums, Conic.list, List.map_cons, List.map_nil, List.cons.injEq, and_true]
  constructor
  · rintro ⟨hν, ⟨h1, h2, h3, h4, h5, h6⟩, ne, hx⟩
    have h2' : q'.xy.val = ν * l * q.xy.val := by field_simp at h2; linarith
    have h3' : q'.yy.val = ν * l * l * q.yy.val := by field_simp at h3; linarith
    have h5' : q'.y.val = ν * l * (q.y.val + 2 * q.yy.val * μ) := by
      rw [h3'] at h5; field_simp at h5; linarith
    refine ⟨hν, ne, hx, h1, h2', h3', ?_, h5', ?_⟩
    · rw [h2'] at h4; field_simp at h4; linarith
    · rw [h3', h5'] at h6; field_simp at h6; linarith
  · rintro ⟨hν, ne, hx, h1, h2, h3, h4, h5, h6⟩
    refine ⟨hν, ⟨h1, ?_, ?_, ?_, ?_, ?_⟩, ne, hx⟩
    · rw [h2]; field_simp
    · rw [h3]; field_simp
    · rw [h4, h2]; field_simp; ring
    · rw [h5, h3]; field_simp; ring
    · rw [h6, h5, h3]; field_simp; ring

private theorem pair_iff {a b : Surd × Surd} (ha : a.1.Fit ∧ a.2.Fit) (hb : b.1.Fit ∧ b.2.Fit) :
    (a == b) = true ↔ a.1.val = b.1.val ∧ a.2.val = b.2.val := by
  rw [← beq_spec ha.1 hb.1, ← beq_spec ha.2 hb.2, ← Bool.and_eq_true]; rfl

private theorem plain_iff {r s : Surf} (hr : r.Fit) (hs : s.Fit) {v w : ℕ × List (V3 ℝ) × List ℝ × Bool} (h : plain r = some v)
    (k : plain s = some w) (e : v.1 = w.1) : (r == s) = true ↔ v = w := by
  cases r <;> cases h <;> cases s <;> cases k <;> try (exfalso; revert e; simp; done)
  · rename_i c u w c' u' w'
    obtain ⟨h0, h1, h2⟩ := hr; obtain ⟨k0, k1, k2⟩ := hs
    rw [show (Surf.trough c u w == .trough c' u' w') = (c == c' && (u == u' && w == w')) from rfl]
    simp [beq3_spec h0 k0, beq3_spec h1 k1, beq3_spec h2 k2]
  · rename_i c v w b c' v' w' b'
    obtain ⟨h0, h1, h2, h3⟩ := hr; obtain ⟨k0, k1, k2, k3⟩ := hs
    rw [show (Surf.wall c v w b == .wall c' v' w' b') = (c == c' && (v == v' && (w == w' && b == b'))) from rfl]
    simp [beq3_spec h0 k0, beq3_spec h1 k1, beq3_spec h2 k2, beq_spec h3 k3, and_assoc]
  · rename_i c u w m c' u' w' m'
    obtain ⟨h0, h1, h2, h3⟩ := hr; obtain ⟨k0, k1, k2, k3⟩ := hs
    rw [show (Surf.horn c u w m == .horn c' u' w' m') = (c == c' && (u == u' && (w == w' && m == m'))) from rfl]
    simp [beq3_spec h0 k0, beq3_spec h1 k1, beq3_spec h2 k2, beq3_spec h3 k3]
  · rename_i c u v w c' u' v' w'
    obtain ⟨h0, h1, h2, h3⟩ := hr; obtain ⟨k0, k1, k2, k3⟩ := hs
    rw [show (Surf.egg c u v w == .egg c' u' v' w') = (c == c' && (u == u' && (v == v' && w == w'))) from rfl]
    simp [beq3_spec h0 k0, beq3_spec h1 k1, beq3_spec h2 k2, beq3_spec h3 k3]
  · rename_i c u v w long s c' u' v' w' long' s'
    obtain ⟨h0, h1, h2, h3, h5⟩ := hr; obtain ⟨k0, k1, k2, k3, k5⟩ := hs
    rw [show (Surf.husk c u v w long s == .husk c' u' v' w' long' s') = (c == c' && (u == u' && (v == v' && (w == w' && (long == long' && s == s'))))) from rfl]
    simp [beq3_spec h0 k0, beq3_spec h1 k1, beq3_spec h2 k2, beq3_spec h3 k3, beq_spec h5 k5, and_assoc]
    tauto
  · rename_i c u w s c' u' w' s'
    obtain ⟨h0, h1, h2, h3⟩ := hr; obtain ⟨k0, k1, k2, k3⟩ := hs
    rw [show (Surf.plate c u w s == .plate c' u' w' s') = (c == c' && (u == u' && (w == w' && s == s'))) from rfl]
    simp [beq3_spec h0 k0, beq3_spec h1 k1, beq3_spec h2 k2, beq_spec h3 k3, and_assoc]
  · rename_i c u w a c' u' w' a'
    obtain ⟨h0, h1, h2, h3⟩ := hr; obtain ⟨k0, k1, k2, k3⟩ := hs
    rw [show (Surf.eave c u w a == .eave c' u' w' a') = (c == c' && (u == u' && (w == w' && a == a'))) from rfl]
    simp [beq3_spec h0 k0, beq3_spec h1 k1, beq3_spec h2 k2, beq3_spec h3 k3]
  · rename_i c a o v w b c' a' o' v' w' b'
    obtain ⟨h0, h1, h2, h3, h4, h5⟩ := hr; obtain ⟨k0, k1, k2, k3, k4, k5⟩ := hs
    rw [show (Surf.lathe c a o v w b == .lathe c' a' o' v' w' b') = (c == c' && (a == a' && (o == o' && (v == v' && (w == w' && b == b'))))) from rfl]
    simp [beq3_spec h0 k0, beq3_spec h1 k1, pair_iff h2 k2, pair_iff h3 k3, pair_iff h4 k4, beq_spec h5 k5, and_assoc]
  · rename_i c u v w c' u' v' w'
    obtain ⟨h0, h1, h2, h3⟩ := hr; obtain ⟨k0, k1, k2, k3⟩ := hs
    rw [show (Surf.saddle c u v w == .saddle c' u' v' w') = (c == c' && (u == u' && (v == v' && w == w'))) from rfl]
    simp [beq3_spec h0 k0, beq3_spec h1 k1, beq3_spec h2 k2, beq3_spec h3 k3]

private theorem sameAs_of_same {r s : Surf} (hr : r.Fit) (hs : s.Fit) {x : Bool} (h : r.same s = some x) : SameAs r s x := by
  have h0 := h
  unfold Surf.same at h
  split at h
  · obtain ⟨hn, hd⟩ := hr; obtain ⟨hm, he⟩ := hs
    split_ifs at h with c
    simp only [Bool.and_eq_true] at c
    obtain ⟨A, l, hl, e⟩ := (along_iff hn hm).1 c.1
    have p := plane_iff hn hm hd he A e
    have : x = decide (l < 0) := by rw [← Option.some.inj h]; simp only [p.2]
    exact this ▸ .plane l A hl e (p.1.1 c.2)
  · obtain ⟨hc, h1⟩ := hr; obtain ⟨hc', h1'⟩ := hs
    split_ifs at h with c
    simp only [Bool.and_eq_true, beq3' hc hc', beq' h1 h1'] at c
    exact Option.some.inj h ▸ .sphere c.1 c.2
  · obtain ⟨hc, ha, h1⟩ := hr; obtain ⟨hc', ha', h1'⟩ := hs
    split_ifs at h with c
    simp only [Bool.and_eq_true, beq' h1 h1', along_iff ha ha'] at c
    obtain ⟨⟨⟨A, l, hl, e⟩, p⟩, er⟩ := c
    obtain ⟨μ, e'⟩ := (parallel_iff ha hc hc' A).1 p
    exact Option.some.inj h ▸ .cyl l μ A hl e e' er
  · obtain ⟨hc, ha, h1⟩ := hr; obtain ⟨hc', ha', h1'⟩ := hs
    split_ifs at h with c
    simp only [Bool.and_eq_true, beq3' hc hc', beq' h1 h1', decide_eq_true_eq] at c
    obtain ⟨⟨⟨ec, p⟩, pos⟩, er⟩ := c
    obtain ⟨A, l, hl, e⟩ := (along_iff ha ha').1 (by simp only [V3.along, Bool.and_eq_true, bne_iff_ne]; exact ⟨pos.ne', p⟩)
    refine Option.some.inj h ▸ .cone l A (hl.lt_or_gt.resolve_left fun neg => ?_) e ec er
    have := (sign_neg_iff (fit_dot ha ha')).2 (by
      rw [real_dot ha ha', e, dot_smul_right]; exact mul_neg_of_neg_of_pos neg (dot_pos A))
    omega
  · obtain ⟨hc, ha, h1, h2⟩ := hr; obtain ⟨hc', ha', h1', h2'⟩ := hs
    split_ifs at h with c
    simp only [Bool.and_eq_true, beq3' hc hc', beq' h1 h1', beq' h2 h2', along_iff ha ha'] at c
    obtain ⟨⟨⟨ec, A, l, hl, e⟩, eR⟩, er⟩ := c
    exact Option.some.inj h ▸ .torus l A hl e ec eR er
  · obtain ⟨hc, ha, h1, h2, h3⟩ := hr; obtain ⟨hc', ha', h1', h2', h3'⟩ := hs
    split_ifs at h with c
    simp only [Bool.and_eq_true, beq3' hc hc', beq3' ha ha', beq' h1 h1', beq' h2 h2', beq' h3 h3'] at c
    exact Option.some.inj h ▸ .quad c.1.1.1.1 c.1.1.1.2 c.1.1.2 c.1.2 c.2
  · obtain ⟨hc, hu, hw⟩ := hr; obtain ⟨hc', hu', hw'⟩ := hs
    dsimp only at h
    split_ifs at h with c
    simp only [Bool.and_eq_true (_ || _ : Bool), Bool.and_eq_true, Bool.or_eq_true (_ && _ : Bool), isOne_iff hu hu', isOne_iff hw hw',
      isOne_iff hu hw', isOne_iff hw hu', isZero_spec (fit_dot (fit_sub3 hc hc') hu), isZero_spec (fit_dot (fit_sub3 hc hc') hw),
      real_dot (fit_sub3 hc hc') hu, real_dot (fit_sub3 hc hc') hw, real_sub3] at c
    exact Option.some.inj h ▸ .tube c.1.1 c.1.2 c.2
  · obtain ⟨hc, ha, hq⟩ := hr; obtain ⟨hc', ha', hq'⟩ := hs
    split_ifs at h with c
    simp only [Bool.and_eq_true, along_iff ha ha'] at c
    obtain ⟨⟨A, l, hl, e⟩, p⟩ := c
    obtain ⟨μ, e'⟩ := (parallel_iff ha hc hc' A).1 p
    obtain ⟨ν, hν, ne, rfl, h1, h2, h3, h4, h5, h6⟩ := (spun_iff hc hc' ha ha' hq hq' A hl e e').1 h
    exact .spun l μ ν A hl hν e e' ne h1 h2 h3 h4 h5 h6
  · obtain ⟨hc, hu, hw, ha⟩ := hr; obtain ⟨hc', hu', hw', ha'⟩ := hs
    split_ifs at h with c
    simp only [Bool.and_eq_true, beq3' hc hc', beq3' hu hu', beq3' hw hw', isOne_iff ha ha', beq_iff_eq] at c
    obtain ⟨⟨⟨⟨ec, eu⟩, ew⟩, ea⟩, rfl⟩ := c
    exact Option.some.inj h ▸ .bead ec eu ew ea
  all_goals first
    | (simp at h; done)
    | (split_ifs at h with c
       exact Option.some.inj h ▸ .plain rfl (congrArg some ((plain_iff hr hs rfl rfl rfl).1 c).symm))

private theorem same_of_sameAs {r s : Surf} (hr : r.Fit) (hs : s.Fit) {x : Bool} (h : SameAs r s x) : r.same s = some x := by
  cases h with
  | plane l A hl hm he =>
    obtain ⟨hn, hd⟩ := hr; obtain ⟨hm', he'⟩ := hs
    have p := plane_iff hn hm' hd he' A hm
    simp only [Surf.same, (along_iff hn hm').2 ⟨A, l, hl, hm⟩, p.1.2 he, Bool.and_self, ite_true, p.2]
  | sphere ec er =>
    obtain ⟨hc, h1⟩ := hr; obtain ⟨hc', h1'⟩ := hs
    simp only [Surf.same, (beq3' hc hc').2 ec, (beq' h1 h1').2 er, Bool.and_self, ite_true]
  | cyl l μ A hl e ec er =>
    obtain ⟨hc, ha, h1⟩ := hr; obtain ⟨hc', ha', h1'⟩ := hs
    simp only [Surf.same, (along_iff ha ha').2 ⟨A, l, hl, e⟩, (parallel_iff ha hc hc' A).2 ⟨μ, ec⟩, (beq' h1 h1').2 er, Bool.and_self, ite_true]
  | cone l A hl e ec er =>
    obtain ⟨hc, ha, h1⟩ := hr; obtain ⟨hc', ha', h1'⟩ := hs
    have al := (along_iff ha ha').2 ⟨A, l, hl.ne', e⟩
    simp only [V3.along, Bool.and_eq_true] at al
    have pos := (sign_pos_iff (fit_dot ha ha')).2 (by rw [real_dot ha ha', e, dot_smul_right]; exact mul_pos hl (dot_pos A))
    simp only [Surf.same, (beq3' hc hc').2 ec, al.2, (beq' h1 h1').2 er, pos, decide_true, Bool.and_self, ite_true]
  | torus l A hl e ec eR er =>
    obtain ⟨hc, ha, h1, h2⟩ := hr; obtain ⟨hc', ha', h1', h2'⟩ := hs
    simp only [Surf.same, (along_iff ha ha').2 ⟨A, l, hl, e⟩, (beq3' hc hc').2 ec, (beq' h1 h1').2 eR, (beq' h2 h2').2 er, Bool.and_self, ite_true]
  | quad ec ea ep eq es =>
    obtain ⟨hc, ha, h1, h2, h3⟩ := hr; obtain ⟨hc', ha', h1', h2', h3'⟩ := hs
    simp only [Surf.same, (beq3' hc hc').2 ec, (beq3' ha ha').2 ea, (beq' h1 h1').2 ep, (beq' h2 h2').2 eq, (beq' h3 h3').2 es,
      Bool.and_self, ite_true]
  | tube eu ew e =>
    obtain ⟨hc, hu, hw⟩ := hr; obtain ⟨hc', hu', hw'⟩ := hs
    have z := (isZero_spec (fit_dot (fit_sub3 hc hc') hu)).2 (by rw [real_dot (fit_sub3 hc hc') hu, real_sub3]; exact eu)
    have z' := (isZero_spec (fit_dot (fit_sub3 hc hc') hw)).2 (by rw [real_dot (fit_sub3 hc hc') hw, real_sub3]; exact ew)
    rw [← isOne_iff hu hu', ← isOne_iff hw hw', ← isOne_iff hu hw', ← isOne_iff hw hu', ← Bool.and_eq_true, ← Bool.and_eq_true,
      ← Bool.or_eq_true] at e
    simp only [Surf.same, z, z', e, Bool.and_self, ite_true]
  | spun l μ ν A hl hν e ec ne h1 h2 h3 h4 h5 h6 =>
    obtain ⟨hc, ha, hq⟩ := hr; obtain ⟨hc', ha', hq'⟩ := hs
    simp only [Surf.same, (along_iff ha ha').2 ⟨A, l, hl, e⟩, (parallel_iff ha hc hc' A).2 ⟨μ, ec⟩, Bool.and_self, ite_true]
    exact (spun_iff hc hc' ha ha' hq hq' A hl e ec).2 ⟨ν, hν, ne, rfl, h1, h2, h3, h4, h5, h6⟩
  | bead ec eu ew ea =>
    obtain ⟨hc, hu, hw, ha⟩ := hr; obtain ⟨hc', hu', hw', ha'⟩ := hs
    simp only [Surf.same, (beq3' hc hc').2 ec, (beq3' hu hu').2 eu, (beq3' hw hw').2 ew, (isOne_iff ha ha').2 ea, BEq.rfl, Bool.and_self, ite_true]
  | plain h h' =>
    have e := (plain_iff hr hs h h' rfl).2 rfl
    cases r <;> cases s <;> first | (cases h; done) | (cases h'; done) | exact Bool.noConfusion e | simp only [Surf.same, e, ite_true]

private theorem isOne_symm {a b : V3 ℝ} : IsOne a b → IsOne b a := fun ⟨l, hl, e⟩ =>
  ⟨l, hl, by rw [e]; apply V3.ext' <;> simp only [V3.smul, ← mul_assoc, hl, one_mul]⟩

private theorem isOne_trans {a b c : V3 ℝ} : IsOne a b → IsOne b c → IsOne a c := fun ⟨l, hl, e⟩ ⟨m, hm, e'⟩ =>
  ⟨m * l, by linear_combination l * l * hm + hl, by rw [e', e]; apply V3.ext' <;> simp only [V3.smul, mul_assoc]⟩

private theorem smul_smul3 (a : V3 ℝ) (l m : ℝ) : (a.smul l).smul m = a.smul (m * l) := by
  apply V3.ext' <;> simp only [V3.smul, mul_assoc]

private theorem dot_smul_self {a b : V3 ℝ} {l : ℝ} (A : a.dot a ≠ 0) (hl : l ≠ 0) (e : b = a.smul l) : b.dot b ≠ 0 := by
  rw [e, dot_smul, dot_smul_right]; exact mul_ne_zero hl (mul_ne_zero hl A)

private theorem back {a b : V3 ℝ} {l : ℝ} (hl : l ≠ 0) (e : b = a.smul l) : a = b.smul (1 / l) := by
  rw [e, smul_smul3]; apply V3.ext' <;> simp only [V3.smul] <;> field_simp

private theorem neg_bool {l m : ℝ} (hl : l ≠ 0) (hm : m ≠ 0) : decide (m * l < 0) = (decide (l < 0) != decide (m < 0)) := by
  rcases hl.lt_or_gt with a | a <;> rcases hm.lt_or_gt with b | b
  · rw [decide_eq_true a, decide_eq_true b, decide_eq_false (mul_pos_of_neg_of_neg b a).not_gt]; rfl
  · rw [decide_eq_true a, decide_eq_false b.not_gt, decide_eq_true (mul_neg_of_pos_of_neg b a)]; rfl
  · rw [decide_eq_false a.not_gt, decide_eq_true b, decide_eq_true (mul_neg_of_neg_of_pos b a)]; rfl
  · rw [decide_eq_false a.not_gt, decide_eq_false b.not_gt, decide_eq_false (mul_pos b a).not_gt]; rfl

/-- Whether a dot product with a vector is nothing is the same for one that is equal or opposite. -/
private theorem isOne_dot {v a b : V3 ℝ} (h : IsOne a b) (z : v.dot a = 0) : v.dot b = 0 := by
  obtain ⟨l, _, e⟩ := h
  rw [e, show v.dot (a.smul l) = l * v.dot a by simp only [V3.dot, V3.smul]; ring, z, mul_zero]

private theorem nums_ne {q q' : Conic} {ν l μ : ℝ} (hν : ν ≠ 0) (hl : l ≠ 0) (h : ∃ y ∈ nums q, y ≠ 0)
    (hxx : q'.xx.val = ν * q.xx.val) (hxy : q'.xy.val = ν * l * q.xy.val) (hyy : q'.yy.val = ν * l * l * q.yy.val)
    (hx : q'.x.val = ν * (q.x.val + q.xy.val * μ)) (hy : q'.y.val = ν * l * (q.y.val + 2 * q.yy.val * μ))
    (ho : q'.o.val = ν * (q.o.val + q.y.val * μ + q.yy.val * μ * μ)) : ∃ y ∈ nums q', y ≠ 0 := by
  by_contra k
  simp only [nums, Conic.list, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
    exists_eq_left, not_or, not_not] at k h
  obtain ⟨k1, k2, k3, k4, k5, k6⟩ := k
  rw [k1] at hxx; rw [k2] at hxy; rw [k3] at hyy; rw [k4] at hx; rw [k5] at hy; rw [k6] at ho
  have h1 : q.xx.val = 0 := by simpa [hν] using hxx.symm
  have h2 : q.xy.val = 0 := by simpa [hν, hl] using hxy.symm
  have h3 : q.yy.val = 0 := by simpa [hν, hl] using hyy.symm
  have h4 : q.x.val = 0 := by simpa [hν, h2] using hx.symm
  have h5 : q.y.val = 0 := by simpa [hν, hl, h3] using hy.symm
  have h6 : q.o.val = 0 := by simpa [hν, h3, h5] using ho.symm
  simp [h1, h2, h3, h4, h5, h6] at h

private theorem SameAs.symm {r s : Surf} {x : Bool} (h : SameAs r s x) : SameAs s r x := by
  cases h with
  | @plane n m d e l A hl hm he =>
    have : decide (l < 0) = decide (1 / l < 0) := by simp
    exact this ▸ .plane (1 / l) (dot_smul_self A hl hm) (one_div_ne_zero hl) (back hl hm) (by rw [he]; field_simp)
  | sphere hc hr => exact .sphere hc.symm hr.symm
  | cyl l μ A hl ha hc hr =>
    refine .cyl (1 / l) (-(μ / l)) (dot_smul_self A hl ha) (one_div_ne_zero hl) (back hl ha) ?_ hr.symm
    rw [hc, ha]; apply V3.ext' <;> simp only [V3.smul, add_x, add_y, add_z] <;> field_simp <;> ring
  | cone l A hl ha hc hk => exact .cone (1 / l) (dot_smul_self A hl.ne' ha) (one_div_pos.2 hl) (back hl.ne' ha) hc.symm hk.symm
  | torus l A hl ha hc hR hr => exact .torus (1 / l) (dot_smul_self A hl ha) (one_div_ne_zero hl) (back hl ha) hc.symm hR.symm hr.symm
  | quad hc ha hp hq hs => exact .quad hc.symm ha.symm hp.symm hq.symm hs.symm
  | @tube c c' u u' w w' hu hw h =>
    have flip (v : V3 ℝ) (z : (c.real - c'.real).dot v = 0) : (c'.real - c.real).dot v = 0 := by
      simp only [V3.dot, sub_x, sub_y, sub_z] at z ⊢; linarith
    rcases h with ⟨a, b⟩ | ⟨a, b⟩
    · exact .tube (flip _ (isOne_dot a hu)) (flip _ (isOne_dot b hw)) (.inl ⟨isOne_symm a, isOne_symm b⟩)
    · exact .tube (flip _ (isOne_dot b hw)) (flip _ (isOne_dot a hu)) (.inr ⟨isOne_symm b, isOne_symm a⟩)
  | spun l μ ν A hl hν ha hc ne h1 h2 h3 h4 h5 h6 =>
    have : decide (ν < 0) = decide (1 / ν < 0) := by simp
    refine this ▸ .spun (1 / l) (-(μ / l)) (1 / ν) (dot_smul_self A hl ha) (one_div_ne_zero hl) (one_div_ne_zero hν) (back hl ha) ?_
      (nums_ne hν hl ne h1 h2 h3 h4 h5 h6) ?_ ?_ ?_ ?_ ?_ ?_
    · rw [hc, ha]; apply V3.ext' <;> simp only [V3.smul, add_x, add_y, add_z] <;> field_simp <;> ring
    · rw [h1]; field_simp
    · rw [h2]; field_simp
    · rw [h3]; field_simp
    · rw [h4, h2]; field_simp; ring
    · rw [h5, h3]; field_simp; ring
    · rw [h6, h5, h3]; field_simp; ring
  | bead hc hu hw ha => exact .bead hc.symm hu.symm hw.symm (isOne_symm ha)
  | plain h h' => exact .plain h' h

private theorem SameAs.trans {r s t : Surf} {x y : Bool} (h : SameAs r s x) (k : SameAs s t y) : SameAs r t (x != y) := by
  cases h with
  | plane l A hl hm he => cases k with
    | plane l' _ hl' hm' he' =>
      rw [← neg_bool hl hl']
      exact .plane (l' * l) A (mul_ne_zero hl' hl) (by rw [hm', hm, smul_smul3]) (by rw [he', he, mul_assoc])
    | plain h _ => cases h
  | sphere hc hr => cases k with
    | sphere hc' hr' => exact .sphere (hc'.trans hc) (hr'.trans hr)
    | plain h _ => cases h
  | cyl l μ A hl ha hc hr => cases k with
    | cyl l' μ' _ hl' ha' hc' hr' =>
      refine .cyl (l' * l) (μ + μ' * l) A (mul_ne_zero hl' hl) (by rw [ha', ha, smul_smul3]) ?_ (hr'.trans hr)
      rw [hc', hc, ha]; apply V3.ext' <;> simp only [V3.smul, add_x, add_y, add_z] <;> ring
    | plain h _ => cases h
  | cone l A hl ha hc hk => cases k with
    | cone l' _ hl' ha' hc' hk' =>
      exact .cone (l' * l) A (mul_pos hl' hl) (by rw [ha', ha, smul_smul3]) (hc'.trans hc) (hk'.trans hk)
    | plain h _ => cases h
  | torus l A hl ha hc hR hr => cases k with
    | torus l' _ hl' ha' hc' hR' hr' =>
      exact .torus (l' * l) A (mul_ne_zero hl' hl) (by rw [ha', ha, smul_smul3]) (hc'.trans hc) (hR'.trans hR) (hr'.trans hr)
    | plain h _ => cases h
  | quad hc ha hp hq hs => cases k with
    | quad hc' ha' hp' hq' hs' => exact .quad (hc'.trans hc) (ha'.trans ha) (hp'.trans hp) (hq'.trans hq) (hs'.trans hs)
    | plain h _ => cases h
  | @tube c c' u u' w w' hu hw h => cases k with
    | @tube _ c'' _ u'' _ w'' hu' hw' h' =>
      have both : (c.real - c''.real).dot u.real = 0 ∧ (c.real - c''.real).dot w.real = 0 := by
        have add (v : V3 ℝ) (z : (c.real - c'.real).dot v = 0) (z' : (c'.real - c''.real).dot v = 0) : (c.real - c''.real).dot v = 0 := by
          simp only [V3.dot, sub_x, sub_y, sub_z] at z z' ⊢; linarith
        rcases h with ⟨a, b⟩ | ⟨a, b⟩
        · exact ⟨add _ hu (isOne_dot (isOne_symm a) hu'), add _ hw (isOne_dot (isOne_symm b) hw')⟩
        · exact ⟨add _ hu (isOne_dot (isOne_symm a) hw'), add _ hw (isOne_dot (isOne_symm b) hu')⟩
      refine .tube both.1 both.2 ?_
      rcases h with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases h' with ⟨a', b'⟩ | ⟨a', b'⟩
      · exact .inl ⟨isOne_trans a a', isOne_trans b b'⟩
      · exact .inr ⟨isOne_trans a a', isOne_trans b b'⟩
      · exact .inr ⟨isOne_trans a b', isOne_trans b a'⟩
      · exact .inl ⟨isOne_trans a b', isOne_trans b a'⟩
    | plain h _ => cases h
  | spun l μ ν A hl hν ha hc ne h1 h2 h3 h4 h5 h6 => cases k with
    | spun l' μ' ν' _ hl' hν' ha' hc' _ k1 k2 k3 k4 k5 k6 =>
      rw [← neg_bool hν hν']
      refine .spun (l' * l) (μ + μ' * l) (ν' * ν) A (mul_ne_zero hl' hl) (mul_ne_zero hν' hν) (by rw [ha', ha, smul_smul3]) ?_ ne
        ?_ ?_ ?_ ?_ ?_ ?_
      · rw [hc', hc, ha]; apply V3.ext' <;> simp only [V3.smul, add_x, add_y, add_z] <;> ring
      · rw [k1, h1]; ring
      · rw [k2, h2]; ring
      · rw [k3, h3]; ring
      · rw [k4, h4, h2]; ring
      · rw [k5, h5, h3]; ring
      · rw [k6, h6, h5, h3]; ring
    | plain h _ => cases h
  | bead hc hu hw ha => cases k with
    | bead hc' hu' hw' ha' => exact .bead (hc'.trans hc) (hu'.trans hu) (hw'.trans hw) (isOne_trans ha ha')
    | plain h _ => cases h
  | plain h h' => cases k with
    | plain k k' => exact .plain h (by rw [k', ← Option.some.inj (h'.symm.trans k)])
    | _ => cases h'
end

theorem Spec.sameRelation_holds : Spec.sameRelation := fun _ _ _ hr hs ht _ _ =>
  ⟨fun h => same_of_sameAs hs hr (sameAs_of_same hr hs h).symm,
    fun h k => same_of_sameAs hr ht ((sameAs_of_same hr hs h).trans (sameAs_of_same hs ht k))⟩

/-- In a list without equal surfaces, two that are equal to one surface are at one place. -/
private theorem place_eq {l : List Surf} (fit : ∀ s ∈ l, s.Fit) (apart : l.Pairwise fun s t => s.same t = none) {r t t' : Surf}
    (hr : r.Fit) {k k' : ℕ} (e : l[k]? = some t) (e' : l[k']? = some t') {x y : Bool} (h : r.same t = some x) (h' : r.same t' = some y) :
    k = k' := by
  have ft := fit _ (List.mem_of_getElem? e); have ft' := fit _ (List.mem_of_getElem? e')
  obtain ⟨u, rfl⟩ := List.getElem?_eq_some_iff.1 e; obtain ⟨u', rfl⟩ := List.getElem?_eq_some_iff.1 e'
  have R := Spec.sameRelation_holds
  rcases lt_trichotomy k k' with q | q | q
  · have := (R _ _ _ ft hr ft' _ _).2 ((R _ _ _ hr ft hr _ false).1 h) h'
    rw [List.pairwise_iff_getElem.1 apart _ _ u u' q] at this; cases this
  · exact q
  · have := (R _ _ _ ft' hr ft _ _).2 ((R _ _ _ hr ft' hr _ false).1 h') h
    rw [List.pairwise_iff_getElem.1 apart _ _ u' u q] at this; cases this

private theorem sameSide_iff {b c : Brep} {i j : ℕ × Bool} :
    b.sameSide c i j = true ↔ ∃ s t x, b.surfs[i.1]? = some s ∧ c.surfs[j.1]? = some t ∧ s.same t = some x ∧ j.2 = (i.2 != x) := by
  unfold Brep.sameSide
  rcases b.surfs[i.1]? with _ | s <;> rcases c.surfs[j.1]? with _ | t <;> simp [Option.any_eq_true]

theorem Spec.sameSideUnique_holds : Spec.sameSideUnique := by
  intro b c fb fc ab ac i j i' j' h h'
  obtain ⟨s, t, x, e1, e2, e3, e4⟩ := sameSide_iff.1 h
  obtain ⟨s', t', x', e1', e2', e3', e4'⟩ := sameSide_iff.1 h'
  have ft := fc _ (List.mem_of_getElem? e2); have fs := fb _ (List.mem_of_getElem? e1); have fs' := fb _ (List.mem_of_getElem? e1')
  constructor
  · rintro rfl
    obtain rfl := Option.some.inj (e1.symm.trans e1')
    have k := place_eq fc ac fs e2 e2' e3 e3'
    rw [← k, e2] at e2'
    obtain rfl := Option.some.inj e2'
    obtain rfl := Option.some.inj (e3.symm.trans e3')
    exact Prod.ext k (e4.trans e4'.symm)
  · rintro rfl
    obtain rfl := Option.some.inj (e2.symm.trans e2')
    have R := Spec.sameRelation_holds
    have k := place_eq fb ab ft e1 e1' ((R _ _ _ fs ft fs _ false).1 e3) ((R _ _ _ fs' ft fs' _ false).1 e3')
    rw [← k, e1] at e1'
    obtain rfl := Option.some.inj e1'
    obtain rfl := Option.some.inj (e3.symm.trans e3')
    refine Prod.ext k ?_
    have := e4.symm.trans e4'
    revert this; cases i.2 <;> cases i'.2 <;> cases x <;> simp

/-! ### The search -/

private theorem bind_eq_ok {α β : Type} {m : Res α} {f : α → Res β} {t : β} : (m >>= f) = .ok t ↔ ∃ a, m = .ok a ∧ f a = .ok t := by
  cases m <;> simp [bind, Except.bind]

namespace Brep

private theorem mem_places {α : Type} {p : α → Bool} {l : List α} {k : ℕ} : k ∈ places p l ↔ ∃ x, l[k]? = some x ∧ p x := by
  simp [places, List.mem_zipIdx_iff_getElem?]

private theorem places_eq {α : Type} {p : α → Bool} {l : List α} {k : ℕ} :
    places p l = [k] ↔ ∃ x, l[k]? = some x ∧ p x ∧ ∀ k' x', l[k']? = some x' → p x' → k' = k := by
  have nodup : (places p l).Nodup :=
    (List.Sublist.map _ List.filter_sublist).nodup (by rw [List.zipIdx_map_snd]; exact List.nodup_range')
  constructor
  · intro e
    obtain ⟨x, h, hp⟩ := mem_places.1 (e ▸ List.mem_singleton.2 rfl : k ∈ places p l)
    exact ⟨x, h, hp, fun k' x' h' hp' => List.mem_singleton.1 (e ▸ mem_places.2 ⟨x', h', hp'⟩)⟩
  · rintro ⟨x, h, hp, only⟩
    refine List.perm_singleton.1 ((List.perm_ext_iff_of_nodup nodup (List.nodup_singleton k)).2 fun j => ?_)
    rw [mem_places, List.mem_singleton]
    exact ⟨fun ⟨x', h', hp'⟩ => only _ _ h' hp', by rintro rfl; exact ⟨x, h, hp⟩⟩

private theorem foundAt_iff {α : Type} {same : α → α → Bool} {what : String} {old new : List α} {k j : ℕ} :
    foundAt same what old new k = .ok j ↔ IsOnly same old new k j := by
  have refused {k : Refusal.Kind} {s : String} : (refuse k s : Res ℕ) ≠ .ok j := by simp [refuse, MonadExceptOf.throw]
  unfold foundAt
  constructor
  · intro h
    split at h
    · rename_i x ex
      split at h
      · exact absurd h refused
      · rename_i j' ej
        split at h
        · rename_i y ey
          split_ifs at h with c
          · obtain rfl : j' = j := by simpa [pure, Except.pure] using h
            obtain ⟨y', ey', sy, only⟩ := places_eq.1 ej
            obtain rfl := Option.some.inj (ey.symm.trans ey')
            obtain ⟨x', ex', _, only'⟩ := places_eq.1 (eq_of_beq c)
            exact ⟨x, y, ex, ey, sy, only, only'⟩
        · exact absurd h refused
      · exact absurd h refused
    · exact absurd h refused
  · rintro ⟨x, y, ex, ey, s, only, only'⟩
    simp only [ex, places_eq.2 ⟨y, ey, s, only⟩, ey, places_eq.2 ⟨x, ex, s, only'⟩, BEq.rfl, ite_true]
    rfl

private theorem mapM_iff {α β : Type} {f : α → Res β} : ∀ {l : List α} {m : List β}, l.mapM f = .ok m ↔ List.Forall₂ (f · = .ok ·) l m
  | [], m => by simp [pure, Except.pure, eq_comm]
  | a :: l, m => by
    rw [List.mapM_cons, bind_eq_ok]
    simp only [bind_eq_ok, mapM_iff, List.forall₂_cons_left_iff]
    constructor
    · rintro ⟨b, hb, m', hm, e⟩
      exact ⟨b, m', hb, hm, (Except.ok.inj e).symm⟩
    · rintro ⟨b, m', hb, hm, rfl⟩
      exact ⟨b, hb, m', hm, rfl⟩

private theorem foundAll_iff {α : Type} {same : α → α → Bool} {what : String} {b c : Brep} {old new : List α} {l js : List ℕ} :
    foundAll same what b c old new l = .ok js ↔
      (b.exactness ≠ .approximate ∧ c.exactness ≠ .approximate) ∧ List.Forall₂ (IsOnly same old new) l js := by
  have known : b.comparable c = true ↔ b.exactness ≠ .approximate ∧ c.exactness ≠ .approximate := by
    simp only [comparable]; rcases b.exactness <;> rcases c.exactness <;> decide
  rw [← known]
  unfold foundAll
  rcases h : b.comparable c with _ | _
  · simp [refuse, bind, Except.bind, MonadExceptOf.throw]
  · have e : List.Forall₂ (foundAt same what old new · = .ok ·) l js ↔ List.Forall₂ (IsOnly same old new) l js := by simp only [foundAt_iff]
    exact (mapM_iff.trans e).trans ⟨fun f => ⟨rfl, f⟩, (·.2)⟩

private theorem alike_iff {l m : List ℕ} : alike l m = true ↔ ∀ j, j ∈ m ↔ j ∈ l := by
  simp only [alike, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem]
  exact ⟨fun h j => ⟨h.2 j, h.1 j⟩, fun h => ⟨fun j => (h j).2, fun j => (h j).1⟩⟩

private theorem meaning_ok {α : Type} {picks : List α} {find : α → Res (List ℕ)} {js : List ℕ} {q : α} (h : meaning picks find js = .ok q) :
    q ∈ picks ∧ ∃ js', find q = .ok js' ∧ ∀ j, j ∈ js' ↔ j ∈ js := by
  unfold meaning at h
  split at h
  · rename_i p e
    obtain rfl := Except.ok.inj h
    refine ⟨List.mem_of_find?_eq_some e, ?_⟩
    have := List.find?_some e
    rcases f : find p with _ | js' <;> simp only [f, Except.toOption, Option.any_none, Option.any_some, Bool.false_eq_true] at this
    exact ⟨js', rfl, alike_iff.1 this⟩
  · simp [refuse, MonadExceptOf.throw] at h

private theorem left_iff {again : List ℕ → Res (List ℕ)} {l now : List ℕ} {k j : ℕ} :
    (k, j) ∈ left again l now ↔ k ∈ l ∧ j ∉ now ∧ again [k] = .ok [j] := by
  simp only [left, List.mem_filterMap]
  constructor
  · rintro ⟨a, ha, h⟩
    split at h
    · rename_i j' e
      split_ifs at h with c
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      exact ⟨ha, by simpa using c, e⟩
    · cases h
  · rintro ⟨ha, hj, e⟩
    exact ⟨k, ha, by simp [e, hj]⟩

end Brep

theorem Spec.foundAgain_holds : Spec.foundAgain := fun _ _ _ _ => ⟨Brep.foundAll_iff, Brep.foundAll_iff, Brep.foundAll_iff⟩

theorem Spec.foundLeft_holds : Spec.foundLeft := fun _ _ _ _ _ _ => ⟨Brep.left_iff, Brep.left_iff⟩

theorem Spec.foundPick_holds : Spec.foundPick := by
  intro b c t l
  constructor
  · intro a also n q keeps h
    unfold Brep.facePickAgain at h
    obtain ⟨js, e, h⟩ := bind_eq_ok.1 h
    obtain ⟨mem, js', e', same⟩ := Brep.meaning_ok h
    obtain ⟨a', _, rfl⟩ := List.mem_map.1 mem
    refine ⟨⟨a', _, rfl⟩, js, js', ?_, e', same⟩
    cases keeps <;> exact e
  · intro p q h
    unfold Brep.edgePickAgain at h
    obtain ⟨js, e, h⟩ := bind_eq_ok.1 h
    obtain ⟨picks, ep, h⟩ := bind_eq_ok.1 h
    obtain ⟨mem, js', e', same⟩ := Brep.meaning_ok h
    refine ⟨?_, js, js', e, e', same⟩
    rintro a n rfl
    obtain rfl := Except.ok.inj ep
    obtain ⟨a', _, rfl⟩ := List.mem_map.1 mem
    exact ⟨a', rfl⟩

private theorem sameSide_of_sameFace {b c : Brep} {i j : ℕ × Bool} (h : b.sameFace c i j = true) : b.sameSide c i j = true := by
  simp only [Brep.sameFace, Bool.and_eq_true] at h; exact h.1.1

private theorem sameSide_of_sharesStrip {b c : Brep} {i j : ℕ × Bool} (h : b.sharesStrip c i j = true) : b.sameSide c i j = true := by
  simp only [Brep.sharesStrip, Bool.or_eq_true, Bool.and_eq_true] at h; exact h.elim sameSide_of_sameFace (·.1)

theorem Spec.foundEach_holds : Spec.foundEach := by
  intro b c fb fc ab ac nb nc eb ec l js
  have place {x : ℕ × Bool} {l : List (ℕ × Bool)} (n : l.Nodup) {k k' : ℕ} (e : l[k]? = some x) (e' : l[k']? = some x) : k' = k :=
    ((List.Nodup.getElem?_inj (List.getElem?_eq_some_iff.1 e).1 n).1 (e.trans e'.symm)).symm
  have only {same : ℕ × Bool → ℕ × Bool → Bool} (side : ∀ {x y}, same x y = true → b.sameSide c x y = true) (k j : ℕ) :
      IsOnly same b.faceSides c.faceSides k j ↔ ∃ x y, b.faceSides[k]? = some x ∧ c.faceSides[j]? = some y ∧ same x y := by
    constructor
    · rintro ⟨x, y, ex, ey, s, _⟩; exact ⟨x, y, ex, ey, s⟩
    · rintro ⟨x, y, ex, ey, s⟩
      have u := Spec.sameSideUnique_holds b c fb fc ab ac
      refine ⟨x, y, ex, ey, s, fun j' y' e' s' => ?_, fun k' x' e' s' => ?_⟩
      · rw [← (u _ _ _ _ (side s) (side s')).1 rfl] at e'; exact place nc ey e'
      · rw [← (u _ _ _ _ (side s) (side s')).2 rfl] at e'; exact place nb ex e'
  obtain ⟨h1, h2, _⟩ := Spec.foundAgain_holds b c l js
  constructor
  · rw [h1, funext₂ fun k j => propext (only sameSide_of_sameFace k j)]; exact ⟨(·.2), fun h => ⟨⟨eb, ec⟩, h⟩⟩
  · rw [h2, funext₂ fun k j => propext (only sameSide_of_sharesStrip k j)]; exact ⟨(·.2), fun h => ⟨⟨eb, ec⟩, h⟩⟩

end LeanKernel
