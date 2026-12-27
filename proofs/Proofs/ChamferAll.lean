import Proofs.Specs
import Proofs.Local
import Proofs.Mitre
import Proofs.Primitives
import Proofs.Refusals

/-!
# The mitred chamfer of every edge of a convex solid

Issue #1's first operation from end to end: `chamferAll s d false`, every edge of a convex solid of flat faces cut
back by `d` along both faces, the corners left as the cuts meet.

* `chamferAll_ok`: what it gives is `s` cut by one half-space for each edge `PlaneEdges.edges` finds.
* `body_bevelOf`: that half-space in real numbers, which `Mitre.bevel_plane` shows is the spec's `mitre`
  (`bevel_eq_mitre`), whatever the scale of the faces' equations (`mitre_smul`) or their order (`mitre_swap`).
* `chamferAll_of_edges`: so where the edges are right (`EdgesRight`), the result is `Spec.chamferAll`'s set.

`EdgesRight.lean` shows the edges `PlaneEdges.edges` finds are right, and so proves `Spec.chamferAll`.
-/

namespace LeanKernel

open Solid Matrix Spec

/-! ### The kernel's vectors as Mathlib's -/

theorem pt_eq (a : P3) : pt a = ![a.real.x, a.real.y, a.real.z] := rfl

theorem pt_add (a b : P3) : pt (a + b) = pt a + pt b := by
  rw [pt_eq, pt_eq, pt_eq, real_add]; ext k; fin_cases k <;> rfl

theorem pt_sub (a b : P3) : pt (a - b) = pt a - pt b := by
  rw [pt_eq, pt_eq, pt_eq, real_sub3]; ext k; fin_cases k <;> rfl

theorem pt_neg (a : P3) : pt (-a) = -pt a := by
  rw [pt_eq, pt_eq, real_neg3]; ext k; fin_cases k <;> rfl

theorem pt_smul {a : P3} {c : Surd} (hc : c.Fit) (ha : a.Fit) : pt (a.smul c) = c.val • pt a := by
  rw [pt_eq, pt_eq, real_smul hc ha]; ext k; fin_cases k <;> rfl

theorem pt_cross {a b : P3} (ha : a.Fit) (hb : b.Fit) : pt (a.cross b) = pt a ⨯₃ pt b := by
  rw [pt_eq, pt_eq, pt_eq, real_cross ha hb, cross_apply]; ext k; fin_cases k <;> rfl

theorem val_dot {a b : P3} (ha : a.Fit) (hb : b.Fit) : (a.dot b).val = pt a ⬝ᵥ pt b := by
  rw [real_dot ha hb, pt_eq, pt_eq, vec3_dotProduct]; rfl

theorem sign_pos {x : Surd} (h : x.Fit) : x.sign > 0 ↔ 0 < x.val := by
  rw [Surd.sign_spec h]
  rcases lt_trichotomy x.val 0 with n | z | q
  · simp [_root_.sign_neg n, not_lt.2 n.le]
  · simp [z]
  · simp [_root_.sign_pos q, q]

/-- A half-space is the points on the inner side of its plane. -/
theorem body_halfSpace (n : P3) (c : Surd) : (halfSpace n c).body = {x | pt n ⬝ᵥ x ≤ c.val} := by
  ext x
  simp only [halfSpace, Solid.body, List.mem_singleton, forall_eq, Bool.false_eq_true, ↓reduceIte,
    sideAt_plane_nonpos, Set.mem_ofPred_eq, pt_eq, vec3_dotProduct]
  rfl

/-- A fold of intersections is the points of all of them. -/
theorem body_foldl_inter (l : List Solid) (s : Solid) :
    (l.foldl (· ∩ ·) s).body = s.body ∩ {x | ∀ a ∈ l, x ∈ a.body} := by
  induction l generalizing s with
  | nil => simp
  | cons a l ih =>
    rw [List.foldl_cons, ih]
    show (s.body ∩ a.body) ∩ _ = _
    ext x; simp [and_assoc]


/-- The half-space `chamferAll` cuts an edge by: the plane through the lines at distance `d` into its two faces, on the
side of a point further in. -/
def bevelOf (d : Surd) : P3 × P3 × P3 × P3 → Solid := fun (p, q, i, j) =>
  let cut := fun (p q r inside : P3) =>
    let n := (q - p).cross (r - p)
    let n := if (n.dot (inside - p)).sign > 0 then -n else n
    halfSpace n (n.dot p)
  cut (p + i.smul d) (q + i.smul d) (p + j.smul d) (p + (i + j).smul (2 * d))

/-- The bevel of an edge, in real numbers: the side of the plane through the setback points `A = p + d i` and
`p + d j`, along the edge, on which the point `p + 2d (i + j)` lies. -/
theorem body_bevelOf {p q i j : P3} {d : Surd} (hp : p.Fit) (hq : q.Fit) (hi : i.Fit) (hj : j.Fit) (hd : d.Fit) :
    let A := pt p + d.val • pt i
    let N₀ := (pt q - pt p) ⨯₃ (pt p + d.val • pt j - A)
    let N := if 0 < N₀ ⬝ᵥ (pt p + (2 * d.val) • (pt i + pt j) - A) then -N₀ else N₀
    (bevelOf d (p, q, i, j)).body = {x | N ⬝ᵥ x ≤ N ⬝ᵥ A} := by
  intro A N₀ N
  have two : (2 : Surd).Fit := Surd.fit_ofRat _
  have tv : (2 : Surd).val = 2 := by show (Surd.ofRat _).val = _; rw [Surd.val_ofRat]; norm_num
  have h2d : (2 * d).Fit := (Surd.mul_fit two hd).1
  have v2d : (2 * d).val = 2 * d.val := by rw [Surd.val_mul two.real hd.real, tv]
  have fA : (p + i.smul d).Fit := fit_add3 hp (fit_smul hd hi)
  have fB : (p + j.smul d).Fit := fit_add3 hp (fit_smul hd hj)
  have fQ : (q + i.smul d).Fit := fit_add3 hq (fit_smul hd hi)
  have fI : (p + (i + j).smul (2 * d)).Fit := fit_add3 hp (fit_smul h2d (fit_add3 hi hj))
  have fn : ((q + i.smul d - (p + i.smul d)).cross (p + j.smul d - (p + i.smul d))).Fit :=
    fit_cross (fit_sub3 fQ fA) (fit_sub3 fB fA)
  have pA : pt (p + i.smul d) = A := by rw [pt_add, pt_smul hd hi]
  have pn : pt ((q + i.smul d - (p + i.smul d)).cross (p + j.smul d - (p + i.smul d))) = N₀ := by
    rw [pt_cross (fit_sub3 fQ fA) (fit_sub3 fB fA), pt_sub, pt_sub, pA, pt_add, pt_add, pt_smul hd hi, pt_smul hd hj]
    simp only [N₀, A]; congr 1; abel_nf
  have pI : pt (p + (i + j).smul (2 * d) - (p + i.smul d)) = pt p + (2 * d.val) • (pt i + pt j) - A := by
    rw [pt_sub, pA, pt_add, pt_smul h2d (fit_add3 hi hj), pt_add, v2d]
  unfold bevelOf
  dsimp only
  rw [body_halfSpace]
  have c := sign_pos (fit_dot fn (fit_sub3 fI fA))
  rw [val_dot fn (fit_sub3 fI fA), pn, pI] at c
  by_cases hr : 0 < N₀ ⬝ᵥ (pt p + (2 * d.val) • (pt i + pt j) - A)
  · rw [ite_eq_left (c.2 hr), val_dot (fit_neg3 fn) fA, pt_neg, pn, pA]
    simp only [N, ite_eq_left hr]
  · rw [ite_eq_right (fun h => hr (c.1 h)), val_dot fn fA, pn, pA]
    simp only [N, ite_eq_right hr]

/-- Names of single surfaces change no point. -/
theorem body_withSides (s : Solid) (l : List (Surf × List String)) : (s.withSides l).body = s.body := by
  unfold Solid.withSides; split <;> rfl

/-- What `chamferAll s d false` gives is `s` cut by the bevel of each straight edge of its B-rep, with names `l` of its
surfaces. -/
theorem chamferAll_ok {s t : Solid} {d : Surd} (h : Solid.chamferAll s d false = .ok t) :
    ∃ es l, PlaneEdges.edges s = .ok es ∧ t = ((es.map (bevelOf d)).foldl (· ∩ ·) s).withSides l := by
  unfold Solid.chamferAll at h
  replace h := Res.during_eq_ok.1 h
  simp only [bind, Except.bind] at h
  split at h
  · cases h
  split at h
  · cases h
  rename_i es hes
  simp only [Bool.not_false, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at h
  exact ⟨es, _, hes, h.symm⟩

/-! ### The mitre, whatever the faces' equations -/

theorem dot_eq (x y : R3) : dot x y = x ⬝ᵥ y := rfl

/-- The mitre does not depend on which face is first. -/
theorem mitre_swap (n₁ n₂ : R3) (d₁ d₂ e : ℝ) : mitre n₂ n₁ d₂ d₁ e = mitre n₁ n₂ d₁ d₂ e := by
  ext x
  simp only [mitre, dot_eq, Set.mem_ofPred_eq, dotProduct_comm n₂ n₁, mul_comm (Real.sqrt (n₂ ⬝ᵥ n₂)), add_comm]

/-- The mitre does not depend on the scale of the faces' equations. -/
theorem mitre_smul (n₁ n₂ : R3) (d₁ d₂ e a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    mitre (a • n₁) (b • n₂) (a * d₁) (b * d₂) e = mitre n₁ n₂ d₁ d₂ e := by
  have r : ∀ (c : ℝ) (n : R3), 0 < c → Real.sqrt (c * (c * (n ⬝ᵥ n))) = c * Real.sqrt (n ⬝ᵥ n) := fun c n hc => by
    rw [← mul_assoc, Real.sqrt_mul (mul_self_nonneg c), Real.sqrt_mul_self hc.le]
  have i : ∀ (c A y : ℝ), 0 < c → (c * A)⁻¹ * (c * y) = A⁻¹ * y := fun c A y hc => by
    rw [mul_inv, mul_comm c⁻¹, mul_assoc, ← mul_assoc c⁻¹, inv_mul_cancel₀ hc.ne', one_mul]
  ext x
  simp only [mitre, dot_eq, Set.mem_ofPred_eq, smul_dotProduct, dotProduct_smul, smul_eq_mul, add_dotProduct]
  rw [r a n₁ ha, r b n₂ hb, i a _ _ ha, i b _ _ hb, mul_div_mul_left _ _ ha.ne', mul_div_mul_left _ _ hb.ne',
    show b * (a * (n₁ ⬝ᵥ n₂)) / (a * Real.sqrt (n₁ ⬝ᵥ n₁) * (b * Real.sqrt (n₂ ⬝ᵥ n₂))) =
      (a * b) * (n₁ ⬝ᵥ n₂) / ((a * b) * (Real.sqrt (n₁ ⬝ᵥ n₁) * Real.sqrt (n₂ ⬝ᵥ n₂))) by ring_nf,
    mul_div_mul_left _ _ (mul_pos ha hb).ne']

/-! ### The edges the chamfer is given -/

/-- The kernel's edge `(p, q, i, j)` is the convex edge of `s` from `p` to `q` between `n₁ · x ≤ d₁` and
`n₂ · x ≤ d₂`, and `i` and `j` are the unit directions into the two faces, square to the edge. -/
def Listed (s : Solid) (E : P3 × P3 × P3 × P3) (n₁ n₂ : R3) (d₁ d₂ : ℝ) : Prop :=
  Spec.Edge s (pt E.1) (pt E.2.1) n₁ n₂ d₁ d₂ true ∧
  pt E.2.2.1 ⬝ᵥ pt E.2.2.1 = 1 ∧ pt E.2.2.1 ⬝ᵥ n₁ = 0 ∧ pt E.2.2.1 ⬝ᵥ (pt E.2.1 - pt E.1) = 0 ∧ pt E.2.2.1 ⬝ᵥ n₂ < 0 ∧
  pt E.2.2.2 ⬝ᵥ pt E.2.2.2 = 1 ∧ pt E.2.2.2 ⬝ᵥ n₂ = 0 ∧ pt E.2.2.2 ⬝ᵥ (pt E.2.1 - pt E.1) = 0 ∧ pt E.2.2.2 ⬝ᵥ n₁ < 0

/-- The edges are right for `s`: each is a convex edge of `s`, as `Listed` says, and every convex edge of `s` has
one on the same two faces. -/
def EdgesRight (s : Solid) (es : List (P3 × P3 × P3 × P3)) : Prop :=
  (∀ E ∈ es, E.1.Fit ∧ E.2.1.Fit ∧ E.2.2.1.Fit ∧ E.2.2.2.Fit ∧ ∃ n₁ n₂ d₁ d₂, Listed s E n₁ n₂ d₁ d₂) ∧
  ∀ p q n₁ n₂ d₁ d₂, Spec.Edge s p q n₁ n₂ d₁ d₂ true → ∃ E ∈ es, ∃ a b : ℝ, 0 < a ∧ 0 < b ∧
    (Listed s E (a • n₁) (b • n₂) (a * d₁) (b * d₂) ∨ Listed s E (b • n₂) (a • n₁) (b * d₂) (a * d₁))

/-- The bevel of a listed edge is the mitre of its two faces. -/
theorem bevel_eq_mitre {s : Solid} {p q i j : P3} {d : Surd} {n₁ n₂ : R3} {d₁ d₂ : ℝ} (hp : p.Fit) (hq : q.Fit)
    (hi : i.Fit) (hj : j.Fit) (hd : d.Fit) (d0 : 0 < d.val) (hL : Listed s (p, q, i, j) n₁ n₂ d₁ d₂) :
    (bevelOf d (p, q, i, j)).body = mitre n₁ n₂ d₁ d₂ d.val := by
  obtain ⟨⟨pq, cr, h1p, h2p, h1q, h2q, -⟩, ii, i1, ie, i2, jj, j2, je, j1⟩ := hL
  dsimp only at pq h1p h2p h1q h2q ii i1 ie i2 jj j2 je j1
  rw [dot_eq] at h1p h2p h1q h2q
  have cr' : n₁ ⨯₃ n₂ ≠ 0 := by rw [cross_apply]; exact cr
  have n1 : n₁ ≠ 0 := fun h => cr' (by rw [h, map_zero, LinearMap.zero_apply])
  have n2 : n₂ ≠ 0 := fun h => cr' (by rw [h, map_zero])
  have a1 := Real.sqrt_pos.2 (dot_self_pos n1)
  have a2 := Real.sqrt_pos.2 (dot_self_pos n2)
  have s1 := Real.mul_self_sqrt (dot_self_pos n1).le
  have s2 := Real.mul_self_sqrt (dot_self_pos n2).le
  set A₁ := Real.sqrt (n₁ ⬝ᵥ n₁)
  set A₂ := Real.sqrt (n₂ ⬝ᵥ n₂)
  have u1 : (A₁⁻¹ • n₁) ⬝ᵥ (A₁⁻¹ • n₁) = 1 := by
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← s1]; field_simp
  have u2 : (A₂⁻¹ • n₂) ⬝ᵥ (A₂⁻¹ • n₂) = 1 := by
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← s2]; field_simp
  have k0 : (A₁⁻¹ • n₁) ⨯₃ (A₂⁻¹ • n₂) ≠ 0 := by
    rw [map_smul, map_smul, LinearMap.smul_apply]
    exact smul_ne_zero (inv_ne_zero a2.ne') (smul_ne_zero (inv_ne_zero a1.ne') cr')
  have e0 : pt q - pt p ≠ 0 := sub_ne_zero.2 (Ne.symm pq)
  have e₁ : (pt q - pt p) ⬝ᵥ (A₁⁻¹ • n₁) = 0 := by
    rw [dotProduct_smul, sub_dotProduct, dotProduct_comm (pt q), dotProduct_comm (pt p), h1p, h1q, sub_self,
      smul_zero]
  have e₂ : (pt q - pt p) ⬝ᵥ (A₂⁻¹ • n₂) = 0 := by
    rw [dotProduct_smul, sub_dotProduct, dotProduct_comm (pt q), dotProduct_comm (pt p), h2p, h2q, sub_self,
      smul_zero]
  have hi₁ : pt i ⬝ᵥ (A₁⁻¹ • n₁) = 0 := by rw [dotProduct_smul, i1, smul_zero]
  have hi₂ : pt i ⬝ᵥ (A₂⁻¹ • n₂) < 0 := by
    rw [dotProduct_smul, smul_eq_mul]; exact mul_neg_of_pos_of_neg (inv_pos.2 a2) i2
  have hj₂ : pt j ⬝ᵥ (A₂⁻¹ • n₂) = 0 := by rw [dotProduct_smul, j2, smul_zero]
  have hj₁ : pt j ⬝ᵥ (A₁⁻¹ • n₁) < 0 := by
    rw [dotProduct_smul, smul_eq_mul]; exact mul_neg_of_pos_of_neg (inv_pos.2 a1) j1
  have P1 : (A₁⁻¹ • n₁) ⬝ᵥ pt p = d₁ / A₁ := by rw [smul_dotProduct, h1p, smul_eq_mul, inv_mul_eq_div]
  have P2 : (A₂⁻¹ • n₂) ⬝ᵥ pt p = d₂ / A₂ := by rw [smul_dotProduct, h2p, smul_eq_mul, inv_mul_eq_div]
  have C : (A₁⁻¹ • n₁) ⬝ᵥ (A₂⁻¹ • n₂) = n₁ ⬝ᵥ n₂ / (A₁ * A₂) := by
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]; field_simp
  rw [body_bevelOf hp hq hi hj hd]
  ext x
  have key := Mitre.bevel_plane u1 u2 k0 e0 e₁ e₂ ii hi₁ ie hi₂ jj hj₂ je hj₁ d0 x (p := pt p)
  rw [P1, P2, C] at key
  exact key

/-- **`chamferAll`, given the edges.** Where `PlaneEdges.edges` gives the edges of `s` rightly,
`chamferAll s d false` is `s` within the mitre of every convex edge: `Spec.chamferAll` for that solid. -/
theorem chamferAll_of_edges {s t : Solid} {d : Surd} (hd : d.Fit) (d0 : 0 < d.val)
    (h : Solid.chamferAll s d false = .ok t)
    (hE : ∀ es, PlaneEdges.edges s = .ok es → EdgesRight s es) :
    t.body = s.body ∩ {x | ∀ p q n₁ n₂ d₁ d₂, Spec.Edge s p q n₁ n₂ d₁ d₂ true → x ∈ mitre n₁ n₂ d₁ d₂ d.val} := by
  obtain ⟨es, l, hes, rfl⟩ := chamferAll_ok h
  obtain ⟨H1, H2⟩ := hE es hes
  rw [body_withSides, body_foldl_inter]
  ext x
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, List.mem_map, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂]
  constructor
  · rintro ⟨hs, hall⟩
    refine ⟨hs, fun p q n₁ n₂ d₁ d₂ he => ?_⟩
    obtain ⟨⟨p', q', i, j⟩, hE, a, c, ha, hc, hL | hL⟩ := H2 _ _ _ _ _ _ he
    · obtain ⟨f1, f2, f3, f4, -⟩ := H1 _ hE
      have := hall _ hE
      rwa [bevel_eq_mitre f1 f2 f3 f4 hd d0 hL, mitre_smul _ _ _ _ _ _ _ ha hc] at this
    · obtain ⟨f1, f2, f3, f4, -⟩ := H1 _ hE
      have := hall _ hE
      rwa [bevel_eq_mitre f1 f2 f3 f4 hd d0 hL, mitre_swap, mitre_smul _ _ _ _ _ _ _ ha hc] at this
  · rintro ⟨hs, hall⟩
    refine ⟨hs, fun ⟨p, q, i, j⟩ hE => ?_⟩
    obtain ⟨f1, f2, f3, f4, n₁, n₂, d₁, d₂, hL⟩ := H1 _ hE
    rw [bevel_eq_mitre f1 f2 f3 f4 hd d0 hL]
    exact hall _ _ _ _ _ _ hL.1

end LeanKernel
