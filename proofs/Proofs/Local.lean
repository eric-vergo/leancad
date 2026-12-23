import Mathlib.Algebra.Order.Star.Real
import Proofs.Specs
import Proofs.Sectors

/-!
# A solid of planes near a point

* `Solid.verdict`: a recipe's verdict on a point from the side each of its surfaces puts the point on; `body_verdict`.
* `flat_body`: for a recipe of planes, the side is the sign of `n · x - d`.
* `near_signs`: near a point, a plane not through it keeps its side.
* `edge_view`: seen along a line, a plane through the line is a line of the view: the point view of descriptive
  geometry, where `n · v` is the dot product of the plane's view with the view of `v`.
-/

namespace LeanKernel

open Spec Filter Topology Matrix

/-- A recipe's verdict on a point from the side of the point that each surface gives. -/
def Solid.verdict : Solid → (Surf → SignType) → Prop
  | .prim sides _, σ => ∀ s ∈ sides, if s.2 then ¬σ s.1 ≤ 0 else σ s.1 ≤ 0
  | .union a b, σ => a.verdict σ ∨ b.verdict σ
  | .inter a b, σ => a.verdict σ ∧ b.verdict σ
  | .diff a b, σ => a.verdict σ ∧ ¬b.verdict σ
  | .refused _, _ => False
  | .note _ s, σ => s.verdict σ

theorem body_verdict (s : Solid) (x : R3) : x ∈ s.body ↔ s.verdict fun f => f.sideAt (V3.at_ x) := by
  induction s with
  | prim => rfl
  | union a b iha ihb => exact or_congr iha ihb
  | inter a b iha ihb => exact and_congr iha ihb
  | diff a b iha ihb => exact and_congr iha (not_congr ihb)
  | refused => exact Iff.rfl
  | note n s ih => exact ih

theorem verdict_congr {s : Solid} {σ τ : Surf → SignType} (h : ∀ f ∈ s.surfsOf, σ f = τ f) :
    s.verdict σ ↔ s.verdict τ := by
  induction s with
  | prim sides _ =>
    simp only [Solid.verdict]
    refine forall₂_congr fun p hp => ?_
    rw [h p.1 (by simp only [Solid.surfsOf]; exact List.mem_map_of_mem hp)]
  | union a b iha ihb =>
    simp only [Solid.surfsOf, List.mem_append] at h
    exact or_congr (iha fun f hf => h f (.inl hf)) (ihb fun f hf => h f (.inr hf))
  | inter a b iha ihb =>
    simp only [Solid.surfsOf, List.mem_append] at h
    exact and_congr (iha fun f hf => h f (.inl hf)) (ihb fun f hf => h f (.inr hf))
  | diff a b iha ihb =>
    simp only [Solid.surfsOf, List.mem_append] at h
    exact and_congr (iha fun f hf => h f (.inl hf)) (not_congr (ihb fun f hf => h f (.inr hf)))
  | refused => exact Iff.rfl
  | note n s ih => exact ih h

/-- The affine function of a plane, `n · x - d`, which is zero on it and negative inside; zero for other surfaces. -/
noncomputable def lin : Surf → R3 → ℝ
  | .plane n d, x => dot (pt n) x - d.val
  | _, _ => 0

/-- A recipe made only of planes. -/
def Solid.Flat (s : Solid) : Prop := ∀ f ∈ s.surfsOf, ∃ n d, f = .plane n d

theorem flat_body {s : Solid} (hs : s.Flat) (x : R3) : x ∈ s.body ↔ s.verdict fun f => SignType.sign (lin f x) := by
  rw [body_verdict]
  refine verdict_congr fun f hf => ?_
  obtain ⟨n, d, rfl⟩ := hs f hf
  show SignType.sign ((V3.of n : V3 ℝ).dot (V3.at_ x) - d.val) = _
  simp only [lin, dot, Fin.sum_univ_three, V3.dot, V3.of, V3.at_, pt, Arith.of, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]

theorem continuous_lin (f : Surf) : Continuous (lin f) := by
  cases f <;> first | exact continuous_const |
    (show Continuous fun x => dot _ x - _; simp only [dot, Fin.sum_univ_three]; fun_prop)

theorem eventually_sign {X : Type*} [TopologicalSpace X] {g : X → ℝ} {x₀ : X} (hg : ContinuousAt g x₀)
    (h : g x₀ ≠ 0) : ∀ᶠ x in 𝓝 x₀, SignType.sign (g x) = SignType.sign (g x₀) := by
  rcases lt_or_gt_of_ne h with h | h
  · filter_upwards [hg.eventually_lt continuousAt_const h] with x hx
    rw [_root_.sign_neg hx, _root_.sign_neg h]
  · filter_upwards [continuousAt_const.eventually_lt hg h] with x hx
    rw [_root_.sign_pos hx, _root_.sign_pos h]

/-- Near a point, every plane not through it keeps the side it puts the point on. -/
theorem near_signs (fs : List Surf) (m : R3) :
    ∀ᶠ x in 𝓝 m, ∀ f ∈ fs, lin f m ≠ 0 → SignType.sign (lin f x) = SignType.sign (lin f m) := by
  refine (List.finite_toSet fs).eventually_all.2 fun f _ => ?_
  by_cases h : lin f m = 0
  · exact Eventually.of_forall fun _ h' => absurd h h'
  filter_upwards [eventually_sign (continuous_lin f).continuousAt h] with x hx _ using hx

/-- The point view of a line of direction `e`: a vector `n` square to `e` meets `v` as its view `(n · u, n · u')`
meets the view `(|e|² (u · v), u' · v)` of `v`, where `u` is square to `e` and `u' = e × u`, scaled by
`|e|² |u|²`. -/
theorem edge_view {n u e : R3} (v : R3) (hn : dot n e = 0) (hu : dot u e = 0) :
    dot e e * dot u u * dot n v =
      dot n u * (dot e e * dot u v) + dot n (cross e u) * dot (cross e u) v := by
  linear_combination (norm := skip)
    (dot u u * dot v e) * hn + (dot e u * dot n v - dot v u * dot n e - dot v e * dot n u) * hu
  simp only [dot, cross, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  ring

/-! ### The check of an edge -/

/-- The normal of a plane; zero for other surfaces. -/
noncomputable def normalOf : Surf → R3
  | .plane n _ => pt n
  | _ => 0

/-- The view along `e` of a normal, in the frame of `u` and `e × u`. -/
noncomputable def view (u e n : R3) : ℝ × ℝ := (dot n u, dot n (cross e u))

/-- The view along `e` of a displacement, scaled so that it meets the views of normals as the normals meet it. -/
noncomputable def viewOf (u e v : R3) : ℝ × ℝ := (dot e e * dot u v, dot (cross e u) v)

/-- On the line from `p` to `q`, the side each surface gives a point that the view `w` shows: for a plane through the
line, the side of `w` from its view, and for any other, the side it gives the whole open segment. -/
noncomputable def sideOn (p q u : R3) (w : ℝ × ℝ) (f : Surf) : SignType :=
  if lin f p = 0 ∧ lin f q = 0 then SignType.sign (Sectors.dt (view u (q - p) (normalOf f)) w)
  else SignType.sign (lin f p + lin f q)

/-- The wedge in the view. -/
def wedgeView (a₁ a₂ : ℝ × ℝ) (convex : Bool) (w : ℝ × ℝ) : Prop :=
  if convex then Sectors.dt a₁ w ≤ 0 ∧ Sectors.dt a₂ w ≤ 0 else Sectors.dt a₁ w ≤ 0 ∨ Sectors.dt a₂ w ≤ 0

/-- `ls` holds the lines of the view: the two planes of the wedge and every plane of the recipe through the line. -/
def ViewLines (s : Solid) (p q n₁ n₂ : R3) (ls : List (ℝ × ℝ)) : Prop :=
  view n₁ (q - p) n₁ ∈ ls ∧ view n₁ (q - p) n₂ ∈ ls ∧
  ∀ f ∈ s.surfsOf, lin f p = 0 → lin f q = 0 → view n₁ (q - p) (normalOf f) ∈ ls

/-- The facts about the line from `p` to `q` alone: the recipe is of planes, the two planes hold the segment, and no
other plane crosses its inside, so that its values at the ends are not of opposite signs. -/
def OnLine (s : Solid) (p q n₁ n₂ : R3) (d₁ d₂ : ℝ) : Prop :=
  s.Flat ∧ p ≠ q ∧ cross n₁ n₂ ≠ 0 ∧ dot n₁ p = d₁ ∧ dot n₂ p = d₂ ∧ dot n₁ q = d₁ ∧ dot n₂ q = d₂ ∧
  ∀ f ∈ s.surfsOf, ¬(lin f p = 0 ∧ lin f q = 0) → 0 ≤ lin f p * lin f q

/-- What decides that the segment from `p` to `q` is an edge of `s` between the two planes, from finitely many exact
facts: the facts on the line, and the recipe is the wedge at every sample of the view along it, for lines `ls` of the
view. -/
def EdgeCheck (s : Solid) (p q n₁ n₂ : R3) (d₁ d₂ : ℝ) (convex : Bool) (ls : List (ℝ × ℝ)) : Prop :=
  OnLine s p q n₁ n₂ d₁ d₂ ∧ ViewLines s p q n₁ n₂ ls ∧ ∀ w ∈ Sectors.samples ls,
    (s.verdict (sideOn p q n₁ w) ↔ wedgeView (view n₁ (q - p) n₁) (view n₁ (q - p) n₂) convex w)

theorem lin_mix (f : Surf) {a b : ℝ} (ab : a + b = 1) (p q : R3) :
    lin f (a • p + b • q) = a * lin f p + b * lin f q := by
  cases f
  case plane n d =>
    simp only [lin, dot, Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination d.val * ab
  all_goals simp [lin]

theorem lin_at {f : Surf} {m : R3} (h : lin f m = 0) (x : R3) : lin f x = dot (normalOf f) (x - m) := by
  cases f
  case plane n d =>
    simp only [lin, normalOf, dot, Fin.sum_univ_three, Pi.sub_apply] at h ⊢
    linear_combination h
  all_goals simp [lin, normalOf, dot]

theorem dot_self_pos {n : R3} (h : n ≠ 0) : 0 < n ⬝ᵥ n :=
  lt_of_le_of_ne (dotProduct_self_star_nonneg n) (Ne.symm fun e => h (dotProduct_self_eq_zero.1 e))

theorem view_sign {n u e : R3} (v : R3) (hn : dot n e = 0) (hu : dot u e = 0) (e0 : e ≠ 0) (u0 : u ≠ 0) :
    SignType.sign (dot n v) = SignType.sign (Sectors.dt (view u e n) (viewOf u e v)) := by
  have k := edge_view v hn hu
  have k0 : 0 < dot e e * dot u u := mul_pos (dot_self_pos e0) (dot_self_pos u0)
  have : Sectors.dt (view u e n) (viewOf u e v) =
      dot n u * (dot e e * dot u v) + dot n (cross e u) * dot (cross e u) v := rfl
  rw [this, ← k, sign_mul, _root_.sign_pos k0, one_mul]

theorem sign_le_zero {x : ℝ} : SignType.sign x ≤ 0 ↔ x ≤ 0 := sign_nonpos_iff

theorem ne_of_cross {n₁ n₂ : R3} (cr : cross n₁ n₂ ≠ 0) : n₁ ≠ 0 := by
  rintro rfl; apply cr; ext i; fin_cases i <;> simp [cross]

theorem perp_of_on {n p q : R3} {d : ℝ} (hp : dot n p = d) (hq : dot n q = d) : dot n (q - p) = 0 := by
  simp only [dot, Fin.sum_univ_three, Pi.sub_apply] at hp hq ⊢; linarith

theorem on_mix {n p q : R3} {d a b : ℝ} (hp : dot n p = d) (hq : dot n q = d) (ab : a + b = 1) :
    dot n (a • p + b • q) = d := by
  simp only [dot, Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hp hq ⊢
  linear_combination a * hp + b * hq + d * ab

/-- The side each surface gives the points near `m` that the view `w` along `e` shows. -/
noncomputable def sideM (m e u : R3) (w : ℝ × ℝ) (f : Surf) : SignType :=
  if lin f m = 0 then SignType.sign (Sectors.dt (view u e (normalOf f)) w) else SignType.sign (lin f m)

theorem near_dist {x m : R3} {ε : ℝ} (ε0 : 0 < ε) (h : dist2 x m < ε ^ 2) : dist x m < ε := by
  rw [dist_pi_lt_iff ε0]
  intro i
  rw [Real.dist_eq]
  refine abs_lt_of_sq_lt_sq ?_ ε0.le
  have : (x i - m i) ^ 2 ≤ dist2 x m := by
    simp only [dist2]
    exact Finset.single_le_sum (f := fun j => (x j - m j) ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  linarith

/-- Near a point `m` where every plane through it holds the line along `e`, a solid of planes is the recipe of the
view of `x - m` along `e`. -/
theorem local_view {s : Solid} (flat : s.Flat) {m e u : R3} (e0 : e ≠ 0) (u0 : u ≠ 0) (ue : dot u e = 0)
    (along : ∀ f ∈ s.surfsOf, lin f m = 0 → dot (normalOf f) e = 0) :
    ∃ ε > 0, ∀ x, dist2 x m < ε ^ 2 → (x ∈ s.body ↔ s.verdict (sideM m e u (viewOf u e (x - m)))) := by
  obtain ⟨ε, ε0, hε⟩ := Metric.eventually_nhds_iff.1 (near_signs s.surfsOf m)
  refine ⟨ε, ε0, fun x hx => ?_⟩
  have hx' := hε (near_dist ε0 hx)
  rw [flat_body flat]
  refine verdict_congr fun f hf => ?_
  unfold sideM
  split_ifs with t
  · rw [lin_at t]
    exact view_sign _ (along f hf t) ue e0 u0
  · exact hx' f hf t

/-- Inside a segment that no other plane crosses, the planes through a point are those holding the segment, and the
others give it the side they give the segment. -/
theorem inside {s : Solid} {p q n₁ n₂ : R3} {d₁ d₂ : ℝ} (h : OnLine s p q n₁ n₂ d₁ d₂) {m : R3}
    (hm : m ∈ openSegment ℝ p q) :
    (∀ f ∈ s.surfsOf, lin f m = 0 → dot (normalOf f) (q - p) = 0) ∧
      ∀ f ∈ s.surfsOf, ∀ w, sideM m (q - p) n₁ w f = sideOn p q n₁ w f := by
  obtain ⟨-, -, -, -, -, -, -, cross0⟩ := h
  obtain ⟨a, b, a0, b0, ab, rfl⟩ := hm
  have offLine : ∀ f ∈ s.surfsOf, ¬(lin f p = 0 ∧ lin f q = 0) →
      lin f (a • p + b • q) ≠ 0 ∧ SignType.sign (lin f (a • p + b • q)) = SignType.sign (lin f p + lin f q) := by
    intro f hf nt
    have c := cross0 f hf nt
    rw [lin_mix f ab]
    refine ⟨fun z => nt ?_, Sectors.sign_mix (A := lin f p) (B := lin f q) a0 b0
      (fun ⟨x, y⟩ => by nlinarith) (fun ⟨x, y⟩ => by nlinarith)⟩
    have sq : (a * lin f p) * (a * lin f p) = -(a * b) * (lin f p * lin f q) := by
      linear_combination (a * lin f p) * z
    have ap : a * lin f p = 0 :=
      mul_self_eq_zero.1 (le_antisymm (by rw [sq]; nlinarith [mul_pos a0 b0]) (mul_self_nonneg _))
    have P := (mul_eq_zero.1 ap).resolve_left a0.ne'
    refine ⟨P, (mul_eq_zero.1 (show b * lin f q = 0 by linarith)).resolve_left b0.ne'⟩
  have thru : ∀ f ∈ s.surfsOf, lin f (a • p + b • q) = 0 → lin f p = 0 ∧ lin f q = 0 := fun f hf z =>
    by_contra fun nt => (offLine f hf nt).1 z
  refine ⟨fun f hf z => (lin_at (thru f hf z).1 q).symm.trans (thru f hf z).2, fun f hf w => ?_⟩
  unfold sideM sideOn
  by_cases z : lin f (a • p + b • q) = 0
  · rw [ite_eq_left z, ite_eq_left (thru f hf z)]
  · have nt : ¬(lin f p = 0 ∧ lin f q = 0) := fun t => z (by rw [lin_mix f ab, t.1, t.2]; ring)
    rw [ite_eq_right z, ite_eq_right nt, (offLine f hf nt).2]

/-- The wedge is the wedge of the view of `x - m`, for `m` on both planes. -/
theorem wedge_view {p q n₁ n₂ m : R3} {d₁ d₂ : ℝ} {convex : Bool} (pq : p ≠ q) (cr : cross n₁ n₂ ≠ 0)
    (h1p : dot n₁ p = d₁) (h2p : dot n₂ p = d₂) (h1q : dot n₁ q = d₁) (h2q : dot n₂ q = d₂)
    (m1 : dot n₁ m = d₁) (m2 : dot n₂ m = d₂) (x : R3) :
    x ∈ wedge n₁ n₂ d₁ d₂ convex ↔
      wedgeView (view n₁ (q - p) n₁) (view n₁ (q - p) n₂) convex (viewOf n₁ (q - p) (x - m)) := by
  have e0 : q - p ≠ 0 := sub_ne_zero.2 (Ne.symm pq)
  have u0 := ne_of_cross cr
  have u1 := perp_of_on h1p h1q
  have sub : ∀ {n : R3} {d : ℝ}, dot n m = d → dot n (x - m) = dot n x - d := fun hm => by
    rw [← hm]; simp only [dot, Fin.sum_univ_three, Pi.sub_apply]; ring
  have k₁ : dot n₁ x ≤ d₁ ↔ Sectors.dt (view n₁ (q - p) n₁) (viewOf n₁ (q - p) (x - m)) ≤ 0 := by
    rw [← sign_le_zero, ← view_sign _ u1 u1 e0 u0, sign_le_zero, sub m1, sub_nonpos]
  have k₂ : dot n₂ x ≤ d₂ ↔ Sectors.dt (view n₁ (q - p) n₂) (viewOf n₁ (q - p) (x - m)) ≤ 0 := by
    rw [← sign_le_zero, ← view_sign _ (perp_of_on h2p h2q) u1 e0 u0, sign_le_zero, sub m2, sub_nonpos]
  unfold wedge wedgeView
  cases convex <;> simp only [Bool.false_eq_true, ↓reduceIte, Set.mem_ofPred_eq, k₁, k₂]

/-- Two views on the same side of every line of the view give the same sides and the same wedge. -/
theorem sides_congr {s : Solid} {p q n₁ n₂ : R3} {ls : List (ℝ × ℝ)} (VL : ViewLines s p q n₁ n₂ ls) {w W : ℝ × ℝ}
    (sw : ∀ a ∈ ls, SignType.sign (Sectors.dt a w) = SignType.sign (Sectors.dt a W)) (convex : Bool) :
    (s.verdict (sideOn p q n₁ w) ↔ s.verdict (sideOn p q n₁ W)) ∧
      (wedgeView (view n₁ (q - p) n₁) (view n₁ (q - p) n₂) convex w ↔
        wedgeView (view n₁ (q - p) n₁) (view n₁ (q - p) n₂) convex W) := by
  obtain ⟨l₁, l₂, lf⟩ := VL
  refine ⟨verdict_congr fun f hf => ?_, ?_⟩
  · unfold sideOn
    split_ifs with t
    · exact sw _ (lf f hf t.1 t.2)
    · rfl
  · unfold wedgeView
    simp only [← sign_le_zero, sw _ l₁, sw _ l₂]

/-- The check is sound: what it passes is an edge. -/
theorem edge_of_check {s : Solid} {p q n₁ n₂ : R3} {d₁ d₂ : ℝ} {convex : Bool}
    {ls : List (ℝ × ℝ)} (h : EdgeCheck s p q n₁ n₂ d₁ d₂ convex ls) : Spec.Edge s p q n₁ n₂ d₁ d₂ convex := by
  obtain ⟨hon, VL, samp⟩ := h
  have ⟨_, pq, cr, h1p, h2p, h1q, h2q, _⟩ := hon
  refine ⟨pq, cr, h1p, h2p, h1q, h2q, fun m hm => ?_⟩
  obtain ⟨al, same⟩ := inside hon hm
  obtain ⟨ε, ε0, hε⟩ := local_view hon.1 (sub_ne_zero.2 (Ne.symm pq)) (ne_of_cross cr) (perp_of_on h1p h1q) al
  refine ⟨ε, ε0, fun x hx => ?_⟩
  rw [hε x hx, verdict_congr fun f hf => same f hf _]
  obtain ⟨a, b, -, -, ab, rfl⟩ := hm
  obtain ⟨w, hw, sw⟩ := Sectors.sample_signs ls (viewOf n₁ (q - p) (x - (a • p + b • q)))
  have C := sides_congr VL sw convex
  rw [wedge_view pq cr h1p h2p h1q h2q (on_mix h1p h1q ab) (on_mix h2p h2q ab), ← C.1, ← C.2]
  exact samp w hw

end LeanKernel
