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

open Spec Filter Topology

/-- A recipe's verdict on a point from the side of the point that each surface gives. -/
def Solid.verdict : Solid → (Surf → SignType) → Prop
  | .prim sides _, σ => ∀ s ∈ sides, if s.2 then ¬σ s.1 ≤ 0 else σ s.1 ≤ 0
  | .union a b, σ => a.verdict σ ∨ b.verdict σ
  | .inter a b, σ => a.verdict σ ∧ b.verdict σ
  | .diff a b, σ => a.verdict σ ∧ ¬b.verdict σ
  | .refused _, _ => False

theorem body_verdict (s : Solid) (x : R3) : x ∈ s.body ↔ s.verdict fun f => f.sideAt (V3.at_ x) := by
  induction s with
  | prim => rfl
  | union a b iha ihb => exact or_congr iha ihb
  | inter a b iha ihb => exact and_congr iha ihb
  | diff a b iha ihb => exact and_congr iha (not_congr ihb)
  | refused => exact Iff.rfl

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

/-- Near a point, every plane not through it keeps the side it puts the point on. -/
theorem near_signs (fs : List Surf) (m : R3) :
    ∀ᶠ x in 𝓝 m, ∀ f ∈ fs, lin f m ≠ 0 → SignType.sign (lin f x) = SignType.sign (lin f m) := by
  refine (List.finite_toSet fs).eventually_all.2 fun f _ => ?_
  by_cases h : lin f m = 0
  · exact Eventually.of_forall fun _ h' => absurd h h'
  rcases lt_or_gt_of_ne h with h | h
  · filter_upwards [(continuous_lin f).continuousAt.eventually_lt continuousAt_const h] with x hx _
    rw [_root_.sign_neg hx, _root_.sign_neg h]
  · filter_upwards [continuousAt_const.eventually_lt (continuous_lin f).continuousAt h] with x hx _
    rw [_root_.sign_pos hx, _root_.sign_pos h]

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

/-- The lines of the view: the two planes of the wedge and every surface of the recipe. -/
noncomputable def viewLines (s : Solid) (p q n₁ n₂ : R3) : List (ℝ × ℝ) :=
  view n₁ (q - p) n₁ :: view n₁ (q - p) n₂ :: s.surfsOf.map fun f => view n₁ (q - p) (normalOf f)

/-- What decides that the segment from `p` to `q` is an edge of `s` between the two planes, from finitely many exact
facts: the planes hold the segment, no surface crosses its inside, and the recipe is the wedge at every sample of the
view along it. -/
def EdgeCheck (s : Solid) (p q n₁ n₂ : R3) (d₁ d₂ : ℝ) (convex : Bool) : Prop :=
  s.Flat ∧ p ≠ q ∧ cross n₁ n₂ ≠ 0 ∧ dot n₁ p = d₁ ∧ dot n₂ p = d₂ ∧ dot n₁ q = d₁ ∧ dot n₂ q = d₂ ∧
  (∀ f ∈ s.surfsOf, ¬(lin f p = 0 ∧ lin f q = 0) → 0 ≤ lin f p * lin f q) ∧
  ∀ w ∈ Sectors.samples (viewLines s p q n₁ n₂),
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

theorem dot_self_pos {v : R3} (h : v ≠ 0) : 0 < dot v v := by
  simp only [dot, Fin.sum_univ_three]
  by_contra h'
  have := not_lt.1 h'
  have a0 := mul_self_nonneg (v 0)
  have a1 := mul_self_nonneg (v 1)
  have a2 := mul_self_nonneg (v 2)
  apply h
  funext i
  fin_cases i
  · exact mul_self_eq_zero.1 (show v 0 * v 0 = 0 by linarith)
  · exact mul_self_eq_zero.1 (show v 1 * v 1 = 0 by linarith)
  · exact mul_self_eq_zero.1 (show v 2 * v 2 = 0 by linarith)

theorem view_sign {n u e : R3} (v : R3) (hn : dot n e = 0) (hu : dot u e = 0) (e0 : e ≠ 0) (u0 : u ≠ 0) :
    SignType.sign (dot n v) = SignType.sign (Sectors.dt (view u e n) (viewOf u e v)) := by
  have k := edge_view v hn hu
  have k0 := mul_pos (dot_self_pos e0) (dot_self_pos u0)
  have : Sectors.dt (view u e n) (viewOf u e v) =
      dot n u * (dot e e * dot u v) + dot n (cross e u) * dot (cross e u) v := rfl
  rw [this, ← k, sign_mul, _root_.sign_pos k0, one_mul]

theorem sign_le_zero {x : ℝ} : SignType.sign x ≤ 0 ↔ x ≤ 0 := sign_nonpos_iff

/-- The check is sound: what it passes is an edge. -/
theorem edge_of_check {s : Solid} {p q n₁ n₂ : R3} {d₁ d₂ : ℝ} {convex : Bool}
    (h : EdgeCheck s p q n₁ n₂ d₁ d₂ convex) : Spec.Edge s p q n₁ n₂ d₁ d₂ convex := by
  obtain ⟨flat, pq, cr, h1p, h2p, h1q, h2q, cross0, samp⟩ := h
  refine ⟨pq, cr, h1p, h2p, h1q, h2q, fun m hm => ?_⟩
  obtain ⟨a, b, a0, b0, ab, rfl⟩ := hm
  set m := a • p + b • q with hm
  set e := q - p with he
  have e0 : e ≠ 0 := sub_ne_zero.2 (Ne.symm pq)
  have u0 : n₁ ≠ 0 := by rintro rfl; apply cr; ext i; fin_cases i <;> simp [cross]
  have perpE : ∀ {n : R3} {d : ℝ}, dot n p = d → dot n q = d → dot n e = 0 := fun hp hq => by
    simp only [e, dot, Fin.sum_univ_three, Pi.sub_apply] at hp hq ⊢; linarith
  have u1 := perpE h1p h1q
  -- Off the line, each surface keeps one side near `m`.
  have offLine : ∀ f ∈ s.surfsOf, ¬(lin f p = 0 ∧ lin f q = 0) →
      lin f m ≠ 0 ∧ SignType.sign (lin f m) = SignType.sign (lin f p + lin f q) := by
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
  obtain ⟨ε, ε0, hε⟩ := Metric.eventually_nhds_iff.1 (near_signs s.surfsOf m)
  refine ⟨ε, ε0, fun x hx => ?_⟩
  have dx : dist x m < ε := by
    rw [dist_pi_lt_iff ε0]
    intro i
    rw [Real.dist_eq]
    refine abs_lt_of_sq_lt_sq ?_ ε0.le
    have : (x i - m i) ^ 2 ≤ dist2 x m := by
      simp only [dist2]
      exact Finset.single_le_sum (f := fun j => (x j - m j) ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    linarith
  have hx' := hε dx
  set W := viewOf n₁ e (x - m)
  -- Each surface gives `x` the side the view gives `W`.
  have side : ∀ f ∈ s.surfsOf, SignType.sign (lin f x) = sideOn p q n₁ W f := by
    intro f hf
    unfold sideOn
    split_ifs with t
    · have lm : lin f m = 0 := by rw [lin_mix f ab, t.1, t.2]; ring
      rw [lin_at lm]
      refine view_sign _ ?_ u1 e0 u0
      have := (lin_at t.1 q).symm.trans t.2
      exact this
    · have := offLine f hf t
      rw [hx' f hf this.1, this.2]
  -- `W` has a sample on the same side of every line of the view.
  obtain ⟨w, hw, sw⟩ := Sectors.sample_signs (viewLines s p q n₁ n₂) W
  have same : ∀ f ∈ s.surfsOf, sideOn p q n₁ W f = sideOn p q n₁ w f := by
    intro f hf
    unfold sideOn
    split_ifs
    · exact (sw _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map_of_mem hf)))).symm
    · rfl
  have s₁ : SignType.sign (Sectors.dt (view n₁ e n₁) w) = SignType.sign (Sectors.dt (view n₁ e n₁) W) :=
    sw _ List.mem_cons_self
  have s₂ : SignType.sign (Sectors.dt (view n₁ e n₂) w) = SignType.sign (Sectors.dt (view n₁ e n₂) W) :=
    sw _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have wedgeW : x ∈ wedge n₁ n₂ d₁ d₂ convex ↔ wedgeView (view n₁ e n₁) (view n₁ e n₂) convex w := by
    have k₁ : dot n₁ x ≤ d₁ ↔ Sectors.dt (view n₁ e n₁) w ≤ 0 := by
      rw [← sign_le_zero, s₁, ← view_sign _ u1 u1 e0 u0, sign_le_zero, ← sub_nonpos]
      have : dot n₁ (x - m) = dot n₁ x - d₁ := by
        simp only [hm, dot, Fin.sum_univ_three, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1p h1q ⊢
        linear_combination (-a) * h1p + (-b) * h1q - d₁ * ab
      rw [this]
    have k₂ : dot n₂ x ≤ d₂ ↔ Sectors.dt (view n₁ e n₂) w ≤ 0 := by
      rw [← sign_le_zero, s₂, ← view_sign _ (perpE h2p h2q) u1 e0 u0, sign_le_zero, ← sub_nonpos]
      have : dot n₂ (x - m) = dot n₂ x - d₂ := by
        simp only [hm, dot, Fin.sum_univ_three, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h2p h2q ⊢
        linear_combination (-a) * h2p + (-b) * h2q - d₂ * ab
      rw [this]
    unfold wedge wedgeView
    cases convex <;> simp only [Bool.false_eq_true, ↓reduceIte, Set.mem_ofPred_eq, k₁, k₂]
  rw [flat_body flat, verdict_congr side, verdict_congr same, samp w hw, wedgeW]

end LeanKernel
