import Proofs.Local

/-!
# The planes of an edge are planes of the recipe

`plane_of_edge₁`, `plane_of_edge₂`: each face of an edge of a solid of planes lies on a plane of the solid's recipe through the edge.
Away from such a plane, the two points just either side of the face are put on the same side by every plane of the
recipe, so the recipe cannot tell them apart, while the wedge does. This is what makes a list of edges found among the
recipe's planes complete.
-/

namespace LeanKernel

open Spec Filter Topology Matrix

theorem dot_def (x y : R3) : dot x y = x ⬝ᵥ y := rfl

theorem dot_shift (n m v : R3) (t : ℝ) : dot n (m + t • v) = dot n m + t * dot n v := by
  rw [dot_def, dotProduct_add, dotProduct_smul, smul_eq_mul]; rfl

theorem lin_shift {f : Surf} {m : R3} (h : lin f m = 0) (t : ℝ) (v : R3) :
    lin f (m + t • v) = t * dot (normalOf f) v := by
  rw [lin_at h, add_sub_cancel_left, dot_def, dotProduct_smul, smul_eq_mul]; rfl

theorem near_ball (m : R3) {ε : ℝ} (ε0 : 0 < ε) : ∀ᶠ x in 𝓝 m, dist2 x m < ε ^ 2 := by
  have c : ContinuousAt (fun x => dist2 x m) m :=
    (continuous_finsetSum _ fun i _ => ((continuous_apply i).sub continuous_const).pow 2).continuousAt
  have z : dist2 m m = 0 := by simp [dist2]
  exact c.eventually_lt continuousAt_const (by rw [z]; positivity)

theorem toward (m v : R3) : Tendsto (fun τ : ℝ => m + τ • v) (𝓝 0) (𝓝 m) := by
  have : Continuous fun τ : ℝ => m + τ • v := by fun_prop
  simpa using this.tendsto 0

/-- A vector square to `e`, and to `e × u` for a `u` square to `e`, is along `u`. -/
theorem along_of_perp {n u e : R3} (hn : dot n e = 0) (hu : dot u e = 0) (e0 : e ≠ 0) (u0 : u ≠ 0)
    (h : dot n (cross e u) = 0) : n = (dot n u / dot u u) • u := by
  have ee := dot_self_pos e0
  have uu := dot_self_pos u0
  funext i
  have k := edge_view (Pi.single i 1) hn hu
  rw [h, zero_mul, add_zero] at k
  simp only [dot_def, dotProduct_single, mul_one] at k
  rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff (show dot u u ≠ 0 from uu.ne')]
  simp only [dot_def]
  exact mul_left_cancel₀ ee.ne' (by linear_combination k)

/-- A point inside a segment where no surface but those holding the whole segment is zero. -/
theorem uncrossed (fs : List Surf) (p q : R3) :
    ∃ t ∈ Set.Ioo (0 : ℝ) 1, ∀ f ∈ fs, ¬(lin f p = 0 ∧ lin f q = 0) → lin f ((1 - t) • p + t • q) ≠ 0 := by
  classical
  obtain ⟨t, ht, tZ⟩ := (Set.Ioo_infinite (zero_lt_one' ℝ)).exists_notMem_finset
    (fs.map fun f => lin f p / (lin f p - lin f q)).toFinset
  refine ⟨t, ht, fun f hf nt z => ?_⟩
  rw [lin_mix f (by ring)] at z
  by_cases e : lin f p = lin f q
  · exact nt ⟨by rw [e] at z ⊢; linarith, by rw [e] at z; linarith⟩
  · apply tZ
    simp only [List.mem_toFinset, List.mem_map]
    refine ⟨f, hf, ?_⟩
    rw [div_eq_iff (sub_ne_zero.2 e)]
    linarith

theorem edge_swap {s : Solid} {p q n₁ n₂ : R3} {d₁ d₂ : ℝ} {convex : Bool} (h : Spec.Edge s p q n₁ n₂ d₁ d₂ convex) :
    Spec.Edge s p q n₂ n₁ d₂ d₁ convex := by
  obtain ⟨pq, cr, a, b, c, d, loc⟩ := h
  refine ⟨pq, fun z => cr ?_, b, a, d, c, fun m hm => ?_⟩
  · funext i; have := congrFun z i; fin_cases i <;> simp [cross] at this ⊢ <;> linarith
  · obtain ⟨ε, ε0, hε⟩ := loc m hm
    refine ⟨ε, ε0, fun x hx => (hε x hx).trans ?_⟩
    unfold wedge; cases convex <;> simp [and_comm, or_comm]

/-- The first face of an edge of a solid of planes lies on a plane of the recipe holding the edge. -/
theorem plane_of_edge₁ {s : Solid} {p q n₁ n₂ : R3} {d₁ d₂ : ℝ} {convex : Bool} (flat : s.Flat)
    (h : Spec.Edge s p q n₁ n₂ d₁ d₂ convex) :
    ∃ f ∈ s.surfsOf, lin f p = 0 ∧ lin f q = 0 ∧ ∃ c : ℝ, c ≠ 0 ∧ normalOf f = c • n₁ := by
  obtain ⟨pq, cr, h1p, h2p, h1q, h2q, loc⟩ := h
  obtain ⟨t, ⟨t0, t1⟩, ht⟩ := uncrossed s.surfsOf p q
  set m := (1 - t) • p + t • q with hm
  obtain ⟨ε, ε0, hε⟩ := loc m ⟨1 - t, t, by linarith, t0, by ring, rfl⟩
  set e := q - p with he
  have e0 : e ≠ 0 := sub_ne_zero.2 (Ne.symm pq)
  have u0 : n₁ ≠ 0 := by rintro rfl; apply cr; funext i; fin_cases i <;> simp [cross]
  have perpE : ∀ {n : R3} {d : ℝ}, dot n p = d → dot n q = d → dot n e = 0 := fun hp hq => by
    simp only [he, dot, Fin.sum_univ_three, Pi.sub_apply] at hp hq ⊢; linarith
  have onM : ∀ {n : R3} {d : ℝ}, dot n p = d → dot n q = d → dot n m = d := fun hp hq => by
    simp only [hm, dot, Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hp hq ⊢
    linear_combination (1 - t) * hp + t * hq
  have u1 := perpE h1p h1q
  set u' := cross e n₁
  -- `n₂` is not along `n₁`, so it meets `e × n₁`.
  have c2 : dot n₂ u' ≠ 0 := by
    intro z
    apply cr
    rw [along_of_perp (perpE h2p h2q) u1 e0 u0 z]
    funext i; fin_cases i <;> simp [cross] <;> ring
  -- `ρ`: along face 1, away from the edge, on the side of `n₂` where face 1 bounds the wedge.
  set want : SignType := if convex then -1 else 1
  set σ : ℝ := if SignType.sign (dot n₂ u') = want then 1 else -1
  set ρ := σ • u'
  have r1 : dot n₁ ρ = 0 := by
    simp only [ρ, u', dot, cross, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; ring
  have r2 : SignType.sign (dot n₂ ρ) = want := by
    have : dot n₂ ρ = σ * dot n₂ u' := by rw [dot_def, dotProduct_smul, smul_eq_mul]; rfl
    rw [this]
    by_cases hw : SignType.sign (dot n₂ u') = want
    · simp only [σ, hw, ↓reduceIte, one_mul]
    · simp only [σ, hw, ↓reduceIte, neg_mul, one_mul, Left.sign_neg]
      rcases lt_or_gt_of_ne c2 with c | c <;> cases convex <;>
        simp_all [want, _root_.sign_neg, _root_.sign_pos]
  have r2' : dot n₂ ρ ≠ 0 := by
    intro z; rw [z, sign_zero] at r2; cases convex <;> simp [want] at r2
  by_contra H
  push Not at H
  -- No plane through the line meets `ρ` without meeting it across: so a small turn of `ρ` about the edge, towards
  -- `n₁` or away, is seen the same by all of them.
  have turn : ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ n ∈ n₂ :: s.surfsOf.map normalOf, dot n ρ ≠ 0 →
      SignType.sign (dot n (ρ + δ • n₁)) = SignType.sign (dot n ρ) := by
    refine (List.finite_toSet _).eventually_all.2 fun n _ => ?_
    by_cases z : dot n ρ = 0
    · exact Eventually.of_forall fun _ h' => absurd z h'
    have := eventually_sign (g := fun δ : ℝ => dot n (ρ + δ • n₁)) (x₀ := 0) (by
      simp only [dot, Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; fun_prop)
      (by simpa using z)
    filter_upwards [this] with δ hδ _
    simpa using hδ
  have turn' : ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ n ∈ n₂ :: s.surfsOf.map normalOf, dot n ρ ≠ 0 →
      SignType.sign (dot n (ρ + (-δ) • n₁)) = SignType.sign (dot n ρ) :=
    (continuous_neg.tendsto' (0 : ℝ) 0 neg_zero).eventually turn
  obtain ⟨δ, ⟨hδ, hδ'⟩, δ0⟩ :=
    (((turn.and turn').filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)))).exists
  -- Two points near `m`, either side of face 1.
  set vp := ρ + δ • n₁
  set vn := ρ + (-δ) • n₁
  have nearM : ∀ᶠ x in 𝓝 m, dist2 x m < ε ^ 2 ∧
      ∀ f ∈ s.surfsOf, lin f m ≠ 0 → SignType.sign (lin f x) = SignType.sign (lin f m) := by
    exact (near_ball m ε0).and (near_signs s.surfsOf m)
  have Ep : ∀ᶠ τ in 𝓝 (0 : ℝ), dist2 (m + τ • vp) m < ε ^ 2 ∧ ∀ f ∈ s.surfsOf, lin f m ≠ 0 →
      SignType.sign (lin f (m + τ • vp)) = SignType.sign (lin f m) := (toward m vp).eventually nearM
  have En : ∀ᶠ τ in 𝓝 (0 : ℝ), dist2 (m + τ • vn) m < ε ^ 2 ∧ ∀ f ∈ s.surfsOf, lin f m ≠ 0 →
      SignType.sign (lin f (m + τ • vn)) = SignType.sign (lin f m) := (toward m vn).eventually nearM
  have E : ∀ᶠ τ in 𝓝[>] (0 : ℝ), _ := (Ep.and En).filter_mono nhdsWithin_le_nhds
  obtain ⟨τ, ⟨⟨dp, sp⟩, dn, sn⟩, τ0⟩ := (E.and self_mem_nhdsWithin).exists
  replace τ0 : 0 < τ := τ0
  set xp := m + τ • vp
  set xn := m + τ • vn
  have same : ∀ f ∈ s.surfsOf, SignType.sign (lin f xp) = SignType.sign (lin f xn) := by
    intro f hf
    by_cases hm0 : lin f m = 0
    · have thru : lin f p = 0 ∧ lin f q = 0 := by_contra fun nt => ht f hf nt hm0
      rw [lin_shift hm0, lin_shift hm0, sign_mul, sign_mul]
      by_cases z : dot (normalOf f) ρ = 0
      · have n0 : normalOf f = 0 := by
          by_contra n0
          have ne : dot (normalOf f) e = 0 := by rw [← lin_at thru.1 q]; exact thru.2
          have nu : dot (normalOf f) u' = 0 := by
            have : dot (normalOf f) ρ = σ * dot (normalOf f) u' := by rw [dot_def, dotProduct_smul, smul_eq_mul]; rfl
            rw [this] at z
            exact (mul_eq_zero.1 z).resolve_left (by simp only [σ]; split_ifs <;> norm_num)
          have k := along_of_perp ne u1 e0 u0 nu
          refine H f hf thru.1 thru.2 _ (fun c => n0 ?_) k
          rw [k, c, zero_smul]
        simp [n0, dot]
      · have mem : normalOf f ∈ n₂ :: s.surfsOf.map normalOf := List.mem_cons_of_mem _ (List.mem_map_of_mem hf)
        rw [hδ _ mem z, hδ' _ mem z]
    · rw [sp f hf hm0, sn f hf hm0]
  have bodyEq : xp ∈ s.body ↔ xn ∈ s.body := by
    rw [flat_body flat, flat_body flat, verdict_congr same]
  have m1 := onM h1p h1q
  have m2 := onM h2p h2q
  have nn : 0 < dot n₁ n₁ := dot_self_pos u0
  have δp : 0 < δ := δ0
  have k0 : 0 < τ * (δ * dot n₁ n₁) := mul_pos τ0 (mul_pos δp nn)
  have r1p : dot n₁ vp = δ * dot n₁ n₁ := by rw [dot_shift, r1, zero_add]
  have r1n : dot n₁ vn = -δ * dot n₁ n₁ := by rw [dot_shift, r1, zero_add]
  have s2p := hδ n₂ List.mem_cons_self r2'
  have s2n := hδ' n₂ List.mem_cons_self r2'
  rw [r2] at s2p s2n
  have x1p : d₁ < dot n₁ xp := by
    rw [dot_shift, m1, r1p]; linarith
  have x1n : dot n₁ xn < d₁ := by
    rw [dot_shift, m1, r1n]; linarith
  have x2p : dot n₂ xp - d₂ = τ * dot n₂ vp := by rw [dot_shift, m2]; ring
  have x2n : dot n₂ xn - d₂ = τ * dot n₂ vn := by rw [dot_shift, m2]; ring
  have inP := hε xp dp
  have inN := hε xn dn
  have W : xp ∈ wedge n₁ n₂ d₁ d₂ convex ↔ xn ∈ wedge n₁ n₂ d₁ d₂ convex := inP.symm.trans (bodyEq.trans inN)
  unfold wedge at W
  cases convex
  · simp only [want, Bool.false_eq_true, ↓reduceIte, sign_eq_one_iff, Set.mem_ofPred_eq] at s2p W
    have h2 : 0 < dot n₂ xp - d₂ := by rw [x2p]; exact mul_pos τ0 s2p
    rcases W.2 (.inl x1n.le) with h | h <;> linarith
  · simp only [want, ↓reduceIte, sign_eq_neg_one_iff, Set.mem_ofPred_eq] at s2n W
    have h2 : dot n₂ xn - d₂ < 0 := by rw [x2n]; exact mul_neg_of_pos_of_neg τ0 s2n
    linarith [(W.2 ⟨x1n.le, by linarith⟩).1]

/-- The second face of an edge of a solid of planes lies on a plane of the recipe holding the edge. -/
theorem plane_of_edge₂ {s : Solid} {p q n₁ n₂ : R3} {d₁ d₂ : ℝ} {convex : Bool} (flat : s.Flat)
    (h : Spec.Edge s p q n₁ n₂ d₁ d₂ convex) :
    ∃ f ∈ s.surfsOf, lin f p = 0 ∧ lin f q = 0 ∧ ∃ c : ℝ, c ≠ 0 ∧ normalOf f = c • n₂ :=
  plane_of_edge₁ flat (edge_swap h)

/-- A displacement whose view along `e`, in the frame of `u`, is `w`. -/
noncomputable def liftView (u e : R3) (w : ℝ × ℝ) : R3 :=
  (w.1 / (dot e e * dot u u)) • u + (w.2 / (dot e e * dot u u)) • cross e u

theorem viewOf_liftView {u e : R3} (hu : dot u e = 0) (e0 : e ≠ 0) (u0 : u ≠ 0) (w : ℝ × ℝ) :
    viewOf u e (liftView u e w) = w := by
  have K0 : dot e e * dot u u ≠ 0 := (mul_pos (dot_self_pos e0) (dot_self_pos u0)).ne'
  have a : dot u (cross e u) = 0 := by
    simp only [dot, cross, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]; ring
  have b : dot (cross e u) u = 0 := by
    simp only [dot, cross, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]; ring
  have c : dot (cross e u) (cross e u) = dot e e * dot u u := by
    have : dot (cross e u) (cross e u) = dot e e * dot u u - dot u e * dot u e := by
      simp only [dot, cross, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]; ring
    rw [this, hu]; ring
  have L : ∀ x, dot x (liftView u e w) = w.1 / (dot e e * dot u u) * dot x u +
      w.2 / (dot e e * dot u u) * dot x (cross e u) := fun x => by
    rw [liftView, dot_def, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]; rfl
  ext
  · show dot e e * dot u (liftView u e w) = w.1
    rw [L, a, mul_zero, add_zero, div_mul_eq_mul_div, mul_div_assoc', div_eq_iff K0]; ring
  · show dot (cross e u) (liftView u e w) = w.2
    rw [L, b, c, mul_zero, zero_add, div_mul_cancel₀ _ K0]

theorem viewOf_smul (u e v : R3) (τ : ℝ) : viewOf u e (τ • v) = τ • viewOf u e v := by
  ext
  · simp only [viewOf, dot_def, dotProduct_smul, smul_eq_mul, Prod.smul_fst]; ring
  · simp only [viewOf, dot_def, dotProduct_smul, smul_eq_mul, Prod.smul_snd]

/-- The converse of the check: where the solid is the wedge near a point `m` of the line that every plane gives the
side it gives the segment, the check passes. -/
theorem check_of_wedge {s : Solid} {p q n₁ n₂ : R3} {d₁ d₂ : ℝ} {convex : Bool} {ls : List (ℝ × ℝ)}
    (hon : OnLine s p q n₁ n₂ d₁ d₂) (VL : ViewLines s p q n₁ n₂ ls) {m : R3} (m1 : dot n₁ m = d₁)
    (m2 : dot n₂ m = d₂) (al : ∀ f ∈ s.surfsOf, lin f m = 0 → dot (normalOf f) (q - p) = 0)
    (same : ∀ f ∈ s.surfsOf, ∀ w, sideM m (q - p) n₁ w f = sideOn p q n₁ w f)
    (loc : ∃ ε > 0, ∀ x, dist2 x m < ε ^ 2 → (x ∈ s.body ↔ x ∈ wedge n₁ n₂ d₁ d₂ convex)) :
    EdgeCheck s p q n₁ n₂ d₁ d₂ convex ls := by
  have ⟨flat, pq, cr, h1p, h2p, h1q, h2q, _⟩ := hon
  refine ⟨hon, VL, fun w _ => ?_⟩
  obtain ⟨ε₁, ε₁0, h₁⟩ := loc
  have e0 : q - p ≠ 0 := sub_ne_zero.2 (Ne.symm pq)
  have u0 := ne_of_cross cr
  have u1 := perp_of_on h1p h1q
  obtain ⟨ε₂, ε₂0, h₂⟩ := local_view flat e0 u0 u1 al
  set v := liftView n₁ (q - p) w
  have E : ∀ᶠ τ in 𝓝 (0 : ℝ), dist2 (m + τ • v) m < ε₁ ^ 2 ∧ dist2 (m + τ • v) m < ε₂ ^ 2 :=
    (toward m v).eventually ((near_ball m ε₁0).and (near_ball m ε₂0))
  have E' : ∀ᶠ τ in 𝓝[>] (0 : ℝ), dist2 (m + τ • v) m < ε₁ ^ 2 ∧ dist2 (m + τ • v) m < ε₂ ^ 2 :=
    E.filter_mono nhdsWithin_le_nhds
  obtain ⟨τ, ⟨d1, d2⟩, τ0⟩ := (E'.and self_mem_nhdsWithin).exists
  replace τ0 : 0 < τ := τ0
  have vw : viewOf n₁ (q - p) (m + τ • v - m) = τ • w := by
    rw [add_sub_cancel_left, viewOf_smul, viewOf_liftView u1 e0 u0]
  have sw : ∀ a ∈ ls, SignType.sign (Sectors.dt a w) = SignType.sign (Sectors.dt a (τ • w)) := fun a _ => by
    have : Sectors.dt a (τ • w) = τ * Sectors.dt a w := by
      simp only [Sectors.dt, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
    rw [this, sign_mul, _root_.sign_pos τ0, one_mul]
  have C := sides_congr VL sw convex
  have hw := h₁ _ d1
  rw [h₂ _ d2, verdict_congr fun f hf => same f hf _, wedge_view pq cr h1p h2p h1q h2q m1 m2, vw] at hw
  rw [C.1, C.2]
  exact hw

end LeanKernel
