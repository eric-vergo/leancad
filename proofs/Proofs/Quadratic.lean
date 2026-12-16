/-
**`Curve.roots` gives the real roots of `a x² + b x + c`, and all of them**: each it gives is one, and each there is, it gives,
unless `a` and `b` are both nothing.
-/
import Proofs.Quadric

namespace LeanKernel
open Surd

theorem curve_roots_spec {a b c : Surd} (ha : a.Fit) (hb : b.Fit) (hc : c.Fit) {l : List Surd}
    (h : Curve.roots a b c = .ok l) :
    (∀ r ∈ l, r.Fit ∧ a.val * r.val ^ 2 + b.val * r.val + c.val = 0) ∧
    (¬ (a.val = 0 ∧ b.val = 0) → ∀ x : ℝ, a.val * x ^ 2 + b.val * x + c.val = 0 → ∃ r ∈ l, r.val = x) := by
  have mf := fun {x y : Surd} (hx : x.Fit) (hy : y.Fit) => (mul_fit hx hy).1
  have mv := fun {x y : Surd} (hx : x.Fit) (hy : y.Fit) => val_mul hx.real hy.real
  have two : (2 : Surd).Fit := Surd.fit_ofRat 2
  have four : (4 : Surd).Fit := Surd.fit_ofRat 4
  have v2 : (2 : Surd).val = 2 := by rw [show (2 : Surd) = Surd.ofRat 2 from rfl, Surd.val_ofRat]; norm_num
  have v4 : (4 : Surd).val = 4 := by rw [show (4 : Surd) = Surd.ofRat 4 from rfl, Surd.val_ofRat]; norm_num
  unfold Curve.roots at h
  by_cases za : a.isZero = true
  · rw [if_pos za] at h
    have a0 := (isZero_spec ha).1 za
    by_cases zb : b.isZero = true
    · rw [if_pos zb] at h; cases h
      refine ⟨by simp, fun n => absurd ⟨a0, (isZero_spec hb).1 zb⟩ n⟩
    · rw [if_neg zb] at h; cases h
      have b0 : b.val ≠ 0 := fun z => zb ((isZero_spec hb).2 z)
      have q := div_spec hc hb
      refine ⟨fun r m => ?_, fun _ x e => ⟨_, List.mem_singleton_self _, ?_⟩⟩
      · rw [List.mem_singleton] at m; subst m
        refine ⟨(neg_fit q.1).1, ?_⟩
        rw [val_neg, q.2, a0]; field_simp; ring
      · rw [val_neg, q.2]; rw [a0] at e; field_simp; linarith
  · rw [if_neg za] at h
    have a0 : a.val ≠ 0 := fun z => za ((isZero_spec ha).2 z)
    have fD := (sub_fit (mf hb hb) (mf (mf four ha) hc)).1
    have eD : (b * b - 4 * a * c).val = b.val ^ 2 - 4 * a.val * c.val := by
      rw [val_sub, mv hb hb, mv (mf four ha) hc, mv four ha, v4]; ring
    have sD := sign_spec fD
    rw [eD] at sD
    have ik := inv_spec (mf two ha)
    rw [mv two ha, v2] at ik
    have key : ∀ x : ℝ, 4 * a.val * (a.val * x ^ 2 + b.val * x + c.val) = (2 * a.val * x + b.val) ^ 2 -
        (b.val ^ 2 - 4 * a.val * c.val) := fun x => by ring
    have at_ : ∀ r : ℝ, (2 * a.val * r + b.val) ^ 2 = b.val ^ 2 - 4 * a.val * c.val →
        a.val * r ^ 2 + b.val * r + c.val = 0 := fun r e => by
      have := key r; rw [e, sub_self] at this
      exact (mul_eq_zero.1 this).resolve_left (mul_ne_zero (by norm_num) a0)
    have back : ∀ x : ℝ, a.val * x ^ 2 + b.val * x + c.val = 0 →
        (2 * a.val * x + b.val) ^ 2 = b.val ^ 2 - 4 * a.val * c.val := fun x e => by
      have := key x; rw [e, mul_zero] at this; linarith
    have frac : ∀ (y : Surd), y.Fit → (y * (2 * a).inv).Fit ∧ (y * (2 * a).inv).val = y.val / (2 * a.val) :=
      fun y hy => ⟨mf hy ik.1, by rw [mv hy ik.1, ik.2]; ring⟩
    simp only at h
    split_ifs at h with n z
    · cases h
      refine ⟨by simp, fun _ x e => absurd (back x e) ?_⟩
      intro q; rw [sD] at n
      have : (b.val ^ 2 - 4 * a.val * c.val) < 0 := by
        rcases lt_trichotomy (b.val ^ 2 - 4 * a.val * c.val) 0 with l | l | l
        · exact l
        · rw [l] at n; simp at n
        · rw [sign_pos l] at n; simp at n
      nlinarith [sq_nonneg (2 * a.val * x + b.val)]
    · cases h
      have D0 : b.val ^ 2 - 4 * a.val * c.val = 0 := by
        rw [sD] at z; rcases lt_trichotomy (b.val ^ 2 - 4 * a.val * c.val) 0 with l | l | l
        · rw [sign_neg l] at z; simp at z
        · exact l
        · rw [sign_pos l] at z; simp at z
      obtain ⟨fr, vr⟩ := frac (-b) (neg_fit hb).1
      rw [val_neg] at vr
      refine ⟨fun r m => ?_, fun _ x e => ⟨_, List.mem_singleton_self _, ?_⟩⟩
      · rw [List.mem_singleton] at m; subst m
        refine ⟨fr, at_ _ ?_⟩
        rw [vr, D0]; field_simp; ring
      · have := back x e; rw [D0] at this
        have : 2 * a.val * x + b.val = 0 := by nlinarith [sq_nonneg (2 * a.val * x + b.val)]
        rw [vr]; field_simp; linarith
    · cases e : rootOf "where a line meets a surface" (b * b - 4 * a * c) with
      | error _ => rw [e] at h; cases h
      | ok r0 =>
      rw [e] at h; cases h
      obtain ⟨f0, v0⟩ := rootOf_spec fD e
      rw [eD] at v0
      have Dp : 0 ≤ b.val ^ 2 - 4 * a.val * c.val := by
        rw [sD] at n; rcases lt_trichotomy (b.val ^ 2 - 4 * a.val * c.val) 0 with l | l | l
        · rw [sign_neg l] at n; simp at n
        · exact l.ge
        · exact l.le
      have sq : r0.val ^ 2 = b.val ^ 2 - 4 * a.val * c.val := by rw [v0, Real.sq_sqrt Dp]
      obtain ⟨f1, v1⟩ := frac (-b - r0) (sub_fit (neg_fit hb).1 f0).1
      obtain ⟨f2, v2'⟩ := frac (-b + r0) (add_fit (neg_fit hb).1 f0).1
      rw [val_sub, val_neg] at v1; rw [val_add, val_neg] at v2'
      refine ⟨fun r m => ?_, fun _ x e => ?_⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at m
        rcases m with rfl | rfl
        · refine ⟨f1, at_ _ ?_⟩; rw [v1, ← sq]; field_simp; ring
        · refine ⟨f2, at_ _ ?_⟩; rw [v2', ← sq]; field_simp; ring
      · have q := back x e; rw [← sq] at q
        have : (2 * a.val * x + b.val - r0.val) * (2 * a.val * x + b.val + r0.val) = 0 := by linear_combination q
        rcases mul_eq_zero.1 this with k | k
        · refine ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), ?_⟩
          rw [v2']; field_simp; linarith
        · refine ⟨_, List.mem_cons_self .., ?_⟩
          rw [v1]; field_simp; linarith

end LeanKernel
