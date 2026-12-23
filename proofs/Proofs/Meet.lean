import Proofs.Solved

/-!
# Intersections of two profile conics

This file proves that `Conic.meet` gives the points off the axis where two conics in the `(ρ, H)` plane intersect, and
every such point. At each height of an intersection, the resultant in `ρ` of the two quadratics is zero. There the
common root is determined by both quadratics where possible, and otherwise it is a root of one that is not constant
in `ρ`.

## Main definitions

* `LeanKernel.sq A B C ρ`: the quadratic `A ρ² + B ρ + C`.
* `LeanKernel.Conic.cv q ρ H`: the conic `q` at distance `ρ` from the axis and height `H`, as a quadratic in `ρ`.

## Main statements

* `LeanKernel.resultant_zero`: the resultant of two quadratics with a common root is zero.
* `LeanKernel.shared_root`: where the resultant is zero, the root given by both quadratics is a common root.
* `LeanKernel.meet_spec`: `Conic.meet` gives exactly the intersections of two conics off the axis.

## Tags

conic, resultant, surface of revolution, profile, intersection
-/

open Polynomial

open scoped LeanKernel.Quick

namespace LeanKernel

/-- `sq A B C ρ` is the quadratic `A ρ² + B ρ + C`. -/
def sq (A B C ρ : ℝ) : ℝ := A * ρ ^ 2 + B * ρ + C

/-- If two quadratics in `ρ` have a common root, their resultant is zero. -/
theorem resultant_zero {A B C A' B' C' ρ : ℝ} (P : sq A B C ρ = 0) (Q : sq A' B' C' ρ = 0) :
    (A * C' - A' * C) ^ 2 - (A * B' - A' * B) * (B * C' - B' * C) = 0 := by
  unfold sq at P Q
  linear_combination ((2 * (A * B' - A' * B) * ρ + (A' * (A * ρ ^ 2 + B * ρ + C) - A * (A' * ρ ^ 2 + B' * ρ + C'))) * A' +
    (A * B' - A' * B) * B') * P + (-(2 * (A * B' - A' * B) * ρ + (A' * (A * ρ ^ 2 + B * ρ + C) - A * (A' * ρ ^ 2 + B' * ρ + C'))) * A -
    (A * B' - A' * B) * B) * Q

/-- The same for two linear polynomials in `ρ`. -/
theorem resultant_lines {B C B' C' ρ : ℝ} (P : sq 0 B C ρ = 0) (Q : sq 0 B' C' ρ = 0) : B * C' - B' * C = 0 := by
  unfold sq at P Q; linear_combination B * Q - B' * P

/-- A common root of two quadratics is determined by both: it is the root of a linear combination of them. -/
theorem shared {A B C A' B' C' ρ : ℝ} (P : sq A B C ρ = 0) (Q : sq A' B' C' ρ = 0) :
    (A * B' - A' * B) * ρ + (A * C' - A' * C) = 0 := by
  unfold sq at P Q; linear_combination A * Q - A' * P

/-- Conversely, if the resultant is zero, the root of that linear combination is a common root. -/
theorem shared_root {A B C A' B' C' : ℝ} (l0 : A * B' - A' * B ≠ 0)
    (R : (A * C' - A' * C) ^ 2 - (A * B' - A' * B) * (B * C' - B' * C) = 0) :
    sq A B C (-((A * C' - A' * C) / (A * B' - A' * B))) = 0 ∧ sq A' B' C' (-((A * C' - A' * C) / (A * B' - A' * B))) = 0 := by
  set ρ := -((A * C' - A' * C) / (A * B' - A' * B)) with hρ
  have e : (A * B' - A' * B) * ρ = -(A * C' - A' * C) := by rw [hρ]; field_simp
  set u := sq A B C ρ; set v := sq A' B' C' ρ
  have e1 : A' * u - A * v = 0 := by simp only [u, v, sq]; linear_combination -e
  have e2 : (A * B' - A' * B) * (B' * u - B * v) = 0 := by
    simp only [u, v, sq]; linear_combination (ρ * (A * B' - A' * B) - (A * C' - A' * C)) * e + R
  have e2' := (mul_eq_zero.1 e2).resolve_left l0
  refine ⟨?_, ?_⟩
  · have : (A * B' - A' * B) * u = 0 := by linear_combination A * e2' - B * e1
    exact (mul_eq_zero.1 this).resolve_left l0
  · have : (A * B' - A' * B) * v = 0 := by linear_combination A' * e2' - B' * e1
    exact (mul_eq_zero.1 this).resolve_left l0

/-- `q.cv ρ H` is the conic `q` at distance `ρ` from the axis and height `H`, as a quadratic in `ρ`. -/
noncomputable def Conic.cv (q : Conic) (ρ H : ℝ) : ℝ :=
  sq q.xx.val (q.xy.val * H + q.x.val) (q.yy.val * H ^ 2 + q.y.val * H + q.o.val) ρ

theorem trim2 {a b : Surd} (ha : a.Fit) (hb : b.Fit) :
    (Poly.trim [a, b]).Fit ∧ ∀ H, (Poly.trim [a, b]).real.eval H = b.val * H + a.val := by
  have t := Poly.trim_spec (l := [a, b]) (fun x m => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m; rcases m with rfl | rfl <;> assumption)
  exact ⟨t.1, fun H => by rw [t.2.1]; simp; ring⟩

theorem trim3 {a b c : Surd} (ha : a.Fit) (hb : b.Fit) (hc : c.Fit) :
    (Poly.trim [a, b, c]).Fit ∧ ∀ H, (Poly.trim [a, b, c]).real.eval H = c.val * H ^ 2 + b.val * H + a.val := by
  have t := Poly.trim_spec (l := [a, b, c]) (fun x m => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m; rcases m with rfl | rfl | rfl <;> assumption)
  exact ⟨t.1, fun H => by rw [t.2.1]; simp; ring⟩

/-- The polynomial `f g' - f' g` is well-formed, and its value is `f g' - f' g` at every point. -/
theorem cross_spec {f g f' g' : Poly} (hf : f.Fit) (hg : g.Fit) (hf' : f'.Fit) (hg' : g'.Fit) :
    ((f.mul g').sub (f'.mul g)).Fit ∧ ∀ H, ((f.mul g').sub (f'.mul g)).real.eval H =
      f.real.eval H * g'.real.eval H - f'.real.eval H * g.real.eval H := by
  have m1 := Poly.mul_spec hf hg'
  have m2 := Poly.mul_spec hf' hg
  have d := Poly.sub_spec m1.1 m2.1
  exact ⟨d.1, fun H => by rw [d.2, m1.2, m2.2]; simp⟩

theorem const_eval {x : Surd} (hx : x.Fit) : (Poly.const x).Fit ∧ ∀ H, (Poly.const x).real.eval H = x.val :=
  ⟨(Poly.const_spec hx).1, fun H => by rw [(Poly.const_spec hx).2]; simp⟩

theorem at_val {q : Conic} (hq : q.Fit) {x h : Surd} (hx : x.Fit) (hh : h.Fit) :
    (q.at_ x h).Fit ∧ (q.at_ x h).val = q.cv x.val h.val := by
  obtain ⟨a, b, c, d, e, f⟩ := hq
  have mf := fun {x y : Surd} (hx : x.Fit) (hy : y.Fit) => (Surd.mul_fit hx hy).1
  have mv := fun {x y : Surd} (hx : x.Fit) (hy : y.Fit) => Surd.val_mul hx.real hy.real
  have af := fun {x y : Surd} (hx : x.Fit) (hy : y.Fit) => (Surd.add_fit hx hy).1
  unfold Conic.at_
  refine ⟨af (af (af (af (af (mf (mf a hx) hx) (mf (mf b hx) hh)) (mf (mf c hh) hh)) (mf d hx)) (mf e hh)) f, ?_⟩
  simp only [Surd.val_add, mv (mf a hx) hx, mv a hx, mv (mf b hx) hh, mv b hx, mv (mf c hh) hh, mv c hh, mv d hx, mv e hh,
    Conic.cv, sq]
  ring

/-- `Conic.meet` gives the height and the squared distance `ρ²` of points where two conics intersect off the axis. It
gives every such point, unless at its height neither conic is a nonconstant polynomial in `ρ`. -/
theorem meet_spec {p q : Conic} (hp : p.Fit) (hq : q.Fit) {l : List (Surd × Surd)} (h : p.meet q = .ok l) :
    (∀ e ∈ l, e.1.Fit ∧ e.2.Fit ∧ ∃ ρ : ℝ, 0 < ρ ∧ ρ ^ 2 = e.2.val ∧ p.cv ρ e.1.val = 0 ∧ q.cv ρ e.1.val = 0) ∧
    (∀ H ρ : ℝ, 0 < ρ → p.cv ρ H = 0 → q.cv ρ H = 0 →
      ¬ ((p.xx.val = 0 ∧ p.xy.val * H + p.x.val = 0) ∧ (q.xx.val = 0 ∧ q.xy.val * H + q.x.val = 0)) →
      ∃ e ∈ l, e.1.val = H ∧ e.2.val = ρ ^ 2) := by
  obtain ⟨pa, pb, pc, pd, pe, pf⟩ := hp
  obtain ⟨qa, qb, qc, qd, qe, qf⟩ := hq
  obtain ⟨fbp, ebp⟩ := trim2 pd pb
  obtain ⟨fbq, ebq⟩ := trim2 qd qb
  obtain ⟨fcp, ecp⟩ := trim3 pf pe pc
  obtain ⟨fcq, ecq⟩ := trim3 qf qe qc
  obtain ⟨fa, ea⟩ := const_eval pa
  obtain ⟨fa', ea'⟩ := const_eval qa
  obtain ⟨fL, eL⟩ := cross_spec fa fbp fa' fbq
  obtain ⟨fC, eC⟩ := cross_spec fa fcp fa' fcq
  obtain ⟨fW, eW⟩ := cross_spec fbp fcp fbq fcq
  obtain ⟨fR, eR⟩ := Poly.sub_spec (Poly.mul_spec fC fC).1 (Poly.mul_spec fL fW).1
  unfold Conic.meet at h
  dsimp only at h
  set lin := ((Poly.const p.xx).mul (Poly.trim [q.x, q.xy])).sub ((Poly.const q.xx).mul (Poly.trim [p.x, p.xy]))
  set con := ((Poly.const p.xx).mul (Poly.trim [q.o, q.y, q.yy])).sub ((Poly.const q.xx).mul (Poly.trim [p.o, p.y, p.yy]))
  set low := ((Poly.trim [p.x, p.xy]).mul (Poly.trim [q.o, q.y, q.yy])).sub ((Poly.trim [q.x, q.xy]).mul (Poly.trim [p.o, p.y, p.yy]))
  set left := if (p.xx.isZero && q.xx.isZero) = true then low else (con.mul con).sub (lin.mul low) with hleft
  -- The value of `left` at a height.
  have fLeft : left.Fit := by rw [hleft]; split_ifs; exacts [fW, fR]
  have vLeft : ∀ H, left.real.eval H = 0 ↔ if (p.xx.isZero && q.xx.isZero) = true then
      (p.xy.val * H + p.x.val) * (q.yy.val * H ^ 2 + q.y.val * H + q.o.val) -
        (q.xy.val * H + q.x.val) * (p.yy.val * H ^ 2 + p.y.val * H + p.o.val) = 0
      else (p.xx.val * (q.yy.val * H ^ 2 + q.y.val * H + q.o.val) - q.xx.val * (p.yy.val * H ^ 2 + p.y.val * H + p.o.val)) ^ 2 -
        (p.xx.val * (q.xy.val * H + q.x.val) - q.xx.val * (p.xy.val * H + p.x.val)) *
        ((p.xy.val * H + p.x.val) * (q.yy.val * H ^ 2 + q.y.val * H + q.o.val) -
          (q.xy.val * H + q.x.val) * (p.yy.val * H ^ 2 + p.y.val * H + p.o.val)) = 0 := fun H => by
    rw [hleft]; split_ifs
    · rw [eW, ebp, ecq, ebq, ecp]
    · rw [eR, (Poly.mul_spec fC fC).2, (Poly.mul_spec fL fW).2]
      simp only [eval_sub, eval_mul]
      rw [eC, eL, eW, ea, ea', ebp, ebq, ecp, ecq]; ring_nf
  cases e1 : solved (left.degree + 1) left with
  | error _ => rw [e1] at h; cases h
  | ok hs =>
  rw [e1] at h
  dsimp only [bind, Except.bind] at h
  split at h
  · cases h
  rename_i L e2
  dsimp only [pure, Except.pure] at h; cases (Except.ok.inj h)
  have L0 : left.real ≠ 0 := fun k => by
    have z := (Poly.isZero_spec fLeft).2 k
    unfold solved at e1; rw [if_pos z] at e1; cases e1
  have S := solved_spec _ fLeft L0 (by rw [← degree_eq fLeft L0]; omega) e1
  have F := mapM_ok e2
  have mf := fun {x y : Surd} (hx : x.Fit) (hy : y.Fit) => (Surd.mul_fit hx hy).1
  have mv := fun {x y : Surd} (hx : x.Fit) (hy : y.Fit) => Surd.val_mul hx.real hy.real
  -- The roots in `ρ` of one conic at a height. `Conic.meet` keeps those at which the other conic vanishes too.
  have pick : ∀ (s t : Conic), s.Fit → t.Fit → ∀ (hh : Surd), hh.Fit → ∀ rs, Curve.roots s.xx (s.xy * hh + s.x) (s.at_ 0 hh) = .ok rs →
      (∀ r ∈ rs, r.Fit ∧ s.cv r.val hh.val = 0) ∧
      (¬ (s.xx.val = 0 ∧ s.xy.val * hh.val + s.x.val = 0) → ∀ ρ, s.cv ρ hh.val = 0 → ∃ r ∈ rs, r.val = ρ) := by
    intro s t hs ht hh fh rs e
    have fb := (Surd.add_fit (mf hs.2.1 fh) hs.2.2.2.1).1
    have vb : (s.xy * hh + s.x).val = s.xy.val * hh.val + s.x.val := by rw [Surd.val_add, mv hs.2.1 fh]
    have a0 := at_val hs Poly.fit_zero fh
    have v0 : (s.at_ 0 hh).val = s.yy.val * hh.val ^ 2 + s.y.val * hh.val + s.o.val := by
      rw [a0.2, Poly.val_zero]; simp [Conic.cv, sq]
    obtain ⟨S1, S2⟩ := curve_roots_spec hs.1 fb a0.1 e
    rw [vb, v0] at S1 S2
    refine ⟨fun r m => ⟨(S1 r m).1, by simp only [Conic.cv, sq]; exact (S1 r m).2⟩, fun nd ρ e => S2 nd ρ ?_⟩
    simpa [Conic.cv, sq] using e
  have pos : ∀ r : Surd, r.Fit → (decide (r.sign > 0) = true ↔ 0 < r.val) := fun r fr => by
    rw [decide_eq_true_iff, Surd.sign_spec fr]
    rcases lt_trichotomy r.val 0 with k | k | k
    · simp [sign_neg k]; linarith
    · simp [k]
    · simp [sign_pos k]; exact k
  -- The common root determined by both conics, where the coefficient of `ρ` in their combination is nonzero.
  have told : ∀ hh : Surd, hh.Fit → ¬ (lin.eval hh).isZero = true →
      (-(con.eval hh / lin.eval hh)).Fit ∧ (-(con.eval hh / lin.eval hh)).val =
        -((p.xx.val * (q.yy.val * hh.val ^ 2 + q.y.val * hh.val + q.o.val) - q.xx.val * (p.yy.val * hh.val ^ 2 + p.y.val * hh.val + p.o.val)) /
          (p.xx.val * (q.xy.val * hh.val + q.x.val) - q.xx.val * (p.xy.val * hh.val + p.x.val))) ∧
      p.xx.val * (q.xy.val * hh.val + q.x.val) - q.xx.val * (p.xy.val * hh.val + p.x.val) ≠ 0 := fun hh fh nz => by
    have vl := Poly.eval_spec fL fh
    have vc := Poly.eval_spec fC fh
    have Lv : (lin.eval hh).val = p.xx.val * (q.xy.val * hh.val + q.x.val) - q.xx.val * (p.xy.val * hh.val + p.x.val) := by
      rw [vl.2, eL, ea, ea', ebq, ebp]
    have Cv : (con.eval hh).val = p.xx.val * (q.yy.val * hh.val ^ 2 + q.y.val * hh.val + q.o.val) -
        q.xx.val * (p.yy.val * hh.val ^ 2 + p.y.val * hh.val + p.o.val) := by
      rw [vc.2, eC, ea, ea', ecq, ecp]
    have dq := Surd.div_spec vc.1 vl.1
    exact ⟨(Surd.neg_fit dq.1).1, by rw [Surd.val_neg, dq.2, Lv, Cv],
      fun k => nz ((Surd.isZero_spec vl.1).2 (by rw [Lv]; exact k))⟩
  refine ⟨fun e me => ?_, fun H ρ ρ0 P Q nd => ?_⟩
  · obtain ⟨ys, my, ey⟩ := List.mem_flatten.1 me
    obtain ⟨hh, mh, fy⟩ := forall₂_right F ys my
    obtain ⟨fh, lh⟩ := S.1 hh mh
    split at fy
    · rename_i lz
      generalize hst : (if (p.xx.isZero && (p.xy * hh + p.x).isZero) = true then (q, p) else (p, q)) = st at fy
      have both : (st.1 = p ∧ st.2 = q) ∨ (st.1 = q ∧ st.2 = p) := by
        rw [← hst]; split_ifs; exacts [.inr ⟨rfl, rfl⟩, .inl ⟨rfl, rfl⟩]
      have fs : st.1.Fit ∧ st.2.Fit := by
        rcases both with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b] <;>
          exact ⟨⟨by assumption, by assumption, by assumption, by assumption, by assumption, by assumption⟩,
            ⟨by assumption, by assumption, by assumption, by assumption, by assumption, by assumption⟩⟩
      cases e3 : Curve.roots st.1.xx (st.1.xy * hh + st.1.x) (st.1.at_ 0 hh) with
      | error _ => rw [e3] at fy; cases fy
      | ok rs =>
      rw [e3] at fy
      dsimp only [Functor.map, Except.map, bind, Except.bind, pure, Except.pure] at fy
      cases (Except.ok.inj fy)
      simp only [List.mem_map, List.mem_filter, decide_eq_true_eq] at ey
      obtain ⟨r, ⟨⟨mr, tz⟩, sg⟩, rfl⟩ := ey
      obtain ⟨fr, sv⟩ := (pick st.1 st.2 fs.1 fs.2 hh fh rs e3).1 r mr
      have at2 := at_val fs.2 fr fh
      have tv : st.2.cv r.val hh.val = 0 := by rw [← at2.2]; exact (Surd.isZero_spec at2.1).1 tz
      have r0 : 0 < r.val := by
        rw [Surd.sign_spec fr] at sg
        rcases lt_trichotomy r.val 0 with k | k | k
        · simp [sign_neg k] at sg
        · simp [k] at sg
        · exact k
      refine ⟨fh, mf fr fr, r.val, r0, by rw [mv fr fr]; ring, ?_⟩
      rcases both with ⟨a, b⟩ | ⟨a, b⟩
      · rw [a] at sv; rw [b] at tv; exact ⟨sv, tv⟩
      · rw [a] at sv; rw [b] at tv; exact ⟨tv, sv⟩
    · rename_i nz
      dsimp only [bind, Except.bind, pure, Except.pure] at fy
      cases (Except.ok.inj fy)
      simp only [List.mem_map, List.mem_filter, List.mem_cons, List.not_mem_nil, or_false] at ey
      obtain ⟨r, ⟨rfl, sg⟩, rfl⟩ := ey
      obtain ⟨fr, vr, l0⟩ := told hh fh nz
      rw [vLeft] at lh
      split_ifs at lh with bz
      · simp only [Bool.and_eq_true] at bz
        exact absurd (by rw [(Surd.isZero_spec pa).1 bz.1, (Surd.isZero_spec qa).1 bz.2]; ring) l0
      obtain ⟨sp, sq'⟩ := shared_root l0 lh
      refine ⟨fh, mf fr fr, _, (pos _ fr).1 sg, by rw [mv fr fr]; ring, ?_, ?_⟩
      · unfold Conic.cv; rw [vr]; exact sp
      · unfold Conic.cv; rw [vr]; exact sq'
  · unfold Conic.cv at P Q
    have lH : left.real.eval H = 0 := by
      rw [vLeft]
      split_ifs with bz
      · simp only [Bool.and_eq_true] at bz
        rw [(Surd.isZero_spec pa).1 bz.1] at P; rw [(Surd.isZero_spec qa).1 bz.2] at Q
        exact resultant_lines P Q
      · exact resultant_zero P Q
    obtain ⟨hh, mh, vh⟩ := S.2 H lH
    subst vh
    have fh := (S.1 hh mh).1
    obtain ⟨ys, my, fy⟩ := forall₂_left F hh mh
    split at fy
    · generalize hst : (if (p.xx.isZero && (p.xy * hh + p.x).isZero) = true then (q, p) else (p, q)) = st at fy
      have vb : ∀ c : Conic, c.Fit → (c.xy * hh + c.x).val = c.xy.val * hh.val + c.x.val := fun c hc => by
        rw [Surd.val_add, mv hc.2.1 fh]
      -- The conic solved for is not constant in `ρ`, and both conics vanish at `ρ`.
      have pf : p.Fit := ⟨pa, pb, pc, pd, pe, pf⟩
      have qf : q.Fit := ⟨qa, qb, qc, qd, qe, qf⟩
      obtain ⟨s, t, est, fs, ft, nd', S0, T0⟩ : ∃ s t : Conic, st = (s, t) ∧ s.Fit ∧ t.Fit ∧
          ¬ (s.xx.val = 0 ∧ s.xy.val * hh.val + s.x.val = 0) ∧ s.cv ρ hh.val = 0 ∧ t.cv ρ hh.val = 0 := by
        rw [← hst]
        by_cases sw : (p.xx.isZero && (p.xy * hh + p.x).isZero) = true
        · rw [if_pos sw]
          simp only [Bool.and_eq_true] at sw
          refine ⟨q, p, rfl, qf, pf, fun k => nd ⟨⟨(Surd.isZero_spec pa).1 sw.1, ?_⟩, k⟩, Q, P⟩
          rw [← vb p pf]; exact (Surd.isZero_spec (Surd.add_fit (mf pb fh) pd).1).1 sw.2
        · rw [if_neg sw]
          refine ⟨p, q, rfl, pf, qf, fun k => sw ?_, P, Q⟩
          simp only [Bool.and_eq_true]
          exact ⟨(Surd.isZero_spec pa).2 k.1, (Surd.isZero_spec (Surd.add_fit (mf pb fh) pd).1).2 (by rw [vb p pf]; exact k.2)⟩
      subst est
      dsimp only at fy
      cases e3 : Curve.roots s.xx (s.xy * hh + s.x) (s.at_ 0 hh) with
      | error _ => rw [e3] at fy; cases fy
      | ok rs =>
      rw [e3] at fy
      dsimp only [Functor.map, Except.map, bind, Except.bind, pure, Except.pure] at fy
      cases (Except.ok.inj fy)
      have pk := pick s t fs ft hh fh rs e3
      obtain ⟨r, mr, vr⟩ := pk.2 nd' ρ S0
      have fr := (pk.1 r mr).1
      have at2 := at_val ft fr fh
      have tz : (t.at_ r hh).isZero = true := (Surd.isZero_spec at2.1).2 (by rw [at2.2, vr]; exact T0)
      exact ⟨(hh, r * r), List.mem_flatten.2 ⟨_, my, List.mem_map.2 ⟨r, List.mem_filter.2
        ⟨List.mem_filter.2 ⟨mr, tz⟩, (pos r fr).2 (vr ▸ ρ0)⟩, rfl⟩⟩, rfl, by rw [mv fr fr, vr]; ring⟩
    · rename_i nz
      dsimp only [bind, Except.bind, pure, Except.pure] at fy
      cases (Except.ok.inj fy)
      obtain ⟨fr, vr, l0⟩ := told hh fh nz
      have sh := shared P Q
      have rv : (-(con.eval hh / lin.eval hh)).val = ρ := by
        rw [vr, neg_eq_iff_eq_neg, div_eq_iff l0]; linear_combination sh
      exact ⟨_, List.mem_flatten.2 ⟨_, my, List.mem_map.2 ⟨_, List.mem_filter.2
        ⟨List.mem_singleton_self _, (pos _ fr).2 (rv ▸ ρ0)⟩, rfl⟩⟩, rfl, by rw [mv fr fr, rv]; ring⟩

end LeanKernel
