import Proofs.Ends
import Proofs.Swung

/-!
# Integrals by the cosine of the half angle

In this file we prove that `Val.swing` computes `∫ w(cos θ) √(p cos² θ + q cos θ + r) dθ` exactly. The case that needs
new work is `Val.swingHalf`: when the radicand `p s² + q s + r` is zero at `s = 1`, it factors as `(1 - s) (r - p s)`.
With `x` the cosine of the half angle, the integral becomes one of `√(a + b x²)` and of `x² √(a + b x²)`, where
`a = r + p` and `b = -2 p`, and both have closed forms. From this we also prove that `Val.secondKind` and
`Val.firstKind` are the incomplete elliptic integrals of the second and first kinds.

## Main definitions

* `LeanKernel.sq3 a b x`: the closed form of `∫ x² √(a + b x²) dx` that the kernel uses.

## Main statements

* `LeanKernel.half_ftc`: the integral over the angle, in terms of an antiderivative in the cosine of the half angle.
* `LeanKernel.halfPart_eq`: `Val.halfPart` computes `slant` and `2 sq3 - slant` at the cosine of the half angle.
* `LeanKernel.swingHalf_eq`: `Val.swingHalf` computes the integrals with the weights one and the cosine.
* `LeanKernel.swing_spec`: `Val.swing` computes the integral it is asked for.
* `LeanKernel.secondKind_spec`: `Val.secondKind` is Legendre's `E(φ, m)`.
* `LeanKernel.firstKind_spec`: `Val.firstKind` is Legendre's `F(φ, m)`.

## Tags

integral, half-angle substitution, square root, elliptic integral, antiderivative
-/

namespace LeanKernel
open Real Set MeasureTheory intervalIntegral

/-- The kernel's `√2` represents the real square root of two. -/
theorem sqrt_two_eq : (Surd.sqrtRat 2).Eq √2 := by
  obtain ⟨y, hy⟩ : ∃ y, Flat.sqrtRat? 2 = some y := Option.isSome_iff_exists.1 (sqrtRat?_isSome (by norm_num))
  have e : Surd.sqrtRat 2 = .flat y := by simp [Surd.sqrtRat, Flat.sqrtRat, hy]
  have s := Surd.sqrtRat_spec' (q := 2) (y := .flat y) (by simp [Surd.sqrtRat?, hy])
  rw [e]; exact ⟨s.1, by rw [s.2.1]; norm_num⟩

/-- `sq3 a b x` is the closed form of `∫ x² √(a + b x²) dx` that the kernel uses. -/
noncomputable def sq3 (a b x : ℝ) : ℝ :=
  if b = 0 then √(a + b * x * x) * x * x * x / 3
  else x * √(a + b * x * x) * √(a + b * x * x) * √(a + b * x * x) / (4 * b) - a / (4 * b) * slant b 0 a x

/-- Where `a + b x²` is positive, the derivative of `sq3` is `x² √(a + b x²)`. -/
theorem sq3_deriv {a b x : ℝ} (pos : 0 < a + b * x * x) : HasDerivAt (sq3 a b) (x * x * √(a + b * x * x)) x := by
  have dq : HasDerivAt (fun x : ℝ => a + b * x * x) (2 * b * x) x := by
    have := ((hasDerivAt_id' x).const_mul b |>.fun_mul (hasDerivAt_id' x)).const_add a
    exact this.congr_deriv (by ring)
  have dr := dq.sqrt pos.ne'
  have r0 := Real.sqrt_pos.2 pos
  have rr := Real.mul_self_sqrt pos.le
  by_cases b0 : b = 0
  · have e : sq3 a b = fun x => √(a + b * x * x) * x * x * x / 3 := by funext y; simp [sq3, b0]
    rw [e]
    refine ((((dr.fun_mul (hasDerivAt_id' x)).fun_mul (hasDerivAt_id' x)).fun_mul (hasDerivAt_id' x)).div_const 3).congr_deriv ?_
    subst b0
    generalize √(a + 0 * x * x) = r at *
    field_simp; ring
  · have e : sq3 a b = fun x => x * √(a + b * x * x) * √(a + b * x * x) * √(a + b * x * x) / (4 * b) -
        a / (4 * b) * slant b 0 a x := by funext y; simp [sq3, b0]
    rw [e]
    have ds := slant_deriv (a := b) (b := 0) (c := a) (h := x) (by linarith)
    refine (((((hasDerivAt_id' x).fun_mul dr).fun_mul dr).fun_mul dr).div_const (4 * b) |>.fun_sub
      (ds.const_mul (a / (4 * b)))).congr_deriv ?_
    rw [show b * x * x + 0 * x + a = a + b * x * x by ring]
    generalize √(a + b * x * x) = r at *
    field_simp
    linear_combination rr

/-- The square root of a radicand that vanishes at `cos θ = 1`, in terms of the sine and cosine of the half angle. -/
theorem half_root {p q r θ : ℝ} (pqr : p + q + r = 0) (h0 : 0 ≤ θ) (h1 : θ ≤ 2 * π) :
    √(p * cos θ ^ 2 + q * cos θ + r) = √2 * sin (θ / 2) * √(r + p + -2 * p * cos (θ / 2) * cos (θ / 2)) := by
  have s0 : 0 ≤ sin (θ / 2) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have c2 : cos θ = 2 * cos (θ / 2) ^ 2 - 1 := by
    have := cos_sq (θ / 2); rw [show 2 * (θ / 2) = θ by ring] at this; linarith
  have e : p * cos θ ^ 2 + q * cos θ + r = 2 * sin (θ / 2) ^ 2 * (r + p + -2 * p * cos (θ / 2) * cos (θ / 2)) := by
    have q' : q = -p - r := by linarith
    have sc := sin_sq_add_cos_sq (θ / 2)
    rw [c2, q']; linear_combination (-2 * (r + p + -2 * p * cos (θ / 2) * cos (θ / 2))) * sc
  rw [e, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_sq s0]

/-- The cosine of half of `arccos s` is `√((1 + s) / 2)`. -/
theorem cos_half_arccos {s : ℝ} (l : -1 ≤ s) (h : s ≤ 1) : cos (arccos s / 2) = √((1 + s) / 2) := by
  rw [cos_half (by linarith [arccos_nonneg s, pi_pos]) (arccos_le_pi s), cos_arccos l h]

/-- The fundamental theorem of calculus in the cosine `x` of the half angle. When the radicand is `(1 - s) (r - p s)`, a
function `G` whose derivative is the weight at `2 x² - 1` times `√(a + b x²)` gives the integral over the angle. -/
theorem half_ftc {p q r a b lo hi : ℝ} {W G : ℝ → ℝ} (pqr : p + q + r = 0) (ha : a = r + p) (hb : b = -2 * p)
    (l1 : -1 ≤ lo) (lh : lo ≤ hi) (h1 : hi ≤ 1) (nn : ∀ s ∈ Icc lo hi, 0 ≤ r - p * s) (nz : ¬ (a = 0 ∧ b = 0))
    (hW : Continuous W) (hG : ContinuousOn G (Icc √((1 + lo) / 2) √((1 + hi) / 2)))
    (hg : ∀ x, 0 < a + b * x * x → HasDerivAt G (W (2 * x * x - 1) * √(a + b * x * x)) x) :
    ∫ θ in arccos hi..arccos lo, swung W p q r θ = 2 * √2 * (G √((1 + hi) / 2) - G √((1 + lo) / 2)) := by
  set X := fun s : ℝ => √((1 + s) / 2)
  -- Over the angles, the cosine of the half angle lies between its values at the ends, where `a + b x²` is nonnegative.
  have into : ∀ θ ∈ Icc (arccos hi) (arccos lo), cos (θ / 2) ∈ Icc (X lo) (X hi) := fun θ hθ => by
    have t0 : 0 ≤ θ := (arccos_nonneg hi).trans hθ.1
    have tπ : θ ≤ π := hθ.2.trans (arccos_le_pi lo)
    constructor
    · show √((1 + lo) / 2) ≤ _
      rw [← cos_half_arccos l1 (lh.trans h1)]
      exact cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith [arccos_le_pi lo, pi_pos]) (by linarith [hθ.2])
    · show _ ≤ √((1 + hi) / 2)
      rw [← cos_half_arccos (l1.trans lh) h1]
      exact cos_le_cos_of_nonneg_of_le_pi (by linarith [arccos_nonneg hi]) (by linarith) (by linarith [hθ.1])
  have pos : ∀ x ∈ Icc (X lo) (X hi), 0 ≤ a + b * x * x := fun x hx => by
    have x0 : 0 ≤ x := (Real.sqrt_nonneg _).trans hx.1
    have lo2 : (1 + lo) / 2 ≤ x * x := by
      have := mul_self_le_mul_self (Real.sqrt_nonneg _) hx.1; rwa [Real.mul_self_sqrt (by linarith)] at this
    have hi2 : x * x ≤ (1 + hi) / 2 := by
      have := mul_self_le_mul_self x0 hx.2; rwa [Real.mul_self_sqrt (by linarith)] at this
    have := nn (2 * (x * x) - 1) ⟨by linarith, by linarith⟩
    rw [ha, hb]; linarith
  have le : arccos hi ≤ arccos lo := arccos_le_arccos lh
  have dc : ∀ θ, HasDerivAt (fun θ => cos (θ / 2)) (-sin (θ / 2) * (1 / 2)) θ := fun θ =>
    ((hasDerivAt_id' θ).div_const 2).cos.congr_deriv (by ring)
  have ends : ∀ {s}, -1 ≤ s → s ≤ 1 → -(2 * √2) * G (cos (arccos s / 2)) = -(2 * √2) * G (X s) := fun l h => by
    rw [cos_half_arccos l h]
  rw [integral_eq_of_hasDerivAt_off_countable_of_le (fun θ => -(2 * √2) * G (cos (θ / 2))) _ le
    (((zeros_countable (a := b) (b := 0) (c := a) (by tauto)).image fun x => 2 * arccos x))]
  · simp only [ends l1 (lh.trans h1), ends (l1.trans lh) h1]; ring
  · exact continuousOn_const.mul (hG.comp (Continuous.continuousOn (by fun_prop)) into)
  · intro θ ⟨hθ, nS⟩
    have hθ' := Ioo_subset_Icc_self hθ
    have t0 : 0 ≤ θ := (arccos_nonneg hi).trans hθ'.1
    have tπ : θ ≤ π := hθ'.2.trans (arccos_le_pi lo)
    set c := cos (θ / 2)
    have cp : 0 < a + b * c * c := by
      refine lt_of_le_of_ne (pos c (into θ hθ')) fun k => nS ⟨c, by simp only [mem_ofPred_eq]; linarith, ?_⟩
      show 2 * arccos (cos (θ / 2)) = θ
      rw [arccos_cos (by linarith) (by linarith)]; ring
    refine ((((hg c cp).comp θ (dc θ)).const_mul (-(2 * √2)))).congr_deriv ?_
    have c2 : cos θ = 2 * c * c - 1 := by
      have := cos_sq (θ / 2); rw [show 2 * (θ / 2) = θ by ring] at this; simp only [c]; nlinarith
    simp only [swung]
    rw [half_root pqr t0 (by linarith [pi_pos]), c2, show r + p + -2 * p * c * c = a + b * c * c by rw [ha, hb]]
    ring
  · exact (Continuous.intervalIntegrable (by unfold swung; fun_prop) _ _)

/-- A square root that the kernel takes successfully is the square root of a nonnegative number. -/
theorem root_run' {what : String} {x : Surd} {v : ℝ} {α : Type} {f : Surd → Res α} {y : α} (a : x.Eq v)
    (h : (rootOf what x >>= f) = .ok y) : ∃ r : Surd, r.Eq √v ∧ 0 ≤ v ∧ f r = .ok y := by
  cases e : rootOf what x with
  | error m => rw [e] at h; exact absurd h (by simp [bind, Except.bind])
  | ok r =>
    rw [e] at h
    unfold rootOf at e
    split at e
    · rename_i y' k; obtain rfl : y' = r := by simpa using e
      have := Surd.root_spec a.1 k; exact ⟨_, ⟨this.1, by rw [this.2.1, a.2]⟩, a.2 ▸ this.2.2, h⟩
    · simp at e

/-- `Val.halfPart` computes `slant` and `2 sq3 - slant` at the cosine of the half angle. -/
theorem halfPart_eq {a b s : Surd} {a' b' s' : ℝ} (ha : a.Eq a') (hb : b.Eq b') (hs : s.Eq s') (s1 : -1 ≤ s')
    {u : Val × Val} (e : Val.halfPart a b s = .ok u) :
    u.1.Eq (slant b' 0 a' √((1 + s') / 2)) ∧
      u.2.Eq (2 * sq3 a' b' √((1 + s') / 2) - slant b' 0 a' √((1 + s') / 2)) := by
  unfold Val.halfPart at e
  dsimp only at e
  obtain ⟨x, hx, e⟩ := root_run ((Swing.one_eq.add hs).div (eqNat 2)) e
  replace hx : x.Eq √((1 + s') / 2) := hx
  have xx : √((1 + s') / 2) * √((1 + s') / 2) = (1 + s') / 2 := Real.mul_self_sqrt (by linarith)
  cases ep : Face.rootSum b 0 a x with
  | error _ => rw [ep] at e; simp [bind, Except.bind] at e
  | ok pl =>
  rw [ep] at e
  dsimp only [bind, Except.bind] at e
  obtain ⟨R, hR, nn, e⟩ := root_run' (ha.add ((hb.mul hx).mul hx)) e
  have P := rootSum_eq hb Swing.zero_eq ha hx (by linarith) ep
  obtain rfl := Except.ok.inj e
  have sq : (if b.isZero then Val.ofSurd (R * x * x * x / 3) else
      Val.ofSurd (x * R * R * R / (4 * b)) - Val.ofSurd (a / (4 * b)) * pl).Eq (sq3 a' b' √((1 + s') / 2)) := by
    unfold sq3
    by_cases b0 : b' = 0
    · rw [if_pos (hb.isZero.2 b0), if_pos b0]
      exact (((hR.mul hx).mul hx).mul hx |>.div (eqNat 3)).form
    · rw [if_neg (fun k => b0 (hb.isZero.1 k)), if_neg b0]
      exact ((((hx.mul hR).mul hR).mul hR).div ((eqNat 4).mul hb)).form.sub ((ha.div ((eqNat 4).mul hb)).form.mul P)
  exact ⟨P, ((eqNat 2).form.mul sq).sub P⟩

/-- `Val.swingHalf` computes the integrals with the weights one and the cosine, where the radicand is nonnegative
between the two cosines. -/
theorem swingHalf_eq {p q r lo hi : Surd} (hp : p.Fit) (hq : q.Fit) (hr : r.Fit) (hl : lo.Fit) (hh : hi.Fit)
    (l1 : -1 ≤ lo.val) (lh : lo.val ≤ hi.val) (h1 : hi.val ≤ 1)
    (nq : ∀ s ∈ Icc lo.val hi.val, 0 ≤ p.val * s ^ 2 + q.val * s + r.val)
    {v1 v2 : Val} (e : Val.swingHalf p q r lo hi = .ok (some (v1, v2))) :
    v1.Eq (∫ θ in arccos hi.val..arccos lo.val, swung (fun _ => 1) p.val q.val r.val θ) ∧
      v2.Eq (∫ θ in arccos hi.val..arccos lo.val, swung id p.val q.val r.val θ) := by
  have ep : p.Eq p.val := ⟨hp, rfl⟩
  have eq : q.Eq q.val := ⟨hq, rfl⟩
  have er : r.Eq r.val := ⟨hr, rfl⟩
  unfold Val.swingHalf at e
  dsimp only at e
  by_cases z : (p + q + r).isZero = true
  swap; · rw [Bool.not_eq_true] at z; rw [z] at e; simp [pure, Except.pure] at e
  rw [z] at e
  simp only [Bool.not_true, Bool.false_eq_true, ite_false] at e
  have pqr : p.val + q.val + r.val = 0 := ((ep.add eq).add er).isZero.1 z
  have ea := er.add ep
  have eb := (eqNat 2).neg.mul ep
  cases el : Val.halfPart (r + p) (-2 * p) lo with
  | error _ => rw [el] at e; simp [bind, Except.bind] at e
  | ok L =>
  rw [el] at e; dsimp only [bind, Except.bind] at e
  cases eh : Val.halfPart (r + p) (-2 * p) hi with
  | error _ => rw [eh] at e; simp [bind, Except.bind] at e
  | ok H =>
  rw [eh] at e; dsimp only [pure, Except.pure] at e
  simp only [Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  have L' := halfPart_eq ea eb ⟨hl, rfl⟩ l1 el
  have H' := halfPart_eq ea eb ⟨hh, rfl⟩ (l1.trans lh) eh
  have k := ((eqNat 2).mul sqrt_two_eq).form
  rcases lh.lt_or_eq with lh' | same
  swap
  · -- From a cosine to itself the integral is zero, and so is the kernel's value.
    have zero : ∀ W : ℝ → ℝ, ∫ θ in arccos hi.val..arccos lo.val, swung W p.val q.val r.val θ = 0 := fun W => by
      rw [same, intervalIntegral.integral_same]
    rw [zero, zero]
    rw [← same] at H'
    constructor
    · have := k.mul (H'.1.sub L'.1); rwa [sub_self, mul_zero] at this
    · have := k.mul (H'.2.sub L'.2); rwa [sub_self, mul_zero] at this
  -- Where the cosine is not 1, the radicand is `(1 - s) (r - p s)`, so `r - p s` is nonnegative; at 1 this follows by
  -- continuity.
  have nn : ∀ s ∈ Icc lo.val hi.val, 0 ≤ r.val - p.val * s := by
    have below : ∀ s ∈ Icc lo.val hi.val, s < 1 → 0 ≤ r.val - p.val * s := fun s hs s1 => by
      have := nq s hs
      have e : p.val * s ^ 2 + q.val * s + r.val = (1 - s) * (r.val - p.val * s) := by
        rw [show q.val = -p.val - r.val by linarith]; ring
      rw [e] at this; exact (mul_nonneg_iff_of_pos_left (by linarith)).1 this
    intro s hs
    by_cases s1 : s < 1
    · exact below s hs s1
    have sh : s = hi.val := le_antisymm hs.2 (by linarith [hs.2])
    have mem : hi.val ∈ closure (Ico lo.val hi.val) := by rw [closure_Ico lh'.ne]; exact ⟨lh, le_rfl⟩
    have cl : IsClosed {t : ℝ | 0 ≤ r.val - p.val * t} :=
      isClosed_le continuous_const (continuous_const.sub (continuous_const.mul continuous_id))
    rw [sh]
    exact cl.closure_subset_iff.2 (fun t (ht : t ∈ Ico lo.val hi.val) => below t ⟨ht.1, ht.2.le⟩ (ht.2.trans_le h1)) mem
  by_cases nz : r.val + p.val = 0 ∧ -2 * p.val = 0
  · -- Then `p`, `q` and `r` are all zero, and so is the integral.
    obtain ⟨h1', h2'⟩ := nz
    have p0 : p.val = 0 := by linarith
    have r0 : r.val = 0 := by linarith
    have q0 : q.val = 0 := by linarith
    have zero : ∀ W : ℝ → ℝ, ∫ θ in arccos hi.val..arccos lo.val, swung W p.val q.val r.val θ = 0 := fun W => by
      simp [swung, p0, q0, r0]
    rw [zero, zero]
    have zs : ∀ x, slant (-2 * p.val) 0 (r.val + p.val) x = 0 := fun x => by simp [slant, h1', h2']
    have zq : ∀ x, sq3 (r.val + p.val) (-2 * p.val) x = 0 := fun x => by simp [sq3, h1', h2']
    rw [zs, zq] at L' H'
    constructor
    · simpa using k.mul (H'.1.sub L'.1)
    · simpa using k.mul (H'.2.sub L'.2)
  have hW1 : Continuous fun _ : ℝ => (1 : ℝ) := continuous_const
  have cont : ContinuousOn (slant (-2 * p.val) 0 (r.val + p.val)) (Icc √((1 + lo.val) / 2) √((1 + hi.val) / 2)) :=
    slant_cont fun x hx => by
      have x0 : 0 ≤ x := (Real.sqrt_nonneg _).trans hx.1
      have lo2 := mul_self_le_mul_self (Real.sqrt_nonneg _) hx.1
      have hi2 := mul_self_le_mul_self x0 hx.2
      rw [Real.mul_self_sqrt (by linarith)] at lo2 hi2
      have := nn (2 * (x * x) - 1) ⟨by linarith, by linarith⟩
      linarith
  have one := half_ftc (W := fun _ => 1) (G := slant (-2 * p.val) 0 (r.val + p.val)) pqr rfl rfl l1 lh h1 nn nz hW1 cont
    fun x pos => by
      have := slant_deriv (a := -2 * p.val) (b := 0) (c := r.val + p.val) (h := x) (by linarith)
      exact this.congr_deriv (by rw [one_mul]; congr 1; ring)
  have csq : ContinuousOn (sq3 (r.val + p.val) (-2 * p.val)) (Icc √((1 + lo.val) / 2) √((1 + hi.val) / 2)) := by
    unfold sq3
    split_ifs with b0
    · exact Continuous.continuousOn (by fun_prop)
    · have c1 : Continuous fun x : ℝ => x * √(r.val + p.val + -2 * p.val * x * x) * √(r.val + p.val + -2 * p.val * x * x) *
          √(r.val + p.val + -2 * p.val * x * x) := by fun_prop
      exact ContinuousOn.sub (c1.div_const _).continuousOn (continuousOn_const.mul cont)
  have two := half_ftc (W := id) (G := fun x => 2 * sq3 (r.val + p.val) (-2 * p.val) x - slant (-2 * p.val) 0 (r.val + p.val) x)
    pqr rfl rfl l1 lh h1 nn nz continuous_id ((continuousOn_const.mul csq).sub cont) fun x pos => by
      have d1 := sq3_deriv pos
      have d2 := slant_deriv (a := -2 * p.val) (b := 0) (c := r.val + p.val) (h := x) (by linarith)
      refine ((d1.const_mul 2).fun_sub d2).congr_deriv ?_
      rw [show -2 * p.val * x * x + 0 * x + (r.val + p.val) = r.val + p.val + -2 * p.val * x * x by ring]; simp only [id]; ring
  refine ⟨?_, ?_⟩
  · rw [one]; have := k.mul (H'.1.sub L'.1); convert this using 1
  · rw [two]; have := k.mul (H'.2.sub L'.2); convert this using 1

/-- The same where the radicand is zero at the cosine `-1`, by measuring the angles from the other side. -/
theorem swingHalf_flip {p q r lo hi : Surd} (hp : p.Fit) (hq : q.Fit) (hr : r.Fit) (hl : lo.Fit) (hh : hi.Fit)
    (l1 : -1 ≤ lo.val) (lh : lo.val ≤ hi.val) (h1 : hi.val ≤ 1)
    (nq : ∀ s ∈ Icc lo.val hi.val, 0 ≤ p.val * s ^ 2 + q.val * s + r.val)
    {v1 v2 : Val} (e : Val.swingHalf p (-q) r (-hi) (-lo) = .ok (some (v1, v2))) :
    v1.Eq (∫ θ in arccos hi.val..arccos lo.val, swung (fun _ => 1) p.val q.val r.val θ) ∧
      (-v2).Eq (∫ θ in arccos hi.val..arccos lo.val, swung id p.val q.val r.val θ) := by
  have nq' := (show q.Eq q.val from ⟨hq, rfl⟩).neg
  have nl := (show lo.Eq lo.val from ⟨hl, rfl⟩).neg
  have nh := (show hi.Eq hi.val from ⟨hh, rfl⟩).neg
  obtain ⟨A, B⟩ := swingHalf_eq hp nq'.1 hr nh.1 nl.1 (by rw [nh.2]; linarith) (by rw [nh.2, nl.2]; linarith)
    (by rw [nl.2]; linarith) (fun s hs => by
      rw [nq'.2]; rw [nh.2, nl.2] at hs
      have := nq (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩; linarith) e
  rw [nq'.2, nh.2, nl.2] at A B
  refine ⟨?_, ?_⟩
  · have := swung_flip (W := fun _ => 1) (W' := fun _ => 1) (σ := 1) (fun s => by ring) p.val q.val r.val lo.val hi.val
    rw [one_mul] at this; rw [← this]; exact A
  · have := swung_flip (W := id) (W' := id) (σ := -1) (fun s => by simp) p.val q.val r.val lo.val hi.val
    rw [← this, neg_one_mul]; exact B.neg

/-- `Val.swing` computes `∫ w(cos θ) √(p cos² θ + q cos θ + r) dθ` between the angles of two cosines, wherever the
radicand is nonnegative between them and, for the weight `1 / (s + k)`, `|k| > 1`. -/
theorem swing_spec {w : Weight} {p q r lo hi : Surd} (hp : p.Fit) (hq : q.Fit) (hr : r.Fit) (hl : lo.Fit) (hh : hi.Fit)
    (l1 : -1 ≤ lo.val) (lh : lo.val ≤ hi.val) (h1 : hi.val ≤ 1) (hk : ∀ k, w = .«over» k → k.Fit ∧ 1 < |k.val|)
    (nq : ∀ s ∈ Icc lo.val hi.val, 0 ≤ p.val * s ^ 2 + q.val * s + r.val) {v : Val}
    (e : Val.swing w p q r lo hi = .ok v) :
    v.Eq (∫ θ in arccos hi.val..arccos lo.val, swung w.val p.val q.val r.val θ) := by
  have atom := fun (e : Val.swingAtom w p q r lo hi = .ok v) => swingAtom_eq hp hq hr hl hh l1 lh h1 hk e
  have el : lo.Eq lo.val := ⟨hl, rfl⟩
  have eh : hi.Eq hi.val := ⟨hh, rfl⟩
  have er : r.Eq r.val := ⟨hr, rfl⟩
  -- Where `p` and `q` are zero, the square root is the constant `√r`.
  have flat : p.isZero = true → q.isZero = true → ∀ W : ℝ → ℝ,
      ∫ θ in arccos hi.val..arccos lo.val, swung W p.val q.val r.val θ =
        √r.val * ∫ θ in arccos hi.val..arccos lo.val, W (cos θ) := fun zp zq W => by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    simp [swung, (Surd.isZero_spec hp).1 zp, (Surd.isZero_spec hq).1 zq, mul_comm]
  have cosv : ∀ {x : Surd}, x.Eq x.val → -1 ≤ x.val → x.val ≤ 1 → (Val.acos x).Eq (arccos x.val) :=
    fun h a b => acos_eq h a b
  have sinv : ∀ {x : Surd} {y : Surd}, x.Fit → rootOf "a crossing's integral" (1 - x * x) = .ok y →
      y.Eq (sin (arccos x.val)) := fun {x} {y} hx ey => by
    have := rootOf_spec (Swing.one_eq.sub ((show x.Eq x.val from ⟨hx, rfl⟩).mul ⟨hx, rfl⟩)).1 ey
    refine ⟨this.1, ?_⟩
    rw [this.2, sin_arccos, (Swing.one_eq.sub ((show x.Eq x.val from ⟨hx, rfl⟩).mul ⟨hx, rfl⟩)).2]; ring_nf
  -- The two weights that the half-angle method handles.
  have halves : ∀ {W : Weight} (pick : Val × Val → Val), W = .one ∨ W = .cos →
      (∀ {a b : Val} {x y : ℝ}, a.Eq x → b.Eq y → (pick (a, b)).Eq (if W = .one then x else y)) →
      (do
        let h ← Val.swingHalf p q r lo hi
        match h with
        | some v => pure (pick v)
        | _ => do
          let h ← Val.swingHalf p (-q) r (-hi) (-lo)
          match h with
          | some (v, v') => pure (pick (v, -v'))
          | _ => Val.swingAtom W p q r lo hi : Res Val) = .ok v →
      v.Eq (∫ θ in arccos hi.val..arccos lo.val, swung W.val p.val q.val r.val θ) := by
    intro W pick hW hpick e
    have wv : W.val = if W = .one then (fun _ => 1) else id := by
      rcases hW with rfl | rfl <;> funext s <;> simp [Weight.val]
    cases e1 : Val.swingHalf p q r lo hi with
    | error _ => rw [e1] at e; simp [bind, Except.bind] at e
    | ok o =>
    rw [e1] at e; dsimp only [bind, Except.bind] at e
    rcases o with _ | ⟨v1, v2⟩
    · dsimp only at e
      cases e2 : Val.swingHalf p (-q) r (-hi) (-lo) with
      | error _ => rw [e2] at e; simp [bind, Except.bind] at e
      | ok o' =>
      rw [e2] at e; dsimp only [bind, Except.bind] at e
      rcases o' with _ | ⟨v1, v2⟩
      · rcases hW with rfl | rfl <;> exact swingAtom_eq hp hq hr hl hh l1 lh h1 (fun k h => by cases h) e
      · dsimp only [pure, Except.pure] at e; cases (Except.ok.inj e)
        obtain ⟨A, B⟩ := swingHalf_flip hp hq hr hl hh l1 lh h1 nq e2
        have := hpick A B; rw [wv]; split_ifs at this ⊢ <;> exact this
    · dsimp only [pure, Except.pure] at e; cases (Except.ok.inj e)
      obtain ⟨A, B⟩ := swingHalf_eq hp hq hr hl hh l1 lh h1 nq e1
      have := hpick A B; rw [wv]; split_ifs at this ⊢ <;> exact this
  unfold Val.swing at e
  dsimp only at e
  cases w with
  | «over» k => exact atom e
  | square =>
    by_cases z : (p.isZero && q.isZero) = true
    · rw [if_neg (by revert z; cases (p.isZero && q.isZero) <;> simp)] at e
      simp only [Bool.and_eq_true] at z
      obtain ⟨c, hc, e⟩ := root_run er e
      cases e1 : rootOf "a crossing's integral" (1 - lo * lo) with
      | error _ => rw [e1] at e; simp [bind, Except.bind] at e
      | ok u1 =>
      rw [e1] at e; dsimp only [bind, Except.bind, pure, Except.pure] at e
      cases e2 : rootOf "a crossing's integral" (1 - hi * hi) with
      | error _ => rw [e2] at e; simp [bind, Except.bind] at e
      | ok u2 =>
      rw [e2] at e; dsimp only [bind, Except.bind, pure, Except.pure] at e
      cases (Except.ok.inj e)
      have hu1 := sinv hl e1
      have hu2 := sinv hh e2
      rw [sin_arccos] at hu1 hu2
      rw [flat z.1 z.2]
      simp only [Weight.val, integral_cos_sq, cos_arccos l1 (lh.trans h1), cos_arccos (l1.trans lh) h1, sin_arccos]
      have := (hc.div (eqNat 2)).form.mul (((cosv el l1 (lh.trans h1)).sub (cosv eh (l1.trans lh) h1)).add
        ((el.mul hu1).sub (eh.mul hu2)).form)
      convert this using 1; ring
    · rw [if_pos (by revert z; cases (p.isZero && q.isZero) <;> simp)] at e; exact atom e
  | one =>
    by_cases z : (p.isZero && q.isZero) = true
    · rw [if_pos z] at e
      simp only [Bool.and_eq_true] at z
      obtain ⟨c, hc, e⟩ := root_run er e
      cases e1 : rootOf "a crossing's integral" (1 - lo * lo) with
      | error _ => rw [e1] at e; simp [bind, Except.bind] at e
      | ok _ =>
      rw [e1] at e; dsimp only [bind, Except.bind] at e
      cases e2 : rootOf "a crossing's integral" (1 - hi * hi) with
      | error _ => rw [e2] at e; simp [bind, Except.bind] at e
      | ok _ =>
      rw [e2] at e; dsimp only [pure, Except.pure] at e; cases (Except.ok.inj e)
      rw [flat z.1 z.2]
      simp only [Weight.val, intervalIntegral.integral_const, smul_eq_mul, mul_one, show (Weight.one == Weight.one) = true from rfl,
        ite_true]
      have := hc.form.mul ((cosv el l1 (lh.trans h1)).sub (cosv eh (l1.trans lh) h1))
      convert this using 1 <;> ring
    · rw [if_neg z] at e
      exact halves (W := .one) (fun v => if (Weight.one == Weight.one) = true then v.1 else v.2) (.inl rfl)
        (fun a _ => by dsimp only; rw [if_pos rfl]; exact a) e
  | cos =>
    by_cases z : (p.isZero && q.isZero) = true
    · rw [if_pos z] at e
      simp only [Bool.and_eq_true] at z
      obtain ⟨c, hc, e⟩ := root_run er e
      cases e1 : rootOf "a crossing's integral" (1 - lo * lo) with
      | error _ => rw [e1] at e; simp [bind, Except.bind] at e
      | ok u1 =>
      rw [e1] at e; dsimp only [bind, Except.bind] at e
      cases e2 : rootOf "a crossing's integral" (1 - hi * hi) with
      | error _ => rw [e2] at e; simp [bind, Except.bind] at e
      | ok u2 =>
      rw [e2] at e; dsimp only [pure, Except.pure] at e; cases (Except.ok.inj e)
      rw [flat z.1 z.2]
      simp only [Weight.val, integral_cos, show (Weight.cos == Weight.one) = false from rfl, Bool.false_eq_true, ite_false]
      exact (hc.mul ((sinv hl e1).sub (sinv hh e2))).form
    · rw [if_neg z] at e
      exact halves (W := .cos) (fun v => if (Weight.cos == Weight.one) = true then v.1 else v.2) (.inr rfl)
        (fun _ b => by dsimp only; rw [if_neg (by decide)]; exact b) e

/-- `Val.secondKind` is Legendre's `E(φ, m)`, the integral `∫ √(1 - m sin² t) dt` from 0 to the angle whose sine is
`s`, for `m ≤ 1` and `0 ≤ s ≤ 1`. -/
theorem secondKind_spec {m s : Surd} (fm : m.Fit) (fs : s.Fit) (s0 : 0 ≤ s.val) (s1 : s.val ≤ 1) (m1 : m.val ≤ 1)
    {v : Val} (e : Val.secondKind m s = .ok v) :
    v.Eq (∫ t in (0 : ℝ)..arcsin s.val, √(1 - m.val * sin t ^ 2)) := by
  have nm := (show m.Eq m.val from ⟨fm, rfl⟩).neg
  have S := swing_spec nm.1 Swing.zero_eq.1 Swing.one_eq.1 Swing.zero_eq.1 fs (by rw [Swing.zero_eq.2]; norm_num)
    (by rw [Swing.zero_eq.2]; exact s0) s1 (fun k h => by cases h) (fun x hx => by
      rw [nm.2, Swing.zero_eq.2, Swing.one_eq.2]; rw [Swing.zero_eq.2] at hx
      have : x ^ 2 ≤ 1 := by nlinarith [hx.1, hx.2]
      rcases le_total 0 m.val with h | h <;> nlinarith) e
  rw [nm.2, Swing.zero_eq.2, Swing.one_eq.2, arccos_zero] at S
  convert S using 1
  have h := intervalIntegral.integral_comp_sub_left (fun θ => swung Weight.one.val (-m.val) 0 1 θ) (π / 2)
    (a := 0) (b := arcsin s.val)
  rw [sub_zero, ← arccos_eq_pi_div_two_sub_arcsin] at h
  rw [← h]
  refine intervalIntegral.integral_congr fun t _ => ?_
  simp only [swung, Weight.val, one_mul, cos_pi_div_two_sub]; congr 1; ring

/-- Between the angles with cosines `s` and `-s`, the integral of a function of `cos² θ`, which takes the same value at
`θ` and `π - θ`, is twice the integral over one side of the right angle, written as `∫ f(sin² t) dt` from 0 to
`arcsin s`. -/
theorem about_right {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1)) (s : ℝ) :
    ∫ θ in arccos s..arccos (-s), f (cos θ ^ 2) = 2 * ∫ t in (0 : ℝ)..arcsin s, f (sin t ^ 2) := by
  have c : Continuous fun θ => f (cos θ ^ 2) :=
    hf.comp_continuous (by fun_prop) fun θ => ⟨sq_nonneg _, cos_sq_le_one θ⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := π / 2) (c.intervalIntegrable _ _) (c.intervalIntegrable _ _)]
  have h1 := intervalIntegral.integral_comp_sub_left (fun θ => f (cos θ ^ 2)) (π / 2) (a := 0) (b := arcsin s)
  have h2 := intervalIntegral.integral_comp_add_left (fun θ => f (cos θ ^ 2)) (π / 2) (a := 0) (b := arcsin s)
  rw [sub_zero, ← arccos_eq_pi_div_two_sub_arcsin] at h1
  rw [add_zero, show π / 2 + arcsin s = arccos (-s) by rw [arccos_neg, arccos_eq_pi_div_two_sub_arcsin]; ring] at h2
  rw [← h1, ← h2, two_mul]
  have e1 : ∀ t, (fun θ => f (cos θ ^ 2)) (π / 2 - t) = f (sin t ^ 2) := fun t => by simp only [cos_pi_div_two_sub]
  have e2 : ∀ t, (fun θ => f (cos θ ^ 2)) (π / 2 + t) = f (sin t ^ 2) := fun t => by
    simp only [show π / 2 + t = t + π / 2 by ring, cos_add_pi_div_two, neg_sq]
  simp only [e1, e2]

/-- The integral of one over the square root, in terms of the weight `1 / (u + κ)` taken from both sides, where
`κ² = 1 / m`. -/
theorem first_kind_real {m κ s : ℝ} (m0 : 0 < m) (m1 : m < 1) (hκ : κ = 1 / √m) :
    κ / 2 * ∫ θ in arccos s..arccos (-s), swung (fun u => 1 / (u + κ)) (-m) 0 1 θ =
      ∫ t in (0 : ℝ)..arcsin s, 1 / √(1 - m * sin t ^ 2) := by
  have r0 : 0 < √m := Real.sqrt_pos.2 m0
  have r1 : √m < 1 := by rw [Real.sqrt_lt' one_pos]; simpa using m1
  have k1 : 1 < κ := by rw [hκ, lt_div_iff₀ r0]; simpa using r1
  have kk : κ * κ * m = 1 := by rw [hκ]; field_simp; rw [Real.sq_sqrt m0.le]
  have X0 : ∀ θ, 0 < 1 - m * cos θ ^ 2 := fun θ => by nlinarith [cos_sq_le_one θ]
  have d1 : ∀ θ, cos θ + κ ≠ 0 := fun θ => by nlinarith [neg_one_le_cos θ]
  have d2 : ∀ θ, κ - cos θ ≠ 0 := fun θ => by nlinarith [cos_le_one θ]
  have cf : Continuous (swung (fun u => 1 / (u + κ)) (-m) 0 1) := by
    unfold swung; exact Continuous.mul (continuous_const.div (continuous_cos.add continuous_const) d1) (by fun_prop)
  have cg : Continuous (swung (fun u => 1 / (κ - u)) (-m) 0 1) := by
    unfold swung; exact Continuous.mul (continuous_const.div (continuous_const.sub continuous_cos) d2) (by fun_prop)
  -- From the other side the weight is `1 / (κ - u)`; the two together give `2 κ m` over the square root.
  have flip := swung_flip (W := fun u => 1 / (u + κ)) (W' := fun u => 1 / (κ - u)) (σ := 1)
    (fun u => by rw [one_mul]; congr 1; ring) (-m) 0 1 (-s) s
  rw [one_mul, neg_neg, neg_zero] at flip
  have sum : ∀ θ, swung (fun u => 1 / (u + κ)) (-m) 0 1 θ + swung (fun u => 1 / (κ - u)) (-m) 0 1 θ =
      2 * κ * m * (1 / √(1 - m * cos θ ^ 2)) := fun θ => by
    simp only [swung]
    rw [show -m * cos θ ^ 2 + 0 * cos θ + 1 = 1 - m * cos θ ^ 2 by ring]
    have rr := Real.sq_sqrt (X0 θ).le
    have q0 := Real.sqrt_pos.2 (X0 θ)
    have e1 := d1 θ; have e2 := d2 θ
    generalize √(1 - m * cos θ ^ 2) = R at *
    generalize cos θ = c at *
    field_simp
    linear_combination (2 * κ) * rr - 2 * κ * kk
  have two : 2 * ∫ θ in arccos s..arccos (-s), swung (fun u => 1 / (u + κ)) (-m) 0 1 θ =
      2 * κ * m * ∫ θ in arccos s..arccos (-s), 1 / √(1 - m * cos θ ^ 2) := by
    rw [two_mul]; nth_rewrite 2 [← flip]
    rw [← intervalIntegral.integral_add (cf.intervalIntegrable _ _) (cg.intervalIntegrable _ _),
      ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun θ _ => sum θ
  have ar := about_right (f := fun c => 1 / √(1 - m * c)) (continuousOn_const.div
    (Continuous.continuousOn (by fun_prop)) fun c hc => (Real.sqrt_pos.2 (by nlinarith [hc.2])).ne') s
  linear_combination (κ / 4) * two + (κ * κ * m / 2) * ar + (∫ t in (0 : ℝ)..arcsin s, 1 / √(1 - m * sin t ^ 2)) * kk

/-- The integral `∫ dt / cos t` from 0 to an angle below the right angle. -/
theorem integral_sec {φ : ℝ} (φ0 : 0 ≤ φ) (φ1 : φ < π / 2) :
    ∫ t in (0 : ℝ)..φ, 1 / √(1 - 1 * sin t ^ 2) = log ((1 + sin φ) / cos φ) := by
  have cpos : ∀ t ∈ Set.uIcc 0 φ, 0 < cos t := fun t ht => by
    rw [Set.uIcc_of_le φ0] at ht; exact cos_pos_of_mem_Ioo ⟨by linarith [ht.1, pi_pos], by linarith [ht.2]⟩
  have spos : ∀ t ∈ Set.uIcc 0 φ, 0 ≤ sin t := fun t ht => by
    rw [Set.uIcc_of_le φ0] at ht; exact sin_nonneg_of_nonneg_of_le_pi ht.1 (by linarith [ht.2, pi_pos])
  rw [intervalIntegral.integral_congr (g := fun t => 1 / cos t) fun t ht => by
    simp only [one_mul]; rw [← cos_sq', Real.sqrt_sq (cpos t ht).le]]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => log ((1 + sin t) / cos t))]
  · simp
  · intro t ht
    have c0 := cpos t ht
    have s0 := spos t ht
    have d := (((hasDerivAt_sin t).const_add 1).div (hasDerivAt_cos t) c0.ne').log (div_pos (by linarith) c0).ne'
    refine d.congr_deriv ?_
    have sc := sin_sq_add_cos_sq t
    simp only [Pi.div_apply]
    have : 1 + sin t ≠ 0 := by linarith
    field_simp
    linear_combination sc
  · exact (continuousOn_const.div continuousOn_cos fun t ht => (cpos t ht).ne').intervalIntegrable

/-- `Val.firstKind` is Legendre's `F(φ, m)`, the integral `∫ dt / √(1 - m sin² t)` from 0 to the angle whose sine is
`s`, for `0 ≤ m ≤ 1` and `0 ≤ s < 1`. -/
theorem firstKind_spec {m s : Surd} (fm : m.Fit) (fs : s.Fit) (s0 : 0 ≤ s.val) (s1 : s.val < 1) (m0 : 0 ≤ m.val)
    (m1 : m.val ≤ 1) {v : Val} (e : Val.firstKind m s = .ok v) :
    v.Eq (∫ t in (0 : ℝ)..arcsin s.val, 1 / √(1 - m.val * sin t ^ 2)) := by
  have em : m.Eq m.val := ⟨fm, rfl⟩
  have es : s.Eq s.val := ⟨fs, rfl⟩
  unfold Val.firstKind at e
  dsimp only at e
  by_cases z : m.isZero = true
  · rw [if_pos z] at e; cases (Except.ok.inj e)
    have m00 := em.isZero.1 z
    have := ((eqOf (1 / 2)).form.mul Val.pi_spec).sub (acos_eq es (by linarith) s1.le)
    convert this using 1
    simp [m00, arcsin_eq_pi_div_two_sub_arccos]; ring
  rw [if_neg z] at e
  have mz : m.val ≠ 0 := fun k => z (em.isZero.2 k)
  by_cases o : (1 - m).isZero = true
  · rw [if_pos o] at e
    have m11 : m.val = 1 := by have := (Swing.one_eq.sub em).isZero.1 o; linarith
    obtain ⟨w, hw, e⟩ := root_run (Swing.one_eq.sub (es.mul es)) e
    cases (Except.ok.inj e)
    have w0 : 0 < √(1 - s.val * s.val) := Real.sqrt_pos.2 (by nlinarith)
    have w1 : √(1 - s.val * s.val) ≤ 1 := Real.sqrt_le_one.mpr (by nlinarith)
    have hi : w.inv.Eq (√(1 - s.val * s.val))⁻¹ := ⟨(Surd.inv_spec hw.1).1, by rw [(Surd.inv_spec hw.1).2, hw.2]⟩
    have := acosh_eq hi (one_le_inv_iff₀.2 ⟨w0, w1⟩)
    convert this using 1
    have φ1 : arcsin s.val < π / 2 := by
      rw [← arcsin_one]; exact arcsin_lt_arcsin (by linarith) s1 le_rfl
    rw [m11, integral_sec (arcsin_nonneg.2 s0) φ1, sin_arcsin (by linarith) s1.le, cos_arcsin]
    unfold arcosh
    congr 1
    have rr := Real.sq_sqrt (show 0 ≤ 1 - s.val * s.val by nlinarith)
    rw [show 1 - s.val ^ 2 = 1 - s.val * s.val by ring, inv_pow, rr]
    have ne : 1 - s.val * s.val ≠ 0 := by nlinarith
    have ne' : 1 - s.val ^ 2 ≠ 0 := by nlinarith
    rw [show (1 - s.val * s.val)⁻¹ - 1 = (s.val / √(1 - s.val * s.val)) ^ 2 by rw [div_pow, rr]; field_simp; ring,
      Real.sqrt_sq (div_nonneg s0 w0.le)]
    field_simp
  rw [if_neg o] at e
  have m1' : m.val < 1 := lt_of_le_of_ne m1 fun k => o ((Swing.one_eq.sub em).isZero.2 (by linarith))
  have m0' : 0 < m.val := lt_of_le_of_ne m0 (Ne.symm mz)
  obtain ⟨ρ, hρ, e⟩ := root_run em e
  have hk : ρ.inv.Eq (1 / √m.val) := ⟨(Surd.inv_spec hρ.1).1, by rw [(Surd.inv_spec hρ.1).2, hρ.2, one_div]⟩
  cases ew : Val.swing (.«over» ρ.inv) (-m) 0 1 (-s) s with
  | error _ => rw [ew] at e; simp [bind, Except.bind] at e
  | ok w =>
  rw [ew] at e; dsimp only [bind, Except.bind, pure, Except.pure] at e; cases (Except.ok.inj e)
  have r0 : 0 < √m.val := Real.sqrt_pos.2 m0'
  have r1 : √m.val < 1 := by rw [Real.sqrt_lt' one_pos]; simpa using m1'
  have k1 : 1 < 1 / √m.val := by rw [lt_div_iff₀ r0]; simpa using r1
  have ns := es.neg
  have S := swing_spec em.neg.1 Swing.zero_eq.1 Swing.one_eq.1 ns.1 fs (by rw [ns.2]; linarith) (by rw [ns.2]; linarith)
    s1.le (fun k h => by cases h; exact ⟨hk.1, by rw [hk.2, abs_of_pos (by linarith)]; exact k1⟩) (fun u hu => by
      rw [em.neg.2, Swing.zero_eq.2, Swing.one_eq.2]; rw [ns.2] at hu
      have : u ^ 2 ≤ 1 := by nlinarith [hu.1, hu.2]
      nlinarith) ew
  rw [em.neg.2, Swing.zero_eq.2, Swing.one_eq.2, ns.2] at S
  have := (hk.div (eqNat 2)).form.mul S
  convert this using 1
  rw [← first_kind_real m0' m1' (κ := 1 / √m.val) rfl]
  have wv : (Weight.«over» ρ.inv).val = fun u => 1 / (u + 1 / √m.val) := by funext u; simp only [Weight.val, hk.2]
  rw [wv]

end LeanKernel
