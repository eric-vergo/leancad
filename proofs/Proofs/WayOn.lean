import Proofs.Crossed

/-!
# Tangents where the two branches of an intersection curve meet

This file proves that `Along.wayOn` gives the one-sided tangents of an intersection curve on a cylinder at a point
where its two branches meet. There the radicand `D = p cos² θ + q cos θ + r` and its derivative both vanish, so near
`θ₀` the square root `√D` behaves like `g |θ - θ₀|` with `g² = D''/2`. Its one-sided derivative is `g` after `θ₀` and
`-g` before it.

## Main statements

* `LeanKernel.under_split`: at a double root, `D` is `4 sin² ((θ - θ₀)/2)` times a function smooth through `θ₀`.
* `LeanKernel.sqrt_under_sides`: the one-sided derivatives of `√D` at a double root are `g` and `-g`.
* `LeanKernel.wayOn_spec`: each coordinate of the vector `Along.wayOn` gives is the one-sided derivative of that
  coordinate along the branch.

## Tags

intersection curve, double root, one-sided derivative, tangent, cylinder
-/

namespace LeanKernel
open Real Set

/-- At a double root `θ₀`, the radicand is `4 sin² ((θ - θ₀)/2)` times a function that is smooth through `θ₀`. -/
theorem under_split {p q r θ₀ : ℝ} (D0 : p * cos θ₀ * cos θ₀ + q * cos θ₀ + r = 0)
    (D'0 : (2 * p * cos θ₀ + q) * sin θ₀ = 0) (θ : ℝ) :
    p * cos θ * cos θ + q * cos θ + r =
      4 * sin ((θ - θ₀) / 2) ^ 2 * (p * sin ((θ + θ₀) / 2) ^ 2 - (2 * p * cos θ₀ + q) * cos θ₀ / 2) := by
  obtain ⟨t, rfl⟩ : ∃ t, θ = θ₀ + 2 * t := ⟨(θ - θ₀) / 2, by ring⟩
  rw [show (θ₀ + 2 * t - θ₀) / 2 = t by ring, show (θ₀ + 2 * t + θ₀) / 2 = θ₀ + t by ring, cos_add, cos_two_mul, sin_two_mul,
    sin_add]
  have P := sin_sq_add_cos_sq t
  have P0 := sin_sq_add_cos_sq θ₀
  have hr : r = -(p * cos θ₀ * cos θ₀ + q * cos θ₀) := by linarith
  subst hr
  have hu : cos θ₀ * (2 * cos t ^ 2 - 1) - sin θ₀ * (2 * sin t * cos t) =
      cos θ₀ - 2 * sin t * (sin θ₀ * cos t + cos θ₀ * sin t) := by linear_combination (2 * cos θ₀) * P
  rw [hu]
  linear_combination (-2 * sin t * cos t) * D'0

/-- When the radicand `D` and its derivative vanish at `θ₀`, and `g² = D''/2` is positive, `√D` has right derivative `g`
and left derivative `-g` at `θ₀`. -/
theorem sqrt_under_sides {p q r θ₀ g : ℝ} (D0 : p * cos θ₀ * cos θ₀ + q * cos θ₀ + r = 0)
    (D'0 : (2 * p * cos θ₀ + q) * sin θ₀ = 0) (hg : 0 < g)
    (hg2 : g ^ 2 = (2 * p * sin θ₀ ^ 2 - (2 * p * cos θ₀ + q) * cos θ₀) / 2) :
    HasDerivWithinAt (fun θ => √(p * cos θ * cos θ + q * cos θ + r)) g (Ici θ₀) θ₀ ∧
    HasDerivWithinAt (fun θ => √(p * cos θ * cos θ + q * cos θ + r)) (-g) (Iic θ₀) θ₀ := by
  set L := 2 * p * cos θ₀ + q
  let G := fun θ : ℝ => p * sin ((θ + θ₀) / 2) ^ 2 - L * cos θ₀ / 2
  have G0 : G θ₀ = g ^ 2 := by
    simp only [G, show (θ₀ + θ₀) / 2 = θ₀ by ring]; rw [hg2]; ring
  have Gp : 0 < G θ₀ := by rw [G0]; positivity
  have dS : HasDerivAt (fun θ => sin ((θ + θ₀) / 2)) (cos ((θ₀ + θ₀) / 2) * (1 / 2)) θ₀ :=
    (Real.hasDerivAt_sin _).comp θ₀ (((hasDerivAt_id θ₀).add_const θ₀).div_const 2)
  have dG : HasDerivAt G (p * (2 * sin ((θ₀ + θ₀) / 2) * (cos ((θ₀ + θ₀) / 2) * (1 / 2)))) θ₀ := by
    have := ((dS.pow 2).const_mul p).sub_const (L * cos θ₀ / 2)
    convert this using 1; simp
  have dR := dG.sqrt Gp.ne'
  have ds : HasDerivAt (fun θ => 2 * sin ((θ - θ₀) / 2)) (2 * (cos ((θ₀ - θ₀) / 2) * (1 / 2))) θ₀ :=
    ((Real.hasDerivAt_sin _).comp θ₀ (((hasDerivAt_id θ₀).sub_const θ₀).div_const 2)).const_mul 2
  have sg : √(G θ₀) = g := by rw [G0, Real.sqrt_sq hg.le]
  have prod := ds.mul dR
  have split : ∀ θ, √(p * cos θ * cos θ + q * cos θ + r) = √(4 * sin ((θ - θ₀) / 2) ^ 2) * √(G θ) := fun θ => by
    rw [under_split D0 D'0 θ, Real.sqrt_mul (by positivity)]
  have at0 : √(p * cos θ₀ * cos θ₀ + q * cos θ₀ + r) = 0 := by rw [D0, Real.sqrt_zero]
  have val : 2 * (cos ((θ₀ - θ₀) / 2) * (1 / 2)) * √(G θ₀) + 2 * sin ((θ₀ - θ₀) / 2) * (p * (2 * sin ((θ₀ + θ₀) / 2) *
      (cos ((θ₀ + θ₀) / 2) * (1 / 2))) / (2 * √(G θ₀))) = g := by
    simp only [sub_self, zero_div, cos_zero, sin_zero, sg]; ring
  constructor
  · rw [← val]
    refine prod.hasDerivWithinAt.congr_of_eventuallyEq ?_ (by simp [at0])
    filter_upwards [Ico_mem_nhdsGE (show θ₀ < θ₀ + 2 * π by linarith [pi_pos])] with θ h
    rw [split θ]
    have : 0 ≤ sin ((θ - θ₀) / 2) := sin_nonneg_of_nonneg_of_le_pi (by linarith [h.1]) (by linarith [h.2])
    rw [show 4 * sin ((θ - θ₀) / 2) ^ 2 = (2 * sin ((θ - θ₀) / 2)) ^ 2 by ring, Real.sqrt_sq (by linarith)]
    rfl
  · have prod' := prod.neg
    rw [show -g = -(2 * (cos ((θ₀ - θ₀) / 2) * (1 / 2)) * √(G θ₀) + 2 * sin ((θ₀ - θ₀) / 2) * (p * (2 * sin ((θ₀ + θ₀) / 2) *
      (cos ((θ₀ + θ₀) / 2) * (1 / 2))) / (2 * √(G θ₀)))) by rw [val]]
    refine prod'.hasDerivWithinAt.congr_of_eventuallyEq ?_ (by simp [at0])
    filter_upwards [Ioc_mem_nhdsLE (show θ₀ - 2 * π < θ₀ by linarith [pi_pos])] with θ h
    rw [split θ]
    have : sin ((θ - θ₀) / 2) ≤ 0 := sin_nonpos_of_nonpos_of_neg_pi_le (by linarith [h.2]) (by linarith [h.1])
    rw [show 4 * sin ((θ - θ₀) / 2) ^ 2 = (-(2 * sin ((θ - θ₀) / 2))) ^ 2 by ring, Real.sqrt_sq (by linarith)]
    simp only [Pi.neg_apply, Pi.mul_apply]; ring

/-- The one-sided derivative of a coordinate of an intersection curve on a cylinder, at a point where its branches meet.
On the branch `σ √D`, after `θ₀` when `sd` holds and before it otherwise, the coordinate changes by `-e sin + f cos`
around the axis, and along `k` by the derivative `m'` of the mean plus `σ g` after `θ₀` or `-σ g` before it. -/
theorem wayOn_coord {a : Along} {p q r : Surd} (hr : a.root = some (p, q, r)) {φ : ℝ}
    (D0 : a.underAt (cos φ) = 0) (D'0 : (2 * p.val * cos φ + q.val) * sin φ = 0) {g : ℝ} (hg : 0 < g)
    (hg2 : g ^ 2 = (2 * p.val * sin φ ^ 2 - (2 * p.val * cos φ + q.val) * cos φ) / 2) (σ : ℝ) (c e f k : Surd) (sd : Bool) :
    HasDerivWithinAt (a.coordAt c e f k σ)
      (-e.val * sin φ + f.val * cos φ + k.val * (a.mean.2.2.1.val * cos φ - a.mean.2.1.val * sin φ +
        2 * (a.mean.2.2.2.2.1.val - a.mean.2.2.2.1.val) * cos φ * sin φ +
        a.mean.2.2.2.2.2.val * (cos φ * cos φ - sin φ * sin φ) + (if sd then σ * g else -(σ * g))))
      (if sd then Ici φ else Iic φ) φ := by
  obtain ⟨c0, kk, e0, f0, ⟨n, mx, my, xx, yy, xy⟩, root, flare⟩ := a
  cases hr
  have U : ∀ x, Along.underAt ⟨c0, kk, e0, f0, (n, mx, my, xx, yy, xy), some (p, q, r), flare⟩ x = p.val * x * x + q.val * x + r.val :=
    fun x => rfl
  rw [U] at D0
  obtain ⟨R1, R2⟩ := sqrt_under_sides D0 D'0 hg hg2
  have hc := Real.hasDerivAt_cos φ
  have hs := Real.hasDerivAt_sin φ
  have dM := HasDerivAt.add (HasDerivAt.add (HasDerivAt.add (HasDerivAt.add (HasDerivAt.const_add n.val
    (HasDerivAt.const_mul mx.val hc)) (HasDerivAt.const_mul my.val hs))
    (HasDerivAt.mul (HasDerivAt.const_mul xx.val hc) hc)) (HasDerivAt.mul (HasDerivAt.const_mul yy.val hs) hs))
    (HasDerivAt.mul (HasDerivAt.const_mul xy.val hc) hs)
  have base := HasDerivAt.add (HasDerivAt.const_add c.val (HasDerivAt.const_mul e.val hc)) (HasDerivAt.const_mul f.val hs)
  cases sd
  · have all := (base.hasDerivWithinAt (s := Iic φ)).add ((dM.hasDerivWithinAt.add (R2.const_mul σ)).const_mul k.val)
    convert all using 1
    · funext x; simp only [Along.coordAt, Along.meanAt, U, Pi.add_apply, Pi.mul_apply]
    · simp only [Bool.false_eq_true, ite_false]; ring
    · simp
  · have all := (base.hasDerivWithinAt (s := Ici φ)).add ((dM.hasDerivWithinAt.add (R1.const_mul σ)).const_mul k.val)
    convert all using 1
    · funext x; simp only [Along.coordAt, Along.meanAt, U, Pi.add_apply, Pi.mul_apply]
    · simp only [ite_true]; ring
    · simp

/-- Where the two branches of an intersection curve on a cylinder meet, `Along.wayOn` gives the one-sided tangent. At an
angle where the radicand and its derivative vanish and `g² = D''/2` is positive, each coordinate of the vector it gives
is `σ` times the one-sided derivative of that coordinate on the branch `σ √D`, after the point when `sd` holds and
before it otherwise. As with `Along.way` elsewhere (`way_spec`), it points counter-clockwise on the higher root and
clockwise on the lower. -/
theorem wayOn_spec {a : Along} (ha : a.Fit) (hf : a.flare = none) {p q r : Surd} (hr : a.root = some (p, q, r)) {x y : Surd}
    (hx : x.Fit) (hy : y.Fit) {φ : ℝ} (cx : cos φ = x.val) (sy : sin φ = y.val) (D0 : a.underAt x.val = 0)
    (D'0 : (2 * p.val * x.val + q.val) * y.val = 0) (G0 : 0 < (2 * p.val * y.val ^ 2 - (2 * p.val * x.val + q.val) * x.val) / 2)
    {high sd : Bool} {v : P3} (h : a.wayOn x y high (some sd) = some v) :
    let σ : ℝ := if high then 1 else -1
    ∀ i : Fin 3, let pick := fun (u : P3) => match i with | 0 => u.x | 1 => u.y | 2 => u.z
      HasDerivWithinAt (a.coordAt (pick a.c) (pick a.e) (pick a.f) (pick a.k) σ) (σ * (pick v).val) (if sd then Ici φ else Iic φ) φ := by
  intro σ i pick
  have σσ : σ * σ = 1 := by simp only [σ]; split <;> norm_num
  set g := √((2 * p.val * y.val ^ 2 - (2 * p.val * x.val + q.val) * x.val) / 2)
  have hg : 0 < g := Real.sqrt_pos.2 G0
  have hg2 : g ^ 2 = (2 * p.val * sin φ ^ 2 - (2 * p.val * cos φ + q.val) * cos φ) / 2 := by
    rw [Real.sq_sqrt G0.le, cx, sy]
  have W := wayOn_coord hr (by rw [cx]; exact D0) (by rw [cx, sy]; exact D'0) hg hg2 σ (pick a.c) (pick a.e) (pick a.f) (pick a.k) sd
  convert W using 1
  -- We compute the vector that `wayOn` gives.
  obtain ⟨c0, kk, e0, f0, ⟨n, mx, my, xx, yy, xy⟩, root, flare⟩ := a
  cases hr; cases hf
  obtain ⟨hc, hk, he, hf', h1, h2, h3, h4, h5, h6, hr', hh⟩ := ha
  obtain ⟨fp, fq, fr⟩ := hr' p q r rfl
  have X : x.Eq x.val := ⟨hx, rfl⟩
  have Y : y.Eq y.val := ⟨hy, rfl⟩
  have P : p.Eq p.val := ⟨fp, rfl⟩
  have Q : q.Eq q.val := ⟨fq, rfl⟩
  have U := (((P.mul X).mul X).add (Q.mul X)).add (show r.Eq _ from ⟨fr, rfl⟩)
  have D' := (((eqNat 2).mul P).mul X).add Q |>.neg.mul Y
  have z1 : (p * x * x + q * x + r).isZero = true := (Surd.isZero_spec U.1).2 (U.2.trans D0)
  have z2 : (-(2 * p * x + q) * y).isZero = true := (Surd.isZero_spec D'.1).2 (by rw [D'.2]; linear_combination (-1 : ℝ) * D'0)
  have Gq := (((((eqNat 2).mul P).mul Y).mul Y).sub (((((eqNat 2).mul P).mul X).add Q).mul X)).div (eqNat 2)
  unfold Along.wayOn at h
  simp only [Along.under, z1, z2, Bool.and_true, Bool.not_true, Bool.false_eq_true, if_false, Option.bind_eq_bind] at h
  cases hw : ((2 * p * y * y - (2 * p * x + q) * x) / 2).root? with
  | none => rw [hw] at h; cases h
  | some w =>
    obtain ⟨fw, vw, _⟩ := Surd.root_spec Gq.1 hw
    rw [hw] at h
    simp only [Option.bind_some, Along.level, Option.pure_def, Option.some.injEq] at h
    subst h
    have Wg : w.Eq g := ⟨fw, by rw [vw, Gq.2]; simp only [g]; ring_nf⟩
    have M' := (((((show my.Eq _ from ⟨h3, rfl⟩).mul X).sub ((show mx.Eq _ from ⟨h2, rfl⟩).mul Y)).add
      ((((eqNat 2).mul ((show yy.Eq _ from ⟨h5, rfl⟩).sub (show xx.Eq _ from ⟨h4, rfl⟩))).mul X).mul Y)).add
      ((show xy.Eq _ from ⟨h6, rfl⟩).mul ((X.mul X).sub (Y.mul Y))))
    have comp : ∀ {e f k : Surd}, e.Fit → f.Fit → k.Fit →
        σ * (if high then (-y * e + x * f) + (my * x - mx * y + 2 * (yy - xx) * x * y + xy * (x * x - y * y) +
          (if (sd == high) = true then w else -w)) * k
         else -((-y * e + x * f) + (my * x - mx * y + 2 * (yy - xx) * x * y + xy * (x * x - y * y) +
          (if (sd == high) = true then w else -w)) * k)).val =
        -e.val * sin φ + f.val * cos φ + k.val * (my.val * cos φ - mx.val * sin φ + 2 * (yy.val - xx.val) * cos φ * sin φ +
          xy.val * (cos φ * cos φ - sin φ * sin φ) + (if sd then σ * g else -(σ * g))) := by
      intro e f k fe ff fk
      rw [cx, sy]
      have T := (Y.neg.mul ⟨fe, rfl⟩).add (X.mul ⟨ff, rfl⟩)
      cases high <;> cases sd
      · have V := (T.add ((M'.add Wg).mul ⟨fk, rfl⟩)).neg
        simp only [σ, Bool.false_eq_true, ite_false, beq_self_eq_true, ite_true] at V ⊢
        rw [V.2]; ring
      · have V := (T.add ((M'.add Wg.neg).mul ⟨fk, rfl⟩)).neg
        simp only [σ, Bool.false_eq_true, ite_false, ite_true] at V ⊢
        simp only [show (true == false) = false from rfl, Bool.false_eq_true, ite_false] at ⊢
        rw [V.2]; ring
      · have V := T.add ((M'.add Wg.neg).mul ⟨fk, rfl⟩)
        simp only [σ, Bool.false_eq_true, ite_false, ite_true] at V ⊢
        simp only [show (false == true) = false from rfl, Bool.false_eq_true, ite_false] at ⊢
        rw [V.2]; ring
      · have V := T.add ((M'.add Wg).mul ⟨fk, rfl⟩)
        simp only [σ, ite_true, beq_self_eq_true] at V ⊢
        rw [V.2]; ring
    fin_cases i <;> cases high
    · exact comp he.1 hf'.1 hk.1
    · exact comp he.1 hf'.1 hk.1
    · exact comp he.2.1 hf'.2.1 hk.2.1
    · exact comp he.2.1 hf'.2.1 hk.2.1
    · exact comp he.2.2 hf'.2.2 hk.2.2
    · exact comp he.2.2 hf'.2.2 hk.2.2

end LeanKernel
