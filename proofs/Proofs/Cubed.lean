import Proofs.Trough
import Proofs.Over

/-!
# Integrals along an edge of a cubic cylinder

In this file we prove that `Face.heightCubed` computes, along an edge on a cubic cylinder, three integrals of the
height above the cross-section's plane: with respect to the cross-section's parameter `t`, with respect to twice the
area that the cross-section sweeps, and with respect to the arc length. The last is given only where the squared speed
is a perfect square, so that the length needs no square root. The kernel uses these integrals to measure faces on
cubic cylinders exactly.

## Main statements

* `LeanKernel.Poly.mul_row`: `Poly.mul` is polynomial multiplication, also when the first factor has trailing zeros.
* `LeanKernel.heightCubed_cube`: the three integrals `Face.heightCubed` returns on a cubic edge.

## Tags

cubic cylinder, cubic curve, line integral, swept area, arc length
-/

namespace LeanKernel
open Real Set

/-- `Poly.mul` is polynomial multiplication, also when the first factor has trailing zero coefficients. -/
theorem Poly.mul_row {p q : Poly} (hp : Poly.FitRow p.c) (hq : q.Fit) : (p.mul q).Fit ∧ (p.mul q).real = p.real * q.real := by
  unfold Poly.mul Poly.real
  have := hp
  generalize p.c = l at this
  induction l with
  | nil => exact ⟨Poly.fit_nil, by simp⟩
  | cons a l ih =>
    have i := ih this.tail
    have s := Poly.shift_spec i.1
    have k := Poly.scale_spec this.head hq
    have r := Poly.add_spec k.1 s.1
    rw [List.foldr_cons]
    refine ⟨r.1, r.2.trans ?_⟩
    rw [k.2, s.2, Poly.row_cons]
    change _ + Polynomial.X * Poly.row _ = _
    rw [i.2]; unfold Poly.real; ring

/-- The value of a polynomial of degree at most three. -/
theorem row4 (a0 a1 a2 a3 : Surd) (t : ℝ) :
    (Poly.row [a0, a1, a2, a3]).eval t = a0.val + a1.val * t + a2.val * t ^ 2 + a3.val * t ^ 3 := by
  simp only [Poly.row_cons, Poly.row_nil, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul,
    Polynomial.eval_X, Polynomial.eval_zero]; ring

/-- Four well-formed coefficients form a well-formed row. -/
theorem fitRow4 {a0 a1 a2 a3 : Surd} (h0 : a0.Fit) (h1 : a1.Fit) (h2 : a2.Fit) (h3 : a3.Fit) :
    Poly.FitRow [a0, a1, a2, a3] := fun x m => by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl | rfl | rfl <;> assumption

/-- The integrals `Face.heightCubed` returns on an edge `o + t² v' + (t³ + k t) w'` of the cubic cylinder given by
`v` and `w`. The first is the integral of the height `H t` above `c` along the axis with respect to `t`, with the sign
of the direction in which the cross-section's `t` runs relative to the surface's. The second is the integral with
respect to twice the swept area, `H t (t⁴ - k t²)` times the area spanned by the projected vectors `V` and `W`. The
third, given when the kernel finds the squared speed to be a perfect square, is the integral of the height with
respect to the arc length of the cross-section. -/
theorem heightCubed_cube {c v w o v' w' : P3} {k a b : Surd} {e : Coedge} {x y : Surd} {z : Option Surd}
    (hc : c.Fit) (hv : v.Fit) (hw : w.Fit) (ho : o.Fit) (hv' : v'.Fit) (hw' : w'.Fit) (hk : k.Fit) (ha : a.Fit)
    (hb : b.Fit) (hg : e.edge.curve = .cube o v' w' k) (he : e.edge.ends = some (.t a, .t b))
    (h : Face.heightCubed c v w e = .ok (x, y, z)) :
    let A := v.real.cross w.real
    let up := V3.smul (√(A.dot A))⁻¹ A
    let H := fun t : ℝ => up.dot (o.real + V3.smul (t ^ 2) v'.real + V3.smul (t ^ 3 + k.val * t) w'.real - c.real)
    let V := v'.real - V3.smul (up.dot v'.real) up
    let W := w'.real - V3.smul (up.dot w'.real) up
    let way : ℝ := (if e.fwd then 1 else -1) * (SignType.sign (W.dot w.real) : ℝ)
    x.val = way * ∫ t in a.val..b.val, H t ∧
      y.val = (if e.fwd then 1 else -1) * (V.cross W).dot up * ∫ t in a.val..b.val, H t * (t ^ 4 - k.val * t ^ 2) ∧
      ∀ L, z = some L → L.val = way * ∫ t in a.val..b.val, H t *
        √((V3.smul (2 * t) V + V3.smul (3 * t ^ 2 + k.val) W).dot (V3.smul (2 * t) V + V3.smul (3 * t ^ 2 + k.val) W)) := by
  intro A up H V W way
  have D : ∀ {p q : P3}, p.Fit → q.Fit → (V3.dot p q).Eq (p.real.dot q.real) := fun hp hq => ⟨fit_dot hp hq, real_dot hp hq⟩
  unfold Face.heightCubed at h
  rw [hg, he] at h
  simp only [Bool.false_eq_true, ite_false] at h
  obtain ⟨r, er, -, h⟩ := root_run' (D (fit_cross hv hw) (fit_cross hv hw)) h
  rw [real_cross hv hw] at er
  have ri : r.inv.Eq (√(A.dot A))⁻¹ := ⟨(Surd.inv_spec er.1).1, by rw [(Surd.inv_spec er.1).2, er.2]⟩
  set U := V3.smul r.inv (V3.cross v w) with hU
  have fU : U.Fit := fit_smul ri.1 (fit_cross hv hw)
  have rU : U.real = up := by rw [hU, real_smul ri.1 (fit_cross hv hw), ri.2, real_cross hv hw]
  have EU : ∀ {X : P3}, X.Fit → (U.dot X).Eq (up.dot X.real) := fun hX => by rw [← rU]; exact D fU hX
  set Vs := v' - V3.smul (U.dot v') U with hVs
  set Ws := w' - V3.smul (U.dot w') U with hWs
  have fV : Vs.Fit := fit_sub3 hv' (fit_smul (EU hv').1 fU)
  have fW : Ws.Fit := fit_sub3 hw' (fit_smul (EU hw').1 fU)
  have rV : Vs.real = V := by rw [hVs, real_sub3, real_smul (EU hv').1 fU, (EU hv').2, rU]
  have rW : Ws.real = W := by rw [hWs, real_sub3, real_smul (EU hw').1 fU, (EU hw').2, rU]
  -- The height above `c`, as a polynomial in `t`.
  have f0 := EU (fit_sub3 ho hc)
  have f1 := (show k.Eq k.val from ⟨hk, rfl⟩).mul (EU hw')
  have f2 := EU hv'
  have f3 := EU hw'
  rw [real_sub3] at f0
  have row := fitRow4 f0.1 f1.1 f2.1 f3.1
  have Hp : ∀ t, (Poly.real ⟨[U.dot (o - c), k * U.dot w', U.dot v', U.dot w']⟩).eval t = H t := fun t => by
    simp only [Poly.real, row4, f0.2, f1.2, f2.2, f3.2, H]
    simp only [V3.dot, V3.smul, add_x, add_y, add_z, sub_x, sub_y, sub_z]; ring
  have O := Poly.over_spec row ha hb
  simp only [Hp] at O
  have F : ∀ (s : Bool), (if s = true then (1 : Surd) else -1).Eq (if s = true then 1 else -1) := fun s => by
    cases s
    · exact Swing.one_eq.neg
    · exact Swing.one_eq
  have sgW : (Surd.ofRat ↑(V3.dot Ws w).sign).Eq (SignType.sign (W.dot w.real) : ℝ) := by
    refine ⟨Surd.fit_ofRat _, ?_⟩
    rw [Surd.val_ofRat, Surd.sign_spec (fit_dot fW hw), real_dot fW hw, rW]
    generalize SignType.sign (W.dot w.real) = s; cases s <;> simp
  have WAY := (F e.fwd).mul sgW
  -- The integral with respect to the swept area.
  have Q2 : Poly.Fit ⟨[0, 0, -k, 0, 1]⟩ := ⟨fun x m => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at m
      rcases m with rfl | rfl | rfl | rfl | rfl
      · exact Poly.fit_zero
      · exact Poly.fit_zero
      · exact (Surd.neg_fit hk).1
      · exact Poly.fit_zero
      · exact Poly.fit_one,
    fun x m => by simp at m; rw [← m, Swing.one_eq.2]; norm_num⟩
  have M2 := Poly.mul_row row Q2
  have O2 := Poly.over_spec M2.1.1 ha hb
  rw [M2.2] at O2
  have q2v : ∀ t, (Poly.real ⟨[0, 0, -k, 0, 1]⟩).eval t = t ^ 4 - k.val * t ^ 2 := fun t => by
    simp only [Poly.real, Poly.row_cons, Poly.row_nil, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul,
      Polynomial.eval_X, Polynomial.eval_zero, Poly.val_zero, Surd.val_neg, Swing.one_eq.2]; ring
  simp only [Polynomial.eval_mul, Hp, q2v] at O2
  have CR := (D (fit_cross fV fW) fU)
  rw [real_cross fV fW, rV, rW, rU] at CR
  have xv := WAY.mul (show Surd.Eq _ _ from ⟨O.1, O.2⟩)
  have yv := ((F e.fwd).mul CR).mul (show Surd.Eq _ _ from ⟨O2.1, O2.2⟩)
  -- The integral with respect to arc length, when the kernel finds the squared speed to be a perfect square.
  have eL := D fW fW
  have eX := D fW fV
  have eVV := D fV fV
  rw [rW] at eL; rw [rW, rV] at eX; rw [rV] at eVV
  have eP := ((eqNat 2).mul eX).div ((eqNat 3).mul eL)
  have eQ := (((((eqNat 6).mul (show k.Eq k.val from ⟨hk, rfl⟩)).mul eL).add ((eqNat 4).mul eVV)).div
    ((eqNat 9).mul eL) |>.sub (eP.mul eP)).div (eqNat 2)
  have len : ∀ L, (∃ r2 : Surd, r2.Eq √(W.dot W) ∧ L = (if e.fwd = true then 1 else -1) * Surd.ofRat ↑(V3.dot Ws w).sign *
        3 * r2 * ((Poly.mk [U.dot (o - c), k * U.dot w', U.dot v', U.dot w']).mul
          ⟨[((6 * k * V3.dot Ws Ws + 4 * V3.dot Vs Vs) / (9 * V3.dot Ws Ws) - 2 * V3.dot Ws Vs / (3 * V3.dot Ws Ws) *
            (2 * V3.dot Ws Vs / (3 * V3.dot Ws Ws))) / 2, 2 * V3.dot Ws Vs / (3 * V3.dot Ws Ws), 1]⟩).over a b) →
      (2 * k * V3.dot Ws Vs == 9 * V3.dot Ws Ws * (2 * V3.dot Ws Vs / (3 * V3.dot Ws Ws)) *
          (((6 * k * V3.dot Ws Ws + 4 * V3.dot Vs Vs) / (9 * V3.dot Ws Ws) - 2 * V3.dot Ws Vs / (3 * V3.dot Ws Ws) *
            (2 * V3.dot Ws Vs / (3 * V3.dot Ws Ws))) / 2) &&
        k * k == 9 * ((((6 * k * V3.dot Ws Ws + 4 * V3.dot Vs Vs) / (9 * V3.dot Ws Ws) - 2 * V3.dot Ws Vs / (3 * V3.dot Ws Ws) *
            (2 * V3.dot Ws Vs / (3 * V3.dot Ws Ws))) / 2)) *
          (((6 * k * V3.dot Ws Ws + 4 * V3.dot Vs Vs) / (9 * V3.dot Ws Ws) - 2 * V3.dot Ws Vs / (3 * V3.dot Ws Ws) *
            (2 * V3.dot Ws Vs / (3 * V3.dot Ws Ws))) / 2) &&
        decide ((2 * V3.dot Ws Vs / (3 * V3.dot Ws Ws) * (2 * V3.dot Ws Vs / (3 * V3.dot Ws Ws)) - 4 *
          (((6 * k * V3.dot Ws Ws + 4 * V3.dot Vs Vs) / (9 * V3.dot Ws Ws) - 2 * V3.dot Ws Vs / (3 * V3.dot Ws Ws) *
            (2 * V3.dot Ws Vs / (3 * V3.dot Ws Ws))) / 2)).sign ≤ 0)) = true →
      L.val = way * ∫ t in a.val..b.val, H t *
        √((V3.smul (2 * t) V + V3.smul (3 * t ^ 2 + k.val) W).dot (V3.smul (2 * t) V + V3.smul (3 * t ^ 2 + k.val) W)) := by
    rintro L ⟨r2, er2, rfl⟩ cond
    simp only [Bool.and_eq_true] at cond
    obtain ⟨⟨c1, c2⟩, c3⟩ := cond
    set P := 2 * W.dot V / (3 * W.dot W) with hP
    set Q := ((6 * k.val * W.dot W + 4 * V.dot V) / (9 * W.dot W) - P * P) / 2 with hQ
    have q1 : 2 * k.val * W.dot V = 9 * W.dot W * P * Q := by
      have := (Surd.beq_spec ((eqNat 2).mul ⟨hk, rfl⟩ |>.mul eX).1 ((((eqNat 9).mul eL).mul eP).mul eQ).1).1 c1
      rwa [((eqNat 2).mul ⟨hk, rfl⟩ |>.mul eX).2, ((((eqNat 9).mul eL).mul eP).mul eQ).2] at this
    have q2 : k.val * k.val = 9 * Q * Q := by
      have := (Surd.beq_spec ((show k.Eq k.val from ⟨hk, rfl⟩).mul ⟨hk, rfl⟩).1 (((eqNat 9).mul eQ).mul eQ).1).1 c2
      rwa [((show k.Eq k.val from ⟨hk, rfl⟩).mul ⟨hk, rfl⟩).2, (((eqNat 9).mul eQ).mul eQ).2] at this
    have q3 : P * P - 4 * Q ≤ 0 := by
      have := ((eP.mul eP).sub ((eqNat 4).mul eQ)).pos_iff
      simp only [decide_eq_true_eq] at c3
      exact not_lt.1 fun l => absurd (this.2 l) (not_lt.2 c3)
    have Qp : Poly.Fit ⟨[((6 * k * V3.dot Ws Ws + 4 * V3.dot Vs Vs) / (9 * V3.dot Ws Ws) - 2 * V3.dot Ws Vs / (3 * V3.dot Ws Ws) *
        (2 * V3.dot Ws Vs / (3 * V3.dot Ws Ws))) / 2, 2 * V3.dot Ws Vs / (3 * V3.dot Ws Ws), 1]⟩ := ⟨fun x m => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at m
        rcases m with rfl | rfl | rfl
        · exact eQ.1
        · exact eP.1
        · exact Poly.fit_one,
      fun x m => by simp at m; rw [← m, Swing.one_eq.2]; norm_num⟩
    have M := Poly.mul_row row Qp
    have OL := Poly.over_spec M.1.1 ha hb
    rw [M.2] at OL
    have qv : ∀ t, (Poly.real ⟨[((6 * k * V3.dot Ws Ws + 4 * V3.dot Vs Vs) / (9 * V3.dot Ws Ws) - 2 * V3.dot Ws Vs /
        (3 * V3.dot Ws Ws) * (2 * V3.dot Ws Vs / (3 * V3.dot Ws Ws))) / 2, 2 * V3.dot Ws Vs / (3 * V3.dot Ws Ws), 1]⟩).eval t =
        Q + P * t + t ^ 2 := fun t => by
      simp only [Poly.real, Poly.row_cons, Poly.row_nil, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul,
        Polynomial.eval_X, Polynomial.eval_zero, eQ.2, eP.2, Swing.one_eq.2]; ring
    simp only [Polynomial.eval_mul, Hp, qv] at OL
    have Lv := ((WAY.mul (eqNat 3)).mul er2).mul (show Surd.Eq _ _ from ⟨OL.1, OL.2⟩)
    rw [Lv.2]
    by_cases L0 : W.dot W = 0
    · have W0 : W.dot w.real = 0 := by
        obtain ⟨z1, z2, z3⟩ := dot_self.1 L0; simp only [V3.dot, z1, z2, z3]; ring
      simp only [way, W0, _root_.sign_zero, SignType.coe_zero, mul_zero, zero_mul]
    · have pos : ∀ t : ℝ, 0 ≤ t ^ 2 + P * t + Q := fun t => by nlinarith [sq_nonneg (2 * t + P)]
      have l0 : 0 ≤ W.dot W := dot_self_nonneg W
      have DD : ∀ t : ℝ, (V3.smul (2 * t) V + V3.smul (3 * t ^ 2 + k.val) W).dot
          (V3.smul (2 * t) V + V3.smul (3 * t ^ 2 + k.val) W) = (3 * √(W.dot W) * (t ^ 2 + P * t + Q)) ^ 2 := fun t => by
        have e1 : (V3.smul (2 * t) V + V3.smul (3 * t ^ 2 + k.val) W).dot (V3.smul (2 * t) V + V3.smul (3 * t ^ 2 + k.val) W) =
            4 * t ^ 2 * V.dot V + 4 * t * (3 * t ^ 2 + k.val) * W.dot V + (3 * t ^ 2 + k.val) ^ 2 * W.dot W := by
          simp only [V3.dot, V3.smul, add_x, add_y, add_z]; ring
        have hP' : P * (3 * W.dot W) = 2 * W.dot V := by rw [hP]; field_simp
        have hQ' : (2 * Q + P * P) * (9 * W.dot W) = 6 * k.val * W.dot W + 4 * V.dot V := by rw [hQ]; field_simp; ring
        rw [e1, mul_pow, mul_pow, Real.sq_sqrt l0]
        linear_combination (-6 * t ^ 3) * hP' + (-t ^ 2) * hQ' + (2 * t) * q1 + W.dot W * q2
      have SQ : ∀ t : ℝ, √((V3.smul (2 * t) V + V3.smul (3 * t ^ 2 + k.val) W).dot
          (V3.smul (2 * t) V + V3.smul (3 * t ^ 2 + k.val) W)) = 3 * √(W.dot W) * (t ^ 2 + P * t + Q) := fun t => by
        rw [DD]; exact Real.sqrt_sq (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (pos t))
      simp only [SQ]
      rw [show (∫ t in a.val..b.val, H t * (3 * √(W.dot W) * (t ^ 2 + P * t + Q))) =
          3 * √(W.dot W) * ∫ t in a.val..b.val, H t * (Q + P * t + t ^ 2) by
        rw [← intervalIntegral.integral_const_mul]; congr 1; funext t; ring]
      simp only [way]; ring
  refine ⟨?_, ?_, ?_⟩ <;> split at h <;> rename_i cond
  · obtain ⟨_, _, h⟩ := bind_ok h; obtain ⟨_, hp, h⟩ := bind_ok h; obtain rfl := Except.ok.inj hp
    obtain rfl := (Prod.mk.inj (Except.ok.inj h)).1.symm; exact xv.2
  · obtain ⟨_, hp, h⟩ := bind_ok h; obtain rfl := Except.ok.inj hp
    obtain rfl := (Prod.mk.inj (Except.ok.inj h)).1.symm; exact xv.2
  · obtain ⟨_, _, h⟩ := bind_ok h; obtain ⟨_, hp, h⟩ := bind_ok h; obtain rfl := Except.ok.inj hp
    obtain rfl := (Prod.mk.inj (Prod.mk.inj (Except.ok.inj h)).2).1.symm; exact yv.2
  · obtain ⟨_, hp, h⟩ := bind_ok h; obtain rfl := Except.ok.inj hp
    obtain rfl := (Prod.mk.inj (Prod.mk.inj (Except.ok.inj h)).2).1.symm; exact yv.2
  · obtain ⟨r2, er2, -, h⟩ := root_run' (D fW fW) h
    rw [rW] at er2
    obtain ⟨_, hp, h⟩ := bind_ok h; obtain rfl := Except.ok.inj hp
    obtain rfl := (Prod.mk.inj (Prod.mk.inj (Except.ok.inj h)).2).2.symm
    intro L hL
    obtain rfl := Option.some.inj hL
    exact len _ ⟨r2, er2, rfl⟩ cond
  · obtain ⟨_, hp, h⟩ := bind_ok h; obtain rfl := Except.ok.inj hp
    obtain rfl := (Prod.mk.inj (Prod.mk.inj (Except.ok.inj h)).2).2.symm
    intro L hL; cases hL

end LeanKernel
