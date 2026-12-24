import Proofs.Second
import Proofs.Same

/-!
# Intersection curves round a torus's tube

In this file we prove that the intersection curve `Surf.tubed` gives of a ring torus and a plane not perpendicular to
its axis, or a circular cylinder, a cone or a sphere about an axis parallel to its own, lies on both surfaces: at every
angle round the tube, on either root, wherever its radicand is not below zero.

## Main definitions

* `LeanKernel.levelOf`, `LeanKernel.underOf`: the level across the axis and the radicand of such a curve at an angle.
* `LeanKernel.Tubed.pointAt`: the point of such a curve at an angle round the tube and an offset from its level.
* `LeanKernel.Tubed.Fit`: the coefficients of such a curve are fit.

## Main statements

* `LeanKernel.torus_on`: a point as far from the torus's axis as the angle round the tube says lies on the torus.
* `LeanKernel.towardAxis_spec`: `towardAxis` gives a unit vector across the torus's axis toward a parallel axis.
* `LeanKernel.tubeOf_spec`: `tubeOf` gives a level and a radicand whose points lie on the other surface.
* `LeanKernel.tubed_on`: the intersection curve `Surf.tubed` gives lies on both surfaces.
* `LeanKernel.Tubed.at_spec`: `Tubed.at` gives the point `Tubed.pointAt` at a root of the radicand.
* `LeanKernel.mirrored_on`: two tori that `Surf.mirrored` finds to be mirror images share what either shares with the plane that
  mirrors them, and a circle.
* `LeanKernel.tubed_at_on`: each point `Tubed.at` gives of a curve `Surf.tubed` gives lies on both surfaces.

## Tags

intersection curve, torus, tube angle, plane, cylinder, cone, sphere
-/

namespace LeanKernel

/-- The level across the axis at the angle with cosine `X` and sine `Y`, with the coefficients `m` of 1, the cosine, the
sine, their squares and their product. -/
noncomputable def levelOf (m : Surd × Surd × Surd × Surd × Surd × Surd) (X Y : ℝ) : ℝ :=
  m.1.val + m.2.1.val * X + m.2.2.1.val * Y + m.2.2.2.1.val * X * X + m.2.2.2.2.1.val * Y * Y + m.2.2.2.2.2.val * X * Y

/-- The radicand at the angle with cosine `X` and sine `Y`: the factor `d.1` times the product of the factors
`a + b X + c Y` of `d.2`. -/
noncomputable def underOf (d : Surd × List (Surd × Surd × Surd)) (X Y : ℝ) : ℝ :=
  d.1.val * (d.2.map fun l => l.1.val + l.2.1.val * X + l.2.2.val * Y).prod

/-- The point of the curve `a` at the angle round the tube with cosine `X` and sine `Y`, at the offset `w` along `u`. -/
noncomputable def Tubed.pointAt (a : Tubed) (X Y w : ℝ) : V3 ℝ :=
  a.c.real + a.n.real.smul (levelOf a.mean X Y) + a.f.real.smul Y + a.u.real.smul w

/-- The coefficients `m` of a level are fit. -/
def MeanFit (m : Surd × Surd × Surd × Surd × Surd × Surd) : Prop :=
  m.1.Fit ∧ m.2.1.Fit ∧ m.2.2.1.Fit ∧ m.2.2.2.1.Fit ∧ m.2.2.2.2.1.Fit ∧ m.2.2.2.2.2.Fit

/-- The factor and the factors `d` of a radicand are fit. -/
def RootFit (d : Surd × List (Surd × Surd × Surd)) : Prop :=
  d.1.Fit ∧ ∀ l ∈ d.2, l.1.Fit ∧ l.2.1.Fit ∧ l.2.2.Fit

private theorem fit_zero : (0 : Surd).Fit := Surd.fit_ofRat 0

theorem cross_dot_left (K N : V3 ℝ) : (K.cross N).dot K = 0 := by simp only [V3.dot, V3.cross]; ring
theorem cross_dot_right (K N : V3 ℝ) : (K.cross N).dot N = 0 := by simp only [V3.dot, V3.cross]; ring

/-- The squared length of a point given in the frame `N`, `K`, `K × N`, where `K` and `N` are perpendicular unit
vectors. -/
theorem frame_dot_self {K N : V3 ℝ} (KK : K.dot K = 1) (NN : N.dot N = 1) (NK : N.dot K = 0) (A B W : ℝ) :
    (N.smul A + K.smul B + (K.cross N).smul W).dot (N.smul A + K.smul B + (K.cross N).smul W) =
      A * A + B * B + W * W := by
  simp only [V3.dot, V3.cross, smul_x, smul_y, smul_z, add_x, add_y, add_z] at KK NN NK ⊢
  linear_combination (B * B + W * W * (N.x * N.x + N.y * N.y + N.z * N.z)) * KK + (A * A + W * W) * NN +
    (2 * A * B - W * W * (N.x * K.x + N.y * K.y + N.z * K.z)) * NK

/-- The product of a vector with a point given in the frame `N`, `K`, `K × N`. -/
theorem frame_dot (V K N : V3 ℝ) (A B W : ℝ) :
    V.dot (N.smul A + K.smul B + (K.cross N).smul W) = A * V.dot N + B * V.dot K + W * V.dot (K.cross N) := by
  simp only [V3.dot, V3.cross, smul_x, smul_y, smul_z, add_x, add_y, add_z]; ring

/-- A point as far from the torus's axis `K` as the angle round the tube with cosine `X` and sine `Y` says, at `r Y`
along the axis, lies on the torus. -/
theorem torus_on {c a : P3} {R r : Surd} (hs : (Surf.torus c a R r).Fit) {K N : V3 ℝ} {s A X Y w : ℝ}
    (KK : K.dot K = 1) (NN : N.dot N = 1) (NK : N.dot K = 0) (aK : a.real = K.smul s) (s0 : s ≠ 0)
    (hXY : X * X + Y * Y = 1) (hA : A * A + w * w = (R.val + r.val * X) ^ 2) :
    (Surf.torus c a R r).poly (c.real + N.smul A + K.smul (r.val * Y) + (K.cross N).smul w) = 0 := by
  obtain ⟨hc, ha, hR, hr⟩ := hs
  have eR : R.Eq R.val := ⟨hR, rfl⟩
  have er : r.Eq r.val := ⟨hr, rfl⟩
  have e1 := (eR.mul eR).sub (er.mul er)
  have e2 := ((eqNat 4).mul eR).mul eR
  simp only [Surf.poly, of_real, show ∀ x : Surd, (Arith.of x : ℝ) = x.val from fun _ => rfl,
    val_inv (fit_dot ha ha),
    real_dot ha ha, e1.2, e2.2]
  rw [show c.real + N.smul A + K.smul (r.val * Y) + (K.cross N).smul w - c.real =
      N.smul A + K.smul (r.val * Y) + (K.cross N).smul w by
    apply V3.ext' <;> simp only [add_x, add_y, add_z, sub_x, sub_y, sub_z] <;> ring]
  rw [frame_dot_self KK NN NK, frame_dot, aK]
  have aa : (K.smul s).dot (K.smul s) = s * s := by
    simp only [V3.dot, smul_x, smul_y, smul_z] at KK ⊢; linear_combination s * s * KK
  have ak : (K.smul s).dot K = s := by simp only [V3.dot, smul_x, smul_y, smul_z] at KK ⊢; linear_combination s * KK
  have an : (K.smul s).dot N = 0 := by simp only [V3.dot, smul_x, smul_y, smul_z] at NK ⊢; linear_combination s * NK
  have au : (K.smul s).dot (K.cross N) = 0 := by simp only [V3.dot, V3.cross, smul_x, smul_y, smul_z]; ring
  rw [aa, ak, an, au]
  field_simp
  set ρ := R.val + r.val * X
  linear_combination (s ^ 2 * (A * A + r.val * Y * (r.val * Y) + w * w + (R.val * R.val - r.val * r.val) +
    2 * R.val * ρ) - 4 * R.val ^ 2 * s ^ 2) * hA + r.val ^ 2 * s ^ 2 * (A * A + r.val * Y * (r.val * Y) + w * w +
    (R.val * R.val - r.val * r.val) + 2 * R.val * ρ) * hXY

/-- The part of `d` across the unit vector `K`. -/
theorem across_dot {K d : V3 ℝ} (KK : K.dot K = 1) : (d - K.smul (d.dot K)).dot K = 0 := by
  simp only [V3.dot, sub_x, sub_y, sub_z, smul_x, smul_y, smul_z] at KK ⊢
  linear_combination (-(d.x * K.x + d.y * K.y + d.z * K.z)) * KK

private theorem fit_sub {p q : P3} (hp : p.Fit) (hq : q.Fit) : (p - q).Fit :=
  ⟨(Surd.sub_fit hp.1 hq.1).1, (Surd.sub_fit hp.2.1 hq.2.1).1, (Surd.sub_fit hp.2.2 hq.2.2).1⟩

private theorem real_sub (p q : P3) : (p - q).real = p.real - q.real := by apply V3.ext' <;> exact Surd.val_sub _ _

/-- `towardAxis` gives the unit vector `n` across the torus's axis `k` toward the axis through `o` along `b`, which is
parallel to `k`, the distance `δ` between the two axes, and how far `z` along `k` the point `o` is. -/
theorem towardAxis_spec {c k o b : P3} {t : Surf} (hc : c.Fit) (hk : k.Fit) (ho : o.Fit) (hb : b.Fit)
    (KK : k.real.dot k.real = 1) {n : P3} {δ z : Surd} (h : towardAxis c k o b t = .ok (n, δ, z)) :
    n.Fit ∧ δ.Fit ∧ z.Fit ∧ n.real.dot n.real = 1 ∧ n.real.dot k.real = 0 ∧ 0 < δ.val ∧
      o.real - c.real = n.real.smul δ.val + k.real.smul z.val ∧
        ∃ σ : ℝ, σ ≠ 0 ∧ b.real = k.real.smul σ := by
  unfold towardAxis at h
  by_cases hb0 : (b.dot b).isZero = true
  · simp [hb0, bind, Except.bind] at h
  by_cases hpar : b.parallel k = true
  swap
  · simp [hb0, hpar, bind, Except.bind] at h
  by_cases he : (o - c - k.smul ((o - c).dot k)).isZero = true
  · simp [hb0, hpar, he, bind, Except.bind] at h
  simp only [hb0, hpar, he, bind, Except.bind, Bool.false_eq_true, ite_false, ite_true, pure, Except.pure] at h
  split at h
  · cases h
  rename_i l hl
  simp only [Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  have fd := fit_sub ho hc
  have fz := fit_dot fd hk
  have fe := fit_sub fd (fit_smul fz hk)
  have re : (o - c - k.smul ((o - c).dot k)).real = (o.real - c.real) - k.real.smul ((o.real - c.real).dot k.real) := by
    rw [real_sub, real_smul fz hk, real_dot fd hk, real_sub]
  generalize o - c - k.smul ((o - c).dot k) = e at fe re he hl ⊢
  obtain ⟨L, ee⟩ := rootOf_eq (fit_dot fe fe) hl
  rw [real_dot fe fe] at L ee
  have e0 : e.real.dot e.real ≠ 0 := fun z => he ((isZero_dot fe).2 z)
  have epos : 0 < e.real.dot e.real := lt_of_le_of_ne ee (Ne.symm e0)
  have lpos : 0 < l.val := by rw [L.2]; exact Real.sqrt_pos.2 epos
  have ll : l.val * l.val = e.real.dot e.real := by rw [L.2]; exact Real.mul_self_sqrt ee
  have I := Surd.inv_spec L.1
  have rn : (e.smul l.inv).real = e.real.smul l.val⁻¹ := by rw [real_smul I.1 fe, I.2]
  have EK : e.real.dot k.real = 0 := by rw [re]; exact across_dot KK
  refine ⟨fit_smul I.1 fe, L.1, fz, ?_, ?_, lpos, ?_, ?_⟩
  · rw [rn]; simp only [V3.dot, smul_x, smul_y, smul_z] at ll ⊢; field_simp; linear_combination (-1 : ℝ) * ll
  · rw [rn]; simp only [V3.dot, smul_x, smul_y, smul_z] at EK ⊢; linear_combination l.val⁻¹ * EK
  · rw [rn, real_dot fd hk, real_sub]
    generalize (o.real - c.real).dot k.real = zz at re ⊢
    rw [re]
    apply V3.ext' <;> simp only [add_x, add_y, add_z, sub_x, sub_y, sub_z, smul_x, smul_y, smul_z] <;>
      field_simp <;> ring
  · have hb' : b.real.dot b.real ≠ 0 := fun z =>
      hb0 ((Surd.isZero_spec (fit_dot hb hb)).2 (by rw [real_dot hb hb]; exact z))
    obtain ⟨cx, cy, cz⟩ := zero_parts (fit_cross hb hk) hpar
    rw [real_cross hb hk] at cx cy cz
    simp only [V3.cross] at cx cy cz
    have kk0 : k.real.dot k.real ≠ 0 := by rw [KK]; exact one_ne_zero
    have sm := smul_of_cross (a := k.real) (b := b.real) kk0 (by linear_combination -cx) (by linear_combination -cy)
      (by linear_combination -cz)
    rw [KK, div_one] at sm
    refine ⟨k.real.dot b.real, fun z => hb' ?_, sm⟩
    rw [sm, z]; simp [V3.dot, V3.smul]

theorem dot_add_frame (V C K N : V3 ℝ) (A B W : ℝ) :
    V.dot (C + N.smul A + K.smul B + (K.cross N).smul W) =
      V.dot C + A * V.dot N + B * V.dot K + W * V.dot (K.cross N) := by
  simp only [V3.dot, V3.cross, smul_x, smul_y, smul_z, add_x, add_y, add_z]; ring

private theorem eq_val {x : Surd} (h : x.Fit) : x.Eq x.val := ⟨h, rfl⟩

/-- `tubeOf` with a plane: the level across the axis is linear in the sine, and the point lies on the plane. -/
theorem tubeOf_plane {c k m0 : P3} {R r d0 : Surd} (hc : c.Fit) (hk : k.Fit) (hR : R.Fit) (hr : r.Fit) (hm : m0.Fit)
    (hd : d0.Fit) (KK : k.real.dot k.real = 1) {n : P3} {m : Surd × Surd × Surd × Surd × Surd × Surd}
    {d : Surd × List (Surd × Surd × Surd)} (h : tubeOf c k R r (.plane m0 d0) = .ok (n, m, d)) :
    n.Fit ∧ MeanFit m ∧ RootFit d ∧ n.real.dot n.real = 1 ∧ n.real.dot k.real = 0 ∧
      ∀ X Y w : ℝ, X * X + Y * Y = 1 → w * w = underOf d X Y →
        levelOf m X Y * levelOf m X Y + w * w = (R.val + r.val * X) ^ 2 ∧
        (Surf.plane m0 d0).poly (c.real + n.real.smul (levelOf m X Y) + k.real.smul (r.val * Y) +
        (k.real.cross n.real).smul w) = 0 := by
  simp only [tubeOf] at h
  by_cases hz : (m0 - k.smul (m0.dot k)).isZero = true
  · simp [hz, bind, Except.bind] at h
  simp only [hz, Bool.false_eq_true, ite_false, bind, Except.bind] at h
  split at h
  · cases h
  rename_i l hl
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  have fz := fit_dot hm hk
  have fm := fit_sub hm (fit_smul fz hk)
  have rm : (m0 - k.smul (m0.dot k)).real = m0.real - k.real.smul (m0.real.dot k.real) := by
    rw [real_sub, real_smul fz hk, real_dot hm hk]
  generalize m0 - k.smul (m0.dot k) = m' at fm rm hz hl ⊢
  obtain ⟨L, ee⟩ := rootOf_eq (fit_dot fm fm) hl
  rw [real_dot fm fm] at L ee
  have e0 : m'.real.dot m'.real ≠ 0 := fun z => hz ((isZero_dot fm).2 z)
  have lpos : 0 < l.val := by rw [L.2]; exact Real.sqrt_pos.2 (lt_of_le_of_ne ee (Ne.symm e0))
  have ll : l.val * l.val = m'.real.dot m'.real := by rw [L.2]; exact Real.mul_self_sqrt ee
  have I := Surd.inv_spec L.1
  have rn : (m'.smul l.inv).real = m'.real.smul l.val⁻¹ := by rw [real_smul I.1 fm, I.2]
  have MK : m'.real.dot k.real = 0 := by rw [rm]; exact across_dot KK
  have eL := eq_val L.1
  have eR := eq_val hR
  have er := eq_val hr
  have eA := ((eq_val hd).sub (⟨fit_dot hm hc, real_dot hm hc⟩ : (m0.dot c).Eq (m0.real.dot c.real))).div eL
  have eB := (er.mul (⟨fz, real_dot hm hk⟩ : (m0.dot k).Eq (m0.real.dot k.real))).neg.div eL
  have l0 : l.val ≠ 0 := lpos.ne'
  refine ⟨fit_smul I.1 fm, ⟨eA.1, fit_zero, eB.1, fit_zero, fit_zero, fit_zero⟩, ⟨Surd.fit_ofRat 1, ?_⟩,
    ?_, ?_,
    fun X Y w hXY hw => ?_⟩
  · intro l hl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · exact ⟨(eR.sub eA).1, er.1, eB.neg.1⟩
    · exact ⟨(eR.add eA).1, er.1, eB.1⟩
  · rw [rn]; simp only [V3.dot, smul_x, smul_y, smul_z] at ll ⊢; field_simp; linear_combination (-1 : ℝ) * ll
  · rw [rn]; simp only [V3.dot, smul_x, smul_y, smul_z] at MK ⊢; linear_combination l.val⁻¹ * MK
  · simp only [levelOf, underOf, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, Surd.val_nil,
      Surd.val_one, eA.2, eB.2, (eR.sub eA).2, (eR.add eA).2, eB.neg.2] at hw ⊢
    constructor
    · linear_combination hw
    · simp only [Surf.poly, of_real, show ∀ x : Surd, (Arith.of x : ℝ) = x.val from fun _ => rfl]
      rw [dot_add_frame, rn]
      have Mn : m0.real.dot m'.real = l.val * l.val := by
        rw [ll, rm]; simp only [V3.dot, sub_x, sub_y, sub_z, smul_x, smul_y, smul_z] at KK ⊢
        linear_combination (-(m0.real.x * k.real.x + m0.real.y * k.real.y + m0.real.z * k.real.z) ^ 2) * KK
      have Mu : m0.real.dot (k.real.cross (m'.real.smul l.val⁻¹)) = 0 := by
        rw [rm]; simp only [V3.dot, V3.cross, sub_x, sub_y, sub_z, smul_x, smul_y, smul_z]; ring
      have Mn' : m0.real.dot (m'.real.smul l.val⁻¹) = l.val := by
        simp only [V3.dot, smul_x, smul_y, smul_z] at Mn ⊢; field_simp; linear_combination Mn
      rw [Mu, Mn']
      field_simp
      ring

/-- A point given in the frame `N`, `K`, `K × N` is at the squared distance `A² + W²` from the axis `K` through the
origin, where `b` is a nonzero multiple of `K`. -/
theorem frame_across {K N b : V3 ℝ} (KK : K.dot K = 1) (NN : N.dot N = 1) (NK : N.dot K = 0) {σ : ℝ}
    (σ0 : σ ≠ 0)
    (hb : b = K.smul σ) (A B W : ℝ) :
    (N.smul A + K.smul B + (K.cross N).smul W).dot (N.smul A + K.smul B + (K.cross N).smul W) -
      1 / b.dot b * (b.dot (N.smul A + K.smul B + (K.cross N).smul W) *
        b.dot (N.smul A + K.smul B + (K.cross N).smul W)) =
      A * A + W * W ∧
    b.dot (N.smul A + K.smul B + (K.cross N).smul W) = σ * B ∧ b.dot b = σ * σ := by
  have bb : b.dot b = σ * σ := by
    rw [hb]; simp only [V3.dot, smul_x, smul_y, smul_z] at KK ⊢; linear_combination σ * σ * KK
  have bv : b.dot (N.smul A + K.smul B + (K.cross N).smul W) = σ * B := by
    rw [frame_dot, hb]; simp only [V3.dot, V3.cross, smul_x, smul_y, smul_z] at KK NK ⊢
    linear_combination σ * A * NK + σ * B * KK
  refine ⟨?_, bv, bb⟩
  rw [frame_dot_self KK NN NK, bv, bb]; field_simp; ring

/-- The point of the curve relative to a point `o` given by its offsets `δ` along `N` and `z` along `K` from `c`. -/
theorem frame_shift {c o N K U : V3 ℝ} {δ z : ℝ} (hoc : o - c = N.smul δ + K.smul z) (A B W : ℝ) :
    c + N.smul A + K.smul B + U.smul W - o = N.smul (A - δ) + K.smul (B - z) + U.smul W := by
  have ex := congrArg V3.x hoc; have ey := congrArg V3.y hoc; have ez := congrArg V3.z hoc
  simp only [sub_x, sub_y, sub_z, add_x, add_y, add_z, smul_x, smul_y, smul_z] at ex ey ez
  apply V3.ext' <;> simp only [sub_x, sub_y, sub_z, add_x, add_y, add_z, smul_x, smul_y, smul_z]
  · linear_combination -ex
  · linear_combination -ey
  · linear_combination -ez

/-- `tubeOf` with a cylinder about an axis parallel to the torus's: the point lies on the cylinder. -/
theorem tubeOf_cyl {c k o b : P3} {R r r2 : Surd} (hc : c.Fit) (hk : k.Fit) (hR : R.Fit) (hr : r.Fit) (ho : o.Fit)
    (hb : b.Fit) (hr2 : r2.Fit) (KK : k.real.dot k.real = 1) {n : P3} {m : Surd × Surd × Surd × Surd × Surd × Surd}
    {d : Surd × List (Surd × Surd × Surd)} (h : tubeOf c k R r (.cyl o b r2) = .ok (n, m, d)) :
    n.Fit ∧ MeanFit m ∧ RootFit d ∧ n.real.dot n.real = 1 ∧ n.real.dot k.real = 0 ∧
      ∀ X Y w : ℝ, X * X + Y * Y = 1 → w * w = underOf d X Y →
        levelOf m X Y * levelOf m X Y + w * w = (R.val + r.val * X) ^ 2 ∧
        (Surf.cyl o b r2).poly (c.real + n.real.smul (levelOf m X Y) + k.real.smul (r.val * Y) +
        (k.real.cross n.real).smul w) = 0 := by
  simp only [tubeOf, bind, Except.bind] at h
  split at h
  · cases h
  rename_i e hT
  obtain ⟨e, δ, z⟩ := e
  obtain ⟨fe, fδ, fz, NN, NK, δpos, hoc, σ, σ0, hbk⟩ := towardAxis_spec hc hk ho hb KK hT
  split at h
  · cases h
  rename_i g hg
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  obtain ⟨G, g2⟩ := rootOf_eq hr2 hg
  have gg : g.val * g.val = r2.val := by rw [G.2]; exact Real.mul_self_sqrt g2
  have eR := eq_val hR
  have er := eq_val hr
  have ed := eq_val fδ
  have eg := eq_val G.1
  have e2 := eq_val (Surd.fit_ofRat 2)
  have I := Surd.inv_spec ((eqNat 2).mul ed).1
  have eq : (2 * δ).inv.Eq (2 * δ.val)⁻¹ := ⟨I.1, by rw [I.2, ((eqNat 2).mul ed).2]⟩
  have hq : (2 * δ.val)⁻¹ * (2 * δ.val) = 1 := inv_mul_cancel₀ (by positivity)
  refine ⟨fe, ⟨((((eR.mul eR).add (ed.mul ed)).sub (eq_val hr2)).mul eq).1,
    ((((eqNat 2).mul eR).mul er).mul eq).1, fit_zero, ((er.mul er).mul eq).1, fit_zero, fit_zero⟩,
    ⟨(eq.mul eq).neg.1, ?_⟩, NN, NK, fun X Y w hXY hw => ?_⟩
  · intro l hl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl
    · exact ⟨((eR.sub ed).sub eg).1, er.1, fit_zero⟩
    · exact ⟨((eR.sub ed).add eg).1, er.1, fit_zero⟩
    · exact ⟨((eR.add ed).sub eg).1, er.1, fit_zero⟩
    · exact ⟨((eR.add ed).add eg).1, er.1, fit_zero⟩
  simp only [levelOf, underOf, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, Surd.val_nil,
    ((((eR.mul eR).add (ed.mul ed)).sub (eq_val hr2)).mul eq).2, ((((eqNat 2).mul eR).mul er).mul eq).2,
    ((er.mul er).mul eq).2, (eq.mul eq).neg.2, ((eR.sub ed).sub eg).2, ((eR.sub ed).add eg).2, ((eR.add ed).sub eg).2,
    ((eR.add ed).add eg).2] at hw ⊢
  rw [← gg]
  set q := (2 * δ.val)⁻¹
  set ρ := R.val + r.val * X
  refine ⟨by linear_combination hw + ρ ^ 2 * (q * (2 * δ.val) + 1) * hq, ?_⟩
  simp only [Surf.poly, of_real, show ∀ x : Surd, (Arith.of x : ℝ) = x.val from fun _ => rfl,
    val_inv (fit_dot hb hb),
    real_dot hb hb, ← gg]
  rw [frame_shift hoc, (frame_across KK NN NK σ0 hbk _ _ _).1]
  linear_combination hw + ((q * (2 * δ.val) + 1) * ρ ^ 2 - (ρ ^ 2 + δ.val * δ.val - g.val * g.val)) * hq

/-- A point given in the frame `N`, `K`, `K × N` is on the cone about `K` with the apex at the origin, where `κ` is
the square of its slope, just when `A² + W² = κ B²`. -/
theorem frame_cone {K N b : V3 ℝ} (KK : K.dot K = 1) (NN : N.dot N = 1) (NK : N.dot K = 0) {σ : ℝ} (σ0 : σ ≠ 0)
    (hb : b = K.smul σ) {κ A B W : ℝ} :
    (N.smul A + K.smul B + (K.cross N).smul W).dot (N.smul A + K.smul B + (K.cross N).smul W) -
      (1 + κ) / b.dot b * (b.dot (N.smul A + K.smul B + (K.cross N).smul W) *
        b.dot (N.smul A + K.smul B + (K.cross N).smul W)) = A * A + W * W - κ * (B * B) := by
  obtain ⟨-, bv, bb⟩ := frame_across KK NN NK σ0 hb A B W
  rw [frame_dot_self KK NN NK, bv, bb]; field_simp; ring

/-- `tubeOf` with a cone about an axis parallel to the torus's: the point lies on the cone. -/
theorem tubeOf_cone {c k o b : P3} {R r k2 : Surd} (hc : c.Fit) (hk : k.Fit) (hR : R.Fit) (hr : r.Fit) (ho : o.Fit)
    (hb : b.Fit) (hk2 : k2.Fit) (KK : k.real.dot k.real = 1) {n : P3} {m : Surd × Surd × Surd × Surd × Surd × Surd}
    {d : Surd × List (Surd × Surd × Surd)} (h : tubeOf c k R r (.cone o b k2) = .ok (n, m, d)) :
    n.Fit ∧ MeanFit m ∧ RootFit d ∧ n.real.dot n.real = 1 ∧ n.real.dot k.real = 0 ∧
      ∀ X Y w : ℝ, X * X + Y * Y = 1 → w * w = underOf d X Y →
        levelOf m X Y * levelOf m X Y + w * w = (R.val + r.val * X) ^ 2 ∧
        (Surf.cone o b k2).poly (c.real + n.real.smul (levelOf m X Y) + k.real.smul (r.val * Y) +
        (k.real.cross n.real).smul w) = 0 := by
  simp only [tubeOf, bind, Except.bind] at h
  split at h
  · cases h
  rename_i e hT
  obtain ⟨e, δ, z⟩ := e
  obtain ⟨fe, fδ, fz, NN, NK, δpos, hoc, σ, σ0, hbk⟩ := towardAxis_spec hc hk ho hb KK hT
  split at h
  · cases h
  rename_i g hg
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  obtain ⟨G, g2⟩ := rootOf_eq hk2 hg
  have gg : g.val * g.val = k2.val := by rw [G.2]; exact Real.mul_self_sqrt g2
  have eR := eq_val hR
  have er := eq_val hr
  have ed := eq_val fδ
  have ez := eq_val fz
  have eg := eq_val G.1
  have ek := eq_val hk2
  have I := Surd.inv_spec ((eqNat 2).mul ed).1
  have eq : (2 * δ).inv.Eq (2 * δ.val)⁻¹ := ⟨I.1, by rw [I.2, ((eqNat 2).mul ed).2]⟩
  have hq : (2 * δ.val)⁻¹ * (2 * δ.val) = 1 := inv_mul_cancel₀ (by positivity)
  refine ⟨fe, ⟨((((eR.mul eR).add (ed.mul ed)).sub ((ek.mul ez).mul ez)).mul eq).1,
    ((((eqNat 2).mul eR).mul er).mul eq).1, (((((eqNat 2).mul ek).mul er).mul ez).mul eq).1, ((er.mul er).mul eq).1,
    (((ek.mul er).mul er).neg.mul eq).1, fit_zero⟩, ⟨(eq.mul eq).neg.1, ?_⟩, NN, NK, fun X Y w hXY hw => ?_⟩
  · intro l hl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl
    · exact ⟨((eR.sub ed).add (eg.mul ez)).1, er.1, (eg.mul er).neg.1⟩
    · exact ⟨((eR.sub ed).sub (eg.mul ez)).1, er.1, (eg.mul er).1⟩
    · exact ⟨((eR.add ed).add (eg.mul ez)).1, er.1, (eg.mul er).neg.1⟩
    · exact ⟨((eR.add ed).sub (eg.mul ez)).1, er.1, (eg.mul er).1⟩
  simp only [levelOf, underOf, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, Surd.val_nil,
    ((((eR.mul eR).add (ed.mul ed)).sub ((ek.mul ez).mul ez)).mul eq).2, ((((eqNat 2).mul eR).mul er).mul eq).2,
    (((((eqNat 2).mul ek).mul er).mul ez).mul eq).2, ((er.mul er).mul eq).2, (((ek.mul er).mul er).neg.mul eq).2,
    (eq.mul eq).neg.2, ((eR.sub ed).add (eg.mul ez)).2, ((eR.sub ed).sub (eg.mul ez)).2,
    ((eR.add ed).add (eg.mul ez)).2, ((eR.add ed).sub (eg.mul ez)).2, (eg.mul er).neg.2, (eg.mul er).2] at hw ⊢
  rw [← gg]
  set q := (2 * δ.val)⁻¹
  set ρ := R.val + r.val * X
  refine ⟨by linear_combination hw + ρ ^ 2 * (q * (2 * δ.val) + 1) * hq, ?_⟩
  have e1 : (1 : Surd).Eq 1 := ⟨Surd.fit_ofRat 1, Surd.val_one⟩
  have ef := (e1.add ek).div (⟨fit_dot hb hb, real_dot hb hb⟩ : (b.dot b).Eq (b.real.dot b.real))
  simp only [Surf.poly, of_real, show ∀ x : Surd, (Arith.of x : ℝ) = x.val from fun _ => rfl, ef.2, ← gg]
  rw [frame_shift hoc]
  rw [frame_cone KK NN NK σ0 hbk]
  linear_combination hw + ((q * (2 * δ.val) + 1) * ρ ^ 2 -
    (ρ ^ 2 + δ.val * δ.val - g.val * g.val * ((r.val * Y - z.val) * (r.val * Y - z.val)))) * hq

/-- `tubeOf` with a sphere whose centre is off the torus's axis: the point lies on the sphere. -/
theorem tubeOf_sphere {c k o : P3} {R r r2 : Surd} (hc : c.Fit) (hk : k.Fit) (hR : R.Fit) (hr : r.Fit) (ho : o.Fit)
    (hr2 : r2.Fit) (KK : k.real.dot k.real = 1) {n : P3} {m : Surd × Surd × Surd × Surd × Surd × Surd}
    {d : Surd × List (Surd × Surd × Surd)} (h : tubeOf c k R r (.sphere o r2) = .ok (n, m, d)) :
    n.Fit ∧ MeanFit m ∧ RootFit d ∧ n.real.dot n.real = 1 ∧ n.real.dot k.real = 0 ∧
      ∀ X Y w : ℝ, X * X + Y * Y = 1 → w * w = underOf d X Y →
        levelOf m X Y * levelOf m X Y + w * w = (R.val + r.val * X) ^ 2 ∧
        (Surf.sphere o r2).poly (c.real + n.real.smul (levelOf m X Y) + k.real.smul (r.val * Y) +
        (k.real.cross n.real).smul w) = 0 := by
  simp only [tubeOf, bind, Except.bind] at h
  split at h
  · cases h
  rename_i e hT
  obtain ⟨e, δ, z⟩ := e
  obtain ⟨fe, fδ, fz, NN, NK, δpos, hoc, -⟩ := towardAxis_spec hc hk ho hk KK hT
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  have eR := eq_val hR
  have er := eq_val hr
  have ed := eq_val fδ
  have ez := eq_val fz
  have e2 := eq_val hr2
  have I := Surd.inv_spec ((eqNat 2).mul ed).1
  have eq : (2 * δ).inv.Eq (2 * δ.val)⁻¹ := ⟨I.1, by rw [I.2, ((eqNat 2).mul ed).2]⟩
  have hq : (2 * δ.val)⁻¹ * (2 * δ.val) = 1 := inv_mul_cancel₀ (by positivity)
  refine ⟨fe, ⟨((((((eR.mul eR).add (er.mul er)).add (ed.mul ed)).add (ez.mul ez)).sub e2).mul eq).1,
    ((((eqNat 2).mul eR).mul er).mul eq).1, ((((eqNat 2).mul er).mul ez).neg.mul eq).1, fit_zero, fit_zero, fit_zero⟩,
    ⟨(eq.mul eq).neg.1, ?_⟩, NN, NK, fun X Y w hXY hw => ?_⟩
  · intro l hl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · exact ⟨(((((eR.sub ed).mul (eR.sub ed)).add (er.mul er)).add (ez.mul ez)).sub e2).1,
        (((eqNat 2).mul (eR.sub ed)).mul er).1, (((eqNat 2).mul er).mul ez).neg.1⟩
    · exact ⟨(((((eR.add ed).mul (eR.add ed)).add (er.mul er)).add (ez.mul ez)).sub e2).1,
        (((eqNat 2).mul (eR.add ed)).mul er).1, (((eqNat 2).mul er).mul ez).neg.1⟩
  simp only [levelOf, underOf, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, Surd.val_nil,
    (((((eR.mul eR).add (er.mul er)).add (ed.mul ed)).add (ez.mul ez)).sub e2 |>.mul eq).2,
    ((((eqNat 2).mul eR).mul er).mul eq).2, ((((eqNat 2).mul er).mul ez).neg.mul eq).2, (eq.mul eq).neg.2,
    (((((eR.sub ed).mul (eR.sub ed)).add (er.mul er)).add (ez.mul ez)).sub e2).2,
    (((((eR.add ed).mul (eR.add ed)).add (er.mul er)).add (ez.mul ez)).sub e2).2,
    (((eqNat 2).mul (eR.sub ed)).mul er).2, (((eqNat 2).mul (eR.add ed)).mul er).2, (((eqNat 2).mul er).mul ez).neg.2]
    at hw ⊢
  set q := (2 * δ.val)⁻¹
  set ρ := R.val + r.val * X
  refine ⟨by linear_combination hw + ρ ^ 2 * (q * (2 * δ.val) + 1) * hq, ?_⟩
  simp only [Surf.poly, of_real, show ∀ x : Surd, (Arith.of x : ℝ) = x.val from fun _ => rfl]
  rw [frame_shift hoc, frame_dot_self KK NN NK]
  linear_combination hw + ((q * (2 * δ.val) + 1) * ρ ^ 2 -
    (R.val * R.val + r.val * r.val + δ.val * δ.val + z.val * z.val -
    r2.val + 2 * R.val * r.val * X - 2 * r.val * z.val * Y)) * hq + r.val ^ 2 * hXY

/-- `tubeOf` gives a unit vector `n` across the axis `k`, and a level and a radicand such that at each angle round the
tube, the point at that level across the axis, at `r` times the sine along it and at `w` along `k × n`, where `w²` is
the radicand, is as far from the axis as the angle says and lies on `t`. -/
theorem tubeOf_spec {c k : P3} {R r : Surd} {t : Surf} (hc : c.Fit) (hk : k.Fit) (hR : R.Fit) (hr : r.Fit) (ht : t.Fit)
    (KK : k.real.dot k.real = 1) {n : P3} {m : Surd × Surd × Surd × Surd × Surd × Surd}
    {d : Surd × List (Surd × Surd × Surd)} (h : tubeOf c k R r t = .ok (n, m, d)) :
    n.Fit ∧ MeanFit m ∧ RootFit d ∧ n.real.dot n.real = 1 ∧ n.real.dot k.real = 0 ∧
      ∀ X Y w : ℝ, X * X + Y * Y = 1 → w * w = underOf d X Y →
        levelOf m X Y * levelOf m X Y + w * w = (R.val + r.val * X) ^ 2 ∧
        t.poly (c.real + n.real.smul (levelOf m X Y) + k.real.smul (r.val * Y) + (k.real.cross n.real).smul w) = 0 := by
  cases t <;> first
    | exact tubeOf_plane hc hk hR hr ht.1 ht.2 KK h
    | exact tubeOf_cyl hc hk hR hr ht.1 ht.2.1 ht.2.2 KK h
    | exact tubeOf_cone hc hk hR hr ht.1 ht.2.1 ht.2.2 KK h
    | exact tubeOf_sphere hc hk hR hr ht.1 ht.2 KK h
    | simp [tubeOf] at h

/-- The intersection curve `Surf.tubed` gives of a torus and a surface lies on both: at every angle round the tube,
with cosine `X` and sine `Y`, at either root `w` of its radicand. -/
theorem tubed_on {s t : Surf} {a : Tubed} (hs : s.Fit) (ht : t.Fit) (h : Surf.tubed s t = .ok a) {X Y w : ℝ}
    (hXY : X * X + Y * Y = 1) (hw : w * w = underOf a.root X Y) :
    s.poly (a.pointAt X Y w) = 0 ∧ t.poly (a.pointAt X Y w) = 0 := by
  cases s
  case torus c ax R r =>
    obtain ⟨hc, hax, hR, hr⟩ := hs
    simp only [Surf.tubed, bind, Except.bind] at h
    by_cases hring : (decide (r.sign > 0) && decide ((R - r).sign > 0)) = true
    swap
    · simp [hring] at h
    by_cases h0 : (ax.dot ax).isZero = true
    · simp [hring, h0] at h
    simp only [hring, h0, ite_true, Bool.false_eq_true, ite_false] at h
    split at h
    · cases h
    rename_i l hl
    split at h
    · cases h
    rename_i v hv
    obtain ⟨n, m, d⟩ := v
    have ha : a = ⟨c, n, (ax.smul l.inv).cross n, (ax.smul l.inv).smul r, m, d⟩ := by
      split at h
      · simp at h
      split at h
      · simp at h
      simpa [pure, Except.pure] using h.symm
    subst ha
    obtain ⟨L, aa⟩ := rootOf_eq (fit_dot hax hax) hl
    rw [real_dot hax hax] at L aa
    have a0 : ax.real.dot ax.real ≠ 0 := fun z =>
      h0 ((Surd.isZero_spec (fit_dot hax hax)).2 (by rw [real_dot hax hax]; exact z))
    have lpos : 0 < l.val := by rw [L.2]; exact Real.sqrt_pos.2 (lt_of_le_of_ne aa (Ne.symm a0))
    have ll : l.val * l.val = ax.real.dot ax.real := by rw [L.2]; exact Real.mul_self_sqrt aa
    have I := Surd.inv_spec L.1
    have fk := fit_smul I.1 hax
    have rk : (ax.smul l.inv).real = ax.real.smul l.val⁻¹ := by rw [real_smul I.1 hax, I.2]
    have KK : (ax.smul l.inv).real.dot (ax.smul l.inv).real = 1 := by
      rw [rk]; simp only [V3.dot, smul_x, smul_y, smul_z] at ll ⊢; field_simp; linear_combination (-1 : ℝ) * ll
    have aK : ax.real = (ax.smul l.inv).real.smul l.val := by
      rw [rk]; apply V3.ext' <;> simp only [smul_x, smul_y, smul_z] <;> field_simp
    obtain ⟨fn, -, -, NN, NK, P⟩ := tubeOf_spec hc fk hR hr ht KK hv
    obtain ⟨hA, ht0⟩ := P X Y w hXY hw
    have pt : Tubed.pointAt ⟨c, n, (ax.smul l.inv).cross n, (ax.smul l.inv).smul r, m, d⟩ X Y w =
        c.real + n.real.smul (levelOf m X Y) + (ax.smul l.inv).real.smul (r.val * Y) +
          ((ax.smul l.inv).real.cross n.real).smul w := by
      simp only [Tubed.pointAt]
      rw [real_smul hr fk, real_cross fk fn]
      apply V3.ext' <;> simp only [add_x, add_y, add_z, smul_x, smul_y, smul_z] <;> ring
    rw [pt]
    exact ⟨torus_on ⟨hc, hax, hR, hr⟩ KK NN NK aK lpos.ne' hXY hA, ht0⟩
  all_goals simp [Surf.tubed] at h

/-- The coefficients of a curve round a torus's tube are fit. -/
def Tubed.Fit (a : Tubed) : Prop := a.c.Fit ∧ a.n.Fit ∧ a.u.Fit ∧ a.f.Fit ∧ MeanFit a.mean ∧ RootFit a.root

/-- `Surf.tubed` gives a curve with fit coefficients for fit surfaces. -/
theorem tubed_fit {s t : Surf} {a : Tubed} (hs : s.Fit) (ht : t.Fit) (h : Surf.tubed s t = .ok a) : a.Fit := by
  cases s
  case torus c ax R r =>
    obtain ⟨hc, hax, hR, hr⟩ := hs
    simp only [Surf.tubed, bind, Except.bind] at h
    by_cases hring : (decide (r.sign > 0) && decide ((R - r).sign > 0)) = true
    swap
    · simp [hring] at h
    by_cases h0 : (ax.dot ax).isZero = true
    · simp [hring, h0] at h
    simp only [hring, h0, ite_true, Bool.false_eq_true, ite_false] at h
    split at h
    · cases h
    rename_i l hl
    split at h
    · cases h
    rename_i v hv
    obtain ⟨n, m, d⟩ := v
    have ha : a = ⟨c, n, (ax.smul l.inv).cross n, (ax.smul l.inv).smul r, m, d⟩ := by
      split at h
      · simp at h
      split at h
      · simp at h
      simpa [pure, Except.pure] using h.symm
    subst ha
    obtain ⟨L, aa⟩ := rootOf_eq (fit_dot hax hax) hl
    rw [real_dot hax hax] at L aa
    have a0 : ax.real.dot ax.real ≠ 0 := fun z =>
      h0 ((Surd.isZero_spec (fit_dot hax hax)).2 (by rw [real_dot hax hax]; exact z))
    have ll : l.val * l.val = ax.real.dot ax.real := by rw [L.2]; exact Real.mul_self_sqrt aa
    have I := Surd.inv_spec L.1
    have fk := fit_smul I.1 hax
    have rk : (ax.smul l.inv).real = ax.real.smul l.val⁻¹ := by rw [real_smul I.1 hax, I.2]
    have KK : (ax.smul l.inv).real.dot (ax.smul l.inv).real = 1 := by
      have lpos : 0 < l.val := by rw [L.2]; exact Real.sqrt_pos.2 (lt_of_le_of_ne aa (Ne.symm a0))
      rw [rk]; simp only [V3.dot, smul_x, smul_y, smul_z] at ll ⊢; field_simp; linear_combination (-1 : ℝ) * ll
    obtain ⟨fn, fm, fd, -⟩ := tubeOf_spec hc fk hR hr ht KK hv
    exact ⟨hc, fn, fit_cross fk fn, fit_smul hr fk, fm, fd⟩
  all_goals simp [Surf.tubed] at h

/-- The value of the radicand that `Tubed.underJet` folds up, factor by factor. -/
private theorem underJet_c0 {x y : Surd} (hx : x.Fit) (hy : y.Fit) :
    ∀ (l : List (Surd × Surd × Surd)) (acc : Jet) (v : ℝ), (∀ g ∈ l, g.1.Fit ∧ g.2.1.Fit ∧ g.2.2.Fit) → acc.c0.Eq v →
      (l.foldl (fun acc g => acc * Tubed.factorAt g x y) acc).c0.Eq
        (v * (l.map fun g => g.1.val + g.2.1.val * x.val + g.2.2.val * y.val).prod)
  | [], _, v, _, h => by simpa using h
  | (p, q, r) :: l, acc, v, hl, h => by
    obtain ⟨hp, hq, hr⟩ := hl (p, q, r) (by simp)
    have e : (acc * Tubed.factorAt (p, q, r) x y).c0.Eq (v * (p.val + q.val * x.val + r.val * y.val)) :=
      h.mul ((((show p.Eq p.val from ⟨hp, rfl⟩).add ((show q.Eq q.val from ⟨hq, rfl⟩).mul ⟨hx, rfl⟩)).add
        ((show r.Eq r.val from ⟨hr, rfl⟩).mul ⟨hy, rfl⟩)))
    have := underJet_c0 hx hy l _ _ (fun g hg => hl g (List.mem_cons_of_mem _ hg)) e
    simpa only [List.foldl_cons, List.map_cons, List.prod_cons, mul_assoc] using this

/-- `Tubed.at` is the point `Tubed.pointAt` at the offset `w` along `u`, where `w` is a root of the radicand: not below
zero on the higher root and not above zero on the lower one. So `tubed_on` is about the points the kernel computes. -/
theorem Tubed.at_spec {a : Tubed} (ha : a.Fit) {x y : Surd} (hx : x.Fit) (hy : y.Fit) {high : Bool} {p : P3}
    (h : a.at x y high = some p) :
    ∃ w, w * w = underOf a.root x.val y.val ∧ (high = true → 0 ≤ w) ∧ (high = false → w ≤ 0) ∧
      p.real = a.pointAt x.val y.val w := by
  obtain ⟨c, n, u, f, ⟨m0, mx, my, xx, yy, xy⟩, ⟨κ, l⟩⟩ := a
  obtain ⟨hc, hn, hu, hf, ⟨h1, h2, h3, h4, h5, h6⟩, hκ, hl⟩ := ha
  have X : x.Eq x.val := ⟨hx, rfl⟩
  have Y : y.Eq y.val := ⟨hy, rfl⟩
  have M : (m0 + mx * x + my * y + xx * x * x + yy * y * y + xy * x * y).Eq
      (levelOf (m0, mx, my, xx, yy, xy) x.val y.val) :=
    (((((show m0.Eq _ from ⟨h1, rfl⟩).add ((show mx.Eq _ from ⟨h2, rfl⟩).mul X)).add ((show my.Eq _ from ⟨h3, rfl⟩).mul Y)).add
      (((show xx.Eq _ from ⟨h4, rfl⟩).mul X).mul X)).add (((show yy.Eq _ from ⟨h5, rfl⟩).mul Y).mul Y)).add
      (((show xy.Eq _ from ⟨h6, rfl⟩).mul X).mul Y)
  have U := underJet_c0 hx hy l ⟨κ, 0, 0⟩ κ.val hl ⟨hκ, rfl⟩
  simp only [Tubed.at, Tubed.under, Tubed.underJet, Tubed.level] at h
  cases hr : (List.foldl (fun acc g => acc * Tubed.factorAt g x y) (⟨κ, 0, 0⟩ : Jet) l).c0.root? with
  | none => simp [hr] at h
  | some w =>
    simp only [hr, Option.bind_eq_bind, Option.bind_some, Option.some.injEq] at h
    subst h
    obtain ⟨fw, vw, d0⟩ := Surd.root_spec U.1 hr
    have W : (if high then w else -w).Eq (if high then w.val else -w.val) := by
      cases high
      · exact (show w.Eq w.val from ⟨fw, rfl⟩).neg
      · exact ⟨fw, rfl⟩
    refine ⟨if high then w.val else -w.val, ?_, fun hi => by simp [hi, vw, Real.sqrt_nonneg],
      fun hi => by simp [hi, vw, Real.sqrt_nonneg], ?_⟩
    · have ww : w.val * w.val = underOf (κ, l) x.val y.val := by
        rw [vw, Real.mul_self_sqrt d0, U.2]; rfl
      cases high <;> simp [ww]
    · rw [real_add, real_add, real_add, real_smul M.1 hn, real_smul hy hf, real_smul W.1 hu, M.2, W.2]
      rfl

/-- Each point that `Tubed.at` gives of the intersection curve `Surf.tubed` gives of a torus and a surface, at an angle
round the tube, lies on both surfaces. -/
theorem tubed_at_on {s t : Surf} {a : Tubed} (hs : s.Fit) (ht : t.Fit) (h : Surf.tubed s t = .ok a) {x y : Surd}
    (hx : x.Fit) (hy : y.Fit) (hxy : x.val * x.val + y.val * y.val = 1) {high : Bool} {p : P3}
    (hp : a.at x y high = some p) : s.poly p.real = 0 ∧ t.poly p.real = 0 := by
  obtain ⟨w, hw, -, -, e⟩ := Tubed.at_spec (tubed_fit hs ht h) hx hy hp
  rw [e]
  exact tubed_on hs ht h hxy hw

/-! ### Two tori that a plane mirrors -/

/-- The squared length of `q` from its parts along two perpendicular vectors and across both. -/
private theorem across_both {a n : V3 ℝ} (an : a.dot n = 0) (q : V3 ℝ) :
    q.dot q * (a.dot a * n.dot n) = a.dot q * a.dot q * n.dot n + n.dot q * n.dot q * a.dot a +
      (a.cross n).dot q * (a.cross n).dot q := by
  simp only [V3.dot, V3.cross] at an ⊢
  linear_combination ((q.x * q.x + q.y * q.y + q.z * q.z) * (a.x * n.x + a.y * n.y + a.z * n.z) -
    2 * (a.x * q.x + a.y * q.y + a.z * q.z) * (n.x * q.x + n.y * q.y + n.z * q.z)) * an

/-- A torus's polynomial at `q` from the centre of a circle round its tube, where `e` leads from the torus's centre to that of the
circle and `n` is the normal of the plane that holds the axis and the circle: with `D = |q|² - r²`, it is
`D² + 4 D (R² + e · q)`, less `4 R²` times the squared distance of `q` from that plane. -/
theorem torus_from_tube {c a : P3} {R r : Surd} (hs : (Surf.torus c a R r).Fit) {n e : V3 ℝ} {μ : ℝ} (a0 : a.real.dot a.real ≠ 0)
    (an : a.real.dot n = 0) (he : e = (a.real.cross n).smul μ) (ee : e.dot e = R.val * R.val) (q : V3 ℝ) :
    (Surf.torus c a R r).poly (c.real + e + q) * n.dot n =
      ((q.dot q - r.val * r.val) ^ 2 + 4 * (q.dot q - r.val * r.val) * (R.val * R.val + e.dot q)) * n.dot n -
        4 * (R.val * R.val) * (n.dot q * n.dot q) := by
  obtain ⟨hc, ha, hR, hr⟩ := hs
  have eR : R.Eq R.val := ⟨hR, rfl⟩
  have er : r.Eq r.val := ⟨hr, rfl⟩
  have e1 := (eR.mul eR).sub (er.mul er)
  have e2 := ((eqNat 4).mul eR).mul eR
  simp only [Surf.poly, of_real, show ∀ x : Surd, (Arith.of x : ℝ) = x.val from fun _ => rfl, val_inv (fit_dot ha ha),
    real_dot ha ha, e1.2, e2.2]
  have G := across_both an q
  have cc : (a.real.cross n).dot (a.real.cross n) = a.real.dot a.real * n.dot n := by
    simp only [V3.dot, V3.cross] at an ⊢
    linear_combination (-(a.real.x * n.x + a.real.y * n.y + a.real.z * n.z)) * an
  have RR : R.val * R.val = μ * μ * (a.real.dot a.real * n.dot n) := by
    rw [← ee, he, ← cc]; simp only [V3.dot, smul_x, smul_y, smul_z]; ring
  have w : c.real + e + q - c.real = e + q := by
    apply V3.ext' <;> simp only [add_x, add_y, add_z, sub_x, sub_y, sub_z] <;> ring
  have ww : (e + q).dot (e + q) = R.val * R.val + 2 * e.dot q + q.dot q := by
    rw [← ee]; simp only [V3.dot, add_x, add_y, add_z]; ring
  have aw : a.real.dot (e + q) = a.real.dot q := by
    rw [he]; simp only [V3.dot, V3.cross, add_x, add_y, add_z, smul_x, smul_y, smul_z]; ring
  have eq : e.dot q = μ * (a.real.cross n).dot q := by rw [he]; simp only [V3.dot, smul_x, smul_y, smul_z]; ring
  rw [w, ww, aw, eq]
  field_simp
  linear_combination (-4 * (R.val * R.val)) * G - 4 * ((a.real.cross n).dot q * (a.real.cross n).dot q) * RR

/-- What two tori share that a plane mirrors, over the reals: `e` and `e'` lead from their centres to `m`, the centre of a circle
round both tubes, and `n` is the normal of the plane of the axes. -/
private theorem mirror_shared {P Q D z nn x x' RR : ℝ} (n0 : nn ≠ 0) (R0 : RR ≠ 0)
    (hP : P * nn = (D ^ 2 + 4 * D * (RR + x)) * nn - 4 * RR * (z * z))
    (hQ : Q * nn = (D ^ 2 + 4 * D * (RR + x')) * nn - 4 * RR * (z * z)) (P0 : P = 0) :
    Q = 0 ↔ x - x' = 0 ∨ (D = 0 ∧ z = 0) := by
  subst P0
  have k : Q * nn = 4 * D * (x' - x) * nn := by linear_combination hQ - hP
  have q : Q = 4 * D * (x' - x) := mul_right_cancel₀ n0 k
  constructor
  · intro h
    rw [h] at q
    rcases mul_eq_zero.1 q.symm with d | d
    · have d0 : D = 0 := by linarith
      refine Or.inr ⟨d0, ?_⟩
      rw [d0] at hP
      have : RR * (z * z) = 0 := by linarith
      exact mul_self_eq_zero.1 ((mul_eq_zero.1 this).resolve_left R0)
    · exact Or.inl (by linarith)
  · rintro (h | ⟨h, -⟩)
    · rw [q, show x' - x = 0 by linarith, mul_zero]
    · rw [q, h]; ring

private theorem out_spec {a n e : P3} {R l : Surd} {what : String} (ha : a.Fit) (hn : n.Fit) (hR : R.Fit)
    (hl : rootOf what ((a.cross n).dot (a.cross n)) = .ok l) (he : e = (a.cross n).smul (R * l.inv))
    (an : a.real.dot n.real = 0) (a0 : a.real.dot a.real ≠ 0) (n0 : n.real.dot n.real ≠ 0) :
    e.Fit ∧ ∃ μ : ℝ, e.real = (a.real.cross n.real).smul μ ∧ e.real.dot e.real = R.val * R.val := by
  have fv := fit_cross ha hn
  obtain ⟨L, vv⟩ := rootOf_eq (fit_dot fv fv) hl
  rw [real_dot fv fv, real_cross ha hn] at L vv
  have cc : (a.real.cross n.real).dot (a.real.cross n.real) = a.real.dot a.real * n.real.dot n.real := by
    simp only [V3.dot, V3.cross] at an ⊢
    linear_combination (-(a.real.x * n.real.x + a.real.y * n.real.y + a.real.z * n.real.z)) * an
  have ll : l.val * l.val = a.real.dot a.real * n.real.dot n.real := by rw [L.2, Real.mul_self_sqrt vv, cc]
  have l0 : l.val ≠ 0 := fun z => mul_ne_zero a0 n0 (by rw [← ll, z, zero_mul])
  have I := Surd.inv_spec L.1
  have M := (show R.Eq R.val from ⟨hR, rfl⟩).mul (show l.inv.Eq l.val⁻¹ from I)
  subst he
  refine ⟨fit_smul M.1 fv, R.val * l.val⁻¹, by rw [real_smul M.1 fv, real_cross ha hn, M.2], ?_⟩
  rw [real_smul M.1 fv, real_cross ha hn, M.2]
  have : ((a.real.cross n.real).smul (R.val * l.val⁻¹)).dot ((a.real.cross n.real).smul (R.val * l.val⁻¹)) =
      (R.val * l.val⁻¹) * (R.val * l.val⁻¹) * (a.real.cross n.real).dot (a.real.cross n.real) := by
    simp only [V3.dot, smul_x, smul_y, smul_z]; ring
  rw [this, cc, ← ll]
  field_simp

/-- `Surf.mirrored` gives, for two tori of the same size, the centre `m` of a circle round both tubes, the normal `n` of the plane
of the axes, and a plane, so that a point of the first torus is on the second one if and only if it is on that plane or on the
circle. -/
theorem mirrored_on {c a c' a' : P3} {R r R' r' : Surd} (hs : (Surf.torus c a R r).Fit) (ht : (Surf.torus c' a' R' r').Fit)
    {m n : P3} {flat : Surf} (h : (Surf.torus c a R r).mirrored (.torus c' a' R' r') = some (m, n, flat)) {p : V3 ℝ}
    (hp : (Surf.torus c a R r).poly p = 0) :
    (Surf.torus c' a' R' r').poly p = 0 ↔
      flat.poly p = 0 ∨ ((p - m.real).dot (p - m.real) = r.val * r.val ∧ n.real.dot (p - m.real) = 0) := by
  have hs' := hs
  have ht' := ht
  obtain ⟨hc, ha, hR, hr⟩ := hs
  obtain ⟨hc', ha', hR', hr'⟩ := ht
  simp only [Surf.mirrored, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.guard_eq_some'] at h
  obtain ⟨-, g, -, g', e, ⟨l, hl, he⟩, e', ⟨l', hl', he'⟩, ⟨x, x'⟩, hf, -, hw, ho⟩ := h
  have hN : ∃ N : P3, N = (if (a.cross a').isZero = true then a.cross (c' - c) else a.cross a') ∧ N.Fit ∧
      a.real.dot N.real = 0 ∧ a'.real.dot N.real = 0 := by
    refine ⟨_, rfl, ?_⟩
    by_cases z : (a.cross a').isZero = true
    · obtain ⟨zx, zy, zz⟩ := zero_parts (fit_cross ha ha') z
      rw [real_cross ha ha'] at zx zy zz
      rw [ite_eq_left z, real_cross ha (fit_sub3 hc' hc)]
      refine ⟨fit_cross ha (fit_sub3 hc' hc), ?_, ?_⟩
      · simp only [V3.dot, V3.cross]; ring
      · simp only [V3.dot, V3.cross] at zx zy zz ⊢
        linear_combination (-(c' - c).real.x) * zx - (c' - c).real.y * zy - (c' - c).real.z * zz
    · rw [ite_eq_right z, real_cross ha ha']
      refine ⟨fit_cross ha ha', ?_, ?_⟩ <;> · simp only [V3.dot, V3.cross]; ring
  obtain ⟨N, eN, fN, an, an'⟩ := hN
  rw [← eN] at g' hl he hl' he' ho
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at g g' hw
  obtain ⟨⟨⟨gR, gr⟩, ga⟩, ga'⟩ := g
  simp only [pure, Option.some.injEq, Prod.mk.injEq] at he he' ho
  obtain ⟨rfl, rfl, rfl⟩ := ho
  have nonzero : ∀ {v : P3}, v.Fit → v.isZero = false → v.real.dot v.real ≠ 0 := fun {v} hv z k => by
    rw [(isZero_dot hv).2 k] at z; cases z
  have told : ∀ {y : Res Surd} {l : Surd}, y.toOption = some l → y = .ok l := fun {y l} k => by
    cases y <;> simp_all [Except.toOption]
  have n0 := nonzero fN g'.1
  have a0 := nonzero ha ga
  have a0' := nonzero ha' ga'
  -- What holds of the way out from a centre holds of the opposite way.
  let Out := fun (b v : P3) => v.Fit ∧ ∃ μ : ℝ, v.real = (b.real.cross N.real).smul μ ∧ v.real.dot v.real = R.val * R.val
  have back : ∀ {b v : P3}, Out b v → Out b (-v) := fun {b v} ⟨fv, μ, k, k'⟩ => by
    refine ⟨fit_neg3 fv, -μ, ?_, ?_⟩
    · rw [real_neg3, k]; apply V3.ext' <;> simp only [smul_x, smul_y, smul_z] <;> ring
    · rw [real_neg3, ← k']; simp only [V3.dot]; ring
  have E : Out a e := out_spec ha fN hR (told hl) he.symm an a0 n0
  have E' : Out a' e' := out_spec ha' fN hR (told hl') he'.symm an' a0' n0
  have X : Out a x ∧ Out a' x' := by
    have k := List.mem_of_find?_eq_some hf
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at k
    rcases k with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [⟨E, E'⟩, ⟨E, back E'⟩, ⟨back E, E'⟩, ⟨back E, back E'⟩]
  obtain ⟨⟨fx, μ, xe, xx⟩, ⟨fx', μ', xe', xx'⟩⟩ := X
  have hz := List.find?_some hf
  have fd := fit_sub3 hc' hc
  obtain ⟨zx, zy, zz⟩ := zero_parts (fit_sub3 (fit_add3 fd fx') fx) hz
  simp only [real_sub3, real_add, add_x, add_y, add_z, sub_x, sub_y, sub_z] at zx zy zz
  have eR : R.val = R'.val := by
    have := (Surd.isZero_spec (Surd.sub_fit hR hR').1).1 gR; rw [Surd.val_sub] at this; linarith
  have er : r.val = r'.val := by
    have := (Surd.isZero_spec (Surd.sub_fit hr hr').1).1 gr; rw [Surd.val_sub] at this; linarith
  have R0 : R.val * R.val ≠ 0 := fun k => by
    rw [k] at xx xx'
    obtain ⟨u, v, w⟩ := dot_self.1 xx
    obtain ⟨u', v', w'⟩ := dot_self.1 xx'
    exact nonzero (fit_sub3 fx fx') hw (by rw [real_sub3]; simp only [V3.dot, sub_x, sub_y, sub_z, u, v, w, u', v', w']; ring)
  set q := p - (c + x).real with hq
  have e1 : p = c.real + x.real + q := by
    rw [hq, real_add]; apply V3.ext' <;> simp only [add_x, add_y, add_z, sub_x, sub_y, sub_z] <;> ring
  have e2 : p = c'.real + x'.real + q := by
    rw [hq, real_add]; apply V3.ext' <;> simp only [add_x, add_y, add_z, sub_x, sub_y, sub_z] <;> linarith
  have S := torus_from_tube hs' a0 an xe xx q
  have T := torus_from_tube ht' a0' an' xe' (by rw [xx', eR]) q
  rw [← e1] at S
  rw [← e2, ← eR, ← er] at T
  have F : (Surf.plane (x - x') ((x - x').dot (c + x))).poly p = x.real.dot q - x'.real.dot q := by
    simp only [Surf.poly, of_real, show ∀ x : Surd, (Arith.of x : ℝ) = x.val from fun _ => rfl]
    rw [real_dot (fit_sub3 fx fx') (fit_add3 hc fx), real_sub3, hq]
    simp only [V3.dot, sub_x, sub_y, sub_z]; ring
  rw [F, mirror_shared n0 R0 S T hp, sub_eq_zero (a := q.dot q)]

end LeanKernel
