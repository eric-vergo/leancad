import Proofs.Caps

/-!
# A circular arc as a side of an outline

In this file we prove that a circular arc, with the part of its disc that it cuts off with its chord, is a curved side
in the sense of `Arch.Capped`. An arc that ends where it starts is the whole circle, and its cap is the whole disc.

## Main definitions

* `LeanKernel.Planar.arcSide`: the arc about a centre from one point to another, turning one way or the other.

## Main statements

* `LeanKernel.Planar.arcCurve_eq`: the arc is what is on the circle on one side of its chord.
* `LeanKernel.Planar.capped_arcSide`: an arc is a curved side.

## Tags

circular arc, circular segment
-/

open Set Filter Topology

namespace LeanKernel.Planar

open Spec

/-- The square of the distance between two points of the plane. -/
def dsq (c z : ℝ × ℝ) : ℝ := (z.1 - c.1) * (z.1 - c.1) + (z.2 - c.2) * (z.2 - c.2)

theorem dsq_nonneg (c z : ℝ × ℝ) : 0 ≤ dsq c z := add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)

theorem dsq_pos {c z : ℝ × ℝ} (h : z ≠ c) : 0 < dsq c z := by
  refine lt_of_le_of_ne (dsq_nonneg c z) fun e => h ?_
  unfold dsq at e
  have h1 := mul_self_nonneg (z.1 - c.1)
  have h2 := mul_self_nonneg (z.2 - c.2)
  have e1 := mul_self_eq_zero.1 (by linarith : (z.1 - c.1) * (z.1 - c.1) = 0)
  have e2 := mul_self_eq_zero.1 (by linarith : (z.2 - c.2) * (z.2 - c.2) = 0)
  exact Prod.ext (by linarith) (by linarith)

theorem continuous_dsq (c : ℝ × ℝ) : Continuous (dsq c) := by unfold dsq; fun_prop

theorem dsq_combo (c x y : ℝ × ℝ) {u v : ℝ} (uv : u + v = 1) :
    dsq c (u • x + v • y) = u * dsq c x + v * dsq c y - u * v * dsq x y := by
  obtain rfl : v = 1 - u := by linarith
  simp only [dsq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

/-- The points of an arc. -/
def arcCurve (c a : ℝ × ℝ) (s : ℤ) (b : ℝ × ℝ) : Set (ℝ × ℝ) :=
  {x | ∃ Θ ∈ Ioc (0 : ℝ) (2 * Real.pi), c + rot (s * Θ) (a - c) = b ∧
    ∃ θ ∈ Icc (0 : ℝ) Θ, x = c + rot (s * θ) (a - c)}

/-- An arc about `c` from `a` to `b`, counter-clockwise where `s` is `1` and clockwise where it is `-1`, with what its
chord cuts off the disc on the side of the arc. -/
def arcSide (c a : ℝ × ℝ) (s : ℤ) (b : ℝ × ℝ) : Arch :=
  ⟨a, b, arcCurve c a s b, {z | dsq c z ≤ dsq c a ∧ 0 ≤ -s * cross2 a b z}, s⟩

section Arc

variable {c a b : ℝ × ℝ} {s : ℤ}

/-- The point of the circle through `a` after an angle. -/
private noncomputable def at_ (c a : ℝ × ℝ) (s : ℤ) (θ : ℝ) : ℝ × ℝ := c + rot (s * θ) (a - c)

private theorem at_zero : at_ c a s 0 = a := by
  refine Prod.ext ?_ ?_ <;> simp [at_, rot]

private theorem continuous_at_ : Continuous (at_ c a s) := by unfold at_ rot; fun_prop

private theorem dsq_at (θ : ℝ) : dsq c (at_ c a s θ) = dsq c a := by
  simp only [dsq, at_, rot, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, add_sub_cancel_left]
  linear_combination ((a.1 - c.1) ^ 2 + (a.2 - c.2) ^ 2) * Real.sin_sq_add_cos_sq (s * θ)

variable (hs : s = 1 ∨ s = -1)
include hs

private theorem at_two_pi : at_ c a s (2 * Real.pi) = a := by
  have h1 : Real.cos (s * (2 * Real.pi)) = 1 := Real.cos_int_mul_two_pi s
  have h2 : Real.sin (s * (2 * Real.pi)) = 0 := by
    rcases hs with rfl | rfl
    · simp
    · push_cast; rw [neg_one_mul, Real.sin_neg, Real.sin_two_pi, neg_zero]
  refine Prod.ext ?_ ?_ <;> simp [at_, rot, h1, h2]

/-- How far the points of the circle are to the side of the chord. -/
private theorem side_at (Θ θ : ℝ) : -s * cross2 a (at_ c a s Θ) (at_ c a s θ) =
    4 * dsq c a * (Real.sin (Θ / 2) * Real.sin ((Θ - θ) / 2) * Real.sin (θ / 2)) := by
  have e1 : Θ = 2 * (Θ / 2) := by ring
  have e2 : θ = 2 * (θ / 2) := by ring
  have e3 : (Θ - θ) / 2 = Θ / 2 - θ / 2 := by ring
  have p1 := Real.sin_sq_add_cos_sq (Θ / 2)
  have p2 := Real.sin_sq_add_cos_sq (θ / 2)
  have c1 : Real.cos Θ = 1 - 2 * Real.sin (Θ / 2) ^ 2 := by
    conv_lhs => rw [e1, Real.cos_two_mul]
    linarith
  have c2 : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
    conv_lhs => rw [e2, Real.cos_two_mul]
    linarith
  have s1 : Real.sin Θ = 2 * Real.sin (Θ / 2) * Real.cos (Θ / 2) := by conv_lhs => rw [e1, Real.sin_two_mul]
  have s2 : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by conv_lhs => rw [e2, Real.sin_two_mul]
  rw [e3, Real.sin_sub]
  rcases hs with rfl | rfl <;>
    simp only [cross2, at_, rot, dsq, Int.cast_one, Int.cast_neg, one_mul, neg_mul, Real.cos_neg, Real.sin_neg,
      Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, c1, c2, s1, s2] <;> ring

private theorem exists_angle (pos : 0 < dsq c a) (hb : dsq c b = dsq c a) :
    ∃ Θ ∈ Ioc (0 : ℝ) (2 * Real.pi), at_ c a s Θ = b := by
  have unit : ((a.1 - c.1) * (b.1 - c.1) + (a.2 - c.2) * (b.2 - c.2)) / dsq c a *
      (((a.1 - c.1) * (b.1 - c.1) + (a.2 - c.2) * (b.2 - c.2)) / dsq c a) +
      ((a.1 - c.1) * (b.2 - c.2) - (a.2 - c.2) * (b.1 - c.1)) / dsq c a *
      (((a.1 - c.1) * (b.2 - c.2) - (a.2 - c.2) * (b.1 - c.1)) / dsq c a) = 1 := by
    have : ((a.1 - c.1) * (b.1 - c.1) + (a.2 - c.2) * (b.2 - c.2)) ^ 2 +
        ((a.1 - c.1) * (b.2 - c.2) - (a.2 - c.2) * (b.1 - c.1)) ^ 2 = dsq c a * dsq c b := by unfold dsq; ring
    rw [hb] at this
    field_simp
    linarith
  obtain ⟨φ, h1, h2⟩ : ∃ φ : ℝ, Real.cos φ = ((a.1 - c.1) * (b.1 - c.1) + (a.2 - c.2) * (b.2 - c.2)) / dsq c a ∧
      Real.sin φ = ((a.1 - c.1) * (b.2 - c.2) - (a.2 - c.2) * (b.1 - c.1)) / dsq c a := by
    generalize ((a.1 - c.1) * (b.1 - c.1) + (a.2 - c.2) * (b.2 - c.2)) / dsq c a = x at unit ⊢
    generalize ((a.1 - c.1) * (b.2 - c.2) - (a.2 - c.2) * (b.1 - c.1)) / dsq c a = y at unit ⊢
    have n : ‖(⟨x, y⟩ : ℂ)‖ = 1 := by
      rw [Complex.norm_def, Complex.normSq_mk, unit, Real.sqrt_one]
    have z : (⟨x, y⟩ : ℂ) ≠ 0 := fun e => by rw [e] at n; simp at n
    exact ⟨Complex.arg ⟨x, y⟩, by rw [Complex.cos_arg z, n]; simp, by rw [Complex.sin_arg, n]; simp⟩
  have reach : at_ c a s (s * φ) = b := by
    have e : (s : ℝ) * (s * φ) = φ := by rcases hs with rfl | rfl <;> simp
    have ne := pos.ne'
    refine Prod.ext ?_ ?_ <;> simp only [at_, rot, e, h1, h2, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub] <;>
      field_simp <;> unfold dsq <;> ring
  have p : 0 < 2 * Real.pi := Real.two_pi_pos
  refine ⟨toIocMod p 0 (s * φ), by simpa using toIocMod_mem_Ioc p 0 (s * φ), ?_⟩
  rw [← reach, ← self_sub_toIocDiv_zsmul]
  set k := toIocDiv p 0 (s * φ)
  have c1 : Real.cos (s * (s * φ - k • (2 * Real.pi))) = Real.cos (s * (s * φ)) := by
    rw [← Real.cos_add_int_mul_two_pi _ (s * k)]; congr 1; simp only [zsmul_eq_mul]; push_cast; ring
  have c2 : Real.sin (s * (s * φ - k • (2 * Real.pi))) = Real.sin (s * (s * φ)) := by
    rw [← Real.sin_add_int_mul_two_pi _ (s * k)]; congr 1; simp only [zsmul_eq_mul]; push_cast; ring
  simp only [at_, rot, c1, c2]

omit hs in
private theorem half_pos {x : ℝ} (h0 : 0 < x) (h1 : x < 2 * Real.pi) : 0 < Real.sin (x / 2) :=
  Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)

private theorem at_inj (pos : 0 < dsq c a) {θ θ' : ℝ} (h1 : θ < θ') (h2 : θ' < θ + 2 * Real.pi) :
    at_ c a s θ ≠ at_ c a s θ' := by
  intro e
  -- The square of the distance between the two points.
  have k : dsq (at_ c a s θ) (at_ c a s θ') = 4 * dsq c a * Real.sin ((θ' - θ) / 2) ^ 2 := by
    have c0 : Real.cos (θ' - θ) = 1 - 2 * Real.sin ((θ' - θ) / 2) ^ 2 := by
      have := Real.cos_two_mul ((θ' - θ) / 2)
      rw [show 2 * ((θ' - θ) / 2) = θ' - θ by ring] at this
      linarith [Real.sin_sq_add_cos_sq ((θ' - θ) / 2)]
    have c3 : Real.sin ((θ' - θ) / 2) ^ 2 = (1 - (Real.cos θ' * Real.cos θ + Real.sin θ' * Real.sin θ)) / 2 := by
      rw [← Real.cos_sub]; linarith
    rw [c3]
    have p1 := Real.sin_sq_add_cos_sq θ
    have p2 := Real.sin_sq_add_cos_sq θ'
    rcases hs with rfl | rfl <;>
      simp only [at_, rot, dsq, Int.cast_one, Int.cast_neg, one_mul, neg_mul, Real.cos_neg, Real.sin_neg,
        Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub] <;>
      linear_combination ((a.1 - c.1) ^ 2 + (a.2 - c.2) ^ 2) * p1 + ((a.1 - c.1) ^ 2 + (a.2 - c.2) ^ 2) * p2
  rw [e, show dsq (at_ c a s θ') (at_ c a s θ') = 0 by simp [dsq]] at k
  have := half_pos (x := θ' - θ) (by linarith) (by linarith)
  have := mul_pos (mul_pos four_pos pos) (pow_pos this 2)
  linarith

variable (pos : 0 < dsq c a) (hb : dsq c b = dsq c a)
include pos hb

/-- The points of an arc are those of its circle that are on one side of its chord, or on it. -/
theorem arcCurve_eq : arcCurve c a s b = {z | dsq c z = dsq c a ∧ 0 ≤ -s * cross2 a b z} := by
  ext z
  constructor
  · rintro ⟨Θ, hΘ, e, θ, hθ, rfl⟩
    change dsq c (at_ c a s θ) = _ ∧ 0 ≤ -(s : ℝ) * cross2 a b (at_ c a s θ)
    refine ⟨dsq_at θ, ?_⟩
    rw [← e]
    change 0 ≤ -(s : ℝ) * cross2 a (at_ c a s Θ) (at_ c a s θ)
    rw [side_at hs]
    have n : ∀ x : ℝ, 0 ≤ x → x ≤ 2 * Real.pi → 0 ≤ Real.sin (x / 2) := fun x h0 h1 =>
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    exact mul_nonneg (mul_nonneg zero_le_four pos.le) (mul_nonneg (mul_nonneg (n _ hΘ.1.le hΘ.2)
      (n _ (by linarith [hθ.2]) (by linarith [hθ.1, hΘ.2]))) (n _ hθ.1 (hθ.2.trans hΘ.2)))
  · rintro ⟨h1, h2⟩
    obtain ⟨Θ, hΘ, e⟩ := exists_angle (s := s) hs pos hb
    obtain ⟨θ, hθ, e'⟩ := exists_angle (s := s) hs pos h1
    refine ⟨Θ, hΘ, e, ?_⟩
    rcases le_or_gt θ Θ with k | k
    · exact ⟨θ, ⟨hθ.1.le, k⟩, e'.symm⟩
    rcases eq_or_lt_of_le hθ.2 with q | q
    · exact ⟨0, ⟨le_rfl, hΘ.1.le⟩, by rw [← e', q, at_two_pi hs]; exact at_zero.symm⟩
    · rw [← e, ← e', side_at hs] at h2
      have s1 := half_pos hΘ.1 (k.trans q)
      have s2 := half_pos hθ.1 q
      have s3 := half_pos (x := θ - Θ) (by linarith) (by linarith [hΘ.1])
      have s4 : Real.sin ((Θ - θ) / 2) = -Real.sin ((θ - Θ) / 2) := by rw [← Real.sin_neg]; congr 1; ring
      rw [s4] at h2
      have := mul_pos (mul_pos four_pos pos) (mul_pos (mul_pos s1 s3) s2)
      nlinarith

omit hs pos in
/-- A point of the line of the chord, by its place between the ends of the chord. -/
theorem on_chord (ab : a ≠ b) {z : ℝ × ℝ} (h : cross2 a b z = 0) :
    ∃ t : ℝ, z = a + t • (b - a) ∧ dsq c z = dsq c a - t * (1 - t) * dsq a b := by
  have p := dsq_pos ab.symm
  have hz : z = a + (((z.1 - a.1) * (b.1 - a.1) + (z.2 - a.2) * (b.2 - a.2)) / dsq a b) • (b - a) := by
    simp only [cross2] at h
    have ne := p.ne'
    refine Prod.ext ?_ ?_ <;>
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub, smul_eq_mul] <;>
      field_simp <;> unfold dsq
    · linear_combination (-(b.2 - a.2)) * h
    · linear_combination (b.1 - a.1) * h
  refine ⟨_, hz, ?_⟩
  generalize ((z.1 - a.1) * (b.1 - a.1) + (z.2 - a.2) * (b.2 - a.2)) / dsq a b = t at hz
  subst hz
  have := dsq_combo c a b (u := 1 - t) (v := t) (by ring)
  rw [hb] at this
  rw [show a + t • (b - a) = (1 - t) • a + t • b by simp only [smul_sub, sub_smul, one_smul]; abel, this]
  ring

omit hs pos in
private theorem chord_in {z : ℝ × ℝ} (h : z ∈ segment ℝ a b) : dsq c z ≤ dsq c a := by
  obtain ⟨u, v, u0, v0, uv, rfl⟩ := h
  rw [dsq_combo c a b uv, hb]
  have := mul_nonneg (mul_nonneg u0 v0) (dsq_nonneg a b)
  have e : u * dsq c a + v * dsq c a = dsq c a := by rw [← add_mul, uv, one_mul]
  linarith

omit hs pos in
/-- A point of the line of the chord that is in the disc is on the chord. -/
theorem mem_chord (ab : a ≠ b) {z : ℝ × ℝ} (h : cross2 a b z = 0) (hz : dsq c z ≤ dsq c a) : z ∈ segment ℝ a b := by
  obtain ⟨t, e, d⟩ := on_chord hb ab h
  have p := dsq_pos ab.symm
  have tp : 0 ≤ t * (1 - t) := by
    by_contra n
    nlinarith [mul_pos (neg_pos.2 (not_le.1 n)) p]
  rw [segment_eq_image']
  exact ⟨t, ⟨by nlinarith, by nlinarith⟩, e.symm⟩

omit hs pos in
/-- The line of the chord meets the circle at the ends of the chord only. -/
theorem mem_ends (ab : a ≠ b) {z : ℝ × ℝ} (h : cross2 a b z = 0) (hz : dsq c z = dsq c a) : z = a ∨ z = b := by
  obtain ⟨t, e, k⟩ := on_chord hb ab h
  rw [hz] at k
  have : t * (1 - t) = 0 := (mul_eq_zero.1 (by linarith : t * (1 - t) * dsq a b = 0)).resolve_right (dsq_pos ab.symm).ne'
  rcases mul_eq_zero.1 this with t0 | t1
  · left; rw [e, t0]; simp
  · right; rw [e, show t = 1 by linarith]; simp

/-- A circular arc is a curved side of an outline. -/
theorem capped_arcSide : (arcSide c a s b).Capped := by
  have mem : ∀ z, z ∈ arcCurve c a s b ↔ dsq c z = dsq c a ∧ 0 ≤ -(s : ℝ) * cross2 a b z := fun z => by
    rw [arcCurve_eq hs pos hb]; rfl
  have caps : (arcSide c a s b).cap = {z | dsq c z ≤ dsq c a ∧ 0 ≤ -(s : ℝ) * cross2 a b z} := rfl
  have caa : cross2 a b a = 0 := by simp only [cross2]; ring
  have cab : cross2 a b b = 0 := by simp only [cross2]; ring
  have contf : Continuous fun z => -(s : ℝ) * cross2 a b z := continuous_const.mul (continuous_cross2 a b)
  have s0 : (-s : ℝ) ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  have closed : IsClosed (arcSide c a s b).cap := by
    rw [caps]
    exact (isClosed_le (continuous_dsq c) continuous_const).inter (isClosed_le continuous_const contf)
  have inner : ∀ z, dsq c z < dsq c a → a = b ∨ 0 < -(s : ℝ) * cross2 a b z → z ∈ interior (arcSide c a s b).cap := by
    intro z h1 h2
    refine mem_interior_iff_mem_nhds.2 ?_
    have k1 : ∀ᶠ w in 𝓝 z, dsq c w < dsq c a := (isOpen_lt (continuous_dsq c) continuous_const).mem_nhds h1
    rcases h2 with rfl | h2
    · filter_upwards [k1] with w hw
      exact ⟨hw.le, by simp [cross2]⟩
    · filter_upwards [k1, contf.continuousAt.eventually (lt_mem_nhds h2)] with w hw hw'
      exact ⟨hw.le, le_of_lt hw'⟩
  have line : ∀ z, a ≠ b → cross2 a b z = 0 → z ∉ interior (arcSide c a s b).cap := by
    intro z ab h k
    obtain ⟨w, h1, h2⟩ := mem_closure_iff.1 (mem_closure_left ab h (neg_ne_zero.2 s0)) _ isOpen_interior k
    have := (interior_subset h1).2
    simp only [mem_ofPred_eq] at h2
    linarith
  have start : a ∈ arcCurve c a s b := (mem a).2 ⟨rfl, by rw [caa, mul_zero]⟩
  have stop : b ∈ arcCurve c a s b := (mem b).2 ⟨hb, by rw [cab, mul_zero]⟩
  have rim : ∀ z, dsq c z = dsq c a → ∀ t : ℝ, dsq c (z + t • (z - c)) = (1 + t) ^ 2 * dsq c a := by
    intro z hz t
    rw [← hz]
    simp only [dsq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
    ring
  have cconv : Convex ℝ (arcSide c a s b).cap := by
    rintro x ⟨x1, x2⟩ y ⟨y1, y2⟩ u v u0 v0 uv
    refine ⟨?_, ?_⟩
    · rw [dsq_combo c x y uv]
      have := mul_nonneg (mul_nonneg u0 v0) (dsq_nonneg x y)
      have e : u * dsq c a + v * dsq c a = dsq c a := by rw [← add_mul, uv, one_mul]
      nlinarith [mul_le_mul_of_nonneg_left x1 u0, mul_le_mul_of_nonneg_left y1 v0]
    · rw [cross2_combo uv]
      nlinarith [mul_nonneg u0 x2, mul_nonneg v0 y2]
  obtain ⟨Θ, hΘ, e⟩ := exists_angle (s := s) hs pos hb
  refine
    { start_mem := start
      stop_mem := stop
      thin := ?_, edge := ?_, beside := ?_, bounded := ?_, turned := hs, convex := cconv, closed_cap := closed
      body := ?_, way := ?_, curve_sub := ?_, curve_out := ?_, chord_out := ?_, bent := ?_, meet := ?_ }
  · refine thin_of_ray ?_ fun z hz => ⟨z - c, ?_⟩
    · change IsClosed (arcCurve c a s b)
      rw [arcCurve_eq hs pos hb]
      exact (isClosed_eq (continuous_dsq c) continuous_const).inter (isClosed_le continuous_const contf)
    · have f : ∃ᶠ t : ℝ in 𝓝 0, 0 < t := (frequently_nhdsWithin_iff (s := Ioi 0) (p := fun _ => True)).1
        (Eventually.frequently (by simp)) |>.mono fun _ h => h.2
      refine f.mono fun t t0 k => ?_
      have := ((mem _).1 k).1
      rw [rim z ((mem z).1 hz).1] at this
      nlinarith [mul_pos t0 pos, mul_pos (mul_pos t0 t0) pos]
  · intro z hz
    have hc : z ∈ (arcSide c a s b).cap := closed.closure_eq ▸ hz.1
    rcases eq_or_lt_of_le hc.1 with k | k
    · exact .inl ((mem z).2 ⟨k, hc.2⟩)
    · have hn : ¬(a = b ∨ 0 < -(s : ℝ) * cross2 a b z) := fun q => hz.2 (inner z k q)
      rw [not_or] at hn
      have z0 : cross2 a b z = 0 := (mul_eq_zero.1 (le_antisymm (not_lt.1 hn.2) hc.2)).resolve_left s0
      obtain ⟨t, e, d⟩ := on_chord hb hn.1 z0
      have tp : 0 < t * (1 - t) := by
        by_contra n
        nlinarith [mul_nonneg (neg_nonneg.2 (not_lt.1 n)) (dsq_nonneg a b)]
      refine .inr ?_
      change z ∈ segment ℝ a b
      rw [segment_eq_image']
      refine ⟨t, ⟨?_, ?_⟩, e.symm⟩ <;> nlinarith
  · intro y hy n
    have hy : y ∈ segment ℝ a b := hy
    have y0 := cross2_eq_zero_of_mem hy
    have d : dsq c y < dsq c a := lt_of_le_of_ne (chord_in hb hy) fun k => n ((mem y).2 ⟨k, by rw [y0, mul_zero]⟩)
    refine ⟨hs, ?_⟩
    filter_upwards [(isOpen_lt (continuous_dsq c) continuous_const).mem_nhds d] with w hw
    exact ⟨fun k => k.2, fun k => ⟨le_of_lt hw, k⟩⟩
  · refine (Metric.isBounded_closedBall (x := c) (r := dsq c a + 1)).subset fun z hz => ?_
    have h1 : dsq c z ≤ dsq c a := hz.1
    have h0 := h1
    unfold dsq at h1
    rw [Metric.mem_closedBall, Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq]
    have q1 := mul_self_nonneg (z.1 - c.1)
    have q2 := mul_self_nonneg (z.2 - c.2)
    have big : ∀ x R : ℝ, x * x ≤ R → |x| ≤ R + 1 := fun x R h => abs_le.2 ⟨by nlinarith, by nlinarith⟩
    refine ⟨big _ _ ?_, big _ _ ?_⟩
    · unfold dsq; linarith
    · unfold dsq; linarith
  · -- Halfway from the start to the middle of the arc.
    have pi := Real.pi_pos
    have ne := at_inj (s := s) hs pos (θ := 0) (θ' := Θ / 2) (by linarith [hΘ.1]) (by linarith [hΘ.2])
    rw [at_zero] at ne
    refine ⟨(1 / 2 : ℝ) • a + (1 / 2 : ℝ) • at_ c a s (Θ / 2), inner _ ?_ ?_⟩
    · rw [dsq_combo c _ _ (by norm_num), dsq_at]
      nlinarith [dsq_pos ne.symm]
    · by_cases ab : a = b
      · exact .inl ab
      right
      have lt : Θ < 2 * Real.pi := lt_of_le_of_ne hΘ.2 fun k => ab (by rw [← e, k, at_two_pi hs])
      rw [cross2_combo (by norm_num), caa, ← e]
      have := side_at hs (c := c) (a := a) Θ (Θ / 2)
      have s1 := half_pos hΘ.1 lt
      have s2 := half_pos (x := Θ - Θ / 2) (by linarith [hΘ.1]) (by linarith)
      have s3 := half_pos (x := Θ / 2) (by linarith [hΘ.1]) (by linarith)
      have p := mul_pos (mul_pos four_pos pos) (mul_pos (mul_pos s1 s2) s3)
      rw [← this] at p
      linarith
  · refine ⟨fun t => at_ c a s (Θ * t), (continuous_at_.comp (continuous_const.mul continuous_id)).continuousOn, ?_, ?_,
      ?_, ?_, ?_⟩
    · have go : ∀ x ∈ Ico (0 : ℝ) 1, ∀ y ∈ Ico (0 : ℝ) 1, x < y → at_ c a s (Θ * x) ≠ at_ c a s (Θ * y) := by
        intro x hx y hy xy
        refine at_inj hs pos (mul_lt_mul_of_pos_left xy hΘ.1) ?_
        nlinarith [mul_nonneg hΘ.1.le hx.1, mul_lt_mul_of_pos_left hy.2 hΘ.1, hΘ.2]
      intro x hx y hy k
      by_contra n
      rcases lt_or_gt_of_ne n with q | q
      · exact go x hx y hy q k
      · exact go y hy x hx q k.symm
    · change at_ c a s (Θ * 0) = a
      rw [mul_zero]; exact at_zero
    · change at_ c a s (Θ * 1) = b
      rw [mul_one]; exact e
    · ext z
      constructor
      · rintro ⟨t, ht, rfl⟩
        exact ⟨Θ, hΘ, e, Θ * t, ⟨mul_nonneg hΘ.1.le ht.1, by nlinarith [hΘ.1, ht.2]⟩, rfl⟩
      · intro hz
        obtain ⟨h1, h2⟩ := (mem z).1 hz
        obtain ⟨Θ', hΘ', e', θ, hθ, rfl⟩ : z ∈ arcCurve c a s b := hz
        -- The angle of the arc is told by its ends.
        have same : Θ' = Θ := by
          have k : at_ c a s Θ' = at_ c a s Θ := (e'.trans e.symm : _)
          by_contra n
          rcases lt_or_gt_of_ne n with q | q
          · exact at_inj hs pos q (by linarith [hΘ.2, hΘ'.1]) k
          · exact at_inj hs pos q (by linarith [hΘ'.2, hΘ.1]) k.symm
        subst same
        refine ⟨θ / Θ', ⟨div_nonneg hθ.1 hΘ.1.le, div_le_one_of_le₀ hθ.2 hΘ.1.le⟩, ?_⟩
        change at_ c a s (Θ' * (θ / Θ')) = at_ c a s θ
        rw [mul_div_cancel₀ _ hΘ.1.ne']
    · intro t ht
      have p0 := mul_pos hΘ.1 ht.1
      have p1 := mul_lt_mul_of_pos_left ht.2 hΘ.1
      rw [mul_one] at p1
      constructor
      · intro k
        have := at_inj (s := s) hs pos (θ := 0) (θ' := Θ * t) p0 (by linarith [hΘ.2])
        rw [at_zero] at this
        exact this k.symm
      · intro k
        exact at_inj (s := s) hs pos p1 (by linarith [hΘ.2]) (k.trans e.symm)
  · exact fun z hz => ⟨((mem z).1 hz).1.le, ((mem z).1 hz).2⟩
  · intro z hz k
    have hz := ((mem z).1 hz).1
    have c : Tendsto (fun t : ℝ => z + t • (z - c)) (𝓝[>] 0) (𝓝 z) :=
      (Continuous.tendsto' (by fun_prop) 0 z (by simp)).mono_left nhdsWithin_le_nhds
    obtain ⟨t, h1, t0⟩ := ((c.eventually (isOpen_interior.mem_nhds k)).and self_mem_nhdsWithin).exists
    have := (interior_subset h1).1
    rw [rim z hz] at this
    have t0 : 0 < t := t0
    nlinarith [mul_pos t0 pos, mul_pos (mul_pos t0 t0) pos]
  · intro z hz
    have hz : z ∈ segment ℝ a b := hz
    by_cases ab : a = b
    · subst ab
      rw [segment_same] at hz
      obtain rfl := hz
      intro k
      have c : Tendsto (fun t : ℝ => z + t • (z - c)) (𝓝[>] 0) (𝓝 z) :=
        (Continuous.tendsto' (by fun_prop) 0 z (by simp)).mono_left nhdsWithin_le_nhds
      obtain ⟨t, h1, t0⟩ := ((c.eventually (isOpen_interior.mem_nhds k)).and self_mem_nhdsWithin).exists
      have := (interior_subset h1).1
      rw [rim z rfl] at this
      have t0 : 0 < t := t0
      nlinarith [mul_pos t0 pos, mul_pos (mul_pos t0 t0) pos]
    · exact line z ab (cross2_eq_zero_of_mem hz)
  · rintro u hu v hv uv n1 n2 z ⟨x, y, x0, y0, xy, rfl⟩
    obtain ⟨u1, u2⟩ := (mem u).1 hu
    obtain ⟨v1, v2⟩ := (mem v).1 hv
    refine inner _ ?_ ?_
    · rw [dsq_combo c u v xy, u1, v1]
      have e : x * dsq c a + y * dsq c a = dsq c a := by rw [← add_mul, xy, one_mul]
      nlinarith [mul_pos (mul_pos x0 y0) (dsq_pos uv.symm)]
    · by_cases ab : a = b
      · exact .inl ab
      right
      rw [cross2_combo xy]
      have k1 := mul_nonneg x0.le u2
      have k2 := mul_nonneg y0.le v2
      by_contra n
      have z1 : x * (-(s : ℝ) * cross2 a b u) = 0 := by linarith
      have z2 : y * (-(s : ℝ) * cross2 a b v) = 0 := by linarith
      have w1 := ((mul_eq_zero.1 ((mul_eq_zero.1 z1).resolve_left x0.ne')).resolve_left s0)
      have w2 := ((mul_eq_zero.1 ((mul_eq_zero.1 z2).resolve_left y0.ne')).resolve_left s0)
      rcases mem_ends hb ab w1 u1 with rfl | rfl <;> rcases mem_ends hb ab w2 v1 with rfl | rfl
      · exact uv rfl
      · exact n1 ⟨rfl, rfl⟩
      · exact n2 ⟨rfl, rfl⟩
      · exact uv rfl
  · intro z hz hc
    have hc : z ∈ segment ℝ a b := hc
    by_cases ab : a = b
    · subst ab; rw [segment_same] at hc; exact .inl hc
    · exact mem_ends hb ab (cross2_eq_zero_of_mem hc) ((mem z).1 hz).1

end Arc

end LeanKernel.Planar
