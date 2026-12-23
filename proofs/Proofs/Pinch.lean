import Proofs.Halving
import Proofs.Kinds
import Proofs.WellFormed

/-!
# Points near a surface that comes to a point

This file proves that the bounds of `Surf.pinch` are small enough: where the polynomial of a cone, a torus or a turned curve is
no larger at a point, the surface itself is within the given distance of that point, also near its axis, where the gradient of
the polynomial is zero.

A point is seen in the plane through it and the axis, by its distance `ρ` from the axis and its height `h`. It is moved within
that plane, for a cone away from the axis, for a torus away from the centre of its tube, and for a turned curve along the axis.

## Main statements

* `LeanKernel.exists_level`: the points of the plane through a point and an axis.
* `LeanKernel.Torus.exists_near`: the distance from the circle that sweeps out a torus, where the circle meets the axis too.
* `LeanKernel.Surf.pinch_spec`: a point where the polynomial is within `Surf.pinch` is near the surface.
* `LeanKernel.Surf.onSheet_spec`: in a box where `Surf.onSheet` holds, each zero of the polynomial is on the surface.
* `LeanKernel.Patch.lies_on`: where `Patch.lies` is `some true`, every point of the pieces is near the surface.

## Tags

cone, torus, surface of revolution, singular point, distance, STEP
-/

namespace LeanKernel
open List

/-! ### The plane through a point and an axis -/

private theorem exists_across {a : V3 ℝ} (ha : 0 < a.dot a) : ∃ e : V3 ℝ, e.dot e = 1 ∧ a.dot e = 0 := by
  by_cases z : a.x = 0 ∧ a.y = 0
  · exact ⟨⟨1, 0, 0⟩, by simp [V3.dot], by simp [V3.dot, z.1]⟩
  have p : 0 < a.x ^ 2 + a.y ^ 2 := by
    rcases not_and_or.1 z with z | z
    · have := sq_nonneg a.y; have := pow_pos (abs_pos.2 z) 2; rw [sq_abs] at this; linarith
    · have := sq_nonneg a.x; have := pow_pos (abs_pos.2 z) 2; rw [sq_abs] at this; linarith
  have s := Real.sq_sqrt p.le
  have s0 := (Real.sqrt_pos.2 p).ne'
  set k := √(a.x ^ 2 + a.y ^ 2)
  refine ⟨⟨-a.y / k, a.x / k, 0⟩, ?_, ?_⟩ <;> simp only [V3.dot] <;> field_simp <;> linarith

/-- The points of the half plane through `w` that ends at the axis along `a`, by their heights and their distances `ρ` from the axis. -/
theorem exists_level {a w : V3 ℝ} (ha : 0 < a.dot a) : ∃ ρ : ℝ, 0 ≤ ρ ∧ w.dot w = a.dot a * (a.dot w / a.dot a) ^ 2 + ρ ^ 2 ∧
    ∀ h' ρ' : ℝ, ∃ r : V3 ℝ, a.dot r = a.dot a * h' ∧ r.dot r = a.dot a * h' ^ 2 + ρ' ^ 2 ∧
      (r.x - w.x) ^ 2 + (r.y - w.y) ^ 2 + (r.z - w.z) ^ 2 = a.dot a * (h' - a.dot w / a.dot a) ^ 2 + (ρ' - ρ) ^ 2 := by
  set h := a.dot w / a.dot a with eh
  have hh : a.dot w = a.dot a * h := by rw [eh]; field_simp
  let v : V3 ℝ := ⟨w.x - a.x * h, w.y - a.y * h, w.z - a.z * h⟩
  have av : a.dot v = 0 := by
    have : a.dot v = a.dot w - a.dot a * h := by simp only [V3.dot, v]; ring
    rw [this, hh, sub_self]
  have vv : 0 ≤ v.dot v := by simp only [V3.dot]; nlinarith [mul_self_nonneg v.x, mul_self_nonneg v.y, mul_self_nonneg v.z]
  obtain ⟨e, ρ, ρ0, ee, ae, ve⟩ : ∃ (e : V3 ℝ) (ρ : ℝ), 0 ≤ ρ ∧ e.dot e = 1 ∧ a.dot e = 0 ∧ v = ⟨e.x * ρ, e.y * ρ, e.z * ρ⟩ := by
    rcases vv.eq_or_lt with z | pos
    · obtain ⟨e, i, j⟩ := exists_across ha
      obtain ⟨x, y, z⟩ := eq_zero_of_dot_self z.symm
      refine ⟨e, 0, le_rfl, i, j, ?_⟩
      simp only [mul_zero]
      cases hv : v; rw [hv] at x y z; simp only at x y z; rw [x, y, z]
    · have s := Real.sq_sqrt vv
      have s0 := (Real.sqrt_pos.2 pos).ne'
      set k := √(v.dot v)
      refine ⟨⟨v.x / k, v.y / k, v.z / k⟩, k, Real.sqrt_nonneg _, ?_, ?_, ?_⟩
      · simp only [V3.dot] at s ⊢; field_simp; linarith
      · have : a.dot ⟨v.x / k, v.y / k, v.z / k⟩ = a.dot v / k := by simp only [V3.dot]; ring
        rw [this, av, zero_div]
      · simp only [div_mul_cancel₀ _ s0]
  have wx : w.x = a.x * h + e.x * ρ := by have := congrArg V3.x ve; simp only [v] at this; linarith
  have wy : w.y = a.y * h + e.y * ρ := by have := congrArg V3.y ve; simp only [v] at this; linarith
  have wz : w.z = a.z * h + e.z * ρ := by have := congrArg V3.z ve; simp only [v] at this; linarith
  simp only [V3.dot] at ee ae ⊢
  refine ⟨ρ, ρ0, ?_, fun h' ρ' => ⟨⟨a.x * h' + e.x * ρ', a.y * h' + e.y * ρ', a.z * h' + e.z * ρ'⟩, ?_, ?_, ?_⟩⟩
  · rw [wx, wy, wz]; linear_combination 2 * h * ρ * ae + ρ ^ 2 * ee
  · linear_combination ρ' * ae
  · linear_combination 2 * h' * ρ' * ae + ρ' ^ 2 * ee
  · rw [wx, wy, wz]; linear_combination 2 * (h' - h) * (ρ' - ρ) * ae + (ρ' - ρ) ^ 2 * ee

/-- Two distances whose squares are close. -/
private theorem abs_sub_le_of_sq {ρ m δ : ℝ} (hρ : 0 ≤ ρ) (hm : 0 ≤ m) (hδ : 0 ≤ δ) (h : |ρ ^ 2 - m ^ 2| ≤ δ * δ) : |m - ρ| ≤ δ := by
  refine abs_le_of_sq_le_sq ?_ hδ
  have a := abs_le.1 h
  rcases le_total ρ m with k | k <;> nlinarith [mul_nonneg hρ (sub_nonneg.2 k), mul_nonneg hm (sub_nonneg.2 k)]

/-! ### The circle that sweeps out a torus -/

private theorem corner {S ρ t u : ℝ} (hρ : 0 ≤ ρ) (ht : 0 ≤ t) (c : ρ * t ≤ S * u) : t ^ 2 * (ρ ^ 2 + u ^ 2) ≤ (S * ρ + t * u) ^ 2 := by
  have a := mul_le_mul_of_nonneg_left c (mul_nonneg hρ ht)
  nlinarith [sq_nonneg (S * ρ), mul_self_nonneg (ρ * t)]

/-- Where the way from the centre of the circle through the point `(ρ, K)` leads past the axis, the circle meets the axis at the height
`t`, and `D² - r²` is no smaller than `t` times the distance from there. -/
private theorem beyond {R r ρ K D t : ℝ} (hr : 0 < r) (hρ : 0 ≤ ρ) (t2 : t ^ 2 = r ^ 2 - R ^ 2) (t0 : 0 < t) (K0 : 0 ≤ K)
    (D2 : D ^ 2 = (ρ - R) ^ 2 + K ^ 2) (D0 : 0 ≤ D) (side : (ρ - R) * r + R * D < 0) (Rr : R < r) :
    t ^ 2 * (ρ ^ 2 + (t - K) ^ 2) ≤ ((ρ - R) ^ 2 + K ^ 2 - r ^ 2) ^ 2 := by
  rcases le_or_gt 0 R with s | s
  · have a : 0 < R - ρ := by
      by_contra c; nlinarith [mul_nonneg s D0]
    have b : (R * K) ^ 2 < ((R - ρ) * t) ^ 2 := by
      have : (R * D) ^ 2 < ((R - ρ) * r) ^ 2 := by
        refine pow_lt_pow_left₀ (by linarith) (mul_nonneg s D0) two_ne_zero
      rw [mul_pow, D2] at this; rw [mul_pow, mul_pow, t2]; nlinarith
    have b := lt_of_pow_lt_pow_left₀ 2 (mul_nonneg a.le t0.le) b
    have c : ρ * t < R * (t - K) := by linarith
    have R0 : 0 < R := by nlinarith
    have u : 0 < t - K := by
      by_contra n; nlinarith [mul_nonneg hρ t0.le]
    have low : R * ρ + t * (t - K) ≤ -((ρ - R) ^ 2 + K ^ 2 - r ^ 2) := by linarith [mul_nonneg hρ a.le, mul_nonneg u.le K0]
    have sq := pow_le_pow_left₀ (add_nonneg (mul_nonneg s hρ) (mul_nonneg t0.le u.le)) low 2
    rw [neg_sq] at sq
    exact (corner hρ t0.le c.le).trans sq
  · have b : ((ρ - R) * t) ^ 2 < (-R * K) ^ 2 := by
      have : ((ρ - R) * r) ^ 2 < (-R * D) ^ 2 :=
        pow_lt_pow_left₀ (by linarith) (mul_nonneg (by linarith) hr.le) two_ne_zero
      rw [mul_pow (-R), D2] at this; rw [mul_pow, mul_pow, t2]; nlinarith
    have b := lt_of_pow_lt_pow_left₀ 2 (mul_nonneg (by linarith) K0) b
    have c : ρ * t < -R * (K - t) := by linarith
    have u : 0 < K - t := by
      by_contra n; nlinarith [mul_nonneg hρ t0.le]
    have low : -R * ρ + t * (K - t) ≤ (ρ - R) ^ 2 + K ^ 2 - r ^ 2 := by
      linarith [sq_nonneg ρ, mul_nonneg hρ (neg_nonneg.2 s.le), mul_nonneg u.le K0]
    have sq := pow_le_pow_left₀ (add_nonneg (mul_nonneg (by linarith) hρ) (mul_nonneg t0.le u.le)) low 2
    rw [show (t - K) ^ 2 = (K - t) ^ 2 by ring]
    exact (corner hρ t0.le c.le).trans sq

/-- A point `(ρ, H)` with `ρ ≥ 0`, for which `D² - r²` is small beside `r d`, is within `d` of the part with `ρ ≥ 0` of the circle of
radius `r` about `(R, 0)`. If the circle crosses the axis `ρ = 0`, it has to be small beside `√(r² - R²) d`. -/
theorem Torus.exists_near {R r ρ H d v : ℝ} (hr : 0 < r) (hR : -r < R) (hρ : 0 ≤ ρ) (hd : 0 ≤ d)
    (hv : r ≤ R ∧ v ≤ r * d ∨ v ≤ √(r ^ 2 - R ^ 2) * d) (h : |(ρ - R) ^ 2 + H ^ 2 - r ^ 2| ≤ v) :
    ∃ ρ' H', 0 ≤ ρ' ∧ (ρ' - R) ^ 2 + H' ^ 2 = r ^ 2 ∧ H' ^ 2 = H' * H' ∧ (ρ' - ρ) ^ 2 + (H' - H) ^ 2 ≤ d ^ 2 := by
  have vr : v ≤ r * d := by
    rcases hv with hv | hv
    · exact hv.2
    · exact hv.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.2 ⟨hr.le, by nlinarith [sq_nonneg R]⟩) hd)
  have D2 := Real.sq_sqrt (show 0 ≤ (ρ - R) ^ 2 + H ^ 2 by positivity)
  have D0 := Real.sqrt_nonneg ((ρ - R) ^ 2 + H ^ 2)
  set D := √((ρ - R) ^ 2 + H ^ 2)
  have k := abs_le.1 h
  rcases D0.eq_or_lt with z | pos
  · -- At the centre of the tube.
    rw [← z] at D2
    have x : ρ = R := by nlinarith [sq_nonneg (ρ - R), sq_nonneg H]
    have y : H = 0 := by nlinarith [sq_nonneg (ρ - R), sq_nonneg H]
    refine ⟨R + r, 0, by linarith, by ring, by ring, ?_⟩
    have : r ≤ d := by
      by_contra c; nlinarith [k.1]
    rw [x, y]; nlinarith
  have near : |r - D| ≤ d := by
    have m : |r - D| * (D + r) ≤ v := by
      have e : (ρ - R) ^ 2 + H ^ 2 - r ^ 2 = -((r - D) * (D + r)) := by rw [← D2]; ring
      rwa [e, abs_neg, abs_mul, abs_of_pos (show 0 < D + r by linarith)] at h
    have : |r - D| * r ≤ d * r := by nlinarith [mul_nonneg (abs_nonneg (r - D)) D0]
    exact le_of_mul_le_mul_right this hr
  by_cases side : 0 ≤ R + (ρ - R) * (r / D)
  · -- Straight away from the centre.
    have e : (ρ - R) ^ 2 + H ^ 2 = D ^ 2 := D2.symm
    refine ⟨R + (ρ - R) * (r / D), H * (r / D), side, ?_, by ring, ?_⟩
    · calc _ = ((ρ - R) ^ 2 + H ^ 2) * (r / D) ^ 2 := by ring
        _ = r ^ 2 := by rw [e]; field_simp
    · calc _ = ((ρ - R) ^ 2 + H ^ 2) * (r / D - 1) ^ 2 := by ring
        _ = (r - D) ^ 2 := by rw [e]; field_simp
        _ ≤ d ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) near 2
  -- That would lead past the axis, so that the nearest point is where the circle meets it.
  have side : (ρ - R) * r + R * D < 0 := by
    have := mul_neg_of_neg_of_pos (not_le.1 side) pos
    have e : (R + (ρ - R) * (r / D)) * D = (ρ - R) * r + R * D := by field_simp; ring
    linarith
  have Rr : R < r := by
    by_contra c
    have c := not_lt.1 c
    have : R - ρ ≤ D := by
      refine Real.le_sqrt_of_sq_le ?_; nlinarith [sq_nonneg H]
    nlinarith
  have hv : v ≤ √(r ^ 2 - R ^ 2) * d := hv.resolve_left fun c => absurd c.1 (not_le.2 Rr)
  have P : 0 < r ^ 2 - R ^ 2 := by nlinarith
  have t2 := Real.sq_sqrt P.le
  have t0 := Real.sqrt_pos.2 P
  set t := √(r ^ 2 - R ^ 2)
  -- By symmetry above the middle.
  suffices up : ∀ K : ℝ, 0 ≤ K → K ^ 2 = H ^ 2 → ρ ^ 2 + (t - K) ^ 2 ≤ d ^ 2 by
    rcases le_total 0 H with s | s
    · exact ⟨0, t, le_rfl, by rw [t2]; ring, by ring, by have := up H s rfl; nlinarith⟩
    · exact ⟨0, -t, le_rfl, by rw [neg_sq, t2]; ring, by ring, by have := up (-H) (by linarith) (by ring); nlinarith⟩
  intro K K0 KH
  rw [← KH] at k D2 h
  have big := beyond hr hρ t2 t0 K0 D2 D0 side Rr
  have small : ((ρ - R) ^ 2 + K ^ 2 - r ^ 2) ^ 2 ≤ (t * d) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (h.trans hv) 2
  have := big.trans small
  rw [mul_pow] at this
  exact le_of_mul_le_mul_left this (by positivity)

namespace Surf

/-! ### Bounds of a product -/

private theorem size_spec {x : Iv} {y : ℝ} (h : x.Holds y) : (x.size.1 : ℝ) ≤ |y| ∧ |y| ≤ x.size.2 := by
  simp only [Iv.size]; push_cast
  refine ⟨max_le (h.1.trans (le_abs_self _)) (by have := neg_abs_le y; linarith [h.2]), abs_le.2 ⟨?_, h.2.trans (le_max_left _ _)⟩⟩
  have := le_max_right (x.hi : ℝ) (-(x.lo : ℝ)); linarith [h.1]

/-- Where the product of `V` and `W` is within `pinched`, `V` is within `v`. -/
theorem pinched_spec {v : ℚ} {w g : Iv} {e : ℚ} {V W G : ℝ} (hw : w.Holds W ∨ w = ⟨0, 0⟩) (hg : g.Holds G) (near : |V| ≤ |W| + |G|)
    (h : pinched v w g = some e) (small : |V * W| ≤ e) : |V| ≤ v := by
  unfold pinched at h
  rw [abs_mul] at small
  split_ifs at h with c
  · obtain rfl := Option.some.inj h
    rcases hw with hw | rfl
    · have p : (0 : ℝ) < w.size.1 := by exact_mod_cast c
      push_cast at small
      refine le_of_mul_le_mul_right ((mul_le_mul_of_nonneg_left (size_spec hw).1 (abs_nonneg V)).trans small) p
    · simp [Iv.size] at c
  · dsimp only at h
    split_ifs at h with c'
    obtain rfl := Option.some.inj h
    have p : (0 : ℝ) < v - g.size.2 := by exact_mod_cast c'
    have q := (size_spec hg).2
    push_cast at small
    by_contra k
    have k := not_le.1 k
    have a : (v : ℝ) - g.size.2 < |V| := by linarith [abs_nonneg G]
    have b : (v : ℝ) - g.size.2 < |W| := by linarith
    nlinarith

/-- The surface `s` has a point within `d` of `q`. -/
def On (s : Surf) (d : ℚ) (q : V3 ℝ) : Prop := ∃ r : V3 ℝ, s.sideAt r = 0 ∧ √((r.x - q.x) ^ 2 + (r.y - q.y) ^ 2 + (r.z - q.z) ^ 2) ≤ d

private theorem on_of_sq {s : Surf} {d : ℚ} (hd : 0 ≤ d) {q r : V3 ℝ} (h : s.sideAt r = 0)
    (k : (r.x - q.x) ^ 2 + (r.y - q.y) ^ 2 + (r.z - q.z) ^ 2 ≤ (d : ℝ) ^ 2) : s.On d q :=
  ⟨r, h, Real.sqrt_le_iff.2 ⟨by exact_mod_cast hd, k⟩⟩

/-- The point of space at `w` from `c`. -/
private def shift (c w : V3 ℝ) : V3 ℝ := ⟨c.x + w.x, c.y + w.y, c.z + w.z⟩

private theorem shift_sub (c w : V3 ℝ) : shift c w - c = w := by
  cases w
  change (⟨_, _, _⟩ : V3 ℝ) = _
  simp [shift]

private theorem shift_dist (c w q : V3 ℝ) : ((shift c w).x - q.x) ^ 2 + ((shift c w).y - q.y) ^ 2 + ((shift c w).z - q.z) ^ 2 =
    (w.x - (q - c).x) ^ 2 + (w.y - (q - c).y) ^ 2 + (w.z - (q - c).z) ^ 2 := by
  change _ = (w.x - (q.x - c.x)) ^ 2 + (w.y - (q.y - c.y)) ^ 2 + (w.z - (q.z - c.z)) ^ 2
  simp only [shift]; ring

private theorem axis_pos {a : P3} (h : a.toSpace ≠ 0) : 0 < a.real.dot a.real := by
  refine lt_of_le_of_ne (by simp only [V3.dot]; nlinarith [mul_self_nonneg a.real.x, mul_self_nonneg a.real.y, mul_self_nonneg a.real.z]) fun z => h ?_
  obtain ⟨x, y, z⟩ := eq_zero_of_dot_self z.symm
  ext i
  fin_cases i
  · exact x
  · exact y
  · exact z

private theorem val_two : (2 : Surd).val = 2 := by rw [show (2 : Surd) = Surd.ofRat 2 from rfl, Surd.val_ofRat]; norm_num
private theorem val_four : (4 : Surd).val = 4 := by rw [show (4 : Surd) = Surd.ofRat 4 from rfl, Surd.val_ofRat]; norm_num
private theorem fit_two : (2 : Surd).Fit := Surd.fit_ofRat 2
private theorem fit_four : (4 : Surd).Fit := Surd.fit_ofRat 4
private theorem fit_one : (1 : Surd).Fit := Surd.fit_ofRat 1
private theorem val_one' : (1 : Surd).val = 1 := by rw [show (1 : Surd) = Surd.ofRat 1 from rfl, Surd.val_ofRat]; norm_num

private theorem val_axis {a : P3} (ha : a.Fit) : (1 / a.dot a).val = 1 / a.real.dot a.real ∧ (a.dot a).val = a.real.dot a.real :=
  ⟨by rw [val_inv (fit_dot ha ha), real_dot ha ha], real_dot ha ha⟩

/-! ### Cones -/

private theorem cone_poly {c a : P3} {k2 : Surd} (ha : a.Fit) (hk : k2.Fit) (p : V3 ℝ) : (cone c a k2).poly p =
    (p - c.real).dot (p - c.real) - (1 + k2.val) / a.real.dot a.real * (a.real.dot (p - c.real) * a.real.dot (p - c.real)) := by
  have e : ((1 + k2) / a.dot a).val = (1 + k2.val) / a.real.dot a.real := by
    rw [(Surd.div_spec (Surd.add_fit fit_one hk).1 (fit_dot ha ha)).2, Surd.val_add, val_one', real_dot ha ha]
  rw [← e]; rfl

theorem pinch_cone {c a : P3} {k2 : Surd} (hs : (cone c a k2).Fit) (hx : a.toSpace ≠ 0) (k0 : 0 < k2.val) {d e : ℚ} (hd : 0 ≤ d) {b : V3 Iv}
    {q : V3 ℝ} (hq : b.Rel Iv.Holds q) (h : (cone c a k2).pinch d b = some e) (small : |(cone c a k2).poly q| ≤ e) : (cone c a k2).On d q := by
  obtain ⟨hc, ha, hk⟩ := hs
  have d0 : (0 : ℝ) ≤ d := by exact_mod_cast hd
  have n0 := axis_pos hx
  simp only [pinch] at h
  split_ifs at h with c'
  obtain rfl := Option.some.inj h
  obtain ⟨ρ, ρ0, eρ, pull⟩ := exists_level (w := q - c.real) n0
  rw [cone_poly ha hk] at small
  have side : ∀ r : V3 ℝ, 0 ≤ a.real.dot (r - c.real) → (cone c a k2).poly r = 0 → (cone c a k2).sideAt r = 0 := by
    intro r h z
    change (if a.real.dot (r - c.real) < 0 then 1 else SignType.sign ((cone c a k2).poly r)) = 0
    rw [ite_eq_right (not_lt.2 h), z, sign_zero]
  set n := a.real.dot a.real
  set h := a.real.dot (q - c.real) / n with eh
  have hh : a.real.dot (q - c.real) = n * h := by rw [eh]; field_simp
  have k := Real.sq_sqrt k0.le
  have kp := Real.sqrt_pos.2 k0
  have N := Real.sq_sqrt n0.le
  have Np := Real.sqrt_pos.2 n0
  set K := √k2.val
  set L := √n
  have off : |K * (L * |h|) - ρ| ≤ d / 2 := by
    refine abs_sub_le_of_sq ρ0 (by positivity) (by linarith) ?_
    convert small using 1
    · congr 1; rw [eρ, hh, mul_pow, mul_pow, sq_abs, k, N]; field_simp; ring
    · push_cast; ring
  rcases le_or_gt 0 h with s | s
  · rw [abs_of_nonneg s] at off
    obtain ⟨r, r1, r2, r3⟩ := pull h (K * (L * h))
    refine on_of_sq (r := shift c.real r) hd (side _ ?_ ?_) ?_
    · rw [shift_sub, r1]; positivity
    · rw [cone_poly ha hk, shift_sub, r1, r2, mul_pow, mul_pow, k, N, show a.real.dot a.real = n from rfl]; field_simp; ring
    · rw [shift_dist, r3, sub_self, ← sq_abs (K * (L * h) - ρ)]
      nlinarith [abs_nonneg (K * (L * h) - ρ)]
  · -- Behind the apex.
    obtain ⟨r, r1, r2, r3⟩ := pull 0 0
    refine on_of_sq (r := shift c.real r) hd (side _ ?_ ?_) ?_
    · rw [shift_sub, r1, mul_zero]
    · rw [cone_poly ha hk, shift_sub, r1, r2]; ring
    · rw [shift_dist, r3]
      have H := (holds_alike.dot (holds_alike.of3 ha) (holds_alike.sub3 hq (holds_alike.of3 hc))).1
      have len : (V3.of a : V3 Iv).long.Holds L := Iv.sqrtOfSquare_spec Iv.bits (holds_alike.dot (holds_alike.of3 ha) (holds_alike.of3 ha)) n0.le
      have k2' := (Iv.ofSurd_spec Iv.bits hk.real).2
      have low : -((d : ℝ) * (V3.of a : V3 Iv).long.lo / (2 * (1 + (1 + (Iv.ofSurd k2).hi)))) ≤ n * h := by
        rw [← hh]
        refine le_trans ?_ H
        exact_mod_cast c'
      set M : ℝ := ((Iv.ofSurd k2).hi : ℝ)
      rw [abs_of_neg s] at off
      have m : 0 < 2 * (1 + (1 + M)) := by linarith
      have t : L * -h * (2 * (1 + (1 + M))) ≤ d := by
        have : -(n * h) * (2 * (1 + (1 + M))) ≤ d * L := by
          have : -(n * h) ≤ d * (V3.of a : V3 Iv).long.lo / (2 * (1 + (1 + M))) := by linarith
          rw [le_div_iff₀ m] at this
          exact this.trans (mul_le_mul_of_nonneg_left len.1 d0)
        have e : -(n * h) = L * (L * -h) := by rw [← N]; ring
        rw [e] at this
        refine le_of_mul_le_mul_left ?_ Np
        linarith
      have T : 0 ≤ L * -h := mul_nonneg Np.le (by linarith)
      have KM : K ≤ 1 + M := by nlinarith [sq_nonneg (K - 1)]
      have o := (abs_le.1 off).1
      have total : ρ + L * -h ≤ d := by nlinarith [mul_le_mul_of_nonneg_right KM T]
      have e : n * (0 - h) ^ 2 + (0 - ρ) ^ 2 = (L * -h) ^ 2 + ρ ^ 2 := by rw [← N]; ring
      rw [e]
      nlinarith [mul_nonneg T ρ0]

private theorem quad_poly {c a : P3} {p q s : Surd} (ha : a.Fit) (r : V3 ℝ) : (quad c a p q s).poly r =
    (r - c.real).dot (r - c.real) - (a.real.dot a.real + s.val) * (a.real.dot (r - c.real) / a.real.dot a.real) ^ 2 -
      q.val * (a.real.dot (r - c.real) / a.real.dot a.real) - p.val := by
  have e := (val_axis ha).1
  have f : (a.dot a + s).val = a.real.dot a.real + s.val := by rw [Surd.val_add, real_dot ha ha]
  change (r - c.real).dot (r - c.real) - (a.dot a + s).val * ((1 / a.dot a).val * a.real.dot (r - c.real) * ((1 / a.dot a).val * a.real.dot (r - c.real))) -
    q.val * ((1 / a.dot a).val * a.real.dot (r - c.real)) - p.val = _
  rw [e, f]; ring

theorem pinch_quad {c a : P3} {p q s : Surd} (hs : (quad c a p q s).Fit) (hx : a.toSpace ≠ 0) {d e : ℚ} (hd : 0 ≤ d) {b : V3 Iv}
    {x : V3 ℝ} (h : (quad c a p q s).pinch d b = some e) (small : |(quad c a p q s).poly x| ≤ e) : (quad c a p q s).On d x := by
  obtain ⟨hc, ha, hp, hq, hk⟩ := hs
  have d0 : (0 : ℝ) ≤ d := by exact_mod_cast hd
  have n0 := axis_pos hx
  simp only [pinch] at h
  split_ifs at h with c'
  obtain rfl := Option.some.inj h
  rw [Bool.and_eq_true, decide_eq_true_eq] at c'
  have s0 : 0 < s.val := (Surd.sign_pos_iff hk).1 c'.1
  have z : q.val * q.val = 4 * p.val * s.val := by
    have m := (Surd.mul_fit (Surd.mul_fit fit_four hp).1 hk).1
    have := (Surd.isZero_spec (Surd.sub_fit (Surd.mul_fit hq hq).1 m).1).1 c'.2
    rw [Surd.val_sub, Surd.val_mul hq.real hq.real, Surd.val_mul (Surd.mul_fit fit_four hp).1.real hk.real,
      Surd.val_mul fit_four.real hp.real, val_four] at this
    linarith
  obtain ⟨ρ, ρ0, eρ, pull⟩ := exists_level (w := x - c.real) n0
  rw [quad_poly ha] at small
  set n := a.real.dot a.real
  set h := a.real.dot (x - c.real) / n
  have k := Real.sq_sqrt s0.le
  have square : ∀ t : ℝ, s.val * t ^ 2 + q.val * t + p.val = (√s.val * |t + q.val / (2 * s.val)|) ^ 2 := by
    intro t; rw [mul_pow, k, sq_abs]; field_simp; linear_combination -z
  have off : |√s.val * |h + q.val / (2 * s.val)| - ρ| ≤ d := by
    refine abs_sub_le_of_sq ρ0 (by positivity) d0 ?_
    convert small using 1
    · congr 1; rw [← square, eρ]; ring
    · push_cast; ring
  obtain ⟨r, r1, r2, r3⟩ := pull h (√s.val * |h + q.val / (2 * s.val)|)
  refine on_of_sq (r := shift c.real r) hd ?_ ?_
  · change SignType.sign ((quad c a p q s).poly _) = 0
    rw [quad_poly ha, shift_sub, r1, r2, mul_div_cancel_left₀ _ n0.ne', ← square, sign_eq_zero_iff]; ring
  · rw [shift_dist, r3, sub_self, ← sq_abs (√s.val * _ - ρ)]
    nlinarith [abs_nonneg (√s.val * |h + q.val / (2 * s.val)| - ρ)]

/-- The square of the length of `X u + Y w`, where `X² + Y² ≤ k²`. -/
private theorem step_plane {u w : V3 ℝ} {X Y k d : ℝ} (k0 : 0 ≤ k) (kd : k * (√(u.dot u) + √(w.dot w)) ≤ d) (h : X ^ 2 + Y ^ 2 ≤ k ^ 2) :
    u.dot u * X ^ 2 + 2 * (u.dot w) * (X * Y) + w.dot w * Y ^ 2 ≤ d ^ 2 := by
  have uu : 0 ≤ u.dot u := by simp only [V3.dot]; nlinarith [mul_self_nonneg u.x, mul_self_nonneg u.y, mul_self_nonneg u.z]
  have ww : 0 ≤ w.dot w := by simp only [V3.dot]; nlinarith [mul_self_nonneg w.x, mul_self_nonneg w.y, mul_self_nonneg w.z]
  have a1 : |X| ≤ k := abs_le_of_sq_le_sq (by linarith [sq_nonneg Y]) k0
  have a2 : |Y| ≤ k := abs_le_of_sq_le_sq (by linarith [sq_nonneg X]) k0
  have uw : |u.dot w| ≤ √(u.dot u) * √(w.dot w) := by
    rw [← Real.sqrt_mul uu]
    refine Real.abs_le_sqrt ?_
    have e : u.dot u * w.dot w - u.dot w ^ 2 = (u.x * w.y - u.y * w.x) ^ 2 + (u.y * w.z - u.z * w.y) ^ 2 + (u.x * w.z - u.z * w.x) ^ 2 := by
      simp only [V3.dot]; ring
    linarith [sq_nonneg (u.x * w.y - u.y * w.x), sq_nonneg (u.y * w.z - u.z * w.y), sq_nonneg (u.x * w.z - u.z * w.x)]
  have U2 := Real.sq_sqrt uu
  have W2 := Real.sq_sqrt ww
  have U0 := Real.sqrt_nonneg (u.dot u)
  have W0 := Real.sqrt_nonneg (w.dot w)
  set U := √(u.dot u)
  set W := √(w.dot w)
  have cross : u.dot w * (X * Y) ≤ U * W * (|X| * |Y|) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_mul]; exact mul_le_mul_of_nonneg_right uw (by positivity)
  have sum : U * |X| + W * |Y| ≤ d := by
    linarith [mul_le_mul_of_nonneg_left a1 U0, mul_le_mul_of_nonneg_left a2 W0]
  calc _ ≤ (U * |X| + W * |Y|) ^ 2 := by rw [← U2, ← W2, ← sq_abs X, ← sq_abs Y]; linarith
    _ ≤ _ := pow_le_pow_left₀ (by positivity) sum 2

/-- A point near the circle of radius `|z|`. -/
private theorem exists_near_circle {x y z k : ℝ} (k0 : 0 ≤ k) (h : |x ^ 2 + y ^ 2 - z ^ 2| ≤ k * k) :
    ∃ x' y' : ℝ, x' ^ 2 + y' ^ 2 = z ^ 2 ∧ (x' - x) ^ 2 + (y' - y) ^ 2 ≤ k ^ 2 := by
  have R := Real.sq_sqrt (show 0 ≤ x ^ 2 + y ^ 2 by positivity)
  have R0 := Real.sqrt_nonneg (x ^ 2 + y ^ 2)
  set ρ := √(x ^ 2 + y ^ 2)
  have off : |(|z|) - ρ| ≤ k := abs_sub_le_of_sq R0 (abs_nonneg _) k0 (by rwa [R, sq_abs])
  have off2 := pow_le_pow_left₀ (abs_nonneg _) off 2
  rw [sq_abs] at off2
  rcases R0.eq_or_lt with n | pos
  · rw [← n] at R off2
    have xz : x = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
    have yz : y = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
    exact ⟨|z|, 0, by rw [sq_abs]; ring, by rw [xz, yz]; linarith⟩
  · refine ⟨x * (|z| / ρ), y * (|z| / ρ), ?_, ?_⟩
    · calc _ = (x ^ 2 + y ^ 2) * (|z| / ρ) ^ 2 := by ring
        _ = z ^ 2 := by rw [← R, ← sq_abs z]; field_simp
    · calc _ = (x ^ 2 + y ^ 2) * (|z| / ρ - 1) ^ 2 := by ring
        _ = (|z| - ρ) ^ 2 := by rw [← R]; field_simp
        _ ≤ _ := off2

theorem pinch_horn {c u w m : P3} (hs : (horn c u w m).Fit) (hx : u.real.dot (w.real.cross m.real) ≠ 0) {d e : ℚ} (hd : 0 ≤ d) {b : V3 Iv}
    {q : V3 ℝ} (h : (horn c u w m).pinch d b = some e) (small : |(horn c u w m).poly q| ≤ e) : (horn c u w m).On d q := by
  obtain ⟨hc, hu, hw, hm⟩ := hs
  have d0 : (0 : ℝ) ≤ d := by exact_mod_cast hd
  simp only [pinch] at h
  obtain rfl := Option.some.inj h
  have poly : ∀ p, (horn c u w m).poly p = ((shares u w m (p - c.real)).1) ^ 2 + ((shares u w m (p - c.real)).2.1) ^ 2 -
      ((shares u w m (p - c.real)).2.2) ^ 2 := fun p => by
    change (shares u w m (p - c.real)).1 * (shares u w m (p - c.real)).1 + (shares u w m (p - c.real)).2.1 * (shares u w m (p - c.real)).2.1 -
      (shares u w m (p - c.real)).2.2 * (shares u w m (p - c.real)).2.2 = _
    ring
  rw [poly] at small
  have E := shares_eq hu hw hm (q - c.real)
  set v := q - c.real
  have lenU : (V3.of u : V3 Iv).long.Holds √(u.real.dot u.real) := Iv.sqrtOfSquare_spec Iv.bits (holds_alike.dot (holds_alike.of3 hu) (holds_alike.of3 hu))
    (by simp only [V3.dot]; nlinarith [mul_self_nonneg u.real.x, mul_self_nonneg u.real.y, mul_self_nonneg u.real.z])
  have lenW : (V3.of w : V3 Iv).long.Holds √(w.real.dot w.real) := Iv.sqrtOfSquare_spec Iv.bits (holds_alike.dot (holds_alike.of3 hw) (holds_alike.of3 hw))
    (by simp only [V3.dot]; nlinarith [mul_self_nonneg w.real.x, mul_self_nonneg w.real.y, mul_self_nonneg w.real.z])
  have uu : 0 < u.real.dot u.real := by
    refine lt_of_le_of_ne (by simp only [V3.dot]; nlinarith [mul_self_nonneg u.real.x, mul_self_nonneg u.real.y, mul_self_nonneg u.real.z]) fun z => hx ?_
    obtain ⟨x, y, z⟩ := eq_zero_of_dot_self z.symm
    simp [V3.dot, x, y, z]
  set x := (shares u w m v).1 with ex
  set y := (shares u w m v).2.1 with ey
  set z := (shares u w m v).2.2 with ez
  have cx : x = (w.real.cross m.real).dot v / u.real.dot (w.real.cross m.real) := by rw [ex, E]
  have cy : y = (m.real.cross u.real).dot v / u.real.dot (w.real.cross m.real) := by rw [ey, E]
  have cz : z = (u.real.cross w.real).dot v / u.real.dot (w.real.cross m.real) := by rw [ez, E]
  -- The point by its shares.
  have vx : v.x = u.real.x * x + w.real.x * y + m.real.x * z := by
    rw [cx, cy, cz]; field_simp; simp only [V3.dot, V3.cross]; ring
  have vy : v.y = u.real.y * x + w.real.y * y + m.real.y * z := by
    rw [cx, cy, cz]; field_simp; simp only [V3.dot, V3.cross]; ring
  have vz : v.z = u.real.z * x + w.real.z * y + m.real.z * z := by
    rw [cx, cy, cz]; field_simp; simp only [V3.dot, V3.cross]; ring
  set U := √(u.real.dot u.real)
  set W := √(w.real.dot w.real)
  have U0 : 0 < U := Real.sqrt_pos.2 uu
  have W0 : 0 ≤ W := Real.sqrt_nonneg _
  set k : ℝ := d / (((V3.of u : V3 Iv).long.hi : ℝ) + ((V3.of w : V3 Iv).long.hi : ℝ)) with ek
  have S0 : 0 < ((V3.of u : V3 Iv).long.hi : ℝ) + ((V3.of w : V3 Iv).long.hi : ℝ) := by linarith [lenU.2, lenW.2]
  have k0 : 0 ≤ k := div_nonneg d0 S0.le
  have kd : k * (U + W) ≤ d := by
    calc k * (U + W) ≤ k * (((V3.of u : V3 Iv).long.hi : ℝ) + ((V3.of w : V3 Iv).long.hi : ℝ)) := mul_le_mul_of_nonneg_left (by linarith [lenU.2, lenW.2]) k0
      _ = d := div_mul_cancel₀ _ S0.ne'
  obtain ⟨x', y', on, xy⟩ := exists_near_circle k0 (x := x) (y := y) (z := z) (by convert small using 1; push_cast; rw [ek])
  let r : V3 ℝ := ⟨u.real.x * x' + w.real.x * y' + m.real.x * z, u.real.y * x' + w.real.y * y' + m.real.y * z,
    u.real.z * x' + w.real.z * y' + m.real.z * z⟩
  have sr : shares u w m r = (x', y', z) := by
    rw [shares_eq hu hw hm]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only <;> rw [div_eq_iff hx] <;> simp only [V3.dot, V3.cross, r] <;> ring
  refine on_of_sq (r := shift c.real r) hd ?_ ?_
  · change SignType.sign ((horn c u w m).poly _) = 0
    rw [poly, shift_sub, sr, sign_eq_zero_iff]; simp only; rw [on, sub_self]
  · rw [shift_dist]
    change (r.x - v.x) ^ 2 + (r.y - v.y) ^ 2 + (r.z - v.z) ^ 2 ≤ _
    rw [vx, vy, vz]
    set X := x' - x with eX
    set Y := y' - y with eY
    have e : (r.x - (u.real.x * x + w.real.x * y + m.real.x * z)) ^ 2 + (r.y - (u.real.y * x + w.real.y * y + m.real.y * z)) ^ 2 +
        (r.z - (u.real.z * x + w.real.z * y + m.real.z * z)) ^ 2 =
        u.real.dot u.real * X ^ 2 + 2 * (u.real.dot w.real) * (X * Y) + w.real.dot w.real * Y ^ 2 := by
      simp only [r, V3.dot, eX, eY]; ring
    rw [e]
    exact step_plane k0 kd xy

/-! ### Tori -/

private theorem torus_poly {c a : P3} {R r : Surd} (ha : a.Fit) (hR : R.Fit) (hr : r.Fit) (p : V3 ℝ) : (torus c a R r).poly p =
    ((p - c.real).dot (p - c.real) + (R.val ^ 2 - r.val ^ 2)) ^ 2 -
      4 * R.val ^ 2 * ((p - c.real).dot (p - c.real) - 1 / a.real.dot a.real * (a.real.dot (p - c.real) * a.real.dot (p - c.real))) := by
  have e := (val_axis ha).1
  have f : (R * R - r * r).val = R.val ^ 2 - r.val ^ 2 := by
    rw [Surd.val_sub, Surd.val_mul hR.real hR.real, Surd.val_mul hr.real hr.real]; ring
  have g : (4 * R * R).val = 4 * R.val ^ 2 := by
    rw [Surd.val_mul (Surd.mul_fit fit_four hR).1.real hR.real, Surd.val_mul fit_four.real hR.real, val_four]; ring
  rw [← e, ← f, ← g]
  change ((p - c.real).dot (p - c.real) + (R * R - r * r).val) * ((p - c.real).dot (p - c.real) + (R * R - r * r).val) -
    (4 * R * R).val * ((p - c.real).dot (p - c.real) - (1 / a.dot a).val * (a.real.dot (p - c.real) * a.real.dot (p - c.real))) = _
  ring

private theorem twice_val {c : P3} {R r : Surd} (hR : R.Fit) (hr : r.Fit) (p : V3 ℝ) :
    twice c R r p = (p - c.real).dot (p - c.real) + (R.val ^ 2 - r.val ^ 2) := by
  have f : (R * R - r * r).val = R.val ^ 2 - r.val ^ 2 := by
    rw [Surd.val_sub, Surd.val_mul hR.real hR.real, Surd.val_mul hr.real hr.real]; ring
  rw [← f]; rfl

/-- The distance from the axis. -/
private theorem fromAxis_spec {a : P3} (ha : a.Fit) (n0 : 0 < a.real.dot a.real) {b : V3 Iv} {w : V3 ℝ} (hw : b.Rel Iv.Holds w) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (e : w.dot w = a.real.dot a.real * (a.real.dot w / a.real.dot a.real) ^ 2 + ρ ^ 2) : (fromAxis a b).Holds ρ := by
  have h := holds_alike.dot (holds_alike.of3 ha) hw
  have i := Iv.ofSurd_spec Iv.bits (fit_inv (fit_dot ha ha)).real
  have v := (val_axis ha).1
  have k := Iv.holds_sub (holds_alike.dot hw hw) (Iv.holds_mul i (Iv.holds_mul h h))
  have eq : w.dot w - (1 / a.dot a).val * (a.real.dot w * a.real.dot w) = ρ ^ 2 := by rw [v, e]; field_simp; ring
  have s := Iv.sqrtOfSquare_spec Iv.bits k (by exact eq ▸ sq_nonneg ρ)
  have : √(w.dot w - (1 / a.dot a).val * (a.real.dot w * a.real.dot w)) = ρ := by rw [eq, Real.sqrt_sq hρ]
  exact this ▸ s

theorem pinch_torus {c a : P3} {R r : Surd} (hs : (torus c a R r).Fit) (hx : a.toSpace ≠ 0) (r0 : 0 < r.val) (Rr : -r.val < R.val) (R0 : R.val ≠ 0)
    {d e : ℚ} (hd : 0 ≤ d) {b : V3 Iv} {q : V3 ℝ} (hq : b.Rel Iv.Holds q) (h : (torus c a R r).pinch d b = some e)
    (small : |(torus c a R r).poly q| ≤ e) : (torus c a R r).On d q := by
  obtain ⟨hc, ha, hR, hr⟩ := hs
  have d0 : (0 : ℝ) ≤ d := by exact_mod_cast hd
  have n0 := axis_pos hx
  obtain ⟨ρ, ρ0, eρ, pull⟩ := exists_level (w := q - c.real) n0
  have G : (Iv.ofSurd (2 * R) * fromAxis a (b - V3.of c)).Holds (2 * R.val * ρ) := by
    refine Iv.holds_mul ?_ (fromAxis_spec ha n0 (holds_alike.sub3 hq (holds_alike.of3 hc)) ρ0 eρ)
    have := Iv.ofSurd_spec Iv.bits (Surd.mul_fit fit_two hR).1.real
    rw [Surd.val_mul fit_two.real hR.real, val_two] at this
    exact this
  have K := holds_alike.twice hc hR hr hq
  change Iv.Holds _ (twice c R r q) at K
  rw [twice_val hR hr] at K
  rw [torus_poly ha hR hr] at small
  simp only [pinch] at h
  set n := a.real.dot a.real
  set h' := a.real.dot (q - c.real) / n with eh
  have hh : a.real.dot (q - c.real) = n * h' := by rw [eh]; field_simp
  set T := (q - c.real).dot (q - c.real) + (R.val ^ 2 - r.val ^ 2) with eT
  -- The bound for the factor that is zero on the surface.
  set v : ℚ := (if (R - r).sign ≥ 0 then Iv.ofSurd r else Iv.sqrtOfSquare (.ofSurd (r * r - R * R))).lo * d with ev
  have product : |(T - 2 * R.val * ρ) * (T + 2 * R.val * ρ)| ≤ e := by
    convert small using 2
    rw [hh, eρ]; field_simp; ring
  have V : |T - 2 * R.val * ρ| ≤ v := by
    split_ifs at h with s o o
    · have o : (0 : ℝ) < T := lt_of_lt_of_le (by exact_mod_cast o) K.1
      have p : 0 < R.val := (Surd.sign_pos_iff hR).1 s
      have g : 0 ≤ 2 * R.val * ρ := by positivity
      refine pinched_spec (.inl (Iv.holds_add K G)) G ?_ h product
      rw [abs_of_nonneg (by linarith : 0 ≤ T + 2 * R.val * ρ), abs_of_nonneg g, abs_le]; constructor <;> linarith
    · refine pinched_spec (.inr rfl) (Iv.holds_add G G) ?_ h product
      calc |T - 2 * R.val * ρ| = |(T + 2 * R.val * ρ) - (2 * R.val * ρ + 2 * R.val * ρ)| := by congr 1; ring
        _ ≤ _ := abs_sub _ _
    · have o : T < 0 := lt_of_le_of_lt K.2 (by exact_mod_cast o)
      have p : R.val ≤ 0 := (Surd.sign_nonpos_iff hR).1 (not_lt.1 s)
      have g : 2 * R.val * ρ ≤ 0 := by nlinarith
      refine pinched_spec (.inl (Iv.holds_add K G)) G ?_ h product
      rw [abs_of_nonpos (by linarith : T + 2 * R.val * ρ ≤ 0), abs_of_nonpos g, abs_le]; constructor <;> linarith
    · refine pinched_spec (.inr rfl) (Iv.holds_add G G) ?_ h product
      calc |T - 2 * R.val * ρ| = |(T + 2 * R.val * ρ) - (2 * R.val * ρ + 2 * R.val * ρ)| := by congr 1; ring
        _ ≤ _ := abs_sub _ _
  have N := Real.sq_sqrt n0.le
  have Np := Real.sqrt_pos.2 n0
  set L := √n
  have bound : r.val ≤ R.val ∧ (v : ℝ) ≤ r.val * d ∨ (v : ℝ) ≤ √(r.val ^ 2 - R.val ^ 2) * d := by
    rw [ev]
    split_ifs with s
    · left
      have : 0 ≤ (R - r).val := by
        by_contra k
        have := (Surd.sign_neg_iff (Surd.sub_fit hR hr).1).2 (not_le.1 k)
        omega
      rw [Surd.val_sub] at this
      push_cast
      exact ⟨by linarith, mul_le_mul_of_nonneg_right (Iv.ofSurd_spec Iv.bits hr.real).1 d0⟩
    · right
      have neg : (R - r).val < 0 := (Surd.sign_neg_iff (Surd.sub_fit hR hr).1).1 (not_le.1 s)
      rw [Surd.val_sub] at neg
      have f := Surd.sub_fit (Surd.mul_fit hr hr).1 (Surd.mul_fit hR hR).1
      have k := Iv.ofSurd_spec Iv.bits f.1.real
      rw [Surd.val_sub, Surd.val_mul hr.real hr.real, Surd.val_mul hR.real hR.real] at k
      have := (Iv.sqrtOfSquare_spec Iv.bits k (by nlinarith)).1
      push_cast
      rw [sq, sq]
      exact mul_le_mul_of_nonneg_right this d0
  obtain ⟨ρ', H', p0, on, -, near⟩ := Torus.exists_near (H := L * h') r0 Rr ρ0 d0 bound (by
    convert V using 2
    rw [eT, eρ, mul_pow, N]; ring)
  obtain ⟨y, y1, y2, y3⟩ := pull (H' / L) ρ'
  have H2 : n * (H' / L) ^ 2 = H' ^ 2 := by rw [div_pow, N]; field_simp
  have tw : twice c R r (shift c.real y) = 2 * R.val * ρ' := by rw [twice_val hR hr, shift_sub, y2, H2]; linarith
  have zero : (torus c a R r).poly (shift c.real y) = 0 := by
    have w : (y.dot y + (R.val ^ 2 - r.val ^ 2)) = 2 * R.val * ρ' := by rw [y2, H2]; linarith
    rw [torus_poly ha hR hr, shift_sub, w, y1, y2, show a.real.dot a.real = n from rfl]; field_simp; ring
  refine on_of_sq (r := shift c.real y) hd ?_ ?_
  · change (if R.val < 0 then (if twice c R r (shift c.real y) < 0 then -SignType.sign ((torus c a R r).poly (shift c.real y))
      else if twice c R r (shift c.real y) = 0 ∧ SignType.sign ((torus c a R r).poly (shift c.real y)) = 0 then 0 else 1)
      else if twice c R r (shift c.real y) < 0 then -1 else SignType.sign ((torus c a R r).poly (shift c.real y))) = 0
    rw [zero, tw, sign_zero]
    rcases lt_or_gt_of_ne R0 with s | s
    · rw [ite_eq_left s]
      split_ifs with i j
      · rfl
      · rfl
      · exact absurd ⟨le_antisymm (by nlinarith) (not_lt.1 i), rfl⟩ j
    · rw [ite_eq_right (not_lt.2 s.le), ite_eq_right (not_lt.2 (by positivity))]
  · rw [shift_dist, y3]
    have : n * (H' / L - h') ^ 2 = (H' - L * h') ^ 2 := by rw [← N]; field_simp
    rw [this]; linarith

/-! ### Turned curves -/

/-- A function that is no larger at zero than it changes by over a distance `T` has a zero within that distance. -/
theorem exists_zero_of_rate {f : ℝ → ℝ} (cont : Continuous f) {T m : ℝ} (hT : 0 ≤ T) (rate : ∀ x, |x| ≤ T → ∃ k, m ≤ k ∧ f x - f 0 = x * k)
    (small : |f 0| ≤ m * T) : ∃ x, |x| ≤ T ∧ f x = 0 := by
  have found : ∀ x : ℝ, |x| ≤ T → 0 ∈ Set.uIcc (f 0) (f x) → ∃ y, |y| ≤ T ∧ f y = 0 := by
    intro x hx z
    obtain ⟨y, hy, ey⟩ := intermediate_value_uIcc (a := 0) (b := x) cont.continuousOn z
    exact ⟨y, le_trans (by simpa using Set.abs_sub_left_of_mem_uIcc hy) hx, ey⟩
  have ab := abs_le.1 small
  rcases le_total (f 0) 0 with neg | pos
  · obtain ⟨k, hk, i⟩ := rate T (abs_of_nonneg hT).le
    exact found _ (abs_of_nonneg hT).le (Set.mem_uIcc.2 (.inl ⟨neg, by nlinarith [mul_le_mul_of_nonneg_left hk hT]⟩))
  · have a : |-T| ≤ T := by rw [abs_neg, abs_of_nonneg hT]
    obtain ⟨k, hk, i⟩ := rate _ a
    exact found _ a (Set.mem_uIcc.2 (.inr ⟨by nlinarith [mul_le_mul_of_nonneg_left hk hT], pos⟩))

/-- A step along the axis, with the box and the rates of `sloped`. -/
private theorem sloped_spec {a : P3} (ha : a.Fit) (n0 : 0 < a.real.dot a.real) {w : V3 Iv} {x : V3 ℝ} (hx : w.Rel Iv.Holds x) {d : ℚ} (hd : 0 ≤ d) {t : ℝ}
    (ht : |t| ≤ d / √(a.real.dot a.real)) : (sloped a w d).Rel (Slope.Tells ⟨t, 0, 0⟩)
      ⟨⟨x.x + t * a.real.x, x.x, ⟨a.real.x, 0, 0⟩⟩, ⟨x.y + t * a.real.y, x.y, ⟨a.real.y, 0, 0⟩⟩, ⟨x.z + t * a.real.z, x.z, ⟨a.real.z, 0, 0⟩⟩⟩ := by
  have d0 : (0 : ℝ) ≤ d := by exact_mod_cast hd
  have L0 := Real.sqrt_pos.2 n0
  have part : ∀ {s : ℝ}, s ^ 2 ≤ a.real.dot a.real → |t * s| ≤ d := by
    intro s hs
    rw [abs_mul]
    calc |t| * |s| ≤ d / √(a.real.dot a.real) * √(a.real.dot a.real) := mul_le_mul ht (Real.abs_le_sqrt hs) (abs_nonneg _) (by positivity)
      _ = d := div_mul_cancel₀ _ L0.ne'
  have one : ∀ {I : Iv} {y s : ℝ} {k : Surd}, k.Fit → k.val = s → I.Holds y → s ^ 2 ≤ a.real.dot a.real →
      Slope.Tells ⟨t, 0, 0⟩ ⟨⟨Iv.down (I.lo - d), Iv.up (I.hi + d)⟩, ⟨Iv.ofSurd k, .ofRat 0, .ofRat 0⟩⟩ ⟨y + t * s, y, ⟨s, 0, 0⟩⟩ := by
    intro I y s k hk ks hy hs
    have p := abs_le.1 (part hs)
    have lo := Iv.down_le (I.lo - d) Iv.bits
    have hi := Iv.le_up (I.hi + d) Iv.bits
    push_cast at lo hi
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨ks ▸ Iv.ofSurd_spec Iv.bits hk.real, holds_zero, holds_zero⟩, ?_⟩
    · exact lo.trans (by linarith [hy.1])
    · exact le_trans (by linarith [hy.2]) hi
    · exact lo.trans (by linarith [hy.1])
    · exact le_trans (by linarith [hy.2]) hi
    · simp only [V3.dot]; ring
  have q := fun s : ℝ => sq_nonneg s
  exact ⟨one ha.1 rfl hx.1 (by simp only [V3.dot]; nlinarith [q a.real.y, q a.real.z]),
    one ha.2.1 rfl hx.2.1 (by simp only [V3.dot]; nlinarith [q a.real.x, q a.real.z]),
    one ha.2.2 rfl hx.2.2 (by simp only [V3.dot]; nlinarith [q a.real.x, q a.real.y])⟩

/-- Where the polynomial `q² - p² ρ²` is within `turnedPinch`, `q + p ρ` is zero at a step of `d` along the axis at most. -/
private theorem turned_spec {a : P3} (ha : a.Fit) (n0 : 0 < a.real.dot a.real) {w : V3 Iv} {x : V3 ℝ} (hx : w.Rel Iv.Holds x) {d e : ℚ} (hd : 0 ≤ d)
    {p q p' q' : Iv} {P Q : ℝ → ℝ} (cP : Continuous P) (cQ : Continuous Q) (hp : p.Holds (P 0)) (hq : q.Holds (Q 0)) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (eρ : x.dot x = a.real.dot a.real * (a.real.dot x / a.real.dot a.real) ^ 2 + ρ ^ 2)
    (rates : ∀ t, |t| ≤ d / √(a.real.dot a.real) → ∃ k l, p'.Holds k ∧ q'.Holds l ∧ P t - P 0 = k * t ∧ Q t - Q 0 = l * t)
    (h : turnedPinch a w d p q p' q' = some e) (small : |Q 0 ^ 2 - P 0 ^ 2 * ρ ^ 2| ≤ e) :
    ∃ t, |t| ≤ d / √(a.real.dot a.real) ∧ P t * ρ + Q t = 0 := by
  have d0 : (0 : ℝ) ≤ d := by exact_mod_cast hd
  have L0 := Real.sqrt_pos.2 n0
  have A := fromAxis_spec ha n0 hx hρ eρ
  have len : (V3.of a : V3 Iv).long.Holds √(a.real.dot a.real) :=
    Iv.sqrtOfSquare_spec Iv.bits (holds_alike.dot (holds_alike.of3 ha) (holds_alike.of3 ha)) n0.le
  unfold turnedPinch at h
  dsimp only at h
  split_ifs at h with m0
  set I := q' + p' * fromAxis a w with eI
  have H0 : (0 : ℝ) < (V3.of a : V3 Iv).long.hi := L0.trans_le len.2
  have s0 : (0 : ℝ) < I.size.1 := by
    have : (0 : ℝ) < I.size.1 / (V3.of a : V3 Iv).long.hi := by exact_mod_cast m0
    exact (div_pos_iff_of_pos_right H0).1 this
  have V := pinched_spec (V := P 0 * ρ + Q 0) (W := Q 0 - P 0 * ρ) (G := P 0 * ρ * (2 : ℚ)) (.inl (Iv.holds_sub hq (Iv.holds_mul hp A)))
    (Iv.holds_mul (Iv.holds_mul hp A) (Iv.holds_ofRat 2)) (by
      calc |P 0 * ρ + Q 0| = |(Q 0 - P 0 * ρ) + P 0 * ρ * (2 : ℚ)| := by congr 1; push_cast; ring
        _ ≤ _ := abs_add_le _ _) h (by convert small using 2; ring)
  have T0 : 0 ≤ (d : ℝ) / √(a.real.dot a.real) := by positivity
  have V : |P 0 * ρ + Q 0| ≤ I.size.1 * (d / √(a.real.dot a.real)) := by
    refine V.trans ?_
    push_cast
    rw [div_mul_eq_mul_div, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left d0 L0 len.2) s0.le
  have rate : ∀ t, |t| ≤ d / √(a.real.dot a.real) → ∃ k, I.Holds k ∧ (P t * ρ + Q t) - (P 0 * ρ + Q 0) = t * k := by
    intro t ht
    obtain ⟨k, l, hk, hl, i, j⟩ := rates t ht
    exact ⟨l + k * ρ, Iv.holds_add hl (Iv.holds_mul hk A), by linear_combination ρ * i + j⟩
  have cont : Continuous fun t => P t * ρ + Q t := (cP.mul continuous_const).add cQ
  have big : (I.size.1 : ℝ) = max (I.lo : ℝ) (-(I.hi : ℝ)) := by simp only [Iv.size]; push_cast; rfl
  rcases max_cases (I.lo : ℝ) (-(I.hi : ℝ)) with ⟨c, -⟩ | ⟨c, -⟩
  · exact exists_zero_of_rate cont T0 (m := I.size.1) (fun t ht => by
      obtain ⟨k, hk, i⟩ := rate t ht
      exact ⟨k, by rw [big, c]; exact hk.1, i⟩) V
  · obtain ⟨t, ht, z⟩ := exists_zero_of_rate cont.neg T0 (m := I.size.1) (fun t ht => by
      obtain ⟨k, hk, i⟩ := rate t ht
      exact ⟨-k, by rw [big, c]; linarith [hk.2], by simp only [Pi.neg_apply]; linarith⟩) (by rw [Pi.neg_apply, abs_neg]; exact V)
    exact ⟨t, ht, neg_eq_zero.1 z⟩

/-- A step along the axis changes neither the distance from it, nor the length of the step. -/
private theorem along_axis {a x : V3 ℝ} (n0 : 0 < a.dot a) {ρ t : ℝ} (e : x.dot x = a.dot a * (a.dot x / a.dot a) ^ 2 + ρ ^ 2) :
    let y : V3 ℝ := ⟨x.x + t * a.x, x.y + t * a.y, x.z + t * a.z⟩
    y.dot y - a.dot a * ((1 / a.dot a * a.dot y) * (1 / a.dot a * a.dot y)) = ρ ^ 2 ∧
      (y.x - x.x) ^ 2 + (y.y - x.y) ^ 2 + (y.z - x.z) ^ 2 = a.dot a * t ^ 2 := by
  intro y
  have i : a.dot y = a.dot x + t * a.dot a := by simp only [y, V3.dot]; ring
  have j : y.dot y = x.dot x + 2 * t * a.dot x + t ^ 2 * a.dot a := by simp only [y, V3.dot]; ring
  exact ⟨by rw [i, j, e]; field_simp; ring, by simp only [y, V3.dot]; ring⟩

private theorem step_le {n t : ℝ} (n0 : 0 < n) {d : ℚ} (h : |t| ≤ d / √n) : n * t ^ 2 ≤ (d : ℝ) ^ 2 := by
  have L := Real.sqrt_pos.2 n0
  have := pow_le_pow_left₀ (by positivity) ((le_div_iff₀ L).1 h) 2
  rw [mul_pow, sq_abs, Real.sq_sqrt n0.le] at this
  linarith

theorem pinch_spun {c a : P3} {f : Conic} (hs : (spun c a f).Fit) (hx : a.toSpace ≠ 0) {d e : ℚ} (hd : 0 ≤ d) {b : V3 Iv} {q : V3 ℝ}
    (hq : b.Rel Iv.Holds q) (h : (spun c a f).pinch d b = some e) (small : |(spun c a f).poly q| ≤ e) : (spun c a f).On d q := by
  obtain ⟨hc, ha, hf⟩ := hs
  have n0 := axis_pos hx
  obtain ⟨ρ, ρ0, eρ, -⟩ := exists_level (w := q - c.real) n0
  have hw : (b - V3.of c).Rel Iv.Holds (q - c.real) := holds_alike.sub3 hq (holds_alike.of3 hc)
  set w := q - c.real with ew
  let y : ℝ → V3 ℝ := fun t => ⟨w.x + t * a.real.x, w.y + t * a.real.y, w.z + t * a.real.z⟩
  have y0 : y 0 = w := by simp [y]
  have r2 : ∀ t, (turning a f (y t)).2.2 = ρ ^ 2 := fun t => by
    rw [← (along_axis (t := t) n0 eρ).1, ← (val_axis ha).1, ← (val_axis ha).2]; rfl
  have start := holds_alike.turning ha hf hw
  obtain ⟨t, ht, z⟩ := turned_spec ha n0 hw hd (P := fun t => (turning a f (y t)).1) (Q := fun t => (turning a f (y t)).2.1)
    (by simp only [turning, V3.dot, V3.of, y]; fun_prop) (by simp only [turning, V3.dot, V3.of, y]; fun_prop)
    (by simp only [y0]; exact start.1) (by simp only [y0]; exact start.2.1) ρ0 eρ (fun t ht => by
      have T := (tells_alike ⟨t, 0, 0⟩).turning ha hf (sloped_spec ha n0 hw hd ht)
      have A := first_alike.turning ha hf (d := (⟨⟨w.x + t * a.real.x, w.x, ⟨a.real.x, 0, 0⟩⟩, ⟨w.y + t * a.real.y, w.y, ⟨a.real.y, 0, 0⟩⟩,
        ⟨w.z + t * a.real.z, w.z, ⟨a.real.z, 0, 0⟩⟩⟩ : V3 Secant)) (e := y t) ⟨rfl, rfl, rfl⟩
      have B := second_alike.turning ha hf (d := (⟨⟨w.x + t * a.real.x, w.x, ⟨a.real.x, 0, 0⟩⟩, ⟨w.y + t * a.real.y, w.y, ⟨a.real.y, 0, 0⟩⟩,
        ⟨w.z + t * a.real.z, w.z, ⟨a.real.z, 0, 0⟩⟩⟩ : V3 Secant)) (e := w) ⟨rfl, rfl, rfl⟩
      refine ⟨_, _, T.1.2.2.1.1, T.2.1.2.2.1.1, ?_, ?_⟩
      · have := T.1.2.2.2; rw [A.1, B.1] at this; simp only [y0]; rw [this]; simp [V3.dot]
      · have := T.2.1.2.2.2; rw [A.2.1, B.2.1] at this; simp only [y0]; rw [this]; simp [V3.dot])
    h (by
      convert small using 2
      change _ = (turning a f w).2.1 * (turning a f w).2.1 - (turning a f w).1 * (turning a f w).1 * (turning a f w).2.2
      have := r2 0; rw [y0] at this; rw [this]; simp only [y0]; ring)
  refine on_of_sq (r := shift c.real (y t)) hd ?_ ?_
  · change spunSide (SignType.sign (turning a f (shift c.real (y t) - c.real)).1) (SignType.sign (turning a f (shift c.real (y t) - c.real)).2.1)
      (SignType.sign ((turning a f (shift c.real (y t) - c.real)).2.1 * (turning a f (shift c.real (y t) - c.real)).2.1 -
        (turning a f (shift c.real (y t) - c.real)).1 * (turning a f (shift c.real (y t) - c.real)).1 * (turning a f (shift c.real (y t) - c.real)).2.2)) = 0
    rw [shift_sub, r2, spunSide_spec (sq_nonneg ρ), Real.sqrt_sq ρ0, z, sign_zero]
  · rw [shift_dist, ← ew, (along_axis (t := t) n0 eρ).2]
    exact step_le n0 ht

/-- A point where `p ρ + q` is zero is on a turned cubic, but for the one where the profile's coordinate along `v` is `-k`. -/
private theorem lathe_side {c a : P3} {o v u : Surd × Surd} {k : Surd} {p : V3 ℝ} {ρ : ℝ} (ρ0 : 0 ≤ ρ)
    (r2 : (lathed a o v u k (p - c.real)).2.2.1 = ρ ^ 2) (z : (lathed a o v u k (p - c.real)).1 * ρ + (lathed a o v u k (p - c.real)).2.1 = 0)
    (off : k.val ≤ 0 ∨ (lathed a o v u k (p - c.real)).2.2.2.1 * ρ + (lathed a o v u k (p - c.real)).2.2.2.2 + k.val ≠ 0) :
    (lathe c a o v u k).sideAt p = 0 := by
  set w := p - c.real with ew
  set X := (lathed a o v u k w).2.2.2.1 * ρ + (lathed a o v u k w).2.2.2.2 with eX
  have cubic : ∃ Y : ℝ, X * (X + k.val) ^ 2 = Y ^ 2 := by
    refine ⟨(-((1 / (v.1 * u.2 - v.2 * u.1)) * v.2)).val * ρ + ((1 / (v.1 * u.2 - v.2 * u.1) * v.1).val *
      ((1 / a.dot a).val * (V3.of a : V3 ℝ).dot w - o.2.val) + (1 / (v.1 * u.2 - v.2 * u.1) * v.2 * o.1).val), ?_⟩
    clear_value w
    have R := r2
    simp only [lathed] at z eX R
    rw [R] at z
    simp only [Arith.of] at z eX
    rw [val_two] at z
    rw [eX]
    linear_combination -z
  have X0 : 0 ≤ X := by
    obtain ⟨Y, eY⟩ := cubic
    by_contra neg
    have neg := not_le.1 neg
    have z : X + k.val = 0 := by
      have : (X + k.val) ^ 2 ≤ 0 := by
        by_contra p; nlinarith [sq_nonneg Y, not_le.1 p]
      exact pow_eq_zero_iff (n := 2) two_ne_zero |>.1 (le_antisymm this (sq_nonneg _))
    exact off.elim (fun h => by linarith) fun h => h z
  change (if spunSide (SignType.sign (lathed a o v u k w).2.2.2.1) (SignType.sign (lathed a o v u k w).2.2.2.2)
      (SignType.sign ((lathed a o v u k w).2.2.2.2 * (lathed a o v u k w).2.2.2.2 -
        (lathed a o v u k w).2.2.2.1 * (lathed a o v u k w).2.2.2.1 * (lathed a o v u k w).2.2.1)) < 0 then 1
    else spunSide (SignType.sign (lathed a o v u k w).1) (SignType.sign (lathed a o v u k w).2.1)
      (SignType.sign ((lathed a o v u k w).2.1 * (lathed a o v u k w).2.1 -
        (lathed a o v u k w).1 * (lathed a o v u k w).1 * (lathed a o v u k w).2.2.1))) = 0
  rw [r2, spunSide_spec (sq_nonneg ρ), spunSide_spec (sq_nonneg ρ), Real.sqrt_sq ρ0, z, sign_zero, ← eX,
    ite_eq_right (not_lt.2 (sign_nonneg_iff.2 X0))]

theorem pinch_lathe {c a : P3} {o v u : Surd × Surd} {k : Surd} (hs : (lathe c a o v u k).Fit) (hx : a.toSpace ≠ 0) {d e : ℚ} (hd : 0 ≤ d)
    {b : V3 Iv} {q : V3 ℝ} (hq : b.Rel Iv.Holds q) (h : (lathe c a o v u k).pinch d b = some e) (small : |(lathe c a o v u k).poly q| ≤ e) :
    (lathe c a o v u k).On d q := by
  obtain ⟨hc, ha, ho, hv, hu, hk⟩ := hs
  have n0 := axis_pos hx
  obtain ⟨ρ, ρ0, eρ, -⟩ := exists_level (w := q - c.real) n0
  have hw : (b - V3.of c).Rel Iv.Holds (q - c.real) := holds_alike.sub3 hq (holds_alike.of3 hc)
  set w := q - c.real with ew
  let y : ℝ → V3 ℝ := fun t => ⟨w.x + t * a.real.x, w.y + t * a.real.y, w.z + t * a.real.z⟩
  have y0 : y 0 = w := by simp [y]
  have r2 : ∀ t, (lathed a o v u k (y t)).2.2.1 = ρ ^ 2 := fun t => by
    rw [← (along_axis (t := t) n0 eρ).1, ← (val_axis ha).1, ← (val_axis ha).2]; rfl
  have start := holds_alike.lathed ha ho hv hu hk hw
  have step := fun t (ht : |t| ≤ (d : ℝ) / √(a.real.dot a.real)) => (tells_alike ⟨t, 0, 0⟩).lathed ha ho hv hu hk (sloped_spec ha n0 hw hd ht)
  have A := fun t => first_alike.lathed ha ho hv hu hk (d := (⟨⟨w.x + t * a.real.x, w.x, ⟨a.real.x, 0, 0⟩⟩, ⟨w.y + t * a.real.y, w.y, ⟨a.real.y, 0, 0⟩⟩,
    ⟨w.z + t * a.real.z, w.z, ⟨a.real.z, 0, 0⟩⟩⟩ : V3 Secant)) (e := y t) ⟨rfl, rfl, rfl⟩
  have B := fun t => second_alike.lathed ha ho hv hu hk (d := (⟨⟨w.x + t * a.real.x, w.x, ⟨a.real.x, 0, 0⟩⟩, ⟨w.y + t * a.real.y, w.y, ⟨a.real.y, 0, 0⟩⟩,
    ⟨w.z + t * a.real.z, w.z, ⟨a.real.z, 0, 0⟩⟩⟩ : V3 Secant)) (e := w) ⟨rfl, rfl, rfl⟩
  simp only [pinch] at h
  split_ifs at h with apart
  obtain ⟨t, ht, z⟩ := turned_spec ha n0 hw hd (P := fun t => (lathed a o v u k (y t)).1) (Q := fun t => (lathed a o v u k (y t)).2.1)
    (by simp only [lathed, V3.dot, V3.of, y]; fun_prop) (by simp only [lathed, V3.dot, V3.of, y]; fun_prop)
    (by simp only [y0]; exact start.1) (by simp only [y0]; exact start.2.1) ρ0 eρ (fun t ht => by
      have T := step t ht
      refine ⟨_, _, T.1.2.2.1.1, T.2.1.2.2.1.1, ?_, ?_⟩
      · have := T.1.2.2.2; rw [(A t).1, (B t).1] at this; simp only [y0]; rw [this]; simp [V3.dot]
      · have := T.2.1.2.2.2; rw [(A t).2.1, (B t).2.1] at this; simp only [y0]; rw [this]; simp [V3.dot])
    h (by
      convert small using 2
      change _ = (lathed a o v u k w).2.1 * (lathed a o v u k w).2.1 - (lathed a o v u k w).1 * (lathed a o v u k w).1 * (lathed a o v u k w).2.2.1
      have := r2 0; rw [y0] at this; rw [this]; simp only [y0]; ring)
  refine on_of_sq (r := shift c.real (y t)) hd (lathe_side ρ0 (by rw [shift_sub]; exact r2 t) (by rw [shift_sub]; exact z) ?_) ?_
  · rw [shift_sub, or_iff_not_imp_left]
    intro k0 z
    refine apart ?_
    rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
    refine ⟨(Surd.sign_pos_iff hk).2 (not_le.1 k0), ?_⟩
    have T := step t ht
    have x1 := T.2.2.2.1.1; rw [(A t).2.2.2.1] at x1
    have x2 := T.2.2.2.2.1; rw [(A t).2.2.2.2] at x2
    have := (Iv.holds_add (Iv.holds_add (Iv.holds_mul x1 (fromAxis_spec ha n0 hw ρ0 eρ)) x2) (Iv.ofSurd_spec Iv.bits hk.real)).1
    rw [z] at this
    exact_mod_cast this
  · rw [shift_dist, ← ew, (along_axis (t := t) n0 eρ).2]
    exact step_le n0 ht

/-! ### Every surface -/

/-- A surface that `Surf.pinch_spec` and `Surf.onSheet_spec` are about: one that is proper, or that a conic or a cubic is turned to
about an axis. Offsets of ellipsoids and of ellipses are left out. -/
def Shaped : Surf → Prop
  | .husk .. | .plate .. | .eave .. | .bead .. => False
  | .spun _ a _ | .lathe _ a .. => a.toSpace ≠ 0
  | s => s.Proper

/-- Where the polynomial of `s` at a point of the box `b` is within `s.pinch d b`, the surface is within `d` of that point. -/
theorem pinch_spec {s : Surf} (hs : s.Fit) (hx : s.Shaped) {d e : ℚ} (hd : 0 ≤ d) {b : V3 Iv} {q : V3 ℝ} (hq : b.Rel Iv.Holds q)
    (h : s.pinch d b = some e) (small : |s.poly q| ≤ e) : s.On d q := by
  cases s with
  | cone c a k2 => exact pinch_cone hs hx.1 hx.2 hd hq h small
  | torus c a R r =>
    obtain ⟨ax, r0, hR⟩ := hx
    exact pinch_torus hs ax r0 (by rcases hR with h | h <;> linarith) (by rcases hR with h | h <;> [exact h.ne'; exact h.1.ne]) hd hq h small
  | quad c a p q s => exact pinch_quad hs hx.1 hd h small
  | horn c u w m => exact pinch_horn hs ((linearIndependent_triple_iff u w m).1 hx) hd h small
  | spun c a f => exact pinch_spun hs hx hd hq h small
  | lathe c a o v u k => exact pinch_lathe hs hx hd hq h small
  | _ => simp [pinch] at h

private theorem above_spec {I : Iv} {x : ℝ} (h : I.Holds x) (k : (I.signOf == some 1) = true) : 0 < x := by
  have := Iv.signOf_spec h (beq_iff_eq.1 k)
  exact sign_eq_one_iff.1 (by revert this; generalize SignType.sign x = s; revert s; decide)

private theorem below_spec {I : Iv} {x : ℝ} (h : I.Holds x) (k : (I.signOf == some (-1)) = true) : x < 0 := by
  have := Iv.signOf_spec h (beq_iff_eq.1 k)
  exact sign_eq_neg_one_iff.1 (by revert this; generalize SignType.sign x = s; revert s; decide)

/-- In a box where `onSheet` holds, each zero of the polynomial is on the surface. -/
theorem onSheet_spec {s : Surf} (hs : s.Fit) (hx : s.Shaped) {b : V3 Iv} {r : V3 ℝ} (hr : b.Rel Iv.Holds r) (h : s.onSheet b = true)
    (z : s.poly r = 0) : s.sideAt r = 0 := by
  have flat0 : SignType.sign (s.poly r) = 0 := by rw [z, sign_zero]
  cases s with
  | cone c a k2 =>
    have p := above_spec (holds_alike.dot (holds_alike.of3 hs.2.1) (holds_alike.sub3 hr (holds_alike.of3 hs.1))) h
    change (if (V3.of a : V3 ℝ).dot (r - V3.of c) < 0 then 1 else SignType.sign ((cone c a k2).poly r)) = 0
    rw [ite_eq_right (not_lt.2 p.le), flat0]
  | torus c a R r' =>
    obtain ⟨hc, -, hR, hr'⟩ := hs
    have K := holds_alike.twice hc hR hr' hr
    change (if R.val < 0 then (if twice c R r' r < 0 then -SignType.sign ((torus c a R r').poly r)
      else if twice c R r' r = 0 ∧ SignType.sign ((torus c a R r').poly r) = 0 then 0 else 1)
      else if twice c R r' r < 0 then -1 else SignType.sign ((torus c a R r').poly r)) = 0
    rw [flat0]
    unfold onSheet at h
    dsimp only at h
    split_ifs at h with s
    · have p := above_spec K h
      rw [ite_eq_right (not_lt.2 ((Surd.sign_pos_iff hR).1 s).le), ite_eq_right (not_lt.2 p.le)]
    · have p := below_spec K h
      have n : R.val < 0 := by
        have := (Surd.sign_nonpos_iff hR).1 (not_lt.1 s)
        rcases hx.2.2 with h | h
        · linarith
        · exact h.1
      rw [ite_eq_left n, ite_eq_left p]; rfl
  | spun c a f =>
    have T := holds_alike.turning hs.2.1 hs.2.2 (holds_alike.sub3 hr (holds_alike.of3 hs.1))
    change spunSide (SignType.sign (turning a f (r - V3.of c)).1) (SignType.sign (turning a f (r - V3.of c)).2.1) (SignType.sign ((spun c a f).poly r)) = 0
    rw [flat0]
    simp only [onSheet, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | h
    · rw [sign_neg (below_spec T.1 h.1), sign_pos (above_spec T.2.1 h.2)]; rfl
    · rw [sign_pos (above_spec T.1 h.1), sign_neg (below_spec T.2.1 h.2)]; rfl
  | wall c v w k =>
    obtain ⟨hc, hv, hw, hk⟩ := hs
    have T := holds_alike.flat hv hw (holds_alike.sub3 hr (holds_alike.of3 hc))
    change (if (flat v w (r - V3.of c)).1 < 0 then 1 else SignType.sign ((wall c v w k).poly r)) = 0
    rw [flat0, ite_eq_right]
    intro neg
    change (flat v w (r - V3.of c)).2 * (flat v w (r - V3.of c)).2 - (flat v w (r - V3.of c)).1 * (((flat v w (r - V3.of c)).1 + k.val) *
      ((flat v w (r - V3.of c)).1 + k.val)) = 0 at z
    simp only [onSheet, Bool.or_eq_true, decide_eq_true_eq] at h
    set x := (flat v w (r - V3.of c)).1
    have off : x + k.val ≠ 0 := by
      rcases h with h | h
      · have := (Surd.sign_nonpos_iff hk).1 h; linarith
      · exact (above_spec (Iv.holds_add T.1 (Iv.ofSurd_spec Iv.bits hk.real)) h).ne'
    have : 0 < (x + k.val) * (x + k.val) := mul_self_pos.2 off
    nlinarith [mul_self_nonneg (flat v w (r - V3.of c)).2]
  | lathe c a o v u k =>
    obtain ⟨hc, ha, ho, hv, hu, hk⟩ := hs
    have n0 := axis_pos hx
    obtain ⟨ρ, ρ0, eρ, -⟩ := exists_level (w := r - c.real) n0
    have T := holds_alike.lathed ha ho hv hu hk (d := b - V3.of c) (e := r - c.real) (holds_alike.sub3 hr (holds_alike.of3 hc))
    have r2 : (lathed a o v u k (r - c.real)).2.2.1 = ρ ^ 2 := by
      have := (along_axis (t := 0) n0 eρ).1
      simp only [zero_mul, add_zero] at this
      rw [← this, ← (val_axis ha).1, ← (val_axis ha).2]; rfl
    simp only [onSheet, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    refine lathe_side ρ0 r2 ?_ (h.2.imp (Surd.sign_nonpos_iff hk).1 fun h => ?_)
    · have side : spunSide (SignType.sign (lathed a o v u k (r - c.real)).1) (SignType.sign (lathed a o v u k (r - c.real)).2.1)
          (SignType.sign ((lathed a o v u k (r - c.real)).2.1 * (lathed a o v u k (r - c.real)).2.1 -
            (lathed a o v u k (r - c.real)).1 * (lathed a o v u k (r - c.real)).1 * ρ ^ 2)) = 0 := by
        rw [← r2]
        change spunSide _ _ (SignType.sign ((lathe c a o v u k).poly r)) = 0
        rw [flat0]
        rcases h.1 with h | h
        · rw [sign_neg (below_spec T.1 h.1), sign_pos (above_spec T.2.1 h.2)]; rfl
        · rw [sign_pos (above_spec T.1 h.1), sign_neg (below_spec T.2.1 h.2)]; rfl
      rw [spunSide_spec (sq_nonneg ρ), Real.sqrt_sq ρ0, sign_eq_zero_iff] at side
      exact side
    · have root := Iv.sqrtOfSquare_spec Iv.bits T.2.2.1 (by rw [r2]; exact sq_nonneg ρ)
      rw [r2, Real.sqrt_sq ρ0] at root
      exact (above_spec (Iv.holds_add (Iv.holds_add (Iv.holds_mul T.2.2.2.1 root) T.2.2.2.2) (Iv.ofSurd_spec Iv.bits hk.real)) h).ne'
  | husk => exact hx.elim
  | plate => exact hx.elim
  | eave => exact hx.elim
  | bead => exact hx.elim
  | _ => exact flat0

end Surf

/-- Where `lies` is `some true`, the surface is within `d` of every point of the pieces. -/
theorem Patch.lies_on {S : Surf} (hs : S.Fit) (hx : S.Shaped) {d : ℚ} (hd : 0 ≤ d) {n : ℕ} {l : List Patch} {work : ℕ} (hl : ∀ p ∈ l, p.sound = true)
    (h : (lies S d n l work).1 = some true) : ∀ p ∈ l, ∀ q ∈ p.points, S.On d q := fun p hp q hq => by
  rcases lies_spec hs hd hl h p hp q hq with ⟨r, z, near, b, hb, on⟩ | ⟨b, e, hb, k, small⟩
  · exact ⟨r, Surf.onSheet_spec hs hx hb on z, near⟩
  · exact Surf.pinch_spec hs hx hd hb k small

end LeanKernel
