import LeanKernel.Brep
import Proofs.Branch

/-!
# Boxes that hold the parts of a recipe

The kernel builds the boundary of a recipe with the boxes of only those parts that it shows to lie in theirs (`Solid.owned`). In this file we
prove that these boxes cut nothing off the recipe: cutting each part to its box leaves the points of the recipe as they are.

For a surface about an axis the test compares one number: how far the part reaches along a coordinate axis is a multiple of its height along the axis of the
surface plus, by the Cauchy–Schwarz inequality, a multiple of its distance from it.

## Main definitions

* `LeanKernel.Solid.cut`: the points of a recipe with each part cut to its box.

## Main statements

* `LeanKernel.Solid.underBy_spec`, `LeanKernel.Solid.capped_spec`: where the test of a surface with planes, or of half-spaces, passes, the points
  lie on the inner side of the face.
* `LeanKernel.Solid.turnedUnder_spec`: the same for a turned conic with the sides about its axis.
* `LeanKernel.Solid.boxed_of_inBox`: a part that passes the test of a box lies in it.
* `LeanKernel.Solid.cut_owned`: cutting each part to the box that the kernel builds with changes no point.
* `LeanKernel.Brep.makeScaled_cut`: a boundary marked better than `approximate` is built from a recipe of which that holds.

## Tags

bounding box, support function, recipe
-/

open Set

namespace LeanKernel
namespace Solid

/-! ### How far a part reaches -/

/-- Where `t ≥ √q`, a number whose square is at most `q` is at most `t`. -/
theorem root_spec {t q : Surd} {a b z : ℝ} (ht : Is t a) (hq : Is q b) (h : (decide (t.sign ≥ 0) && decide ((t * t - q).sign ≥ 0)) = true)
    (hz : z ^ 2 ≤ b) : z ≤ a := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  have a0 := ht.sign_nonneg.1 h.1
  have k := (is_alike.sub (is_alike.mul ht ht) hq).sign_nonneg.1 h.2
  exact abs_le_of_sq_le_sq' (by nlinarith : z ^ 2 ≤ a ^ 2) a0 |>.2

/-- The part of `y` square to `a` reaches along `e` at most as far as its length times that of the part of `e` square to `a`. -/
theorem reach (a e y : V3 ℝ) : (a.dot a * e.dot y - e.dot a * a.dot y) ^ 2 ≤ (a.dot a * e.dot e - e.dot a ^ 2) * (a.dot a * y.dot y - a.dot y ^ 2) := by
  have c : ∀ u v : V3 ℝ, u.dot v ^ 2 ≤ u.dot u * v.dot v := fun u v => by
    simp only [V3.dot]
    nlinarith [sq_nonneg (u.x * v.y - u.y * v.x), sq_nonneg (u.y * v.z - u.z * v.y), sq_nonneg (u.z * v.x - u.x * v.z)]
  have := c (a.cross e) (a.cross y)
  have e1 : (a.cross e).dot (a.cross y) = a.dot a * e.dot y - e.dot a * a.dot y := by simp only [V3.dot, V3.cross]; ring
  have e2 : (a.cross e).dot (a.cross e) = a.dot a * e.dot e - e.dot a ^ 2 := by simp only [V3.dot, V3.cross]; ring
  have e3 : (a.cross y).dot (a.cross y) = a.dot a * y.dot y - a.dot y ^ 2 := by simp only [V3.dot, V3.cross]; ring
  rwa [e1, e2, e3] at this

/-- What is at most `t` at both ends of a segment, and changes by a constant rate on it, is at most `t` on it. -/
theorem between_ends {l u s m t z : ℝ} (h1 : l ≤ s) (h2 : s ≤ u) (a : z ≤ t - m * l) (b : z ≤ t - m * u) : z ≤ t - m * s := by
  rcases le_total 0 m with q | q
  · nlinarith [mul_le_mul_of_nonneg_left h2 q]
  · nlinarith [mul_le_mul_of_nonpos_left h1 q]

/-- The least of a list of numbers, as `underBy` finds it, is one of them. -/
theorem picked_mem {f : Surd → Surd → Surd} (hf : ∀ x y, f x y = x ∨ f x y = y) {l : List Surd} {x : Surd}
    (h : (fun x => l.foldl f x) <$> l.head? = some x) : x ∈ l := by
  cases l with
  | nil => simp at h
  | cons a l =>
    simp only [List.head?_cons, Option.map_eq_map, Option.map_some, Option.some.injEq] at h
    subst h
    refine List.foldlRecOn (motive := fun x => x ∈ a :: l) _ _ (List.mem_cons_self ..) fun x hx y hy => ?_
    rcases hf x y with e | e <;> rw [e] <;> assumption

/-- The heights along `a` that `underBy` reads from the planes across it bound that of every point in the half-spaces. -/
theorem ends_spec {halves : List (P3 × Surd)} (hf : ∀ r ∈ halves, r.1.Fit ∧ r.2.Fit) {c a : P3} (hc : c.Fit) (ha : a.Fit) (a0 : 0 < a.real.dot a.real)
    {x : V3 ℝ} (hx : ∀ r ∈ halves, r.1.real.dot x ≤ r.2.val) {k s : Surd}
    (h : (k, s) ∈ halves.filterMap fun (n, d) => if (n.cross a).isZero then let k := n.dot a / a.dot a; some (k, (d - n.dot c) / k) else none) :
    s.Fit ∧ (k.sign > 0 → a.real.dot (x - c.real) ≤ s.val) ∧ (k.sign < 0 → s.val ≤ a.real.dot (x - c.real)) := by
  obtain ⟨⟨n, d⟩, hr, e⟩ := List.mem_filterMap.1 h
  dsimp only at e
  split_ifs at e with z
  simp only [Option.some.injEq, Prod.mk.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  obtain ⟨fn, fd⟩ := hf _ hr
  have hx := hx _ hr
  have ik : Is (n.dot a / a.dot a) (n.real.dot a.real / a.real.dot a.real) :=
    Is.div (is_alike.dot (is_real fn) (is_real ha)) (is_alike.dot (is_real ha) (is_real ha))
  have is := Is.div (is_alike.sub ⟨fd, rfl⟩ (is_alike.dot (is_real fn) (is_real hc))) ik
  set K := n.real.dot a.real / a.real.dot a.real with hK
  -- The normal is `K` times the axis.
  have z := (isZero_dot (fit_cross fn ha)).1 z
  rw [real_cross fn ha] at z
  have ax := along_split a0 (r := n.real) (by
    refine le_of_eq (Eq.trans ?_ z); simp only [V3.dot, V3.cross]; ring) (x - c.real)
  have e : n.real.dot (x - c.real) = K * a.real.dot (x - c.real) := by
    have s1 : (x - c.real).dot n.real = n.real.dot (x - c.real) := by simp only [V3.dot]; ring
    have s2 : (x - c.real).dot a.real = a.real.dot (x - c.real) := by simp only [V3.dot]; ring
    have s3 : a.real.dot n.real = n.real.dot a.real := by simp only [V3.dot]; ring
    rw [s1, s2, s3] at ax
    rw [hK, div_mul_eq_mul_div, eq_div_iff a0.ne']; exact ax
  have e' : n.real.dot (x - c.real) = n.real.dot x - n.real.dot c.real := by coord_simp; ring
  refine ⟨is.1, fun p => ?_, fun p => ?_⟩ <;> rw [is.2]
  · have p : 0 < K := ik.2 ▸ (Surd.sign_pos_iff ik.1).1 p
    rw [le_div_iff₀' p]; linarith
  · have p : K < 0 := ik.2 ▸ (Surd.sign_neg_iff ik.1).1 p
    rw [div_le_iff_of_neg' p]; linarith

/-- How far an ellipsoid of revolution reaches along a direction `e`, in numbers: `A = a · a` for its axis `a`, `K = e · a`,
`E = e · e`, and for a point `y` from its centre `T = e · y`, `R = y · y` and `H = a · y / A`. -/
theorem quad_reach {A K E T R H P Q S : ℝ} (a0 : 0 < A) (s0 : S < 0)
    (g : (A * T - K * (A * H)) ^ 2 ≤ (A * E - K ^ 2) * (A * R - (A * H) ^ 2)) (cs : K ^ 2 ≤ E * A) (ρ0 : 0 ≤ R - A * H ^ 2)
    (k : R - (A + S) * (H * H) - Q * H - P ≤ 0) :
    (T - K * (Q / (-2 * S))) ^ 2 ≤ (P + Q * Q / (-4 * S)) * (E - K * K / A + K * K / -S) := by
  obtain ⟨w, w0, rfl⟩ : ∃ w : ℝ, 0 < w ∧ S = -w := ⟨-S, by linarith, by ring⟩
  obtain ⟨D, hD⟩ : ∃ D, D = E - K * K / A := ⟨_, rfl⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = R - A * H ^ 2 := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = Q / (-2 * -w) := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z, z = T - K * H := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = H - m := ⟨_, rfl⟩
  have g0 : 0 ≤ D := by
    rw [hD, sub_nonneg, div_le_iff₀ a0]
    linarith
  have g1 : z ^ 2 ≤ D * ρ := by
    have l : (A * T - K * (A * H)) ^ 2 = A ^ 2 * z ^ 2 := by rw [hz]; ring
    have r : (A * E - K ^ 2) * (A * R - (A * H) ^ 2) = A ^ 2 * (D * ρ) := by rw [hD, hρ]; field_simp
    rw [l, r] at g
    exact le_of_mul_le_mul_left g (by positivity)
  have k3 : ρ + w * v ^ 2 ≤ P + Q * Q / (-4 * -w) := by
    have : w * v ^ 2 = w * H ^ 2 - Q * H + Q * Q / (-4 * -w) := by rw [hv, hm]; field_simp; ring
    rw [this, hρ]
    linarith
  rw [← hD, ← hm, neg_neg, show T - K * m = z + K * v by rw [hz, hv]; ring]
  rw [← hρ] at ρ0
  have q0 : 0 ≤ K * K / w := div_nonneg (mul_self_nonneg K) w0.le
  refine le_trans ?_ (mul_le_mul_of_nonneg_right k3 (add_nonneg g0 q0))
  have e6 : (ρ + w * v ^ 2) * (D + K * K / w) = ρ * D + ρ * (K * K / w) + w * v ^ 2 * D + K * K * v ^ 2 := by field_simp; ring
  -- The mean of the two mixed terms is at least the root of their product.
  have m1 : 0 ≤ ρ * (K * K / w) := mul_nonneg ρ0 q0
  have m2 : 0 ≤ w * v ^ 2 * D := mul_nonneg (mul_nonneg w0.le (sq_nonneg v)) g0
  have m3 : (z * (K * v)) ^ 2 ≤ ρ * (K * K / w) * (w * v ^ 2 * D) := by
    have : ρ * (K * K / w) * (w * v ^ 2 * D) = D * ρ * (K * v) ^ 2 := by field_simp
    rw [this, mul_pow]
    exact mul_le_mul_of_nonneg_right g1 (sq_nonneg _)
  have m4 : 2 * (z * (K * v)) ≤ ρ * (K * K / w) + w * v ^ 2 * D := by
    refine (abs_le_of_sq_le_sq' (?_ : (2 * (z * (K * v))) ^ 2 ≤ _ ^ 2) (add_nonneg m1 m2)).2
    have := sq_nonneg (ρ * (K * K / w) - w * v ^ 2 * D)
    linarith
  rw [e6]
  linarith

/-- How far a hyperboloid of one sheet, or a cylinder, between two planes across it reaches along a direction `e`, in numbers as for `quad_reach`: at most as far as
its two rims, at the heights `u` and `v`. -/
theorem sheet_reach {D K T H P Q S t u v : ℝ} (d0 : 0 ≤ D) (s0 : 0 ≤ S) (one : 0 ≤ 4 * P * S - Q * Q) (hu : u ≤ H) (hv : H ≤ v)
    (g : (T - K * H) ^ 2 ≤ (P + Q * H + S * H * H) * D) (u0 : 0 ≤ t - K * u) (u1 : (P + Q * u + S * u * u) * D ≤ (t - K * u) ^ 2)
    (v0 : 0 ≤ t - K * v) (v1 : (P + Q * v + S * v * v) * D ≤ (t - K * v) ^ 2) : T ≤ t := by
  rcases (hu.trans hv).eq_or_lt with e | w0
  · obtain rfl : H = u := le_antisymm (e ▸ hv) hu
    have := abs_le_of_sq_le_sq' (g.trans u1) u0 |>.2
    linarith
  -- The bilinear form of the two rims.
  have b : (P + Q * (u + v) / 2 + S * u * v) * D ≤ (t - K * u) * (t - K * v) := by
    by_contra n
    have n := not_le.1 n
    have m0 := mul_nonneg u0 v0
    have b0 : 0 < P + Q * (u + v) / 2 + S * u * v := pos_of_mul_pos_left (m0.trans_lt n) d0
    have cs : (P + Q * (u + v) / 2 + S * u * v) ^ 2 ≤ (P + Q * u + S * u * u) * (P + Q * v + S * v * v) := by
      nlinarith [mul_nonneg one (sq_nonneg (u - v))]
    have q0 : ∀ z, 0 ≤ P + Q * z + S * z * z := fun z => by
      rcases s0.eq_or_lt with rfl | s0
      · have : Q = 0 := by nlinarith [mul_self_nonneg Q]
        subst this; linarith
      · have : 0 ≤ 4 * S * (P + Q * z + S * z * z) := by nlinarith [mul_self_nonneg (2 * S * z + Q)]
        exact nonneg_of_mul_nonneg_right this (by linarith)
    have h1 := mul_le_mul u1 v1 (mul_nonneg (q0 v) d0) (sq_nonneg _)
    have h2 := mul_le_mul_of_nonneg_right cs (sq_nonneg D)
    have h3 := mul_self_lt_mul_self m0 n
    nlinarith
  obtain ⟨l, hl⟩ : ∃ l, l = (H - u) / (v - u) := ⟨_, rfl⟩
  have w : 0 < v - u := sub_pos.2 w0
  have l0 : 0 ≤ l := hl ▸ div_nonneg (by linarith) w.le
  have l1 : l ≤ 1 := by rw [hl, div_le_one w]; linarith
  have e : H = u + l * (v - u) := by rw [hl, div_mul_cancel₀ _ w.ne']; ring
  have k : (T - K * H) ^ 2 ≤ ((1 - l) * (t - K * u) + l * (t - K * v)) ^ 2 := by
    refine g.trans ?_
    have h1 := mul_le_mul_of_nonneg_left u1 (sq_nonneg (1 - l))
    have h2 := mul_le_mul_of_nonneg_left v1 (sq_nonneg l)
    have h3 := mul_le_mul_of_nonneg_left b (mul_nonneg l0 (sub_nonneg.2 l1))
    rw [e]
    linarith
  have := abs_le_of_sq_le_sq' k (add_nonneg (mul_nonneg (sub_nonneg.2 l1) u0) (mul_nonneg l0 v0)) |>.2
  rw [e] at this
  linarith

/-- A vector square to `u × w` reads another one by its coordinates along `u` and `w`. -/
theorem flat_sum {u w e : V3 ℝ} (a0 : 0 < (u.cross w).dot (u.cross w)) (z0 : e.dot (u.cross w) = 0) (d : V3 ℝ) :
    e.dot d = 1 / (u.cross w).dot (u.cross w) * (w.cross (u.cross w)).dot d * e.dot u +
      1 / (u.cross w).dot (u.cross w) * ((u.cross w).cross u).dot d * e.dot w := by
  have base : (u.cross w).dot (u.cross w) * e.dot d = (w.cross (u.cross w)).dot d * e.dot u + ((u.cross w).cross u).dot d * e.dot w +
      (u.cross w).dot d * e.dot (u.cross w) := by
    simp only [V3.dot, V3.cross]; ring
  rw [z0, mul_zero, add_zero] at base
  field_simp
  linarith

theorem inner_real (u v : P3) : inner ℝ u.toSpace v.toSpace = u.real.dot v.real := by
  simp only [V3.toSpace, V3.real, V3.dot, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]
  simp [mul_comm]

/-- An orthogonal frame gives a vector by its coordinates. -/
theorem egg_sum {u v w : V3 ℝ} (d0 : u.dot (v.cross w) ≠ 0) (u0 : u.dot u ≠ 0) (v0 : v.dot v ≠ 0) (w0 : w.dot w ≠ 0) (uv : u.dot v = 0)
    (uw : u.dot w = 0) (vw : v.dot w = 0) (e y : V3 ℝ) :
    e.dot y = 1 / u.dot u * u.dot y * e.dot u + 1 / v.dot v * v.dot y * e.dot v + 1 / w.dot w * w.dot y * e.dot w := by
  -- What is left of `y` is square to all three.
  set D : V3 ℝ := y - (u.smul (1 / u.dot u * u.dot y) + v.smul (1 / v.dot v * v.dot y) + w.smul (1 / w.dot w * w.dot y)) with hD
  have ex : ∀ n : V3 ℝ, n.dot D = n.dot y - (1 / u.dot u * u.dot y * n.dot u + 1 / v.dot v * v.dot y * n.dot v + 1 / w.dot w * w.dot y * n.dot w) := fun n => by
    simp only [hD, V3.dot, V3.smul, sub_x, sub_y, sub_z, add_x, add_y, add_z]; ring
  have c1 : v.dot u = 0 := by rw [← uv]; simp only [V3.dot]; ring
  have c2 : w.dot u = 0 := by rw [← uw]; simp only [V3.dot]; ring
  have c3 : w.dot v = 0 := by rw [← vw]; simp only [V3.dot]; ring
  have a1 : u.dot D = 0 := by rw [ex, uv, uw]; field_simp; ring
  have a2 : v.dot D = 0 := by rw [ex, c1, vw]; field_simp; ring
  have a3 : w.dot D = 0 := by rw [ex, c2, c3]; field_simp; ring
  have z : u.dot (v.cross w) * e.dot D = u.dot D * (v.cross w).dot e + v.dot D * (w.cross u).dot e + w.dot D * (u.cross v).dot e := by
    simp only [V3.dot, V3.cross]; ring
  rw [a1, a2, a3] at z
  have z := (mul_eq_zero.1 (z.trans (by ring))).resolve_left d0
  rw [ex] at z
  linarith

theorem squares_nonneg (p q r : ℝ) : 0 ≤ p * p + q * q + r * r :=
  add_nonneg (add_nonneg (mul_self_nonneg p) (mul_self_nonneg q)) (mul_self_nonneg r)

theorem three_sq (x y z p q r : ℝ) : (x * p + y * q + z * r) ^ 2 ≤ (x * x + y * y + z * z) * (p * p + q * q + r * r) := by
  nlinarith [sq_nonneg (x * q - y * p), sq_nonneg (y * r - z * q), sq_nonneg (z * p - x * r)]

/-- Where `t ≥ √p + √q`, the sum of two numbers whose squares are at most `p` and `q` is at most `t`. -/
theorem roots_spec {t p q : Surd} {a b c x y : ℝ} (ht : Is t a) (hp : Is p b) (hq : Is q c)
    (h : (decide (t.sign ≥ 0) && decide ((t * t - p - q).sign ≥ 0) &&
      decide (((t * t - p - q) * (t * t - p - q) - 4 * p * q).sign ≥ 0)) = true) (hx : x ^ 2 ≤ b) (hy : y ^ 2 ≤ c) : x + y ≤ a := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  have a0 := ht.sign_nonneg.1 h.1.1
  have id := is_alike.sub (is_alike.sub (is_alike.mul ht ht) hp) hq
  have k := id.sign_nonneg.1 h.1.2
  have i4 : Is (4 : Surd) 4 := ⟨Surd.fit_ofRat 4, (Surd.val_ofRat 4).trans (by norm_num)⟩
  have l := (is_alike.sub (is_alike.mul id id) (is_alike.mul (is_alike.mul i4 hp) hq)).sign_nonneg.1 h.2
  have m : (2 * (x * y)) ^ 2 ≤ (a * a - b - c) ^ 2 := by
    have := mul_le_mul hx hy (sq_nonneg y) ((sq_nonneg x).trans hx)
    nlinarith
  have := (abs_le_of_sq_le_sq' m k).2
  exact (abs_le_of_sq_le_sq' (by nlinarith : (x + y) ^ 2 ≤ a ^ 2) a0).2

/-- A point of a torus, with `ρ` its distance from the axis: `(ρ - |R|)² + h² ≤ r²`. -/
theorem torus_ring {c a : P3} {R r : Surd} (hf : (Surf.torus c a R r).Fit) (hp : (Surf.torus c a R r).Proper) {x : V3 ℝ}
    (h : x ∈ kept (.torus c a R r) false) : ∃ ρ : ℝ, 0 ≤ ρ ∧
      ρ ^ 2 = (x - c.real).dot (x - c.real) - a.real.dot (x - c.real) ^ 2 / a.real.dot a.real ∧
      (ρ - |R.val|) ^ 2 + a.real.dot (x - c.real) ^ 2 / a.real.dot a.real ≤ r.val ^ 2 := by
  obtain ⟨hc, ha, hR, hr⟩ := hf
  have a0 : 0 < a.real.dot a.real := dot_pos ((toSpace_ne_zero_iff a).1 hp.1)
  have q : (Surf.torus c a R r).sideAt x ≤ 0 := by simpa [kept] using h
  set w := x - c.real with hw
  have g : 0 ≤ w.dot w - a.real.dot w ^ 2 / a.real.dot a.real := by
    have := offLine_nonneg a.real w
    rw [offLine, cross_sq] at this
    rw [sub_nonneg, div_le_iff₀ a0]
    linarith
  have sf : (R * R - r * r).val = R.val * R.val - r.val * r.val := by
    rw [Surd.val_sub, Surd.val_mul hR.real hR.real, Surd.val_mul hr.real hr.real]
  have tw : Surf.twice c R r x = w.dot w + (R.val * R.val - r.val * r.val) := by rw [← sf]; rfl
  have A2 := sq_abs R.val
  have ρ0 := Real.sqrt_nonneg (w.dot w - a.real.dot w ^ 2 / a.real.dot a.real)
  have ρ2 := Real.sq_sqrt g
  set ρ := √(w.dot w - a.real.dot w ^ 2 / a.real.dot a.real)
  have pos := mul_nonneg (abs_nonneg R.val) ρ0
  refine ⟨ρ, ρ0, ρ2, ?_⟩
  suffices w.dot w + (R.val * R.val - r.val * r.val) ≤ 2 * (|R.val| * ρ) by nlinarith
  simp only [Surf.sideAt, tw] at q
  split_ifs at q with n t t t
  · linarith
  · linarith [t.1]
  · exact absurd q (by decide)
  · linarith
  · have q := sign_nonpos_iff.1 q
    rw [poly_torus ha hR hr] at q
    refine (abs_le_of_sq_le_sq' (?_ : _ ^ 2 ≤ (2 * (|R.val| * ρ)) ^ 2) (by linarith)).2
    have e : (2 * (|R.val| * ρ)) ^ 2 = 4 * R.val * R.val * (w.dot w - 1 / a.real.dot a.real * (a.real.dot w * a.real.dot w)) := by
      have : (2 * (|R.val| * ρ)) ^ 2 = 4 * |R.val| ^ 2 * ρ ^ 2 := by ring
      rw [this, A2, ρ2]; ring
    rw [e]
    linarith

/-- How far a point at the distance `ρ` from an axis, where `(ρ - m)² + h² ≤ r²`, reaches along `e`: what a circle of the radius `m` does and what a ball of the radius
`r` does. -/
theorem ring_split {a e y : V3 ℝ} (a0 : 0 < a.dot a) {ρ m r : ℝ} (ρ0 : 0 ≤ ρ) (h1 : ρ ^ 2 = y.dot y - a.dot y ^ 2 / a.dot a)
    (h2 : (ρ - m) ^ 2 + a.dot y ^ 2 / a.dot a ≤ r ^ 2) : ∃ X Y : ℝ, e.dot y = X + Y ∧
      X ^ 2 ≤ m ^ 2 * (e.dot e - e.dot a ^ 2 / a.dot a) ∧ Y ^ 2 ≤ r ^ 2 * e.dot e := by
  have g : (e.dot y - e.dot a * a.dot y / a.dot a) ^ 2 ≤ (e.dot e - e.dot a ^ 2 / a.dot a) * ρ ^ 2 := by
    have := reach a e y
    have e1 : (e.dot y - e.dot a * a.dot y / a.dot a) ^ 2 = (a.dot a * e.dot y - e.dot a * a.dot y) ^ 2 / (a.dot a) ^ 2 := by field_simp
    rw [e1, h1, div_le_iff₀ (by positivity)]
    refine this.trans (le_of_eq ?_)
    field_simp
  have q : 0 ≤ e.dot e - e.dot a ^ 2 / a.dot a := by
    have := offLine_nonneg a e
    rw [offLine, cross_sq] at this
    rw [sub_nonneg, div_le_iff₀ a0]
    have c : a.dot e = e.dot a := by simp only [V3.dot]; ring
    rw [c] at this
    linarith
  set z := e.dot y - e.dot a * a.dot y / a.dot a with hz
  -- The direction across the axis, as a rate of the distance from it.
  obtain ⟨d, d1, d2⟩ : ∃ d : ℝ, z = d * ρ ∧ d ^ 2 ≤ e.dot e - e.dot a ^ 2 / a.dot a := by
    rcases ρ0.eq_or_lt with k | k
    · refine ⟨0, ?_, by simpa using q⟩
      rw [← k] at g
      rw [zero_mul]
      exact sq_eq_zero_iff.1 (le_antisymm (by simpa using g) (sq_nonneg z))
    · refine ⟨z / ρ, by field_simp, ?_⟩
      rw [div_pow, div_le_iff₀ (by positivity)]; exact g
  refine ⟨m * d, d * (ρ - m) + e.dot a * a.dot y / a.dot a, by linarith, ?_, ?_⟩
  · rw [mul_pow]; exact mul_le_mul_of_nonneg_left d2 (sq_nonneg m)
  · set A := a.dot a
    set K := e.dot a
    set s := a.dot y
    have c : (d * (ρ - m) + K * s / A) ^ 2 ≤ (d ^ 2 + K ^ 2 / A) * ((ρ - m) ^ 2 + s ^ 2 / A) := by
      have : (d ^ 2 + K ^ 2 / A) * ((ρ - m) ^ 2 + s ^ 2 / A) - (d * (ρ - m) + K * s / A) ^ 2 = (d * s - K * (ρ - m)) ^ 2 / A := by field_simp; ring
      have := div_nonneg (sq_nonneg (d * s - K * (ρ - m))) a0.le
      linarith
    refine c.trans ?_
    rw [mul_comm (r ^ 2)]
    exact mul_le_mul (by linarith) h2 (add_nonneg (sq_nonneg _) (div_nonneg (sq_nonneg _) a0.le)) (by linarith [div_nonneg (sq_nonneg K) a0.le, sq_nonneg d])

theorem underBy_spec {sides : List (Surf × Bool)} (hf : ∀ s ∈ sides, s.1.Fit) (hp : ∀ s ∈ sides, s.1.Proper) {e : P3} (he : e.Fit)
    {h : Surd} (hh : h.Fit) {s : Surf} (hs : (s, false) ∈ sides)
    (t : underBy (halvesOf sides) e h s = true) {x : V3 ℝ} (hx : ∀ s ∈ sides, x ∈ kept s.1 s.2) : e.real.dot x ≤ h.val := by
  have fs := hf _ hs
  have ps := hp _ hs
  have ms := hx _ hs
  have rows := halvesOf_kept hf (S := {x}) (fun s hs => singleton_subset_iff.2 (hx s hs)) x rfl
  have ends := fun {c a : P3} (hc : c.Fit) (ha : a.Fit) (a0 : 0 < a.real.dot a.real) {k s : Surd} =>
    ends_spec (fun r hr => ⟨(rows r hr).1, (rows r hr).2.1⟩) hc ha a0 (fun r hr => (rows r hr).2.2) (k := k) (s := s)
  have it := fun {c : P3} (hc : c.Fit) => is_alike.sub (⟨hh, rfl⟩ : Is h h.val) (is_alike.dot (is_real he) (is_real hc))
  have ie := is_alike.dot (is_real he) (is_real he)
  have ee0 : 0 ≤ e.real.dot e.real := by
    simp only [V3.dot]; nlinarith [mul_self_nonneg e.real.x, mul_self_nonneg e.real.y, mul_self_nonneg e.real.z]
  have off : ∀ c : V3 ℝ, e.real.dot x = e.real.dot c + e.real.dot (x - c) := fun c => by coord_simp; ring
  have cs : ∀ u v : V3 ℝ, u.dot v ^ 2 ≤ u.dot u * v.dot v := fun u v => by
    simp only [V3.dot]
    nlinarith [sq_nonneg (u.x * v.y - u.y * v.x), sq_nonneg (u.y * v.z - u.z * v.y), sq_nonneg (u.z * v.x - u.x * v.z)]
  cases s
  all_goals try exact absurd (show false = true from t) Bool.false_ne_true
  case husk => exact ps.elim
  case plate => exact ps.elim
  case eave => exact ps.elim
  case sphere c r2 =>
    rw [off c.real]
    have k : (x - c.real).dot (x - c.real) ≤ r2.val := by
      have := (Spec.sideAt_sphere_nonpos c r2 x).1 (by simpa [kept] using ms); exact this
    have := root_spec (it fs.1) (is_alike.mul (⟨fs.2, rfl⟩ : Is r2 r2.val) ie) t (z := e.real.dot (x - c.real))
      ((cs _ _).trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right k ee0))
    linarith
  case torus c a R r =>
    rw [off c.real]
    have a0 : 0 < a.real.dot a.real := dot_pos ((toSpace_ne_zero_iff a).1 ps.1)
    obtain ⟨ρ, ρ0, h1, h2⟩ := torus_ring fs ps ms
    obtain ⟨X, Y, e2, hX, hY⟩ := ring_split (e := e.real) a0 ρ0 h1 h2
    obtain ⟨fc, fa, fR, fr⟩ := fs
    have ik := is_alike.dot (is_real he) (is_real fa)
    have iR : Is R R.val := ⟨fR, rfl⟩
    have ir : Is r r.val := ⟨fr, rfl⟩
    have := roots_spec (it fc) (is_alike.mul (is_alike.mul iR iR) (is_alike.sub ie (Is.div (is_alike.mul ik ik) (is_alike.dot (is_real fa) (is_real fa)))))
      (is_alike.mul (is_alike.mul ir ir) ie) t (x := X) (y := Y) (hX.trans (le_of_eq (by rw [sq_abs]; ring))) (hY.trans (le_of_eq (by ring)))
    linarith
  case egg c u v w =>
    rw [off c.real]
    obtain ⟨fc, fu, fv, fw⟩ := fs
    have sq := fun {u : P3} (fu : u.Fit) => is_alike.mul (is_alike.dot (is_real he) (is_real fu)) (is_alike.dot (is_real he) (is_real fu))
    refine le_sub_iff_add_le'.1 (root_spec (it fc) (is_alike.add (is_alike.add (sq fu) (sq fv)) (sq fw)) t ?_)
    have k : (Surf.egg c u v w).poly x ≤ 0 := by simpa using kept_poly (fun _ => rfl) ms
    have e2 : (Surf.egg c u v w).poly x =
      ((1 / u.dot u).val * u.real.dot (x - c.real)) * ((1 / u.dot u).val * u.real.dot (x - c.real)) +
      ((1 / v.dot v).val * v.real.dot (x - c.real)) * ((1 / v.dot v).val * v.real.dot (x - c.real)) +
      ((1 / w.dot w).val * w.real.dot (x - c.real)) * ((1 / w.dot w).val * w.real.dot (x - c.real)) - (1 : Surd).val := rfl
    rw [e2, Surd.val_one] at k
    obtain ⟨u0, v0, w0, uv, uw, vw⟩ := ps
    have d0 := (linearIndependent_triple_iff u v w).1 (Surf.linearIndependent_of_proper_egg (c := c) ⟨u0, v0, w0, uv, uw, vw⟩)
    have k' := fun {a : P3} (ha : a.Fit) => (val_inv (fit_dot ha ha)).trans (by rw [real_dot ha ha])
    have sum := egg_sum d0 ((toSpace_ne_zero_iff u).1 u0) ((toSpace_ne_zero_iff v).1 v0) ((toSpace_ne_zero_iff w).1 w0) ((inner_real u v).symm.trans uv) ((inner_real u w).symm.trans uw)
      ((inner_real v w).symm.trans vw) e.real (x - c.real)
    rw [k' fu, k' fv, k' fw] at k
    rw [sum]
    refine (three_sq _ _ _ _ _ _).trans ?_
    refine (mul_le_mul_of_nonneg_right (show _ ≤ (1 : ℝ) by linarith) (squares_nonneg _ _ _)).trans (le_of_eq ?_)
    ring
  case cyl c a r2 =>
    obtain ⟨fc, fa, fr⟩ := fs
    have a0 : 0 < a.real.dot a.real := dot_pos ((toSpace_ne_zero_iff a).1 ps.1)
    have k : (Surf.cyl c a r2).poly x ≤ 0 := (Spec.sideAt_cyl_nonpos c a r2 x).1 (by simpa [kept] using ms)
    have e2 : (Surf.cyl c a r2).poly x = (x - c.real).dot (x - c.real) - (1 / a.dot a).val *
      (a.real.dot (x - c.real) * a.real.dot (x - c.real)) - r2.val := rfl
    rw [e2, val_inv (fit_dot fa fa), real_dot fa fa] at k
    rw [off c.real]
    set y := x - c.real
    set A := a.real.dot a.real
    set K := e.real.dot a.real
    have ik := is_alike.dot (is_real he) (is_real fa)
    have ia := is_alike.dot (is_real fa) (is_real fa)
    have ir : Is r2 r2.val := ⟨fr, rfl⟩
    have iq := is_alike.mul ir (is_alike.sub ie (Is.div (is_alike.mul ik ik) ia))
    have z : (e.real.dot y - K / A * a.real.dot y) ^ 2 ≤ r2.val * (e.real.dot e.real - K * K / A) := by
      have g := reach a.real e.real y
      have h1 : A * y.dot y - a.real.dot y ^ 2 ≤ A * r2.val := by
        have := mul_le_mul_of_nonneg_left k a0.le
        have e3 : A * (y.dot y - 1 / A * (a.real.dot y * a.real.dot y) - r2.val) = A * y.dot y - a.real.dot y ^ 2 - A * r2.val := by field_simp
        linarith
      have h2 : 0 ≤ A * e.real.dot e.real - K ^ 2 := by have := cs e.real a.real; linarith
      have g := g.trans (mul_le_mul_of_nonneg_left h1 h2)
      have e4 : (e.real.dot y - K / A * a.real.dot y) ^ 2 = (A * e.real.dot y - K * a.real.dot y) ^ 2 / A ^ 2 := by field_simp
      rw [e4, div_le_iff₀ (by positivity)]
      refine g.trans (le_of_eq ?_)
      field_simp
      ring
    simp only [underBy] at t
    split_ifs at t with k0
    · have K0 : K = 0 := by have := (Surd.isZero_spec ik.1).1 k0; rwa [ik.2] at this
      have e5 : e.real.dot y - K / A * a.real.dot y = e.real.dot y := by rw [K0]; ring
      rw [e5] at z
      have := root_spec (it fc) iq t (z := e.real.dot y) z
      linarith
    · split at t
      · rename_i lo hi q
        obtain ⟨q1, q2⟩ := Prod.mk.inj q
        obtain ⟨⟨k1, s1⟩, m1, rfl⟩ := List.mem_map.1 (picked_mem (fun x y => by split_ifs <;> simp) q1)
        obtain ⟨⟨k2, s2⟩, m2, rfl⟩ := List.mem_map.1 (picked_mem (fun x y => by split_ifs <;> simp) q2)
        rw [List.mem_filter, decide_eq_true_eq] at m1 m2
        obtain ⟨f1, -, b1⟩ := ends fc fa a0 m1.1
        obtain ⟨f2, b2, -⟩ := ends fc fa a0 m2.1
        simp only [List.all_cons, List.all_nil, Bool.and_true] at t
        rw [Bool.and_eq_true] at t
        have at_ := fun {s : Surd} (f : s.Fit) => is_alike.sub (it fc) (Is.div (is_alike.mul ik (⟨f, rfl⟩ : Is s s.val)) ia)
        have j1 := root_spec (at_ f1) iq t.1 z
        have j2 := root_spec (at_ f2) iq t.2 z
        have := between_ends (b1 m1.2) (b2 m2.2) (t := h.val - e.real.dot c.real) (m := K / A)
          (j1.trans (le_of_eq (by ring))) (j2.trans (le_of_eq (by ring)))
        linarith
      · exact absurd t Bool.false_ne_true
  case tube c u w =>
    obtain ⟨fc, fu, fw⟩ := fs
    have a0 := dot_pos ((linearIndependent_pair_iff u w).1 ps)
    obtain ⟨-, -, em, en, k1, k2⟩ := frame_real fu fw
    have k : (Surf.tube c u w).poly x ≤ 0 := by simpa using kept_poly (fun _ => rfl) ms
    have e2 : (Surf.tube c u w).poly x = ((1 / u.dot (w.cross (u.cross w))).val * (w.cross (u.cross w)).real.dot (x - c.real)) *
      ((1 / u.dot (w.cross (u.cross w))).val * (w.cross (u.cross w)).real.dot (x - c.real)) +
      ((1 / w.dot ((u.cross w).cross u)).val * ((u.cross w).cross u).real.dot (x - c.real)) *
      ((1 / w.dot ((u.cross w).cross u)).val * ((u.cross w).cross u).real.dot (x - c.real)) - (1 : Surd).val := rfl
    rw [e2, k1, k2, em, en, Surd.val_one] at k
    simp only [underBy, Bool.and_eq_true] at t
    have fa := fit_cross fu fw
    have ea := real_cross fu fw
    have z0 := (Surd.isZero_spec (fit_dot he fa)).1 t.1
    rw [real_dot he fa, ea] at z0
    have iu := is_alike.dot (is_real he) (is_real fu)
    have iw := is_alike.dot (is_real he) (is_real fw)
    rw [off c.real]
    refine le_sub_iff_add_le'.1 (root_spec (it fc) (is_alike.add (is_alike.mul iu iu) (is_alike.mul iw iw)) (by rw [Bool.and_eq_true]; exact t.2) ?_)
    have sum := flat_sum a0 z0 (x - c.real)
    rw [sum]
    have := three_sq (1 / (u.real.cross w.real).dot (u.real.cross w.real) * (w.real.cross (u.real.cross w.real)).dot (x - c.real))
      (1 / (u.real.cross w.real).dot (u.real.cross w.real) * ((u.real.cross w.real).cross u.real).dot (x - c.real)) 0 (e.real.dot u.real) (e.real.dot w.real) 0
    simp only [mul_zero, add_zero] at this
    refine this.trans ((mul_le_mul_of_nonneg_right (show _ ≤ (1 : ℝ) by linarith) (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _))).trans (le_of_eq ?_))
    ring
  case trough c u w =>
    obtain ⟨fc, fu, fw⟩ := fs
    have a0 := dot_pos ((linearIndependent_pair_iff u w).1 ps)
    obtain ⟨-, -, em, en, k1, k2⟩ := frame_real fu fw
    have k : (Surf.trough c u w).poly x ≤ 0 := by simpa using kept_poly (fun _ => rfl) ms
    have e2 : (Surf.trough c u w).poly x = ((1 / u.dot (w.cross (u.cross w))).val * (w.cross (u.cross w)).real.dot (x - c.real)) *
      ((1 / u.dot (w.cross (u.cross w))).val * (w.cross (u.cross w)).real.dot (x - c.real)) -
      (1 / w.dot ((u.cross w).cross u)).val * ((u.cross w).cross u).real.dot (x - c.real) := rfl
    rw [e2, k1, k2, em, en] at k
    simp only [underBy] at t
    rw [Bool.and_eq_true] at t
    have fa := fit_cross fu fw
    have z0 := (Surd.isZero_spec (fit_dot he fa)).1 t.1
    rw [real_dot he fa, real_cross fu fw] at z0
    have iu := is_alike.dot (is_real he) (is_real fu)
    have iw := is_alike.dot (is_real he) (is_real fw)
    have sum := flat_sum a0 z0 (x - c.real)
    rw [off c.real, sum]
    set X := 1 / (u.real.cross w.real).dot (u.real.cross w.real) * (w.real.cross (u.real.cross w.real)).dot (x - c.real)
    set Y := 1 / (u.real.cross w.real).dot (u.real.cross w.real) * ((u.real.cross w.real).cross u.real).dot (x - c.real)
    have t := t.2
    split_ifs at t with n
    · have n : e.real.dot w.real < 0 := iw.2 ▸ (Surd.sign_neg_iff iw.1).1 n
      have i4 : Is (-4 : Surd) (-4) := ⟨(Surd.neg_fit (Surd.fit_ofRat 4)).1, by
        rw [Surd.val_neg, show (4 : Surd).val = 4 from (Surd.val_ofRat 4).trans (by norm_num)]⟩
      have := (is_alike.sub (is_alike.mul (it fc) (is_alike.mul i4 iw)) (is_alike.mul iu iu)).sign_nonneg.1 (of_decide_eq_true t)
      set α := e.real.dot u.real
      set β := e.real.dot w.real
      -- A line below the parabola touches it.
      have h1 : β * Y ≤ β * (X * X) := mul_le_mul_of_nonpos_left (by linarith) n.le
      have h2 : -4 * β * (X * α + β * (X * X)) ≤ α * α := by nlinarith [sq_nonneg (2 * β * X + α)]
      have h3 : -4 * β * (X * α + Y * β) ≤ -4 * β * (h.val - e.real.dot c.real) := by
        have := mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ -4 * β)
        linarith
      have := le_of_mul_le_mul_left h3 (by linarith : 0 < -4 * β)
      linarith
    · simp only [Bool.and_eq_true] at t
      have a1 := (Surd.isZero_spec iu.1).1 t.1.1
      have a2 := (Surd.isZero_spec iw.1).1 t.1.2
      rw [iu.2] at a1
      rw [iw.2] at a2
      have := (it fc).sign_nonneg.1 (of_decide_eq_true t.2)
      rw [a1, a2]
      linarith
  case quad c a p q s =>
    obtain ⟨fc, fa, fp, fq, fs⟩ := fs
    have a0 : 0 < a.real.dot a.real := dot_pos ((toSpace_ne_zero_iff a).1 ps.1)
    have k : (Surf.quad c a p q s).poly x ≤ 0 := by simpa using kept_poly (fun _ => rfl) ms
    rw [poly_quad fa] at k
    have ip : Is p p.val := ⟨fp, rfl⟩
    have iq : Is q q.val := ⟨fq, rfl⟩
    have is : Is s s.val := ⟨fs, rfl⟩
    have i2 : Is (-2 : Surd) (-2) := ⟨(Surd.neg_fit (Surd.fit_ofRat 2)).1, by
      rw [Surd.val_neg, show (2 : Surd).val = 2 from (Surd.val_ofRat 2).trans (by norm_num)]⟩
    have i4 : Is (-4 : Surd) (-4) := ⟨(Surd.neg_fit (Surd.fit_ofRat 4)).1, by
      rw [Surd.val_neg, show (4 : Surd).val = 4 from (Surd.val_ofRat 4).trans (by norm_num)]⟩
    have im : Is (-s) (-s.val) := ⟨(Surd.neg_fit fs).1, Surd.val_neg _⟩
    have ik := is_alike.dot (is_real he) (is_real fa)
    have ia := is_alike.dot (is_real fa) (is_real fa)
    rw [off c.real]
    set y := x - c.real
    set A := a.real.dot a.real
    set K := e.real.dot a.real
    set H := 1 / A * a.real.dot y with hH
    have g := reach a.real e.real y
    have aH : a.real.dot y = A * H := by rw [hH]; field_simp
    have ρ0 : 0 ≤ A * (y.dot y - A * H ^ 2) := by
      have := offLine_nonneg a.real y
      rw [offLine, cross_sq, aH] at this
      linarith
    rw [aH] at g
    have d0 : 0 ≤ e.real.dot e.real - K * K / A := by rw [sub_nonneg, div_le_iff₀ a0]; linarith [cs e.real a.real]
    simp only [underBy] at t
    split at t
    · have s0 := (Surd.sign_neg_iff fs).1 ‹_›
      have z := quad_reach a0 s0 g (cs e.real a.real) (nonneg_of_mul_nonneg_right ρ0 a0) k
      have := root_spec (is_alike.sub (it fc) (is_alike.mul ik (Is.div iq (is_alike.mul i2 is))))
        (is_alike.mul (is_alike.add ip (Is.div (is_alike.mul iq iq) (is_alike.mul i4 is)))
          (is_alike.add (is_alike.sub ie (Is.div (is_alike.mul ik ik) ia)) (Is.div (is_alike.mul ik ik) im))) t z
      linarith
    · rename_i s0
      have s0 := not_lt.1 (fun k => s0 ((Surd.sign_neg_iff fs).2 k))
      split at t
      · rename_i lo hi q'
        obtain ⟨q1, q2⟩ := Prod.mk.inj q'
        obtain ⟨⟨k1, s1⟩, m1, rfl⟩ := List.mem_map.1 (picked_mem (fun x y => by split_ifs <;> simp) q1)
        obtain ⟨⟨k2, s2⟩, m2, rfl⟩ := List.mem_map.1 (picked_mem (fun x y => by split_ifs <;> simp) q2)
        rw [List.mem_filter, decide_eq_true_eq] at m1 m2
        obtain ⟨f1, -, b1⟩ := ends fc fa a0 m1.1
        obtain ⟨f2, b2, -⟩ := ends fc fa a0 m2.1
        have b1 := b1 m1.2
        have b2 := b2 m2.2
        simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at t
        obtain ⟨t0, t1, t2⟩ := t
        have i4' : Is (4 : Surd) 4 := is_int
        have one := (is_alike.sub (is_alike.mul (is_alike.mul i4' ip) is) (is_alike.mul iq iq)).sign_nonneg.1 (of_decide_eq_true t0)
        -- What the test of one end says.
        have rim : ∀ {z : Surd}, z.Fit → (decide ((h - e.dot c - e.dot a * (z / a.dot a)).sign ≥ 0) && decide (((h - e.dot c - e.dot a * (z / a.dot a)) *
            (h - e.dot c - e.dot a * (z / a.dot a)) - (p + q * (z / a.dot a) + s * (z / a.dot a) * (z / a.dot a)) *
              (e.dot e - e.dot a * e.dot a / a.dot a)).sign ≥ 0)) = true →
            0 ≤ h.val - e.real.dot c.real - K * (z.val / A) ∧ (p.val + q.val * (z.val / A) + s.val * (z.val / A) * (z.val / A)) * (e.real.dot e.real - K * K / A) ≤
              (h.val - e.real.dot c.real - K * (z.val / A)) ^ 2 := by
          intro z fz tz
          rw [Bool.and_eq_true] at tz
          have iz := Is.div (⟨fz, rfl⟩ : Is z z.val) ia
          have i1 := is_alike.sub (it fc) (is_alike.mul ik iz)
          have i2 := is_alike.mul (is_alike.add (is_alike.add ip (is_alike.mul iq iz)) (is_alike.mul (is_alike.mul is iz) iz))
            (is_alike.sub ie (Is.div (is_alike.mul ik ik) ia))
          have h1 := i1.sign_nonneg.1 (of_decide_eq_true tz.1)
          have h2 := (is_alike.sub (is_alike.mul i1 i1) i2).sign_nonneg.1 (of_decide_eq_true tz.2)
          exact ⟨h1, by linarith⟩
        obtain ⟨u0, u1⟩ := rim f1 (by rw [Bool.and_eq_true]; exact t1)
        obtain ⟨v0, v1⟩ := rim f2 (by rw [Bool.and_eq_true]; exact t2)
        have g' : (e.real.dot y - K * H) ^ 2 ≤ (p.val + q.val * H + s.val * H * H) * (e.real.dot e.real - K * K / A) := by
          have g2 : (e.real.dot y - K * H) ^ 2 ≤ (e.real.dot e.real - K * K / A) * (y.dot y - A * H ^ 2) := by
            refine le_of_mul_le_mul_left ?_ (mul_pos a0 a0)
            have l : A * A * (e.real.dot y - K * H) ^ 2 = (A * e.real.dot y - K * (A * H)) ^ 2 := by ring
            have r : A * A * ((e.real.dot e.real - K * K / A) * (y.dot y - A * H ^ 2)) = (A * e.real.dot e.real - K ^ 2) * (A * y.dot y - (A * H) ^ 2) := by
              field_simp
            rw [l, r]; exact g
          refine g2.trans ((mul_le_mul_of_nonneg_left (?_ : _ ≤ p.val + q.val * H + s.val * H * H) d0).trans (le_of_eq (mul_comm _ _)))
          linarith
        have := sheet_reach d0 s0 one (by rw [div_le_iff₀ a0]; linarith : s1.val / A ≤ H) (by rw [le_div_iff₀ a0]; linarith : H ≤ s2.val / A) g' u0 u1 v0 v1
        linarith
      · exact absurd t Bool.false_ne_true
  case cone c a k2 =>
    obtain ⟨fc, fa, fk⟩ := fs
    have a0 : 0 < a.real.dot a.real := dot_pos ((toSpace_ne_zero_iff a).1 ps.1)
    have k0 : 0 < k2.val := ps.2
    obtain ⟨up, k⟩ := (Spec.sideAt_cone_nonpos c a k2 x).1 (by simpa [kept] using ms)
    have up : 0 ≤ a.real.dot (x - c.real) := not_lt.1 up
    have e2 : (Surf.cone c a k2).poly x = (x - c.real).dot (x - c.real) - ((1 + k2) / a.dot a).val *
      (a.real.dot (x - c.real) * a.real.dot (x - c.real)) := rfl
    have ia := is_alike.dot (is_real fa) (is_real fa)
    have ip := Is.div (is_alike.add ((⟨fit_one, Surd.val_one⟩ : Is 1 1)) (⟨fk, rfl⟩ : Is k2 k2.val)) ia
    rw [e2, ip.2] at k
    rw [off c.real]
    set y := x - c.real
    set A := a.real.dot a.real
    set K := e.real.dot a.real
    set s := a.real.dot y
    have ik := is_alike.dot (is_real he) (is_real fa)
    have iq := is_alike.mul (⟨fk, rfl⟩ : Is k2 k2.val) (is_alike.sub (is_alike.mul ie ia) (is_alike.mul ik ik))
    have h1 : A * y.dot y - s ^ 2 ≤ k2.val * s ^ 2 := by
      have := mul_nonpos_of_nonneg_of_nonpos a0.le k
      have e3 : A * (y.dot y - (1 + k2.val) / A * (s * s)) = A * y.dot y - (1 + k2.val) * s ^ 2 := by field_simp
      linarith
    have z : (A * e.real.dot y - K * s) ^ 2 ≤ k2.val * (e.real.dot e.real * A - K * K) * s ^ 2 := by
      have g := reach a.real e.real y
      have h2 : 0 ≤ A * e.real.dot e.real - K ^ 2 := by have := cs e.real a.real; linarith
      exact (g.trans (mul_le_mul_of_nonneg_left h1 h2)).trans (le_of_eq (by ring))
    simp only [underBy] at t
    split at t
    · rename_i lo hi q
      obtain ⟨q1, q2⟩ := Prod.mk.inj q
      obtain ⟨⟨k3, s2⟩, m2, rfl⟩ := List.mem_map.1 (picked_mem (fun x y => by split_ifs <;> simp) q2)
      rw [List.mem_filter, decide_eq_true_eq] at m2
      obtain ⟨f2, b2, -⟩ := ends fc fa a0 m2.1
      have b2 : s ≤ s2.val := b2 m2.2
      -- The lower end is a height no point is under.
      obtain ⟨f1, b1⟩ : (lo.getD 0).Fit ∧ ((lo.getD 0).val ≤ s) := by
        cases lo with
        | none => exact ⟨Surd.fit_ofRat 0, by simpa [Surd.val_nil] using up⟩
        | some l =>
          obtain ⟨⟨k1, s1⟩, m1, rfl⟩ := List.mem_map.1 (picked_mem (fun x y => by split_ifs <;> simp) q1)
          rw [List.mem_filter, decide_eq_true_eq] at m1
          obtain ⟨f1, -, b1⟩ := ends fc fa a0 m1.1
          exact ⟨f1, b1 m1.2⟩
      simp only [List.all_cons, List.all_nil, Bool.and_true] at t
      rw [Bool.and_eq_true] at t
      set T := h.val - e.real.dot c.real with hT
      -- What the test of one end says, for a rate `m` of the reach by the height.
      have one : ∀ {S : Surd}, S.Fit → (if S.sign ≤ 0 then decide ((h - e.dot c).sign ≥ 0) else
          decide (((h - e.dot c) * a.dot a / S - e.dot a).sign ≥ 0) &&
            decide ((((h - e.dot c) * a.dot a / S - e.dot a) * ((h - e.dot c) * a.dot a / S - e.dot a) - k2 * (e.dot e * a.dot a - e.dot a * e.dot a)).sign ≥ 0)) = true →
          (S.val ≤ 0 → 0 ≤ T) ∧ (0 < S.val → 0 < s → S.val * (A * e.real.dot y / s) ≤ T * A) := by
        intro S fS q
        split_ifs at q with n
        · have n := (Surd.sign_nonpos_iff fS).1 n
          exact ⟨fun _ => (it fc).sign_nonneg.1 (of_decide_eq_true q), fun p => absurd p n.not_gt⟩
        · have n := not_le.1 (fun k => n ((Surd.sign_nonpos_iff fS).2 k))
          refine ⟨fun p => absurd n p.not_gt, fun _ s0 => ?_⟩
          have := root_spec (is_alike.sub (Is.div (is_alike.mul (it fc) ia) (⟨fS, rfl⟩ : Is S S.val)) ik) iq q
            (z := A * e.real.dot y / s - K) (by
              have e4 : (A * e.real.dot y / s - K) ^ 2 = (A * e.real.dot y - K * s) ^ 2 / s ^ 2 := by field_simp
              rw [e4, div_le_iff₀ (by positivity)]; exact z)
          have : A * e.real.dot y / s ≤ T * A / S.val := by linarith
          have := mul_le_mul_of_nonneg_left this n.le
          rwa [mul_div_cancel₀ _ n.ne'] at this
      have o1 := one f1 t.1
      have o2 := one f2 t.2
      suffices e.real.dot y ≤ T by linarith
      rcases up.eq_or_lt with s0 | s0
      · have T0 := o1.1 (b1.trans s0.ge)
        rw [← s0] at h1
        have yy : y.dot y ≤ 0 := by
          by_contra n
          have := mul_pos a0 (not_le.1 n)
          linarith
        have := (cs e.real y).trans (mul_nonpos_of_nonneg_of_nonpos ee0 yy)
        have := sq_eq_zero_iff.1 (le_antisymm this (sq_nonneg _))
        linarith
      · set m := A * e.real.dot y / s with hm
        have hi := o2.2 (s0.trans_le b2) s0
        have lo : max (lo.getD 0).val 0 * m ≤ T * A := by
          rcases le_or_gt (lo.getD 0).val 0 with n | n
          · rw [max_eq_right n, zero_mul]; exact mul_nonneg (o1.1 n) a0.le
          · rw [max_eq_left n.le]; exact o1.2 n s0
        have := between_ends (z := 0) (t := T * A) (m := m) (max_le b1 up) b2 (by linarith) (by linarith)
        have e5 : m * s = A * e.real.dot y := by rw [hm]; field_simp
        rw [e5] at this
        exact le_of_mul_le_mul_left (by linarith) a0
    · exact absurd t Bool.false_ne_true

/-! ### Half-spaces -/

theorem capped_spec {c u w : P3 → Surd} {cr ur wr : V3 ℝ → ℝ} (hc : Coord c cr) (hu : Coord u ur) (hw : Coord w wr)
    (hdot : ∀ n x : V3 ℝ, ur n = 0 → wr n = 0 → n.dot x = cr n * cr x) {rows : List (P3 × Surd)} {h : Surd} (hh : h.Fit) {x : V3 ℝ}
    (hf : ∀ r ∈ rows, RowHolds x r) (t : capped c u w h rows = true) : cr x ≤ h.val := by
  have H := eliminate_holds hu hf
  have zu := eliminate_self hu fun r hr => ⟨(hf r hr).1, (hf r hr).2.1⟩
  -- A row with no term along `u` and `w` reads the coordinate alone.
  have low : ∀ r : P3 × Surd, RowHolds x r → ur r.1.real = 0 → wr r.1.real = 0 →
      (decide ((c r.1).sign > 0) && decide ((h * c r.1 - r.2).sign ≥ 0)) = true → cr x ≤ h.val := by
    rintro r ⟨f1, f2, k⟩ z1 z2 q
    simp only [Bool.and_eq_true, decide_eq_true_eq] at q
    have fc := hc.fit _ f1
    have p := (Surd.sign_pos_iff fc).1 q.1
    have i := (is_alike.sub (is_alike.mul (⟨hh, rfl⟩ : Is h h.val) (⟨fc, rfl⟩ : Is (c r.1) (c r.1).val)) (⟨f2, rfl⟩ : Is r.2 r.2.val)).sign_nonneg.1 q.2
    rw [hdot _ _ z1 z2, ← hc.val] at k
    exact le_of_mul_le_mul_left (by linarith) p
  simp only [capped, Bool.or_eq_true] at t
  rcases t with t | t
  · obtain ⟨r, hr, t⟩ := List.any_eq_true.1 t
    rw [Bool.and_eq_true] at t
    exact low r (H r hr) (zu r hr) (by rw [← hw.val]; exact (Surd.isZero_spec (hw.fit _ (H r hr).1)).1 t.1) t.2
  · have pick : ∀ {g : Surd × Surd × P3 × Surd → Surd × Surd × P3 × Surd → Surd × Surd × P3 × Surd}, (∀ x y, g x y = y ∨ g x y = x) →
        ∀ {f : P3 × Surd → Surd × Surd × P3 × Surd} {l : List (P3 × Surd)} {r : P3 × Surd}, (∀ r, (f r).2.2 = r) →
          (match l.map f with | [] => none | x :: rest => some (rest.foldl g x).2.2) = some r → r ∈ l := by
      intro g hg f l r hf e
      split at e
      · cases e
      · rename_i a rest q
        have m : ∀ y ∈ a :: rest, y.2.2 ∈ l := fun y hy => by
          rw [← q] at hy
          obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
          rwa [hf]
        rw [← Option.some.inj e]
        exact m _ (List.foldlRecOn (motive := fun x => x ∈ a :: rest) _ _ (List.mem_cons_self ..) fun x hx y hy => by
          rcases hg x y with e | e <;> rw [e]
          · exact List.mem_cons_of_mem _ hy
          · exact hx)
    split at t
    · rename_i a b ha hb
      have ma := (List.mem_filter.1 (pick (fun x y => by split_ifs <;> simp) (fun _ => rfl) ha)).1
      have mb := (List.mem_filter.1 (pick (fun x y => by split_ifs <;> simp) (fun _ => rfl) hb)).1
      have sub : ∀ r ∈ [a, b], RowHolds x r ∧ ur r.1.real = 0 := by
        intro r hr
        rcases List.mem_cons.1 hr with rfl | hr
        · exact ⟨H _ ma, zu _ ma⟩
        · rw [List.mem_singleton.1 hr]; exact ⟨H _ mb, zu _ mb⟩
      obtain ⟨r, hr, t⟩ := List.any_eq_true.1 t
      exact low r (eliminate_holds hw (fun r hr => (sub r hr).1) r hr)
        (eliminate_keeps hw hu (fun r hr => ⟨(sub r hr).1.1, (sub r hr).1.2.1, (sub r hr).2⟩) r hr)
        (eliminate_self hw (fun r hr => ⟨(sub r hr).1.1, (sub r hr).1.2.1⟩) r hr) t
    · exact absurd t Bool.false_ne_true

/-! ### Turned conics -/

/-- In the coordinates `g ρ + k η` and `g η - k ρ` a row says the same, times `g² + k²`. -/
theorem row_turned {n : P3} {d g k : Surd} (hn : n.Fit) (hd : d.Fit) (hg : g.Fit) (hk : k.Fit) {ρ η : ℝ} (h : n.x.val * ρ + n.y.val * η ≤ d.val) :
    RowHolds ⟨g.val * ρ + k.val * η, g.val * η - k.val * ρ, 0⟩ (vec (n.x * g + n.y * k) (n.y * g - n.x * k) 0, d * (g * g + k * k)) := by
  have ix : Is n.x _ := ⟨hn.1, rfl⟩
  have iy : Is n.y _ := ⟨hn.2.1, rfl⟩
  have ig : Is g _ := ⟨hg, rfl⟩
  have ik : Is k _ := ⟨hk, rfl⟩
  have i1 := is_alike.add (is_alike.mul ix ig) (is_alike.mul iy ik)
  have i2 := is_alike.sub (is_alike.mul iy ig) (is_alike.mul ix ik)
  have i3 := is_alike.mul (⟨hd, rfl⟩ : Is d _) (is_alike.add (is_alike.mul ig ig) (is_alike.mul ik ik))
  refine row_holds i1.1 i2.1 i3.1 ?_
  rw [i1.2, i2.2, i3.2]
  have := mul_le_mul_of_nonneg_right h (add_nonneg (mul_self_nonneg g.val) (mul_self_nonneg k.val))
  linarith

theorem branchUnder_spec {sides : List (Surf × Bool)} (hf : ∀ s ∈ sides, s.1.Fit) {e : P3} (he : e.Fit) {h : Surd} (hh : h.Fit) {c a : P3} {q : Conic}
    (fc : c.Fit) (fa : a.Fit) (fq : q.Fit) {x : V3 ℝ} (hx : ∀ s ∈ sides, x ∈ kept s.1 s.2)
    (hq : 0 < a.real.dot a.real → q.form (off a.real (x - c.real)) (up a.real (x - c.real)) 1 ≤ 0) (t : branchUnder sides e h c a q = true) :
    e.real.dot x ≤ h.val := by
  have iaa := is_alike.dot (is_real fa) (is_real fa)
  have ik := is_alike.dot (is_real he) (is_real fa)
  have ie := is_alike.dot (is_real he) (is_real he)
  have it := is_alike.sub (⟨hh, rfl⟩ : Is h _) (is_alike.dot (is_real he) (is_real fc))
  dsimp only [branchUnder] at t
  rw [Bool.and_eq_true, decide_eq_true_eq] at t
  obtain ⟨t0, t⟩ := t
  have a0 := (Is.sign_pos iaa).1 t0
  have rows := aboutAxis_spec hf fc fa a0 hx
  have hq := hq a0
  set y := x - c.real with hy
  set ρ := off a.real y with hρ
  set η := up a.real y with hη
  have ρ0 : 0 ≤ ρ := Real.sqrt_nonneg _
  split at t
  · exact absurd t Bool.false_ne_true
  rename_i g hg
  have ir := is_alike.sub ie (Is.div (is_alike.mul ik ik) iaa)
  obtain ⟨fg, vg, r0⟩ := Surd.sqrt_spec ir.1 hg
  rw [ir.2] at vg r0
  have g0 : 0 ≤ g.val := vg ▸ Real.sqrt_nonneg _
  -- The point reaches along `e` at most as far as that.
  have far : e.real.dot y ≤ g.val * ρ + (e.dot a).val * η := by
    have k := reach a.real e.real y
    have g2 : g.val ^ 2 = e.real.dot e.real - e.real.dot a.real * e.real.dot a.real / a.real.dot a.real := by rw [vg]; exact Real.sq_sqrt r0
    have h2 : ρ ^ 2 = y.dot y - a.real.dot y * a.real.dot y / a.real.dot a.real := off_sq a0 y
    have k' : (e.real.dot y - (e.dot a).val * η) ^ 2 ≤ (g.val * ρ) ^ 2 := by
      refine le_of_mul_le_mul_left ?_ (mul_pos a0 a0)
      have l : a.real.dot a.real * a.real.dot a.real * (e.real.dot y - (e.dot a).val * η) ^ 2 =
          (a.real.dot a.real * e.real.dot y - e.real.dot a.real * a.real.dot y) ^ 2 := by
        rw [ik.2, hη, up]; field_simp
      have r : a.real.dot a.real * a.real.dot a.real * (g.val * ρ) ^ 2 =
          (a.real.dot a.real * e.real.dot e.real - e.real.dot a.real ^ 2) * (a.real.dot a.real * y.dot y - a.real.dot y ^ 2) := by
        rw [mul_pow, g2, h2]; field_simp
      rw [l, r]; exact k
    have := abs_le_of_sq_le_sq' k' (mul_nonneg g0 ρ0) |>.2
    linarith
  suffices g.val * ρ + (e.dot a).val * η ≤ (h - e.dot c).val by
    rw [it.2] at this
    have e' : e.real.dot y = e.real.dot x - e.real.dot c.real := by rw [hy]; coord_simp; ring
    linarith
  obtain ⟨r, hr, t⟩ := List.any_eq_true.1 t
  obtain ⟨h1, h2, -⟩ := rows r hr
  rw [Bool.and_eq_true, Bool.or_eq_true] at t
  have fo := fit_middle fq h1 h2
  have on := oneBranch_spec fq fo rows hq t.1
  rcases t.2 with t | t
  · exact besideBranch_spec fq fo on ⟨fg, ik.1, Surd.fit_ofRat 0⟩ it.1 t
  · refine capped_spec coord_x coord_z coord_y (fun n x h1 h2 => ?_) it.1 (x := ⟨g.val * ρ + (e.dot a).val * η, g.val * η - (e.dot a).val * ρ, 0⟩) (fun l hl => ?_) t
    · simp only [V3.dot]; rw [h1, h2]; ring
    · obtain ⟨⟨n, d⟩, hl', rfl⟩ := List.mem_map.1 hl
      rcases List.mem_append.1 hl' with hl | hl
      · obtain ⟨f1, f2, k⟩ := rows _ hl
        refine row_turned f1 f2 fg ik.1 ?_
        simpa [V3.dot, V3.real] using k
      · obtain ⟨hl, b⟩ := List.mem_filter.1 hl
        obtain ⟨r', hr', hl⟩ := List.mem_flatMap.1 hl
        obtain ⟨h1', h2', -⟩ := rows r' hr'
        obtain ⟨f1, f2⟩ := fit_tangents fq h1' h2' _ hl
        exact row_turned f1 f2 fg ik.1 (besideBranch_spec fq fo on f1 f2 b)

/-- The outside of a conic is the inside of the same with its signs turned. -/
theorem form_neg {q : Conic} (hq : q.Fit) : (⟨-q.xx, -q.xy, -q.yy, -q.x, -q.y, -q.o⟩ : Conic).Fit ∧
    ∀ ρ η : ℝ, (⟨-q.xx, -q.xy, -q.yy, -q.x, -q.y, -q.o⟩ : Conic).form ρ η 1 = -q.form ρ η 1 := by
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := hq
  refine ⟨⟨(Surd.neg_fit f1).1, (Surd.neg_fit f2).1, (Surd.neg_fit f3).1, (Surd.neg_fit f4).1, (Surd.neg_fit f5).1, (Surd.neg_fit f6).1⟩, fun ρ η => ?_⟩
  simp only [Conic.form, formAt, Surd.val_neg]
  ring

theorem turnedUnder_spec {sides : List (Surf × Bool)} (hf : ∀ s ∈ sides, s.1.Fit) {e : P3} (he : e.Fit) {h : Surd} (hh : h.Fit)
    (t : turnedUnder sides e h = true) {x : V3 ℝ} (hx : ∀ s ∈ sides, x ∈ kept s.1 s.2) : e.real.dot x ≤ h.val := by
  obtain ⟨⟨s, flip⟩, hs, t⟩ := List.any_eq_true.1 t
  have fs := hf _ hs
  have ms := hx _ hs
  have both : ∀ {c a : P3} {q : Conic}, c.Fit → a.Fit → q.Fit →
      (0 < a.real.dot a.real → if flip then 0 < q.form (off a.real (x - c.real)) (up a.real (x - c.real)) 1
        else q.form (off a.real (x - c.real)) (up a.real (x - c.real)) 1 ≤ 0) →
      branchUnder sides e h c a (if flip then ⟨-q.xx, -q.xy, -q.yy, -q.x, -q.y, -q.o⟩ else q) = true → e.real.dot x ≤ h.val := fun {c a q} fc fa fq hq t => by
    cases flip
    · exact branchUnder_spec hf he hh fc fa fq hx hq t
    · obtain ⟨f, k⟩ := form_neg fq
      exact branchUnder_spec hf he hh fc fa f hx (fun a0 => by rw [k]; exact (neg_neg_of_pos (hq a0)).le) t
  have one : (1 : Surd).Fit := Surd.fit_ofRat 1
  have zero : (0 : Surd).Fit := Surd.fit_ofRat 0
  cases s
  case quad c a p q s =>
    obtain ⟨fc, fa, fp, fq, fs⟩ := fs
    refine both fc fa ⟨one, zero, (Surd.neg_fit fs).1, zero, (Surd.neg_fit fq).1, (Surd.neg_fit fp).1⟩ (fun a0 => ?_) t
    have e' : (⟨1, 0, -s, 0, -q, -p⟩ : Conic).form (off a.real (x - c.real)) (up a.real (x - c.real)) 1 = (Surf.quad c a p q s).poly x := by
      have := off_sq a0 (x - c.real)
      rw [poly_quad fa]
      simp only [Conic.form, formAt, Surd.val_neg, Surd.val_one, show (0 : Surd).val = 0 from Surd.val_nil]
      rw [up]
      have a1 := a0.ne'
      field_simp at this ⊢
      linear_combination a.real.dot a.real * this
    rw [e']
    exact kept_poly (fun _ => rfl) ms
  case spun c a q =>
    obtain ⟨fc, fa, fq⟩ := fs
    refine both fc fa fq (fun a0 => ?_) t
    have k := spun_spec fa q x (c := c)
    have h1 : (V3.aside a (x - c.real)).2 = up a.real (x - c.real) := by
      simp only [V3.aside, val_inv (fit_dot fa fa), real_dot fa fa, up]; ring
    have h2 : (V3.aside a (x - c.real)).1 = off a.real (x - c.real) := by
      simp only [V3.aside, val_inv (fit_dot fa fa), real_dot fa fa, off]
      congr 1; field_simp
    have e' : q.form (off a.real (x - c.real)) (up a.real (x - c.real)) 1 =
        q.xx.val * (off a.real (x - c.real) * off a.real (x - c.real)) + q.xy.val * (off a.real (x - c.real) * up a.real (x - c.real)) +
          q.yy.val * (up a.real (x - c.real) * up a.real (x - c.real)) + q.x.val * off a.real (x - c.real) + q.y.val * up a.real (x - c.real) + q.o.val := by
      simp only [Conic.form, formAt]; ring
    rw [show V3.aside a (x - c.real) = (off a.real (x - c.real), up a.real (x - c.real)) from Prod.ext h2 h1] at k
    dsimp only at k
    rw [← e'] at k
    cases flip
    · have ms : (Surf.spun c a q).sideAt x ≤ 0 := by simpa [kept] using ms
      rw [k, sign_nonpos_iff] at ms
      exact ms
    · have ms : ¬ (Surf.spun c a q).sideAt x ≤ 0 := by simpa [kept] using ms
      rw [k, sign_nonpos_iff] at ms
      exact not_le.1 ms
  all_goals exact absurd t Bool.false_ne_true

/-! ### Faces of a box -/

/-- What `Box.faces` gives with a face: a unit vector out of it, the coordinate `cr` along that, which `c` reads, and the two others. -/
structure Face (e : P3) (c u w : P3 → Surd) (cr : V3 ℝ → ℝ) : Prop where
  fit : e.Fit
  unit : e.real.dot e.real = 1
  along : ∀ x, e.real.dot x = cr x
  coord : Coord c cr
  other : ∃ ur wr, Coord u ur ∧ Coord w wr ∧ ∀ n x : V3 ℝ, ur n = 0 → wr n = 0 → n.dot x = cr n * cr x

theorem Coord.neg {c : P3 → Surd} {cr : V3 ℝ → ℝ} (h : Coord c cr) : Coord (fun n => -c n) fun v => -cr v :=
  ⟨fun n f => (Surd.neg_fit (h.fit n f)).1, fun n => by rw [Surd.val_neg, h.val], fun a b => by rw [h.add]; ring, fun k a => by rw [h.smul]; ring⟩

theorem keptUnder_spec {sides : List (Surf × Bool)} (hf : ∀ s ∈ sides, s.1.Fit) (hp : ∀ s ∈ sides, s.1.Proper) {e : P3}
    {c u w : P3 → Surd} {cr : V3 ℝ → ℝ} (F : Face e c u w cr) {h : ℚ} (t : keptUnder sides e c u w h = true) {x : V3 ℝ}
    (hx : ∀ s ∈ sides, x ∈ kept s.1 s.2) : cr x ≤ h := by
  obtain ⟨ur, wr, hu, hw, hdot⟩ := F.other
  have rows := halvesOf_kept hf (S := {x}) (fun s hs => singleton_subset_iff.2 (hx s hs)) x rfl
  have hh := Surd.fit_ofRat h
  rw [← Surd.val_ofRat h]
  simp only [keptUnder, ended_eq hp, Bool.or_eq_true] at t
  -- One surface, in any direction.
  have one : ∀ {e' : P3} {h' : Surd}, e'.Fit → h'.Fit → (sides.any fun (s, flip) => !flip && underBy (halvesOf sides) e' h' s) = true →
      e'.real.dot x ≤ h'.val := fun fe fh t => by
    obtain ⟨⟨s, flip⟩, hs, t⟩ := List.any_eq_true.1 t
    cases flip with
    | true => exact absurd t Bool.false_ne_true
    | false => exact underBy_spec hf hp fe fh hs t hx
  rcases t with (((t | t) | t) | t) | t
  · obtain ⟨r, hr, t⟩ := List.any_eq_true.1 t
    obtain ⟨f1, f2, k⟩ := rows r hr
    simp only [Bool.and_eq_true, decide_eq_true_eq] at t
    obtain ⟨⟨⟨z1, z2⟩, p⟩, q⟩ := t
    have fc := F.coord.fit _ f1
    have p := (Surd.sign_pos_iff fc).1 p
    have i := (is_alike.sub (is_alike.mul (⟨hh, rfl⟩ : Is (Surd.ofRat h) _) (⟨fc, rfl⟩ : Is (c r.1) (c r.1).val)) (⟨f2, rfl⟩ : Is r.2 r.2.val)).sign_nonneg.1 q
    rw [hdot _ _ (by rw [← hu.val]; exact (Surd.isZero_spec (hu.fit _ f1)).1 z1) (by rw [← hw.val]; exact (Surd.isZero_spec (hw.fit _ f1)).1 z2),
      ← F.coord.val] at k
    exact le_of_mul_le_mul_left (by linarith) p
  · rw [← F.along]
    exact one F.fit hh t
  · obtain ⟨⟨n, d⟩, hr, t⟩ := List.any_eq_true.1 t
    obtain ⟨fn, fd, k⟩ := rows _ hr
    obtain ⟨K, -, t⟩ := List.any_eq_true.1 t
    simp only [Bool.and_eq_true] at t
    have ik : Is K K.val := ⟨Surd.fits_iff.1 t.1.1, rfl⟩
    have k0 := (Surd.sign_pos_iff ik.1).1 (of_decide_eq_true t.1.2)
    have fk := (Surd.neg_fit ik.1).1
    have im := is_alike.sub (⟨hh, rfl⟩ : Is (Surd.ofRat h) _) (is_alike.mul ik (⟨fd, rfl⟩ : Is d d.val))
    have := one (fit_add3 F.fit (fit_smul fk fn)) im.1 t.2
    rw [im.2, real_add _ _, real_smul fk fn, Surd.val_neg] at this
    have e2 : (e.real + n.real.smul (-K.val)).dot x = e.real.dot x - K.val * n.real.dot x := by simp only [V3.dot, V3.smul, add_x, add_y, add_z]; ring
    rw [e2] at this
    have := mul_le_mul_of_nonneg_left k k0.le
    rw [← F.along]
    linarith
  · exact capped_spec F.coord hu hw hdot hh rows t
  · rw [← F.along]
    exact turnedUnder_spec hf F.fit hh t hx

/-- The point `x` lies in the box `b`. -/
def _root_.LeanKernel.Box.Has (b : Box) (x : V3 ℝ) : Prop := b.ivs.Rel Iv.Holds x

/-- A point that is under each of the six numbers `f` gives lies in the box `Box.faces f`. -/
theorem faces_spec {b' : Box} {f : P3 → (P3 → Surd) → (P3 → Surd) → (P3 → Surd) → (Box → Rat) → Option Rat} (h : Box.faces f = some b') {x : V3 ℝ}
    (H : ∀ {e c u w cr out h}, Face e c u w cr → (∀ a : Box, a.Has x → cr x ≤ out a) → f e c u w out = some h → cr x ≤ (h : ℚ)) : b'.Has x := by
  simp only [Box.faces, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨a1, h1, a2, h2, a3, h3, a4, h4, a5, h5, a6, h6, rfl⟩ := h
  have f0 : (0 : Surd).Fit := Surd.fit_ofRat 0
  have f1 : (1 : Surd).Fit := Surd.fit_ofRat 1
  have fn : (-1 : Surd).Fit := (Surd.neg_fit f1).1
  have r1 : (1 : Surd).val = 1 := Surd.val_one
  have r0 : (0 : Surd).val = 0 := Surd.val_nil
  have rn : (-1 : Surd).val = -1 := by rw [Surd.val_neg, r1]
  have k1 := H ⟨⟨fn, f0, f0⟩, by simp only [V3.dot, V3.real, rn, r0]; norm_num, fun x => by simp only [V3.dot, V3.real, rn, r0]; ring, coord_x.neg,
    _, _, coord_y, coord_z, fun n x u w => by simp only [V3.dot]; rw [u, w]; ring⟩ (fun a h => by have := h.1.1; push_cast; exact neg_le_neg this) h1
  have k2 := H ⟨⟨f0, fn, f0⟩, by simp only [V3.dot, V3.real, rn, r0]; norm_num, fun x => by simp only [V3.dot, V3.real, rn, r0]; ring, coord_y.neg,
    _, _, coord_z, coord_x, fun n x u w => by simp only [V3.dot]; rw [u, w]; ring⟩ (fun a h => by have := h.2.1.1; push_cast; exact neg_le_neg this) h2
  have k3 := H ⟨⟨f0, f0, fn⟩, by simp only [V3.dot, V3.real, rn, r0]; norm_num, fun x => by simp only [V3.dot, V3.real, rn, r0]; ring, coord_z.neg,
    _, _, coord_x, coord_y, fun n x u w => by simp only [V3.dot]; rw [u, w]; ring⟩ (fun a h => by have := h.2.2.1; push_cast; exact neg_le_neg this) h3
  have k4 := H ⟨⟨f1, f0, f0⟩, by simp only [V3.dot, V3.real, r1, r0]; norm_num, fun x => by simp only [V3.dot, V3.real, r1, r0]; ring, coord_x,
    _, _, coord_y, coord_z, fun n x u w => by simp only [V3.dot]; rw [u, w]; ring⟩ (fun a h => h.1.2) h4
  have k5 := H ⟨⟨f0, f1, f0⟩, by simp only [V3.dot, V3.real, r1, r0]; norm_num, fun x => by simp only [V3.dot, V3.real, r1, r0]; ring, coord_y,
    _, _, coord_z, coord_x, fun n x u w => by simp only [V3.dot]; rw [u, w]; ring⟩ (fun a h => h.2.1.2) h5
  have k6 := H ⟨⟨f0, f0, f1⟩, by simp only [V3.dot, V3.real, r1, r0]; norm_num, fun x => by simp only [V3.dot, V3.real, r1, r0]; ring, coord_z,
    _, _, coord_x, coord_y, fun n x u w => by simp only [V3.dot]; rw [u, w]; ring⟩ (fun a h => h.2.2.2) h6
  have m : ∀ {q : ℚ} {y : ℝ}, -y ≤ q → ((-q : ℚ) : ℝ) ≤ y := fun h => by push_cast; linarith
  exact ⟨⟨m k1, k4⟩, ⟨m k2, k5⟩, ⟨m k3, k6⟩⟩

theorem kept_of_body {sides : List (Surf × Bool)} {box : Option Box} {p : R3} (hp : p ∈ (prim sides box).body) :
    ∀ s ∈ sides, V3.at_ p ∈ kept s.1 s.2 := by
  rintro ⟨s, flip⟩ hs
  have := hp _ hs
  cases flip <;> simpa [kept] using this

/-- A part that passes the test of a box lies in it. -/
theorem boxed_of_inBox {sides : List (Surf × Bool)} (hf : ∀ s ∈ sides, s.1.Fit) (hp : ∀ s ∈ sides, s.1.Proper) {b : Box}
    (h : inBox sides b = true) : (prim sides (some b)).Boxed := by
  rintro _ ⟨⟩ p q
  obtain ⟨b', e⟩ := Option.isSome_iff_exists.1 h
  have : b' = b := by
    simp only [Box.faces, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Option.ite_none_right_eq_some] at e
    obtain ⟨a1, ⟨-, h1⟩, a2, ⟨-, h2⟩, a3, ⟨-, h3⟩, a4, ⟨-, h4⟩, a5, ⟨-, h5⟩, a6, ⟨-, h6⟩, rfl⟩ := e
    rw [← h1, ← h2, ← h3, ← h4, ← h5, ← h6]
    simp only [neg_neg]
  subst this
  refine faces_spec e fun F _ k => ?_
  rw [Option.ite_none_right_eq_some] at k
  obtain ⟨t, k⟩ := k
  rw [← Option.some.inj k]
  exact keptUnder_spec hf hp F t (kept_of_body q)

theorem ownBox_spec {sides : List (Surf × Bool)} (hf : ∀ s ∈ sides, s.1.Fit) (hp : ∀ s ∈ sides, s.1.Proper) {about : Option Box} {b b' : Box}
    (h : ownBox about sides b = some b') {p : R3} (hq : p ∈ (prim sides none).body) (ha : ∀ a ∈ about, a.Has (V3.at_ p)) : b'.Has (V3.at_ p) := by
  unfold ownBox at h
  dsimp only at h
  refine faces_spec h fun F out k => ?_
  rcases (Option.orElse_eq_some _ _ _).1 k with k | ⟨-, k⟩
  · exact keptUnder_spec hf hp F (List.find?_some k) (kept_of_body hq)
  · obtain ⟨a, m, rfl⟩ := Option.map_eq_some_iff.1 k
    exact out a (ha a m)

/-! ### Recipes -/

/-- The points of a recipe with each part cut to its box, as reals in coordinates. -/
def cut : Solid → Set R3
  | .prim sides box => {p | p ∈ (Solid.prim sides none).body ∧ ∀ b ∈ box, b.Has (V3.at_ p)}
  | .union a b => a.cut ∪ b.cut
  | .inter a b => a.cut ∩ b.cut
  | .diff a b => a.cut \ b.cut
  | .refused _ => ∅
  | .note _ s => s.cut

/-- The box that is read for a recipe holds it, with each part cut to its box. -/
theorem extent_cut : ∀ {s : Solid}, ∀ x ∈ s.extent, ∀ p ∈ s.cut, x.Has (V3.at_ p)
  | .prim _ _, x, m, _, q => q.2 x m
  | .union a b, x, m, p, q => by
    simp only [extent, Option.mem_def, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at m
    obtain ⟨y, e, z, f, rfl⟩ := m
    exact join_spec (q.imp (fun q => extent_cut y e p q) fun q => extent_cut z f p q)
  | .inter a b, x, m, p, q => by
    rcases (Option.orElse_eq_some _ _ _).1 m with e | ⟨_, e⟩
    · exact extent_cut x e p q.1
    · exact extent_cut x e p q.2
  | .diff a b, x, m, p, q => extent_cut (s := a) x m p q.1
  | .refused _, _, m, _, _ => by simp [extent] at m
  | .note _ s, x, m, p, q => extent_cut (s := s) x m p q

theorem cut_ownedIn : ∀ {s : Solid}, s.Fit → s.Proper → ∀ {about : Option Box} {p : R3}, (∀ a ∈ about, a.Has (V3.at_ p)) →
    (p ∈ (s.ownedIn about).cut ↔ p ∈ s.body)
  | .prim sides box, hf, hp, about, p, ha => by
    have e : ∀ x, (Solid.prim sides x).body = (Solid.prim sides none).body := fun _ => rfl
    rw [e]
    refine ⟨fun q => q.1, fun q => ⟨q, fun b' m => ?_⟩⟩
    obtain ⟨b, -, m⟩ := Option.bind_eq_some_iff.1 m
    exact ownBox_spec hf (fun s hs => hp _ (List.mem_map_of_mem hs)) m q ha
  | .union a b, hf, hp, about, p, ha =>
    or_congr (cut_ownedIn hf.1 (fun f m => hp f (List.mem_append_left _ m)) ha) (cut_ownedIn hf.2 (fun f m => hp f (List.mem_append_right _ m)) ha)
  | .inter a b, hf, hp, about, p, ha => by
    have pa : a.Proper := fun f m => hp f (List.mem_append_left _ m)
    have pb : b.Proper := fun f m => hp f (List.mem_append_right _ m)
    simp only [ownedIn]
    split_ifs
    · have ib := cut_ownedIn hf.2 pb ha
      refine ⟨fun q => ?_, fun q => ?_⟩
      · exact ⟨(cut_ownedIn hf.1 pa (or_has ha q.2)).1 q.1, ib.1 q.2⟩
      · have qb := ib.2 q.2
        exact ⟨(cut_ownedIn hf.1 pa (or_has ha qb)).2 q.1, qb⟩
    · have ia := cut_ownedIn hf.1 pa ha
      refine ⟨fun q => ?_, fun q => ?_⟩
      · exact ⟨ia.1 q.1, (cut_ownedIn hf.2 pb (or_has ha q.1)).1 q.2⟩
      · have qa := ia.2 q.1
        exact ⟨qa, (cut_ownedIn hf.2 pb (or_has ha qa)).2 q.2⟩
  | .diff a b, hf, hp, about, p, ha => by
    have pa : a.Proper := fun f m => hp f (List.mem_append_left _ m)
    have pb : b.Proper := fun f m => hp f (List.mem_append_right _ m)
    have ia := cut_ownedIn hf.1 pa ha
    refine ⟨fun q => ⟨ia.1 q.1, fun k => q.2 ((cut_ownedIn hf.2 pb (or_has ha q.1)).2 k)⟩, fun q => ?_⟩
    have qa := ia.2 q.1
    exact ⟨qa, fun k => q.2 ((cut_ownedIn hf.2 pb (or_has ha qa)).1 k)⟩
  | .refused _, _, _, _, _, _ => Iff.rfl
  | .note _ s, hf, hp, _, _, ha => cut_ownedIn (s := s) hf hp ha
where
  /-- A point of `t` that lies in the box around it lies in that of `t`, where it has one. -/
  or_has {t : Solid} {about : Option Box} {p : R3} (ha : ∀ a ∈ about, a.Has (V3.at_ p)) (q : p ∈ t.cut) :
      ∀ a ∈ t.extent.or about, a.Has (V3.at_ p) := fun a m => by
    rcases Option.or_eq_some_iff.1 m with m | ⟨-, m⟩
    · exact extent_cut a m p q
    · exact ha a m

/-- Cutting each part to the box that the kernel builds the boundary with changes no point of the recipe. -/
theorem cut_owned {s : Solid} (hf : s.Fit) (hp : s.Proper) : s.owned.cut = s.body :=
  Set.ext fun _ => cut_ownedIn hf hp (about := none) (by simp)

/-- Cutting each part to its box changes no point of a recipe that is inside its boxes. -/
theorem cut_of_boxed : ∀ {s : Solid}, s.Boxed → s.cut = s.body
  | .prim _ _, h => Set.ext fun _ => ⟨fun q => q.1, fun q => ⟨q, fun b m => h b m q⟩⟩
  | .union _ _, h => by simp only [cut, body, cut_of_boxed h.1, cut_of_boxed h.2]
  | .inter _ _, h => by simp only [cut, body, cut_of_boxed h.1, cut_of_boxed h.2]
  | .diff _ _, h => by simp only [cut, body, cut_of_boxed h.1, cut_of_boxed h.2]
  | .refused _, _ => rfl
  | .note _ s, h => cut_of_boxed (s := s) h

/-- The kernel gives no part a box that had none. -/
theorem length_boxes_ownedIn : ∀ (s : Solid) (about : Option Box), (s.ownedIn about).boxes.length ≤ s.boxes.length
  | .prim sides box, about => by
    cases box with
    | none => simp [ownedIn, boxes]
    | some b => simp [ownedIn, boxes]
  | .union a b, _ => by
    simp only [ownedIn, boxes, List.length_append]
    exact Nat.add_le_add (length_boxes_ownedIn a _) (length_boxes_ownedIn b _)
  | .inter a b, _ => by
    simp only [ownedIn]
    split_ifs <;> simp only [boxes, List.length_append] <;>
      exact Nat.add_le_add (length_boxes_ownedIn a _) (length_boxes_ownedIn b _)
  | .diff a b, _ => by
    simp only [ownedIn, boxes, List.length_append]
    exact Nat.add_le_add (length_boxes_ownedIn a _) (length_boxes_ownedIn b _)
  | .refused _, _ => le_rfl
  | .note _ s, _ => length_boxes_ownedIn s _

/-- A recipe that keeps all its boxes is unchanged. -/
theorem ownedIn_eq : ∀ {s : Solid} {about : Option Box}, (s.ownedIn about).boxes = s.boxes → s.ownedIn about = s
  | .prim sides box, about, h => by
    have : box.bind (ownBox about sides) = box := by
      have h : (box.bind (ownBox about sides)).toList = box.toList := h
      generalize box.bind (ownBox about sides) = x at h
      cases x <;> cases box <;> simp_all
    simp only [ownedIn, this]
  | .union a b, _, h => by
    obtain ⟨ha, hb⟩ := both h
    simp only [ownedIn, ownedIn_eq ha, ownedIn_eq hb]
  | .inter a b, _, h => by
    simp only [ownedIn] at h ⊢
    split_ifs at h ⊢
    · obtain ⟨ha, hb⟩ := both h
      rw [ownedIn_eq ha, ownedIn_eq hb]
    · obtain ⟨ha, hb⟩ := both h
      rw [ownedIn_eq hb, ownedIn_eq ha]
  | .diff a b, _, h => by
    obtain ⟨ha, hb⟩ := both h
    simp only [ownedIn]
    rw [ownedIn_eq hb, ownedIn_eq ha]
  | .refused _, _, _ => rfl
  | .note n s, _, h => congrArg (Solid.note n) (ownedIn_eq (s := s) h)
where
  both {a b : Solid} {x y : Option Box} (h : (a.ownedIn x).boxes ++ (b.ownedIn y).boxes = a.boxes ++ b.boxes) :
      (a.ownedIn x).boxes = a.boxes ∧ (b.ownedIn y).boxes = b.boxes := by
    have e := congrArg List.length h
    rw [List.length_append, List.length_append] at e
    have := length_boxes_ownedIn a x
    have := length_boxes_ownedIn b y
    exact List.append_inj h (by omega)

/-- A boundary that the kernel marks better than `approximate` is built from a recipe of which cutting each part to its box
changes no point. -/
theorem _root_.LeanKernel.Brep.makeScaled_cut {s : Solid} (hf : s.Fit) (hp : s.Proper) {b : Brep} (h : Brep.makeScaled s = .ok b)
    (hb : b.exactness ≠ .approximate) : ∃ t : Solid, Brep.makeSized t = .ok b ∧ t.cut = s.body := by
  refine ⟨s.owned, ?_, cut_owned hf hp⟩
  unfold Brep.makeScaled at h
  dsimp only at h
  split at h
  · rename_i e
    rwa [show s.owned = s from ownedIn_eq e]
  · split at h
    · rename_i c hc
      obtain rfl := Except.ok.inj h
      split at hc
      · exact hc
      · cases hc
    · cases k : Brep.makeSized s with
      | error _ => rw [k] at h; cases h
      | ok c =>
        rw [k] at h
        obtain rfl := Except.ok.inj h
        exact absurd (by dsimp only; cases c.exactness <;> rfl) hb

end Solid
end LeanKernel
