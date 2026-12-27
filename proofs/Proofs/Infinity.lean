import Proofs.Bounded
import Proofs.Kinds
import Proofs.WellFormed

/-!
# Directions at infinity

A part of a recipe is bounded where its sides leave no direction together for points that go farther and farther out
(`Solid.closedAtInfinity`). In this file we prove it.

A set of points that is not bounded has a sequence of points whose distances grow past every bound and whose directions
have a limit, as the unit sphere is compact. That limit is not zero. A side of a part is given by polynomials, and divided
by a power of the distance, with the points divided by the distance, each has a limit in which only the terms of the highest degree
are left. That gives what `Solid.Ways.of` says of the limit.

## Main definitions

* `LeanKernel.Solid.Limit`: the limits of the directions of points of a set that go farther and farther out.
* `LeanKernel.Solid.Ways.Holds`: what a list of directions says of one.

## Main statements

* `LeanKernel.Solid.exists_limit`: a set that is not bounded has such a limit that is not zero.
* `LeanKernel.Solid.Nappe.misses_spec`: a cone and half-spaces that pass the test leave no direction but zero.
* `LeanKernel.Solid.Ways.of_spec`: each limit of a side of a proper surface is in one of the lists for the side.
* `LeanKernel.Solid.boundedBy_spec`: sides of proper surfaces that pass the test of an end bound a part.
* `LeanKernel.Spec.boundedPoints_holds`: a fit recipe of proper surfaces that lies in its boxes and passes the test of an
  end is bounded.

## Tags

bounded, recession cone, second-order cone, asymptotic direction
-/

open Set Filter Topology

namespace LeanKernel
namespace Solid

/-! ### Limits of directions -/

/-- `Limit S r`: the points of `S` have a sequence that goes farther and farther out, and `r` is the limit of its points, each
divided by a number that grows past every bound. The sequence `s` is the inverses of these numbers. -/
def Limit (S : Set (V3 ℝ)) (r : V3 ℝ) : Prop :=
  ∃ (p : ℕ → V3 ℝ) (s : ℕ → ℝ), (∀ n, p n ∈ S) ∧ (∀ n, 0 < s n) ∧ Tendsto s atTop (𝓝 0) ∧
    Tendsto (fun n => s n * (p n).x) atTop (𝓝 r.x) ∧ Tendsto (fun n => s n * (p n).y) atTop (𝓝 r.y) ∧
    Tendsto (fun n => s n * (p n).z) atTop (𝓝 r.z)

theorem Limit.mono {S T : Set (V3 ℝ)} (h : S ⊆ T) {r : V3 ℝ} : Limit S r → Limit T r
  | ⟨p, s, a, b⟩ => ⟨p, s, fun n => h (a n), b⟩

/-- A set of points of space that is not bounded has a limit of directions that is not zero. -/
theorem exists_limit {S : Set Space} (h : ¬ Bornology.IsBounded S) : ∃ r : V3 ℝ, r.dot r ≠ 0 ∧ Limit (coords '' S) r := by
  have far : ∀ n : ℕ, ∃ p ∈ S, (n : ℝ) + 1 < ‖p‖ := by
    intro n
    by_contra k
    push Not at k
    exact h (isBounded_iff_forall_norm_le.2 ⟨n + 1, k⟩)
  choose p hp hn using far
  have pos : ∀ n, 0 < ‖p n‖ := fun n => (by positivity : (0 : ℝ) < n + 1).trans (hn n)
  have unit : ∀ n, ‖p n‖⁻¹ • p n ∈ Metric.sphere (0 : Space) 1 := fun n => by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (pos n).ne']
  obtain ⟨a, ha, φ, hφ, lim⟩ := (isCompact_sphere (0 : Space) 1).tendsto_subseq unit
  have each : ∀ i, Tendsto (fun n => ‖p (φ n)‖⁻¹ * p (φ n) i) atTop (𝓝 (a i)) := fun i =>
    ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.tendsto a).comp lim
  refine ⟨coords a, ?_, fun n => coords (p (φ n)), fun n => ‖p (φ n)‖⁻¹, fun n => ⟨_, hp _, rfl⟩,
    fun n => inv_pos.2 (pos _), ?_, each 0, each 1, each 2⟩
  · have e : ‖a‖ ^ 2 = (coords a).dot (coords a) := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp only [Real.norm_eq_abs, sq_abs, coords, V3.dot]
      ring
    rw [← e, mem_sphere_zero_iff_norm.1 ha]
    norm_num
  · refine squeeze_zero (fun n => (inv_pos.2 (pos _)).le) (fun n => ?_) tendsto_one_div_add_atTop_nhds_zero_nat
    rw [← one_div]
    refine one_div_le_one_div_of_le (by positivity) (le_trans ?_ (hn (φ n)).le)
    have : (n : ℝ) ≤ φ n := by exact_mod_cast hφ.id_le n
    linarith

/-- A continuous function that is not above zero at the points of `S`, each multiplied by a number `s` above zero, with that number,
is not above zero at a limit of directions, with zero for the number. -/
theorem Limit.le {S : Set (V3 ℝ)} {r : V3 ℝ} (h : Limit S r) (G : V3 ℝ → ℝ → ℝ)
    (hG : Continuous fun v : ℝ × ℝ × ℝ × ℝ => G ⟨v.1, v.2.1, v.2.2.1⟩ v.2.2.2)
    (H : ∀ p ∈ S, ∀ s > 0, G (p.smul s) s ≤ 0) : G r 0 ≤ 0 := by
  obtain ⟨p, s, hp, hs, h0, hx, hy, hz⟩ := h
  have := (hG.tendsto (r.x, r.y, r.z, 0)).comp (hx.prodMk_nhds (hy.prodMk_nhds (hz.prodMk_nhds h0)))
  exact le_of_tendsto this (Eventually.of_forall fun n => H (p n) (hp n) (s n) (hs n))

/-! ### Cones against half-spaces -/

/-- The numbers of the cone `k` are fit, and `a` and `b` are above zero. -/
def Nappe.Fit (k : Nappe) : Prop := k.u.Fit ∧ k.w.Fit ∧ k.m.Fit ∧ (k.a.Fit ∧ 0 < k.a.val) ∧ k.b.Fit ∧ 0 < k.b.val

/-- The direction `r` is one of the cone `k`. -/
def Nappe.Holds (k : Nappe) (r : V3 ℝ) : Prop :=
  ∃ x y z : ℝ, 0 ≤ z ∧ (∀ n : V3 ℝ, n.dot r = x * n.dot k.u.real + y * n.dot k.w.real + z * n.dot k.m.real) ∧
    x ^ 2 / k.a.val + y ^ 2 / k.b.val ≤ z ^ 2

/-- The direction `r` is one of `w`. -/
def Ways.Holds (w : Ways) (r : V3 ℝ) : Prop :=
  (∀ n ∈ w.rows, n.Fit ∧ n.real.dot r ≤ 0) ∧ ∀ k ∈ w.cones, k.Fit ∧ k.Holds r

/-- A cone with no height is a point. -/
theorem Nappe.flat {x y a b : ℝ} (ha : 0 < a) (hb : 0 < b) (h : x ^ 2 / a + y ^ 2 / b ≤ 0 ^ 2) : x = 0 ∧ y = 0 := by
  have hx : 0 ≤ x ^ 2 / a := by positivity
  have hy : 0 ≤ y ^ 2 / b := by positivity
  constructor
  · have : x ^ 2 / a = 0 := by linarith
    simpa [ha.ne'] using this
  · have : y ^ 2 / b = 0 := by linarith
    simpa [hb.ne'] using this

theorem Nappe.above_spec {k : Nappe} (hk : k.Fit) {n : P3} (hn : n.Fit) (h : k.above n = true) {r : V3 ℝ} (hr : k.Holds r)
    (le : n.real.dot r ≤ 0) : r.dot r = 0 := by
  obtain ⟨hu, hw, hm, ⟨fa, ha⟩, fb, hb⟩ := hk
  obtain ⟨x, y, z, hz, e, q⟩ := hr
  have fx := fit_dot hn hu; have fy := fit_dot hn hw; have fz := fit_dot hn hm
  have M := fun {x y : Surd} (h : x.Fit) (k : y.Fit) => Surd.mul_fit h k
  simp only [Nappe.above, Bool.and_eq_true, decide_eq_true_eq, gt_iff_lt] at h
  obtain ⟨h1, h2⟩ := h
  rw [Surd.sign_pos_iff fz] at h1
  rw [Surd.sign_pos_iff (Surd.sub_fit (Surd.sub_fit (M fz fz).1 (M fa (M fx fx).1).1).1 (M fb (M fy fy).1).1).1] at h2
  simp only [Surd.val_sub, Surd.val_mul fz.real fz.real, Surd.val_mul fa.real (M fx fx).1.real, Surd.val_mul fx.real fx.real,
    Surd.val_mul fb.real (M fy fy).1.real, Surd.val_mul fy.real fy.real, real_dot hn hu, real_dot hn hw, real_dot hn hm] at h1 h2
  rw [e] at le
  set X := n.real.dot k.u.real; set Y := n.real.dot k.w.real; set Z := n.real.dot k.m.real
  set a := k.a.val; set b := k.b.val
  rcases hz.eq_or_lt with rfl | hz
  · obtain ⟨rfl, rfl⟩ := Nappe.flat ha hb q
    rw [e]; ring
  exfalso
  -- The Cauchy–Schwarz inequality in the form of the cone.
  have cs : (x * X + y * Y) ^ 2 ≤ (x ^ 2 / a + y ^ 2 / b) * (a * X ^ 2 + b * Y ^ 2) := by
    have : (x ^ 2 / a + y ^ 2 / b) * (a * X ^ 2 + b * Y ^ 2) - (x * X + y * Y) ^ 2 = (b * x * Y - a * y * X) ^ 2 / (a * b) := by
      field_simp; ring
    have : 0 ≤ (b * x * Y - a * y * X) ^ 2 / (a * b) := by positivity
    linarith
  have t : (x ^ 2 / a + y ^ 2 / b) * (a * X ^ 2 + b * Y ^ 2) ≤ z ^ 2 * (a * X ^ 2 + b * Y ^ 2) :=
    mul_le_mul_of_nonneg_right q (by positivity)
  have s : z ^ 2 * (a * X ^ 2 + b * Y ^ 2) < (z * Z) ^ 2 := by nlinarith [pow_pos hz 2]
  have : (z * Z) ^ 2 ≤ (x * X + y * Y) ^ 2 := by
    have p : 0 < z * Z := mul_pos hz h1
    nlinarith
  linarith

/-- `n ≤ least` of a fold that keeps one of two is in the list. -/
theorem foldl_pick_mem {f : Surd → Surd → Surd} (hf : ∀ x y, f x y = x ∨ f x y = y) :
    ∀ {l : List Surd} {m : Surd}, (l.foldl f <$> l.head?) = some m → m ∈ l := by
  intro l m h
  cases l with
  | nil => simp at h
  | cons a l =>
    simp only [List.head?_cons, Option.map_eq_map, Option.map_some, Option.some.injEq] at h
    subst h
    exact List.foldlRecOn (motive := fun x => x ∈ a :: l) _ _ (List.mem_cons_self ..) fun x hx y hy => by
      rcases hf x y with e | e <;> rw [e] <;> assumption

/-- Where `feasible` says `false`, no point is in all the half-spaces. -/
theorem feasible_spec {rows : List (P3 × Surd)} {budget : Nat} (h : feasible rows budget = false) {x : V3 ℝ}
    (hx : ∀ r ∈ rows, RowHolds x r) : False := by
  unfold feasible at h
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  split_ifs at h
  have hf : ∀ r ∈ rows, r.1.Fit ∧ r.2.Fit := fun r hr => ⟨(hx r hr).1, (hx r hr).2.1⟩
  have f1 := eliminate_fit coord_x hf
  have H := eliminate_holds coord_y (eliminate_holds coord_x hx)
  have zy := eliminate_self coord_y f1
  have zx := eliminate_keeps coord_y coord_x (fun r hr => ⟨(f1 r hr).1, (f1 r hr).2, eliminate_self coord_x hf r hr⟩)
  set l := eliminate V3.y (eliminate V3.x rows)
  have read : ∀ r ∈ l, r.1.z.Fit ∧ r.2.Fit ∧ r.1.z.val * x.z ≤ r.2.val := by
    intro r hr
    obtain ⟨a, b, c⟩ := H r hr
    refine ⟨a.2.2, b, ?_⟩
    have e : r.1.real.dot x = r.1.z.val * x.z := by
      have := zx r hr; have := zy r hr
      simp only [V3.dot] at *
      rw [zx r hr, zy r hr]; simp [V3.real]
    rwa [e] at c
  rw [Bool.and_eq_false_iff] at h
  rcases h with h | h
  · rw [List.all_eq_false] at h
    obtain ⟨r, hr, k⟩ := h
    obtain ⟨fz, fd, c⟩ := read r hr
    simp only [ne_eq, ge_iff_le, Bool.or_eq_true, decide_eq_true_eq, not_or, not_not, not_le] at k
    rw [(Surd.sign_eq_zero fz).1 k.1, zero_mul] at c
    exact absurd c (not_le.2 ((sign_lt fd).1 k.2))
  · split at h
    · rename_i hi lo e1 e2
      have m1 := foldl_pick_mem (fun x y => by split_ifs <;> simp) e1
      have m2 := foldl_pick_mem (fun x y => by split_ifs <;> simp) e2
      simp only [List.mem_filterMap] at m1 m2
      obtain ⟨r, hr, k1⟩ := m1
      obtain ⟨q, hq, k2⟩ := m2
      obtain ⟨fz, fd, c⟩ := read r hr
      obtain ⟨gz, gd, c'⟩ := read q hq
      split_ifs at k1 with p1
      split_ifs at k2 with p2
      simp only [Option.some.injEq] at k1 k2
      subst k1 k2
      have d1 := Surd.div_spec fd fz
      have d2 := Surd.div_spec gd gz
      simp only [ge_iff_le, decide_eq_false_iff_not, not_le] at h
      have h := (sign_lt (Surd.sub_fit d1.1 d2.1).1).1 h
      rw [Surd.val_sub, d1.2, d2.2] at h
      have z1 : 0 < r.1.z.val := (Surd.sign_pos_iff fz).1 p1
      have z2 : q.1.z.val < 0 := (sign_lt gz).1 p2
      have a1 : x.z ≤ r.2.val / r.1.z.val := by rw [le_div_iff₀ z1]; linarith
      have a2 : q.2.val / q.1.z.val ≤ x.z := by rw [div_le_iff_of_neg z2]; linarith
      linarith
    · simp at h

theorem Nappe.misses_spec {k : Nappe} (hk : k.Fit) {rows : List P3} (h : k.misses rows = true) {r : V3 ℝ} (hr : k.Holds r)
    (hn : ∀ n ∈ rows, n.Fit ∧ n.real.dot r ≤ 0) : r.dot r = 0 := by
  have hk' := hk
  obtain ⟨hu, hw, hm, ⟨fa, ha⟩, fb, hb⟩ := hk
  simp only [Nappe.misses, Bool.or_eq_true, Bool.not_eq_true'] at h
  rcases h with (h | h) | h
  · obtain ⟨n, mn, h⟩ := List.any_eq_true.1 h
    exact Nappe.above_spec hk' (hn n mn).1 h hr (hn n mn).2
  · obtain ⟨p, mp, h⟩ := List.any_eq_true.1 h
    obtain ⟨q, mq, h⟩ := List.any_eq_true.1 h
    obtain ⟨fp, lp⟩ := hn p mp
    obtain ⟨fq, lq⟩ := hn q mq
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨y0, x0⟩, z0⟩, h⟩ := h
    -- A sum of the two rows, each times a number not below zero.
    have sum : ∀ (s t : Surd), s.Fit → t.Fit → 0 ≤ s.val → 0 ≤ t.val → k.above (p.smul s + q.smul t) = true → r.dot r = 0 := by
      intro s t fs ft s0 t0 h
      refine Nappe.above_spec hk' (fit_add3 (fit_smul fs fp) (fit_smul ft fq)) h hr ?_
      rw [real_add, real_smul fs fp, real_smul ft fq, dot_combine]
      nlinarith [mul_nonneg s0 (neg_nonneg.2 lp), mul_nonneg t0 (neg_nonneg.2 lq)]
    have M := fun {x y : Surd} (h : x.Fit) (k : y.Fit) => (Surd.mul_fit h k).1
    have F : ∀ {p q : P3}, p.Fit → q.Fit → (p.dot k.m * q.dot k.m - k.a * (p.dot k.u * q.dot k.u) - k.b * (p.dot k.w * q.dot k.w)).Fit :=
      fun fp fq => (Surd.sub_fit (Surd.sub_fit (M (fit_dot fp hm) (fit_dot fq hm)) (M fa (M (fit_dot fp hu) (fit_dot fq hu)))).1
        (M fb (M (fit_dot fp hw) (fit_dot fq hw)))).1
    have y0 := ((Surd.sign_pos_iff (F fp fq)).1 y0).le
    have x0 := (Surd.sign_nonpos_iff (F fp fp)).1 x0
    have z0 := (Surd.sign_nonpos_iff (F fq fq)).1 z0
    simp only [List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true] at h
    rcases h with h | h | h
    · exact sum _ _ (Surd.neg_fit (F fq fq)).1 (F fp fq) (by rw [Surd.val_neg]; linarith) y0 h
    · exact sum _ _ (F fp fq) (Surd.neg_fit (F fp fp)).1 y0 (by rw [Surd.val_neg]; linarith) h
    · refine Nappe.above_spec hk' (fit_add3 fp fq) h hr ?_
      rw [real_add, dot_comm, dot_add, dot_comm r, dot_comm r]
      linarith
  · obtain ⟨x, y, z, hz, e, q⟩ := hr
    rcases hz.eq_or_lt with rfl | hz
    · obtain ⟨rfl, rfl⟩ := Nappe.flat ha hb q
      rw [e]; ring
    exfalso
    refine feasible_spec h (x := ⟨x / z, y / z, 1⟩) ?_
    have f0 : (0 : Surd).Fit := Surd.fit_ofRat 0
    have f1 : (-1 : Surd).Fit := (Surd.neg_fit (Surd.fit_ofRat 1)).1
    intro n mn
    rcases List.mem_cons.1 mn with rfl | mn
    · refine ⟨⟨f0, f0, f1⟩, f1, ?_⟩
      simp [V3.real, V3.dot, vec, Surd.val_neg, Surd.val_one, Surd.val_nil]
    · obtain ⟨m, mm, rfl⟩ := List.mem_map.1 mn
      obtain ⟨fm, le⟩ := hn m mm
      refine ⟨⟨fit_dot fm hu, fit_dot fm hw, fit_dot fm hm⟩, f0, ?_⟩
      rw [e] at le
      simp only [V3.dot, V3.real, vec] at le ⊢
      rw [Surd.val_nil]
      have hu' := real_dot fm hu; have hw' := real_dot fm hw; have hm' := real_dot fm hm
      simp only [V3.dot, V3.real] at hu' hw' hm'
      rw [hu', hw', hm']
      have : ∀ A B C : ℝ, A * (x / z) + B * (y / z) + C * 1 = (x * A + y * B + z * C) / z := fun A B C => by field_simp
      rw [this]
      exact div_nonpos_of_nonpos_of_nonneg le hz.le

/-! ### What a side leaves -/

/-- The points on the side of the surface `s` that a part keeps: its inside, or its outside where `flip` holds. -/
def kept (s : Surf) (flip : Bool) : Set (V3 ℝ) := {p | if flip then ¬ s.sideAt p ≤ 0 else s.sideAt p ≤ 0}

/-- Reads a function of vectors as one of their coordinates. -/
macro "coord_simp" : tactic => `(tactic| simp only [V3.dot, V3.smul, sub_x, sub_y, sub_z])

/-- A direction whose cross product with `a` is zero is along `a`. -/
theorem Ways.along_holds {a : P3} (ha : a.Fit) {r : V3 ℝ} (h : (a.real.cross r).dot (a.real.cross r) ≤ 0) :
    (Ways.along a).Holds r := by
  have f0 : (0 : Surd).Fit := Surd.fit_ofRat 0
  have f1 : (1 : Surd).Fit := Surd.fit_ofRat 1
  have ex : (vec 1 0 0).Fit := ⟨f1, f0, f0⟩
  have ey : (vec 0 1 0).Fit := ⟨f0, f1, f0⟩
  have ez : (vec 0 0 1).Fit := ⟨f0, f0, f1⟩
  set C := a.real.cross r with hC
  have h : C.x * C.x + C.y * C.y + C.z * C.z ≤ 0 := h
  have cx : C.x = 0 := by nlinarith [mul_self_nonneg C.x, mul_self_nonneg C.y, mul_self_nonneg C.z]
  have cy : C.y = 0 := by nlinarith [mul_self_nonneg C.x, mul_self_nonneg C.y, mul_self_nonneg C.z]
  have cz : C.z = 0 := by nlinarith [mul_self_nonneg C.x, mul_self_nonneg C.y, mul_self_nonneg C.z]
  simp only [hC, V3.cross] at cx cy cz
  have X : (a.cross (vec 1 0 0)).real.dot r = 0 := by
    rw [real_cross ha ex]
    simp only [V3.dot, V3.cross, V3.real, vec, Surd.val_one, Surd.val_nil] at cx ⊢
    linear_combination -cx
  have Y : (a.cross (vec 0 1 0)).real.dot r = 0 := by
    rw [real_cross ha ey]
    simp only [V3.dot, V3.cross, V3.real, vec, Surd.val_one, Surd.val_nil] at cy ⊢
    linear_combination -cy
  have Z : (a.cross (vec 0 0 1)).real.dot r = 0 := by
    rw [real_cross ha ez]
    simp only [V3.dot, V3.cross, V3.real, vec, Surd.val_one, Surd.val_nil] at cz ⊢
    linear_combination -cz
  refine ⟨fun n hn => ?_, by simp [Ways.along]⟩
  simp only [Ways.along, List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨fit_cross ha ex, X.le⟩
  · exact ⟨fit_neg3 (fit_cross ha ex), by rw [real_neg_dot, X, neg_zero]⟩
  · exact ⟨fit_cross ha ey, Y.le⟩
  · exact ⟨fit_neg3 (fit_cross ha ey), by rw [real_neg_dot, Y, neg_zero]⟩
  · exact ⟨fit_cross ha ez, Z.le⟩
  · exact ⟨fit_neg3 (fit_cross ha ez), by rw [real_neg_dot, Z, neg_zero]⟩

/-- The square of a cross product (Lagrange's identity). -/
theorem cross_sq (a r : V3 ℝ) : (a.cross r).dot (a.cross r) = a.dot a * r.dot r - a.dot r * a.dot r := by
  simp only [V3.dot, V3.cross]; ring

/-- A direction square to both `w × (u × w)` and `(u × w) × u` is along `u × w`, where that is not zero. -/
theorem cross_zero {u w r : V3 ℝ} (h0 : (u.cross w).dot (u.cross w) ≠ 0) (h1 : (w.cross (u.cross w)).dot r = 0)
    (h2 : ((u.cross w).cross u).dot r = 0) : ((u.cross w).cross r).dot ((u.cross w).cross r) = 0 := by
  set A := u.cross w with hA
  set C := A.cross r with hC
  have cw : C.dot w = 0 := by rw [← h1]; simp only [hC, V3.dot, V3.cross]; ring
  have cu : C.dot u = 0 := by rw [← neg_eq_zero, ← h2]; simp only [hC, V3.dot, V3.cross]; ring
  have ca : A.dot C = 0 := by simp only [hC, V3.dot, V3.cross]; ring
  have key : ∀ D : V3 ℝ, (u.cross w).dot (u.cross w) * D.dot D = (u.cross w).dot D * (u.cross w).dot D +
      (D.dot w * D.dot w * u.dot u - 2 * (D.dot w * D.dot u * u.dot w) + D.dot u * D.dot u * w.dot w) := fun D => by
    simp only [V3.dot, V3.cross]; ring
  have key := key C
  rw [← hA] at key
  rw [ca, cw, cu] at key
  have : A.dot A * C.dot C = 0 := by rw [key]; ring
  exact (mul_eq_zero.1 this).resolve_left h0

/-- The numbers and directions of the cone `Nappe.round a s`. -/
theorem Nappe.round_holds {a : P3} (ha : a.Fit) (a0 : 0 < a.real.dot a.real) {s : Surd} (hs : s.Fit) (s0 : 0 < s.val) {r : V3 ℝ}
    (up : 0 ≤ a.real.dot r) (h : r.dot r - a.real.dot r * a.real.dot r / a.real.dot a.real ≤
      s.val * (a.real.dot r / a.real.dot a.real) ^ 2) : (Nappe.round a s).Fit ∧ (Nappe.round a s).Holds r := by
  have f0 : (0 : Surd).Fit := Surd.fit_ofRat 0
  have f1 : (1 : Surd).Fit := Surd.fit_ofRat 1
  have ex : (vec 1 0 0).Fit := ⟨f1, f0, f0⟩
  have ey : (vec 0 1 0).Fit := ⟨f0, f1, f0⟩
  have rex : (vec 1 0 0).real = ⟨1, 0, 0⟩ := V3.ext' Surd.val_one Surd.val_nil Surd.val_nil
  have rey : (vec 0 1 0).real = ⟨0, 1, 0⟩ := V3.ext' Surd.val_nil Surd.val_one Surd.val_nil
  -- The vector `u` that is square to `a`.
  obtain ⟨u, hu, u0, ua, e⟩ : ∃ u : P3, u.Fit ∧ 0 < u.real.dot u.real ∧ a.real.dot u.real = 0 ∧
      Nappe.round a s = ⟨u, a.cross u, a, s / u.dot u, s / (a.cross u).dot (a.cross u)⟩ := by
    have pos : ∀ v : V3 ℝ, v.dot v ≠ 0 → 0 < v.dot v := fun v h =>
      lt_of_le_of_ne (by simp only [V3.dot]; nlinarith [mul_self_nonneg v.x, mul_self_nonneg v.y, mul_self_nonneg v.z]) h.symm
    by_cases z : (a.cross (vec 1 0 0)).isZero = true
    · refine ⟨a.cross (vec 0 1 0), fit_cross ha ey, pos _ fun k => ?_, ?_, by simp only [Nappe.round, z, ite_true]⟩
      · have k1 := (isZero_dot (fit_cross ha ex)).1 z
        rw [real_cross ha ex, rex] at k1
        rw [real_cross ha ey, rey] at k
        simp only [V3.dot, V3.cross] at k k1 a0
        nlinarith [mul_self_nonneg a.real.x, mul_self_nonneg a.real.y, mul_self_nonneg a.real.z]
      · rw [real_cross ha ey]; simp only [V3.dot, V3.cross]; ring
    · refine ⟨a.cross (vec 1 0 0), fit_cross ha ex, pos _ fun k => z ((isZero_dot (fit_cross ha ex)).2 k), ?_,
        by simp only [Nappe.round, z, Bool.false_eq_true, ite_false]⟩
      rw [real_cross ha ex]; simp only [V3.dot, V3.cross]; ring
  rw [e]
  have fw := fit_cross ha hu
  have rw' := real_cross ha hu
  have w0 : (a.cross u).real.dot (a.cross u).real = a.real.dot a.real * u.real.dot u.real := by
    rw [rw', cross_sq, ua]; ring
  have d1 := Surd.div_spec hs (fit_dot hu hu)
  have d2 := Surd.div_spec hs (fit_dot fw fw)
  rw [real_dot hu hu] at d1
  rw [real_dot fw fw, w0] at d2
  refine ⟨⟨hu, fw, ha, ⟨d1.1, by rw [d1.2]; positivity⟩, d2.1, by rw [d2.2]; positivity⟩,
    u.real.dot r / u.real.dot u.real, (a.cross u).real.dot r / (a.real.dot a.real * u.real.dot u.real),
    a.real.dot r / a.real.dot a.real, by positivity, ?_, ?_⟩
  · intro n
    rw [rw']
    field_simp
    -- The three vectors are square to each other, so each vector is the sum of its parts along them.
    have key : ∀ (a u n r : V3 ℝ), a.dot u = 0 → n.dot r * (a.dot a * u.dot u) =
        a.dot a * (u.dot r * n.dot u) + (a.cross u).dot r * n.dot (a.cross u) + u.dot u * (a.dot r * n.dot a) := by
      intro a u n r h
      simp only [V3.dot, V3.cross] at h ⊢
      linear_combination (a.x * u.x + a.y * u.y + a.z * u.z) * (n.x * r.x + n.y * r.y + n.z * r.z) * h -
        ((a.x * r.x + a.y * r.y + a.z * r.z) * (n.x * u.x + n.y * u.y + n.z * u.z) +
          (u.x * r.x + u.y * r.y + u.z * r.z) * (n.x * a.x + n.y * a.y + n.z * a.z)) * h
    linear_combination key a.real u.real n r ua
  · rw [d1.2, d2.2, rw']
    have key : ∀ (a u r : V3 ℝ), a.dot u = 0 → r.dot r * (a.dot a * u.dot u) =
        a.dot a * (u.dot r * u.dot r) + (a.cross u).dot r * (a.cross u).dot r + u.dot u * (a.dot r * a.dot r) := by
      intro a u r h
      simp only [V3.dot, V3.cross] at h ⊢
      linear_combination (a.x * u.x + a.y * u.y + a.z * u.z) * (r.x * r.x + r.y * r.y + r.z * r.z) * h -
        2 * ((a.x * r.x + a.y * r.y + a.z * r.z) * (r.x * u.x + r.y * u.y + r.z * u.z)) * h
    have k := key a.real u.real r ua
    have e : (u.real.dot r / u.real.dot u.real) ^ 2 / (s.val / u.real.dot u.real) +
        ((a.real.cross u.real).dot r / (a.real.dot a.real * u.real.dot u.real)) ^ 2 / (s.val / (a.real.dot a.real * u.real.dot u.real)) =
        (r.dot r - a.real.dot r * a.real.dot r / a.real.dot a.real) / s.val := by
      field_simp
      linear_combination -k
    rw [e, div_le_iff₀ s0]
    linarith

/-- The side of a surface that is told by the sign of its polynomial alone. -/
theorem kept_poly {s : Surf} (e : ∀ p, s.sideAt p = SignType.sign (s.poly p)) {p : V3 ℝ} {flip : Bool} (h : p ∈ kept s flip) :
    if flip then 0 < s.poly p else s.poly p ≤ 0 := by
  cases flip <;> simpa [kept, e, sign_nonpos_iff] using h

theorem not_bounded_limit {S : Set (V3 ℝ)} {r : V3 ℝ} (h : Limit S r) (r0 : r.dot r ≠ 0) {B : ℝ}
    (b : ∀ p ∈ S, p.dot p ≤ B) : False := by
  have k := h.le (fun v s => v.dot v - B * s ^ 2) (by coord_simp; fun_prop) fun p hp s hs => by
    have := mul_le_mul_of_nonneg_left (b p hp) (sq_nonneg s)
    coord_simp
    simp only [V3.dot] at this
    nlinarith
  have k : r.dot r ≤ 0 := by simpa using k
  exact r0 (le_antisymm k (by simp only [V3.dot]; nlinarith [mul_self_nonneg r.x, mul_self_nonneg r.y, mul_self_nonneg r.z]))

theorem dot_pos {v : V3 ℝ} (h : v.dot v ≠ 0) : 0 < v.dot v :=
  lt_of_le_of_ne (by simp only [V3.dot]; nlinarith [mul_self_nonneg v.x, mul_self_nonneg v.y, mul_self_nonneg v.z]) h.symm

theorem dot_smul_sub (a p c : V3 ℝ) (s : ℝ) : a.dot (p.smul s - c.smul s) = s * a.dot (p - c) := by
  coord_simp; ring

theorem self_smul_sub (p c : V3 ℝ) (s : ℝ) : (p.smul s - c.smul s).dot (p.smul s - c.smul s) = s ^ 2 * (p - c).dot (p - c) := by
  coord_simp; ring

theorem sub_zero_smul (r c : V3 ℝ) : r - c.smul 0 = r := by
  apply V3.ext' <;> simp [sub_x, sub_y, sub_z, V3.smul]

/-- What a list that is one of those for a side holds, for the outside of a surface that is not read. -/
theorem Ways.all_holds (r : V3 ℝ) : ∃ w ∈ ([{}] : List Ways), w.Holds r := ⟨_, List.mem_singleton_self _, by simp [Holds]⟩

theorem Ways.of_plane {n : P3} {d : Surd} {flip : Bool} (hf : (Surf.plane n d).Fit) {r : V3 ℝ}
    (h : Limit (kept (.plane n d) flip) r) : ∃ w ∈ Ways.of (.plane n d, flip), w.Holds r := by
  refine ⟨_, List.mem_singleton_self _, fun m hm => ?_, by simp⟩
  simp only [List.mem_singleton] at hm
  subst hm
  cases flip with
  | false =>
    refine ⟨hf.1, ?_⟩
    have := h.le (fun v s => n.real.dot v - d.val * s) (by coord_simp; fun_prop) fun p hp s hs => by
      have k : n.real.dot p ≤ d.val := by simpa [kept, plane_side, sign_nonpos_iff, sub_nonpos] using hp
      have := mul_le_mul_of_nonneg_left k hs.le
      simp only [V3.dot, V3.smul] at this ⊢
      linarith
    simpa using this
  | true =>
    refine ⟨fit_neg3 hf.1, ?_⟩
    have := h.le (fun v s => d.val * s - n.real.dot v) (by coord_simp; fun_prop) fun p hp s hs => by
      have k : d.val < n.real.dot p := by simpa [kept, plane_side, sign_nonpos_iff, sub_nonpos] using hp
      have := mul_le_mul_of_nonneg_left k.le hs.le
      simp only [V3.dot, V3.smul] at this ⊢
      linarith
    simp only [ite_true, real_neg_dot]
    simpa using this

/-- What points whose squared distance from a line along `a`, by a height, is at most a quadratic in the height say of their limits. -/
theorem Limit.round {S : Set (V3 ℝ)} {r : V3 ℝ} (h : Limit S r) (c a : V3 ℝ) (k l q m : ℝ)
    (H : ∀ p ∈ S, (p - c).dot (p - c) - k * (l * a.dot (p - c)) ^ 2 - q * (l * a.dot (p - c)) - m ≤ 0) :
    r.dot r - k * (l * a.dot r) ^ 2 ≤ 0 := by
  have := h.le (fun v s => (v - c.smul s).dot (v - c.smul s) - k * (l * a.dot (v - c.smul s)) ^ 2 -
    q * s * (l * a.dot (v - c.smul s)) - m * s ^ 2) (by coord_simp; fun_prop) fun p hp s hs => by
      have := mul_le_mul_of_nonneg_left (H p hp) (sq_nonneg s)
      rw [self_smul_sub, dot_smul_sub]
      nlinarith
  simpa [sub_zero_smul] using this

theorem Ways.of_cyl {c a : P3} {r2 : Surd} (hf : (Surf.cyl c a r2).Fit) (hp : (Surf.cyl c a r2).Proper) {r : V3 ℝ}
    (h : Limit (kept (.cyl c a r2) false) r) : ∃ w ∈ Ways.of (.cyl c a r2, false), w.Holds r := by
  obtain ⟨-, ha, -⟩ := hf
  have a0 : a.real.dot a.real ≠ 0 := (toSpace_ne_zero_iff a).1 hp.1
  refine ⟨_, List.mem_singleton_self _, along_holds ha ?_⟩
  have i : (1 / a.dot a).val = 1 / a.real.dot a.real := by rw [val_inv (fit_dot ha ha), real_dot ha ha]
  have := h.round c.real a.real (a.real.dot a.real) (1 / a.real.dot a.real) 0 r2.val fun p hp => by
    have k : (Surf.cyl c a r2).poly p ≤ 0 := (Spec.sideAt_cyl_nonpos c a r2 p).1 hp
    have e : (Surf.cyl c a r2).poly p = (p - c.real).dot (p - c.real) - (1 / a.dot a).val *
      (a.real.dot (p - c.real) * a.real.dot (p - c.real)) - r2.val := rfl
    rw [e, i] at k
    refine le_of_eq_of_le ?_ k
    field_simp; ring
  rw [cross_sq]
  have := mul_le_mul_of_nonneg_left this (dot_pos a0).le
  rw [mul_zero] at this
  refine le_of_eq_of_le ?_ this
  field_simp

theorem Ways.of_cone {c a : P3} {k2 : Surd} (hf : (Surf.cone c a k2).Fit) (hp : (Surf.cone c a k2).Proper) {r : V3 ℝ}
    (h : Limit (kept (.cone c a k2) false) r) : ∃ w ∈ Ways.of (.cone c a k2, false), w.Holds r := by
  obtain ⟨-, ha, hk⟩ := hf
  have a0 := dot_pos ((toSpace_ne_zero_iff a).1 hp.1)
  have f1 : (1 : Surd).Fit := Surd.fit_ofRat 1
  have i : ((1 + k2) / a.dot a).val = (1 + k2.val) / a.real.dot a.real := by
    rw [(Surd.div_spec (Surd.add_fit f1 hk).1 (fit_dot ha ha)).2, real_dot ha ha, Surd.val_add, Surd.val_one]
  have up := h.le (fun v s => -a.real.dot (v - c.real.smul s)) (by coord_simp; fun_prop) fun p hp s hs => by
    have k := ((Spec.sideAt_cone_nonpos c a k2 p).1 hp).1
    rw [dot_smul_sub]
    have : 0 ≤ s * a.real.dot (p - c.real) := mul_nonneg hs.le (not_lt.1 k)
    linarith
  rw [sub_zero_smul, neg_nonpos] at up
  have := h.round c.real a.real ((1 + k2.val) * a.real.dot a.real) (1 / a.real.dot a.real) 0 0 fun p hp => by
    have k := ((Spec.sideAt_cone_nonpos c a k2 p).1 hp).2
    have e : (Surf.cone c a k2).poly p = (p - c.real).dot (p - c.real) - ((1 + k2) / a.dot a).val *
      (a.real.dot (p - c.real) * a.real.dot (p - c.real)) := rfl
    rw [e, i] at k
    refine le_of_eq_of_le ?_ k
    field_simp; ring
  have m := Surd.mul_fit hk (fit_dot ha ha)
  have vm : (k2 * a.dot a).val = k2.val * a.real.dot a.real := by rw [Surd.val_mul hk.real (fit_dot ha ha).real, real_dot ha ha]
  obtain ⟨h1, h2⟩ := Nappe.round_holds ha a0 m.1 (by rw [vm]; exact mul_pos hp.2 a0) up (r := r) (by
    rw [vm]
    refine sub_nonpos.1 (le_of_eq_of_le ?_ this)
    field_simp; ring)
  exact ⟨_, List.mem_singleton_self _, by simp, by simpa using ⟨h1, h2⟩⟩

theorem Ways.of_quad {c a : P3} {p q s : Surd} (hf : (Surf.quad c a p q s).Fit) (hp : (Surf.quad c a p q s).Proper) {r : V3 ℝ}
    (r0 : r.dot r ≠ 0) (h : Limit (kept (.quad c a p q s) false) r) : ∃ w ∈ Ways.of (.quad c a p q s, false), w.Holds r := by
  obtain ⟨-, ha, -, hq, hs⟩ := hf
  have a0 := dot_pos ((toSpace_ne_zero_iff a).1 hp.1)
  have i : (1 / a.dot a).val = 1 / a.real.dot a.real := by rw [val_inv (fit_dot ha ha), real_dot ha ha]
  have key : ∀ x ∈ kept (.quad c a p q s) false, (x - c.real).dot (x - c.real) - (a.real.dot a.real + s.val) *
      (1 / a.real.dot a.real * a.real.dot (x - c.real)) ^ 2 - q.val * (1 / a.real.dot a.real * a.real.dot (x - c.real)) - p.val ≤ 0 := by
    intro x hx
    have k : (Surf.quad c a p q s).poly x ≤ 0 := by simpa using kept_poly (fun _ => rfl) hx
    have e : (Surf.quad c a p q s).poly x = (x - c.real).dot (x - c.real) - (a.dot a + s).val *
      (((1 / a.dot a).val * a.real.dot (x - c.real)) * ((1 / a.dot a).val * a.real.dot (x - c.real))) -
        q.val * ((1 / a.dot a).val * a.real.dot (x - c.real)) - p.val := rfl
    rw [e, i, Surd.val_add, real_dot ha ha] at k
    refine le_of_eq_of_le ?_ k
    ring
  have lim := h.round c.real a.real _ _ _ _ key
  -- The part of a direction square to `a` is not negative.
  have perp : ∀ v : V3 ℝ, 0 ≤ v.dot v - a.real.dot a.real * (1 / a.real.dot a.real * a.real.dot v) ^ 2 := fun v => by
    have : 0 ≤ (a.real.cross v).dot (a.real.cross v) := by
      simp only [V3.dot]
      nlinarith [mul_self_nonneg (a.real.cross v).x, mul_self_nonneg (a.real.cross v).y, mul_self_nonneg (a.real.cross v).z]
    rw [cross_sq] at this
    have e : v.dot v - a.real.dot a.real * (1 / a.real.dot a.real * a.real.dot v) ^ 2 =
        (a.real.dot a.real * v.dot v - a.real.dot v * a.real.dot v) / a.real.dot a.real := by field_simp
    rw [e]
    exact div_nonneg this a0.le
  have pr := perp r
  set A := a.real.dot a.real
  set y := 1 / A * a.real.dot r with hy
  have along : s.val = 0 → (Ways.along a).Holds r := fun z => along_holds ha <| by
    rw [z] at lim
    rw [cross_sq]
    have := mul_le_mul_of_nonneg_left lim a0.le
    refine le_of_eq_of_le ?_ (this.trans_eq (mul_zero _))
    rw [hy]; field_simp; ring
  simp only [Ways.of]
  split_ifs with s1 s2 s3
  · -- The quadric closes, so that no direction is left.
    have s1 := (Surd.sign_neg_iff hs).1 s1
    exfalso
    have : y ^ 2 = 0 := le_antisymm (by nlinarith [sq_nonneg y]) (sq_nonneg y)
    rw [this] at lim pr
    exact r0 (le_antisymm (by linarith) (by linarith))
  · have s2 := (Surd.sign_pos_iff hs).1 s2
    have e : a.real.dot r * a.real.dot r / A = A * y ^ 2 := by rw [hy]; field_simp
    have e' : a.real.dot r / A = y := by rw [hy]; ring
    rcases le_total 0 (a.real.dot r) with up | up
    · obtain ⟨h1, h2⟩ := Nappe.round_holds ha a0 hs s2 up (r := r) (by
        change r.dot r - a.real.dot r * a.real.dot r / A ≤ s.val * (a.real.dot r / A) ^ 2
        rw [e, e']; linarith)
      exact ⟨_, List.mem_cons_self .., by simp, by simpa using ⟨h1, h2⟩⟩
    · have n1 : (-a).real.dot (-a).real = A := by rw [real_neg_dot, dot_comm, real_neg_dot, neg_neg]
      have n2 : (-a).real.dot r = -a.real.dot r := real_neg_dot a r
      obtain ⟨h1, h2⟩ := Nappe.round_holds (fit_neg3 ha) (by rw [n1]; exact a0) hs s2 (by rw [n2]; linarith) (r := r) (by
        rw [n1, n2, neg_mul_neg, e, neg_div, neg_sq, e']; linarith)
      exact ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), by simp, by simpa using ⟨h1, h2⟩⟩
  · exact ⟨_, List.mem_singleton_self _, along (le_antisymm (not_lt.1 fun k => s2 ((Surd.sign_pos_iff hs).2 k)) (not_lt.1 fun k => s1 ((Surd.sign_neg_iff hs).2 k)))⟩
  · have z : s.val = 0 := le_antisymm (not_lt.1 fun k => s2 ((Surd.sign_pos_iff hs).2 k)) (not_lt.1 fun k => s1 ((Surd.sign_neg_iff hs).2 k))
    obtain ⟨g1, g2⟩ := along z
    refine ⟨_, List.mem_singleton_self _, fun n hn => ?_, by simp [Ways.along]⟩
    rcases List.mem_cons.1 hn with rfl | hn
    · refine ⟨fit_smul (Surd.neg_fit hq).1 ha, ?_⟩
      have := h.le (fun v t => -(q.val * (1 / A * a.real.dot (v - c.real.smul t))) - p.val * t) (by coord_simp; fun_prop) fun x hx t ht => by
        have k := key x hx
        have pe := perp (x - c.real)
        rw [z, add_zero] at k
        have : -(q.val * (1 / A * a.real.dot (x - c.real))) - p.val ≤ 0 := by linarith
        have := mul_le_mul_of_nonneg_left this ht.le
        rw [dot_smul_sub]
        linarith
      rw [sub_zero_smul] at this
      rw [real_smul (Surd.neg_fit hq).1 ha, Surd.val_neg]
      have e : (a.real.smul (-q.val)).dot r = A * -(q.val * (1 / A * a.real.dot r)) := by
        have : (a.real.smul (-q.val)).dot r = -(q.val * a.real.dot r) := by simp only [V3.dot, V3.smul]; ring
        rw [this]; field_simp
      rw [e]
      exact mul_nonpos_of_nonneg_of_nonpos a0.le (by linarith)
    · exact g1 n hn

/-- For `m = w × (u × w)` and `n = (u × w) × u`, the squared length of `u × w` is `u · m`, and it is `w · n`. -/
theorem frame_dot (u w : V3 ℝ) : u.dot (w.cross (u.cross w)) = (u.cross w).dot (u.cross w) ∧
    w.dot ((u.cross w).cross u) = (u.cross w).dot (u.cross w) := by
  constructor <;> simp only [V3.dot, V3.cross] <;> ring

/-- The two vectors that read the coordinates of a cylinder over a curve, with their numbers. -/
theorem frame_real {u w : P3} (hu : u.Fit) (hw : w.Fit) :
    (w.cross (u.cross w)).Fit ∧ ((u.cross w).cross u).Fit ∧
      (w.cross (u.cross w)).real = w.real.cross (u.real.cross w.real) ∧
      ((u.cross w).cross u).real = (u.real.cross w.real).cross u.real ∧
      (1 / u.dot (w.cross (u.cross w))).val = 1 / (u.real.cross w.real).dot (u.real.cross w.real) ∧
      (1 / w.dot ((u.cross w).cross u)).val = 1 / (u.real.cross w.real).dot (u.real.cross w.real) := by
  have fa := fit_cross hu hw
  have fm := fit_cross hw fa
  have fn := fit_cross fa hu
  refine ⟨fm, fn, by rw [real_cross hw fa, real_cross hu hw], by rw [real_cross fa hu, real_cross hu hw], ?_, ?_⟩
  · rw [val_inv (fit_dot hu fm), real_dot hu fm, real_cross hw fa, real_cross hu hw, (frame_dot _ _).1]
  · rw [val_inv (fit_dot hw fn), real_dot hw fn, real_cross fa hu, real_cross hu hw, (frame_dot _ _).2]

theorem Ways.of_tube {c u w : P3} (hf : (Surf.tube c u w).Fit) (hp : (Surf.tube c u w).Proper) {r : V3 ℝ}
    (h : Limit (kept (.tube c u w) false) r) : ∃ l ∈ Ways.of (.tube c u w, false), l.Holds r := by
  obtain ⟨-, hu, hw⟩ := hf
  have a0 := (linearIndependent_pair_iff u w).1 hp
  obtain ⟨-, -, em, en, k1, k2⟩ := frame_real hu hw
  set K := 1 / (u.real.cross w.real).dot (u.real.cross w.real) with hK
  have K0 : K ≠ 0 := one_div_ne_zero a0
  have := h.le (fun v s => (K * (w.real.cross (u.real.cross w.real)).dot (v - c.real.smul s)) ^ 2 +
      (K * ((u.real.cross w.real).cross u.real).dot (v - c.real.smul s)) ^ 2 - s ^ 2)
      (by coord_simp; fun_prop) fun p hp s hs => by
    have k : (Surf.tube c u w).poly p ≤ 0 := by simpa using kept_poly (fun _ => rfl) hp
    have e : (Surf.tube c u w).poly p = ((1 / u.dot (w.cross (u.cross w))).val * (w.cross (u.cross w)).real.dot (p - c.real)) *
      ((1 / u.dot (w.cross (u.cross w))).val * (w.cross (u.cross w)).real.dot (p - c.real)) +
      ((1 / w.dot ((u.cross w).cross u)).val * ((u.cross w).cross u).real.dot (p - c.real)) *
      ((1 / w.dot ((u.cross w).cross u)).val * ((u.cross w).cross u).real.dot (p - c.real)) - (1 : Surd).val := rfl
    rw [e, k1, k2, em, en, Surd.val_one] at k
    have := mul_le_mul_of_nonneg_left k (sq_nonneg s)
    rw [dot_smul_sub, dot_smul_sub]
    linarith
  simp only [sub_zero_smul] at this
  have z1 : (K * (w.real.cross (u.real.cross w.real)).dot r) ^ 2 = 0 := le_antisymm (by nlinarith [sq_nonneg (K * ((u.real.cross w.real).cross u.real).dot r)]) (sq_nonneg _)
  have z2 : (K * ((u.real.cross w.real).cross u.real).dot r) ^ 2 = 0 := le_antisymm (by nlinarith [sq_nonneg (K * (w.real.cross (u.real.cross w.real)).dot r)]) (sq_nonneg _)
  rw [sq_eq_zero_iff] at z1 z2
  refine ⟨_, List.mem_singleton_self _, along_holds (fit_cross hu hw) ?_⟩
  rw [real_cross hu hw]
  exact (cross_zero a0 ((mul_eq_zero.1 z1).resolve_left K0) ((mul_eq_zero.1 z2).resolve_left K0)).le

theorem Ways.of_trough {c u w : P3} (hf : (Surf.trough c u w).Fit) (hp : (Surf.trough c u w).Proper) {r : V3 ℝ}
    (h : Limit (kept (.trough c u w) false) r) : ∃ l ∈ Ways.of (.trough c u w, false), l.Holds r := by
  obtain ⟨-, hu, hw⟩ := hf
  have a0 := (linearIndependent_pair_iff u w).1 hp
  obtain ⟨fm, -, em, en, k1, k2⟩ := frame_real hu hw
  have fa := fit_cross hu hw
  set A := (u.real.cross w.real).dot (u.real.cross w.real) with hA
  have A0 : 0 < A := dot_pos a0
  have key : ∀ p ∈ kept (.trough c u w) false, (1 / A * (w.real.cross (u.real.cross w.real)).dot (p - c.real)) ^ 2 -
      1 / A * ((u.real.cross w.real).cross u.real).dot (p - c.real) ≤ 0 := fun p hp => by
    have k : (Surf.trough c u w).poly p ≤ 0 := by simpa using kept_poly (fun _ => rfl) hp
    have e : (Surf.trough c u w).poly p = ((1 / u.dot (w.cross (u.cross w))).val * (w.cross (u.cross w)).real.dot (p - c.real)) *
      ((1 / u.dot (w.cross (u.cross w))).val * (w.cross (u.cross w)).real.dot (p - c.real)) -
      (1 / w.dot ((u.cross w).cross u)).val * ((u.cross w).cross u).real.dot (p - c.real) := rfl
    rw [e, k1, k2, em, en] at k
    refine le_of_eq_of_le ?_ k
    ring
  have l1 := h.le (fun v s => (1 / A * (w.real.cross (u.real.cross w.real)).dot (v - c.real.smul s)) ^ 2 -
      s * (1 / A * ((u.real.cross w.real).cross u.real).dot (v - c.real.smul s))) (by coord_simp; fun_prop) fun p hp s hs => by
    have := mul_le_mul_of_nonneg_left (key p hp) (sq_nonneg s)
    rw [dot_smul_sub, dot_smul_sub]
    linarith
  have l2 := h.le (fun v s => -(1 / A * ((u.real.cross w.real).cross u.real).dot (v - c.real.smul s))) (by coord_simp; fun_prop)
    fun p hp s hs => by
    have k := key p hp
    have : 0 ≤ 1 / A * ((u.real.cross w.real).cross u.real).dot (p - c.real) := by
      linarith [sq_nonneg (1 / A * (w.real.cross (u.real.cross w.real)).dot (p - c.real))]
    have := mul_nonneg hs.le this
    rw [dot_smul_sub]
    linarith
  simp only [sub_zero_smul, zero_mul, sub_zero] at l1 l2
  have z := sq_eq_zero_iff.1 (le_antisymm l1 (sq_nonneg _))
  have z := (mul_eq_zero.1 z).resolve_left (one_div_ne_zero A0.ne')
  have l2 : 0 ≤ ((u.real.cross w.real).cross u.real).dot r := by
    by_contra k
    have := mul_neg_of_pos_of_neg (one_div_pos.2 A0) (not_le.1 k)
    linarith
  refine ⟨_, List.mem_singleton_self _, fun n hn => ?_, by simp⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl
  · exact ⟨fm, by rw [em, z]⟩
  · exact ⟨fit_neg3 fm, by rw [real_neg_dot, em, z, neg_zero]⟩
  · refine ⟨fit_cross hu fa, ?_⟩
    have e : (u.real.cross (u.real.cross w.real)).dot r = -((u.real.cross w.real).cross u.real).dot r := by
      simp only [V3.dot, V3.cross]; ring
    rw [real_cross hu fa, real_cross hu hw, e]
    linarith

theorem Ways.of_wall {c v w : P3} {b : Surd} {flip : Bool} (hf : (Surf.wall c v w b).Fit) (hp : (Surf.wall c v w b).Proper) {r : V3 ℝ}
    (h : Limit (kept (.wall c v w b) flip) r) : ∃ l ∈ Ways.of (.wall c v w b, flip), l.Holds r := by
  obtain ⟨-, hv, hw, -⟩ := hf
  have a0 := (linearIndependent_pair_iff v w).1 hp
  obtain ⟨fm, -, em, en, k1, k2⟩ := frame_real hv hw
  set A := (v.real.cross w.real).dot (v.real.cross w.real) with hA
  have A0 : 0 < A := dot_pos a0
  set m := w.real.cross (v.real.cross w.real)
  set n := (v.real.cross w.real).cross v.real
  -- The coordinates in which the polynomial is `Y² - X (X + b)²`, and the side they tell.
  have side : ∀ p, (Surf.wall c v w b).sideAt p = if 1 / A * m.dot (p - c.real) < 0 then 1 else
      SignType.sign ((1 / A * n.dot (p - c.real)) * (1 / A * n.dot (p - c.real)) - 1 / A * m.dot (p - c.real) *
        ((1 / A * m.dot (p - c.real) + b.val) * (1 / A * m.dot (p - c.real) + b.val))) := fun p => by
    have e : (Surf.wall c v w b).sideAt p = if (1 / v.dot (w.cross (v.cross w))).val * (w.cross (v.cross w)).real.dot (p - c.real) < 0 then 1 else
      SignType.sign (((1 / w.dot ((v.cross w).cross v)).val * ((v.cross w).cross v).real.dot (p - c.real)) *
        ((1 / w.dot ((v.cross w).cross v)).val * ((v.cross w).cross v).real.dot (p - c.real)) -
        (1 / v.dot (w.cross (v.cross w))).val * (w.cross (v.cross w)).real.dot (p - c.real) *
        (((1 / v.dot (w.cross (v.cross w))).val * (w.cross (v.cross w)).real.dot (p - c.real) + b.val) *
          ((1 / v.dot (w.cross (v.cross w))).val * (w.cross (v.cross w)).real.dot (p - c.real) + b.val))) := rfl
    rw [e, k1, k2, em, en]
  refine ⟨_, List.mem_singleton_self _, fun q hq => ?_, by simp⟩
  simp only [List.mem_singleton] at hq
  subst hq
  cases flip with
  | false =>
    refine ⟨fit_neg3 fm, ?_⟩
    have l := h.le (fun x s => -(1 / A * m.dot (x - c.real.smul s))) (by coord_simp; fun_prop) fun p hp s hs => by
      have k : (Surf.wall c v w b).sideAt p ≤ 0 := by simpa [kept] using hp
      rw [side] at k
      have : 0 ≤ 1 / A * m.dot (p - c.real) := by
        by_contra q
        rw [ite_eq_left (not_le.1 q)] at k
        exact absurd k (by decide)
      have := mul_nonneg hs.le this
      rw [dot_smul_sub]
      linarith
    rw [sub_zero_smul] at l
    simp only [Bool.false_eq_true, ite_false, real_neg_dot, em]
    by_contra k
    have := mul_pos_of_neg_of_neg (neg_neg_of_pos (one_div_pos.2 A0)) (show m.dot r < 0 by linarith)
    linarith
  | true =>
    refine ⟨fm, ?_⟩
    have l := h.le (fun x s => max 0 (1 / A * m.dot (x - c.real.smul s)) * (1 / A * m.dot (x - c.real.smul s) + b.val * s) ^ 2 -
        s * (1 / A * n.dot (x - c.real.smul s)) ^ 2) (by coord_simp; fun_prop) fun p hp s hs => by
      have k : ¬ (Surf.wall c v w b).sideAt p ≤ 0 := by simpa [kept] using hp
      rw [side] at k
      rw [dot_smul_sub, dot_smul_sub]
      set X := 1 / A * m.dot (p - c.real)
      set Y := 1 / A * n.dot (p - c.real)
      have ex : 1 / A * (s * m.dot (p - c.real)) = s * X := by ring
      have ey : 1 / A * (s * n.dot (p - c.real)) = s * Y := by ring
      rw [ex, ey]
      by_cases q : X < 0
      · rw [max_eq_left (mul_nonpos_of_nonneg_of_nonpos hs.le q.le)]
        nlinarith [mul_nonneg hs.le (sq_nonneg (s * Y))]
      · rw [ite_eq_right q, sign_nonpos_iff, not_le] at k
        rw [max_eq_right (mul_nonneg hs.le (not_lt.1 q))]
        have := mul_pos (pow_pos hs 3) k
        nlinarith
    simp only [sub_zero_smul, mul_zero, zero_mul, add_zero, sub_zero] at l
    simp only [ite_true, em]
    by_contra k
    have k := mul_pos (one_div_pos.2 A0) (not_le.1 k)
    rw [max_eq_right k.le] at l
    have := mul_pos k (pow_pos k 2)
    linarith

/-- The three coordinates of a direction along vectors that span space. -/
theorem shares_real {u v w : P3} (hu : u.Fit) (hv : v.Fit) (hw : w.Fit) :
    (u.dot (v.cross w)).Fit ∧ (u.dot (v.cross w)).val = u.real.dot (v.real.cross w.real) ∧
      (1 / u.dot (v.cross w)).val = 1 / u.real.dot (v.real.cross w.real) := by
  have f := fit_cross hv hw
  have e : (u.dot (v.cross w)).val = u.real.dot (v.real.cross w.real) := by rw [real_dot hu f, real_cross hv hw]
  exact ⟨fit_dot hu f, e, by rw [val_inv (fit_dot hu f), e]⟩

/-- A vector is the sum of its coordinates, each times its vector. -/
theorem shares_sum {u v w : V3 ℝ} (h : u.dot (v.cross w) ≠ 0) (n r : V3 ℝ) :
    n.dot r = 1 / u.dot (v.cross w) * (v.cross w).dot r * n.dot u + 1 / u.dot (v.cross w) * (w.cross u).dot r * n.dot v +
      1 / u.dot (v.cross w) * (u.cross v).dot r * n.dot w := by
  have : n.dot r * u.dot (v.cross w) = (v.cross w).dot r * n.dot u + (w.cross u).dot r * n.dot v + (u.cross v).dot r * n.dot w := by
    simp only [V3.dot, V3.cross]; ring
  field_simp
  linear_combination this

theorem Ways.of_horn {c u w m : P3} (hf : (Surf.horn c u w m).Fit) (hp : (Surf.horn c u w m).Proper) {r : V3 ℝ}
    (h : Limit (kept (.horn c u w m) false) r) : ∃ l ∈ Ways.of (.horn c u w m, false), l.Holds r := by
  obtain ⟨-, hu, hw, hm⟩ := hf
  have d0 := (linearIndependent_triple_iff u w m).1 hp
  obtain ⟨-, -, ek⟩ := shares_real hu hw hm
  have e1 := real_cross hw hm; have e2 := real_cross hm hu; have e3 := real_cross hu hw
  set K := 1 / u.real.dot (w.real.cross m.real) with hK
  have l := h.le (fun v s => (K * (w.real.cross m.real).dot (v - c.real.smul s)) ^ 2 + (K * (m.real.cross u.real).dot (v - c.real.smul s)) ^ 2 -
      (K * (u.real.cross w.real).dot (v - c.real.smul s)) ^ 2) (by coord_simp; fun_prop) fun p hp s hs => by
    have k : (Surf.horn c u w m).poly p ≤ 0 := by simpa using kept_poly (fun _ => rfl) hp
    have e : (Surf.horn c u w m).poly p =
      ((1 / u.dot (w.cross m)).val * (w.cross m).real.dot (p - c.real)) * ((1 / u.dot (w.cross m)).val * (w.cross m).real.dot (p - c.real)) +
      ((1 / u.dot (w.cross m)).val * (m.cross u).real.dot (p - c.real)) * ((1 / u.dot (w.cross m)).val * (m.cross u).real.dot (p - c.real)) -
      ((1 / u.dot (w.cross m)).val * (u.cross w).real.dot (p - c.real)) * ((1 / u.dot (w.cross m)).val * (u.cross w).real.dot (p - c.real)) := rfl
    rw [e, ek, e1, e2, e3] at k
    have := mul_le_mul_of_nonneg_left k (sq_nonneg s)
    rw [dot_smul_sub, dot_smul_sub, dot_smul_sub]
    linarith
  simp only [sub_zero_smul] at l
  have f1 : (1 : Surd).Fit := Surd.fit_ofRat 1
  have one : (1 : Surd).Fit ∧ 0 < (1 : Surd).val := ⟨f1, by rw [Surd.val_one]; norm_num⟩
  have sum := fun n => shares_sum d0 n r
  rw [← hK] at sum
  rcases le_total 0 (K * (u.real.cross w.real).dot r) with z | z
  · refine ⟨_, List.mem_cons_self .., by simp, ?_⟩
    simp only [List.mem_singleton, forall_eq]
    exact ⟨⟨hu, hw, hm, one, one⟩, _, _, _, z, sum, by simp only [Surd.val_one, div_one]; linarith⟩
  · refine ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), by simp, ?_⟩
    simp only [List.mem_singleton, forall_eq]
    refine ⟨⟨hu, hw, fit_neg3 hm, one, one⟩, K * (w.real.cross m.real).dot r, K * (m.real.cross u.real).dot r,
      -(K * (u.real.cross w.real).dot r), by linarith, fun n => ?_, by simp only [Surd.val_one, div_one]; linarith⟩
    rw [sum n, dot_comm n (-m).real, real_neg_dot, dot_comm m.real n]
    ring

open scoped LeanKernel.Quick in
theorem Ways.of_saddle {c u v w : P3} {flip : Bool} (hf : (Surf.saddle c u v w).Fit) (hp : (Surf.saddle c u v w).Proper) {r : V3 ℝ}
    (h : Limit (kept (.saddle c u v w) flip) r) : ∃ l ∈ Ways.of (.saddle c u v w, flip), l.Holds r := by
  obtain ⟨-, hu, hv, hw⟩ := hf
  have d0 := (linearIndependent_triple_iff u v w).1 hp
  obtain ⟨fd, ed, ek⟩ := shares_real hu hv hw
  have e1 := real_cross hv hw; have e2 := real_cross hw hu; have e3 := real_cross hu hv
  have g1 := fit_cross hv hw; have g2 := fit_cross hw hu
  set D := u.real.dot (v.real.cross w.real) with hD
  -- `x y` is not negative below the saddle, and not positive above it.
  have prod : 0 ≤ (if flip then -1 else 1) * ((v.real.cross w.real).dot r * (w.real.cross u.real).dot r) := by
    have l := h.le (fun x s => (if flip then -1 else 1) * (s * (1 / D * (u.real.cross v.real).dot (x - c.real.smul s)) -
        1 / D * (v.real.cross w.real).dot (x - c.real.smul s) * (1 / D * (w.real.cross u.real).dot (x - c.real.smul s))))
        (by coord_simp; fun_prop) fun p hp s hs => by
      have k := kept_poly (fun _ => rfl) hp
      have e : (Surf.saddle c u v w).poly p = (1 / u.dot (v.cross w)).val * (u.cross v).real.dot (p - c.real) -
        (1 / u.dot (v.cross w)).val * (v.cross w).real.dot (p - c.real) * ((1 / u.dot (v.cross w)).val * (w.cross u).real.dot (p - c.real)) := rfl
      rw [e, ek, e1, e2, e3] at k
      rw [dot_smul_sub, dot_smul_sub, dot_smul_sub]
      cases flip
      · simp only [Bool.false_eq_true, ite_false] at k ⊢
        have := mul_le_mul_of_nonneg_left k (sq_nonneg s)
        linarith
      · simp only [ite_true] at k ⊢
        have := mul_nonneg (sq_nonneg s) k.le
        linarith
    simp only [sub_zero_smul, zero_mul, zero_sub] at l
    have D2 : 0 < D ^ 2 := by positivity
    have e : (if flip then -1 else 1) * ((v.real.cross w.real).dot r * (w.real.cross u.real).dot r) =
        D ^ 2 * -((if flip then -1 else 1) * -(1 / D * (v.real.cross w.real).dot r * (1 / D * (w.real.cross u.real).dot r))) := by
      field_simp
    rw [e]
    exact mul_nonneg D2.le (by linarith)
  have f1 : (1 : Surd).Fit := Surd.fit_ofRat 1
  have fn : (-1 : Surd).Fit := (Surd.neg_fit f1).1
  set k : Surd := if (u.dot (v.cross w)).sign < 0 then -1 else 1 with hk
  have fk : k.Fit := by rw [hk]; split_ifs <;> assumption
  have vk : k.val = 1 ∨ k.val = -1 := by
    rw [hk]; split_ifs
    · exact .inr (by rw [Surd.val_neg, Surd.val_one])
    · exact .inl Surd.val_one
  set X := (v.real.cross w.real).dot r with hX
  set Y := (w.real.cross u.real).dot r with hY
  have smul_dot : ∀ (a : V3 ℝ) (t : ℝ), (a.smul t).dot r = t * a.dot r := fun a t => by simp only [V3.dot, V3.smul]; ring
  have fx := fit_smul fk g1
  have fy : ((w.cross u).smul (if flip then -k else k)).Fit := fit_smul (by split_ifs; exacts [(Surd.neg_fit fk).1, fk]) g2
  have x : ((v.cross w).smul k).real.dot r = k.val * X := by rw [real_smul fk g1, smul_dot, e1]
  have y : ((w.cross u).smul (if flip then -k else k)).real.dot r = (if flip then -1 else 1) * (k.val * Y) := by
    cases flip
    · simp only [Bool.false_eq_true, ite_false]; rw [real_smul fk g2, smul_dot, e2]; ring
    · simp only [ite_true]; rw [real_smul (Surd.neg_fit fk).1 g2, smul_dot, e2, Surd.val_neg]; ring
  have both : 0 ≤ (k.val * X) * ((if flip then -1 else 1) * (k.val * Y)) := by
    have : k.val * k.val = 1 := by rcases vk with e | e <;> rw [e] <;> norm_num
    have e : (k.val * X) * ((if flip then -1 else 1) * (k.val * Y)) = (k.val * k.val) * ((if flip then -1 else 1) * (X * Y)) := by ring
    rw [e, this, one_mul]; exact prod
  rw [← x, ← y] at both
  rcases mul_nonneg_iff.1 both with ⟨p, q⟩ | ⟨p, q⟩
  · refine ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), fun n hn => ?_, by simp⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl
    · exact ⟨fit_neg3 fx, by rw [real_neg_dot]; linarith⟩
    · exact ⟨fit_neg3 fy, by rw [real_neg_dot]; linarith⟩
  · refine ⟨_, List.mem_cons_self .., fun n hn => ?_, by simp⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl
    · exact ⟨fx, p⟩
    · exact ⟨fy, q⟩

theorem Ways.of_egg {c u v w : P3} (hf : (Surf.egg c u v w).Fit) (hp : (Surf.egg c u v w).Proper) {r : V3 ℝ} (r0 : r.dot r ≠ 0)
    (h : Limit (kept (.egg c u v w) false) r) : False := by
  obtain ⟨-, hu, hv, hw⟩ := hf
  obtain ⟨u0, v0, w0, uv, uw, vw⟩ := hp
  have d0 := (linearIndependent_triple_iff u v w).1 (Surf.linearIndependent_of_proper_egg (c := c) ⟨u0, v0, w0, uv, uw, vw⟩)
  have k := fun {a : P3} (ha : a.Fit) => (val_inv (fit_dot ha ha)).trans (by rw [real_dot ha ha])
  have l := h.le (fun x s => (1 / u.real.dot u.real * u.real.dot (x - c.real.smul s)) ^ 2 + (1 / v.real.dot v.real * v.real.dot (x - c.real.smul s)) ^ 2 +
      (1 / w.real.dot w.real * w.real.dot (x - c.real.smul s)) ^ 2 - s ^ 2) (by coord_simp; fun_prop) fun p hp s hs => by
    have q : (Surf.egg c u v w).poly p ≤ 0 := by simpa using kept_poly (fun _ => rfl) hp
    have e : (Surf.egg c u v w).poly p =
      ((1 / u.dot u).val * u.real.dot (p - c.real)) * ((1 / u.dot u).val * u.real.dot (p - c.real)) +
      ((1 / v.dot v).val * v.real.dot (p - c.real)) * ((1 / v.dot v).val * v.real.dot (p - c.real)) +
      ((1 / w.dot w).val * w.real.dot (p - c.real)) * ((1 / w.dot w).val * w.real.dot (p - c.real)) - (1 : Surd).val := rfl
    rw [e, k hu, k hv, k hw, Surd.val_one] at q
    have := mul_le_mul_of_nonneg_left q (sq_nonneg s)
    rw [dot_smul_sub, dot_smul_sub, dot_smul_sub]
    linarith
  simp only [sub_zero_smul] at l
  set x := 1 / u.real.dot u.real * u.real.dot r with hx
  set y := 1 / v.real.dot v.real * v.real.dot r with hy
  set z := 1 / w.real.dot w.real * w.real.dot r with hz
  have x0 : x = 0 := sq_eq_zero_iff.1 (le_antisymm (by nlinarith [sq_nonneg y, sq_nonneg z]) (sq_nonneg x))
  have y0 : y = 0 := sq_eq_zero_iff.1 (le_antisymm (by nlinarith [sq_nonneg x, sq_nonneg z]) (sq_nonneg y))
  have z0 : z = 0 := sq_eq_zero_iff.1 (le_antisymm (by nlinarith [sq_nonneg x, sq_nonneg y]) (sq_nonneg z))
  have ne := fun {a : P3} (h : a.toSpace ≠ 0) => one_div_ne_zero ((toSpace_ne_zero_iff a).1 h)
  have x0 := (mul_eq_zero.1 x0).resolve_left (ne u0)
  have y0 := (mul_eq_zero.1 y0).resolve_left (ne v0)
  have z0 := (mul_eq_zero.1 z0).resolve_left (ne w0)
  apply r0
  rw [shares_sum d0 r r, dot_comm r u.real, dot_comm r v.real, dot_comm r w.real, x0, y0, z0]
  ring

theorem Ways.of_sphere {c : P3} {r2 : Surd} {r : V3 ℝ} (r0 : r.dot r ≠ 0) (h : Limit (kept (.sphere c r2) false) r) : False := by
  have l := h.round c.real c.real 0 0 0 r2.val fun p hp => by
    have := (Spec.sideAt_sphere_nonpos c r2 p).1 hp
    change (p - c.real).dot (p - c.real) ≤ r2.val at this
    linarith
  have := dot_pos r0
  linarith

theorem Ways.of_torus {c a : P3} {R t : Surd} (hf : (Surf.torus c a R t).Fit) (hp : (Surf.torus c a R t).Proper) {r : V3 ℝ}
    (r0 : r.dot r ≠ 0) (h : Limit (kept (.torus c a R t) false) r) : False := by
  obtain ⟨hc, ha, hR, ht⟩ := hf
  obtain ⟨a0, t0, R0⟩ := hp
  have b := ring_boxed hc ha hR ht
  unfold ring at b
  have g : (decide (t.sign ≤ 0) || R.isZero || a.isZero) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, not_le]
    refine ⟨⟨(Surd.sign_pos_iff ht).2 t0, (isZero_eq_false hR).2 ?_⟩, (isZero3_eq_false ha).2 ((toSpace_ne_zero_iff a).1 a0)⟩
    rcases R0 with k | k
    · exact k.ne'
    · exact k.1.ne
  rw [ite_eq_right (by simp [g])] at b
  have b := b _ rfl
  set x := (Box.point c).grow (if R.sign < 0 then (Iv.sqrtOfSquare (.ofSurd (t * t - R * R))).hi else up (R + t))
  -- A box that holds the ring bounds the squared length of its points.
  refine not_bounded_limit h r0 (B := (|(x.lo.1 : ℝ)| + |(x.hi.1 : ℝ)|) ^ 2 + (|(x.lo.2.1 : ℝ)| + |(x.hi.2.1 : ℝ)|) ^ 2 +
    (|(x.lo.2.2 : ℝ)| + |(x.hi.2.2 : ℝ)|) ^ 2) fun p hp => ?_
  have m : toR3 p ∈ body (prim [(.torus c a R t, false)] (some x)) := by
    simp only [body, mem_ofPred_eq, List.mem_singleton, forall_eq, Bool.false_eq_true, ite_false, at_toR3]
    simpa [kept] using hp
  obtain ⟨⟨a1, b1⟩, ⟨a2, b2⟩, ⟨a3, b3⟩⟩ := b m
  have sq : ∀ {l u y : ℝ}, l ≤ y → y ≤ u → y * y ≤ (|l| + |u|) ^ 2 := fun {l u y} h1 h2 => by
    have : |y| ≤ |l| + |u| := abs_le.2 ⟨by linarith [neg_abs_le l, abs_nonneg u], by linarith [le_abs_self u, abs_nonneg l]⟩
    calc y * y = |y| ^ 2 := by rw [sq_abs]; ring
      _ ≤ _ := pow_le_pow_left₀ (abs_nonneg _) this 2
  exact add_le_add (add_le_add (sq a1 b1) (sq a2 b2)) (sq a3 b3)

open scoped LeanKernel.Quick

/-- A limit of the directions of points that a side of a proper surface keeps is in one of the lists for that side. -/
theorem Ways.of_spec {s : Surf} {flip : Bool} (hf : s.Fit) (hp : s.Proper) {r : V3 ℝ} (r0 : r.dot r ≠ 0) (h : Limit (kept s flip) r) :
    ∃ w ∈ Ways.of (s, flip), w.Holds r := by
  cases s with
  | plane n d => exact of_plane hf h
  | saddle c u v w => exact of_saddle hf hp h
  | wall c v w b => exact of_wall hf hp h
  | husk | plate | eave | bead | spun | lathe => exact hp.elim
  | cyl c a r2 => cases flip; exacts [of_cyl hf hp h, all_holds r]
  | cone c a k2 => cases flip; exacts [of_cone hf hp h, all_holds r]
  | quad c a p q s => cases flip; exacts [of_quad hf hp r0 h, all_holds r]
  | tube c u w => cases flip; exacts [of_tube hf hp h, all_holds r]
  | trough c u w => cases flip; exacts [of_trough hf hp h, all_holds r]
  | horn c u w m => cases flip; exacts [of_horn hf hp h, all_holds r]
  | egg c u v w => cases flip; exacts [(of_egg hf hp r0 h).elim, all_holds r]
  | sphere c r2 => cases flip; exacts [(of_sphere r0 h).elim, all_holds r]
  | torus c a R t => cases flip; exacts [(of_torus hf hp r0 h).elim, all_holds r]

theorem Ways.empty_spec {w : Ways} (h : w.empty = true) {r : V3 ℝ} (hr : w.Holds r) : r.dot r = 0 := by
  simp only [Ways.empty, Bool.or_eq_true, List.any_eq_true] at h
  rcases h with h | ⟨k, mk, h⟩
  · have f0 : (0 : Surd).Fit := Surd.fit_ofRat 0
    obtain ⟨a, b, H⟩ := halvesBounded_spec (rows := w.rows.map (·, 0)) (fun q hq => by
      obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hq
      exact ⟨(hr.1 n hn).1, f0⟩) h
    -- Every multiple of the direction is in the half-spaces, and so in a box.
    have all : ∀ t : ℝ, 0 ≤ t → (a.x ≤ t * r.x ∧ t * r.x ≤ b.x) ∧ (a.y ≤ t * r.y ∧ t * r.y ≤ b.y) ∧ (a.z ≤ t * r.z ∧ t * r.z ≤ b.z) := by
      intro t t0
      refine H (r.smul t) fun q hq => ?_
      obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hq
      have := mul_nonpos_of_nonneg_of_nonpos t0 (hr.1 n hn).2
      rw [Surd.val_nil]
      simp only [V3.dot, V3.smul] at this ⊢
      linarith
    have zero : ∀ {l u x : ℝ}, (∀ t : ℝ, 0 ≤ t → l ≤ t * x ∧ t * x ≤ u) → x = 0 := by
      intro l u x k
      by_contra x0
      have k0 := k 0 le_rfl
      rcases lt_or_gt_of_ne x0 with n | n
      · have := (k ((l - 1) / x) (div_nonneg_of_nonpos (by linarith) n.le)).1
        rw [div_mul_cancel₀ _ x0] at this; linarith
      · have := (k ((u + 1) / x) (div_nonneg (by linarith) n.le)).2
        rw [div_mul_cancel₀ _ x0] at this; linarith
    have x0 := zero fun t ht => (all t ht).1
    have y0 := zero fun t ht => (all t ht).2.1
    have z0 := zero fun t ht => (all t ht).2.2
    simp [V3.dot, x0, y0, z0]
  · exact Nappe.misses_spec (hr.2 k mk).1 h (hr.2 k mk).2 hr.1

/-- Where the sides leave no direction together, a set of points that all of them keep has no limit of directions but zero. -/
theorem closedAtInfinity_spec {sides : List (Surf × Bool)} (hf : ∀ s ∈ sides, s.1.Fit) (hp : ∀ s ∈ sides, s.1.Proper)
    (h : closedAtInfinity sides = true) {S : Set (V3 ℝ)} (hS : ∀ s ∈ sides, S ⊆ kept s.1 s.2) {r : V3 ℝ} (hr : Limit S r) :
    r.dot r = 0 := by
  by_contra r0
  have one : ∀ s ∈ sides, ∃ w ∈ Ways.of s, w.Holds r := fun s hs => Ways.of_spec (hf s hs) (hp s hs) r0 (hr.mono (hS s hs))
  have some : ∀ (l : List (Surf × Bool)) (acc : List Ways), (∀ s ∈ l, ∃ w ∈ Ways.of s, w.Holds r) → (∃ w ∈ acc, w.Holds r) →
      ∃ w ∈ l.foldl (fun (l : List Ways) s =>
        let m := Ways.of s
        if l.length * m.length > 64 then l else l.flatMap fun a => m.map fun b => ⟨a.rows ++ b.rows, a.cones ++ b.cones⟩) acc, w.Holds r := by
    intro l
    induction l with
    | nil => exact fun acc _ h => h
    | cons s l ih =>
      rintro acc hl ⟨a, ma, ha⟩
      refine ih _ (fun t ht => hl t (List.mem_cons_of_mem _ ht)) ?_
      obtain ⟨b, mb, hb⟩ := hl s (List.mem_cons_self ..)
      dsimp only
      split_ifs
      · exact ⟨a, ma, ha⟩
      · refine ⟨_, List.mem_flatMap.2 ⟨a, ma, List.mem_map.2 ⟨b, mb, rfl⟩⟩, fun n hn => ?_, fun k hk => ?_⟩
        · exact (List.mem_append.1 hn).elim (ha.1 n) (hb.1 n)
        · exact (List.mem_append.1 hk).elim (ha.2 k) (hb.2 k)
  obtain ⟨w, mw, hw⟩ := some sides [{}] one (Ways.all_holds r)
  exact r0 (Ways.empty_spec (List.all_eq_true.1 h w mw) hw)

/-! ### Half-spaces as sums -/

/-- A row as four numbers, the last of them its bound. -/
noncomputable def tuple (r : P3 × Surd) : ℝ × ℝ × ℝ × ℝ := (r.1.real.x, r.1.real.y, r.1.real.z, r.2.val)

open scoped NNReal in
/-- The sums of the rows `rows`, each times a number not below zero. -/
noncomputable def sums (rows : List (P3 × Surd)) : Submodule ℝ≥0 (ℝ × ℝ × ℝ × ℝ) := Submodule.span ℝ≥0 {t | ∃ r ∈ rows, t = tuple r}

theorem mem_sums {rows : List (P3 × Surd)} {r : P3 × Surd} (h : r ∈ rows) : tuple r ∈ sums rows := Submodule.subset_span ⟨r, h, rfl⟩

theorem sums_smul {rows : List (P3 × Surd)} {t : ℝ × ℝ × ℝ × ℝ} (h : t ∈ sums rows) {k : ℝ} (k0 : 0 ≤ k) : k • t ∈ sums rows :=
  (sums rows).smul_mem ⟨k, k0⟩ h

/-- Every row that `eliminate` makes is such a sum. -/
theorem eliminate_sums {c : P3 → Surd} {cr : V3 ℝ → ℝ} (hc : Coord c cr) {rows : List (P3 × Surd)} (hf : ∀ r ∈ rows, r.1.Fit ∧ r.2.Fit) :
    ∀ r ∈ eliminate c rows, tuple r ∈ sums rows := by
  intro r hr
  simp only [eliminate, List.mem_append, List.mem_filter, List.mem_flatMap, List.mem_map] at hr
  rcases hr with ⟨hr, -⟩ | ⟨⟨n, d⟩, ⟨hnd, pn⟩, ⟨m, e⟩, ⟨hme, pm⟩, rfl⟩
  · exact mem_sums hr
  obtain ⟨fn, fd⟩ := hf _ hnd
  obtain ⟨fm, fe⟩ := hf _ hme
  obtain ⟨-, -, e1, e2⟩ := combine_real hc fn fm fd fe
  have a : 0 < (c n).val := (Surd.decide_sign_pos (hc.fit n fn)).1 (by simpa using pn)
  have b : (c m).val < 0 := (sign_lt (hc.fit m fm)).1 (by simpa using pm)
  have : tuple (n.smul (-c m) + m.smul (c n), d * -c m + e * c n) = (-(c m).val) • tuple (n, d) + (c n).val • tuple (m, e) := by
    have t : ∀ a b : ℝ × ℝ × ℝ × ℝ, a.1 = b.1 → a.2.1 = b.2.1 → a.2.2.1 = b.2.2.1 → a.2.2.2 = b.2.2.2 → a = b := fun a b h1 h2 h3 h4 =>
      Prod.ext h1 (Prod.ext h2 (Prod.ext h3 h4))
    refine t _ _ (congrArg V3.x e1) (congrArg V3.y e1) (congrArg V3.z e1) (e2.trans ?_)
    change d.val * -(c m).val + e.val * (c n).val = -(c m).val * d.val + (c n).val * e.val
    ring
  rw [this]
  exact add_mem (sums_smul (mem_sums hnd) (neg_nonneg.2 b.le)) (sums_smul (mem_sums hme) a.le)

theorem sums_trans {a b : List (P3 × Surd)} (h : ∀ r ∈ a, tuple r ∈ sums b) : sums a ≤ sums b :=
  Submodule.span_le.2 (by rintro _ ⟨r, hr, rfl⟩; exact h r hr)

/-- Where `feasible` says `false`, a sum of the rows says `0 ≤ e` for a number `e` below zero. -/
theorem feasible_sums {rows : List (P3 × Surd)} {budget : Nat} (hf : ∀ r ∈ rows, r.1.Fit ∧ r.2.Fit) (h : feasible rows budget = false) :
    ∃ e < 0, ((0, 0, 0, e) : ℝ × ℝ × ℝ × ℝ) ∈ sums rows := by
  unfold feasible at h
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  split_ifs at h
  have f1 := eliminate_fit coord_x hf
  have f2 := eliminate_fit coord_y f1
  have S := fun r hr => (sums_trans (eliminate_sums coord_x hf)) (eliminate_sums coord_y f1 r hr)
  have zy := eliminate_self coord_y f1
  have zx := eliminate_keeps coord_y coord_x (fun r hr => ⟨(f1 r hr).1, (f1 r hr).2, eliminate_self coord_x hf r hr⟩)
  set l := eliminate V3.y (eliminate V3.x rows)
  have read : ∀ r ∈ l, ((0, 0, r.1.z.val, r.2.val) : ℝ × ℝ × ℝ × ℝ) ∈ sums rows := fun r hr => by
    have := S r hr
    rwa [tuple, zx r hr, zy r hr] at this
  rw [Bool.and_eq_false_iff] at h
  rcases h with h | h
  · rw [List.all_eq_false] at h
    obtain ⟨r, hr, k⟩ := h
    obtain ⟨⟨-, -, fz⟩, fd⟩ := f2 r hr
    simp only [ne_eq, ge_iff_le, Bool.or_eq_true, decide_eq_true_eq, not_or, not_not, not_le] at k
    have := read r hr
    rw [(Surd.sign_eq_zero fz).1 k.1] at this
    exact ⟨_, (sign_lt fd).1 k.2, this⟩
  · split at h
    · rename_i hi lo e1 e2
      have m1 := foldl_pick_mem (fun x y => by split_ifs <;> simp) e1
      have m2 := foldl_pick_mem (fun x y => by split_ifs <;> simp) e2
      simp only [List.mem_filterMap] at m1 m2
      obtain ⟨r, hr, k1⟩ := m1
      obtain ⟨q, hq, k2⟩ := m2
      obtain ⟨⟨-, -, fz⟩, fd⟩ := f2 r hr
      obtain ⟨⟨-, -, gz⟩, gd⟩ := f2 q hq
      split_ifs at k1 with p1
      split_ifs at k2 with p2
      simp only [Option.some.injEq] at k1 k2
      subst k1 k2
      have d1 := Surd.div_spec fd fz
      have d2 := Surd.div_spec gd gz
      simp only [ge_iff_le, decide_eq_false_iff_not, not_le] at h
      have h := (sign_lt (Surd.sub_fit d1.1 d2.1).1).1 h
      rw [Surd.val_sub, d1.2, d2.2] at h
      have z1 : 0 < r.1.z.val := (Surd.sign_pos_iff fz).1 p1
      have z2 : q.1.z.val < 0 := (sign_lt gz).1 p2
      have T := add_mem (sums_smul (read r hr) (neg_nonneg.2 z2.le)) (sums_smul (read q hq) z1.le)
      refine ⟨-q.1.z.val * r.2.val + r.1.z.val * q.2.val, ?_, ?_⟩
      · have := mul_neg_of_pos_of_neg (mul_pos z1 (neg_pos.2 z2)) h
        have e : r.1.z.val * -q.1.z.val * (r.2.val / r.1.z.val - q.2.val / q.1.z.val) = -q.1.z.val * r.2.val + r.1.z.val * q.2.val := by
          have := z1.ne'; have := z2.ne; field_simp; ring
        rwa [e] at this
      · convert T using 1
        simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mul_zero, add_zero, Prod.mk.injEq, true_and, and_true]
        ring
    · simp at h

/-- Where `boundedAbove` says `true`, the function is bounded above on the points in all the half-spaces, or there are none. -/
theorem boundedAbove_spec {f : P3} (ff : f.Fit) {rows : List (P3 × Surd)} {budget : Nat} (hf : ∀ r ∈ rows, r.1.Fit ∧ r.2.Fit)
    (h : boundedAbove f rows budget = true) : ∃ B : ℝ, ∀ x : V3 ℝ, (∀ r ∈ rows, r.1.real.dot x ≤ r.2.val) → f.real.dot x ≤ B := by
  simp only [boundedAbove, Bool.or_eq_true, Bool.not_eq_true'] at h
  rcases h with h | h
  · exact ⟨0, fun x hx => (feasible_spec h fun r hr => ⟨(hf r hr).1, (hf r hr).2, hx r hr⟩).elim⟩
  have f0 : (0 : Surd).Fit := Surd.fit_ofRat 0
  have f1 : (-1 : Surd).Fit := (Surd.neg_fit (Surd.fit_ofRat 1)).1
  obtain ⟨e, e0, m⟩ := feasible_sums (fun r hr => by
    rcases List.mem_cons.1 hr with rfl | hr
    · exact ⟨fit_neg3 ff, f1⟩
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hr
      exact ⟨(hf q hq).1, f0⟩) h
  -- The sum has the first row some times `k`, and the others only bounds of zero, so that `k` is above zero.
  have split : {t | ∃ r ∈ (-f, (-1 : Surd)) :: rows.map (fun (n, _) => (n, (0 : Surd))), t = tuple r} =
      insert (tuple (-f, -1)) {t | ∃ r ∈ rows, t = tuple (r.1, 0)} := by
    ext t
    simp only [List.mem_cons, List.mem_map, mem_ofPred_eq, mem_insert_iff]
    constructor
    · rintro ⟨r, rfl | ⟨q, hq, rfl⟩, rfl⟩
      · exact .inl rfl
      · exact .inr ⟨q, hq, rfl⟩
    · rintro (rfl | ⟨q, hq, rfl⟩)
      · exact ⟨_, .inl rfl, rfl⟩
      · exact ⟨_, .inr ⟨q, hq, rfl⟩, rfl⟩
  rw [sums, split, Submodule.mem_span_insert] at m
  obtain ⟨k, z, hz, eq⟩ := m
  have bound : ∀ z ∈ Submodule.span NNReal {t | ∃ r ∈ rows, t = tuple (r.1, 0)}, z.2.2.2 = 0 ∧
      ∃ B : ℝ, ∀ x : V3 ℝ, (∀ r ∈ rows, r.1.real.dot x ≤ r.2.val) → z.1 * x.x + z.2.1 * x.y + z.2.2.1 * x.z ≤ B := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem t ht =>
      obtain ⟨r, hr, rfl⟩ := ht
      exact ⟨Surd.val_nil, r.2.val, fun x hx => hx r hr⟩
    | zero => exact ⟨rfl, 0, fun x _ => by simp⟩
    | add a b _ _ ha hb =>
      obtain ⟨a0, A, hA⟩ := ha
      obtain ⟨b0, B, hB⟩ := hb
      refine ⟨by simp [a0, b0], A + B, fun x hx => ?_⟩
      have := hA x hx; have := hB x hx
      simp only [Prod.fst_add, Prod.snd_add]
      linarith
    | smul k a _ ha =>
      obtain ⟨a0, A, hA⟩ := ha
      refine ⟨by simp [a0], k * A, fun x hx => ?_⟩
      have := mul_le_mul_of_nonneg_left (hA x hx) k.2
      simp only [Prod.smul_fst, Prod.smul_snd, NNReal.smul_def, smul_eq_mul]
      change (k : ℝ) * _ ≤ (k : ℝ) * A at this
      linarith
  obtain ⟨z0, B, hB⟩ := bound z hz
  simp only [Prod.ext_iff, tuple, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, NNReal.smul_def, smul_eq_mul, z0, add_zero,
    Surd.val_neg, Surd.val_one] at eq
  obtain ⟨e1, e2, e3, e4⟩ := eq
  have k0 : 0 < (k : ℝ) := by linarith
  have n : ∀ x : V3 ℝ, (-f).real.x * x.x + (-f).real.y * x.y + (-f).real.z * x.z = -f.real.dot x := real_neg_dot f
  refine ⟨B / k, fun x hx => ?_⟩
  have := hB x hx
  rw [le_div_iff₀ k0]
  have := n x
  linear_combination hB x hx + e1 * x.x + e2 * x.y + e3 * x.z + (k : ℝ) * n x

/-- Where `signBounded` passes, a direction that all the rows keep has nothing of the coordinate. -/
theorem signBounded_dir {c u w : P3 → Surd} {cr ur wr : V3 ℝ → ℝ} (hc : Coord c cr) (hu : Coord u ur) (hw : Coord w wr)
    (hdot : ∀ n x : V3 ℝ, ur n = 0 → wr n = 0 → n.dot x = cr n * cr x) {rows : List (P3 × Surd)}
    (hf : ∀ r ∈ rows, r.1.Fit ∧ r.2.Fit) (h : signBounded rows c u w = true) {x : V3 ℝ} (hx : ∀ r ∈ rows, r.1.real.dot x ≤ 0) : cr x = 0 := by
  have sub := eliminate_lastRows_subset c w (eliminate u rows)
  have f1 := eliminate_fit hu hf
  have f2 := eliminate_fit hw f1
  have zu := eliminate_keeps hw hu (fun r hr => ⟨(f1 r hr).1, (f1 r hr).2, eliminate_self hu hf r hr⟩)
  have zw := eliminate_self hw f1
  have S := fun r hr => (sums_trans (eliminate_sums hu hf)) (eliminate_sums hw f1 r hr)
  -- A sum of the rows is not above zero there either.
  have low : ∀ t ∈ sums rows, t.1 * x.x + t.2.1 * x.y + t.2.2.1 * x.z ≤ 0 := by
    intro t ht
    induction ht using Submodule.span_induction with
    | mem t ht => obtain ⟨r, hr, rfl⟩ := ht; exact hx r hr
    | zero => simp
    | add a b _ _ ha hb => simp only [Prod.fst_add, Prod.snd_add]; linarith
    | smul k a _ ha =>
      have := mul_nonpos_of_nonneg_of_nonpos k.2 ha
      simp only [Prod.smul_fst, Prod.smul_snd, NNReal.smul_def, smul_eq_mul]
      change (k : ℝ) * _ ≤ 0 at this
      linarith
  have read : ∀ r ∈ eliminate w (eliminate u rows), (c r.1).val * cr x ≤ 0 := fun r hr => by
    rw [hc.val, ← hdot _ _ (zu r hr) (zw r hr)]
    exact low _ (S r hr)
  simp only [signBounded, Bool.and_eq_true, List.any_eq_true] at h
  obtain ⟨⟨r, hr, k⟩, ⟨q, hq, l⟩⟩ := h
  have a : 0 < (c r.1).val := (Surd.decide_sign_pos (hc.fit _ (f2 r (sub hr)).1)).1 k
  have b : (c q.1).val < 0 := (sign_lt (hc.fit _ (f2 q (sub hq)).1)).1 (by simpa using l)
  have r1 := read r (sub hr)
  have r2 := read q (sub hq)
  refine le_antisymm ?_ ?_
  · by_contra k; have := mul_pos a (not_le.1 k); linarith
  · by_contra k; have := mul_pos_of_neg_of_neg b (not_le.1 k); linarith

/-- Where `signBounded` passes, the coordinate is bounded on the points in all the rows. -/
theorem signBounded_spec {c u w : P3 → Surd} {cr ur wr : V3 ℝ → ℝ} (hc : Coord c cr) (hu : Coord u ur) (hw : Coord w wr)
    (hdot : ∀ n x : V3 ℝ, ur n = 0 → wr n = 0 → n.dot x = cr n * cr x) {rows : List (P3 × Surd)}
    (hf : ∀ r ∈ rows, r.1.Fit ∧ r.2.Fit) (h : signBounded rows c u w = true) :
    ∃ a b : ℝ, ∀ x : V3 ℝ, (∀ r ∈ rows, r.1.real.dot x ≤ r.2.val) → a ≤ cr x ∧ cr x ≤ b := by
  refine axis_bounds hc hu hw hdot hf (lastRowsSound c w _ ?_)
  simp only [signBounded, Bool.and_eq_true] at h
  simp only [axisBounded, Bool.or_eq_true, Bool.and_eq_true]
  exact .inr h

/-! ### Sides along one direction -/

/-- What the record `r` says of the points of `K`, for a height `h` and a square of a distance `ρ` (`Along`). -/
structure Along.Holds (r : Along) (h ρ : V3 ℝ → ℝ) (K : Set (V3 ℝ)) : Prop where
  near : r.near = true → ∃ B : ℝ, ∀ p ∈ K, ρ p ≤ B
  ring : r.ring = true → ∀ l u : ℝ, ∃ B : ℝ, ∀ p ∈ K, l ≤ h p → h p ≤ u → ρ p ≤ B
  up : r.up = true → ∃ B : ℝ, ∀ p ∈ K, h p ≤ B
  down : r.down = true → ∃ B : ℝ, ∀ p ∈ K, B ≤ h p
  upNear : r.upNear = true → ∀ c : ℝ, ∃ B : ℝ, ∀ p ∈ K, ρ p ≤ c → h p ≤ B
  downNear : r.downNear = true → ∀ c : ℝ, ∃ B : ℝ, ∀ p ∈ K, ρ p ≤ c → B ≤ h p

theorem Along.holds_empty (h ρ : V3 ℝ → ℝ) (K : Set (V3 ℝ)) : ({} : Along).Holds h ρ K := by constructor <;> simp

/-- The height and the distance from the origin's line along `a`, times the length of `a`. -/
noncomputable def height (a : V3 ℝ) (p : V3 ℝ) : ℝ := a.dot p
noncomputable def offLine (a : V3 ℝ) (p : V3 ℝ) : ℝ := (a.cross p).dot (a.cross p)

theorem offLine_nonneg (a p : V3 ℝ) : 0 ≤ offLine a p := by
  simp only [offLine, V3.dot]
  nlinarith [mul_self_nonneg (a.cross p).x, mul_self_nonneg (a.cross p).y, mul_self_nonneg (a.cross p).z]

/-- What is read along an axis `b` about the point `c` holds along `a`, where `b` is `a` times a number, turned about where that is below
zero. -/
theorem Along.Holds.moved {r : Along} {a b c : V3 ℝ} {K : Set (V3 ℝ)} {t : ℝ} (t0 : t ≠ 0) (e : b = a.smul t)
    (h : r.Holds (fun p => height b (p - c)) (fun p => offLine b (p - c)) K) :
    (if t < 0 then { r with up := r.down, down := r.up, upNear := r.downNear, downNear := r.upNear } else r : Along).Holds
      (height a) (offLine a) K := by
  have H : ∀ p, height b (p - c) = t * (height a p - height a c) := fun p => by
    subst e; simp only [height, V3.dot, V3.smul, sub_x, sub_y, sub_z]; ring
  -- The squares of the two distances bound one another.
  have two : ∀ x y : V3 ℝ, (x - y).dot (x - y) ≤ 2 * x.dot x + 2 * y.dot y := fun x y => by
    simp only [V3.dot, sub_x, sub_y, sub_z]
    nlinarith [sq_nonneg (x.x + y.x), sq_nonneg (x.y + y.y), sq_nonneg (x.z + y.z)]
  have A : ∀ p, offLine b (p - c) ≤ t ^ 2 * (2 * offLine a p + 2 * offLine a c) := fun p => by
    have e1 : offLine b (p - c) = t ^ 2 * (a.cross p - a.cross c).dot (a.cross p - a.cross c) := by
      subst e; simp only [offLine, V3.dot, V3.cross, V3.smul, sub_x, sub_y, sub_z]; ring
    rw [e1]
    exact mul_le_mul_of_nonneg_left (two _ _) (sq_nonneg t)
  have B : ∀ p, offLine a p ≤ 2 * (offLine b (p - c) / t ^ 2) + 2 * offLine a c := fun p => by
    have e1 : offLine a p = (a.cross (p - c) - a.cross (c.smul (-1))).dot (a.cross (p - c) - a.cross (c.smul (-1))) := by
      simp only [offLine, V3.dot, V3.cross, V3.smul, sub_x, sub_y, sub_z]; ring
    have e2 : (a.cross (p - c)).dot (a.cross (p - c)) = offLine b (p - c) / t ^ 2 := by
      rw [eq_div_iff (pow_ne_zero 2 t0)]
      subst e; simp only [offLine, V3.dot, V3.cross, V3.smul]; ring
    have e3 : (a.cross (c.smul (-1))).dot (a.cross (c.smul (-1))) = offLine a c := by
      simp only [offLine, V3.dot, V3.cross, V3.smul]; ring
    rw [e1, ← e2, ← e3]
    exact two _ _
  have near : ∀ {S : Set (V3 ℝ)}, (∃ x : ℝ, ∀ p ∈ S, offLine b (p - c) ≤ x) → ∃ x : ℝ, ∀ p ∈ S, offLine a p ≤ x := by
    rintro S ⟨x, hx⟩
    refine ⟨2 * (x / t ^ 2) + 2 * offLine a c, fun p hp => (B p).trans ?_⟩
    have := div_le_div_of_nonneg_right (hx p hp) (sq_nonneg t)
    linarith
  have back : ∀ {x : ℝ} {p : V3 ℝ}, offLine a p ≤ x → offLine b (p - c) ≤ t ^ 2 * (2 * x + 2 * offLine a c) := fun {x p} hx =>
    (A p).trans (mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg t))
  have ring' : r.ring = true → ∀ l u : ℝ, ∃ B : ℝ, ∀ p ∈ K, l ≤ height a p → height a p ≤ u → offLine a p ≤ B := fun k l u => by
    obtain ⟨x, hx⟩ := h.ring k (min (t * (l - height a c)) (t * (u - height a c))) (max (t * (l - height a c)) (t * (u - height a c)))
    obtain ⟨y, hy⟩ := near (S := {p ∈ K | l ≤ height a p ∧ height a p ≤ u}) ⟨x, fun p hp => by
      refine hx p hp.1 ?_ ?_ <;> rw [H]
      · rcases le_total 0 t with q | q
        · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_left (by linarith [hp.2.1]) q)
        · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_left (by linarith [hp.2.2]) q)
      · rcases le_total 0 t with q | q
        · exact (mul_le_mul_of_nonneg_left (by linarith [hp.2.2]) q).trans (le_max_right _ _)
        · exact (mul_le_mul_of_nonpos_left (by linarith [hp.2.1]) q).trans (le_max_left _ _)⟩
    exact ⟨y, fun p hp h1 h2 => hy p ⟨hp, h1, h2⟩⟩
  rcases lt_or_gt_of_ne t0 with n | n
  · rw [ite_eq_left n]
    -- A bound of the height from one side is one from the other.
    have hi : ∀ {x : ℝ} {p : V3 ℝ}, x ≤ height b (p - c) → height a p ≤ x / t + height a c := fun {x p} hx => by
      rw [H] at hx
      have := (le_div_iff_of_neg' n).2 hx
      linarith
    have lo : ∀ {x : ℝ} {p : V3 ℝ}, height b (p - c) ≤ x → x / t + height a c ≤ height a p := fun {x p} hx => by
      rw [H] at hx
      have := (div_le_iff_of_neg' n).2 hx
      linarith
    exact ⟨fun k => near (h.near k), ring', fun k => let ⟨x, hx⟩ := h.down k; ⟨_, fun p hp => hi (hx p hp)⟩,
      fun k => let ⟨x, hx⟩ := h.up k; ⟨_, fun p hp => lo (hx p hp)⟩,
      fun k y => let ⟨x, hx⟩ := h.downNear k _; ⟨_, fun p hp q => hi (hx p hp (back q))⟩,
      fun k y => let ⟨x, hx⟩ := h.upNear k _; ⟨_, fun p hp q => lo (hx p hp (back q))⟩⟩
  · rw [ite_eq_right n.not_gt]
    have hi : ∀ {x : ℝ} {p : V3 ℝ}, height b (p - c) ≤ x → height a p ≤ x / t + height a c := fun {x p} hx => by
      rw [H] at hx
      have := (le_div_iff₀' n).2 hx
      linarith
    have lo : ∀ {x : ℝ} {p : V3 ℝ}, x ≤ height b (p - c) → x / t + height a c ≤ height a p := fun {x p} hx => by
      rw [H] at hx
      have := (div_le_iff₀' n).2 hx
      linarith
    exact ⟨fun k => near (h.near k), ring', fun k => let ⟨x, hx⟩ := h.up k; ⟨_, fun p hp => hi (hx p hp)⟩,
      fun k => let ⟨x, hx⟩ := h.down k; ⟨_, fun p hp => lo (hx p hp)⟩,
      fun k y => let ⟨x, hx⟩ := h.upNear k _; ⟨_, fun p hp q => hi (hx p hp (back q))⟩,
      fun k y => let ⟨x, hx⟩ := h.downNear k _; ⟨_, fun p hp q => lo (hx p hp (back q))⟩⟩

/-- A vector whose cross product with `a` is zero is `a` times a number. -/
theorem parallel_real {a b : P3} (ha : a.Fit) (hb : b.Fit) (h : (!a.isZero && !b.isZero && (b.cross a).isZero) = true) :
    ∃ t : ℝ, t ≠ 0 ∧ b.real = a.real.smul t ∧ (t < 0 ↔ (b.dot a).sign < 0) := by
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨a0, b0⟩, z⟩ := h
  have a0 := dot_pos ((isZero3_eq_false ha).1 a0)
  have b0 := (isZero3_eq_false hb).1 b0
  have z := (isZero_dot (fit_cross hb ha)).1 z
  rw [real_cross hb ha] at z
  have z' : (b.real.cross a.real).x * (b.real.cross a.real).x + (b.real.cross a.real).y * (b.real.cross a.real).y +
    (b.real.cross a.real).z * (b.real.cross a.real).z = 0 := z
  have zx : (b.real.cross a.real).x = 0 := by nlinarith [mul_self_nonneg (b.real.cross a.real).x, mul_self_nonneg (b.real.cross a.real).y, mul_self_nonneg (b.real.cross a.real).z]
  have zy : (b.real.cross a.real).y = 0 := by nlinarith [mul_self_nonneg (b.real.cross a.real).x, mul_self_nonneg (b.real.cross a.real).y, mul_self_nonneg (b.real.cross a.real).z]
  have zz : (b.real.cross a.real).z = 0 := by nlinarith [mul_self_nonneg (b.real.cross a.real).x, mul_self_nonneg (b.real.cross a.real).y, mul_self_nonneg (b.real.cross a.real).z]
  have e : b.real = a.real.smul (b.real.dot a.real / a.real.dot a.real) := by
    apply V3.ext' <;> simp only [V3.smul] <;> rw [div_mul_eq_mul_div, eq_div_iff a0.ne'] <;> simp only [V3.dot, V3.cross] at zx zy zz ⊢
    · linear_combination a.real.y * zz - a.real.z * zy
    · linear_combination a.real.z * zx - a.real.x * zz
    · linear_combination a.real.x * zy - a.real.y * zx
  refine ⟨_, fun t0 => b0 ?_, e, ?_⟩
  · rw [e, t0]; simp [V3.dot, V3.smul]
  · rw [Surd.sign_neg_iff (fit_dot hb ha), real_dot hb ha, div_lt_iff₀ a0, zero_mul]

/-- What a surface about an axis `b` through `c` keeps, read along `a`: nothing where the two are not parallel, and otherwise what it keeps along `b`,
turned about where `b` points against `a`. -/
theorem Along.turned_holds {a b c : P3} (ha : a.Fit) (hb : b.Fit) {K : Set (V3 ℝ)} {r : Along}
    (h : b.real.dot b.real ≠ 0 → r.Holds (fun p => height b.real (p - c.real)) (fun p => offLine b.real (p - c.real)) K) :
    (if (!(!a.isZero && !b.isZero && (b.cross a).isZero)) = true then ({} : Along) else
      if (b.dot a).sign < 0 then { r with up := r.down, down := r.up, upNear := r.downNear, downNear := r.upNear } else r).Holds
      (height a.real) (offLine a.real) K := by
  split_ifs with h1 h2
  · exact holds_empty _ _ _
  all_goals
    have h1 : (!a.isZero && !b.isZero && (b.cross a).isZero) = true := by simpa using h1
    obtain ⟨t, t0, e, n⟩ := parallel_real ha hb h1
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h1
    have := (h ((isZero3_eq_false hb).1 h1.1.2)).moved t0 e
  · rwa [ite_eq_left (n.2 h2)] at this
  · rwa [ite_eq_right (fun k => h2 (n.1 k))] at this

/-- The squared length of a vector, by its parts along `b` and square to it. -/
theorem length_split {b : V3 ℝ} (d : V3 ℝ) : b.dot b * d.dot d = offLine b d + height b d * height b d := by
  rw [offLine, cross_sq, height]; ring

theorem Along.of_plane {a n : P3} {d : Surd} {flip : Bool} (ha : a.Fit) (hf : (Surf.plane n d).Fit) :
    (Along.of a (.plane n d, flip)).Holds (height a.real) (offLine a.real) (kept (.plane n d) flip) := by
  set m := if flip then -n else n with hm
  have fm : m.Fit := by rw [hm]; split_ifs; exacts [fit_neg3 hf.1, hf.1]
  obtain ⟨D, hD⟩ : ∃ D : ℝ, ∀ p ∈ kept (.plane n d) flip, m.real.dot p ≤ D := by
    cases flip with
    | false => exact ⟨d.val, fun p hp => by simpa [kept, plane_side, sign_nonpos_iff, sub_nonpos, hm] using hp⟩
    | true =>
      refine ⟨-d.val, fun p hp => ?_⟩
      have k : d.val < n.real.dot p := by simpa [kept, plane_side, sign_nonpos_iff, sub_nonpos] using hp
      simp only [hm, ite_true, real_neg_dot]
      linarith
  have k := real_dot fm ha
  -- Lagrange's identity for the four vectors.
  have key : ∀ p, m.real.dot a.real * height a.real p = a.real.dot a.real * m.real.dot p - (a.real.cross m.real).dot (a.real.cross p) := fun p => by
    simp only [height, V3.dot, V3.cross]; ring
  have cs : ∀ p, -(a.real.cross m.real).dot (a.real.cross p) ≤ offLine a.real m.real + offLine a.real p := fun p => by
    simp only [offLine, V3.dot]
    nlinarith [sq_nonneg ((a.real.cross m.real).x + (a.real.cross p).x), sq_nonneg ((a.real.cross m.real).y + (a.real.cross p).y),
      sq_nonneg ((a.real.cross m.real).z + (a.real.cross p).z), sq_nonneg (a.real.cross m.real).x, sq_nonneg (a.real.cross m.real).y,
      sq_nonneg (a.real.cross m.real).z, sq_nonneg (a.real.cross p).x, sq_nonneg (a.real.cross p).y, sq_nonneg (a.real.cross p).z]
  have aa : 0 ≤ a.real.dot a.real := by
    simp only [V3.dot]; nlinarith [mul_self_nonneg a.real.x, mul_self_nonneg a.real.y, mul_self_nonneg a.real.z]
  have top : ∀ p ∈ kept (.plane n d) flip, ∀ c : ℝ, offLine a.real p ≤ c →
      m.real.dot a.real * height a.real p ≤ a.real.dot a.real * D + offLine a.real m.real + c := fun p hp c hc => by
    have := mul_le_mul_of_nonneg_left (hD p hp) aa
    have := cs p
    rw [key]; linarith
  have along : (!a.isZero && !m.isZero && (m.cross a).isZero) = true → ∀ p ∈ kept (.plane n d) flip,
      m.real.dot a.real * height a.real p ≤ a.real.dot a.real * D := fun h p hp => by
    obtain ⟨t, -, e, -⟩ := parallel_real ha fm h
    have z : (a.real.cross m.real).dot (a.real.cross p) = 0 := by rw [e]; simp only [V3.dot, V3.cross, V3.smul]; ring
    have := mul_le_mul_of_nonneg_left (hD p hp) aa
    rw [key, z]; linarith
  have e : Along.of a (.plane n d, flip) =
    { up := (m.dot a).sign > 0 && (!a.isZero && !m.isZero && (m.cross a).isZero)
      down := (m.dot a).sign < 0 && (!a.isZero && !m.isZero && (m.cross a).isZero)
      upNear := (m.dot a).sign > 0
      downNear := (m.dot a).sign < 0 } := rfl
  rw [e]
  have pos : ((m.dot a).sign > 0) ↔ 0 < m.real.dot a.real := by rw [← k]; exact Surd.sign_pos_iff (fit_dot fm ha)
  have neg : ((m.dot a).sign < 0) ↔ m.real.dot a.real < 0 := by rw [← k]; exact Surd.sign_neg_iff (fit_dot fm ha)
  constructor
  · simp
  · simp
  · intro h
    rw [Bool.and_eq_true, decide_eq_true_eq, pos] at h
    exact ⟨_, fun p hp => (le_div_iff₀' h.1).2 (along h.2 p hp)⟩
  · intro h
    rw [Bool.and_eq_true, decide_eq_true_eq, neg] at h
    exact ⟨_, fun p hp => (div_le_iff_of_neg' h.1).2 (along h.2 p hp)⟩
  · intro h c
    rw [decide_eq_true_eq, pos] at h
    exact ⟨_, fun p hp q => (le_div_iff₀' h).2 (top p hp c q)⟩
  · intro h c
    rw [decide_eq_true_eq, neg] at h
    exact ⟨_, fun p hp q => (div_le_iff_of_neg' h).2 (top p hp c q)⟩

theorem Along.of_cyl {a c b : P3} {r2 : Surd} (ha : a.Fit) (hf : (Surf.cyl c b r2).Fit) :
    (Along.of a (.cyl c b r2, false)).Holds (height a.real) (offLine a.real) (kept (.cyl c b r2) false) := by
  have hb := hf.2.1
  have := Along.turned_holds (c := c) (r := { near := true }) (K := kept (.cyl c b r2) false) ha hb fun b0 => by
    refine ⟨fun _ => ⟨b.real.dot b.real * r2.val, fun p hp => ?_⟩, by simp, by simp, by simp, by simp, by simp⟩
    have k : (Surf.cyl c b r2).poly p ≤ 0 := (Spec.sideAt_cyl_nonpos c b r2 p).1 hp
    have e : (Surf.cyl c b r2).poly p = (p - c.real).dot (p - c.real) - (1 / b.dot b).val *
      (height b.real (p - c.real) * height b.real (p - c.real)) - r2.val := rfl
    rw [e, val_inv (fit_dot hb hb), real_dot hb hb] at k
    have := mul_le_mul_of_nonneg_left k (dot_pos b0).le
    have l := length_split (b := b.real) (p - c.real)
    have e2 : b.real.dot b.real * ((p - c.real).dot (p - c.real) - 1 / b.real.dot b.real * (height b.real (p - c.real) * height b.real (p - c.real)) - r2.val) =
      b.real.dot b.real * (p - c.real).dot (p - c.real) - height b.real (p - c.real) * height b.real (p - c.real) - b.real.dot b.real * r2.val := by
        field_simp
    rw [e2] at this
    linarith
  convert this using 1
  simp only [Along.of]
  cases (!a.isZero && !b.isZero && (b.cross a).isZero) <;> simp

theorem Along.of_tube {a c u w : P3} (ha : a.Fit) (hf : (Surf.tube c u w).Fit) (hp : (Surf.tube c u w).Proper) :
    (Along.of a (.tube c u w, false)).Holds (height a.real) (offLine a.real) (kept (.tube c u w) false) := by
  obtain ⟨-, hu, hw⟩ := hf
  have a0 := (linearIndependent_pair_iff u w).1 hp
  have hb := fit_cross hu hw
  obtain ⟨-, -, em, en, k1, k2⟩ := frame_real hu hw
  have := Along.turned_holds (c := c) (r := { near := true }) (K := kept (.tube c u w) false) ha hb fun b0 => by
    rw [real_cross hu hw]
    refine ⟨fun _ => ⟨2 * offLine (u.real.cross w.real) u.real + 2 * offLine (u.real.cross w.real) w.real, fun p hp => ?_⟩,
      by simp, by simp, by simp, by simp, by simp⟩
    have k : (Surf.tube c u w).poly p ≤ 0 := by simpa using kept_poly (fun _ => rfl) hp
    have e : (Surf.tube c u w).poly p = ((1 / u.dot (w.cross (u.cross w))).val * (w.cross (u.cross w)).real.dot (p - c.real)) *
      ((1 / u.dot (w.cross (u.cross w))).val * (w.cross (u.cross w)).real.dot (p - c.real)) +
      ((1 / w.dot ((u.cross w).cross u)).val * ((u.cross w).cross u).real.dot (p - c.real)) *
      ((1 / w.dot ((u.cross w).cross u)).val * ((u.cross w).cross u).real.dot (p - c.real)) - (1 : Surd).val := rfl
    rw [e, k1, k2, em, en, Surd.val_one] at k
    set A := u.real.cross w.real with hA
    set x := 1 / A.dot A * (w.real.cross A).dot (p - c.real) with hx
    set y := 1 / A.dot A * (A.cross u.real).dot (p - c.real) with hy
    -- Square to the axis, a vector is the sum of its coordinates along `u` and `w`, each times that vector.
    have sum : ∀ i : V3 ℝ → ℝ, (i = V3.x ∨ i = V3.y ∨ i = V3.z) →
        i (A.cross (p - c.real)) = x * i (A.cross u.real) + y * i (A.cross w.real) := by
      have base : ∀ d : V3 ℝ, ∀ i : V3 ℝ → ℝ, (i = V3.x ∨ i = V3.y ∨ i = V3.z) → A.dot A * i (A.cross d) =
          (w.real.cross A).dot d * i (A.cross u.real) + (A.cross u.real).dot d * i (A.cross w.real) := by
        intro d i hi
        rcases hi with rfl | rfl | rfl <;> simp only [hA, V3.dot, V3.cross] <;> ring
      intro i hi
      have := base (p - c.real) i hi
      rw [hx, hy]
      field_simp
      linear_combination this
    have x1 : x ^ 2 ≤ 1 := by nlinarith [mul_self_nonneg y]
    have y1 : y ^ 2 ≤ 1 := by nlinarith [mul_self_nonneg x]
    have one : ∀ s t : ℝ, (x * s + y * t) * (x * s + y * t) ≤ 2 * (s * s) + 2 * (t * t) := fun s t => by
      nlinarith [sq_nonneg (x * s - y * t), mul_nonneg (sub_nonneg.2 x1) (sq_nonneg s), mul_nonneg (sub_nonneg.2 y1) (sq_nonneg t)]
    have ex := sum V3.x (.inl rfl); have ey := sum V3.y (.inr (.inl rfl)); have ez := sum V3.z (.inr (.inr rfl))
    simp only [offLine, V3.dot]
    rw [ex, ey, ez]
    linarith [one (A.cross u.real).x (A.cross w.real).x, one (A.cross u.real).y (A.cross w.real).y, one (A.cross u.real).z (A.cross w.real).z]
  convert this using 1
  simp only [Along.of]
  cases (!a.isZero && !(u.cross w).isZero && ((u.cross w).cross a).isZero) <;> simp

/-- What an inequality of the second degree between the distance and the height says of the two: `ρ ≤ p + q h + s h²`. -/
theorem quadric_ring {p q s l u h ρ : ℝ} (H : ρ ≤ p + q * h + s * h ^ 2) (h1 : l ≤ h) (h2 : h ≤ u) :
    ρ ≤ |p| + |q| * (|l| + |u|) + |s| * (|l| + |u|) ^ 2 := by
  have m : |h| ≤ |l| + |u| := abs_le.2 ⟨by linarith [neg_abs_le l, abs_nonneg u], by linarith [le_abs_self u, abs_nonneg l]⟩
  have a : q * h ≤ |q| * (|l| + |u|) := (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left m (abs_nonneg _))
  have b : s * h ^ 2 ≤ |s| * (|l| + |u|) ^ 2 := (le_abs_self _).trans (by
    rw [abs_mul, abs_pow]; exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) m 2) (abs_nonneg _))
  linarith [le_abs_self p]

/-- The other way, `p + q h + s h² ≤ ρ` with `s` above zero bounds the height wherever the distance is bounded. -/
theorem quadric_near {p q s h c : ℝ} (s0 : 0 < s) (H : p + q * h + s * h ^ 2 ≤ c) : |h| ≤ (|c - p| + |q|) / s + 1 := by
  by_contra k
  have k := not_le.1 k
  set B := (|c - p| + |q|) / s with hB
  have B0 : 0 ≤ B := by positivity
  have e : s * B = |c - p| + |q| := by rw [hB]; field_simp
  have h1 : 1 < |h| := by linarith
  have a : -(|q| * |h|) ≤ q * h := by rw [← abs_mul]; exact neg_abs_le _
  have b : h ^ 2 = |h| * |h| := by rw [← sq_abs]; ring
  have c1 : c - p ≤ |c - p| := le_abs_self _
  have d : s * B * |h| < s * (|h| * |h|) := by
    have := mul_lt_mul_of_pos_left (show B * |h| < |h| * |h| by nlinarith) s0
    linarith
  rw [e] at d
  rw [b] at H
  nlinarith [mul_nonneg (abs_nonneg (c - p)) (sub_nonneg.2 h1.le)]

theorem Along.of_quad {a c b : P3} {p q s : Surd} {flip : Bool} (ha : a.Fit) (hf : (Surf.quad c b p q s).Fit) :
    (Along.of a (.quad c b p q s, flip)).Holds (height a.real) (offLine a.real) (kept (.quad c b p q s) flip) := by
  obtain ⟨-, hb, -, hq, hs⟩ := hf
  -- The polynomial, by the height in units of the axis and the distance times its length.
  have e : ∀ x : V3 ℝ, b.real.dot b.real ≠ 0 → b.real.dot b.real * (Surf.quad c b p q s).poly x = offLine b.real (x - c.real) - b.real.dot b.real *
      (p.val + q.val * (height b.real (x - c.real) / b.real.dot b.real) + s.val * (height b.real (x - c.real) / b.real.dot b.real) ^ 2) := by
    intro x b0
    have e : (Surf.quad c b p q s).poly x = (x - c.real).dot (x - c.real) - (b.dot b + s).val *
      (((1 / b.dot b).val * height b.real (x - c.real)) * ((1 / b.dot b).val * height b.real (x - c.real))) -
        q.val * ((1 / b.dot b).val * height b.real (x - c.real)) - p.val := rfl
    rw [e, val_inv (fit_dot hb hb), Surd.val_add, real_dot hb hb]
    have l := length_split (b := b.real) (x - c.real)
    field_simp
    linear_combination (b.real.dot b.real) * l
  have S := Surd.sign_pos_iff hs; have S' := Surd.sign_neg_iff hs; have Q := Surd.sign_pos_iff hq; have Q' := Surd.sign_neg_iff hq
  have Z := Surd.isZero_spec hs; have Z' := Surd.isZero_spec hq
  cases flip with
  | false =>
    have := Along.turned_holds (c := c) (r := { near := s.isZero && q.isZero, ring := true, up := s.isZero && q.sign < 0, down := s.isZero && q.sign > 0 })
        (K := kept (.quad c b p q s) false) ha hb fun b0 => by
      have B := dot_pos b0
      have k : ∀ x ∈ kept (.quad c b p q s) false, offLine b.real (x - c.real) / b.real.dot b.real ≤
          p.val + q.val * (height b.real (x - c.real) / b.real.dot b.real) + s.val * (height b.real (x - c.real) / b.real.dot b.real) ^ 2 := fun x hx => by
        have k : (Surf.quad c b p q s).poly x ≤ 0 := by simpa using kept_poly (fun _ => rfl) hx
        have := mul_nonpos_of_nonneg_of_nonpos B.le k
        rw [e x b0] at this
        rw [div_le_iff₀' B]; linarith
      have o : ∀ x, 0 ≤ offLine b.real (x - c.real) / b.real.dot b.real := fun x => div_nonneg (offLine_nonneg _ _) B.le
      refine ⟨fun h => ?_, fun _ l u => ?_, fun h => ?_, fun h => ?_, by simp, by simp⟩
      · simp only [Bool.and_eq_true, Z, Z'] at h
        refine ⟨b.real.dot b.real * p.val, fun x hx => ?_⟩
        have := k x hx
        rw [h.1, h.2] at this
        exact (div_le_iff₀' B).1 (by linarith)
      · refine ⟨_, fun x hx h1 h2 => (div_le_iff₀' B).1 (quadric_ring (k x hx) (div_le_div_of_nonneg_right h1 B.le) (div_le_div_of_nonneg_right h2 B.le))⟩
      · simp only [Bool.and_eq_true, Z, decide_eq_true_eq, Q'] at h
        refine ⟨b.real.dot b.real * (-p.val / q.val), fun x hx => (div_le_iff₀' B).1 ?_⟩
        have := k x hx; have := o x
        rw [h.1] at *
        rw [le_div_iff_of_neg h.2]; linarith
      · simp only [Bool.and_eq_true, Z, decide_eq_true_eq, gt_iff_lt, Q] at h
        refine ⟨b.real.dot b.real * (-p.val / q.val), fun x hx => (le_div_iff₀' B).1 ?_⟩
        have := k x hx; have := o x
        rw [h.1] at *
        rw [div_le_iff₀ h.2]; linarith
    exact this
  | true =>
    have := Along.turned_holds (c := c) (r := { upNear := s.sign > 0 || s.isZero && q.sign > 0, downNear := s.sign > 0 || s.isZero && q.sign < 0 })
        (K := kept (.quad c b p q s) true) ha hb fun b0 => by
      have B := dot_pos b0
      have k : ∀ x ∈ kept (.quad c b p q s) true, ∀ y, offLine b.real (x - c.real) ≤ y →
          p.val + q.val * (height b.real (x - c.real) / b.real.dot b.real) + s.val * (height b.real (x - c.real) / b.real.dot b.real) ^ 2 ≤
            y / b.real.dot b.real := fun x hx y hy => by
        have k : 0 < (Surf.quad c b p q s).poly x := by simpa using kept_poly (fun _ => rfl) hx
        have := mul_pos B k
        rw [e x b0] at this
        rw [le_div_iff₀' B]; linarith
      refine ⟨by simp, by simp, by simp, by simp, fun h y => ?_, fun h y => ?_⟩
      · simp only [Bool.or_eq_true, Bool.and_eq_true, Z, decide_eq_true_eq, gt_iff_lt, Q, S] at h
        rcases h with h | h
        · exact ⟨_, fun x hx hy => (div_le_iff₀' B).1 ((le_abs_self _).trans (quadric_near h (k x hx y hy)))⟩
        · refine ⟨b.real.dot b.real * ((y / b.real.dot b.real - p.val) / q.val), fun x hx hy => (div_le_iff₀' B).1 ?_⟩
          have := k x hx y hy
          rw [h.1] at this
          rw [le_div_iff₀ h.2]; linarith
      · simp only [Bool.or_eq_true, Bool.and_eq_true, Z, decide_eq_true_eq, gt_iff_lt, Q', S] at h
        rcases h with h | h
        · exact ⟨_, fun x hx hy => (le_div_iff₀' B).1 ((neg_le_of_abs_le (quadric_near h (k x hx y hy))))⟩
        · refine ⟨b.real.dot b.real * ((y / b.real.dot b.real - p.val) / q.val), fun x hx hy => (le_div_iff₀' B).1 ?_⟩
          have := k x hx y hy
          rw [h.1] at this
          rw [div_le_iff_of_neg h.2]; linarith
    exact this

theorem Along.of_cone {a c b : P3} {k2 : Surd} {flip : Bool} (ha : a.Fit) (hf : (Surf.cone c b k2).Fit) (hp : (Surf.cone c b k2).Proper) :
    (Along.of a (.cone c b k2, flip)).Holds (height a.real) (offLine a.real) (kept (.cone c b k2) flip) := by
  obtain ⟨-, hb, hk⟩ := hf
  have k0 : 0 < k2.val := hp.2
  have f1 : (1 : Surd).Fit := Surd.fit_ofRat 1
  have e : ∀ x : V3 ℝ, b.real.dot b.real ≠ 0 → b.real.dot b.real * (Surf.cone c b k2).poly x = offLine b.real (x - c.real) -
      k2.val * height b.real (x - c.real) ^ 2 := by
    intro x b0
    have e : (Surf.cone c b k2).poly x = (x - c.real).dot (x - c.real) - ((1 + k2) / b.dot b).val *
      (height b.real (x - c.real) * height b.real (x - c.real)) := rfl
    rw [e, (Surd.div_spec (Surd.add_fit f1 hk).1 (fit_dot hb hb)).2, real_dot hb hb, Surd.val_add, Surd.val_one]
    have l := length_split (b := b.real) (x - c.real)
    field_simp
    linear_combination l
  cases flip with
  | false =>
    have := Along.turned_holds (c := c) (r := { ring := true, down := true }) (K := kept (.cone c b k2) false) ha hb fun b0 => by
      have B := dot_pos b0
      refine ⟨by simp, fun _ l u => ?_, by simp, fun _ => ⟨0, fun x hx => ?_⟩, by simp, by simp⟩
      · refine ⟨_, fun x hx h1 h2 => quadric_ring (p := 0) (q := 0) (s := k2.val) ?_ h1 h2⟩
        have := mul_nonpos_of_nonneg_of_nonpos B.le ((Spec.sideAt_cone_nonpos c b k2 x).1 hx).2
        rw [e x b0] at this
        linarith
      · exact not_lt.1 ((Spec.sideAt_cone_nonpos c b k2 x).1 hx).1
    exact this
  | true =>
    have := Along.turned_holds (c := c) (r := { upNear := true }) (K := kept (.cone c b k2) true) ha hb fun b0 => by
      have B := dot_pos b0
      refine ⟨by simp, by simp, by simp, by simp, fun _ y => ⟨(|y - 0| + |(0 : ℝ)|) / k2.val + 1, fun x hx hy => ?_⟩, by simp⟩
      have hx : ¬ (Surf.cone c b k2).sideAt x ≤ 0 := by simpa [kept] using hx
      rw [Spec.sideAt_cone_nonpos, not_and_or, not_not, not_le] at hx
      rcases hx with hx | hx
      · have : height b.real (x - c.real) < 0 := hx
        have : 0 ≤ (|y - 0| + |(0 : ℝ)|) / k2.val := by positivity
        linarith
      · have := mul_pos B hx
        rw [e x b0] at this
        exact (le_abs_self _).trans (quadric_near k0 (by linarith))
    exact this

/-- What the kernel reads of a side of a proper surface along a direction is so. -/
theorem Along.of_spec {a : P3} (ha : a.Fit) {s : Surf} {flip : Bool} (hf : s.Fit) (hp : s.Proper) :
    (Along.of a (s, flip)).Holds (height a.real) (offLine a.real) (kept s flip) := by
  cases s with
  | plane n d => exact of_plane ha hf
  | cyl c b r2 =>
    cases flip
    · exact of_cyl ha hf
    · exact holds_empty _ _ _
  | tube c u w =>
    cases flip
    · exact of_tube ha hf hp
    · exact holds_empty _ _ _
  | cone c b k2 => exact of_cone ha hf hp
  | quad c b p q s => exact of_quad ha hf
  | husk | plate | eave | bead | spun | lathe => exact hp.elim
  | _ => exact holds_empty _ _ _

/-! ### The test of an end of a part -/

/-- Proper sides are not slopes round an ellipse, so `ended` adds nothing to them. -/
theorem ended_eq {sides : List (Surf × Bool)} (hp : ∀ s ∈ sides, s.1.Proper) : ended sides = sides := by
  refine (congrArg (sides ++ ·) (List.filterMap_eq_nil_iff.2 ?_)).trans (List.append_nil _)
  rintro ⟨s, flip⟩ hs
  have := hp _ hs
  cases s
  case eave => exact this.elim
  all_goals rfl

/-- The points of a set lie in each half-space of the planes among the sides that keep them. -/
theorem halvesOf_kept {sides : List (Surf × Bool)} (hf : ∀ s ∈ sides, s.1.Fit) {S : Set (V3 ℝ)} (hS : ∀ s ∈ sides, S ⊆ kept s.1 s.2) :
    ∀ x ∈ S, ∀ r ∈ halvesOf sides, r.1.Fit ∧ r.2.Fit ∧ r.1.real.dot x ≤ r.2.val := fun x hx =>
  halvesOf_holds (box := none) hf (p := WithLp.toLp 2 (toR3 x)) fun s hs => by
    have := hS s hs hx
    obtain ⟨s, flip⟩ := s
    cases flip <;> simpa [kept, Surf.points, coords, toR3] using this

/-- A limit of their directions is in the half-spaces moved to the origin. -/
theorem Limit.halves {S : Set (V3 ℝ)} {r : V3 ℝ} (h : Limit S r) {n : V3 ℝ} {d : ℝ} (H : ∀ x ∈ S, n.dot x ≤ d) : n.dot r ≤ 0 := by
  have := h.le (fun v s => n.dot v - d * s) (by coord_simp; fun_prop) fun p hp s hs => by
    have := mul_le_mul_of_nonneg_left (H p hp) hs.le
    simp only [V3.dot, V3.smul] at this ⊢
    linarith
  simpa using this

theorem square_le {l u y : ℝ} (h1 : l ≤ y) (h2 : y ≤ u) : y * y ≤ (|l| + |u|) ^ 2 := by
  have : |y| ≤ |l| + |u| := abs_le.2 ⟨by linarith [neg_abs_le l, abs_nonneg u], by linarith [le_abs_self u, abs_nonneg l]⟩
  calc y * y = |y| ^ 2 := by rw [sq_abs]; ring
    _ ≤ _ := pow_le_pow_left₀ (abs_nonneg _) this 2

/-- A vector along `a` that is not zero lies on one of its two sides. -/
theorem along_split {a r : V3 ℝ} (_a0 : 0 < a.dot a) (h : (a.cross r).dot (a.cross r) ≤ 0) (n : V3 ℝ) :
    n.dot r * a.dot a = a.dot r * n.dot a := by
  have h : (a.cross r).x * (a.cross r).x + (a.cross r).y * (a.cross r).y + (a.cross r).z * (a.cross r).z ≤ 0 := h
  have zx : (a.cross r).x = 0 := by nlinarith [mul_self_nonneg (a.cross r).x, mul_self_nonneg (a.cross r).y, mul_self_nonneg (a.cross r).z]
  have zy : (a.cross r).y = 0 := by nlinarith [mul_self_nonneg (a.cross r).x, mul_self_nonneg (a.cross r).y, mul_self_nonneg (a.cross r).z]
  have zz : (a.cross r).z = 0 := by nlinarith [mul_self_nonneg (a.cross r).x, mul_self_nonneg (a.cross r).y, mul_self_nonneg (a.cross r).z]
  have : n.dot r * a.dot a - a.dot r * n.dot a = (a.cross r).x * (n.z * a.y - n.y * a.z) + (a.cross r).y * (n.x * a.z - n.z * a.x) +
      (a.cross r).z * (n.y * a.x - n.x * a.y) := by
    simp only [V3.dot, V3.cross]; ring
  rw [zx, zy, zz] at this
  linarith

theorem boundedAlong_spec {sides : List (Surf × Bool)} (hf : ∀ s ∈ sides, s.1.Fit) (hp : ∀ s ∈ sides, s.1.Proper) {a : P3} (ha : a.Fit)
    (a0 : a.real.dot a.real ≠ 0) (h : boundedAlong sides a = true) {S : Set (V3 ℝ)} (hS : ∀ s ∈ sides, S ⊆ kept s.1 s.2) :
    ∃ B : ℝ, ∀ p ∈ S, p.dot p ≤ B := by
  have H : ∀ s ∈ sides, (Along.of a s).Holds (height a.real) (offLine a.real) (kept s.1 s.2) := fun s hs => Along.of_spec ha (hf s hs) (hp s hs)
  -- A bound of the height and of the distance bounds the length.
  have fin : (∃ B : ℝ, ∀ p ∈ S, offLine a.real p ≤ B) → (∃ B : ℝ, ∀ p ∈ S, height a.real p ≤ B) → (∃ B : ℝ, ∀ p ∈ S, B ≤ height a.real p) →
      ∃ B : ℝ, ∀ p ∈ S, p.dot p ≤ B := by
    rintro ⟨B, hB⟩ ⟨u, hu⟩ ⟨l, hl⟩
    refine ⟨(B + (|l| + |u|) ^ 2) / a.real.dot a.real, fun p hp => (le_div_iff₀' (dot_pos a0)).2 ?_⟩
    rw [length_split]
    exact add_le_add (hB p hp) (square_le (hl p hp) (hu p hp))
  simp only [boundedAlong, Bool.or_eq_true, Bool.and_eq_true, List.any_map, List.any_eq_true, Function.comp_apply] at h
  rcases h with ⟨⟨⟨s, hs, n⟩, ⟨t, ht, u⟩⟩, ⟨q, hq, d⟩⟩ | ⟨⟨⟨s, hs, n⟩, ⟨t, ht, u⟩⟩, ⟨q, hq, d⟩⟩
  · obtain ⟨B, hB⟩ := (H s hs).near n
    refine fin ⟨B, fun p hp => hB p (hS s hs hp)⟩ ?_ ?_
    · rcases u with u | u
      · obtain ⟨x, hx⟩ := (H t ht).up u
        exact ⟨x, fun p hp => hx p (hS t ht hp)⟩
      · obtain ⟨x, hx⟩ := (H t ht).upNear u B
        exact ⟨x, fun p hp => hx p (hS t ht hp) (hB p (hS s hs hp))⟩
    · rcases d with d | d
      · obtain ⟨x, hx⟩ := (H q hq).down d
        exact ⟨x, fun p hp => hx p (hS q hq hp)⟩
      · obtain ⟨x, hx⟩ := (H q hq).downNear d B
        exact ⟨x, fun p hp => hx p (hS q hq hp) (hB p (hS s hs hp))⟩
  · obtain ⟨x, hx⟩ := (H t ht).up u
    obtain ⟨y, hy⟩ := (H q hq).down d
    obtain ⟨B, hB⟩ := (H s hs).ring n y x
    exact fin ⟨B, fun p hp => hB p (hS s hs hp) (hy p (hS q hq hp)) (hx p (hS t ht hp))⟩ ⟨x, fun p hp => hx p (hS t ht hp)⟩
      ⟨y, fun p hp => hy p (hS q hq hp)⟩

/-- The axes that the sides of proper surfaces give are fit and not zero. -/
theorem axesOf_spec {sides : List (Surf × Bool)} (hf : ∀ s ∈ sides, s.1.Fit) (hp : ∀ s ∈ sides, s.1.Proper) :
    ∀ a ∈ axesOf sides, a.Fit ∧ a.real.dot a.real ≠ 0 := by
  intro a ha
  simp only [axesOf, List.mem_filterMap] at ha
  obtain ⟨⟨s, flip⟩, hs, e⟩ := ha
  have hf := hf _ hs
  have hp := hp _ hs
  cases s <;> simp only [Option.some.injEq, reduceCtorEq] at e
  all_goals first
    | exact hp.elim
    | (subst e
       first
       | exact ⟨hf.2.1, (toSpace_ne_zero_iff _).1 hp.1⟩
       | exact ⟨fit_cross hf.2.1 hf.2.2, by rw [real_cross hf.2.1 hf.2.2]; exact (linearIndependent_pair_iff _ _).1 hp⟩)

theorem endsWithin_spec {sides : List (Surf × Bool)} (hf : ∀ s ∈ sides, s.1.Fit) (hp : ∀ s ∈ sides, s.1.Proper)
    (h : endsWithin sides = true) {S : Set (V3 ℝ)} (hS : ∀ s ∈ sides, S ⊆ kept s.1 s.2) {r : V3 ℝ} (hr : Limit S r) : r.dot r = 0 := by
  obtain ⟨⟨s, flip⟩, hs, h⟩ := List.any_eq_true.1 (show sides.any _ = true from h)
  have hfs := hf _ hs
  have hps := hp _ hs
  cases s <;> cases flip
  all_goals try exact absurd (show false = true from h) Bool.false_ne_true
  case lathe.false => exact hps.elim
  case wall.false c v w b =>
  have h : (boundedAbove ((w.cross (v.cross w)).smul (v.dot (w.cross (v.cross w)))) (halvesOf sides) &&
    (halvesOf sides).any (fun (n, _) => (n.dot (v.cross w)).sign > 0) &&
      (halvesOf sides).any fun (n, _) => (n.dot (v.cross w)).sign < 0) = true := h
  obtain ⟨hc, hv, hw, hb⟩ := hfs
  have a0 := (linearIndependent_pair_iff v w).1 hps
  obtain ⟨fm, fn, em, en, k1, k2⟩ := frame_real hv hw
  have fa := fit_cross hv hw
  have ea := real_cross hv hw
  have rows := halvesOf_kept hf hS
  have fit : ∀ q ∈ halvesOf sides, q.1.Fit ∧ q.2.Fit := by
    obtain ⟨p, s, hp, -⟩ := hr
    exact fun q hq => ⟨(rows _ (hp 0) q hq).1, (rows _ (hp 0) q hq).2.1⟩
  simp only [Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h1, ⟨n1, m1, s1⟩⟩, ⟨n2, m2, s2⟩⟩ := h
  have vm : (v.dot (w.cross (v.cross w))).val = (v.real.cross w.real).dot (v.real.cross w.real) := by
    rw [real_dot hv fm, em, (frame_dot _ _).1]
  obtain ⟨B, hB⟩ := boundedAbove_spec (fit_smul (fit_dot hv fm) fm) fit h1
  have hB := fun x hx => hB x fun q hq => (rows x hx q hq).2.2
  set A := (v.real.cross w.real).dot (v.real.cross w.real) with hA
  have A0 : 0 < A := dot_pos a0
  set m := w.real.cross (v.real.cross w.real)
  set n := (v.real.cross w.real).cross v.real
  -- The coordinate `X` lies between zero and a bound, and so `Y`, whose square is at most `X (X + b)²`.
  have low : ∀ x ∈ S, 0 ≤ 1 / A * m.dot (x - c.real) ∧ (1 / A * n.dot (x - c.real)) ^ 2 ≤ 1 / A * m.dot (x - c.real) *
      (1 / A * m.dot (x - c.real) + b.val) ^ 2 := fun x hx => by
    have k : (Surf.wall c v w b).sideAt x ≤ 0 := by simpa [kept] using hS _ hs hx
    have e : (Surf.wall c v w b).sideAt x = if (1 / v.dot (w.cross (v.cross w))).val * (w.cross (v.cross w)).real.dot (x - c.real) < 0 then 1 else
      SignType.sign (((1 / w.dot ((v.cross w).cross v)).val * ((v.cross w).cross v).real.dot (x - c.real)) *
        ((1 / w.dot ((v.cross w).cross v)).val * ((v.cross w).cross v).real.dot (x - c.real)) -
        (1 / v.dot (w.cross (v.cross w))).val * (w.cross (v.cross w)).real.dot (x - c.real) *
        (((1 / v.dot (w.cross (v.cross w))).val * (w.cross (v.cross w)).real.dot (x - c.real) + b.val) *
          ((1 / v.dot (w.cross (v.cross w))).val * (w.cross (v.cross w)).real.dot (x - c.real) + b.val))) := rfl
    rw [e, k1, k2, em, en] at k
    split_ifs at k with q
    · exact absurd k (by decide)
    · rw [sign_nonpos_iff] at k
      exact ⟨not_lt.1 q, by linarith⟩
  have high : ∀ x ∈ S, 1 / A * m.dot (x - c.real) ≤ 1 / A * (B / A - m.dot c.real) := fun x hx => by
    have := hB x hx
    rw [real_smul (fit_dot hv fm) fm, vm, em] at this
    have e : (m.smul A).dot x = A * m.dot x := by simp only [V3.dot, V3.smul]; ring
    rw [e] at this
    have := (le_div_iff₀' A0).2 this
    refine mul_le_mul_of_nonneg_left ?_ (one_div_pos.2 A0).le
    have e : m.dot (x - c.real) = m.dot x - m.dot c.real := by coord_simp; ring
    rw [e]; linarith
  set M := 1 / A * (B / A - m.dot c.real)
  -- So neither grows with the distance, and the direction is along the axis.
  have mr : m.dot r = 0 := by
    have l := hr.le (fun x s => (1 / A * m.dot (x - c.real.smul s)) ^ 2 - (M * s) ^ 2) (by coord_simp; fun_prop) fun p hp s hs => by
      rw [dot_smul_sub]
      have h1 := (low p hp).1; have h2 := high p hp
      have e : 1 / A * (s * m.dot (p - c.real)) = s * (1 / A * m.dot (p - c.real)) := by ring
      rw [e]
      have : (1 / A * m.dot (p - c.real)) ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ h1 h2 2
      nlinarith [mul_le_mul_of_nonneg_left this (sq_nonneg s)]
    simp only [sub_zero_smul, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero] at l
    exact (mul_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm l (sq_nonneg _)))).resolve_left (one_div_pos.2 A0).ne'
  have nr : n.dot r = 0 := by
    have l := hr.le (fun x s => (1 / A * n.dot (x - c.real.smul s)) ^ 2 - M * (M + |b.val|) ^ 2 * s ^ 2) (by coord_simp; fun_prop) fun p hp s hs => by
      rw [dot_smul_sub]
      obtain ⟨h1, h3⟩ := low p hp; have h2 := high p hp
      have e : 1 / A * (s * n.dot (p - c.real)) = s * (1 / A * n.dot (p - c.real)) := by ring
      rw [e]
      set X := 1 / A * m.dot (p - c.real)
      have : (X + b.val) ^ 2 ≤ (M + |b.val|) ^ 2 := sq_le_sq' (by linarith [neg_abs_le b.val, abs_nonneg b.val]) (by linarith [le_abs_self b.val])
      have : X * (X + b.val) ^ 2 ≤ M * (M + |b.val|) ^ 2 := mul_le_mul h2 this (sq_nonneg _) (h1.trans h2)
      have := mul_le_mul_of_nonneg_left (h3.trans this) (sq_nonneg s)
      linarith
    simp only [sub_zero_smul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, sub_zero] at l
    exact (mul_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm l (sq_nonneg _)))).resolve_left (one_div_pos.2 A0).ne'
  have z := (cross_zero a0 mr nr).le
  -- One half-space cuts off one way along it, and one the other.
  have g1 := hr.halves fun x hx => (rows x hx n1 m1).2.2
  have g2 := hr.halves fun x hx => (rows x hx n2 m2).2.2
  rw [gt_iff_lt, Surd.sign_pos_iff (fit_dot (fit n1 m1).1 fa), real_dot (fit n1 m1).1 fa, ea] at s1
  rw [Surd.sign_neg_iff (fit_dot (fit n2 m2).1 fa), real_dot (fit n2 m2).1 fa, ea] at s2
  have e1 := along_split A0 z n1.1.real
  have e2 := along_split A0 z n2.1.real
  have k1 : (v.real.cross w.real).dot r ≤ 0 := by
    by_contra k
    have := mul_pos (not_le.1 k) s1
    have := mul_nonpos_of_nonpos_of_nonneg g1 A0.le
    linarith
  have k2 : 0 ≤ (v.real.cross w.real).dot r := by
    by_contra k
    have := mul_pos_of_neg_of_neg (not_le.1 k) s2
    have := mul_nonpos_of_nonpos_of_nonneg g2 A0.le
    linarith
  have := along_split A0 z r
  rw [le_antisymm k1 k2, zero_mul] at this
  exact (mul_eq_zero.1 this).resolve_right A0.ne'

theorem saddleBy_spec {sides : List (Surf × Bool)} (hf : ∀ s ∈ sides, s.1.Fit) (hp : ∀ s ∈ sides, s.1.Proper)
    (h : saddleBy sides = true) {S : Set (V3 ℝ)} (hS : ∀ s ∈ sides, S ⊆ kept s.1 s.2) {r : V3 ℝ} (hr : Limit S r) : r.dot r = 0 := by
  simp only [saddleBy, List.any_eq_true] at h
  obtain ⟨⟨s, flip⟩, hs, h⟩ := h
  have hfs := hf _ hs
  have hps := hp _ hs
  cases s <;> simp only [Bool.false_eq_true] at h
  case saddle c u v w =>
  obtain ⟨hc, hu, hv, hw⟩ := hfs
  have d0 := (linearIndependent_triple_iff u v w).1 hps
  obtain ⟨-, -, ek⟩ := shares_real hu hv hw
  have e1 := real_cross hv hw; have e2 := real_cross hw hu; have e3 := real_cross hu hv
  have rows := halvesOf_kept hf hS
  have fit : ∀ q ∈ halvesOf sides, q.1.Fit ∧ q.2.Fit := by
    obtain ⟨p, s, hp, -⟩ := hr
    exact fun q hq => ⟨(rows _ (hp 0) q hq).1, (rows _ (hp 0) q hq).2.1⟩
  -- The three coordinates that the saddle is drawn in.
  set K := 1 / u.real.dot (v.real.cross w.real) with hK
  let at_ : V3 ℝ → V3 ℝ := fun d => ⟨K * (v.real.cross w.real).dot d, K * (w.real.cross u.real).dot d, K * (u.real.cross v.real).dot d⟩
  have sum : ∀ n d : V3 ℝ, n.dot d = n.dot u.real * (at_ d).x + n.dot v.real * (at_ d).y + n.dot w.real * (at_ d).z := fun n d => by
    rw [shares_sum d0 n d]; ring
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨hx, hy⟩, hz⟩ := h
  set R := (halvesOf sides).map fun (n, d) => (vec (n.dot u) (n.dot v) (n.dot w), d - n.dot c) with hR
  have fR : ∀ q ∈ R, q.1.Fit ∧ q.2.Fit := fun q hq => by
    obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hq
    exact ⟨⟨fit_dot (fit n hn).1 hu, fit_dot (fit n hn).1 hv, fit_dot (fit n hn).1 hw⟩, (Surd.sub_fit (fit n hn).2 (fit_dot (fit n hn).1 hc)).1⟩
  have val : ∀ n ∈ halvesOf sides, ∀ d, (vec (n.1.dot u) (n.1.dot v) (n.1.dot w)).real.dot (at_ d) = n.1.real.dot d := fun n hn d => by
    rw [sum n.1.real d]
    simp only [V3.dot, V3.real, vec]
    have h1 := real_dot (fit n hn).1 hu; have h2 := real_dot (fit n hn).1 hv; have h3 := real_dot (fit n hn).1 hw
    simp only [V3.dot, V3.real] at h1 h2 h3
    rw [h1, h2, h3]
  have pts : ∀ x ∈ S, ∀ q ∈ R, q.1.real.dot (at_ (x - c.real)) ≤ q.2.val := fun x hx q hq => by
    obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hq
    have := (rows x hx n hn).2.2
    rw [val n hn, Surd.val_sub, real_dot (fit n hn).1 hc]
    have e : n.1.real.dot (x - c.real) = n.1.real.dot x - n.1.real.dot c.real := by coord_simp; ring
    rw [e]; linarith
  have dir : ∀ q ∈ R, q.1.real.dot (at_ r) ≤ 0 := fun q hq => by
    obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hq
    rw [val n hn]
    exact hr.halves fun x hx => (rows x hx n hn).2.2
  have dx : ∀ n x : V3 ℝ, n.y = 0 → n.z = 0 → n.dot x = n.x * x.x := fun n x u w => by simp only [V3.dot]; rw [u, w]; ring
  have dy : ∀ n x : V3 ℝ, n.z = 0 → n.x = 0 → n.dot x = n.y * x.y := fun n x u w => by simp only [V3.dot]; rw [u, w]; ring
  have dz : ∀ n x : V3 ℝ, n.x = 0 → n.y = 0 → n.dot x = n.z * x.z := fun n x u w => by simp only [V3.dot]; rw [u, w]; ring
  have x0 := signBounded_dir coord_x coord_y coord_z dx fR hx dir
  have y0 := signBounded_dir coord_y coord_z coord_x dy fR hy dir
  obtain ⟨a1, b1, B1⟩ := signBounded_spec coord_x coord_y coord_z dx fR hx
  obtain ⟨a2, b2, B2⟩ := signBounded_spec coord_y coord_z coord_x dy fR hy
  -- The product of the first two is bounded, and so the third on the saddle's side.
  have side : (if flip then -1 else 1) * (at_ r).z ≤ 0 := by
    have l := hr.halves (n := (u.real.cross v.real).smul ((if flip then -1 else 1) * K))
      (d := (|a1| + |b1|) ^ 2 + (|a2| + |b2|) ^ 2 + (if flip then -1 else 1) * K * (u.real.cross v.real).dot c.real) fun x hx => by
      have k := kept_poly (fun _ => rfl) (hS _ hs hx)
      have e : (Surf.saddle c u v w).poly x = (1 / u.dot (v.cross w)).val * (u.cross v).real.dot (x - c.real) -
        (1 / u.dot (v.cross w)).val * (v.cross w).real.dot (x - c.real) * ((1 / u.dot (v.cross w)).val * (w.cross u).real.dot (x - c.real)) := rfl
      have k : if flip then 0 < (Surf.saddle c u v w).poly x else (Surf.saddle c u v w).poly x ≤ 0 := k
      rw [e, ek, e1, e2, e3] at k
      have p1 := B1 _ (pts x hx); have p2 := B2 _ (pts x hx)
      have q1 := square_le p1.1 p1.2; have q2 := square_le p2.1 p2.2
      change K * (v.real.cross w.real).dot (x - c.real) * (K * (v.real.cross w.real).dot (x - c.real)) ≤ _ at q1
      change K * (w.real.cross u.real).dot (x - c.real) * (K * (w.real.cross u.real).dot (x - c.real)) ≤ _ at q2
      set X := K * (v.real.cross w.real).dot (x - c.real)
      set Y := K * (w.real.cross u.real).dot (x - c.real)
      have e4 : ((u.real.cross v.real).smul ((if flip then -1 else 1) * K)).dot x =
          (if flip then -1 else 1) * (K * (u.real.cross v.real).dot (x - c.real)) + (if flip then -1 else 1) * K * (u.real.cross v.real).dot c.real := by
        coord_simp; ring
      rw [e4]
      cases flip
      · simp only [Bool.false_eq_true, ite_false] at k ⊢
        nlinarith [sq_nonneg (X - Y), mul_self_nonneg X, mul_self_nonneg Y]
      · simp only [ite_true] at k ⊢
        nlinarith [sq_nonneg (X + Y), mul_self_nonneg X, mul_self_nonneg Y]
    refine le_of_eq_of_le ?_ l
    simp only [at_, V3.dot, V3.smul]; ring
  have f0 : (0 : Surd).Fit := Surd.fit_ofRat 0
  have f1 : (1 : Surd).Fit := Surd.fit_ofRat 1
  have fn : (-1 : Surd).Fit := (Surd.neg_fit f1).1
  have z0 := signBounded_dir coord_z coord_x coord_y dz (x := at_ r) (fun q hq => by
    rcases List.mem_cons.1 hq with rfl | hq
    · exact ⟨⟨f0, f0, by dsimp only; split_ifs <;> assumption⟩, f0⟩
    · exact fR q hq) hz (fun q hq => by
    rcases List.mem_cons.1 hq with rfl | hq
    · refine le_of_eq_of_le ?_ side
      cases flip <;> simp [V3.dot, V3.real, vec, Surd.val_neg, Surd.val_one, Surd.val_nil]
    · exact dir q hq)
  rw [sum r r, x0, y0, z0]
  ring

/-- The points inside a cone and outside a steeper one open to the same side leave no direction. -/
theorem coned_spec {sides : List (Surf × Bool)} (hf : ∀ s ∈ sides, s.1.Fit) (hp : ∀ s ∈ sides, s.1.Proper)
    (h : coned sides = true) {S : Set (V3 ℝ)} (hS : ∀ s ∈ sides, S ⊆ kept s.1 s.2) {r : V3 ℝ} (hr : Limit S r) : r.dot r = 0 := by
  obtain ⟨⟨s, flip⟩, hs, h⟩ := List.any_eq_true.1 (show sides.any _ = true from h)
  have hfs := hf _ hs
  have hps := hp _ hs
  cases s
  all_goals try exact absurd (show false = true from h) Bool.false_ne_true
  case cone c a k =>
    rw [Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨rfl, h⟩ := h
    obtain ⟨⟨t, flip⟩, ht, h⟩ := List.any_eq_true.1 h
    have hft := hf _ ht
    have hpt := hp _ ht
    cases t
    all_goals try exact absurd (show false = true from h) Bool.false_ne_true
    case cone c' b l =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨rfl, z⟩, p⟩, q⟩ := h
      obtain ⟨-, fa, fk⟩ := hfs
      obtain ⟨-, fb, fl⟩ := hft
      have a0 : 0 < a.real.dot a.real := dot_pos ((toSpace_ne_zero_iff a).1 hps.1)
      have b0 : 0 < b.real.dot b.real := dot_pos ((toSpace_ne_zero_iff b).1 hpt.1)
      have k0 : 0 < k.val := hps.2
      have p := (Surd.sign_pos_iff (fit_dot fa fb)).1 p
      rw [real_dot fa fb] at p
      have q := (Surd.sign_pos_iff (Surd.sub_fit fl fk).1).1 q
      rw [Surd.val_sub] at q
      have z := (isZero_dot (fit_cross fa fb)).1 z
      rw [real_cross fa fb] at z
      -- The polynomial of a cone, times the squared length of its axis.
      have form : ∀ {c a : P3} {k : Surd}, a.Fit → k.Fit → 0 < a.real.dot a.real → ∀ x, a.real.dot a.real * (Surf.cone c a k).poly x =
          a.real.dot a.real * (x - c.real).dot (x - c.real) - (1 + k.val) * a.real.dot (x - c.real) ^ 2 := fun {c a k} fa fk a0 x => by
        have e : (Surf.cone c a k).poly x = (x - c.real).dot (x - c.real) - ((1 + k) / a.dot a).val *
          (a.real.dot (x - c.real) * a.real.dot (x - c.real)) := rfl
        rw [e, (Surd.div_spec (Surd.add_fit (show (1 : Surd).Fit from Surd.fit_ofRat 1) fk).1 (fit_dot fa fa)).2, real_dot fa fa, Surd.val_add,
          show (1 : Surd).val = 1 from Surd.val_one]
        field_simp
      have i1 : 0 ≤ a.real.dot r := by
        have := hr.le (fun x s => -a.real.dot (x - c.real.smul s)) (by coord_simp; fun_prop) fun x hx s s0 => by
          have k := ((Spec.sideAt_cone_nonpos c a k x).1 (by simpa [kept] using hS _ hs hx)).1
          have k : 0 ≤ a.real.dot (x - c.real) := not_lt.1 k
          rw [dot_smul_sub]
          have := mul_nonneg s0.le k
          linarith
        simpa [sub_zero_smul] using this
      have i2 : a.real.dot a.real * r.dot r - (1 + k.val) * a.real.dot r ^ 2 ≤ 0 := by
        have := hr.le (fun x s => a.real.dot a.real * (x - c.real.smul s).dot (x - c.real.smul s) - (1 + k.val) * a.real.dot (x - c.real.smul s) ^ 2)
          (by coord_simp; fun_prop) fun x hx s s0 => by
          have k := ((Spec.sideAt_cone_nonpos c a k x).1 (by simpa [kept] using hS _ hs hx)).2
          have k := mul_nonpos_of_nonneg_of_nonpos a0.le k
          rw [form fa fk a0] at k
          rw [self_smul_sub, dot_smul_sub]
          have := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg s) k
          linarith
        simpa [sub_zero_smul] using this
      have o : min (b.real.dot r) ((1 + l.val) * b.real.dot r ^ 2 - b.real.dot b.real * r.dot r) ≤ 0 := by
        have := hr.le (fun x s => min (b.real.dot (x - c'.real.smul s)) ((1 + l.val) * b.real.dot (x - c'.real.smul s) ^ 2 -
          b.real.dot b.real * (x - c'.real.smul s).dot (x - c'.real.smul s))) (by coord_simp; fun_prop) fun x hx s s0 => by
          have k : ¬ (Surf.cone c' b l).sideAt x ≤ 0 := by simpa [kept] using hS _ ht hx
          rw [Spec.sideAt_cone_nonpos, not_and_or, not_not, not_le] at k
          rw [self_smul_sub, dot_smul_sub]
          rcases k with k | k
          · have k : b.real.dot (x - c'.real) < 0 := k
            exact min_le_of_left_le (mul_nonpos_of_nonneg_of_nonpos s0.le k.le)
          · have k := mul_pos b0 k
            rw [form fb fl b0] at k
            have := mul_nonneg (sq_nonneg s) k.le
            exact min_le_of_right_le (by linarith)
        simpa [sub_zero_smul] using this
      -- Both axes read the direction alike.
      have z' : (a.real.cross b.real).dot (a.real.cross b.real) ≤ 0 := le_of_eq (Eq.trans (by simp only [V3.dot]) z)
      have j := along_split a0 z' r
      have e1 : r.dot b.real = b.real.dot r := by simp only [V3.dot]; ring
      have e2 : r.dot a.real = a.real.dot r := by simp only [V3.dot]; ring
      rw [e1, e2] at j
      have bb := along_split a0 z' b.real
      set A := a.real.dot a.real
      set B := b.real.dot b.real
      set P := a.real.dot b.real
      set H := a.real.dot r with hH
      have rr : 0 ≤ r.dot r := by
        simp only [V3.dot]; nlinarith [mul_self_nonneg r.x, mul_self_nonneg r.y, mul_self_nonneg r.z]
      have bb : B * A = P * P := by rw [bb]; congr 1; simp only [P, V3.dot]; ring
      have H0 : H = 0 := by
        by_contra n
        have H1 := lt_of_le_of_ne i1 (Ne.symm n)
        have y : 0 < b.real.dot r := pos_of_mul_pos_left (by rw [j]; exact mul_pos p H1) a0.le
        rcases min_le_iff.1 o with o | o
        · linarith
        · have o' := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg A) o
          have e : A ^ 2 * ((1 + l.val) * b.real.dot r ^ 2 - B * r.dot r) = P ^ 2 * ((1 + l.val) * H ^ 2 - A * r.dot r) := by
            linear_combination (1 + l.val) * (b.real.dot r * A + P * H) * j - A * r.dot r * bb
          rw [e] at o'
          have o' := nonpos_of_mul_nonpos_right o' (by positivity : 0 < P ^ 2)
          have := mul_pos q (by positivity : 0 < H ^ 2)
          linarith
      rw [H0] at i2
      have : A * r.dot r ≤ 0 := by linarith
      exact le_antisymm (nonpos_of_mul_nonpos_right this a0) rr

/-- A part whose sides pass the kernel's test of an end is bounded, where its surfaces are proper. -/
theorem boundedBy_spec {sides : List (Surf × Bool)} (hf : ∀ s ∈ sides, s.1.Fit) (hp : ∀ s ∈ sides, s.1.Proper)
    (h : boundedBy sides = true) : Bornology.IsBounded (Solid.prim sides none).points := by
  by_contra unb
  obtain ⟨r, r0, hr⟩ := exists_limit unb
  have hS : ∀ s ∈ sides, coords '' (Solid.prim sides none).points ⊆ kept s.1 s.2 := by
    rintro s hs _ ⟨p, hp, rfl⟩
    have := hp s hs
    obtain ⟨s, flip⟩ := s
    cases flip <;> simpa [kept, Surf.points] using this
  have rows := halvesOf_kept hf hS
  simp only [boundedBy, ended_eq hp, Bool.or_eq_true, List.any_eq_true] at h
  rcases h with ((((h | h) | h) | ⟨a, ma, h⟩) | h) | h
  · have fit : ∀ q ∈ halvesOf sides, q.1.Fit ∧ q.2.Fit := by
      obtain ⟨p, s, hp, -⟩ := hr
      exact fun q hq => ⟨(rows _ (hp 0) q hq).1, (rows _ (hp 0) q hq).2.1⟩
    obtain ⟨a, b, k⟩ := halvesBounded_spec fit h
    exact not_bounded_limit hr r0 (B := (|a.x| + |b.x|) ^ 2 + (|a.y| + |b.y|) ^ 2 + (|a.z| + |b.z|) ^ 2) fun p hp => by
      obtain ⟨⟨a0, b0⟩, ⟨a1, b1⟩, ⟨a2, b2⟩⟩ := k p fun q hq => (rows p hp q hq).2.2
      exact add_le_add (add_le_add (square_le a0 b0) (square_le a1 b1)) (square_le a2 b2)
  · exact r0 (endsWithin_spec hf hp h hS hr)
  · exact r0 (saddleBy_spec hf hp h hS hr)
  · obtain ⟨fa, a0⟩ := axesOf_spec hf hp a ma
    obtain ⟨B, hB⟩ := boundedAlong_spec hf hp fa a0 h hS
    exact not_bounded_limit hr r0 hB
  · exact r0 (coned_spec hf hp h hS hr)
  · exact r0 (closedAtInfinity_spec hf hp h hS hr)

end Solid

/-- The kernel's test that a recipe has an end is right (`Spec.boundedPoints`), for a fit recipe of proper surfaces that
lies in its boxes. The test takes a part with a box to have an end, so a part without end that has a box passes it. -/
theorem Spec.boundedPoints_holds : Spec.boundedPoints := by
  intro s
  induction s with
  | prim sides box =>
    intro hf hp hb h
    cases box with
    | some b => exact Spec.boundedPoints_boxed sides b hb
    | none => exact Solid.boundedBy_spec hf (fun s hs => hp _ (List.mem_map_of_mem hs)) (by simpa [Solid.bounded] using h)
  | union a b iha ihb =>
    intro hf hp hb h
    simp only [Solid.bounded, Bool.and_eq_true] at h
    exact (iha hf.1 (fun f hf => hp f (List.mem_append_left _ hf)) hb.1 h.1).union
      (ihb hf.2 (fun f hf => hp f (List.mem_append_right _ hf)) hb.2 h.2)
  | inter a b iha ihb =>
    intro hf hp hb h
    simp only [Solid.bounded, Bool.or_eq_true] at h
    rcases h with (h | h) | h
    · exact (iha hf.1 (fun f hf => hp f (List.mem_append_left _ hf)) hb.1 h).subset inter_subset_left
    · exact (ihb hf.2 (fun f hf => hp f (List.mem_append_right _ hf)) hb.2 h).subset inter_subset_right
    · obtain ⟨l, hl, k⟩ := (Option.any_eq_true _ _).1 h
      exact (Solid.boundedBy_spec (fun x hx => (Solid.sides?_parts hl x hx).2 hf) (fun x hx => (Solid.sides?_parts hl x hx).1 hp) k).subset
        (Solid.points_subset_sides hl)
  | diff a b iha _ =>
    intro hf hp hb h
    exact (iha hf.1 (fun f hf => hp f (List.mem_append_left _ hf)) hb.1 (by simpa [Solid.bounded] using h)).subset Set.sdiff_subset
  | refused _ => exact fun _ _ _ _ => Bornology.isBounded_empty
  | note _ s ih => exact fun hf hp hb h => ih hf hp hb (by simpa [Solid.bounded] using h)

end LeanKernel
