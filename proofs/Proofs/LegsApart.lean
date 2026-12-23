import Proofs.LegMeets

/-!
# Two legs that the kernel finds apart

In this file we complete the proof that two legs of an outline, segments or circular arcs, meet only at the points that
they share as ends where the kernel finds no other point (`Solid.Leg.meets`). Two cases do not rest on the roots of a
polynomial. The kernel asks first whether the boxes of the legs meet, so we prove that a leg is in its box. And two arcs
may lie on one circle. There they have a stretch in common if they have a point in common that is an end of neither,
and that stretch ends at an end of one of them, or it is all of one of them.

## Main statements

* `LeanKernel.Planar.inBox_leg`: a leg is in its box.
* `LeanKernel.Planar.meets_spec`: two legs meet only where the kernel says.

## Tags

intersection of curves, circular arc, bounding box
-/

open Set Filter Topology

namespace LeanKernel.Planar

open Spec
open Solid (Leg P2)

theorem _root_.LeanKernel.Surd.Eq.zero_lt_iff {x : Surd} {v : ℝ} (a : x.Eq v) : 0 < x.sign ↔ 0 < v := a.pos_iff

/-! ### The box of an arc -/

/-- A box is in another. -/
def Inside (a b : Box) : Prop := (b.lo.1 ≤ a.lo.1 ∧ a.hi.1 ≤ b.hi.1) ∧ (b.lo.2.1 ≤ a.lo.2.1 ∧ a.hi.2.1 ≤ b.hi.2.1) ∧
  b.lo.2.2 ≤ a.lo.2.2 ∧ a.hi.2.2 ≤ b.hi.2.2

theorem Inside.refl (a : Box) : Inside a a := ⟨⟨le_rfl, le_rfl⟩, ⟨le_rfl, le_rfl⟩, le_rfl, le_rfl⟩

theorem Inside.trans {a b c : Box} (h : Inside a b) (k : Inside b c) : Inside a c :=
  ⟨⟨k.1.1.trans h.1.1, h.1.2.trans k.1.2⟩, ⟨k.2.1.1.trans h.2.1.1, h.2.1.2.trans k.2.1.2⟩, k.2.2.1.trans h.2.2.1,
    h.2.2.2.trans k.2.2.2⟩

theorem inside_join (a b : Box) : Inside a (a.join b) ∧ Inside b (a.join b) := by
  simp only [Inside, Box.join]
  exact ⟨⟨⟨min_le_left .., le_max_left ..⟩, ⟨min_le_left .., le_max_left ..⟩, min_le_left .., le_max_left ..⟩,
    ⟨min_le_right .., le_max_right ..⟩, ⟨min_le_right .., le_max_right ..⟩, min_le_right .., le_max_right ..⟩

theorem inside_foldl : ∀ (l : List Box) (a : Box), Inside a (l.foldl Box.join a) ∧
    ∀ b ∈ l, Inside b (l.foldl Box.join a)
  | [], a => ⟨.refl a, by simp⟩
  | c :: l, a => by
    obtain ⟨h1, h2⟩ := inside_foldl l (a.join c)
    refine ⟨(inside_join a c).1.trans h1, fun b mb => ?_⟩
    rcases List.mem_cons.1 mb with rfl | mb
    · exact (inside_join a b).2.trans h1
    · exact h2 b mb

theorem InBox.mono {a b : Box} (h : Inside a b) {z : ℝ × ℝ} (hz : InBox a z) : InBox b z := by
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5, h6⟩ := h
  obtain ⟨⟨a1, a2⟩, ⟨a3, a4⟩, a5, a6⟩ := hz
  simp only [Box.ivs] at a1 a2 a3 a4 a5 a6
  exact ⟨⟨(Rat.cast_le.2 h1).trans a1, a2.trans (Rat.cast_le.2 h2)⟩,
    ⟨(Rat.cast_le.2 h3).trans a3, a4.trans (Rat.cast_le.2 h4)⟩, (Rat.cast_le.2 h5).trans a5, a6.trans (Rat.cast_le.2 h6)⟩

/-- How far a point of the disc is in the direction `(x, y)`. -/
private theorem reach_le {c z : ℝ × ℝ} {r x y : ℝ} (r0 : 0 ≤ r) (u : x * x + y * y = 1) (hz : dsq c z ≤ r * r) :
    x * z.1 + y * z.2 ≤ x * c.1 + y * c.2 + r := by
  unfold dsq at hz
  have k : (x * (z.1 - c.1) + y * (z.2 - c.2)) * (x * (z.1 - c.1) + y * (z.2 - c.2)) ≤ r * r := by
    have := mul_self_nonneg (x * (z.2 - c.2) - y * (z.1 - c.1))
    have e : (x * (z.1 - c.1) + y * (z.2 - c.2)) * (x * (z.1 - c.1) + y * (z.2 - c.2)) +
        (x * (z.2 - c.2) - y * (z.1 - c.1)) * (x * (z.2 - c.2) - y * (z.1 - c.1)) =
        (z.1 - c.1) * (z.1 - c.1) + (z.2 - c.2) * (z.2 - c.2) := by
      linear_combination ((z.1 - c.1) * (z.1 - c.1) + (z.2 - c.2) * (z.2 - c.2)) * u
    linarith
  have := abs_le_of_sq_le_sq' (by nlinarith : (x * (z.1 - c.1) + y * (z.2 - c.2)) ^ 2 ≤ r ^ 2) r0
  linarith [this.2]

/-- Where the furthest point of the circle in some direction is not on the side of the chord on which an arc is, no
point of the arc is further in that direction than both ends of the arc. -/
private theorem reach_ends {c a b z : ℝ × ℝ} {r x y : ℝ} (r0 : 0 ≤ r) (u : x * x + y * y = 1) (ha : dsq c a = r * r)
    (hb : dsq c b = r * r) (far : cross2 a b (c.1 + r * x, c.2 + r * y) < 0) (hz : dsq c z = r * r)
    (side : 0 ≤ cross2 a b z) : x * z.1 + y * z.2 ≤ max (x * a.1 + y * a.2) (x * b.1 + y * b.2) := by
  have ab : a ≠ b := by rintro rfl; simp [cross2] at far
  obtain ⟨t, t0, t1, ht⟩ : ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧
      (1 - t) * cross2 a b z + t * cross2 a b (c.1 + r * x, c.2 + r * y) = 0 := by
    have p : 0 < cross2 a b z - cross2 a b (c.1 + r * x, c.2 + r * y) := by linarith
    refine ⟨cross2 a b z / (cross2 a b z - cross2 a b (c.1 + r * x, c.2 + r * y)), div_nonneg side p.le,
      (div_le_one p).2 (by linarith), ?_⟩
    field_simp
    ring
  have far_on : dsq c (c.1 + r * x, c.2 + r * y) = r * r := by
    simp only [dsq]; linear_combination r * r * u
  have w0 : cross2 a b ((1 - t) • z + t • (c.1 + r * x, c.2 + r * y)) = 0 := by rw [cross2_combo (by ring), ht]
  have wd : dsq c ((1 - t) • z + t • (c.1 + r * x, c.2 + r * y)) ≤ dsq c a := by
    rw [dsq_combo c _ _ (by ring), hz, far_on, ha]
    have := mul_nonneg (mul_nonneg (sub_nonneg.2 t1) t0) (dsq_nonneg z (c.1 + r * x, c.2 + r * y))
    linarith
  have m := mem_chord (hb.trans ha.symm) ab w0 wd
  have zr := reach_le (c := c) r0 u hz.le
  generalize hw : (1 - t) • z + t • ((c.1 + r * x, c.2 + r * y) : ℝ × ℝ) = w at m
  have wx : x * w.1 + y * w.2 = (1 - t) * (x * z.1 + y * z.2) + t * (x * c.1 + y * c.2 + r) := by
    rw [← hw]
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    linear_combination t * r * u
  have le : x * z.1 + y * z.2 ≤ x * w.1 + y * w.2 := by
    rw [wx]; nlinarith [mul_le_mul_of_nonneg_left zr t0]
  refine le.trans ?_
  obtain ⟨p, q, p0, q0, pq, rfl⟩ := m
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  have h1 := mul_le_mul_of_nonneg_left (le_max_left (x * a.1 + y * a.2) (x * b.1 + y * b.2)) p0
  have h2 := mul_le_mul_of_nonneg_left (le_max_right (x * a.1 + y * a.2) (x * b.1 + y * b.2)) q0
  have e : p * max (x * a.1 + y * a.2) (x * b.1 + y * b.2) + q * max (x * a.1 + y * a.2) (x * b.1 + y * b.2) =
    max (x * a.1 + y * a.2) (x * b.1 + y * b.2) := by rw [← add_mul, pq, one_mul]
  linarith

/-- The part of a circle on the left of a chord is in the box that the kernel gives it. -/
theorem inBox_arcBox {c a b : P2} {r2 : Surd} (fc : FitP c) (fa : FitP a) (fb : FitP b)
    (hr : r2.Eq (dsq (pt2 c) (pt2 a))) (pos : 0 < dsq (pt2 c) (pt2 a)) (hb : dsq (pt2 c) (pt2 b) = dsq (pt2 c) (pt2 a)) {z : ℝ × ℝ}
    (hz : dsq (pt2 c) z = dsq (pt2 c) (pt2 a)) (side : 0 ≤ cross2 (pt2 a) (pt2 b) z) :
    InBox (Solid.arcBox c r2 a b) z := by
  obtain ⟨r, r0, rr⟩ : ∃ r : ℝ, 0 ≤ r ∧ dsq (pt2 c) (pt2 a) = r * r :=
    ⟨_, Real.sqrt_nonneg _, (Real.mul_self_sqrt (dsq_nonneg _ _)).symm⟩
  have big : r ≤ ((Iv.sqrtOfSquare (.ofSurd r2)).hi : ℚ) := by
    have := (Iv.sqrtOfSquare_spec Iv.bits (Iv.ofSurd_spec Iv.bits hr.1.real) (hr.2 ▸ dsq_nonneg _ _)).2
    rwa [hr.2, rr, Real.sqrt_mul_self r0] at this
  have c1 := eq_self fc.1; have c2 := eq_self fc.2
  have a1 := eq_self fa.1; have a2 := eq_self fa.2
  have b1 := eq_self fb.1; have b2 := eq_self fb.2
  have ba := inBox_point fa
  have bb := inBox_point fb
  have bc := inBox_point fc
  unfold Solid.arcBox
  dsimp only
  set R := (Iv.sqrtOfSquare (.ofSurd r2)).hi
  generalize hL : List.filterMap _ _ = L
  obtain ⟨h1, h2⟩ := inside_foldl L ((Box.point (vec a.1 a.2 0)).join (Box.point (vec b.1 b.2 0)))
  have ia := ba.mono ((inside_join _ _).1.trans h1)
  have ib := bb.mono ((inside_join _ _).2.trans h1)
  generalize List.foldl Box.join _ L = B at h2 ia ib ⊢
  -- In each of the four directions the arc goes no further than the box.
  have go : ∀ x y : ℚ, (x, y) ∈ ([(1, 0), (0, 1), (-1, 0), (0, -1)] : List (ℚ × ℚ)) →
      (x : ℝ) * x + y * y = 1 → x * z.1 + y * z.2 ≤ max (x * (pt2 a).1 + y * (pt2 a).2) (x * (pt2 b).1 + y * (pt2 b).2) ∨
        Inside ⟨((Box.point (vec c.1 c.2 0)).lo.1 + x * R, (Box.point (vec c.1 c.2 0)).lo.2.1 + y * R, 0),
          ((Box.point (vec c.1 c.2 0)).hi.1 + x * R, (Box.point (vec c.1 c.2 0)).hi.2.1 + y * R, 0)⟩ B := by
    intro x y mxy u
    have way : (Surd.ofRat x * (b.2 - a.2) * (-1) + Surd.ofRat y * (b.1 - a.1)).Eq
        (x * (b.2.val - a.2.val) * (-1) + y * (b.1.val - a.1.val)) := by
      have hx := eqOf x
      have hy := eqOf y
      values
    have off : ((c.2 - a.2) * (b.1 - a.1) - (c.1 - a.1) * (b.2 - a.2)).Eq
        ((c.2.val - a.2.val) * (b.1.val - a.1.val) - (c.1.val - a.1.val) * (b.2.val - a.2.val)) := by values
    have dif := ((way.mul way).mul hr).sub (off.mul off)
    have m := fun {B' : Box} k => h2 B' (hL ▸ List.mem_filterMap.2 ⟨(x, y), mxy, k⟩)
    dsimp only at m
    split_ifs at m with neg
    swap
    · exact .inr (m rfl)
    refine .inl (reach_ends r0 u rr (hb.trans rr) ?_ (hz.trans rr) side)
    have e : cross2 (pt2 a) (pt2 b) ((pt2 c).1 + r * x, (pt2 c).2 + r * y) =
        ((c.2.val - a.2.val) * (b.1.val - a.1.val) - (c.1.val - a.1.val) * (b.2.val - a.2.val)) +
          r * (x * (b.2.val - a.2.val) * (-1) + y * (b.1.val - a.1.val)) := by
      simp only [cross2, pt2]; ring
    rw [e]
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, gt_iff_lt] at neg
    rw [off.neg_iff, dif.neg_iff, off.sign_eq_zero_iff, way.neg_iff, ← not_lt, way.zero_lt_iff, off.zero_lt_iff,
      dif.zero_lt_iff] at neg
    rw [rr] at neg
    generalize (c.2.val - a.2.val) * (b.1.val - a.1.val) - (c.1.val - a.1.val) * (b.2.val - a.2.val) = p at neg ⊢
    generalize (x : ℝ) * (b.2.val - a.2.val) * (-1) + y * (b.1.val - a.1.val) = q at neg ⊢
    rcases neg with (⟨h, k | k⟩ | ⟨h, k⟩) | ⟨⟨h, k⟩, l⟩
    · nlinarith [mul_nonneg r0 (neg_nonneg.2 (not_lt.1 k))]
    · by_contra n
      nlinarith [not_lt.1 n]
    · rw [h, zero_add]
      refine mul_neg_of_pos_of_neg (lt_of_le_of_ne r0 fun e0 => ?_) k
      rw [rr, ← e0, mul_zero] at pos
      exact lt_irrefl _ pos
    · by_contra n
      nlinarith [mul_nonneg (not_lt.1 n) (by nlinarith [mul_nonneg r0 (neg_pos.2 k).le] : 0 ≤ p - r * q)]
  have pr : (0 : ℝ) ≤ (R : ℝ) - r := by linarith
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ia.2.2⟩
  · rcases go (-1) 0 (by simp) (by norm_num) with m | m
    · have := ia.1.1; have := ib.1.1
      push_cast at m
      rcases le_max_iff.1 m with m | m <;> linarith
    · have i := (Rat.cast_le (K := ℝ)).2 m.1.1
      have := bc.1.1
      have q := reach_le (c := pt2 c) (x := -1) (y := 0) r0 (by norm_num) (hz.trans rr).le
      simp only [Box.ivs] at this i ⊢
      push_cast at i
      linarith
  · rcases go 1 0 (by simp) (by norm_num) with m | m
    · have := ia.1.2; have := ib.1.2
      push_cast at m
      rcases le_max_iff.1 m with m | m <;> linarith
    · have i := (Rat.cast_le (K := ℝ)).2 m.1.2
      have := bc.1.2
      have q := reach_le (c := pt2 c) (x := 1) (y := 0) r0 (by norm_num) (hz.trans rr).le
      simp only [Box.ivs] at this i ⊢
      push_cast at i
      linarith
  · rcases go 0 (-1) (by simp) (by norm_num) with m | m
    · have := ia.2.1.1; have := ib.2.1.1
      push_cast at m
      rcases le_max_iff.1 m with m | m <;> linarith
    · have i := (Rat.cast_le (K := ℝ)).2 m.2.1.1
      have := bc.2.1.1
      have q := reach_le (c := pt2 c) (x := 0) (y := -1) r0 (by norm_num) (hz.trans rr).le
      simp only [Box.ivs] at this i ⊢
      push_cast at i
      linarith
  · rcases go 0 1 (by simp) (by norm_num) with m | m
    · have := ia.2.1.2; have := ib.2.1.2
      push_cast at m
      rcases le_max_iff.1 m with m | m <;> linarith
    · have i := (Rat.cast_le (K := ℝ)).2 m.2.1.2
      have := bc.2.1.2
      have q := reach_le (c := pt2 c) (x := 0) (y := 1) r0 (by norm_num) (hz.trans rr).le
      simp only [Box.ivs] at this i ⊢
      push_cast at i
      linarith

/-- A leg is in its box. -/
theorem inBox_leg {a : P2} {l : Leg} (h : Sound a l) {z : ℝ × ℝ} (hz : z ∈ legPoints (pt2 a) l) :
    InBox (Leg.box a l) z := by
  obtain ⟨fa, f, ar, cu, -⟩ := h
  cases l with
  | bend => exact ar.elim
  | «to» b => exact inBox_segment (inBox_join (.inl (inBox_point fa))) (inBox_join (.inr (inBox_point f))) hz
  | arc c ccw b =>
    have a1 := eq_self fa.1; have a2 := eq_self fa.2
    have c1 := eq_self f.1; have c2 := eq_self f.2.1
    have fc : FitP c := ⟨f.1, f.2.1⟩
    have fb : FitP b := ⟨f.2.2.1, f.2.2.2⟩
    have ra : ((a.1 - c.1) * (a.1 - c.1) + (a.2 - c.2) * (a.2 - c.2)).Eq (dsq (pt2 c) (pt2 a)) := by
      unfold dsq pt2; values
    obtain ⟨pos, on⟩ := arc_unfit fa f cu
    obtain ⟨on', side⟩ := (mem_legPoints_arc fa f cu).1 hz
    cases ccw
    · refine inBox_arcBox fc fa fb ra pos on on' ?_
      simpa [turnOf] using side
    · refine inBox_arcBox fc fb fa (on.symm ▸ ra) (on.symm ▸ pos) on.symm (on'.trans on.symm) ?_
      rw [cross2_swap]
      simpa [turnOf] using side

/-! ### Two arcs of one circle -/

/-- Two arcs of one circle that have a point in common that is an end of neither, where some point of the first is not
on the second: an end of the second is on the first, and is not an end of that. -/
private theorem overlap {c a b a' b' z i : ℝ × ℝ} {s s' : ℝ} (ab : a' ≠ b') (ha : dsq c a' = dsq c a)
    (hb : dsq c b' = dsq c a) (hz : dsq c z = dsq c a) (hi : dsq c i = dsq c a) (z1 : 0 < -s * cross2 a b z)
    (z2 : 0 < -s' * cross2 a' b' z) (i1 : 0 < -s * cross2 a b i) (i2 : -s' * cross2 a' b' i < 0) :
    0 < -s * cross2 a b a' ∨ 0 < -s * cross2 a b b' := by
  by_contra n
  push Not at n
  obtain ⟨t, t0, t1, ht⟩ : ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧
      (1 - t) * (-s' * cross2 a' b' z) + t * (-s' * cross2 a' b' i) = 0 := by
    generalize -s' * cross2 a' b' z = p at z2 ⊢
    generalize -s' * cross2 a' b' i = q at i2 ⊢
    have pq : 0 < p - q := by linarith
    refine ⟨p / (p - q), div_nonneg z2.le pq.le, (div_le_one pq).2 (by linarith), ?_⟩
    field_simp
    ring
  have s0 : s' ≠ 0 := by rintro rfl; simp at z2
  have w0 : cross2 a' b' ((1 - t) • z + t • i) = 0 := by
    rw [cross2_combo (by ring)]
    refine (mul_eq_zero.1 (?_ : -s' * _ = 0)).resolve_left (neg_ne_zero.2 s0)
    linarith
  have wd : dsq c ((1 - t) • z + t • i) ≤ dsq c a' := by
    rw [dsq_combo c _ _ (by ring), hz, hi, ha]
    have := mul_nonneg (mul_nonneg (sub_nonneg.2 t1) t0) (dsq_nonneg z i)
    linarith
  obtain ⟨p, q, p0, q0, pq, e⟩ := mem_chord (hb.trans ha.symm) ab w0 wd
  have k := congrArg (cross2 a b) e
  rw [cross2_combo pq, cross2_combo (by ring)] at k
  have k1 : 0 < (1 - t) * (-s * cross2 a b z) + t * (-s * cross2 a b i) := by
    rcases t0.eq_or_lt with rfl | t0
    · simpa using z1
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) z1.le) (mul_pos t0 i1)
  have := mul_nonneg p0 (neg_nonneg.2 n.1)
  have := mul_nonneg q0 (neg_nonneg.2 n.2)
  have : p * (-s * cross2 a b a') + q * (-s * cross2 a b b') =
    (1 - t) * (-s * cross2 a b z) + t * (-s * cross2 a b i) := by linear_combination -s * k
  linarith

theorem _root_.LeanKernel.Surd.Eq.inv {x : Surd} {v : ℝ} (a : x.Eq v) : x.inv.Eq v⁻¹ :=
  ⟨(Surd.inv_spec a.1).1, by rw [(Surd.inv_spec a.1).2, a.2]⟩

/-- The point at half the tangent of half the angle of an arc, or a quarter turn on, from the centre. The arc goes from
`(p, q)` to `(x, y)`, and `(v, w)` is a quarter turn on from the start. -/
private theorem mid_spec {p q x y v w s : ℝ} (hs : s * s = 1) (hv : v = -s * q) (hw : w = s * p)
    (on : x * x + y * y = p * p + q * q) (ne : ¬(x = p ∧ y = q)) :
    (0 < x * v + y * w → ∀ t : ℝ, t = (x * v + y * w) / (2 * (p * p + q * q + x * p + y * q)) → ∀ i j : ℝ,
      i = ((1 - t * t) * p + 2 * t * v) * (1 + t * t)⁻¹ → j = ((1 - t * t) * q + 2 * t * w) * (1 + t * t)⁻¹ →
        i * i + j * j = p * p + q * q ∧ 0 < -s * ((x - p) * (j - q) - (y - q) * (i - p))) ∧
      (¬0 < x * v + y * w →
        v * v + w * w = p * p + q * q ∧ 0 < -s * ((x - p) * (w - q) - (y - q) * (v - p))) := by
  have less : 0 < p * p + q * q - (x * p + y * q) := by
    rcases (add_nonneg (mul_self_nonneg (x - p)) (mul_self_nonneg (y - q))).eq_or_lt with e | l
    · have h1 := mul_self_eq_zero.1 (le_antisymm (by linarith [mul_self_nonneg (y - q)]) (mul_self_nonneg (x - p)))
      have h2 := mul_self_eq_zero.1 (le_antisymm (by linarith [mul_self_nonneg (x - p)]) (mul_self_nonneg (y - q)))
      exact absurd ⟨by linarith, by linarith⟩ ne
    · linarith
  have len : v * v + w * w = p * p + q * q := by subst hv hw; linear_combination (p * p + q * q) * hs
  have both : (x * v + y * w) * (x * v + y * w) =
      (p * p + q * q - (x * p + y * q)) * (p * p + q * q + (x * p + y * q)) := by
    subst hv hw; linear_combination (y * p - x * q) * (y * p - x * q) * hs + (p * p + q * q) * on
  have area : ∀ α β : ℝ, -s * ((x - p) * (α * q + β * w - q) - (y - q) * (α * p + β * v - p)) =
      (x * v + y * w) * (α - 1) + β * (p * p + q * q - (x * p + y * q)) := by
    intro α β; subst hv hw; linear_combination (-β * (x * p + y * q) + β * (p * p + q * q)) * hs
  refine ⟨fun Q t ht i j hi hj => ?_, fun Q => ⟨len, ?_⟩⟩
  · have sum : 0 < p * p + q * q + (x * p + y * q) := by
      by_contra n
      have := mul_nonneg less.le (neg_nonneg.2 (not_lt.1 n))
      nlinarith [mul_pos Q Q]
    have k : 0 < 1 + t * t := by nlinarith [mul_self_nonneg t]
    have h1 : t * (2 * (p * p + q * q + (x * p + y * q))) = x * v + y * w := by
      rw [ht, show p * p + q * q + x * p + y * q = p * p + q * q + (x * p + y * q) by ring]
      exact div_mul_cancel₀ _ (by positivity)
    have h2 : 2 * (t * (x * v + y * w)) = p * p + q * q - (x * p + y * q) := by
      refine mul_right_cancel₀ sum.ne' ?_
      linear_combination (x * v + y * w) * h1 + both
    have t0 : 0 < t := by
      by_contra n
      nlinarith [mul_nonneg (neg_nonneg.2 (not_lt.1 n)) sum.le]
    have orth : p * v + q * w = 0 := by subst hv hw; ring
    have hi' : i = (1 - t * t) * (1 + t * t)⁻¹ * p + 2 * t * (1 + t * t)⁻¹ * v := by rw [hi]; ring
    have hj' : j = (1 - t * t) * (1 + t * t)⁻¹ * q + 2 * t * (1 + t * t)⁻¹ * w := by rw [hj]; ring
    have unit : (1 + t * t) * (1 + t * t)⁻¹ = 1 := mul_inv_cancel₀ k.ne'
    have kp := inv_pos.2 k
    generalize (1 + t * t)⁻¹ = m at hi' hj' unit kp
    constructor
    · rw [hi', hj']
      linear_combination (2 * t * m) * (2 * t * m) * len + 4 * t * m * ((1 - t * t) * m) * orth +
        (p * p + q * q) * ((1 + t * t) * m + 1) * unit
    · rw [hi', hj', area]
      have : (x * v + y * w) * ((1 - t * t) * m - 1) + 2 * t * m * (p * p + q * q - (x * p + y * q)) =
          t * m * (p * p + q * q - (x * p + y * q)) := by
        linear_combination (x * v + y * w) * unit - t * m * h2
      rw [this]
      positivity
  · have := area 0 1
    simp only [zero_mul, zero_add, one_mul] at this
    rw [this]
    linarith [not_lt.1 Q]

/-- The point inside an arc that the kernel names is on the arc and is not an end of it. -/
private theorem inside_arc {a c b : P2} {ccw : Bool} (fa : FitP a) (f : legFit (.arc c ccw b))
    (h : Leg.unfit a (.arc c ccw b) = none) (ab : pt2 a ≠ pt2 b) : FitP (Leg.inside a (.arc c ccw b)) ∧
      dsq (pt2 c) (pt2 (Leg.inside a (.arc c ccw b))) = dsq (pt2 c) (pt2 a) ∧
        0 < -(turnOf ccw : ℝ) * cross2 (pt2 a) (pt2 b) (pt2 (Leg.inside a (.arc c ccw b))) := by
  obtain ⟨-, on⟩ := arc_unfit fa f h
  simp only [dsq, pt2] at on
  have p := (eq_self fa.1).sub (eq_self f.1)
  have q := (eq_self fa.2).sub (eq_self f.2.1)
  have x := (eq_self f.2.2.1).sub (eq_self f.1)
  have y := (eq_self f.2.2.2).sub (eq_self f.2.1)
  have c1 := eq_self f.1; have c2 := eq_self f.2.1
  have ne : ¬(b.1.val - c.1.val = a.1.val - c.1.val ∧ b.2.val - c.2.val = a.2.val - c.2.val) := fun e =>
    ab (Prod.ext (by simp only [pt2]; linarith [e.1]) (by simp only [pt2]; linarith [e.2]))
  have far : ∀ (i : P2) (m n : ℝ), i.1.Eq (c.1.val + m) → i.2.Eq (c.2.val + n) →
      m * m + n * n = (a.1.val - c.1.val) * (a.1.val - c.1.val) + (a.2.val - c.2.val) * (a.2.val - c.2.val) ∧
        0 < -(turnOf ccw : ℝ) * ((b.1.val - c.1.val - (a.1.val - c.1.val)) * (n - (a.2.val - c.2.val)) -
          (b.2.val - c.2.val - (a.2.val - c.2.val)) * (m - (a.1.val - c.1.val))) →
      FitP i ∧ dsq (pt2 c) (pt2 i) = dsq (pt2 c) (pt2 a) ∧
        0 < -(turnOf ccw : ℝ) * cross2 (pt2 a) (pt2 b) (pt2 i) := by
    intro i m n h1 h2 ⟨h3, h4⟩
    refine ⟨⟨h1.1, h2.1⟩, ?_, ?_⟩
    · simp only [dsq, pt2, h1.2, h2.2]; linarith
    · simp only [cross2, pt2, h1.2, h2.2]
      convert h4 using 2
      ring
  have v : ∀ s : ℝ, s * s = 1 → _ := fun s hs => mid_spec hs rfl rfl on ne
  cases ccw
  · have hv : (a.2 - c.2).Eq (-(-1 : ℝ) * (a.2.val - c.2.val)) := by rw [neg_neg, one_mul]; exact q
    have hw : (-(a.1 - c.1)).Eq ((-1 : ℝ) * (a.1.val - c.1.val)) := by rw [neg_one_mul]; exact p.neg
    obtain ⟨k1, k2⟩ := v (-1) (by norm_num)
    have Q := (x.mul hv).add (y.mul hw)
    unfold Leg.inside
    dsimp only
    simp only [Bool.false_eq_true, ite_false]
    split_ifs with g
    · have T := Q.div ((eqNat 2).mul ((((p.mul p).add (q.mul q)).add (x.mul p)).add (y.mul q)))
      have K := (eq_one.add (T.mul T)).inv
      exact far _ _ _ (c1.add ((((eq_one.sub (T.mul T)).mul p).add (((eqNat 2).mul T).mul hv)).mul K))
        (c2.add ((((eq_one.sub (T.mul T)).mul q).add (((eqNat 2).mul T).mul hw)).mul K))
        (by rw [show (turnOf false : ℝ) = -1 by simp [turnOf]]; exact k1 (Q.zero_lt_iff.1 g) _ rfl _ _ rfl rfl)
    · exact far _ _ _ (c1.add hv) (c2.add hw) (by rw [show (turnOf false : ℝ) = -1 by simp [turnOf]]; exact k2 (mt Q.zero_lt_iff.2 g))
  · have hv : (-(a.2 - c.2)).Eq (-(1 : ℝ) * (a.2.val - c.2.val)) := by rw [neg_one_mul]; exact q.neg
    have hw : (a.1 - c.1).Eq ((1 : ℝ) * (a.1.val - c.1.val)) := by rw [one_mul]; exact p
    obtain ⟨k1, k2⟩ := v 1 (by norm_num)
    have Q := (x.mul hv).add (y.mul hw)
    unfold Leg.inside
    dsimp only
    simp only [ite_true]
    split_ifs with g
    · have T := Q.div ((eqNat 2).mul ((((p.mul p).add (q.mul q)).add (x.mul p)).add (y.mul q)))
      have K := (eq_one.add (T.mul T)).inv
      exact far _ _ _ (c1.add ((((eq_one.sub (T.mul T)).mul p).add (((eqNat 2).mul T).mul hv)).mul K))
        (c2.add ((((eq_one.sub (T.mul T)).mul q).add (((eqNat 2).mul T).mul hw)).mul K))
        (by rw [show (turnOf true : ℝ) = 1 by simp [turnOf]]; exact k1 (Q.zero_lt_iff.1 g) _ rfl _ _ rfl rfl)
    · exact far _ _ _ (c1.add hv) (c2.add hw) (by rw [show (turnOf true : ℝ) = 1 by simp [turnOf]]; exact k2 (mt Q.zero_lt_iff.2 g))

/-! ### All cases -/

/-- The kernel swaps two legs where the second is of lower degree. -/
theorem meets_swap {a b p c : P2} {t : Bool} {q : P2} (S : List P2) :
    Leg.meets (a, .arc c t q) (b, .to p) S = Leg.meets (b, .to p) (a, .arc c t q) S := by
  unfold Leg.meets
  simp only [Nat.zero_le, ite_true, show ¬(1 ≤ 0) by omega, ite_false]

/-- A segment is not on a circle. -/
private theorem not_segment {c a b : ℝ × ℝ} {k : ℝ} (ab : a ≠ b) (h : ∀ t : ℝ, dsq c (a.1 + t * (b.1 - a.1), a.2 + t * (b.2 - a.2)) = k) :
    False := by
  have h0 := h 0; have h1 := h 1; have h2 := h (-1)
  have p := dsq_pos ab.symm
  simp only [dsq] at h0 h1 h2 p
  nlinarith

/-- A circle that passes the ends of two crossing diameters of another is that. -/
private theorem same_circle {c c' : ℝ × ℝ} {p q r k : ℝ} (pos : 0 < p * p + q * q) (hr : r = p * p + q * q)
    (h1 : dsq c' (c.1 + p, c.2 + q) = k) (h2 : dsq c' (c.1 - q, c.2 + p) = k) (h3 : dsq c' (c.1 + q, c.2 - p) = k) :
    c = c' ∧ k = r := by
  simp only [dsq] at h1 h2 h3
  have e1 : (c.1 - c'.1) * q - (c.2 - c'.2) * p = 0 := by linarith
  have e2 : (c.1 - c'.1) * p + (c.2 - c'.2) * q = 0 := by linarith
  have g1 : c.1 - c'.1 = 0 :=
    (mul_eq_zero.1 (by linear_combination q * e1 + p * e2 : (c.1 - c'.1) * (p * p + q * q) = 0)).resolve_right pos.ne'
  have g2 : c.2 - c'.2 = 0 :=
    (mul_eq_zero.1 (by linear_combination q * e2 - p * e1 : (c.2 - c'.2) * (p * p + q * q) = 0)).resolve_right pos.ne'
  refine ⟨Prod.ext (by linarith) (by linarith), ?_⟩
  rw [← h1, hr]
  linear_combination (c.1 - c'.1 + 2 * p) * g1 + (c.2 - c'.2 + 2 * q) * g2

private theorem of_contains {S : List P2} (fS : ∀ s ∈ S, FitP s) {x : P2} (fx : FitP x) (h : S.contains x = true) :
    ∃ s ∈ S, pt2 s = pt2 x := by
  obtain ⟨s, ms, e⟩ := List.contains_iff_exists_mem_beq.1 h
  exact ⟨s, ms, ((p2_beq fx (fS s ms)).1 e).symm⟩

private theorem box_ne {a b : P2} {l m : Leg} (hl : Sound a l) (hm : Sound b m) {z : ℝ × ℝ}
    (h1 : z ∈ legPoints (pt2 a) l) (h2 : z ∈ legPoints (pt2 b) m)
    (h : ((Leg.box a l).meet (Leg.box b m)).isNone = true) : False := by
  rw [inBox_meet (inBox_leg hl h1) (inBox_leg hm h2)] at h; cases h

private theorem meets_to_arc {a b p c q : P2} {t : Bool} {S : List P2} (hl : Sound a (.to p))
    (hm : Sound b (.arc c t q)) (fS : ∀ s ∈ S, FitP s) (h : Leg.meets (a, .to p) (b, .arc c t q) S = some [])
    {z : ℝ × ℝ} (h1 : z ∈ legPoints (pt2 a) (.to p)) (h2 : z ∈ legPoints (pt2 b) (.arc c t q)) :
    ∃ s ∈ S, pt2 s = z := by
  obtain ⟨fq, ev⟩ := carrier_arc (ccw := t) hm.start hm.fit
  rcases meets_tests (.inl ⟨p, c, t, q, rfl, rfl⟩) h with e | ⟨e, -⟩ | ⟨roots, hr, t1, t2⟩
  · exact (box_ne hl hm h1 h2 e).elim
  · obtain ⟨⟨X, eX⟩, ⟨Y, eY⟩, D, eD⟩ := along_to hl.start hl.fit
    obtain ⟨fJ, J⟩ := joint_spec fq X Y D
    refine (not_segment (c := pt2 c) (k := dsq (pt2 c) (pt2 b)) hl.ne fun t => ?_).elim
    have := J t ((pt2 a).1 + t * ((pt2 p).1 - (pt2 a).1), (pt2 a).2 + t * ((pt2 p).2 - (pt2 a).2))
      (by simp [eX, eD, pt2]) (by simp [eY, eD, pt2])
    rw [(Poly.isZero_spec fJ).1 e, ev, eD] at this
    simp only [Polynomial.eval_zero, Polynomial.eval_C, one_pow, one_mul] at this
    exact (sub_eq_zero.1 this.symm)
  · refine meets_roots hl hm fS fq h1 h2 ?_ hr t1 t2
    rw [ev, ((mem_legPoints_arc hm.start hm.fit hm.curve).1 h2).1, sub_self]

/-- Two arcs, one of which goes along the curve of the other, are of one circle. -/
private theorem circles {a b c c' p q : P2} {t t' : Bool} (hl : Sound a (.arc c t p)) (hm : Sound b (.arc c' t' q))
    (e : (joint (Leg.carrier b (.arc c' t' q)) (Leg.along a (.arc c t p)).1.1 (Leg.along a (.arc c t p)).1.2.1
      (Leg.along a (.arc c t p)).1.2.2).isZero = true) :
    pt2 c = pt2 c' ∧ dsq (pt2 c') (pt2 b) = dsq (pt2 c) (pt2 a) := by
  obtain ⟨fq, ev⟩ := carrier_arc (ccw := t') hm.start hm.fit
  obtain ⟨pos, -⟩ := arc_unfit hl.start hl.fit hl.curve
  obtain ⟨⟨X, eX⟩, ⟨Y, eY⟩, ⟨D, eD⟩, -⟩ := along_arc (ccw := t) hl.start hl.fit
  obtain ⟨fJ, J⟩ := joint_spec fq X Y D
  have zero := (Poly.isZero_spec fJ).1 e
  clear e
  generalize joint _ _ _ _ = J' at J zero
  generalize Leg.along a (.arc c t p) = w at *
  have on : ∀ (u : ℝ) (z : ℝ × ℝ), w.1.1.real.eval u = z.1 * w.1.2.2.real.eval u →
      w.1.2.1.real.eval u = z.2 * w.1.2.2.real.eval u → dsq (pt2 c') z = dsq (pt2 c') (pt2 b) := by
    intro u z e1 e2
    have k := J u z e1 e2
    have d : w.1.2.2.real.eval u ≠ 0 := by
      rw [eD]
      simp only [Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_add, Polynomial.eval_mul]
      nlinarith [mul_self_nonneg u]
    rw [zero, Polynomial.eval_zero] at k
    have k := (mul_eq_zero.1 k.symm).resolve_left (pow_ne_zero 2 d)
    rw [ev] at k
    linarith
  have k0 := on 0 ((pt2 c).1 + ((pt2 a).1 - (pt2 c).1), (pt2 c).2 + ((pt2 a).2 - (pt2 c).2))
    (by simp [eX, eD, pt2]) (by simp [eY, eD, pt2])
  have k1 := on (turnOf t) ((pt2 c).1 - ((pt2 a).2 - (pt2 c).2), (pt2 c).2 + ((pt2 a).1 - (pt2 c).1))
    (by rcases turnOf_or t with e | e <;> simp [eX, eD, pt2, ahead, e] <;> ring)
    (by rcases turnOf_or t with e | e <;> simp [eY, eD, pt2, ahead, e] <;> ring)
  have k2 := on (-turnOf t) ((pt2 c).1 + ((pt2 a).2 - (pt2 c).2), (pt2 c).2 - ((pt2 a).1 - (pt2 c).1))
    (by rcases turnOf_or t with e | e <;> simp [eX, eD, pt2, ahead, e] <;> ring)
    (by rcases turnOf_or t with e | e <;> simp [eY, eD, pt2, ahead, e] <;> ring)
  exact same_circle pos rfl k0 k1 k2

private theorem meets_arc_arc {a b c c' p q : P2} {t t' : Bool} {S : List P2} (hl : Sound a (.arc c t p))
    (hm : Sound b (.arc c' t' q)) (fS : ∀ s ∈ S, FitP s) (ends : ∀ s ∈ S, pt2 s = pt2 a ∨ pt2 s = pt2 p)
    (h : Leg.meets (a, .arc c t p) (b, .arc c' t' q) S = some []) {z : ℝ × ℝ}
    (h1 : z ∈ legPoints (pt2 a) (.arc c t p)) (h2 : z ∈ legPoints (pt2 b) (.arc c' t' q)) : ∃ s ∈ S, pt2 s = z := by
  obtain ⟨fq, ev⟩ := carrier_arc (ccw := t') hm.start hm.fit
  have fa := hl.start; have fb := hm.start
  have fp : FitP p := legFit.stop hl.fit
  have fq' : FitP q := legFit.stop hm.fit
  have il := fun {z} => mem_legPoints_arc (z := z) fa hl.fit hl.curve
  have im := fun {z} => mem_legPoints_arc (z := z) fb hm.fit hm.curve
  obtain ⟨pos, onp⟩ := arc_unfit fa hl.fit hl.curve
  obtain ⟨-, onq⟩ := arc_unfit fb hm.fit hm.curve
  rcases meets_tests (.inr ⟨c, t, p, c', t', q, rfl, rfl⟩) h with e | ⟨e, t1, t2⟩ | ⟨roots, hr, t1, t2⟩
  · exact (box_ne hl hm h1 h2 e).elim
  · -- The two arcs are of one circle.
    obtain ⟨hc, hk⟩ : pt2 c = pt2 c' ∧ dsq (pt2 c') (pt2 b) = dsq (pt2 c) (pt2 a) :=
      circles hl hm e
    rw [← hc] at onq hk
    rw [hk] at onq
    simp only [← hc, hk] at im
    -- An end of either in both is shared.
    have shared : ∀ x : P2, x ∈ [a, p, b, q] → FitP x → pt2 x ∈ legPoints (pt2 a) (.arc c t p) →
        pt2 x ∈ legPoints (pt2 b) (.arc c' t' q) → ∃ s ∈ S, pt2 s = pt2 x := fun x mx fx k1 k2 =>
      of_contains fS fx (t2 x mx (holds_of_kept fx (kept_bounds hl k1)) (holds_of_kept fx (kept_bounds hm k2)))
    by_contra none
    have not_end : ∀ x : P2, x ∈ [a, p, b, q] → FitP x → z ≠ pt2 x := by
      rintro x mx fx rfl
      exact none (shared x mx fx h1 h2)
    have z1 : 0 < -(turnOf t : ℝ) * cross2 (pt2 a) (pt2 p) z := by
      refine lt_of_le_of_ne (il.1 h1).2 fun e => ?_
      have s0 : -(turnOf t : ℝ) ≠ 0 := by rcases turnOf_or t with e | e <;> rw [e] <;> norm_num
      rcases mem_ends onp hl.ne ((mul_eq_zero.1 e.symm).resolve_left s0) (il.1 h1).1 with e | e
      exacts [not_end a (by simp) fa e, not_end p (by simp) fp e]
    have z2 : 0 < -(turnOf t' : ℝ) * cross2 (pt2 b) (pt2 q) z := by
      refine lt_of_le_of_ne (im.1 h2).2 fun e => ?_
      have s0 : -(turnOf t' : ℝ) ≠ 0 := by rcases turnOf_or t' with e | e <;> rw [e] <;> norm_num
      rcases mem_ends (onq.trans hk.symm) hm.ne ((mul_eq_zero.1 e.symm).resolve_left s0)
        ((im.1 h2).1.trans hk.symm) with e | e
      exacts [not_end b (by simp) fb e, not_end q (by simp) fq' e]
    obtain ⟨fi, i0, i1⟩ := inside_arc fa hl.fit hl.curve hl.ne
    have i2 : -(turnOf t' : ℝ) * cross2 (pt2 b) (pt2 q) (pt2 (Leg.inside a (.arc c t p))) < 0 := by
      by_contra n
      exact t1 _ (by simp) (holds_of_kept fi (kept_bounds hl (il.2 ⟨i0, i1.le⟩)))
        (holds_of_kept fi (kept_bounds hm (im.2 ⟨i0, not_lt.1 n⟩)))
    have none' : ∀ x : P2, x ∈ [a, p, b, q] → FitP x → pt2 x ∈ legPoints (pt2 b) (.arc c' t' q) →
        dsq (pt2 c) (pt2 x) = dsq (pt2 c) (pt2 a) → 0 < -(turnOf t : ℝ) * cross2 (pt2 a) (pt2 p) (pt2 x) → False := by
      intro x mx fx k2 k3 k4
      obtain ⟨s, ms, e⟩ := shared x mx fx (il.2 ⟨k3, k4.le⟩) k2
      have z0 : cross2 (pt2 a) (pt2 p) (pt2 s) = 0 := by
        rcases ends s ms with e' | e' <;> rw [e'] <;> simp only [cross2] <;> ring
      rw [← e, z0, mul_zero] at k4
      exact lt_irrefl _ k4
    rcases overlap hm.ne hk onq (il.1 h1).1 i0 z1 z2 i1 i2 with k | k
    · exact none' b (by simp) fb (im.2 ⟨hk, by simp [cross2]⟩) hk k
    · exact none' q (by simp) fq' (im.2 ⟨onq, by simp [cross2, mul_comm]⟩) onq k
  · refine meets_roots hl hm fS fq h1 h2 ?_ hr t1 t2
    rw [ev, (im.1 h2).1, sub_self]

/-- Two segments that go between the same two points have the middle in common, which the kernel lists. -/
private theorem back_ne {a p b q : P2} (fa : FitP a) (fp : FitP p) (fb : FitP b) (fq : FitP q) (ne : pt2 a ≠ pt2 p)
    (e1 : pt2 b = pt2 p) (e2 : pt2 q = pt2 a)
    (h : ∀ x ∈ Solid.segmentsMeet a p b q, pt2 x = pt2 a ∨ pt2 x = pt2 p) : False := by
  unfold Solid.segmentsMeet at h
  dsimp only at h
  split_ifs at h with k
  · have : Solid.left a p b = 0 := (left_eq_zero fa fp fb).2 (by rw [e1]; simp only [cross2]; ring)
    simp [this] at k
  have fit : ∀ {f g : P2 → Bool}, ∀ x ∈ [a, p].filter f ++ [b, q].filter g, FitP x := by
    intro f g x m
    rcases List.mem_append.1 m with m | m
    · have := (List.mem_filter.1 m).1
      simp only [List.mem_cons, List.not_mem_nil, or_false] at this
      rcases this with rfl | rfl <;> assumption
    · have := (List.mem_filter.1 m).1
      simp only [List.mem_cons, List.not_mem_nil, or_false] at this
      rcases this with rfl | rfl <;> assumption
  have ma := on_of_mem fb fq fa (by rw [e1, e2]; exact right_mem_segment ℝ _ _)
  have mp := on_of_mem fb fq fp (by rw [e1, e2]; exact left_mem_segment ℝ _ _)
  have la : a ∈ [a, p].filter fun x => Solid.left b q x = 0 && ((x.1 - b.1) * (x.1 - q.1)).sign ≤ 0 &&
      ((x.2 - b.2) * (x.2 - q.2)).sign ≤ 0 := List.mem_filter.2 ⟨by simp, ma⟩
  have lp : p ∈ [a, p].filter fun x => Solid.left b q x = 0 && ((x.1 - b.1) * (x.1 - q.1)).sign ≤ 0 &&
      ((x.2 - b.2) * (x.2 - q.2)).sign ≤ 0 := List.mem_filter.2 ⟨by simp, mp⟩
  obtain ⟨u, mu, eu⟩ := exists_mem_eraseDups _ le_rfl fit a (List.mem_append_left _ la)
  obtain ⟨v, mv, ev⟩ := exists_mem_eraseDups _ le_rfl fit p (List.mem_append_left _ lp)
  split at h
  · rename_i x y rest e
    have fx := fit x (mem_of_mem_eraseDups _ le_rfl x (by rw [e]; simp))
    have fy := fit y (mem_of_mem_eraseDups _ le_rfl y (by rw [e]; simp))
    have xy : pt2 y ≠ pt2 x := by
      generalize List.filter _ _ ++ List.filter _ _ = L at e
      cases L with
      | nil => simp at e
      | cons x' L =>
        rw [List.eraseDups_cons, List.cons.injEq] at e
        obtain ⟨rfl, e⟩ := e
        have my := mem_of_mem_eraseDups _ le_rfl y (e ▸ List.mem_cons_self ..)
        intro k
        have := (List.mem_filter.1 my).2
        rw [(p2_beq fy fx).2 k] at this
        simp at this
    have hx := h x (by rw [e]; simp)
    have hy := h y (by rw [e]; simp)
    have mid := h _ (List.mem_append_right _ (List.mem_singleton_self _))
    have m1 := (((eq_self fx.1).add (eq_self fy.1)).div (eqNat 2)).2
    have m2 := (((eq_self fx.2).add (eq_self fy.2)).div (eqNat 2)).2
    have half : pt2 x = pt2 y ↔ pt2 ((x.1 + y.1) / 2, (x.2 + y.2) / 2) = pt2 x := by
      simp only [pt2, Prod.ext_iff, m1, m2]
      constructor <;> rintro ⟨k1, k2⟩ <;> constructor <;> linarith
    have half' : pt2 x = pt2 y ↔ pt2 ((x.1 + y.1) / 2, (x.2 + y.2) / 2) = pt2 y := by
      simp only [pt2, Prod.ext_iff, m1, m2]
      constructor <;> rintro ⟨k1, k2⟩ <;> constructor <;> linarith
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact xy (hy.trans hx.symm)
    · rcases mid with m | m
      exacts [xy (half.2 (m.trans hx.symm)).symm, xy (half'.2 (m.trans hy.symm)).symm]
    · rcases mid with m | m
      exacts [xy (half'.2 (m.trans hy.symm)).symm, xy (half.2 (m.trans hx.symm)).symm]
    · exact xy (hy.trans hx.symm)
  · rename_i no
    generalize List.eraseDups (α := P2) _ = L at mu mv no
    match L, no with
    | [], _ => simp at mu
    | [w], _ =>
      rw [List.mem_singleton] at mu mv
      subst mu mv
      exact ne (eu.symm.trans ev)
    | x :: y :: r, no => exact no x y r rfl

/-- Two legs meet only at the points `S` that they share as ends, where the kernel finds no other. -/
theorem meets_spec {a b : P2} {l m : Leg} {S : List P2} (hl : Sound a l) (hm : Sound b m) (fS : ∀ s ∈ S, FitP s)
    (ends : ∀ s ∈ S, (pt2 s = pt2 a ∨ pt2 s = pt2 l.stop) ∧ (pt2 s = pt2 b ∨ pt2 s = pt2 m.stop))
    (one : (∀ s ∈ S, ∀ t ∈ S, pt2 s = pt2 t) ∨ pt2 b = pt2 l.stop ∧ pt2 m.stop = pt2 a)
    (h : Leg.meets (a, l) (b, m) S = some []) {z : ℝ × ℝ} (h1 : z ∈ legPoints (pt2 a) l)
    (h2 : z ∈ legPoints (pt2 b) m) : ∃ s ∈ S, pt2 s = z := by
  have al := hl.arc; have am := hm.arc
  cases l with
  | bend => exact al.elim
  | «to» p =>
    cases m with
    | bend => exact am.elim
    | arc c t q => exact meets_to_arc hl hm fS h h1 h2
    | «to» q =>
      have fp : FitP p := hl.fit
      have fq : FitP q := hm.fit
      have none : ∀ x ∈ Solid.segmentsMeet a p b q, FitP x → ∃ s ∈ S, pt2 s = pt2 x := by
        have body : (if ((Leg.box a (.to p)).meet (Leg.box b (.to q))).isNone = true then some [] else
            some ((Solid.segmentsMeet a p b q).filter (!S.contains ·))) = some [] := by
          unfold Leg.meets at h
          simp only [le_refl, ite_true] at h
          exact h
        split_ifs at body with e
        · exact (box_ne hl hm h1 h2 e).elim
        · intro x mx fx
          refine of_contains fS fx ?_
          have := List.filter_eq_nil_iff.1 (Option.some.inj body) x mx
          simpa using this
      have fits := fit_segmentsMeet hl.start fp hm.start fq
      rcases one with one | ⟨o1, o2⟩
      · rcases S with _ | ⟨s, S⟩
        · have := eq_of_segmentsMeet (u := z + (1, 0)) hl.start fp hm.start fq hl.ne hm.ne h1 h2 fun x mx => by
            obtain ⟨s, ms, -⟩ := none x mx (fits x mx)
            cases ms
          simp at this
        · refine ⟨s, List.mem_cons_self .., (eq_of_segmentsMeet hl.start fp hm.start fq hl.ne hm.ne h1 h2
            fun x mx => ?_).symm⟩
          obtain ⟨t, mt, e⟩ := none x mx (fits x mx)
          exact e.symm.trans (one t mt s (List.mem_cons_self ..))
      · refine (back_ne hl.start fp hm.start fq hl.ne o1 o2 fun x mx => ?_).elim
        obtain ⟨t, mt, e⟩ := none x mx (fits x mx)
        exact e ▸ (ends t mt).1
  | arc c t p =>
    cases m with
    | bend => exact am.elim
    | arc c' t' q => exact meets_arc_arc hl hm fS (fun s ms => (ends s ms).1) h h1 h2
    | «to» q => exact meets_to_arc hm hl fS (meets_swap S ▸ h) h2 h1

end LeanKernel.Planar
