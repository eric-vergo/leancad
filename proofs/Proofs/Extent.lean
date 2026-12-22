import LeanKernel.Ops
import Proofs.Bounds

/-!
# Volume bounds and bounding boxes

This file proves that a solid's volume lies between the two numbers the kernel gives for it as a whole, and that the
bounding box assigned to each primitive shape contains the shape.

## Main statements

* `LeanKernel.Solid.volumeBetween_spec`: a solid's volume lies between the two numbers the kernel gives.
* `LeanKernel.Solid.block_boxed`, `LeanKernel.Solid.ball_boxed`, `LeanKernel.Solid.cylinder_boxed`,
  `LeanKernel.Solid.ring_boxed`: blocks, balls, cylinders and tori lie in their bounding boxes.

## Tags

bounding box, volume, interval arithmetic, torus, cylinder
-/

open MeasureTheory

namespace LeanKernel

theorem Box.shut (b : Box) : {p : R3 | b.ivs.Rel Iv.Holds (V3.at_ p)} =ᵐ[MeasureTheory.volume] b.set := by
  have e : {p : R3 | b.ivs.Rel Iv.Holds (V3.at_ p)} =
      Set.Icc ![(b.lo.1 : ℝ), b.lo.2.1, b.lo.2.2] ![(b.hi.1 : ℝ), b.hi.2.1, b.hi.2.2] := by
    ext p; simp only [Set.mem_ofPred_eq, V3.Rel, Iv.Holds, Box.ivs, V3.at_, Set.mem_Icc, Pi.le_def, Fin.forall_fin_succ]
    simp; tauto
  rw [e]; exact Measure.univ_pi_Ioc_ae_eq_Icc.symm

namespace Solid

/-- A solid's volume lies between the two numbers the kernel gives without its checks, whatever its surfaces are. -/
theorem volumeBetweenUnchecked_spec {s : Solid} (hs : s.Fit) (hb : s.Boxed) {n : ℕ} {lo hi : ℚ}
    (h : s.volumeBetweenUnchecked n = some (lo, hi)) :
    (lo : ℝ) ≤ volume.real s.body ∧ volume.real s.body ≤ hi := by
  simp only [volumeBetweenUnchecked, bind, Option.bind_eq_some_iff] at h
  obtain ⟨b, e, h⟩ := h
  split_ifs at h with k
  simp only [Bool.and_eq_true, decide_eq_true_iff] at k
  have q := bounds_spec (b.volume / (2 ^ n : ℕ)) n hs (b := b) ⟨k.1.1, k.1.2, k.2⟩
  have w : volume.real s.body = volume.real (s.body ∩ b.set) := by
    have i : s.body ∩ {p : R3 | b.ivs.Rel Iv.Holds (V3.at_ p)} = s.body := Set.inter_eq_left.2 (extent_spec hb b e)
    rw [← measureReal_congr (ae_eq_set_inter (by rfl) b.shut), i]
  rw [w]; rw [Option.some.inj h] at q; exact q

/-- A solid's volume lies between the two numbers the kernel gives, whatever its surfaces are. -/
theorem volumeBetween_spec {s : Solid} (hs : s.Fit) (hb : s.Boxed) {n : ℕ} {lo hi : ℚ} (h : s.volumeBetween n = some (lo, hi)) :
    (lo : ℝ) ≤ volume.real s.body ∧ volume.real s.body ≤ hi := by
  unfold volumeBetween at h
  split at h
  · cases h
  exact volumeBetweenUnchecked_spec hs hb h

/-! ### Bounding boxes of the primitive shapes -/

theorem point_spec {c : P3} (hc : c.Fit) : (Box.point c).ivs.Rel Iv.Holds c.real :=
  ⟨Iv.ofSurd_spec _ hc.1.real, Iv.ofSurd_spec _ hc.2.1.real, Iv.ofSurd_spec _ hc.2.2.real⟩

theorem up_spec {x : Surd} (hx : x.Fit) : x.val ≤ up x := (Iv.ofSurd_spec Iv.bits hx.real).2

/-- A point within `r` of a point of the box along each axis lies in the box enlarged by `r`. -/
theorem grow_spec {b : Box} {p q : V3 ℝ} {r : ℚ} (h : b.ivs.Rel Iv.Holds q) (x : |p.x - q.x| ≤ r) (y : |p.y - q.y| ≤ r)
    (z : |p.z - q.z| ≤ r) : (b.grow r).ivs.Rel Iv.Holds p := by
  have k : ∀ {i : Iv} {s t : ℝ}, i.Holds s → |t - s| ≤ r → Iv.Holds ⟨i.lo - r, i.hi + r⟩ t := fun {i s t} h k => by
    have k := abs_le.1 k; have := h.1; have := h.2
    constructor <;> push_cast <;> linarith
  exact ⟨k (i := ⟨b.lo.1, b.hi.1⟩) h.1 x, k (i := ⟨b.lo.2.1, b.hi.2.1⟩) h.2.1 y, k (i := ⟨b.lo.2.2, b.hi.2.2⟩) h.2.2 z⟩

/-- The distance of a point from a centre bounds each coordinate of its offset from it. -/
theorem parts_le {w : V3 ℝ} {r : ℝ} (r0 : 0 ≤ r) (h : w.dot w ≤ r * r) : |w.x| ≤ r ∧ |w.y| ≤ r ∧ |w.z| ≤ r := by
  simp only [V3.dot] at h
  refine ⟨?_, ?_, ?_⟩ <;> refine abs_le_of_sq_le_sq ?_ r0 <;> nlinarith [mul_self_nonneg w.x, mul_self_nonneg w.y, mul_self_nonneg w.z]

theorem sign_le : ∀ x : ℝ, SignType.sign x ≤ 0 ↔ x ≤ 0 := fun x => by
  rcases lt_trichotomy x 0 with l | rfl | l
  · simp [sign_neg l, l.le]
  · simp
  · rw [sign_pos l]; exact ⟨fun n => absurd n (by decide), fun n => absurd l n.not_gt⟩

theorem mem_one {s : Surf} {x : Option Box} {p : R3} (h : p ∈ body (prim [(s, false)] x)) : s.sideAt (V3.at_ p) ≤ 0 := by
  simpa [body] using h

theorem fit_one : (1 : Surd).Fit := Surd.fit_ofRat 1

theorem real_sub (p q : P3) : V3.real (p - q) = V3.real p - V3.real q := by
  change (⟨(p.x - q.x).val, (p.y - q.y).val, (p.z - q.z).val⟩ : V3 ℝ) = ⟨p.x.val - q.x.val, p.y.val - q.y.val, p.z.val - q.z.val⟩
  simp only [Surd.val_sub]

theorem real_neg (p : P3) : V3.real (-p) = ⟨-p.real.x, -p.real.y, -p.real.z⟩ := by
  change (⟨(-p.x).val, (-p.y).val, (-p.z).val⟩ : V3 ℝ) = ⟨-p.x.val, -p.y.val, -p.z.val⟩
  simp only [Surd.val_neg]

theorem not_sign_le {x : Surd} (hx : x.Fit) (h : ¬ x.sign ≤ 0) : 0 < x.val := by
  rw [Surd.sign_spec hx] at h
  by_contra n
  exact h (by have := (sign_le x.val).2 (not_lt.1 n); revert this; generalize SignType.sign x.val = s; cases s <;> decide)

/-- A ball lies in its bounding box. -/
theorem ball_boxed {c : P3} {r : Surd} (hc : c.Fit) (hr : r.Fit) : (ball c r).Boxed := by
  unfold ball; split_ifs with h
  · trivial
  rintro x ⟨⟩ p q
  have r0 := not_sign_le hr h
  have q : (V3.at_ p - V3.of c).dot (V3.at_ p - V3.of c) - (r * r).val ≤ 0 := (sign_le _).1 (mem_one q)
  rw [Surd.val_mul hr.real hr.real] at q
  obtain ⟨x, y, z⟩ := parts_le r0.le (by linarith)
  have u := up_spec hr
  exact grow_spec (point_spec hc) (x.trans u) (y.trans u) (z.trans u)

/-- A torus lies in its bounding box, a spindle (lemon) torus included. -/
theorem ring_boxed {c a : P3} {R r : Surd} (hc : c.Fit) (ha : a.Fit) (hR : R.Fit) (hr : r.Fit) : (ring c a R r).Boxed := by
  unfold ring
  by_cases h : (decide (r.sign ≤ 0) || R.isZero || a.isZero) = true
  · rw [ite_eq_left h]; trivial
  rw [ite_eq_right h]; dsimp only
  simp only [Bool.or_eq_true, decide_eq_true_iff, not_or] at h
  rintro x ⟨⟩ p q
  have r0 := not_sign_le hr h.1.1
  have sf : (R * R - r * r).val = R.val * R.val - r.val * r.val := by
    rw [Surd.val_sub, Surd.val_mul hR.real hR.real, Surd.val_mul hr.real hr.real]
  have q : (Surf.torus c a R r).sideAt (V3.at_ p) ≤ 0 := mem_one q
  set w := V3.at_ p - V3.of c with hw
  have tw : Surf.twice c R r (V3.at_ p) = w.dot w + (R.val * R.val - r.val * r.val) := by rw [← sf]; rfl
  have w0 : 0 ≤ w.dot w := by simp only [V3.dot]; nlinarith [mul_self_nonneg w.x, mul_self_nonneg w.y, mul_self_nonneg w.z]
  simp only [Surf.sideAt, tw] at q
  by_cases n : R.sign < 0
  · have n' := (sign_lt hR).1 n
    rw [ite_eq_left n'] at q
    have k : w.dot w ≤ r.val * r.val - R.val * R.val := by
      by_contra l
      rw [ite_eq_right (by linarith), ite_eq_right (fun e => by linarith [e.1])] at q
      exact absurd q (by decide)
    have u : √(r.val * r.val - R.val * R.val) ≤ ((Iv.sqrtOfSquare (.ofSurd (r * r - R * R))).hi : ℚ) := by
      have f := (Surd.sub_fit (Surd.mul_fit hr hr).1 (Surd.mul_fit hR hR).1).1
      have v : (r * r - R * R).val = r.val * r.val - R.val * R.val := by
        rw [Surd.val_sub, Surd.val_mul hR.real hR.real, Surd.val_mul hr.real hr.real]
      have := (Iv.sqrtOfSquare_spec Iv.bits (Iv.ofSurd_spec Iv.bits f.real) (by rw [v]; linarith)).2
      rwa [v] at this
    obtain ⟨x, y, z⟩ := parts_le (Real.sqrt_nonneg _) (k.trans (Real.mul_self_sqrt (by linarith)).ge)
    rw [ite_eq_left n]
    exact grow_spec (point_spec hc) (x.trans u) (y.trans u) (z.trans u)
  · have n' : ¬ R.val < 0 := fun l => n ((sign_lt hR).2 l)
    rw [ite_eq_right n'] at q
    have R0 := not_lt.1 n'
    have k : w.dot w ≤ (R.val + r.val) * (R.val + r.val) := by
      by_cases t : w.dot w + (R.val * R.val - r.val * r.val) < 0
      · nlinarith
      rw [ite_eq_right t] at q
      have q := (sign_le _).1 q
      have aa : 0 ≤ (1 / a.dot a).val * ((V3.of a).dot w * (V3.of a).dot w) := by
        rw [(Surd.div_spec fit_one (fit_dot ha ha)).2]
        have e : (a.dot a).val = a.real.dot a.real := (is_alike.dot (is_real ha) (is_real ha)).2
        rw [e, Surd.val_one]
        refine mul_nonneg (div_nonneg (by norm_num) ?_) (mul_self_nonneg _)
        simp only [V3.dot]; nlinarith [mul_self_nonneg a.real.x, mul_self_nonneg a.real.y, mul_self_nonneg a.real.z]
      have pe : (Surf.torus c a R r).poly (V3.at_ p) = (w.dot w + (R.val * R.val - r.val * r.val)) * (w.dot w + (R.val * R.val - r.val * r.val)) -
          4 * R.val * R.val * (w.dot w - (1 / a.dot a).val * ((V3.of a).dot w * (V3.of a).dot w)) := by
        have f : (4 * R * R).val = 4 * R.val * R.val := by
          have four : (4 : Surd).val = 4 := (Surd.val_ofRat 4).trans (by norm_num)
          have real : (4 : Surd).Real := Surd.real_ofRat 4
          rw [Surd.val_mul (Surd.real_mul real hR.real) hR.real, Surd.val_mul real hR.real, four]
        rw [← sf, ← f]; rfl
      rw [pe] at q
      set d := √(w.dot w)
      have dd : d * d = w.dot w := Real.mul_self_sqrt w0
      have d0 : 0 ≤ d := Real.sqrt_nonneg _
      have i : (d * d + (R.val * R.val - r.val * r.val)) * (d * d + (R.val * R.val - r.val * r.val)) ≤ (2 * R.val * d) * (2 * R.val * d) := by
        rw [dd]
        have : 2 * R.val * d * (2 * R.val * d) = 4 * R.val * R.val * w.dot w := by rw [← dd]; ring
        rw [this]; nlinarith [mul_nonneg (mul_nonneg (by linarith : (0:ℝ) ≤ 4 * R.val) R0) aa]
      have j : d * d + (R.val * R.val - r.val * r.val) ≤ 2 * R.val * d := abs_le_of_sq_le_sq' (by nlinarith) (by positivity) |>.2
      have l : d - R.val ≤ r.val := by
        by_contra m; have m := not_le.1 m; nlinarith
      rw [← dd]; exact mul_self_le_mul_self d0 (by linarith)
    have u := up_spec (Surd.add_fit hR hr).1
    rw [Surd.val_add] at u
    obtain ⟨x, y, z⟩ := parts_le (by linarith) k
    rw [ite_eq_right n]
    exact grow_spec (point_spec hc) (x.trans u) (y.trans u) (z.trans u)

/-- `Solid.block` refuses its two corners, or gives the six half-spaces between them. -/
theorem block_cases (lo hi : P3) : (∃ why, block lo hi = .refused why) ∨
    block lo hi = .prim [(.plane (vec 1 0 0) hi.x, false), (.plane (vec 0 1 0) hi.y, false),
      (.plane (vec 0 0 1) hi.z, false), (.plane (vec (-1) 0 0) (-lo.x), false),
      (.plane (vec 0 (-1) 0) (-lo.y), false), (.plane (vec 0 0 (-1)) (-lo.z), false)]
      (some ((Box.point lo).join (Box.point hi))) := by
  unfold block
  split
  · exact .inl ⟨_, rfl⟩
  dsimp only
  split
  · exact .inl ⟨_, rfl⟩
  · exact .inr rfl

/-- A block lies in its bounding box. -/
theorem block_boxed {lo hi : P3} (hl : lo.Fit) (hh : hi.Fit) : (block lo hi).Boxed := by
  rcases block_cases lo hi with ⟨why, e⟩ | e <;> rw [e]
  · trivial
  rintro x ⟨⟩ p q
  simp only [body, List.forall_mem_cons, Bool.false_eq_true, ite_false, Set.mem_ofPred_eq, Surf.sideAt, sign_le, Surf.poly, V3.dot, V3.of,
    V3.at_, vec, Arith.of, Surd.val_neg] at q
  have o : (1 : Surd).val = 1 := Surd.val_one
  have z : (0 : Surd).val = 0 := Surd.val_nil
  have m : (-1 : Surd).val = -1 := by rw [Surd.val_neg, o]
  simp only [o, z, m] at q
  obtain ⟨x1, y1, z1, x0, y0, z0, -⟩ := q
  have l := point_spec hl; have h := point_spec hh
  simp only [V3.Rel, Iv.Holds, Box.ivs, V3.real] at l h
  simp only [V3.Rel, Iv.Holds, Box.ivs, V3.at_, Box.join]; push_cast
  refine ⟨⟨min_le_iff.2 (.inl ?_), le_max_iff.2 (.inr ?_)⟩, ⟨min_le_iff.2 (.inl ?_), le_max_iff.2 (.inr ?_)⟩,
    ⟨min_le_iff.2 (.inl ?_), le_max_iff.2 (.inr ?_)⟩⟩ <;>
    linarith [l.1.1, l.2.1.1, l.2.2.1, h.1.2, h.2.1.2, h.2.2.2]

/-- A vector perpendicular to an axis reaches no further along `x` than the share of its length that is not along
the axis. -/
theorem square_reach {e a : V3 ℝ} {r : ℝ} (r0 : 0 ≤ r) (A : 0 < a.dot a) (s : a.dot e = 0) (h : e.dot e ≤ r * r) :
    |e.x| ≤ r * √(1 - a.x * a.x / a.dot a) ∧ |e.y| ≤ r * √(1 - a.y * a.y / a.dot a) ∧ |e.z| ≤ r * √(1 - a.z * a.z / a.dot a) := by
  have k : ∀ {x y z u v w : ℝ}, 0 < u * u + v * v + w * w → u * x + v * y + w * z = 0 → x * x + y * y + z * z ≤ r * r →
      |x| ≤ r * √(1 - u * u / (u * u + v * v + w * w)) := by
    intro x y z u v w A s h
    have i : x * x * (u * u + v * v + w * w) ≤ r * r * (v * v + w * w) := by
      have e : u * x = -(v * y + w * z) := by linarith
      have c : (u * x) * (u * x) ≤ (y * y + z * z) * (v * v + w * w) := by rw [e]; nlinarith [mul_self_nonneg (v * z - w * y)]
      nlinarith [mul_le_mul_of_nonneg_right h (by nlinarith [mul_self_nonneg v, mul_self_nonneg w] : 0 ≤ v * v + w * w)]
    have g : 1 - u * u / (u * u + v * v + w * w) = (v * v + w * w) / (u * u + v * v + w * w) := by
      rw [eq_div_iff A.ne', sub_mul, div_mul_cancel₀ _ A.ne']; ring
    have g0 : 0 ≤ (v * v + w * w) / (u * u + v * v + w * w) :=
      div_nonneg (by nlinarith [mul_self_nonneg v, mul_self_nonneg w]) A.le
    rw [g]
    refine abs_le_of_sq_le_sq ?_ (mul_nonneg r0 (Real.sqrt_nonneg _))
    rw [mul_pow, Real.sq_sqrt g0, ← mul_div_assoc, le_div_iff₀ A]; nlinarith
  simp only [V3.dot] at A s h ⊢
  refine ⟨k A s h, ?_, ?_⟩
  · have := k (x := e.y) (y := e.x) (z := e.z) (u := a.y) (v := a.x) (w := a.z) (by linarith) (by linarith) (by linarith)
    rwa [show a.y * a.y + a.x * a.x + a.z * a.z = a.x * a.x + a.y * a.y + a.z * a.z by ring] at this
  · have := k (x := e.z) (y := e.x) (z := e.y) (u := a.z) (v := a.x) (w := a.y) (by linarith) (by linarith) (by linarith)
    rwa [show a.z * a.z + a.x * a.x + a.y * a.y = a.x * a.x + a.y * a.y + a.z * a.z by ring] at this

/-- The extent that the kernel computes is at least as large as the reach in `square_reach`. -/
theorem reach_spec {a : P3} (ha : a.Fit) {x r : Surd} (hx : x.Fit) (hr : r.Fit) (r0 : 0 ≤ r.val) (n : x.val * x.val ≤ a.real.dot a.real) :
    r.val * √(1 - x.val * x.val / a.real.dot a.real) ≤ ((if (1 - x * x / a.dot a).isZero then 0 else
      Iv.up (up r * (Iv.sqrtOfSquare (.ofSurd (1 - x * x / a.dot a))).hi) : ℚ) : ℝ) := by
  have d := Surd.div_spec (Surd.mul_fit hx hx).1 (fit_dot ha ha)
  have f := (Surd.sub_fit fit_one d.1).1
  have e : (a.dot a).val = a.real.dot a.real := (is_alike.dot (is_real ha) (is_real ha)).2
  have v : (1 - x * x / a.dot a).val = 1 - x.val * x.val / a.real.dot a.real := by
    rw [Surd.val_sub, d.2, e, Surd.val_mul hx.real hx.real, Surd.val_one]
  have v0 : 0 ≤ 1 - x.val * x.val / a.real.dot a.real :=
    sub_nonneg.2 (div_le_one_of_le₀ n ((mul_self_nonneg _).trans n))
  rw [← v] at v0 ⊢
  split_ifs with z
  · rw [(Surd.isZero_spec f).1 z]; simp
  · refine le_trans ?_ (Iv.le_up _ _)
    push_cast
    exact mul_le_mul (up_spec hr) (Iv.sqrtOfSquare_spec Iv.bits (Iv.ofSurd_spec Iv.bits f.real) v0).2 (Real.sqrt_nonneg _) (r0.trans (up_spec hr))

/-- A coordinate of a point between the two ends of an axis, and no further from it than `g`, lies in the hull of the
intervals of the two ends, enlarged by `g`. -/
theorem mid {i j : Iv} {t u v d x : ℝ} {g : ℚ} (t0 : 0 ≤ t) (t1 : t ≤ 1) (I : i.Holds u) (J : j.Holds (u + v))
    (D : -(g : ℝ) ≤ d ∧ d ≤ g) (e : x = u + t * v + d) :
    ((min i.lo j.lo - g : ℚ) : ℝ) ≤ x ∧ x ≤ ((max i.hi j.hi + g : ℚ) : ℝ) := by
  have k : u + t * v = (1 - t) * u + t * (u + v) := by ring
  have s0 := sub_nonneg.2 t1
  rw [e, k]; push_cast
  constructor
  · have a := mul_le_mul_of_nonneg_left ((min_le_left (i.lo : ℝ) j.lo).trans I.1) s0
    have b := mul_le_mul_of_nonneg_left ((min_le_right (i.lo : ℝ) j.lo).trans J.1) t0
    linarith [D.1]
  · have a := mul_le_mul_of_nonneg_left (I.2.trans (le_max_left (i.hi : ℝ) j.hi)) s0
    have b := mul_le_mul_of_nonneg_left (J.2.trans (le_max_right (i.hi : ℝ) j.hi)) t0
    linarith [D.2]

/-- A cylinder lies in its bounding box. -/
theorem cylinder_boxed {p q : P3} {r : Surd} (hp : p.Fit) (hq : q.Fit) (hr : r.Fit) : (cylinder p q r).Boxed := by
  unfold cylinder; dsimp only; split_ifs with h
  · trivial
  simp only [Bool.or_eq_true, decide_eq_true_iff, not_or] at h
  have r0 := not_sign_le hr h.1
  set a := q - p with ea
  have ha : a.Fit := ⟨(Surd.sub_fit hq.1 hp.1).1, (Surd.sub_fit hq.2.1 hp.2.1).1, (Surd.sub_fit hq.2.2 hp.2.2).1⟩
  have ar : a.real = q.real - p.real := real_sub q p
  have A : 0 < a.real.dot a.real := by
    simp only [V3.dot]
    by_contra n
    have x : a.real.x = 0 := by nlinarith [mul_self_nonneg a.real.x, mul_self_nonneg a.real.y, mul_self_nonneg a.real.z]
    have y : a.real.y = 0 := by nlinarith [mul_self_nonneg a.real.x, mul_self_nonneg a.real.y, mul_self_nonneg a.real.z]
    have z : a.real.z = 0 := by nlinarith [mul_self_nonneg a.real.x, mul_self_nonneg a.real.y, mul_self_nonneg a.real.z]
    exact h.2 (by simp only [V3.isZero, Bool.and_eq_true]
                  exact ⟨⟨(Surd.isZero_spec ha.1).2 x, (Surd.isZero_spec ha.2.1).2 y⟩, (Surd.isZero_spec ha.2.2).2 z⟩)
  rintro b ⟨⟩ s m
  simp only [body, List.forall_mem_cons, Bool.false_eq_true, ite_false, Set.mem_ofPred_eq, Surf.sideAt, sign_le] at m
  obtain ⟨m1, m2, m3, -⟩ := m
  set w := V3.at_ s - V3.of p with ew
  have aa : (a.dot a).val = a.real.dot a.real := (is_alike.dot (is_real ha) (is_real ha)).2
  have m1 : w.dot w - (1 / a.dot a).val * (a.real.dot w * a.real.dot w) - (r * r).val ≤ 0 := m1
  rw [(Surd.div_spec fit_one (fit_dot ha ha)).2, aa, Surd.val_mul hr.real hr.real, Surd.val_one] at m1
  have m2 : a.real.dot (V3.at_ s) - (a.dot q).val ≤ 0 := m2
  rw [(is_alike.dot (is_real ha) (is_real hq)).2] at m2
  have m3 : (V3.real (-a)).dot (V3.at_ s) - (-(a.dot p)).val ≤ 0 := m3
  rw [real_neg, Surd.val_neg, (is_alike.dot (is_real ha) (is_real hp)).2] at m3
  -- We split `w` into a component along the axis and the rest, which is perpendicular to it.
  obtain ⟨t, ht⟩ : ∃ t, t = a.real.dot w / a.real.dot a.real := ⟨_, rfl⟩
  have ht' : a.real.dot w = t * a.real.dot a.real := by rw [ht, div_mul_cancel₀ _ A.ne']
  have wx : w.x = s 0 - p.real.x := rfl
  have wy : w.y = s 1 - p.real.y := rfl
  have wz : w.z = s 2 - p.real.z := rfl
  have qx : q.real.x = p.real.x + a.real.x := by rw [ar]; change _ = _ + (_ - _); ring
  have qy : q.real.y = p.real.y + a.real.y := by rw [ar]; change _ = _ + (_ - _); ring
  have qz : q.real.z = p.real.z + a.real.z := by rw [ar]; change _ = _ + (_ - _); ring
  have t0 : 0 ≤ t := by
    have : 0 ≤ a.real.dot w := by simp only [V3.dot, V3.at_] at m3 ⊢; rw [wx, wy, wz]; linarith
    rw [ht]; exact div_nonneg this A.le
  have t1 : t ≤ 1 := by
    have : a.real.dot w ≤ a.real.dot a.real := by
      simp only [V3.dot, V3.at_, qx, qy, qz] at m2 ⊢; rw [wx, wy, wz]; linarith
    rw [ht]; exact div_le_one_of_le₀ this A.le
  let e : V3 ℝ := ⟨w.x - t * a.real.x, w.y - t * a.real.y, w.z - t * a.real.z⟩
  have sq : a.real.dot e = 0 := by
    have : a.real.dot e = a.real.dot w - t * a.real.dot a.real := by simp only [V3.dot, e]; ring
    rw [this, ht']; ring
  have len : e.dot e ≤ r.val * r.val := by
    have i : e.dot e = w.dot w - 2 * t * a.real.dot w + t * t * a.real.dot a.real := by simp only [V3.dot, e]; ring
    have j : 1 / a.real.dot a.real * (a.real.dot w * a.real.dot w) = t * t * a.real.dot a.real := by
      rw [ht']; field_simp
    rw [j] at m1; rw [i, ht']; linarith
  obtain ⟨ex, ey, ez⟩ := square_reach r0.le A sq len
  have le : a.real.x * a.real.x ≤ a.real.dot a.real ∧ a.real.y * a.real.y ≤ a.real.dot a.real ∧ a.real.z * a.real.z ≤ a.real.dot a.real := by
    simp only [V3.dot]
    refine ⟨?_, ?_, ?_⟩ <;> nlinarith [mul_self_nonneg a.real.x, mul_self_nonneg a.real.y, mul_self_nonneg a.real.z]
  have fx := abs_le.1 (ex.trans (reach_spec ha ha.1 hr r0.le le.1))
  have fy := abs_le.1 (ey.trans (reach_spec ha ha.2.1 hr r0.le le.2.1))
  have fz := abs_le.1 (ez.trans (reach_spec ha ha.2.2 hr r0.le le.2.2))
  have P := point_spec hp; have Q := point_spec hq
  exact ⟨mid t0 t1 P.1 (qx ▸ Q.1) fx (by simp only [e, wx, V3.at_]; ring), mid t0 t1 P.2.1 (qy ▸ Q.2.1) fy (by simp only [e, wy, V3.at_]; ring),
    mid t0 t1 P.2.2 (qz ▸ Q.2.2) fz (by simp only [e, wz, V3.at_]; ring)⟩

/-! ### Their numbers are fit -/

theorem fit_sub3 {p q : P3} (hp : p.Fit) (hq : q.Fit) : (p - q).Fit :=
  ⟨(Surd.sub_fit hp.1 hq.1).1, (Surd.sub_fit hp.2.1 hq.2.1).1, (Surd.sub_fit hp.2.2 hq.2.2).1⟩
theorem fit_neg3 {p : P3} (hp : p.Fit) : (-p).Fit := ⟨(Surd.neg_fit hp.1).1, (Surd.neg_fit hp.2.1).1, (Surd.neg_fit hp.2.2).1⟩

theorem ball_fit {c : P3} {r : Surd} (hc : c.Fit) (hr : r.Fit) : (ball c r).Fit := by
  unfold ball; split_ifs
  · trivial
  · simp only [Fit, List.forall_mem_singleton]; exact ⟨hc, (Surd.mul_fit hr hr).1⟩

theorem ring_fit {c a : P3} {R r : Surd} (hc : c.Fit) (ha : a.Fit) (hR : R.Fit) (hr : r.Fit) : (ring c a R r).Fit := by
  unfold ring
  by_cases h : (decide (r.sign ≤ 0) || R.isZero || a.isZero) = true
  · rw [ite_eq_left h]; trivial
  · rw [ite_eq_right h]; simp only [Fit, List.forall_mem_singleton]; exact ⟨hc, ha, hR, hr⟩

theorem cylinder_fit {p q : P3} {r : Surd} (hp : p.Fit) (hq : q.Fit) (hr : r.Fit) : (cylinder p q r).Fit := by
  have a := fit_sub3 hq hp
  unfold cylinder; dsimp only; split_ifs
  · trivial
  · simp only [Fit, List.forall_mem_cons]
    exact ⟨⟨hp, a, (Surd.mul_fit hr hr).1⟩, ⟨a, fit_dot a hq⟩, ⟨fit_neg3 a, (Surd.neg_fit (fit_dot a hp)).1⟩, by simp⟩

theorem block_fit {lo hi : P3} (hl : lo.Fit) (hh : hi.Fit) : (block lo hi).Fit := by
  have o : (1 : Surd).Fit := fit_one
  have z : (0 : Surd).Fit := Surd.fit_ofRat 0
  have m : (-1 : Surd).Fit := (Surd.neg_fit o).1
  rcases block_cases lo hi with ⟨why, e⟩ | e <;> rw [e]
  · trivial
  simp only [Fit, List.forall_mem_cons]
  exact ⟨⟨⟨o, z, z⟩, hh.1⟩, ⟨⟨z, o, z⟩, hh.2.1⟩, ⟨⟨z, z, o⟩, hh.2.2⟩, ⟨⟨m, z, z⟩, (Surd.neg_fit hl.1).1⟩,
    ⟨⟨z, m, z⟩, (Surd.neg_fit hl.2.1).1⟩, ⟨⟨z, z, m⟩, (Surd.neg_fit hl.2.2).1⟩, by simp⟩

end Solid
end LeanKernel
