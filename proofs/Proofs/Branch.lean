import LeanKernel.Own
import Proofs.Infinity

/-!
# One branch of a conic, and the lines beside it

The kernel shows that a turned conic keeps a part in a box in the half-plane of the distance from its axis and the height along it
(`Solid.turnedUnder`). In this file we prove the parts of that: the points inside a conic that is convex, or that a line passes without crossing it, are all on
one convex branch of it on each side of that line, and a line that does not cross the branch has all of it on one side.

It rests on one inequality. Let `F` be the polynomial of the conic with a third coordinate added to make its terms of one degree, and `B` its bilinear form.
For points `p` and `o` inside, the combination of both that lies on the line has `F` at least zero, so that `B p o ≤ 0`; and so `F` is below zero between them.

## Main statements

* `LeanKernel.Solid.besideBranch_spec`: a row that passes `Solid.besideBranch` holds all points inside the conic on the branch that `Solid.oneBranch` shows.
* `LeanKernel.Solid.aboutAxis_spec`: the rows of the sides about an axis hold the distance from it and the height along it of each point that the sides keep.

## Tags

conic, tangent line, supporting line, surface of revolution
-/

namespace LeanKernel

/-- A conic's polynomial `A x² + B x y + C y² + D x + E y + G` with the coordinate `w` added that makes all of its terms quadratic. -/
def formAt (A B C D E G x y w : ℝ) : ℝ := A * x * x + B * x * y + C * y * y + D * x * w + E * y * w + G * w * w

namespace Solid

/-! ### In real numbers -/

theorem quadratic_nonneg {a b c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (h : 0 ≤ 4 * a * c - b * b) (t w : ℝ) : 0 ≤ a * t * t + b * t * w + c * w * w := by
  rcases ha.eq_or_lt with rfl | a0
  · have : b = 0 := by nlinarith [mul_self_nonneg b]
    subst this
    nlinarith [mul_nonneg hc (mul_self_nonneg w)]
  · have : 0 ≤ 4 * a * (a * t * t + b * t * w + c * w * w) := by
      nlinarith [mul_self_nonneg (2 * a * t + b * w), mul_nonneg h (mul_self_nonneg w)]
    exact nonneg_of_mul_nonneg_right this (by linarith)

theorem quadratic_pos {a b c : ℝ} (ha : 0 < a) (h : 0 < 4 * a * c - b * b) (t : ℝ) : 0 < a * t * t + b * t + c := by
  have : 0 < 4 * a * (a * t * t + b * t + c) := by nlinarith [mul_self_nonneg (2 * a * t + b)]
  exact (mul_pos_iff_of_pos_left (by linarith)).1 this

/-- The polynomial on the line `α x + β y = d w`, in terms of the coordinate `t` along it. -/
theorem formAt_line {A B C D E G α β d x y w : ℝ} (n : 0 < α * α + β * β) (h : α * x + β * y = d * w) :
    ∃ t, formAt A B C D E G x y w =
      (A * β * β - B * α * β + C * α * α) * t * t +
      ((B * (α * (d / (α * α + β * β))) + 2 * C * (β * (d / (α * α + β * β))) + E) * α -
        (2 * A * (α * (d / (α * α + β * β))) + B * (β * (d / (α * α + β * β))) + D) * β) * t * w +
      (A * (α * (d / (α * α + β * β))) * (α * (d / (α * α + β * β))) + B * (α * (d / (α * α + β * β))) * (β * (d / (α * α + β * β))) +
        C * (β * (d / (α * α + β * β))) * (β * (d / (α * α + β * β))) + D * (α * (d / (α * α + β * β))) + E * (β * (d / (α * α + β * β))) + G) * w * w := by
  obtain ⟨k, hk⟩ : ∃ k, k = d / (α * α + β * β) := ⟨_, rfl⟩
  have kd : k * (α * α + β * β) = d := by rw [hk, div_mul_cancel₀ _ n.ne']
  rw [← hk]
  refine ⟨(α * y - β * x) / (α * α + β * β), ?_⟩
  obtain ⟨t, ht⟩ : ∃ t, t = (α * y - β * x) / (α * α + β * β) := ⟨_, rfl⟩
  have td : t * (α * α + β * β) = α * y - β * x := by rw [ht, div_mul_cancel₀ _ n.ne']
  rw [← ht]
  have ex : x = α * k * w - β * t := mul_right_cancel₀ n.ne' (by linear_combination α * h - α * w * kd + β * td)
  have ey : y = β * k * w + α * t := mul_right_cancel₀ n.ne' (by linear_combination β * h - β * w * kd - α * td)
  rw [ex, ey, formAt]
  ring

/-- The bilinear form of two points inside, where no line at infinity crosses the conic. -/
theorem polar_of_convex {A B C D E G x y u v : ℝ} (ha : 0 ≤ A) (hc : 0 ≤ C) (h : 0 ≤ 4 * A * C - B * B)
    (hp : formAt A B C D E G x y 1 ≤ 0) (ho : formAt A B C D E G u v 1 < 0) :
    2 * A * x * u + B * (x * v + u * y) + 2 * C * y * v + D * (x + u) + E * (y + v) + 2 * G ≤ 0 := by
  have := quadratic_nonneg ha hc h (x - u) (y - v)
  simp only [formAt] at hp ho
  linarith

/-- The bilinear form of two points inside, on one side of a line `α x + β y = d` along which the polynomial is above zero. -/
theorem polar_of_line {A B C D E G α β d x y u v : ℝ} (line : ∀ x y w, α * x + β * y = d * w → 0 ≤ formAt A B C D E G x y w)
    (pos : ∀ x y, α * x + β * y = d → 0 < formAt A B C D E G x y 1) (p : α * x + β * y ≤ d) (o : α * u + β * v < d)
    (hp : formAt A B C D E G x y 1 ≤ 0) (ho : formAt A B C D E G u v 1 < 0) :
    2 * A * x * u + B * (x * v + u * y) + 2 * C * y * v + D * (x + u) + E * (y + v) + 2 * G ≤ 0 := by
  rcases p.eq_or_lt with e | p
  · exact absurd (pos x y e) hp.not_gt
  by_contra n
  have n := not_le.1 n
  obtain ⟨l, hl⟩ : ∃ l, l = d - (α * x + β * y) := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = d - (α * u + β * v) := ⟨_, rfl⟩
  have l0 : 0 < l := by linarith
  have m0 : 0 < m := by linarith
  have k := line (m * x - l * u) (m * y - l * v) (m - l) (by rw [hl, hm]; ring)
  have e : formAt A B C D E G (m * x - l * u) (m * y - l * v) (m - l) = m * m * formAt A B C D E G x y 1 -
      m * l * (2 * A * x * u + B * (x * v + u * y) + 2 * C * y * v + D * (x + u) + E * (y + v) + 2 * G) + l * l * formAt A B C D E G u v 1 := by
    simp only [formAt]; ring
  rw [e] at k
  nlinarith [mul_pos (mul_pos m0 l0) n, mul_nonneg (mul_pos m0 m0).le (neg_nonneg.2 hp), mul_pos (mul_pos l0 l0) (neg_pos.2 ho)]

/-- A line that the polynomial is not below zero along has all points inside on one side, where the bilinear form of each with a point inside is not above zero. -/
theorem side_of_line {A B C D E G α β d x y u v : ℝ} (line : ∀ x y w, α * x + β * y = d * w → 0 ≤ formAt A B C D E G x y w)
    (o : α * u + β * v ≤ d) (hp : formAt A B C D E G x y 1 ≤ 0) (ho : formAt A B C D E G u v 1 < 0)
    (b : 2 * A * x * u + B * (x * v + u * y) + 2 * C * y * v + D * (x + u) + E * (y + v) + 2 * G ≤ 0) : α * x + β * y ≤ d := by
  by_contra n
  have n := not_le.1 n
  obtain ⟨l, hl⟩ : ∃ l, l = (α * x + β * y) - d := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = d - (α * u + β * v) := ⟨_, rfl⟩
  have l0 : 0 < l := by linarith
  have m0 : 0 ≤ m := by linarith
  have k := line (m * x + l * u) (m * y + l * v) (m + l) (by rw [hl, hm]; ring)
  have e : formAt A B C D E G (m * x + l * u) (m * y + l * v) (m + l) = m * m * formAt A B C D E G x y 1 +
      m * l * (2 * A * x * u + B * (x * v + u * y) + 2 * C * y * v + D * (x + u) + E * (y + v) + 2 * G) + l * l * formAt A B C D E G u v 1 := by
    simp only [formAt]; ring
  rw [e] at k
  nlinarith [mul_nonneg (mul_nonneg m0 l0.le) (neg_nonneg.2 b), mul_nonneg (mul_nonneg m0 m0) (neg_nonneg.2 hp), mul_pos (mul_pos l0 l0) (neg_pos.2 ho)]

/-! ### What the kernel tests -/

/-- The polynomial of a conic of the kernel. -/
noncomputable def _root_.LeanKernel.Conic.form (q : Conic) (x y w : ℝ) : ℝ := formAt q.xx.val q.xy.val q.yy.val q.x.val q.y.val q.o.val x y w

theorem is_int {n : ℕ} [n.AtLeastTwo] : Is (OfNat.ofNat n : Surd) (OfNat.ofNat n) :=
  ⟨Surd.fit_ofRat _, (Surd.val_ofRat _).trans (by simp; exact Nat.cast_ofNat)⟩

theorem _root_.LeanKernel.Is.div {x y : Surd} {a b : ℝ} (h : Is x a) (k : Is y b) : Is (x / y) (a / b) :=
  ⟨(Surd.div_spec h.1 k.1).1, by rw [(Surd.div_spec h.1 k.1).2, h.2, k.2]⟩

theorem _root_.LeanKernel.Is.rat (q : ℚ) : Is (Surd.ofRat q) q := ⟨Surd.fit_ofRat q, Surd.val_ofRat q⟩

theorem _root_.LeanKernel.Is.sign_nonneg {x : Surd} {a : ℝ} (h : Is x a) : x.sign ≥ 0 ↔ 0 ≤ a := h.2 ▸ Surd.sign_nonneg_iff h.1

theorem _root_.LeanKernel.Is.sign_nonpos {x : Surd} {a : ℝ} (h : Is x a) : x.sign ≤ 0 ↔ a ≤ 0 := h.2 ▸ Surd.sign_nonpos_iff h.1

theorem _root_.LeanKernel.Is.sign_pos {x : Surd} {a : ℝ} (h : Is x a) : x.sign > 0 ↔ 0 < a := h.2 ▸ Surd.sign_pos_iff h.1

theorem _root_.LeanKernel.Is.neg {x : Surd} {a : ℝ} (h : Is x a) : Is (-x) (-a) := ⟨(Surd.neg_fit h.1).1, by rw [Surd.val_neg, h.2]⟩

/-- The coefficients of `Conic.onLine`, and the polynomial of the conic along that line in terms of them. -/
theorem onLine_spec {q : Conic} (hq : q.Fit) {r : P3 × Surd} (h1 : r.1.Fit) (h2 : r.2.Fit) :
    ∃ a b c : ℝ, Is (q.onLine r).1 a ∧ Is (q.onLine r).2.1 b ∧ Is (q.onLine r).2.2 c ∧
      (0 < r.1.x.val * r.1.x.val + r.1.y.val * r.1.y.val → ∀ x y w, r.1.x.val * x + r.1.y.val * y = r.2.val * w → ∃ t, q.form x y w = a * t * t + b * t * w + c * w * w) := by
  obtain ⟨⟨α, β, γ⟩, d⟩ := r
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := hq
  obtain ⟨g1, g2, -⟩ := h1
  have q1 : Is q.xx _ := ⟨f1, rfl⟩
  have q2 : Is q.xy _ := ⟨f2, rfl⟩
  have q3 : Is q.yy _ := ⟨f3, rfl⟩
  have q4 : Is q.x _ := ⟨f4, rfl⟩
  have q5 : Is q.y _ := ⟨f5, rfl⟩
  have q6 : Is q.o _ := ⟨f6, rfl⟩
  have i1 : Is α _ := ⟨g1, rfl⟩
  have i2 : Is β _ := ⟨g2, rfl⟩
  have id : Is d _ := ⟨h2, rfl⟩
  have m := fun {x y : Surd} {a b : ℝ} (h : Is x a) (k : Is y b) => is_alike.mul h k
  have ad := fun {x y : Surd} {a b : ℝ} (h : Is x a) (k : Is y b) => is_alike.add h k
  have sb := fun {x y : Surd} {a b : ℝ} (h : Is x a) (k : Is y b) => is_alike.sub h k
  have ik := Is.div id (ad (m i1 i1) (m i2 i2))
  have ix := m i1 ik
  have iy := m i2 ik
  have two : Is (2 : Surd) 2 := is_int
  exact ⟨_, _, _, ad (sb (m (m q1 i2) i2) (m (m q2 i1) i2)) (m (m q3 i1) i1),
    sb (m (ad (ad (m q2 ix) (m (m two q3) iy)) q5) i1) (m (ad (ad (m (m two q1) ix) (m q2 iy)) q4) i2),
    ad (ad (ad (ad (ad (m (m q1 ix) ix) (m (m q2 ix) iy)) (m (m q3 iy) iy)) (m q4 ix)) (m q5 iy)) q6,
    fun n x y w h => formAt_line n h⟩

/-- The point `(x, y)` lies on the branch of the conic `q` that the point `o` is on, as `oneBranch` shows it. -/
def OnBranch (q : Conic) (o : P3) (x y : ℝ) : Prop :=
  q.form x y 1 ≤ 0 ∧ q.form o.x.val o.y.val 1 < 0 ∧
    2 * q.xx.val * x * o.x.val + q.xy.val * (x * o.y.val + o.x.val * y) + 2 * q.yy.val * y * o.y.val + q.x.val * (x + o.x.val) + q.y.val * (y + o.y.val) +
      2 * q.o.val ≤ 0

theorem at_form {q : Conic} (hq : q.Fit) {x y : Surd} {u v : ℝ} (hx : Is x u) (hy : Is y v) : Is (q.at_ x y) (q.form u v 1) := by
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := hq
  have m := fun {x y : Surd} {a b : ℝ} (h : Is x a) (k : Is y b) => is_alike.mul h k
  have ad := fun {x y : Surd} {a b : ℝ} (h : Is x a) (k : Is y b) => is_alike.add h k
  have := ad (ad (ad (ad (ad (m (m ⟨f1, rfl⟩ hx) hx) (m (m ⟨f2, rfl⟩ hx) hy)) (m (m ⟨f3, rfl⟩ hy) hy)) (m ⟨f4, rfl⟩ hx)) (m ⟨f5, rfl⟩ hy)) ⟨f6, rfl⟩
  exact ⟨this.1, this.2.trans (by simp only [Conic.form, formAt]; ring)⟩

theorem oneBranch_spec {q : Conic} (hq : q.Fit) {rows : List (P3 × Surd)} {o : P3} (ho : o.Fit) {x y : ℝ}
    (hr : ∀ r ∈ rows, RowHolds ⟨x, y, 0⟩ r) (hp : q.form x y 1 ≤ 0) (t : oneBranch q rows o = true) : OnBranch q o x y := by
  simp only [oneBranch, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at t
  have io := at_form hq (⟨ho.1, rfl⟩ : Is o.x _) (⟨ho.2.1, rfl⟩ : Is o.y _)
  have o0 := io.2 ▸ (Surd.sign_neg_iff io.1).1 t.1
  have two : Is (4 : Surd) 4 := is_int
  refine ⟨hp, o0, ?_⟩
  rcases t.2 with t | t
  · obtain ⟨f1, f2, f3, -⟩ := hq
    exact polar_of_convex ((Surd.sign_nonneg_iff f1).1 t.1.1) ((Surd.sign_nonneg_iff f3).1 t.1.2)
      ((Is.sign_nonneg (is_alike.sub (is_alike.mul (is_alike.mul two ⟨f1, rfl⟩) ⟨f3, rfl⟩) (is_alike.mul ⟨f2, rfl⟩ ⟨f2, rfl⟩))).1 t.2) hp o0
  · obtain ⟨r, hr', t⟩ := List.any_eq_true.1 t
    obtain ⟨h1, h2, k⟩ := hr r hr'
    simp only [Bool.and_eq_true, decide_eq_true_eq] at t
    have ix : Is r.1.x _ := ⟨h1.1, rfl⟩
    have iy : Is r.1.y _ := ⟨h1.2.1, rfl⟩
    have n := (Is.sign_pos (is_alike.add (is_alike.mul ix ix) (is_alike.mul iy iy))).1 t.1.1.1
    obtain ⟨a, b, c, ia, ib, ic, e⟩ := onLine_spec hq h1 h2
    have e := e n
    have a0 := (Is.sign_pos ia).1 t.1.1.2
    have e0 := (Is.sign_pos (is_alike.sub (is_alike.mul (is_alike.mul two ia) ic) (is_alike.mul ib ib))).1 t.1.2
    have l := (Is.sign_pos (is_alike.sub (is_alike.sub (⟨h2, rfl⟩ : Is r.2 _) (is_alike.mul ix ⟨ho.1, rfl⟩)) (is_alike.mul iy ⟨ho.2.1, rfl⟩))).1 t.2
    have c0 : 0 ≤ c := by
      by_contra n
      nlinarith [mul_pos a0 (neg_pos.2 (not_le.1 n)), mul_self_nonneg b]
    refine polar_of_line (α := r.1.x.val) (β := r.1.y.val) (d := r.2.val) (fun x y w h => ?_) (fun x y h => ?_) ?_ (by linarith) hp o0
    · obtain ⟨t, e⟩ := e x y w h
      exact (e ▸ quadratic_nonneg a0.le c0 e0.le t w : 0 ≤ q.form x y w)
    · obtain ⟨t, e⟩ := e x y 1 (by linarith)
      have := quadratic_pos a0 e0 t
      change 0 < q.form x y 1
      rw [e]; linarith
    · simpa [V3.dot, V3.real] using k

theorem besideBranch_spec {q : Conic} (hq : q.Fit) {o : P3} (ho : o.Fit) {x y : ℝ} (hp : OnBranch q o x y) {r : P3 × Surd} (h1 : r.1.Fit) (h2 : r.2.Fit)
    (t : besideBranch q o r = true) : r.1.x.val * x + r.1.y.val * y ≤ r.2.val := by
  simp only [besideBranch, Bool.and_eq_true, decide_eq_true_eq] at t
  have ix : Is r.1.x _ := ⟨h1.1, rfl⟩
  have iy : Is r.1.y _ := ⟨h1.2.1, rfl⟩
  have n := (Is.sign_pos (is_alike.add (is_alike.mul ix ix) (is_alike.mul iy iy))).1 t.1.1.1.1
  obtain ⟨a, b, c, ia, ib, ic, e⟩ := onLine_spec hq h1 h2
  have e := e n
  have e0 := (Is.sign_nonneg (is_alike.sub (is_alike.mul (is_alike.mul (is_int : Is (4 : Surd) 4) ia) ic) (is_alike.mul ib ib))).1 t.1.2
  have l := (Is.sign_nonneg (is_alike.sub (is_alike.sub (⟨h2, rfl⟩ : Is r.2 _) (is_alike.mul ix ⟨ho.1, rfl⟩)) (is_alike.mul iy ⟨ho.2.1, rfl⟩))).1 t.2
  refine side_of_line (fun x y w h => ?_) (by linarith) hp.1 hp.2.1 hp.2.2
  obtain ⟨t', e⟩ := e x y w h
  exact (e ▸ quadratic_nonneg ((Is.sign_nonneg ia).1 t.1.1.1.2) ((Is.sign_nonneg ic).1 t.1.1.2) e0 t' w : 0 ≤ q.form x y w)

theorem fit_onRow {r : P3 × Surd} (h1 : r.1.Fit) (h2 : r.2.Fit) {t : Surd} (ht : t.Fit) : (onRow r t).Fit := by
  have x : Is r.1.x _ := ⟨h1.1, rfl⟩
  have y : Is r.1.y _ := ⟨h1.2.1, rfl⟩
  have t : Is t _ := ⟨ht, rfl⟩
  have k := Is.div (⟨h2, rfl⟩ : Is r.2 _) (is_alike.add (is_alike.mul x x) (is_alike.mul y y))
  exact ⟨(is_alike.sub (is_alike.mul x k) (is_alike.mul y t)).1, (is_alike.add (is_alike.mul y k) (is_alike.mul x t)).1, Surd.fit_ofRat 0⟩

/-- The middle of a chord, as `turnedUnder` finds it. -/
theorem fit_middle {q : Conic} (hq : q.Fit) {r : P3 × Surd} (h1 : r.1.Fit) (h2 : r.2.Fit) :
    (onRow r (-(q.onLine r).2.1 / (2 * (q.onLine r).1))).Fit := by
  obtain ⟨a, b, c, ia, ib, -, -⟩ := onLine_spec hq h1 h2
  exact fit_onRow h1 h2 (Is.div (Is.neg ib) (is_alike.mul is_int ia)).1

theorem fit_tangents {q : Conic} (hq : q.Fit) {r : P3 × Surd} (h1 : r.1.Fit) (h2 : r.2.Fit) : ∀ l ∈ tangents q r, l.1.Fit ∧ l.2.Fit := by
  intro l hl
  obtain ⟨a, b, c, ia, ib, ic, -⟩ := onLine_spec hq h1 h2
  simp only [tangents] at hl
  split at hl
  · simp at hl
  · rename_i w hw
    have fw := (Surd.sqrt_spec (is_alike.sub (is_alike.mul ib ib) (is_alike.mul (is_alike.mul (is_int : Is (4 : Surd) 4) ia) ic)).1 hw).1
    obtain ⟨w', hw', rfl⟩ := List.mem_map.1 hl
    have fw' : w'.Fit := by
      rcases List.mem_cons.1 hw' with rfl | h
      · exact fw
      · rw [List.mem_singleton.1 h]; exact (Surd.neg_fit fw).1
    have fp := fit_onRow h1 h2 (Is.div (is_alike.sub (⟨fw', rfl⟩ : Is w' _) ib) (is_alike.mul (is_int : Is (2 : Surd) 2) ia)).1
    obtain ⟨f1, f2, f3, f4, f5, -⟩ := hq
    have px : Is _ _ := ⟨fp.1, rfl⟩
    have py : Is _ _ := ⟨fp.2.1, rfl⟩
    have two : Is (2 : Surd) 2 := is_int
    have ix := is_alike.add (is_alike.add (is_alike.mul (is_alike.mul two ⟨f1, rfl⟩) px) (is_alike.mul ⟨f2, rfl⟩ py)) ⟨f4, rfl⟩
    have iy := is_alike.add (is_alike.add (is_alike.mul ⟨f2, rfl⟩ px) (is_alike.mul (is_alike.mul two ⟨f3, rfl⟩) py)) ⟨f5, rfl⟩
    exact ⟨⟨ix.1, iy.1, Surd.fit_ofRat 0⟩, (is_alike.add (is_alike.mul ix px) (is_alike.mul iy py)).1⟩

/-! ### The sides about an axis -/

/-- The distance from the axis along `a` of a point at the offset `y` from a point of it. -/
noncomputable def off (a y : V3 ℝ) : ℝ := √(y.dot y - a.dot y * a.dot y / a.dot a)

/-- The height of it along `a`, in units of the length of `a`. -/
noncomputable def up (a y : V3 ℝ) : ℝ := a.dot y / a.dot a

theorem off_sq {a : V3 ℝ} (a0 : 0 < a.dot a) (y : V3 ℝ) : off a y ^ 2 = y.dot y - a.dot y * a.dot y / a.dot a := by
  refine Real.sq_sqrt ?_
  have := offLine_nonneg a y
  rw [offLine, cross_sq] at this
  rw [sub_nonneg, div_le_iff₀ a0]
  linarith

/-- An offset along the axis moves no point of it nearer or farther. -/
theorem off_shift {a y z : V3 ℝ} (a0 : 0 < a.dot a) (hz : (a.cross z).dot (a.cross z) ≤ 0) :
    (y - z).dot (y - z) - a.dot (y - z) * a.dot (y - z) / a.dot a = y.dot y - a.dot y * a.dot y / a.dot a := by
  have e1 := along_split a0 hz y
  have e2 := along_split a0 hz z
  have e3 : (y - z).dot (y - z) = y.dot y - 2 * y.dot z + z.dot z := by coord_simp; ring
  have e4 : a.dot (y - z) = a.dot y - a.dot z := by coord_simp; ring
  have c1 : y.dot a = a.dot y := by simp only [V3.dot]; ring
  have c2 : z.dot a = a.dot z := by simp only [V3.dot]; ring
  rw [e3, e4]
  field_simp
  rw [c1] at e1; rw [c2] at e2
  linear_combination (-2) * e1 + e2

theorem dot_comm' (a b : V3 ℝ) : a.dot b = b.dot a := by simp only [V3.dot]; ring

/-- What another vector along the same axis reads of an offset. -/
theorem along_same {a n : V3 ℝ} (a0 : 0 < a.dot a) (k0 : a.dot n ≠ 0) (hn : (a.cross n).dot (a.cross n) ≤ 0) (y : V3 ℝ) :
    n.dot y = a.dot n * up a y ∧ n.dot y * n.dot y / n.dot n = a.dot y * a.dot y / a.dot a := by
  have e1 := along_split a0 hn y
  have e2 := along_split a0 hn n
  rw [dot_comm' y n, dot_comm' y a] at e1
  rw [dot_comm' n a] at e2
  have h : n.dot y = a.dot n * up a y := by rw [up, mul_div_assoc', eq_div_iff a0.ne']; exact e1
  have n0 : n.dot n = a.dot n * a.dot n / a.dot a := by rw [eq_div_iff a0.ne']; exact e2
  refine ⟨h, ?_⟩
  rw [h, n0, up]
  field_simp

theorem row_holds {α β d : Surd} (f1 : α.Fit) (f2 : β.Fit) (f3 : d.Fit) {ρ η : ℝ} (h : α.val * ρ + β.val * η ≤ d.val) :
    RowHolds ⟨ρ, η, 0⟩ (vec α β 0, d) :=
  ⟨⟨f1, f2, Surd.fit_ofRat 0⟩, f3, by simpa [V3.dot, V3.real, vec, Surd.val_nil] using h⟩

theorem aboutAxis_spec {sides : List (Surf × Bool)} (hf : ∀ s ∈ sides, s.1.Fit) {c a : P3} (hc : c.Fit) (ha : a.Fit)
    (a0 : 0 < a.real.dot a.real) {x : V3 ℝ} (hx : ∀ s ∈ sides, x ∈ kept s.1 s.2) :
    ∀ r ∈ aboutAxis c a sides, RowHolds ⟨off a.real (x - c.real), up a.real (x - c.real), 0⟩ r := by
  have rows := halvesOf_kept hf (S := {x}) (fun s hs => Set.singleton_subset_iff.2 (hx s hs)) x rfl
  set y := x - c.real with hy
  have zero : (0 : Surd).Fit := Surd.fit_ofRat 0
  have v0 : (0 : Surd).val = 0 := Surd.val_nil
  have one : (1 : Surd).Fit := Surd.fit_ofRat 1
  have ρ0 : 0 ≤ off a.real y := Real.sqrt_nonneg _
  -- What a row given with its sign says.
  have signed : ∀ {flip : Bool} {α β d : Surd}, α.Fit → β.Fit → d.Fit →
      (if flip then d.val ≤ α.val * off a.real y + β.val * up a.real y else α.val * off a.real y + β.val * up a.real y ≤ d.val) →
      RowHolds ⟨off a.real y, up a.real y, 0⟩ (if flip then (vec (-α) (-β) 0, -d) else (vec α β 0, d)) := by
    intro flip α β d f1 f2 f3 h
    cases flip
    · exact row_holds f1 f2 f3 h
    · refine row_holds (Surd.neg_fit f1).1 (Surd.neg_fit f2).1 (Surd.neg_fit f3).1 ?_
      rw [Surd.val_neg, Surd.val_neg, Surd.val_neg]
      have : d.val ≤ α.val * off a.real y + β.val * up a.real y := h
      linarith
  -- What a side about the same axis reads.
  have on : ∀ {b n : P3}, b.Fit → n.Fit → ((!(a.dot n).isZero && (a.cross n).isZero) && (a.cross (b - c)).isZero) = true →
      a.real.dot n.real ≠ 0 ∧ n.real.dot (x - b.real) = a.real.dot n.real * (up a.real y - a.real.dot (b.real - c.real) / a.real.dot a.real) ∧
        (x - b.real).dot (x - b.real) - n.real.dot (x - b.real) * n.real.dot (x - b.real) / n.real.dot n.real = off a.real y ^ 2 ∧
        n.real.dot (x - b.real) * n.real.dot (x - b.real) / n.real.dot n.real =
          a.real.dot a.real * (up a.real y - a.real.dot (b.real - c.real) / a.real.dot a.real) ^ 2 := by
    intro b n fb fn h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨⟨h0, h1⟩, h2⟩ := h
    have fd := fit_sub3 fb hc
    have h1 := (isZero_dot (fit_cross ha fn)).1 h1
    have h2 := (isZero_dot (fit_cross ha fd)).1 h2
    rw [real_cross ha fn] at h1
    rw [real_cross ha fd, real_sub] at h2
    have k0 : a.real.dot n.real ≠ 0 := fun e => by
      rw [(Surd.isZero_spec (fit_dot ha fn)).2 (by rw [real_dot ha fn, e])] at h0; cases h0
    have e : x - b.real = y - (b.real - c.real) := by rw [hy]; apply V3.ext' <;> simp only [sub_x, sub_y, sub_z] <;> ring
    obtain ⟨s1, s2⟩ := along_same a0 k0 h1.le (x - b.real)
    have s3 := off_shift (y := y) a0 h2.le
    have s4 : up a.real (x - b.real) = up a.real y - a.real.dot (b.real - c.real) / a.real.dot a.real := by
      rw [e, up, up, ← sub_div]; congr 1; coord_simp; ring
    refine ⟨k0, by rw [s1, s4], by rw [s2, e, s3, off_sq a0], ?_⟩
    rw [s2, ← s4, up]; field_simp
  intro r hr
  simp only [aboutAxis, List.cons_append, List.mem_cons, List.mem_append, List.mem_filterMap] at hr
  rcases hr with rfl | ⟨⟨n, d⟩, hr, e⟩ | ⟨⟨s, flip⟩, hs, e⟩
  · refine row_holds (Surd.neg_fit one).1 zero zero ?_
    rw [Surd.val_neg, Surd.val_one, v0]
    linarith
  · split_ifs at e with z
    cases e
    obtain ⟨fn, fd, k⟩ := rows _ hr
    have z := (isZero_dot (fit_cross ha fn)).1 z
    rw [real_cross ha fn] at z
    have ip := is_alike.dot (is_real fn) (is_real ha)
    have iq := is_alike.sub (⟨fd, rfl⟩ : Is d _) (is_alike.dot (is_real fn) (is_real hc))
    refine row_holds zero ip.1 iq.1 ?_
    have ax := along_split a0 z.le y
    rw [dot_comm' y, dot_comm' y, dot_comm' a.real n.real] at ax
    have e : n.real.dot a.real * up a.real y = n.real.dot y := by
      rw [up, mul_div_assoc', div_eq_iff a0.ne', dot_comm' n.real a.real]; rw [dot_comm' n.real a.real] at ax; exact ax.symm
    have e' : n.real.dot y = n.real.dot x - n.real.dot c.real := by rw [hy]; coord_simp; ring
    rw [ip.2, iq.2, v0, e, e']
    have k : n.real.dot x ≤ d.val := k
    linarith
  · have fs := hf _ hs
    have ms := hx _ hs
    cases s
    case cyl b n r2 =>
      dsimp only at e
      split at e
      swap
      · cases e
      rename_i g
      obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.1 e
      obtain ⟨fb, fn, fr⟩ := fs
      obtain ⟨-, -, s3, -⟩ := on fb fn g
      obtain ⟨fw, vw, r0⟩ := Surd.sqrt_spec fr hw
      have p : (Surf.cyl b n r2).poly x = off a.real y ^ 2 - r2.val := by
        have e2 : (Surf.cyl b n r2).poly x = (x - b.real).dot (x - b.real) - (1 / n.dot n).val *
          (n.real.dot (x - b.real) * n.real.dot (x - b.real)) - r2.val := rfl
        rw [e2, val_inv (fit_dot fn fn), real_dot fn fn, ← s3]; ring
      have k := kept_poly (fun _ => rfl) ms
      rw [p] at k
      refine signed one zero fw ?_
      rw [vw, Surd.val_one, v0]
      cases flip
      · have k : off a.real y ^ 2 - r2.val ≤ 0 := k
        have := Real.le_sqrt_of_sq_le (show off a.real y ^ 2 ≤ r2.val by linarith)
        simpa using this
      · have k : 0 < off a.real y ^ 2 - r2.val := k
        have := (Real.sqrt_le_left ρ0).2 (show r2.val ≤ off a.real y ^ 2 by linarith)
        simpa using this
    case cone b n k2 =>
      dsimp only at e
      split at e
      swap
      · cases e
      rename_i g
      obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.1 e
      obtain ⟨fb, fn, fk⟩ := fs
      obtain ⟨k0, s2, s3, s4⟩ := on fb fn g
      have iaa := is_alike.dot (is_real ha) (is_real ha)
      have ik : Is k2 _ := ⟨fk, rfl⟩
      obtain ⟨fw, vw, r0⟩ := Surd.sqrt_spec (is_alike.mul ik iaa).1 hw
      rw [(is_alike.mul ik iaa).2] at vw r0
      have ian := is_alike.dot (is_real ha) (is_real fn)
      set z := a.real.dot (b.real - c.real) / a.real.dot a.real with hz
      have iz : Is (a.dot (b - c) / a.dot a) z := Is.div (is_alike.dot (is_real ha) (is_alike.sub3 (is_real fb) (is_real hc))) iaa
      set u := up a.real y - z with hu
      have w0 : 0 ≤ w.val := vw ▸ Real.sqrt_nonneg _
      have ww : w.val ^ 2 = k2.val * a.real.dot a.real := by rw [vw]; exact Real.sq_sqrt r0
      have p : (Surf.cone b n k2).poly x = off a.real y ^ 2 - (w.val * u) ^ 2 := by
        have e2 : (Surf.cone b n k2).poly x = (x - b.real).dot (x - b.real) - ((1 + k2) / n.dot n).val *
          (n.real.dot (x - b.real) * n.real.dot (x - b.real)) := rfl
        have e3 := (Is.div (is_alike.add (⟨one, Surd.val_one⟩ : Is 1 1) ik) (is_alike.dot (is_real fn) (is_real fn))).2
        rw [e2, e3, ← s3, mul_pow, ww]
        linear_combination (-k2.val) * s4
      -- The sign of the cone's direction along the axis.
      have key : ∀ m : Surd, m.Fit → (0 < a.real.dot n.real ∧ m.val = w.val ∨ a.real.dot n.real < 0 ∧ m.val = -w.val) →
          (if flip then m.val * u ≤ off a.real y else off a.real y ≤ m.val * u) := by
        intro m _ hm
        have side := Spec.sideAt_cone_nonpos b n k2 x
        rw [show (V3.of n : V3 ℝ).dot (x - V3.of b) = a.real.dot n.real * u from s2, p] at side
        cases flip
        · obtain ⟨up', k⟩ := side.1 (by simpa [kept] using ms)
          have up' := not_lt.1 up'
          have : 0 ≤ m.val * u := by
            rcases hm with ⟨q, e⟩ | ⟨q, e⟩ <;> rw [e]
            · exact mul_nonneg w0 (nonneg_of_mul_nonneg_right up' q)
            · nlinarith [mul_nonneg w0 (neg_nonneg.2 (nonpos_of_mul_nonneg_right up' q))]
          refine abs_le_of_sq_le_sq' (?_ : off a.real y ^ 2 ≤ (m.val * u) ^ 2) this |>.2
          have : (m.val * u) ^ 2 = (w.val * u) ^ 2 := by rcases hm with ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e]; ring
          linarith
        · have k : ¬ (Surf.cone b n k2).sideAt x ≤ 0 := by simpa [kept] using ms
          rw [side, not_and_or, not_not, not_le] at k
          change m.val * u ≤ off a.real y
          rcases k with k | k
          · refine le_trans ?_ ρ0
            rcases hm with ⟨q, e⟩ | ⟨q, e⟩ <;> rw [e]
            · exact mul_nonpos_of_nonneg_of_nonpos w0 (neg_of_mul_neg_right k q.le).le
            · nlinarith [mul_nonneg w0 (pos_of_mul_neg_right k q.le).le]
          · refine abs_le_of_sq_le_sq' (?_ : (m.val * u) ^ 2 ≤ off a.real y ^ 2) ρ0 |>.2
            have : (m.val * u) ^ 2 = (w.val * u) ^ 2 := by rcases hm with ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e]; ring
            linarith
      have fin : ∀ m : Surd, m.Fit → (0 < a.real.dot n.real ∧ m.val = w.val ∨ a.real.dot n.real < 0 ∧ m.val = -w.val) →
          RowHolds ⟨off a.real y, up a.real y, 0⟩ (if flip then (vec (-1) (- -m) 0, -(-m * (a.dot (b - c) / a.dot a)))
            else (vec 1 (-m) 0, -m * (a.dot (b - c) / a.dot a))) := fun m fm hm => by
        have im := Is.neg (⟨fm, rfl⟩ : Is m _)
        have k := key m fm hm
        have i := is_alike.mul im iz
        refine signed one im.1 i.1 ?_
        rw [Surd.val_one, im.2, i.2]
        cases flip
        · have k : off a.real y ≤ m.val * u := k
          have : 1 * off a.real y + -m.val * up a.real y ≤ -m.val * z := by rw [hu] at k; linarith
          exact this
        · have k : m.val * u ≤ off a.real y := k
          have : -m.val * z ≤ 1 * off a.real y + -m.val * up a.real y := by rw [hu] at k; linarith
          exact this
      rcases lt_or_gt_of_ne k0 with q | q
      · have : ¬ (a.dot n).sign > 0 := fun h => absurd ((Is.sign_pos ian).1 h) q.le.not_gt
        rw [ite_eq_right this]
        exact fin _ (Surd.neg_fit fw).1 (.inr ⟨q, Surd.val_neg _⟩)
      · rw [ite_eq_left ((Is.sign_pos ian).2 q)]
        exact fin _ fw (.inl ⟨q, rfl⟩)
    all_goals simp at e

end Solid
end LeanKernel
