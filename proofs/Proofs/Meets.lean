import Proofs.Roots
import Proofs.Placed

/-!
# Curves meeting surfaces

In this file we prove that the kernel finds every point where a line, a circle, an ellipse, a parabola or a hyperbola
meets a surface, exactly once, whatever the surface's degree.

## Main statements

* `LeanKernel.meetsLine_spec`: every point where a line meets a surface is found.
* `LeanKernel.meetsRound_spec`: every point where a circle or an ellipse meets a surface is found.
* `LeanKernel.meetsBow_spec`: every point where a parabola or a branch of a hyperbola meets a surface is found.

## Tags

curve-surface intersection, line, conic, polynomial roots, half-angle substitution
-/

open Polynomial

namespace LeanKernel

theorem fitrow {l : List Surd} (h : ∀ a ∈ l, a.Fit) : Poly.FitRow l := h

/-! ### Along a line -/

/-- `At t p x` holds when `p` is a fit polynomial whose value at `t` is `x`. -/
def At (t : ℝ) (p : Poly) (x : ℝ) : Prop := p.Fit ∧ p.real.eval t = x

theorem at_alike (t : ℝ) : Alike (At t) where
  add h k := let s := Poly.add_spec h.1 k.1; ⟨s.1, (congrArg (Polynomial.eval t) s.2).trans (by rw [eval_add, h.2, k.2])⟩
  sub h k := let s := Poly.sub_spec h.1 k.1; ⟨s.1, (congrArg (Polynomial.eval t) s.2).trans (by rw [eval_sub, h.2, k.2])⟩
  mul h k := let s := Poly.mul_spec h.1 k.1; ⟨s.1, (congrArg (Polynomial.eval t) s.2).trans (by rw [eval_mul, h.2, k.2])⟩
  of h := let s := Poly.const_spec h; ⟨s.1, (congrArg (Polynomial.eval t) s.2).trans (eval_C ..)⟩

theorem onLine_spec {s : Surf} (hs : s.Fit) {p d : P3} (hp : p.Fit) (hd : d.Fit) (t : ℝ) :
    (s.onLine p d).Fit ∧ (s.onLine p d).real.eval t = s.poly (p.real + d.real.smul t) := by
  have one : ∀ {a b : Surd}, a.Fit → b.Fit → At t (Poly.trim [a, b]) (a.val + t * b.val) := by
    intro a b ha hb
    have r := Poly.trim_spec (l := [a, b]) (fun x m => by simp at m; rcases m with rfl | rfl <;> assumption)
    exact ⟨r.1, by rw [r.2.1]; simp; ring⟩
  exact (at_alike t).poly hs (p := ⟨Poly.trim [p.x, d.x], Poly.trim [p.y, d.y], Poly.trim [p.z, d.z]⟩)
    ⟨one hp.1 hd.1, one hp.2.1 hd.2.1, one hp.2.2 hd.2.2⟩

/-- Every point where a line meets a surface is found, exactly once and in order, and no other point is. -/
theorem meetsLine_spec {s : Surf} (hs : s.Fit) {p d : P3} (hp : p.Fit) (hd : d.Fit) {l : List Alg} (h : s.meetsLine p d = some l) :
    ∃ ts : List ℝ, List.Forall₂ Alg.Is l ts ∧ ts.Pairwise (· < ·) ∧ ∀ t, t ∈ ts ↔ s.poly (p.real + d.real.smul t) = 0 := by
  obtain ⟨-, ts, f, o, m⟩ := Poly.roots_spec (onLine_spec hs hp hd 0).1 h
  exact ⟨ts, f, o, fun t => by rw [m, (onLine_spec hs hp hd t).2]⟩

/-! ### Around a closed curve -/

/-- `Turned.At t a x` holds when `a` is a fit polynomial over a power of `1 + t²` whose value at `t` is `x`. -/
def Turned.At (t : ℝ) (a : Turned) (x : ℝ) : Prop := a.num.Fit ∧ a.num.real.eval t = x * (1 + t ^ 2) ^ a.k

theorem lift_spec {t x : ℝ} {a : Turned} (h : a.At t x) {k : ℕ} (hk : a.k ≤ k) :
    (a.lift k).Fit ∧ (a.lift k).real.eval t = x * (1 + t ^ 2) ^ k := by
  have w : (⟨[1, 0, 1]⟩ : Poly).Fit ∧ (⟨[1, 0, 1]⟩ : Poly).real.eval t = 1 + t ^ 2 := by
    refine ⟨⟨fun a m => ?_, fun a m => ?_⟩, ?_⟩
    · simp at m; rcases m with rfl | rfl | rfl <;> first | exact Poly.fit_one | exact Poly.fit_zero
    · simp at m; rw [← m, Surd.val_one]; exact one_ne_zero
    · simp [Poly.real, Surd.val_one, Surd.val_nil]; ring
  have key : ∀ (l : List ℕ) (p : Poly), p.Fit → (l.foldl (fun (p : Poly) _ => Poly.mul p ⟨[1, 0, 1]⟩) p).Fit ∧
      (l.foldl (fun (p : Poly) _ => Poly.mul p ⟨[1, 0, 1]⟩) p).real.eval t = p.real.eval t * (1 + t ^ 2) ^ l.length := by
    intro l
    induction l with
    | nil => intro p hp; exact ⟨hp, by simp⟩
    | cons _ l ih =>
      intro p hp
      have m := Poly.mul_spec hp w.1
      have i := ih _ m.1
      exact ⟨i.1, by rw [List.foldl_cons, i.2, m.2, eval_mul, w.2, List.length_cons, pow_succ]; ring⟩
  have r := key (List.range (k - a.k)) a.num h.1
  refine ⟨r.1, r.2.trans ?_⟩
  rw [h.2, List.length_range, mul_assoc, ← pow_add]; congr 2; omega

theorem turned_alike (t : ℝ) : Alike (Turned.At t) where
  add {a b c d} h k := by
    have x := lift_spec h (le_max_left a.k c.k); have y := lift_spec k (le_max_right a.k c.k)
    have s := Poly.add_spec x.1 y.1
    exact ⟨s.1, by change (Poly.add _ _).real.eval t = _ * _ ^ (max a.k c.k); rw [s.2, eval_add, x.2, y.2]; ring⟩
  sub {a b c d} h k := by
    have x := lift_spec h (le_max_left a.k c.k); have y := lift_spec k (le_max_right a.k c.k)
    have s := Poly.sub_spec x.1 y.1
    exact ⟨s.1, by change (Poly.sub _ _).real.eval t = _ * _ ^ (max a.k c.k); rw [s.2, eval_sub, x.2, y.2]; ring⟩
  mul {a b c d} h k := by
    have s := Poly.mul_spec h.1 k.1
    exact ⟨s.1, by change (Poly.mul _ _).real.eval t = _ * _ ^ (a.k + c.k); rw [s.2, eval_mul, h.2, k.2, pow_add]; ring⟩
  of h := by
    have s := Poly.const_spec h
    exact ⟨s.1, by change (Poly.const _).real.eval t = _ * _ ^ 0; rw [s.2, eval_C, pow_zero, mul_one]; rfl⟩

/-- The point `c + cos θ u + sin θ w` where the tangent of the half angle is `t`. -/
noncomputable def round (c u w : V3 ℝ) (t : ℝ) : V3 ℝ := c + u.smul ((1 - t ^ 2) / (1 + t ^ 2)) + w.smul (2 * t / (1 + t ^ 2))

theorem onRound_spec {s : Surf} (hs : s.Fit) {c u w : P3} (hc : c.Fit) (hu : u.Fit) (hw : w.Fit) (t : ℝ) :
    (s.onRound c u w).Fit ∧ ((s.onRound c u w).real.eval t = 0 ↔ s.poly (round c.real u.real w.real t) = 0) := by
  have p0 : (1 + t ^ 2) ≠ 0 := by positivity
  have one : ∀ {c u w : Surd}, c.Fit → u.Fit → w.Fit → Turned.At t ⟨Poly.trim [c + u, w + w, c - u], 1⟩
      (c.val + (1 - t ^ 2) / (1 + t ^ 2) * u.val + 2 * t / (1 + t ^ 2) * w.val) := by
    intro c u w hc hu hw
    have r := Poly.trim_spec (l := [c + u, w + w, c - u]) (fun x m => by
      simp at m; rcases m with rfl | rfl | rfl
      · exact (Surd.add_fit hc hu).1
      · exact (Surd.add_fit hw hw).1
      · exact (Surd.sub_fit hc hu).1)
    refine ⟨r.1, ?_⟩
    change (Poly.trim _).real.eval t = _
    rw [r.2.1]; simp [Surd.val_add, Surd.val_sub]; field_simp; ring
  have k := (turned_alike t).poly hs (q := round c.real u.real w.real t) (p := ⟨⟨Poly.trim [c.x + u.x, w.x + w.x, c.x - u.x], 1⟩, ⟨Poly.trim [c.y + u.y, w.y + w.y, c.y - u.y], 1⟩,
      ⟨Poly.trim [c.z + u.z, w.z + w.z, c.z - u.z], 1⟩⟩)
    ⟨one hc.1 hu.1 hw.1, one hc.2.1 hu.2.1 hw.2.1, one hc.2.2 hu.2.2 hw.2.2⟩
  refine ⟨k.1, ?_⟩
  have e := k.2
  change (s.onRound c u w).real.eval t = _ at e
  rw [e, mul_eq_zero]; simp [p0]

theorem forall2_filter {α β : Type*} {R : α → β → Prop} {f : α → Bool} {g : β → Prop} [DecidablePred g]
    (h : ∀ a b, R a b → (f a = true ↔ g b)) : ∀ {l : List α} {m : List β}, List.Forall₂ R l m →
      List.Forall₂ R (l.filter f) (m.filter fun b => decide (g b))
  | [], [], _ => .nil
  | a :: l, b :: m, .cons r t => by
    have i := forall2_filter h t
    have e := h a b r
    by_cases c : f a = true
    · rw [List.filter_cons_of_pos c, List.filter_cons_of_pos (by simpa using e.1 c)]; exact .cons r i
    · rw [List.filter_cons_of_neg c, List.filter_cons_of_neg (by simpa using fun k => c (e.2 k))]; exact i

/-- Every point where a circle or an ellipse meets a surface is found exactly once. The points on the half centred on
`u`, its two endpoints included, and those on the half centred on `-u` are each given by the tangent of half their
angle from there. -/
theorem meetsRound_spec {s : Surf} (hs : s.Fit) {c u w : P3} (hc : c.Fit) (hu : u.Fit) (hw : w.Fit) {l : List (Bool × Alg)}
    (h : s.meetsRound c u w = some l) : ∃ (near far : List Alg) (ns fs : List ℝ),
      l = near.map (false, ·) ++ far.map (true, ·) ∧ List.Forall₂ Alg.Is near ns ∧ List.Forall₂ Alg.Is far fs ∧
      ns.Pairwise (· < ·) ∧ fs.Pairwise (· < ·) ∧
      (∀ t, t ∈ ns ↔ s.poly (round c.real u.real w.real t) = 0 ∧ -1 ≤ t ∧ t ≤ 1) ∧
      (∀ t, t ∈ fs ↔ s.poly (round c.real (-u).real (-w).real t) = 0 ∧ -1 < t ∧ t < 1) := by
  classical
  have neg : ∀ {a : P3}, a.Fit → (-a).Fit := fun h => ⟨(Surd.neg_fit h.1).1, (Surd.neg_fit h.2.1).1, (Surd.neg_fit h.2.2).1⟩
  have z1 : ∀ s : SignType, (s : ℤ) ≥ 0 ↔ s ≠ -1 := by decide
  have z2 : ∀ s : SignType, (s : ℤ) ≤ 0 ↔ s ≠ 1 := by decide
  have z3 : ∀ s : SignType, (s : ℤ) > 0 ↔ s = 1 := by decide
  have z4 : ∀ s : SignType, (s : ℤ) < 0 ↔ s = -1 := by decide
  unfold Surf.meetsRound at h
  obtain ⟨near, hn, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨far, hf, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨-, ns, n1, n2, n3⟩ := Poly.roots_spec (onRound_spec hs hc hu hw 0).1 hn
  obtain ⟨-, fs, f1, f2, f3⟩ := Poly.roots_spec (onRound_spec hs hc (neg hu) (neg hw) 0).1 hf
  refine ⟨_, _, _, _, (Option.some.inj h).symm,
    forall2_filter (g := fun t : ℝ => -1 ≤ t ∧ t ≤ 1) (fun a b r => ?_) n1,
    forall2_filter (g := fun t : ℝ => -1 < t ∧ t < 1) (fun a b r => ?_) f1, n2.filter _, f2.filter _, fun t => ?_, fun t => ?_⟩
  · rw [Bool.and_eq_true, decide_eq_true_iff, decide_eq_true_iff, Alg.cmpRat_spec r, Alg.cmpRat_spec r, z1, z2, ne_eq, ne_eq,
      sign_eq_neg_one_iff, sign_eq_one_iff]
    push_cast; constructor <;> rintro ⟨x, y⟩ <;> constructor <;> linarith
  · rw [Bool.and_eq_true, decide_eq_true_iff, decide_eq_true_iff, Alg.cmpRat_spec r, Alg.cmpRat_spec r, z3, z4,
      sign_eq_neg_one_iff, sign_eq_one_iff]
    push_cast; constructor <;> rintro ⟨x, y⟩ <;> constructor <;> linarith
  · rw [List.mem_filter, n3, (onRound_spec hs hc hu hw t).2, decide_eq_true_iff]
  · rw [List.mem_filter, f3, (onRound_spec hs hc (neg hu) (neg hw) t).2, decide_eq_true_iff]

/-! ### Along a parabola or a branch of a hyperbola -/

theorem row3 {a b c : Surd} (ha : a.Fit) (hb : b.Fit) (hc : c.Fit) (t : ℝ) :
    (Poly.trim [a, b, c]).Fit ∧ (Poly.trim [a, b, c]).real.eval t = a.val + t * b.val + t ^ 2 * c.val := by
  have r := Poly.trim_spec (l := [a, b, c]) (fun x m => by simp at m; rcases m with rfl | rfl | rfl <;> assumption)
  exact ⟨r.1, by rw [r.2.1]; simp; ring⟩

/-- `Over.At t a x` holds when `a` is a fit polynomial over a power of `t` whose value at `t` is `x`. -/
def Over.At (t : ℝ) (a : Over) (x : ℝ) : Prop := a.num.Fit ∧ a.num.real.eval t = x * t ^ a.k

theorem zeros_spec {p : Poly} (hp : p.Fit) (z : p.isZero = false) (t : ℝ) : ∀ n : ℕ,
    (⟨List.replicate n 0 ++ p.c⟩ : Poly).Fit ∧ (⟨List.replicate n 0 ++ p.c⟩ : Poly).isZero = false ∧
      (⟨List.replicate n 0 ++ p.c⟩ : Poly).real.eval t = p.real.eval t * t ^ n
  | 0 => ⟨by simpa using hp, by simpa using z, by simp⟩
  | n + 1 => by
    obtain ⟨f, y, e⟩ := zeros_spec hp z t n
    have s := Poly.shift_spec f
    rw [y] at s
    simp only [Bool.false_eq_true, if_false] at s
    refine ⟨s.1, by simp [Poly.isZero, List.replicate_succ], ?_⟩
    have r := congrArg (Polynomial.eval t) s.2
    rw [eval_mul, eval_X, e] at r
    exact r.trans (by ring)

theorem Over.lift_spec {t x : ℝ} {a : Over} (h : a.At t x) {k : ℕ} (hk : a.k ≤ k) :
    (a.lift k).Fit ∧ (a.lift k).real.eval t = x * t ^ k := by
  have p : t ^ k = t ^ a.k * t ^ (k - a.k) := by rw [← pow_add]; congr 1; omega
  unfold Over.lift
  split_ifs with z
  · have n : a.num.real.eval t = 0 := by rw [(Poly.isZero_spec h.1).1 z, eval_zero]
    exact ⟨h.1, by rw [p, ← mul_assoc, ← h.2, n, zero_mul]⟩
  · have r := zeros_spec h.1 (by simpa using z) t (k - a.k)
    exact ⟨r.1, by rw [r.2.2, h.2, p]; ring⟩

theorem over_alike (t : ℝ) : Alike (Over.At t) where
  add {a b c d} h k := by
    have x := Over.lift_spec h (le_max_left a.k c.k); have y := Over.lift_spec k (le_max_right a.k c.k)
    have s := Poly.add_spec x.1 y.1
    exact ⟨s.1, by change (Poly.add _ _).real.eval t = _ * _ ^ (max a.k c.k); rw [s.2, eval_add, x.2, y.2]; ring⟩
  sub {a b c d} h k := by
    have x := Over.lift_spec h (le_max_left a.k c.k); have y := Over.lift_spec k (le_max_right a.k c.k)
    have s := Poly.sub_spec x.1 y.1
    exact ⟨s.1, by change (Poly.sub _ _).real.eval t = _ * _ ^ (max a.k c.k); rw [s.2, eval_sub, x.2, y.2]; ring⟩
  mul {a b c d} h k := by
    have s := Poly.mul_spec h.1 k.1
    exact ⟨s.1, by change (Poly.mul _ _).real.eval t = _ * _ ^ (a.k + c.k); rw [s.2, eval_mul, h.2, k.2, pow_add]; ring⟩
  of h := by
    have s := Poly.const_spec h
    exact ⟨s.1, by change (Poly.const _).real.eval t = _ * _ ^ 0; rw [s.2, eval_C, pow_zero, mul_one]; rfl⟩

/-- The point at `t` on the parabola `c + t u + t² w`. When `back` holds, it is the point on the hyperbola
`c + t u + t⁻¹ w` instead. -/
noncomputable def bowAt (c u w : V3 ℝ) (back : Bool) (t : ℝ) : V3 ℝ := c + u.smul t + w.smul (if back then t⁻¹ else t ^ 2)

theorem onBow_spec {s : Surf} (hs : s.Fit) {c u w : P3} (hc : c.Fit) (hu : u.Fit) (hw : w.Fit) (back : Bool) (t : ℝ) :
    (s.onBow c u w back).Fit ∧ ((back = true → t ≠ 0) →
      ((s.onBow c u w back).real.eval t = 0 ↔ s.poly (bowAt c.real u.real w.real back t) = 0)) := by
  cases back with
  | false =>
    have one : ∀ {c u w : Surd}, c.Fit → u.Fit → w.Fit → At t (Poly.trim [c, u, w]) (c.val + t * u.val + t ^ 2 * w.val) :=
      fun hc hu hw => row3 hc hu hw t
    have k := (at_alike t).poly hs (q := bowAt c.real u.real w.real false t)
      (p := ⟨Poly.trim [c.x, u.x, w.x], Poly.trim [c.y, u.y, w.y], Poly.trim [c.z, u.z, w.z]⟩)
      ⟨one hc.1 hu.1 hw.1, one hc.2.1 hu.2.1 hw.2.1, one hc.2.2 hu.2.2 hw.2.2⟩
    refine ⟨k.1, fun _ => ?_⟩
    have e := k.2
    change (s.onBow c u w false).real.eval t = _ at e
    rw [e]
  | true =>
    have fit : ∀ t : ℝ, t ≠ 0 → (s.onBow c u w true).Fit ∧ ∃ k : ℕ,
        (s.onBow c u w true).real.eval t = s.poly (bowAt c.real u.real w.real true t) * t ^ k := by
      intro t t0
      have one : ∀ {c u w : Surd}, c.Fit → u.Fit → w.Fit → Over.At t ⟨Poly.trim [w, c, u], 1⟩ (c.val + t * u.val + t⁻¹ * w.val) := by
        intro c u w hc hu hw
        have r := row3 hw hc hu t
        exact ⟨r.1, by rw [r.2]; field_simp; ring⟩
      have k := (over_alike t).poly hs (q := bowAt c.real u.real w.real true t)
        (p := ⟨⟨Poly.trim [w.x, c.x, u.x], 1⟩, ⟨Poly.trim [w.y, c.y, u.y], 1⟩, ⟨Poly.trim [w.z, c.z, u.z], 1⟩⟩)
        ⟨one hc.1 hu.1 hw.1, one hc.2.1 hu.2.1 hw.2.1, one hc.2.2 hu.2.2 hw.2.2⟩
      exact ⟨k.1, _, k.2⟩
    refine ⟨(fit 1 one_ne_zero).1, fun h => ?_⟩
    obtain ⟨-, k, e⟩ := fit t (h rfl)
    rw [e, mul_eq_zero, or_iff_left (pow_ne_zero k (h rfl))]

/-- The point at `t` on the cubic `c + t² v + (t³ + b t) w`. -/
noncomputable def cubeAt (c v w : V3 ℝ) (b t : ℝ) : V3 ℝ := c + v.smul (t ^ 2) + w.smul (t ^ 3 + b * t)

/-- The polynomial along a cubic is the surface's polynomial at that point. So the cubic meets the surface exactly where
it is zero. -/
theorem onCube_spec {s : Surf} (hs : s.Fit) {c v w : P3} (hc : c.Fit) (hv : v.Fit) (hw : w.Fit) {b : Surd} (hb : b.Fit) (t : ℝ) :
    (s.onCube c v w b).Fit ∧ (s.onCube c v w b).real.eval t = s.poly (cubeAt c.real v.real w.real b.val t) := by
  have one : ∀ {c v w : Surd}, c.Fit → v.Fit → w.Fit →
      At t (Poly.trim [c, b * w, v, w]) (c.val + t ^ 2 * v.val + (t ^ 3 + b.val * t) * w.val) := by
    intro c v w hc hv hw
    have m := Surd.mul_fit hb hw
    have r := Poly.trim_spec (l := [c, b * w, v, w]) (fun x h => by simp at h; rcases h with rfl | rfl | rfl | rfl <;> first | assumption | exact m.1)
    exact ⟨r.1, by rw [r.2.1]; simp [Surd.val_mul hb.real hw.real]; ring⟩
  exact (at_alike t).poly hs (q := cubeAt c.real v.real w.real b.val t)
    (p := ⟨Poly.trim [c.x, b * w.x, v.x, w.x], Poly.trim [c.y, b * w.y, v.y, w.y], Poly.trim [c.z, b * w.z, v.z, w.z]⟩)
    ⟨one hc.1 hv.1 hw.1, one hc.2.1 hv.2.1 hw.2.1, one hc.2.2 hv.2.2 hw.2.2⟩

/-- Every point where a parabola or a branch of a hyperbola meets a surface is found, exactly once and in order, and no
other point is. -/
theorem meetsBow_spec {s : Surf} (hs : s.Fit) {c u w : P3} (hc : c.Fit) (hu : u.Fit) (hw : w.Fit) {back : Bool} {l : List Alg}
    (h : s.meetsBow c u w back = some l) : ∃ ts : List ℝ, List.Forall₂ Alg.Is l ts ∧ ts.Pairwise (· < ·) ∧
      ∀ t, t ∈ ts ↔ s.poly (bowAt c.real u.real w.real back t) = 0 ∧ (back = true → 0 < t) := by
  classical
  obtain ⟨r, hr, e⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨-, ts, f, o, m⟩ := Poly.roots_spec (onBow_spec hs hc hu hw back 0).1 hr
  cases back with
  | false =>
    obtain rfl : r = l := by simpa using e
    exact ⟨ts, f, o, fun t => by rw [m, (onBow_spec hs hc hu hw false t).2 (by simp)]; simp⟩
  | true =>
    have z3 : ∀ s : SignType, (s : ℤ) > 0 ↔ s = 1 := by decide
    rw [if_pos rfl] at e
    subst e
    refine ⟨_, forall2_filter (g := fun t : ℝ => 0 < t) (fun a b r => ?_) f, o.filter _, fun t => ?_⟩
    · rw [decide_eq_true_iff, Alg.cmpRat_spec r, z3, sign_eq_one_iff]; simp
    · rw [List.mem_filter, m, decide_eq_true_iff]
      constructor
      · rintro ⟨x, y⟩; exact ⟨((onBow_spec hs hc hu hw true t).2 fun _ => y.ne').1 x, fun _ => y⟩
      · rintro ⟨x, y⟩; exact ⟨((onBow_spec hs hc hu hw true t).2 fun _ => (y rfl).ne').2 x, y rfl⟩

end LeanKernel
