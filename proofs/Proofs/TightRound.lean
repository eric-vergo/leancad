import LeanKernel.TightRound
import Proofs.Held
import Proofs.Kinds
import Proofs.Same
import Proofs.TightDisc

/-!
# Solids of revolution as plane regions

This file proves that the polynomials of a surface of revolution over the plane of squared distances from the axis and places along it
(`Axle.sheet`) tell the side of the surface, and that the volume of a solid of such surfaces is a multiple of that of its region there.

## Main statements

* `LeanKernel.Tight.round_same`: a surface of revolution has the same values at points as far from its axis and as far along it.
* `LeanKernel.Tight.Axle.sheet_shows`: the polynomials over the plane have the signs of a surface's values.
* `LeanKernel.Tight.axleOf_spec`: what `axleOf` gives is an axis of all the surfaces.
* `LeanKernel.Tight.round_body`: the volume is a multiple of that of the region over the plane.

## Tags

solid of revolution, cylindrical coordinates, enclosure
-/

namespace LeanKernel
namespace Tight

open MeasureTheory

/-! ### Surfaces of revolution -/

/-- Points that are as far along the line through `c` along `a`, and as far from `c`. -/
structure Turned (c a p q : V3 ℝ) : Prop where
  dot : a.dot (p - c) = a.dot (q - c)
  sq : (p - c).dot (p - c) = (q - c).dot (q - c)

/-- A vector with the product zero with `a` is a multiple of it. -/
theorem multiple {a v : V3 ℝ} (q : a.dot a ≠ 0) (h : (v.cross a).x = 0 ∧ (v.cross a).y = 0 ∧ (v.cross a).z = 0) :
    v = ⟨v.dot a / a.dot a * a.x, v.dot a / a.dot a * a.y, v.dot a / a.dot a * a.z⟩ := by
  obtain ⟨h1, h2, h3⟩ := h
  simp only [V3.cross, V3.dot] at *
  apply V3.ext'
  · change v.x = _ / _ * a.x
    rw [div_mul_eq_mul_div, eq_div_iff q]
    linear_combination a.y * h3 - a.z * h2
  · change v.y = _ / _ * a.y
    rw [div_mul_eq_mul_div, eq_div_iff q]
    linear_combination a.z * h1 - a.x * h3
  · change v.z = _ / _ * a.z
    rw [div_mul_eq_mul_div, eq_div_iff q]
    linear_combination a.x * h2 - a.y * h1

theorem minus_x (u v : V3 ℝ) : (u - v).x = u.x - v.x := rfl

theorem minus_y (u v : V3 ℝ) : (u - v).y = u.y - v.y := rfl

theorem minus_z (u v : V3 ℝ) : (u - v).z = u.z - v.z := rfl

variable {c a : P3} {p q : V3 ℝ}

theorem parallel_real {v : P3} (hv : v.Fit) (ha : a.Fit) (h : (v.cross a).isZero = true) :
    (v.real.cross a.real).x = 0 ∧ (v.real.cross a.real).y = 0 ∧ (v.real.cross a.real).z = 0 := by
  have := zero_parts (fit_cross hv ha) h
  rwa [real_cross hv ha] at this

theorem Turned.dot_of (h : Turned c.real a.real p q) (q0 : a.real.dot a.real ≠ 0) (ha : a.Fit) {n : P3} (hn : n.Fit)
    (z : (n.cross a).isZero = true) (d : V3 ℝ) : n.real.dot (p - d) = n.real.dot (q - d) := by
  have e := multiple q0 (parallel_real hn ha z)
  generalize n.real.dot a.real / a.real.dot a.real = k at e
  rw [e]
  have := h.dot
  simp only [V3.dot, minus_x, minus_y, minus_z] at this ⊢
  linear_combination k * this

theorem Turned.sq_of (h : Turned c.real a.real p q) (q0 : a.real.dot a.real ≠ 0) (ha : a.Fit) (hc : c.Fit) {d : P3} (hd : d.Fit)
    (z : ((d - c).cross a).isZero = true) : (p - d.real).dot (p - d.real) = (q - d.real).dot (q - d.real) := by
  have e := multiple q0 (parallel_real (fit_sub3 hd hc) ha z)
  generalize (d - c).real.dot a.real / a.real.dot a.real = k at e
  rw [real_sub3] at e
  have e1 : d.real.x = c.real.x + k * a.real.x := by have := congrArg V3.x e; simp only [minus_x] at this; linarith
  have e2 : d.real.y = c.real.y + k * a.real.y := by have := congrArg V3.y e; simp only [minus_y] at this; linarith
  have e3 : d.real.z = c.real.z + k * a.real.z := by have := congrArg V3.z e; simp only [minus_z] at this; linarith
  have h1 := h.dot; have h2 := h.sq
  simp only [V3.dot, minus_x, minus_y, minus_z] at h1 h2 ⊢
  rw [e1, e2, e3]
  linear_combination h2 - 2 * k * h1

/-- A surface of revolution has the same values, and the same side, at points as far from its axis and as far along it. -/
theorem round_same (h : Turned c.real a.real p q) (q0 : a.real.dot a.real ≠ 0) (ha : a.Fit) (hc : c.Fit) {s : Surf} (hs : s.Fit)
    (z : s.about c a = true) : Surf.parts s p = Surf.parts s q ∧ s.sideAt p = s.sideAt q := by
  cases s with
  | plane n d =>
    have e := h.dot_of q0 ha hs.1 z ⟨0, 0, 0⟩
    have e : (V3.of n : V3 ℝ).dot p = (V3.of n : V3 ℝ).dot q := by
      change n.real.dot p = n.real.dot q
      simpa [V3.dot, minus_x, minus_y, minus_z] using e
    simp only [Surf.parts, Surf.sideAt, Surf.poly, e, and_self]
  | sphere c' r2 =>
    have e2 : (p - V3.of c').dot (p - V3.of c') = (q - V3.of c').dot (q - V3.of c') := h.sq_of q0 ha hc hs.1 z
    simp only [Surf.parts, Surf.sideAt, Surf.poly, e2, and_self]
  | cyl c' a' r2 | cone c' a' r2 =>
    simp only [Surf.about, Bool.and_eq_true] at z
    have e1 : (V3.of a' : V3 ℝ).dot (p - V3.of c') = (V3.of a' : V3 ℝ).dot (q - V3.of c') := h.dot_of q0 ha hs.2.1 z.2 _
    have e2 : (p - V3.of c').dot (p - V3.of c') = (q - V3.of c').dot (q - V3.of c') := h.sq_of q0 ha hc hs.1 z.1
    simp only [Surf.parts, Surf.sideAt, Surf.poly, e1, e2, and_self]
  | torus c' a' R r =>
    simp only [Surf.about, Bool.and_eq_true] at z
    have e1 : (V3.of a' : V3 ℝ).dot (p - V3.of c') = (V3.of a' : V3 ℝ).dot (q - V3.of c') := h.dot_of q0 ha hs.2.1 z.2 _
    have e2 : (p - V3.of c').dot (p - V3.of c') = (q - V3.of c').dot (q - V3.of c') := h.sq_of q0 ha hc hs.1 z.1
    have e3 : Surf.twice c' R r p = Surf.twice c' R r q := by simp only [Surf.twice, e2]
    have e4 : (Surf.torus c' a' R r).poly p = (Surf.torus c' a' R r).poly q := by simp only [Surf.poly, e1, e2]
    refine ⟨by simp only [Surf.parts, e3, e4], ?_⟩
    unfold Surf.sideAt
    dsimp only
    rw [e3, e4]
  | quad c' a' u v w =>
    simp only [Surf.about, Bool.and_eq_true] at z
    have e1 : (V3.of a' : V3 ℝ).dot (p - V3.of c') = (V3.of a' : V3 ℝ).dot (q - V3.of c') := h.dot_of q0 ha hs.2.1 z.2 _
    have e2 : (p - V3.of c').dot (p - V3.of c') = (q - V3.of c').dot (q - V3.of c') := h.sq_of q0 ha hc hs.1 z.1
    simp only [Surf.parts, Surf.sideAt, Surf.poly, e1, e2, and_self]
  | spun c' a' g =>
    simp only [Surf.about, Bool.and_eq_true] at z
    have e1 : (V3.of a' : V3 ℝ).dot (p - V3.of c') = (V3.of a' : V3 ℝ).dot (q - V3.of c') := h.dot_of q0 ha hs.2.1 z.2 _
    have e2 : (p - V3.of c').dot (p - V3.of c') = (q - V3.of c').dot (q - V3.of c') := h.sq_of q0 ha hc hs.1 z.1
    have e : Surf.turning a' g (p - V3.of c') = Surf.turning a' g (q - V3.of c') := by simp only [Surf.turning, e1, e2]
    simp only [Surf.parts, Surf.sideAt, Surf.poly, e, and_self]
  | lathe c' a' o v w b =>
    simp only [Surf.about, Bool.and_eq_true] at z
    have e1 : (V3.of a' : V3 ℝ).dot (p - V3.of c') = (V3.of a' : V3 ℝ).dot (q - V3.of c') := h.dot_of q0 ha hs.2.1 z.2 _
    have e2 : (p - V3.of c').dot (p - V3.of c') = (q - V3.of c').dot (q - V3.of c') := h.sq_of q0 ha hc hs.1 z.1
    have e : Surf.lathed a' o v w b (p - V3.of c') = Surf.lathed a' o v w b (q - V3.of c') := by simp only [Surf.lathed, e1, e2]
    simp only [Surf.parts, Surf.sideAt, Surf.poly, e, and_self]
  | _ => simp [Surf.about] at z

/-! ### Numbers with a root -/

/-- The arithmetic of numbers `u + v √l`. -/
@[reducible] noncomputable def pairs (l : ℝ) : Arith (ℝ × ℝ) where
  add x y := (x.1 + y.1, x.2 + y.2)
  sub x y := (x.1 - y.1, x.2 - y.2)
  mul x y := (x.1 * y.1 + l * (x.2 * y.2), x.1 * y.2 + x.2 * y.1)
  of x := (x.val, 0)

/-- They stand for real numbers, with either root for `√l`. -/
theorem value_alike {l r : ℝ} (h : r * r = l) : @Alike (ℝ × ℝ) ℝ (pairs l) _ fun z x => x = z.1 + r * z.2 :=
  letI := pairs l
  { add := fun {a b c d} h k => by subst h k; change _ = (a.1 + c.1) + r * (a.2 + c.2); ring
    sub := fun {a b c d} h k => by subst h k; change _ = (a.1 - c.1) + r * (a.2 - c.2); ring
    mul := fun {a b c d} h' k => by subst h' k; change _ = (a.1 * c.1 + l * (a.2 * c.2)) + r * (a.1 * c.2 + a.2 * c.1); rw [← h]; ring
    of := fun {x} _ => by change x.val = x.val + r * 0; ring }

theorem holds_nothing (y : V3 ℝ) : Cube.Holds y (.build 0 fun _ _ _ => Cube.zero) 0 :=
  ⟨fun _ _ _ => 0, fun i j k => by rw [Cube.got_build]; dsimp only; split_ifs <;> exact Cube.holds_zero.2 rfl, by simp [Cube.val]⟩

/-- The arithmetic with polynomials is that of the numbers they hold. -/
theorem rooted_alike {y : V3 ℝ} {L : Cube Iv} {l : ℝ} (h : Cube.Holds y L l) :
    @Alike Rooted (ℝ × ℝ) (rooted L) (pairs l) fun z w => Cube.Holds y z.u w.1 ∧ Cube.Holds y z.v w.2 :=
  letI := pairs l
  letI := rooted L
  have c := cube_alike y
  { add := fun h k => ⟨c.add h.1 k.1, c.add h.2 k.2⟩
    sub := fun h k => ⟨c.sub h.1 k.1, c.sub h.2 k.2⟩
    mul := fun h' k => ⟨c.add (c.mul h'.1 k.1) (c.mul h (c.mul h'.2 k.2)), c.add (c.mul h'.1 k.2) (c.mul h'.2 k.1)⟩
    of := fun h => ⟨c.of h, holds_nothing y⟩ }

theorem through {α β γ : Type} {R : α → β → Prop} {S T : β → γ → Prop} {Q : α → γ → Prop} (h : ∀ a b c, R a b → S b c → T b c → Q a c) :
    ∀ {l : List α} {m : List β} {n : List γ}, List.Forall₂ R l m → List.Forall₂ S m n → List.Forall₂ T m n → List.Forall₂ Q l n
  | _, _, _, .nil, .nil, _ => .nil
  | _, _, _, .cons r rs, .cons s ss, .cons t ts => .cons (h _ _ _ r s t) (through h rs ss ts)

/-! ### The plane -/

/-- The point in space that the point `(r ^ 2, h)` of the plane stands for. -/
noncomputable def Axle.spot (x : Axle) (r h : ℝ) : V3 ℝ :=
  ⟨x.c.x.val + r * x.e.x.val + h * x.a.x.val, x.c.y.val + r * x.e.y.val + h * x.a.y.val, x.c.z.val + r * x.e.z.val + h * x.a.z.val⟩

/-- What is asked of an axis. -/
structure Axle.Fit (x : Axle) : Prop where
  c : x.c.Fit
  a : x.a.Fit
  e : x.e.Fit
  a0 : x.a.real.dot x.a.real ≠ 0
  e0 : x.e.real.dot x.e.real ≠ 0
  ae : x.a.real.dot x.e.real = 0

/-- Points on two sides of the axis are as far from it. -/
theorem Axle.Fit.opposite {x : Axle} (hx : x.Fit) (r h : ℝ) : Turned x.c.real x.a.real (x.spot r h) (x.spot (-r) h) := by
  have := hx.ae
  constructor <;> simp only [V3.dot, minus_x, minus_y, minus_z, Axle.spot, V3.real] at this ⊢
  · linear_combination 2 * r * this
  · linear_combination 4 * r * h * this

/-- That point with numbers `u + v √l`. -/
noncomputable def Axle.pair (x : Axle) (l h : ℝ) : V3 (ℝ × ℝ) :=
  letI := pairs l
  V3.of x.c + V3.smul ((0, Surd.val 1) : ℝ × ℝ) (V3.of x.e) + V3.smul ((h, 0) : ℝ × ℝ) (V3.of x.a)

theorem Axle.Fit.point {x : Axle} (hx : x.Fit) {t : V3 ℝ} {l h : ℝ} (hl : Cube.Holds t (across x.room).x l)
    (hh : Cube.Holds t (across x.room).y h) :
    V3.Rel (fun (z : Rooted) (w : ℝ × ℝ) => Cube.Holds t z.u w.1 ∧ Cube.Holds t z.v w.2) x.point (x.pair l h) :=
  letI := rooted (across x.room).x
  letI := pairs l
  have u := rooted_alike hl
  have k1 : Cube.Holds t (.build 0 fun _ _ _ => Cube.zero) 0 ∧ Cube.Holds t (Arith.of 1) (Surd.val 1) :=
    ⟨holds_nothing t, (cube_alike t).of (Surd.fit_ofRat 1)⟩
  have k2 : Cube.Holds t (across x.room).y h ∧ Cube.Holds t (.build 0 fun _ _ _ => Cube.zero) 0 := ⟨hh, holds_nothing t⟩
  ⟨u.add (u.add (u.of hx.c.1) (u.mul k1 (u.of hx.e.1))) (u.mul k2 (u.of hx.a.1)),
    u.add (u.add (u.of hx.c.2.1) (u.mul k1 (u.of hx.e.2.1))) (u.mul k2 (u.of hx.a.2.1)),
    u.add (u.add (u.of hx.c.2.2) (u.mul k1 (u.of hx.e.2.2))) (u.mul k2 (u.of hx.a.2.2))⟩

theorem Axle.pair_spot (x : Axle) {l r : ℝ} (_ : r * r = l) (h : ℝ) :
    V3.Rel (fun (z : ℝ × ℝ) (y : ℝ) => y = z.1 + r * z.2) (x.pair l h) (x.spot r h) := by
  have o : Surd.val 1 = 1 := (Surd.val_ofRat 1).trans (by norm_num)
  have k (c e a : ℝ) : c + r * e + h * a = (c + (0 * e + l * (Surd.val 1 * 0)) + (h * a + l * (0 * 0))) +
      r * (0 + (0 * 0 + Surd.val 1 * e) + (h * 0 + 0 * a)) := by rw [o]; ring
  exact ⟨k _ _ _, k _ _ _, k _ _ _⟩

theorem Axle.Fit.values {x : Axle} (hx : x.Fit) {t : V3 ℝ} {l h : ℝ} (hl : Cube.Holds t (across x.room).x l)
    (hh : Cube.Holds t (across x.room).y h) (l0 : 0 ≤ l) {s : Surf} (hs : s.Fit) (z : s.about x.c x.a = true) :
    List.Forall₂ (fun (z : Rooted) y => Cube.Holds t z.u y) (@Surf.parts _ (rooted (across x.room).x) s x.point).2 (Surf.parts s (x.spot √l h)).2 := by
  have rr := Real.mul_self_sqrt l0
  have rn : -√l * -√l = l := by rw [neg_mul_neg, rr]
  have f1 := @Held.parts_alike _ _ (rooted (across x.room).x) (pairs l) _ (rooted_alike hl) s hs _ _ (hx.point hl hh)
  have f2 := @Held.parts_alike _ _ (pairs l) _ _ (value_alike rr) s hs _ _ (x.pair_spot rr h)
  have f3 := @Held.parts_alike _ _ (pairs l) _ _ (value_alike rn) s hs _ _ (x.pair_spot rn h)
  rw [← (round_same (hx.opposite √l h) hx.a0 hx.a hx.c hs z).1] at f3
  exact through (fun a b c h h1 h2 => by
    have : c = b.1 := by linarith
    rw [this]; exact h.1) f1 f2 f3

theorem rooted_kind (L : Cube Iv) (s : Surf) (p : V3 Rooted) (q : V3 ℝ) : (@Surf.parts _ (rooted L) s p).1 = (Surf.parts s q).1 := by
  cases s <;> rfl

/-- The polynomials of a surface of revolution over the plane have the signs of its values. -/
theorem Axle.sheet_shows {x : Axle} (hx : x.Fit) {t : V3 ℝ} (ht : Linear.Within t) {l h : ℝ} (hl : Cube.Holds t (across x.room).x l)
    (hh : Cube.Holds t (across x.room).y h) (l0 : 0 ≤ l) {s : Surf} (hs : s.Fit) (z : s.about x.c x.a = true) :
    (x.sheet s).Shows t (values s (x.spot √l h)) := by
  have := Held.sheet_shows (P := id) ht (fun {p r} h => ⟨1, zero_lt_one, by simpa using h⟩) (List.forall₂_map_left_iff.2 (hx.values hl hh l0 hs z))
  rw [List.map_map, ← rooted_kind (across x.room).x s x.point] at this
  exact this

/-! ### The axis that is found -/

/-- The place of a point along the axis. -/
noncomputable def Axle.along (x : Axle) (p : V3 ℝ) : ℝ := x.a.real.dot (p - x.c.real) / x.a.real.dot x.a.real

/-- The square of the distance from the axis. -/
noncomputable def Axle.off (x : Axle) (p : V3 ℝ) : ℝ :=
  (x.a.real.cross (p - x.c.real)).dot (x.a.real.cross (p - x.c.real)) / (x.a.real.dot x.a.real * x.e.real.dot x.e.real)

theorem Axle.off_nonneg (x : Axle) (p : V3 ℝ) : 0 ≤ x.off p :=
  div_nonneg (dot_self_nonneg _) (mul_nonneg (dot_self_nonneg _) (dot_self_nonneg _))

theorem Axle.Fit.along_spot {x : Axle} (hx : x.Fit) (r h : ℝ) : x.along (x.spot r h) = h := by
  rw [Axle.along, div_eq_iff hx.a0]
  have := hx.ae
  simp only [V3.dot, minus_x, minus_y, minus_z, Axle.spot, V3.real] at this ⊢
  linear_combination r * this

theorem Axle.Fit.off_spot {x : Axle} (hx : x.Fit) (r h : ℝ) : x.off (x.spot r h) = r ^ 2 := by
  rw [Axle.off, div_eq_iff (mul_ne_zero hx.a0 hx.e0)]
  have := hx.ae
  simp only [V3.dot, V3.cross, minus_x, minus_y, minus_z, Axle.spot, V3.real] at this ⊢
  linear_combination (-r ^ 2 * (x.a.x.val * x.e.x.val + x.a.y.val * x.e.y.val + x.a.z.val * x.e.z.val)) * this

/-- A point is as far from the axis and as far along it as the one that its place in the plane stands for. -/
theorem Axle.Fit.turned {x : Axle} (hx : x.Fit) (p : V3 ℝ) : Turned x.c.real x.a.real p (x.spot √(x.off p) (x.along p)) := by
  have r2 := Real.sq_sqrt (x.off_nonneg p)
  have e1 : x.off p * (x.a.real.dot x.a.real * x.e.real.dot x.e.real) = _ := div_mul_cancel₀ _ (mul_ne_zero hx.a0 hx.e0)
  have e2 : x.along p * x.a.real.dot x.a.real = _ := div_mul_cancel₀ _ hx.a0
  have a0 := hx.a0
  have := hx.ae
  rw [← r2] at e1
  generalize √(x.off p) = r at *
  generalize x.along p = h at *
  constructor
  · rw [← e2]
    simp only [V3.dot, minus_x, minus_y, minus_z, Axle.spot, V3.real] at this ⊢
    linear_combination (-r) * this
  · refine mul_left_cancel₀ a0 ?_
    simp only [V3.dot, V3.cross, minus_x, minus_y, minus_z, Axle.spot, V3.real] at this e1 e2 ⊢
    linear_combination (-1) * e1 - (h * (x.a.x.val * x.a.x.val + x.a.y.val * x.a.y.val + x.a.z.val * x.a.z.val) + (x.a.x.val * (p.x - x.c.x.val) + x.a.y.val * (p.y - x.c.y.val) + x.a.z.val * (p.z - x.c.z.val))) * e2 -
      2 * r * h * (x.a.x.val * x.a.x.val + x.a.y.val * x.a.y.val + x.a.z.val * x.a.z.val) * this

/-- The line is given by fit numbers. -/
theorem lineOf_fit {l : List Surf} (fit : ∀ s ∈ l, s.Fit) {c a : P3} (h : lineOf l = some (c, a)) : c.Fit ∧ a.Fit := by
  have zero : (0 : Surd).Fit := Surd.fit_ofRat 0
  have one : (1 : Surd).Fit := Surd.fit_ofRat 1
  unfold lineOf at h
  cases e : l.findSome? Surf.axis? with
  | some y =>
    rw [e] at h
    obtain rfl : y = (c, a) := by simpa using h
    obtain ⟨s, hs, e⟩ := List.exists_of_findSome?_eq_some e
    have f := fit s hs
    cases s <;> simp only [Surf.axis?, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at e <;> obtain ⟨rfl, rfl⟩ := e <;> exact ⟨f.1, f.2.1⟩
  | none =>
    rw [e] at h
    simp only [Option.orElse_none, Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨c', e, rfl, rfl⟩ := h
    have hc : c'.Fit := by
      obtain ⟨s, hs, e⟩ := List.exists_of_findSome?_eq_some e
      have f := fit s hs
      cases s <;> simp only [Option.some.injEq, reduceCtorEq] at e
      subst e; exact f.1
    refine ⟨hc, ?_⟩
    have pick : ∀ (o o' : Option P3) {v : P3}, (∀ d, o = some d → d.Fit) → (∀ d, o' = some d → d.Fit) → v.Fit →
        ((o.orElse fun _ => o').getD v).Fit
      | none, none, _, _, _, h => h
      | none, some d, _, _, h, _ => h d rfl
      | some d, _, _, h, _, _ => h d rfl
    refine pick _ _ (fun d e => ?_) (fun d e => ?_) ⟨zero, zero, one⟩
    · obtain ⟨s, hs, e⟩ := List.exists_of_findSome?_eq_some e
      have f := fit s hs
      cases s <;> simp only [reduceCtorEq] at e
      split_ifs at e
      obtain rfl := Option.some.inj e
      exact fit_sub3 f.1 hc
    · obtain ⟨s, hs, e⟩ := List.exists_of_findSome?_eq_some e
      have f := fit s hs
      cases s <;> simp only [Option.some.injEq, reduceCtorEq] at e
      subst e; exact f.1

theorem beside_spec {a : P3} (ha : a.Fit) :
    (beside a).Fit ∧ (beside a).real.dot (beside a).real ≠ 0 ∧ a.real.dot (beside a).real = 0 := by
  have v0 : (0 : Surd).val = 0 := (Surd.val_ofRat 0).trans (by norm_num)
  have v1 : (1 : Surd).val = 1 := (Surd.val_ofRat 1).trans (by norm_num)
  have z : (0 : Surd).Fit := Surd.fit_ofRat 0
  have o : (1 : Surd).Fit := Surd.fit_ofRat 1
  unfold beside
  split_ifs with h
  · rw [Bool.and_eq_true, Surd.isZero_spec ha.1, Surd.isZero_spec ha.2.1] at h
    refine ⟨⟨o, z, z⟩, ?_, ?_⟩ <;> simp only [V3.dot, V3.real, v0, v1, h.1] <;> norm_num
  · refine ⟨⟨(Surd.neg_fit ha.2.1).1, ha.1, z⟩, fun e => h ?_, ?_⟩
    · obtain ⟨h1, h2, -⟩ := dot_self.1 e
      rw [Bool.and_eq_true, Surd.isZero_spec ha.1, Surd.isZero_spec ha.2.1]
      refine ⟨h2, ?_⟩
      have : -a.y.val = 0 := by rw [← Surd.val_neg]; exact h1
      linarith
    · simp only [V3.dot, V3.real, v0, Surd.val_neg]; ring

theorem Alike.cross3 {α β : Type} [Arith α] [Arith β] {R : α → β → Prop} (h : Alike R) {a c : V3 α} {b d : V3 β} (k : a.Rel R b)
    (l : c.Rel R d) : (a.cross c).Rel R (b.cross d) :=
  ⟨h.sub (h.mul k.2.1 l.2.2) (h.mul k.2.2 l.2.1), h.sub (h.mul k.2.2 l.1) (h.mul k.1 l.2.2), h.sub (h.mul k.1 l.2.1) (h.mul k.2.1 l.1)⟩

/-- What `axleOf` gives is an axis of all the surfaces, and the places of the points of the box are in its part of the plane. -/
theorem axleOf_spec {l : List Surf} (fit : ∀ s ∈ l, s.Fit) {b : Box} {x : Axle} (h : axleOf l b = some x) :
    x.Fit ∧ (∀ s ∈ l, s.about x.c x.a = true) ∧ x.room.solid = true ∧ (x.room.lo.1 = 0 ∧ x.room.lo.2.2 = -1 ∧ x.room.hi.2.2 = 1) ∧
      x.unit.Holds (Real.pi * x.e.real.dot x.e.real * √(x.a.real.dot x.a.real)) ∧
      ∀ p : V3 ℝ, b.ivs.Rel Iv.Holds p → x.off p ≤ x.room.hi.1 ∧ (x.room.lo.2.1 : ℝ) ≤ x.along p ∧ x.along p ≤ x.room.hi.2.1 := by
  unfold axleOf at h
  simp only [Option.bind_eq_some_iff] at h
  obtain ⟨⟨c, a⟩, e, h⟩ := h
  obtain ⟨fc, fa⟩ := lineOf_fit fit e
  dsimp only at h
  split_ifs at h with k sol
  swap
  · simp at h
  simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false, Bool.not_eq_true, List.all_eq_true] at k
  simp only [Option.bind_eq_some_iff] at h
  obtain ⟨s, es, h⟩ := h
  obtain rfl := Option.some.inj h
  have a0 : a.real.dot a.real ≠ 0 := fun z => by simp [(isZero_dot fa).2 z] at k
  obtain ⟨fe, e0, ae⟩ := beside_spec fa
  have fq := fit_dot fa fa
  have fm := fit_dot fe fe
  have vq : (a.dot a).val = _ := real_dot fa fa
  have vm : ((beside a).dot (beside a)).val = _ := real_dot fe fe
  refine ⟨⟨fc, fa, fe, a0, e0, ae⟩, k.2, sol, ⟨rfl, rfl, rfl⟩, ?_, fun p hp => ?_⟩
  · refine Iv.holds_mul (Iv.holds_mul Iv.pi_spec ?_) ?_
    · rw [← vm]; exact holds_alike.of fm
    · rw [← vq]; exact Iv.sqrt?_spec (holds_alike.of fq) (by rw [vq]; exact dot_self_nonneg _) es
  · have w := holds_alike.sub3 hp (holds_alike.of3 fc)
    have hh := holds_alike.mul (holds_alike.of (fit_inv fq)) (holds_alike.dot (holds_alike.of3 fa) w)
    have cr := Alike.cross3 holds_alike (holds_alike.of3 fa) w
    have hr := holds_alike.mul (holds_alike.of (fit_inv (Surd.mul_fit fq fm).1)) (holds_alike.dot cr cr)
    have v1 : (1 : Surd).val = 1 := (Surd.val_ofRat 1).trans (by norm_num)
    have inv {y : Surd} (hy : y.Fit) : (1 / y).val = 1 / y.val := by
      have := (Surd.div_spec (x := 1) (Surd.fit_ofRat 1) hy).2
      rwa [v1] at this
    have ih : (1 / a.dot a).val * V3.dot (V3.of a : V3 ℝ) (p - V3.of c) = V3.dot a.real (p - c.real) / a.real.dot a.real := by
      rw [inv fq, vq, one_div_mul_eq_div]; rfl
    have ir : (1 / (a.dot a * (beside a).dot (beside a))).val * V3.dot (V3.cross (V3.of a : V3 ℝ) (p - V3.of c)) (V3.cross (V3.of a) (p - V3.of c)) =
        V3.dot (V3.cross a.real (p - c.real)) (V3.cross a.real (p - c.real)) / (a.real.dot a.real * (beside a).real.dot (beside a).real) := by
      rw [inv (Surd.mul_fit fq fm).1, Surd.val_mul fq.real fm.real, vq, vm, one_div_mul_eq_div]; rfl
    refine ⟨?_, ?_, ?_⟩
    · exact ir.symm.le.trans hr.2
    · exact hh.1.trans ih.le
    · exact ih.symm.le.trans hh.2

/-! ### The volume -/

/-- That point, by its three coordinates. -/
noncomputable def Axle.put (x : Axle) (y : ℝ × ℝ) : R3 := ![(x.spot √y.1 y.2).x, (x.spot √y.1 y.2).y, (x.spot √y.1 y.2).z]

theorem Axle.put_continuous (x : Axle) : Continuous x.put := by
  unfold Axle.put Axle.spot
  refine continuous_pi fun i => ?_
  fin_cases i <;> simp <;> fun_prop

/-- Whether a solid of revolution has a point is told by where the point is in the plane. -/
theorem Axle.Fit.mem {x : Axle} (hx : x.Fit) {s : Solid} (hs : s.Fit) (all : ∀ f ∈ (treeOf s #[]).2.toList, f.about x.c x.a = true) (p : R3) :
    p ∈ s.body ↔ x.put (x.off (V3.at_ p), x.along (V3.at_ p)) ∈ s.body := by
  have same : sides (treeOf s #[]).2 (V3.at_ p) = sides (treeOf s #[]).2 (V3.at_ (x.put (x.off (V3.at_ p), x.along (V3.at_ p)))) := by
    funext i
    cases e : (treeOf s #[]).2[i]? with
    | none => simp [sides, e]
    | some f =>
      have m := Array.mem_of_getElem? e
      have k := (round_same (hx.turned (V3.at_ p)) hx.a0 hx.a hx.c (treeOf_fit (l := #[]) hs (by simp) f m) (all f (Array.mem_toList_iff.2 m))).2
      rw [Bool.eq_iff_iff, sides_eq e, sides_eq e, k]
      rfl
  rw [← (treeOf_spec p s #[]).2 _ fun _ _ h => h, ← (treeOf_spec (x.put _) s #[]).2 _ fun _ _ h => h, same]

/-- The volume of a solid of revolution that lies in a box is that of what its region in the plane sweeps out along a third axis, times
half the volume that belongs to an area of one. -/
theorem round_body {s : Solid} (hs : s.Fit) {b : Box} {x : Axle} (h : axleOf (treeOf s #[]).2.toList b = some x) (inside : s.body ⊆ b.closed) :
    ∃ u : ℝ, x.unit.Holds u ∧ 0 ≤ u ∧ volume.real s.body = u / 2 * volume.real ((fun t : R3 => x.put (t 0, t 1)) ⁻¹' s.body ∩ x.room.set) := by
  have fit : ∀ f ∈ (treeOf s #[]).2.toList, f.Fit := fun f m => treeOf_fit (l := #[]) hs (by simp) f (Array.mem_toList_iff.1 m)
  obtain ⟨hx, all, solid, ⟨l0, k0, k1⟩, hu, places⟩ := axleOf_spec fit h
  have qa : 0 < x.a.real.dot x.a.real := (dot_self_nonneg _).lt_of_ne' hx.a0
  have qe : 0 < x.e.real.dot x.e.real := (dot_self_nonneg _).lt_of_ne' hx.e0
  refine ⟨_, hu, by positivity, ?_⟩
  set A : Set (ℝ × ℝ) := x.put ⁻¹' s.body with hA
  have mA : MeasurableSet A := x.put_continuous.measurable (Solid.body_measurable s)
  let v (w : V3 ℝ) : R3 := ![w.x, w.y, w.z]
  have turn : s.body = {p : R3 | (off_ (v x.c.real) (v x.a.real) (v x.e.real) p, along_ (v x.c.real) (v x.a.real) p) ∈ A} := by
    ext p; exact hx.mem hs all p
  have whole := round_volume (c := v x.c.real) (a := v x.a.real) (e := v x.e.real) qa qe hx.ae mA
  rw [← turn] at whole
  -- What the region has beyond the room is on two lines.
  let B : Set (ℝ × ℝ) := A ∩ Set.Ioc (0 : ℝ) x.room.hi.1 ×ˢ Set.Ioc (x.room.lo.2.1 : ℝ) x.room.hi.2.1
  have n1 : ∀ᵐ y : ℝ × ℝ, y.1 ≠ 0 := by
    have : volume ({0} ×ˢ Set.univ : Set (ℝ × ℝ)) = 0 := by rw [Measure.volume_eq_prod, Measure.prod_prod]; simp
    refine (ae_iff.2 (measure_mono_null (fun y hy => ?_) this))
    simpa using hy
  have n2 : ∀ᵐ y : ℝ × ℝ, y.2 ≠ x.room.lo.2.1 := by
    have : volume (Set.univ ×ˢ {(x.room.lo.2.1 : ℝ)} : Set (ℝ × ℝ)) = 0 := by rw [Measure.volume_eq_prod, Measure.prod_prod]; simp
    refine (ae_iff.2 (measure_mono_null (fun y hy => ?_) this))
    simpa using hy
  have near : (A ∩ Set.Ici 0 ×ˢ Set.univ : Set (ℝ × ℝ)) =ᵐ[volume] B := by
    filter_upwards [n1, n2] with y h1 h2
    refine ⟨fun h => ⟨h.1, ?_⟩, fun h => ⟨h.1, h.2.1.1.le, trivial⟩⟩
    have y0 : 0 ≤ y.1 := h.2.1
    have k := places (x.spot √y.1 y.2) (inside h.1)
    rw [hx.off_spot, hx.along_spot, Real.sq_sqrt y0] at k
    exact ⟨⟨y0.lt_of_ne' h1, k.1⟩, ⟨k.2.1.lt_of_ne' h2, k.2.2⟩⟩
  have slab : (fun t : R3 => x.put (t 0, t 1)) ⁻¹' s.body ∩ x.room.set = split 2 ⁻¹' (Set.Ioc (-1) 1 ×ˢ B) := by
    ext t
    rw [Set.mem_inter_iff, Box.mem_set, l0, k0, k1]
    change x.put (t 0, t 1) ∈ s.body ∧ _ ↔ (-1 < t 2 ∧ t 2 ≤ 1) ∧ x.put (t 0, t 1) ∈ s.body ∧ (0 < t 0 ∧ t 0 ≤ _) ∧ _ < t 1 ∧ t 1 ≤ _
    push_cast
    tauto
  have mB : MeasurableSet B := mA.inter (measurableSet_Ioc.prod measurableSet_Ioc)
  have two : volume (split 2 ⁻¹' (Set.Ioc (-1) 1 ×ˢ B)) = 2 * volume B := by
    rw [(split_preserving 2).measure_preimage (measurableSet_Ioc.prod mB).nullMeasurableSet, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc]
    norm_num
  rw [slab, Measure.real, Measure.real, two, whole, measure_congr near, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by change 0 ≤ x.e.real.dot x.e.real * √(x.a.real.dot x.a.real); positivity), ENNReal.toReal_ofReal Real.pi_pos.le]
  change x.e.real.dot x.e.real * √(x.a.real.dot x.a.real) * _ = _
  rw [ENNReal.toReal_ofNat]
  ring

end Tight
end LeanKernel
