import LeanKernel.Solid
import Proofs.Enclose

/-!
# Sides of a surface

This file proves that the side of a surface that a point lies on is the same in three computations: in the kernel's
exact arithmetic, over a whole box by enclosures, and over the reals. It also proves that a surface mapped by a frame
contains exactly the mapped points.

## Main definitions

* `LeanKernel.Alike R`: the relation `R` between two kinds of number is preserved by arithmetic.
* `LeanKernel.Surf.Fit`: the numbers that define a surface are fit.
* `LeanKernel.Surf.sideAt`: the side of a surface that a point lies on, over the reals.

## Main statements

* `LeanKernel.Alike.poly`: a surface's polynomial is the same, whatever arithmetic it is computed in.
* `LeanKernel.side_spec`: the side that the kernel computes is the side the point lies on.
* `LeanKernel.sideIv_spec`: what the kernel determines for a whole box holds at each point of it.
* `LeanKernel.spun_spec`: a revolved conic contains exactly what the conic contains.

## Tags

implicit surface, point classification, exact arithmetic, interval arithmetic, surface of revolution
-/

namespace LeanKernel

open scoped Quick

noncomputable instance : Arith ℝ := ⟨Surd.val⟩

/-! ### One polynomial, over any kind of number -/

/-- `Alike R` states that each number of one kind is related by `R` to the corresponding number of the other, whatever
is computed from them. -/
structure Alike {α β : Type} [Arith α] [Arith β] (R : α → β → Prop) : Prop where
  add : ∀ {a b c d}, R a b → R c d → R (a + c) (b + d)
  sub : ∀ {a b c d}, R a b → R c d → R (a - c) (b - d)
  mul : ∀ {a b c d}, R a b → R c d → R (a * c) (b * d)
  of : ∀ {x : Surd}, x.Fit → R (Arith.of x) (Arith.of x)

variable {α β : Type} [Arith α] [Arith β] {R : α → β → Prop}

def V3.Rel (R : α → β → Prop) (a : V3 α) (b : V3 β) : Prop := R a.x b.x ∧ R a.y b.y ∧ R a.z b.z
def V3.Fit (a : P3) : Prop := a.x.Fit ∧ a.y.Fit ∧ a.z.Fit

theorem Alike.sub3 (h : Alike R) {a c : V3 α} {b d : V3 β} (k : a.Rel R b) (l : c.Rel R d) : (a - c).Rel R (b - d) :=
  ⟨h.sub k.1 l.1, h.sub k.2.1 l.2.1, h.sub k.2.2 l.2.2⟩
theorem Alike.dot (h : Alike R) {a c : V3 α} {b d : V3 β} (k : a.Rel R b) (l : c.Rel R d) : R (a.dot c) (b.dot d) :=
  h.add (h.add (h.mul k.1 l.1) (h.mul k.2.1 l.2.1)) (h.mul k.2.2 l.2.2)
theorem Alike.of3 (h : Alike R) {a : P3} (k : a.Fit) : (V3.of a : V3 α).Rel R (V3.of a) := ⟨h.of k.1, h.of k.2.1, h.of k.2.2⟩

section
open Surd
theorem fit_dot {a b : P3} (h : a.Fit) (k : b.Fit) : (a.dot b).Fit :=
  (add_fit (add_fit (mul_fit h.1 k.1).1 (mul_fit h.2.1 k.2.1).1).1 (mul_fit h.2.2 k.2.2).1).1
theorem fit_cross {a b : P3} (h : a.Fit) (k : b.Fit) : (a.cross b).Fit :=
  ⟨(sub_fit (mul_fit h.2.1 k.2.2).1 (mul_fit h.2.2 k.2.1).1).1, (sub_fit (mul_fit h.2.2 k.1).1 (mul_fit h.1 k.2.2).1).1,
    (sub_fit (mul_fit h.1 k.2.1).1 (mul_fit h.2.1 k.1).1).1⟩
theorem fit_inv {a : Surd} (h : a.Fit) : (1 / a).Fit := (div_spec (fit_ofRat 1) h).1
end

def Conic.Fit (q : Conic) : Prop := q.xx.Fit ∧ q.xy.Fit ∧ q.yy.Fit ∧ q.x.Fit ∧ q.y.Fit ∧ q.o.Fit

/-- The numbers that define a surface are fit. -/
def Surf.Fit : Surf → Prop
  | .plane n d => n.Fit ∧ d.Fit
  | .sphere c r2 => c.Fit ∧ r2.Fit
  | .cyl c a r2 => c.Fit ∧ a.Fit ∧ r2.Fit
  | .cone c a k2 => c.Fit ∧ a.Fit ∧ k2.Fit
  | .torus c a R r => c.Fit ∧ a.Fit ∧ R.Fit ∧ r.Fit
  | .quad c a p q s => c.Fit ∧ a.Fit ∧ p.Fit ∧ q.Fit ∧ s.Fit
  | .tube c u w => c.Fit ∧ u.Fit ∧ w.Fit
  | .trough c u w => c.Fit ∧ u.Fit ∧ w.Fit
  | .wall c v w b => c.Fit ∧ v.Fit ∧ w.Fit ∧ b.Fit
  | .horn c u w m => c.Fit ∧ u.Fit ∧ w.Fit ∧ m.Fit
  | .egg c u v w => c.Fit ∧ u.Fit ∧ v.Fit ∧ w.Fit
  | .husk c u v w _ s => c.Fit ∧ u.Fit ∧ v.Fit ∧ w.Fit ∧ s.Fit
  | .spun c a q => c.Fit ∧ a.Fit ∧ q.Fit
  | .lathe c a o v w b => c.Fit ∧ a.Fit ∧ (o.1.Fit ∧ o.2.Fit) ∧ (v.1.Fit ∧ v.2.Fit) ∧ (w.1.Fit ∧ w.2.Fit) ∧ b.Fit
  | .bead c u w a _ => c.Fit ∧ u.Fit ∧ w.Fit ∧ a.Fit
  | .eave c u w a => c.Fit ∧ u.Fit ∧ w.Fit ∧ a.Fit
  | .plate c u w s => c.Fit ∧ u.Fit ∧ w.Fit ∧ s.Fit
  | .saddle c u v w => c.Fit ∧ u.Fit ∧ v.Fit ∧ w.Fit

theorem Alike.shares (h : Alike R) {u v w : P3} (hu : u.Fit) (hv : v.Fit) (hw : w.Fit) {d : V3 α} {e : V3 β} (k : d.Rel R e) :
    R (Surf.shares u v w d).1 (Surf.shares u v w e).1 ∧ R (Surf.shares u v w d).2.1 (Surf.shares u v w e).2.1 ∧
      R (Surf.shares u v w d).2.2 (Surf.shares u v w e).2.2 :=
  have n := h.of (fit_inv (fit_dot hu (fit_cross hv hw)))
  ⟨h.mul n (h.dot (h.of3 (fit_cross hv hw)) k), h.mul n (h.dot (h.of3 (fit_cross hw hu)) k), h.mul n (h.dot (h.of3 (fit_cross hu hv)) k)⟩

theorem Alike.flat (h : Alike R) {v w : P3} (hv : v.Fit) (hw : w.Fit) {d : V3 α} {e : V3 β} (k : d.Rel R e) :
    R (Surf.flat v w d).1 (Surf.flat v w e).1 ∧ R (Surf.flat v w d).2 (Surf.flat v w e).2 :=
  have a := fit_cross hv hw
  have m := fit_cross hw a
  have n := fit_cross a hv
  ⟨h.mul (h.of (fit_inv (fit_dot hv m))) (h.dot (h.of3 m) k), h.mul (h.of (fit_inv (fit_dot hw n))) (h.dot (h.of3 n) k)⟩

theorem Alike.turning (h : Alike R) {a : P3} {q : Conic} (ha : a.Fit) (hq : q.Fit) {d : V3 α} {e : V3 β} (k : d.Rel R e) :
    R (Surf.turning a q d).1 (Surf.turning a q e).1 ∧ R (Surf.turning a q d).2.1 (Surf.turning a q e).2.1 ∧
      R (Surf.turning a q d).2.2 (Surf.turning a q e).2.2 := by
  have hh := h.mul (h.of (fit_inv (fit_dot ha ha))) (h.dot (h.of3 ha) k)
  have r2 := h.sub (h.dot k k) (h.mul (h.of (fit_dot ha ha)) (h.mul hh hh))
  exact ⟨h.add (h.mul (h.of hq.2.1) hh) (h.of hq.2.2.2.1), h.add (h.add (h.add (h.mul (h.of hq.1) r2) (h.mul (h.of hq.2.2.1) (h.mul hh hh)))
    (h.mul (h.of hq.2.2.2.2.1) hh)) (h.of hq.2.2.2.2.2), r2⟩

/-- `surd_fit` proves that a value built from well-formed values by the ring operations is well-formed (`Fit`). -/
syntax "surd_fit" : tactic
macro_rules | `(tactic| surd_fit) => `(tactic| repeat' (first | assumption | exact Surd.fit_ofRat _ | exact fit_dot ‹_› ‹_› | refine (Surd.div_spec ?_ ?_).1 | refine (Surd.neg_fit ?_).1 | refine (Surd.add_fit ?_ ?_).1 | refine (Surd.sub_fit ?_ ?_).1 | refine (Surd.mul_fit ?_ ?_).1))

theorem Alike.lathed (h : Alike R) {a : P3} {o v w : Surd × Surd} {b : Surd} (ha : a.Fit) (ho : o.1.Fit ∧ o.2.Fit)
    (hv : v.1.Fit ∧ v.2.Fit) (hw : w.1.Fit ∧ w.2.Fit) (hb : b.Fit) {d : V3 α} {e : V3 β} (k : d.Rel R e) :
    R (Surf.lathed a o v w b d).1 (Surf.lathed a o v w b e).1 ∧ R (Surf.lathed a o v w b d).2.1 (Surf.lathed a o v w b e).2.1 ∧
      R (Surf.lathed a o v w b d).2.2.1 (Surf.lathed a o v w b e).2.2.1 ∧
      R (Surf.lathed a o v w b d).2.2.2.1 (Surf.lathed a o v w b e).2.2.2.1 ∧
      R (Surf.lathed a o v w b d).2.2.2.2 (Surf.lathed a o v w b e).2.2.2.2 := by
  obtain ⟨o1, o2⟩ := ho; obtain ⟨v1, v2⟩ := hv; obtain ⟨w1, w2⟩ := hw
  have aa := fit_dot ha ha
  have hh := h.mul (h.of (fit_inv aa)) (h.dot (h.of3 ha) k)
  have r2 := h.sub (h.dot k k) (h.mul (h.of aa) (h.mul hh hh))
  have kf : (1 / (v.1 * w.2 - v.2 * w.1)).Fit := by surd_fit
  have up := h.sub hh (h.of o2)
  have xr := h.of (show (1 / (v.1 * w.2 - v.2 * w.1) * w.2).Fit by surd_fit)
  have x0 := h.sub (h.of (show (-(1 / (v.1 * w.2 - v.2 * w.1) * o.1 * w.2)).Fit by surd_fit))
    (h.mul (h.of (show (1 / (v.1 * w.2 - v.2 * w.1) * w.1).Fit by surd_fit)) up)
  have yr := h.of (show (-(1 / (v.1 * w.2 - v.2 * w.1) * v.2)).Fit by surd_fit)
  have y0 := h.add (h.mul (h.of (show (1 / (v.1 * w.2 - v.2 * w.1) * v.1).Fit by surd_fit)) up)
    (h.of (show (1 / (v.1 * w.2 - v.2 * w.1) * v.2 * o.1).Fit by surd_fit))
  have q := h.add x0 (h.of hb)
  have two := h.of (Surd.fit_ofRat 2)
  exact ⟨h.sub (h.sub (h.mul two (h.mul yr y0)) (h.mul (h.mul (h.mul xr xr) xr) r2)) (h.mul xr (h.add (h.mul (h.mul two x0) q) (h.mul q q))),
    h.sub (h.sub (h.add (h.mul (h.mul yr yr) r2) (h.mul y0 y0)) (h.mul (h.mul (h.mul xr xr) r2) (h.add x0 (h.mul two q)))) (h.mul (h.mul x0 q) q),
    r2, xr, x0⟩

theorem Alike.twice (h : Alike R) {c : P3} {r s : Surd} (hc : c.Fit) (hr : r.Fit) (hs : s.Fit) {p : V3 α} {q : V3 β}
    (k : p.Rel R q) : R (Surf.twice c r s p) (Surf.twice c r s q) :=
  h.add (h.dot (h.sub3 k (h.of3 hc)) (h.sub3 k (h.of3 hc)))
    (h.of (Surd.sub_fit (Surd.mul_fit hr hr).1 (Surd.mul_fit hs hs).1).1)

/-- Two lists of five numbers, with each corresponding pair related by `R`. -/
def Five (R : α → β → Prop) (a : α × α × α × α × α) (b : β × β × β × β × β) : Prop :=
  R a.1 b.1 ∧ R a.2.1 b.2.1 ∧ R a.2.2.1 b.2.2.1 ∧ R a.2.2.2.1 b.2.2.2.1 ∧ R a.2.2.2.2 b.2.2.2.2

theorem Alike.parallel (h : Alike R) {a b : α} {a' b' : β} (ha : R a a') (hb : R b b') {k : Surd} (hk : k.Fit) {e : α} {e' : β} (he : R e e') :
    Five R (Surf.parallel a b k e) (Surf.parallel a' b' k e') := by
  have n : ∀ q : ℕ, [q.AtLeastTwo] → (OfNat.ofNat q : Surd).Fit := fun q _ => Surd.fit_ofRat _
  have one : (1 : Surd).Fit := Surd.fit_ofRat 1
  have two := (Surd.mul_fit (n 2) hk).1
  have kb := h.mul (h.of hk) hb
  have c2 := h.sub (h.add (h.add ha kb) (h.of (Surd.sub_fit two one).1)) he
  have c1 := h.add (h.sub (h.mul kb (h.of (Surd.sub_fit one two).1)) (h.mul (h.of hk) ha))
    (h.mul (h.sub (h.of hk) he) (h.of (Surd.sub_fit one hk).1))
  have c0 := h.mul kb (h.of (Surd.mul_fit hk (Surd.sub_fit hk one).1).1)
  exact ⟨h.sub (h.sub (h.sub (h.add (h.mul (h.mul c2 c2) (h.mul c1 c1)) (h.mul (h.of (n 4)) (h.mul c1 (h.mul c1 c1))))
    (h.mul (h.of (n 4)) (h.mul (h.mul c2 (h.mul c2 c2)) c0))) (h.mul (h.of (n 18)) (h.mul (h.mul c2 c1) c0)))
    (h.mul (h.of (n 27)) (h.mul c0 c0)), h.sub (h.add ha hb) (h.of one), c2, c1, c0⟩

theorem Alike.husked (h : Alike R) {u v w : P3} {long : Bool} {s : Surd} (hu : u.Fit) (hv : v.Fit) (hw : w.Fit) (hs : s.Fit)
    {d : V3 α} {e : V3 β} (k : d.Rel R e) : Five R (Surf.husked u v w long s d) (Surf.husked u v w long s e) := by
  have x := h.mul (h.of (fit_inv (fit_dot hu hu))) (h.dot (h.of3 hu) k)
  have y := h.mul (h.of (fit_inv (fit_dot hv hv))) (h.dot (h.of3 hv) k)
  have z := h.mul (h.of (fit_inv (fit_dot hw hw))) (h.dot (h.of3 hw) k)
  have r := h.add (h.mul x x) (h.mul y y)
  cases long
  · exact h.parallel r (h.mul z z) (Surd.div_spec (fit_dot hw hw) (fit_dot hu hu)).1 (h.of (Surd.mul_fit hs hs).1)
  · exact h.parallel (h.mul z z) r (Surd.div_spec (fit_dot hu hu) (fit_dot hw hw)).1 (h.of (Surd.mul_fit hs hs).1)

/-- Numbers `x + y √m` are related when their parts are. -/
theorem Alike.twin (h : Alike R) {m : α} {n : β} (k : R m n) :
    @Alike (Surf.Twin α) (Surf.Twin β) (Surf.Twin.arith m) (Surf.Twin.arith n) fun a b => R a.x b.x ∧ R a.y b.y :=
  @Alike.mk _ _ (Surf.Twin.arith m) (Surf.Twin.arith n) _ (fun a b => ⟨h.add a.1 b.1, h.add a.2 b.2⟩) (fun a b => ⟨h.sub a.1 b.1, h.sub a.2 b.2⟩)
    (fun a b => ⟨h.add (h.mul a.1 b.1) (h.mul k (h.mul a.2 b.2)), h.add (h.mul a.1 b.2) (h.mul a.2 b.1)⟩)
    (fun f => ⟨h.of f, h.of (Surd.fit_ofRat 0)⟩)

theorem Alike.beaded (h : Alike R) {u w a : P3} (hu : u.Fit) (hw : w.Fit) (ha : a.Fit) {d : V3 α} {e : V3 β} (k : d.Rel R e) :
    let s := Surf.beaded u w a d
    let t := Surf.beaded u w a e
    Five R s.1 t.1 ∧ R s.2.1 t.2.1 ∧ R s.2.2.1 t.2.2.1 ∧ R s.2.2.2.1 t.2.2.2.1 ∧ R s.2.2.2.2 t.2.2.2.2 := by
  have g : ∀ {u : P3}, u.Fit → R (Arith.of (1 / u.dot u) * (V3.of u).dot d) (Arith.of (1 / u.dot u) * (V3.of u).dot e) :=
    fun hu => h.mul (h.of (fit_inv (fit_dot hu hu))) (h.dot (h.of3 hu) k)
  have one : (1 : Surd).Fit := Surd.fit_ofRat 1
  have z : (0 : Surd).Fit := Surd.fit_ofRat 0
  have two : (2 : Surd).Fit := Surd.fit_ofRat 2
  have t := g ha
  have m := h.sub (h.of one) (h.mul t t)
  have q := (Surd.div_spec (fit_dot hw hw) (fit_dot hu hu)).1
  have s2 := (Surd.div_spec (fit_dot ha ha) (fit_dot hu hu)).1
  have x := h.mul (g hu) (g hu)
  have y := h.mul (g hw) (g hw)
  have v := (@Alike.parallel _ _ (Surf.Twin.arith _) (Surf.Twin.arith _) _ (h.twin m) ⟨_, Arith.of 0⟩ ⟨_, Arith.of 0⟩ ⟨_, Arith.of 0⟩ ⟨_, Arith.of 0⟩
    ⟨x, h.of z⟩ ⟨y, h.of z⟩ _ q _ _
    (⟨h.mul (h.of s2) (h.add (h.of one) m), h.of (Surd.mul_fit two s2).1⟩ :
      R (Surf.Twin.x ⟨_, _⟩) (Surf.Twin.x ⟨_, _⟩) ∧ R (Surf.Twin.y ⟨_, _⟩) (Surf.Twin.y ⟨_, _⟩))).1
  exact ⟨h.parallel x y q (h.of s2), h.sub (h.mul v.1 v.1) (h.mul m (h.mul v.2 v.2)), v.1, m, t⟩

theorem Alike.eaved (h : Alike R) {u w a : P3} (hu : u.Fit) (hw : w.Fit) (ha : a.Fit) {d : V3 α} {e : V3 β} (k : d.Rel R e) :
    Five R (Surf.eaved u w a d).1 (Surf.eaved u w a e).1 ∧ R (Surf.eaved u w a d).2 (Surf.eaved u w a e).2 := by
  have g : ∀ {u : P3}, u.Fit → R (Arith.of (1 / u.dot u) * (V3.of u).dot d) (Arith.of (1 / u.dot u) * (V3.of u).dot e) :=
    fun hu => h.mul (h.of (fit_inv (fit_dot hu hu))) (h.dot (h.of3 hu) k)
  have z := g ha
  exact ⟨h.parallel (h.mul (g hu) (g hu)) (h.mul (g hw) (g hw)) (Surd.div_spec (fit_dot hw hw) (fit_dot hu hu)).1 (h.mul z z), z⟩

theorem Alike.plated (h : Alike R) {u w : P3} {s : Surd} (hu : u.Fit) (hw : w.Fit) (hs : s.Fit) {d : V3 α} {e : V3 β} (k : d.Rel R e) :
    Five R (Surf.plated u w s d).1 (Surf.plated u w s e).1 ∧ R (Surf.plated u w s d).2 (Surf.plated u w s e).2 := by
  have n := fit_cross hu hw
  have x := h.mul (h.of (fit_inv (fit_dot hu hu))) (h.dot (h.of3 hu) k)
  have y := h.mul (h.of (fit_inv (fit_dot hw hw))) (h.dot (h.of3 hw) k)
  have z := h.dot (h.of3 n) k
  have g := h.sub (h.of (Surd.mul_fit hs hs).1) (h.mul (h.of (fit_inv (Surd.mul_fit (fit_dot n n) (fit_dot hu hu)).1)) (h.mul z z))
  exact ⟨h.parallel (h.mul x x) (h.mul y y) (Surd.div_spec (fit_dot hw hw) (fit_dot hu hu)).1 g, g⟩

/-- A surface's polynomial is the same, whatever arithmetic it is computed in. -/
theorem Alike.poly (h : Alike R) {s : Surf} (hs : s.Fit) {p : V3 α} {q : V3 β} (k : p.Rel R q) : R (s.poly p) (s.poly q) := by
  have one : (1 : Surd).Fit := Surd.fit_ofRat 1
  have four : (4 : Surd).Fit := Surd.fit_ofRat 4
  cases s with
  | plane n d => exact h.sub (h.dot (h.of3 hs.1) k) (h.of hs.2)
  | sphere c r2 => have w := h.sub3 k (h.of3 hs.1); exact h.sub (h.dot w w) (h.of hs.2)
  | cyl c a r2 =>
    have w := h.sub3 k (h.of3 hs.1); have e := h.dot (h.of3 hs.2.1) w
    exact h.sub (h.sub (h.dot w w) (h.mul (h.of (fit_inv (fit_dot hs.2.1 hs.2.1))) (h.mul e e))) (h.of hs.2.2)
  | cone c a k2 =>
    have w := h.sub3 k (h.of3 hs.1); have e := h.dot (h.of3 hs.2.1) w
    exact h.sub (h.dot w w) (h.mul (h.of (Surd.div_spec (Surd.add_fit one hs.2.2).1 (fit_dot hs.2.1 hs.2.1)).1) (h.mul e e))
  | torus c a r s =>
    have w := h.sub3 k (h.of3 hs.1); have e := h.dot (h.of3 hs.2.1) w; have w2 := h.dot w w
    have rr := Surd.mul_fit hs.2.2.1 hs.2.2.1
    have t := h.add w2 (h.of (Surd.sub_fit rr.1 (Surd.mul_fit hs.2.2.2 hs.2.2.2).1).1)
    exact h.sub (h.mul t t) (h.mul (h.of (Surd.mul_fit (Surd.mul_fit four hs.2.2.1).1 hs.2.2.1).1)
      (h.sub w2 (h.mul (h.of (fit_inv (fit_dot hs.2.1 hs.2.1))) (h.mul e e))))
  | quad c a p q s =>
    have w := h.sub3 k (h.of3 hs.1); have aa := fit_dot hs.2.1 hs.2.1
    have e := h.mul (h.of (fit_inv aa)) (h.dot (h.of3 hs.2.1) w)
    exact h.sub (h.sub (h.sub (h.dot w w) (h.mul (h.of (Surd.add_fit aa hs.2.2.2.2).1) (h.mul e e)))
      (h.mul (h.of hs.2.2.2.1) e)) (h.of hs.2.2.1)
  | tube c u w =>
    have v := h.sub3 k (h.of3 hs.1); have a := fit_cross hs.2.1 hs.2.2
    have m := fit_cross hs.2.2 a; have n := fit_cross a hs.2.1
    have x := h.mul (h.of (fit_inv (fit_dot hs.2.1 m))) (h.dot (h.of3 m) v)
    have y := h.mul (h.of (fit_inv (fit_dot hs.2.2 n))) (h.dot (h.of3 n) v)
    exact h.sub (h.add (h.mul x x) (h.mul y y)) (h.of one)
  | trough c u w =>
    have v := h.sub3 k (h.of3 hs.1); have a := fit_cross hs.2.1 hs.2.2
    have m := fit_cross hs.2.2 a; have n := fit_cross a hs.2.1
    have x := h.mul (h.of (fit_inv (fit_dot hs.2.1 m))) (h.dot (h.of3 m) v)
    have y := h.mul (h.of (fit_inv (fit_dot hs.2.2 n))) (h.dot (h.of3 n) v)
    exact h.sub (h.mul x x) y
  | wall c v w b =>
    have t := h.flat hs.2.1 hs.2.2.1 (h.sub3 k (h.of3 hs.1))
    have x := h.add t.1 (h.of hs.2.2.2)
    exact h.sub (h.mul t.2 t.2) (h.mul t.1 (h.mul x x))
  | horn c u w m =>
    have t := h.shares hs.2.1 hs.2.2.1 hs.2.2.2 (h.sub3 k (h.of3 hs.1))
    exact h.sub (h.add (h.mul t.1 t.1) (h.mul t.2.1 t.2.1)) (h.mul t.2.2 t.2.2)
  | egg c u v w =>
    have d := h.sub3 k (h.of3 hs.1)
    have x := h.mul (h.of (fit_inv (fit_dot hs.2.1 hs.2.1))) (h.dot (h.of3 hs.2.1) d)
    have y := h.mul (h.of (fit_inv (fit_dot hs.2.2.1 hs.2.2.1))) (h.dot (h.of3 hs.2.2.1) d)
    have z := h.mul (h.of (fit_inv (fit_dot hs.2.2.2 hs.2.2.2))) (h.dot (h.of3 hs.2.2.2) d)
    exact h.sub (h.add (h.add (h.mul x x) (h.mul y y)) (h.mul z z)) (h.of one)
  | spun c a q =>
    have t := h.turning hs.2.1 hs.2.2 (h.sub3 k (h.of3 hs.1))
    exact h.sub (h.mul t.2.1 t.2.1) (h.mul (h.mul t.1 t.1) t.2.2)
  | lathe c a o v w b =>
    have t := h.lathed hs.2.1 hs.2.2.1 hs.2.2.2.1 hs.2.2.2.2.1 hs.2.2.2.2.2 (h.sub3 k (h.of3 hs.1))
    exact h.sub (h.mul t.2.1 t.2.1) (h.mul (h.mul t.1 t.1) t.2.2.1)
  | bead c u w a _ => exact (h.beaded hs.2.1 hs.2.2.1 hs.2.2.2 (h.sub3 k (h.of3 hs.1))).2.1
  | eave c u w a => exact (h.eaved hs.2.1 hs.2.2.1 hs.2.2.2 (h.sub3 k (h.of3 hs.1))).1.1
  | plate c u w s =>
    have t := h.plated hs.2.1 hs.2.2.1 hs.2.2.2 (h.sub3 k (h.of3 hs.1))
    exact h.mul t.1.1 t.2
  | husk c u v w long s => exact (h.husked hs.2.1 hs.2.2.1 hs.2.2.2.1 hs.2.2.2.2 (h.sub3 k (h.of3 hs.1))).1
  | saddle c u v w =>
    have t := h.shares hs.2.1 hs.2.2.1 hs.2.2.2 (h.sub3 k (h.of3 hs.1))
    exact h.sub t.2.2 (h.mul t.1 t.2.1)

/-- `Is x y` states that `x` is a fit exact number and `y` is the real number it denotes. -/
def Is (x : Surd) (y : ℝ) : Prop := x.Fit ∧ x.val = y

theorem is_alike : Alike Is where
  add h k := ⟨(Surd.add_fit h.1 k.1).1, by rw [Surd.val_add, h.2, k.2]⟩
  sub h k := ⟨(Surd.sub_fit h.1 k.1).1, by rw [Surd.val_sub, h.2, k.2]⟩
  mul h k := ⟨(Surd.mul_fit h.1 k.1).1, by rw [Surd.val_mul h.1.real k.1.real, h.2, k.2]⟩
  of h := ⟨h, rfl⟩

theorem holds_alike : Alike Iv.Holds where
  add := Iv.holds_add
  sub := Iv.holds_sub
  mul := Iv.holds_mul
  of h := Iv.ofSurd_spec _ h.real

/-- The real point that an exact point denotes. -/
noncomputable def V3.real (p : P3) : V3 ℝ := ⟨p.x.val, p.y.val, p.z.val⟩

theorem is_real {p : P3} (h : p.Fit) : p.Rel Is p.real := ⟨⟨h.1, rfl⟩, ⟨h.2.1, rfl⟩, ⟨h.2.2, rfl⟩⟩

/-! ### Sides -/

/-- The side of a surface that a point lies on, which is -1 inside, 1 outside and 0 on it. This is `Surf.side` over
the reals. -/
noncomputable def Surf.sideAt (s : Surf) (p : V3 ℝ) : SignType :=
  let v := SignType.sign (s.poly p)
  match s with
  | .cone c a _ => if (V3.of a).dot (p - V3.of c) < 0 then 1 else v
  | .torus c _ R r =>
    let k := Surf.twice c R r p
    if R.val < 0 then (if k < 0 then -v else if k = 0 ∧ v = 0 then 0 else 1) else if k < 0 then -1 else v
  | .wall c x y _ => if (Surf.flat x y (p - V3.of c)).1 < 0 then 1 else v
  | .spun c a q => let t := Surf.turning a q (p - V3.of c); Surf.spunSide (SignType.sign t.1) (SignType.sign t.2.1) v
  | .lathe c a o g w b =>
    let t := Surf.lathed a o g w b (p - V3.of c)
    if Surf.spunSide (SignType.sign t.2.2.2.1) (SignType.sign t.2.2.2.2) (SignType.sign (t.2.2.2.2 * t.2.2.2.2 - t.2.2.2.1 * t.2.2.2.1 * t.2.2.1)) < 0
    then 1 else Surf.spunSide (SignType.sign t.1) (SignType.sign t.2.1) v
  | .bead c u w a outer =>
    let t := Surf.beaded u w a (p - V3.of c)
    Surf.beadSide outer (SignType.sign t.1.2.1) (Surf.huskSide false (SignType.sign t.1.1) 1 (SignType.sign t.1.2.2.1)
      (SignType.sign t.1.2.2.2.1) (SignType.sign t.1.2.2.2.2)) (SignType.sign t.2.1) (SignType.sign t.2.2.1) (SignType.sign t.2.2.2.1)
      (SignType.sign t.2.2.2.2)
  | .eave c u w a =>
    let t := Surf.eaved u w a (p - V3.of c)
    Surf.eaveSide (SignType.sign t.1.1) (SignType.sign t.1.2.1) (SignType.sign t.1.2.2.1) (SignType.sign t.1.2.2.2.1)
      (SignType.sign t.1.2.2.2.2) (SignType.sign t.2)
  | .plate c u w s =>
    let t := Surf.plated u w s (p - V3.of c)
    Surf.plateSide (SignType.sign t.1.1) (SignType.sign t.1.2.1) (SignType.sign t.1.2.2.1) (SignType.sign t.1.2.2.2.1)
      (SignType.sign t.1.2.2.2.2) (SignType.sign t.2)
  | .husk c u v w long s =>
    let t := Surf.husked u v w long s (p - V3.of c)
    Surf.huskSide (decide (s.val < 0)) (SignType.sign t.1) (SignType.sign t.2.1) (SignType.sign t.2.2.1) (SignType.sign t.2.2.2.1)
      (SignType.sign t.2.2.2.2)
  | _ => v

theorem sign_lt {x : Surd} (h : x.Fit) : x.sign < 0 ↔ x.val < 0 := by
  have z : ∀ s : SignType, (s : ℤ) < 0 ↔ s = -1 := by decide
  rw [Surd.sign_spec h, z, sign_eq_neg_one_iff]

theorem huskSide_int : ∀ (i : Bool) (v o c2 c1 c0 : SignType),
    Surf.huskSide i (v : ℤ) (o : ℤ) (c2 : ℤ) (c1 : ℤ) (c0 : ℤ) = ((Surf.huskSide i v o c2 c1 c0 : SignType) : ℤ) := by decide

theorem spunSide_int : ∀ (p q v : SignType), Surf.spunSide (p : ℤ) (q : ℤ) (v : ℤ) = ((Surf.spunSide p q v : SignType) : ℤ) := by decide

theorem beadSide_int : ∀ (outer : Bool) (o f n x m t : SignType),
    Surf.beadSide outer (o : ℤ) (f : ℤ) (n : ℤ) (x : ℤ) (m : ℤ) (t : ℤ) = ((Surf.beadSide outer o f n x m t : SignType) : ℤ) := by
  decide +kernel

theorem eaveSide_int : ∀ (v o c2 c1 c0 z : SignType),
    Surf.eaveSide (v : ℤ) (o : ℤ) (c2 : ℤ) (c1 : ℤ) (c0 : ℤ) (z : ℤ) = ((Surf.eaveSide v o c2 c1 c0 z : SignType) : ℤ) := by decide

theorem plateSide_int : ∀ (v o c2 c1 c0 e : SignType),
    Surf.plateSide (v : ℤ) (o : ℤ) (c2 : ℤ) (c1 : ℤ) (c0 : ℤ) (e : ℤ) = ((Surf.plateSide v o c2 c1 c0 e : SignType) : ℤ) := by decide

theorem spunSide_spec {p q r2 : ℝ} (h : 0 ≤ r2) :
    Surf.spunSide (SignType.sign p) (SignType.sign q) (SignType.sign (q * q - p * p * r2)) = SignType.sign (p * √r2 + q) := by
  obtain ⟨r, r0, rfl⟩ : ∃ r, 0 ≤ r ∧ r2 = r * r := ⟨√r2, Real.sqrt_nonneg _, (Real.mul_self_sqrt h).symm⟩
  rw [Real.sqrt_mul_self r0, show q * q - p * p * (r * r) = (q - p * r) * (q + p * r) by ring, add_comm (p * r)]
  rcases lt_trichotomy p 0 with p0 | rfl | p0
  · have m : p * r ≤ 0 := mul_nonpos_of_nonpos_of_nonneg p0.le r0
    rcases lt_trichotomy q 0 with q0 | rfl | q0
    · rw [sign_neg p0, sign_neg q0, sign_neg (by linarith : q + p * r < 0)]
      generalize SignType.sign ((q - p * r) * (q + p * r)) = s; cases s <;> rfl
    · rcases m.lt_or_eq with m | m
      · rw [sign_neg p0, sign_neg (by linarith : 0 + p * r < 0), sign_neg (by nlinarith : (0 - p * r) * (0 + p * r) < 0)]; rfl
      · rw [m, sign_neg p0]; simp [Surf.spunSide]
    · have d : 0 < q - p * r := by linarith
      rw [sign_mul, sign_pos d, one_mul, sign_neg p0, sign_pos q0]
      generalize SignType.sign (q + p * r) = s; cases s <;> rfl
  · simp only [zero_mul, sub_zero, add_zero, sign_zero]
    rcases lt_trichotomy q 0 with q0 | rfl | q0
    · rw [sign_neg q0, sign_pos (mul_pos_of_neg_of_neg q0 q0)]; rfl
    · simp [Surf.spunSide]
    · rw [sign_pos q0, sign_pos (mul_pos q0 q0)]; rfl
  · have m : 0 ≤ p * r := mul_nonneg p0.le r0
    rcases lt_trichotomy q 0 with q0 | rfl | q0
    · have d : q - p * r < 0 := by linarith
      rw [sign_mul, sign_neg d, sign_pos p0, sign_neg q0]
      generalize SignType.sign (q + p * r) = s; cases s <;> rfl
    · rcases m.lt_or_eq with m | m
      · rw [sign_pos p0, sign_pos (by linarith : 0 < 0 + p * r), sign_neg (by nlinarith : (0 - p * r) * (0 + p * r) < 0)]; rfl
      · rw [← m, sign_pos p0]; simp [Surf.spunSide]
    · rw [sign_pos p0, sign_pos q0, sign_pos (by linarith : 0 < q + p * r)]
      generalize SignType.sign ((q - p * r) * (q + p * r)) = s; cases s <;> rfl

/-- The distance of a point `d` from the line along `a`, and its position along that line in units of `a`'s length. -/
noncomputable def V3.aside (a : P3) (d : V3 ℝ) : ℝ × ℝ :=
  let h := (1 / a.dot a).val * a.real.dot d
  (√(d.dot d - (a.dot a).val * (h * h)), h)

/-- A squared distance from an axis is nonnegative. -/
theorem aside_sq {a : P3} (ha : a.Fit) (d : V3 ℝ) :
    0 ≤ d.dot d - (a.dot a).val * ((1 / a.dot a).val * a.real.dot d * ((1 / a.dot a).val * a.real.dot d)) := by
  have e : (a.dot a).val = a.real.dot a.real := (is_alike.dot (is_real ha) (is_real ha)).2
  have i : (1 / a.dot a).val = 1 / (a.dot a).val := by
    rw [(Surd.div_spec (x := 1) (Surd.fit_ofRat 1) (fit_dot ha ha)).2, Surd.val_one]
  rw [i, e]
  have sq : ∀ x : V3 ℝ, 0 ≤ x.dot x := fun x => by
    change 0 ≤ x.x * x.x + x.y * x.y + x.z * x.z; nlinarith [mul_self_nonneg x.x, mul_self_nonneg x.y, mul_self_nonneg x.z]
  rcases (sq a.real).eq_or_lt with z | z
  · rw [← z]; simpa using sq d
  · have l : a.real.dot d * a.real.dot d ≤ a.real.dot a.real * d.dot d := by
      change (_ + _ + _) * (_ + _ + _) ≤ (_ + _ + _) * (_ + _ + _)
      nlinarith [mul_self_nonneg (a.real.x * d.y - a.real.y * d.x), mul_self_nonneg (a.real.y * d.z - a.real.z * d.y),
        mul_self_nonneg (a.real.z * d.x - a.real.x * d.z)]
    rw [sub_nonneg, show a.real.dot a.real * (1 / a.real.dot a.real * a.real.dot d * (1 / a.real.dot a.real * a.real.dot d)) =
      a.real.dot d * a.real.dot d / a.real.dot a.real by field_simp, div_le_iff₀ z]
    linarith

/-- A revolved conic contains exactly what the conic contains, in terms of the actual distance from the axis. This
holds even though the kernel takes no square root. -/
theorem spun_spec {c a : P3} (ha : a.Fit) (q : Conic) (p : V3 ℝ) :
    (Surf.spun c a q).sideAt p =
      let (ρ, h) := V3.aside a (p - c.real)
      SignType.sign (q.xx.val * (ρ * ρ) + q.xy.val * (ρ * h) + q.yy.val * (h * h) + q.x.val * ρ + q.y.val * h + q.o.val) := by
  have n : 0 ≤ (Surf.turning a q (p - V3.of c : V3 ℝ)).2.2 := aside_sq ha _
  refine (spunSide_spec n).trans (congrArg SignType.sign ?_)
  have key : ∀ r2 ρ h : ℝ, ρ * ρ = r2 → (q.xy.val * h + q.x.val) * ρ + (q.xx.val * r2 + q.yy.val * (h * h) + q.y.val * h + q.o.val) =
      q.xx.val * (ρ * ρ) + q.xy.val * (ρ * h) + q.yy.val * (h * h) + q.x.val * ρ + q.y.val * h + q.o.val := fun _ _ _ e => by rw [e]; ring
  exact key _ _ _ (Real.mul_self_sqrt n)

/-- A wall's polynomial in terms of a point's coordinates along its two directions. -/
theorem wall_poly (c v w : P3) (b : Surd) (p : V3 ℝ) : (Surf.wall c v w b).poly p =
    (Surf.flat v w (p - V3.of c) : ℝ × ℝ).2 * (Surf.flat v w (p - V3.of c) : ℝ × ℝ).2 - (Surf.flat v w (p - V3.of c) : ℝ × ℝ).1 *
      (((Surf.flat v w (p - V3.of c) : ℝ × ℝ).1 + b.val) * ((Surf.flat v w (p - V3.of c) : ℝ × ℝ).1 + b.val)) := rfl

/-- What lies on a wall drawn along a cubic is exactly what the cubic passes through. The points behind it where its
polynomial is also zero are excluded. -/
theorem wall_spec (c v w : P3) (b : Surd) (p : V3 ℝ) :
    (Surf.wall c v w b).sideAt p = 0 ↔ ∃ t : ℝ, Surf.flat v w (p - V3.of c) = (t ^ 2, t ^ 3 + b.val * t) := by
  simp only [Surf.sideAt, wall_poly]
  generalize (Surf.flat v w (p - V3.of c) : ℝ × ℝ) = q
  obtain ⟨x, y⟩ := q
  dsimp only
  split_ifs with n
  · refine ⟨fun h => absurd h (by decide), fun ⟨t, h⟩ => ?_⟩
    have := congrArg Prod.fst h
    dsimp only at this
    nlinarith [sq_nonneg t]
  · rw [sign_eq_zero_iff]
    have r := Real.sq_sqrt (not_lt.1 n)
    constructor
    · intro h
      have f : (y - √x * (x + b.val)) * (y + √x * (x + b.val)) = 0 := by linear_combination h - (x + b.val) ^ 2 * r
      rcases mul_eq_zero.1 f with f | f
      · exact ⟨√x, Prod.ext r.symm (by dsimp only; linear_combination f - √x * r)⟩
      · exact ⟨-√x, Prod.ext (by dsimp only; linear_combination -r) (by dsimp only; linear_combination f + √x * r)⟩
    · rintro ⟨t, h⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      ring

/-- The side that the kernel computes is the side the point lies on. -/
theorem side_spec {s : Surf} (hs : s.Fit) {p : P3} (hp : p.Fit) : s.side p = (s.sideAt p.real : ℤ) := by
  have k := is_real hp
  have v := is_alike.poly hs k
  have e : (s.poly p).sign = (SignType.sign (s.poly p.real) : ℤ) := by rw [Surd.sign_spec v.1, v.2]
  cases s with
  | cone c a k2 =>
    have h := is_alike.dot (is_alike.of3 (R := Is) hs.2.1) (is_alike.sub3 k (is_alike.of3 hs.1))
    have l : (a.dot (p - c)).sign < 0 ↔ (V3.of a).dot (p.real - V3.of c) < 0 := (sign_lt h.1).trans (by rw [h.2])
    simp only [Surf.side, Surf.sideAt, l]
    split_ifs
    · rfl
    · exact e
  | torus c a R r =>
    have t := is_alike.twice hs.1 hs.2.2.1 hs.2.2.2 k
    have l : (Surf.twice c R r p).sign < 0 ↔ Surf.twice c R r p.real < 0 := (sign_lt t.1).trans (by rw [t.2])
    have z : (Surf.twice c R r p).sign = 0 ↔ Surf.twice c R r p.real = 0 := (Surd.sign_eq_zero t.1).trans (by rw [t.2])
    have y : ((Surf.torus c a R r).poly p).sign = 0 ↔ SignType.sign ((Surf.torus c a R r).poly p.real) = 0 := by
      rw [Surd.sign_eq_zero v.1, v.2, sign_eq_zero_iff]
    simp only [Surf.side, Surf.sideAt, sign_lt hs.2.2.1, l, z, y, Bool.and_eq_true, decide_eq_true_iff]
    rw [e]
    generalize SignType.sign ((Surf.torus c a R r).poly p.real) = w
    split_ifs <;> first | rfl | (cases w <;> rfl)
  | wall c x y b =>
    have h := (is_alike.flat (R := Is) hs.2.1 hs.2.2.1 (is_alike.sub3 k (is_alike.of3 hs.1))).1
    have l : (Surf.flat x y (p - V3.of c) : Surd × Surd).1.sign < 0 ↔ (Surf.flat x y (p.real - V3.of c) : ℝ × ℝ).1 < 0 :=
      (sign_lt h.1).trans (by rw [h.2])
    change (if (Surf.flat x y (p - V3.of c) : Surd × Surd).1.sign < 0 then 1 else _) = _
    simp only [Surf.sideAt, l]
    split_ifs
    · rfl
    · exact e
  | spun c a q =>
    have t := is_alike.turning hs.2.1 hs.2.2 (is_alike.sub3 k (is_alike.of3 hs.1))
    have g : ∀ {x : Surd} {y : ℝ}, Is x y → x.sign = (SignType.sign y : ℤ) := fun i => by rw [Surd.sign_spec i.1, i.2]
    change Surf.spunSide (Surf.turning a q (p - V3.of c)).1.sign (Surf.turning a q (p - V3.of c)).2.1.sign ((Surf.spun c a q).poly p).sign = _
    rw [g t.1, g t.2.1, e, spunSide_int]
    rfl
  | lathe c a o x₁ x₂ b =>
    have t := is_alike.lathed hs.2.1 hs.2.2.1 hs.2.2.2.1 hs.2.2.2.2.1 hs.2.2.2.2.2 (is_alike.sub3 k (is_alike.of3 hs.1))
    have g : ∀ {x : Surd} {y : ℝ}, Is x y → x.sign = (SignType.sign y : ℤ) := fun i => by rw [Surd.sign_spec i.1, i.2]
    have x := is_alike.sub (is_alike.mul t.2.2.2.2 t.2.2.2.2) (is_alike.mul (is_alike.mul t.2.2.2.1 t.2.2.2.1) t.2.2.1)
    have key : ∀ s₁ s₂ : SignType, (if (s₁ : ℤ) < 0 then (1 : ℤ) else (s₂ : ℤ)) = ((if s₁ < 0 then 1 else s₂ : SignType) : ℤ) := by decide
    change (let t := Surf.lathed a o x₁ x₂ b (p - V3.of c)
      if Surf.spunSide t.2.2.2.1.sign t.2.2.2.2.sign (t.2.2.2.2 * t.2.2.2.2 - t.2.2.2.1 * t.2.2.2.1 * t.2.2.1).sign < (0 : Int) then 1
      else Surf.spunSide t.1.sign t.2.1.sign ((Surf.lathe c a o x₁ x₂ b).poly p).sign) = _
    dsimp only
    rw [g t.2.2.2.1, g t.2.2.2.2, g x, g t.1, g t.2.1, e, spunSide_int, spunSide_int, key]
    rfl
  | bead m x₁ x₂ a outer =>
    have f := is_alike.beaded (u := x₁) (w := x₂) hs.2.1 hs.2.2.1 hs.2.2.2 (is_alike.sub3 k (is_alike.of3 hs.1))
    have g : ∀ {x : Surd} {y : ℝ}, Is x y → x.sign = (SignType.sign y : ℤ) := fun i => by rw [Surd.sign_spec i.1, i.2]
    change (let t := Surf.beaded x₁ x₂ a (p - V3.of m)
      Surf.beadSide outer t.1.2.1.sign (Surf.huskSide false t.1.1.sign ((1 : SignType) : ℤ) t.1.2.2.1.sign t.1.2.2.2.1.sign t.1.2.2.2.2.sign)
        t.2.1.sign t.2.2.1.sign t.2.2.2.1.sign t.2.2.2.2.sign) = _
    dsimp only at f ⊢
    rw [g f.1.1, g f.1.2.1, g f.1.2.2.1, g f.1.2.2.2.1, g f.1.2.2.2.2, g f.2.1, g f.2.2.1, g f.2.2.2.1, g f.2.2.2.2, huskSide_int, beadSide_int]
    rfl
  | eave m x₁ x₂ a =>
    have f := is_alike.eaved (u := x₁) (w := x₂) hs.2.1 hs.2.2.1 hs.2.2.2 (is_alike.sub3 k (is_alike.of3 hs.1))
    have g : ∀ {x : Surd} {y : ℝ}, Is x y → x.sign = (SignType.sign y : ℤ) := fun i => by rw [Surd.sign_spec i.1, i.2]
    change (let t := Surf.eaved x₁ x₂ a (p - V3.of m)
      Surf.eaveSide t.1.1.sign t.1.2.1.sign t.1.2.2.1.sign t.1.2.2.2.1.sign t.1.2.2.2.2.sign t.2.sign) = _
    dsimp only
    rw [g f.1.1, g f.1.2.1, g f.1.2.2.1, g f.1.2.2.2.1, g f.1.2.2.2.2, g f.2, eaveSide_int]
    rfl
  | plate m x₁ x₂ r =>
    have f := is_alike.plated (u := x₁) (w := x₂) hs.2.1 hs.2.2.1 hs.2.2.2 (is_alike.sub3 k (is_alike.of3 hs.1))
    have g : ∀ {x : Surd} {y : ℝ}, Is x y → x.sign = (SignType.sign y : ℤ) := fun i => by rw [Surd.sign_spec i.1, i.2]
    change (let t := Surf.plated x₁ x₂ r (p - V3.of m)
      Surf.plateSide t.1.1.sign t.1.2.1.sign t.1.2.2.1.sign t.1.2.2.2.1.sign t.1.2.2.2.2.sign t.2.sign) = _
    dsimp only
    rw [g f.1.1, g f.1.2.1, g f.1.2.2.1, g f.1.2.2.2.1, g f.1.2.2.2.2, g f.2, plateSide_int]
    rfl
  | husk m x₁ x₂ x₃ long r =>
    have f := is_alike.husked (u := x₁) (v := x₂) (w := x₃) (long := long) hs.2.1 hs.2.2.1 hs.2.2.2.1 hs.2.2.2.2 (is_alike.sub3 k (is_alike.of3 hs.1))
    have g : ∀ {x : Surd} {y : ℝ}, Is x y → x.sign = (SignType.sign y : ℤ) := fun i => by rw [Surd.sign_spec i.1, i.2]
    change (let t := Surf.husked x₁ x₂ x₃ long r (p - V3.of m)
      Surf.huskSide (decide (r.sign < 0)) t.1.sign t.2.1.sign t.2.2.1.sign t.2.2.2.1.sign t.2.2.2.2.sign) = _
    dsimp only
    rw [g f.1, g f.2.1, g f.2.2.1, g f.2.2.2.1, g f.2.2.2.2, huskSide_int, decide_eq_decide.2 (sign_lt hs.2.2.2.2)]
    rfl
  | _ => exact e

/-- What the kernel determines for a whole box holds at each point of it. -/
theorem sideIv_spec {s : Surf} (hs : s.Fit) {b : V3 Iv} {p : V3 ℝ} (k : b.Rel Iv.Holds p) {w : Bool}
    (h : s.sideIv b = some w) : s.sideAt p = if w then -1 else 1 := by
  have v := holds_alike.poly hs k
  have neg : (s.poly b).hi < 0 → SignType.sign (s.poly p) = -1 := fun l =>
    sign_neg (v.2.trans_lt (by exact_mod_cast l))
  have pos : 0 < (s.poly b).lo → SignType.sign (s.poly p) = 1 := fun l =>
    sign_pos (lt_of_lt_of_le (by exact_mod_cast l) v.1)
  cases s with
  | cone c a k2 =>
    have e := holds_alike.dot (holds_alike.of3 (R := Iv.Holds) hs.2.1) (holds_alike.sub3 k (holds_alike.of3 hs.1))
    simp only [Surf.sideIv, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_iff] at h
    simp only [Surf.sideAt]
    split_ifs at h with c1 c2
    · obtain rfl := Option.some.inj h
      rcases c1 with c1 | c1
      · rw [ite_eq_left (e.2.trans_lt (by exact_mod_cast c1))]; rfl
      · rw [pos c1]; simp
    · obtain rfl := Option.some.inj h
      rw [ite_eq_right (not_lt.2 (le_trans (by exact_mod_cast c2.2.le) e.1)), neg c2.1]; rfl
  | torus c a R r =>
    have e := holds_alike.twice hs.1 hs.2.2.1 hs.2.2.2 k
    have en : (Surf.twice c R r b).hi < 0 → Surf.twice c R r p < 0 := fun l => e.2.trans_lt (by exact_mod_cast l)
    have ep : 0 < (Surf.twice c R r b).lo → 0 < Surf.twice c R r p := fun l => lt_of_lt_of_le (by exact_mod_cast l) e.1
    have z : ∀ s : SignType, (s : ℤ) > 0 ↔ s = 1 := by decide
    have rp : R.sign > 0 ↔ 0 < R.val := by rw [Surd.sign_spec hs.2.2.1, z, sign_eq_one_iff]
    simp only [Surf.sideIv, rp, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_iff] at h
    have sq : R.val = 0 → (Surf.torus c a R r).poly p = Surf.twice c R r p * Surf.twice c R r p := by
      intro o
      have f : (4 * R * R).val = 0 := by
        have four : (4 : Surd).Fit := Surd.fit_ofRat 4
        rw [Surd.val_mul (Surd.mul_fit four hs.2.2.1).1.real hs.2.2.1.real, o, mul_zero]
      change _ - (4 * R * R).val * _ = _
      rw [f, zero_mul, sub_zero]; rfl
    simp only [Surf.sideAt]
    split_ifs at h with c0 c1 c2 c1 c2 <;> obtain rfl := Option.some.inj h
    · rw [ite_eq_right (not_lt.2 c0.le)]
      rcases c1 with c1 | c1
      · rw [ite_eq_left (en c1)]; rfl
      · rw [neg c1]; simp
    · rw [ite_eq_right (not_lt.2 c0.le), ite_eq_right (not_lt.2 (ep c2.2).le), pos c2.1]; rfl
    · rw [ite_eq_right Bool.false_ne_true]
      rcases c1 with c1 | c1
      · have k0 := ep c1
        rw [ite_eq_right (not_lt.2 k0.le), ite_eq_right (show ¬(Surf.twice c R r p = 0 ∧ SignType.sign ((Surf.torus c a R r).poly p) = 0) from fun h => k0.ne' h.1)]
        split_ifs with a1
        · rfl
        · exact absurd ‹_› (not_lt.2 k0.le)
        · rw [sq (le_antisymm (not_lt.1 c0) (not_lt.1 a1)), sign_pos (mul_pos k0 k0)]
      · have m := neg c1
        split_ifs with a1 a2 a3 a4
        · rw [m]; rfl
        · rw [m] at a3; exact absurd a3.2 (by decide)
        · rfl
        · rw [sq (le_antisymm (not_lt.1 c0) (not_lt.1 a1)), sign_eq_neg_one_iff] at m
          exact absurd m (not_lt.2 (mul_self_nonneg _))
        · rw [sq (le_antisymm (not_lt.1 c0) (not_lt.1 a1)), sign_eq_neg_one_iff] at m
          exact absurd m (not_lt.2 (mul_self_nonneg _))
    · rw [ite_eq_left (en c2.1), ite_eq_left (en c2.1), pos c2.2]; simp
  | wall c x y w =>
    have e := (holds_alike.flat (R := Iv.Holds) hs.2.1 hs.2.2.1 (holds_alike.sub3 k (holds_alike.of3 hs.1))).1
    simp only [Surf.sideIv, Bool.or_eq_true, decide_eq_true_iff] at h
    simp only [Surf.sideAt]
    split_ifs at h with c1 c2
    · obtain rfl := Option.some.inj h
      rcases c1 with c1 | c1
      · rw [ite_eq_left (e.2.trans_lt (by exact_mod_cast c1))]; rfl
      · rw [pos c1]; simp
    · obtain rfl := Option.some.inj h
      -- Where it is negative, its `x` is not.
      have n := neg c2
      rw [ite_eq_right (fun l => ?_), n]; · rfl
      have z := sign_eq_neg_one_iff.1 n
      rw [wall_poly] at z
      nlinarith [mul_self_nonneg (Surf.flat x y (p - V3.of c) : ℝ × ℝ).2,
        mul_nonneg (neg_nonneg.2 l.le) (mul_self_nonneg ((Surf.flat x y (p - V3.of c) : ℝ × ℝ).1 + w.val))]
  | spun c a q =>
    have t := holds_alike.turning hs.2.1 hs.2.2 (holds_alike.sub3 k (holds_alike.of3 hs.1))
    have lo : ∀ {x : Iv} {y : ℝ}, Iv.Holds x y → 0 < x.lo → SignType.sign y = 1 := fun i l => sign_pos (lt_of_lt_of_le (by exact_mod_cast l) i.1)
    have hi : ∀ {x : Iv} {y : ℝ}, Iv.Holds x y → x.hi < 0 → SignType.sign y = -1 := fun i l => sign_neg (i.2.trans_lt (by exact_mod_cast l))
    have in_ : ∀ x y v : SignType, x = -1 ∧ (v = -1 ∨ y = -1) ∨ v = 1 ∧ y = -1 → Surf.spunSide x y v = -1 := by decide
    have out : ∀ x y v : SignType, x = 1 ∧ (v = -1 ∨ y = 1) ∨ v = 1 ∧ y = 1 → Surf.spunSide x y v = 1 := by decide
    simp only [Surf.sideIv, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_iff] at h
    change Surf.spunSide _ _ _ = _
    split_ifs at h with c0 c1 <;> obtain rfl := Option.some.inj h
    · exact in_ _ _ _ (c0.imp (And.imp (hi t.1) (Or.imp neg (hi t.2.1))) (And.imp pos (hi t.2.1)))
    · exact out _ _ _ (c1.imp (And.imp (lo t.1) (Or.imp neg (lo t.2.1))) (And.imp pos (lo t.2.1)))
  | lathe c a o x₁ x₂ b =>
    have t := holds_alike.lathed hs.2.1 hs.2.2.1 hs.2.2.2.1 hs.2.2.2.2.1 hs.2.2.2.2.2 (holds_alike.sub3 k (holds_alike.of3 hs.1))
    have x := holds_alike.sub (holds_alike.mul t.2.2.2.2 t.2.2.2.2) (holds_alike.mul (holds_alike.mul t.2.2.2.1 t.2.2.2.1) t.2.2.1)
    have lo : ∀ {x : Iv} {y : ℝ}, Iv.Holds x y → 0 < x.lo → SignType.sign y = 1 := fun i l => sign_pos (lt_of_lt_of_le (by exact_mod_cast l) i.1)
    have hi : ∀ {x : Iv} {y : ℝ}, Iv.Holds x y → x.hi < 0 → SignType.sign y = -1 := fun i l => sign_neg (i.2.trans_lt (by exact_mod_cast l))
    have in_ : ∀ x y v : SignType, x = -1 ∧ (v = -1 ∨ y = -1) ∨ v = 1 ∧ y = -1 → Surf.spunSide x y v = -1 := by decide
    have out : ∀ x y v : SignType, x = 1 ∧ (v = -1 ∨ y = 1) ∨ v = 1 ∧ y = 1 → Surf.spunSide x y v = 1 := by decide
    simp only [Surf.sideIv, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_iff] at h
    simp only [Surf.sideAt]
    split_ifs at h with c0 c1 <;> obtain rfl := Option.some.inj h
    · change _ = (1 : SignType)
      rcases c0 with c0 | c0
      · rw [ite_eq_left (by rw [in_ _ _ _ (c0.imp (And.imp (hi t.2.2.2.1) (Or.imp (hi x) (hi t.2.2.2.2))) (And.imp (lo x) (hi t.2.2.2.2)))]; decide)]
      · rw [out _ _ _ (c0.imp (And.imp (lo t.1) (Or.imp neg (lo t.2.1))) (And.imp pos (lo t.2.1)))]
        exact ite_self _
    · change _ = (-1 : SignType)
      rw [ite_eq_right (by rw [out _ _ _ (c1.1.imp (And.imp (lo t.2.2.2.1) (Or.imp (hi x) (lo t.2.2.2.2))) (And.imp (lo x) (lo t.2.2.2.2)))]; decide)]
      exact in_ _ _ _ (c1.2.imp (And.imp (hi t.1) (Or.imp neg (hi t.2.1))) (And.imp pos (hi t.2.1)))
  | bead m x₁ x₂ a outer =>
    have f := holds_alike.beaded (u := x₁) (w := x₂) hs.2.1 hs.2.2.1 hs.2.2.2 (holds_alike.sub3 k (holds_alike.of3 hs.1))
    have lo : ∀ {x : Iv} {y : ℝ}, Iv.Holds x y → 0 < x.lo → SignType.sign y = 1 := fun i l => sign_pos (lt_of_lt_of_le (by exact_mod_cast l) i.1)
    have hi : ∀ {x : Iv} {y : ℝ}, Iv.Holds x y → x.hi < 0 → SignType.sign y = -1 := fun i l => sign_neg (i.2.trans_lt (by exact_mod_cast l))
    have past : ∀ c2 c1 c0 : SignType, c2 = 1 ∨ c1 = 1 → Surf.huskSide false 1 1 c2 c1 c0 = 1 := by decide
    have near : ∀ v c2 c1 c0 : SignType, v = -1 ∨ c2 = -1 ∧ c1 = -1 → Surf.huskSide false v 1 c2 c1 c0 = -1 := by decide
    have out : ∀ outer (o f n x m t : SignType), m = -1 ∨ o = (if outer then -1 else 1) → Surf.beadSide outer o f n x m t = 1 := by decide +kernel
    have in_ : ∀ outer (o f n x t : SignType), o = (if outer then 1 else -1) → f = 1 ∨ f = -1 ∧ (n = -1 ∨ n = 1 ∧ x = 1) →
        Surf.beadSide outer o f n x 1 t = -1 := by decide +kernel
    have out' : ∀ outer (o t : SignType), o = (if outer then 1 else -1) → Surf.beadSide outer o (-1) 1 (-1) 1 t = 1 := by decide
    change (let t := Surf.beaded x₁ x₂ a (b - V3.of m)
      if decide (t.2.2.2.1.hi < 0) || (if outer then decide (t.1.2.1.hi < 0) else decide (t.1.2.1.lo > 0)) then some false
      else if decide (t.2.2.2.1.lo > 0) && (if outer then decide (t.1.2.1.lo > 0) else decide (t.1.2.1.hi < 0)) then
        if decide (t.1.1.lo > 0) && (decide (t.1.2.2.1.lo > 0) || decide (t.1.2.2.2.1.lo > 0)) then some true
        else if decide (t.1.1.hi < 0) || (decide (t.1.2.2.1.hi < 0) && decide (t.1.2.2.2.1.hi < 0)) then
          if t.2.1.hi < 0 then some true else if t.2.1.lo > 0 then (if t.2.2.1.lo > 0 then some true else if t.2.2.1.hi < 0 then some false else none) else none
        else none
      else none) = some w at h
    dsimp only at f h
    change Surf.beadSide _ _ _ _ _ _ _ = _
    cases outer <;> simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_iff, Bool.false_eq_true, if_true, if_false] at h <;>
      split_ifs at h with c0 c1 c2 c3 c4 c5 c6 c7 <;> obtain rfl := Option.some.inj h
    · exact out _ _ _ _ _ _ _ (c0.imp (hi f.2.2.2.1) (lo f.1.2.1))
    · rw [lo f.2.2.2.1 c1.1]; exact in_ _ _ _ _ _ _ (hi f.1.2.1 c1.2) (.inl (by rw [lo f.1.1 c2.1]; exact past _ _ _ (c2.2.imp (lo f.1.2.2.1) (lo f.1.2.2.2.1))))
    · rw [lo f.2.2.2.1 c1.1]; exact in_ _ _ _ _ _ _ (hi f.1.2.1 c1.2) (.inr ⟨near _ _ _ _ (c3.imp (hi f.1.1) (And.imp (hi f.1.2.2.1) (hi f.1.2.2.2.1))), .inl (hi f.2.1 c4)⟩)
    · rw [lo f.2.2.2.1 c1.1]; exact in_ _ _ _ _ _ _ (hi f.1.2.1 c1.2) (.inr ⟨near _ _ _ _ (c3.imp (hi f.1.1) (And.imp (hi f.1.2.2.1) (hi f.1.2.2.2.1))), .inr ⟨lo f.2.1 c5, lo f.2.2.1 c6⟩⟩)
    · rw [lo f.2.2.2.1 c1.1, near _ _ _ _ (c3.imp (hi f.1.1) (And.imp (hi f.1.2.2.1) (hi f.1.2.2.2.1))), lo f.2.1 c5, hi f.2.2.1 c7]; exact out' _ _ _ (hi f.1.2.1 c1.2)
    · exact out _ _ _ _ _ _ _ (c0.imp (hi f.2.2.2.1) (hi f.1.2.1))
    · rw [lo f.2.2.2.1 c1.1]; exact in_ _ _ _ _ _ _ (lo f.1.2.1 c1.2) (.inl (by rw [lo f.1.1 c2.1]; exact past _ _ _ (c2.2.imp (lo f.1.2.2.1) (lo f.1.2.2.2.1))))
    · rw [lo f.2.2.2.1 c1.1]; exact in_ _ _ _ _ _ _ (lo f.1.2.1 c1.2) (.inr ⟨near _ _ _ _ (c3.imp (hi f.1.1) (And.imp (hi f.1.2.2.1) (hi f.1.2.2.2.1))), .inl (hi f.2.1 c4)⟩)
    · rw [lo f.2.2.2.1 c1.1]; exact in_ _ _ _ _ _ _ (lo f.1.2.1 c1.2) (.inr ⟨near _ _ _ _ (c3.imp (hi f.1.1) (And.imp (hi f.1.2.2.1) (hi f.1.2.2.2.1))), .inr ⟨lo f.2.1 c5, lo f.2.2.1 c6⟩⟩)
    · rw [lo f.2.2.2.1 c1.1, near _ _ _ _ (c3.imp (hi f.1.1) (And.imp (hi f.1.2.2.1) (hi f.1.2.2.2.1))), lo f.2.1 c5, hi f.2.2.1 c7]; exact out' _ _ _ (lo f.1.2.1 c1.2)
  | eave m x₁ x₂ a =>
    have f := holds_alike.eaved (u := x₁) (w := x₂) hs.2.1 hs.2.2.1 hs.2.2.2 (holds_alike.sub3 k (holds_alike.of3 hs.1))
    have lo : ∀ {x : Iv} {y : ℝ}, Iv.Holds x y → 0 < x.lo → SignType.sign y = 1 := fun i l => sign_pos (lt_of_lt_of_le (by exact_mod_cast l) i.1)
    have hi : ∀ {x : Iv} {y : ℝ}, Iv.Holds x y → x.hi < 0 → SignType.sign y = -1 := fun i l => sign_neg (i.2.trans_lt (by exact_mod_cast l))
    have up_out : ∀ v o c2 c1 c0 : SignType, o = 1 ∨ v = -1 ∨ c2 = -1 ∧ c1 = -1 → Surf.eaveSide v o c2 c1 c0 1 = 1 := by decide
    have up_in : ∀ c2 c1 c0 : SignType, c2 = 1 ∨ c1 = 1 → Surf.eaveSide 1 (-1) c2 c1 c0 1 = -1 := by decide
    have down_in : ∀ v o c2 c1 c0 : SignType, o = -1 ∨ v = -1 ∨ c2 = -1 ∧ c1 = -1 → Surf.eaveSide v o c2 c1 c0 (-1) = -1 := by decide
    have down_out : ∀ c2 c1 c0 : SignType, c2 = 1 ∨ c1 = 1 → Surf.eaveSide 1 1 c2 c1 c0 (-1) = 1 := by decide
    change (let t := Surf.eaved x₁ x₂ a (b - V3.of m)
      let far := decide (t.1.1.lo > 0) && (decide (t.1.2.2.1.lo > 0) || decide (t.1.2.2.2.1.lo > 0))
      let near := decide (t.1.1.hi < 0) || (decide (t.1.2.2.1.hi < 0) && decide (t.1.2.2.2.1.hi < 0))
      if t.2.lo > 0 then if decide (t.1.2.1.lo > 0) || near then some false else if decide (t.1.2.1.hi < 0) && far then some true else none
      else if t.2.hi < 0 then if decide (t.1.2.1.hi < 0) || near then some true else if decide (t.1.2.1.lo > 0) && far then some false else none
      else none) = some w at h
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_iff] at h
    change Surf.eaveSide _ _ _ _ _ _ = _
    split_ifs at h with c0 c1 c2 c1 c2 c3 <;> obtain rfl := Option.some.inj h
    · rw [lo f.2 c0]; exact up_out _ _ _ _ _ (c1.imp (lo f.1.2.1) (Or.imp (hi f.1.1) (And.imp (hi f.1.2.2.1) (hi f.1.2.2.2.1))))
    · rw [lo f.2 c0, lo f.1.1 c2.2.1, hi f.1.2.1 c2.1]; exact up_in _ _ _ (c2.2.2.imp (lo f.1.2.2.1) (lo f.1.2.2.2.1))
    · rw [hi f.2 c1]; exact down_in _ _ _ _ _ (c2.imp (hi f.1.2.1) (Or.imp (hi f.1.1) (And.imp (hi f.1.2.2.1) (hi f.1.2.2.2.1))))
    · rw [hi f.2 c1, lo f.1.1 c3.2.1, lo f.1.2.1 c3.1]; exact down_out _ _ _ (c3.2.2.imp (lo f.1.2.2.1) (lo f.1.2.2.2.1))
  | plate m x₁ x₂ r =>
    have f := holds_alike.plated (u := x₁) (w := x₂) hs.2.1 hs.2.2.1 hs.2.2.2 (holds_alike.sub3 k (holds_alike.of3 hs.1))
    have lo : ∀ {x : Iv} {y : ℝ}, Iv.Holds x y → 0 < x.lo → SignType.sign y = 1 := fun i l => sign_pos (lt_of_lt_of_le (by exact_mod_cast l) i.1)
    have hi : ∀ {x : Iv} {y : ℝ}, Iv.Holds x y → x.hi < 0 → SignType.sign y = -1 := fun i l => sign_neg (i.2.trans_lt (by exact_mod_cast l))
    have flat : ∀ v c2 c1 c0 e : SignType, (e = 1 → Surf.plateSide v (-1) c2 c1 c0 e = -1) ∧ (e = -1 → Surf.plateSide v (-1) c2 c1 c0 e = 1) := by
      decide
    have near : ∀ v c2 c1 c0 e : SignType, v = -1 ∨ c2 = -1 ∧ c1 = -1 → Surf.plateSide v 1 c2 c1 c0 e = -1 := by decide
    have far : ∀ c2 c1 c0 e : SignType, c2 = 1 ∨ c1 = 1 → Surf.plateSide 1 1 c2 c1 c0 e = 1 := by decide
    change (let t := Surf.plated x₁ x₂ r (b - V3.of m)
      if t.1.2.1.hi < 0 then if t.2.lo > 0 then some true else if t.2.hi < 0 then some false else none
      else if t.1.2.1.lo > 0 then
        if decide (t.1.1.hi < 0) || (decide (t.1.2.2.1.hi < 0) && decide (t.1.2.2.2.1.hi < 0)) then some true
        else if decide (t.1.1.lo > 0) && (decide (t.1.2.2.1.lo > 0) || decide (t.1.2.2.2.1.lo > 0)) then some false else none
      else none) = some w at h
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_iff] at h
    change Surf.plateSide _ _ _ _ _ _ = _
    split_ifs at h with c0 c1 c2 c1 c2 c3 <;> obtain rfl := Option.some.inj h
    · rw [hi f.1.2.1 c0]; exact (flat _ _ _ _ _).1 (lo f.2 c1)
    · rw [hi f.1.2.1 c0]; exact (flat _ _ _ _ _).2 (hi f.2 c2)
    · rw [lo f.1.2.1 c1]; exact near _ _ _ _ _ (c2.imp (hi f.1.1) (And.imp (hi f.1.2.2.1) (hi f.1.2.2.2.1)))
    · rw [lo f.1.2.1 c1, lo f.1.1 c3.1]; exact far _ _ _ _ (c3.2.imp (lo f.1.2.2.1) (lo f.1.2.2.2.1))
  | husk m x₁ x₂ x₃ long r =>
    have f := holds_alike.husked (u := x₁) (v := x₂) (w := x₃) (long := long) hs.2.1 hs.2.2.1 hs.2.2.2.1 hs.2.2.2.2 (holds_alike.sub3 k (holds_alike.of3 hs.1))
    have lo : ∀ {x : Iv} {y : ℝ}, Iv.Holds x y → 0 < x.lo → SignType.sign y = 1 := fun i l => sign_pos (lt_of_lt_of_le (by exact_mod_cast l) i.1)
    have hi : ∀ {x : Iv} {y : ℝ}, Iv.Holds x y → x.hi < 0 → SignType.sign y = -1 := fun i l => sign_neg (i.2.trans_lt (by exact_mod_cast l))
    have far : ∀ o c2 c1 c0 : SignType, c2 = 1 ∨ c1 = 1 → (o = 1 → Surf.huskSide false 1 o c2 c1 c0 = 1) ∧
        (o = -1 → Surf.huskSide true 1 o c2 c1 c0 = -1) := by decide
    have out : ∀ v o c2 c1 c0 : SignType, (o = 1 → Surf.huskSide true v o c2 c1 c0 = 1) ∧ (o = -1 → Surf.huskSide false v o c2 c1 c0 = -1) := by decide
    have by_ : ∀ v o c2 c1 c0 : SignType, v = -1 ∨ c2 = -1 ∧ c1 = -1 →
        Surf.huskSide true v o c2 c1 c0 = 1 ∧ Surf.huskSide false v o c2 c1 c0 = -1 := by decide
    have sg : r.sign < 0 ↔ r.val < 0 := sign_lt hs.2.2.2.2
    change (let t := Surf.husked x₁ x₂ x₃ long r (b - V3.of m)
      let far := decide (t.1.lo > 0) && (decide (t.2.2.1.lo > 0) || decide (t.2.2.2.1.lo > 0))
      let near := decide (t.1.hi < 0) || (decide (t.2.2.1.hi < 0) && decide (t.2.2.2.1.hi < 0))
      if r.sign < 0 then if decide (t.2.1.lo > 0) || near then some false else if decide (t.2.1.hi < 0) && far then some true else none
      else if decide (t.2.1.hi < 0) || near then some true else if decide (t.2.1.lo > 0) && far then some false else none) = some w at h
    simp only [sg, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_iff] at h
    change Surf.huskSide (decide (r.val < 0)) _ _ _ _ _ = _
    have nearer := fun x => by_ (SignType.sign (Surf.husked x₁ x₂ x₃ long r (p - V3.of m)).1) (SignType.sign (Surf.husked x₁ x₂ x₃ long r (p - V3.of m)).2.1)
      (SignType.sign (Surf.husked x₁ x₂ x₃ long r (p - V3.of m)).2.2.1) (SignType.sign (Surf.husked x₁ x₂ x₃ long r (p - V3.of m)).2.2.2.1)
      (SignType.sign (Surf.husked x₁ x₂ x₃ long r (p - V3.of m)).2.2.2.2) (Or.imp (hi f.1) (And.imp (hi f.2.2.1) (hi f.2.2.2.1)) x)
    split_ifs at h with c0 c1 c2 c1 c2 <;> obtain rfl := Option.some.inj h
    · rw [decide_eq_true c0]
      rcases c1 with c1 | c1
      · exact (out _ _ _ _ _).1 (lo f.2.1 c1)
      · exact (nearer c1).1
    · rw [decide_eq_true c0, lo f.1 c2.2.1]
      exact (far _ _ _ _ (c2.2.2.imp (lo f.2.2.1) (lo f.2.2.2.1))).2 (hi f.2.1 c2.1)
    · rw [decide_eq_false c0]
      rcases c1 with c1 | c1
      · exact (out _ _ _ _ _).2 (hi f.2.1 c1)
      · exact (nearer c1).2
    · rw [decide_eq_false c0, lo f.1 c2.2.1]
      exact (far _ _ _ _ (c2.2.2.imp (lo f.2.2.1) (lo f.2.2.2.1))).1 (lo f.2.1 c2.1)
  | _ =>
    simp only [Surf.sideIv] at h
    split_ifs at h with c1 c2 <;> obtain rfl := Option.some.inj h
    · exact neg c1
    · exact pos c2

end LeanKernel
