import LeanKernel.Bezier
import Proofs.Alone
import Proofs.Series
import Proofs.Thin

/-!
# Bézier pieces near a surface

This file proves that a rational Bézier piece lies near a surface when `Patch.holds` returns `true` on account of the
gradient of the surface's polynomial. Every point of the piece then has a zero of that polynomial within the distance
asked for.

The coefficients of the polynomial along the piece bound it by `m d / |e|`, where `m` is a lower bound of its rate of
increase along the direction `e` over a box that reaches `d` beyond the piece. So it changes sign, or is zero, on the
segment of length `2 d` along `e` about the point.

## Main definitions

* `LeanKernel.Bez.ev`: the value of a polynomial given by its coefficients.
* `LeanKernel.Patch.points`: the points of a piece.

## Main statements

* `LeanKernel.Patch.small_spec`: bounds of the coefficients bound the polynomial of the surface over the piece.
* `LeanKernel.Patch.holds_spec`: what `Patch.holds` shows of every point of a piece.
* `LeanKernel.Patch.exists_zero_of_holds`: every point of a piece for which `Patch.holds` is `true` has a zero of the
  surface's polynomial within the distance `d`.

## Tags

Bézier, distance, interval arithmetic, intermediate value theorem, STEP
-/

namespace LeanKernel
open List

/-! ### Polynomials by their coefficients -/

namespace Bez

/-- `ev s t l` is `Σ aᵢ sⁿ⁻ⁱ tⁱ` for the list `a₀, …, aₙ`. -/
def ev (s t : ℝ) : List ℝ → ℝ
  | [] => 0
  | a :: l => a * s ^ l.length + t * ev s t l

variable {α β : Type} [Add α] [Mul α] [Add β] [Mul β] {s t : ℝ}

/-- `Graded P φ` states that `φ` takes sums within one of the grades `P k`, and products across them, to sums and products. -/
structure Graded (P : ℕ → α → Prop) (φ : α → ℝ) : Prop where
  add : ∀ {k a b}, P k a → P k b → P k (a + b) ∧ φ (a + b) = φ a + φ b
  mul : ∀ {i j a b}, P i a → P j b → P (i + j) (a * b) ∧ φ (a * b) = φ a * φ b

theorem graded_real : Graded (fun _ (_ : ℝ) => True) id := ⟨fun _ _ => ⟨trivial, rfl⟩, fun _ _ => ⟨trivial, rfl⟩⟩

variable {P : ℕ → α → Prop} {φ : α → ℝ}

omit [Mul α] in
theorem plus_nil (l : List α) : plus l [] = l := by cases l <;> rfl

theorem plus_spec (h : Graded P φ) {k : ℕ} : ∀ {l m : List α}, l.length ≤ m.length → (∀ a ∈ l, P k a) → (∀ a ∈ m, P k a) →
    (plus l m).length = m.length ∧ (∀ a ∈ plus l m, P k a) ∧
      ev s t ((plus l m).map φ) = s ^ (m.length - l.length) * ev s t (l.map φ) + ev s t (m.map φ)
  | [], m, _, _, hm => by simpa [plus, ev] using hm
  | a :: l, b :: m, hl, ha, hb => by
    have hl : l.length ≤ m.length := by simpa using hl
    obtain ⟨n, p, e⟩ := plus_spec h hl (fun x k => ha x (mem_cons_of_mem _ k)) (fun x k => hb x (mem_cons_of_mem _ k))
    obtain ⟨p', e'⟩ := h.add (ha a mem_cons_self) (hb b mem_cons_self)
    refine ⟨by simp [plus, n], fun x hx => ?_, ?_⟩
    · rcases mem_cons.1 hx with rfl | hx
      exacts [p', p x hx]
    · have : s ^ m.length = s ^ (m.length - l.length) * s ^ l.length := by rw [← pow_add]; congr 1; omega
      simp only [plus, map_cons, ev, length_map, n, e, e', length_cons, Nat.add_sub_add_right, this]; ring

theorem ev_smul (h : Graded P φ) {i j : ℕ} {a : α} (ha : P i a) : ∀ {m : List α}, (∀ b ∈ m, P j b) →
    (∀ b ∈ m.map (a * ·), P (i + j) b) ∧ ev s t ((m.map (a * ·)).map φ) = φ a * ev s t (m.map φ)
  | [], _ => by simp [ev]
  | b :: m, hb => by
    obtain ⟨p, e⟩ := ev_smul h ha (fun x k => hb x (mem_cons_of_mem _ k))
    obtain ⟨p', e'⟩ := h.mul ha (hb b mem_cons_self)
    refine ⟨fun x hx => ?_, ?_⟩
    · rcases mem_cons.1 hx with rfl | hx
      exacts [p', p x hx]
    · simp only [map_cons, ev, length_map, e, e']; ring

theorem times_spec (h : Graded P φ) {i j : ℕ} : ∀ {l m : List α}, l ≠ [] → m ≠ [] → (∀ a ∈ l, P i a) → (∀ b ∈ m, P j b) →
    (times l m).length + 1 = l.length + m.length ∧ (∀ a ∈ times l m, P (i + j) a) ∧
      ev s t ((times l m).map φ) = ev s t (l.map φ) * ev s t (m.map φ)
  | [], _, k, _, _, _ => absurd rfl k
  | [a], m, _, _, ha, hb => by
    obtain ⟨p, e⟩ := ev_smul (s := s) (t := t) h (ha a mem_cons_self) hb
    exact ⟨by simp [times]; omega, p, by simpa [times, ev] using e⟩
  | a :: b :: l, [], _, k, _, _ => absurd rfl k
  | a :: b :: l, c :: m, _, _, ha, hb => by
    obtain ⟨n, p, e⟩ := times_spec h (l := b :: l) (m := c :: m) (by simp) (by simp)
      (fun x k => ha x (mem_cons_of_mem _ k)) hb
    obtain ⟨p', e'⟩ := ev_smul (s := s) (t := t) h (ha a mem_cons_self) hb
    simp only [length_cons] at n
    obtain ⟨n2, p2, e2⟩ := plus_spec (s := s) (t := t) h (l := m.map (a * ·)) (m := times (b :: l) (c :: m)) (by simp; omega)
      (fun x k => p' x (mem_cons_of_mem _ k)) p
    rw [show times (a :: b :: l) (c :: m) = (a * c) :: plus (m.map (a * ·)) (times (b :: l) (c :: m)) from rfl]
    refine ⟨by simp [n2]; omega, fun x hx => ?_, ?_⟩
    · rcases mem_cons.1 hx with rfl | hx
      exacts [p' _ mem_cons_self, p2 x hx]
    · have len : (times (b :: l) (c :: m)).length = l.length + 1 + m.length := by omega
      have k : l.length + 1 + m.length - m.length = l.length + 1 := by omega
      simp only [map_cons, ev, length_map] at e' e e2 ⊢
      rw [e2, e]
      simp only [length_cons, length_map, n2, len, k, pow_add, pow_one] at e' ⊢
      linear_combination s ^ l.length * s * e'

/-- `Sized n P k b` states that `b` has `k n + 1` coefficients, all of the grade `k`. -/
def Sized (n : ℕ) (P : ℕ → α → Prop) (k : ℕ) (b : Bez α) : Prop := b.c.length = k * n + 1 ∧ ∀ a ∈ b.c, P k a

theorem Graded.bez (h : Graded P φ) (n : ℕ) : Graded (Sized n P) fun b : Bez α => ev s t (b.c.map φ) where
  add {k a b} ha hb := by
    obtain ⟨l, p, e⟩ := plus_spec (s := s) (t := t) h (ha.1.trans hb.1.symm).le ha.2 hb.2
    refine ⟨⟨l.trans hb.1, p⟩, e.trans ?_⟩
    rw [ha.1, hb.1, Nat.sub_self, pow_zero, one_mul]
  mul {i j a b} ha hb := by
    have na : a.c ≠ [] := ne_nil_of_length_pos (by rw [ha.1]; omega)
    have nb : b.c ≠ [] := ne_nil_of_length_pos (by rw [hb.1]; omega)
    obtain ⟨l, p, e⟩ := times_spec (s := s) (t := t) h na nb ha.2 hb.2
    refine ⟨⟨?_, p⟩, e⟩
    change (times a.c b.c).length = _
    rw [add_mul]; have := ha.1; have := hb.1; omega

/-! ### Enclosures of coefficients -/

variable {R : α → β → Prop}

omit [Mul α] [Mul β] in
theorem plus_rel (add : ∀ {a b c d}, R a b → R c d → R (a + c) (b + d)) : ∀ {l m : List α} {l' m' : List β},
    Forall₂ R l l' → Forall₂ R m m' → Forall₂ R (plus l m) (plus l' m')
  | [], _, _, _, .nil, h => by simpa [plus] using h
  | _ :: _, [], _, _, .cons a h, .nil => .cons a h
  | _ :: _, _ :: _, _, _, .cons a h, .cons b k => .cons (add a b) (plus_rel add h k)

omit [Add α] [Add β] in
theorem smul_rel (mul : ∀ {a b c d}, R a b → R c d → R (a * c) (b * d)) {a : α} {b : β} (h : R a b) : ∀ {m : List α} {m' : List β},
    Forall₂ R m m' → Forall₂ R (m.map (a * ·)) (m'.map (b * ·))
  | _, _, .nil => .nil
  | _, _, .cons x k => .cons (mul h x) (smul_rel mul h k)

theorem times_rel (add : ∀ {a b c d}, R a b → R c d → R (a + c) (b + d)) (mul : ∀ {a b c d}, R a b → R c d → R (a * c) (b * d)) :
    ∀ {l m : List α} {l' m' : List β}, Forall₂ R l l' → Forall₂ R m m' → Forall₂ R (times l m) (times l' m')
  | [], _, _, _, .nil, _ => .nil
  | [_], _, _, _, .cons a .nil, k => smul_rel mul a k
  | _ :: _ :: _, _, _, _, .cons _ (.cons _ _), .nil => .nil
  | _ :: _ :: _, _, _, _, .cons a (.cons b h), .cons c k =>
    .cons (mul a c) (plus_rel add (smul_rel mul a k) (times_rel add mul (.cons b h) (.cons c k)))

/-- `Tells R a b` states that the coefficients of `a` are related by `R` to those of `b`. -/
def Tells (R : α → β → Prop) (a : Bez α) (b : Bez β) : Prop := Forall₂ R a.c b.c

omit [Mul α] [Mul β] in
theorem Tells.add (add : ∀ {a b c d}, R a b → R c d → R (a + c) (b + d)) {a c : Bez α} {b d : Bez β} (h : Tells R a b)
    (k : Tells R c d) : Tells R (a + c) (b + d) := plus_rel add h k
theorem Tells.mul (add : ∀ {a b c d}, R a b → R c d → R (a + c) (b + d)) (mul : ∀ {a b c d}, R a b → R c d → R (a * c) (b * d))
    {a c : Bez α} {b d : Bez β} (h : Tells R a b) (k : Tells R c d) : Tells R (a * c) (b * d) := times_rel add mul h k

/-! ### Comparing values -/

theorem ev_neg : ∀ l : List ℝ, ev s t (l.map (-·)) = -ev s t l
  | [] => by simp [ev]
  | a :: l => by simp only [map_cons, ev, length_map, ev_neg l]; ring

theorem ev_map_le {γ : Type} (hs : 0 ≤ s) (ht : 0 ≤ t) {c d : ℝ} {f g : γ → ℝ} : ∀ {l : List γ}, (∀ a ∈ l, c * f a ≤ d * g a) →
    c * ev s t (l.map f) ≤ d * ev s t (l.map g)
  | [], _ => by simp [ev]
  | a :: l, h => by
    have ih := ev_map_le hs ht fun x k => h x (mem_cons_of_mem _ k)
    have k := mul_le_mul_of_nonneg_right (h a mem_cons_self) (pow_nonneg hs l.length)
    have j := mul_le_mul_of_nonneg_left ih ht
    simp only [map_cons, ev, length_map]; nlinarith

theorem abs_ev_le (hs : 0 ≤ s) (ht : 0 ≤ t) {c : ℝ} : ∀ {l m : List ℝ}, Forall₂ (fun x y => |x| ≤ c * y) l m →
    |ev s t l| ≤ c * ev s t m
  | _, _, .nil => by simp [ev]
  | a :: l, b :: m, .cons h k => by
    have ih := abs_le.1 (abs_ev_le hs ht k)
    have h := abs_le.1 h
    have p : 0 ≤ s ^ m.length := pow_nonneg hs _
    simp only [ev, k.length_eq]
    rw [abs_le]; constructor <;> nlinarith [mul_le_mul_of_nonneg_right h.1 p, mul_le_mul_of_nonneg_right h.2 p,
      mul_le_mul_of_nonneg_left ih.1 ht, mul_le_mul_of_nonneg_left ih.2 ht]

theorem ev_pos (hs : 0 ≤ s) (ht : 0 ≤ t) (st : s + t = 1) : ∀ {l : List ℝ}, l ≠ [] → (∀ a ∈ l, 0 < a) → 0 < ev s t l
  | [], h, _ => absurd rfl h
  | [a], _, h => by simpa [ev] using h
  | a :: b :: l, _, h => by
    have ih := ev_pos hs ht st (l := b :: l) (by simp) fun x k => h x (mem_cons_of_mem _ k)
    have ha := h a mem_cons_self
    rw [ev]
    rcases ht.eq_or_lt with rfl | ht
    · have : s = 1 := by linarith
      subst this; simpa using ha
    · have := mul_nonneg ha.le (pow_nonneg hs (b :: l).length)
      have := mul_pos ht ih
      linarith

/-- The binomial coefficients of `n` are `n + 1` positive numbers. -/
theorem binomials_spec (n : ℕ) : (binomials n).length = n + 1 ∧ ∀ a ∈ binomials n, 0 < a := by
  have g : Graded (fun _ (a : ℕ) => 0 < a) (fun a : ℕ => (a : ℝ)) :=
    ⟨fun h k => ⟨Nat.add_pos_left h _, Nat.cast_add _ _⟩, fun h k => ⟨Nat.mul_pos h k, Nat.cast_mul _ _⟩⟩
  induction n with
  | zero => simp [binomials]
  | succ n ih =>
    have e : binomials (n + 1) = times [1, 1] (binomials n) := by simp [binomials, range_succ]
    obtain ⟨l, p, -⟩ := times_spec (s := 0) (t := 0) g (i := 0) (j := 0) (l := [1, 1]) (m := binomials n) (by simp)
      (ne_nil_of_length_pos (by omega)) (by simp) ih.2
    rw [e]; exact ⟨by simp only [length_cons, length_nil] at l; omega, p⟩

end Bez

/-! ### Quotients by powers of the weight -/

-- So that no power of two with it is worked out.
attribute [local irreducible] Fine.bits

/-- `x.Near y` states that the enclosure `x` of a coefficient holds the number `y`. -/
def Fine.Near (x : Fine) (y : ℝ) : Prop := Fix.Holds Fine.bits x y

theorem Fine.near_add {x y : Fine} {a b : ℝ} (h : x.Near a) (k : y.Near b) : (x + y).Near (a + b) := Fix.holds_add h k

private theorem holds_of {n : ℕ} {p q : ℤ} {a b : ℝ} (h : (p : ℝ) ≤ a * 2 ^ n * (b * 2 ^ n))
    (k : a * 2 ^ n * (b * 2 ^ n) ≤ q) : Fix.Holds n ⟨p >>> n, Fix.up q n⟩ (a * b) := by
  have e : a * 2 ^ n * (b * 2 ^ n) = a * b * 2 ^ n * 2 ^ n := by ring
  rw [e] at h k
  have t := Fix.two_pos n
  exact ⟨le_of_mul_le_mul_right ((Fix.shift_le p _).trans h) t, le_of_mul_le_mul_right (k.trans (Fix.le_up q _)) t⟩

/-- The product by the signs of the ends, as `Fine.mul` has it, for any number of bits. -/
private theorem holds_signs {n : ℕ} {x y : Fix} {a b : ℝ} (h : x.Holds n a) (k : y.Holds n b) :
    Fix.Holds n
      (if 0 ≤ x.lo then
        if 0 ≤ y.lo then ⟨(x.lo * y.lo) >>> n, Fix.up (x.hi * y.hi) n⟩
        else if y.hi ≤ 0 then ⟨(x.hi * y.lo) >>> n, Fix.up (x.lo * y.hi) n⟩ else Fix.mul n x y
      else if x.hi ≤ 0 then
        if 0 ≤ y.lo then ⟨(x.lo * y.hi) >>> n, Fix.up (x.hi * y.lo) n⟩
        else if y.hi ≤ 0 then ⟨(x.hi * y.hi) >>> n, Fix.up (x.lo * y.lo) n⟩ else Fix.mul n x y
      else Fix.mul n x y) (a * b) := by
  have m := Fix.holds_mul h k
  obtain ⟨h1, h2⟩ := h
  obtain ⟨k1, k2⟩ := k
  split_ifs with p q r p' q r
  · have p : (0 : ℝ) ≤ x.lo := by exact_mod_cast p
    have q : (0 : ℝ) ≤ y.lo := by exact_mod_cast q
    exact holds_of (by push_cast; nlinarith) (by push_cast; nlinarith)
  · have p : (0 : ℝ) ≤ x.lo := by exact_mod_cast p
    have r : (y.hi : ℝ) ≤ 0 := by exact_mod_cast r
    exact holds_of (by push_cast; nlinarith) (by push_cast; nlinarith)
  · exact m
  · have p : (x.hi : ℝ) ≤ 0 := by exact_mod_cast p'
    have q : (0 : ℝ) ≤ y.lo := by exact_mod_cast q
    exact holds_of (by push_cast; nlinarith) (by push_cast; nlinarith)
  · have p : (x.hi : ℝ) ≤ 0 := by exact_mod_cast p'
    have r : (y.hi : ℝ) ≤ 0 := by exact_mod_cast r
    exact holds_of (by push_cast; nlinarith) (by push_cast; nlinarith)
  · exact m
  · exact m

theorem Fine.near_mul {x y : Fine} {a b : ℝ} (h : x.Near a) (k : y.Near b) : (x * y).Near (a * b) := holds_signs h k
theorem Fine.near_neg {x : Fine} {a : ℝ} (h : x.Near a) : (-x).Near (-a) := by
  change ((-x.hi : ℤ) : ℝ) ≤ _ ∧ _ ≤ ((-x.lo : ℤ) : ℝ)
  push_cast; constructor <;> nlinarith [h.1, h.2]
theorem Fine.near_many {x : Fine} {a : ℝ} (n : ℕ) (h : x.Near a) : (x.many n).Near (n * a) := by
  change ((n * x.lo : ℤ) : ℝ) ≤ _ ∧ _ ≤ ((n * x.hi : ℤ) : ℝ)
  have p : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  push_cast; rw [mul_assoc]
  exact ⟨mul_le_mul_of_nonneg_left h.1 p, mul_le_mul_of_nonneg_left h.2 p⟩

namespace Grid
open Bez

/-- The value of a polynomial in two parameters, for the first at `(s, t)` and the second at `(u, v)`. -/
def val (s t u v : ℝ) (G : Bez (Bez ℝ)) : ℝ := ev s t (G.c.map fun r => ev u v (r.c.map id))

/-- `Shape n m k G` states that `G` is of the degrees `k n` and `k m` in its two parameters. -/
def Shape (n m : ℕ) : ℕ → Bez (Bez ℝ) → Prop := Sized n (Sized m fun _ _ => True)

/-- `g.Near G` states that the coefficients of `g` enclose those of `G`. -/
def Near (g : Grid) (G : Bez (Bez ℝ)) : Prop := Tells (Tells Fine.Near) g G

variable {s t u v : ℝ} {n m : ℕ}

theorem graded : Graded (Shape n m) (val s t u v) := (graded_real.bez m).bez n

theorem near_add {g h : Grid} {G H : Bez (Bez ℝ)} (a : g.Near G) (b : h.Near H) : Near (g + h) (G + H) :=
  Tells.add (R := Tells Fine.Near) (fun h k => Tells.add (R := Fine.Near) Fine.near_add h k) a b
theorem near_mul {g h : Grid} {G H : Bez (Bez ℝ)} (a : g.Near G) (b : h.Near H) : Near (g * h) (G * H) :=
  Tells.mul (R := Tells Fine.Near) (fun h k => Tells.add (R := Fine.Near) Fine.near_add h k)
    (fun h k => Tells.mul (R := Fine.Near) Fine.near_add Fine.near_mul h k) a b

/-- The polynomial with the opposite coefficients. -/
def opposite (G : Bez (Bez ℝ)) : Bez (Bez ℝ) := ⟨G.c.map fun r => ⟨r.c.map fun x => -x⟩⟩

theorem opposite_spec {k : ℕ} {G : Bez (Bez ℝ)} (h : Shape n m k G) :
    Shape n m k (opposite G) ∧ val s t u v (opposite G) = -val s t u v G := by
  refine ⟨⟨by simpa [opposite] using h.1, fun r hr => ?_⟩, ?_⟩
  · obtain ⟨r, m, rfl⟩ := mem_map.1 hr
    exact ⟨by simpa using (h.2 r m).1, fun _ _ => trivial⟩
  · rw [val, val, ← ev_neg]; simp only [opposite, map_map]; congr 1
    refine map_congr_left fun r _ => ?_
    simp only [Function.comp, map_id]; exact ev_neg r.c

theorem near_neg {g : Grid} {G : Bez (Bez ℝ)} (a : g.Near G) :
    Near ⟨g.c.map fun r => ⟨r.c.map fun x => -x⟩⟩ (opposite G) := by
  refine forall₂_map_left_iff.2 (forall₂_map_right_iff.2 (a.imp fun r r' h => ?_))
  exact forall₂_map_left_iff.2 (forall₂_map_right_iff.2 (h.imp fun _ _ => Fine.near_neg))

end Grid

namespace Weighed
open Bez Grid

variable {s t u v : ℝ} {n m : ℕ} {w : Grid} {W : Bez (Bez ℝ)}

/-- `Is n m s t u v W a x` states that `a` encloses the coefficients of a polynomial whose value is `x` times that of the power
`a.k` of the weight `W`. -/
def Is (n m : ℕ) (s t u v : ℝ) (W : Bez (Bez ℝ)) (a : Weighed) (x : ℝ) : Prop :=
  ∃ G, a.num.Near G ∧ Shape n m a.k G ∧ val s t u v G = x * val s t u v W ^ a.k

theorem raised_spec (hw : w.Near W) (sw : Shape n m 1 W) {a : Weighed} {x : ℝ} (h : Is n m s t u v W a x) {k : ℕ} (hk : a.k ≤ k) :
    ∃ G, (a.raised w k).Near G ∧ Shape n m k G ∧ val s t u v G = x * val s t u v W ^ k := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [raised, Nat.add_sub_cancel_left]
  clear hk
  induction j with
  | zero => simpa [Is] using h
  | succ j ih =>
    obtain ⟨G, g, z, e⟩ := ih
    obtain ⟨z', e'⟩ := graded (s := s) (t := t) (u := u) (v := v).mul sw z
    rw [range_succ, foldl_append]
    refine ⟨W * G, near_mul hw g, by rwa [show a.k + (j + 1) = 1 + (a.k + j) by omega], ?_⟩
    rw [e', e]; ring

theorem alike (hw : w.Near W) (sw : Shape n m 1 W) : @Alike Weighed ℝ (Weighed.arith w) _ (Is n m s t u v W) := by
  let := Weighed.arith w
  have both : ∀ {a c : Weighed} {b d : ℝ}, Is n m s t u v W a b → Is n m s t u v W c d → ∃ G H,
      (a.raised w (max a.k c.k)).Near G ∧ (c.raised w (max a.k c.k)).Near H ∧ Shape n m (max a.k c.k) G ∧
      Shape n m (max a.k c.k) H ∧ val s t u v G = b * val s t u v W ^ max a.k c.k ∧ val s t u v H = d * val s t u v W ^ max a.k c.k := by
    intro a c b d h k
    obtain ⟨G, g, z, e⟩ := raised_spec hw sw h (le_max_left a.k c.k)
    obtain ⟨H, g', z', e'⟩ := raised_spec hw sw k (le_max_right a.k c.k)
    exact ⟨G, H, g, g', z, z', e, e'⟩
  constructor
  · intro a b c d h k
    obtain ⟨G, H, g, g', z, z', e, e'⟩ := both h k
    obtain ⟨y, i⟩ := graded (s := s) (t := t) (u := u) (v := v).add z z'
    exact ⟨G + H, near_add g g', y, by rw [i, e, e']; change _ = (b + d) * _ ^ max a.k c.k; ring⟩
  · intro a b c d h k
    obtain ⟨G, H, g, g', z, z', e, e'⟩ := both h k
    obtain ⟨o, i'⟩ := opposite_spec (s := s) (t := t) (u := u) (v := v) z'
    obtain ⟨y, i⟩ := graded (s := s) (t := t) (u := u) (v := v).add z o
    exact ⟨G + opposite H, near_add g (near_neg g'), y, by rw [i, i', e, e']; change _ = (b - d) * _ ^ max a.k c.k; ring⟩
  · rintro a b c d ⟨G, g, z, e⟩ ⟨H, g', z', e'⟩
    obtain ⟨y, i⟩ := graded (s := s) (t := t) (u := u) (v := v).mul z z'
    exact ⟨G * H, near_mul g g', y, by rw [i, e, e']; change _ = b * d * _ ^ (a.k + c.k); ring⟩
  · intro x hx
    refine ⟨⟨[⟨[x.val]⟩]⟩, .cons (.cons (Fix.holds_ofIv (Iv.ofSurd_spec _ hx.real)) .nil) .nil, ?_, ?_⟩
    · exact ⟨by change 1 = 0 * n + 1; simp, fun r hr => by
        rw [mem_singleton.1 hr]; exact ⟨by change 1 = 0 * m + 1; simp, fun _ _ => trivial⟩⟩
    · change ev s t [ev u v [x.val]] = x.val * _ ^ 0
      simp [ev]

end Weighed

/-! ### The points of a piece -/

/-- A real control point: its coordinates times its weight, and its weight. -/
structure RealPole where
  x : ℝ
  y : ℝ
  z : ℝ
  w : ℝ

/-- `p.Near q` states that the control point `p` encloses `q`. -/
def Pole.Near (p : Pole) (q : RealPole) : Prop := p.x.Near q.x ∧ p.y.Near q.y ∧ p.z.Near q.z ∧ p.w.Near q.w

namespace Patch
open Bez Grid

/-- The polynomial with the values `f` at the control points `N`. -/
noncomputable def realTable (N : List (List RealPole)) (f : RealPole → ℝ) : Bez (Bez ℝ) :=
  let n := binomials (N.length - 1); let m := binomials ((N.headD []).length - 1)
  ⟨(N.zip n).map fun (r, i) => ⟨(r.zip m).map fun (q, j) => ((i * j : ℕ) : ℝ) * f q⟩⟩

/-- The point at the parameters `t` and `v` of the piece with the control points `N`: the quotient of the Bernstein polynomials of the
coordinates by that of the weights. -/
noncomputable def spot (N : List (List RealPole)) (t v : ℝ) : V3 ℝ :=
  let sum := fun f => val (1 - t) t (1 - v) v (realTable N f)
  ⟨sum (·.x) / sum (·.w), sum (·.y) / sum (·.w), sum (·.z) / sum (·.w)⟩

/-- The points of the piece `p`, for any control points that `p` encloses, and any parameters from 0 to 1. -/
def points (p : Patch) : Set (V3 ℝ) := {q | ∃ N : List (List RealPole), Forall₂ (Forall₂ Pole.Near) p.net N ∧ ∃ t ∈ Set.Icc (0 : ℝ) 1,
  ∃ v ∈ Set.Icc (0 : ℝ) 1, q = spot N t v}

variable {p : Patch} {N : List (List RealPole)} {s t u v : ℝ}

theorem zip_near {l : List (List Pole)} {l' : List (List RealPole)} (h : Forall₂ (Forall₂ Pole.Near) l l') {f : Pole → Fine}
    {g : RealPole → ℝ} (hf : ∀ {a b}, Pole.Near a b → (f a).Near (g b)) (m : List ℕ) : ∀ n : List ℕ,
    Forall₂ (Tells Fine.Near) ((l.zip n).map fun (r, i) => ⟨(r.zip m).map fun (q, j) => (f q).many (i * j)⟩)
      ((l'.zip n).map fun (r, i) => ⟨(r.zip m).map fun (q, j) => ((i * j : ℕ) : ℝ) * g q⟩) := by
  have row : ∀ (i : ℕ) {r : List Pole} {r' : List RealPole}, Forall₂ Pole.Near r r' → ∀ m : List ℕ,
      Forall₂ Fine.Near ((r.zip m).map fun (q, j) => (f q).many (i * j)) ((r'.zip m).map fun (q, j) => ((i * j : ℕ) : ℝ) * g q) := by
    intro i r r' h
    induction h with
    | nil => intro m; simp
    | cons a _ ih => intro m; cases m with
      | nil => simp
      | cons j m => exact .cons (Fine.near_many _ (hf a)) (ih m)
  induction h with
  | nil => intro n; simp
  | cons a _ ih => intro n; cases n with
    | nil => simp
    | cons i n => exact .cons (row i a m) (ih n)

theorem table_near (h : Forall₂ (Forall₂ Pole.Near) p.net N) {f : Pole → Fine} {g : RealPole → ℝ}
    (hf : ∀ {a b}, Pole.Near a b → (f a).Near (g b)) : (p.table f).Near (realTable N g) := by
  have e : (p.net.headD []).length = (N.headD []).length := by
    generalize p.net = l at h
    cases h with
    | nil => rfl
    | cons a _ => exact a.length_eq
  rw [table, realTable, ← h.length_eq, ← e]
  exact zip_near h hf _ _

/-- What `Patch.sound` says of the real control points of a piece. -/
structure Sound (N : List (List RealPole)) : Prop where
  rows : N ≠ []
  width : 0 < (N.headD []).length
  same : ∀ r ∈ N, r.length = (N.headD []).length
  pos : ∀ r ∈ N, ∀ q ∈ r, 0 < q.w

theorem sound_pos (hp : p.sound = true) : ∀ r ∈ p.net, ∀ q ∈ r, 0 < q.w.lo := by
  unfold sound at hp
  intro r hr q hq
  cases e : p.net with
  | nil => rw [e] at hr; exact absurd hr not_mem_nil
  | cons a l =>
    rw [e] at hp hr
    have k := all_eq_true.1 (Bool.and_eq_true_iff.1 hp).2 r hr
    exact of_decide_eq_true (all_eq_true.1 (Bool.and_eq_true_iff.1 k).2 q hq)

theorem sound_real (hp : p.sound = true) (h : Forall₂ (Forall₂ Pole.Near) p.net N) : Sound N := by
  have side : ∀ {l : List (List Pole)} {l' : List (List RealPole)}, Forall₂ (Forall₂ Pole.Near) l l' → ∀ k,
      (l.all fun s => s.length = k && s.all fun q => q.w.lo > 0) = true → ∀ r ∈ l', r.length = k ∧ ∀ q ∈ r, 0 < q.w := by
    intro l l' h k
    induction h with
    | nil => simp
    | @cons a b _ _ ab _ ih =>
      intro hl r hr
      rw [all_cons, Bool.and_eq_true] at hl
      rcases mem_cons.1 hr with rfl | hr
      · have ha := hl.1
        rw [Bool.and_eq_true, decide_eq_true_eq] at ha
        refine ⟨ab.length_eq ▸ ha.1, ?_⟩
        have hw := ha.2; clear ha hl ih hr
        induction ab with
        | nil => simp
        | cons c _ ih =>
          rw [all_cons, Bool.and_eq_true, decide_eq_true_eq] at hw
          intro q hq
          rcases mem_cons.1 hq with rfl | hq
          · exact Fix.pos_of_holds c.2.2.2 hw.1
          · exact ih hw.2 q hq
      · exact ih hl.2 r hr
  unfold sound at hp
  cases hn : p.net with
  | nil => rw [hn] at hp; exact absurd hp (by simp)
  | cons r l =>
    rw [hn] at hp h
    simp only [Bool.and_eq_true, Bool.not_eq_true', isEmpty_eq_false_iff] at hp
    cases h with
    | @cons _ r' _ l' a k =>
      have all := side (.cons a k) r.length hp.2
      have e : r'.length = r.length := a.length_eq.symm
      refine ⟨by simp, ?_, fun q hq => ?_, fun q hq => (all q hq).2⟩
      · simpa [e] using length_pos_of_ne_nil hp.1
      · simpa [e] using (all q hq).1

theorem shape_table (h : Sound N) (f : RealPole → ℝ) : Shape (N.length - 1) ((N.headD []).length - 1) 1 (realTable N f) := by
  have := length_pos_of_ne_nil h.rows
  refine ⟨?_, fun r hr => ?_⟩
  · simp only [realTable, length_map, length_zip, (binomials_spec _).1]; omega
  · simp only [realTable, mem_map, Prod.exists] at hr
    obtain ⟨a, i, m, rfl⟩ := hr
    have := h.same a (of_mem_zip m).1
    have := h.width
    exact ⟨by simp only [length_map, length_zip, (binomials_spec _).1]; omega, fun _ _ => trivial⟩

theorem val_table (N : List (List RealPole)) (f : RealPole → ℝ) : val s t u v (realTable N f) =
    ev s t ((N.zip (binomials (N.length - 1))).map fun a =>
      ev u v ((a.1.zip (binomials ((N.headD []).length - 1))).map fun b => ((a.2 * b.2 : ℕ) : ℝ) * f b.1)) := by
  simp only [val, realTable, map_map, Function.comp_def, id_eq]

theorem table_le (hs : 0 ≤ s) (ht : 0 ≤ t) (hu : 0 ≤ u) (hv : 0 ≤ v) {c d : ℝ} {f g : RealPole → ℝ}
    (h : ∀ r ∈ N, ∀ q ∈ r, c * f q ≤ d * g q) : c * val s t u v (realTable N f) ≤ d * val s t u v (realTable N g) := by
  rw [val_table, val_table]
  refine ev_map_le hs ht fun a ha => ev_map_le hu hv fun b hb => ?_
  have := mul_le_mul_of_nonneg_left (h _ (of_mem_zip ha).1 _ (of_mem_zip hb).1) (Nat.cast_nonneg (α := ℝ) (a.2 * b.2))
  linarith

theorem table_pos (hs : 0 ≤ s) (ht : 0 ≤ t) (st : s + t = 1) (hu : 0 ≤ u) (hv : 0 ≤ v) (uv : u + v = 1) (h : Sound N) :
    0 < val s t u v (realTable N (·.w)) := by
  have := length_pos_of_ne_nil h.rows
  have := h.width
  rw [val_table]
  refine ev_pos hs ht st (ne_nil_of_length_pos (by simp only [length_map, length_zip, (binomials_spec _).1]; omega)) fun x hx => ?_
  obtain ⟨a, ha, rfl⟩ := mem_map.1 hx
  have ma := of_mem_zip ha
  have := h.same _ ma.1
  refine ev_pos hu hv uv (ne_nil_of_length_pos (by simp only [length_map, length_zip, (binomials_spec _).1]; omega)) fun y hy => ?_
  obtain ⟨b, hb, rfl⟩ := mem_map.1 hy
  have mb := of_mem_zip hb
  exact mul_pos (Nat.cast_pos.2 (Nat.mul_pos ((binomials_spec _).2 _ ma.2) ((binomials_spec _).2 _ mb.2))) (h.pos _ ma.1 _ mb.1)

/-! ### Bounds of the coefficients -/

theorem exists_of_forall₂_right {α β : Type} {R : α → β → Prop} {b : β} : ∀ {l : List α} {m : List β}, Forall₂ R l m → b ∈ m →
    ∃ a ∈ l, R a b
  | _, _, .cons h k, hb => by
    rcases mem_cons.1 hb with rfl | hb
    · exact ⟨_, mem_cons_self, h⟩
    · obtain ⟨a, m, h⟩ := exists_of_forall₂_right k hb
      exact ⟨a, mem_cons_of_mem _ m, h⟩

theorem forall₂_of_zip {α β γ δ : Type} {R : α → γ → Prop} {S : β → δ → Prop} {T : γ → δ → Prop} {f : α × β → Bool}
    (h : ∀ a b x y, R a x → S b y → f (a, b) = true → T x y) : ∀ {l : List α} {m : List β} {l' : List γ} {m' : List δ},
    Forall₂ R l l' → Forall₂ S m m' → l.length = m.length → (l.zip m).all f = true → Forall₂ T l' m'
  | _, _, _, _, .nil, .nil, _, _ => .nil
  | _, _, _, _, .cons a k, .cons b j, n, e => by
    simp only [zip_cons_cons, all_cons, Bool.and_eq_true] at e
    exact .cons (h _ _ _ _ a b e.1) (forall₂_of_zip h k j (by simpa using n) e.2)

theorem floor_le (b : ℕ) (e : ℚ) : ((e * (2 ^ b : ℕ)).floor : ℝ) / 2 ^ b ≤ e := by
  have : ((e * (2 ^ b : ℕ)).floor : ℚ) ≤ e * (2 ^ b : ℕ) := Rat.floor_le _
  rw [div_le_iff₀ (Fix.two_pos b)]; exact_mod_cast this

theorem holds_same (b : ℕ) (k : ℤ) : (⟨k, k⟩ : Fix).Holds b (k / 2 ^ b) := by
  rw [Fix.Holds, div_mul_cancel₀ _ (Fix.two_pos b).ne']; exact ⟨le_rfl, le_rfl⟩

/-- A quotient whose coefficients `small` compares with those of the weight is no larger than `e`. -/
theorem small_spec {n m : ℕ} {w : Grid} {W : Bez (Bez ℝ)} (hw : w.Near W) (sw : Shape n m 1 W) (pos : 0 < val s t u v W)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hu : 0 ≤ u) (hv : 0 ≤ v) {f : Weighed} {x : ℝ} (hf : f.Is n m s t u v W x) {e : ℚ}
    (h : small w f e = true) : |x| ≤ e := by
  obtain ⟨G, g, z, eG⟩ := hf
  have one : (⟨⟨[⟨[Fine.ofRat 1]⟩]⟩, 0⟩ : Weighed).Is n m s t u v W 1 := by
    refine ⟨⟨[⟨[1]⟩]⟩, .cons (.cons (by have := Fix.holds_ofRat (b := Fine.bits) 1; rwa [Rat.cast_one] at this) .nil) .nil, ⟨by simp, fun r hr => by
      rw [mem_singleton.1 hr]; exact ⟨by simp, fun _ _ => trivial⟩⟩, ?_⟩
    change ev s t [ev u v [1]] = 1 * _ ^ 0
    simp [ev]
  obtain ⟨C, c, zc, eC⟩ := Weighed.raised_spec hw sw one (Nat.zero_le f.k)
  have two := Fix.two_pos Fine.bits
  have hk := floor_le Fine.bits e
  simp only [small, Bool.and_eq_true, decide_eq_true_eq] at h
  generalize (e * (2 ^ Fine.bits : ℕ)).floor = k at h hk
  have he : Fine.Near (⟨k, k⟩ : Fix) ((k : ℝ) / 2 ^ Fine.bits) := holds_same Fine.bits k
  have all : Forall₂ (fun a b : Bez ℝ => |ev u v (a.c.map id)| ≤ k / 2 ^ Fine.bits * ev u v (b.c.map id)) G.c C.c := by
    refine forall₂_of_zip (R := Tells Fine.Near) (S := Tells Fine.Near) (fun a b x y ha hb hab => ?_) g c h.1 h.2
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hab
    rw [map_id, map_id]
    refine abs_ev_le hu hv (forall₂_of_zip (R := Fine.Near) (S := Fine.Near) (fun a b x y ha hb hab => ?_) ha hb hab.1 hab.2)
    rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hab
    have y2 := (Fine.near_mul he hb).1
    have h1 : (a.hi : ℝ) ≤ (HMul.hMul (α := Fine) (β := Fine) (γ := Fine) (⟨k, k⟩ : Fix) b).lo := by exact_mod_cast hab.1
    have h2 : -((HMul.hMul (α := Fine) (β := Fine) (γ := Fine) (⟨k, k⟩ : Fix) b).lo : ℝ) ≤ a.lo := by exact_mod_cast hab.2
    have i := ha.1; have j := ha.2
    rw [abs_le]; constructor <;> refine le_of_mul_le_mul_right ?_ two <;> linarith
  have b : |val s t u v G| ≤ k / 2 ^ Fine.bits * val s t u v C :=
    abs_ev_le hs ht (forall₂_map_left_iff.2 (forall₂_map_right_iff.2 all))
  have p := pow_pos pos f.k
  rw [eG, eC, one_mul, abs_mul, abs_of_pos p] at b
  exact (le_of_mul_le_mul_right b p).trans hk

/-! ### The box of a piece -/

theorem _root_.LeanKernel.Iv.over_spec {a : Iv} {x : ℝ} (h : a.Holds x) (l : 0 < a.lo) : a.over.Holds x⁻¹ := by
  have l' : (0 : ℝ) < a.lo := by exact_mod_cast l
  have hx := l'.trans_le h.1
  have lo := Iv.down_le a.hi⁻¹ Iv.bits
  have hi := Iv.le_up a.lo⁻¹ Iv.bits
  rw [Rat.cast_inv] at lo hi
  exact ⟨lo.trans (inv_anti₀ hx h.2), (inv_anti₀ l' h.1).trans hi⟩

theorem place_spec {a : Pole} {q : RealPole} (h : a.Near q) (l : 0 < a.w.lo) :
    a.place.Rel Iv.Holds ⟨q.x / q.w, q.y / q.w, q.z / q.w⟩ := by
  have w := Fix.holds_toIv h.2.2.2
  unfold Pole.place
  simp only
  split_ifs with e
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at e
    have : q.w = 1 := by
      have i := w.1; have j := w.2
      rw [show Fix.toIv Fine.bits a.w = a.w.iv from rfl, e.1] at i
      rw [show Fix.toIv Fine.bits a.w = a.w.iv from rfl, e.2] at j
      push_cast at i j; linarith
    simp only [this, div_one]
    exact ⟨Fix.holds_toIv h.1, Fix.holds_toIv h.2.1, Fix.holds_toIv h.2.2.1⟩
  · have lo : 0 < a.w.iv.lo := by
      change 0 < mkRat _ _
      rw [Rat.mkRat_eq_div]; have : (0 : ℚ) < a.w.lo := by exact_mod_cast l
      positivity
    have k := Iv.over_spec w lo
    exact ⟨Iv.holds_mulTo _ (Fix.holds_toIv h.1) k, Iv.holds_mulTo _ (Fix.holds_toIv h.2.1) k,
      Iv.holds_mulTo _ (Fix.holds_toIv h.2.2.1) k⟩

theorem box_spec {a : Pole} (h : a ∈ p.net.flatten) {q : V3 ℝ} (hq : a.place.Rel Iv.Holds q) : p.box.Rel Iv.Holds q := by
  let join := fun (a b : Iv) => (⟨min a.lo b.lo, max a.hi b.hi⟩ : Iv)
  let both := fun (a b : V3 Iv) => (⟨join a.x b.x, join a.y b.y, join a.z b.z⟩ : V3 Iv)
  have left : ∀ {a b : Iv} {x : ℝ}, a.Holds x → (join a b).Holds x := fun {a b x} h => by
    simp only [join, Iv.Holds]; push_cast; exact ⟨(min_le_left _ _).trans h.1, h.2.trans (le_max_left _ _)⟩
  have right : ∀ {a b : Iv} {x : ℝ}, b.Holds x → (join a b).Holds x := fun {a b x} h => by
    simp only [join, Iv.Holds]; push_cast; exact ⟨(min_le_right _ _).trans h.1, h.2.trans (le_max_right _ _)⟩
  have fold : ∀ (l : List (V3 Iv)) (b : V3 Iv), (b.Rel Iv.Holds q ∨ ∃ a ∈ l, a.Rel Iv.Holds q) → (l.foldl both b).Rel Iv.Holds q := by
    intro l
    induction l with
    | nil => intro b h; simpa using h
    | cons c l ih =>
      intro b h
      refine ih _ ?_
      rcases h with h | ⟨a, m, h⟩
      · exact .inl ⟨left h.1, left h.2.1, left h.2.2⟩
      · rcases mem_cons.1 m with rfl | m
        exacts [.inl ⟨right h.1, right h.2.1, right h.2.2⟩, .inr ⟨a, m, h⟩]
  have m : a.place ∈ p.net.flatten.map Pole.place := mem_map_of_mem h
  unfold box
  cases e : p.net.flatten.map Pole.place with
  | nil => rw [e] at m; exact absurd m not_mem_nil
  | cons c l =>
    rw [e] at m
    refine fold l c ?_
    rcases mem_cons.1 m with rfl | m
    exacts [.inl hq, .inr ⟨_, m, hq⟩]

theorem points_spec (hp : p.sound = true) {q : V3 ℝ} (hq : q ∈ p.points) : p.box.Rel Iv.Holds q := by
  obtain ⟨N, h, t, ⟨t0, t1⟩, v, ⟨v0, v1⟩, rfl⟩ := hq
  have S := sound_real hp h
  have W := table_pos (s := 1 - t) (u := 1 - v) (by linarith) t0 (by ring) (by linarith) v0 (by ring) S
  have each : ∀ r ∈ N, ∀ a ∈ r, p.box.Rel Iv.Holds ⟨a.x / a.w, a.y / a.w, a.z / a.w⟩ := by
    intro r hr a ha
    obtain ⟨r', hr', k⟩ := exists_of_forall₂_right h hr
    obtain ⟨a', ha', j⟩ := exists_of_forall₂_right k ha
    exact box_spec (mem_flatten_of_mem hr' ha') (place_spec j (sound_pos hp r' hr' a' ha'))
  have one : ∀ {I : Iv} {f : RealPole → ℝ}, (∀ r ∈ N, ∀ a ∈ r, I.Holds (f a / a.w)) →
      I.Holds (val (1 - t) t (1 - v) v (realTable N f) / val (1 - t) t (1 - v) v (realTable N (·.w))) := by
    intro I f k
    constructor
    · rw [le_div_iff₀ W, ← one_mul (val _ _ _ _ (realTable N f))]
      refine table_le (by linarith) t0 (by linarith) v0 fun r hr a ha => ?_
      rw [one_mul, ← le_div_iff₀ (S.pos r hr a ha)]; exact (k r hr a ha).1
    · rw [div_le_iff₀ W, ← one_mul (val _ _ _ _ (realTable N f))]
      refine table_le (by linarith) t0 (by linarith) v0 fun r hr a ha => ?_
      rw [one_mul, ← div_le_iff₀ (S.pos r hr a ha)]; exact (k r hr a ha).2
  exact ⟨one fun r hr a ha => (each r hr a ha).1, one fun r hr a ha => (each r hr a ha).2.1, one fun r hr a ha => (each r hr a ha).2.2⟩

/-! ### Distances -/

theorem grown_spec {b : V3 Iv} {d : ℚ} {q r : V3 ℝ} (h : b.Rel Iv.Holds q) (x : |r.x - q.x| ≤ d) (y : |r.y - q.y| ≤ d)
    (z : |r.z - q.z| ≤ d) : (grown b d).Rel Iv.Holds r := by
  have one : ∀ {I : Iv} {a c : ℝ}, I.Holds a → |c - a| ≤ d → Iv.Holds ⟨I.lo - d, I.hi + d⟩ c := by
    intro I a c h k
    have := abs_le.1 k; have := h.1; have := h.2
    simp only [Iv.Holds]; push_cast; constructor <;> linarith
  exact ⟨one h.1 x, one h.2.1 y, one h.2.2 z⟩

/-- Between two points of a box, the polynomial of a surface changes by a gradient of `gradOver`. -/
theorem _root_.LeanKernel.Surf.gradOver_spec {s : Surf} (hs : s.Fit) {b : V3 Iv} {q r : V3 ℝ} (hq : b.Rel Iv.Holds q)
    (hr : b.Rel Iv.Holds r) : ∃ g : V3 ℝ, (s.gradOver b).Rel Iv.Holds g ∧ s.poly r - s.poly q = g.dot (r - q) := by
  have wide : ∀ {I : Iv} {a : ℝ}, I.Holds a → Iv.Holds ⟨Iv.down I.lo, Iv.up I.hi⟩ a := fun {I a} h =>
    ⟨(Iv.down_le I.lo Iv.bits).trans h.1, h.2.trans (Iv.le_up I.hi Iv.bits)⟩
  let w : V3 Secant := ⟨⟨r.x, q.x, ⟨1, 0, 0⟩⟩, ⟨r.y, q.y, ⟨0, 1, 0⟩⟩, ⟨r.z, q.z, ⟨0, 0, 1⟩⟩⟩
  have t := (tells_alike (r - q)).poly hs (q := w) (p := ⟨⟨⟨Iv.down b.x.lo, Iv.up b.x.hi⟩, ⟨Iv.ofRat 1, Iv.ofRat 0, Iv.ofRat 0⟩⟩,
    ⟨⟨Iv.down b.y.lo, Iv.up b.y.hi⟩, ⟨Iv.ofRat 0, Iv.ofRat 1, Iv.ofRat 0⟩⟩, ⟨⟨Iv.down b.z.lo, Iv.up b.z.hi⟩, ⟨Iv.ofRat 0, Iv.ofRat 0, Iv.ofRat 1⟩⟩⟩) <| by
      refine ⟨⟨wide hr.1, wide hq.1, ⟨holds_one, holds_zero, holds_zero⟩, ?_⟩, ⟨wide hr.2.1, wide hq.2.1, ⟨holds_zero, holds_one, holds_zero⟩, ?_⟩,
        ⟨wide hr.2.2, wide hq.2.2, ⟨holds_zero, holds_zero, holds_one⟩, ?_⟩⟩
      · change r.x - q.x = 1 * (r.x - q.x) + 0 * (r.y - q.y) + 0 * (r.z - q.z); ring
      · change r.y - q.y = 0 * (r.x - q.x) + 1 * (r.y - q.y) + 0 * (r.z - q.z); ring
      · change r.z - q.z = 0 * (r.x - q.x) + 0 * (r.y - q.y) + 1 * (r.z - q.z); ring
  have a : (s.poly w).p = s.poly r := first_alike.poly hs (p := w) (q := r) ⟨rfl, rfl, rfl⟩
  have c : (s.poly w).q = s.poly q := second_alike.poly hs (p := w) (q := q) ⟨rfl, rfl, rfl⟩
  exact ⟨_, t.2.2.1, by rw [← t.2.2.2, a, c]⟩

/-- A zero of the polynomial of `s` within the distance `d` of the point `q`, in a box on which `Surf.onSheet` holds. -/
def _root_.LeanKernel.Surf.Near (s : Surf) (d : ℚ) (q : V3 ℝ) : Prop := ∃ r : V3 ℝ, s.poly r = 0 ∧
  √((r.x - q.x) ^ 2 + (r.y - q.y) ^ 2 + (r.z - q.z) ^ 2) ≤ d ∧ ∃ b : V3 Iv, b.Rel Iv.Holds r ∧ s.onSheet b = true

/-- The polynomial of `s` at `q` is within a bound that `Surf.pinch` gives for a box about `q`. -/
def _root_.LeanKernel.Surf.Pinched (s : Surf) (d : ℚ) (q : V3 ℝ) : Prop := ∃ (b : V3 Iv) (e : ℚ), b.Rel Iv.Holds q ∧ s.pinch d b = some e ∧
  |s.poly q| ≤ e

/-- What `holds` shows of every point of a piece. -/
theorem holds_spec {s : Surf} (hs : s.Fit) {d : ℚ} (hd : 0 ≤ d) (hp : p.sound = true) (h : p.holds s d = true) {q : V3 ℝ}
    (hq : q ∈ p.points) : s.Near d q ∨ ∃ e : ℚ, s.pinch d p.box = some e ∧ |s.poly q| ≤ e := by
  have d0 : (0 : ℝ) ≤ d := by exact_mod_cast hd
  have hb := points_spec hp hq
  obtain ⟨N, near, t, ⟨t0, t1⟩, v, ⟨v0, v1⟩, eq⟩ := hq
  have S := sound_real hp near
  have W := table_pos (s := 1 - t) (u := 1 - v) (by linarith) t0 (by ring) (by linarith) v0 (by ring) S
  -- What `holds` has computed.
  simp only [holds] at h
  set g := s.gradOver (grown p.box d) with hg
  set e := g.mid with he
  split at h
  swap; · exact absurd h (by simp)
  rename_i bound hbound
  -- The polynomial is small at the point.
  have sw := shape_table S (·.w)
  have hw := table_near near (f := (·.w)) (g := (·.w)) fun h => h.2.2.2
  have at_ : ∀ {f : Pole → Fine} {k : RealPole → ℝ}, (∀ {a b}, Pole.Near a b → (f a).Near (k b)) →
      Weighed.Is _ _ (1 - t) t (1 - v) v (realTable N (·.w)) ⟨p.table f, 1⟩
        (val (1 - t) t (1 - v) v (realTable N k) / val (1 - t) t (1 - v) v (realTable N (·.w))) := fun hf =>
    ⟨_, table_near near hf, shape_table S _, by rw [pow_one, div_mul_cancel₀ _ W.ne']⟩
  have small := small_spec hw sw W (by linarith) t0 (by linarith) v0
    (@Alike.poly Weighed ℝ (Weighed.arith _) _ _ (Weighed.alike hw sw) s hs ⟨⟨p.table (·.x), 1⟩, ⟨p.table (·.y), 1⟩, ⟨p.table (·.z), 1⟩⟩
      q (by rw [eq]; exact ⟨at_ (k := (·.x)) fun h => h.1, at_ (k := (·.y)) fun h => h.2.1, at_ (k := (·.z)) fun h => h.2.2.1⟩)) h
  split_ifs at hbound with c
  swap; · exact .inr ⟨bound, hbound, small⟩
  rw [Bool.and_eq_true, decide_eq_true_eq] at c
  obtain rfl := Option.some.inj hbound
  -- The direction in which it rises, and its length.
  let E : V3 ℝ := ⟨e.x, e.y, e.z⟩
  have hE : (V3.iv e).Rel Iv.Holds E := ⟨Iv.holds_ofRat _, Iv.holds_ofRat _, Iv.holds_ofRat _⟩
  let L := √(E.dot E)
  have hL : (V3.long (V3.iv e)).Holds L := Iv.sqrtOfSquare_spec Iv.bits (holds_alike.dot hE hE)
    (by simp only [V3.dot]; nlinarith [mul_self_nonneg E.x, mul_self_nonneg E.y, mul_self_nonneg E.z])
  have m0 : (0 : ℝ) < (g.dot (V3.iv e)).lo := by exact_mod_cast c.1
  have rise : ∀ {k : V3 ℝ}, g.Rel Iv.Holds k → (g.dot (V3.iv e)).lo ≤ k.dot E := fun hk => (holds_alike.dot hk hE).1
  obtain ⟨g0, hg0, -⟩ := s.gradOver_spec hs (grown_spec (d := d) (r := q) hb (by simpa) (by simpa) (by simpa))
    (grown_spec (d := d) (r := q) hb (by simpa) (by simpa) (by simpa))
  have E0 : 0 < E.dot E := by
    have pos := m0.trans_le (rise hg0)
    have nn : 0 ≤ E.dot E := by simp only [V3.dot]; nlinarith [mul_self_nonneg E.x, mul_self_nonneg E.y, mul_self_nonneg E.z]
    refine nn.lt_of_ne fun z => ?_
    simp only [V3.dot] at z pos
    have x : E.x = 0 := by nlinarith [mul_self_nonneg E.x, mul_self_nonneg E.y, mul_self_nonneg E.z]
    have y : E.y = 0 := by nlinarith [mul_self_nonneg E.x, mul_self_nonneg E.y, mul_self_nonneg E.z]
    have z : E.z = 0 := by nlinarith [mul_self_nonneg E.x, mul_self_nonneg E.y, mul_self_nonneg E.z]
    rw [x, y, z] at pos; simp at pos
  have L0 : 0 < L := Real.sqrt_pos.2 E0
  have LL : L ^ 2 = E.x ^ 2 + E.y ^ 2 + E.z ^ 2 := by rw [Real.sq_sqrt E0.le]; simp only [V3.dot]; ring
  -- The points along it.
  let on : ℝ → V3 ℝ := fun x => ⟨q.x + x * E.x, q.y + x * E.y, q.z + x * E.z⟩
  have far : ∀ {x : ℝ}, |x| ≤ d / L → √(((on x).x - q.x) ^ 2 + ((on x).y - q.y) ^ 2 + ((on x).z - q.z) ^ 2) ≤ d := by
    intro x hx
    rw [show ((on x).x - q.x) ^ 2 + ((on x).y - q.y) ^ 2 + ((on x).z - q.z) ^ 2 = (|x| * L) ^ 2 by
      rw [mul_pow, LL, sq_abs]; simp only [on]; ring, Real.sqrt_sq (by positivity)]
    exact (le_div_iff₀ L0).1 hx
  have inside : ∀ {x : ℝ}, |x| ≤ d / L → (grown p.box d).Rel Iv.Holds (on x) := by
    intro x hx
    have f := far hx
    have part : ∀ {a : ℝ}, a ^ 2 ≤ ((on x).x - q.x) ^ 2 + ((on x).y - q.y) ^ 2 + ((on x).z - q.z) ^ 2 → |a| ≤ d := fun k =>
      (Real.abs_le_sqrt k).trans f
    exact grown_spec hb (part (by nlinarith [sq_nonneg ((on x).y - q.y), sq_nonneg ((on x).z - q.z)]))
      (part (by nlinarith [sq_nonneg ((on x).x - q.x), sq_nonneg ((on x).z - q.z)]))
      (part (by nlinarith [sq_nonneg ((on x).x - q.x), sq_nonneg ((on x).y - q.y)]))
  have dL : 0 ≤ (d : ℝ) / L := by positivity
  have on0 : on 0 = q := by simp only [on, zero_mul, add_zero]
  -- Over the distance `d` it changes by as much as it is off zero.
  have enough : |s.poly q| ≤ (g.dot (V3.iv e)).lo * (d / L) := by
    refine small.trans ?_
    push_cast
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left d0 L0 hL.2) m0.le
  have cont : Continuous fun x => s.poly (on x) := by
    have := (Surf.continuous_poly hs).comp (f := fun x : ℝ => (WithLp.toLp 2 ![q.x + x * E.x, q.y + x * E.y, q.z + x * E.z] : Space))
      (by fun_prop)
    exact this
  have step : ∀ {x : ℝ}, |x| ≤ d / L → ∃ k : ℝ, (g.dot (V3.iv e)).lo ≤ k ∧ s.poly (on x) - s.poly q = x * k := by
    intro x hx
    obtain ⟨k, hk, i⟩ := s.gradOver_spec hs (inside (x := 0) (by simpa using dL)) (inside hx)
    refine ⟨k.dot E, rise hk, ?_⟩
    rw [on0] at i; rw [i]
    change k.x * (q.x + x * E.x - q.x) + k.y * (q.y + x * E.y - q.y) + k.z * (q.z + x * E.z - q.z) = x * (k.x * E.x + k.y * E.y + k.z * E.z)
    ring
  have found : ∀ x : ℝ, |x| ≤ d / L → 0 ∈ Set.uIcc (s.poly q) (s.poly (on x)) → ∃ y, |y| ≤ d / L ∧ s.poly (on y) = 0 := by
    intro x hx z
    have i := intermediate_value_uIcc (a := 0) (b := x) (f := fun x => s.poly (on x)) cont.continuousOn
    simp only [on0] at i
    obtain ⟨y, hy, ey⟩ := i z
    refine ⟨y, le_trans ?_ hx, ey⟩
    simpa using Set.abs_sub_left_of_mem_uIcc hy
  have ab := abs_le.1 enough
  obtain ⟨y, hy, ey⟩ : ∃ y, |y| ≤ d / L ∧ s.poly (on y) = 0 := by
    rcases le_total (s.poly q) 0 with neg | pos
    · obtain ⟨k, hk, i⟩ := step (x := d / L) (abs_of_nonneg dL).le
      refine found _ (abs_of_nonneg dL).le (Set.mem_uIcc.2 (.inl ⟨neg, ?_⟩))
      nlinarith [mul_le_mul_of_nonneg_left hk dL]
    · have a : |-((d : ℝ) / L)| ≤ d / L := by rw [abs_neg, abs_of_nonneg dL]
      obtain ⟨k, hk, i⟩ := step a
      refine found _ a (Set.mem_uIcc.2 (.inr ⟨?_, pos⟩))
      nlinarith [mul_le_mul_of_nonneg_left hk dL]
  exact .inl ⟨on y, ey, far hy, _, inside hy, c.2⟩

/-- Every point of a piece for which `holds` is `true` has a zero of the surface's polynomial within the distance `d`, unless it is
`Surf.pinch` that shows it. The zero is in a box on which `Surf.onSheet` holds. -/
theorem exists_zero_of_holds {s : Surf} (hs : s.Fit) {d : ℚ} (hd : 0 ≤ d) (hp : p.sound = true) (h : p.holds s d = true)
    (hn : s.pinch d p.box = none) {q : V3 ℝ} (hq : q ∈ p.points) : s.Near d q :=
  (holds_spec hs hd hp h hq).resolve_right fun ⟨_, k, _⟩ => by simp [hn] at k

end Patch

end LeanKernel
