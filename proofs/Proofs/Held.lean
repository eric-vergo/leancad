import LeanKernel.Held
import Proofs.Reported
import Proofs.TightTree

/-!
# Whether a solid lies in a box

This file proves that a solid that the kernel shows to lie in a box has no point outside that box made a sixteenth larger on each
side. The recipe's own boxes are not trusted: nothing is asked of the recipe or of the box.

## Main statements

* `LeanKernel.Solid.heldBy_spec`: if the kernel shows it, each point of the solid is in the box made larger.

## Tags

bounding box, enclosure, projective space, bisection
-/

namespace LeanKernel

open Tight Finset

/-- The points of a box, with all its faces. -/
def Box.closed (b : Box) : Set R3 := {p | b.ivs.Rel Iv.Holds (V3.at_ p)}

namespace Held

/-- The solid has no point outside the box made larger. -/
def In (s : Solid) (b : Box) : Prop := s.body ⊆ b.widened.closed

/-! ### Far away -/

/-- The sum over powers of `t` that `far` gathers: the power `i` of the coordinate that is cleared goes to `deg - o - i w`. -/
theorem sum_far {w o deg n N : ℕ} (hw : 0 < w) (hN : deg ≤ N) (t : ℝ) {g : ℕ → ℝ} (z : ∀ i, deg < i * w + o ∨ n < i → g i = 0) :
    ∑ e ∈ range (N + 1), t ^ e * (if e + o ≤ deg ∧ (deg - e - o) % w = 0 then g ((deg - e - o) / w) else 0) =
      ∑ i ∈ range (n + 1), t ^ (deg - o - i * w) * g i := by
  classical
  symm
  refine sum_bij_ne_zero (fun i _ _ => deg - o - i * w) (fun i _ h => ?_) (fun i _ hi j _ hj e => ?_) (fun e he h => ?_) fun i _ h => ?_
  · exact mem_range.2 (by omega)
  · have a : ¬ (deg < i * w + o ∨ n < i) := fun c => hi (by rw [z i c, mul_zero])
    have b : ¬ (deg < j * w + o ∨ n < j) := fun c => hj (by rw [z j c, mul_zero])
    exact Nat.eq_of_mul_eq_mul_right hw (by omega)
  · by_cases c : e + o ≤ deg ∧ (deg - e - o) % w = 0
    · rw [ite_eq_left c] at h
      have d := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero c.2)
      have k : ¬ (deg < (deg - e - o) / w * w + o ∨ n < (deg - e - o) / w) := fun k => h (by rw [z _ k, mul_zero])
      have q : deg - o - (deg - e - o) / w * w = e := by omega
      exact ⟨(deg - e - o) / w, mem_range.2 (by omega), by rwa [q], q⟩
    · rw [ite_eq_right c, mul_zero] at h; exact absurd rfl h
  · have a : ¬ (deg < i * w + o ∨ n < i) := fun c => h (by rw [z i c, mul_zero])
    have q : deg - (deg - o - i * w) - o = i * w := by omega
    rw [q, Nat.mul_mod_left, Nat.mul_div_cancel _ hw, ite_eq_left ⟨by omega, rfl⟩]

/-- One, or minus one. -/
def unit (neg : Bool) : ℝ := if neg then -1 else 1

/-- The point `u` of a cell far away, as a point of space: the coordinate along the axis `a` clears the denominators of all. -/
noncomputable def distant (ws : ℕ × ℕ × ℕ) (a : ℕ) (neg : Bool) (u : V3 ℝ) : V3 ℝ :=
  if a = 0 then ⟨unit neg / u.x ^ ws.1, u.y / u.x ^ ws.2.1, u.z / u.x ^ ws.2.2⟩
  else if a = 1 then ⟨u.x / u.y ^ ws.1, unit neg / u.y ^ ws.2.1, u.z / u.y ^ ws.2.2⟩
  else ⟨u.x / u.z ^ ws.1, u.y / u.z ^ ws.2.1, unit neg / u.z ^ ws.2.2⟩

/-- The coordinate that clears the denominators. -/
def clear (a : ℕ) (u : V3 ℝ) : ℝ := if a = 0 then u.x else if a = 1 then u.y else u.z

/-- The number that `placed` encloses. -/
def put (neg : Bool) (deg w e o : ℕ) (f : ℕ → ℝ) : ℝ :=
  if e + o ≤ deg ∧ (deg - e - o) % w = 0 then unit neg ^ ((deg - e - o) / w) * f ((deg - e - o) / w) else 0

theorem holds_placed {neg : Bool} {deg w e o : ℕ} {f : ℕ → Iv} {g : ℕ → ℝ} (h : ∀ i, (f i).Holds (g i)) :
    (placed neg deg w e o f).Holds (put neg deg w e o g) := by
  unfold placed put
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  split_ifs with c s
  · rw [s.1, unit, ite_eq_left rfl, (Nat.odd_iff.2 s.2).neg_one_pow, neg_one_mul]
    exact Iv.holds_neg (h _)
  · cases neg
    · simpa [unit] using h _
    · have : Even ((deg - e - o) / w) := Nat.even_iff.2 (by simp at s; omega)
      rw [unit, ite_eq_left rfl, this.neg_one_pow, one_mul]; exact h _
  · exact Cube.holds_zero.2 rfl

theorem sum_put {neg : Bool} {w o deg N : ℕ} (hw : 0 < w) (hN : deg ≤ N) (t : ℝ) {g : ℕ → ℝ} (z : ∀ i, deg < i * w + o ∨ N < i → g i = 0) :
    ∑ e ∈ range (N + 1), t ^ e * put neg deg w e o g = ∑ i ∈ range (N + 1), t ^ (deg - o - i * w) * (unit neg ^ i * g i) :=
  sum_far (g := fun i => unit neg ^ i * g i) hw hN t fun i h => by rw [z i h, mul_zero]

/-- One term of a polynomial at a point far away. -/
theorem far_term {t x y z c : ℝ} (t0 : t ≠ 0) {i j k u v w deg : ℕ} (h : deg < i * u + (j * v + k * w) → c = 0) :
    y ^ j * (z ^ k * (t ^ (deg - (j * v + k * w) - i * u) * (x ^ i * c))) = t ^ deg * ((y / t ^ v) ^ j * ((z / t ^ w) ^ k * ((x / t ^ u) ^ i * c))) := by
  rcases le_or_gt (i * u + (j * v + k * w)) deg with g | g
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le g
    have e : i * u + (j * v + k * w) + d - (j * v + k * w) - i * u = d := by omega
    rw [e, div_pow, div_pow, div_pow, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm u, mul_comm v, mul_comm w, pow_add, pow_add, pow_add]
    field_simp
  · simp [h g]

theorem weigh_first (n : ℕ) (c : ℕ → ℕ → ℕ → ℝ) (f g h : ℕ → ℝ) : weigh n c f g h =
    ∑ j ∈ range (n + 1), g j * ∑ k ∈ range (n + 1), h k * ∑ i ∈ range (n + 1), f i * c i j k := by
  rw [weigh_flat, sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [mul_sum, mul_sum]
  exact sum_congr rfl fun i _ => by ring

theorem weigh_second (n : ℕ) (c : ℕ → ℕ → ℕ → ℝ) (f g h : ℕ → ℝ) : weigh n c f g h =
    ∑ i ∈ range (n + 1), f i * ∑ k ∈ range (n + 1), h k * ∑ j ∈ range (n + 1), g j * c i j k := by
  rw [weigh_flat]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [mul_sum, mul_sum]
  exact sum_congr rfl fun j _ => by ring

/-- The sum over all terms at a point far away, with the coordinate that is cleared last. -/
theorem sum_distant {neg : Bool} {u v w deg N : ℕ} (hu : 0 < u) (hN : deg ≤ N) {t y z : ℝ} (t0 : t ≠ 0) {c : ℕ → ℕ → ℕ → ℝ}
    (low : ∀ i j k, deg < i * u + (j * v + k * w) ∨ N < i → c i j k = 0) :
    ∑ j ∈ range (N + 1), y ^ j * ∑ k ∈ range (N + 1), z ^ k * ∑ e ∈ range (N + 1), t ^ e * put neg deg u e (j * v + k * w) (c · j k) =
      t ^ deg * ∑ j ∈ range (N + 1), (y / t ^ v) ^ j * ∑ k ∈ range (N + 1), (z / t ^ w) ^ k * ∑ i ∈ range (N + 1), (unit neg / t ^ u) ^ i * c i j k := by
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_sum, mul_sum, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_put hu hN t fun i h => low i j k h, mul_sum, mul_sum, mul_sum, mul_sum, mul_sum]
  exact sum_congr rfl fun i _ => far_term t0 fun h => low i j k (.inl h)

theorem holds_far {ws : ℕ × ℕ × ℕ} (hw : 0 < ws.1 ∧ 0 < ws.2.1 ∧ 0 < ws.2.2) {a : ℕ} {neg : Bool} {p : Cube Iv} {u : V3 ℝ} (hu : 0 < clear a u)
    {r : ℝ} (h : Cube.Holds (distant ws a neg u) p r) : ∃ s : ℝ, 0 < s ∧ Cube.Holds u (far ws a neg p) (s * r) := by
  obtain ⟨c, hc, rfl⟩ := h
  have top : ∀ i j k, degree ws p < i * ws.1 + j * ws.2.1 + k * ws.2.2 → c i j k = 0 := fun i j k l => by
    cases z : Cube.isZero (p.got i j k)
    · have := (Poly.le_foldl_max (fun e : ℕ × ℕ × ℕ × Iv => e.1 * ws.1 + e.2.1 * ws.2.1 + e.2.2.1 * ws.2.2) p.terms 0).2 _ (Poly.mem_terms z)
      exact absurd l (not_lt.2 this)
    · exact Cube.coeff_zero hc z
  have low : ∀ i j k, max (degree ws p) p.n < i ∨ max (degree ws p) p.n < j ∨ max (degree ws p) p.n < k → c i j k = 0 :=
    fun i j k l => Cube.below hc i j k (by omega)
  refine ⟨clear a u ^ degree ws p, pow_pos hu _, ?_⟩
  have lN := le_max_left (degree ws p) p.n
  rw [← Cube.val_more (le_max_right (degree ws p) p.n) (Cube.below hc)]
  unfold far
  dsimp only
  generalize max (degree ws p) p.n = N at low lN
  generalize degree ws p = deg at top lN
  let d : ℕ → ℕ → ℕ → ℝ := fun i j k =>
    if a = 0 then put neg deg ws.1 i (j * ws.2.1 + k * ws.2.2) (c · j k)
    else if a = 1 then put neg deg ws.2.1 j (i * ws.1 + k * ws.2.2) (c i · k)
    else put neg deg ws.2.2 k (i * ws.1 + j * ws.2.1) (c i j ·)
  refine ⟨fun i j k => if i ≤ N ∧ j ≤ N ∧ k ≤ N then d i j k else 0, fun i j k => ?_, ?_⟩
  · rw [Cube.got_build]
    dsimp only
    by_cases b : i ≤ N ∧ j ≤ N ∧ k ≤ N
    · rw [ite_eq_left b, ite_eq_left b]
      simp only [d]
      split_ifs
      · exact holds_placed fun x => hc x j k
      · exact holds_placed fun x => hc i x k
      · exact holds_placed fun x => hc i j x
    · rw [ite_eq_right b, ite_eq_right b]; exact Cube.holds_zero.2 rfl
  · have e : Cube.val N (fun i j k => if i ≤ N ∧ j ≤ N ∧ k ≤ N then d i j k else 0) u = Cube.val N d u := by
      refine sum_congr rfl fun i hi => congrArg _ (sum_congr rfl fun j hj => congrArg _ (sum_congr rfl fun k hk => ?_))
      simp only [mem_range, Nat.lt_succ_iff] at hi hj hk
      dsimp only
      rw [ite_eq_left ⟨hi, hj, hk⟩]
    rw [Cube.build_n, e]
    change _ * weigh N c _ _ _ = weigh N d (u.x ^ ·) (u.y ^ ·) (u.z ^ ·)
    unfold clear at hu ⊢
    unfold distant
    simp only [d]
    split_ifs at hu ⊢ with a0 a1
    · rw [weigh_first, weigh_first]
      exact (sum_distant hw.1 lN hu.ne' fun i j k h => h.elim (fun h => top i j k (by omega)) fun h => low i j k (.inl h)).symm
    · rw [weigh_second, weigh_second]
      exact (sum_distant (c := fun j i k => c i j k) hw.2.1 lN hu.ne' fun j i k h =>
        h.elim (fun h => top i j k (by omega)) fun h => low i j k (.inr (.inl h))).symm
    · exact (sum_distant (c := fun k i j => c i j k) hw.2.2 lN hu.ne' fun k i j h =>
        h.elim (fun h => top i j k (by omega)) fun h => low i j k (.inr (.inr h))).symm

/-! ### Surfaces far away -/

/-- The values of a surface over two kinds of number are related. -/
theorem parts_alike {α β : Type} [Arith α] [Arith β] {R : α → β → Prop} (h : Alike R) {s : Surf} (hs : s.Fit) {p : V3 α} {q : V3 β} (k : p.Rel R q) :
    List.Forall₂ R (Surf.parts s p).2 (Surf.parts s q).2 := by
  have v := h.poly hs k
  cases s with
  | cone c a k2 => exact .cons v (.cons (h.dot (h.of3 hs.2.1) (h.sub3 k (h.of3 hs.1))) .nil)
  | torus c a R r => exact .cons v (.cons (h.twice hs.1 hs.2.2.1 hs.2.2.2 k) .nil)
  | wall c x y w => exact .cons v (.cons (h.flat hs.2.1 hs.2.2.1 (h.sub3 k (h.of3 hs.1))).1 .nil)
  | spun c a g =>
    have t := h.turning hs.2.1 hs.2.2 (h.sub3 k (h.of3 hs.1))
    exact .cons v (.cons t.1 (.cons t.2.1 .nil))
  | lathe c a o g w b =>
    have t := h.lathed hs.2.1 hs.2.2.1 hs.2.2.2.1 hs.2.2.2.2.1 hs.2.2.2.2.2 (h.sub3 k (h.of3 hs.1))
    exact .cons v (.cons t.1 (.cons t.2.1 (.cons (h.sub (h.mul t.2.2.2.2 t.2.2.2.2) (h.mul (h.mul t.2.2.2.1 t.2.2.2.1) t.2.2.1))
      (.cons t.2.2.2.1 (.cons t.2.2.2.2 .nil)))))
  | husk c u w x long s =>
    have t := h.husked (long := long) hs.2.1 hs.2.2.1 hs.2.2.2.1 hs.2.2.2.2 (h.sub3 k (h.of3 hs.1))
    exact .cons t.1 (.cons t.2.1 (.cons t.2.2.1 (.cons t.2.2.2.1 .nil)))
  | eave c u w a =>
    have t := h.eaved hs.2.1 hs.2.2.1 hs.2.2.2 (h.sub3 k (h.of3 hs.1))
    exact .cons t.1.1 (.cons t.1.2.1 (.cons t.1.2.2.1 (.cons t.1.2.2.2.1 (.cons t.2 .nil))))
  | plate c u w s =>
    have t := h.plated hs.2.1 hs.2.2.1 hs.2.2.2 (h.sub3 k (h.of3 hs.1))
    exact .cons t.1.1 (.cons t.1.2.1 (.cons t.1.2.2.1 (.cons t.1.2.2.2.1 (.cons t.2 .nil))))
  | bead c u w a outer =>
    have t := h.beaded hs.2.1 hs.2.2.1 hs.2.2.2 (h.sub3 k (h.of3 hs.1))
    exact .cons t.1.1 (.cons t.1.2.1 (.cons t.1.2.2.1 (.cons t.1.2.2.2.1 (.cons t.2.1 (.cons t.2.2.1 (.cons t.2.2.2.1 .nil))))))
  | _ => exact .cons v .nil

/-- Polynomials that hold the values of a surface, each changed in a way that multiplies the numbers it holds by a number above zero, have
the signs of the values. -/
theorem sheet_shows {P : Cube Iv → Cube Iv} {y u : V3 ℝ} (hu : Linear.Within u)
    (hP : ∀ {p r}, Cube.Holds y p r → ∃ s : ℝ, 0 < s ∧ Cube.Holds u (P p) (s * r)) {s : Surf} {q : V3 ℝ} {l : List (Cube Iv)}
    (rel : List.Forall₂ (Cube.Holds y) l (Surf.parts s q).2) :
    Sheet.Shows ⟨(Surf.parts s q).1, l.map fun c => .ofCube (P c)⟩ u (values s q) := fun i p e => by
  simp only [List.getElem?_map, Option.map_eq_some_iff] at e
  obtain ⟨c, e, rfl⟩ := e
  have h : Cube.Holds y c (values s q i) := by
    obtain ⟨l, e⟩ := List.getElem?_eq_some_iff.1 e
    have := List.Forall₂.get rel l (rel.length_eq ▸ l)
    simp only [List.get_eq_getElem] at this
    rw [e] at this
    rwa [values, List.getElem?_eq_getElem (rel.length_eq ▸ l), Option.getD_some]
  obtain ⟨m, m0, h⟩ := hP h
  obtain ⟨n, n0, h⟩ := Poly.near_ofCube hu h
  exact ⟨n * (m * values s q i), by rw [← neg_pos, ← mul_neg, ← mul_neg, mul_pos_iff_of_pos_left n0, mul_pos_iff_of_pos_left m0, neg_pos],
    by rw [mul_pos_iff_of_pos_left n0, mul_pos_iff_of_pos_left m0], h⟩

/-- So they tell its side. -/
theorem sheet_of {P : Cube Iv → Cube Iv} {y u : V3 ℝ} (hu : Linear.Within u)
    (hP : ∀ {p r}, Cube.Holds y p r → ∃ s : ℝ, 0 < s ∧ Cube.Holds u (P p) (s * r)) {s : Surf} (hs : s.Fit) {q : V3 ℝ} {l : List (Cube Iv)}
    (rel : List.Forall₂ (Cube.Holds y) l (Surf.parts s q).2) :
    Sheet.At ⟨(Surf.parts s q).1, l.map fun c => .ofCube (P c)⟩ u (s.sideAt q ≤ 0) := (sheet_shows hu hP rel).at_ (parts_tell hs q)

/-- The polynomials of a surface, changed in such a way, tell its side. -/
theorem sheet_at {P : Cube Iv → Cube Iv} {y u : V3 ℝ} (hu : Linear.Within u)
    (hP : ∀ {p r}, Cube.Holds y p r → ∃ s : ℝ, 0 < s ∧ Cube.Holds u (P p) (s * r)) (alike : Alike (Cube.Holds y)) {s : Surf} (hs : s.Fit)
    {p : V3 (Cube Iv)} {q : V3 ℝ} (k : p.Rel (Cube.Holds y) q) :
    Sheet.At ⟨(Surf.parts s p).1, (Surf.parts s p).2.map fun c => .ofCube (P c)⟩ u (s.sideAt q ≤ 0) := by
  rw [parts_kind s p q]
  exact sheet_of hu hP hs (parts_alike alike hs k)

theorem coord_spec {a : ℕ} {mid half : ℚ} {y : V3 ℝ} :
    Cube.Holds y (Cube.coord a mid half) (mid + half * (if a = 0 then y.x else if a = 1 then y.y else y.z)) := by
  refine ⟨fun i j k => if i ≤ 1 ∧ j ≤ 1 ∧ k ≤ 1 then (if i + j + k = 0 then (mid : ℝ) else
    if i + j + k = 1 ∧ (if a = 0 then i else if a = 1 then j else k) = 1 then half else 0) else 0, fun i j k => ?_, ?_⟩
  · rw [Cube.coord, Cube.got_build]
    dsimp only
    by_cases b : i ≤ 1 ∧ j ≤ 1 ∧ k ≤ 1
    · rw [ite_eq_left b, ite_eq_left b]
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      by_cases c : i + j + k = 0
      · rw [ite_eq_left c, ite_eq_left c]; exact Iv.holds_ofRat _
      · rw [ite_eq_right c, ite_eq_right c]
        by_cases l : i + j + k = 1 ∧ (if a = 0 then i else if a = 1 then j else k) = 1
        · rw [ite_eq_left l, ite_eq_left l]; exact Iv.holds_ofRat _
        · rw [ite_eq_right l, ite_eq_right l]; exact Cube.holds_zero.2 rfl
    · rw [ite_eq_right b, ite_eq_right b]; exact Cube.holds_zero.2 rfl
  · change _ = Cube.val 1 _ y
    by_cases a0 : a = 0
    · simp [Cube.val, sum_range_succ, a0]; ring
    · by_cases a1 : a = 1
      · simp [Cube.val, sum_range_succ, a1]; ring
      · simp [Cube.val, sum_range_succ, a0, a1]; ring

/-- A point outside a box with a size along each axis is outside the cell from -1 to 1 in the coordinates of the box. -/
theorem across_spec {b : Box} (hb : b.solid = true) {q : R3} (h : q ∉ b.closed) :
    ∃ y, (across b).Rel (Cube.Holds y) (V3.at_ q) ∧ ¬ Linear.Within y := by
  simp only [Box.solid, Bool.and_eq_true, decide_eq_true_eq] at hb
  obtain ⟨⟨h1, h2⟩, h3⟩ := hb
  have p : ∀ {lo hi : ℚ}, lo < hi → (0 : ℝ) < ((hi - lo) / 2 : ℚ) := fun l => by
    have : (0 : ℚ) < _ := div_pos (sub_pos.2 l) two_pos
    exact_mod_cast this
  let c := fun (lo hi : ℚ) (x : ℝ) => (x - ((lo + hi) / 2 : ℚ)) / ((hi - lo) / 2 : ℚ)
  have e : ∀ {lo hi : ℚ}, lo < hi → ∀ x : ℝ, (((lo + hi) / 2 : ℚ) : ℝ) + ((hi - lo) / 2 : ℚ) * c lo hi x = x := fun l x => by
    simp only [c]; rw [mul_div_cancel₀ _ (p l).ne']; ring
  have i : ∀ {lo hi : ℚ}, lo < hi → ∀ x : ℝ, |c lo hi x| ≤ 1 → Iv.Holds ⟨lo, hi⟩ x := fun {lo hi} l x h => by
    rw [abs_le] at h
    have l' := p l
    have m := e l x
    push_cast at l' m
    constructor
    · change (lo : ℝ) ≤ x; nlinarith
    · change x ≤ (hi : ℝ); nlinarith
  refine ⟨⟨c b.lo.1 b.hi.1 (q 0), c b.lo.2.1 b.hi.2.1 (q 1), c b.lo.2.2 b.hi.2.2 (q 2)⟩, ⟨?_, ?_, ?_⟩, fun w => h ⟨i h1 _ w.1, i h2 _ w.2.1, i h3 _ w.2.2⟩⟩
  · have := coord_spec (a := 0) (mid := (b.lo.1 + b.hi.1) / 2) (half := (b.hi.1 - b.lo.1) / 2)
      (y := ⟨c b.lo.1 b.hi.1 (q 0), c b.lo.2.1 b.hi.2.1 (q 1), c b.lo.2.2 b.hi.2.2 (q 2)⟩)
    simp only [ite_true, e h1] at this; exact this
  · have := coord_spec (a := 1) (mid := (b.lo.2.1 + b.hi.2.1) / 2) (half := (b.hi.2.1 - b.lo.2.1) / 2)
      (y := ⟨c b.lo.1 b.hi.1 (q 0), c b.lo.2.1 b.hi.2.1 (q 1), c b.lo.2.2 b.hi.2.2 (q 2)⟩)
    simp only [one_ne_zero, ite_true, ite_false, e h2] at this; exact this
  · have := coord_spec (a := 2) (mid := (b.lo.2.2 + b.hi.2.2) / 2) (half := (b.hi.2.2 - b.lo.2.2) / 2)
      (y := ⟨c b.lo.1 b.hi.1 (q 0), c b.lo.2.1 b.hi.2.1 (q 1), c b.lo.2.2 b.hi.2.2 (q 2)⟩)
    simp only [show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ite_false, e h3] at this; exact this

/-! ### The six cells -/

theorem root {y : ℝ} {w : ℕ} (hw : 0 < w) : ∃ s : ℝ, 0 ≤ s ∧ s ^ w = |y| :=
  ⟨|y| ^ ((w : ℝ)⁻¹), Real.rpow_nonneg (abs_nonneg _) _, Real.rpow_inv_natCast_pow (abs_nonneg _) hw.ne'⟩

/-- Each point outside the cell from -1 to 1 is far away along some axis. -/
theorem distant_covers {ws : ℕ × ℕ × ℕ} (hw : 0 < ws.1 ∧ 0 < ws.2.1 ∧ 0 < ws.2.2) {y : V3 ℝ} (h : ¬ Linear.Within y) :
    ∃ a ∈ [0, 1, 2], ∃ neg, ∃ u : V3 ℝ, Linear.Within u ∧ 0 < clear a u ∧ distant ws a neg u = y := by
  obtain ⟨s1, p1, e1⟩ := root (y := y.x) hw.1
  obtain ⟨s2, p2, e2⟩ := root (y := y.y) hw.2.1
  obtain ⟨s3, p3, e3⟩ := root (y := y.z) hw.2.2
  -- The largest of the three, and its inverse.
  obtain ⟨T, l1, l2, l3, m⟩ : ∃ T, s1 ≤ T ∧ s2 ≤ T ∧ s3 ≤ T ∧ (T = s1 ∨ T = s2 ∨ T = s3) := by
    refine ⟨max s1 (max s2 s3), le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _), (le_max_right _ _).trans (le_max_right _ _), ?_⟩
    rcases max_choice s1 (max s2 s3) with h | h
    · exact .inl h
    · rcases max_choice s2 s3 with g | g
      · exact .inr (.inl (h.trans g))
      · exact .inr (.inr (h.trans g))
  have T1 : 1 < T := by
    by_contra c
    have c := not_lt.1 c
    exact h ⟨e1 ▸ pow_le_one₀ p1 (l1.trans c), e2 ▸ pow_le_one₀ p2 (l2.trans c), e3 ▸ pow_le_one₀ p3 (l3.trans c)⟩
  have T0 : 0 < T := by linarith
  have i0 : 0 < T⁻¹ := inv_pos.2 T0
  have small : |T⁻¹| ≤ 1 := by rw [abs_of_pos i0]; exact inv_le_one_of_one_le₀ T1.le
  have le : ∀ {y s : ℝ} {w : ℕ}, 0 ≤ s → s ≤ T → s ^ w = |y| → |y * T⁻¹ ^ w| ≤ 1 := fun {y s w} s0 l e => by
    rw [abs_mul, ← e, abs_of_pos (pow_pos i0 _), ← mul_pow]
    exact pow_le_one₀ (mul_nonneg s0 i0.le) (by rw [← div_eq_mul_inv, div_le_one T0]; exact l)
  have back : ∀ (y : ℝ) (w : ℕ), y * T⁻¹ ^ w / T⁻¹ ^ w = y := fun y w => mul_div_cancel_right₀ _ (pow_pos i0 _).ne'
  have own : ∀ {y : ℝ} {w : ℕ}, T ^ w = |y| → unit (decide (y < 0)) / T⁻¹ ^ w = y := fun {y w} e => by
    rw [inv_pow, div_inv_eq_mul, e]
    by_cases n : y < 0
    · simp [unit, n, abs_of_neg n]
    · simp [unit, n, abs_of_nonneg (not_lt.1 n)]
  rcases m with rfl | rfl | rfl
  · exact ⟨0, by simp, decide (y.x < 0), ⟨T⁻¹, y.y * T⁻¹ ^ ws.2.1, y.z * T⁻¹ ^ ws.2.2⟩, ⟨small, le p2 l2 e2, le p3 l3 e3⟩, i0,
      by simp only [distant, ite_true, back, own e1]⟩
  · exact ⟨1, by simp, decide (y.y < 0), ⟨y.x * T⁻¹ ^ ws.1, T⁻¹, y.z * T⁻¹ ^ ws.2.2⟩, ⟨le p1 l1 e1, small, le p3 l3 e3⟩, i0,
      by simp only [distant, ite_true, ite_false, one_ne_zero, back, own e2]⟩
  · exact ⟨2, by simp, decide (y.z < 0), ⟨y.x * T⁻¹ ^ ws.1, y.y * T⁻¹ ^ ws.2.1, T⁻¹⟩, ⟨le p1 l1 e1, le p2 l2 e2, small⟩, i0,
      by simp only [distant, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ite_false, back, own e3]⟩

theorem real_half : Tight.real (Tight.one / 2) = 1 / 2 := by
  have : (Tight.one / 2 : ℤ) = 2 ^ 99 := by decide +kernel
  rw [Tight.real, this, Tight.one, Tight.bits]; norm_num

theorem half_fits : (0 : ℤ) ≤ Tight.one / 2 ∧ |Tight.one / 2| + Tight.one / 2 ≤ Tight.one ∧ |-(Tight.one / 2)| + Tight.one / 2 ≤ Tight.one := by decide +kernel

/-- Half of the cell from -1 to 1 along an axis is the part from 0 to 1. -/
theorem into_half {a : ℕ} {u : V3 ℝ} (hu : Linear.Within u) (h : 0 < clear a u) :
    ∃ v, Linear.Within v ∧ Poly.into a (Tight.one / 2) (Tight.one / 2) v = u := by
  have s : ∀ {x : ℝ}, 0 < x → |x| ≤ 1 → |2 * x - 1| ≤ 1 := fun p h => by
    rw [abs_le] at *; constructor <;> linarith [h.2]
  have e : ∀ x : ℝ, 1 / 2 + 1 / 2 * (2 * x - 1) = x := fun x => by ring
  unfold clear at h
  unfold Poly.into
  rw [real_half]
  split_ifs at h ⊢
  · exact ⟨⟨2 * u.x - 1, u.y, u.z⟩, ⟨s h hu.1, hu.2⟩, by simp only [e]⟩
  · exact ⟨⟨u.x, 2 * u.y - 1, u.z⟩, ⟨hu.1, s h hu.2.1, hu.2.2⟩, by simp only [e]⟩
  · exact ⟨⟨u.x, u.y, 2 * u.z - 1⟩, ⟨hu.1, hu.2.1, s h hu.2.2⟩, by simp only [e]⟩

/-- Each point of a cell is in one of its halves. -/
theorem halves_cover (a : ℕ) {u : V3 ℝ} (hu : Linear.Within u) :
    ∃ v, Linear.Within v ∧ (Poly.into a (-(Tight.one / 2)) (Tight.one / 2) v = u ∨ Poly.into a (Tight.one / 2) (Tight.one / 2) v = u) := by
  have n : Tight.real (-(Tight.one / 2)) = -(1 / 2) := by rw [← real_half]; simp [Tight.real, neg_div]
  have s : ∀ {x : ℝ}, |x| ≤ 1 → ∃ y, |y| ≤ 1 ∧ (-(1 / 2) + 1 / 2 * y = x ∨ 1 / 2 + 1 / 2 * y = x) := fun {x} h => by
    rw [abs_le] at h
    rcases le_total x 0 with g | g
    · exact ⟨2 * x + 1, abs_le.2 ⟨by linarith, by linarith⟩, .inl (by ring)⟩
    · exact ⟨2 * x - 1, abs_le.2 ⟨by linarith, by linarith⟩, .inr (by ring)⟩
  unfold Poly.into
  rw [n, real_half]
  split_ifs
  · obtain ⟨y, l, e⟩ := s hu.1
    exact ⟨⟨y, u.y, u.z⟩, ⟨l, hu.2⟩, e.imp (fun e => by simp only [e]) fun e => by simp only [e]⟩
  · obtain ⟨y, l, e⟩ := s hu.2.1
    exact ⟨⟨u.x, y, u.z⟩, ⟨hu.1, l, hu.2.2⟩, e.imp (fun e => by simp only [e]) fun e => by simp only [e]⟩
  · obtain ⟨y, l, e⟩ := s hu.2.2
    exact ⟨⟨u.x, u.y, y⟩, ⟨hu.1, hu.2.1, l⟩, e.imp (fun e => by simp only [e]) fun e => by simp only [e]⟩

/-- Some point of the cell is in what is left of the recipe there. -/
def Item.Live (x : Item) : Prop := ∃ u, Linear.Within u ∧ ∃ f, AllAt x.sheets u f ∧ x.tree.eval f = true

/-- If the solid has a point outside the box made larger, one of the six cells has a point of it. -/
theorem outside_live {ws : ℕ × ℕ × ℕ} (hw : 0 < ws.1 ∧ 0 < ws.2.1 ∧ 0 < ws.2.2) {s : Solid} (hs : s.Fit) {b : Box} (hb : b.widened.solid = true)
    (h : ¬ In s b) : ∃ x ∈ outside ws s b, x.Live := by
  obtain ⟨q, hq, out⟩ := Set.not_subset.1 h
  obtain ⟨y, hy, ny⟩ := across_spec hb out
  obtain ⟨a, ha, neg, u, hu, cu, e⟩ := distant_covers hw ny
  obtain ⟨v, hv, ev⟩ := into_half hu cu
  subst e
  have tree := (treeOf_spec q s #[]).2 _ fun _ _ h => h
  refine ⟨⟨(treeOf s #[]).1, ((treeOf s #[]).2.map fun s => Surf.parts s (across b.widened)).map fun (k, l) =>
    some (Sheet.moved ⟨k, l.map fun q => .ofCube (far ws a neg q)⟩ a (Tight.one / 2) (Tight.one / 2))⟩, ?_, v, hv, sides (treeOf s #[]).2 (V3.at_ q), ?_, tree.2 hq⟩
  · unfold outside
    simp only [List.mem_flatMap, List.mem_map]
    exact ⟨a, ha, neg, by cases neg <;> simp, rfl⟩
  · intro i S eS
    simp only [Array.getElem?_map, Option.map_map, Option.map_eq_some_iff, Function.comp, Option.some.injEq] at eS
    obtain ⟨σ, eσ, rfl⟩ := eS
    refine Sheet.At.moved half_fits.1 half_fits.2.1 hv ?_
    rw [ev, sides_eq eσ]
    have fit : σ.Fit := treeOf_fit hs (by simp) σ (Array.mem_of_getElem? eσ)
    exact sheet_at (P := fun q => far ws a neg q) hu (fun h => holds_far hw cu h) (cube_alike _) fit hy

/-! ### The search -/

/-- What a step looks at keeps a point of the solid that a cell has. -/
def Look.Good (l : Look) (claim : Prop) : Prop :=
  l.s.Fit ∧ l.b.widened.solid = true ∧ (∀ w ∈ l.ws, 0 < w.1 ∧ 0 < w.2.1 ∧ 0 < w.2.2) ∧ (In l.s l.b → claim) ∧
    (¬ In l.s l.b → ∀ now next, l.cells = some (now, next) → ∃ x ∈ now ++ next, x.Live)

/-- What is left to do shows the claim: if nothing is left, it is true. -/
def Plan.Shows : Plan → Prop → Prop
  | .yes, claim => claim
  | .no _, _ => True
  | .look l, claim => l.Good claim
  | .both p q, claim => ∃ a b, p.Shows a ∧ q.Shows b ∧ (a → b → claim)
  | .either p q, claim => p.Shows claim ∧ q.Shows claim

theorem looked_shows {l : Look} {claim : Prop} (h : l.Good claim) : (Plan.looked l).Shows claim := by
  obtain ⟨fit, solid, pos, gives, live⟩ := h
  obtain ⟨s, b, work, left, ws, cells, numbers⟩ := l
  dsimp only at fit solid pos gives live
  rcases ws with _ | ⟨w, ws⟩
  · rcases cells with _ | ⟨_ | _, _ | _⟩ <;> trivial
  rcases cells with _ | ⟨_ | ⟨x, now⟩, next⟩
  · refine ⟨fit, solid, pos, gives, fun no now next e => ?_⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e)
    simpa using outside_live (pos w (by simp)) fit solid no
  · rcases next with _ | ⟨y, next⟩
    · change claim
      by_contra c
      obtain ⟨x, m, -⟩ := live (fun h => c (gives h)) _ _ rfl
      simp at m
    · refine ⟨fit, solid, pos, gives, fun no now next' e => ?_⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e)
      simpa using live no _ _ rfl
  · rcases left with _ | left
    · exact ⟨fit, solid, fun v m => pos v (by simp [m]), gives, fun _ _ _ e => by cases e⟩
    · have key : x.Live → ∃ u, Linear.Within u ∧ ∃ f, AllAt (told x.tree x.sheets).2 u f ∧ (told x.tree x.sheets).1.eval f = true := by
        rintro ⟨u, hu, f, at_, e⟩
        have t := told_spec hu at_ (tree := x.tree)
        exact ⟨u, hu, f, t.2, t.1.trans e⟩
      revert key
      unfold Plan.looked
      dsimp only
      generalize told x.tree x.sheets = z
      obtain ⟨tree, sheets⟩ := z
      dsimp only
      intro key
      split
      · refine ⟨fit, solid, pos, gives, fun no now' next' e => ?_⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e)
        obtain ⟨y, m, ly⟩ := live no _ _ rfl
        rcases List.mem_cons.1 m with rfl | m
        · obtain ⟨u, -, f, -, e⟩ := key ly
          simp [Tree.eval] at e
        · exact ⟨y, m, ly⟩
      · trivial
      · refine ⟨fit, solid, pos, gives, fun no now' next' e => ?_⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e)
        obtain ⟨y, m, ly⟩ := live no _ _ rfl
        rcases List.mem_cons.1 m with rfl | m
        · obtain ⟨u, hu, f, at_, e⟩ := key ly
          obtain ⟨v, hv, h⟩ := halves_cover (steepest ⟨tree, sheets⟩) hu
          rcases h with h | h
          · exact ⟨⟨tree, sheets.map (·.map (·.moved (steepest ⟨tree, sheets⟩) (-(Tight.one / 2)) (Tight.one / 2)))⟩, by simp, v, hv, f,
              AllAt.moved half_fits.1 half_fits.2.2 hv (h ▸ at_), e⟩
          · exact ⟨⟨tree, sheets.map (·.map (·.moved (steepest ⟨tree, sheets⟩) (Tight.one / 2) (Tight.one / 2)))⟩, by simp, v, hv, f,
              AllAt.moved half_fits.1 half_fits.2.1 hv (h ▸ at_), e⟩
        · refine ⟨y, ?_, ly⟩
          rcases List.mem_append.1 m with m | m
          · exact List.mem_append_left _ m
          · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m))

/-- What shows a claim shows one that follows from it. -/
theorem Plan.Shows.weaken : ∀ {p : Plan} {a b : Prop}, p.Shows a → (a → b) → p.Shows b
  | .yes, _, _, h, k => k h
  | .no _, _, _, _, _ => trivial
  | .look _, _, _, ⟨f, w, p, gives, live⟩, k => ⟨f, w, p, k ∘ gives, live⟩
  | .both _ _, _, _, ⟨a, b, ha, hb, h⟩, k => ⟨a, b, ha, hb, fun x y => k (h x y)⟩
  | .either _ _, _, _, h, k => ⟨h.1.weaken k, h.2.weaken k⟩

theorem step_shows : ∀ {p : Plan} {claim : Prop}, p.Shows claim → p.step.Shows claim
  | .yes, _, h | .no _, _, h => h
  | .look _, _, h => looked_shows h
  | .both p q, claim, ⟨a, b, ha, hb, h⟩ => by
    have i := step_shows ha
    cases p with
    | yes => exact hb.weaken (h ha)
    | no x => trivial
    | _ => exact ⟨a, b, i, hb, h⟩
  | .either p q, claim, ⟨ha, hb⟩ => by
    have i := step_shows ha
    cases p with
    | yes => exact ha
    | no x => exact hb
    | _ => exact ⟨i, hb⟩

theorem advance_shows : ∀ (n : ℕ) {p : Plan} {claim : Prop}, p.Shows claim → (p.advance n).Shows claim
  | 0, _, _, h => h
  | n + 1, p, _, h => by
    unfold Plan.advance
    split
    · exact h
    · exact h
    · exact advance_shows n (step_shows h)

/-! ### What the search starts with -/

theorem widened_solid {b : Box} (h : b.solid = true) : b.widened.solid = true := by
  simp only [Box.solid, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨a, b⟩, c⟩ := h
  simp only [Box.solid, Box.widened, Bool.and_eq_true]
  refine ⟨⟨decide_eq_true ?_, decide_eq_true ?_⟩, decide_eq_true ?_⟩ <;> linarith

theorem begin_shows (work : ℕ) {s : Solid} (hs : s.Fit) {b : Box} (hb : b.solid = true) : (Plan.begin work s b).Shows (In s b) := by
  refine ⟨hs, widened_solid hb, ?_, id, fun _ _ _ e => by cases e⟩
  have : ∀ w ∈ (1, 1, 1) :: weights, 0 < w.1 ∧ 0 < w.2.1 ∧ 0 < w.2.2 := by decide
  intro w m
  refine this w ?_
  dsimp only at m
  split_ifs at m
  · exact m
  · simp at m; simp [m]

theorem inside_closed {a b : Box} (h : Plan.inside a b = true) : a.widened.closed ⊆ b.widened.closed := by
  simp only [Plan.inside, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  have k : ∀ {l l' u u' : ℚ} {x : ℝ}, l' ≤ l → u ≤ u' → Iv.Holds ⟨l - (u - l) / 16, u + (u - l) / 16⟩ x →
      Iv.Holds ⟨l' - (u' - l') / 16, u' + (u' - l') / 16⟩ x := fun {l l' u u' x} hl hu h => by
    have a : l' - (u' - l') / 16 ≤ l - (u - l) / 16 := by linarith
    have b : u + (u - l) / 16 ≤ u' + (u' - l') / 16 := by linarith
    exact ⟨le_trans (by exact_mod_cast a) h.1, h.2.trans (by exact_mod_cast b)⟩
  exact fun p m => ⟨k h1 h4 m.1, k h2 h5 m.2.1, k h3 h6 m.2.2⟩

theorem alone_shows (work : ℕ) {s : Solid} (hs : s.Fit) {b : Box} (hb : b.solid = true) : (Plan.alone work b s).Shows (In s b) := by
  unfold Plan.alone
  split
  · rename_i o' _
    dsimp only
    generalize (if Plan.inside (roomy o') b then roomy o' else o') = o
    split_ifs with h
    · simp only [Bool.and_eq_true] at h
      refine ⟨?_, begin_shows work hs hb⟩
      obtain ⟨f, w, p, gives, live⟩ := begin_shows (work / 2) hs h.1.1
      exact ⟨f, w, p, fun k => (gives k).trans (inside_closed h.2), live⟩
    · exact begin_shows work hs hb
  · exact begin_shows work hs hb

theorem parts_shows (work : ℕ) {b : Box} (hb : b.solid = true) : ∀ {s : Solid}, s.Fit → (Plan.parts work b s).Shows (In s b)
  | .prim _ _, h => alone_shows work h hb
  | .refused _, _ => Set.empty_subset _
  | .note _ s, h => parts_shows work hb (s := s) h
  | .union x y, h => ⟨_, _, parts_shows work hb (s := x) h.1, parts_shows work hb (s := y) h.2, Set.union_subset⟩
  | .inter x y, h => ⟨(parts_shows work hb (s := x) h.1).weaken Set.inter_subset_left.trans,
      (parts_shows work hb (s := y) h.2).weaken Set.inter_subset_right.trans, alone_shows work h hb⟩
  | .diff x _, h => ⟨(parts_shows work hb (s := x) h.1).weaken Set.sdiff_subset.trans, alone_shows work h hb⟩

theorem of_shows (work : ℕ) {s : Solid} (hs : s.Fit) (b : Box) : (Plan.of work s b).Shows (In s b) := by
  unfold Plan.of
  split_ifs with h
  · exact ⟨parts_shows _ h hs, begin_shows work hs h⟩
  · trivial

end Held

/-- If the kernel shows that the solid `s` lies in the box `b` made larger by a sixteenth of its size on each side, then each point
of the solid does. Nothing is asked of the recipe, of the boxes in it, or of `b`. -/
theorem Solid.heldBy_spec {work : ℕ} {s : Solid} {b : Box} (h : s.heldBy work b = true) : s.body ⊆ b.widened.closed := by
  unfold Solid.heldBy at h
  rw [Bool.and_eq_true, Option.isNone_iff_eq_none] at h
  have k := Held.advance_shows (4 * work) (Held.of_shows work (Solid.fit_of_no h.1) b)
  have h := h.2
  split at h
  · rename_i e; rw [e] at k; exact k
  · cases h

end LeanKernel
