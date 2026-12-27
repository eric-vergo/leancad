import Proofs.Crosses
import Proofs.Parts
import Examples.DialFont
import Proofs.DialCell

/-!
# The aperture preserves the formula outlines

The unbounded vertical extrusion already lies over the aperture before the reading
prism supplies the floor and ceiling. In particular clipping changes no horizontal
section through the relief.

Authors: Eric Vergo and GPT-6.3 Astra
-/

namespace LeanKernel.Dial

/-- Every point of the extrusion lies over the aperture, before clipping. -/
def ColumnsInside : Prop :=
  ∀ k : Fin 10, InCell (Numerals.columns k.val.digitChar)

/-- Reading the relief and reading the untrimmed extrusion give identical sections. -/
def FormulaUntrimmed : Prop :=
  ∀ (k : Fin 10) (z : ℝ), 0 ≤ z → z ≤ 1 →
    sectionAt (formula k.val.digitChar) z = sectionAt (Numerals.columns k.val.digitChar) z

namespace Numerals

private noncomputable def pos (p : Point) : ℝ × ℝ :=
  ((p.1 : ℝ) / 1000, ((p.2 : ℝ) - 640) / 1000)

private def det (a b c : Point) : Int :=
  (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)

private theorem cross_eq (a b c : Point) :
    cross2 (pos a) (pos b) (pos c) = (det a b c : ℝ) / 1000000 := by
  simp [pos, cross2, det]
  ring

private def inside (p : Point) : Bool :=
  decide (0 ≤ p.1 ∧ p.1 ≤ 1000 ∧ -360 ≤ p.2 ∧ p.2 ≤ 1640)

private theorem aperture_pos {p : Point} (h : inside p) : aperture (pos p) := by
  unfold inside at h
  obtain ⟨a, b, c, d⟩ := of_decide_eq_true h
  have A : (0 : ℝ) ≤ p.1 := by exact_mod_cast a
  have B : (p.1 : ℝ) ≤ 1000 := by exact_mod_cast b
  have C : (-360 : ℝ) ≤ p.2 := by exact_mod_cast c
  have D : (p.2 : ℝ) ≤ 1640 := by exact_mod_cast d
  simp only [aperture, pos, abs_le]
  exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

private theorem left_of_mem {a b : Point} {q : Space}
    (hq : q ∈ (left a b).1.points) : 0 ≤ cross2 (pos a) (pos b) (q 0, q 1) := by
  let n := vec (.ofRat (b.2 - a.2 : Int)) (.ofRat (a.1 - b.1 : Int)) 0
  let h := (b.2 - a.2) * a.1 + (a.1 - b.1) * (a.2 - 640)
  have e : n.real.dot (coords q) - (Surd.ofRat (h / 1000 : Rat)).val ≤ 0 :=
    (Solid.sign_le _).mp hq
  simp [n, h, V3.real, V3.dot, vec, coords, Surd.val_ofRat, Surd.val_nil] at e
  simp only [cross2, pos]
  linarith

private def convexCheck (ps : List Point) : Bool :=
  ps.all inside &&
    ((Solid.sides ps).all fun s => ps.all fun c => decide (0 ≤ det s.1 s.2 c)) &&
    ps.any fun a => ps.any fun b => ps.any fun c => decide (0 < det a b c)

private theorem pillar_inside {ps : List Point} (h : convexCheck ps) : InCell (pillar ps) := by
  intro q hq
  simp only [convexCheck, Bool.and_eq_true, List.all_eq_true, List.any_eq_true,
    decide_eq_true_eq] at h
  obtain ⟨⟨box, turn⟩, a, ha, b, hb, c, hc, hpos⟩ := h
  have conv : ∀ s ∈ Solid.sides ps, ∀ r ∈ ps, 0 ≤ cross2 (pos s.1) (pos s.2) (pos r) := by
    intro s hs r hr
    rw [cross_eq]
    exact div_nonneg (by exact_mod_cast turn s hs r hr) (by norm_num)
  have ne : cross2 (pos a) (pos b) (pos c) ≠ 0 := by
    rw [cross_eq]
    exact (div_pos (by exact_mod_cast hpos) (by norm_num)).ne'
  have hy : ∀ s ∈ Solid.sides ps, 0 ≤ cross2 (pos s.1) (pos s.2) (q 0, q 1) := by
    intro s hs
    apply left_of_mem
    exact hq (left s.1 s.2) (List.mem_map.mpr ⟨s, hs, rfl⟩)
  have bound := @convex_below Point ps pos (q 0, q 1) conv ⟨a, ha, b, hb, c, hc, ne⟩ hy
  have A := bound (α := -1) (β := 0) (M := 0) fun p hp => by
    linarith [(aperture_pos (box p hp)).1.1]
  have B := bound (α := 1) (β := 0) (M := 1) fun p hp => by
    linarith [(aperture_pos (box p hp)).1.2]
  have C := bound (α := 0) (β := -1) (M := 1) fun p hp => by
    linarith [(abs_le.mp (aperture_pos (box p hp)).2).1]
  have D := bound (α := 0) (β := 1) (M := 1) fun p hp => by
    linarith [(abs_le.mp (aperture_pos (box p hp)).2).2]
  exact ⟨⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩

/-! ### Quadratic caps -/

private def vertex (p : Point) : P3 := vec (place p).1 (place p).2 0

private theorem vertex_fit (p : Point) : (vertex p).Fit :=
  ⟨Surd.fit_ofRat _, Surd.fit_ofRat _, Surd.fit_ofRat _⟩

private noncomputable def lift2 (p : ℝ × ℝ) : V3 ℝ := ⟨p.1, p.2, 0⟩

private theorem vertex_real (p : Point) : (vertex p).real = lift2 (pos p) := by
  simp [V3.real, vertex, place, vec, Surd.val_ofRat, Surd.val_nil, lift2, pos]

private theorem parabolic_ineq {a p b : Point} {q : Space}
    (h : q ∈ (Solid.parabolic (place a) (place p) (place b)).points) :
    let A := lift2 (pos a)
    let P := lift2 (pos p)
    let B := lift2 (pos b)
    let u := (P - A).smul 2
    let w := A - P.smul 2 + B
    ofFirst A u w (coords q) ^ 2 ≤ ofSecond A u w (coords q) := by
  let u := (vertex p - vertex a).smul 2
  let w := vertex a - (vertex p).smul 2 + vertex b
  have side : q ∈ (Surf.trough (vertex a) u w).points := by
    simp only [Solid.parabolic] at h
    split at h
    · exact False.elim h
    · exact h (.trough (vertex a) u w, false) (List.mem_cons_self ..)
  have two : (2 : Surd).Fit := Surd.fit_ofRat 2
  have val : (2 : Surd).val = 2 :=
    (Surd.val_ofRat ((2 : ℕ) : ℚ)).trans (by norm_num)
  have hu := fit_smul two (Solid.fit_sub3 (vertex_fit p) (vertex_fit a))
  have hw := fit_add3 (Solid.fit_sub3 (vertex_fit a) (fit_smul two (vertex_fit p))) (vertex_fit b)
  have hpoly : (Surf.trough (vertex a) u w).poly (coords q) ≤ 0 := (Solid.sign_le _).mp side
  rw [trough_poly hu hw, sub_nonpos] at hpoly
  simp only [real_add, Solid.real_sub, real_smul two (vertex_fit p), real_smul two
    (Solid.fit_sub3 (vertex_fit p) (vertex_fit a)), val, vertex_real] at hpoly
  exact hpoly

/-- In the coordinates of the parabolic cylinder a cap obeys `t² ≤ v ≤ t`.
Its points are convex combinations with weights `1 - 2t + v`, `2(t - v)`, `v`. -/
private theorem cap_box {a p b : ℝ × ℝ} {q : V3 ℝ}
    (ha : aperture a) (hp : aperture p) (hb : aperture b) (turn : 0 < cross2 a b p)
    (leftSide : 0 ≤ cross2 a b (q.x, q.y))
    (insideCurve :
      let u := (lift2 p - lift2 a).smul 2
      let w := lift2 a - (lift2 p).smul 2 + lift2 b
      ofFirst (lift2 a) u w q ^ 2 ≤ ofSecond (lift2 a) u w q) :
    aperture (q.x, q.y) := by
  let u := (lift2 p - lift2 a).smul 2
  let w := lift2 a - (lift2 p).smul 2 + lift2 b
  let t := ofFirst (lift2 a) u w q
  let v := ofSecond (lift2 a) u w q
  let n : V3 ℝ := ⟨0, 0, 1⟩
  have det_eq : n.dot (u.cross w) = -2 * cross2 a b p := by
    simp [n, V3.dot, V3.cross, u, w, lift2, smul_x, smul_y, add_x, add_y, sub_x, sub_y, cross2]
    ring
  have ne : n.dot (u.cross w) ≠ 0 := by rw [det_eq]; exact mul_ne_zero (by norm_num) turn.ne'
  have rep := (across (c := lift2 a) (d := n.dot q) ne q t v).mp ⟨rfl, rfl, rfl⟩
  have X := congrArg V3.x rep
  have Y := congrArg V3.y rep
  simp only [add_x, add_y, sub_x, sub_y, smul_x, smul_y] at X Y
  simp [u, w, lift2, V3.cross, V3.dot, n, smul_x, smul_y, smul_z,
    sub_x, sub_y, sub_z, add_x, add_y, add_z] at X Y
  have side_eq : cross2 a b (q.x, q.y) = 2 * (t - v) * cross2 a b p := by
    rw [X, Y]
    simp only [cross2]
    ring
  rw [side_eq] at leftSide
  have tv : 0 ≤ t - v := by
    have := nonneg_of_mul_nonneg_left leftSide turn
    linarith
  have c : t ^ 2 ≤ v := insideCurve
  have α : 0 ≤ 1 - 2 * t + v := by nlinarith only [c, sq_nonneg (1 - t)]
  have β : 0 ≤ 2 * (t - v) := by positivity
  have γ : 0 ≤ v := (sq_nonneg t).trans c
  have bound {x y z m M : ℝ} (hx : m ≤ x ∧ x ≤ M) (hy : m ≤ y ∧ y ≤ M)
      (hz : m ≤ z ∧ z ≤ M) :
      m ≤ x + (2 * (y - x) * t + (x - y * 2 + z) * v) ∧
      x + (2 * (y - x) * t + (x - y * 2 + z) * v) ≤ M := by
    constructor
    · linarith only [mul_le_mul_of_nonneg_right hx.1 α, mul_le_mul_of_nonneg_right hy.1 β,
        mul_le_mul_of_nonneg_right hz.1 γ]
    · linarith only [mul_le_mul_of_nonneg_right hx.2 α, mul_le_mul_of_nonneg_right hy.2 β,
        mul_le_mul_of_nonneg_right hz.2 γ]
  rw [X, Y]
  constructor
  · constructor <;> linarith only [(bound ha.1 hp.1 hb.1).1, (bound ha.1 hp.1 hb.1).2]
  · apply abs_le.mpr
    have h := bound (abs_le.mp ha.2) (abs_le.mp hp.2) (abs_le.mp hb.2)
    constructor <;> linarith only [h.1, h.2]


private theorem cap_inside {a p b : Point}
    (ha : inside a) (hp : inside p) (hb : inside b) (ht : (cap a p b).1) :
    InCell (cap a p b).2 := by
  have h : decide ((b.1 - a.1) * (p.2 - a.2) > (b.2 - a.2) * (p.1 - a.1)) := ht
  have turn : 0 < cross2 (pos a) (pos b) (pos p) := by
    rw [cross_eq]
    have t : 0 < det a b p := sub_pos.mpr (of_decide_eq_true h)
    exact div_pos (by exact_mod_cast t) (by norm_num)
  simp only [cap, h, ite_true]
  intro q hq
  have side : q ∈ (left a b).1.points := hq.1 (left a b) (List.mem_cons_self ..)
  exact cap_box (q := coords q) (aperture_pos ha) (aperture_pos hp) (aperture_pos hb)
    turn (left_of_mem side) (parabolic_ineq hq.2)

/-! ### Unions and cuts -/

private theorem cuts_inside {s : Solid} (h : InCell s) (l : List Solid) :
    InCell (Solid.cuts s l) := by
  induction l generalizing s with
  | nil => exact h
  | cons b l ih => exact ih (s := s \ b) (fun q hq => h q hq.1)

private def rimCheck (c : Contour) : Bool :=
  let points := c.edges.map Edge.tip
  (c.pieces.all fun part => convexCheck (part.map fun i => points.getD i (0, 0))) &&
  (Solid.sides c.edges).all fun s => match s.2.pole with
    | none => true
    | some p => inside s.1.tip && inside p && inside s.2.tip

private theorem rim_inside {c : Contour} (h : rimCheck c) : InCell (fill false c) := by
  simp only [rimCheck, Bool.and_eq_true, List.all_eq_true] at h
  simp only [fill, List.partition_eq_filter_filter]
  apply cuts_inside
  intro q hq
  rw [Solid.points_unions] at hq
  obtain ⟨s, hs, hq⟩ := Set.mem_iUnion₂.mp hq
  rcases List.mem_append.mp hs with hf | hr
  · obtain ⟨part, hm, rfl⟩ := List.mem_map.mp hf
    exact pillar_inside (h.1 part hm) q hq
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
    obtain ⟨ht, add⟩ := List.mem_filter.mp ht
    obtain ⟨e, he, eq⟩ := List.mem_filterMap.mp ht
    have hh := h.2 e he
    cases hc : e.2.pole with
    | none => simp [hc] at eq
    | some p =>
      simp only [hc, Option.map_some, Option.some.injEq] at eq
      subst t
      simp only [hc, Bool.and_eq_true] at hh
      exact cap_inside hh.1.1 hh.1.2 hh.2 (by simpa using add) q hq

private theorem rims_checked (k : Fin 10) :
    (table k.val.digitChar).head?.any rimCheck := by
  fin_cases k <;> decide +kernel

theorem columns_inside : ColumnsInside := by
  intro k
  have h := rims_checked k
  unfold columns
  cases e : table k.val.digitChar with
  | nil => simp [e] at h
  | cons c cs =>
    rw [e] at h
    exact cuts_inside (rim_inside h) _

end Numerals

theorem formula_untrimmed : FormulaUntrimmed := by
  intro k z hz hz'
  exact section_clip (Numerals.columns_inside k) hz hz'

end LeanKernel.Dial
