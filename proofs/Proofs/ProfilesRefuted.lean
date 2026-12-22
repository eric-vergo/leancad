import Proofs.Points
import Proofs.Reported

/-!
# Statements about profiles that are false

`Spec.extrudePath` and `Spec.revolvePath` say that the point set of an outline of lines, arcs and conics, extruded or
turned, is the points over the region that the outline encloses. In this file we prove that both are false.

The kernel cuts the outline into a polygon and a cap for each arc. Where an arc bulges into the outline, its cap is
taken away, and the difference of two closed sets lacks the boundary of the second. So the points of the arc are not
in the point set, and they are in the region, which is closed. `Refuted.bitten` is a square of which an arc bites the
top side, extruded, and `Refuted.turnedBite` is such a square turned about an axis.

The volume the kernel reports for these two recipes is right, as the points that are missing have no volume. The
statements about the regularized point set, `Spec.extrudePathRegular` and `Spec.revolvePathRegular`, leave such points
out of account. They are goals.

## Main statements

* `LeanKernel.Refuted.not_extrudePath`, `LeanKernel.Refuted.not_revolvePath`: the two statements are false.

## Tags

specification, counterexample, extrusion, solid of revolution
-/

open Set Filter Topology

namespace LeanKernel.Refuted

open Spec

/-! ### A square with a bite -/

/-- The square from `(c, 0)` to `(c + 2, 2)` less the disc of radius 1 about the middle of its top side, without its
boundary. -/
private def bite (c : ℝ) : Set (ℝ × ℝ) :=
  {x | c < x.1 ∧ x.1 < c + 2 ∧ 0 < x.2 ∧ x.2 < 2 ∧ 1 < (x.1 - (c + 1)) ^ 2 + (x.2 - 2) ^ 2}

/-- The half circle that bites. -/
private def rim (c : ℝ) : Set (ℝ × ℝ) := {x | (x.1 - (c + 1)) ^ 2 + (x.2 - 2) ^ 2 = 1 ∧ x.2 ≤ 2}

/-- The outline of the square with a bite: three sides and the half circle. -/
private def edge (c : ℝ) : Set (ℝ × ℝ) :=
  {x | c ≤ x.1 ∧ x.1 ≤ c + 2 ∧ x.2 = 0} ∪ {x | x.1 = c + 2 ∧ 0 ≤ x.2 ∧ x.2 ≤ 2} ∪ rim c ∪
    {x | x.1 = c ∧ 0 ≤ x.2 ∧ x.2 ≤ 2}

private theorem isOpen_bite (c : ℝ) : IsOpen (bite c) := by
  unfold bite
  simp only [ofPred_and]
  exact (isOpen_lt (by fun_prop) (by fun_prop)).inter <| (isOpen_lt (by fun_prop) (by fun_prop)).inter <|
    (isOpen_lt (by fun_prop) (by fun_prop)).inter <| (isOpen_lt (by fun_prop) (by fun_prop)).inter <|
      isOpen_lt (by fun_prop) (by fun_prop)

private theorem closure_bite (c : ℝ) : closure (bite c) ⊆ bite c ∪ edge c := by
  have cl : closure (bite c) ⊆
      {x | c ≤ x.1 ∧ x.1 ≤ c + 2 ∧ 0 ≤ x.2 ∧ x.2 ≤ 2 ∧ 1 ≤ (x.1 - (c + 1)) ^ 2 + (x.2 - 2) ^ 2} := by
    refine closure_minimal (fun x h => ⟨h.1.le, h.2.1.le, h.2.2.1.le, h.2.2.2.1.le, h.2.2.2.2.le⟩) ?_
    simp only [ofPred_and]
    exact (isClosed_le (by fun_prop) (by fun_prop)).inter <| (isClosed_le (by fun_prop) (by fun_prop)).inter <|
      (isClosed_le (by fun_prop) (by fun_prop)).inter <| (isClosed_le (by fun_prop) (by fun_prop)).inter <|
        isClosed_le (by fun_prop) (by fun_prop)
  intro x hx
  obtain ⟨h1, h2, h3, h4, h5⟩ := cl hx
  rcases eq_or_lt_of_le h1 with e | h1'
  · exact .inr (.inr ⟨e.symm, h3, h4⟩)
  rcases eq_or_lt_of_le h2 with e | h2'
  · exact .inr (.inl (.inl (.inr ⟨e, h3, h4⟩)))
  rcases eq_or_lt_of_le h3 with e | h3'
  · exact .inr (.inl (.inl (.inl ⟨h1, h2, e.symm⟩)))
  rcases eq_or_lt_of_le h5 with e | h5'
  · exact .inr (.inl (.inr ⟨e.symm, h4⟩))
  refine .inl ⟨h1', h2', h3', lt_of_le_of_ne h4 fun e => ?_, h5'⟩
  rw [e] at h5'
  nlinarith

private theorem disjoint_bite {c : ℝ} {x : ℝ × ℝ} (h : x ∈ bite c) : x ∉ edge c := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  rintro (((k | k) | k) | k)
  · exact h3.ne' k.2.2
  · exact h2.ne k.1
  · exact h5.ne' k.1
  · exact h1.ne' k.1

/-- The points of the square with a bite are cut off by its outline, and so the lowest point of the half circle is
in the region. -/
private theorem low_mem (c : ℝ) :
    (c + 1, (1 : ℝ)) ∈ closure {x | x ∉ edge c ∧ Bornology.IsBounded (connectedComponentIn (edge c)ᶜ x)} := by
  have cut : bite c ⊆ {x | x ∉ edge c ∧ Bornology.IsBounded (connectedComponentIn (edge c)ᶜ x)} := by
    intro x hx
    have off := disjoint_bite hx
    refine ⟨off, ?_⟩
    have sub : connectedComponentIn (edge c)ᶜ x ⊆ bite c :=
      isPreconnected_connectedComponentIn.subset_of_closure_inter_subset (isOpen_bite c)
        ⟨x, mem_connectedComponentIn off, hx⟩ fun y hy =>
          (closure_bite c hy.1).resolve_right (connectedComponentIn_subset _ _ hy.2)
    refine ((Metric.isBounded_Icc c (c + 2)).prod (Metric.isBounded_Icc (0 : ℝ) 2)).subset fun y hy => ?_
    obtain ⟨h1, h2, h3, h4, -⟩ := sub hy
    exact ⟨⟨h1.le, h2.le⟩, h3.le, h4.le⟩
  refine closure_mono cut ?_
  have t : Tendsto (fun t : ℝ => (c + 1, 1 - t)) (𝓝[>] 0) (𝓝 (c + 1, 1)) := by
    have : Continuous fun t : ℝ => (c + 1, 1 - t) := by fun_prop
    exact (this.tendsto' 0 _ (by simp)).mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto t ?_
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with s hs
  exact ⟨by simp, by simp, by simpa using hs.2, by simp only; linarith [hs.1], by simp only; nlinarith [hs.1]⟩

/-! ### The outline of the kernel -/

private theorem val_zero : (0 : Surd).val = 0 := (Surd.val_ofRat ((0 : ℕ) : ℚ)).trans (by norm_num)
private theorem val_one : (1 : Surd).val = 1 := (Surd.val_ofRat ((1 : ℕ) : ℚ)).trans (by norm_num)
private theorem val_two : (2 : Surd).val = 2 := (Surd.val_ofRat ((2 : ℕ) : ℚ)).trans (by norm_num)
private theorem val_three : (3 : Surd).val = 3 := (Surd.val_ofRat ((3 : ℕ) : ℚ)).trans (by norm_num)

/-- The legs of the square with a bite whose left side is at `a`, its middle at `m` and its right side at `b`. -/
private def legs (a m b : Surd) : List Solid.Leg :=
  [.to (b, 0), .to (b, 2), .arc (m, 2) false (a, 2), .to (a, 0)]

private theorem segment_flat {a b y : ℝ} (h : a ≤ b) :
    segment ℝ (a, y) (b, y) = {x | a ≤ x.1 ∧ x.1 ≤ b ∧ x.2 = y} := by
  rw [← Prod.image_mk_segment_left, segment_eq_Icc h]
  ext ⟨u, v⟩
  simp only [mem_image, mem_Icc, Prod.mk.injEq, mem_ofPred_eq]
  constructor
  · rintro ⟨w, hw, rfl, rfl⟩; exact ⟨hw.1, hw.2, rfl⟩
  · rintro ⟨h1, h2, rfl⟩; exact ⟨u, ⟨h1, h2⟩, rfl, rfl⟩

private theorem segment_upright {a b x : ℝ} (h : a ≤ b) :
    segment ℝ (x, a) (x, b) = {p | p.1 = x ∧ a ≤ p.2 ∧ p.2 ≤ b} := by
  rw [← Prod.image_mk_segment_right, segment_eq_Icc h]
  ext ⟨u, v⟩
  simp only [mem_image, mem_Icc, Prod.mk.injEq, mem_ofPred_eq]
  constructor
  · rintro ⟨w, hw, rfl, rfl⟩; exact ⟨rfl, hw.1, hw.2⟩
  · rintro ⟨rfl, h1, h2⟩; exact ⟨v, ⟨h1, h2⟩, rfl, rfl⟩

/-- The arc is the half circle. -/
private theorem arc_eq {a m b : Surd} (hm : m.val = a.val + 1) (hb : b.val = a.val + 2) :
    legPoints (pt2 (b, 2)) (.arc (m, 2) false (a, 2)) = rim a.val := by
  have turn : ∀ θ : ℝ, pt2 (m, 2) + rot ((if false = true then (1 : ℝ) else -1) * θ) (pt2 (b, 2) - pt2 (m, 2)) =
      (a.val + 1 + Real.cos θ, 2 - Real.sin θ) := by
    intro θ
    simp only [pt2, rot, Bool.false_eq_true, ite_false, neg_one_mul, Real.cos_neg, Real.sin_neg, hm, hb, val_two]
    ext <;> simp <;> ring
  ext x
  simp only [legPoints, turn, mem_ofPred_eq, rim]
  constructor
  · rintro ⟨Θ, hΘ, e, θ, hθ, rfl⟩
    have c : Real.cos Θ = -1 := by
      have := congrArg Prod.fst e
      simp only [pt2] at this
      linarith
    have k : Θ ≤ Real.pi := by
      obtain ⟨n, hn⟩ := Real.cos_eq_neg_one_iff.1 c
      have p := Real.pi_pos
      have h1 : (n : ℝ) < 1 := by
        by_contra q
        nlinarith [hΘ.2, not_lt.1 q]
      have h1 : n < 1 := by exact_mod_cast h1
      have : (n : ℝ) ≤ 0 := by exact_mod_cast Int.lt_add_one_iff.1 h1
      nlinarith
    have s := Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 (hθ.2.trans k)
    refine ⟨?_, by simp only; linarith⟩
    have := Real.sin_sq_add_cos_sq θ
    simp only
    linear_combination this
  · rintro ⟨h1, h2⟩
    refine ⟨Real.pi, ⟨Real.pi_pos, by linarith [Real.pi_pos]⟩, by simp [pt2, val_two], ?_⟩
    have r1 : -1 ≤ x.1 - (a.val + 1) := by nlinarith [sq_nonneg (x.2 - 2)]
    have r2 : x.1 - (a.val + 1) ≤ 1 := by nlinarith [sq_nonneg (x.2 - 2)]
    refine ⟨Real.arccos (x.1 - (a.val + 1)), ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩, Prod.ext ?_ ?_⟩
    · simp only [Real.cos_arccos r1 r2]; ring
    · simp only [Real.sin_arccos]
      rw [show 1 - (x.1 - (a.val + 1)) ^ 2 = (2 - x.2) ^ 2 by linear_combination -h1, Real.sqrt_sq (by linarith)]
      ring

private theorem pieces_eq {a m b : Surd} (hm : m.val = a.val + 1) (hb : b.val = a.val + 2) :
    pieces (a, 0) (legs a m b) = [{x | a.val ≤ x.1 ∧ x.1 ≤ a.val + 2 ∧ x.2 = 0},
      {x | x.1 = a.val + 2 ∧ 0 ≤ x.2 ∧ x.2 ≤ 2}, rim a.val, {x | x.1 = a.val ∧ 0 ≤ x.2 ∧ x.2 ≤ 2}] := by
  have e : pieces (a, 0) (legs a m b) = [segment ℝ (pt2 (a, 0)) (pt2 (b, 0)), segment ℝ (pt2 (b, 0)) (pt2 (b, 2)),
      legPoints (pt2 (b, 2)) (.arc (m, 2) false (a, 2)), segment ℝ (pt2 (a, 2)) (pt2 (a, 0))] := rfl
  rw [e, arc_eq hm hb, segment_symm ℝ (pt2 (a, 2))]
  simp only [pt2, val_zero, val_two, hb]
  rw [segment_flat (by linarith), segment_upright (by norm_num), segment_upright (by norm_num)]

private theorem region_eq {a m b : Surd} (hm : m.val = a.val + 1) (hb : b.val = a.val + 2) :
    region (a, 0) (legs a m b) =
      closure {x | x ∉ edge a.val ∧ Bornology.IsBounded (connectedComponentIn (edge a.val)ᶜ x)} := by
  have e : ⋃ P ∈ pieces (a, 0) (legs a m b), P = edge a.val := by
    rw [pieces_eq hm hb]
    simp only [List.mem_cons, List.not_mem_nil, or_false, iUnion_iUnion_eq_or_left, iUnion_iUnion_eq_left, edge,
      union_assoc]
  simp only [region, e]

/-- The outline of the square with a bite is simple. -/
private theorem simple {a m b : Surd} (hm : m.val = a.val + 1) (hb : b.val = a.val + 2) :
    Simple (a, 0) (legs a m b) := by
  refine ⟨rfl, ?_⟩
  rw [pieces_eq hm hb]
  intro i j ij P hP Q hQ e he f hf z hz
  have j4 : j < 4 := by
    by_contra n
    rw [List.getElem?_eq_none (by simpa using n)] at hQ
    simp at hQ
  have ends : (((a, 0) :: (legs a m b).map Solid.Leg.stop).zip ((legs a m b).map Solid.Leg.stop)).map
      (fun (a, b) => ({pt2 a, pt2 b} : Set (ℝ × ℝ))) =
      [{(a.val, 0), (a.val + 2, 0)}, {(a.val + 2, 0), (a.val + 2, 2)}, {(a.val + 2, 2), (a.val, 2)},
        {(a.val, 2), (a.val, 0)}] := by
    simp [legs, Solid.Leg.stop, pt2, val_zero, val_two, hb]
  rw [ends] at he hf
  obtain ⟨u, v⟩ := z
  interval_cases j <;> interval_cases i <;>
    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.mem_def, Option.some.injEq] at hP hQ he hf <;>
    subst hP hQ he hf <;>
    simp only [rim, mem_inter_iff, mem_ofPred_eq, mem_insert_iff, mem_singleton_iff, Prod.mk.injEq] at hz ⊢
  · obtain ⟨⟨-, -, h1⟩, h2, -⟩ := hz
    exact ⟨.inr ⟨h2, h1⟩, .inl ⟨h2, h1⟩⟩
  · obtain ⟨⟨-, -, h1⟩, h2, -⟩ := hz
    exfalso; rw [h1] at h2; nlinarith [sq_nonneg (u - (a.val + 1))]
  · obtain ⟨⟨h1, -⟩, h2, h3⟩ := hz
    have : v = 2 := by rw [h1] at h2; nlinarith [sq_nonneg (v - 2)]
    exact ⟨.inr ⟨h1, this⟩, .inl ⟨h1, this⟩⟩
  · obtain ⟨⟨-, -, h1⟩, h2, -⟩ := hz
    exact ⟨.inl ⟨h2, h1⟩, .inr ⟨h2, h1⟩⟩
  · obtain ⟨⟨h1, -⟩, h2, -⟩ := hz
    exfalso; linarith
  · obtain ⟨⟨h1, -⟩, h2, -⟩ := hz
    have : v = 2 := by rw [h2] at h1; nlinarith [sq_nonneg (v - 2)]
    exact ⟨.inr ⟨h2, this⟩, .inl ⟨h2, this⟩⟩

/-! ### Extruded -/

/-- The square from `(0, 0)` to `(2, 2)` with an arc about `(1, 2)` for its top side, which bulges inward to `(1, 1)`,
extruded from 0 to 1. -/
def bitten : Solid := Solid.extrudePath (0, 0) [.to (2, 0), .to (2, 2), .arc (1, 2) false (0, 2), .to (0, 0)] 0 1

/-- A point of the arc, halfway up. -/
def bittenPoint : P3 := vec 1 1 (Surd.ofRat (1 / 2))

/-- The kernel accepts the recipe, takes the outside of no surface that the point is on, and finds the point not in
it. -/
theorem bitten_holds : bitten.no = none ∧ (bitten.flipped.all fun f => f.side bittenPoint ≠ 0) = true ∧
    bitten.holds bittenPoint = false := by
  have h : (bitten.no.isNone && (bitten.flipped.all fun f => f.side bittenPoint ≠ 0) &&
      !bitten.holds bittenPoint) = true := by decide +kernel
  simp only [Bool.and_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

/-- The statement about the point set of an extruded outline is false: a point of an arc that bulges inward is in the
region and not in the point set. -/
theorem not_extrudePath : ¬ Spec.extrudePath := by
  intro h
  obtain ⟨no, flip, out⟩ := bitten_holds
  have k := h (0, 0) (legs 0 1 2) 0 1 (Surd.fit_ofRat 0) (Surd.fit_ofRat 1)
    (simple (by rw [val_one, val_zero, zero_add]) (by rw [val_two, val_zero, zero_add]))
    (by rw [val_zero, val_one]; norm_num) no
  have pf : bittenPoint.Fit := ⟨Surd.fit_ofRat 1, Surd.fit_ofRat 1, Surd.fit_ofRat _⟩
  have half : (Surd.ofRat (1 / 2)).val = 1 / 2 := by rw [Surd.val_ofRat]; norm_num
  have m : bittenPoint.toSpace ∈ bitten.points := by
    rw [Solid.points_eq_preimage_body, mem_preimage]
    refine k.ge ⟨?_, ?_⟩
    · rw [region_eq (by rw [val_one, val_zero, zero_add]) (by rw [val_two, val_zero, zero_add])]
      have := low_mem (0 : Surd).val
      rw [val_zero] at this ⊢
      rw [zero_add] at this
      have e : (bittenPoint.toSpace 0, bittenPoint.toSpace 1) = ((1 : ℝ), (1 : ℝ)) :=
        Prod.ext (by simp [V3.toSpace, bittenPoint, vec, val_one]) (by simp [V3.toSpace, bittenPoint, vec, val_one])
      change (bittenPoint.toSpace 0, bittenPoint.toSpace 1) ∈ _
      rw [e]
      convert this using 2
    · simp only [V3.toSpace, bittenPoint, vec, half, val_zero, val_one]
      norm_num
  have := (Spec.pointTest_holds bitten bittenPoint (Solid.fit_of_no no) pf
    (by simpa using flip)).2 m
  rw [out] at this
  exact Bool.false_ne_true this

/-! ### Turned -/

/-- The square from `(1, 0)` to `(3, 2)` in the half-plane of `ρ` and `z`, with an arc about `(2, 2)` for its top side,
which bulges inward to `(2, 1)`, turned about the z axis. -/
def turnedBite : Res Solid := Solid.revolvePath (1, 0) [.to (3, 0), .to (3, 2), .arc (2, 2) false (1, 2), .to (1, 0)]

/-- A point of the turned arc. -/
def turnedPoint : P3 := vec 2 0 1

/-- The kernel accepts the recipe, takes the outside of no surface that the point is on, and finds the point not in
it. -/
theorem turnedBite_holds : ∃ s, turnedBite = .ok s ∧ s.no = none ∧
    (s.flipped.all fun f => f.side turnedPoint ≠ 0) = true ∧ s.holds turnedPoint = false := by
  have h : (match turnedBite with
      | .ok s => s.no.isNone && (s.flipped.all fun f => f.side turnedPoint ≠ 0) && !s.holds turnedPoint
      | .error _ => false) = true := by decide +kernel
  revert h
  generalize turnedBite = w
  intro h
  match w, h with
  | .ok s, h =>
    simp only [Bool.and_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none] at h
    exact ⟨s, rfl, h.1.1, h.1.2, h.2⟩

/-- The statement about the point set of a turned outline is false: a point of an arc that bulges inward is in the
region, taken to the half-plane of `ρ` and `z`, and not in the point set. -/
theorem not_revolvePath : ¬ Spec.revolvePath := by
  intro h
  obtain ⟨s, e, no, flip, out⟩ := turnedBite_holds
  have h2 : (2 : Surd).val = (1 : Surd).val + 1 := by rw [val_two, val_one]; norm_num
  have h3 : (3 : Surd).val = (1 : Surd).val + 2 := by rw [val_three, val_one]; norm_num
  have k := h (1, 0) (legs 1 2 3) s (simple h2 h3) e
  have pf : turnedPoint.Fit := ⟨Surd.fit_ofRat 2, Surd.fit_ofRat 0, Surd.fit_ofRat 1⟩
  have m : turnedPoint.toSpace ∈ s.points := by
    rw [Solid.points_eq_preimage_body, mem_preimage]
    refine k.ge ?_
    have := low_mem (1 : Surd).val
    rw [mem_ofPred_eq, region_eq h2 h3]
    convert this using 2
    · simp only [V3.toSpace, turnedPoint, vec]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, val_two, val_zero, val_one]
      rw [show (2 : ℝ) ^ 2 + 0 ^ 2 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      norm_num
    · simp [V3.toSpace, turnedPoint, vec, val_one]
  have := (Spec.pointTest_holds s turnedPoint (Solid.fit_of_no no) pf (by simpa using flip)).2 m
  rw [out] at this
  exact Bool.false_ne_true this

end LeanKernel.Refuted
