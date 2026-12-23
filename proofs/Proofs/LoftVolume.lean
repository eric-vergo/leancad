import Proofs.LoftStack

/-!
# The volume of a loft with a straight skin

In this file we prove that the volume of a loft with a straight skin through outlines of straight sides is between the kernel's
two numbers.

## Main definitions

* `LeanKernel.Loft.Made`: what we use of a loft that `Loft.through` makes.

## Main statements

* `LeanKernel.Loft.made_of_through`: a loft with a straight skin through outlines that are not tilted is such a one.
* `LeanKernel.Loft.Made.same`: no cross-section meets itself.
* `LeanKernel.Loft.Made.within`: the volume, where all pieces are straight.

## Tags

loft, ruled surface, volume, enclosure
-/

open Finset MeasureTheory

namespace LeanKernel.Loft

open Tight Planar

local notation "B" => Loft.Outline.bits
local notation "vol" => MeasureTheory.volume

/-- What we use of a loft with a straight skin. -/
structure Made (t : Loft) : Prop where
  two : 2 ≤ t.heights.size
  rise : ∀ k, k + 1 < t.heights.size → t.heights[k]! < t.heights[k + 1]!
  spans : t.spans.size = t.heights.size
  even : Even t
  layers : t.weights.size + 1 = t.heights.size
  weights : ∀ k < t.weights.size, t.weights[k]! = (Array.range t.heights.size).map fun i =>
    #[if i = k then 1 else 0, (if i = k + 1 then 1 else 0) - (if i = k then 1 else 0), 0, 0]
  forms : t.forms = formsOf t.spans
  flat : t.isTilted = false
  real : 0 < ((t.forms[if t.tips.1 then 1 else 0]!)[if t.tips.1 then 1 else 0]!).lo
  both : t.tips.1 = true → t.tips.2 = true → t.heights.size ≠ 2
  last : t.last + 1 = t.heights.size
  shown : ((shown t).run.run {}).1 = .ok ()

theorem sum_two {M : Type*} [AddCommMonoid M] {n k : ℕ} (hk : k + 1 < n) (a b : ℕ → M) :
    ∑ i ∈ range n, (if i = k then a i else if i = k + 1 then b i else 0) = a k + b (k + 1) := by
  have e : ∀ i, (if i = k then a i else if i = k + 1 then b i else 0) =
      (if i = k then a i else 0) + if i = k + 1 then b i else 0 := fun i => by
    split_ifs <;> first | omega | simp
  simp only [e, sum_add_distrib, sum_ite_eq', Finset.mem_range]
  rw [ite_eq_left (by omega), ite_eq_left hk]

/-- An entry of an array of cubics, changed at one place and then everywhere. -/
theorem entry {n : ℕ} (F : ℕ → Cubic) (a : ℕ) (v : Cubic) (g : Cubic → Cubic) {i : ℕ} (hi : i < n) :
    (((((Array.range n).map F).set! a v).map g)[i]! : Cubic) = g (if i = a then v else F i) := by
  rw [getElem!_pos _ _ (by simpa using hi)]
  by_cases h : i = a
  · subst h; simp
  · have hs : i < ((Array.range n).map F).size := by simpa using hi
    rw [Array.getElem_map, ite_eq_right h]
    exact congrArg g ((Array.getElem_setIfInBounds_ne hs (Ne.symm h)).trans (by simp))

namespace Made

variable {t : Loft} (m : Made t)
include m

theorem weight {k : ℕ} (hk : k < t.weights.size) {i : ℕ} (hi : i < t.heights.size) (u : ℝ) :
    ((t.weights[k]!)[i]!).at_ u = if i = k then 1 - u else if i = k + 1 then u else 0 := by
  rw [m.weights k hk, getElem!_pos _ _ (by simpa using hi)]
  simp only [Array.getElem_map, Array.getElem_range, Cubic.at_]
  split_ifs with a b <;> simp <;> first | omega | ring

theorem size_sizes (k : ℕ) (hk : k < t.weights.size) : (t.sizes k).size = t.spans.size := by
  have := m.weights k hk
  rw [m.spans]
  unfold sizes
  simp only [Id.run, pure, bind]
  split_ifs <;> simp [this]

/-- The section that is looked at: near an end that is a point, the outline beside it. -/
theorem size {k : ℕ} (hk : k < t.weights.size) {i : ℕ} (hi : i < t.heights.size) (u : ℝ) :
    ((t.sizes k)[i]!).at_ u = if t.tips.1 = true ∧ k = 0 then (if i = 1 then 1 else 0)
      else if t.tips.2 = true ∧ k + 1 = t.weights.size then (if i = k then 1 else 0) else ((t.weights[k]!)[i]!).at_ u := by
  have w := m.weights k hk
  have b := m.both
  have l := m.last
  have ly := m.layers
  by_cases c1 : t.tips.1 = true ∧ k = 0
  · obtain ⟨a, rfl⟩ := c1
    have c2 : ¬ (t.tips.2 = true ∧ 0 + 1 = t.weights.size) := fun ⟨p, q⟩ => b a p (by omega)
    have e : t.sizes 0 = ((t.weights[0]!).set! 0 #[0, 0, 0, 0]).map fun e => #[e[1]!, e[2]!, e[3]!, 0] := by
      unfold sizes
      simp only [Id.run, pure, bind]
      rw [ite_eq_left (by simp [a]), ite_eq_right (by simpa using c2)]
    rw [ite_eq_left ⟨a, rfl⟩, e, w, entry _ _ _ _ hi]
    by_cases z : i = 0
    · subst z; simp [Cubic.at_]
    · by_cases y : i = 1 <;> simp [Cubic.at_, z, y]
  · rw [ite_eq_right c1]
    by_cases c2 : t.tips.2 = true ∧ k + 1 = t.weights.size
    · have e : t.sizes k = ((t.weights[k]!).set! t.last #[0, 0, 0, 0]).map fun e =>
        #[e[0]!, e[0]! + e[1]!, e[0]! + e[1]! + e[2]!, 0] := by
        unfold sizes
        simp only [Id.run, pure, bind]
        rw [ite_eq_right (by simpa using c1), ite_eq_left (by simpa using c2)]
      have z' : t.last = k + 1 := by omega
      rw [ite_eq_left c2, e, w, z', entry _ _ _ _ hi]
      by_cases z : i = k + 1
      · subst z; simp [Cubic.at_]
      · by_cases y : i = k <;> simp [Cubic.at_, z, y]
    · have e : t.sizes k = t.weights[k]! := by
        unfold sizes
        simp only [Id.run, pure, bind]
        rw [ite_eq_right (by simpa using c1), ite_eq_right (by simpa using c2)]
      rw [ite_eq_right c2, e]

variable {f f' : ℕ → ℕ → ℝ → ℝ × ℝ} (r : Rows t f f') (low : t.tips.1 = true → ∃ p, ∀ j < t.around, ∀ x, f 0 j x = p)
  (high : t.tips.2 = true → ∃ p, ∀ j < t.around, ∀ x, f (t.heights.size - 1) j x = p)
include r low high

/-- No cross-section meets itself: two places with the same point are the same place of the closed curve. -/
theorem same {k : ℕ} (hk : k + 1 < t.heights.size) {u : ℝ}
    (o : Open t.heights.size (t.tips.1 = true) (t.tips.2 = true) k u) {i j : ℕ} (hi : i < t.around)
    (hj : j < t.around) {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1)
    (e : (1 - u) • f k i x + u • f (k + 1) i x = (1 - u) • f k j y + u • f (k + 1) j y) : Same t.around i x j y := by
  have ly := m.layers
  have hw : k < t.weights.size := by omega
  refine shown_spec r m.shown m.size_sizes hw (u := u) o.1 hi hj hx hy ?_
  have go : ∀ i x, fig (t.sizes k) f u i x = ∑ a ∈ range t.heights.size, (if t.tips.1 = true ∧ k = 0 then (if a = 1 then 1 else 0)
      else if t.tips.2 = true ∧
        k + 1 = t.weights.size then (if a = k then 1 else 0) else if a = k then 1 - u else if a = k + 1 then u else 0 :
          ℝ) • f a i x := fun i x => by
    rw [fig, m.size_sizes k hw, m.spans]
    exact sum_congr rfl fun a ha => by rw [m.size hw (Finset.mem_range.1 ha), m.weight hw (Finset.mem_range.1 ha)]
  rw [go, go]
  by_cases c1 : t.tips.1 = true ∧ k = 0
  · obtain ⟨a, rfl⟩ := c1
    obtain ⟨p, hp⟩ := low a
    rw [hp i hi, hp j hj, add_right_inj] at e
    have u0 := (o.2.1 a rfl).ne'
    have h1 : 1 < t.heights.size := m.two
    simpa [a, h1] using smul_right_injective _ u0 e
  · by_cases c2 : t.tips.2 = true ∧ k + 1 = t.weights.size
    · obtain ⟨p, hp⟩ := high c2.1
      rw [show t.heights.size - 1 = k + 1 by omega] at hp
      rw [hp i hi, hp j hj, add_left_inj] at e
      have u0 : 1 - u ≠ 0 := by have := o.2.2 c2.1 (by omega); linarith
      have : k < t.heights.size := by omega
      simpa only [c1, c2, and_self, ite_true, ite_false, ite_smul, one_smul, zero_smul, sum_ite_eq', Finset.mem_range, this]
        using smul_right_injective _ u0 e
    · simp only [c1, c2, ite_false, ite_smul, zero_smul]
      rw [sum_two hk (fun a => (1 - u) • f a i x) fun a => u • f a i x,
        sum_two hk (fun a => (1 - u) • f a j y) fun a => u • f a j y]
      exact e

end Made

/-! ### Straight pieces -/

/-- The point of a straight piece from the corner `j` of the polygon `P i` to the next, and the way it moves. -/
noncomputable def straight (P : ℕ → ℕ → ℝ × ℝ) (i j : ℕ) (x : ℝ) : ℝ × ℝ := (1 - x) • P i j + x • P i (j + 1)
def straight' (P : ℕ → ℕ → ℝ × ℝ) (i j : ℕ) (_ : ℝ) : ℝ × ℝ := P i (j + 1) - P i j

theorem integral_straight (P : ℕ → ℕ → ℝ × ℝ) (p q j : ℕ) : ∫ x in (0 : ℝ)..1, swept (straight P p j x) (straight' P q j x) =
    swept (P p j + P p (j + 1)) (P q (j + 1) - P q j) / 2 := by
  have e : ∀ x, swept (straight P p j x) (straight' P q j x) = swept (P p j) (P q (j + 1) - P q j) +
      swept (P p (j + 1) - P p j) (P q (j + 1) - P q j) * x := fun x => by
    simp only [swept, straight, straight', Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub,
      smul_eq_mul]; ring
  simp only [e]
  rw [intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
    ((by fun_prop : Continuous _).intervalIntegrable _ _),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id]
  simp only [swept, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
  ring

/-- The area of a cross-section by the forms is that of the polygon. -/
theorem sectionArea_straight {t : Loft} (m : Made t) (P : ℕ → ℕ → ℝ × ℝ) {k : ℕ} (hk : k + 1 < t.heights.size) (u : ℝ) :
    sectionArea t (straight P) (straight' P) k u = twiceArea (corner P k u) t.around / 2 := by
  have ly := m.layers
  have hw : k < t.weights.size := by omega
  have e : sectionArea t (straight P) (straight' P) k u = ∑ i ∈ range t.heights.size, ∑ j ∈ range t.heights.size,
      (if i = k then 1 - u else if i = k + 1 then u else 0) * (if j = k then 1 - u else if j = k + 1 then u else 0) / 2 *
        around2 (straight P) (straight' P) t.around i j := by
    rw [sectionArea, m.spans]
    exact sum_congr rfl fun i hi => sum_congr rfl fun j hj =>
      by rw [m.weight hw (Finset.mem_range.1 hi), m.weight hw (Finset.mem_range.1 hj)]
  have one : ∀ g : ℕ → ℝ, ∑ i ∈ range t.heights.size,
      (if i = k then 1 - u else if i = k + 1 then u else 0) * g i = (1 - u) * g k + u * g (k + 1) := fun g => by
    rw [← sum_two hk (fun i => (1 - u) * g i) fun i => u * g i]
    exact sum_congr rfl fun i _ => by split_ifs <;> simp
  have e2 : sectionArea t (straight P) (straight' P) k u = ∑ i ∈ range t.heights.size,
      (if i = k then 1 - u else if i = k + 1 then u else 0) *
      ∑ j ∈ range t.heights.size,
        (if j = k then 1 - u else if j = k + 1 then u else 0) * (around2 (straight P) (straight' P) t.around i j / 2) := by
    rw [e]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun j _ => by ring
  rw [e2, one, one, one]
  simp only [around2, integral_straight, twiceArea, sum_div, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  simp only [swept, area2, corner, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub,
    smul_eq_mul]
  ring

theorem corner_smul (s : ℝ) (P : ℕ → ℕ → ℝ × ℝ) (k : ℕ) (u : ℝ) (j : ℕ) :
    corner (fun i j => s • P i j) k u j = s • corner P k u j := by
  simp only [corner, smul_add]; rw [smul_comm s, smul_comm s]

theorem twiceArea_smul (s : ℝ) (v : ℕ → ℝ × ℝ) (n : ℕ) : twiceArea (fun j => s • v j) n = s * s * twiceArea v n := by
  simp only [twiceArea, mul_sum, area2, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  exact sum_congr rfl fun j _ => by ring

/-- The volume of a loft with a straight skin through outlines of straight sides, whatever closed outlines its numbers hold. -/
theorem Made.within {t : Loft} (m : Made t)
    (line : ∀ i < t.heights.size, ∀ j < t.around, ∃ p q, (t.spans[i]!)[j]! = .line p q) {c : ℕ → ℕ → Piece}
    (fits : t.Fits c) : t.Within (t.body c) := by
  have two := m.two
  have ly := m.layers
  have s0 : (0 : ℝ) < 2 ^ t.scale := by positivity
  -- There are pieces, as one of the outlines has an area.
  have n0 : 0 < t.around := by
    by_contra z
    have z : t.around = 0 := by omega
    have hr : (if t.tips.1 then 1 else 0) < t.spans.size := by rw [m.spans]; split_ifs <;> omega
    have e : (t.spans[if t.tips.1 then 1 else 0]!) = #[] := Array.eq_empty_of_size_eq_zero (by rw [m.even _ hr, z])
    have := m.real
    rw [m.forms, formsOf_at hr hr, e] at this
    simp [Outline.twiceArea, Fix.zero] at this
  -- The corners, in the units of the loft.
  obtain ⟨P, hP⟩ : ∃ P : ℕ → ℕ → ℝ × ℝ, ∀ i j, P i j = ((2 : ℝ) ^ t.scale)⁻¹ • (c i (j % t.around)).at_ 0 := ⟨_, fun _ _ => rfl⟩
  have at_ : ∀ i < t.heights.size, ∀ j < t.around, ∀ x, (c i j).at_ x = (2 : ℝ) ^ t.scale • straight P i j x :=
    fun i hi j hj x => by
    obtain ⟨p, q, e⟩ := line i hi j hj
    have h := fits.holds i hi j hj
    have cl := fits.closes i hi j hj
    rw [e] at h
    cases k : c i j with
    | arc => rw [k] at h; exact h.elim
    | line a b =>
      rw [k] at cl
      have ea : P i j = ((2 : ℝ) ^ t.scale)⁻¹ • a := by rw [hP, Nat.mod_eq_of_lt hj, k]; simp [Piece.at_]
      have eb : P i (j + 1) = ((2 : ℝ) ^ t.scale)⁻¹ • b := by rw [hP, ← cl]; simp [Piece.at_]
      rw [straight, ea, eb, Piece.at_]
      match_scalars <;> field_simp
  have closed : ∀ i, P i t.around = P i 0 := fun i => by rw [hP, hP]; simp
  have rows : Rows t (straight P) (straight' P) := by
    refine ⟨fun i hi j hj n a h hn => ?_, fun i _ j _ x => ?_, fun i _ j _ => continuous_const, fun i _ j hj => ?_⟩
    · have hi := m.spans ▸ hi
      obtain ⟨p, q, e⟩ := line i hi j hj
      have H := fits.holds i hi j hj
      have a0 := at_ i hi j hj 0; have a1 := at_ i hi j hj 1
      rw [e] at H
      cases k : c i j with
      | arc => rw [k] at H; exact H.elim
      | line u v =>
        rw [k] at H a0 a1
        have ea : P i j = ((2 : ℝ) ^ t.scale)⁻¹ • u := by
          have : u = (2 : ℝ) ^ t.scale • P i j := by simpa [Piece.at_, straight] using a0
          rw [this, smul_smul, inv_mul_cancel₀ s0.ne', one_smul]
        have eb : P i (j + 1) = ((2 : ℝ) ^ t.scale)⁻¹ • v := by
          have : v = (2 : ℝ) ^ t.scale • P i (j + 1) := by simpa [Piece.at_, straight] using a1
          rw [this, smul_smul, inv_mul_cancel₀ s0.ne', one_smul]
        rw [e]
        obtain ⟨h1, h2, h3, h4⟩ := H
        have w : ∀ {x : ℝ} {I : Fix}, Piece.In.length t.scale x I → I.Holds B (((2 : ℝ) ^ t.scale)⁻¹ * x) := fun {x I} h => by
          rw [inv_mul_eq_div]; exact h
        exact Span.lines_line (a := P i j) (b := P i (j + 1)) (by rw [ea]; exact w h1) (by rw [ea]; exact w h2)
          (by rw [eb]; exact w h3) (by rw [eb]; exact w h4) hn a h
    · simp only [straight, straight', Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Prod.fst_sub,
        Prod.snd_sub]
      have d : ∀ a b : ℝ, HasDerivAt (fun x => (1 - x) * a + x * b) (b - a) x := fun a b =>
        ((((hasDerivAt_id' x).const_sub 1).mul_const a).add ((hasDerivAt_id' x).mul_const b)).congr_deriv (by ring)
      exact ⟨d _ _, d _ _⟩
    · have : P i ((j + 1) % t.around) = P i (j + 1) := by rw [hP, hP]; simp
      simp [straight, this]
  have tip : ∀ i < t.heights.size, (∃ p, ∀ j < t.around, c i j = .line p p) → ∃ p, ∀ j < t.around, ∀ x, straight P i j x = p := by
    rintro i hi ⟨p, hp⟩
    refine ⟨((2 : ℝ) ^ t.scale)⁻¹ • p, fun j hj x => ?_⟩
    have := at_ i hi j hj x
    rw [hp j hj, Piece.at_, ← add_smul, sub_add_cancel, one_smul] at this
    rw [this, smul_smul, inv_mul_cancel₀ s0.ne', one_smul]
  have same := fun {k} => m.same rows (fun a => tip 0 (by omega) (fits.low a)) (fun a => tip _ (by omega) (fits.high a)) (k := k)
  -- The polygons at their size.
  obtain ⟨Q, hQ⟩ : ∃ Q : ℕ → ℕ → ℝ × ℝ, Q = fun i j => (2 : ℝ) ^ t.scale • P i j := ⟨_, rfl⟩
  have cq : ∀ k u j, corner Q k u j = (2 : ℝ) ^ t.scale • corner P k u j := fun k u j => by rw [hQ, corner_smul]
  have stack : Stack t.heights.size t.around (t.tips.1 = true) (t.tips.2 = true) (fun k => (t.heights[k]! : ℝ)) Q := by
    refine ⟨fun k _ => by simp only [hQ, closed], fun k hk => by exact_mod_cast m.rise k hk, m.both, fun k hk u o => ?_, ?_⟩
    · refine simple_of_same n0 (by rw [cq, cq, corner, corner, closed, closed]) fun i hi j hj x hx y hy e =>
        same hk o hi hj hx hy ?_
      have form : ∀ i x, (1 - x) • corner Q k u i + x • corner Q k u (i + 1) = (2 : ℝ) ^ t.scale •
          ((1 - u) • straight P k i x + u • straight P (k + 1) i x) :=
        fun i x => by rw [cq, cq]; simp only [corner, straight]; module
      rw [form, form] at e
      exact smul_right_injective _ s0.ne' e
    · have hr : (if t.tips.1 then 1 else 0) < t.spans.size := by rw [m.spans]; split_ifs <;> omega
      refine ⟨if t.tips.1 then 1 else 0, by split_ifs with a <;> simp [a], ?_⟩
      have h := formsOf_spec rows m.even hr hr
      have p := Fix.pos_of_holds h (m.forms ▸ m.real)
      generalize (if t.tips.1 then 1 else 0) = r at p
      have e : around2 (straight P) (straight' P) t.around r r = twiceArea (P r) t.around := by
        simp only [around2, integral_straight, twiceArea]
        exact sum_congr rfl fun j _ => by simp only [swept, area2, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub]; ring
      rw [e] at p
      rw [show Q r = fun j => (2 : ℝ) ^ t.scale • P r j from funext fun j => by rw [hQ], twiceArea_smul]
      positivity
  have body : t.body c = {x : R3 | ∃ k, k + 1 < t.heights.size ∧ ∃ u ∈ Set.Icc (0 : ℝ) 1,
      x 2 = (1 - u) * (t.heights[k]! : ℝ) + u * (t.heights[k + 1]! : ℝ) ∧
      (x 0, x 1) ∈ filled (polygon (corner Q k u) t.around)} := by
    have curve : ∀ k, k + 1 < t.heights.size → ∀ u, curveAt t.around (c k) (c (k + 1)) u = polygon (corner Q k u) t.around :=
      fun k hk u => by
      ext x
      simp only [curveAt, polygon, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_range, segment_eq_image, Set.mem_image,
        exists_prop]
      refine exists_congr fun j => and_congr_right fun hj => exists_congr fun y => and_congr_right fun _ => ?_
      rw [at_ k (by omega) j hj, at_ (k + 1) hk j hj, cq, cq]
      have : (1 - u) • (2 : ℝ) ^ t.scale • straight P k j y + u • (2 : ℝ) ^ t.scale • straight P (k + 1) j y =
          (1 - y) • (2 : ℝ) ^ t.scale • corner P k u j + y • (2 : ℝ) ^ t.scale • corner P k u (j + 1) := by
        simp only [corner, straight]; module
      rw [this]
      exact eq_comm
    ext x
    refine exists_congr fun k => and_congr_right fun hk => exists_congr fun u => and_congr_right fun _ => ?_
    rw [curve k hk]
  have v := stack.volume_slabs
  rw [← body] at v
  have w := weighedVolume_spec rows m.even m.forms m.flat
  have e : (∑ k ∈ range t.weights.size, ((t.heights[k + 1]! : ℝ) - t.heights[k]!) * ∫ u in (0 : ℝ)..1,
      sectionArea t (straight P) (straight' P) k u) *
      (2 : ℝ) ^ (t.scale * 2) = ∑ k ∈ range (t.heights.size - 1), ((t.heights[k + 1]! : ℝ) - t.heights[k]!) * ∫ u in (0 : ℝ)..1,
        twiceArea (corner Q k u) t.around / 2 := by
    rw [show t.heights.size - 1 = t.weights.size by omega, sum_mul]
    refine sum_congr rfl fun k hk => ?_
    have hk := Finset.mem_range.1 hk
    rw [mul_assoc, ← intervalIntegral.integral_mul_const]
    congr 1
    refine intervalIntegral.integral_congr fun u _ => ?_
    have q : corner Q k u = fun j => (2 : ℝ) ^ t.scale • corner P k u j := funext fun j => cq k u j
    rw [sectionArea_straight m P (by omega), q, twiceArea_smul, zpow_mul]
    norm_cast
    ring
  rw [e] at w
  have fin : vol (t.body c) ≠ ⊤ := by rw [v]; exact ENNReal.ofReal_ne_top
  have pos : 0 ≤ ∑ k ∈ range (t.heights.size - 1), ((t.heights[k + 1]! : ℝ) - t.heights[k]!) * ∫ u in (0 : ℝ)..1,
      twiceArea (corner Q k u) t.around / 2 :=
    stack.sum_nonneg
  have real := (congrArg ENNReal.toReal v).trans (ENNReal.toReal_ofReal pos)
  rw [← real] at w
  exact ⟨fin, w.1, w.2⟩

end LeanKernel.Loft
