import Proofs.LoftSimple

/-!
# The forms of a loft, and the integral of its area

In this file we prove that the kernel's numbers for the area of the cross-sections of a loft, and for the integral of the area
over the height, hold what they stand for: integrals along the curves that its pieces are near.

## Main definitions

* `LeanKernel.Loft.around2`: twice what two outlines add together to the area of a cross-section.
* `LeanKernel.Loft.sectionArea`: the area of a cross-section, with a sign.

## Main statements

* `LeanKernel.Loft.formsOf_spec`: the forms hold their integrals.
* `LeanKernel.Loft.weighedVolume_spec`: the integral of the area over the height.

## Tags

loft, area, volume, enclosure
-/

open Finset MeasureTheory

namespace LeanKernel.Loft

open Tight Tight.Two

local notation "B" => Loft.Outline.bits
local notation "U" => ((unit : ℤ) : ℝ)

/-- What the point `p` that moves in the direction `d` adds to twice the area on the left. -/
def swept (p d : ℝ × ℝ) : ℝ := p.1 * d.2 - p.2 * d.1

/-- Twice what the curves `f p` and `f q` of `n` pieces add together to the area of their sum. -/
noncomputable def around2 (f f' : ℕ → ℕ → ℝ → ℝ × ℝ) (n p q : ℕ) : ℝ :=
  ∑ j ∈ range n, ∫ x in (0 : ℝ)..1, swept (f p j x) (f' q j x)

theorem integral_holds {p q : Two} {n : ℕ} (hp : p.c.size = n) (h0 : 0 < n) (hn : n ≤ 512) {F G : ℝ → ℝ} (cF : Continuous F)
    (cG : Continuous G)
    (np : ∀ u : ℝ, |u| ≤ 1 → Near n 1 p u 0 (U * F u)) (nq : ∀ u : ℝ, |u| ≤ 1 → Near n 1 q u 0 (U * G u)) :
    (Span.integral p q).Holds fine (∫ u in (-1 : ℝ)..1, F u * G u) := by
  have pos := unit_pos
  have near : ∀ u : ℝ, |u| ≤ 1 → Near n 1 (.mul n 1 p q) u 0 (U * (F u * G u)) := fun u hu => by
    have := near_mul (by omega) (.inl rfl) hu (v := 0) (by simp) (np u hu) (nq u hu)
    rwa [show U * F u * (U * G u) / U = U * (F u * G u) by field_simp] at this
  have off := (near 0 (by simp)).nonneg
  have e1 : ((-unit : ℤ) : ℝ) / U = -1 := by push_cast; field_simp
  have e2 : U / U = 1 := div_self pos.ne'
  have b := Line.between_spec (n := n) (p := .mul n 1 p q) (s := -unit) (t := unit) (f := fun u => U * (F u * G u)) le_rfl
    (by have := unit_pos'; omega) le_rfl ((by fun_prop : Continuous fun u => U * (F u * G u)).intervalIntegrable _ _)
      (fun u hu => by
      rw [e1, e2] at hu
      have := near u (abs_le.2 ⟨hu.1.le, hu.2.le⟩)
      unfold Near at this
      rwa [Line.val_line] at this) (by exact_mod_cast off)
  rw [e1, e2, intervalIntegral.integral_const_mul, Span.unit_eq, mul_comm] at b
  unfold Span.integral Span.times Fix.Holds
  rw [hp]
  exact b

section Rows

variable {t : Loft} {f f' : ℕ → ℕ → ℝ → ℝ × ℝ} (r : Rows t f f')

theorem size_lines (b n : ℕ) (m h : ℚ) (s : Span) : (s.lines b n m h).x.c.size = n + 1 ∧ (s.lines b n m h).y.c.size = n + 1 := by
  simp [Span.lines, Span.rounded]

include r

theorem Rows.continuous {i j : ℕ} (hi : i < t.spans.size) (hj : j < t.around) : Continuous fun x => (f i j x) :=
  (continuous_iff_continuousAt.2 fun x => (r.deriv i hi j hj x).1.continuousAt).prodMk
    (continuous_iff_continuousAt.2 fun x => (r.deriv i hi j hj x).2.continuousAt)

/-- One stretch adds the integral along it. -/
theorem half_spec {p q j : ℕ} (hp : p < t.spans.size) (hq : q < t.spans.size) (hj : j < t.around) (m h : ℚ)
    (h0 : 0 < h) {s : Fix} {S : ℝ}
    (hs : s.Holds fine S) :
    (s + (Span.integral ((t.spans[p]!)[j]!.lines B Span.degree m h).x ((t.spans[q]!)[j]!.lines B Span.degree m h).dy -
      Span.integral ((t.spans[p]!)[j]!.lines B Span.degree m h).y ((t.spans[q]!)[j]!.lines B Span.degree m h).dx)).Holds fine
      (S + ∫ x in ((m : ℝ) - h)..(m + h), swept (f p j x) (f' q j x)) := by
  have cf := r.continuous hp hj
  have cd := r.cont q hq j hj
  have np := r.near p hp j hj Span.degree m h (by simp [Span.degree])
  have nq := r.near q hq j hj Span.degree m h (by simp [Span.degree])
  have h0' : (0 : ℝ) < h := by exact_mod_cast h0
  have a := integral_holds (size_lines B Span.degree m h _).1 (by omega) (by simp [Span.degree])
      (F := fun u => (f p j (m + h * u)).1) (G := fun u => h * (f' q j (m + h * u)).2)
    (by fun_prop) (by fun_prop) (fun u hu => (np u 0 hu).1.1) fun u hu => (nq u 0 hu).2.2
  have b := integral_holds (size_lines B Span.degree m h _).2 (by omega) (by simp [Span.degree])
      (F := fun u => (f p j (m + h * u)).2) (G := fun u => h * (f' q j (m + h * u)).1)
    (by fun_prop) (by fun_prop) (fun u hu => (np u 0 hu).1.2) fun u hu => (nq u 0 hu).2.1
  have e : ∫ x in ((m : ℝ) - h)..(m + h),
      swept (f p j x) (f' q j x) = (∫ u in (-1 : ℝ)..1, (f p j (m + h * u)).1 * (h * (f' q j (m + h * u)).2)) -
      ∫ u in (-1 : ℝ)..1, (f p j (m + h * u)).2 * (h * (f' q j (m + h * u)).1) := by
    rw [← intervalIntegral.integral_sub ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _)]
    have k := intervalIntegral.mul_integral_comp_add_mul (a := -1) (b := 1) (f := fun x => swept (f p j x) (f' q j x)) (h : ℝ) m
    rw [show (m : ℝ) + h * -1 = m - h by ring, show (m : ℝ) + h * 1 = m + h by ring] at k
    rw [← k, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun u _ => by simp only [swept]; ring
  rw [e]
  exact Fix.holds_add hs (Fix.holds_sub a b)

theorem piece_spec {p q j : ℕ} (hp : p < t.spans.size) (hq : q < t.spans.size) (hj : j < t.around) {s : Fix} {S : ℝ}
    (hs : s.Holds fine S) :
    ((((t.spans[p]!)[j]!.halves B).toList.zip ((t.spans[q]!)[j]!.halves B).toList).foldl
      (fun a (p, q) => a + (Span.integral p.x q.dy - Span.integral p.y q.dx)) s).Holds fine
        (S + ∫ x in (0 : ℝ)..1, swept (f p j x) (f' q j x)) := by
  have cf := r.continuous hp hj
  have cd := r.cont q hq j hj
  have c : Continuous fun x => swept (f p j x) (f' q j x) := by unfold swept; fun_prop
  have a := half_spec r hp hq hj (3 / 4) (1 / 4) (by norm_num) (half_spec r hp hq hj (1 / 4) (1 / 4) (by norm_num) hs)
  rw [show ((1 / 4 : ℚ) : ℝ) - (1 / 4 : ℚ) = 0 by norm_num, show ((1 / 4 : ℚ) : ℝ) + (1 / 4 : ℚ) = 1 / 2 by norm_num,
    show ((3 / 4 : ℚ) : ℝ) - (1 / 4 : ℚ) = 1 / 2 by norm_num, show ((3 / 4 : ℚ) : ℝ) + (1 / 4 : ℚ) = 1 by norm_num, add_assoc,
    intervalIntegral.integral_add_adjacent_intervals (c.intervalIntegrable _ _) (c.intervalIntegrable _ _)] at a
  exact a

end Rows

/-- The sum over the pieces of two outlines, each cut in two. -/
theorem fold_halves {α β γ : Type} [Inhabited α] (R : γ → ℝ → Prop) (step : γ → β × β → γ) (H : α → List β)
    (two : ∀ s, (H s).length = 2)
    (a : List α) : ∀ (b : List α) (V : ℕ → ℝ), a.length = b.length →
      (∀ j < a.length, ∀ s S, R s S → R (((H a[j]!).zip (H b[j]!)).foldl step s) (S + V j)) →
      ∀ s S, R s S → R (((a.flatMap H).zip (b.flatMap H)).foldl step s) (S + ∑ j ∈ range a.length, V j) := by
  induction a with
  | nil => intro b V l _ s S h; simpa using h
  | cons x a ih =>
    intro b V l each s S h
    cases b with
    | nil => simp at l
    | cons y b =>
      have h0 := each 0 (by simp) s S h
      have := ih b (fun j => V (j + 1)) (by simpa using l)
          (fun j hj s S h => by simpa using each (j + 1) (by simpa using hj) s S h) _ _ h0
      rw [List.flatMap_cons, List.flatMap_cons, List.zip_append (by rw [two, two]), List.foldl_append, List.length_cons,
        sum_range_succ',
        add_comm (∑ j ∈ range a.length, V (j + 1)), ← add_assoc]
      simpa using this

theorem length_halves (b : ℕ) (s : Span) : (s.halves b).toList.length = 2 := by rw [Span.halves]; rfl

/-- Each two outlines of a loft have the same number of pieces. -/
def Even (t : Loft) : Prop := ∀ i < t.spans.size, (t.spans[i]!).size = t.around

theorem formsOf_at {s : Array (Array Span)} {p q : ℕ} (hp : p < s.size) (hq : q < s.size) :
    ((formsOf s)[p]!)[q]! = Outline.twiceArea ((s[p]!).flatMap (·.halves B)) ((s[q]!).flatMap (·.halves B)) := by
  rw [getElem!_pos s p hp, getElem!_pos s q hq]; simp [formsOf, hp, hq]

theorem formsOf_spec {t : Loft} {f f' : ℕ → ℕ → ℝ → ℝ × ℝ} (r : Rows t f f') (even : Even t) {p q : ℕ} (hp : p < t.spans.size)
    (hq : q < t.spans.size) :
    (((formsOf t.spans)[p]!)[q]!).Holds fine (around2 f f' t.around p q) := by
  have ep := even p hp; have eq := even q hq
  rw [formsOf_at hp hq, Outline.twiceArea, ← Array.foldl_toList, Array.toList_zip, Array.toList_flatMap, Array.toList_flatMap]
  have := fold_halves (Fix.Holds fine) (fun a (p, q) => a + (Span.integral p.x q.dy - Span.integral p.y q.dx))
      (fun s => (s.halves B).toList)
    (length_halves B) (t.spans[p]!).toList (t.spans[q]!).toList (fun j => ∫ x in (0 : ℝ)..1, swept (f p j x) (f' q j x))
    (by rw [Array.length_toList, Array.length_toList, ep, eq]) (fun j hj s S h => by
      have hj : j < t.around := by rwa [Array.length_toList, ep] at hj
      have := piece_spec r hp hq hj h
      rwa [Array.getElem!_toList, Array.getElem!_toList]) Fix.zero 0 Fix.holds_zero
  rw [zero_add, Array.length_toList, ep] at this
  exact this

/-! ### Sums over the forms -/

theorem foldl_holds {ι : Type} (g : ι → Iv) (G : ι → ℝ) :
    ∀ (l : List ι), (∀ i ∈ l, (g i).Holds (G i)) → ∀ (s : Iv) (S : ℝ), s.Holds S →
    (l.foldl (fun s i => s + g i) s).Holds (S + (l.map G).sum)
  | [], _, s, S, h => by simpa using h
  | i :: l, k, s, S, h => by
    rw [List.foldl_cons, List.map_cons, List.sum_cons, ← add_assoc]
    exact foldl_holds g G l (fun j m => k j (List.mem_cons_of_mem _ m)) _ _ (Iv.holds_add h (k i (List.mem_cons_self ..)))

theorem weighed_eq (t : Loft) (w : ℕ → ℕ → ℚ) :
    t.weighed w = (List.range t.forms.size).foldl (fun s i => (List.range t.forms.size).foldl
    (fun s j => s + Iv.ofRat (w i j / 2) * ((t.forms[i]!)[j]!).toIv fine) s) (Iv.ofRat 0) := by
  simp [weighed, List.range_eq_range']

theorem weighed_spec {t : Loft} {I : ℕ → ℕ → ℝ}
    (h : ∀ i < t.forms.size, ∀ j < t.forms.size, ((t.forms[i]!)[j]!).Holds fine (I i j)) (w : ℕ → ℕ → ℚ) :
    (t.weighed w).Holds (∑ i ∈ range t.forms.size, ∑ j ∈ range t.forms.size, w i j / 2 * I i j) := by
  have inner : ∀ i < t.forms.size, ∀ (s : Iv) (S : ℝ), s.Holds S → ((List.range t.forms.size).foldl
      (fun s j => s + Iv.ofRat (w i j / 2) * ((t.forms[i]!)[j]!).toIv fine) s).Holds
        (S + ∑ j ∈ range t.forms.size, w i j / 2 * I i j) := fun i hi s S hs => by
    have := foldl_holds (fun j => Iv.ofRat (w i j / 2) * ((t.forms[i]!)[j]!).toIv fine) (fun j => (w i j : ℝ) / 2 * I i j)
        (List.range t.forms.size)
      (fun j hj => by
        have a := Iv.holds_ofRat (w i j / 2)
        push_cast at a
        exact Iv.holds_mul a (Fix.holds_toIv (h i hi j (List.mem_range.1 hj)))) s S hs
    exact this
  have outer : ∀ n ≤ t.forms.size, ((List.range n).foldl (fun s i => (List.range t.forms.size).foldl
      (fun s j => s + Iv.ofRat (w i j / 2) * ((t.forms[i]!)[j]!).toIv fine) s) (Iv.ofRat 0)).Holds
        (∑ i ∈ range n, ∑ j ∈ range t.forms.size, w i j / 2 * I i j) := by
    intro n
    induction n with
    | zero => intro _; simpa using Iv.holds_ofRat 0
    | succ n ih =>
      intro hn
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, sum_range_succ]
      exact inner n (by omega) _ _ (ih (by omega))
  rw [weighed_eq]
  exact outer _ le_rfl

theorem unscaled_spec {t : Loft} {n : ℕ} {x : Iv} {X : ℝ} (h : x.Holds X) :
    (t.unscaled n x).Holds (X * (2 : ℝ) ^ (t.scale * n)) := by
  have e : ((if t.scale * n ≥ 0 then ((2 ^ (t.scale * n).toNat : ℕ) : ℚ) else mkRat 1 (2 ^ (-(t.scale * n)).toNat) : ℚ) : ℝ) =
      (2 : ℝ) ^ (t.scale * n) := by
    split_ifs with k
    · obtain ⟨m, e⟩ := Int.eq_ofNat_of_zero_le k
      rw [e]; simp
    · obtain ⟨m, e⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -(t.scale * n) by omega)
      rw [e, show t.scale * n = -(m : ℤ) by omega, Rat.mkRat_eq_div]; simp [zpow_neg]
  have p : (0 : ℝ) < (2 : ℝ) ^ (t.scale * n) := by positivity
  unfold unscaled Iv.Holds
  dsimp only
  push_cast at e ⊢
  rw [e]
  exact ⟨mul_le_mul_of_nonneg_right h.1 p.le, mul_le_mul_of_nonneg_right h.2 p.le⟩

/-! ### The integral over the height -/

theorem Cubic.continuous_at (k : Cubic) : Continuous k.at_ := by unfold Cubic.at_; fun_prop

/-- The integral of the product of two weights, as the kernel sums it. -/
theorem integral_weights (p q : Cubic) : (((List.range 4).foldl (init := (0 : ℚ)) fun s a =>
    (List.range 4).foldl (init := s) fun s b => s + p[a]! * q[b]! / (a + b + 1 : ℕ) : ℚ) : ℝ) = ∫ u in (0 : ℝ)..1,
      p.at_ u * q.at_ u := by
  have e : ∀ u : ℝ, p.at_ u * q.at_ u = ∑ a ∈ Finset.range 4, ∑ b ∈ Finset.range 4, ((p[a]! : ℝ) * q[b]!) * u ^ (a + b) :=
    fun u => by
    simp only [Cubic.at_, sum_range_succ, range_zero, sum_empty]; ring
  simp only [e]
  rw [intervalIntegral.integral_finsetSum fun a _ => (by fun_prop : Continuous _).intervalIntegrable _ _]
  have i : ∀ a ∈ Finset.range 4, ∫ u in (0 : ℝ)..1, ∑ b ∈ Finset.range 4,
      ((p[a]! : ℝ) * q[b]!) * u ^ (a + b) = ∑ b ∈ Finset.range 4, (p[a]! : ℝ) * q[b]! / (a + b + 1) := fun a _ => by
    rw [intervalIntegral.integral_finsetSum fun b _ => (by fun_prop : Continuous _).intervalIntegrable _ _]
    refine sum_congr rfl fun b _ => ?_
    rw [intervalIntegral.integral_const_mul, integral_pow]
    push_cast
    simp; ring
  rw [sum_congr rfl i]
  simp only [List.range_succ, List.range_zero, List.nil_append, List.foldl_append, List.foldl_cons, List.foldl_nil,
    sum_range_succ, range_zero, sum_empty]
  push_cast
  ring

/-- The area of the cross-section at the share `u` of the layer `k`, with a sign, in the loft's units. -/
noncomputable def sectionArea (t : Loft) (f f' : ℕ → ℕ → ℝ → ℝ × ℝ) (k : ℕ) (u : ℝ) : ℝ :=
  ∑ i ∈ range t.spans.size, ∑ j ∈ range t.spans.size,
    ((t.weights[k]!)[i]!).at_ u * ((t.weights[k]!)[j]!).at_ u / 2 * around2 f f' t.around i j

theorem continuous_sectionArea (t : Loft) (f f' : ℕ → ℕ → ℝ → ℝ × ℝ) (k : ℕ) : Continuous (sectionArea t f f' k) := by
  unfold sectionArea
  refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
  have := Cubic.continuous_at ((t.weights[k]!)[i]!); have := Cubic.continuous_at ((t.weights[k]!)[j]!)
  fun_prop

theorem weighedVolume_spec {t : Loft} {f f' : ℕ → ℕ → ℝ → ℝ × ℝ} (r : Rows t f f') (even : Even t)
    (made : t.forms = formsOf t.spans) (flat : t.isTilted = false) :
    t.volume.Holds ((∑ k ∈ range t.weights.size, ((t.heights[k + 1]! : ℝ) - t.heights[k]!) * ∫ u in (0 : ℝ)..1,
      sectionArea t f f' k u) *
      (2 : ℝ) ^ (t.scale * 2)) := by
  have sz : t.forms.size = t.spans.size := by rw [made]; simp [formsOf]
  unfold volume weighedVolume
  refine unscaled_spec (n := 2) ?_
  simp only [flat, Bool.false_eq_true, ite_false]
  have h := weighed_spec (t := t) (I := around2 f f' t.around)
      (fun i hi j hj => by rw [made]; exact formsOf_spec r even (sz ▸ hi) (sz ▸ hj))
    fun i j => (List.range t.weights.size).foldl (init := 0) fun s k => s + (t.heights[k + 1]! - t.heights[k]!) *
      ((List.range 4).foldl (init := (0 : ℚ)) fun s a => (List.range 4).foldl (init := s) fun s b =>
        s + ((t.weights[k]!)[i]!)[a]! * ((t.weights[k]!)[j]!)[b]! / (a + b + 1 : ℕ))
  convert h using 1
  have fold : ∀ (g : ℕ → ℚ) (n : ℕ), (((List.range n).foldl (init := (0 : ℚ)) fun s k => s + g k : ℚ) : ℝ) = ∑ k ∈ range n,
      (g k : ℝ) := by
    intro g n
    induction n with
    | zero => simp
    | succ n ih => rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, sum_range_succ]; push_cast; rw [ih]
  simp only [fold, sz]
  have each : ∀ k, ∫ u in (0 : ℝ)..1, sectionArea t f f' k u = ∑ i ∈ range t.spans.size, ∑ j ∈ range t.spans.size,
      (∫ u in (0 : ℝ)..1, ((t.weights[k]!)[i]!).at_ u * ((t.weights[k]!)[j]!).at_ u) / 2 * around2 f f' t.around i j :=
        fun k => by
    have c := fun i : ℕ => Cubic.continuous_at ((t.weights[k]!)[i]!)
    unfold sectionArea
    rw [intervalIntegral.integral_finsetSum fun i _ =>
      (continuous_finsetSum _ fun j _ => by have := c i; have := c j; fun_prop).intervalIntegrable _ _]
    refine sum_congr rfl fun i _ => ?_
    rw [intervalIntegral.integral_finsetSum fun j _ =>
      (by have := c i; have := c j; fun_prop : Continuous _).intervalIntegrable _ _]
    refine sum_congr rfl fun j _ => ?_
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_div]
  simp only [each, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_div, sum_mul]
  refine sum_congr rfl fun k _ => ?_
  rw [Rat.cast_mul, integral_weights]
  push_cast
  ring

end LeanKernel.Loft
