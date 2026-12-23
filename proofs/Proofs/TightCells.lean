import LeanKernel.Tight
import Proofs.Held

/-!
# The volume in a cell

The kernel cuts a box into cells and bounds the volume of a solid in each. This file proves that the volume in a cell is that in its
parts, and that the bounds of a cell that come from half-spaces near its surfaces are right.

## Main definitions

* `LeanKernel.Tight.Part`: two whole numbers bound the volume of a part of the cell from -1 to 1.

## Main statements

* `LeanKernel.Tight.slice`: the volume between two places along an axis, from that of the part moved to the whole cell.
* `LeanKernel.Tight.share_spec`: the bounds for one surface.
* `LeanKernel.Tight.shared_spec`: the bounds for a recipe from those for its surfaces.

## Tags

volume, half-space, bisection, interval arithmetic
-/

open MeasureTheory

namespace LeanKernel
namespace Tight

/-! ### The cell from -1 to 1 -/

/-- The cell from -1 to 1 along each axis, without its three lower faces. -/
def cell : Set R3 := (⟨(-1, -1, -1), (1, 1, 1)⟩ : Box).set

theorem mem_cell {t : R3} : t ∈ cell ↔ ∀ i, -1 < t i ∧ t i ≤ 1 := by
  rw [cell, Box.mem_set]; simp [Fin.forall_fin_succ]

theorem cell_right : (⟨(-1, -1, -1), (1, 1, 1)⟩ : Box).Right := by simp [Box.Right]

theorem cell_measurable : MeasurableSet cell := Box.measurable _

theorem cell_real : volume.real cell = 8 := by
  rw [cell, Box.real cell_right]; norm_num [Box.volume]

theorem cell_finite (S : Set R3) : volume (S ∩ cell) ≠ ⊤ := Box.finite _ S

theorem cell_within {t : R3} (h : t ∈ cell) : Linear.Within (V3.at_ t) :=
  have h := mem_cell.1 h
  ⟨abs_le.2 ⟨(h 0).1.le, (h 0).2⟩, abs_le.2 ⟨(h 1).1.le, (h 1).2⟩, abs_le.2 ⟨(h 2).1.le, (h 2).2⟩⟩

theorem inter_le {S T : Set R3} (h : S ∩ cell ⊆ T) : volume.real (S ∩ cell) ≤ volume.real (T ∩ cell) :=
  measureReal_mono (Set.subset_inter h Set.inter_subset_right) (cell_finite T)

/-! ### Parts of the cell -/

/-- The axis with the number `a`. -/
def axis (a : ℕ) : Fin 3 := if a = 0 then 0 else if a = 1 then 1 else 2

/-- The point of the cell that the point `t` of its part along the axis `a` is. -/
def slide (a : ℕ) (m r : ℝ) (t : R3) : R3 := fun i => if i = axis a then m + r * t i else t i

theorem at_slide (a : ℕ) (m r : ℤ) (t : R3) : V3.at_ (slide a (real m) (real r) t) = Poly.into a m r (V3.at_ t) := by
  unfold Poly.into slide axis V3.at_
  split_ifs <;> simp

theorem slide_continuous (a : ℕ) (m r : ℝ) : Continuous (slide a m r) := by
  refine continuous_pi fun i => ?_
  unfold slide; split_ifs <;> fun_prop

/-- A set seen in other coordinates along the axes. -/
theorem volume_stretch (m : R3) {r : R3} (hr : ∀ i, 0 < r i) (S : Set R3) :
    volume ((fun (t : R3) i => m i + r i * t i) ⁻¹' S) = ENNReal.ofReal (∏ i, r i)⁻¹ * volume S := by
  have p : 0 < ∏ i, r i := Finset.prod_pos fun i _ => hr i
  have e : (fun (t : R3) i => m i + r i * t i) = (fun x => m + x) ∘ (Matrix.toLin' (Matrix.diagonal r)) := by
    funext t i
    simp [Matrix.toLin'_apply, Matrix.mulVec_diagonal]
  have l : LinearMap.det (Matrix.toLin' (Matrix.diagonal r)) = ∏ i, r i := by rw [LinearMap.det_toLin', Matrix.det_diagonal]
  rw [e, Set.preimage_comp, Measure.addHaar_preimage_linearMap _ (by rw [l]; exact p.ne'), l, abs_of_pos (inv_pos.2 p),
    measure_preimage_add]

theorem volume_slide (a : ℕ) {m r : ℝ} (hr : 0 < r) (S : Set R3) : volume (slide a m r ⁻¹' S) = ENNReal.ofReal r⁻¹ * volume S := by
  have e : slide a m r = fun t i => (if i = axis a then m else 0) + (if i = axis a then r else 1) * t i := by
    funext t i; unfold slide; split_ifs <;> simp
  rw [e, volume_stretch _ (fun i => by split_ifs <;> simp [hr])]
  simp

/-- The volume of a set between the places `x` and `y` along an axis, from that of the set moved so that this part is the cell. -/
theorem slice (a : ℕ) {x y : ℝ} (hx : -1 ≤ x) (hy : y ≤ 1) (h : x < y) (S : Set R3) :
    volume.real (S ∩ {t | x < t (axis a) ∧ t (axis a) ≤ y} ∩ cell) = (y - x) / 2 * volume.real (slide a ((x + y) / 2) ((y - x) / 2) ⁻¹' S ∩ cell) := by
  have r0 : 0 < (y - x) / 2 := by linarith
  have e : slide a ((x + y) / 2) ((y - x) / 2) ⁻¹' S ∩ cell =
      slide a ((x + y) / 2) ((y - x) / 2) ⁻¹' (S ∩ {t | x < t (axis a) ∧ t (axis a) ≤ y} ∩ cell) := by
    ext t
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, mem_cell]
    rw [and_assoc]
    refine and_congr_right fun _ => ⟨fun k => ⟨?_, fun i => ?_⟩, fun k i => ?_⟩
    · have := k (axis a)
      simp only [slide, ite_true]; constructor <;> nlinarith
    · have := k i
      simp only [slide]; split_ifs
      · constructor <;> nlinarith
      · exact this
    · by_cases j : i = axis a
      · have := k.1
        simp only [slide, ite_true] at this
        rw [j]; constructor <;> nlinarith
      · have := k.2 i
        simpa only [slide, j, ite_false] using this
  rw [e, Measure.real, Measure.real, volume_slide a r0, ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_pos.2 r0).le]
  field_simp

/-- The parts of a set on the two sides of a place along an axis make up the set. -/
theorem slabs (a : ℕ) {S : Set R3} (hS : MeasurableSet S) {x y z : ℝ} (h : x ≤ y) (k : y ≤ z) :
    volume.real (S ∩ {t | x < t (axis a) ∧ t (axis a) ≤ z} ∩ cell) =
      volume.real (S ∩ {t | x < t (axis a) ∧ t (axis a) ≤ y} ∩ cell) + volume.real (S ∩ {t | y < t (axis a) ∧ t (axis a) ≤ z} ∩ cell) := by
  have m : MeasurableSet {t : R3 | y < t (axis a) ∧ t (axis a) ≤ z} :=
    (measurableSet_lt measurable_const (measurable_pi_apply _)).inter (measurableSet_le (measurable_pi_apply _) measurable_const)
  rw [← measureReal_union ?_ ((hS.inter m).inter cell_measurable) (cell_finite _) (cell_finite _)]
  · congr 1; ext t
    simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨s, p, q⟩, c⟩
      rcases le_or_gt (t (axis a)) y with l | l
      · exact .inl ⟨⟨s, p, l⟩, c⟩
      · exact .inr ⟨⟨s, l, q⟩, c⟩
    · rintro (⟨⟨s, p, q⟩, c⟩ | ⟨⟨s, p, q⟩, c⟩)
      · exact ⟨⟨s, p, q.trans k⟩, c⟩
      · exact ⟨⟨s, h.trans_lt p, q⟩, c⟩
  · rw [Set.disjoint_left]
    rintro t ⟨⟨-, -, p⟩, -⟩ ⟨⟨-, q, -⟩, -⟩
    exact absurd p (not_le.2 q)

theorem whole_slab (a : ℕ) (S : Set R3) : S ∩ {t | (-1 : ℝ) < t (axis a) ∧ t (axis a) ≤ 1} ∩ cell = S ∩ cell := by
  ext t; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, mem_cell]
  exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2 _⟩, h.2⟩⟩

/-! ### Bounds from the surfaces -/

/-- The volume of the part of the cell in `S` is between two numbers, in multiples of `2⁻ᵇ`. -/
def Part (S : Set R3) (q : ℤ × ℤ) : Prop := (q.1 : ℝ) ≤ (one : ℤ) * volume.real (S ∩ cell) ∧ (one : ℤ) * volume.real (S ∩ cell) ≤ q.2

theorem part_whole (S : Set R3) : Part S (0, 8 * one) := by
  have h : volume.real (S ∩ cell) ≤ 8 := by
    rw [← cell_real]; exact measureReal_mono Set.inter_subset_right (by simpa using cell_finite Set.univ)
  have := one_pos
  exact ⟨by push_cast; exact mul_nonneg this.le measureReal_nonneg, by push_cast; nlinarith⟩

theorem Part.rest {S : Set R3} (hS : MeasurableSet S) {q : ℤ × ℤ} (h : Part S q) : Part Sᶜ (shared.rest q) := by
  have e := measureReal_inter_add_sdiff (μ := volume) (s := cell) hS (by simpa using cell_finite Set.univ)
  rw [cell_real, Set.inter_comm, show cell \ S = Sᶜ ∩ cell by ext p; simp [and_comm]] at e
  have e : (one : ℤ) * volume.real (S ∩ cell) + (one : ℤ) * volume.real (Sᶜ ∩ cell) = 8 * (one : ℤ) := by rw [← mul_add, e]; ring
  have := h.1; have := h.2
  simp only [Part, shared.rest]; push_cast; constructor <;> linarith

theorem Part.meet {S T : Set R3} (hT : MeasurableSet T) {q r : ℤ × ℤ} (h : Part S q) (k : Part T r) : Part (S ∩ T) (shared.meet q r) := by
  have e : volume.real ((S ∩ cell) ∪ (T ∩ cell)) + volume.real ((S ∩ cell) ∩ (T ∩ cell)) = volume.real (S ∩ cell) + volume.real (T ∩ cell) :=
    measureReal_union_add_inter (hT.inter cell_measurable) (cell_finite S) (cell_finite T)
  have i : (S ∩ cell) ∩ (T ∩ cell) = (S ∩ T) ∩ cell := by ext p; simp only [Set.mem_inter_iff]; tauto
  have u : volume.real ((S ∩ cell) ∪ (T ∩ cell)) ≤ 8 := by
    rw [← cell_real, ← Set.union_inter_distrib_right]
    exact measureReal_mono Set.inter_subset_right (by simpa using cell_finite Set.univ)
  rw [i] at e
  have o := one_pos
  have e : ((one : ℤ) : ℝ) * volume.real (S ∩ cell) + (one : ℤ) * volume.real (T ∩ cell) - 8 * (one : ℤ) ≤ (one : ℤ) * volume.real (S ∩ T ∩ cell) := by
    nlinarith
  refine ⟨?_, ?_⟩
  · simp only [shared.meet]; push_cast
    refine max_le (mul_nonneg o.le measureReal_nonneg) ?_
    have := h.1; have := k.1; linarith
  · simp only [shared.meet]; push_cast
    exact le_min ((mul_le_mul_of_nonneg_left (inter_le (S := S ∩ T) (T := S) fun _ m => m.1.1) o.le).trans h.2)
      ((mul_le_mul_of_nonneg_left (inter_le (S := S ∩ T) (T := T) fun _ m => m.1.2) o.le).trans k.2)

/-- The points where a recipe over numbered surfaces is, with `G t i` for whether `t` is inside the surface `i`. -/
def region (t : Tree) (G : R3 → ℕ → Bool) : Set R3 := {x | t.eval (G x) = true}

theorem region_measurable {G : R3 → ℕ → Bool} (h : ∀ i, MeasurableSet {x | G x i = true}) : ∀ t : Tree, MeasurableSet (region t G)
  | .all x => by cases x <;> simp [region, Tree.eval]
  | .lit i flip => by
    cases flip
    · simpa [region, Tree.eval] using h i
    · have := (h i).compl
      simpa [region, Tree.eval, Set.compl_ofPred] using this
  | .both a b => by
    have := (region_measurable h a).inter (region_measurable h b)
    simpa [region, Tree.eval, Set.ofPred_and] using this
  | .either a b => by
    have := (region_measurable h a).union (region_measurable h b)
    simpa [region, Tree.eval, Set.ofPred_or] using this
  | .but a b => by
    have := (region_measurable h a).inter (region_measurable h b).compl
    convert this using 1; ext x; simp [region, Tree.eval]

/-- The bounds of a recipe from those of its surfaces. -/
theorem shared_spec {G : R3 → ℕ → Bool} (h : ∀ i, MeasurableSet {x | G x i = true}) {f : ℕ → ℤ × ℤ} (k : ∀ i, Part {x | G x i = true} (f i)) :
    ∀ t : Tree, Part (region t G) (shared f t)
  | .all x => by
    cases x
    · simp [region, Tree.eval, shared, Part]
    · simp [region, Tree.eval, shared, Part, cell_real, mul_comm]
  | .lit i flip => by
    cases flip
    · simpa [region, Tree.eval, shared] using k i
    · have := (k i).rest (h i)
      simpa [region, Tree.eval, shared, shared.rest, Set.compl_ofPred] using this
  | .both a b => by
    have := (shared_spec h k a).meet (region_measurable h b) (shared_spec h k b)
    simpa [region, Tree.eval, shared, Set.ofPred_and] using this
  | .either a b => by
    have ma := region_measurable h a; have mb := region_measurable h b
    have := (((shared_spec h k a).rest ma).meet mb.compl ((shared_spec h k b).rest mb)).rest (ma.compl.inter mb.compl)
    have e : region (.either a b) G = ((region a G)ᶜ ∩ (region b G)ᶜ)ᶜ := by ext x; simp [region, Tree.eval, or_iff_not_and_not]
    rw [e]; exact this
  | .but a b => by
    have := (shared_spec h k a).meet (region_measurable h b).compl ((shared_spec h k b).rest (region_measurable h b))
    have e : region (.but a b) G = region a G ∩ (region b G)ᶜ := by ext x; simp [region, Tree.eval]
    rw [e]; exact this

/-! ### Bounds from a half-space -/

theorem halved_spec {a b c : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (t : ℤ) :
    ((Poly.halved a b c t : ℤ) : ℝ) ≤ (one : ℤ) * volume.real ({x : R3 | a * x 0 + b * x 1 + c * x 2 ≤ (t : ℝ)} ∩ cell) ∧
      (one : ℤ) * volume.real ({x : R3 | a * x 0 + b * x 1 + c * x 2 ≤ (t : ℝ)} ∩ cell) ≤ (Poly.halved a b c t : ℤ) + 1 := by
  set S : Set R3 := {x : R3 | a * x 0 + b * x 1 + c * x 2 ≤ (t : ℝ)} with hS
  obtain ⟨n, h⟩ := half_spec (m := 0) (u := 1) (fun _ => zero_lt_one) (x := a) (y := b) (z := c) (by exact_mod_cast ha) (by exact_mod_cast hb)
    (by exact_mod_cast hc) t
  have e : volume.real (S ∩ cell) = 8 * (halfShare a b c t : ℚ) := by
    rw [Measure.real, ← ENNReal.toReal_ofReal (r := 8 * ((halfShare a b c t : ℚ) : ℝ)) (by positivity)]
    congr 1
    simp only [Pi.one_apply, mul_one] at h
    rw [← h]; congr 1; ext x
    simp only [S, Set.mem_inter_iff, Set.mem_ofPred_eq, mem_cell, Pi.zero_apply, Set.mem_Ioc]
    simp [and_comm]
  rw [e]
  let cube := fun (x : ℤ) => max x 0 * max x 0 * max x 0
  let top := cube (t + a + b + c) - cube (t + a + b - c) - cube (t + a - b + c) - cube (t - a + b + c) +
    cube (t + a - b - c) + cube (t - a + b - c) + cube (t - a - b + c) - cube (t - a - b - c)
  have k0 : 6 * a * b * c ≠ 0 := by simp [ha, hb, hc]
  have q : ((one : ℤ) : ℝ) * (8 * (halfShare a b c t : ℚ)) = ((top * one : ℤ) : ℝ) / ((6 * a * b * c : ℤ) : ℝ) := by
    have a0 : (a : ℝ) ≠ 0 := by exact_mod_cast ha
    have b0 : (b : ℝ) ≠ 0 := by exact_mod_cast hb
    have c0 : (c : ℝ) ≠ 0 := by exact_mod_cast hc
    simp only [halfShare, top, cube]
    push_cast
    field_simp
    ring_nf
  have floor : ∀ {x k : ℤ}, 0 < k → ((x / k : ℤ) : ℝ) ≤ (x : ℝ) / k ∧ (x : ℝ) / k ≤ (x / k : ℤ) + 1 := fun {x k} k0 => by
    have k1 : (0 : ℝ) < k := by exact_mod_cast k0
    have u : ((k * (x / k) : ℤ) : ℝ) ≤ x := by exact_mod_cast Int.mul_ediv_self_le k0.ne'
    have v : (x : ℝ) < ((k * (x / k) + k : ℤ) : ℝ) := by exact_mod_cast Int.lt_mul_ediv_self_add k0
    push_cast at u v
    exact ⟨by rw [le_div_iff₀ k1]; linarith, by rw [div_le_iff₀ k1]; linarith⟩
  rw [q]
  have w : Poly.halved a b c t = if 6 * a * b * c < 0 then -(top * one) / -(6 * a * b * c) else top * one / (6 * a * b * c) := rfl
  rw [w]
  split_ifs with s
  · have := floor (x := -(top * one)) (neg_pos.2 s)
    rwa [Int.cast_neg, Int.cast_neg, neg_div_neg_eq] at this
  · exact floor (lt_of_le_of_ne (not_lt.1 s) k0.symm)

/-- The terms of degree at most one in a sum over all terms. -/
theorem sum_low {n : ℕ} (h : n ≠ 0) (g : ℕ → ℕ → ℕ → ℝ) :
    ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1), (if i + j + k > 1 then 0 else g i j k) =
      g 0 0 0 + g 1 0 0 + g 0 1 0 + g 0 0 1 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h
  have b : ∀ x y : ℕ, 1 < x + (y + 1 + 1) := fun x y => by omega
  simp [Finset.sum_range_succ', b]
  ring

/-- What a polynomial is near, times two, is linear but for a remainder. -/
theorem linear_near {p : Poly} {t : V3 ℝ} {r : ℝ} (ht : Linear.Within t) (h : p.Near t r) (n : p.n ≠ 0) :
    |2 * r - (2 * p.at_ 0 0 0 + (p.total fun i j k x => if (i + j + k > 1 && Poly.even i j k) = true then x else 0 : ℤ) +
        2 * (p.at_ 1 0 0 * t.x + p.at_ 0 1 0 * t.y + p.at_ 0 0 1 * t.z))| ≤
      2 * p.off + (p.total fun i j k x => if i + j + k > 1 then if Poly.even i j k = true then size x else 2 * size x else 0 : ℤ) := by
  have h := abs_le.1 h
  have v : Cube.val p.n (Poly.coeff p.toCube) t = ∑ i ∈ Finset.range (p.n + 1), ∑ j ∈ Finset.range (p.n + 1), ∑ k ∈ Finset.range (p.n + 1),
      t.x ^ i * t.y ^ j * t.z ^ k * p.at_ i j k := weigh_flat p.n _ (t.x ^ ·) (t.y ^ ·) (t.z ^ ·)
  have low := sum_low n fun i j k => 2 * (t.x ^ i * t.y ^ j * t.z ^ k * p.at_ i j k)
  have term : ∀ (i j k : ℕ) (x : ℤ),
      ((if (i + j + k > 1 && Poly.even i j k) = true then x else 0 : ℤ) : ℝ) - (if i + j + k > 1 then if Poly.even i j k = true then size x else 2 * size x else 0 : ℤ) +
          (if i + j + k > 1 then 0 else 2 * (t.x ^ i * t.y ^ j * t.z ^ k * x)) ≤ 2 * (t.x ^ i * t.y ^ j * t.z ^ k * x) ∧
      2 * (t.x ^ i * t.y ^ j * t.z ^ k * x) ≤
        ((if (i + j + k > 1 && Poly.even i j k) = true then x else 0 : ℤ) : ℝ) + (if i + j + k > 1 then if Poly.even i j k = true then size x else 2 * size x else 0 : ℤ) +
          (if i + j + k > 1 then 0 else 2 * (t.x ^ i * t.y ^ j * t.z ^ k * x)) := by
    intro i j k x
    have m : |t.x ^ i * t.y ^ j * t.z ^ k| ≤ 1 := mul_le (mul_le (Poly.pow_le ht.1 i) (Poly.pow_le ht.2.1 j)) (Poly.pow_le ht.2.2 k)
    have e : Poly.even i j k = true → 0 ≤ t.x ^ i * t.y ^ j * t.z ^ k := fun e => by
      simp only [Poly.even, Bool.and_eq_true, beq_iff_eq, ← Nat.even_iff] at e
      exact mul_nonneg (mul_nonneg (e.1.1.pow_nonneg _) (e.1.2.pow_nonneg _)) (e.2.pow_nonneg _)
    have s : (size x : ℝ) = |(x : ℝ)| := by rw [← Int.cast_abs, abs_eq_max_neg]; congr 1; unfold size; split_ifs <;> omega
    generalize t.x ^ i * t.y ^ j * t.z ^ k = w at m e
    by_cases o : i + j + k > 1
    · cases f : Poly.even i j k
      · have := (abs_mul w x).trans_le (mul_le_of_le_one_left (abs_nonneg _) m)
        rw [← s, abs_le] at this
        simp [o]; constructor <;> linarith [this.1, this.2]
      · have : |2 * w - 1| ≤ 1 := abs_le.2 ⟨by linarith [e f], by linarith [(abs_le.1 m).2]⟩
        have := (abs_mul (2 * w - 1) x).trans_le (mul_le_of_le_one_left (abs_nonneg _) this)
        rw [← s, abs_le] at this
        simp [o]; constructor <;> linarith [this.1, this.2]
    · simp [o]
  have lo := Finset.sum_le_sum fun i (_ : i ∈ Finset.range (p.n + 1)) => Finset.sum_le_sum fun j (_ : j ∈ Finset.range (p.n + 1)) =>
    Finset.sum_le_sum fun k (_ : k ∈ Finset.range (p.n + 1)) => (term i j k (p.at_ i j k)).1
  have hi := Finset.sum_le_sum fun i (_ : i ∈ Finset.range (p.n + 1)) => Finset.sum_le_sum fun j (_ : j ∈ Finset.range (p.n + 1)) =>
    Finset.sum_le_sum fun k (_ : k ∈ Finset.range (p.n + 1)) => (term i j k (p.at_ i j k)).2
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at lo hi low
  rw [low, ← v] at lo hi
  simp only [Cube.total_eq]
  push_cast at lo hi ⊢
  simp only [pow_zero, pow_one, one_mul, mul_one] at lo hi
  rw [abs_le]
  constructor <;> linarith [h.1, h.2]

/-- The polynomial `p` over the cell tells by its sign whether a point is in `S`. Nothing is asked where what it is near is zero. -/
def Poly.Cuts (p : Poly) (S : Set R3) : Prop := ∀ t ∈ cell, ∃ r, p.Near (V3.at_ t) r ∧ (r < 0 → t ∈ S) ∧ (0 < r → t ∉ S)

/-- The bounds for one surface. -/
theorem share_spec {p : Poly} {S : Set R3} (h : p.Cuts S) : Part S p.share := by
  unfold Poly.share
  split_ifs with n
  · exact part_whole S
  have whole := part_whole S
  -- The slopes that are used, and how much each changes the function.
  let slope := fun (x : ℤ) => if x = 0 then ((1 : ℤ), (1 : ℤ)) else (2 * x, 0)
  have s0 : ∀ x, (slope x).1 ≠ 0 := fun x => by simp only [slope]; split_ifs <;> simp [*]
  have s1 : ∀ (x : ℤ) (u : ℝ), |u| ≤ 1 → |((slope x).1 : ℝ) * u - 2 * (x * u)| ≤ ((slope x).2 : ℤ) := fun x u hu => by
    simp only [slope]; split_ifs with h
    · simpa [h] using hu
    · push_cast; rw [show 2 * (x : ℝ) * u - 2 * (x * u) = 0 by ring]; simp
  set mid := 2 * p.at_ 0 0 0 + p.total fun i j k x => if (i + j + k > 1 && Poly.even i j k) = true then x else 0 with hm
  set off := 2 * p.off + p.total fun i j k x => if i + j + k > 1 then if Poly.even i j k = true then size x else 2 * size x else 0 with ho
  change Part S (max 0 (Poly.halved (slope (p.at_ 1 0 0)).1 (slope (p.at_ 0 1 0)).1 (slope (p.at_ 0 0 1)).1
      (-mid - (off + (slope (p.at_ 1 0 0)).2 + (slope (p.at_ 0 1 0)).2 + (slope (p.at_ 0 0 1)).2) - 1)),
    min (8 * one) (Poly.halved (slope (p.at_ 1 0 0)).1 (slope (p.at_ 0 1 0)).1 (slope (p.at_ 0 0 1)).1
      (-mid + (off + (slope (p.at_ 1 0 0)).2 + (slope (p.at_ 0 1 0)).2 + (slope (p.at_ 0 0 1)).2)) + 1))
  have near : ∀ t ∈ cell, ∀ r, p.Near (V3.at_ t) r → |2 * r - (mid + ((slope (p.at_ 1 0 0)).1 * t 0 + (slope (p.at_ 0 1 0)).1 * t 1 + (slope (p.at_ 0 0 1)).1 * t 2))| ≤
      (off + (slope (p.at_ 1 0 0)).2 + (slope (p.at_ 0 1 0)).2 + (slope (p.at_ 0 0 1)).2 : ℤ) := fun t m r q => by
    have w := cell_within m
    have l := linear_near w q n
    have a := s1 (p.at_ 1 0 0) (t 0) w.1; have b := s1 (p.at_ 0 1 0) (t 1) w.2.1; have c := s1 (p.at_ 0 0 1) (t 2) w.2.2
    rw [hm, ho]
    push_cast at l ⊢
    rw [abs_le] at l a b c ⊢
    simp only [V3.at_] at l
    constructor <;> linarith [l.1, l.2, a.1, a.2, b.1, b.2, c.1, c.2]
  generalize off + (slope (p.at_ 1 0 0)).2 + (slope (p.at_ 0 1 0)).2 + (slope (p.at_ 0 0 1)).2 = e at near ⊢
  have a0 := s0 (p.at_ 1 0 0); have b0 := s0 (p.at_ 0 1 0); have c0 := s0 (p.at_ 0 0 1)
  generalize (slope (p.at_ 1 0 0)).1 = a at near a0 ⊢
  generalize (slope (p.at_ 0 1 0)).1 = b at near b0 ⊢
  generalize (slope (p.at_ 0 0 1)).1 = c at near c0 ⊢
  have o := one_pos
  constructor
  · push_cast
    refine max_le (by simpa using whole.1) ((halved_spec a0 b0 c0 _).1.trans (mul_le_mul_of_nonneg_left (inter_le ?_) o.le))
    rintro t ⟨k, m⟩
    obtain ⟨r, q, inside, -⟩ := h t m
    refine inside ?_
    have := (abs_le.1 (near t m r q)).2
    simp only [Set.mem_ofPred_eq] at k
    push_cast at k
    linarith
  · push_cast
    refine le_min (by simpa using whole.2) ((mul_le_mul_of_nonneg_left (inter_le ?_) o.le).trans (halved_spec a0 b0 c0 _).2)
    rintro t ⟨k, m⟩
    obtain ⟨r, q, -, outside⟩ := h t m
    have k : r ≤ 0 := not_lt.1 fun l => outside l k
    have := (abs_le.1 (near t m r q)).1
    simp only [Set.mem_ofPred_eq]
    push_cast
    linarith

end Tight
end LeanKernel
