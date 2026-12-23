import Proofs.Jordan.JordanCurve
import Proofs.Winding

/-!
# The region of a simple polygon

In this file we prove which points a simple closed outline of straight sides cuts off from far away: those about which
its winding number is not zero. The Jordan curve theorem (`Proofs/Jordan/JordanCurve.lean`) gives that the points off
the outline that it cuts off are one component, and the winding number has one value on it.

We also prove that the kernel's test of an outline (`Solid.crossed`) finds each two sides that meet other than where one
ends and the next starts.

## Main definitions

* `LeanKernel.Planar.SimplePolygon`: the corners of a simple polygon, as a sequence.

## Main statements

* `LeanKernel.Planar.component_unique_of_walk`: a closed curve that does not meet itself cuts off one component.
* `LeanKernel.Planar.SimplePolygon.component_unique`: so does a simple polygon.
* `LeanKernel.Planar.SimplePolygon.isBounded_iff`: a component is bounded just when the winding number on it is not
  zero, where it is not zero about some point.
* `LeanKernel.Planar.eq_of_segmentsMeet`: `Solid.segmentsMeet` misses no point where two segments meet.
* `LeanKernel.Planar.simplePolygon_of_crossed`: an outline that passes the kernel's test is a simple polygon.

## Tags

Jordan curve theorem, simple polygon, winding number
-/

open Set Filter Topology

namespace LeanKernel.Planar

/-! ### A simple polygon as a closed curve -/

/-- The corners `v 0`, …, `v n = v 0` of a simple polygon: at least three sides, each with a length, two of which
meet at most where one ends and the next starts. -/
structure SimplePolygon (v : ℕ → ℝ × ℝ) (n : ℕ) : Prop where
  two_lt : 2 < n
  closed : v n = v 0
  ne : ∀ i < n, v i ≠ v (i + 1)
  apart : ∀ i j, i < j → j < n → ∀ z ∈ segment ℝ (v i) (v (i + 1)), z ∈ segment ℝ (v j) (v (j + 1)) →
    j = i + 1 ∧ z = v j ∨ i = 0 ∧ j + 1 = n ∧ z = v 0

/-- The points on the sides of a polygon. -/
def polygon (v : ℕ → ℝ × ℝ) (n : ℕ) : Set (ℝ × ℝ) := ⋃ i ∈ Finset.range n, segment ℝ (v i) (v (i + 1))

/-- The way round a polygon, one unit of time to each side. -/
noncomputable def walk (v : ℕ → ℝ × ℝ) (n : ℕ) (t : ℝ) : ℝ × ℝ :=
  v 0 + ∑ i ∈ Finset.range n, max 0 (min 1 (t - i)) • (v (i + 1) - v i)

theorem continuous_walk (v : ℕ → ℝ × ℝ) (n : ℕ) : Continuous (walk v n) := by unfold walk; fun_prop

theorem walk_eq (v : ℕ → ℝ × ℝ) {n k : ℕ} (hk : k < n) {t : ℝ} (h0 : (k : ℝ) ≤ t) (h1 : t ≤ k + 1) :
    walk v n t = v k + (t - k) • (v (k + 1) - v k) := by
  have e : ∑ i ∈ Finset.range n, max 0 (min 1 (t - i)) • (v (i + 1) - v i) =
      ∑ i ∈ Finset.range (k + 1), max 0 (min 1 (t - i)) • (v (i + 1) - v i) := by
    refine (Finset.sum_subset (Finset.range_mono hk) fun i _ hi => ?_).symm
    have : (k : ℝ) + 1 ≤ i := by exact_mod_cast not_lt.1 fun q => hi (Finset.mem_range.2 q)
    rw [max_eq_left ((min_le_right _ _).trans (by linarith)), zero_smul]
  rw [walk, e, Finset.sum_range_succ, min_eq_right (by linarith), max_eq_right (by linarith)]
  have f : ∑ i ∈ Finset.range k, max 0 (min 1 (t - i)) • (v (i + 1) - v i) = v k - v 0 := by
    rw [← Finset.sum_range_sub]
    refine Finset.sum_congr rfl fun i hi => ?_
    have : (i : ℝ) + 1 ≤ k := by exact_mod_cast Finset.mem_range.1 hi
    rw [min_eq_left (by linarith), max_eq_right zero_le_one, one_smul]
  rw [f]
  abel

/-- The plane of the Jordan curve theorem. -/
noncomputable def toPlane : (ℝ × ℝ) ≃L[ℝ] JordanCurve.Plane :=
  (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm.trans (EuclideanSpace.equiv (Fin 2) ℝ).symm

/-- A map from the unit circle of the plane onto the circle of length `n`. -/
private theorem exists_circle {T : ℝ} (hT : T ≠ 0) : ∃ g : Metric.sphere (0 : JordanCurve.Plane) 1 → AddCircle T,
    Continuous g ∧ Function.Bijective g := by
  let φ := Complex.orthonormalBasisOneI.repr
  let g : Metric.sphere (0 : JordanCurve.Plane) 1 → Circle := fun p =>
    ⟨φ.symm p, mem_sphere_zero_iff_norm.2 (by rw [LinearIsometryEquiv.norm_map]; exact mem_sphere_zero_iff_norm.1 p.2)⟩
  have gc : Continuous g := (φ.symm.continuous.comp continuous_subtype_val).subtype_mk _
  have gi : Function.Injective g := fun p q h => Subtype.ext (φ.symm.injective (congrArg Subtype.val h))
  have gs : Function.Surjective g := fun z => by
    refine ⟨⟨φ z, mem_sphere_zero_iff_norm.2 (by rw [LinearIsometryEquiv.norm_map]; exact Circle.norm_coe z)⟩, ?_⟩
    exact Subtype.ext (φ.symm_apply_apply _)
  let c := (AddCircle.homeomorphCircle hT).symm
  exact ⟨c ∘ g, c.continuous.comp gc, c.bijective.comp ⟨gi, gs⟩⟩

/-- The Jordan curve theorem for a closed way `w` that takes the time `T` and comes to no point twice before it is back:
two points that its points `K` cut off from far away are in one component. -/
theorem component_unique_of_walk {w : ℝ → ℝ × ℝ} {T : ℝ} (T0 : 0 < T) (cont : Continuous w) (ends : w 0 = w T)
    (inj : InjOn w (Ico 0 T)) {K : Set (ℝ × ℝ)} (image : w '' Ico 0 T = K) {x y : ℝ × ℝ} (hx : x ∉ K) (hy : y ∉ K)
    (bx : Bornology.IsBounded (connectedComponentIn Kᶜ x)) (by_ : Bornology.IsBounded (connectedComponentIn Kᶜ y)) :
    connectedComponentIn Kᶜ x = connectedComponentIn Kᶜ y := by
  have : Fact (0 < T) := ⟨T0⟩
  obtain ⟨g, gc, gb⟩ := exists_circle T0.ne'
  let f : AddCircle T → ℝ × ℝ := AddCircle.liftIco T 0 w
  have fc : Continuous f := AddCircle.liftIco_continuous (by rw [zero_add]; exact ends) cont.continuousOn
  have fv : ∀ t ∈ Ico (0 : ℝ) T, f (t : AddCircle T) = w t := fun t ht =>
    AddCircle.liftIco_coe_apply (by rwa [zero_add])
  have rep : ∀ a : AddCircle T, ∃ t ∈ Ico (0 : ℝ) T, (t : AddCircle T) = a := fun a => by
    have := (AddCircle.coe_image_Ico_eq T 0).ge (mem_univ a)
    rwa [zero_add] at this
  have fi : Function.Injective f := by
    intro a b e
    obtain ⟨s, hs, rfl⟩ := rep a
    obtain ⟨t, ht, rfl⟩ := rep b
    rw [fv s hs, fv t ht] at e
    rw [inj hs ht e]
  have fr : range f = K := by
    rw [← image]
    ext z
    constructor
    · rintro ⟨a, rfl⟩
      obtain ⟨s, hs, rfl⟩ := rep a
      exact ⟨s, hs, (fv s hs).symm⟩
    · rintro ⟨s, hs, rfl⟩
      exact ⟨s, fv s hs⟩
  let r : Metric.sphere (0 : JordanCurve.Plane) 1 → JordanCurve.Plane := fun p => toPlane (f (g p))
  have rr : (range r)ᶜ = toPlane '' Kᶜ := by
    rw [image_compl_eq toPlane.bijective, ← fr, ← range_comp, ← gb.surjective.range_comp (toPlane ∘ f)]
    rfl
  have comp : ∀ {z}, z ∉ K →
      connectedComponentIn (range r)ᶜ (toPlane z) = toPlane '' connectedComponentIn Kᶜ z := fun hz => by
    rw [rr]; exact (toPlane.toHomeomorph.image_connectedComponentIn hz).symm
  have bd : ∀ {A : Set (ℝ × ℝ)}, Bornology.IsBounded A → Bornology.IsBounded (toPlane '' A) := fun hA =>
    toPlane.toContinuousLinearMap.lipschitzWith.isBounded_image hA
  have k := JordanCurve.step_B_bounded_unique JordanCurve.Brouwer.brouwerFPT (r := r)
    (toPlane.continuous.comp (fc.comp gc)) (toPlane.injective.comp (fi.comp gb.injective))
    (toPlane x) (rr ▸ mem_image_of_mem _ hx) (toPlane y) (rr ▸ mem_image_of_mem _ hy)
    (comp hx ▸ bd bx) (comp hy ▸ bd by_)
  rw [comp hx, comp hy] at k
  exact toPlane.injective.image_injective k

namespace SimplePolygon

variable {v : ℕ → ℝ × ℝ} {n : ℕ}

theorem walk_ends (h : SimplePolygon v n) : walk v n 0 = walk v n n := by
  have p := h.two_lt
  rw [walk_eq v (k := 0) (by omega) (by simp) (by simp), walk_eq v (k := n - 1) (by omega) (by simp)
    (by rw [Nat.cast_sub (by omega)]; simp)]
  rw [Nat.cast_sub (by omega), Nat.sub_add_cancel (by omega), h.closed]
  simp

theorem walk_injOn (h : SimplePolygon v n) : InjOn (walk v n) (Ico 0 (n : ℝ)) := by
  have place : ∀ t ∈ Ico (0 : ℝ) n, ∃ k : ℕ, k < n ∧ (k : ℝ) ≤ t ∧ t < k + 1 := fun t ht =>
    ⟨⌊t⌋₊, (Nat.floor_lt ht.1).2 ht.2, Nat.floor_le ht.1, Nat.lt_floor_add_one t⟩
  have on : ∀ {k : ℕ} {t : ℝ}, k < n → (k : ℝ) ≤ t → t < k + 1 → walk v n t ∈ segment ℝ (v k) (v (k + 1)) := by
    intro k t kn h0 h1
    rw [segment_eq_image']
    exact ⟨t - k, ⟨by linarith, by linarith⟩, (walk_eq v kn h0 h1.le).symm⟩
  -- A side does not reach its end at a time before the next side's.
  have early : ∀ {k : ℕ} {t : ℝ}, k < n → (k : ℝ) ≤ t → t < k + 1 → walk v n t ≠ v (k + 1) := by
    intro k t kn h0 h1 e
    rw [walk_eq v kn h0 h1.le] at e
    have : (t - k - 1) • (v (k + 1) - v k) = 0 := by
      rw [sub_smul, one_smul, sub_eq_zero, ← add_right_inj (v k), e]; abel
    rcases smul_eq_zero.1 this with z | z
    · linarith
    · exact h.ne k kn (sub_eq_zero.1 z).symm
  have lt : ∀ {i j : ℕ} {s t : ℝ}, i < j → j < n → (i : ℝ) ≤ s → s < i + 1 → (j : ℝ) ≤ t → t < j + 1 →
      walk v n s ≠ walk v n t := by
    intro i j s t ij jn s0 s1 t0 t1 e
    rcases h.apart i j ij jn _ (on (ij.trans jn) s0 s1) (e ▸ on jn t0 t1) with ⟨rfl, k⟩ | ⟨-, k, z⟩
    · exact early (ij.trans jn) s0 s1 k
    · exact early jn t0 t1 (by rw [← e, z, k, h.closed])
  intro s hs t ht e
  obtain ⟨i, hi, s0, s1⟩ := place s hs
  obtain ⟨j, hj, t0, t1⟩ := place t ht
  rcases lt_trichotomy i j with ij | rfl | ij
  · exact absurd e (lt ij hj s0 s1 t0 t1)
  · rw [walk_eq v hi s0 s1.le, walk_eq v hi t0 t1.le, add_right_inj, ← sub_eq_zero, ← sub_smul] at e
    rcases smul_eq_zero.1 e with z | z
    · linarith
    · exact absurd (sub_eq_zero.1 z).symm (h.ne i hi)
  · exact absurd e.symm (lt ij hi t0 t1 s0 s1)

theorem walk_image (h : SimplePolygon v n) : walk v n '' Ico 0 (n : ℝ) = polygon v n := by
  have p := h.two_lt
  ext z
  simp only [polygon, mem_iUnion, Finset.mem_range, exists_prop]
  constructor
  · rintro ⟨t, ht, rfl⟩
    have a := Nat.floor_le ht.1
    have b := Nat.lt_floor_add_one t
    have c := (Nat.floor_lt ht.1).2 ht.2
    exact ⟨⌊t⌋₊, c, by
      rw [segment_eq_image']; exact ⟨t - ⌊t⌋₊, ⟨by linarith, by linarith⟩, (walk_eq v c a b.le).symm⟩⟩
  · rintro ⟨k, kn, hz⟩
    rw [segment_eq_image'] at hz
    obtain ⟨s, ⟨s0, s1⟩, rfl⟩ := hz
    have kn' : (k : ℝ) + 1 ≤ n := by exact_mod_cast kn
    have e := walk_eq v (t := k + s) kn (by linarith) (by linarith)
    rw [add_sub_cancel_left] at e
    rcases lt_or_eq_of_le (show (k : ℝ) + s ≤ n by linarith) with l | l
    · exact ⟨k + s, ⟨by positivity, l⟩, e⟩
    · exact ⟨0, ⟨le_rfl, by exact_mod_cast (by omega : 0 < n)⟩, by rw [h.walk_ends, ← l, e]⟩

/-- The Jordan curve theorem for a polygon: two points that a simple polygon cuts off are in one component. -/
theorem component_unique (h : SimplePolygon v n) {x y : ℝ × ℝ} (hx : x ∉ polygon v n) (hy : y ∉ polygon v n)
    (bx : Bornology.IsBounded (connectedComponentIn (polygon v n)ᶜ x))
    (by_ : Bornology.IsBounded (connectedComponentIn (polygon v n)ᶜ y)) :
    connectedComponentIn (polygon v n)ᶜ x = connectedComponentIn (polygon v n)ᶜ y :=
  component_unique_of_walk (by exact_mod_cast (by have := h.two_lt; omega : 0 < n)) (continuous_walk v n) h.walk_ends
    h.walk_injOn h.walk_image hx hy bx by_

/-- Where the winding number is not zero about some point off a simple polygon, a component of the points off it is
bounded just when the winding number on it is not zero. -/
theorem isBounded_iff (h : SimplePolygon v n) {ι : Type} {pos : ι → ℝ × ℝ} {l : List ι} (e : trace pos l = polygon v n)
    {x₀ : ℝ × ℝ} (h₀ : x₀ ∉ trace pos l) (w₀ : winding pos l x₀ ≠ 0) {x : ℝ × ℝ} (hx : x ∉ trace pos l) :
    Bornology.IsBounded (connectedComponentIn (trace pos l)ᶜ x) ↔ winding pos l x ≠ 0 := by
  have bounded : ∀ {y}, winding pos l y ≠ 0 → Bornology.IsBounded (connectedComponentIn (trace pos l)ᶜ y) := fun w =>
    isBounded_winding_ne_zero.subset fun z hz => by
      change winding pos l z ≠ 0
      rwa [winding_eq_of_mem_component hz]
  refine ⟨fun b => ?_, bounded⟩
  have b₀ := bounded w₀
  rw [e] at b b₀ hx h₀
  have k := h.component_unique hx h₀ b b₀
  have m : x ∈ connectedComponentIn (polygon v n)ᶜ x₀ := k ▸ mem_connectedComponentIn hx
  rw [← e] at m
  rwa [winding_eq_of_mem_component m]

end SimplePolygon

/-! ### Polygons made from a polygon -/

namespace SimplePolygon

variable {v w : ℕ → ℝ × ℝ} {n : ℕ}

theorem congr (h : SimplePolygon v n) (e : ∀ i ≤ n, w i = v i) : SimplePolygon w n := by
  refine ⟨h.two_lt, by rw [e n le_rfl, e 0 (Nat.zero_le _), h.closed], fun i hi => ?_, fun i j ij jn z zi zj => ?_⟩
  · rw [e i hi.le, e (i + 1) hi]
    exact h.ne i hi
  · rw [e i (ij.trans jn).le, e (i + 1) (ij.trans jn)] at zi
    rw [e j jn.le, e (j + 1) jn] at zj
    rw [e j jn.le, e 0 (Nat.zero_le _)]
    exact h.apart i j ij jn z zi zj

/-- A simple polygon read from its second corner is a simple polygon. -/
theorem shift_one (h : SimplePolygon v n) (per : ∀ i, v (i + n) = v i) :
    SimplePolygon (fun i => v (i + 1)) n := by
  have two := h.two_lt
  have side : ∀ i < n, v (i + 1) ≠ v (i + 1 + 1) := fun i hi => by
    rcases Nat.lt_or_ge (i + 1) n with k | k
    · exact h.ne _ k
    · obtain rfl : n = i + 1 := by omega
      have e := per 1
      rw [show 1 + (i + 1) = i + 1 + 1 by omega] at e
      rw [e, h.closed]
      exact h.ne 0 (by omega)
  refine ⟨two, by have := per 1; rwa [Nat.add_comm] at this, side, fun i j ij jn z zi zj => ?_⟩
  rcases Nat.lt_or_ge (j + 1) n with k | k
  · rcases h.apart (i + 1) (j + 1) (by omega) k z zi zj with ⟨e, hz⟩ | ⟨e, -⟩
    · exact .inl ⟨by omega, hz⟩
    · omega
  · obtain rfl : n = j + 1 := by omega
    have e := per 1
    rw [show 1 + (j + 1) = j + 1 + 1 by omega] at e
    rw [e, h.closed] at zj
    rcases h.apart 0 (i + 1) (by omega) (by omega) z zj zi with ⟨e, hz⟩ | ⟨-, e, hz⟩
    · obtain rfl : i = 0 := by omega
      exact .inr ⟨rfl, rfl, hz⟩
    · exact .inl ⟨by omega, by rw [h.closed]; exact hz⟩

/-- A simple polygon read from another of its corners is a simple polygon. -/
theorem shift (h : SimplePolygon v n) (per : ∀ i, v (i + n) = v i) : ∀ k, SimplePolygon (fun i => v (i + k)) n
  | 0 => h
  | k + 1 => ((shift h per k).shift_one fun i => by rw [show i + n + k = i + k + n by omega, per]).congr fun i _ => by
    rw [show i + 1 + k = i + (k + 1) by omega]

/-- A simple polygon read the other way round is a simple polygon. -/
theorem reverse (h : SimplePolygon v n) : SimplePolygon (fun i => v (n - i)) n := by
  have two := h.two_lt
  refine ⟨two, by simp [h.closed], fun i hi => ?_, fun i j ij jn z zi zj => ?_⟩
  · have := h.ne (n - (i + 1)) (by omega)
    rw [show n - (i + 1) + 1 = n - i by omega] at this
    exact this.symm
  · rw [segment_symm, show n - i = n - (i + 1) + 1 by omega] at zi
    rw [segment_symm, show n - j = n - (j + 1) + 1 by omega] at zj
    rcases h.apart (n - (j + 1)) (n - (i + 1)) (by omega) (by omega) z zj zi with ⟨e, hz⟩ | ⟨e, e', hz⟩
    · exact .inl ⟨by omega, by rw [hz, show n - (i + 1) = n - j by omega]⟩
    · exact .inr ⟨by omega, by omega, by rw [hz, Nat.sub_zero, h.closed]⟩

end SimplePolygon

/-- A point on the line of one side of a triangle that turns to the left, and not outside the other two, is on that
side. -/
theorem mem_segment_of_cross2 {a b c x : ℝ × ℝ} (W : 0 < cross2 a b c) (h1 : cross2 a b x = 0)
    (h2 : 0 ≤ cross2 b c x) (h3 : 0 ≤ cross2 c a x) : x ∈ segment ℝ a b := by
  refine ⟨cross2 b c x / cross2 a b c, cross2 c a x / cross2 a b c, div_nonneg h2 W.le, div_nonneg h3 W.le, ?_, ?_⟩
  · rw [← add_div, div_eq_one_iff_eq W.ne']
    simp only [cross2] at h1 ⊢
    linear_combination -h1
  · refine Prod.ext ?_ ?_
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff W.ne']
      simp only [cross2] at h1 ⊢
      linear_combination -c.1 * h1
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff W.ne']
      simp only [cross2] at h1 ⊢
      linear_combination -c.2 * h1

theorem cross2_step (a b z e : ℝ × ℝ) (t : ℝ) :
    cross2 a b (z + t • (e - z)) = cross2 a b z - t * (cross2 a b z - cross2 a b e) := by
  simp only [cross2, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
  ring

/-- A segment that leaves a triangle from inside two of its sides, and does not pass the line of the third, leaves it
through one of the two. -/
theorem exists_leave {a b c z e : ℝ × ℝ} (W : 0 < cross2 a b c) (z1 : 0 < cross2 a b z) (z2 : 0 < cross2 b c z)
    (z3 : 0 ≤ cross2 c a z) (e3 : 0 ≤ cross2 c a e)
    (out : ¬(0 ≤ cross2 a b e ∧ 0 ≤ cross2 b c e ∧ 0 ≤ cross2 c a e)) :
    ∃ x ∈ segment ℝ z e, x ≠ e ∧ (x ∈ segment ℝ a b ∨ x ∈ segment ℝ b c) := by
  have W' : 0 < cross2 b c a := by simp only [cross2] at W ⊢; linarith
  have hit : ∀ {p q : ℝ}, 0 < p → q < 0 → ∃ t : ℝ, 0 ≤ t ∧ t < 1 ∧ p - t * (p - q) = 0 := fun {p q} hp hq =>
    ⟨p / (p - q), div_nonneg hp.le (by linarith), (div_lt_one (by linarith)).2 (by linarith), by
      rw [div_mul_cancel₀ _ (by linarith : (0 : ℝ) < p - q).ne']; ring⟩
  have at_ : ∀ t : ℝ, 0 ≤ t → t < 1 → 0 ≤ cross2 a b (z + t • (e - z)) → 0 ≤ cross2 b c (z + t • (e - z)) →
      (cross2 a b (z + t • (e - z)) = 0 ∨ cross2 b c (z + t • (e - z)) = 0) →
      ∃ x ∈ segment ℝ z e, x ≠ e ∧ (x ∈ segment ℝ a b ∨ x ∈ segment ℝ b c) := by
    intro t t0 t1 h1 h2 h
    have h3 : 0 ≤ cross2 c a (z + t • (e - z)) := by
      rw [cross2_step]; nlinarith [mul_nonneg (sub_nonneg.2 t1.le) z3, mul_nonneg t0 e3]
    refine ⟨z + t • (e - z), segment_eq_image' ℝ z e ▸ ⟨t, ⟨t0, t1.le⟩, rfl⟩, fun k => out ⟨k ▸ h1, k ▸ h2, e3⟩, ?_⟩
    rcases h with h | h
    · exact .inl (mem_segment_of_cross2 W h h2 h3)
    · exact .inr (mem_segment_of_cross2 W' h h3 h1)
  rcases lt_or_ge (cross2 a b e) 0 with e1 | e1
  · obtain ⟨t, t0, t1, ht⟩ := hit z1 e1
    rcases lt_or_ge (cross2 b c e) 0 with e2 | e2
    · obtain ⟨u, u0, u1, hu⟩ := hit z2 e2
      rcases le_total t u with tu | tu
      · exact at_ t t0 t1 (by rw [cross2_step, ht]) (by rw [cross2_step]; nlinarith) (.inl (by rw [cross2_step, ht]))
      · exact at_ u u0 u1 (by rw [cross2_step]; nlinarith) (by rw [cross2_step, hu]) (.inr (by rw [cross2_step, hu]))
    · exact at_ t t0 t1 (by rw [cross2_step, ht])
        (by rw [cross2_step]; nlinarith [mul_nonneg (sub_nonneg.2 t1.le) z2.le, mul_nonneg t0 e2])
        (.inl (by rw [cross2_step, ht]))
  · have e2 : cross2 b c e < 0 := by
      by_contra n
      exact out ⟨e1, not_lt.1 n, e3⟩
    obtain ⟨u, u0, u1, hu⟩ := hit z2 e2
    exact at_ u u0 u1 (by rw [cross2_step]; nlinarith [mul_nonneg (sub_nonneg.2 u1.le) z1.le, mul_nonneg u0 e1])
      (by rw [cross2_step, hu]) (.inr (by rw [cross2_step, hu]))

private theorem eq_of_mem_mem {p q z : ℝ × ℝ} (h1 : z ∈ segment ℝ p q) (h2 : q ∈ segment ℝ z p) : z = q := by
  rw [segment_eq_image'] at h1 h2
  obtain ⟨s, ⟨s0, s1⟩, hs⟩ := h1
  obtain ⟨r, ⟨r0, r1⟩, hr⟩ := h2
  dsimp only at hs hr
  have k : (1 - s + r * s) • (q - p) = 0 := by
    have a1 : z - p = s • (q - p) := by rw [← hs]; abel
    have a2 : q - z = r • (p - z) := by rw [← hr]; abel_nf
    calc (1 - s + r * s) • (q - p) = (q - p) - s • (q - p) + r • (s • (q - p)) := by
          rw [add_smul, sub_smul, one_smul, mul_smul]
      _ = (q - z) - r • (p - z) := by rw [← a1, ← neg_sub z p, smul_neg]; abel
      _ = 0 := by rw [a2, sub_self]
  rcases smul_eq_zero.1 k with k | k
  · have : s = 1 := by nlinarith [mul_nonneg r0 s0]
    rw [← hs, this, one_smul]; abel
  · rw [← hs, k, smul_zero, add_zero]
    exact (sub_eq_zero.1 k).symm

/-- A simple polygon without the second of three corners that turn to the left is a simple polygon, when the triangle of
the three holds none of its other corners. -/
theorem SimplePolygon.cut {v w : ℕ → ℝ × ℝ} {n : ℕ} (h : SimplePolygon v (n + 1)) (hn : 2 < n) (w0 : w 0 = v 0)
    (ws : ∀ i, 1 ≤ i → i ≤ n → w i = v (i + 1)) (W : 0 < cross2 (v 0) (v 1) (v 2))
    (out : ∀ i, 3 ≤ i → i ≤ n → ¬(0 ≤ cross2 (v 0) (v 1) (v i) ∧ 0 ≤ cross2 (v 1) (v 2) (v i) ∧
      0 ≤ cross2 (v 2) (v 0) (v i))) : SimplePolygon w n := by
  refine ⟨hn, by rw [w0, ws n (by omega) le_rfl, h.closed], fun i hi => ?_, fun i j ij jn z zi zj => ?_⟩
  · rcases Nat.eq_zero_or_pos i with rfl | i0
    · rw [w0, ws 1 le_rfl (by omega)]
      intro e
      rw [← e] at W
      simp only [cross2] at W
      linarith
    · rw [ws i i0 hi.le, ws (i + 1) (by omega) hi]
      exact h.ne _ (by omega)
  rw [ws j (by omega) jn.le, ws (j + 1) (by omega) jn] at zj
  rcases Nat.eq_zero_or_pos i with rfl | i0
  swap
  · rw [ws i i0 (by omega), ws (i + 1) (by omega) (by omega)] at zi
    rcases h.apart (i + 1) (j + 1) (by omega) (by omega) z zi zj with ⟨e, hz⟩ | ⟨e, -⟩
    · exact .inl ⟨by omega, by rw [ws j (by omega) jn.le]; exact hz⟩
    · omega
  -- The side that is new, from the first corner to the third, and a side of the outline.
  rw [w0, ws 1 le_rfl (by omega)] at zi
  have A : ∀ x ∈ segment ℝ (v (j + 1)) (v (j + 1 + 1)), x ∈ segment ℝ (v 0) (v 1) → j + 1 = n ∧ x = v 0 :=
    fun x hx hx' => by
      rcases h.apart 0 (j + 1) (by omega) (by omega) x hx' hx with ⟨e, -⟩ | ⟨-, e, hz⟩
      · omega
      · exact ⟨by omega, hz⟩
  have B : ∀ x ∈ segment ℝ (v (j + 1)) (v (j + 1 + 1)), x ∈ segment ℝ (v 1) (v 2) → j = 1 ∧ x = v 2 :=
    fun x hx hx' => by
      rcases h.apart 1 (j + 1) (by omega) (by omega) x hx' hx with ⟨e, hz⟩ | ⟨e, -⟩
      · obtain rfl : j = 1 := by omega
        exact ⟨rfl, hz⟩
      · omega
  by_cases z2 : z = v 2
  · obtain ⟨rfl, -⟩ := B z zj (z2 ▸ right_mem_segment ..)
    exact .inl ⟨rfl, by rw [ws 1 le_rfl (by omega)]; exact z2⟩
  by_cases z0 : z = v 0
  · exact .inr ⟨rfl, (A z zj (z0 ▸ left_mem_segment ..)).1, by rw [w0]; exact z0⟩
  exfalso
  obtain ⟨t, ⟨t0, t1⟩, hz⟩ := segment_eq_image' ℝ (v 0) (v 2) ▸ zi
  have hz : v 0 + t • (v 2 - v 0) = z := hz
  have t0 : 0 < t := lt_of_le_of_ne t0 fun e => z0 (by rw [← hz, ← e, zero_smul, add_zero])
  have t1 : t < 1 := lt_of_le_of_ne t1 fun e => z2 (by rw [← hz, e, one_smul]; abel)
  have f1 : 0 < cross2 (v 0) (v 1) z := by
    have : cross2 (v 0) (v 1) z = t * cross2 (v 0) (v 1) (v 2) := by
      rw [← hz, cross2_step]; simp only [cross2]; ring
    rw [this]; exact mul_pos t0 W
  have f2 : 0 < cross2 (v 1) (v 2) z := by
    have : cross2 (v 1) (v 2) z = (1 - t) * cross2 (v 0) (v 1) (v 2) := by
      rw [← hz, cross2_step]; simp only [cross2]; ring
    rw [this]; exact mul_pos (by linarith) W
  have f3 : cross2 (v 2) (v 0) z = 0 := by rw [← hz, cross2_step]; simp only [cross2]; ring
  -- An end of the side that is not in the triangle and is not past the new side cannot be reached from `z`.
  have P : 0 ≤ cross2 (v 2) (v 0) (v (j + 1)) → 3 ≤ j + 1 → False := fun e3 hj => by
    obtain ⟨x, hx, ne, on⟩ := exists_leave W f1 f2 f3.ge e3 (out (j + 1) hj (by omega))
    have hx' := (convex_segment (𝕜 := ℝ) _ _).segment_subset zj (left_mem_segment ℝ (v (j + 1)) (v (j + 1 + 1))) hx
    rcases on with on | on
    · obtain ⟨e, xe⟩ := A x hx' on
      have q : v (j + 1 + 1) = v 0 := by rw [e]; exact h.closed
      rw [q] at zj
      exact z0 (eq_of_mem_mem zj (xe ▸ hx))
    · have := (B x hx' on).1
      omega
  have Q : 0 ≤ cross2 (v 2) (v 0) (v (j + 1 + 1)) → j + 1 < n → False := fun e3 hj => by
    obtain ⟨x, hx, ne, on⟩ := exists_leave W f1 f2 f3.ge e3 (out (j + 1 + 1) (by omega) (by omega))
    have hx' := (convex_segment (𝕜 := ℝ) _ _).segment_subset zj (right_mem_segment ℝ (v (j + 1)) (v (j + 1 + 1))) hx
    rcases on with on | on
    · have := (A x hx' on).1
      omega
    · obtain ⟨rfl, xe⟩ := B x hx' on
      rw [segment_symm] at zj
      exact z2 (eq_of_mem_mem zj (xe ▸ hx))
  obtain ⟨s, ⟨s0, s1⟩, hs⟩ := segment_eq_image' ℝ (v (j + 1)) (v (j + 1 + 1)) ▸ zj
  have hs : v (j + 1) + s • (v (j + 1 + 1) - v (j + 1)) = z := hs
  have aff : (1 - s) * cross2 (v 2) (v 0) (v (j + 1)) + s * cross2 (v 2) (v 0) (v (j + 1 + 1)) = 0 := by
    rw [← f3, ← hs, cross2_step]; ring
  have c2 : cross2 (v 2) (v 0) (v 2) = 0 := by simp only [cross2]; ring
  have c0 : cross2 (v 2) (v 0) (v 0) = 0 := by simp only [cross2]; ring
  rcases Nat.lt_or_ge (j + 1) 3 with hj | hj
  · obtain rfl : j = 1 := by omega
    refine Q ?_ (by omega)
    have aff : (1 - s) * cross2 (v 2) (v 0) (v 2) + s * cross2 (v 2) (v 0) (v (1 + 1 + 1)) = 0 := aff
    rw [c2, mul_zero, zero_add] at aff
    rcases mul_eq_zero.1 aff with e | e
    · exact absurd (by rw [← hs, e, zero_smul, add_zero]) z2
    · exact e.ge
  rcases Nat.lt_or_ge (j + 1) n with hj' | hj'
  · rcases lt_or_ge (cross2 (v 2) (v 0) (v (j + 1))) 0 with k | k
    · refine Q ?_ hj'
      by_contra m
      have m := not_le.1 m
      rcases lt_or_eq_of_le s1 with s1 | rfl
      · nlinarith [mul_pos_of_neg_of_neg k (by linarith : s - 1 < 0), mul_nonneg s0 (neg_nonneg.2 m.le)]
      · linarith
    · exact P k hj
  · have q : v (j + 1 + 1) = v 0 := by rw [show j + 1 + 1 = n + 1 by omega]; exact h.closed
    refine P ?_ hj
    rw [q, c0, mul_zero, add_zero] at aff
    rcases mul_eq_zero.1 aff with e | e
    · refine absurd ?_ z0
      rw [← hs, show s = 1 by linarith, one_smul, q]; abel
    · exact e.ge

/-! ### The kernel's test of where two sides meet -/

/-- The point of the line through `a` along `e` at `t`. -/
private theorem mem_segment_line {a e : ℝ × ℝ} {r s t : ℝ} (h1 : r ≤ t) (h2 : t ≤ s) :
    a + t • e ∈ segment ℝ (a + r • e) (a + s • e) := by
  rcases eq_or_lt_of_le (h1.trans h2) with q | q
  · obtain rfl : t = r := le_antisymm (h2.trans q.ge) h1
    exact left_mem_segment ..
  · rw [segment_eq_image']
    have p : 0 < s - r := sub_pos.2 q
    refine ⟨(t - r) / (s - r), ⟨div_nonneg (by linarith) p.le, (div_le_one p).2 (by linarith)⟩, ?_⟩
    have : (t - r) / (s - r) * (s - r) = t - r := div_mul_cancel₀ _ p.ne'
    have k : (a + s • e) - (a + r • e) = (s - r) • e := by rw [sub_smul]; abel
    simp only [k, smul_smul, this]
    rw [add_assoc, ← add_smul, add_sub_cancel]

private theorem eq_of_overlap {a e u : ℝ × ℝ} {r s t : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1) (h1 : r ≤ t) (h2 : t ≤ s)
    (ha : a ∈ segment ℝ (a + r • e) (a + s • e) → a = u) (hb : a + e ∈ segment ℝ (a + r • e) (a + s • e) → a + e = u)
    (hc : a + r • e ∈ segment ℝ a (a + e) → a + r • e = u) (hd : a + s • e ∈ segment ℝ a (a + e) → a + s • e = u) :
    a + t • e = u := by
  have z : a + (0 : ℝ) • e = a := by simp
  have o : a + (1 : ℝ) • e = a + e := by simp
  have lo : a + max 0 r • e = u := by
    rcases le_total r 0 with q | q
    · rw [max_eq_left q, z]
      exact ha (by have := mem_segment_line (a := a) (e := e) q (t0.trans h2); rwa [z] at this)
    · rw [max_eq_right q]
      exact hc (by have := mem_segment_line (a := a) (e := e) q (h1.trans t1); rwa [z, o] at this)
  have hi : a + min 1 s • e = u := by
    rcases le_total 1 s with q | q
    · rw [min_eq_left q, o]
      exact hb (by have := mem_segment_line (a := a) (e := e) (h1.trans t1) q; rwa [o] at this)
    · rw [min_eq_right q]
      exact hd (by have := mem_segment_line (a := a) (e := e) (t0.trans h2) q; rwa [z, o] at this)
  have k : (min 1 s - max 0 r) • e = 0 := by
    rw [sub_smul, sub_eq_zero, ← add_right_inj a, lo, hi]
  have a1 : max 0 r ≤ t := max_le t0 h1
  have a2 : t ≤ min 1 s := le_min t1 h2
  rcases smul_eq_zero.1 k with q | q
  · rw [← lo, show max 0 r = t by linarith]
  · rw [← lo, q, smul_zero, smul_zero]

/-- Let two segments meet at `z` and not cross. If each end of one that is on the other is the point `u`, then `z` is
`u`. -/
theorem eq_of_ends {a b c d z u : ℝ × ℝ} (ab : a ≠ b) (cd : c ≠ d) (h1 : z ∈ segment ℝ a b) (h2 : z ∈ segment ℝ c d)
    (cross : ¬(cross2 a b c * cross2 a b d < 0 ∧ cross2 c d a * cross2 c d b < 0))
    (ha : a ∈ segment ℝ c d → a = u) (hb : b ∈ segment ℝ c d → b = u) (hc : c ∈ segment ℝ a b → c = u)
    (hd : d ∈ segment ℝ a b → d = u) : z = u := by
  obtain ⟨t, ⟨t0, t1⟩, hz⟩ := segment_eq_image' ℝ a b ▸ h1
  obtain ⟨s, ⟨s0, s1⟩, hz'⟩ := segment_eq_image' ℝ c d ▸ h2
  have e1 : z.1 = a.1 + t * (b.1 - a.1) := by rw [← hz]; simp
  have e2 : z.2 = a.2 + t * (b.2 - a.2) := by rw [← hz]; simp
  have f1 : z.1 = c.1 + s * (d.1 - c.1) := by rw [← hz']; simp
  have f2 : z.2 = c.2 + s * (d.2 - c.2) := by rw [← hz']; simp
  have L : (1 - s) * cross2 a b c + s * cross2 a b d = 0 := by
    have : cross2 a b z = 0 := by simp only [cross2, e1, e2]; ring
    rw [← this]; simp only [cross2, f1, f2]; ring
  have R : (1 - t) * cross2 c d a + t * cross2 c d b = 0 := by
    have : cross2 c d z = 0 := by simp only [cross2, f1, f2]; ring
    rw [← this]; simp only [cross2, e1, e2]; ring
  -- Where a segment does not pass strictly through the line of the other, it ends on it or lies along it.
  have ends : ∀ {s p q : ℝ}, 0 ≤ s → s ≤ 1 → (1 - s) * p + s * q = 0 → 0 ≤ p * q → s = 0 ∨ s = 1 ∨ p = 0 ∧ q = 0 := by
    intro s p q s0 s1 h pq
    by_cases z0 : s = 0
    · exact .inl z0
    by_cases z1 : s = 1
    · exact .inr (.inl z1)
    have a := lt_of_le_of_ne s0 (Ne.symm z0)
    have b := sub_pos.2 (lt_of_le_of_ne s1 z1)
    have k1 : (1 - s) * (p * p) + s * (p * q) = 0 := by linear_combination p * h
    have k2 : (1 - s) * (p * q) + s * (q * q) = 0 := by linear_combination q * h
    have p2 : p * p = 0 := by
      have := mul_nonneg s0 pq
      have := mul_nonneg b.le (mul_self_nonneg p)
      exact (mul_eq_zero.1 (by linarith : (1 - s) * (p * p) = 0)).resolve_left b.ne'
    have q2 : q * q = 0 := by
      have := mul_nonneg b.le pq
      have := mul_nonneg s0 (mul_self_nonneg q)
      exact (mul_eq_zero.1 (by linarith : s * (q * q) = 0)).resolve_left a.ne'
    exact .inr (.inr ⟨mul_self_eq_zero.1 p2, mul_self_eq_zero.1 q2⟩)
  have flat : cross2 a b c = 0 → cross2 a b d = 0 → z = u := by
    intro c0 d0
    -- All four ends are on the line through `a` and `b`.
    obtain ⟨e, rfl⟩ : ∃ e, b = a + e := ⟨b - a, by abel⟩
    have N : e.1 * e.1 + e.2 * e.2 ≠ 0 := fun h => ab (by
      have h1 := mul_self_nonneg e.1
      have h2 := mul_self_nonneg e.2
      have e0 : e = 0 := Prod.ext (mul_self_eq_zero.1 (by linarith)) (mul_self_eq_zero.1 (by linarith))
      rw [e0, add_zero])
    have param : ∀ p : ℝ × ℝ, cross2 a (a + e) p = 0 → ∃ r : ℝ, p = a + r • e := by
      intro p hp
      simp only [cross2, Prod.fst_add, Prod.snd_add, add_sub_cancel_left] at hp
      refine ⟨((p.1 - a.1) * e.1 + (p.2 - a.2) * e.2) / (e.1 * e.1 + e.2 * e.2), Prod.ext ?_ ?_⟩
      · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
        rw [div_mul_eq_mul_div, ← sub_eq_iff_eq_add', eq_div_iff N]
        linear_combination (-e.2) * hp
      · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
        rw [div_mul_eq_mul_div, ← sub_eq_iff_eq_add', eq_div_iff N]
        linear_combination e.1 * hp
    obtain ⟨r, rfl⟩ := param c c0
    obtain ⟨q, rfl⟩ := param d d0
    have tt : t = r + s * (q - r) := by
      have h : (t - (r + s * (q - r))) • e = 0 := by
        have : a + t • e = (a + r • e) + s • ((a + q • e) - (a + r • e)) := by
          have hz1 : a + t • e = z := by simpa using hz
          rw [hz1]
          exact hz'.symm
        have k : (a + r • e) + s • ((a + q • e) - (a + r • e)) = a + (r + s * (q - r)) • e := by
          simp only [add_smul, mul_smul, sub_smul, smul_sub, smul_add]; abel
        rw [k, add_right_inj] at this
        rw [sub_smul, this, sub_self]
      rcases smul_eq_zero.1 h with k | k
      · linarith
      · exact absurd (by rw [k, add_zero] : a = a + e) ab
    have hz1 : z = a + t • e := by simpa using hz.symm
    rw [hz1]
    rcases le_total r q with rq | rq
    · exact eq_of_overlap t0 t1 (by nlinarith) (by nlinarith) ha hb hc hd
    · rw [segment_symm] at ha hb
      exact eq_of_overlap t0 t1 (by nlinarith) (by nlinarith) ha hb hd hc
  have at_c : s = 0 → z = u := fun q => by
    obtain rfl : z = c := Prod.ext (by rw [f1, q]; ring) (by rw [f2, q]; ring)
    exact hc h1
  have at_d : s = 1 → z = u := fun q => by
    obtain rfl : z = d := Prod.ext (by rw [f1, q]; ring) (by rw [f2, q]; ring)
    exact hd h1
  have at_a : t = 0 → z = u := fun q => by
    obtain rfl : z = a := Prod.ext (by rw [e1, q]; ring) (by rw [e2, q]; ring)
    exact ha h2
  have at_b : t = 1 → z = u := fun q => by
    obtain rfl : z = b := Prod.ext (by rw [e1, q]; ring) (by rw [e2, q]; ring)
    exact hb h2
  rcases not_and_or.1 cross with n | n
  · rcases ends s0 s1 L (not_lt.1 n) with k | k | k
    exacts [at_c k, at_d k, flat k.1 k.2]
  · rcases ends t0 t1 R (not_lt.1 n) with k | k | k
    · exact at_a k
    · exact at_b k
    · exact flat (cross2_eq_zero_of_line cd k.1 k.2 (by simp only [cross2]; ring))
        (cross2_eq_zero_of_line cd k.1 k.2 (by simp only [cross2]; ring))

open Spec in
/-- The kernel's product of two signs is negative just when the signs differ. -/
private theorem left_mul_left {p q r p' q' r' : Solid.P2} (h1 : FitP p) (h2 : FitP q) (h3 : FitP r) (h4 : FitP p')
    (h5 : FitP q') (h6 : FitP r') : Solid.left p q r * Solid.left p' q' r' < 0 ↔
      cross2 (pt2 p) (pt2 q) (pt2 r) * cross2 (pt2 p') (pt2 q') (pt2 r') < 0 := by
  rw [left_spec h1 h2 h3, left_spec h4 h5 h6]
  generalize cross2 (pt2 p) (pt2 q) (pt2 r) = x
  generalize cross2 (pt2 p') (pt2 q') (pt2 r') = y
  rcases lt_trichotomy x 0 with k | rfl | k <;> rcases lt_trichotomy y 0 with m | rfl | m
  · simp [_root_.sign_neg k, _root_.sign_neg m, (mul_pos_of_neg_of_neg k m).le]
  · simp
  · simp [_root_.sign_neg k, _root_.sign_pos m, mul_neg_of_neg_of_pos k m]
  · simp
  · simp
  · simp
  · simp [_root_.sign_pos k, _root_.sign_neg m, mul_neg_of_pos_of_neg k m]
  · simp
  · simp [_root_.sign_pos k, _root_.sign_pos m, (mul_pos k m).le]

open Spec in
/-- Each point of a list is one point with a point of the list that is kept when points that repeat are left out. -/
theorem exists_mem_eraseDups : ∀ (n : ℕ) {l : List Solid.P2}, l.length ≤ n → (∀ p ∈ l, FitP p) →
    ∀ p ∈ l, ∃ q ∈ l.eraseDups, pt2 q = pt2 p
  | _, [], _, _, p, m => by simp at m
  | 0, _ :: _, h, _, _, _ => by simp at h
  | n + 1, a :: l, h, fit, p, m => by
    rw [List.eraseDups_cons]
    have fa := fit a (List.mem_cons_self ..)
    rcases List.mem_cons.1 m with rfl | m
    · exact ⟨p, List.mem_cons_self .., rfl⟩
    · by_cases e : (p == a) = true
      · exact ⟨a, List.mem_cons_self .., ((p2_beq (fit p (List.mem_cons_of_mem _ m)) fa).1 e).symm⟩
      · obtain ⟨q, mq, hq⟩ := exists_mem_eraseDups n (l := l.filter fun b => !b == a)
          ((List.length_filter_le ..).trans (by simpa using h))
          (fun p m => fit p (List.mem_cons_of_mem _ (List.mem_filter.1 m).1)) p
          (List.mem_filter.2 ⟨m, by simpa using e⟩)
        exact ⟨q, List.mem_cons_of_mem _ mq, hq⟩

open Spec in
/-- The kernel's test of a point on a segment passes for each point on it. -/
theorem on_of_mem {p q x : Solid.P2} (hp : FitP p) (hq : FitP q) (hx : FitP x)
    (h : pt2 x ∈ segment ℝ (pt2 p) (pt2 q)) : (Solid.left p q x = 0 && ((x.1 - p.1) * (x.1 - q.1)).sign ≤ 0 &&
      ((x.2 - p.2) * (x.2 - q.2)).sign ≤ 0) = true := by
  rw [segment_eq_image'] at h
  obtain ⟨t, ⟨t0, t1⟩, e⟩ := h
  have e1 : x.1.val = p.1.val + t * (q.1.val - p.1.val) := by simpa [pt2] using (congrArg Prod.fst e).symm
  have e2 : x.2.val = p.2.val + t * (q.2.val - p.2.val) := by simpa [pt2] using (congrArg Prod.snd e).symm
  have s : ∀ {a b c : Surd}, a.Fit → b.Fit → c.Fit → c.val = a.val + t * (b.val - a.val) →
      ((c - a) * (c - b)).sign ≤ 0 := by
    intro a b c ha hb hc h
    have f1 := (Surd.sub_fit hc ha).1
    have f2 := (Surd.sub_fit hc hb).1
    rw [Surd.sign_spec (Surd.mul_fit f1 f2).1]
    refine sign_cast_nonpos_iff.2 ?_
    rw [Surd.val_mul f1.real f2.real, Surd.val_sub, Surd.val_sub, h]
    nlinarith [mul_nonneg (mul_nonneg t0 (sub_nonneg.2 t1)) (mul_self_nonneg (b.val - a.val))]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨(left_eq_zero hp hq hx).2 ?_, s hp.1 hq.1 hx.1 e1⟩, s hp.2 hq.2 hx.2 e2⟩
  simp only [cross2, pt2, e1, e2]
  ring

open Spec in
/-- The kernel misses no point where two segments meet: where every point that it lists is the point `u`, the segments
meet nowhere else. -/
theorem eq_of_segmentsMeet {a b c d : Solid.P2} (ha : FitP a) (hb : FitP b) (hc : FitP c) (hd : FitP d)
    (ab : pt2 a ≠ pt2 b) (cd : pt2 c ≠ pt2 d) {z u : ℝ × ℝ} (h1 : z ∈ segment ℝ (pt2 a) (pt2 b))
    (h2 : z ∈ segment ℝ (pt2 c) (pt2 d)) (all : ∀ p ∈ Solid.segmentsMeet a b c d, pt2 p = u) : z = u := by
  unfold Solid.segmentsMeet at all
  dsimp only at all
  split_ifs at all with k
  · -- The segments cross, and the kernel gives the point where they do.
    simp only [Bool.and_eq_true, decide_eq_true_eq, left_mul_left ha hb hc ha hb hd,
      left_mul_left hc hd ha hc hd hb] at k
    rw [← all _ (List.mem_singleton_self _)]
    obtain ⟨t, ⟨t0, t1⟩, hz⟩ := segment_eq_image' ℝ (pt2 a) (pt2 b) ▸ h1
    obtain ⟨s, ⟨s0, s1⟩, hz'⟩ := segment_eq_image' ℝ (pt2 c) (pt2 d) ▸ h2
    have e1 : z.1 = a.1.val + t * (b.1.val - a.1.val) := by rw [← hz]; simp [pt2]
    have e2 : z.2 = a.2.val + t * (b.2.val - a.2.val) := by rw [← hz]; simp [pt2]
    have f1 : z.1 = c.1.val + s * (d.1.val - c.1.val) := by rw [← hz']; simp [pt2]
    have f2 : z.2 = c.2.val + s * (d.2.val - c.2.val) := by rw [← hz']; simp [pt2]
    have g1 := (Surd.sub_fit hb.1 ha.1).1
    have g2 := (Surd.sub_fit hb.2 ha.2).1
    have g3 := (Surd.sub_fit hd.1 hc.1).1
    have g4 := (Surd.sub_fit hd.2 hc.2).1
    have g5 := (Surd.sub_fit hc.1 ha.1).1
    have g6 := (Surd.sub_fit hc.2 ha.2).1
    have q := Surd.div_spec (Surd.sub_fit (Surd.mul_fit g5 g4).1 (Surd.mul_fit g6 g3).1).1
      (Surd.sub_fit (Surd.mul_fit g1 g4).1 (Surd.mul_fit g2 g3).1).1
    have den : (b.1.val - a.1.val) * (d.2.val - c.2.val) - (b.2.val - a.2.val) * (d.1.val - c.1.val) ≠ 0 := by
      intro z0
      have : cross2 (pt2 a) (pt2 b) (pt2 d) = cross2 (pt2 a) (pt2 b) (pt2 c) := by
        simp only [cross2, pt2]; linear_combination z0
      rw [this] at k
      exact absurd k.1 (not_lt.2 (mul_self_nonneg _))
    have v : t = (((c.1.val - a.1.val) * (d.2.val - c.2.val) - (c.2.val - a.2.val) * (d.1.val - c.1.val)) /
        ((b.1.val - a.1.val) * (d.2.val - c.2.val) - (b.2.val - a.2.val) * (d.1.val - c.1.val))) := by
      rw [eq_div_iff den]
      linear_combination (d.2.val - c.2.val) * (f1 - e1) - (d.1.val - c.1.val) * (f2 - e2)
    have w := q.2
    simp only [Surd.val_sub, Surd.val_mul g5.real g4.real, Surd.val_mul g6.real g3.real, Surd.val_mul g1.real g4.real,
      Surd.val_mul g2.real g3.real] at w
    refine Prod.ext ?_ ?_
    · simp only [pt2, Surd.val_add, Surd.val_mul g1.real q.1.real, Surd.val_sub, w]
      rw [e1, v]; ring
    · simp only [pt2, Surd.val_add, Surd.val_mul g2.real q.1.real, Surd.val_sub, w]
      rw [e2, v]; ring
  · rw [Bool.not_eq_true, ← Bool.not_eq_true] at k
    simp only [Bool.and_eq_true, decide_eq_true_eq, left_mul_left ha hb hc ha hb hd,
      left_mul_left hc hd ha hc hd hb] at k
    -- Each end of one segment that is on the other is in the list.
    have listed : ∀ x, x ∈ [a, b].filter (fun x => Solid.left c d x = 0 &&
        ((x.1 - c.1) * (x.1 - d.1)).sign ≤ 0 && ((x.2 - c.2) * (x.2 - d.2)).sign ≤ 0) ++
        [c, d].filter (fun x => Solid.left a b x = 0 && ((x.1 - a.1) * (x.1 - b.1)).sign ≤ 0 &&
          ((x.2 - a.2) * (x.2 - b.2)).sign ≤ 0) → pt2 x = u := by
      intro x mx
      obtain ⟨y, my, e⟩ := exists_mem_eraseDups _ le_rfl (by
        intro p m
        rcases List.mem_append.1 m with m | m
        · have := (List.mem_filter.1 m).1
          simp only [List.mem_cons, List.not_mem_nil, or_false] at this
          rcases this with rfl | rfl <;> assumption
        · have := (List.mem_filter.1 m).1
          simp only [List.mem_cons, List.not_mem_nil, or_false] at this
          rcases this with rfl | rfl <;> assumption) x mx
      rw [← e]
      refine all y ?_
      split
      · exact List.mem_append_left _ my
      · exact my
    exact eq_of_ends ab cd h1 h2 k
      (fun m => listed a (List.mem_append_left _ (List.mem_filter.2 ⟨by simp, on_of_mem hc hd ha m⟩)))
      (fun m => listed b (List.mem_append_left _ (List.mem_filter.2 ⟨by simp, on_of_mem hc hd hb m⟩)))
      (fun m => listed c (List.mem_append_right _ (List.mem_filter.2 ⟨by simp, on_of_mem ha hb hc m⟩)))
      (fun m => listed d (List.mem_append_right _ (List.mem_filter.2 ⟨by simp, on_of_mem ha hb hd m⟩)))

/-- The kernel's list without repeats has no other point than the list. -/
theorem mem_of_mem_eraseDups : ∀ (n : ℕ) {l : List Solid.P2}, l.length ≤ n → ∀ p ∈ l.eraseDups, p ∈ l
  | _, [], _, p, m => by simp at m
  | 0, _ :: _, h, _, _ => by simp at h
  | n + 1, a :: l, h, p, m => by
    rw [List.eraseDups_cons] at m
    rcases List.mem_cons.1 m with rfl | m
    · exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (List.mem_filter.1 (mem_of_mem_eraseDups n
        ((List.length_filter_le ..).trans (by simpa using h)) p m)).1

/-- The points that the kernel lists where two segments meet have fit numbers. -/
theorem fit_segmentsMeet {a b c d : Solid.P2} (ha : FitP a) (hb : FitP b) (hc : FitP c) (hd : FitP d) :
    ∀ p ∈ Solid.segmentsMeet a b c d, FitP p := by
  intro p mp
  unfold Solid.segmentsMeet at mp
  dsimp only at mp
  split_ifs at mp with k
  · obtain rfl := List.mem_singleton.1 mp
    have q := (Surd.div_spec (Surd.sub_fit (Surd.mul_fit (Surd.sub_fit hc.1 ha.1).1 (Surd.sub_fit hd.2 hc.2).1).1
      (Surd.mul_fit (Surd.sub_fit hc.2 ha.2).1 (Surd.sub_fit hd.1 hc.1).1).1).1
      (Surd.sub_fit (Surd.mul_fit (Surd.sub_fit hb.1 ha.1).1 (Surd.sub_fit hd.2 hc.2).1).1
        (Surd.mul_fit (Surd.sub_fit hb.2 ha.2).1 (Surd.sub_fit hd.1 hc.1).1).1).1).1
    exact ⟨(Surd.add_fit ha.1 (Surd.mul_fit (Surd.sub_fit hb.1 ha.1).1 q).1).1,
      (Surd.add_fit ha.2 (Surd.mul_fit (Surd.sub_fit hb.2 ha.2).1 q).1).1⟩
  · have ends : ∀ {f g : Solid.P2 → Bool}, ∀ x ∈ ([a, b].filter f ++ [c, d].filter g).eraseDups, FitP x := by
      intro f g x mx
      rcases List.mem_append.1 (mem_of_mem_eraseDups _ le_rfl x mx) with m | m
      · have := (List.mem_filter.1 m).1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at this
        rcases this with rfl | rfl <;> assumption
      · have := (List.mem_filter.1 m).1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at this
        rcases this with rfl | rfl <;> assumption
    split at mp
    · rename_i x y rest e
      rcases List.mem_append.1 mp with m | m
      · exact ends p m
      · obtain rfl := List.mem_singleton.1 m
        have hx := ends x (by rw [e]; simp)
        have hy := ends y (by rw [e]; simp)
        exact ⟨(Surd.div_spec (Surd.add_fit hx.1 hy.1).1 (Surd.fit_ofRat 2)).1,
          (Surd.div_spec (Surd.add_fit hx.2 hy.2).1 (Surd.fit_ofRat 2)).1⟩
    · exact ends p mp

/-! ### The kernel's test of an outline -/

/-- What the kernel's test of an outline passes: each point that it lists for two of its sides is a corner that they
share. -/
theorem shared_of_crossed {l : List Solid.P2} (h : Solid.crossed l = none) {a b c d : Solid.P2} {i j : ℕ} (ij : i < j)
    (ei : (Solid.sides l)[i]? = some (a, b)) (ej : (Solid.sides l)[j]? = some (c, d)) :
    ∀ p ∈ Solid.segmentsMeet a b c d, (j = i + 1 ∧ (p == b) = true) ∨
      ((i = 0 ∧ j + 1 = (Solid.sides l).length) ∧ (p == a) = true) := by
  unfold Solid.crossed at h
  dsimp only at h
  have k1 := List.findSome?_eq_none_iff.1 h ((a, b), i) (List.mk_mem_zipIdx_iff_getElem?.2 ei)
  have m2 : ((c, d), j) ∈ (Solid.sides l).zipIdx.drop (i + 1) := List.mem_iff_getElem?.2 ⟨j - (i + 1), by
    rw [List.getElem?_drop, List.getElem?_zipIdx, show i + 1 + (j - (i + 1)) = j by omega, ej]; simp⟩
  have k2 := List.findSome?_eq_none_iff.1 k1 ((c, d), j) m2
  dsimp only at k2
  split at k2
  · rename_i k3
    rw [List.filter_eq_nil_iff] at k3
    intro p mp
    have k := k3 p mp
    rw [Bool.not_eq_true', Bool.not_eq_false, List.contains_iff_exists_mem_beq] at k
    obtain ⟨q, mq, e⟩ := k
    rcases List.mem_append.1 mq with m | m
    · split_ifs at m with t
      · exact .inl ⟨t, List.mem_singleton.1 m ▸ e⟩
      · simp at m
    · split_ifs at m with t
      · simp only [Bool.and_eq_true, decide_eq_true_eq, List.length_zipIdx] at t
        exact .inr ⟨t, List.mem_singleton.1 m ▸ e⟩
      · simp at m
  · simp at k2

/-- The corner of a closed outline that is `i` steps from its first, going round it as often as needed. -/
noncomputable def corner (l : List Solid.P2) (h : 0 < l.length) (i : ℕ) : ℝ × ℝ :=
  Spec.pt2 (l[i % l.length]'(Nat.mod_lt _ h))

/-- The sides of an outline in their order. -/
theorem sides_getElem? {α : Type} {l : List α} (h : 0 < l.length) {i : ℕ} (hi : i < l.length) :
    (Solid.sides l)[i]? = some (l[i % l.length]'(Nat.mod_lt _ h), l[(i + 1) % l.length]'(Nat.mod_lt _ h)) := by
  have len : (Solid.sides l).length = l.length := by simp [Solid.sides]; omega
  rw [List.getElem?_eq_getElem (len ▸ hi)]
  simp only [Solid.sides, List.getElem_zip, Option.some.injEq, Prod.mk.injEq, Nat.mod_eq_of_lt hi, true_and]
  by_cases k : i + 1 < l.length
  · rw [List.getElem_append_left (by simp; omega)]
    simp [Nat.mod_eq_of_lt k]
  · have e : i + 1 = l.length := by omega
    rw [List.getElem_append_right (by simp; omega)]
    simp [← e]

/-- The points on the sides of an outline are those on the sides of its corners in their order. -/
theorem trace_eq_polygon {l : List Solid.P2} (h : 0 < l.length) : trace Spec.pt2 l = polygon (corner l h) l.length := by
  have len : (Solid.sides l).length = l.length := by simp [Solid.sides]; omega
  ext z
  simp only [mem_trace, polygon, mem_iUnion, Finset.mem_range, exists_prop]
  constructor
  · rintro ⟨s, ms, hz⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 ms
    have e := sides_getElem? h (len ▸ hi)
    rw [List.getElem?_eq_getElem hi, Option.some.injEq] at e
    rw [e] at hz
    exact ⟨i, len ▸ hi, hz⟩
  · rintro ⟨i, hi, hz⟩
    exact ⟨_, List.mem_of_getElem? (sides_getElem? h hi), hz⟩

open Spec in
/-- An outline of at least three sides, each with a length, that passes the kernel's test is a simple polygon. -/
theorem simplePolygon_of_crossed {l : List Solid.P2} (fit : ∀ p ∈ l, FitP p) (two : 2 < l.length)
    (ne : ∀ s ∈ Solid.sides l, pt2 s.1 ≠ pt2 s.2) (h : Solid.crossed l = none) :
    SimplePolygon (corner l (by omega)) l.length := by
  have l0 : 0 < l.length := by omega
  refine ⟨two, by simp [corner], fun i hi => ne _ (List.mem_of_getElem? (sides_getElem? l0 hi)), ?_⟩
  intro i j ij jn z zi zj
  have ei := sides_getElem? l0 (ij.trans jn)
  have ej := sides_getElem? l0 jn
  have ni := ne _ (List.mem_of_getElem? ei)
  have nj := ne _ (List.mem_of_getElem? ej)
  have len : (Solid.sides l).length = l.length := by simp [Solid.sides]; omega
  have fc : ∀ k, FitP (l[k % l.length]'(Nat.mod_lt _ l0)) := fun k => fit _ (List.getElem_mem _)
  have all := shared_of_crossed h ij ei ej
  have listed := fit_segmentsMeet (fc i) (fc (i + 1)) (fc j) (fc (j + 1))
  by_cases next : j = i + 1
  · refine .inl ⟨next, eq_of_segmentsMeet (fc i) (fc (i + 1)) (fc j) (fc (j + 1)) ni nj zi zj fun p mp => ?_⟩
    rcases all p mp with ⟨-, e⟩ | ⟨e, -⟩
    · subst next
      exact (p2_beq (listed p mp) (fc (i + 1))).1 e
    · omega
  by_cases last : i = 0 ∧ j + 1 = l.length
  · refine .inr ⟨last.1, last.2, eq_of_segmentsMeet (fc i) (fc (i + 1)) (fc j) (fc (j + 1)) ni nj zi zj fun p mp => ?_⟩
    rcases all p mp with ⟨e, -⟩ | ⟨-, e⟩
    · exact absurd e next
    · obtain ⟨rfl, -⟩ := last
      exact (p2_beq (listed p mp) (fc 0)).1 e
  · have k := eq_of_segmentsMeet (u := z + (1, 0)) (fc i) (fc (i + 1)) (fc j) (fc (j + 1)) ni nj zi zj fun p mp => by
      rcases all p mp with ⟨e, -⟩ | ⟨e, -⟩
      · exact absurd e next
      · exact absurd (len ▸ e) last
    have := congrArg Prod.fst k
    simp at this

end LeanKernel.Planar
