import Proofs.Arches

/-!
# What an outline with curved sides encloses

In this file we prove that the winding number of a simple closed outline with curved sides (`Planar.turns`) is `1` about
each point that the outline cuts off from far away, or `-1` about each, and zero about each other point, but for the
points of a thin set. The Jordan curve theorem gives that the outline cuts off one component, and that the number is not
zero on it follows from its change across one side.

## Main definitions

* `LeanKernel.Planar.inside`: the points that a set cuts off from far away.

## Main statements

* `LeanKernel.Planar.exists_turns_eq`: the winding number tells the points inside.
* `LeanKernel.Planar.closure_interior_closure_inside`: the region of an outline is a regular closed set.

## Tags

Jordan curve theorem, winding number, regularized set
-/

open Set Filter Topology

namespace LeanKernel.Planar

/-! ### The points inside a closed set -/

/-- The points off a set that it cuts off from far away. -/
def inside (K : Set (ℝ × ℝ)) : Set (ℝ × ℝ) := {x | x ∉ K ∧ Bornology.IsBounded (connectedComponentIn Kᶜ x)}

section Inside

variable {K : Set (ℝ × ℝ)}

theorem mem_inside_of_component {x y : ℝ × ℝ} (hy : y ∈ connectedComponentIn Kᶜ x) : y ∈ inside K ↔ x ∈ inside K := by
  have hx : x ∈ Kᶜ := connectedComponentIn_nonempty_iff.1 ⟨y, hy⟩
  have m := connectedComponentIn_subset _ _ hy
  simp only [inside, mem_ofPred_eq, ← connectedComponentIn_eq hy]
  exact and_congr_left fun _ => iff_of_true m hx

theorem isOpen_component (hK : IsClosed K) (x : ℝ × ℝ) : IsOpen (connectedComponentIn Kᶜ x) :=
  hK.isOpen_compl.connectedComponentIn

theorem isOpen_inside (hK : IsClosed K) : IsOpen (inside K) := isOpen_iff_mem_nhds.2 fun x hx => by
  filter_upwards [(isOpen_component hK x).mem_nhds (mem_connectedComponentIn hx.1)] with y hy
  exact (mem_inside_of_component hy).2 hx

/-- Off the set, the closure of the points inside has no more points. -/
theorem mem_closure_inside (hK : IsClosed K) {x : ℝ × ℝ} (hx : x ∉ K) : x ∈ closure (inside K) ↔ x ∈ inside K := by
  refine ⟨fun h => ?_, fun h => subset_closure h⟩
  obtain ⟨y, h1, h2⟩ := mem_closure_iff.1 h _ (isOpen_component hK x) (mem_connectedComponentIn hx)
  exact (mem_inside_of_component h1).1 h2

theorem closure_interior_closure_inside (hK : IsClosed K) :
    closure (interior (closure (inside K))) = closure (inside K) :=
  subset_antisymm (closure_minimal interior_subset isClosed_closure)
    (closure_mono (interior_maximal subset_closure (isOpen_inside hK)))

end Inside

/-! ### Far away from an outline -/

theorem crossing_eq_zero_of_right {z a b : ℝ × ℝ} (ha : a.1 < z.1) (hb : b.1 < z.1) : crossing z a b = 0 := by
  by_cases h : above z a = above z b
  · exact crossing_eq_zero_of_above h
  · obtain ⟨ne, t, ht, -, e⟩ := exists_level h
    refine ite_eq_right ?_
    rw [e, mul_pos_iff_of_pos_right (mul_self_pos.2 ne), not_lt]
    nlinarith [mul_nonneg ht.1 (sub_nonneg.2 hb.le), mul_nonneg (sub_nonneg.2 ht.2) (sub_nonneg.2 ha.le)]

theorem crossing_of_left {z a b : ℝ × ℝ} (ha : z.1 < a.1) (hb : z.1 < b.1) : crossing z a b = above z b - above z a := by
  by_cases h : above z a = above z b
  · rw [crossing_eq_zero_of_above h, h, sub_self]
  · obtain ⟨ne, t, ht, -, e⟩ := exists_level h
    refine ite_eq_left ?_
    rw [e, mul_pos_iff_of_pos_right (mul_self_pos.2 ne)]
    rcases eq_or_lt_of_le ht.1 with k | k
    · rw [← k]; linarith
    · nlinarith [mul_pos k (sub_pos.2 hb), mul_nonneg (sub_nonneg.2 ht.2) (sub_nonneg.2 ha.le)]

variable {ps : List Arch}

/-- The points about which an outline has a winding number other than zero are bounded. -/
theorem isBounded_turns_ne_zero (h : ∀ p ∈ ps, p.Good) (r : Round ps) : Bornology.IsBounded {z | turns ps z ≠ 0} := by
  have caps : Bornology.IsBounded (⋃ p ∈ ps, p.cap) :=
    (Bornology.isBounded_biUnion (List.finite_toSet ps)).2 fun p m => (h p m).bounded
  have ends : Bornology.IsBounded ((fun p : Arch => p.a) '' {p | p ∈ ps} ∪ (fun p : Arch => p.b) '' {p | p ∈ ps}) :=
    (((List.finite_toSet ps).image _).union ((List.finite_toSet ps).image _)).isBounded
  obtain ⟨R, hR⟩ := (caps.union ends).subset_closedBall 0
  refine (Metric.isBounded_closedBall (x := (0 : ℝ × ℝ)) (r := R)).subset fun z hz => ?_
  by_contra far
  refine hz ?_
  have at_ : ∀ q : ℝ × ℝ, q ∈ Metric.closedBall 0 R → |q.1| ≤ R ∧ |q.2| ≤ R := fun q hq => by
    rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff] at hq
    exact hq
  have ea : ∀ p ∈ ps, |p.a.1| ≤ R ∧ |p.a.2| ≤ R := fun p m => at_ _ (hR (.inr (.inl ⟨p, m, rfl⟩)))
  have eb : ∀ p ∈ ps, |p.b.1| ≤ R ∧ |p.b.2| ≤ R := fun p m => at_ _ (hR (.inr (.inr ⟨p, m, rfl⟩)))
  have c : ∀ p ∈ ps, p.count z = crossing z p.a p.b := fun p m => by
    unfold Arch.count
    rw [ite_eq_right fun k => far (hR (.inl (mem_iUnion₂.2 ⟨p, m, k⟩))), add_zero]
  unfold turns
  rw [List.map_congr_left c]
  have zero : (∀ p ∈ ps, crossing z p.a p.b = 0) → (ps.map fun p => crossing z p.a p.b).sum = 0 := fun k => by
    rw [List.map_congr_left k]; simp
  rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff, not_and_or, not_le, not_le, Real.norm_eq_abs,
    Real.norm_eq_abs, lt_abs, lt_abs] at far
  rcases far with (n | n) | n | n
  · exact zero fun p m => crossing_eq_zero_of_right (by linarith [(abs_le.1 (ea p m).1).2])
      (by linarith [(abs_le.1 (eb p m).1).2])
  · rw [List.map_congr_left fun p m => crossing_of_left (by linarith [(abs_le.1 (ea p m).1).1])
      (by linarith [(abs_le.1 (eb p m).1).1])]
    exact r (above z)
  · refine zero fun p m => crossing_eq_zero_of_above ?_
    unfold above
    rw [ite_eq_right (by linarith [(abs_le.1 (ea p m).2).2]), ite_eq_right (by linarith [(abs_le.1 (eb p m).2).2])]
  · refine zero fun p m => crossing_eq_zero_of_above ?_
    unfold above
    rw [ite_eq_left (by linarith [(abs_le.1 (ea p m).2).1]), ite_eq_left (by linarith [(abs_le.1 (eb p m).2).1])]

/-! ### The winding number inside -/

/-- On a component of the points off an outline the winding number has one value, but for the points of the web. -/
theorem turns_eq_of_component (h : ∀ p ∈ ps, p.Good) (r : Round ps) {x y : ℝ × ℝ} (hx : x ∉ web ps) (hy : y ∉ web ps)
    (m : y ∈ connectedComponentIn (curves ps)ᶜ x) : turns ps y = turns ps x := by
  obtain ⟨k, hk⟩ := (thin_web h).exists_value isPreconnected_connectedComponentIn fun y hy =>
    turns_locally h r (connectedComponentIn_subset (curves ps)ᶜ x hy)
  rw [(hk y m).self_of_nhds hy, (hk x (mem_connectedComponentIn fun k => hx (curves_subset_web k))).self_of_nhds hx]

/-- Let the points that an outline cuts off be one component, and let the winding number change by one somewhere. Then
it is `1` about each point inside, or `-1` about each, and zero about each other point, but for those of the web. -/
theorem exists_turns_eq (h : ∀ p ∈ ps, p.Good) (r : Round ps)
    (one : ∀ x ∈ inside (curves ps), ∀ y ∈ inside (curves ps),
      connectedComponentIn (curves ps)ᶜ x = connectedComponentIn (curves ps)ᶜ y)
    (jump : ∃ x y, x ∉ web ps ∧ y ∉ web ps ∧ turns ps x = turns ps y + 1) :
    ∃ τ : ℤ, (τ = 1 ∨ τ = -1) ∧ ∀ z ∉ web ps, (z ∈ inside (curves ps) → turns ps z = τ) ∧
      (z ∉ inside (curves ps) → turns ps z = 0) := by
  have cl := isClosed_curves h
  have off : ∀ {z}, z ∉ web ps → z ∉ curves ps := fun n k => n (curves_subset_web k)
  have out : ∀ z ∉ web ps, z ∉ inside (curves ps) → turns ps z = 0 := fun z hz n => by
    by_contra ne
    refine n ⟨off hz, ((isBounded_turns_ne_zero h r).closure).subset fun y hy => ?_⟩
    refine closure_mono (s := connectedComponentIn (curves ps)ᶜ z ∩ (web ps)ᶜ) (fun w hw => ?_)
      ((thin_web h).dense.open_subset_closure_inter (isOpen_component cl z) hy)
    change turns ps w ≠ 0
    rwa [turns_eq_of_component h r hz hw.2 hw.1]
  have same : ∀ x ∉ web ps, ∀ y ∉ web ps, x ∈ inside (curves ps) → y ∈ inside (curves ps) →
      turns ps x = turns ps y := fun x hx y hy ix iy =>
    turns_eq_of_component h r hy hx (one x ix y iy ▸ mem_connectedComponentIn ix.1)
  obtain ⟨x, y, hx, hy, e⟩ := jump
  by_cases ix : x ∈ inside (curves ps)
  · have iy : y ∉ inside (curves ps) := fun iy => by have := same x hx y hy ix iy; omega
    refine ⟨1, .inl rfl, fun z hz => ⟨fun iz => ?_, out z hz⟩⟩
    rw [same z hz x hx iz ix, e, out y hy iy, zero_add]
  · have e0 := out x hx ix
    have iy : y ∈ inside (curves ps) := by_contra fun iy => by have := out y hy iy; omega
    exact ⟨-1, .inr rfl, fun z hz => ⟨fun iz => by rw [same z hz y hy iz iy]; omega, out z hz⟩⟩

end LeanKernel.Planar
