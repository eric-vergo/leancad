import Proofs.Anchors
import Proofs.BoundedPoints

/-!
# Recipes with an end

Every recipe the kernel reports on passes its test of an end (`Solid.bounded`). The sides of each part to which
`Solid.boxed` gives a box pass the corresponding test (`Solid.boundedBy`). We prove boundedness for a part inside
a given box, for a part of half-spaces that passes the test, and for a recipe that passes the test when every
part consists of half-spaces and lies in its box where given.

A part of half-spaces is tested by Fourier–Motzkin elimination (`Solid.eliminate`): each half-space that it makes is
a sum of two of the half-spaces it is given, each times a number that is not negative, so every point in all of those
is in it. The rows used for the second elimination are a subset of the first elimination (`Solid.lastRows_subset`).
After the two other coordinates are eliminated, a half-space with a positive coefficient bounds a coordinate
from above, one with a negative coefficient bounds it from below, and one with no coefficient and a negative bound has
no point in it.

## Main statements

* `LeanKernel.Solid.bounded_of_report`: a recipe the kernel reports on passes its test of an end.
* `LeanKernel.Solid.boundedBy_of_boxed`, `LeanKernel.Spec.boxedBounded_holds`, `LeanKernel.Spec.boxedExtentBounded_holds`:
  a part that `Solid.boxed` gives a box, with a mark on it or none, passes the test of an end of its sides.
* `LeanKernel.Spec.boundedPoints_boxed`: a part with a box that holds it is bounded.
* `LeanKernel.Spec.boundedPoints_planes`: a part of half-spaces that passes the test is bounded.
* `LeanKernel.Spec.boundedPoints_ofPlanes`: a recipe whose parts are all bounded by planes alone, each inside its box
  where it has one, that passes the test is bounded. An intersection is read through the sides of both its parts
  (`Solid.sides?`), which hold every point of it (`Solid.points_subset_sides`).

`Spec.boundedPoints`, the test's statement for every recipe, is not proved here.

## Tags

bounded, Fourier–Motzkin elimination, half-space, polyhedron
-/

open Set

namespace LeanKernel

/-- Where the kernel gives a report for a recipe, the recipe passes its test of an end. -/
theorem Solid.bounded_of_report {s : Solid} {r : Report} (h : s.report = .ok r) : s.bounded = true := by
  have hn := Solid.no_eq_none_of_report h
  cases e : s.bounded with
  | true => rfl
  | false =>
    have : s.report = .error
        { kind := .unclosed, why := "the solid is not shown to have an end",
          operands := s.endlessSurfs.map .surf } := by
      simp [Solid.report, Brep.make, Brep.checked, hn, e, bind, Except.bind, refuse, MonadExceptOf.throw]
    rw [this] at h
    cases h

/-- Where `Solid.boxed` gives a part a box, the sides it was given pass the kernel's test of an end
(`Solid.boundedBy`). -/
theorem Solid.boundedBy_of_boxed {sides l : List (Surf × Bool)} {b : Box}
    (h : Solid.boxed sides = .ok (.prim l (some b))) : Solid.boundedBy sides = true := by
  cases e : Solid.boundedBy sides with
  | true => rfl
  | false =>
    cases hn : (Solid.prim sides none).no <;>
      simp [Solid.boxed, hn, e, pure, Except.pure, bind, Except.bind, throwThe, MonadExceptOf.throw] at h

/-- A part that `Solid.boxed` gives a box passes the test of an end of its sides (`Spec.boxedBounded`). -/
theorem Spec.boxedBounded_holds : Spec.boxedBounded := fun _ _ _ h => Solid.boundedBy_of_boxed h

/-- Whatever `Solid.boxed` makes that has a box around it, also where a mark is on it, its sides pass the test of an
end (`Spec.boxedExtentBounded`). -/
theorem Spec.boxedExtentBounded_holds : Spec.boxedExtentBounded := fun sides s h hb => by
  cases e : Solid.boundedBy sides with
  | true => rfl
  | false =>
    cases hn : (Solid.prim sides none).no with
    | some => simp [Solid.boxed, hn, bind, Except.bind, throwThe, MonadExceptOf.throw] at h
    | none =>
      simp only [Solid.boxed, hn, e, Bool.not_false, ↓reduceIte] at h
      cases h
      cases hb

namespace Solid

/-! ### Half-spaces -/

/-- The half-space `n · x ≤ d` of a row `(n, d)` holds the point `x`, and its numbers are fit. -/
def RowHolds (x : V3 ℝ) (r : P3 × Surd) : Prop := r.1.Fit ∧ r.2.Fit ∧ r.1.real.dot x ≤ r.2.val

/-- `c` reads a coordinate of a vector of the kernel as `cr` reads it of a vector of reals. -/
structure Coord (c : P3 → Surd) (cr : V3 ℝ → ℝ) : Prop where
  fit : ∀ n : P3, n.Fit → (c n).Fit
  val : ∀ n : P3, (c n).val = cr n.real
  add : ∀ a b : V3 ℝ, cr (a + b) = cr a + cr b
  smul : ∀ (k : ℝ) (a : V3 ℝ), cr (a.smul k) = k * cr a

theorem coord_x : Coord V3.x V3.x := ⟨fun _ h => h.1, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
theorem coord_y : Coord V3.y V3.y := ⟨fun _ h => h.2.1, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
theorem coord_z : Coord V3.z V3.z := ⟨fun _ h => h.2.2, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

theorem dot_combine (n m x : V3 ℝ) (k k' : ℝ) : (n.smul k + m.smul k').dot x = k * n.dot x + k' * m.dot x := by
  simp only [V3.dot, V3.smul, add_x, add_y, add_z]; ring

/-- A row that `eliminate` sums from two rows, with its numbers read as reals. -/
theorem combine_real {c : P3 → Surd} {cr : V3 ℝ → ℝ} (hc : Coord c cr) {n m : P3} {d e : Surd} (hn : n.Fit)
    (hm : m.Fit) (hd : d.Fit) (he : e.Fit) :
    (n.smul (-c m) + m.smul (c n)).Fit ∧ (d * -c m + e * c n).Fit ∧
      (n.smul (-c m) + m.smul (c n)).real = n.real.smul (-(c m).val) + m.real.smul (c n).val ∧
      (d * -c m + e * c n).val = d.val * -(c m).val + e.val * (c n).val := by
  have fm := hc.fit m hm
  have fn := hc.fit n hn
  have fm' := (Surd.neg_fit fm).1
  refine ⟨fit_add3 (fit_smul fm' hn) (fit_smul fn hm), (Surd.add_fit (Surd.mul_fit hd fm').1 (Surd.mul_fit he fn).1).1,
    ?_, ?_⟩
  · rw [real_add, real_smul fm' hn, real_smul fn hm, Surd.val_neg]
  · rw [Surd.val_add, Surd.val_mul hd.real fm'.real, Surd.val_mul he.real fn.real, Surd.val_neg]

/-- Every point in all the rows is in every row that `eliminate` makes of them. -/
theorem eliminate_holds {c : P3 → Surd} {cr : V3 ℝ → ℝ} (hc : Coord c cr) {rows : List (P3 × Surd)} {x : V3 ℝ}
    (h : ∀ r ∈ rows, RowHolds x r) : ∀ r ∈ eliminate c rows, RowHolds x r := by
  intro r hr
  simp only [eliminate, List.mem_append, List.mem_filter, List.mem_flatMap, List.mem_map] at hr
  rcases hr with ⟨hr, -⟩ | ⟨⟨n, d⟩, ⟨hnd, pn⟩, ⟨m, e⟩, ⟨hme, pm⟩, rfl⟩
  · exact h r hr
  obtain ⟨fn, fd, ln⟩ := h _ hnd
  obtain ⟨fm, fe, lm⟩ := h _ hme
  obtain ⟨f1, f2, e1, e2⟩ := combine_real hc fn fm fd fe
  refine ⟨f1, f2, ?_⟩
  simp only at ln lm pn pm ⊢
  rw [e1, e2, dot_combine]
  have a : 0 < (c n).val := (Surd.decide_sign_pos (hc.fit n fn)).1 (by simpa using pn)
  have b : (c m).val < 0 := (sign_lt (hc.fit m fm)).1 (by simpa using pm)
  have := mul_le_mul_of_nonneg_left ln (neg_nonneg.2 b.le)
  have := mul_le_mul_of_nonneg_left lm a.le
  linarith

/-- The rows that `eliminate c` makes have no term along `c`. -/
theorem eliminate_self {c : P3 → Surd} {cr : V3 ℝ → ℝ} (hc : Coord c cr) {rows : List (P3 × Surd)}
    (h : ∀ r ∈ rows, r.1.Fit ∧ r.2.Fit) : ∀ r ∈ eliminate c rows, cr r.1.real = 0 := by
  intro r hr
  simp only [eliminate, List.mem_append, List.mem_filter, List.mem_flatMap, List.mem_map] at hr
  rcases hr with ⟨hr, z⟩ | ⟨⟨n, d⟩, ⟨hnd, -⟩, ⟨m, e⟩, ⟨hme, -⟩, rfl⟩
  · rw [← hc.val]
    exact (Surd.sign_eq_zero (hc.fit _ (h r hr).1)).1 (by simpa using z)
  obtain ⟨fn, fd⟩ := h _ hnd
  obtain ⟨fm, fe⟩ := h _ hme
  rw [(combine_real hc fn fm fd fe).2.2.1, hc.add, hc.smul, hc.smul, ← hc.val, ← hc.val]
  ring

/-- A coordinate that no row has a term along has none along it in the rows that `eliminate` makes. -/
theorem eliminate_keeps {c u : P3 → Surd} {cr ur : V3 ℝ → ℝ} (hc : Coord c cr) (hu : Coord u ur)
    {rows : List (P3 × Surd)} (h : ∀ r ∈ rows, r.1.Fit ∧ r.2.Fit ∧ ur r.1.real = 0) :
    ∀ r ∈ eliminate c rows, ur r.1.real = 0 := by
  intro r hr
  simp only [eliminate, List.mem_append, List.mem_filter, List.mem_flatMap, List.mem_map] at hr
  rcases hr with ⟨hr, -⟩ | ⟨⟨n, d⟩, ⟨hnd, -⟩, ⟨m, e⟩, ⟨hme, -⟩, rfl⟩
  · exact (h r hr).2.2
  obtain ⟨fn, fd, zn⟩ := h _ hnd
  obtain ⟨fm, fe, zm⟩ := h _ hme
  rw [(combine_real hc fn fm fd fe).2.2.1, hu.add, hu.smul, hu.smul]
  simp only at zn zm
  rw [zn, zm]
  ring


/-- The rows that `eliminate` makes of rows with fit numbers have fit numbers. -/
theorem eliminate_fit {c : P3 → Surd} {cr : V3 ℝ → ℝ} (hc : Coord c cr) {rows : List (P3 × Surd)}
    (h : ∀ r ∈ rows, r.1.Fit ∧ r.2.Fit) : ∀ r ∈ eliminate c rows, r.1.Fit ∧ r.2.Fit := by
  intro r hr
  simp only [eliminate, List.mem_append, List.mem_filter, List.mem_flatMap, List.mem_map] at hr
  rcases hr with ⟨hr, -⟩ | ⟨⟨n, d⟩, ⟨hnd, -⟩, ⟨m, e⟩, ⟨hme, -⟩, rfl⟩
  · exact h r hr
  obtain ⟨fn, fd⟩ := h _ hnd
  obtain ⟨fm, fe⟩ := h _ hme
  exact ⟨(combine_real hc fn fm fd fe).1, (combine_real hc fn fm fd fe).2.1⟩

/-- Where the test of `halvesBounded` for one coordinate passes, that coordinate is bounded on the points in all the
rows. -/
theorem axis_bounds {c u w : P3 → Surd} {cr ur wr : V3 ℝ → ℝ} (hc : Coord c cr) (hu : Coord u ur) (hw : Coord w wr)
    (hdot : ∀ n x : V3 ℝ, ur n = 0 → wr n = 0 → n.dot x = cr n * cr x) {rows : List (P3 × Surd)}
    (hf : ∀ r ∈ rows, r.1.Fit ∧ r.2.Fit)
    (h : ((eliminate w (eliminate u rows)).any (fun r => (c r.1).sign = 0 && r.2.sign < 0) ||
      (eliminate w (eliminate u rows)).any (fun r => (c r.1).sign > 0) &&
        (eliminate w (eliminate u rows)).any fun r => (c r.1).sign < 0) = true) :
    ∃ a b : ℝ, ∀ x : V3 ℝ, (∀ r ∈ rows, r.1.real.dot x ≤ r.2.val) → a ≤ cr x ∧ cr x ≤ b := by
  have f1 := eliminate_fit hu hf
  have f2 := eliminate_fit hw f1
  have z1 : ∀ r ∈ eliminate u rows, r.1.Fit ∧ r.2.Fit ∧ ur r.1.real = 0 :=
    fun r hr => ⟨(f1 r hr).1, (f1 r hr).2, eliminate_self hu hf r hr⟩
  have zu := eliminate_keeps hw hu z1
  have zw := eliminate_self hw f1
  -- Each row left reads the coordinate alone.
  have read : ∀ x : V3 ℝ, (∀ r ∈ rows, r.1.real.dot x ≤ r.2.val) →
      ∀ r ∈ eliminate w (eliminate u rows), (c r.1).val * cr x ≤ r.2.val := by
    intro x hx r hr
    have k := eliminate_holds hw (eliminate_holds hu fun r hr => ⟨(hf r hr).1, (hf r hr).2, hx r hr⟩) r hr
    rw [hc.val, ← hdot _ _ (zu r hr) (zw r hr)]
    exact k.2.2
  simp only [Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true] at h
  rcases h with ⟨r, hr, k⟩ | ⟨⟨r, hr, k⟩, ⟨q, hq, l⟩⟩
  · refine ⟨0, 0, fun x hx => absurd (read x hx r hr) ?_⟩
    simp only [decide_eq_true_eq] at k
    rw [(Surd.sign_eq_zero (hc.fit _ (f2 r hr).1)).1 k.1, zero_mul, not_le]
    exact (sign_lt (f2 r hr).2).1 k.2
  · have a : 0 < (c r.1).val := (Surd.decide_sign_pos (hc.fit _ (f2 r hr).1)).1 k
    have b : (c q.1).val < 0 := (sign_lt (hc.fit _ (f2 q hq).1)).1 (by simpa using l)
    refine ⟨q.2.val / (c q.1).val, r.2.val / (c r.1).val, fun x hx => ⟨?_, ?_⟩⟩
    · rw [div_le_iff_of_neg b, mul_comm]
      exact read x hx q hq
    · rw [le_div_iff₀ a, mul_comm]
      exact read x hx r hr

/-- Every bound detected after selecting the extreme rows is detected by the full elimination. -/
def LastRowsSound : Prop := ∀ (c w : P3 → Surd) (rows : List (P3 × Surd)),
  axisBounded c (eliminate w (lastRows c w rows)) = true → axisBounded c (eliminate w rows) = true

/-- The rows kept for the last elimination belong to the list before the selection. -/
theorem lastRows_subset (c w : P3 → Surd) (rows : List (P3 × Surd)) : lastRows c w rows ⊆ rows := by
  have pick : ∀ l : List (P3 × Surd), extremeRows c w l ⊆ l := by
    rintro (_ | ⟨r, rest⟩)
    · simp [extremeRows]
    simp only [extremeRows, List.cons_subset, List.nil_subset, and_true]
    constructor <;> apply List.foldlRecOn (motive := fun a => a ∈ r :: rest) _ _ (List.mem_cons_self ..) <;>
      intro a ha b hb <;> split <;> split <;> first | exact ha | exact List.mem_cons_of_mem _ hb
  intro r hr
  simp only [lastRows, List.mem_append] at hr
  rcases hr with (hr | hr) | hr
  · exact (List.mem_filter.1 hr).1
  · exact (List.mem_filter.1 (pick _ hr)).1
  · exact (List.mem_filter.1 (pick _ hr)).1

/-- Any row produced after the selection is also a row of the full elimination. -/
theorem eliminate_lastRows_subset (c w : P3 → Surd) (rows : List (P3 × Surd)) :
    eliminate w (lastRows c w rows) ⊆ eliminate w rows := by
  have sub := lastRows_subset c w rows
  intro r hr
  simp only [eliminate, List.mem_append, List.mem_filter, List.mem_flatMap, List.mem_map] at hr ⊢
  rcases hr with ⟨hr, z⟩ | ⟨p, ⟨hp, a⟩, q, ⟨hq, b⟩, e⟩
  · exact .inl ⟨sub hr, z⟩
  · exact .inr ⟨p, ⟨sub hp, a⟩, q, ⟨sub hq, b⟩, e⟩

/-- Bounds witnessed by the selected rows are witnessed by the full elimination. -/
theorem lastRowsSound : LastRowsSound := by
  intro c w rows h
  have sub := eliminate_lastRows_subset c w rows
  simp only [axisBounded, Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true] at h ⊢
  rcases h with ⟨r, hr, k⟩ | ⟨⟨p, hp, a⟩, ⟨q, hq, b⟩⟩
  · exact .inl ⟨r, sub hr, k⟩
  · exact .inr ⟨⟨p, sub hp, a⟩, ⟨q, sub hq, b⟩⟩

/-- Where `halvesBounded` passes, the points in all the rows lie in a box. -/
theorem halvesBounded_spec {rows : List (P3 × Surd)} (hf : ∀ r ∈ rows, r.1.Fit ∧ r.2.Fit)
    (h : halvesBounded rows = true) : ∃ a b : V3 ℝ, ∀ x : V3 ℝ, (∀ r ∈ rows, r.1.real.dot x ≤ r.2.val) →
      (a.x ≤ x.x ∧ x.x ≤ b.x) ∧ (a.y ≤ x.y ∧ x.y ≤ b.y) ∧ (a.z ≤ x.z ∧ x.z ≤ b.z) := by
  simp only [halvesBounded, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at h
  obtain ⟨hx, hy, hz⟩ := h
  obtain ⟨a0, b0, k0⟩ := axis_bounds coord_x coord_y coord_z
    (fun n x u w => by simp only [V3.dot] at u w ⊢; rw [u, w]; ring) hf (lastRowsSound _ _ _ hx)
  obtain ⟨a1, b1, k1⟩ := axis_bounds coord_y coord_z coord_x
    (fun n x u w => by simp only [V3.dot] at u w ⊢; rw [u, w]; ring) hf (lastRowsSound _ _ _ hy)
  obtain ⟨a2, b2, k2⟩ := axis_bounds coord_z coord_x coord_y
    (fun n x u w => by simp only [V3.dot] at u w ⊢; rw [u, w]; ring) hf (lastRowsSound _ _ _ hz)
  exact ⟨⟨a0, a1, a2⟩, ⟨b0, b1, b2⟩, fun x hx => ⟨k0 x hx, k1 x hx, k2 x hx⟩⟩

/-! ### Parts of half-spaces -/

theorem real_neg_dot (n : P3) (x : V3 ℝ) : (-n).real.dot x = -n.real.dot x := by
  change (-n.x).val * x.x + (-n.y).val * x.y + (-n.z).val * x.z = -(n.x.val * x.x + n.y.val * x.y + n.z.val * x.z)
  rw [Surd.val_neg, Surd.val_neg, Surd.val_neg]
  ring

/-- Every point of a part is in each half-space that its planes give. -/
theorem halvesOf_holds {sides : List (Surf × Bool)} {box : Option Box} (hf : ∀ x ∈ sides, x.1.Fit) {p : Space}
    (hp : p ∈ (Solid.prim sides box).points) :
    ∀ r ∈ halvesOf sides, r.1.Fit ∧ r.2.Fit ∧ r.1.real.dot (coords p) ≤ r.2.val := by
  intro r hr
  simp only [halvesOf, List.mem_filterMap] at hr
  obtain ⟨⟨s, flip⟩, hs, e⟩ := hr
  have k := hp _ hs
  cases s with
  | plane n d =>
    obtain ⟨fn, fd⟩ := hf _ hs
    simp only [Option.some.injEq] at e
    subst e
    simp only [Surf.points, Set.mem_ofPred_eq, plane_side, sign_nonpos_iff] at k
    cases flip with
    | false =>
      simp only [Bool.false_eq_true, ite_false, sub_nonpos] at k ⊢
      exact ⟨fn, fd, k⟩
    | true =>
      simp only [ite_true, not_le, sub_pos] at k ⊢
      refine ⟨⟨(Surd.neg_fit fn.1).1, (Surd.neg_fit fn.2.1).1, (Surd.neg_fit fn.2.2).1⟩, (Surd.neg_fit fd).1, ?_⟩
      rw [real_neg_dot, Surd.val_neg]
      linarith
  | _ => simp at e

/-- Where every side of a part is a plane, its test of an end is `halvesBounded` of its half-spaces. -/
theorem boundedBy_planes {sides : List (Surf × Bool)} (hp : ∀ x ∈ sides, ∃ n d, x.1 = .plane n d)
    (h : boundedBy sides = true) : halvesBounded (halvesOf sides) = true := by
  have closed : closedBy sides = false := by
    rw [closedBy, List.any_eq_false]
    intro x hx
    obtain ⟨n, d, e⟩ := hp x hx
    obtain ⟨s, flip⟩ := x
    simp only at e
    subst e
    simp
  have lines : linesOf sides = [] := by
    rw [linesOf, List.filterMap_eq_nil_iff]
    intro x hx
    obtain ⟨n, d, e⟩ := hp x hx
    obtain ⟨s, flip⟩ := x
    simp only at e
    subst e
    cases flip <;> rfl
  have ends : endsWithin sides = false := by
    simp only [endsWithin, List.any_eq_false]
    intro x hx
    obtain ⟨n, d, e⟩ := hp x hx
    obtain ⟨s, flip⟩ := x
    simp only at e
    subst e
    cases flip <;> simp
  have saddle : saddleBy sides = false := by
    rw [saddleBy, List.any_eq_false]
    intro x hx
    obtain ⟨n, d, e⟩ := hp x hx
    obtain ⟨s, flip⟩ := x
    simp only at e
    subst e
    simp
  have axes : axesOf sides = [] := by
    rw [axesOf, List.filterMap_eq_nil_iff]
    intro x hx
    obtain ⟨n, d, e⟩ := hp x hx
    obtain ⟨s, flip⟩ := x
    simp only at e
    subst e
    rfl
  simpa [boundedBy, closed, ends, saddle, lines, axes] using h

end Solid

/-- A part with a box that holds it is bounded: the case of `Spec.boundedPoints` for a part with a box. -/
theorem Spec.boundedPoints_boxed (sides : List (Surf × Bool)) (b : Box) (h : (Solid.prim sides (some b)).Boxed) :
    Bornology.IsBounded (Solid.prim sides (some b)).points := by
  rw [Solid.points_eq_preimage_body]
  refine (isBounded_preimage_Icc ![(b.lo.1 : ℝ), b.lo.2.1, b.lo.2.2] ![(b.hi.1 : ℝ), b.hi.2.1, b.hi.2.2]).subset ?_
  intro p hp
  obtain ⟨⟨a0, b0⟩, ⟨a1, b1⟩, ⟨a2, b2⟩⟩ := h b rfl hp
  refine ⟨fun i => ?_, fun i => ?_⟩ <;> fin_cases i <;> assumption

/-- A part of half-spaces that passes the kernel's test of an end is bounded: the case of `Spec.boundedPoints` for a
part of planes. -/
theorem Spec.boundedPoints_planes (sides : List (Surf × Bool)) (hp : ∀ x ∈ sides, ∃ n d, x.1 = .plane n d)
    (hf : (Solid.prim sides none).Fit) (h : (Solid.prim sides none).bounded = true) :
    Bornology.IsBounded (Solid.prim sides none).points := by
  have hb : Solid.boundedBy sides = true := by simpa [Solid.bounded] using h
  have fits : ∀ r ∈ Solid.halvesOf sides, r.1.Fit ∧ r.2.Fit := by
    intro r hr
    simp only [Solid.halvesOf, List.mem_filterMap] at hr
    obtain ⟨⟨s, flip⟩, hs, e⟩ := hr
    cases s with
    | plane n d =>
      obtain ⟨fn, fd⟩ := hf _ hs
      simp only [Option.some.injEq] at e
      subst e
      cases flip
      · exact ⟨fn, fd⟩
      · exact ⟨⟨(Surd.neg_fit fn.1).1, (Surd.neg_fit fn.2.1).1, (Surd.neg_fit fn.2.2).1⟩, (Surd.neg_fit fd).1⟩
    | _ => simp at e
  obtain ⟨a, b, k⟩ := Solid.halvesBounded_spec fits (Solid.boundedBy_planes hp hb)
  refine (isBounded_preimage_Icc ![a.x, a.y, a.z] ![b.x, b.y, b.z]).subset ?_
  intro p hp'
  obtain ⟨⟨a0, b0⟩, ⟨a1, b1⟩, ⟨a2, b2⟩⟩ := k (coords p) fun r hr => (Solid.halvesOf_holds hf hp' r hr).2.2
  refine ⟨fun i => ?_, fun i => ?_⟩ <;> fin_cases i <;> assumption


namespace Solid

/-- Every part of the recipe `s` is bounded by planes alone. -/
def OfPlanes : Solid → Prop
  | .prim sides _ => ∀ x ∈ sides, ∃ n d, x.1 = .plane n d
  | .union a b | .inter a b | .diff a b => a.OfPlanes ∧ b.OfPlanes
  | .refused _ => True
  | .note _ s => s.OfPlanes

/-- Every point of a recipe is inside each side that `sides?` reads from it, or outside those marked `true`. -/
theorem points_subset_sides : ∀ {s : Solid} {l : List (Surf × Bool)}, s.sides? = some l →
    s.points ⊆ (Solid.prim l none).points
  | .prim sides _, l, h => by
    simp only [sides?, Option.some.injEq] at h
    subst h
    exact fun p hp => hp
  | .inter a b, l, h => by
    intro p hp
    simp only [points, mem_inter_iff] at hp
    simp only [sides?] at h
    split at h
    · rename_i x y ha hb
      simp only [Option.some.injEq] at h
      subst h
      intro s hs
      rcases List.mem_append.1 hs with hs | hs
      · exact points_subset_sides ha hp.1 s hs
      · exact points_subset_sides hb hp.2 s hs
    · rename_i x ha _
      simp only [Option.some.injEq] at h
      subst h
      exact points_subset_sides ha hp.1
    · exact points_subset_sides h hp.2
  | .diff a _, l, h => fun _ hp => points_subset_sides (s := a) h hp.1
  | .note _ s, l, h => points_subset_sides (s := s) h
  | .union .., _, h | .refused _, _, h => by simp [sides?] at h

/-- The sides that `sides?` reads from a recipe are sides of its parts: each is a plane where every part is bounded by
planes alone, and fit where the recipe is. -/
theorem sides?_mem : ∀ {s : Solid} {l : List (Surf × Bool)}, s.sides? = some l → ∀ x ∈ l,
    (s.OfPlanes → ∃ n d, x.1 = .plane n d) ∧ (s.Fit → x.1.Fit)
  | .prim sides _, l, h, x, hx => by
    simp only [sides?, Option.some.injEq] at h
    subst h
    exact ⟨fun hp => hp x hx, fun hf => hf x hx⟩
  | .inter a b, l, h, x, hx => by
    simp only [sides?] at h
    split at h
    · rename_i y z ha hb
      simp only [Option.some.injEq] at h
      subst h
      rcases List.mem_append.1 hx with hx | hx
      · exact ⟨fun hp => (sides?_mem ha x hx).1 hp.1, fun hf => (sides?_mem ha x hx).2 hf.1⟩
      · exact ⟨fun hp => (sides?_mem hb x hx).1 hp.2, fun hf => (sides?_mem hb x hx).2 hf.2⟩
    · rename_i y ha _
      simp only [Option.some.injEq] at h
      subst h
      exact ⟨fun hp => (sides?_mem ha x hx).1 hp.1, fun hf => (sides?_mem ha x hx).2 hf.1⟩
    · exact ⟨fun hp => (sides?_mem h x hx).1 hp.2, fun hf => (sides?_mem h x hx).2 hf.2⟩
  | .diff a _, l, h, x, hx =>
    ⟨fun hp => (sides?_mem (s := a) h x hx).1 hp.1, fun hf => (sides?_mem (s := a) h x hx).2 hf.1⟩
  | .note _ s, l, h, x, hx => sides?_mem (s := s) h x hx
  | .union .., _, h, _, _ | .refused _, _, h, _, _ => by simp [sides?] at h

end Solid

/-- A recipe whose parts are all bounded by planes alone, with its parts inside their boxes, that passes the kernel's
test of an end is bounded: the case of `Spec.boundedPoints` for recipes of planes. -/
theorem Spec.boundedPoints_ofPlanes : ∀ (s : Solid), s.OfPlanes → s.Fit → s.Boxed → s.bounded = true →
    Bornology.IsBounded s.points
  | .prim sides none, hp, hf, _, h => Spec.boundedPoints_planes sides hp hf h
  | .prim sides (some b), _, _, hb, _ => Spec.boundedPoints_boxed sides b hb
  | .union a b, hp, hf, hb, h => by
    simp only [Solid.bounded, Bool.and_eq_true] at h
    exact (Spec.boundedPoints_ofPlanes a hp.1 hf.1 hb.1 h.1).union
      (Spec.boundedPoints_ofPlanes b hp.2 hf.2 hb.2 h.2)
  | .inter a b, hp, hf, hb, h => by
    simp only [Solid.bounded, Bool.or_eq_true] at h
    rcases h with (h | h) | h
    · exact (Spec.boundedPoints_ofPlanes a hp.1 hf.1 hb.1 h).subset inter_subset_left
    · exact (Spec.boundedPoints_ofPlanes b hp.2 hf.2 hb.2 h).subset inter_subset_right
    · obtain ⟨l, hl, k⟩ := (Option.any_eq_true _ _).1 h
      have planes := fun x hx => (Solid.sides?_mem hl x hx).1 hp
      have fit : (Solid.prim l none).Fit := fun x hx => (Solid.sides?_mem hl x hx).2 hf
      have : (Solid.prim l none).bounded = true := by simpa [Solid.bounded] using k
      exact (Spec.boundedPoints_planes l planes fit this).subset (Solid.points_subset_sides hl)
  | .diff a _, hp, hf, hb, h =>
    (Spec.boundedPoints_ofPlanes a hp.1 hf.1 hb.1 (by simpa [Solid.bounded] using h)).subset Set.sdiff_subset
  | .refused _, _, _, _, _ => Bornology.isBounded_empty
  | .note _ s, hp, hf, hb, h =>
    Spec.boundedPoints_ofPlanes s hp hf hb (by simpa [Solid.bounded] using h)

end LeanKernel
