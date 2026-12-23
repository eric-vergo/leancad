import Proofs.Rings

/-!
# The polygon of the chords, cut into convex parts

In this file we prove that the convex parts which the kernel makes of the polygon of the chords of an outline cover what
the polygon goes round, where the parts that enclose some area make up its area (`Solid.cutWhole`), but for a thin set.
The polygon can touch itself. So we do not use that it is simple, but that there is room beside each of its sides and
that its winding number is nowhere negative.

## Main statements

* `LeanKernel.Planar.winding_eq_zero_of_area`: a polygon of no area whose winding number is nowhere negative has the
  winding number zero.
* `LeanKernel.Planar.mem_parts_iff`: the convex parts cover what the polygon goes round.

## Tags

convex decomposition, winding number, signed area
-/

open Set Filter Topology MeasureTheory

namespace LeanKernel.Planar

open Spec

theorem thin_frontier {s : Set (ℝ × ℝ)} (h : IsClosed s) : Thin (frontier s) :=
  ⟨isClosed_frontier, interior_eq_empty_iff_dense_compl.1 (interior_frontier h)⟩

theorem thin_trace (l : List Solid.P2) : Thin (trace pt2 l) := by
  rw [trace_eq_ends]
  exact Thin.biUnion fun f _ => thin_segment f.1 f.2

/-- The winding number of an outline that is nowhere negative but for a thin set is nowhere negative off the outline. -/
theorem NoLess.nonneg {l : List Solid.P2} (h : NoLess l) {y : ℝ × ℝ} (hy : y ∉ trace pt2 l) : 0 ≤ winding pt2 l y := by
  obtain ⟨N, hN, k⟩ := h
  obtain ⟨z, e, hz⟩ := hN.exists_of_eventually (winding_eventuallyEq hy)
  exact e ▸ k z hz

/-! ### Outlines whose winding number is nowhere negative -/

section Area

variable {ι : Type} {pos : ι → ℝ × ℝ} {l : List ι} (h : ∀ y ∉ trace pos l, 0 ≤ winding pos l y)
include h

private theorem ae_nonneg (R : ℝ) : 0 ≤ᵐ[MeasureTheory.volume] windingFrom R pos l := by
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 (volume_trace (pos := pos) (l := l))] with y hy
  simp only [windingFrom, Pi.zero_apply]
  split_ifs
  · exact_mod_cast h y hy
  · exact le_rfl

omit h in
private theorem exists_left_line (x : ℝ × ℝ) (l : List ι) : ∃ R : ℝ, -R < x.1 ∧ ∀ p ∈ l, -R < (pos p).1 := by
  induction l with
  | nil => exact ⟨-x.1 + 1, by linarith, by simp⟩
  | cons a l ih =>
    obtain ⟨R, h1, h2⟩ := ih
    refine ⟨max R (-(pos a).1 + 1), by linarith [le_max_left R (-(pos a).1 + 1)], fun p mp => ?_⟩
    rcases List.mem_cons.1 mp with rfl | mp
    · linarith [le_max_right R (-(pos p).1 + 1)]
    · linarith [h2 p mp, le_max_left R (-(pos a).1 + 1)]

theorem area_nonneg : 0 ≤ loop (fun a b => area2 (pos a) (pos b)) l := by
  obtain ⟨R, -, hR⟩ := exists_left_line (pos := pos) 0 l
  have := integral_nonneg_of_ae (ae_nonneg h R)
  rw [(integral_winding hR).2] at this
  linarith

/-- An outline of no signed area whose winding number is nowhere negative has the winding number zero. -/
theorem winding_eq_zero_of_area (zero : loop (fun a b => area2 (pos a) (pos b)) l = 0) {x : ℝ × ℝ}
    (hx : x ∉ trace pos l) : winding pos l x = 0 := by
  by_contra w
  obtain ⟨R, R0, hR⟩ := exists_left_line (pos := pos) x l
  obtain ⟨h1, h2⟩ := integral_winding hR
  rw [zero, zero_div] at h2
  have all := (integral_eq_zero_iff_of_nonneg_ae (ae_nonneg h R) h1).1 h2
  have near : ∀ᶠ y in 𝓝 x, winding pos l y = winding pos l x ∧ -R < y.1 :=
    (winding_eventuallyEq hx).and ((isOpen_lt continuous_const continuous_fst).mem_nhds R0)
  refine (Measure.measure_pos_of_mem_nhds (MeasureTheory.volume : Measure (ℝ × ℝ)) near).ne' (measure_mono_null (fun y hy => ?_) all)
  change ¬ _ = _
  simp only [windingFrom, hy.1, hy.2, ite_eq_left, Pi.zero_apply]
  exact Int.cast_ne_zero.2 w

end Area

/-! ### The parts -/

/-- The parts with some area. -/
def solidParts (parts : List (List Solid.P2)) : List (List Solid.P2) := parts.filter fun p => (Solid.twiceArea p).sign > 0

theorem sum_filter {α M : Type} [AddCommGroup M] (f : α → M) (t : α → Bool) (l : List α) :
    (l.map f).sum = ((l.filter t).map f).sum + ((l.filter fun a => !t a).map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih => cases e : t a <;> simp [e, ih] <;> abel

/-- The signed areas of parts that are cut whole add up to that of the outline. -/
theorem area_of_cutWhole {u : List Solid.P2} {parts : List (List Solid.P2)} (fu : ∀ q ∈ u, FitP q)
    (fit : ∀ part ∈ parts, ∀ q ∈ part, FitP q) (cut : Solid.cutWhole u parts = true) :
    loop (fun a b => area2 (pt2 a) (pt2 b)) u = (parts.map (loop fun a b => area2 (pt2 a) (pt2 b))).sum := by
  have fold : ∀ (L : List (List Solid.P2)) (acc : Surd), acc.Fit → (∀ part ∈ L, ∀ q ∈ part, FitP q) →
      (L.foldl (fun acc p => acc + Solid.twiceArea p) acc).Fit ∧
        (L.foldl (fun acc p => acc + Solid.twiceArea p) acc).val =
          acc.val + (L.map (loop fun a b => area2 (pt2 a) (pt2 b))).sum := by
    intro L
    induction L with
    | nil => intro acc h _; exact ⟨h, by simp⟩
    | cons q L ih =>
      intro acc h hL
      have fq := hL q (List.mem_cons_self ..)
      obtain ⟨f, v⟩ := ih _ (Surd.add_fit h (twiceArea_spec fq).1).1 fun part m => hL part (List.mem_cons_of_mem _ m)
      refine ⟨f, ?_⟩
      rw [List.foldl_cons, v, Surd.val_add, twiceArea_val fq, List.map_cons, List.sum_cons, add_assoc]
  obtain ⟨f, v⟩ := fold parts 0 (Surd.fit_ofRat 0) fit
  unfold Solid.cutWhole at cut
  rw [Bool.and_eq_true] at cut
  have := (Surd.beq_spec f (twiceArea_spec fu).1).1 cut.2
  rw [← twiceArea_val fu, ← this, v, Surd.val_nil, zero_add]

/-- What the kernel leaves over of an outline beside whose sides there is room, when it cuts it into convex parts. -/
theorem convexParts_left {fuel : ℕ} {l : List Solid.P2} (fit : ∀ p ∈ l, FitP p) (nd : (l.map pt2).Nodup) (hl : Roomy l)
    (less : NoLess l) : ∃ r : List Solid.P2, (∀ p ∈ r, FitP p) ∧ NoLess r ∧
      ∀ {M : Type} [AddCommGroup M] {F : ℝ × ℝ → ℝ × ℝ → M}, Steps F →
        loop (fun a b => F (pt2 a) (pt2 b)) l =
          ((Solid.convexParts fuel l).map (loop fun a b => F (pt2 a) (pt2 b))).sum +
            loop (fun a b => F (pt2 a) (pt2 b)) r := by
  unfold Solid.convexParts
  cases e : Solid.slicedParts [] (2 * fuel) l with
  | none => exact earParts_left fuel fit (.inr ⟨nd, hl, less⟩)
  | some parts =>
    exact ⟨[], by simp, noLess_short (by simp), fun h => by
      rw [loop_slicedParts h _ fit e, Option.getD_some, loop_nil, add_zero]⟩

/-- What a convex part that has some area is made of. -/
theorem solidParts_spec {fuel : ℕ} {u : List Solid.P2} (fit : ∀ p ∈ u, FitP p) :
    ∀ part ∈ solidParts (Solid.convexParts fuel u), (∀ p ∈ part, FitP p) ∧ Solid.Turns part ∧
      (∀ s ∈ Solid.sides part, ∀ c ∈ part, 0 ≤ cross2 (pt2 s.1) (pt2 s.2) (pt2 c)) ∧
      (∃ a ∈ part, ∃ b ∈ part, ∃ c ∈ part, Solid.left a b c ≠ 0) ∧
      ∃ a ∈ part, ∃ b ∈ part, ∃ c ∈ part, cross2 (pt2 a) (pt2 b) (pt2 c) ≠ 0 := by
  intro part mp
  obtain ⟨mp, pos⟩ := List.mem_filter.1 mp
  obtain ⟨f, conv⟩ := convexParts_spec kept_fit fit part mp
  have t := exists_left_ne_zero_of_twiceArea f (of_decide_eq_true pos).ne'
  refine ⟨f, conv, fun s ms c mc => cross2_nonneg_of_turns f conv ms mc, t, ?_⟩
  obtain ⟨a, ma, b, mb, c, mc, ne⟩ := t
  exact ⟨a, ma, b, mb, c, mc, cross2_ne_zero_of_left (f a ma) (f b mb) (f c mc) ne⟩

theorem list_sum_eq_zero {L : List ℝ} (h : ∀ x ∈ L, 0 ≤ x) (s : L.sum ≤ 0) : ∀ x ∈ L, x = 0 := fun x m =>
  le_antisymm ((List.single_le_sum h x m).trans s) (h x m)

/-- The parts that the kernel makes of an outline beside whose sides there is room, and whose winding number is nowhere
negative, cover what the outline goes round, but for a thin set, where they make up its area. -/
theorem mem_parts_iff {fuel : ℕ} {u : List Solid.P2} (fit : ∀ p ∈ u, FitP p) (nd : (u.map pt2).Nodup) (hu : Roomy u)
    (less : NoLess u) (cut : Solid.cutWhole u (solidParts (Solid.convexParts fuel u)) = true) :
    ∃ N : Set (ℝ × ℝ), Thin N ∧ ∀ z ∉ N,
      (winding pt2 u z ≠ 0 ↔ ∃ part ∈ solidParts (Solid.convexParts fuel u), z ∈ leftOf pt2 part) := by
  obtain ⟨r, fr, hr, add⟩ := convexParts_left (fuel := fuel) fit nd hu less
  have spec := convexParts_spec kept_fit (fuel := fuel) (hubs := []) fit
  have good := solidParts_spec (fuel := fuel) fit
  revert cut add spec good
  generalize Solid.convexParts fuel u = parts
  intro cut add spec good
  have conv : ∀ part ∈ parts, ∀ y, 0 ≤ winding pt2 part y := fun part mp y =>
    winding_nonneg fun s ms c mc => cross2_nonneg_of_turns (spec part mp).1 (spec part mp).2 ms mc
  -- The parts of no area, and what is left over, have no area together.
  have total := area_of_cutWhole fit (fun part mp => (good part mp).1) cut
  have e := add steps_area2
  rw [total, sum_filter _ (fun p => decide ((Solid.twiceArea p).sign > 0)) parts] at e
  have a1 : ∀ x ∈ (parts.filter fun p => !decide ((Solid.twiceArea p).sign > 0)).map
      (loop fun a b => area2 (pt2 a) (pt2 b)), 0 ≤ x := fun x mx => by
    obtain ⟨part, mp, rfl⟩ := List.mem_map.1 mx
    exact area_nonneg fun y _ => conv part (List.mem_filter.1 mp).1 y
  have a2 := area_nonneg (pos := pt2) (l := r) fun y hy => hr.nonneg hy
  have a3 := List.sum_nonneg a1
  have e' : (List.map (loop fun a b => area2 (pt2 a) (pt2 b)) (solidParts parts)).sum =
    (List.map (loop fun a b => area2 (pt2 a) (pt2 b)) (parts.filter fun p => decide ((Solid.twiceArea p).sign > 0))).sum :=
    rfl
  rw [e'] at e
  have r0 : loop (fun a b => area2 (pt2 a) (pt2 b)) r = 0 := by linarith
  have d0 := list_sum_eq_zero a1 (by linarith)
  refine ⟨trace pt2 r ∪ ((⋃ part ∈ parts, trace pt2 part) ∪ ⋃ part ∈ parts, frontier (leftOf pt2 part)),
    (thin_trace r).union ((Thin.biUnion fun part _ => thin_trace part).union
      (Thin.biUnion fun part _ => thin_frontier isClosed_leftOf)), fun z hz => ?_⟩
  simp only [mem_union, mem_iUnion, not_or, not_exists] at hz
  obtain ⟨z1, z2, z3⟩ := hz
  have w : winding pt2 u z = ((solidParts parts).map fun part => winding pt2 part z).sum := by
    have k := add (steps_crossing z)
    rw [sum_filter _ (fun p => decide ((Solid.twiceArea p).sign > 0)) parts] at k
    have w1 : loop (fun a b => crossing z (pt2 a) (pt2 b)) r = 0 :=
      winding_eq_zero_of_area (pos := pt2) (fun y hy => hr.nonneg hy) r0 z1
    have w2 : ((parts.filter fun p => !decide ((Solid.twiceArea p).sign > 0)).map
        (loop fun a b => crossing z (pt2 a) (pt2 b))).sum = 0 := List.sum_eq_zero fun x mx => by
      obtain ⟨part, mp, rfl⟩ := List.mem_map.1 mx
      have mp' := (List.mem_filter.1 mp).1
      exact winding_eq_zero_of_area (pos := pt2) (fun y _ => conv part mp' y) (d0 _ (List.mem_map_of_mem mp))
        (z2 part mp')
    rw [w1, w2, add_zero, add_zero] at k
    exact k
  rw [w]
  have nn : ∀ x ∈ (solidParts parts).map fun part => winding pt2 part z, 0 ≤ x := fun x mx => by
    obtain ⟨part, mp, rfl⟩ := List.mem_map.1 mx
    exact conv part (List.mem_filter.1 mp).1 z
  constructor
  · intro ne
    by_contra out
    push Not at out
    refine ne (List.sum_eq_zero fun x mx => ?_)
    obtain ⟨part, mp, rfl⟩ := List.mem_map.1 mx
    exact winding_eq_zero_of_notMem (good part mp).2.2.1 (out part mp)
  · rintro ⟨part, mp, hz⟩
    have hi : z ∈ interior (leftOf pt2 part) := by
      by_contra n
      exact z3 part (List.mem_filter.1 mp).1 ⟨subset_closure hz, n⟩
    have p := winding_pos (good part mp).2.2.1 (good part mp).2.2.2.2 hi
    have := List.single_le_sum nn _ (List.mem_map_of_mem (f := fun part => winding pt2 part z) mp)
    omega

/-! ### The polygon of the chords of an outline -/

section Chords

variable {ps : List Arch} {l : List Solid.P2} (e : ends l = ps.map fun p => (p.a, p.b))
include e

theorem winding_eq_chords (z : ℝ × ℝ) : winding pt2 l z = chords ps z := by
  rw [winding_eq_turns, e, ← turns_flat]; rfl

theorem trace_eq_flat : trace pt2 l = curves (flat ps) := by
  rw [trace_eq_ends, e]
  ext z
  simp only [curves, flat, mem_iUnion, List.mem_map, exists_prop]
  constructor
  · rintro ⟨f, ⟨p, mp, rfl⟩, hz⟩; exact ⟨_, ⟨_, ⟨p, mp, rfl⟩, rfl⟩, hz⟩
  · rintro ⟨_, ⟨_, ⟨p, mp, rfl⟩, rfl⟩, hz⟩; exact ⟨_, ⟨p, mp, rfl⟩, hz⟩

omit e in
theorem ends_reverse {l : List Solid.P2} {f : (ℝ × ℝ) × (ℝ × ℝ)} (h : f ∈ ends l.reverse) : f.swap ∈ ends l := by
  obtain ⟨s, ms, rfl⟩ := List.mem_map.1 h
  exact List.mem_map.2 ⟨s.swap, swap_mem_sides_reverse ms, rfl⟩

/-- Where the caps of an outline are clear of the chords of the other sides, and the kernel cuts the polygon of the
chords whole, the outline turns as the area of that polygon says, and the parts cover what the polygon goes round, but
for a thin set. -/
theorem Ring.parts {fuel : ℕ} (h : Ring ps) (ne : ∀ p ∈ ps, p.a ≠ p.b)
    (clear : ∀ p q, Others ps p q → p.Capped → p.Clears q.a q.b) {τ : ℤ} (hτ : τ = 1 ∨ τ = -1)
    (val : ∀ z ∉ web ps, turns ps z = 0 ∨ turns ps z = τ) (fit : ∀ p ∈ l, FitP p) (nd : (l.map pt2).Nodup)
    (area : (Solid.twiceArea l).val ≠ 0)
    (cut : Solid.cutWhole (Solid.ccw l) (solidParts (Solid.convexParts fuel (Solid.ccw l))) = true) :
    (0 < (Solid.twiceArea l).val ↔ τ = 1) ∧ ∃ N : Set (ℝ × ℝ), Thin N ∧ ∀ z ∉ N,
      (chords ps z ≠ 0 ↔ ∃ part ∈ solidParts (Solid.convexParts fuel (Solid.ccw l)), z ∈ leftOf pt2 part) := by
  have thin := thin_web h.good
  have cv : ∀ z ∉ web ps, winding pt2 l z = 0 ∨ winding pt2 l z = τ := fun z hz => by
    rw [winding_eq_chords e]; exact h.chords_val ne clear hτ val hz
  have room : Roomy l := fun f mf => by
    rw [e] at mf
    obtain ⟨p, mp, rfl⟩ := List.mem_map.1 mf
    rw [trace_eq_flat e]
    exact h.room ne clear mp
  have rev : ∀ z, winding pt2 l.reverse z = -winding pt2 l z := fun z => loop_reverse (steps_crossing z) l
  have ar := loop_reverse steps_area2 l
  rw [twiceArea_val fit] at area ⊢
  have sg : (Solid.twiceArea l).sign < 0 ↔ loop (fun a b => area2 (pt2 a) (pt2 b)) l < 0 := by
    rw [← twiceArea_val fit]; exact sign_lt (twiceArea_spec fit).1
  -- The polygon, made to go round counter-clockwise.
  have key : (0 < loop (fun a b => area2 (pt2 a) (pt2 b)) l ↔ τ = 1) ∧ NoLess (Solid.ccw l) := by
    rcases hτ with rfl | rfl
    · have less : NoLess l := ⟨_, thin, fun z hz => by rcases cv z hz with k | k <;> rw [k]; norm_num⟩
      have a0 := area_nonneg (pos := pt2) (l := l) fun y hy => less.nonneg hy
      refine ⟨iff_of_true (lt_of_le_of_ne a0 area.symm) rfl, ?_⟩
      rwa [Solid.ccw, ite_eq_right fun k => (sg.1 k).not_ge a0]
    · have less : NoLess l.reverse := ⟨_, thin, fun z hz => by rw [rev]; rcases cv z hz with k | k <;> rw [k] <;> norm_num⟩
      have a0 := area_nonneg (pos := pt2) (l := l.reverse) fun y hy => less.nonneg hy
      rw [ar] at a0
      have a1 := lt_of_le_of_ne (neg_nonneg.1 a0) area
      refine ⟨iff_of_false a1.not_gt (by norm_num), ?_⟩
      rwa [Solid.ccw, ite_eq_left (sg.2 a1)]
  refine ⟨key.1, ?_⟩
  have either : Solid.ccw l = l.reverse ∨ Solid.ccw l = l := by unfold Solid.ccw; split_ifs <;> simp
  have nd' : ((Solid.ccw l).map pt2).Nodup := by
    rcases either with k | k <;> rw [k]
    · rw [List.map_reverse, List.nodup_reverse]; exact nd
    · exact nd
  have room' : Roomy (Solid.ccw l) := by
    rcases either with k | k <;> rw [k]
    · intro f mf
      rw [trace_reverse]
      exact (room _ (ends_reverse mf)).symm
    · exact room
  obtain ⟨N, hN, k⟩ := mem_parts_iff (fuel := fuel) (fun p m => fit p (mem_of_mem_ccw m)) nd' room' key.2 cut
  refine ⟨N, hN, fun z hz => ?_⟩
  rw [← k z hz, ← winding_eq_chords e]
  rcases either with k | k <;> rw [k]
  rw [rev, neg_ne_zero]

end Chords

end LeanKernel.Planar
