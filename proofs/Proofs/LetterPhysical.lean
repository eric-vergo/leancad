import Proofs.Lettering

/-!
# Distances at half depth in the placed part

An accepted frame carries the face plane to space without changing lengths.
For each character, the feature test controls distances from its vertices
to its nonincident edges. Between characters the cell margins keep the
whole filled regions apart, even when there are spaces in the string.

## Main statements

* `physical_spacing` bounds both kinds of distance in three dimensions.

Authors: Eric Vergo and GPT-6.3 Astra (OpenAI)
-/

namespace LeanKernel.Lettering

/-- The physical position a fraction `t` along a contour side at half depth. -/
noncomputable def alongSide (patch : Patch) (style : Style) (a b : ℚ × ℚ) (t : ℝ) : Space :=
  sample patch style ((a.1 : ℝ) + t * ((b.1 : ℝ) - a.1), (a.2 : ℝ) + t * ((b.2 : ℝ) - a.2))

/-- The requested minimum holds within every stamp at every tested feature.
Every point of the ink of an earlier character lies to the left of, and at
least the requested distance from, every point of the ink of a later one. -/
def PhysicalSpacing : Prop :=
  ∀ (host : Solid) (patch : Patch) (style : Style) (table : Table)
    (word : String) (result : Solid), mark host patch style table word = .ok result →
    ∃ ss, Printed patch style table word ss ∧
      (∀ s ∈ ss, ∀ l ∈ s.loops, ∀ e ∈ Solid.sides l,
        (style.least : ℝ) ≤ dist (sample patch style (e.2.1, e.2.2))
          (alongSide patch style e.1 e.2 0) ∧
        ∀ p ∈ s.loops.flatten, p ≠ e.1 → p ≠ e.2 → ∀ t ∈ Set.Icc (0 : ℝ) 1,
          (style.least : ℝ) ≤ dist (sample patch style (p.1, p.2))
            (alongSide patch style e.1 e.2 t)) ∧
      ss.Pairwise fun s r => ∀ p ∈ ink s, ∀ q ∈ ink r, p.1 + style.least ≤ q.1 ∧
        (style.least : ℝ) ≤ dist (sample patch style p) (sample patch style q)

private theorem unit_axis {f : FaceFrame} (hi : f.i.Fit) (checked : f.check = .ok ()) :
    ‖f.i.toSpace‖ = 1 := by
  have zero : (f.i.dot f.i - 1).isZero = true := by
    cases h : (f.i.dot f.i - 1).isZero with
    | true => rfl
    | false =>
      simp only [FaceFrame.check, h, Bool.false_and] at checked
      cases checked
  have one : (1 : Surd).Fit := Surd.fit_ofRat 1
  have one_val : (1 : Surd).val = 1 := (Surd.val_ofRat 1).trans (by simp)
  have e := (Surd.isZero_spec (Surd.sub_fit (fit_dot hi hi) one).1).mp zero
  rw [Surd.val_sub, one_val, real_dot hi hi, ← inner_toSpace_toSpace,
    real_inner_self_eq_norm_sq, sub_eq_zero] at e
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using e)

private def ChartMetric (p : Patch) (s : Style) : Prop :=
  ∀ a b : ℝ × ℝ, dist (sample p s a) (sample p s b) =
    Real.sqrt ((a.1 - b.1) ^ 2 + (a.2 - b.2) ^ 2)

private theorem dist_spots (a b : ℝ × ℝ) (z : ℝ) :
    dist (spot a.1 a.2 z) (spot b.1 b.2 z) =
      Real.sqrt ((a.1 - b.1) ^ 2 + (a.2 - b.2) ^ 2) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_three]
  simp [spot, Real.dist_eq, sq_abs]

private theorem frame_distance (o i j k : Space) (unit : ‖i‖ = 1)
    (frame : ‖i‖ ≠ 0 ∧ ‖j‖ = ‖i‖ ∧ ‖k‖ = ‖i‖ ∧ inner ℝ i j = 0 ∧
      inner ℝ j k = 0 ∧ inner ℝ i k = 0) (x y : Space) :
    dist (o + x 0 • i + x 1 • j + x 2 • k) (o + y 0 • i + y 1 • j + y 2 • k) = dist x y := by
  obtain ⟨hr, ej, ek, ij, jk, ik⟩ := frame
  obtain ⟨U, eq⟩ := exists_scaling hr ej ek ij jk ik o
  have d := dist_scaling U hr o x y
  rw [eq x, eq y, unit, abs_one, one_mul] at d
  exact d

private theorem chart_metric {p : Patch} (s : Style) {localTool placed : Solid}
    (hi : p.frame.i.Fit) (hj : p.frame.j.Fit) (hk : p.frame.k.Fit)
    (checked : p.frame.check = .ok ())
    (moved : localTool.placed p.frame.o p.frame.i p.frame.j p.frame.k = .ok placed) :
    ChartMetric p s := by
  intro a b
  have h := frame_distance p.frame.o.toSpace p.frame.i.toSpace p.frame.j.toSpace
    p.frame.k.toSpace (unit_axis hi checked) (frame_of_placed hi hj hk moved)
    (spot a.1 a.2 (level s)) (spot b.1 b.2 (level s))
  exact h.trans (dist_spots a b (level s))

private theorem measured {p : Patch} {s : Style} (metric : ChartMetric p s)
    (v a b : ℚ × ℚ) (t : ℝ) :
    dist (sample p s (v.1, v.2)) (alongSide p s a b t) = separation v a b t := by
  unfold alongSide separation
  rw [metric _ _]
  simp only [sub_add_eq_sub_sub]

private theorem at_least {p : Patch} {s : Style} (metric : ChartMetric p s)
    {a b : ℝ × ℝ} (gap : a.1 + s.least ≤ b.1) :
    (s.least : ℝ) ≤ dist (sample p s a) (sample p s b) := by
  rw [metric _ _]
  calc
    (s.least : ℝ) ≤ |a.1 - b.1| := by linarith [neg_le_abs (a.1 - b.1)]
    _ = Real.sqrt ((a.1 - b.1) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ _ := Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))

private def InBand (a b : ℝ) (p : Solid.P2) : Prop :=
  (p.1.Fit ∧ p.2.Fit) ∧ a ≤ p.1.val ∧ p.1.val ≤ b

private theorem kept_band (a b : ℝ) : Solid.Kept (InBand a b) := by
  refine ⟨fun _ p => p.1, ?_⟩
  intro x y t hx hy ht t0 t1
  refine ⟨kept_fit.seg x y t hx.1 hy.1 ht t0 t1, ?_⟩
  have f := (Surd.sub_fit hy.1.1 hx.1.1).1
  simp only [Surd.val_add, Surd.val_mul f.real ht.real, Surd.val_sub]
  constructor
  · linarith only [mul_nonneg t0 (sub_nonneg.mpr hy.2.1),
      mul_nonneg (sub_nonneg.mpr t1) (sub_nonneg.mpr hx.2.1)]
  · linarith only [mul_nonneg t0 (sub_nonneg.mpr hy.2.2),
      mul_nonneg (sub_nonneg.mpr t1) (sub_nonneg.mpr hx.2.2)]

private theorem band_encloses {a b : ℝ} {l : List Solid.P2} {lo hi : Surd}
    (vertices : ∀ v ∈ l, InBand a b v) (ok : (Solid.extrude l lo hi).no = none)
    {q : ℝ × ℝ} (inside : q ∈ enclosed l) : a ≤ q.1 ∧ q.1 ≤ b := by
  cases l with
  | nil => exact False.elim inside
  | cons p rest =>
    have fit := fun v m => (vertices v m).1
    obtain ⟨_, area, simple, cut, _, _⟩ := Solid.extrude_eq ok
    rw [enclosed, Planar.outline_parts fit area simple cut] at inside
    obtain ⟨part, mp, hit⟩ := Set.mem_iUnion₂.mp inside
    obtain ⟨fs, conv, _, turn, _⟩ :=
      Solid.parts_turn (fun v m => fit v (mem_of_mem_tidied (mem_of_mem_ccw m))) cut part mp
    have bound := convexParts_spec (kept_band a b)
      (fun v mv => vertices v (mem_of_mem_tidied (mem_of_mem_ccw mv))) part mp
    have left := part_below fs conv turn hit (α := -1) (β := 0) (M := -a)
      (fun v mv => by linarith [(bound.1 v mv).2.1])
    have right := part_below fs conv turn hit (α := 1) (β := 0) (M := b)
      (fun v mv => by linarith [(bound.1 v mv).2.2])
    exact ⟨by linarith, by linarith⟩

private def CheckedStamp (s : Style) (st : Stamp) : Prop :=
  Solid.outlines (convert st.loops) = .ok st.parts ∧
  ∀ o ∈ st.parts, (o.extrude (.ofRat (bottom s)) (.ofRat s.depth)).no = none

private theorem ink_bounds {p : Patch} {s : Style} {st : Stamp} {x : ℚ} {g : Glyph}
    (checked : CheckedStamp s st)
    (cell : ∀ v ∈ st.loops.flatten, fitsCell p s x g v)
    {q : ℝ × ℝ} (inside : q ∈ ink st) :
    (x : ℝ) + ((s.least : ℝ) - s.gap) / 2 ≤ q.1 ∧
    q.1 ≤ (right s x g : ℝ) - ((s.least : ℝ) - s.gap) / 2 := by
  obtain ⟨o, mo, rim, _⟩ := inside
  obtain ⟨ok, _⟩ := Planar.no_cuts
    (l := o.holes.map fun l => Solid.extrude l (.ofRat (bottom s)) (.ofRat s.depth))
    (a := Solid.extrude o.rim (.ofRat (bottom s)) (.ofRat s.depth)) (checked.2 o mo)
  refine band_encloses ?_ ok rim
  intro v mv
  obtain ⟨rims, _⟩ := Solid.fill_transitions _ _ checked.1
  have m := rims.mem_iff.mp (List.mem_map.mpr ⟨o, mo, rfl⟩ :
    o.rim ∈ st.parts.map Solid.Perforated.rim)
  obtain ⟨l, ml, eq⟩ := List.mem_map.mp m
  rw [← eq] at mv
  obtain ⟨src, ms, rfl⟩ := List.mem_map.mp (List.mem_filter.mp ml).1
  have mem := mem_of_mem_tidied (mem_of_mem_ccw mv)
  obtain ⟨loop, mloop, rfl⟩ := List.mem_map.mp ms
  obtain ⟨w, mw, rfl⟩ := List.mem_map.mp mem
  obtain ⟨_, _, _, _, _, _, _, _, left, rightGap⟩ :=
    cell w (List.mem_flatten.mpr ⟨loop, mloop, mw⟩)
  refine ⟨⟨Surd.fit_ofRat _, Surd.fit_ofRat _⟩, ?_⟩
  simp only [Surd.val_ofRat]
  have l : (s.least : ℝ) ≤ s.gap + 2 * ((w.1 : ℝ) - x) := by exact_mod_cast left
  have r : (s.least : ℝ) ≤ s.gap + 2 * ((right s x g : ℝ) - w.1) := by
    exact_mod_cast rightGap
  exact ⟨by linarith, by linarith⟩

private theorem separated {p : Patch} {s : Style} {table : Table}
    {x : ℚ} {cs : List Char} {ss : List Stamp}
    (size : 0 < s.size) (gap : 0 ≤ s.gap) (metric : ChartMetric p s)
    (order : Ordered p s table x cs ss) (checked : ∀ st ∈ ss, CheckedStamp s st) :
    (∀ st ∈ ss, ∀ q ∈ ink st, (x : ℝ) + ((s.least : ℝ) - s.gap) / 2 ≤ q.1) ∧
    ss.Pairwise fun st r => ∀ a ∈ ink st, ∀ b ∈ ink r, a.1 + s.least ≤ b.1 ∧
      (s.least : ℝ) ≤ dist (sample p s a) (sample p s b) := by
  induction cs generalizing ss x with
  | nil =>
    cases ss with
    | nil => simp
    | cons => exact False.elim order
  | cons c cs ih =>
    cases ss with
    | nil => exact False.elim order
    | cons st rest =>
      obtain ⟨g, _, adv, _, _, _, _, cell, _, tail⟩ := order
      obtain ⟨later, pairs⟩ := ih tail (fun r m => checked r (List.mem_cons_of_mem _ m))
      have first {q : ℝ × ℝ} (h : q ∈ ink st) := ink_bounds (checked st List.mem_cons_self) cell h
      have advance : (x : ℝ) ≤ ↑(right s x g + s.gap) := by
        have h : x ≤ right s x g + s.gap := by
          unfold right
          linarith [mul_pos size adv]
        exact_mod_cast h
      constructor
      · intro r m q hq
        rcases List.mem_cons.mp m with rfl | m
        · exact (first hq).1
        · linarith only [advance, later r m q hq]
      · refine List.pairwise_cons.mpr ⟨?_, pairs⟩
        intro r m a ha b hb
        have l := (first ha).2
        have u := later r m b hb
        rw [Rat.cast_add] at u
        have width : a.1 + s.least ≤ b.1 := by linarith only [l, u]
        exact ⟨width, at_least metric width⟩

/-- The same real minimum applies within each polygonal character and between
the full ink sets of every earlier and later stamp in the laid out word. -/
theorem physical_spacing : PhysicalSpacing := by
  intro host patch style table word result made
  obtain ⟨ss, placed, lay, frame, _, fi, fj, fk, _, _, _, _, _, ok, moved, _, _⟩ :=
    mark_ok host patch style table word result made
  obtain ⟨other, print, _⟩ := half_depth host patch style table word result made
  have same : ss = other := Except.ok.inj (lay.symm.trans print.1)
  subst other
  have metric := chart_metric (p := patch) style (fit_frame fi) (fit_frame fj) (fit_frame fk)
    frame moved
  refine ⟨ss, print, ?_, ?_⟩
  · intro st m l ml e me
    obtain ⟨length, clearance⟩ := ((print.2.2.2.1 st m).1.2 l ml).2 e me
    constructor
    · rw [measured metric]
      exact length
    · intro v mv va vb t ht
      rw [measured metric]
      exact clearance v mv va vb t ht
  · have sizes : 0 < style.size ∧ 0 < style.depth ∧ 0 < style.least ∧ 0 ≤ style.gap := by
      unfold layout at lay
      split at lay
      · cases lay
      split at lay
      · cases lay
      rename_i pos
      exact Decidable.byContradiction pos
    unfold tool at ok
    have no := Solid.no_unions ok
    refine (separated sizes.1 sizes.2.2.2 metric print.2.1 ?_).2
    intro st m
    refine ⟨(print.2.2.2.1 st m).2, ?_⟩
    intro o mo
    exact no _ (List.mem_flatMap.mpr ⟨st, m, List.mem_map.mpr ⟨o, mo, rfl⟩⟩)

end LeanKernel.Lettering
