import Proofs.Sandwich

/-!
# The points of a box where a function is not positive

Let `f` be a real function on space, and `F` a function that encloses it: from intervals for the
three coordinates, `F` computes an interval that holds the value of `f` at every point there. We cut
a box into `n ^ 3` cells and ask `F` for the values on each of them. The cells on which `f` is
surely not positive make up an inner solid for the set of points of the box with `f p ≤ 0`, and the
cells on which `f` is not surely positive make up an outer one.

The function `F` is an argument, with the specification `Encloses F f`. Any `f` with an enclosure
fits: a polynomial, for which the kernel's interval arithmetic gives one, or one with `sin` or
`exp`, for which the user gives it.

The method is general and coarse. The gap between the two solids is at least the volume of the cells
that the surface `f p = 0` passes through, about the area of the surface times the side of a cell,
so halving the gap takes about eight times as many cells. Each solid is a union of as many blocks as
it has cells, which is more than the kernel can report on for all but the fewest cells. The volumes
need no report: they are the numbers of cells times the volume of a cell (`Spec.coverCount`).

## Main definitions

* `LeanKernel.Box.points`: the points of a box.
* `LeanKernel.Box.Strict`: a box with a length along each axis.
* `LeanKernel.Encloses`: an interval function encloses a real function.
* `LeanKernel.Tight`: the enclosures become as narrow as asked on small enough parts of a box.
* `LeanKernel.FineOn`: an enclosure with both properties, of a function that is bounded on the box.
* `LeanKernel.levelSet`: the points of a box where a function is not positive.
* `LeanKernel.Box.cells`: the cells of a box.
* `LeanKernel.innerCells`, `LeanKernel.outerCells`: the cells of the two solids.
* `LeanKernel.innerCover`, `LeanKernel.outerCover`: the two recipes.

## Main statements

Each is a `Prop`, proved by the theorem of the same name with `_holds`.

* `LeanKernel.Spec.coverSandwiches`: the level set lies between the two solids.
* `LeanKernel.Spec.coverCount`: the volume of the level set lies between two rational numbers,
  counted from the cells.
* `LeanKernel.Spec.coverGap`: with a tight enclosure, and where the surface `f p = 0` has no volume,
  the gap is below any `ε > 0` for some number of cells.

An example is `LeanKernel.quarticOctant`, the points with coordinates from 0 to 1 and
`x⁴ + y⁴ + z⁴ ≤ 1`, whose volume `LeanKernel.volume_quarticOctant` puts between two numbers.

## Tags

interval arithmetic, level set, inner approximation, outer approximation, volume, box
-/

open MeasureTheory Set

namespace LeanKernel

/-- The points of a box, its faces included. -/
def Box.points (b : Box) : Set Space := {x | b.ivs.Rel Iv.Holds (coords x)}

/-- A box has a length along each axis. -/
def Box.Strict (b : Box) : Prop := b.lo.1 < b.hi.1 ∧ b.lo.2.1 < b.hi.2.1 ∧ b.lo.2.2 < b.hi.2.2

instance (b : Box) : Decidable b.Strict := inferInstanceAs (Decidable (_ ∧ _))

/-- From intervals that hold the coordinates of a point, `F` computes one that holds the value of
`f` there. -/
def Encloses (F : V3 Iv → Iv) (f : Space → ℝ) : Prop :=
  ∀ (v : V3 Iv) (x : Space), v.Rel Iv.Holds (coords x) → (F v).Holds (f x)

/-- For each `δ > 0` there is `η > 0` such that on every box in `b` with sides at most `η` the
enclosure `F` is at most `δ` wide. -/
def Tight (F : V3 Iv → Iv) (b : Box) : Prop := ∀ δ : ℚ, 0 < δ → ∃ η : ℚ, 0 < η ∧
  ∀ c : Box, c.Right → c.points ⊆ b.points → c.hi.1 - c.lo.1 ≤ η → c.hi.2.1 - c.lo.2.1 ≤ η →
    c.hi.2.2 - c.lo.2.2 ≤ η → (F c.ivs).hi - (F c.ivs).lo ≤ δ

/-- An enclosure `F` of `f` that is tight on the box `b`, where `f` is bounded there. Coordinates
and constants have one, and sums, differences and products of functions that have one do too
(`FineOn.add`, `FineOn.sub`, `FineOn.mul`), so every polynomial with rational coefficients has one. -/
structure FineOn (b : Box) (F : V3 Iv → Iv) (f : Space → ℝ) : Prop where
  /-- The enclosure holds the values of the function. -/
  encloses : Encloses F f
  /-- The enclosure is narrow on small boxes. -/
  tight : Tight F b
  /-- The function is bounded on the box. -/
  bounded : ∃ M : ℚ, ∀ x ∈ b.points, |f x| ≤ M

/-- The points of the box `b` where `f` is not positive. -/
def levelSet (b : Box) (f : Space → ℝ) : Set Space := {x ∈ b.points | f x ≤ 0}

/-- One of `n` equal parts of the way from `lo` to `hi`: the end of the part before the `k`-th. -/
def tick (lo hi : ℚ) (n k : ℕ) : ℚ := lo + k * ((hi - lo) / n)

/-- The cell of the box `b`, cut into `n` parts along each axis, at the given place. -/
def Box.cell (b : Box) (n : ℕ) (k : ℕ × ℕ × ℕ) : Box :=
  ⟨(tick b.lo.1 b.hi.1 n k.1, tick b.lo.2.1 b.hi.2.1 n k.2.1, tick b.lo.2.2 b.hi.2.2 n k.2.2),
    (tick b.lo.1 b.hi.1 n (k.1 + 1), tick b.lo.2.1 b.hi.2.1 n (k.2.1 + 1),
      tick b.lo.2.2 b.hi.2.2 n (k.2.2 + 1))⟩

/-- The places of the `n ^ 3` cells of a box. -/
def cellPlaces (n : ℕ) : List (ℕ × ℕ × ℕ) := List.range n ×ˢ List.range n ×ˢ List.range n

/-- The places of the cells on which the enclosure shows that the function is not positive. -/
def innerCells (F : V3 Iv → Iv) (b : Box) (n : ℕ) : List (ℕ × ℕ × ℕ) :=
  (cellPlaces n).filter fun k => (F (b.cell n k).ivs).hi ≤ 0

/-- The places of the cells on which the enclosure does not show that the function is positive. -/
def outerCells (F : V3 Iv → Iv) (b : Box) (n : ℕ) : List (ℕ × ℕ × ℕ) :=
  (cellPlaces n).filter fun k => (F (b.cell n k).ivs).lo ≤ 0

/-- The recipe of a box. -/
def Box.block (b : Box) : Solid := .block (vec (.ofRat b.lo.1) (.ofRat b.lo.2.1) (.ofRat b.lo.2.2))
  (vec (.ofRat b.hi.1) (.ofRat b.hi.2.1) (.ofRat b.hi.2.2))

/-- The recipe of the union of the cells of a box at the given places. With no place it is
`Solid.unions []`, which has no point and which the kernel accepts. -/
def Box.cover (b : Box) (n : ℕ) (l : List (ℕ × ℕ × ℕ)) : Solid :=
  .unions (l.map fun k => (b.cell n k).block)

/-- The recipe of the inner solid: the cells on which the function is surely not positive. -/
def innerCover (F : V3 Iv → Iv) (b : Box) (n : ℕ) : Solid := b.cover n (innerCells F b n)

/-- The recipe of the outer solid: the cells on which the function is not surely positive. -/
def outerCover (F : V3 Iv → Iv) (b : Box) (n : ℕ) : Solid := b.cover n (outerCells F b n)

namespace Spec

/-- The points of a box where a function with an enclosure is not positive lie between the solids of
the two covers. A box cut into no parts has no cells, and a box with no length along an axis has
cells that the kernel refuses, so the two are excluded. -/
def coverSandwiches : Prop := ∀ (F : V3 Iv → Iv) (f : Space → ℝ) (b : Box) (n : ℕ),
  Encloses F f → b.Strict → 0 < n →
    (innerCover F b n).Sandwiches (outerCover F b n) (levelSet b f)

/-- The volume of the points of a box where a function with an enclosure is not positive lies
between the volume of the inner cells and that of the outer cells. The two numbers are computed from
the cells, without a report of the kernel. -/
def coverCount : Prop := ∀ (F : V3 Iv → Iv) (f : Space → ℝ) (b : Box) (n : ℕ),
  Encloses F f → b.Strict → 0 < n →
    MeasureTheory.volume.real (levelSet b f) ∈
      Icc (((innerCells F b n).length * (b.volume / n ^ 3) : ℚ) : ℝ)
        ((outerCells F b n).length * (b.volume / n ^ 3) : ℚ)

/-- With a tight enclosure, and where the points of the box with `f p = 0` have no volume, enough
cells bring the volume of the outer cells below that of the inner ones and `ε`. Where the points
with `f p = 0` have a volume, as with `f = 0` on a part of the box, an enclosure need never decide
them. -/
def coverGap : Prop := ∀ (F : V3 Iv → Iv) (f : Space → ℝ) (b : Box),
  Encloses F f → Tight F b → b.Strict → MeasureTheory.volume {x ∈ b.points | f x = 0} = 0 →
    ∀ ε : ℚ, 0 < ε → ∃ n, 0 < n ∧
      (((outerCells F b n).length : ℚ) - (innerCells F b n).length) * (b.volume / n ^ 3) < ε

end Spec

/-! ### Unions of recipes -/

/-- The union of no recipes represents the empty set. The kernel accepts it, unlike a refused
recipe. -/
theorem Solid.unions_nil_represents : (Solid.unions []).Represents ∅ := by
  have o : (1 : Surd).val = 1 := Surd.val_one
  have p : (Solid.unions []).points = ∅ := by
    refine eq_empty_of_forall_notMem fun x hx => ?_
    simp only [Solid.unions, Solid.points, Surf.points, List.forall_mem_cons, Bool.false_eq_true,
      ↓reduceIte, mem_ofPred_eq, Spec.sideAt_plane_nonpos, vec, V3.of, V3.dot, Arith.of, o,
      Surd.val_neg, show (0 : Surd).val = 0 from Surd.val_nil] at hx
    linarith [hx.1, hx.2.1]
  have f : (Solid.unions []).Fit := by
    simp only [Solid.unions, Solid.Fit, List.forall_mem_cons, Surf.Fit, V3.Fit, vec]
    exact ⟨⟨⟨Surd.fit_ofRat 0, Surd.fit_ofRat 0, Surd.fit_ofRat 1⟩, Surd.fit_ofRat 0⟩,
      ⟨⟨Surd.fit_ofRat 0, Surd.fit_ofRat 0, (Surd.neg_fit (Surd.fit_ofRat 1)).1⟩,
        (Surd.neg_fit (Surd.fit_ofRat 1)).1⟩, fun _ h => nomatch h⟩
  have r : (Solid.unions []).Proper := by
    have n : (-1 : Surd).val ≠ 0 := by
      rw [Surd.val_neg, o]
      norm_num
    simp only [Solid.unions, Solid.Proper, Solid.surfsOf, List.map_cons, List.map_nil,
      List.forall_mem_cons, Surf.Proper]
    exact ⟨fun e => (o.trans_ne one_ne_zero) (congrArg (· 2) e), fun e => n (congrArg (· 2) e),
      fun _ h => nomatch h⟩
  refine ⟨f, r, (fun _ h => nomatch h), Solid.no_prim f r, by decide +kernel, ?_⟩
  rw [Solid.regular, p, interior_empty, closure_empty]

/-- The union of the recipes of finitely many sets represents the union of the sets. -/
theorem Solid.unions_represents {α : Type*} {g : α → Solid} {A : α → Set Space} :
    ∀ {l : List α}, (∀ k ∈ l, (g k).Represents (A k)) →
      (Solid.unions (l.map g)).Represents (⋃ k ∈ l, A k)
  | [], _ => by simpa using Solid.unions_nil_represents
  | [a], h => by simpa [Solid.unions] using h
  | a :: b :: l, h => by
    have u := Spec.unionRepresents_holds _ _ _ _ (h a (List.mem_cons_self ..))
      (Solid.unions_represents (l := b :: l) fun k m => h k (List.mem_cons_of_mem _ m))
    have e : ⋃ k ∈ a :: b :: l, A k = A a ∪ ⋃ k ∈ b :: l, A k := by
      ext x
      simp only [mem_iUnion, mem_union, exists_prop, List.mem_cons (a := _) (b := a),
        or_and_right, exists_or, exists_eq_left]
    rw [e]
    exact u

/-! ### Boxes and their cells -/

namespace Box

variable {b : Box} {n : ℕ}

theorem mem_points {x : Space} : x ∈ b.points ↔ ((b.lo.1 : ℝ) ≤ x 0 ∧ x 0 ≤ b.hi.1) ∧
    ((b.lo.2.1 : ℝ) ≤ x 1 ∧ x 1 ≤ b.hi.2.1) ∧ ((b.lo.2.2 : ℝ) ≤ x 2 ∧ x 2 ≤ b.hi.2.2) := Iff.rfl

theorem Strict.right (h : b.Strict) : b.Right := ⟨h.1.le, h.2.1.le, h.2.2.le⟩

/-- The points of a box are those of the kernel's box in coordinates. -/
theorem points_eq_preimage (b : Box) : b.points =
    (WithLp.ofLp : Space → R3) ⁻¹' {p | b.ivs.Rel Iv.Holds (V3.at_ p)} := rfl

/-- The recipe of a box with a length along each axis represents its points. -/
theorem block_represents (h : b.Strict) : b.block.Represents b.points := by
  have f := Surd.fit_ofRat
  have r := Spec.boxRepresents_holds (vec (.ofRat b.lo.1) (.ofRat b.lo.2.1) (.ofRat b.lo.2.2))
    (vec (.ofRat b.hi.1) (.ofRat b.hi.2.1) (.ofRat b.hi.2.2)) ⟨f _, f _, f _⟩ ⟨f _, f _, f _⟩ (by
      intro i
      fin_cases i
      · simpa [V3.toSpace, vec, Surd.val_ofRat] using h.1
      · simpa [V3.toSpace, vec, Surd.val_ofRat] using h.2.1
      · simpa [V3.toSpace, vec, Surd.val_ofRat] using h.2.2)
  have e : b.points = WithLp.ofLp ⁻¹' Icc
      (V3.toSpace (vec (.ofRat b.lo.1) (.ofRat b.lo.2.1) (.ofRat b.lo.2.2))).ofLp
      (V3.toSpace (vec (.ofRat b.hi.1) (.ofRat b.hi.2.1) (.ofRat b.hi.2.2))).ofLp := ?_
  · rw [e]
    exact r
  ext x
  simp only [mem_points, V3.toSpace, vec, Surd.val_ofRat, mem_preimage, mem_Icc, Pi.le_def,
    Fin.forall_fin_succ, Fin.forall_fin_zero, Matrix.cons_val_zero, Matrix.cons_val_succ,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two, and_true]
  tauto

theorem isCompact_points (b : Box) : IsCompact b.points := by
  have e : b.points = (WithLp.ofLp : Space → R3) ⁻¹'
      Icc ![(b.lo.1 : ℝ), b.lo.2.1, b.lo.2.2] ![(b.hi.1 : ℝ), b.hi.2.1, b.hi.2.2] := by
    ext x
    simp only [mem_points, mem_preimage, mem_Icc, Pi.le_def, Fin.forall_fin_succ,
      Fin.forall_fin_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, Fin.succ_zero_eq_one,
      Fin.succ_one_eq_two, and_true]
    tauto
  rw [e]
  exact (PiLp.homeomorph 2 fun _ : Fin 3 => ℝ).isCompact_preimage.2 isCompact_Icc

/-- The volume of the points of a box. -/
theorem volume_points (h : b.Right) : MeasureTheory.volume b.points = ENNReal.ofReal b.volume := by
  have m : MeasurableSet {p : R3 | b.ivs.Rel Iv.Holds (V3.at_ p)} := by
    have := b.isCompact_points.measurableSet.preimage (WithLp.measurable_toLp 2 R3)
    exact this
  rw [points_eq_preimage,
    (PiLp.volume_preserving_ofLp (ι := Fin 3)).measure_preimage m.nullMeasurableSet,
    measure_congr b.shut, volume_spec h]

end Box

theorem tick_succ (lo hi : ℚ) (n k : ℕ) :
    tick lo hi n (k + 1) = tick lo hi n k + (hi - lo) / n := by
  unfold tick
  push_cast
  ring

theorem tick_mono {lo hi : ℚ} (h : lo ≤ hi) (n : ℕ) : Monotone (tick lo hi n) := fun a b l => by
  have : (a : ℚ) ≤ b := by exact_mod_cast l
  have : 0 ≤ (hi - lo) / n := div_nonneg (sub_nonneg.2 h) n.cast_nonneg
  unfold tick
  gcongr

theorem tick_self {lo hi : ℚ} {n : ℕ} (hn : 0 < n) : tick lo hi n n = hi := by
  have : (n : ℚ) ≠ 0 := by positivity
  unfold tick
  field_simp
  ring

theorem tick_zero (lo hi : ℚ) (n : ℕ) : tick lo hi n 0 = lo := by simp [tick]

/-- Each number of an interval is in one of its `n` equal parts. -/
theorem exists_tick {lo hi : ℚ} {n : ℕ} (hn : 0 < n) {x : ℝ} (h0 : (lo : ℝ) ≤ x) (h1 : x ≤ hi) :
    ∃ k < n, (tick lo hi n k : ℝ) ≤ x ∧ x ≤ tick lo hi n (k + 1) := by
  have e : ∃ k, x ≤ tick lo hi n (k + 1) := ⟨n - 1, by
    rwa [Nat.sub_add_cancel hn, tick_self hn]⟩
  classical
  refine ⟨Nat.find e, ?_, ?_, Nat.find_spec e⟩
  · refine (Nat.find_min' e (m := n - 1) ?_).trans_lt (by omega)
    rwa [Nat.sub_add_cancel hn, tick_self hn]
  · rcases k : Nat.find e with _ | j
    · rwa [tick_zero]
    · exact (not_le.1 (Nat.find_min e (m := j) (by omega))).le

theorem nodup_cellPlaces (n : ℕ) : (cellPlaces n).Nodup :=
  List.nodup_range.product (List.nodup_range.product List.nodup_range)

theorem mem_cellPlaces {n : ℕ} {k : ℕ × ℕ × ℕ} :
    k ∈ cellPlaces n ↔ k.1 < n ∧ k.2.1 < n ∧ k.2.2 < n := by
  obtain ⟨i, j, k⟩ := k
  refine (List.pair_mem_product.trans (and_congr_right' List.pair_mem_product)).trans ?_
  simp only [List.mem_range]

namespace Box

variable {b : Box} {n : ℕ}

theorem Strict.cell (h : b.Strict) (hn : 0 < n) (k : ℕ × ℕ × ℕ) : (b.cell n k).Strict := by
  have t : ∀ {lo hi : ℚ} (j : ℕ), lo < hi → tick lo hi n j < tick lo hi n (j + 1) := fun j l => by
    rw [tick_succ]
    exact lt_add_of_pos_right _ (div_pos (sub_pos.2 l) (by positivity))
  exact ⟨t _ h.1, t _ h.2.1, t _ h.2.2⟩

/-- The cells of a box lie in it. -/
theorem cell_subset (h : b.Right) {k : ℕ × ℕ × ℕ} (hk : k ∈ cellPlaces n) :
    (b.cell n k).points ⊆ b.points := by
  have t : ∀ {lo hi : ℚ} {j : ℕ} {x : ℝ}, lo ≤ hi → j < n →
      (tick lo hi n j : ℝ) ≤ x ∧ x ≤ tick lo hi n (j + 1) → (lo : ℝ) ≤ x ∧ x ≤ hi := by
    intro lo hi j x l jn ⟨u, v⟩
    have p := tick_mono l n (Nat.zero_le j)
    have q := tick_mono l n (Nat.succ_le_of_lt jn)
    rw [tick_zero] at p
    rw [tick_self (by omega)] at q
    exact ⟨(Rat.cast_le.2 p).trans u, v.trans (Rat.cast_le.2 q)⟩
  obtain ⟨k0, k1, k2⟩ := mem_cellPlaces.1 hk
  exact fun x ⟨h0, h1, h2⟩ => ⟨t h.1 k0 h0, t h.2.1 k1 h1, t h.2.2 k2 h2⟩

/-- Each point of a box is in one of its cells. -/
theorem exists_cell (hn : 0 < n) {x : Space} (hx : x ∈ b.points) :
    ∃ k ∈ cellPlaces n, x ∈ (b.cell n k).points := by
  obtain ⟨h0, h1, h2⟩ := hx
  obtain ⟨i, hi, i'⟩ := exists_tick hn h0.1 h0.2
  obtain ⟨j, hj, j'⟩ := exists_tick hn h1.1 h1.2
  obtain ⟨k, hk, k'⟩ := exists_tick hn h2.1 h2.2
  exact ⟨(i, j, k), mem_cellPlaces.2 ⟨hi, hj, hk⟩, i', j', k'⟩

/-- Each cell has its share of the volume. -/
theorem volume_cell (b : Box) (n : ℕ) (k : ℕ × ℕ × ℕ) :
    (b.cell n k).volume = b.volume / n ^ 3 := by
  simp only [volume, cell, tick_succ]
  ring

/-- Two different cells share no volume. -/
theorem aedisjoint_cell (h : b.Right) {k l : ℕ × ℕ × ℕ} (e : k ≠ l) :
    AEDisjoint MeasureTheory.volume (b.cell n k).points (b.cell n l).points := by
  have s : ∀ k, (b.cell n k).points =ᵐ[MeasureTheory.volume]
      (WithLp.ofLp : Space → R3) ⁻¹' (b.cell n k).set := fun k => by
    rw [points_eq_preimage]
    exact (PiLp.volume_preserving_ofLp (ι := Fin 3)).quasiMeasurePreserving.preimage_ae_eq
      (b.cell n k).shut
  refine AEDisjoint.congr (Disjoint.aedisjoint (Disjoint.preimage _ ?_)) (s k) (s l)
  have t : ∀ {lo hi : ℚ} {i j : ℕ} {x : ℝ}, lo ≤ hi → (tick lo hi n i : ℝ) < x →
      x ≤ tick lo hi n (i + 1) → (tick lo hi n j : ℝ) < x → x ≤ tick lo hi n (j + 1) → i = j := by
    intro lo hi i j x r a b c d
    by_contra ne
    rcases Nat.lt_or_gt_of_ne ne with g | g
    · exact absurd (b.trans (Rat.cast_le.2 (tick_mono r n g))) (not_le.2 c)
    · exact absurd (d.trans (Rat.cast_le.2 (tick_mono r n g))) (not_le.2 a)
  rw [Set.disjoint_left]
  intro x hx hy
  obtain ⟨x0, x1, x2⟩ := mem_set.1 hx
  obtain ⟨y0, y1, y2⟩ := mem_set.1 hy
  exact e (Prod.ext (t h.1 x0.1 x0.2 y0.1 y0.2)
    (Prod.ext (t h.2.1 x1.1 x1.2 y1.1 y1.2) (t h.2.2 x2.1 x2.2 y2.1 y2.2)))

/-- The volume of a union of cells is their number times the volume of one. -/
theorem volume_cells (h : b.Right) {l : List (ℕ × ℕ × ℕ)} (hl : l.Nodup) :
    MeasureTheory.volume (⋃ k ∈ l, (b.cell n k).points) =
      ENNReal.ofReal ((l.length * (b.volume / n ^ 3) : ℚ) : ℝ) := by
  classical
  have c : ∀ k, (b.cell n k).Right := fun k => by
    have t : ∀ {lo hi : ℚ} (j : ℕ), lo ≤ hi → tick lo hi n j ≤ tick lo hi n (j + 1) :=
      fun j l => tick_mono l n j.le_succ
    exact ⟨t _ h.1, t _ h.2.1, t _ h.2.2⟩
  have e : (⋃ k ∈ l, (b.cell n k).points) = ⋃ k ∈ l.toFinset, (b.cell n k).points := by simp
  rw [e, measure_biUnion_finset₀ (fun i _ j _ ne => aedisjoint_cell h ne)
    fun k _ => (isCompact_points _).measurableSet.nullMeasurableSet]
  have v : 0 ≤ b.volume / (n : ℚ) ^ 3 := by
    rw [← volume_cell b n (0, 0, 0)]
    exact volume_nonneg (c _)
  simp only [volume_points (c _), volume_cell, Finset.sum_const, List.toFinset_card_of_nodup hl]
  rw [nsmul_eq_mul, Rat.cast_mul, ENNReal.ofReal_mul (by positivity)]
  simp

/-- The recipe of a union of cells represents it. -/
theorem cover_represents (h : b.Strict) (hn : 0 < n) (l : List (ℕ × ℕ × ℕ)) :
    (b.cover n l).Represents (⋃ k ∈ l, (b.cell n k).points) :=
  Solid.unions_represents fun k _ => block_represents (h.cell hn k)

end Box

/-! ### The two covers -/

section

variable {F : V3 Iv → Iv} {f : Space → ℝ} {b : Box} {n : ℕ}

theorem innerCells_subset (hF : Encloses F f) (h : b.Right) :
    ⋃ k ∈ innerCells F b n, (b.cell n k).points ⊆ levelSet b f := by
  refine iUnion₂_subset fun k hk x hx => ?_
  obtain ⟨m, s⟩ := List.mem_filter.1 hk
  exact ⟨b.cell_subset h m hx, (hF _ x hx).2.trans (by exact_mod_cast of_decide_eq_true s)⟩

theorem levelSet_subset (hF : Encloses F f) (hn : 0 < n) :
    levelSet b f ⊆ ⋃ k ∈ outerCells F b n, (b.cell n k).points := by
  intro x ⟨hx, l⟩
  obtain ⟨k, m, hk⟩ := Box.exists_cell hn hx
  refine mem_iUnion₂.2 ⟨k, List.mem_filter.2 ⟨m, decide_eq_true ?_⟩, hk⟩
  exact_mod_cast (hF _ x hk).1.trans l

theorem nodup_innerCells : (innerCells F b n).Nodup := (nodup_cellPlaces n).filter _

theorem nodup_outerCells : (outerCells F b n).Nodup := (nodup_cellPlaces n).filter _

/-- The union of cells is compact. -/
theorem isCompact_cells (l : List (ℕ × ℕ × ℕ)) :
    IsCompact (⋃ k ∈ l, (b.cell n k).points) :=
  l.finite_toSet.isCompact_biUnion fun _ _ => Box.isCompact_points _

/-- The volume of the union of cells, as a real number. -/
theorem volumeReal_cells (h : b.Right) {l : List (ℕ × ℕ × ℕ)} (hl : l.Nodup) :
    volume.real (⋃ k ∈ l, (b.cell n k).points) = (l.length * (b.volume / n ^ 3) : ℚ) := by
  rw [measureReal_def, Box.volume_cells h hl, ENNReal.toReal_ofReal]
  have := Box.volume_nonneg h
  positivity

end

namespace Spec

theorem coverSandwiches_holds : coverSandwiches := fun _ _ _ _ hF h hn =>
  (Box.cover_represents h hn _).sandwiches (Box.cover_represents h hn _)
    (isCompact_cells _).isBounded (innerCells_subset hF h.right) (levelSet_subset hF hn)

theorem coverCount_holds : coverCount := fun F f b n hF h hn => by
  have t := (isCompact_cells (b := b) (n := n) (outerCells F b n)).measure_lt_top
    (μ := MeasureTheory.volume)
  rw [← volumeReal_cells h.right nodup_innerCells, ← volumeReal_cells h.right nodup_outerCells]
  exact ⟨measureReal_mono (innerCells_subset hF h.right)
      ((measure_mono (levelSet_subset hF hn)).trans_lt t).ne,
    measureReal_mono (levelSet_subset hF hn) t.ne⟩

/-- Where the inner and the outer cells differ, the function is at most as far from zero as the
enclosure is wide. -/
theorem abs_le_of_mem_cells {F : V3 Iv → Iv} {f : Space → ℝ} {b : Box} {n : ℕ} (hF : Encloses F f)
    {k : ℕ × ℕ × ℕ} (hk : k ∈ outerCells F b n) (hk' : k ∉ innerCells F b n) {δ : ℚ}
    (w : (F (b.cell n k).ivs).hi - (F (b.cell n k).ivs).lo ≤ δ) {x : Space}
    (hx : x ∈ (b.cell n k).points) : |f x| ≤ δ := by
  obtain ⟨m, lo⟩ := List.mem_filter.1 hk
  have hi : 0 < (F (b.cell n k).ivs).hi :=
    not_le.1 fun l => hk' (List.mem_filter.2 ⟨m, decide_eq_true l⟩)
  have lo := of_decide_eq_true lo
  obtain ⟨u, v⟩ := hF _ x hx
  have a : (F (b.cell n k).ivs).hi ≤ δ := by linarith
  have c : -δ ≤ (F (b.cell n k).ivs).lo := by linarith
  have a : ((F (b.cell n k).ivs).hi : ℝ) ≤ δ := by exact_mod_cast a
  have c : -(δ : ℝ) ≤ (F (b.cell n k).ivs).lo := by exact_mod_cast c
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- An inner cell is an outer cell, as no interval that an enclosure gives is empty. -/
theorem innerCells_subset_outerCells {F : V3 Iv → Iv} {f : Space → ℝ} {b : Box} {n : ℕ}
    (hF : Encloses F f) (h : b.Right) : innerCells F b n ⊆ outerCells F b n := by
  intro k hk
  obtain ⟨m, s⟩ := List.mem_filter.1 hk
  refine List.mem_filter.2 ⟨m, decide_eq_true ?_⟩
  have t : ∀ {lo hi : ℚ} (j : ℕ), lo ≤ hi → (tick lo hi n j : ℝ) ≤ tick lo hi n (j + 1) :=
    fun j l => Rat.cast_le.2 (tick_mono l n j.le_succ)
  have c := hF (b.cell n k).ivs (WithLp.toLp 2 ![((b.cell n k).lo.1 : ℝ), (b.cell n k).lo.2.1,
    (b.cell n k).lo.2.2]) ⟨⟨le_rfl, t _ h.1⟩, ⟨le_rfl, t _ h.2.1⟩, ⟨le_rfl, t _ h.2.2⟩⟩
  exact (Rat.cast_le.1 (c.1.trans c.2)).trans (of_decide_eq_true s)

theorem coverGap_holds : coverGap := by
  intro F f b hF hT h h0 ε hε
  classical
  -- The cells in which the two covers differ.
  let g : ℕ → List (ℕ × ℕ × ℕ) := fun n =>
    (outerCells F b n).filter fun k => k ∉ innerCells F b n
  have gl : ∀ n, (((outerCells F b n).length : ℚ) - (innerCells F b n).length) = (g n).length := by
    intro n
    have e := (outerCells F b n).length_eq_length_filter_add
      (fun k => decide (k ∈ innerCells F b n))
    have p : ((outerCells F b n).filter fun k => decide (k ∈ innerCells F b n)).Perm
        (innerCells F b n) := by
      refine (List.perm_ext_iff_of_nodup (nodup_outerCells.filter _) nodup_innerCells).2 fun k => ?_
      simp only [List.mem_filter, decide_eq_true_eq]
      exact ⟨fun x => x.2, fun x => ⟨innerCells_subset_outerCells hF h.right x, x⟩⟩
    rw [p.length_eq] at e
    have e' : (g n).length = ((outerCells F b n).filter fun k =>
        !decide (k ∈ innerCells F b n)).length := by simp only [g, decide_not]
    rw [e, e']
    push_cast
    ring
  let G : ℕ → Set Space := fun n => ⋃ k ∈ g n, (b.cell n k).points
  have Gb : ∀ n, G n ⊆ b.points := fun n => iUnion₂_subset fun k hk =>
    b.cell_subset h.right (List.mem_filter.1 (List.mem_filter.1 hk).1).1
  -- On the cells of a fine enough cut in which the covers differ the function is near zero.
  have small : ∀ δ : ℚ, 0 < δ → ∃ N, ∀ n ≥ N, ∀ x ∈ G n, |f x| ≤ δ := by
    intro δ hδ
    obtain ⟨η, η0, hη⟩ := hT δ hδ
    obtain ⟨N, hN⟩ := exists_nat_gt (max (b.hi.1 - b.lo.1)
      (max (b.hi.2.1 - b.lo.2.1) (b.hi.2.2 - b.lo.2.2)) / η)
    refine ⟨N + 1, fun n hn x hx => ?_⟩
    obtain ⟨k, hk, hx⟩ := mem_iUnion₂.1 hx
    obtain ⟨o, i⟩ := List.mem_filter.1 hk
    have n0 : (0 : ℚ) < n := by exact_mod_cast (by omega : 0 < n)
    have nN : (N : ℚ) ≤ n := by exact_mod_cast (by omega : N ≤ n)
    have s : ∀ {lo hi : ℚ} (j : ℕ), hi - lo ≤ max (b.hi.1 - b.lo.1)
        (max (b.hi.2.1 - b.lo.2.1) (b.hi.2.2 - b.lo.2.2)) →
        tick lo hi n (j + 1) - tick lo hi n j ≤ η := fun j l => by
      rw [tick_succ, add_sub_cancel_left, div_le_iff₀ n0]
      rw [div_lt_iff₀ η0] at hN
      nlinarith
    exact abs_le_of_mem_cells hF o (by simpa using i)
      (hη _ (h.cell (by omega) k).right (b.cell_subset h.right (List.mem_filter.1 o).1)
        (s _ (le_max_left _ _)) (s _ ((le_max_left _ _).trans (le_max_right _ _)))
        (s _ ((le_max_right _ _).trans (le_max_right _ _)))) hx
  let S : ℕ → Set Space := fun N => ⋃ n ≥ N, G n
  have Sm : ∀ N, MeasurableSet (S N) := fun N =>
    .iUnion fun n => .iUnion fun _ => (isCompact_cells _).measurableSet
  have Sb : ∀ N, S N ⊆ b.points := fun N => iUnion₂_subset fun n _ => Gb n
  have fin : ∀ A ⊆ b.points, MeasureTheory.volume A ≠ ⊤ := fun A hA =>
    ((measure_mono hA).trans_lt b.isCompact_points.measure_lt_top).ne
  have lim := tendsto_measure_iInter_atTop (μ := MeasureTheory.volume) (s := S)
    (fun N => (Sm N).nullMeasurableSet)
    (fun M N l => iUnion₂_subset fun n hn =>
      subset_biUnion_of_mem (u := G) (show n ∈ {n | n ≥ M} from le_trans l hn)) ⟨0, fin _ (Sb 0)⟩
  have z : MeasureTheory.volume (⋂ N, S N) = 0 := by
    refine measure_mono_null (fun x hx => ?_) h0
    refine ⟨Sb 0 (mem_iInter.1 hx 0), abs_nonpos_iff.1 (le_of_forall_pos_le_add fun r hr => ?_)⟩
    obtain ⟨δ, δ0, δr⟩ := exists_rat_btwn hr
    obtain ⟨N, hN⟩ := small δ (by exact_mod_cast δ0)
    obtain ⟨n, hn, m⟩ := mem_iUnion₂.1 (mem_iInter.1 hx N)
    linarith [hN n hn x m]
  rw [z] at lim
  have ev := lim.eventually_lt_const (ENNReal.ofReal_pos.2 (Rat.cast_pos.2 hε))
  obtain ⟨N, hN, N0⟩ := (ev.and (Filter.eventually_gt_atTop 0)).exists
  refine ⟨N, N0, ?_⟩
  have l := (measure_mono (subset_biUnion_of_mem (u := G) (show N ∈ {n | n ≥ N} from le_refl N))
    ).trans_lt hN
  rw [Box.volume_cells h.right (nodup_outerCells.filter _),
    ENNReal.ofReal_lt_ofReal_iff (Rat.cast_pos.2 hε)] at l
  rw [gl]
  exact_mod_cast l

end Spec

/-! ### Enclosures of polynomials -/

/-- The least corner of a box that is right. -/
theorem Box.corner_mem {c : Box} (h : c.Right) :
    (WithLp.toLp 2 ![(c.lo.1 : ℝ), c.lo.2.1, c.lo.2.2] : Space) ∈ c.points :=
  ⟨⟨le_rfl, Rat.cast_le.2 h.1⟩, ⟨le_rfl, Rat.cast_le.2 h.2.1⟩, ⟨le_rfl, Rat.cast_le.2 h.2.2⟩⟩

namespace FineOn

variable {b : Box} {F G : V3 Iv → Iv} {f g : Space → ℝ}

/-- A constant. -/
theorem const (b : Box) (q : ℚ) : FineOn b (fun _ => .ofRat q) fun _ => q where
  encloses _ _ _ := Iv.holds_ofRat q
  tight δ h := ⟨1, one_pos, fun _ _ _ _ _ _ => by simpa [Iv.ofRat] using h.le⟩
  bounded := ⟨|q|, fun _ _ => (Rat.cast_abs q).ge⟩

/-- A number between two others is at most as large as the larger of their absolute values. -/
private theorem abs_le_ends {lo hi : ℚ} {x : ℝ} (h : (lo : ℝ) ≤ x ∧ x ≤ hi) :
    |x| ≤ ((max |lo| |hi| : ℚ) : ℝ) := by
  push_cast
  exact abs_le_max_abs_abs h.1 h.2

/-- The first coordinate. -/
theorem x (b : Box) : FineOn b V3.x fun p => p 0 where
  encloses _ _ h := h.1
  tight δ h := ⟨δ, h, fun _ _ _ hx _ _ => hx⟩
  bounded := ⟨_, fun _ hp => abs_le_ends hp.1⟩

/-- The second coordinate. -/
theorem y (b : Box) : FineOn b V3.y fun p => p 1 where
  encloses _ _ h := h.2.1
  tight δ h := ⟨δ, h, fun _ _ _ _ hy _ => hy⟩
  bounded := ⟨_, fun _ hp => abs_le_ends hp.2.1⟩

/-- The third coordinate. -/
theorem z (b : Box) : FineOn b V3.z fun p => p 2 where
  encloses _ _ h := h.2.2
  tight δ h := ⟨δ, h, fun _ _ _ _ _ hz => hz⟩
  bounded := ⟨_, fun _ hp => abs_le_ends hp.2.2⟩

/-- On small enough boxes two tight enclosures are both narrow. -/
private theorem both (hF : Tight F b) (hG : Tight G b) {δ : ℚ} (h : 0 < δ) : ∃ η : ℚ, 0 < η ∧
    ∀ c : Box, c.Right → c.points ⊆ b.points → c.hi.1 - c.lo.1 ≤ η → c.hi.2.1 - c.lo.2.1 ≤ η →
      c.hi.2.2 - c.lo.2.2 ≤ η →
        (F c.ivs).hi - (F c.ivs).lo ≤ δ ∧ (G c.ivs).hi - (G c.ivs).lo ≤ δ := by
  obtain ⟨η, h1, k1⟩ := hF δ h
  obtain ⟨θ, h2, k2⟩ := hG δ h
  exact ⟨min η θ, lt_min h1 h2, fun c r s a a' a'' =>
    ⟨k1 c r s (a.trans (min_le_left _ _)) (a'.trans (min_le_left _ _))
      (a''.trans (min_le_left _ _)), k2 c r s (a.trans (min_le_right _ _))
      (a'.trans (min_le_right _ _)) (a''.trans (min_le_right _ _))⟩⟩

/-- A sum. -/
theorem add (hF : FineOn b F f) (hG : FineOn b G g) : FineOn b (fun v => F v + G v)
    fun p => f p + g p where
  encloses v p h := Iv.holds_add (hF.encloses v p h) (hG.encloses v p h)
  tight δ h := by
    obtain ⟨η, h0, k⟩ := both hF.tight hG.tight (half_pos h)
    refine ⟨η, h0, fun c r s a a' a'' => ?_⟩
    obtain ⟨u, v⟩ := k c r s a a' a''
    change (F c.ivs + G c.ivs).hi - (F c.ivs + G c.ivs).lo ≤ δ
    rw [Iv.add_eq]; change ((F c.ivs).hi + (G c.ivs).hi) - ((F c.ivs).lo + (G c.ivs).lo) ≤ δ
    linarith
  bounded := by
    obtain ⟨M, hM⟩ := hF.bounded
    obtain ⟨N, hN⟩ := hG.bounded
    exact ⟨M + N, fun p hp => by
      push_cast
      exact (abs_add_le _ _).trans (add_le_add (hM p hp) (hN p hp))⟩

/-- A function with the sign changed. -/
theorem neg (hF : FineOn b F f) : FineOn b (fun v => -F v) fun p => -f p where
  encloses v p h := Iv.holds_neg (hF.encloses v p h)
  tight δ h := by
    obtain ⟨η, h0, k⟩ := hF.tight δ h
    refine ⟨η, h0, fun c r s a a' a'' => ?_⟩
    have := k c r s a a' a''
    change -(F c.ivs).lo - -(F c.ivs).hi ≤ δ
    linarith
  bounded := hF.bounded.imp fun M hM p hp => (abs_neg (f p)).trans_le (hM p hp)

/-- A difference. -/
theorem sub (hF : FineOn b F f) (hG : FineOn b G g) :
    FineOn b (fun v => F v - G v) fun p => f p - g p := by
  simp only [sub_eq_add_neg (f _)]
  exact hF.add hG.neg

/-- The ends of an interval at most one wide that holds a number at most `M`. -/
private theorem ends_le {a : Iv} {x : ℝ} {M : ℚ} (h : a.Holds x) (w : a.hi - a.lo ≤ 1)
    (hM : |x| ≤ M) : |a.lo| ≤ M + 1 ∧ |a.hi| ≤ M + 1 := by
  obtain ⟨l, u⟩ := abs_le.1 hM
  have p : a.lo ≤ M := by exact_mod_cast h.1.trans u
  have q : -M ≤ a.hi := by exact_mod_cast l.trans h.2
  have r : a.lo ≤ a.hi := by exact_mod_cast h.1.trans h.2
  exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩

/-- A product. -/
theorem mul (hF : FineOn b F f) (hG : FineOn b G g) : FineOn b (fun v => F v * G v)
    fun p => f p * g p where
  encloses v p h := Iv.holds_mul (hF.encloses v p h) (hG.encloses v p h)
  tight δ h := by
    obtain ⟨M, hM⟩ := hF.bounded
    obtain ⟨N, hN⟩ := hG.bounded
    let K := |M| + |N| + 2
    have K0 : 0 < K := by positivity
    obtain ⟨η, h0, k⟩ := both hF.tight hG.tight (lt_min one_pos (div_pos h K0))
    refine ⟨η, h0, fun c r s a a' a'' => ?_⟩
    obtain ⟨u, v⟩ := k c r s a a' a''
    have m := Box.corner_mem r
    have e1 := hF.encloses _ _ m
    have e2 := hG.encloses _ _ m
    obtain ⟨p1, p2⟩ := ends_le e1 (u.trans (min_le_left _ _)) (hM _ (s m))
    obtain ⟨q1, q2⟩ := ends_le e2 (v.trans (min_le_left _ _)) (hN _ (s m))
    have o1 : (F c.ivs).lo ≤ (F c.ivs).hi := by exact_mod_cast e1.1.trans e1.2
    have o2 : (G c.ivs).lo ≤ (G c.ivs).hi := by exact_mod_cast e2.1.trans e2.2
    have u := u.trans (min_le_right _ _)
    have v := v.trans (min_le_right _ _)
    -- Two products of ends differ by at most `δ`.
    have t : ∀ {p p' q q' : ℚ}, |p'| ≤ M + 1 → |q| ≤ N + 1 → |p - p'| ≤ δ / K → |q - q'| ≤ δ / K →
        p * q - p' * q' ≤ δ := by
      intro p p' q q' hp hq h1 h2
      have e : p * q - p' * q' = (p - p') * q + p' * (q - q') := by ring
      have dk : 0 ≤ δ / K := (div_pos h K0).le
      have f1 : (p - p') * q ≤ δ / K * (N + 1) := (le_abs_self _).trans (by
        rw [abs_mul]
        exact mul_le_mul h1 hq (abs_nonneg _) dk)
      have f2 : p' * (q - q') ≤ (M + 1) * (δ / K) := (le_abs_self _).trans (by
        rw [abs_mul]
        exact mul_le_mul hp h2 (abs_nonneg _) ((abs_nonneg _).trans hp))
      have f3 : δ / K * (M + N + 2) ≤ δ / K * K :=
        mul_le_mul_of_nonneg_left (by simp only [K]; linarith [le_abs_self M, le_abs_self N]) dk
      rw [div_mul_cancel₀ _ K0.ne'] at f3
      rw [e]
      linarith
    have d1 : ∀ {x x' : ℚ}, (x = (F c.ivs).lo ∨ x = (F c.ivs).hi) →
        (x' = (F c.ivs).lo ∨ x' = (F c.ivs).hi) → |x - x'| ≤ δ / K := by
      rintro x x' (rfl | rfl) (rfl | rfl) <;> exact abs_le.2 ⟨by linarith, by linarith⟩
    have d2 : ∀ {x x' : ℚ}, (x = (G c.ivs).lo ∨ x = (G c.ivs).hi) →
        (x' = (G c.ivs).lo ∨ x' = (G c.ivs).hi) → |x - x'| ≤ δ / K := by
      rintro x x' (rfl | rfl) (rfl | rfl) <;> exact abs_le.2 ⟨by linarith, by linarith⟩
    have t' : ∀ {p p' q q' : ℚ}, (p = (F c.ivs).lo ∨ p = (F c.ivs).hi) →
        (p' = (F c.ivs).lo ∨ p' = (F c.ivs).hi) → (q = (G c.ivs).lo ∨ q = (G c.ivs).hi) →
        (q' = (G c.ivs).lo ∨ q' = (G c.ivs).hi) → p * q ≤ δ + p' * q' := fun a b c d => by
      have := t (b.elim (· ▸ p1) (· ▸ p2)) (c.elim (· ▸ q1) (· ▸ q2)) (d1 a b) (d2 c d)
      linarith
    change (F c.ivs * G c.ivs).hi - (F c.ivs * G c.ivs).lo ≤ δ
    rw [Iv.mul_eq]
    change max (max _ _) (max _ _) - min (min _ _) (min _ _) ≤ δ
    rw [sub_le_iff_le_add, ← min_add_add_left, ← min_add_add_left, ← min_add_add_left]
    simp only [max_le_iff, le_min_iff]
    refine ⟨⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩, ⟨⟨?_, ?_⟩, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;>
      exact t' (by simp) (by simp) (by simp) (by simp)
  bounded := by
    obtain ⟨M, hM⟩ := hF.bounded
    obtain ⟨N, hN⟩ := hG.bounded
    refine ⟨M * N, fun p hp => ?_⟩
    rw [abs_mul]
    push_cast
    exact mul_le_mul (hM p hp) (hN p hp) (abs_nonneg _) ((abs_nonneg _).trans (hM p hp))

end FineOn

/-! ### An example -/

/-- The points with coordinates from 0 to 1 and `x⁴ + y⁴ + z⁴ ≤ 1`: an eighth of the unit ball of
the norm with fourth powers. -/
def quarticOctant : Set Space :=
  {p | (∀ i, p i ∈ Icc (0 : ℝ) 1) ∧ p 0 ^ 4 + p 1 ^ 4 + p 2 ^ 4 ≤ 1}

/-- An enclosure of `x⁴ + y⁴ + z⁴ - 1`. -/
def quarticIv (v : V3 Iv) : Iv :=
  v.x * v.x * (v.x * v.x) + v.y * v.y * (v.y * v.y) + v.z * v.z * (v.z * v.z) - .ofRat 1

/-- The box of the points with coordinates from 0 to 1. -/
def unitBox : Box := ⟨(0, 0, 0), (1, 1, 1)⟩

theorem fine_quarticIv (b : Box) :
    FineOn b quarticIv fun p => p 0 ^ 4 + p 1 ^ 4 + p 2 ^ 4 - 1 := by
  have s : ∀ {F : V3 Iv → Iv} {f : Space → ℝ}, FineOn b F f →
      FineOn b (fun v => F v * F v * (F v * F v)) fun p => f p ^ 4 := fun h => by
    convert (h.mul h).mul (h.mul h) using 2
    ring
  have h := (((s (FineOn.x b)).add (s (FineOn.y b))).add (s (FineOn.z b))).sub (FineOn.const b 1)
  simp only [Rat.cast_one] at h
  exact h

theorem levelSet_quartic :
    levelSet unitBox (fun p => p 0 ^ 4 + p 1 ^ 4 + p 2 ^ 4 - 1) = quarticOctant := by
  ext p
  simp [levelSet, Box.mem_points, unitBox, quarticOctant, Fin.forall_fin_succ]

/-- The volume of `quarticOctant` lies between two numbers, counted from the cells of the unit cube
cut into six parts along each axis: 118 of the 216 surely lie in it, and 209 are not surely outside.
-/
theorem volume_quarticOctant : volume.real quarticOctant ∈ Icc (118 / 216 : ℝ) (209 / 216) := by
  have h := Spec.coverCount_holds quarticIv _ unitBox 6 (fine_quarticIv unitBox).encloses
    (by decide +kernel) (by norm_num)
  rw [levelSet_quartic] at h
  have a : (innerCells quarticIv unitBox 6).length = 118 := by decide +kernel
  have b : (outerCells quarticIv unitBox 6).length = 209 := by decide +kernel
  have v : unitBox.volume = 1 := by decide +kernel
  rw [a, b, v] at h
  norm_num at h ⊢
  exact h

end LeanKernel
