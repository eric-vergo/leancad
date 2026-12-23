import Mathlib.Analysis.Convex.Measure
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Proofs.BoxCover

/-!
# Sets with inner and outer solids as close as asked

A set is approximable when there is a function that gives, for each rational `ε > 0`, two recipes
with the set between their solids and a gap of volume below `ε`. A bounded set with a recipe is
approximable, by that recipe alone. So are balls, cylinders and truncated cones whose radii are any
real numbers, compact convex sets, and the level sets of `Proofs/BoxCover.lean`.

## Which sets are approximable

The sets with a volume in the sense of Jordan, and no others: a set is approximable just when it is
bounded and its boundary has volume zero (`Spec.approximableIff`). A half-space, which has a
boundary of volume zero, is not bounded, so there is no term of type `Approximable` for it. The
points of a cube with rational coordinates have the whole cube as their boundary. A set need not
have interior points: a disc and a point are approximable, with an empty inner solid.

That theorem gives recipes made from small cubes, by a choice that is not a program. The
statements ending in `Sandwiches` give recipes of the shape of the set, by functions of the numbers that
bound it. For balls, truncated cones and convex sets, that such recipes exist for every gap is proved, but
no function gives them.

## Main definitions

* `LeanKernel.Approximable`: a set with inner and outer solids as close as asked.
* `LeanKernel.polytope`: the recipe of the points of a block that lie in finitely many half-spaces.

## Main statements

Each is a `Prop`, proved by the theorem of the same name with `_holds`.

* `LeanKernel.Spec.approximableIff`: which sets are approximable.
* `LeanKernel.Spec.approximableRepresentable`, `LeanKernel.Spec.approximableConvex`,
  `LeanKernel.Spec.approximableLevel`: sets with a recipe, convex sets, level sets.
* `LeanKernel.Spec.ballSandwiches`, `LeanKernel.Spec.cylinderSandwiches`,
  `LeanKernel.Spec.frustumSandwiches`: balls, cylinders and truncated cones of any real radius.
* `LeanKernel.Spec.ballGap`, `LeanKernel.Spec.frustumGap`: such recipes with rational numbers exist
  for every gap.
* `LeanKernel.Spec.convexSandwiches`: a convex set between the hull of points of it and finitely
  many half-spaces that contain it.
* `LeanKernel.Spec.convexPolytopes`: such points and half-spaces exist for every gap.

## Examples

* `LeanKernel.sandwiches_closedBall_pi`, `LeanKernel.volume_closedBall_pi`: the ball of radius `π`.
* `LeanKernel.sandwiches_quarticBall`: the points with `x⁴ + y⁴ + z⁴ ≤ 1`, between two polytopes.
* `LeanKernel.nonempty_approximable_singleton`: a point, whose inner solids are all empty.
* `LeanKernel.isEmpty_approximable_halfSpace`: a half-space is not approximable.

## Tags

Jordan measurable, inner approximation, outer approximation, convex set, polytope, volume
-/

open MeasureTheory Metric Set

namespace LeanKernel

/-- A function that gives, for each rational `ε > 0`, two recipes with the set `A` between their
solids and a gap of volume below `ε`. For `ε` not above zero, nothing is said of the two recipes. -/
class Approximable (A : Set Space) where
  /-- The inner and the outer recipe for a gap. -/
  recipes : ℚ → Solid × Solid
  /-- The set lies between the solids of the two recipes. -/
  sandwiches : ∀ ε : ℚ, 0 < ε → (recipes ε).1.Sandwiches (recipes ε).2 A
  /-- The volume of the outer solid without the inner one is below the gap asked for. -/
  gap_lt : ∀ ε : ℚ, 0 < ε →
    volume ((recipes ε).2.regular \ (recipes ε).1.regular) < ENNReal.ofReal ε

/-- The recipe of the points of a block that lie in each of the half-spaces `n · x ≤ d` of a list.
-/
def polytope (lo hi : P3) (l : List (P3 × Surd)) : Solid :=
  l.foldl (fun s h => s ∩ .halfSpace h.1 h.2) (.block lo hi)

namespace Spec

/-- A set is approximable just when it is bounded and its boundary has volume zero. -/
def approximableIff : Prop := ∀ A : Set Space,
  Nonempty (Approximable A) ↔ Bornology.IsBounded A ∧ MeasureTheory.volume (frontier A) = 0

/-- A bounded set with a recipe is approximable. -/
def approximableRepresentable : Prop := ∀ A : Set Space, Nonempty (Representable A) →
  Bornology.IsBounded A → Nonempty (Approximable A)

/-- A bounded convex set is approximable, whether or not it is closed or has interior points. -/
def approximableConvex : Prop := ∀ A : Set Space, Convex ℝ A → Bornology.IsBounded A →
  Nonempty (Approximable A)

/-- The points of a box where a function with a tight enclosure is not positive are approximable, by
the two covers, where the points at which the function is zero have no volume. -/
def approximableLevel : Prop := ∀ (F : V3 Iv → Iv) (f : Space → ℝ) (b : Box),
  Encloses F f → Tight F b → b.Strict → MeasureTheory.volume {x ∈ b.points | f x = 0} = 0 →
    ∃ a : Approximable (levelSet b f), ∀ ε : ℚ, 0 < ε → ∃ n,
      a.recipes ε = (innerCover F b n, outerCover F b n)

/-- A ball of any real radius about any point lies between two balls of the kernel whose radii leave
room for the distance `δ` between the centres. -/
def ballSandwiches : Prop := ∀ (c : Space) (ρ δ : ℝ) (o : P3) (r s : Surd), o.Fit → r.Fit → s.Fit →
  0 < r.val → dist c o.toSpace ≤ δ → r.val + δ ≤ ρ → ρ + δ ≤ s.val →
    (Solid.ball o r).Sandwiches (.ball o s) (closedBall c ρ)

/-- A cylinder of any real radius lies between two cylinders of the kernel with the same ends. -/
def cylinderSandwiches : Prop := ∀ (p q : P3) (ρ : ℝ) (r s : Surd), p.Fit → q.Fit → r.Fit → s.Fit →
  p.toSpace ≠ q.toSpace → 0 < r.val → r.val ≤ ρ → ρ ≤ s.val →
    (Solid.cylinder p q r).Sandwiches (.cylinder p q s) (solidCylinder p.toSpace q.toSpace ρ)

/-- A truncated cone of any two real radii lies between two of the kernel with the same ends. With
one radius zero the set is a cone with its apex. -/
def frustumSandwiches : Prop := ∀ (p q : P3) (ρ σ : ℝ) (r s r' s' : Surd), p.Fit → q.Fit →
  r.Fit → s.Fit → r'.Fit → s'.Fit → p.toSpace ≠ q.toSpace → 0 ≤ r.val → 0 ≤ s.val →
    0 < r.val + s.val → r.val ≤ ρ → s.val ≤ σ → ρ ≤ r'.val → σ ≤ s'.val →
      (Solid.frustum p q r s).Sandwiches (.frustum p q r' s')
        (solidFrustum p.toSpace q.toSpace ρ σ)

/-- For a ball of any real radius above zero about any point and each `ε > 0` there are a rational
centre and two rational radii whose balls have it between them, with a gap of volume below `ε`. -/
def ballGap : Prop := ∀ (c : Space) (ρ : ℝ), 0 < ρ → ∀ ε : ℝ, 0 < ε → ∃ x y z r s : ℚ,
  let o := vec (.ofRat x) (.ofRat y) (.ofRat z)
  (Solid.ball o (.ofRat r)).Sandwiches (.ball o (.ofRat s)) (closedBall c ρ) ∧
    MeasureTheory.volume ((Solid.ball o (.ofRat s)).regular \ (Solid.ball o (.ofRat r)).regular) <
      ENNReal.ofReal ε

/-- For a truncated cone of any two real radii, not both zero, between two points of the kernel and
each `ε > 0` there are rational radii whose truncated cones have it between them, with a gap of
volume below `ε`. With equal radii the set is a cylinder (`Spec.solidFrustum_self`). -/
def frustumGap : Prop := ∀ (p q : P3) (ρ σ : ℝ), p.Fit → q.Fit → p.toSpace ≠ q.toSpace →
  0 ≤ ρ → 0 ≤ σ → 0 < ρ + σ → ∀ ε : ℝ, 0 < ε → ∃ r s r' s' : ℚ,
    let lo := Solid.frustum p q (.ofRat r) (.ofRat s)
    let hi := Solid.frustum p q (.ofRat r') (.ofRat s')
    lo.Sandwiches hi (solidFrustum p.toSpace q.toSpace ρ σ) ∧
      MeasureTheory.volume (hi.regular \ lo.regular) < ENNReal.ofReal ε

/-- A closed convex set with interior points lies between the hull of finitely many of its points,
not all in one plane, and the part of a block that holds it in finitely many half-spaces that
contain it. A set with no interior points lies in one plane, so the condition on the points asks for
them. -/
def convexSandwiches : Prop := ∀ (A : Set Space) (P : List P3) (lo hi : P3) (H : List (P3 × Surd)),
  Convex ℝ A → IsClosed A → (∀ p ∈ P, p.Fit ∧ p.toSpace ∈ A) → Solid.solidly P = true →
    lo.Fit → hi.Fit → A ⊆ WithLp.ofLp ⁻¹' Icc lo.toSpace.ofLp hi.toSpace.ofLp →
      (∀ h ∈ H, h.1.Fit ∧ h.2.Fit ∧ h.1.toSpace ≠ 0 ∧ ∀ x ∈ A, inner ℝ h.1.toSpace x ≤ h.2.val) →
        (Solid.hull P).Sandwiches (polytope lo hi H) A

/-- For a compact convex set with interior points and each `ε > 0` there are points, a block and
half-spaces as in `Spec.convexSandwiches` with a gap of volume below `ε`. -/
def convexPolytopes : Prop := ∀ A : Set Space, Convex ℝ A → IsCompact A → (interior A).Nonempty →
  ∀ ε : ℝ, 0 < ε → ∃ (P : List P3) (lo hi : P3) (H : List (P3 × Surd)),
    (∀ p ∈ P, p.toSpace ∈ A) ∧ (∀ h ∈ H, ∀ x ∈ A, inner ℝ h.1.toSpace x ≤ h.2.val) ∧
      (Solid.hull P).Sandwiches (polytope lo hi H) A ∧
      MeasureTheory.volume ((polytope lo hi H).regular \ (Solid.hull P).regular) < ENNReal.ofReal ε

end Spec

/-! ### Sets with a recipe, and level sets -/

theorem toSpace_vec_ofRat (x y z : ℚ) :
    (vec (.ofRat x) (.ofRat y) (.ofRat z)).toSpace = WithLp.toLp 2 ![(x : ℝ), y, z] := by
  simp only [V3.toSpace, vec, Surd.val_ofRat]

/-- A bounded set with a recipe is approximable by it, with no gap. -/
@[instance_reducible]
def Approximable.ofRepresentable {A : Set Space} (r : Representable A)
    (b : Bornology.IsBounded A) : Approximable A where
  recipes _ := (r.recipe, r.recipe)
  sandwiches _ _ := Spec.sandwichSelf_holds _ _ r.represents b
  gap_lt ε h := by
    rw [sdiff_self, measure_empty]
    exact ENNReal.ofReal_pos.2 (Rat.cast_pos.2 h)

/-- The gap between the solids of the two covers is the number of cells in one and not in the other
times the volume of a cell. -/
theorem volume_outerCover_sdiff {F : V3 Iv → Iv} {f : Space → ℝ} {b : Box} {n : ℕ}
    (hF : Encloses F f) (h : b.Strict) (hn : 0 < n) :
    volume ((outerCover F b n).regular \ (innerCover F b n).regular) = ENNReal.ofReal
      ((((outerCells F b n).length : ℚ) - (innerCells F b n).length) * (b.volume / n ^ 3) : ℚ) := by
  have v := Box.volume_nonneg h.right
  rw [outerCover, innerCover, (Box.cover_represents h hn _).regular_eq,
    (Box.cover_represents h hn _).regular_eq,
    measure_sdiff ((innerCells_subset hF h.right).trans (levelSet_subset hF hn))
      (isCompact_cells _).measurableSet.nullMeasurableSet (isCompact_cells _).measure_lt_top.ne,
    Box.volume_cells h.right nodup_outerCells, Box.volume_cells h.right nodup_innerCells,
    ← ENNReal.ofReal_sub _ (Rat.cast_nonneg.2 (by positivity)), sub_mul]
  push_cast
  rfl

/-- The points of a box where a function is not positive, approximated by the least number of cells
with the gap asked for. -/
@[instance_reducible]
def Approximable.ofFine {F : V3 Iv → Iv} {f : Space → ℝ} {b : Box} (hF : Encloses F f)
    (hT : Tight F b) (h : b.Strict) (h0 : volume {x ∈ b.points | f x = 0} = 0) :
    Approximable (levelSet b f) where
  recipes ε := if hε : 0 < ε then
      let n := Nat.find (Spec.coverGap_holds F f b hF hT h h0 ε hε)
      (innerCover F b n, outerCover F b n)
    else (innerCover F b 1, outerCover F b 1)
  sandwiches ε hε := by
    rw [dite_eq_left hε]
    exact Spec.coverSandwiches_holds F f b _ hF h
      (Nat.find_spec (Spec.coverGap_holds F f b hF hT h h0 ε hε)).1
  gap_lt ε hε := by
    rw [dite_eq_left hε]
    obtain ⟨n0, l⟩ := Nat.find_spec (Spec.coverGap_holds F f b hF hT h h0 ε hε)
    dsimp only
    rw [volume_outerCover_sdiff hF h n0]
    exact (ENNReal.ofReal_lt_ofReal_iff (Rat.cast_pos.2 hε)).2 (Rat.cast_lt.2 l)

/-! ### Which sets are approximable -/

/-- An approximable set is bounded. -/
theorem Approximable.isBounded {A : Set Space} (a : Approximable A) : Bornology.IsBounded A :=
  (a.sandwiches 1 one_pos).isBounded.subset (a.sandwiches 1 one_pos).outer

/-- The boundary of an approximable set has volume zero. -/
theorem Approximable.volume_frontier {A : Set Space} (a : Approximable A) :
    volume (frontier A) = 0 := by
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun r hr _ => ?_) bot_le
  obtain ⟨ε, ε0, εr⟩ := exists_rat_btwn (NNReal.coe_pos.2 hr)
  have ε0 : 0 < ε := by exact_mod_cast ε0
  have s := a.sandwiches ε ε0
  have sub : frontier A ⊆ ((a.recipes ε).2.regular \ (a.recipes ε).1.regular) ∪
      frontier (a.recipes ε).1.regular := by
    rintro x ⟨c, i⟩
    by_cases m : x ∈ (a.recipes ε).1.regular
    · exact .inr ⟨subset_closure m, fun k => i (interior_mono s.inner k)⟩
    · exact .inl ⟨closure_minimal s.outer (Solid.isClosed_regular _) c, m⟩
  calc volume (frontier A) ≤ _ := measure_mono sub
    _ ≤ _ := measure_union_le _ _
    _ ≤ ENNReal.ofReal ε + 0 := add_le_add (a.gap_lt ε ε0).le
        (Solid.volume_frontier_regular s.lower.tame).le
    _ ≤ 0 + r := by
      rw [add_zero, zero_add, ← ENNReal.ofReal_coe_nnreal]
      exact ENNReal.ofReal_le_ofReal εr.le

/-- A box, seen as a set, is connected. -/
theorem Box.isPreconnected_points (b : Box) : IsPreconnected b.points := by
  refine Convex.isPreconnected fun x hx y hy s t hs ht e => ?_
  have k : ∀ {lo hi : ℚ} (i : Fin 3), (lo : ℝ) ≤ x i ∧ x i ≤ hi → (lo : ℝ) ≤ y i ∧ y i ≤ hi →
      (lo : ℝ) ≤ (s • x + t • y) i ∧ (s • x + t • y) i ≤ hi := fun i a b =>
    convex_Icc _ _ a b hs ht e
  exact ⟨k 0 hx.1 hy.1, k 1 hx.2.1 hy.2.1, k 2 hx.2.2 hy.2.2⟩

/-- A connected set that meets a set and is not in it meets its boundary. -/
theorem _root_.IsPreconnected.exists_mem_frontier {X : Type*} [TopologicalSpace X] {s t : Set X}
    (hs : IsPreconnected s) (h : (s ∩ t).Nonempty) (h' : ¬ s ⊆ t) : ∃ x ∈ s, x ∈ frontier t := by
  by_contra n
  push Not at n
  have o : ∀ x ∈ s, x ∈ interior t ∨ x ∈ (closure t)ᶜ := fun x hx => by
    by_contra c
    push Not at c
    exact n x hx ⟨not_notMem.1 c.2, c.1⟩
  obtain ⟨x, hx, xt⟩ := h
  obtain ⟨y, hy, yt⟩ := not_subset.1 h'
  obtain ⟨z, -, z1, z2⟩ := hs _ _ isOpen_interior isClosed_closure.isOpen_compl o
    ⟨x, hx, (o x hx).resolve_right fun c => c (subset_closure xt)⟩
    ⟨y, hy, (o y hy).resolve_left fun c => yt (interior_subset c)⟩
  exact z2 (subset_closure (interior_subset z1))

/-- The cube about the origin whose sides are `2 m` long. -/
def Box.about (m : ℚ) : Box := ⟨(-m, -m, -m), (m, m, m)⟩

theorem Box.strict_about {m : ℚ} (h : 0 < m) : (about m).Strict := by
  have : -m < m := by linarith
  exact ⟨this, this, this⟩

/-- A bounded set lies in a cube about the origin. -/
theorem exists_subset_about {A : Set Space} (h : Bornology.IsBounded A) :
    ∃ m : ℚ, 0 < m ∧ A ⊆ (Box.about m).points := by
  obtain ⟨r, r0, hr⟩ := h.subset_closedBall_lt 0 0
  obtain ⟨m, hm⟩ := exists_rat_gt r
  refine ⟨m, by exact_mod_cast r0.trans hm, fun x hx => ?_⟩
  have k : ∀ i, |x i| ≤ m := fun i => by
    have := PiLp.norm_apply_le x i
    rw [Real.norm_eq_abs] at this
    exact (this.trans (mem_closedBall_zero_iff.1 (hr hx))).trans hm.le
  have k' : ∀ i, ((-m : ℚ) : ℝ) ≤ x i ∧ x i ≤ m := fun i => by
    push_cast
    exact abs_le.1 (k i)
  exact ⟨k' 0, k' 1, k' 2⟩

/-- Two points of one cell are no further apart than three times its longest side. -/
theorem dist_le_of_mem_cell {m : ℚ} {n : ℕ} {k : ℕ × ℕ × ℕ} {x y : Space}
    (hx : x ∈ ((Box.about m).cell n k).points) (hy : y ∈ ((Box.about m).cell n k).points) :
    dist x y ≤ 6 * m / n := by
  have t : ∀ {i : Fin 3} {j : ℕ}, ((tick (-m) m n j : ℚ) : ℝ) ≤ x i ∧ x i ≤ tick (-m) m n (j + 1) →
      ((tick (-m) m n j : ℚ) : ℝ) ≤ y i ∧ y i ≤ tick (-m) m n (j + 1) →
      |x i - y i| ≤ 2 * m / n := fun {i j} a b => by
    rw [tick_succ] at a b
    push_cast at a b
    have : ((m : ℝ) - -m) / n = 2 * m / n := by ring
    rw [this] at a b
    exact abs_le.2 ⟨by linarith [a.1, b.2], by linarith [a.2, b.1]⟩
  have h0 := t hx.1 hy.1
  have h1 := t hx.2.1 hy.2.1
  have h2 := t hx.2.2 hy.2.2
  have d : 0 ≤ 2 * (m : ℝ) / n := (abs_nonneg _).trans h0
  have e : 6 * (m : ℝ) / n = 3 * (2 * m / n) := by ring
  rw [EuclideanSpace.dist_eq, e]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  simp only [Fin.sum_univ_three, Real.dist_eq]
  have q : ∀ {a : ℝ}, |a| ≤ 2 * m / n → |a| ^ 2 ≤ (2 * m / n) ^ 2 := fun h =>
    pow_le_pow_left₀ (abs_nonneg _) h 2
  nlinarith [q h0, q h1, q h2, sq_nonneg (2 * (m : ℝ) / n)]

open scoped Classical in
/-- For a bounded set whose boundary has volume zero, the cells of a fine enough cut of a cube that
lie in the set, and those that meet it, differ by a volume below any `ε > 0`. -/
theorem exists_cells {A : Set Space} {m : ℚ} (hA : A ⊆ (Box.about m).points)
    (h0 : volume (frontier A) = 0) {ε : ℝ} (hε : 0 < ε) : ∃ n, 0 < n ∧
      ∃ l l' : List (ℕ × ℕ × ℕ), (∀ k ∈ l, ((Box.about m).cell n k).points ⊆ A) ∧
        A ⊆ ⋃ k ∈ l', ((Box.about m).cell n k).points ∧
        volume ((⋃ k ∈ l', ((Box.about m).cell n k).points) \
          ⋃ k ∈ l, ((Box.about m).cell n k).points) < ENNReal.ofReal ε := by
  have c : IsCompact (frontier A) := Metric.isCompact_of_isClosed_isBounded isClosed_frontier
    (((Box.about m).isCompact_points.isBounded.subset hA).closure.subset frontier_subset_closure)
  have lim := (tendsto_measure_cthickening_of_isCompact (μ := volume) c).comp
    (tendsto_const_div_atTop_nhds_zero_nat (6 * (m : ℝ)))
  rw [h0] at lim
  obtain ⟨n, hn, n0⟩ := ((lim.eventually_lt_const (ENNReal.ofReal_pos.2 hε)).and
    (Filter.eventually_gt_atTop 0)).exists
  refine ⟨n, n0, (cellPlaces n).filter fun k => ((Box.about m).cell n k).points ⊆ A,
    (cellPlaces n).filter fun k => (((Box.about m).cell n k).points ∩ A).Nonempty,
    fun k hk => of_decide_eq_true (List.mem_filter.1 hk).2, fun x hx => ?_,
    (measure_mono ?_).trans_lt hn⟩
  · obtain ⟨k, hk, xk⟩ := Box.exists_cell n0 (hA hx)
    exact mem_iUnion₂.2 ⟨k, List.mem_filter.2 ⟨hk, decide_eq_true ⟨x, xk, hx⟩⟩, xk⟩
  · rintro x ⟨hx, no⟩
    obtain ⟨k, hk, xk⟩ := mem_iUnion₂.1 hx
    obtain ⟨p, q⟩ := List.mem_filter.1 hk
    obtain ⟨y, yk, hy⟩ := (Box.isPreconnected_points _).exists_mem_frontier (of_decide_eq_true q)
      fun s => no (mem_iUnion₂.2 ⟨k, List.mem_filter.2 ⟨p, decide_eq_true s⟩, xk⟩)
    exact mem_cthickening_of_dist_le x y _ _ hy (dist_le_of_mem_cell xk yk)

namespace Spec

theorem approximableIff_holds : approximableIff := by
  refine fun A => ⟨fun ⟨a⟩ => ⟨a.isBounded, a.volume_frontier⟩, fun ⟨b, h0⟩ => ?_⟩
  obtain ⟨m, m0, hm⟩ := exists_subset_about b
  have e : ∀ ε : ℚ, ∃ r : Solid × Solid, 0 < ε → r.1.Sandwiches r.2 A ∧
      MeasureTheory.volume (r.2.regular \ r.1.regular) < ENNReal.ofReal ε := by
    intro ε
    by_cases hε : 0 < ε
    · obtain ⟨n, n0, l, l', i, o, g⟩ := exists_cells hm h0 (Rat.cast_pos.2 hε)
      have r := Box.cover_represents (Box.strict_about m0) n0 l
      have r' := Box.cover_represents (Box.strict_about m0) n0 l'
      refine ⟨((Box.about m).cover n l, (Box.about m).cover n l'), fun _ =>
        ⟨r.sandwiches r' (isCompact_cells _).isBounded (iUnion₂_subset i) o, ?_⟩⟩
      rwa [r.regular_eq, r'.regular_eq]
    · exact ⟨(.unions [], .unions []), fun h => absurd h hε⟩
  choose r hr using e
  exact ⟨⟨r, fun ε h => (hr ε h).1, fun ε h => (hr ε h).2⟩⟩

theorem approximableRepresentable_holds : approximableRepresentable := fun _ ⟨r⟩ b =>
  ⟨.ofRepresentable r b⟩

theorem approximableConvex_holds : approximableConvex := fun A c b =>
  (approximableIff_holds A).2 ⟨b, c.addHaar_frontier _⟩

theorem approximableLevel_holds : approximableLevel := fun _ _ _ hF hT h h0 =>
  ⟨.ofFine hF hT h h0, fun _ hε => ⟨_, dite_eq_left hε⟩⟩

/-! ### Balls, cylinders and truncated cones -/

theorem ballSandwiches_holds : ballSandwiches := fun c ρ δ o r s ho hr hs r0 hd h1 h2 => by
  have d0 := dist_nonneg.trans hd
  refine (ballRepresents_holds o r ho hr r0).sandwiches
    (ballRepresents_holds o s ho hs (by linarith)) isBounded_closedBall
    (closedBall_subset_closedBall' ?_) (closedBall_subset_closedBall' (by linarith))
  rw [dist_comm]
  linarith

/-- With larger radii a truncated cone is larger. -/
theorem solidFrustum_mono (p q : Space) {r s r' s' : ℝ} (hr : r ≤ r') (hs : s ≤ s') :
    solidFrustum p q r s ⊆ solidFrustum p q r' s' := by
  rintro x ⟨⟨h0, h1⟩, h⟩
  refine ⟨⟨h0, h1⟩, h.trans ?_⟩
  have t0 : 0 ≤ inner ℝ (x - p) (q - p) / ‖q - p‖ ^ 2 := by positivity
  have t1 : inner ℝ (x - p) (q - p) / ‖q - p‖ ^ 2 ≤ 1 := div_le_one_of_le₀ h1 (sq_nonneg _)
  simp only [AffineMap.lineMap_apply_module, smul_eq_mul]
  nlinarith

/-- A truncated cone is bounded. -/
theorem isBounded_solidFrustum {p q : Space} (h : p ≠ q) (r s : ℝ) :
    Bornology.IsBounded (solidFrustum p q r s) := by
  rw [solidFrustum_eq_taper h]
  refine (isBounded_closedBall (x := p) (r := ‖q - p‖ + (|r| + |s|))).subset ?_
  rintro x ⟨t, ⟨t0, t1⟩, -, d⟩
  have a : dist (p + t • (q - p)) p ≤ ‖q - p‖ := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg t0]
    exact mul_le_of_le_one_left (norm_nonneg _) t1
  have b : r + t * (s - r) ≤ |r| + |s| := by
    nlinarith [le_abs_self r, le_abs_self s, abs_nonneg r, abs_nonneg s]
  exact (dist_triangle _ _ _).trans (by linarith)

theorem frustumSandwiches_holds : frustumSandwiches :=
  fun p q ρ σ r s r' s' hp hq hr hs hr' hs' n r0 s0 rs h1 h2 h3 h4 => by
    have u := frustumRepresents_holds p q r' s' hp hq hr' hs' n (by linarith) (by linarith)
      (by linarith)
    refine (frustumRepresents_holds p q r s hp hq hr hs n r0 s0 rs).sandwiches u ?_
      (solidFrustum_mono _ _ h1 h2) (solidFrustum_mono _ _ h3 h4)
    exact isBounded_solidFrustum n _ _

theorem cylinderSandwiches_holds : cylinderSandwiches :=
  fun p q ρ r s hp hq hr hs n r0 h1 h2 => by
    have u := cylinderRepresents_holds p q s hp hq hs n (by linarith)
    refine (cylinderRepresents_holds p q r hp hq hr n r0).sandwiches u ?_ ?_ ?_
    · rw [← solidFrustum_self]
      exact isBounded_solidFrustum n _ _
    all_goals
      rw [← solidFrustum_self, ← solidFrustum_self]
      exact solidFrustum_mono _ _ (by assumption) (by assumption)

end Spec

/-! ### Rational radii with a gap as small as asked -/

/-- Let outer sets shrink and inner sets grow, and let what lies in every outer set and in no inner
one have no volume. Then some outer set exceeds its inner one by a volume below any `ε > 0`. -/
theorem exists_volume_sdiff_lt {O I : ℕ → Set Space} (hO : Antitone O) (hI : Monotone I)
    (cO : ∀ k, IsClosed (O k)) (cI : ∀ k, IsClosed (I k)) (b : Bornology.IsBounded (O 0))
    (z : volume (⋂ k, O k \ I k) = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ k, volume (O k \ I k) < ENNReal.ofReal ε := by
  have lim := tendsto_measure_iInter_atTop (μ := volume) (s := fun k => O k \ I k)
    (fun k => ((cO k).measurableSet.diff (cI k).measurableSet).nullMeasurableSet)
    (fun _ _ l => sdiff_subset_sdiff (hO l) (hI l))
    ⟨0, ((measure_mono sdiff_subset).trans_lt b.measure_lt_top).ne⟩
  rw [z] at lim
  exact (lim.eventually_lt_const (ENNReal.ofReal_pos.2 hε)).exists

theorem Spec.ballGap_holds : Spec.ballGap := by
  intro c ρ ρ0 ε hε
  let u : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
  have ua : Antitone u := fun _ _ l => Nat.one_div_le_one_div l
  have u0 : ∀ k, 0 < u k := fun _ => Nat.one_div_pos_of_nat
  obtain ⟨k, hk⟩ := exists_volume_sdiff_lt (O := fun k => closedBall c (ρ + u k))
    (I := fun k => closedBall c (ρ - u k)) (fun _ _ l => closedBall_subset_closedBall (by
      linarith [ua l])) (fun _ _ l => closedBall_subset_closedBall (by linarith [ua l]))
    (fun _ => isClosed_closedBall) (fun _ => isClosed_closedBall) isBounded_closedBall (by
      refine measure_mono_null (fun x hx => ?_) (Measure.addHaar_sphere_of_ne_zero _ c ρ0.ne')
      have h : ∀ k, dist x c ≤ ρ + u k ∧ ρ - u k < dist x c := fun k =>
        ⟨(mem_iInter.1 hx k).1, not_le.1 (mem_iInter.1 hx k).2⟩
      have t : Filter.Tendsto u Filter.atTop (nhds 0) := tendsto_one_div_add_atTop_nhds_zero_nat
      refine le_antisymm (ge_of_tendsto' (by simpa using t.const_add ρ) fun k => (h k).1)
        (le_of_tendsto' (by simpa using t.const_sub ρ) fun k => (h k).2.le)) hε
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = min (u k) ρ / 6 := ⟨_, rfl⟩
  have δ0 : 0 < δ := hδ ▸ div_pos (lt_min (u0 k) ρ0) (by norm_num)
  have δu : 6 * δ ≤ u k := by linarith [min_le_left (u k) ρ]
  have δρ : 6 * δ ≤ ρ := by linarith [min_le_right (u k) ρ]
  have ex : ∀ i, ∃ q : ℚ, |c i - q| ≤ δ / 3 := fun i => by
    obtain ⟨q, h1, h2⟩ := exists_rat_btwn (show c i - δ / 3 < c i + δ / 3 by linarith)
    exact ⟨q, abs_le.2 ⟨by linarith, by linarith⟩⟩
  choose q hq using ex
  obtain ⟨r, r1, r2⟩ := exists_rat_btwn (show ρ - 2 * δ < ρ - δ by linarith)
  obtain ⟨s, s1, s2⟩ := exists_rat_btwn (show ρ + δ < ρ + 2 * δ by linarith)
  have f := Surd.fit_ofRat
  have d : dist c (vec (.ofRat (q 0)) (.ofRat (q 1)) (.ofRat (q 2))).toSpace ≤ δ := by
    rw [toSpace_vec_ofRat, EuclideanSpace.dist_eq]
    refine Real.sqrt_le_iff.2 ⟨δ0.le, ?_⟩
    simp only [Fin.sum_univ_three, Real.dist_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    have p : ∀ i, |c i - q i| ^ 2 ≤ (δ / 3) ^ 2 := fun i => pow_le_pow_left₀ (abs_nonneg _) (hq i) 2
    nlinarith [p 0, p 1, p 2]
  have fo : (vec (.ofRat (q 0)) (.ofRat (q 1)) (.ofRat (q 2))).Fit := ⟨f _, f _, f _⟩
  refine ⟨q 0, q 1, q 2, r, s, Spec.ballSandwiches_holds c ρ δ _ _ _ fo (f r) (f s) ?_ d ?_ ?_,
    (measure_mono ?_).trans_lt hk⟩
  · rw [Surd.val_ofRat]
    linarith
  · rw [Surd.val_ofRat]
    linarith
  · rw [Surd.val_ofRat]
    linarith
  · rw [(Spec.ballRepresents_holds _ _ fo (f r) (by rw [Surd.val_ofRat]; linarith)).regular_eq,
      (Spec.ballRepresents_holds _ _ fo (f s) (by rw [Surd.val_ofRat]; linarith)).regular_eq,
      Surd.val_ofRat, Surd.val_ofRat]
    exact sdiff_subset_sdiff (closedBall_subset_closedBall' (by rw [dist_comm]; linarith))
      (closedBall_subset_closedBall' (by linarith))

/-- The points whose distance from the axis is the radius at their height have no volume. -/
theorem volume_side_eq_zero {p q : Space} (h : p ≠ q) (ρ σ : ℝ) :
    volume {x | inner ℝ (x - p) (q - p) ∈ Icc 0 (‖q - p‖ ^ 2) ∧ infDist x line[ℝ, p, q] =
      AffineMap.lineMap ρ σ (inner ℝ (x - p) (q - p) / ‖q - p‖ ^ 2)} = 0 := by
  have cv : Convex ℝ (solidFrustum p q ρ σ) := by
    rw [Spec.solidFrustum_eq_taper h]
    exact convex_taper _ _ _ _
  have line : volume (line[ℝ, p, q] : Set Space) = 0 := by
    refine Measure.addHaar_affineSubspace _ _ fun e => ?_
    have c : Module.finrank ℝ (vectorSpan ℝ ({p, q} : Set Space)) = 3 := by
      rw [← direction_affineSpan, e, AffineSubspace.direction_top, finrank_top]
      simp
    have l := finrank_vectorSpan_insert_le_set ℝ {q} p
    rw [vectorSpan_singleton, finrank_bot] at l
    omega
  refine measure_mono_null (fun x ⟨hx, e⟩ => ?_)
    (measure_union_null (cv.addHaar_frontier volume) line)
  have n : ‖q - p‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 (sub_ne_zero.2 h.symm))
  obtain ⟨t, ht⟩ : ∃ t, t = inner ℝ (x - p) (q - p) / ‖q - p‖ ^ 2 := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F, F = p + t • (q - p) := ⟨_, rfl⟩
  have Fl : F ∈ line[ℝ, p, q] := by
    rw [hF, add_comm]
    exact AffineMap.lineMap_mem_affineSpan_pair t p q
  by_cases xF : x = F
  · exact .inr (xF ▸ Fl)
  refine .inl ⟨subset_closure ⟨hx, e.le⟩, fun i => ?_⟩
  have o : inner ℝ (x - F) (q - p) = 0 := by
    rw [hF, ← sub_sub, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, ht,
      div_mul_cancel₀ _ n, sub_self]
  -- Further from the axis at the same height the points are outside.
  have c : Filter.Tendsto (fun a : ℝ => x + a • (x - F)) (nhdsWithin 0 (Ioi 0)) (nhds x) := by
    have : ContinuousAt (fun a : ℝ => x + a • (x - F)) 0 := by fun_prop
    simpa using this.tendsto.mono_left nhdsWithin_le_nhds
  obtain ⟨a, ha, a0⟩ := ((c.eventually (mem_interior_iff_mem_nhds.1 i)).and
    self_mem_nhdsWithin).exists
  have a0 : 0 < a := a0
  have same : inner ℝ (x + a • (x - F) - p) (q - p) = inner ℝ (x - p) (q - p) := by
    rw [add_sub_right_comm, inner_add_left, real_inner_smul_left, o, mul_zero, add_zero]
  have k := ha.2
  rw [same, ← e, Spec.infDist_line h, Spec.infDist_line h, same, ← ht, ← hF, dist_eq_norm,
    dist_eq_norm, show x + a • (x - F) - F = (1 + a) • (x - F) by module, norm_smul,
    Real.norm_of_nonneg (by linarith)] at k
  nlinarith [norm_pos_iff.2 (sub_ne_zero.2 xF)]

theorem Spec.frustumGap_holds : Spec.frustumGap := by
  intro p q ρ σ hp hq n ρ0 σ0 ρσ ε hε
  let u : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
  have ua : Antitone u := fun _ _ l => Nat.one_div_le_one_div l
  have u0 : ∀ k, 0 < u k := fun _ => Nat.one_div_pos_of_nat
  have cl : ∀ r s, IsClosed (solidFrustum p.toSpace q.toSpace r s) := fun r s => by
    rw [Spec.solidFrustum_eq_taper n]
    exact isClosed_taper n r s
  obtain ⟨k, hk⟩ := exists_volume_sdiff_lt
    (O := fun k => solidFrustum p.toSpace q.toSpace (ρ + u k) (σ + u k))
    (I := fun k => solidFrustum p.toSpace q.toSpace (ρ - u k) (σ - u k))
    (fun _ _ l => Spec.solidFrustum_mono _ _ (by linarith [ua l]) (by linarith [ua l]))
    (fun _ _ l => Spec.solidFrustum_mono _ _ (by linarith [ua l]) (by linarith [ua l]))
    (fun _ => cl _ _) (fun _ => cl _ _) (Spec.isBounded_solidFrustum n _ _) (by
      refine measure_mono_null (fun x hx => ?_) (volume_side_eq_zero n ρ σ)
      have t : Filter.Tendsto u Filter.atTop (nhds 0) := tendsto_one_div_add_atTop_nhds_zero_nat
      have g := (mem_iInter.1 hx 0).1.1
      have sh : ∀ (v a : ℝ), AffineMap.lineMap (ρ + v) (σ + v) a =
          AffineMap.lineMap ρ σ a + v := fun v a => by
        simp only [AffineMap.lineMap_apply_module, smul_eq_mul]
        ring
      have h1 := fun k => (mem_iInter.1 hx k).1.2
      have h2 := fun k => not_le.1 fun l => (mem_iInter.1 hx k).2 ⟨g, l⟩
      simp only [sub_eq_add_neg ρ, sub_eq_add_neg σ, sh] at h1 h2
      refine ⟨g, le_antisymm (ge_of_tendsto' (by simpa using t.const_add _) h1)
        (le_of_tendsto' (by simpa using t.neg.const_add _) fun k => (h2 k).le)⟩) hε
  -- A rational radius a little below, or zero where the radius is.
  have below : ∀ {a : ℝ}, 0 ≤ a → ∃ r : ℚ, (0 : ℝ) ≤ r ∧ (r : ℝ) ≤ a ∧ a - u k ≤ r ∧
      (0 < a → (0 : ℝ) < r) := fun {a} a0 => by
    rcases a0.eq_or_lt with rfl | a0
    · exact ⟨0, by simp, by simp, by simpa using (u0 k).le, fun h => absurd h (lt_irrefl _)⟩
    · obtain ⟨r, h1, h2⟩ := exists_rat_btwn (max_lt a0 (sub_lt_self a (u0 k)))
      have h0 := (le_max_left _ _).trans_lt h1
      exact ⟨r, h0.le, h2.le, ((le_max_right _ _).trans_lt h1).le, fun _ => h0⟩
  obtain ⟨r, r0, r1, r2, r3⟩ := below ρ0
  obtain ⟨s, s0, s1, s2, s3⟩ := below σ0
  obtain ⟨r', a1, a2⟩ := exists_rat_btwn (lt_add_of_pos_right ρ (u0 k))
  obtain ⟨s', b1, b2⟩ := exists_rat_btwn (lt_add_of_pos_right σ (u0 k))
  have rs : (0 : ℝ) < r + s := by
    rcases ρ0.eq_or_lt with h | h
    · linarith [s3 (by linarith)]
    · linarith [r3 h]
  have f := Surd.fit_ofRat
  have v := Surd.val_ofRat
  refine ⟨r, s, r', s', Spec.frustumSandwiches_holds p q ρ σ _ _ _ _ hp hq (f r) (f s) (f r') (f s')
    n (by rwa [v]) (by rwa [v]) (by rwa [v, v]) (by rwa [v]) (by rwa [v]) (by rw [v]; exact a1.le)
    (by rw [v]; exact b1.le), (measure_mono ?_).trans_lt hk⟩
  rw [(Spec.frustumRepresents_holds p q _ _ hp hq (f r) (f s) n (by rwa [v]) (by rwa [v])
      (by rwa [v, v])).regular_eq,
    (Spec.frustumRepresents_holds p q _ _ hp hq (f r') (f s') n (by rw [v]; linarith)
      (by rw [v]; linarith) (by rw [v, v]; linarith)).regular_eq, v, v, v, v]
  exact sdiff_subset_sdiff (Spec.solidFrustum_mono _ _ a2.le b2.le)
    (Spec.solidFrustum_mono _ _ r2 s2)

/-! ### Polytopes -/

/-- The points of a half-space of the kernel. -/
theorem points_halfSpace (n : P3) (d : Surd) :
    (Solid.halfSpace n d).points = {x | inner ℝ n.toSpace x ≤ d.val} := by
  ext x
  simp only [Solid.halfSpace, Solid.points, Surf.points, List.mem_singleton, forall_eq,
    Bool.false_eq_true, ↓reduceIte, mem_ofPred_eq, inner_toSpace, Spec.sideAt_plane_nonpos]
  rfl

/-- A recipe cut by half-spaces keeps the conditions of the statements about recipes, and its points
are those of the recipe in all of the half-spaces. -/
theorem Solid.foldl_halfSpace {l : List (P3 × Surd)}
    (hl : ∀ h ∈ l, h.1.Fit ∧ h.2.Fit ∧ h.1.toSpace ≠ 0) :
    ∀ {s : Solid}, s.Represents s.regular →
      let t := l.foldl (fun s h => s ∩ .halfSpace h.1 h.2) s
      t.Represents t.regular ∧
        t.points = {x ∈ s.points | ∀ h ∈ l, inner ℝ h.1.toSpace x ≤ h.2.val} := by
  induction l with
  | nil => exact fun hs => ⟨hs, by simp⟩
  | cons a l ih =>
    intro s hs
    obtain ⟨fa, fd, na⟩ := hl a (List.mem_cons_self ..)
    have hf : (Solid.halfSpace a.1 a.2).Fit := by
      simp only [Solid.halfSpace, Solid.Fit, List.mem_singleton, forall_eq]
      exact ⟨fa, fd⟩
    have hp : (Solid.halfSpace a.1 a.2).Proper := by
      simp only [Solid.halfSpace, Solid.Proper, Solid.surfsOf, List.map_cons, List.map_nil,
        List.mem_singleton, forall_eq]
      exact na
    have hc : (s ∩ Solid.halfSpace a.1 a.2).Represents (s ∩ Solid.halfSpace a.1 a.2).regular := by
      refine ⟨⟨hs.fit, hf⟩, fun f h => (List.mem_append.1 h).elim (hs.proper f) (hp f),
        ⟨hs.boxed, Solid.halfSpace_boxed _ _⟩, ?_, ?_, rfl⟩
      · change (s.no <|> (Solid.halfSpace a.1 a.2).no) = none
        rw [hs.accepted, Solid.halfSpace, Solid.no_prim hf hp]
        rfl
      · change (s.bounded || (Solid.halfSpace a.1 a.2).bounded || _) = true
        rw [hs.bounded, Bool.true_or, Bool.true_or]
    obtain ⟨r, e⟩ := ih (fun h m => hl h (List.mem_cons_of_mem _ m)) hc
    refine ⟨r, e.trans ?_⟩
    have i : (s ∩ Solid.halfSpace a.1 a.2).points =
        s.points ∩ {x | inner ℝ a.1.toSpace x ≤ a.2.val} := by
      rw [← points_halfSpace]
      rfl
    rw [i]
    ext x
    simp only [mem_ofPred_eq, mem_inter_iff, List.forall_mem_cons, and_assoc]

/-- Where a set with interior points lies between two coordinates, the first is below the second. -/
theorem lt_of_subset_box {A : Set Space} {a b : Fin 3 → ℝ} (h : (interior A).Nonempty)
    (hA : A ⊆ WithLp.ofLp ⁻¹' Icc a b) (i : Fin 3) : a i < b i := by
  have o : IsOpenMap fun x : Space => x i :=
    (isOpenMap_eval i).comp (PiLp.homeomorph 2 fun _ : Fin 3 => ℝ).isOpenMap
  have s : (fun x : Space => x i) '' interior A ⊆ Icc (a i) (b i) := by
    rintro _ ⟨x, hx, rfl⟩
    have := hA (interior_subset hx)
    exact ⟨this.1 i, this.2 i⟩
  obtain ⟨y, hy⟩ := h.image fun x : Space => x i
  have := interior_maximal s (o _ isOpen_interior) hy
  rw [interior_Icc] at this
  exact this.1.trans this.2

theorem Spec.convexSandwiches_holds : Spec.convexSandwiches := by
  intro A P lo hi H cA kA hP sP hl hh hB hH
  have hu := Spec.hullRepresents_holds P (fun p m => (hP p m).1) sP
  have hin : convexHull ℝ (V3.toSpace '' {p | p ∈ P}) ⊆ A := by
    refine convexHull_min ?_ cA
    rintro _ ⟨p, m, rfl⟩
    exact (hP p m).2
  have hne : (interior A).Nonempty :=
    (interior_hull_nonempty (fun p m => (hP p m).1) sP).mono (interior_mono hin)
  have hb := Spec.boxRepresents_holds lo hi hl hh (lt_of_subset_box hne hB)
  obtain ⟨r, e⟩ := Solid.foldl_halfSpace (fun h m => ⟨(hH h m).1, (hH h m).2.1, (hH h m).2.2.1⟩)
    hb.self
  have pb : (Solid.block lo hi).points =
      (WithLp.ofLp : Space → R3) ⁻¹' Icc lo.toSpace.ofLp hi.toSpace.ofLp :=
    Solid.points_block lo hi hb.accepted
  have cb : IsCompact ((WithLp.ofLp : Space → R3) ⁻¹' Icc lo.toSpace.ofLp hi.toSpace.ofLp) :=
    (PiLp.homeomorph 2 fun _ : Fin 3 => ℝ).isCompact_preimage.2 isCompact_Icc
  have sub : A ⊆ (polytope lo hi H).points := by
    rw [polytope, e, pb]
    exact fun x hx => ⟨hB hx, fun h m => (hH h m).2.2.2 x hx⟩
  refine hu.sandwiches r (Solid.isBounded_regular ?_) hin ?_
  · change Bornology.IsBounded (polytope lo hi H).points
    rw [polytope, e, pb]
    exact cb.isBounded.subset fun x hx => hx.1
  · calc A = closure (interior A) := by
          rw [cA.closure_interior_eq_closure_of_nonempty_interior hne, kA.closure_eq]
      _ ⊆ _ := closure_mono (interior_mono sub)

/-! ### Points not in one plane -/

/-- Where the kernel finds no four points out of one plane, the points lie in one. -/
theorem exists_plane_of_not_solidly {l : List P3} (fit : ∀ x ∈ l, x.Fit)
    (h : Solid.solidly l = false) :
    ∃ (n : V3 ℝ) (d : ℝ), n.dot n ≠ 0 ∧ ∀ x ∈ l, n.dot x.real = d := by
  have one : (⟨1, 0, 0⟩ : V3 ℝ).dot ⟨1, 0, 0⟩ ≠ 0 := by simp [V3.dot]
  cases l with
  | nil => exact ⟨⟨1, 0, 0⟩, 0, one, fun _ h => nomatch h⟩
  | cons p l =>
  have fp := fit p (List.mem_cons_self ..)
  have fl : ∀ x ∈ l, x.Fit := fun x m => fit x (List.mem_cons_of_mem _ m)
  -- The kernel's comparison of two points is that of their numbers.
  have eq : ∀ {a b : P3}, a.Fit → b.Fit → ((a == b) = true ↔ a.real = b.real) := by
    rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ ha hb
    change (a == a' && (b == b' && c == c')) = true ↔ _
    rw [Bool.and_eq_true, Bool.and_eq_true, Surd.beq_spec ha.1 hb.1, Surd.beq_spec ha.2.1 hb.2.1,
      Surd.beq_spec ha.2.2 hb.2.2]
    simp only [V3.real, V3.mk.injEq]
  have fz : (vec 0 0 0).Fit := ⟨Surd.fit_ofRat 0, Surd.fit_ofRat 0, Surd.fit_ofRat 0⟩
  have rz : (vec 0 0 0).real = ⟨0, 0, 0⟩ := by
    simp [V3.real, vec, show (0 : Surd).val = 0 from Surd.val_nil]
  simp only [Solid.solidly] at h
  split at h
  · rename_i hq
    refine ⟨⟨1, 0, 0⟩, p.real.x, one, List.forall_mem_cons.2 ⟨by simp [V3.dot], fun x m => ?_⟩⟩
    have := List.find?_eq_none.1 hq x m
    simp only [bne, Bool.not_eq_true', Bool.not_eq_false] at this
    rw [(eq (fl x m) fp).1 this]
    simp [V3.dot]
  rename_i q hq
  have mq := List.mem_of_find?_eq_some hq
  have fq := fl q mq
  have nq : q.real ≠ p.real := fun e => by
    have := List.find?_some hq
    simp [bne, (eq fq fp).2 e] at this
  have cr : ∀ x ∈ l, ((q - p).cross (x - p)).real = (q.real - p.real).cross (x.real - p.real) :=
    fun x m => by
      rw [real_cross (fit_sub3 fq fp) (fit_sub3 (fl x m) fp), real_sub3, real_sub3]
  split at h
  · rename_i hr
    have z : ∀ x ∈ l, (q.real - p.real).cross (x.real - p.real) = ⟨0, 0, 0⟩ := fun x m => by
      have := List.find?_eq_none.1 hr x m
      simp only [Bool.not_eq_true', Bool.not_eq_false] at this
      rw [← cr x m, ← rz]
      exact (eq (fit_cross (fit_sub3 fq fp) (fit_sub3 (fl x m) fp)) fz).1 this
    by_cases c : q.real.x - p.real.x = 0 ∧ q.real.y - p.real.y = 0
    · have c' : q.real.z - p.real.z ≠ 0 := fun c' => nq (V3.ext' (sub_eq_zero.1 c.1)
        (sub_eq_zero.1 c.2) (sub_eq_zero.1 c'))
      refine ⟨⟨1, 0, 0⟩, p.real.x, one, List.forall_mem_cons.2 ⟨by simp [V3.dot], fun x m => ?_⟩⟩
      have k := congrArg V3.y (z x m)
      simp only [V3.cross, sub_x, sub_y, sub_z, c.1, zero_mul, sub_zero] at k
      have := (mul_eq_zero.1 k).resolve_left c'
      simp only [V3.dot, one_mul, zero_mul, add_zero]
      linarith
    · refine ⟨⟨q.real.y - p.real.y, -(q.real.x - p.real.x), 0⟩, _, fun e => c ?_,
        List.forall_mem_cons.2 ⟨rfl, fun x m => ?_⟩⟩
      · simp only [V3.dot] at e
        constructor <;> nlinarith [sq_nonneg (q.real.y - p.real.y), sq_nonneg (q.real.x - p.real.x)]
      · have k := congrArg V3.z (z x m)
        simp only [V3.cross, sub_x, sub_y, sub_z] at k
        simp only [V3.dot]
        linarith
  rename_i r hr
  have mr := List.mem_of_find?_eq_some hr
  have fr := fl r mr
  have fn := fit_cross (fit_sub3 fq fp) (fit_sub3 fr fp)
  refine ⟨((q - p).cross (r - p)).real, _, fun e => ?_, List.forall_mem_cons.2 ⟨rfl, fun x m => ?_⟩⟩
  · have := List.find?_some hr
    simp only [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, eq fn fz, rz] at this
    refine this ?_
    simp only [V3.dot] at e
    apply V3.ext' <;> nlinarith [sq_nonneg ((q - p).cross (r - p)).real.x,
      sq_nonneg ((q - p).cross (r - p)).real.y, sq_nonneg ((q - p).cross (r - p)).real.z]
  · have k : ((q - p).dot ((r - p).cross (x - p))).isZero = true := by
      have := List.any_eq_false.1 h x m
      simpa using this
    have fx := fl x m
    rw [Surd.isZero_spec (fit_dot (fit_sub3 fq fp) (fit_cross (fit_sub3 fr fp) (fit_sub3 fx fp))),
      real_dot (fit_sub3 fq fp) (fit_cross (fit_sub3 fr fp) (fit_sub3 fx fp)),
      real_cross (fit_sub3 fr fp) (fit_sub3 fx fp), real_sub3, real_sub3, real_sub3] at k
    rw [cr r mr]
    simp only [V3.dot, V3.cross, sub_x, sub_y, sub_z] at k ⊢
    linear_combination k

/-- The kernel finds four points out of one plane where the hull of the points has an interior. -/
theorem solidly_of_interior {l : List P3} (fit : ∀ x ∈ l, x.Fit)
    (h : (interior (convexHull ℝ (V3.toSpace '' {p | p ∈ l}))).Nonempty) :
    Solid.solidly l = true := by
  by_contra k
  obtain ⟨n, d, n0, hn⟩ := exists_plane_of_not_solidly fit (Bool.eq_false_iff.2 k)
  let N : Space := WithLp.toLp 2 ![n.x, n.y, n.z]
  have e : ∀ x : Space, inner ℝ N x = n.dot (coords x) := fun x => by
    simp only [N, V3.dot, coords, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply,
      conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  have N0 : innerSL ℝ N ≠ 0 := fun z => n0 (by
    have := (e N).symm.trans (congrArg (· N) z)
    simpa [N, coords] using this)
  have s : innerSL ℝ N '' interior (convexHull ℝ (V3.toSpace '' {p | p ∈ l})) ⊆ {d} := by
    rintro _ ⟨x, hx, rfl⟩
    refine convexHull_min ?_ ((convex_singleton d).linear_preimage (innerSL ℝ N).toLinearMap)
      (interior_subset hx)
    rintro _ ⟨p, m, rfl⟩
    exact (e p.toSpace).trans (hn p m)
  obtain ⟨y, hy⟩ := h.image (innerSL ℝ N)
  have := interior_maximal s ((innerSL ℝ N).isOpenMap_of_ne_zero N0 _ isOpen_interior) hy
  rwa [interior_singleton] at this

/-! ### Polytopes as close as asked -/

/-- The eight corners of a box. -/
def Box.corners (b : Box) : List P3 := do
  let x ← [b.lo.1, b.hi.1]
  let y ← [b.lo.2.1, b.hi.2.1]
  let z ← [b.lo.2.2, b.hi.2.2]
  return vec (.ofRat x) (.ofRat y) (.ofRat z)

theorem Box.mem_corners {b : Box} {p : P3} : p ∈ b.corners ↔ ∃ x ∈ [b.lo.1, b.hi.1],
    ∃ y ∈ [b.lo.2.1, b.hi.2.1], ∃ z ∈ [b.lo.2.2, b.hi.2.2],
      p = vec (.ofRat x) (.ofRat y) (.ofRat z) := by
  simp [corners, or_assoc]

/-- The corners of a box are points of it. -/
theorem Box.toSpace_mem_points {b : Box} (h : b.Right) {p : P3} (hp : p ∈ b.corners) :
    p.toSpace ∈ b.points := by
  obtain ⟨x, hx, y, hy, z, hz, rfl⟩ := mem_corners.1 hp
  rw [toSpace_vec_ofRat]
  have k : ∀ {lo hi t : ℚ}, lo ≤ hi → t ∈ [lo, hi] → (lo : ℝ) ≤ t ∧ (t : ℝ) ≤ hi := by
    intro lo hi t l m
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl
    exacts [⟨le_rfl, Rat.cast_le.2 l⟩, ⟨Rat.cast_le.2 l, le_rfl⟩]
  exact ⟨k h.1 hx, k h.2.1 hy, k h.2.2 hz⟩

/-- A box lies in every convex set that holds its corners. -/
theorem Box.points_subset {b : Box} {C : Set Space} (hC : Convex ℝ C)
    (h : ∀ p ∈ b.corners, p.toSpace ∈ C) : b.points ⊆ C := by
  -- A point between two points of `C` that differ in one coordinate is in `C`.
  have step : ∀ {lo hi t : ℝ} (u : ℝ → Space), (∀ a b s r : ℝ, a + b = 1 →
      a • u s + b • u r = u (a * s + b * r)) → u lo ∈ C → u hi ∈ C → lo ≤ t → t ≤ hi → u t ∈ C := by
    intro lo hi t u lin h0 h1 l1 l2
    obtain ⟨a, b, ha, hb, e, rfl⟩ := (Icc_subset_segment (𝕜 := ℝ) ⟨l1, l2⟩ : t ∈ segment ℝ lo hi)
    rw [smul_eq_mul, smul_eq_mul, ← lin a b lo hi e]
    exact hC h0 h1 ha hb e
  have c : ∀ x ∈ [b.lo.1, b.hi.1], ∀ y ∈ [b.lo.2.1, b.hi.2.1], ∀ z ∈ [b.lo.2.2, b.hi.2.2],
      (WithLp.toLp 2 ![(x : ℝ), y, z] : Space) ∈ C := fun x hx y hy z hz => by
    rw [← toSpace_vec_ofRat]
    exact h _ (mem_corners.2 ⟨x, hx, y, hy, z, hz, rfl⟩)
  rintro p ⟨⟨x0, x1⟩, ⟨y0, y1⟩, z0, z1⟩
  have e : p = WithLp.toLp 2 ![p 0, p 1, p 2] := by
    ext i
    fin_cases i <;> rfl
  have c1 : ∀ x ∈ [b.lo.1, b.hi.1], ∀ y ∈ [b.lo.2.1, b.hi.2.1],
      (WithLp.toLp 2 ![(x : ℝ), y, p 2] : Space) ∈ C := fun x hx y hy =>
    step (fun t => WithLp.toLp 2 ![(x : ℝ), y, t]) (fun a b s r e => by
      ext i
      fin_cases i <;> simp [← add_mul, e]) (c x hx y hy _ (by simp [ivs]))
        (c x hx y hy _ (by simp [ivs])) z0 z1
  have c2 : ∀ x ∈ [b.lo.1, b.hi.1], (WithLp.toLp 2 ![(x : ℝ), p 1, p 2] : Space) ∈ C :=
    fun x hx =>
    step (fun t => WithLp.toLp 2 ![(x : ℝ), t, p 2]) (fun a b s r e => by
      ext i
      fin_cases i <;> simp [← add_mul, e]) (c1 x hx _ (by simp [ivs])) (c1 x hx _ (by simp [ivs]))
        y0 y1
  rw [e]
  exact step (fun t => WithLp.toLp 2 ![t, p 1, p 2]) (fun a b s r e => by
    ext i
    fin_cases i <;> simp [← add_mul, e]) (c2 _ (by simp [ivs])) (c2 _ (by simp [ivs])) x0 x1

/-- A box with a length along each axis has interior points. -/
theorem Box.interior_points_nonempty {b : Box} (h : b.Strict) : (interior b.points).Nonempty := by
  rw [← closure_nonempty_iff, (block_represents h).closure_interior]
  exact ⟨_, corner_mem h.right⟩

/-- A point outside a closed bounded convex set that is not empty is cut off from it by a half-space
with rational numbers. -/
theorem exists_halfSpace {A : Set Space} (cA : Convex ℝ A) (kA : IsClosed A)
    (bA : Bornology.IsBounded A) (hA : A.Nonempty) {y : Space} (hy : y ∉ A) :
    ∃ h : P3 × Surd, (h.1.Fit ∧ h.2.Fit ∧ h.1.toSpace ≠ 0 ∧
      ∀ x ∈ A, inner ℝ h.1.toSpace x ≤ h.2.val) ∧ h.2.val < inner ℝ h.1.toSpace y := by
  obtain ⟨f, u, below, above⟩ := geometric_hahn_banach_closed_point cA kA hy
  obtain ⟨n, rfl⟩ := (InnerProductSpace.toDual ℝ Space).surjective f
  simp only [InnerProductSpace.toDual_apply_apply] at below above
  obtain ⟨R, R0, hR⟩ := (bA.insert y).subset_closedBall_lt 0 0
  have g0 : 0 < inner ℝ n y - u := sub_pos.2 above
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = (inner ℝ n y - u) / (12 * R) := ⟨_, rfl⟩
  have δ0 : 0 < δ := hδ ▸ by positivity
  have δR : 3 * δ * R = (inner ℝ n y - u) / 4 := by
    rw [hδ]
    field_simp
    ring
  have ex : ∀ i, ∃ q : ℚ, |(q : ℝ) - n i| ≤ δ := fun i => by
    obtain ⟨q, h1, h2⟩ := exists_rat_btwn (show n i - δ < n i + δ by linarith)
    exact ⟨q, abs_le.2 ⟨by linarith, by linarith⟩⟩
  choose q hq using ex
  obtain ⟨d, d1, d2⟩ := exists_rat_btwn
    (show u + (inner ℝ n y - u) / 4 < inner ℝ n y - (inner ℝ n y - u) / 4 by linarith)
  have near : ∀ x ∈ insert y A,
      |inner ℝ (vec (.ofRat (q 0)) (.ofRat (q 1)) (.ofRat (q 2))).toSpace x - inner ℝ n x| ≤
        (inner ℝ n y - u) / 4 := fun x hx => by
    have r : ∀ i, |x i| ≤ R := fun i => by
      have := PiLp.norm_apply_le x i
      rw [Real.norm_eq_abs] at this
      exact this.trans (mem_closedBall_zero_iff.1 (hR hx))
    have t : ∀ i, |((q i : ℝ) - n i) * x i| ≤ δ * R := fun i => by
      rw [abs_mul]
      exact mul_le_mul (hq i) (r i) (abs_nonneg _) δ0.le
    have e : inner ℝ (vec (.ofRat (q 0)) (.ofRat (q 1)) (.ofRat (q 2))).toSpace x - inner ℝ n x =
        ((q 0 : ℝ) - n 0) * x 0 + ((q 1 : ℝ) - n 1) * x 1 + ((q 2 : ℝ) - n 2) * x 2 := by
      rw [toSpace_vec_ofRat]
      simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    rw [e, ← δR]
    refine (abs_add_three _ _ _).trans ?_
    linarith [t 0, t 1, t 2]
  have cut : ∀ x ∈ A,
      inner ℝ (vec (.ofRat (q 0)) (.ofRat (q 1)) (.ofRat (q 2))).toSpace x ≤ d := fun x hx => by
    linarith [(abs_le.1 (near x (mem_insert_of_mem _ hx))).2, below x hx]
  have off : (d : ℝ) < inner ℝ (vec (.ofRat (q 0)) (.ofRat (q 1)) (.ofRat (q 2))).toSpace y := by
    linarith [(abs_le.1 (near y (mem_insert _ _))).1]
  refine ⟨(vec (.ofRat (q 0)) (.ofRat (q 1)) (.ofRat (q 2)), .ofRat d),
    ⟨⟨Surd.fit_ofRat _, Surd.fit_ofRat _, Surd.fit_ofRat _⟩, Surd.fit_ofRat _, fun z => ?_, ?_⟩, ?_⟩
  · obtain ⟨x, hx⟩ := hA
    have a := cut x hx
    rw [z, inner_zero_left] at a off
    linarith
  · simpa only [Surd.val_ofRat] using cut
  · simpa only [Surd.val_ofRat] using off

/-- A compact set that misses a compact convex set is cut off from it by finitely many
half-spaces. -/
theorem exists_halfSpaces {A C : Set Space} (cA : Convex ℝ A) (kA : IsCompact A)
    (hA : A.Nonempty) (hC : IsCompact C) (d : Disjoint C A) :
    ∃ H : List (P3 × Surd), (∀ h ∈ H, h.1.Fit ∧ h.2.Fit ∧ h.1.toSpace ≠ 0 ∧
      ∀ x ∈ A, inner ℝ h.1.toSpace x ≤ h.2.val) ∧
        ∀ y ∈ C, ∃ h ∈ H, h.2.val < inner ℝ h.1.toSpace y := by
  refine hC.induction_on (p := fun S => ∃ H : List (P3 × Surd), (∀ h ∈ H, h.1.Fit ∧ h.2.Fit ∧
    h.1.toSpace ≠ 0 ∧ ∀ x ∈ A, inner ℝ h.1.toSpace x ≤ h.2.val) ∧
      ∀ y ∈ S, ∃ h ∈ H, h.2.val < inner ℝ h.1.toSpace y) ⟨[], by simp, by simp⟩
    (fun S T i ⟨H, a, b⟩ => ⟨H, a, fun y hy => b y (i hy)⟩)
    (fun S T ⟨H, a, b⟩ ⟨K, a', b'⟩ => ⟨H ++ K, fun h m => (List.mem_append.1 m).elim (a h) (a' h),
      fun y hy => hy.elim (fun hy => ?_) fun hy => ?_⟩) fun y hy => ?_
  · obtain ⟨h, m, l⟩ := b y hy
    exact ⟨h, List.mem_append_left _ m, l⟩
  · obtain ⟨h, m, l⟩ := b' y hy
    exact ⟨h, List.mem_append_right _ m, l⟩
  · obtain ⟨h, a, l⟩ := exists_halfSpace cA kA.isClosed kA.isBounded hA (disjoint_left.1 d hy)
    refine ⟨{x | h.2.val < inner ℝ h.1.toSpace x}, mem_nhdsWithin_of_mem_nhds
      ((isOpen_lt continuous_const (by fun_prop)).mem_nhds l), [h], ?_, ?_⟩
    · simpa only [List.mem_singleton, forall_eq] using a
    · exact fun x hx => ⟨h, List.mem_singleton_self _, hx⟩

theorem Spec.convexPolytopes_holds : Spec.convexPolytopes := by
  intro A cA kA iA ε hε
  have fin : MeasureTheory.volume A ≠ ⊤ := kA.measure_lt_top.ne
  have pos : 0 < MeasureTheory.volume.real A :=
    ENNReal.toReal_pos ((isOpen_interior.measure_pos _ iA).trans_le
      (measure_mono interior_subset)).ne' fin
  obtain ⟨m, m0, hm⟩ := exists_subset_about kA.isBounded
  have hs := Box.strict_about m0
  -- The hull of the corners of small cubes in the set.
  obtain ⟨n, n0, l, l', i, o, g⟩ := exists_cells hm (cA.addHaar_frontier _)
    (lt_min (half_pos hε) pos)
  let P := l.flatMap fun k => ((Box.about m).cell n k).corners
  have hP : ∀ p ∈ P, p.Fit ∧ p.toSpace ∈ A := fun p hp => by
    obtain ⟨k, hk, hp⟩ := List.mem_flatMap.1 hp
    refine ⟨?_, i k hk (Box.toSpace_mem_points (hs.cell n0 k).right hp)⟩
    obtain ⟨x, -, y, -, z, -, rfl⟩ := Box.mem_corners.1 hp
    exact ⟨Surd.fit_ofRat _, Surd.fit_ofRat _, Surd.fit_ofRat _⟩
  have sub : ⋃ k ∈ l, ((Box.about m).cell n k).points ⊆
      convexHull ℝ (V3.toSpace '' {p | p ∈ P}) := iUnion₂_subset fun k hk =>
    Box.points_subset (convex_convexHull ℝ _) fun p hp =>
      subset_convexHull ℝ _ ⟨p, List.mem_flatMap.2 ⟨k, hk, hp⟩, rfl⟩
  have ne : l ≠ [] := by
    rintro rfl
    have := (measure_mono o).trans_lt (by
      simpa only [List.not_mem_nil, iUnion_of_empty, iUnion_empty, sdiff_empty] using g)
    rw [← ENNReal.ofReal_toReal fin] at this
    exact absurd this (not_lt.2 (ENNReal.ofReal_le_ofReal (min_le_right _ _)))
  have sP : Solid.solidly P = true := by
    refine solidly_of_interior (fun p m => (hP p m).1) ?_
    obtain ⟨k, hk⟩ := List.exists_mem_of_ne_nil l ne
    exact (Box.interior_points_nonempty (hs.cell n0 k)).mono (interior_mono fun x hx =>
      sub (mem_iUnion₂.2 ⟨k, hk, hx⟩))
  -- Half-spaces that leave out what a cube has outside an open set around the set.
  obtain ⟨U, AU, oU, hU⟩ := A.exists_isOpen_lt_add fin (ENNReal.ofReal_pos.2 (half_pos hε)).ne'
  obtain ⟨H, hH, cut⟩ := exists_halfSpaces cA kA (iA.mono interior_subset)
    (C := (Box.about m).points \ U) ((Box.about m).isCompact_points.diff oU)
    (disjoint_left.2 fun x hx hA => hx.2 (AU hA))
  let lo := vec (.ofRat (-m)) (.ofRat (-m)) (.ofRat (-m))
  let hi := vec (.ofRat m) (.ofRat m) (.ofRat m)
  have f := Surd.fit_ofRat
  have box : (Box.about m).points = WithLp.ofLp ⁻¹' Icc lo.toSpace.ofLp hi.toSpace.ofLp := by
    ext x
    simp only [Box.mem_points, Box.about, lo, hi, toSpace_vec_ofRat, mem_preimage, mem_Icc,
      Pi.le_def, Fin.forall_fin_succ, Fin.forall_fin_zero, Matrix.cons_val_zero,
      Matrix.cons_val_succ, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, and_true]
    tauto
  have s := Spec.convexSandwiches_holds A P lo hi H cA kA.isClosed hP sP ⟨f _, f _, f _⟩
    ⟨f _, f _, f _⟩ (box ▸ hm) hH
  refine ⟨P, lo, hi, H, fun p m => (hP p m).2, fun h m => (hH h m).2.2.2, s, ?_⟩
  have hb : (Box.about m).block.Represents (Box.about m).points := Box.block_represents hs
  have pt := (Solid.foldl_halfSpace (fun h m => ⟨(hH h m).1, (hH h m).2.1, (hH h m).2.2.1⟩)
    hb.self).2
  have pU : (polytope lo hi H).regular ⊆ U := by
    have pb : (Box.about m).block.points = (Box.about m).points := by
      rw [box]
      exact Solid.points_block lo hi hb.accepted
    have e : (polytope lo hi H).points =
        {x ∈ (Box.about m).points | ∀ h ∈ H, inner ℝ h.1.toSpace x ≤ h.2.val} := by
      rw [← pb]
      exact pt
    have cl : IsClosed (polytope lo hi H).points := by
      rw [e]
      change IsClosed ((Box.about m).points ∩ {x | ∀ h ∈ H, inner ℝ h.1.toSpace x ≤ h.2.val})
      refine (Box.about m).isCompact_points.isClosed.inter ?_
      simp only [ofPred_forall]
      exact isClosed_iInter fun h => isClosed_iInter fun _ =>
        isClosed_le (by fun_prop) continuous_const
    refine (Solid.regular_subset_points cl).trans fun x hx => ?_
    rw [e] at hx
    by_contra nU
    obtain ⟨h, m, l⟩ := cut x ⟨hx.1, nU⟩
    exact absurd (hx.2 h m) (not_le.2 l)
  have hu := Spec.hullRepresents_holds P (fun p m => (hP p m).1) sP
  have split : (polytope lo hi H).regular \ (Solid.hull P).regular ⊆ (U \ A) ∪
      ((⋃ k ∈ l', ((Box.about m).cell n k).points) \
        ⋃ k ∈ l, ((Box.about m).cell n k).points) := by
    rintro x ⟨h1, h2⟩
    rw [hu.regular_eq] at h2
    by_cases xA : x ∈ A
    · exact .inr ⟨o xA, fun h => h2 (sub h)⟩
    · exact .inl ⟨pU h1, xA⟩
  have gU : MeasureTheory.volume (U \ A) < ENNReal.ofReal (ε / 2) := by
    rw [measure_sdiff AU kA.measurableSet.nullMeasurableSet fin]
    exact ENNReal.sub_lt_of_lt_add (measure_mono AU) (by rwa [add_comm])
  calc MeasureTheory.volume _ ≤ _ := (measure_mono split).trans (measure_union_le _ _)
    _ < ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) :=
      ENNReal.add_lt_add gU (g.trans_le (ENNReal.ofReal_le_ofReal (min_le_left _ _)))
    _ = ENNReal.ofReal ε := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]

/-! ### Sets with no interior, and sets with no end -/

/-- The inner solid of a set with no interior points is empty. -/
theorem Solid.Sandwiches.regular_eq_empty {lo hi : Solid} {A : Set Space}
    (h : lo.Sandwiches hi A) (hA : interior A = ∅) : lo.regular = ∅ := by
  have e : interior lo.regular = ∅ := subset_empty_iff.1 (hA ▸ interior_mono h.inner)
  rw [← lo.closure_interior_regular, e, closure_empty]

/-- A point is approximable, though it has no recipe. -/
theorem nonempty_approximable_singleton (x : Space) : Nonempty (Approximable {x}) :=
  Spec.approximableConvex_holds _ (convex_singleton x) Bornology.isBounded_singleton

/-- A half-space is not approximable, as it is not bounded. -/
theorem isEmpty_approximable_halfSpace : IsEmpty (Approximable {x : Space | x 0 ≤ 0}) := by
  refine ⟨fun a => ?_⟩
  obtain ⟨m, m0, hm⟩ := exists_subset_about a.isBounded
  have k := hm (show (WithLp.toLp 2 ![-(m : ℝ) - 1, 0, 0] : Space) ∈ {x : Space | x 0 ≤ 0} by
    have : (0 : ℝ) < m := by exact_mod_cast m0
    simp only [mem_ofPred_eq, Matrix.cons_val_zero]
    linarith)
  have := (Box.mem_points.1 k).1.1
  simp only [Box.about, Matrix.cons_val_zero] at this
  push_cast at this
  linarith

/-! ### Examples with numbers -/

/-- The ball of radius `π` about the origin lies between two balls with rational radii. -/
theorem sandwiches_closedBall_pi :
    (Solid.ball (vec 0 0 0) (.ofRat (314159 / 100000))).Sandwiches
      (.ball (vec 0 0 0) (.ofRat (31416 / 10000))) (closedBall 0 Real.pi) := by
  have f := Surd.fit_ofRat
  have z : (vec 0 0 0).toSpace = 0 := by
    ext i
    fin_cases i <;> exact Surd.val_nil
  have h1 := Real.pi_gt_d6
  have h2 := Real.pi_lt_d6
  refine Spec.ballSandwiches_holds 0 Real.pi 0 _ _ _ ⟨f 0, f 0, f 0⟩ (f _) (f _) ?_ ?_ ?_ ?_
  · rw [Surd.val_ofRat]
    norm_num
  · rw [z, dist_self]
  all_goals
    rw [Surd.val_ofRat]
    push_cast
    linarith

/-- The volume of the ball of radius `π`, from the volumes of the two balls. -/
theorem volume_closedBall_pi : volume.real (closedBall (0 : Space) Real.pi) ∈
    Icc (12987 / 100 : ℝ) (12989 / 100) := by
  have f := Surd.fit_ofRat
  have h := sandwiches_closedBall_pi
  obtain ⟨l, u, t⟩ := Spec.sandwichVolume_holds _ _ _ h
  have v : ∀ q : ℚ, 0 < q → volume (Solid.ball (vec 0 0 0) (.ofRat q)).regular =
      ENNReal.ofReal (q ^ 3 * (Real.pi * 4 / 3)) := fun q hq => by
    have q0 : (0 : ℝ) < q := by exact_mod_cast hq
    rw [(Spec.ballRepresents_holds (vec 0 0 0) (.ofRat q) ⟨f 0, f 0, f 0⟩ (f _)
      (by rwa [Surd.val_ofRat])).regular_eq, Surd.val_ofRat,
      EuclideanSpace.volume_closedBall_fin_three, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_pow q0.le]
  have h1 := Real.pi_gt_d6
  have h2 := Real.pi_lt_d6
  have fin := (u.trans_lt t).ne
  rw [v _ (by norm_num)] at l
  rw [v _ (by norm_num)] at u
  constructor
  · refine le_trans ?_ ((ENNReal.ofReal_le_iff_le_toReal fin).1 l)
    push_cast
    linarith
  · refine (ENNReal.toReal_le_of_le_ofReal (by positivity) u).trans ?_
    push_cast
    linarith

/-- The unit ball of the norm with fourth powers. -/
def quarticBall : Set Space := {p | p 0 ^ 4 + p 1 ^ 4 + p 2 ^ 4 ≤ 1}

theorem convex_quarticBall : Convex ℝ quarticBall := by
  have c : ∀ i : Fin 3, ConvexOn ℝ univ fun p : Space => p i ^ 4 := fun i =>
    (Even.convexOn_pow (n := 4) (by decide)).comp_linearMap (EuclideanSpace.proj i).toLinearMap
  have := (((c 0).add (c 1)).add (c 2)).convex_le 1
  simpa [quarticBall] using this

/-- Six points on the axes and eight on the diagonals of `quarticBall`. -/
def quarticPoints : List P3 :=
  [vec 1 0 0, vec (-1) 0 0, vec 0 1 0, vec 0 (-1) 0, vec 0 0 1, vec 0 0 (-1)] ++
    (⟨(-3 / 4, -3 / 4, -3 / 4), (3 / 4, 3 / 4, 3 / 4)⟩ : Box).corners

/-- The half-spaces `± x ± y ± z ≤ 2.28`. -/
def quarticHalfSpaces : List (P3 × Surd) :=
  (⟨(-1, -1, -1), (1, 1, 1)⟩ : Box).corners.map fun n => (n, .ofRat (57 / 25))

/-- `quarticBall` lies between the hull of fourteen of its points and a cube with its corners cut
off. -/
theorem sandwiches_quarticBall : (Solid.hull quarticPoints).Sandwiches
    (polytope (vec (-1) (-1) (-1)) (vec 1 1 1) quarticHalfSpaces) quarticBall := by
  have f := Surd.fit_ofRat
  have o : (1 : Surd).val = 1 := Surd.val_one
  have z : (0 : Surd).val = 0 := Surd.val_nil
  have one : ∀ {a b c : ℝ}, a ^ 4 + b ^ 4 + c ^ 4 ≤ 1 → -1 ≤ a ∧ a ≤ 1 := fun {a b c} h => by
    have : a ^ 4 ≤ 1 := by nlinarith [sq_nonneg (b ^ 2), sq_nonneg (c ^ 2)]
    exact abs_le.1 ((pow_le_one_iff_of_nonneg (abs_nonneg a) (by norm_num : 4 ≠ 0)).1
      (by rwa [Even.pow_abs (by decide)]))
  -- The mean of three numbers is at most that of their fourth powers.
  have mean : ∀ {a b c : ℝ}, a ^ 4 + b ^ 4 + c ^ 4 ≤ 1 → a + b + c ≤ 57 / 25 := fun {a b c} h => by
    by_contra n
    have n := not_le.1 n
    have s1 : (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
      nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (a - c)]
    have s2 : (a ^ 2 + b ^ 2 + c ^ 2) ^ 2 ≤ 3 * (a ^ 4 + b ^ 4 + c ^ 4) := by
      nlinarith [sq_nonneg (a ^ 2 - b ^ 2), sq_nonneg (b ^ 2 - c ^ 2), sq_nonneg (a ^ 2 - c ^ 2)]
    have s3 : (57 / 25 : ℝ) ^ 2 < (a + b + c) ^ 2 := by nlinarith
    nlinarith
  refine Spec.convexSandwiches_holds _ _ _ _ _ convex_quarticBall ?_ ?_ (by decide +kernel)
    ⟨(Surd.neg_fit (f 1)).1, (Surd.neg_fit (f 1)).1, (Surd.neg_fit (f 1)).1⟩ ⟨f 1, f 1, f 1⟩ ?_ ?_
  · exact isClosed_le (by fun_prop) continuous_const
  · intro p hp
    rcases List.mem_append.1 hp with hp | hp
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;>
        refine ⟨⟨?_, ?_, ?_⟩, by norm_num [quarticBall, V3.toSpace, vec, o, z, Surd.val_neg]⟩ <;>
        first | exact f 0 | exact f 1 | exact (Surd.neg_fit (f 1)).1
    · obtain ⟨x, hx, y, hy, w, hw, rfl⟩ := Box.mem_corners.1 hp
      refine ⟨⟨f _, f _, f _⟩, ?_⟩
      have k : ∀ t ∈ [(-3 / 4 : ℚ), 3 / 4], (t : ℝ) ^ 4 = 81 / 256 := fun t ht => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl <;> norm_num
      rw [toSpace_vec_ofRat]
      change (x : ℝ) ^ 4 + (y : ℝ) ^ 4 + (w : ℝ) ^ 4 ≤ 1
      rw [k x hx, k y hy, k w hw]
      norm_num
  · intro p hp
    have hp : p 0 ^ 4 + p 1 ^ 4 + p 2 ^ 4 ≤ 1 := hp
    have h0 := one hp
    have h1 := one (a := p 1) (b := p 0) (c := p 2) (by linarith [hp])
    have h2 := one (a := p 2) (b := p 0) (c := p 1) (by linarith [hp])
    simp only [mem_preimage, mem_Icc, Pi.le_def, Fin.forall_fin_succ, Fin.forall_fin_zero,
      V3.toSpace, vec, Surd.val_neg, o, Matrix.cons_val_zero, Matrix.cons_val_succ,
      Fin.succ_zero_eq_one, Fin.succ_one_eq_two, and_true]
    exact ⟨⟨h0.1, h1.1, h2.1⟩, h0.2, h1.2, h2.2⟩
  · intro h hh
    obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hh
    obtain ⟨x, hx, y, hy, w, hw, rfl⟩ := Box.mem_corners.1 hn
    have k : ∀ t ∈ [(-1 : ℚ), 1], (t : ℝ) ^ 4 = 1 := fun t ht => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl <;> norm_num
    refine ⟨⟨f _, f _, f _⟩, f _, fun e => ?_, fun p hp => ?_⟩
    · rw [toSpace_vec_ofRat] at e
      have x0 : (x : ℝ) = 0 := congrArg (· 0) e
      have := k x hx
      rw [x0] at this
      norm_num at this
    · have := mean (a := x * p 0) (b := y * p 1) (c := w * p 2) (by
        rw [mul_pow, mul_pow, mul_pow, k x hx, k y hy, k w hw, one_mul, one_mul, one_mul]
        exact hp)
      dsimp only
      rw [toSpace_vec_ofRat, Surd.val_ofRat]
      simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      push_cast
      linarith

/-- `quarticOctant` is approximable by unions of cells. -/
theorem nonempty_approximable_quarticOctant : Nonempty (Approximable quarticOctant) := by
  have h := fine_quarticIv unitBox
  rw [← levelSet_quartic]
  refine ⟨.ofFine h.encloses h.tight (by decide +kernel) ?_⟩
  -- The surface is on the boundary of a convex set.
  refine measure_mono_null (fun p hp => ?_) (convex_quarticBall.addHaar_frontier volume)
  have e : p 0 ^ 4 + p 1 ^ 4 + p 2 ^ 4 = 1 := sub_eq_zero.1 hp.2
  refine ⟨subset_closure e.le, fun i => ?_⟩
  have c : Filter.Tendsto (fun t : ℝ => t • p) (nhdsWithin 1 (Ioi 1)) (nhds p) := by
    have : ContinuousAt (fun t : ℝ => t • p) 1 := by fun_prop
    simpa using this.tendsto.mono_left nhdsWithin_le_nhds
  obtain ⟨t, ht, t1⟩ := ((c.eventually (mem_interior_iff_mem_nhds.1 i)).and
    self_mem_nhdsWithin).exists
  have ht : (t * p 0) ^ 4 + (t * p 1) ^ 4 + (t * p 2) ^ 4 ≤ 1 := ht
  have t4 : 1 < t ^ 4 := one_lt_pow₀ t1 (by norm_num)
  have : t ^ 4 * (p 0 ^ 4 + p 1 ^ 4 + p 2 ^ 4) ≤ 1 := by
    simp only [mul_pow] at ht
    linarith
  rw [e] at this
  linarith

end LeanKernel
