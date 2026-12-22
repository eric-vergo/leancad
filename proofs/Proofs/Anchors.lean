import Proofs.Points
import Proofs.Regular
import Proofs.Tame
import Proofs.Primitives
import Proofs.Recipe
import Proofs.Cases

/-!
# Two parts that meet every condition

The statements of `Proofs/Meaning.lean` and the volume and area statements of `Proofs/Specs.lean`
have conditions: a recipe must be fit, proper, tame, inside its boxes and bounded, and the kernel
must give a report. A statement whose conditions no recipe meets says nothing. In this file we
prove that two parts meet all of them, and that for both the kernel reports the volume of the
regularized point set:

* `Anchor.unitBlock`, the block from `(0, 0, 0)` to `(1, 1, 1)`, of volume `1`;
* `Anchor.drilled`, the block from `(0, 0, 0)` to `(2, 2, 2)` with the ball of radius `1/2` about
  its centre removed, of volume `8 - π/6`.

The kernel's answers are computed by running the kernel inside Lean's proof checker
(`decide +kernel`). The volumes of the point sets are computed with Mathlib's measure.

## Main definitions

* `LeanKernel.Solid.area?`: the area that the kernel computes for a recipe.

## Main statements

* `LeanKernel.Solid.points_ball`: the point set of a ball is a closed ball of Euclidean space.
* `LeanKernel.Anchor.unitBlock_points`, `LeanKernel.Anchor.drilled_points`: the point sets of the
  two parts, from the statements of the block and of the ball.
* `LeanKernel.Anchor.unitBlock_meets`, `LeanKernel.Anchor.drilled_meets`: the two parts meet the
  conditions of `Spec.volume` and `Spec.area`, and the kernel reports a volume and an area for
  them, marked exact (`LeanKernel.Anchor.unitBlock_marked`, `LeanKernel.Anchor.drilled_marked`).
* `LeanKernel.Anchor.unitBlock_volume`, `LeanKernel.Anchor.drilled_volume`: what `Spec.volume`
  says of the two parts is true.
* `LeanKernel.Spec.notDegenerate_holds`: the statement `Spec.notDegenerate`.
* `LeanKernel.Anchor.unitBlock_placed`, `LeanKernel.Anchor.drilled_placed`: the two parts, with a
  square frame, meet the conditions of `Spec.placedSimilar`.

## Tags

specification, witness, vacuity, volume, block, ball
-/

open MeasureTheory Set

namespace LeanKernel

/-! ### Reading the kernel's report -/

/-- The area that the kernel computes for a recipe, where it gives a report with an area. -/
def Solid.area? (s : Solid) : Option Val := s.report.toOption.bind (·.area)

/-- The mark, the volume and the area of the report that the kernel gives for a recipe. -/
def Solid.marked? (s : Solid) : Option (Exactness × Val × Option Val) :=
  s.report.toOption.map fun r => (r.exactness, r.volume, r.area)

/-- A report with the mark, the volume and the area that the kernel computes. -/
theorem Solid.exists_marked {s : Solid} {m : Exactness} {v : Val} {a : Option Val}
    (h : s.marked? = some (m, v, a)) :
    ∃ r, s.report = .ok r ∧ r.exactness = m ∧ r.volume = v ∧ r.area = a := by
  unfold Solid.marked? at h
  cases e : s.report with
  | error _ => simp [e, Except.toOption] at h
  | ok r =>
    simp only [e, Except.toOption, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    exact ⟨r, rfl, h⟩

/-- The volume that the kernel computes, from the mark, the volume and the area. -/
theorem Solid.volume?_of_marked {s : Solid} {m : Exactness} {v : Val} {a : Option Val}
    (h : s.marked? = some (m, v, a)) : s.volume? = some v := by
  obtain ⟨r, hr, -, rfl, -⟩ := Solid.exists_marked h
  simp [Solid.volume?, hr, Except.toOption]

/-- The area that the kernel computes, from the mark, the volume and the area. -/
theorem Solid.area?_of_marked {s : Solid} {m : Exactness} {v : Val} {a : Option Val}
    (h : s.marked? = some (m, v, a)) : s.area? = a := by
  obtain ⟨r, hr, -, -, rfl⟩ := Solid.exists_marked h
  simp [Solid.area?, hr, Except.toOption]

/-- A report with the volume and the area that the kernel computes. -/
theorem Solid.exists_report {s : Solid} {v a : Val} (hv : s.volume? = some v)
    (ha : s.area? = some a) : ∃ r, s.report = .ok r ∧ r.volume = v ∧ r.area = some a := by
  unfold Solid.volume? at hv
  unfold Solid.area? at ha
  cases e : s.report with
  | error _ =>
    rw [e] at hv
    simp [Except.toOption] at hv
  | ok r =>
    rw [e] at hv ha
    simp only [Except.toOption, Option.map_some, Option.some.injEq] at hv
    exact ⟨r, rfl, hv, ha⟩

/-! ### The point set of a ball -/

/-- The point set of a ball that the kernel does not refuse is a closed ball of Euclidean
space. -/
theorem Solid.points_ball (c : P3) {r : Surd} (hr : r.Fit) (h : ¬ r.sign ≤ 0) :
    (Solid.ball c r).points = Metric.closedBall c.toSpace r.val := by
  have p := Solid.not_sign_le hr h
  ext x
  simp only [Solid.ball, h, ↓reduceIte, Solid.points, List.mem_singleton, forall_eq,
    Bool.false_eq_true, Surf.points, mem_ofPred_eq, Surf.sideAt_sphere, sign_nonpos_iff,
    sub_nonpos, Surd.val_mul hr.real hr.real, Metric.mem_closedBall, dist_eq_norm]
  rw [← sq, sq_le_sq₀ (norm_nonneg _) p.le]

/-- A box of coordinates is a bounded set of Euclidean space. -/
theorem isBounded_preimage_Icc (a b : R3) :
    Bornology.IsBounded ((WithLp.ofLp : Space → R3) ⁻¹' Icc a b) :=
  ((PiLp.homeomorph 2 (fun _ : Fin 3 => ℝ)).isCompact_preimage.2 isCompact_Icc).isBounded

namespace Anchor

private theorem val_zero : (0 : Surd).val = 0 := (Surd.val_ofRat ((0 : ℕ) : ℚ)).trans (by norm_num)
private theorem val_one : (1 : Surd).val = 1 := (Surd.val_ofRat ((1 : ℕ) : ℚ)).trans (by norm_num)
private theorem val_two : (2 : Surd).val = 2 := (Surd.val_ofRat ((2 : ℕ) : ℚ)).trans (by norm_num)

private theorem pt_vec (a : Surd) : Spec.pt (vec a a a) = fun _ => a.val := by
  ext i
  fin_cases i <;> rfl

/-- The points between two corners, as `Spec.block` writes them, are a box of coordinates. -/
private theorem setOf_between (a b : R3) : {x : R3 | ∀ i, a i ≤ x i ∧ x i ≤ b i} = Icc a b := by
  ext x
  simp only [mem_ofPred_eq, mem_Icc, Pi.le_def, forall_and]

/-- A computation whose result, read as an option, holds a value gives that value. -/
private theorem exists_ok {ε α : Type} {x : Except ε α} (h : x.toOption.isSome = true) :
    ∃ a, x = .ok a := by
  cases x with
  | error _ => simp [Except.toOption] at h
  | ok a => exact ⟨a, rfl⟩

/-- The numbers of the square frame by which the two parts are placed are fit. -/
private theorem frame_fit : (vec 1 2 3 : P3).Fit ∧ (vec 0 2 0 : P3).Fit ∧
    (vec (-2) 0 0 : P3).Fit ∧ (vec 0 0 2 : P3).Fit :=
  ⟨by fit, by fit, by fit, by fit⟩

/-! ### The unit block -/

/-- The unit block. -/
def unitBlock : Solid := Solid.block (vec 0 0 0) (vec 1 1 1)

theorem unitBlock_fit : unitBlock.Fit := by
  unfold unitBlock
  fit

theorem unitBlock_proper : unitBlock.Proper := Solid.block_proper _ _

theorem unitBlock_tame : unitBlock.Tame := Solid.block_tame _ _

theorem unitBlock_boxed : unitBlock.Boxed := by
  unfold unitBlock
  boxed

theorem unitBlock_flipped : unitBlock.flipped = [] := rfl

/-- The point set of the unit block is the points with every coordinate between `0` and `1`, by
the statement of the block (`Spec.block`). -/
theorem unitBlock_points : unitBlock.points = (WithLp.ofLp : Space → R3) ⁻¹' Icc 0 1 := by
  rw [Solid.points_eq_preimage_body, unitBlock]
  simp (disch := decide +kernel) only [Spec.block_holds (vec 0 0 0) (vec 1 1 1) (by fit) (by fit)
    (by simp [vec, val_zero, val_one]) (by simp [vec, val_zero, val_one])
    (by simp [vec, val_zero, val_one])]
  rw [setOf_between, pt_vec, pt_vec, val_zero, val_one]
  rfl

theorem unitBlock_bounded : Bornology.IsBounded unitBlock.points := by
  rw [unitBlock_points]
  exact isBounded_preimage_Icc _ _

/-- The regularized point set of the unit block has volume `1`. -/
theorem volume_unitBlock : volume unitBlock.regular = 1 := by
  rw [Spec.regularVolume_holds _ unitBlock_tame, unitBlock_points, volume_between]
  simp

/-- The kernel reports the volume `1` and the area `6` for the unit block, and marks them exact. -/
theorem unitBlock_marked : unitBlock.marked? = some (.exact, rat 1, some (rat 6)) := by decide +kernel

theorem unitBlock_volume? : unitBlock.volume? = some (rat 1) := Solid.volume?_of_marked unitBlock_marked

theorem unitBlock_area? : unitBlock.area? = some (rat 6) := Solid.area?_of_marked unitBlock_marked

/-- The unit block meets the conditions of `Spec.volume` and `Spec.area`, and the kernel reports
the volume `1` and the area `6` for it. The report is marked exact (`unitBlock_marked`). -/
theorem unitBlock_meets : unitBlock.Fit ∧ unitBlock.Proper ∧ unitBlock.Boxed ∧
    Bornology.IsBounded unitBlock.points ∧
    ∃ r a, unitBlock.report = .ok r ∧ r.area = some a ∧ r.volume.val = 1 ∧ a.val = 6 := by
  obtain ⟨r, hr, hv, ha⟩ := Solid.exists_report unitBlock_volume? unitBlock_area?
  refine ⟨unitBlock_fit, unitBlock_proper, unitBlock_boxed, unitBlock_bounded, r, _, hr, ha, ?_, ?_⟩
  · rw [hv, rat_val (by norm_num)]
    norm_num
  · rw [rat_val (by norm_num)]
    norm_num

/-- What `Spec.volume` says of the unit block is true. -/
theorem unitBlock_volume (r : Report) (h : unitBlock.report = .ok r) :
    0 ≤ r.volume.val ∧ volume unitBlock.regular = ENNReal.ofReal r.volume.val := by
  obtain ⟨r', a, hr', -, hv', -⟩ := unitBlock_meets.2.2.2.2
  obtain rfl : r' = r := Except.ok.inj (hr'.symm.trans h)
  rw [hv', volume_unitBlock]
  simp

/-- The unit block, with a square frame, meets the conditions of `Spec.placedSimilar`: the numbers
of the block and of the frame are fit, and the kernel places the block by the frame. -/
theorem unitBlock_placed : unitBlock.Fit ∧ (vec 1 2 3 : P3).Fit ∧ (vec 0 2 0 : P3).Fit ∧
    (vec (-2) 0 0 : P3).Fit ∧ (vec 0 0 2 : P3).Fit ∧
    ∃ s', unitBlock.placed (vec 1 2 3) (vec 0 2 0) (vec (-2) 0 0) (vec 0 0 2) = .ok s' :=
  ⟨unitBlock_fit, frame_fit.1, frame_fit.2.1, frame_fit.2.2.1, frame_fit.2.2.2,
    exists_ok (by decide +kernel)⟩

/-! ### A block with a ball removed -/

/-- The block from `(0, 0, 0)` to `(2, 2, 2)` with the ball of radius `1/2` about its centre
removed. -/
def drilled : Solid :=
  Solid.block (vec 0 0 0) (vec 2 2 2) \ Solid.ball (vec 1 1 1) (Surd.ofRat (1 / 2))

private theorem half_fit : (Surd.ofRat (1 / 2)).Fit := Surd.fit_ofRat _

private theorem half_sign : ¬ (Surd.ofRat (1 / 2)).sign ≤ 0 := by decide +kernel

theorem drilled_fit : drilled.Fit := by
  unfold drilled
  fit

theorem drilled_proper : drilled.Proper := fun f hf =>
  (List.mem_append.1 hf).elim (Solid.block_proper _ _ f) (Solid.ball_proper _ half_fit f)

theorem drilled_tame : drilled.Tame := fun f hf =>
  (List.mem_append.1 hf).elim (Solid.block_tame _ _ f) (Solid.ball_tame _ _ f)

theorem drilled_boxed : drilled.Boxed := by
  unfold drilled
  boxed

theorem drilled_flipped : drilled.flipped = [] := by
  simp only [drilled, Solid.ball, half_sign, ↓reduceIte]
  rfl

theorem drilled_points : drilled.points =
    ((WithLp.ofLp : Space → R3) ⁻¹' Icc 0 2) \
      Metric.closedBall (vec 1 1 1 : P3).toSpace (1 / 2) := by
  have e : drilled.points =
      (WithLp.ofLp : Space → R3) ⁻¹' (Solid.block (vec 0 0 0) (vec 2 2 2)).body \
        (Solid.ball (vec 1 1 1) (Surd.ofRat (1 / 2))).points := by
    rw [← Solid.points_eq_preimage_body]
    rfl
  rw [e]
  simp (disch := decide +kernel) only [Spec.block_holds (vec 0 0 0) (vec 2 2 2) (by fit) (by fit)
    (by simp [vec, val_zero, val_two]) (by simp [vec, val_zero, val_two])
    (by simp [vec, val_zero, val_two])]
  rw [setOf_between, pt_vec, pt_vec, val_zero, val_two, Solid.points_ball _ half_fit half_sign,
    Surd.val_ofRat]
  norm_num
  rfl

theorem drilled_bounded : Bornology.IsBounded drilled.points := by
  rw [drilled_points]
  exact (isBounded_preimage_Icc _ _).subset sdiff_subset

/-- The ball lies inside the block. -/
theorem closedBall_subset : Metric.closedBall (vec 1 1 1 : P3).toSpace (1 / 2) ⊆
    (WithLp.ofLp : Space → R3) ⁻¹' Icc 0 2 := by
  intro x hx
  rw [Metric.mem_closedBall, dist_eq_norm] at hx
  have c : ∀ i, (vec 1 1 1 : P3).toSpace i = 1 := fun i => by
    fin_cases i <;> simp [V3.toSpace, vec, val_one]
  have k : ∀ i, |x i - 1| ≤ 1 / 2 := fun i => by
    have := (PiLp.norm_apply_le (x - (vec 1 1 1 : P3).toSpace) i).trans hx
    rwa [PiLp.sub_apply, c, Real.norm_eq_abs] at this
  exact ⟨fun i => by have := abs_le.1 (k i); simp only [Pi.zero_apply]; linarith,
    fun i => by have := abs_le.1 (k i); simp only [Pi.ofNat_apply]; linarith⟩

/-- The regularized point set of the block with a ball removed has volume `8 - π/6`. -/
theorem volume_drilled : volume drilled.regular = ENNReal.ofReal (8 - Real.pi / 6) := by
  rw [Spec.regularVolume_holds _ drilled_tame, drilled_points,
    measure_sdiff closedBall_subset Metric.isClosed_closedBall.measurableSet.nullMeasurableSet
      (by rw [EuclideanSpace.volume_closedBall_fin_three]; finiteness),
    volume_between, EuclideanSpace.volume_closedBall_fin_three,
    ENNReal.ofReal_sub _ (by positivity)]
  congr 1
  · simp only [Pi.ofNat_apply, sub_zero, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [← ENNReal.ofReal_pow (by norm_num)]
    norm_num
  · rw [← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring

/-- The kernel reports the volume `8 - π/6` and the area `24 + π` for the block with a ball removed, and marks them
exact. -/
theorem drilled_marked : drilled.marked? =
    some (.exact, ⟨[(⟨0, [], []⟩, Surd.ofRat 8), (⟨1, [], []⟩, Surd.ofRat (-1 / 6))]⟩,
      some ⟨[(⟨0, [], []⟩, Surd.ofRat 24), (⟨1, [], []⟩, Surd.ofRat 1)]⟩) := by decide +kernel

theorem drilled_volume? : drilled.volume? =
    some ⟨[(⟨0, [], []⟩, Surd.ofRat 8), (⟨1, [], []⟩, Surd.ofRat (-1 / 6))]⟩ :=
  Solid.volume?_of_marked drilled_marked

theorem drilled_area? : drilled.area? =
    some ⟨[(⟨0, [], []⟩, Surd.ofRat 24), (⟨1, [], []⟩, Surd.ofRat 1)]⟩ :=
  Solid.area?_of_marked drilled_marked

/-- The block with a ball removed meets the conditions of `Spec.volume` and `Spec.area`, and the
kernel reports the volume `8 - π/6` and the area `24 + π` for it. The report is marked exact
(`drilled_marked`). -/
theorem drilled_meets : drilled.Fit ∧ drilled.Proper ∧ drilled.Boxed ∧
    Bornology.IsBounded drilled.points ∧
    ∃ r a, drilled.report = .ok r ∧ r.area = some a ∧ r.volume.val = 8 - Real.pi / 6 ∧
      a.val = 24 + Real.pi := by
  obtain ⟨r, hr, hv, ha⟩ := Solid.exists_report drilled_volume? drilled_area?
  refine ⟨drilled_fit, drilled_proper, drilled_boxed, drilled_bounded, r, _, hr, ha, ?_, ?_⟩
  · rw [hv]
    simp only [Val.val, Val.total, Val.Mono.val, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, List.prod_nil, Surd.val_ofRat]
    push_cast
    ring
  · simp only [Val.val, Val.total, Val.Mono.val, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, List.prod_nil, Surd.val_ofRat]
    push_cast
    ring

/-- The block with a ball removed, with a square frame, meets the conditions of
`Spec.placedSimilar`: the numbers of the recipe and of the frame are fit, and the kernel places
the recipe by the frame. -/
theorem drilled_placed : drilled.Fit ∧ (vec 1 2 3 : P3).Fit ∧ (vec 0 2 0 : P3).Fit ∧
    (vec (-2) 0 0 : P3).Fit ∧ (vec 0 0 2 : P3).Fit ∧
    ∃ s', drilled.placed (vec 1 2 3) (vec 0 2 0) (vec (-2) 0 0) (vec 0 0 2) = .ok s' :=
  ⟨drilled_fit, frame_fit.1, frame_fit.2.1, frame_fit.2.2.1, frame_fit.2.2.2,
    exists_ok (by decide +kernel)⟩

/-- What `Spec.volume` says of the block with a ball removed is true. -/
theorem drilled_volume (r : Report) (h : drilled.report = .ok r) :
    0 ≤ r.volume.val ∧ volume drilled.regular = ENNReal.ofReal r.volume.val := by
  obtain ⟨r', a, hr', -, hv', -⟩ := drilled_meets.2.2.2.2
  obtain rfl : r' = r := Except.ok.inj (hr'.symm.trans h)
  rw [hv', volume_drilled]
  refine ⟨?_, rfl⟩
  have := Real.pi_lt_four
  linarith

end Anchor

theorem Spec.notDegenerate_holds : Spec.notDegenerate := by
  obtain ⟨hf, hp, hb, hd, r, a, hr, -, hv, -⟩ := Anchor.unitBlock_meets
  obtain ⟨r', hr', m, -⟩ := Solid.exists_marked Anchor.unitBlock_marked
  obtain rfl : r' = r := Except.ok.inj (hr'.symm.trans hr)
  exact ⟨_, r', hf, hp, hb, hd, hr, m, by rw [hv]; norm_num, (Anchor.unitBlock_volume r' hr).2⟩

end LeanKernel
