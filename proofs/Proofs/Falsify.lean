import Proofs.Anchors
import Proofs.Kinds
import Proofs.Reported
import Proofs.ValSign

/-!
# Reports that contradict the volume statement

`Spec.volume` (`Proofs/Specs.lean`) and `Spec.sameMeaning` (`Proofs/Meaning.lean`) are goals, and the
kernel does not meet them: for three recipes of a block, a cone and a cylinder it reports volumes that
cannot be right. In this file we name the recipes, prove that they meet every condition of the two
statements, and prove what each report would refute.

**The step from the reports to `¬ Spec.volume` is not proved.** Each theorem `not_volume_of_…` about a
recipe has a hypothesis that a program returns `true`. Lean's evaluator finds that it does. Lean's proof
checker cannot run these reports, since each is marked `approximate`: a vertex was moved by a
floating-point tolerance (`Brep.settled`), which the proof checker does not compute. So
the refutation is evaluated, not proved.

## What the evaluator gives

`#eval` prints these volumes, all marked `approximate`.

| Recipe | Volume reported | What contradicts it |
|---|---|---|
| `rounded` | 3855.873407… | it lies in `roof`, whose volume is at most 3462.57 |
| `roofCorner` | -410.087826… | a volume is not negative |
| `cornerFirst` | 3855.873407… | the same set of points as `coneFirst` |
| `coneFirst` | 3327.651640… | the same set of points as `cornerFirst` |

## Main definitions

* `LeanKernel.Falsify.Conditions`: what `Spec.volume` asks of a recipe.
* `LeanKernel.Falsify.negative`, `LeanKernel.Falsify.below`, `LeanKernel.Falsify.above`: programs that find a
  negative volume, two volumes that differ, and a volume above the bounds of a recipe that holds the
  first.

## Main statements

* `LeanKernel.Falsify.not_volume_of_roofCorner`: if the volume reported for `roofCorner` is found negative,
  `Spec.volume` is false.
* `LeanKernel.Falsify.not_sameMeaning_of_orders`, `LeanKernel.Falsify.not_volume_of_orders`: if the volumes
  reported for `coneFirst` and `cornerFirst` are found to differ, both statements are false.
* `LeanKernel.Falsify.not_volume_of_rounded`: if the volume reported for `rounded` is found above the bounds
  on `roof`, `Spec.volume` is false.

## Tags

specification, counterexample, evaluation, volume, cone, cylinder
-/

open MeasureTheory Set

namespace LeanKernel.Falsify

/-! ### Reports that refute the statements -/

/-- The conditions of `Spec.volume` on a recipe: fit, proper, inside its boxes and bounded. -/
structure Conditions (s : Solid) : Prop where
  fit : s.Fit
  proper : s.Proper
  boxed : s.Boxed
  bounded : Bornology.IsBounded s.points

/-- Whether the kernel gives a report for `s` with a volume that it finds negative. -/
def negative (s : Solid) : Bool :=
  match s.report with
  | .ok r => r.volume.sign? == some (-1)
  | .error _ => false

/-- Whether the kernel gives reports for `s` and `t`, and the enclosure of the first volume lies below that
of the second. -/
def below (s t : Solid) : Bool :=
  match s.report, t.report with
  | .ok r, .ok r' => r.volume.enclose.hi < r'.volume.enclose.lo
  | _, _ => false

/-- Whether the kernel gives a report for `s` with a volume above the upper bound that `n` bisections
give on the volume of `t`. -/
def above (s t : Solid) (n : ℕ) : Bool :=
  match s.report, t.volumeBetween n with
  | .ok r, some b => b.2 < r.volume.enclose.lo
  | _, _ => false

/-- A volume found negative refutes the volume statement. -/
theorem not_volume_of_negative {s : Solid} (c : Conditions s) (h : negative s = true) :
    ¬ Spec.volume := by
  intro v
  unfold negative at h
  split at h
  · next r hr =>
    have k := Val.sign?_spec (beq_iff_eq.1 h)
    have n := (v s r c.fit c.proper c.boxed c.bounded hr).1
    rcases n.eq_or_lt with e | l
    · simp [← e] at k
    · simp [_root_.sign_pos l] at k
  · cases h

/-- Where the enclosures of two reports are found apart, the volumes differ. -/
theorem exists_lt_of_below {s t : Solid} (h : below s t = true) :
    ∃ r r', s.report = .ok r ∧ t.report = .ok r' ∧ r.volume.val < r'.volume.val := by
  unfold below at h
  split at h
  · next r r' hr hr' =>
    have a := (Val.enclose_spec (Solid.fit_of_report hr).2.1).2
    have b := (Val.enclose_spec (Solid.fit_of_report hr').2.1).1
    have l : ((r.volume.enclose.hi : ℚ) : ℝ) < r'.volume.enclose.lo := by
      exact_mod_cast of_decide_eq_true h
    exact ⟨r, r', hr, hr', a.trans_lt (l.trans_le b)⟩
  · cases h

/-- Two recipes with one regularized point set and volumes found to differ refute the statement that the
reports depend on the meaning only. -/
theorem not_sameMeaning_of_below {s t : Solid} (cs : Conditions s) (ct : Conditions t)
    (e : s.regular = t.regular) (h : below s t = true) : ¬ Spec.sameMeaning := by
  intro m
  obtain ⟨r, r', hr, hr', l⟩ := exists_lt_of_below h
  exact l.ne (m s t r r' cs.fit cs.proper cs.boxed cs.bounded ct.fit ct.proper ct.boxed ct.bounded
    hr hr' e).1

/-- Two recipes with one regularized point set and volumes found to differ refute the volume
statement. -/
theorem not_volume_of_below {s t : Solid} (cs : Conditions s) (ct : Conditions t)
    (e : s.regular = t.regular) (h : below s t = true) : ¬ Spec.volume := by
  intro v
  obtain ⟨r, r', hr, hr', l⟩ := exists_lt_of_below h
  have a := v s r cs.fit cs.proper cs.boxed cs.bounded hr
  have b := v t r' ct.fit ct.proper ct.boxed ct.bounded hr'
  exact l.ne ((ENNReal.ofReal_eq_ofReal_iff a.1 b.1).1 (a.2.symm.trans (e ▸ b.2)))

/-- A volume found above the bounds of a recipe that holds the first refutes the volume statement. -/
theorem not_volume_of_above {s t : Solid} {n : ℕ} (cs : Conditions s) (ct : Conditions t)
    (sub : s.points ⊆ t.points) (h : above s t n = true) : ¬ Spec.volume := by
  intro v
  unfold above at h
  split at h
  · next r b hr hb =>
    have a := v s r cs.fit cs.proper cs.boxed cs.bounded hr
    have lo := (Val.enclose_spec (Solid.fit_of_report hr).2.1).1
    have hi := (Solid.volumeBetween_spec ct.fit ct.boxed (lo := b.1) (hi := b.2) hb).2
    have l : ((b.2 : ℚ) : ℝ) < r.volume.enclose.lo := by exact_mod_cast of_decide_eq_true h
    have tame : s.Tame := cs.proper.tame cs.fit
    have m : volume.real s.points ≤ volume.real t.points :=
      measureReal_mono sub ct.bounded.measure_lt_top.ne
    have e : volume.real s.points = r.volume.val := by
      rw [measureReal_def, ← Spec.regularVolume_holds s tame, a.2, ENNReal.toReal_ofReal a.1]
    have k : volume.real t.points = volume.real t.body := by
      rw [measureReal_def, Solid.volume_points, measureReal_def]
    linarith
  · cases h

/-! ### The recipes -/

/-- The points below the cone with its tip at `(5, 5, 30)` that opens downwards, one across for each one
down. It goes on without end. -/
def cone : Solid := .prim [(.cone (vec 5 5 30) (vec 0 0 (-1)) 1, false)] none

/-- The block from `(0, 0, 0)` to `(10, 10, 40)`. -/
def tall : Solid := .block (vec 0 0 0) (vec 10 10 40)

/-- What rounding the block's vertical edge at the origin takes away: a square post without a
cylinder. -/
def corner : Solid := .diff (.block (vec 0 0 0) (vec 3 3 40)) (.cylinder (vec 3 3 0) (vec 3 3 40) 3)

/-- A block under a cone. -/
def roof : Solid := .inter tall cone

/-- The block under the cone, with one vertical edge rounded. -/
def rounded : Solid := .diff roof corner

/-- What the rounding takes away from the block under the cone. -/
def roofCorner : Solid := .inter roof corner

/-- The block with one vertical edge rounded, under the cone. It has the points of `rounded`. -/
def cornerFirst : Solid := .inter (.diff tall corner) cone

/-- The cone, and then the block with one vertical edge rounded. It has the points of `cornerFirst`. -/
def coneFirst : Solid := .inter cone (.diff tall corner)

/-! ### The recipes meet the conditions -/

/-- Being fit, proper and inside its boxes. An intersection or a difference of two such recipes is one
too. -/
private def Sound (s : Solid) : Prop := s.Fit ∧ s.Proper ∧ s.Boxed

private theorem Sound.inter {a b : Solid} (ha : Sound a) (hb : Sound b) : Sound (.inter a b) :=
  ⟨⟨ha.1, hb.1⟩, fun f hf => (List.mem_append.1 hf).elim (ha.2.1 f) (hb.2.1 f), ⟨ha.2.2, hb.2.2⟩⟩

private theorem Sound.diff {a b : Solid} (ha : Sound a) (hb : Sound b) : Sound (.diff a b) :=
  ⟨⟨ha.1, hb.1⟩, fun f hf => (List.mem_append.1 hf).elim (ha.2.1 f) (hb.2.1 f), ⟨ha.2.2, hb.2.2⟩⟩

private theorem Sound.conditions {s : Solid} (h : Sound s) (sub : s.points ⊆ tall.points)
    (b : Bornology.IsBounded tall.points) : Conditions s :=
  ⟨h.1, h.2.1, h.2.2, b.subset sub⟩

private theorem sound_tall : Sound tall :=
  ⟨by unfold tall; fit, Solid.block_proper _ _, by unfold tall; boxed⟩

private theorem sound_cone : Sound cone := by
  have o : (1 : Surd).val = 1 := Surd.val_ofRat 1
  refine ⟨?_, ?_, fun _ h => nomatch h⟩
  · simp only [cone, Solid.Fit, List.mem_singleton, forall_eq]
    exact ⟨by fit, by fit, by fit⟩
  · intro f hf
    simp only [cone, Solid.surfsOf, List.map_cons, List.map_nil, List.mem_singleton] at hf
    subst hf
    refine ⟨fun e => ?_, by rw [o]; exact one_pos⟩
    have k : (-1 : Surd).val = 0 := congrArg (· 2) e
    rw [Surd.val_neg, o] at k
    norm_num at k

private theorem sound_corner : Sound corner := by
  have h : corner.Fit := by unfold corner; exact ⟨by fit, by fit⟩
  have k : corner.no = none ∧ ∀ f ∈ corner.surfsOf, f.Tested := by decide +kernel
  exact ⟨h, Solid.proper_of_accepted h k.1 k.2, by unfold corner; boxed⟩

/-- The block is bounded. -/
theorem isBounded_tall : Bornology.IsBounded tall.points := by
  have h : tall.points = _ := block_points ![0, 0, 0] ![10, 10, 40] (by decide +kernel)
  rw [h]
  exact isBounded_preimage_Icc _ _

theorem roof_conditions : Conditions roof :=
  (sound_tall.inter sound_cone).conditions inter_subset_left isBounded_tall

theorem rounded_conditions : Conditions rounded :=
  ((sound_tall.inter sound_cone).diff sound_corner).conditions
    (sdiff_subset.trans inter_subset_left) isBounded_tall

theorem roofCorner_conditions : Conditions roofCorner :=
  ((sound_tall.inter sound_cone).inter sound_corner).conditions
    (inter_subset_left.trans inter_subset_left) isBounded_tall

theorem cornerFirst_conditions : Conditions cornerFirst :=
  ((sound_tall.diff sound_corner).inter sound_cone).conditions
    (inter_subset_left.trans sdiff_subset) isBounded_tall

theorem coneFirst_conditions : Conditions coneFirst :=
  (sound_cone.inter (sound_tall.diff sound_corner)).conditions
    (inter_subset_right.trans sdiff_subset) isBounded_tall

/-! ### What the reports would refute -/

/-- If the volume reported for `roofCorner` is found negative, `Spec.volume` is false. -/
theorem not_volume_of_roofCorner (h : negative roofCorner = true) : ¬ Spec.volume :=
  not_volume_of_negative roofCorner_conditions h

/-- `coneFirst` and `cornerFirst` have one regularized point set. -/
theorem regular_coneFirst : coneFirst.regular = cornerFirst.regular :=
  congrArg (fun s => closure (interior s)) (inter_comm _ _)

/-- If the volumes reported for `coneFirst` and `cornerFirst` are found to differ, `Spec.sameMeaning` is
false. -/
theorem not_sameMeaning_of_orders (h : below coneFirst cornerFirst = true) : ¬ Spec.sameMeaning :=
  not_sameMeaning_of_below coneFirst_conditions cornerFirst_conditions regular_coneFirst h

/-- If the volumes reported for `coneFirst` and `cornerFirst` are found to differ, `Spec.volume` is
false. -/
theorem not_volume_of_orders (h : below coneFirst cornerFirst = true) : ¬ Spec.volume :=
  not_volume_of_below coneFirst_conditions cornerFirst_conditions regular_coneFirst h

/-- If the volume reported for `rounded` is found above the bounds that six bisections give on `roof`,
`Spec.volume` is false. -/
theorem not_volume_of_rounded (h : above rounded roof 6 = true) : ¬ Spec.volume :=
  not_volume_of_above rounded_conditions roof_conditions sdiff_subset h

end LeanKernel.Falsify
