import Proofs.Cases
import Proofs.Kinds
import Proofs.Primitives
import Proofs.Regular
import Proofs.Tame
import Proofs.WellFormed

/-!
# Volumes of Boolean combinations of blocks

In this file we compute the volume of any recipe made from blocks with rational corners by union,
intersection and difference, and we prove that the number computed is the volume of the recipe's
point set and of its regularized point set. The computation does not use the boundary that the kernel
builds, so it is an independent check of the volume that the kernel reports.

The volume is found by sweeping. The faces of the blocks cut the first axis into intervals. Within
one of them the cross-section is always the same, a Boolean combination of rectangles, whose area
is found in the same way.

## What is proved of the kernel

`Spec.blocksDecided` says: if the kernel's report of a recipe holds the number that the sweep gives, then
that number is the volume of the recipe's regularized point set. Whether the two numbers agree is
decided by running the kernel in Lean's proof checker, which the tactic `block_volume` does. So each
theorem that the tactic proves is about one recipe.

That the kernel gives a report with the right volume for *every* recipe of the family is stated as
`Spec.blocksReport`. It is a goal: no theorem here proves it. It would need a proof about the code that
builds and measures a boundary of planes.

## The family

The kernel refuses a block with a side of no length, a block whose corners are in the other order
along an axis, and every recipe made with one. So the statements about the whole family have the
condition `s.no = none`, which excludes nothing else (`Solid.block_no`). A block that is turned or
scaled is not in the family, even where it is a box with rational corners again. The tactic
`block_volume` reads any recipe whose parts have the six sides of a block in the order in which
`Solid.block` writes them, so it also reads a block that is moved.

Notes are part of the family. A note can lower the mark of a report (`Report.exactness`) and changes
no number in it, so `Spec.blocksReport` claims the volume whatever the mark is, and `Spec.blocksExact`
says that only notes lower the mark.

## Main definitions

* `LeanKernel.Blocks`: a Boolean combination of boxes of any dimension, with rational corners.
* `LeanKernel.Blocks.volume`: its volume, computed by sweeping.
* `LeanKernel.Solid.OfBlocks`: the recipes made from blocks with rational corners.
* `LeanKernel.Solid.blocks?`: a recipe read as such a combination.
* `LeanKernel.Solid.VolumeIs`: the kernel reports a volume for a recipe, and it is the volume of the
  recipe's regularized point set.
* `LeanKernel.Solid.reportsVolume`: whether the report of a recipe holds the volume that the sweep
  gives.

## Main statements

* `LeanKernel.Spec.blocksSwept_holds`: the sweep gives the volume of a combination of boxes, in
  every dimension.
* `LeanKernel.Spec.blocksVolume_holds`: every recipe of the family can be read, and the sweep gives the
  volume of its regularized point set.
* `LeanKernel.Spec.blocksDecided_holds`: where the kernel reports the number that the sweep gives, it is
  the volume.
* `LeanKernel.Solid.VolumeIs.of_report`: then what `Spec.volume` says of the recipe holds, whatever the
  mark of the report.
* `LeanKernel.Solid.block_no`: a block with rational corners is refused just where the first corner is
  not below the second along every axis.

## Tags

volume, block, CSG, sweep, decision procedure
-/

open MeasureTheory Set
open scoped ENNReal

namespace LeanKernel

/-! ### Boolean combinations of boxes -/

/-- A Boolean combination of boxes of `n` dimensions with rational corners. -/
inductive Blocks (n : ℕ) where
  /-- No points. -/
  | empty
  /-- The points between the corners `lo` and `hi`, both included. -/
  | box (lo hi : Fin n → ℚ)
  | union (a b : Blocks n)
  | inter (a b : Blocks n)
  | diff (a b : Blocks n)

namespace Blocks

variable {n : ℕ}

/-- The point set of a combination of boxes. -/
def points : Blocks n → Set (Fin n → ℝ)
  | empty => ∅
  | box lo hi => Icc (fun i => (lo i : ℝ)) (fun i => (hi i : ℝ))
  | union a b => a.points ∪ b.points
  | inter a b => a.points ∩ b.points
  | diff a b => a.points \ b.points

/-- The union of two combinations, written without a part that has no points. -/
def or : Blocks n → Blocks n → Blocks n
  | empty, b => b
  | a, empty => a
  | a, b => union a b

/-- The intersection of two combinations, written without a part that has no points. -/
def and : Blocks n → Blocks n → Blocks n
  | empty, _ => empty
  | _, empty => empty
  | a, b => inter a b

/-- The difference of two combinations, written without a part that has no points. -/
def without : Blocks n → Blocks n → Blocks n
  | empty, _ => empty
  | a, empty => a
  | a, b => diff a b

/-- `t.slice x` is the cross-section of `t` where the first coordinate is `x`. -/
def slice (x : ℚ) : Blocks (n + 1) → Blocks n
  | empty => empty
  | box lo hi => if lo 0 ≤ x ∧ x ≤ hi 0 then box (Fin.tail lo) (Fin.tail hi) else empty
  | union a b => (a.slice x).or (b.slice x)
  | inter a b => (a.slice x).and (b.slice x)
  | diff a b => (a.slice x).without (b.slice x)

/-- The first coordinates of the corners of the boxes. -/
def cuts : Blocks (n + 1) → List ℚ
  | empty => []
  | box lo hi => [lo 0, hi 0]
  | union a b | inter a b | diff a b => a.cuts ++ b.cuts

/-- Whether a combination of boxes of no dimension holds the one point there is. -/
def full : Blocks 0 → Bool
  | empty => false
  | box _ _ => true
  | union a b => a.full || b.full
  | inter a b => a.full && b.full
  | diff a b => a.full && !b.full

/-- `sweep f l` is the sum over neighbours `a` and `b` in the list `l` of `b - a` times the value of
`f` halfway between them: the integral of `f`, where `f` is constant between neighbours. -/
def sweep (f : ℚ → ℚ) : List ℚ → ℚ
  | a :: b :: l => (b - a) * f ((a + b) / 2) + sweep f (b :: l)
  | _ => 0

/-- The volume of a combination of boxes, computed by sweeping along the first axis. -/
def volume : {n : ℕ} → Blocks n → ℚ
  | 0, t => if t.full then 1 else 0
  | _ + 1, t => sweep (fun x => volume (t.slice x)) (t.cuts.dedup.insertionSort (· ≤ ·))

end Blocks

/-! ### Recipes made from blocks -/

namespace Solid

/-- The point of the kernel with the given rational coordinates. -/
def corner (a : Fin 3 → ℚ) : P3 := vec (.ofRat (a 0)) (.ofRat (a 1)) (.ofRat (a 2))

/-- The recipes made from blocks with rational corners by union, intersection and difference, with
notes on any part. -/
inductive OfBlocks : Solid → Prop
  | block (lo hi : Fin 3 → ℚ) : OfBlocks (Solid.block (corner lo) (corner hi))
  | union {a b : Solid} (ha : a.OfBlocks) (hb : b.OfBlocks) : OfBlocks (.union a b)
  | inter {a b : Solid} (ha : a.OfBlocks) (hb : b.OfBlocks) : OfBlocks (.inter a b)
  | diff {a b : Solid} (ha : a.OfBlocks) (hb : b.OfBlocks) : OfBlocks (.diff a b)
  | note (n : Note) {s : Solid} (hs : s.OfBlocks) : OfBlocks (.note n s)

/-- The sides of a part read as the six faces of a block, in the order in which `Solid.block` writes
them. There is none where they are not that, or where a number is not rational. -/
def blockOf? : List (Surf × Bool) → Option (Blocks 3)
  | [(.plane a x', false), (.plane b y', false), (.plane c z', false), (.plane d x, false),
      (.plane e y, false), (.plane f z, false)] =>
    if a = vec 1 0 0 ∧ b = vec 0 1 0 ∧ c = vec 0 0 1 ∧
        d = vec (-1) 0 0 ∧ e = vec 0 (-1) 0 ∧ f = vec 0 0 (-1) then
      match x.rat?, y.rat?, z.rat?, x'.rat?, y'.rat?, z'.rat? with
      | some x, some y, some z, some x', some y', some z' => some (.box ![-x, -y, -z] ![x', y', z'])
      | _, _, _, _, _, _ => none
    else none
  | _ => none

/-- A recipe read as a Boolean combination of blocks with rational corners. There is none for any
other recipe, and for one with a refused part. -/
def blocks? : Solid → Option (Blocks 3)
  | .prim sides _ => blockOf? sides
  | .union a b => do return .union (← a.blocks?) (← b.blocks?)
  | .inter a b => do return .inter (← a.blocks?) (← b.blocks?)
  | .diff a b => do return .diff (← a.blocks?) (← b.blocks?)
  | .refused _ => none
  | .note _ s => s.blocks?

/-- The kernel gives a report for the recipe, the volume in it is the rational number `q`, and `q`
is the volume of the recipe's regularized point set, and of its point set. The volume of a set is
an extended nonnegative real, so the condition that `q` is not negative is stated. This says nothing of
the mark of the report, or of its area. -/
def VolumeIs (s : Solid) (q : ℚ) : Prop :=
  0 ≤ q ∧ (∃ r, s.report = .ok r ∧ r.volume.val = q) ∧
    volume s.regular = ENNReal.ofReal q ∧ volume s.points = ENNReal.ofReal q

/-- Whether the recipe is made from blocks, the sweep gives it the volume `q`, and the report of the
kernel holds that number, written as `rat q`. The comparison is of how the number is written, so where
this is `false`, the volume reported can still be `q`. -/
def reportsVolume (s : Solid) (q : ℚ) : Bool :=
  match s.blocks? with
  | none => false
  | some t => decide (t.volume = q) && match s.report with
    | .error _ => false
    | .ok r => decide (r.volume = rat q)

end Solid

/-! ### Statements -/

namespace Spec

/-- The sweep gives the volume of the point set, for boxes of every dimension. -/
def blocksSwept : Prop := ∀ (n : ℕ) (t : Blocks n),
  0 ≤ t.volume ∧ MeasureTheory.volume t.points = ENNReal.ofReal t.volume

/-- Every recipe made from blocks with rational corners that has no refused part can be read as a
combination of blocks, and the sweep gives the volume of its regularized point set and of its point
set. This says nothing about what the kernel reports. -/
def blocksVolume : Prop := ∀ s : Solid, s.OfBlocks → s.no = none →
  ∃ t, s.blocks? = some t ∧ 0 ≤ t.volume ∧
    MeasureTheory.volume s.regular = ENNReal.ofReal t.volume ∧
    MeasureTheory.volume s.points = ENNReal.ofReal t.volume

/-- Where the kernel's report holds the number that the sweep gives, that number is the volume of the
recipe's regularized point set. That the sweep is right is `blocksVolume`: what this adds is that the
kernel reports the volume. -/
def blocksDecided : Prop := ∀ (s : Solid) (q : ℚ), s.reportsVolume q = true → s.VolumeIs q

/-- The kernel gives a report with the right volume for every recipe made from blocks with rational
corners that has no refused part. This is a goal. -/
def blocksReport : Prop := ∀ s : Solid, s.OfBlocks → s.no = none → ∃ q, s.VolumeIs q

/-- The report of a recipe made from blocks with rational corners is as exact as the notes in the
recipe say, so it is exact where the recipe has no note. This is a goal. -/
def blocksExact : Prop := ∀ (s : Solid) (r : Report), s.OfBlocks → s.report = .ok r →
  r.exactness = s.exactness

end Spec

/-! ### The sweep gives the volume -/

namespace Blocks

variable {n : ℕ}

@[simp] theorem points_or (a b : Blocks n) : (a.or b).points = a.points ∪ b.points := by
  cases a <;> cases b <;> simp [or, points]

@[simp] theorem points_and (a b : Blocks n) : (a.and b).points = a.points ∩ b.points := by
  cases a <;> cases b <;> simp [and, points]

@[simp] theorem points_without (a b : Blocks n) : (a.without b).points = a.points \ b.points := by
  cases a <;> cases b <;> simp [without, points]

theorem measurableSet_points (t : Blocks n) : MeasurableSet t.points := by
  induction t with
  | empty => exact .empty
  | box lo hi => exact measurableSet_Icc
  | union a b ha hb => exact ha.union hb
  | inter a b ha hb => exact ha.inter hb
  | diff a b ha hb => exact ha.diff hb

theorem mem_box_cons {lo hi : Fin (n + 1) → ℚ} {x : ℝ} {p : Fin n → ℝ} :
    (Fin.cons x p : Fin (n + 1) → ℝ) ∈ (box lo hi).points ↔
      ((lo 0 : ℝ) ≤ x ∧ x ≤ hi 0) ∧ p ∈ (box (Fin.tail lo) (Fin.tail hi)).points := by
  simp only [points, mem_Icc, Pi.le_def, Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ, Fin.tail]
  tauto

/-- The cross-section at a real number is the one at a rational number that no cut separates from it. -/
theorem section_eq_slice (t : Blocks (n + 1)) {x : ℝ} {q : ℚ}
    (h : ∀ c ∈ t.cuts, ((c : ℝ) ≤ x ↔ c ≤ q) ∧ (x ≤ c ↔ q ≤ c)) :
    {p : Fin n → ℝ | (Fin.cons x p : Fin (n + 1) → ℝ) ∈ t.points} = (t.slice q).points := by
  induction t with
  | empty => simp [slice, points]
  | box lo hi =>
    ext p
    have h0 := (h (lo 0) (by simp [cuts])).1
    have h1 := (h (hi 0) (by simp [cuts])).2
    rw [mem_ofPred_eq, mem_box_cons, h0, h1, slice]
    split_ifs with k
    · exact and_iff_right k
    · simp [k, points]
  | union a b ha hb =>
    have ha := ha fun c hc => h c (List.mem_append_left _ hc)
    have hb := hb fun c hc => h c (List.mem_append_right _ hc)
    rw [slice, points_or, ← ha, ← hb]; rfl
  | inter a b ha hb =>
    have ha := ha fun c hc => h c (List.mem_append_left _ hc)
    have hb := hb fun c hc => h c (List.mem_append_right _ hc)
    rw [slice, points_and, ← ha, ← hb]; rfl
  | diff a b ha hb =>
    have ha := ha fun c hc => h c (List.mem_append_left _ hc)
    have hb := hb fun c hc => h c (List.mem_append_right _ hc)
    rw [slice, points_without, ← ha, ← hb]; rfl

/-- Before the first cut and after the last one, no point is in the combination. -/
theorem not_mem_points (t : Blocks (n + 1)) {x : ℝ} (p : Fin n → ℝ)
    (h : (∀ c ∈ t.cuts, x < (c : ℝ)) ∨ ∀ c ∈ t.cuts, (c : ℝ) < x) :
    (Fin.cons x p : Fin (n + 1) → ℝ) ∉ t.points := by
  induction t with
  | empty => exact notMem_empty _
  | box lo hi =>
    rw [mem_box_cons]
    rintro ⟨⟨h0, h1⟩, -⟩
    rcases h with h | h
    · exact (h (lo 0) (by simp [cuts])).not_ge h0
    · exact (h (hi 0) (by simp [cuts])).not_ge h1
  | union a b ha hb =>
    simp only [cuts, List.forall_mem_append] at h
    exact fun k => k.elim (ha (h.imp And.left And.left)) (hb (h.imp And.right And.right))
  | inter a b ha hb =>
    simp only [cuts, List.forall_mem_append] at h
    exact fun k => ha (h.imp And.left And.left) k.1
  | diff a b ha hb =>
    simp only [cuts, List.forall_mem_append] at h
    exact fun k => ha (h.imp And.left And.left) k.1

theorem sweep_nonneg {f : ℚ → ℚ} (hf : ∀ x, 0 ≤ f x) :
    ∀ {l : List ℚ}, l.Pairwise (· ≤ ·) → 0 ≤ sweep f l
  | [], _ => le_rfl
  | [_], _ => le_rfl
  | _ :: _ :: _, h => add_nonneg
      (mul_nonneg (sub_nonneg.2 (List.rel_of_pairwise_cons h List.mem_cons_self)) (hf _))
      (sweep_nonneg hf h.of_cons)

/-- The integral past the first cut of a function that is constant between neighbouring cuts and
zero after the last one is what the sweep gives. -/
theorem setLIntegral_eq_sweep {g : ℝ → ℝ≥0∞} {f : ℚ → ℚ} (hf : ∀ x, 0 ≤ f x) (l : List ℚ) (a : ℚ)
    (hl : (a :: l).Pairwise (· ≤ ·))
    (h : ∀ (x : ℝ) (q : ℚ), a < x → (∀ c ∈ a :: l, ((c : ℝ) ≤ x ↔ c ≤ q) ∧ (x ≤ c ↔ q ≤ c)) →
      g x = ENNReal.ofReal (f q))
    (hz : ∀ x : ℝ, (∀ c ∈ a :: l, (c : ℝ) < x) → g x = 0) :
    ∫⁻ x in Ioi (a : ℝ), g x = ENNReal.ofReal (sweep f (a :: l) : ℚ) := by
  induction l generalizing a with
  | nil =>
    rw [setLIntegral_congr_fun measurableSet_Ioi (g := fun _ => 0)
      fun x hx => hz x (by simpa using hx)]
    simp [sweep]
  | cons b l ih =>
    have ab : a ≤ b := List.rel_of_pairwise_cons hl List.mem_cons_self
    have ab' : (a : ℝ) ≤ b := by exact_mod_cast ab
    have hb : ∀ c ∈ b :: l, b ≤ c := fun c hc => by
      rcases List.mem_cons.1 hc with rfl | hc
      exacts [le_rfl, List.rel_of_pairwise_cons hl.of_cons hc]
    -- Between the first two cuts the function is constant.
    have first : ∫⁻ x in Ioc (a : ℝ) b, g x = ENNReal.ofReal ((b - a) * f ((a + b) / 2) : ℚ) := by
      rw [← setLIntegral_congr Ioo_ae_eq_Ioc, setLIntegral_congr_fun measurableSet_Ioo
        (g := fun _ => ENNReal.ofReal (f ((a + b) / 2))) fun x hx => h x _ hx.1 ?_, setLIntegral_const,
        Real.volume_Ioo, mul_comm, ← ENNReal.ofReal_mul (by linarith)]
      · push_cast; rfl
      · have lt : a < b := by exact_mod_cast hx.1.trans hx.2
        intro c hc
        rcases List.mem_cons.1 hc with rfl | hc
        · exact ⟨iff_of_true hx.1.le (by linarith),
            iff_of_false hx.1.not_ge (by rw [not_le]; linarith)⟩
        · have bc := hb c hc
          have bc' : (b : ℝ) ≤ c := by exact_mod_cast bc
          exact ⟨iff_of_false (hx.2.trans_le bc').not_ge (by rw [not_le]; linarith),
            iff_of_true (hx.2.le.trans bc') (by linarith)⟩
    -- Past the second cut the rest of the list decides.
    have rest := ih b hl.of_cons (fun x q bx k => ?_) fun x k => ?_
    · rw [← Ioc_union_Ioi_eq_Ioi ab', lintegral_union measurableSet_Ioi
        (Ioc_disjoint_Ioi le_rfl), first, rest, sweep, ← ENNReal.ofReal_add]
      · push_cast; rfl
      · exact_mod_cast mul_nonneg (sub_nonneg.2 ab) (hf _)
      · exact_mod_cast sweep_nonneg hf hl.of_cons
    · refine h x q (ab'.trans_lt bx) fun c hc => ?_
      rcases List.mem_cons.1 hc with rfl | hc
      · have kb := k b List.mem_cons_self
        have bq : b < q := by
          refine lt_of_le_of_ne (kb.1.1 bx.le) fun e => ?_
          exact bx.not_ge (kb.2.2 e.ge)
        exact ⟨iff_of_true (ab'.trans bx.le) (ab.trans bq.le),
          iff_of_false (ab'.trans_lt bx).not_ge (ab.trans_lt bq).not_ge⟩
      · exact k c hc
    · refine hz x fun c hc => ?_
      rcases List.mem_cons.1 hc with rfl | hc
      exacts [ab'.trans_lt (k b List.mem_cons_self), k c hc]

end Blocks

theorem Spec.blocksSwept_holds : Spec.blocksSwept := by
  intro n
  induction n with
  | zero =>
    intro t
    have e : ∀ p, p ∈ t.points ↔ t.full = true := fun p => by
      induction t with
      | empty => simp [Blocks.points, Blocks.full]
      | box lo hi => simp [Blocks.points, Blocks.full]
      | union a b ha hb => simp [Blocks.points, Blocks.full, ha, hb]
      | inter a b ha hb => simp [Blocks.points, Blocks.full, ha, hb]
      | diff a b ha hb => simp [Blocks.points, Blocks.full, ha, hb]
    rw [Blocks.volume]
    split_ifs with h
    · rw [eq_univ_of_forall fun p => (e p).2 h, volume_pi, Measure.pi_of_empty]
      simp
    · rw [eq_empty_of_forall_notMem fun p => mt (e p).1 h]
      simp
  | succ n ih =>
    intro t
    have pos : ∀ x : ℚ, 0 ≤ (t.slice x).volume := fun x => (ih _).1
    set l := t.cuts.dedup.insertionSort (· ≤ ·) with hl
    have sorted : l.Pairwise (· ≤ ·) := List.pairwise_insertionSort _ _
    have mem : ∀ c, c ∈ t.cuts ↔ c ∈ l := fun c => by simp [hl]
    refine ⟨Blocks.sweep_nonneg pos sorted, ?_⟩
    rw [Slices.volume_eq_lintegral_cons t.measurableSet_points, Blocks.volume, ← hl]
    have out : ∀ x : ℝ, (∀ c ∈ l, x < (c : ℝ)) ∨ (∀ c ∈ l, (c : ℝ) < x) →
        MeasureTheory.volume {p : Fin n → ℝ | (Fin.cons x p : Fin (n + 1) → ℝ) ∈ t.points} = 0 := by
      intro x h
      simp only [← mem] at h
      exact measure_mono_null (fun p hp => t.not_mem_points p h hp) measure_empty
    clear_value l
    match l, sorted, mem, out with
    | [], _, _, out => simp [out, Blocks.sweep]
    | a :: l, sorted, mem, out =>
      rw [← Blocks.setLIntegral_eq_sweep pos l a sorted
        (g := fun x => MeasureTheory.volume {p : Fin n → ℝ | (Fin.cons x p : Fin (n + 1) → ℝ) ∈ t.points})
        (fun x q _ h => ?_) fun x h => out x (.inr h)]
      · rw [← lintegral_add_compl _ (measurableSet_Ioi (a := (a : ℝ))), compl_Ioi,
          ← setLIntegral_congr Iio_ae_eq_Iic, setLIntegral_congr_fun measurableSet_Iio
            (g := fun _ => 0) fun x hx => out x (.inl fun c hc => ?_)]
        · simp
        · rcases List.mem_cons.1 hc with rfl | hc
          · exact hx
          · exact hx.trans_le (Rat.cast_le.2 (List.rel_of_pairwise_cons sorted hc))
      · rw [t.section_eq_slice fun c hc => h c ((mem c).1 hc), (ih _).2]

/-! ### Reading a recipe -/

namespace Solid

/-- The sides that read as a block: the six planes of a block, whose offsets are rational. -/
theorem exists_of_blockOf? {sides : List (Surf × Bool)} {t : Blocks 3} (h : blockOf? sides = some t) :
    ∃ (x y z x' y' z' : Surd) (lo hi : Fin 3 → ℚ), t = .box lo hi ∧
      sides = [(.plane (vec 1 0 0) x', false), (.plane (vec 0 1 0) y', false),
        (.plane (vec 0 0 1) z', false), (.plane (vec (-1) 0 0) x, false),
        (.plane (vec 0 (-1) 0) y, false), (.plane (vec 0 0 (-1)) z, false)] ∧
      x.val = -(lo 0 : ℝ) ∧ y.val = -(lo 1 : ℝ) ∧ z.val = -(lo 2 : ℝ) ∧
      x'.val = (hi 0 : ℝ) ∧ y'.val = (hi 1 : ℝ) ∧ z'.val = (hi 2 : ℝ) := by
  unfold blockOf? at h
  split at h
  · split_ifs at h with n
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := n
    split at h
    · obtain rfl := Option.some.inj h
      refine ⟨_, _, _, _, _, _, _, _, rfl, rfl, ?_⟩
      rename_i hx hy hz hx' hy' hz'
      rw [Surd.rat_spec hx, Surd.rat_spec hy, Surd.rat_spec hz, Surd.rat_spec hx', Surd.rat_spec hy',
        Surd.rat_spec hz']
      simp
    · cases h
  · cases h

/-- A part that reads as a block has the points of the block. -/
theorem points_of_blockOf? {sides : List (Surf × Bool)} {t : Blocks 3} (h : blockOf? sides = some t)
    (box : Option Box) :
    (Solid.prim sides box).points = (WithLp.ofLp : Space → Fin 3 → ℝ) ⁻¹' t.points := by
  obtain ⟨x, y, z, x', y', z', lo, hi, rfl, rfl, hx, hy, hz, hx', hy', hz'⟩ := exists_of_blockOf? h
  have o : (1 : Surd).val = 1 := Surd.val_ofRat 1
  have k : (0 : Surd).val = 0 := Surd.val_ofRat 0
  ext p
  simp only [Solid.points, Surf.points, List.forall_mem_cons, List.not_mem_nil, false_imp_iff,
    implies_true, and_true, Bool.false_eq_true, ↓reduceIte, mem_ofPred_eq, Spec.sideAt_plane_nonpos,
    vec, V3.of, V3.dot, coords, Arith.of, o, k, Surd.val_neg, one_mul, zero_mul, add_zero, zero_add,
    neg_one_mul, hx, hy, hz, hx', hy', hz', neg_le_neg_iff, Blocks.points, mem_preimage, mem_Icc,
    Pi.le_def, Fin.forall_fin_succ, Fin.forall_fin_zero]
  simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  tauto

/-- A part that reads as a block is tame. -/
theorem tame_of_blockOf? {sides : List (Surf × Bool)} {t : Blocks 3} (h : blockOf? sides = some t)
    (box : Option Box) : (Solid.prim sides box).Tame := by
  obtain ⟨x, y, z, x', y', z', -, -, -, rfl, -⟩ := exists_of_blockOf? h
  have o : (1 : Surd).val ≠ 0 := by
    rw [show (1 : Surd).val = 1 from Surd.val_ofRat 1]
    norm_num
  have m : (-1 : Surd).val ≠ 0 := by
    rw [Surd.val_neg]
    exact neg_ne_zero.2 o
  intro f hf
  simp only [Solid.surfsOf, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl <;> refine Surf.tame_plane _ ?_
  exacts [fun e => o (congrArg (· 0) e), fun e => o (congrArg (· 1) e), fun e => o (congrArg (· 2) e),
    fun e => m (congrArg (· 0) e), fun e => m (congrArg (· 1) e), fun e => m (congrArg (· 2) e)]

/-- Two parts that are read one after the other are both read. -/
private theorem exists_of_bind {a b : Option (Blocks 3)} {op : Blocks 3 → Blocks 3 → Blocks 3}
    {t : Blocks 3} (h : (do return op (← a) (← b)) = some t) :
    ∃ u v, a = some u ∧ b = some v ∧ t = op u v := by
  cases a <;> cases b <;> simp_all

/-- A recipe that reads as a combination of blocks has its points, and is tame. -/
theorem points_of_blocks? {s : Solid} {t : Blocks 3} (h : s.blocks? = some t) :
    s.points = (WithLp.ofLp : Space → Fin 3 → ℝ) ⁻¹' t.points ∧ s.Tame := by
  induction s generalizing t with
  | prim _ box => exact ⟨points_of_blockOf? h box, tame_of_blockOf? h box⟩
  | refused _ => cases h
  | note _ _ ih => exact ih h
  | union a b ha hb | inter a b ha hb | diff a b ha hb =>
    obtain ⟨u, v, hu, hv, rfl⟩ := exists_of_bind h
    obtain ⟨pa, ta⟩ := ha hu
    obtain ⟨pb, tb⟩ := hb hv
    exact ⟨by rw [Solid.points, pa, pb]; rfl, fun f hf => (List.mem_append.1 hf).elim (ta f) (tb f)⟩

/-- The sweep of a recipe that reads as a combination of blocks gives the volume of its regularized
point set and of its point set. -/
theorem volume_of_blocks? {s : Solid} {t : Blocks 3} (h : s.blocks? = some t) :
    0 ≤ t.volume ∧ volume s.regular = ENNReal.ofReal t.volume ∧
      volume s.points = ENNReal.ofReal t.volume := by
  obtain ⟨p, tame⟩ := points_of_blocks? h
  obtain ⟨n, v⟩ := Spec.blocksSwept_holds 3 t
  have e : volume s.points = ENNReal.ofReal t.volume := by
    rw [p, ← v]
    exact (PiLp.volume_preserving_ofLp (ι := Fin 3)).measure_preimage
      t.measurableSet_points.nullMeasurableSet
  exact ⟨n, (Spec.regularVolume_holds s tame).trans e, e⟩

/-- The kernel refuses a block with rational corners just where the first corner is not below the second
along every axis. -/
theorem block_no (lo hi : Fin 3 → ℚ) :
    (Solid.block (corner lo) (corner hi)).no = none ↔ ∀ i, lo i < hi i := by
  have f : ∀ q, (Surd.ofRat q).Fit := Surd.fit_ofRat
  have z : ∀ a b : ℚ, (Surd.ofRat a - Surd.ofRat b).isZero = true ↔ a = b := fun a b => by
    rw [Surd.isZero_spec (Surd.sub_fit (f a) (f b)).1, Surd.val_sub, Surd.val_ofRat, Surd.val_ofRat,
      sub_eq_zero]
    exact_mod_cast Iff.rfl
  have l : ∀ a b : ℚ, Surd.lt (.ofRat a) (.ofRat b) = true ↔ a < b := fun a b => by
    rw [Surd.lt_spec (f a) (f b), Surd.val_ofRat, Surd.val_ofRat]
    exact_mod_cast Iff.rfl
  have c : ∀ a : Fin 3 → ℚ, (corner a).Fit := fun a => ⟨f _, f _, f _⟩
  have F := Solid.block_fit (c lo) (c hi)
  have P := Solid.block_proper (corner lo) (corner hi)
  rw [Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_succ]
  unfold Solid.block at F P ⊢
  split
  · next n =>
    simp only [Bool.or_eq_true] at n
    simp only [Solid.no, reduceCtorEq, false_iff]
    rintro ⟨x, y, w, -⟩
    rcases n with (n | n) | n
    exacts [x.ne' ((z _ _).1 n), y.ne' ((z _ _).1 n), w.ne' ((z _ _).1 n)]
  · next n =>
    rw [ite_eq_right n] at F P
    simp only [Bool.or_eq_true, not_or] at n
    dsimp only at F P ⊢
    generalize e : List.find? _ _ = o at F P ⊢
    rcases o with _ | ⟨axis, a, b⟩
    rotate_left
    · simp only [Solid.no, reduceCtorEq, false_iff]
      rintro ⟨x, y, w, -⟩
      have k := List.find?_some e
      have m := List.mem_of_find?_eq_some e
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at m
      rcases m with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩
      exacts [x.not_gt ((l _ _).1 k), y.not_gt ((l _ _).1 k), w.not_gt ((l _ _).1 k)]
    · dsimp only at F P ⊢
      have k := List.find?_eq_none.1 e
      simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true] at k
      have g : ∀ {a b : ℚ}, ¬ (Surd.ofRat b - Surd.ofRat a).isZero = true →
          ¬ Surd.lt (.ofRat b) (.ofRat a) = true → a < b := fun h h' =>
        lt_of_le_of_ne (not_lt.1 fun q => h' ((l _ _).2 q)) fun q => h ((z _ _).2 q.symm)
      refine ⟨fun _ => ⟨g n.1.1 k.1, g n.1.2 k.2.1, g n.2 k.2.2, fun i => i.elim0⟩, fun _ => ?_⟩
      simp only [Solid.no, Option.map_eq_none_iff, List.find?_eq_none]
      intro x hx
      have t : x.1.Tested := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> trivial
      have q := (Surf.proper_iff (F x hx) t).2 (P x.1 (List.mem_map_of_mem hx))
      simp [Surf.fits_iff.2 (F x hx), q]

/-- A recipe made from blocks with rational corners that has no refused part reads as a combination
of blocks. -/
theorem exists_blocks? {s : Solid} (h : s.OfBlocks) (hno : s.no = none) :
    ∃ t, s.blocks? = some t := by
  induction h with
  | block lo hi =>
    rcases Solid.block_cases (corner lo) (corner hi) with ⟨why, e⟩ | e
    · simp [e, Solid.no] at hno
    · rw [e]
      exact ⟨_, by
        simp only [blocks?, blockOf?, corner, vec, Surd.rat?_neg_ofRat, Surd.rat?_ofRat, and_self,
          ↓reduceIte]
        rfl⟩
  | @union a b _ _ ha hb | @inter a b _ _ ha hb | @diff a b _ _ ha hb =>
    obtain ⟨na, nb⟩ : a.no = none ∧ b.no = none := by simpa [Solid.no] using hno
    obtain ⟨u, hu⟩ := ha na
    obtain ⟨v, hv⟩ := hb nb
    exact ⟨_, by simp only [blocks?, hu, hv]; rfl⟩
  | note _ _ hs => exact hs hno

end Solid

theorem Spec.blocksVolume_holds : Spec.blocksVolume := fun _ h hno =>
  let ⟨t, ht⟩ := Solid.exists_blocks? h hno
  ⟨t, ht, Solid.volume_of_blocks? ht⟩

/-- The measure that is the rational number `q` denotes `q`, also where `q` is zero. -/
theorem val_rat (q : ℚ) : (rat q).val = q := by
  by_cases h : q = 0
  · subst h
    have : rat 0 = ⟨[]⟩ := by rfl
    simp [this, Val.val, Val.total]
  · exact rat_val h

theorem Spec.blocksDecided_holds : Spec.blocksDecided := by
  intro s q h
  unfold Solid.reportsVolume at h
  split at h
  · cases h
  rename_i t ht
  rw [Bool.and_eq_true, decide_eq_true_iff] at h
  obtain ⟨rfl, h⟩ := h
  split at h
  · cases h
  rename_i r hr
  obtain ⟨n, v, p⟩ := Solid.volume_of_blocks? ht
  exact ⟨n, ⟨r, hr, by rw [decide_eq_true_iff.1 h, val_rat]⟩, v, p⟩

/-- A recipe has the volume `q` where the sweep gives it `q` and the kernel's report holds `q`. Unlike
`block_volume`, this takes the report from a theorem of its own. -/
theorem Solid.volumeIs_of_reported {s : Solid} {q : ℚ} (hs : s.blocks?.map (·.volume) = some q)
    (h : s.report.toOption.map (·.volume) = some (rat q)) : s.VolumeIs q := by
  refine Spec.blocksDecided_holds s q ?_
  obtain ⟨t, ht, hv⟩ := Option.map_eq_some_iff.1 hs
  unfold Solid.reportsVolume
  simp only [ht, hv, decide_true, Bool.true_and]
  cases e : s.report with
  | error _ => simp [e, Except.toOption] at h
  | ok r => simpa [e, Except.toOption] using h

/-- What `Spec.volume` says of a recipe holds where the kernel's volume is proved, whatever the mark of
the report. -/
theorem Solid.VolumeIs.of_report {s : Solid} {q : ℚ} (h : s.VolumeIs q) {r : Report}
    (hr : s.report = .ok r) :
    0 ≤ r.volume.val ∧ volume s.regular = ENNReal.ofReal r.volume.val := by
  obtain ⟨n, ⟨r', hr', e⟩, v, -⟩ := h
  obtain rfl : r' = r := Except.ok.inj (hr'.symm.trans hr)
  exact ⟨by rw [e]; exact_mod_cast n, by rw [e, v]⟩

/-- `block_volume` proves `s.VolumeIs q` for a recipe `s` made from blocks with rational corners, where
the kernel reports the volume `q` and `q` is the volume. The recipe must be written out or be a
definition that unfolds to one.

Lean's proof checker runs the kernel on the recipe, which takes much time and memory. Some recipes of
two or three blocks need more steps than Lean allows by default. Then write
`set_option maxHeartbeats 1000000 in` before the theorem. The number `q` to state is what
`#eval s.blocks?.map (·.volume)` prints. -/
macro "block_volume" : tactic =>
  `(tactic| exact LeanKernel.Spec.blocksDecided_holds _ _ (by decide +kernel))

end LeanKernel
