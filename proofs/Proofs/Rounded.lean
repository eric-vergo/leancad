import LeanKernel.Edit
import Proofs.EdgeReads
import Proofs.Recipe
import Proofs.RegularPrimitives

/-!
# A block with a chamfer and a block with a round

In this file we prove what `Solid.bevelled` and `Solid.filleted` make of one edge of one block, with no condition left:
the block from `(0, 0, 0)` to `(4, 2, 3)`, and its edge between the top and the front, from `(0, 0, 3)` to `(4, 0, 3)`.
The chamfer goes 1 back along the top and 1/2 down the front, and the round has radius 1.

Each theorem gives the regularized point set of the result twice: by inequalities, and as the general statements
`Spec.chamferTakes` and `Spec.roundTakes` give it, which are goals. The proof runs the kernel's own function inside
Lean's proof checker (`decide +kernel`), which gives the recipe that the function returns, and then finds the points of
that recipe. So these two theorems are about two calls and say nothing of another block, edge or size.

For the chamfer there is also a theorem for every pair of distances. There the proof checker runs the kernel on the
block's boundary alone and tests what it reads of the edge (`Solid.Corner.readsRight`).

## Main statements

* `LeanKernel.Spec.exists_chamfered_block`: the chamfered block.
* `LeanKernel.Spec.chamfer_plainBlock`: every chamfer of that edge.
* `LeanKernel.Spec.exists_rounded_block`: the rounded block.

## Tags

chamfer, fillet, rolling ball, block
-/

open Metric Set Filter Topology

namespace LeanKernel

/-- Whether two recipes with no union, note or refusal in them are written the same. -/
def Solid.sameText : Solid → Solid → Bool
  | .prim l b, .prim m c => decide (l = m) && decide (b = c)
  | .inter a b, .inter c d | .diff a b, .diff c d => a.sameText c && b.sameText d
  | _, _ => false

theorem Solid.eq_of_sameText : ∀ {s t : Solid}, s.sameText t = true → s = t
  | .prim .., .prim .., h => by
    simp only [sameText, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [h.1, h.2]
  | .inter .., .inter .., h | .diff .., .diff .., h => by
    simp only [sameText, Bool.and_eq_true] at h
    rw [eq_of_sameText h.1, eq_of_sameText h.2]
  | .prim .., .inter .., h | .prim .., .diff .., h | .prim .., .union .., h | .prim .., .refused _, h
  | .prim .., .note .., h | .union .., _, h | .refused _, _, h | .note .., _, h
  | .inter .., .prim .., h | .inter .., .diff .., h | .inter .., .union .., h | .inter .., .refused _, h
  | .inter .., .note .., h | .diff .., .prim .., h | .diff .., .inter .., h | .diff .., .union .., h
  | .diff .., .refused _, h | .diff .., .note .., h => by simp [sameText] at h

/-- What a run gives, where it is told from the text of the recipe. -/
theorem Solid.eq_ok_of_sameText {r : Res Solid} {t : Solid} (h : r.toOption.any (·.sameText t) = true) :
    r = .ok t := by
  match r, h with
  | .ok _, h => exact congrArg _ (eq_of_sameText h)

namespace Spec

/-! ### Regular closed sets by inequalities -/

/-- A point is in the closure of a set that has the points near it on the way to some point. -/
theorem mem_closure_of_segment {U : Set Space} {x c : Space} (h : ∀ ε : ℝ, 0 < ε → ε < 1 → x + ε • (c - x) ∈ U) :
    x ∈ closure U := by
  have l : Tendsto (fun ε : ℝ => x + ε • (c - x)) (𝓝[>] 0) (𝓝 x) := by
    have : Tendsto (fun ε : ℝ => x + ε • (c - x)) (𝓝 0) (𝓝 (x + (0 : ℝ) • (c - x))) :=
      (Continuous.tendsto (by fun_prop) 0)
    rw [zero_smul, add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto l ?_
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with ε h' using h ε h'.1 h'.2

/-- A set between an open set and a closed set, each point of which is near the open one, has the closed set for the
closure of its interior. -/
theorem reg_eq_of_between {A K U : Set Space} (hU : IsOpen U) (hK : IsClosed K) (h1 : U ⊆ A) (h2 : A ⊆ K)
    (h3 : K ⊆ closure U) : reg A = K :=
  (closure_minimal (interior_subset.trans h2) hK).antisymm (h3.trans (closure_mono (interior_maximal h1 hU)))

/-! ### The block and its edge -/

/-- The block of 4 by 2 by 3 with a corner at the origin. -/
def plainBlock : Solid := .block (vec 0 0 0) (vec 4 2 3)

/-- The middle of its edge between the top and the front. -/
def edgeMiddle : P3 := vec 2 0 3

private theorem val_nat (n : ℕ) : (Surd.ofRat n).val = n := by rw [Surd.val_ofRat]; norm_num
private theorem v0 : (0 : Surd).val = 0 := (val_nat 0).trans (by norm_num)
private theorem v1 : (1 : Surd).val = 1 := (val_nat 1).trans (by norm_num)
private theorem v2 : (2 : Surd).val = 2 := (val_nat 2).trans (by norm_num)
private theorem v3 : (3 : Surd).val = 3 := (val_nat 3).trans (by norm_num)
private theorem v4 : (4 : Surd).val = 4 := (val_nat 4).trans (by norm_num)

private theorem val_q (r : ℚ) : (Surd.ofRat r).val = r := Surd.val_ofRat r

/-- The points of the block. -/
theorem regular_plainBlock : plainBlock.regular =
    {x : Space | 0 ≤ x 0 ∧ x 0 ≤ 4 ∧ 0 ≤ x 1 ∧ x 1 ≤ 2 ∧ 0 ≤ x 2 ∧ x 2 ≤ 3} := by
  rw [plainBlock, regularBlock_holds _ _ (by fit) (by fit) (by decide +kernel)]
  ext x
  simp only [mem_preimage, mem_Icc, Pi.le_def, Fin.forall_fin_succ, Fin.forall_fin_zero, pt, vec, v0, v2, v3, v4,
    mem_ofPred_eq, Matrix.cons_val, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Fin.isValue]
  tauto

/-- The points at a place along the edge, a way into the top and a way down the front. -/
theorem beside_eq (τ α β : ℝ) :
    beside !₂[0, 0, 3] !₂[4, 0, 3] !₂[0, 1, 0] !₂[0, 0, -1] τ α β = !₂[4 * τ, α, 3 - β] := by
  ext i
  fin_cases i <;> simp [beside] <;> ring

/-- The corner between the top and the front. -/
theorem mem_corner {x : Space} : x ∈ corner !₂[0, 0, 3] !₂[4, 0, 3] !₂[0, 1, 0] !₂[0, 0, -1] ↔ 0 ≤ x 1 ∧ x 2 ≤ 3 := by
  constructor
  · rintro ⟨τ, α, β, a, b, rfl⟩
    rw [beside_eq]
    simpa using ⟨a, b⟩
  · rintro ⟨a, b⟩
    refine ⟨x 0 / 4, x 1, 3 - x 2, a, by linarith, ?_⟩
    rw [beside_eq]
    ext i
    fin_cases i <;> simp
    ring

/-! ### The chamfer -/

/-- What `Solid.bevelled` returns: the block less a prism of three sides, between the block's ends. -/
private def cutBlock : Solid := .diff (.prim [(.plane (vec 1 0 0) 4, false), (.plane (vec 0 1 0) 2, false),
    (.plane (vec 0 0 1) 3, false), (.plane (vec (-1) 0 0) 0, false), (.plane (vec 0 (-1) 0) 0, false),
    (.plane (vec 0 0 (-1)) 0, false)] (some ⟨(0, 0, 0), (4, 2, 3)⟩))
  (.inter (.prim [(.plane (vec 0 (.ofRat (1 / 2)) (-1)) (.ofRat (-5 / 2)), false), (.plane (vec 0 0 1) 3, false),
      (.plane (vec 0 (.ofRat (-1 / 2)) 0) 0, false)] (some ⟨(-1 / 8, 0, 5 / 2), (33 / 8, 1, 3)⟩))
    (.prim [(.plane (vec (.ofRat (-1 / 4)) 0 0) (.ofRat (1 / 32)), false),
      (.plane (vec (.ofRat (1 / 4)) 0 0) (.ofRat (33 / 32)), false), (.plane (vec (.ofRat (-1 / 4)) 0 0) 0, false),
      (.plane (vec (.ofRat (1 / 4)) 0 0) 1, false)] none))

set_option maxRecDepth 100000 in
private theorem run_chamfer : (plainBlock.bevelled (· == edgeMiddle) (Solid.facing (vec 0 0 1) 3)
    (.two 1 (.ofRat (1 / 2)))).toOption.any (·.sameText cutBlock) = true := by decide +kernel

private theorem mem_cutBlock {x : Space} : x ∈ cutBlock.points ↔
    (0 ≤ x 0 ∧ x 0 ≤ 4 ∧ 0 ≤ x 1 ∧ x 1 ≤ 2 ∧ 0 ≤ x 2 ∧ x 2 ≤ 3) ∧ 2 * x 2 < 5 + x 1 := by
  simp only [cutBlock, Solid.points, Set.mem_sdiff, mem_inter_iff, List.forall_mem_cons, Bool.false_eq_true, ite_false,
    mem_ofPred_eq, Surf.points, Surf.sideAt, sign_nonpos_iff, Surf.poly, V3.dot, V3.of, vec, Arith.of, coords,
    Surd.val_neg, v0, v1, v2, v3, v4, val_q, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  push_cast
  constructor
  · rintro ⟨⟨a, b, c, d, e, f⟩, g⟩
    refine ⟨⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩, not_le.1 fun h => g ?_⟩
    exact ⟨⟨by linarith, by linarith, by linarith⟩, by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨⟨a, b, c, d, e, f⟩, g⟩
    refine ⟨⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩, fun h => ?_⟩
    linarith [h.1.1]

/-- **A chamfered block.** The chamfer of the block's top front edge, 1 along the top and 1/2 down the front, takes
the points of the corner before the plane through the two lines at these distances, and nothing else. -/
theorem exists_chamfered_block : ∃ u,
    plainBlock.bevelled (· == edgeMiddle) (Solid.facing (vec 0 0 1) 3) (.two 1 (.ofRat (1 / 2))) = .ok u ∧
    u.regular = {x : Space | (0 ≤ x 0 ∧ x 0 ≤ 4 ∧ 0 ≤ x 1 ∧ x 1 ≤ 2 ∧ 0 ≤ x 2 ∧ x 2 ≤ 3) ∧ 2 * x 2 ≤ 5 + x 1} ∧
    u.regular = reg (plainBlock.regular \
      chamferPrism !₂[0, 0, 3] !₂[4, 0, 3] !₂[0, 1, 0] !₂[0, 0, -1] 1 (1 / 2)) := by
  set K := {x : Space | (0 ≤ x 0 ∧ x 0 ≤ 4 ∧ 0 ≤ x 1 ∧ x 1 ≤ 2 ∧ 0 ≤ x 2 ∧ x 2 ≤ 3) ∧ 2 * x 2 ≤ 5 + x 1} with hK
  let U := {x : Space | (0 < x 0 ∧ x 0 < 4 ∧ 0 < x 1 ∧ x 1 < 2 ∧ 0 < x 2 ∧ x 2 < 3) ∧ 2 * x 2 < 5 + x 1}
  have oU : IsOpen U := by
    simp only [U, ofPred_and]
    refine ((isOpen_lt ?_ ?_).inter <| (isOpen_lt ?_ ?_).inter <| (isOpen_lt ?_ ?_).inter <|
      (isOpen_lt ?_ ?_).inter <| (isOpen_lt ?_ ?_).inter <| isOpen_lt ?_ ?_).inter (isOpen_lt ?_ ?_) <;> fun_prop
  have cK : IsClosed K := by
    simp only [K, ofPred_and]
    refine ((isClosed_le ?_ ?_).inter <| (isClosed_le ?_ ?_).inter <| (isClosed_le ?_ ?_).inter <|
      (isClosed_le ?_ ?_).inter <| (isClosed_le ?_ ?_).inter <| isClosed_le ?_ ?_).inter (isClosed_le ?_ ?_) <;>
      fun_prop
  have near : K ⊆ closure U := fun x hx => mem_closure_of_segment (c := !₂[2, 1, 1]) fun ε e0 e1 => by
    obtain ⟨⟨a, b, c, d, e, f⟩, g⟩ := hx
    have e1' : 0 < 1 - ε := by linarith
    simp only [U, mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, Matrix.cons_val]
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩ <;> nlinarith
  have e : cutBlock.regular = K := reg_eq_of_between oU cK
    (fun x hx => mem_cutBlock.2 ⟨⟨hx.1.1.le, hx.1.2.1.le, hx.1.2.2.1.le, hx.1.2.2.2.1.le, hx.1.2.2.2.2.1.le,
      hx.1.2.2.2.2.2.le⟩, hx.2⟩) (fun x hx => ⟨(mem_cutBlock.1 hx).1, (mem_cutBlock.1 hx).2.le⟩) near
  refine ⟨_, Solid.eq_ok_of_sameText run_chamfer, e, e.trans ?_⟩
  have same : plainBlock.regular \ chamferPrism !₂[0, 0, 3] !₂[4, 0, 3] !₂[0, 1, 0] !₂[0, 0, -1] 1 (1 / 2) = K := by
    rw [regular_plainBlock]
    ext x
    refine and_congr_right fun hx => ?_
    rw [← not_lt, not_iff_not]
    constructor
    · rintro ⟨τ, α, β, a, b, s, rfl⟩
      rw [beside_eq]
      simp only [Matrix.cons_val]
      linarith
    · intro s
      refine ⟨x 0 / 4, x 1, 3 - x 2, hx.2.2.1, by linarith [hx.2.2.2.2.2], by linarith, ?_⟩
      rw [beside_eq]
      ext i
      fin_cases i <;> simp; ring
  rw [same, ← e]
  exact (Solid.closure_interior_regular _).symm

/-! ### Every chamfer of the edge -/

/-- What the kernel reads of the edge, tested by `Corner.readsRight` and compared with what the edge is. -/
private def readsEdge : Bool :=
  match Brep.make plainBlock with
  | .ok b => match Solid.corners' b (· == edgeMiddle) (Solid.facing (vec 0 0 1) 3) with
    | .ok [c] => c.readsRight plainBlock b && decide (c.out c.first.into = vec 0 1 0) &&
      decide (c.out c.second.into = vec 0 0 (-1)) && c.isPlain &&
      c.ends.any fun (x, y) => decide (x.at_ = vec 0 0 3) && decide (y.at_ = vec 4 0 3)
    | _ => false
  | .error _ => false

set_option maxRecDepth 100000 in
private theorem run_readsEdge : readsEdge = true := by decide +kernel

/-- **Every chamfer of the block's edge.** Whatever the two distances are, where the kernel gives a chamfer of the top
front edge, it takes the points of the corner before the plane through the two lines at these distances, and nothing
else. `exists_chamfered_block` shows one that it gives. -/
theorem chamfer_plainBlock {t : Solid} {d e : Surd} (fd : d.Fit) (fe : e.Fit) (d0 : 0 < d.val) (e0 : 0 < e.val)
    (h : plainBlock.bevelled (· == edgeMiddle) (Solid.facing (vec 0 0 1) 3) (.two d e) = .ok t) :
    t.regular = reg (plainBlock.regular \
      chamferPrism !₂[0, 0, 3] !₂[4, 0, 3] !₂[0, 1, 0] !₂[0, 0, -1] d.val e.val) := by
  have run := run_readsEdge
  unfold readsEdge at run
  split at run
  swap
  · cases run
  rename_i b made
  split at run
  swap
  · cases run
  rename_i c one
  simp only [Bool.and_eq_true, decide_eq_true_eq, Option.any_eq_true] at run
  obtain ⟨⟨⟨⟨told, c1⟩, c2⟩, pl⟩, ⟨x, y⟩, he, hx, hy⟩ := run
  have fc := corner_fit_of_isPlain pl
  have e1 := (toSpace_out fc fc.2.1).1
  have e2 := (toSpace_out fc fc.2.2).1
  have a1 : (vec 0 1 0 : P3).toSpace = !₂[0, 1, 0] := by ext i; fin_cases i <;> simp [V3.toSpace, vec, v0, v1]
  have a2 : (vec 0 0 (-1) : P3).toSpace = !₂[0, 0, -1] := by
    ext i; fin_cases i <;> simp [V3.toSpace, vec, v0, v1, Surd.val_neg]
  have a3 : (vec 0 0 3 : P3).toSpace = !₂[0, 0, 3] := by ext i; fin_cases i <;> simp [V3.toSpace, vec, v0, v3]
  have a4 : (vec 4 0 3 : P3).toSpace = !₂[4, 0, 3] := by ext i; fin_cases i <;> simp [V3.toSpace, vec, v0, v3, v4]
  rw [c1, a1] at e1
  rw [c2, a2] at e2
  have flat : Flat plainBlock := fun f hf => by
    simp only [plainBlock, Solid.block] at hf
    fin_cases hf <;> exact ⟨_, _, rfl⟩
  have := chamfer_of_readsRight (Solid.block_fit (by fit) (by fit)) (Solid.block_proper _ _) flat fd fe d0 e0 made
    one he told ?_ h
  · rwa [← e1, ← e2, hx, hy, a3, a4] at this
  rw [← e1, ← e2, hx, hy, a3, a4]
  rintro z ⟨hz, -⟩
  have hz : z ∈ plainBlock.regular := interior_subset hz
  rw [regular_plainBlock] at hz
  have v : inner ℝ (z - !₂[0, 0, 3]) (!₂[4, 0, 3] - !₂[0, 0, 3] : Space) = 4 * z 0 := by
    simp [PiLp.inner_apply, Fin.sum_univ_three]
  have n : ‖(!₂[4, 0, 3] - !₂[0, 0, 3] : Space)‖ ^ 2 = 16 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp; norm_num
  rw [slabOf, mem_ofPred_eq, v, n]
  exact ⟨by linarith [hz.1], by linarith [hz.2.1]⟩

/-! ### The round -/

/-- What `Solid.filleted` returns: the block less what a prism has outside the cylinder of the round. -/
private def rolledBlock : Solid := .diff (.prim [(.plane (vec 1 0 0) 4, false), (.plane (vec 0 1 0) 2, false),
    (.plane (vec 0 0 1) 3, false), (.plane (vec (-1) 0 0) 0, false), (.plane (vec 0 (-1) 0) 0, false),
    (.plane (vec 0 0 (-1)) 0, false)] (some ⟨(0, 0, 0), (4, 2, 3)⟩))
  (.diff (.inter (.prim [(.plane (vec 0 1 (-1)) (.ofRat (-2)), false), (.plane (vec 0 0 1) 3, false),
      (.plane (vec 0 (-1) 0) 0, false)] (some ⟨(-1 / 8, 0, 2), (33 / 8, 1, 3)⟩))
    (.prim [(.plane (vec (.ofRat (-1 / 4)) 0 0) (.ofRat (1 / 32)), false),
      (.plane (vec (.ofRat (1 / 4)) 0 0) (.ofRat (33 / 32)), false), (.plane (vec (.ofRat (-1 / 4)) 0 0) 0, false),
      (.plane (vec (.ofRat (1 / 4)) 0 0) 1, false)] none))
    (.prim [(.cyl (vec 2 1 2) (vec 1 0 0) 1, false)] none))

set_option maxRecDepth 100000 in
private theorem run_round : (plainBlock.filleted (· == edgeMiddle) 1).toOption.any (·.sameText rolledBlock) = true :=
  by decide +kernel

private theorem mem_rolledBlock {x : Space} : x ∈ rolledBlock.points ↔
    (0 ≤ x 0 ∧ x 0 ≤ 4 ∧ 0 ≤ x 1 ∧ x 1 ≤ 2 ∧ 0 ≤ x 2 ∧ x 2 ≤ 3) ∧
      (x 2 < x 1 + 2 ∨ (x 1 - 1) ^ 2 + (x 2 - 2) ^ 2 ≤ 1) := by
  have cyl : x ∈ (Surf.cyl (vec 2 1 2) (vec 1 0 0) 1).points ↔ (x 1 - 1) ^ 2 + (x 2 - 2) ^ 2 ≤ 1 := by
    rw [Surf.points, mem_ofPred_eq, sideAt_cyl_nonpos, poly_cyl (by fit), sub_nonpos]
    have : (coords x - (vec 2 1 2 : P3).real).dot (coords x - (vec 2 1 2 : P3).real) =
        (x 0 - 2) ^ 2 + (x 1 - 1) ^ 2 + (x 2 - 2) ^ 2 := by
      change (x 0 - Surd.val 2) * (x 0 - Surd.val 2) + (x 1 - Surd.val 1) * (x 1 - Surd.val 1) +
        (x 2 - Surd.val 2) * (x 2 - Surd.val 2) = _
      rw [v2, v1]; ring
    have h : (vec 1 0 0 : P3).real.dot (coords x - (vec 2 1 2 : P3).real) = x 0 - 2 := by
      change Surd.val 1 * (x 0 - Surd.val 2) + Surd.val 0 * (x 1 - Surd.val 1) + Surd.val 0 * (x 2 - Surd.val 2) = _
      rw [v2, v1, v0]; ring
    have a : (vec 1 0 0 : P3).real.dot (vec 1 0 0 : P3).real = 1 := by
      change Surd.val 1 * Surd.val 1 + Surd.val 0 * Surd.val 0 + Surd.val 0 * Surd.val 0 = _
      rw [v1, v0]; ring
    rw [this, h, a, v1]
    constructor <;> intro h <;> linarith
  simp only [rolledBlock, Solid.points, Set.mem_sdiff, mem_inter_iff, List.forall_mem_cons, Bool.false_eq_true,
    ite_false, mem_ofPred_eq, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true, cyl]
  simp only [mem_ofPred_eq, Surf.points, Surf.sideAt, sign_nonpos_iff, Surf.poly, V3.dot, V3.of, vec, Arith.of,
    coords, Surd.val_neg, v0, v1, v2, v3, v4, val_q]
  push_cast
  constructor
  · rintro ⟨⟨a, b, c, d, e, f⟩, g⟩
    refine ⟨⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩, ?_⟩
    by_contra h
    rw [not_or, not_lt] at h
    exact g ⟨⟨⟨by linarith, by linarith, by linarith⟩, by linarith, by linarith, by linarith, by linarith⟩, h.2⟩
  · rintro ⟨⟨a, b, c, d, e, f⟩, g⟩
    refine ⟨⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩, fun h => ?_⟩
    rcases g with g | g
    · linarith [h.1.1.1]
    · exact h.2 g

/-- What the balls of radius 1 in the corner between the top and the front do not reach. -/
theorem mem_cusp {x : Space} : x ∈ cusp 1 (corner !₂[0, 0, 3] !₂[4, 0, 3] !₂[0, 1, 0] !₂[0, 0, -1]) ↔
    0 ≤ x 1 ∧ x 2 ≤ 3 ∧ x 1 < 1 ∧ 2 < x 2 ∧ 1 < (x 1 - 1) ^ 2 + (x 2 - 2) ^ 2 := by
  -- A ball lies in the corner just when its centre is 1 behind both planes.
  have ball : ∀ c : Space, closedBall c 1 ⊆ corner !₂[0, 0, 3] !₂[4, 0, 3] !₂[0, 1, 0] !₂[0, 0, -1] ↔
      1 ≤ c 1 ∧ c 2 ≤ 2 := fun c => by
    constructor
    · intro h
      have a := (mem_corner.1 (h (show c - EuclideanSpace.single 1 1 ∈ closedBall c 1 by simp))).1
      have b := (mem_corner.1 (h (show c + EuclideanSpace.single 2 1 ∈ closedBall c 1 by simp))).2
      simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.single_apply, ite_true] at a b
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨a, b⟩ y hy
      have k : ∀ i, |y i - c i| ≤ 1 := fun i =>
        (PiLp.norm_apply_le (y - c) i).trans (by rwa [mem_closedBall, dist_eq_norm] at hy)
      exact mem_corner.2 ⟨by linarith [(abs_le.1 (k 1)).1], by linarith [(abs_le.1 (k 2)).2]⟩
  have dist : ∀ c : Space, x ∈ closedBall c 1 ↔ (x 0 - c 0) ^ 2 + (x 1 - c 1) ^ 2 + (x 2 - c 2) ^ 2 ≤ 1 := fun c => by
    rw [mem_closedBall, EuclideanSpace.dist_eq, Real.sqrt_le_one, Fin.sum_univ_three]
    simp only [Real.dist_eq, sq_abs]
  constructor
  · rintro ⟨m, h⟩
    obtain ⟨a, b⟩ := mem_corner.1 m
    have k := h !₂[x 0, max (x 1) 1, min (x 2) 2] ((ball _).2 ⟨by simp, by simp⟩)
    rw [dist] at k
    simp only [Matrix.cons_val, sub_self, not_le] at k
    have y1 : x 1 < 1 := by
      by_contra y1
      rw [max_eq_left (not_lt.1 y1), sub_self] at k
      rcases le_total (x 2) 2 with z | z
      · rw [min_eq_left z] at k; norm_num at k
      · rw [min_eq_right z] at k; nlinarith
    rw [max_eq_right y1.le] at k
    have z2 : 2 < x 2 := by
      by_contra z
      rw [min_eq_left (not_lt.1 z)] at k
      nlinarith
    rw [min_eq_right z2.le] at k
    exact ⟨a, b, y1, z2, by linarith⟩
  · rintro ⟨a, b, c, d, e⟩
    refine ⟨mem_corner.2 ⟨a, b⟩, fun z hz m => ?_⟩
    obtain ⟨p, q⟩ := (ball z).1 hz
    have := (dist z).1 m
    nlinarith [sq_nonneg (x 0 - z 0)]

/-- **A rounded block.** The round of radius 1 of the block's top front edge takes what no ball of radius 1 in the
corner between the two faces reaches, and nothing else. -/
theorem exists_rounded_block : ∃ u, plainBlock.filleted (· == edgeMiddle) 1 = .ok u ∧
    u.regular = {x : Space | (0 ≤ x 0 ∧ x 0 ≤ 4 ∧ 0 ≤ x 1 ∧ x 1 ≤ 2 ∧ 0 ≤ x 2 ∧ x 2 ≤ 3) ∧
      (1 ≤ x 1 ∨ x 2 ≤ 2 ∨ (x 1 - 1) ^ 2 + (x 2 - 2) ^ 2 ≤ 1)} ∧
    u.regular = reg (plainBlock.regular \ cusp 1 (corner !₂[0, 0, 3] !₂[4, 0, 3] !₂[0, 1, 0] !₂[0, 0, -1])) := by
  set K := {x : Space | (0 ≤ x 0 ∧ x 0 ≤ 4 ∧ 0 ≤ x 1 ∧ x 1 ≤ 2 ∧ 0 ≤ x 2 ∧ x 2 ≤ 3) ∧
    (1 ≤ x 1 ∨ x 2 ≤ 2 ∨ (x 1 - 1) ^ 2 + (x 2 - 2) ^ 2 ≤ 1)} with hK
  let U := {x : Space | (0 < x 0 ∧ x 0 < 4 ∧ 0 < x 1 ∧ x 1 < 2 ∧ 0 < x 2 ∧ x 2 < 3) ∧
    (1 < x 1 ∨ x 2 < 2 ∨ (x 1 - 1) ^ 2 + (x 2 - 2) ^ 2 < 1)}
  have oU : IsOpen U := by
    simp only [U, ofPred_and, ofPred_or]
    refine ((isOpen_lt ?_ ?_).inter <| (isOpen_lt ?_ ?_).inter <| (isOpen_lt ?_ ?_).inter <|
      (isOpen_lt ?_ ?_).inter <| (isOpen_lt ?_ ?_).inter <| isOpen_lt ?_ ?_).inter
        ((isOpen_lt ?_ ?_).union <| (isOpen_lt ?_ ?_).union <| isOpen_lt ?_ ?_) <;> fun_prop
  have cK : IsClosed K := by
    simp only [K, ofPred_and, ofPred_or]
    refine ((isClosed_le ?_ ?_).inter <| (isClosed_le ?_ ?_).inter <| (isClosed_le ?_ ?_).inter <|
      (isClosed_le ?_ ?_).inter <| (isClosed_le ?_ ?_).inter <| isClosed_le ?_ ?_).inter
        ((isClosed_le ?_ ?_).union <| (isClosed_le ?_ ?_).union <| isClosed_le ?_ ?_) <;> fun_prop
  have near : K ⊆ closure U := fun x hx => mem_closure_of_segment (c := !₂[2, 3 / 2, 3 / 2]) fun ε e0 e1 => by
    obtain ⟨⟨a, b, c, d, e, f⟩, g⟩ := hx
    have e1' : 0 < 1 - ε := by linarith
    simp only [U, mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, Matrix.cons_val]
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · nlinarith
    · nlinarith
    · nlinarith
    · nlinarith
    · nlinarith
    · nlinarith
    rcases g with g | g | g
    · left; nlinarith
    · right; left; nlinarith
    · right; right
      have k : (x 1 + ε * (3 / 2 - x 1) - 1) ^ 2 + (x 2 + ε * (3 / 2 - x 2) - 2) ^ 2 =
          (1 - ε) * ((x 1 - 1) ^ 2 + (x 2 - 2) ^ 2) + ε / 2 -
            ε * (1 - ε) * ((x 1 - 3 / 2) ^ 2 + (x 2 - 3 / 2) ^ 2) := by ring
      have : 0 ≤ ε * (1 - ε) * ((x 1 - 3 / 2) ^ 2 + (x 2 - 3 / 2) ^ 2) := by positivity
      rw [k]
      nlinarith
  have e : rolledBlock.regular = K := by
    refine reg_eq_of_between oU cK (fun x hx => mem_rolledBlock.2 ⟨⟨hx.1.1.le, hx.1.2.1.le, hx.1.2.2.1.le,
      hx.1.2.2.2.1.le, hx.1.2.2.2.2.1.le, hx.1.2.2.2.2.2.le⟩, ?_⟩) (fun x hx => ⟨(mem_rolledBlock.1 hx).1, ?_⟩) near
    · rcases hx.2 with g | g | g
      · left; linarith [hx.1.2.2.2.2.2]
      · left; linarith [hx.1.2.2.1]
      · exact .inr g.le
    · obtain ⟨⟨a, b, c, d, e, f⟩, g | g⟩ := mem_rolledBlock.1 hx
      · by_contra n
        simp only [not_or, not_le] at n
        nlinarith [n.1, n.2.1, n.2.2]
      · exact .inr (.inr g)
  refine ⟨_, Solid.eq_ok_of_sameText run_round, e, e.trans ?_⟩
  have same : plainBlock.regular \ cusp 1 (corner !₂[0, 0, 3] !₂[4, 0, 3] !₂[0, 1, 0] !₂[0, 0, -1]) = K := by
    rw [regular_plainBlock]
    ext x
    refine and_congr_right fun hx => ?_
    rw [mem_cusp]
    simp only [hx.2.2.1, hx.2.2.2.2.2, true_and, not_and_or, not_lt]
  rw [same, ← e]
  exact (Solid.closure_interior_regular _).symm

end Spec

end LeanKernel
