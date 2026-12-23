import Proofs.Points
import Proofs.Primitives
import Proofs.Recipe
import Proofs.Reported

/-!
# Statements about offsets and shells that are false

In this file we prove that three plain statements about offsets and shells are false.

* That `Solid.grown t` is the points within `t` of the recipe's points. Two blocks that touch along a face have a sheet
  in common (`Refuted.sheet`). Its boundary has no face, so nothing grows.
* That `Solid.hollowed t` and `Solid.wrapped t` are the points within `t` of the faces that are not left open. The
  kernel's wall ends at an open face otherwise. Outside, around a block with its top open, it ends level with the top
  and does not go round the edge. Inside, below an open face that leans, it goes on square to the wall's own face until
  it meets the open one.

`Spec.grown`, `Spec.hollowed` and `Spec.wrapped` are about the closure of the interior of a solid, and the last two are
about shells with no open face. What a block's shell with open faces is, `Spec.shellBlock`, `Spec.hollowedBlock` and
`Spec.wrappedBlock` say.

## Main statements

* `LeanKernel.Refuted.not_grownPoints`, `LeanKernel.Refuted.not_hollowedOpen`, `LeanKernel.Refuted.not_wrappedOpen`: the
  three statements are false.

## Tags

specification, counterexample, offset, shell
-/

open Set

namespace LeanKernel.Refuted

open Spec

/-- The statement that `s.grown t` is the points within `t` of those of `s`. -/
def grownPoints : Prop := ∀ (s s' : Solid) (t : Surd), s.Fit → t.Fit → 0 < t.val →
  s.grown t = .ok s' → s'.body = near t.val s.body

/-- The points of a solid's boundary that are not on a surface of its recipe that `opening` accepts, and the edges
where those meet the rest. -/
def kept (s : Solid) (opening : Surf → Bool) : Set R3 :=
  closure (frontier s.body \ {x | ∃ f ∈ s.surfsOf, opening f = true ∧ f.sideAt (V3.at_ x) = 0})

/-- The statement that `s.hollowed t opening` is the points of `s` within `t` of its faces but the open ones. -/
def hollowedOpen : Prop := ∀ (s s' : Solid) (t : Surd) (opening : Surf → Bool), s.Fit → t.Fit → 0 < t.val →
  s.hollowed t opening = .ok s' → s'.body = s.body ∩ near t.val (kept s opening)

/-- The statement that `s.wrapped t opening` is the points outside `s` within `t` of its faces but the open ones, with
its faces. -/
def wrappedOpen : Prop := ∀ (s s' : Solid) (t : Surd) (opening : Surf → Bool), s.Fit → t.Fit → 0 < t.val →
  s.wrapped t opening = .ok s' → s'.body = closure (near t.val (kept s opening) \ s.body)

/-- Whether the kernel accepts what `r` gives and finds the point `p` in it, or not in it, as `b` says, where `p` is on
no surface whose outside that takes. -/
def tells (r : Res Solid) (p : P3) (b : Bool) : Bool :=
  match r with
  | .ok s => s.no.isNone && (s.flipped.all fun f => f.side p ≠ 0) && s.holds p == b
  | .error _ => false

/-- What the kernel tells of a point is so. -/
theorem exists_of_tells {r : Res Solid} {p : P3} {b : Bool} (hp : p.Fit) (h : tells r p b = true) :
    ∃ s, r = .ok s ∧ (b = true ↔ pt p ∈ s.body) := by
  match r, h with
  | .ok s, h =>
    simp only [tells, Bool.and_eq_true, Option.isNone_iff_eq_none, beq_iff_eq] at h
    refine ⟨s, rfl, ?_⟩
    rw [← h.2, pointTest_holds s p (Solid.fit_of_no h.1.1) hp (by simpa using h.1.2), Solid.points_eq_preimage_body]
    exact Iff.of_eq (congrArg (· ∈ s.body) (by ext i; fin_cases i <;> rfl))

private theorem val_nat (n : ℕ) : (Surd.ofRat n).val = n := by rw [Surd.val_ofRat]; norm_num
private theorem val_zero : (0 : Surd).val = 0 := (val_nat 0).trans Nat.cast_zero
private theorem val_one : (1 : Surd).val = 1 := (val_nat 1).trans Nat.cast_one

/-- A rational number of the kernel. -/
private def q (n : ℤ) (d : ℕ) : Surd := .ofRat (mkRat n d)

private theorem val_q (n : ℤ) (d : ℕ) : (q n d).val = n / d := by
  rw [q, Surd.val_ofRat, Rat.mkRat_eq_div]; push_cast; rfl

private theorem fit_q (n : ℤ) (d : ℕ) : (q n d).Fit := Surd.fit_ofRat _

/-! ### A sheet -/

/-- What two blocks side by side have in common: their common face. -/
def sheet : Solid := Solid.block (vec 0 0 0) (vec 1 1 1) ∩ Solid.block (vec 1 0 0) (vec 2 1 1)

set_option maxRecDepth 100000 in
/-- The kernel accepts the sheet and has a point of it. Grown by a half it has no point a quarter from that one. -/
theorem sheet_told : tells (.ok sheet) (vec 1 (q 1 2) (q 1 2)) true = true ∧
    tells (sheet.grown (q 1 2)) (vec (q 5 4) (q 1 2) (q 1 2)) false = true := by decide +kernel

/-- `Solid.grown` does not give the points near a sheet. -/
theorem not_grownPoints : ¬ grownPoints := fun h => by
  obtain ⟨s, e, hs⟩ := exists_of_tells ⟨Surd.fit_ofRat 1, fit_q _ _, fit_q _ _⟩ sheet_told.1
  obtain ⟨u, hu, m⟩ := exists_of_tells ⟨fit_q _ _, fit_q _ _, fit_q _ _⟩ sheet_told.2
  cases e
  have k := h sheet u (q 1 2) (by unfold sheet; fit) (fit_q _ _) (by rw [val_q]; norm_num) hu
  refine absurd (m.2 (k ▸ ⟨_, hs.1 rfl, ?_⟩)) Bool.false_ne_true
  simp only [dist2, Fin.sum_univ_three, pt, vec, val_q, val_one, Matrix.cons_val]
  norm_num

/-! ### A wall outside, with an open face -/

/-- The unit block. -/
private def cube : Solid := Solid.block (vec 0 0 0) (vec 1 1 1)

/-- Whether a surface is the plane of the block's top, with the block below it. -/
private def top : Surf → Bool := Solid.facing (vec 0 0 1) 1

set_option maxRecDepth 100000 in
/-- The kernel has the point `(0, 1/2, 7/8)` in the unit block, on none of its surfaces that is left open. The wall of a
half around it with its top open does not have `(-1/8, 1/2, 9/8)`, and nor does the block. -/
theorem cube_told : tells (.ok cube) (vec 0 (q 1 2) (q 7 8)) true = true ∧
    tells (.ok cube) (vec (q (-1) 8) (q 1 2) (q 9 8)) false = true ∧
    tells (cube.wrapped (q 1 2) top) (vec (q (-1) 8) (q 1 2) (q 9 8)) false = true ∧
    (cube.surfsOf.all fun f => !(top f && f.side (vec 0 (q 1 2) (q 7 8)) == 0)) = true := by decide +kernel

/-- The unit block has no point below `x = 0`. -/
private theorem cube_ge {x : R3} (hx : x ∈ cube.body) : 0 ≤ x 0 := by
  have h := block_holds (vec 0 0 0) (vec 1 1 1) (by fit) (by fit) (by simp [vec, val_zero, val_one])
    (by simp [vec, val_zero, val_one]) (by simp [vec, val_zero, val_one]) (by decide +kernel)
  rw [cube, h] at hx
  simpa [pt, vec, val_zero] using (hx 0).1

/-- The wall around a solid with an open face is not the points near the other faces: it does not go round the open
face's edges. -/
theorem not_wrappedOpen : ¬ wrappedOpen := fun h => by
  have pf : (vec 0 (q 1 2) (q 7 8) : P3).Fit := ⟨Surd.fit_ofRat 0, fit_q _ _, fit_q _ _⟩
  have xf : (vec (q (-1) 8) (q 1 2) (q 9 8) : P3).Fit := ⟨fit_q _ _, fit_q _ _, fit_q _ _⟩
  obtain ⟨s, e, hs⟩ := exists_of_tells pf cube_told.1
  cases e
  obtain ⟨s, e, out⟩ := exists_of_tells xf cube_told.2.1
  cases e
  obtain ⟨u, hu, m⟩ := exists_of_tells xf cube_told.2.2.1
  have cf : cube.Fit := by unfold cube; fit
  have k := h cube u (q 1 2) top cf (fit_q _ _) (by rw [val_q]; norm_num) hu
  refine absurd (m.2 (k ▸ subset_closure ⟨⟨pt (vec 0 (q 1 2) (q 7 8)),
    subset_closure ⟨⟨subset_closure (hs.1 rfl), ?_⟩, ?_⟩, ?_⟩, fun w => Bool.false_ne_true (out.2 w)⟩)) Bool.false_ne_true
  · intro w
    have := interior_mono (show cube.body ⊆ (fun x : R3 => x 0) ⁻¹' Ici 0 from fun x hx => cube_ge hx) w
    rw [← (isOpenMap_eval 0).preimage_interior_eq_interior_preimage (continuous_apply 0), interior_Ici] at this
    simp [pt, vec, val_zero] at this
  · rintro ⟨f, hf, o, z⟩
    have := List.all_eq_true.1 cube_told.2.2.2 f hf
    rw [o, Bool.true_and, Bool.not_eq_true', beq_eq_false_iff_ne, side_spec (Solid.fit_of_mem cf hf) pf] at this
    apply this
    rw [show (vec 0 (q 1 2) (q 7 8) : P3).real = V3.at_ (pt (vec 0 (q 1 2) (q 7 8))) from rfl, z]
    rfl
  · simp only [dist2, Fin.sum_univ_three, pt, vec, val_q, val_zero, Matrix.cons_val]
    norm_num

/-! ### A wall inside, with an open face -/

/-- A bar with a side that leans outward: `0 ≤ y ≤ 4` and `0 ≤ z ≤ 2`, from `x = 0` to `x = z + 1`. -/
def leaning : Solid := .prim [(.plane (vec (-1) 0 0) 0, false), (.plane (vec 0 (-1) 0) 0, false),
  (.plane (vec 0 0 (-1)) 0, false), (.plane (vec 0 1 0) (q 4 1), false), (.plane (vec 0 0 1) (q 2 1), false),
  (.plane (vec 1 0 (-1)) 1, false)] (some ⟨(0, 0, 0), (3, 4, 2)⟩)

/-- Whether a surface is the plane that leans, with the bar on its inner side. -/
private def lean : Surf → Bool := Solid.facing (vec 1 0 (-1)) 1

set_option maxRecDepth 100000 in
/-- The wall of a half inside the bar, open at the side that leans, has the point `(7/5, 2, 9/20)`. -/
theorem leaning_told : tells (leaning.hollowed (q 1 2) lean) (vec (q 7 5) (q 2 1) (q 9 20)) true = true ∧
    lean (.plane (vec 1 0 (-1)) 1) = true := by decide +kernel

private theorem leaning_body : leaning.body =
    {x | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ 0 ≤ x 2 ∧ x 1 ≤ 4 ∧ x 2 ≤ 2 ∧ x 0 ≤ x 2 + 1} := by
  ext x
  simp only [leaning, Solid.body, List.forall_mem_cons, Bool.false_eq_true, ite_false, mem_ofPred_eq, Surf.sideAt,
    sign_nonpos_iff, Surf.poly, V3.dot, V3.of, V3.at_, vec, Arith.of, Surd.val_neg, val_zero, val_one, val_q]
  norm_num
  intros
  constructor <;> intro <;> linarith

/-- The wall inside a solid with an open face that leans is not the points near the other faces. -/
theorem not_hollowedOpen : ¬ hollowedOpen := fun h => by
  obtain ⟨u, hu, m⟩ := exists_of_tells ⟨fit_q _ _, fit_q _ _, fit_q _ _⟩ leaning_told.1
  have k := h leaning u (q 1 2) lean (Solid.fit_of_no (by decide +kernel)) (fit_q _ _) (by rw [val_q]; norm_num) hu
  obtain ⟨-, y, hy, l⟩ := (k ▸ m.1 rfl : _ ∈ leaning.body ∩ near _ _)
  have far : kept leaning lean ⊆ {y | 9 / 25 ≤ (7 / 5 - y 0) ^ 2 + (2 - y 1) ^ 2 + (9 / 20 - y 2) ^ 2} := by
    refine closure_minimal ?_ (isClosed_le continuous_const (by fun_prop))
    rintro y ⟨⟨c, n⟩, away⟩
    have cl : IsClosed leaning.body := by
      rw [leaning_body]
      simp only [ofPred_and]
      exact (isClosed_le (by fun_prop) (by fun_prop)).inter <| (isClosed_le (by fun_prop) (by fun_prop)).inter <|
        (isClosed_le (by fun_prop) (by fun_prop)).inter <| (isClosed_le (by fun_prop) (by fun_prop)).inter <|
          (isClosed_le (by fun_prop) (by fun_prop)).inter <| isClosed_le (by fun_prop) (by fun_prop)
    rw [cl.closure_eq, leaning_body] at c
    obtain ⟨c0, c1, c2, c3, c4, c5⟩ := c
    have off : y 0 ≠ y 2 + 1 := fun e =>
      away ⟨.plane (vec 1 0 (-1)) 1, by simp [leaning, Solid.surfsOf], leaning_told.2, by
      simp only [Surf.sideAt, Surf.poly, V3.dot, V3.of, V3.at_, vec, Arith.of, Surd.val_neg, val_zero, val_one, e]
      norm_num⟩
    by_contra lt
    refine n (interior_maximal (s := leaning.body)
      (t := {x | 0 < x 0 ∧ 0 < x 1 ∧ 0 < x 2 ∧ x 1 < 4 ∧ x 2 < 2 ∧ x 0 < x 2 + 1}) ?_ ?_ ?_)
    · rw [leaning_body]
      exact fun x hx => ⟨hx.1.le, hx.2.1.le, hx.2.2.1.le, hx.2.2.2.1.le, hx.2.2.2.2.1.le, hx.2.2.2.2.2.le⟩
    · simp only [ofPred_and]
      exact (isOpen_lt (by fun_prop) (by fun_prop)).inter <| (isOpen_lt (by fun_prop) (by fun_prop)).inter <|
        (isOpen_lt (by fun_prop) (by fun_prop)).inter <| (isOpen_lt (by fun_prop) (by fun_prop)).inter <|
          (isOpen_lt (by fun_prop) (by fun_prop)).inter <| isOpen_lt (by fun_prop) (by fun_prop)
    · rw [mem_ofPred_eq, not_le] at lt
      refine ⟨c0.lt_of_ne fun e => ?_, c1.lt_of_ne fun e => ?_, c2.lt_of_ne fun e => ?_, c3.lt_of_ne fun e => ?_,
        c4.lt_of_ne fun e => ?_, c5.lt_of_ne off⟩
      · rw [← e] at lt; nlinarith [sq_nonneg (2 - y 1), sq_nonneg (9 / 20 - y 2)]
      · rw [← e] at lt; nlinarith [sq_nonneg (7 / 5 - y 0), sq_nonneg (9 / 20 - y 2)]
      · rw [← e] at lt c5; nlinarith [sq_nonneg (2 - y 1)]
      · rw [e] at lt; nlinarith [sq_nonneg (7 / 5 - y 0), sq_nonneg (9 / 20 - y 2)]
      · rw [e] at lt; nlinarith [sq_nonneg (7 / 5 - y 0), sq_nonneg (2 - y 1)]
  have := far hy
  simp only [dist2, Fin.sum_univ_three, pt, vec, val_q, Matrix.cons_val, mem_ofPred_eq] at l this
  norm_num at l
  linarith

end LeanKernel.Refuted
