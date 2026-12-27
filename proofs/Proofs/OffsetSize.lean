import Proofs.Marks
import Proofs.Shrunk

/-!
# The size of an offset, and the mark of what it gives

`Solid.offsetSize` refuses an offset by a size below 0. In this file we show that whatever offsets to one side gives a solid only for
a size of 0 or more, and that no such size is refused by the test. We also show that a solid that is grown, shrunk, opened or filled is
no more exact than the marks in its recipe.

That is the mark that is kept, and not that of the boundary of the solid. `Solid.shrunk` moves each side of an intersection by itself,
from the numbers of the recipe, and reads no boundary. So a solid of exact numbers whose boundary the kernel only finds approximately
can be shrunk exactly. `lens` is such a one: a ball and a cylinder that cross in a curve that no root gives. Shrunk by 1, the ball no
longer reaches the cylinder. What is left is marked `exact`, and it is the set of the points at least 1 from the outside
(`Spec.shrunkConvex`).

## Main statements

* `LeanKernel.Solid.offsetSize_eq_ok`, `LeanKernel.Solid.offsetSize_iff`: the test passes just the sizes of 0 or more.
* `LeanKernel.Solid.size_of_grown` and the theorems like it: a result comes only from a size of 0 or more.
* `LeanKernel.Solid.offsetSize_bind`: for such a size, a step after the test is what it is without the test.
* `LeanKernel.Solid.offsets_arrive`: a block, and for `Solid.filled` a cylinder, is offset by 0 and by 1.
* `LeanKernel.Solid.mark_of_shrunk`, `LeanKernel.Solid.mark_of_grown`, `LeanKernel.Solid.mark_of_opened`,
  `LeanKernel.Solid.mark_of_filled`: the result is no more exact than the marks in the recipe.
* `LeanKernel.Solid.lens_shrunk`: `lens` shrunk by 1 is marked `exact` and is the right set, and opened by 1 is marked `exact`.

## What is not covered

That what `Solid.grown` makes of a rod is the set of points near it is not proved.

## Tags

offset, exactness, refusal, size
-/

namespace LeanKernel

private theorem bind_eq_ok {ε α β : Type} {m : Except ε α} {f : α → Except ε β} {t : β} :
    (m >>= f) = .ok t ↔ ∃ x, m = .ok x ∧ f x = .ok t := by
  cases m <;> simp [bind, Except.bind]

private theorem le_min {a b c : Exactness} (h : a ≤ b) (k : a ≤ c) : a ≤ b.min c := by
  unfold Exactness.min
  split <;> assumption

namespace Solid

/-! ### The test -/

/-- The test of the size passes just the sizes whose sign is 0 or more. -/
theorem offsetSize_eq_ok {t : Surd} : offsetSize t = .ok () ↔ 0 ≤ t.sign := by
  unfold offsetSize
  split
  · exact ⟨fun h => (by cases h), fun h => by omega⟩
  · exact ⟨fun _ => by omega, fun _ => rfl⟩

/-- The test of the size passes just the numbers that are 0 or more. -/
theorem offsetSize_iff {t : Surd} (h : t.Fit) : offsetSize t = .ok () ↔ 0 ≤ t.val :=
  offsetSize_eq_ok.trans (Surd.sign_nonneg_iff h)

/-- For a size of 0 or more, what comes after the test is what it is without the test. -/
theorem offsetSize_bind {α : Type} {t : Surd} (h : 0 ≤ t.sign) (f : Unit → Res α) : (offsetSize t >>= f) = f () := by
  rw [offsetSize_eq_ok.2 h]
  rfl

private theorem size_of_bind {α : Type} {t : Surd} {f : Unit → Res α} {x : α} (h : (offsetSize t >>= f) = .ok x) :
    0 ≤ t.sign := by
  obtain ⟨_, h, -⟩ := bind_eq_ok.1 h
  exact offsetSize_eq_ok.1 h

/-! ### A result comes only from a size of 0 or more -/

theorem size_of_near {b : Brep} {t : Surd} {inward kept sharp} {l : List Solid} (h : Solid.near b t inward kept sharp = .ok l) :
    0 ≤ t.sign := by
  unfold Solid.near at h
  exact size_of_bind h

theorem size_of_grownRod {sides : List (Surf × Bool)} {t : Surd} {u : Solid} (h : grownRod sides t = .ok (some u)) :
    0 ≤ t.sign := by
  unfold grownRod at h
  dsimp only at h
  split at h
  · exact size_of_bind h
  · cases h

/-- A solid is grown only by a size of 0 or more. -/
theorem size_of_grown {s u : Solid} {t : Surd} (h : s.grown t = .ok u) : 0 ≤ t.sign := by
  simp only [grown, Res.asked_eq_ok] at h
  repeat' (first
    | exact size_of_grownRod ‹_›
    | exact size_of_near ‹_›
    | obtain ⟨_, _, h⟩ := bind_eq_ok.1 h
    | split at h)

/-- A solid is shrunk only by a size of 0 or more. -/
theorem size_of_shrunk {s u : Solid} {t : Surd} (h : s.shrunk t = .ok u) : 0 ≤ t.sign := by
  simp only [shrunk, Res.asked_eq_ok] at h
  exact size_of_bind h

/-- A solid is opened only by a radius of 0 or more. -/
theorem size_of_opened {s u : Solid} {r : Surd} (h : s.opened r = .ok u) : 0 ≤ r.sign := by
  obtain ⟨_, h, -⟩ := bind_eq_ok.1 (Res.calledAs_eq_ok.1 (Res.calledAs_eq_ok.1 h))
  exact size_of_shrunk h

/-- A solid is filled only by a radius of 0 or more. -/
theorem size_of_filled {s u : Solid} {r : Surd} (h : s.filled r = .ok u) : 0 ≤ r.sign := by
  obtain ⟨_, h, -⟩ := bind_eq_ok.1 (Res.calledAs_eq_ok.1 (Res.calledAs_eq_ok.1 h))
  exact size_of_grown h

/-- A solid is hollowed only to a wall of a thickness of 0 or more. -/
theorem size_of_hollowed {s u : Solid} {t : Surd} {opening} (h : s.hollowed t opening = .ok u) : 0 ≤ t.sign := by
  simp only [hollowed, Res.asked_eq_ok] at h
  repeat' (first | exact size_of_near ‹_› | obtain ⟨_, _, h⟩ := bind_eq_ok.1 h)

/-- A solid is wrapped only in a wall of a thickness of 0 or more. -/
theorem size_of_wrapped {s u : Solid} {t : Surd} {opening} (h : s.wrapped t opening = .ok u) : 0 ≤ t.sign := by
  simp only [wrapped, Res.asked_eq_ok] at h
  repeat' (first | exact size_of_near ‹_› | obtain ⟨_, _, h⟩ := bind_eq_ok.1 h)

/-- A shell is made only with a wall of a thickness of 0 or more. -/
theorem size_of_shell {s u : Solid} {t : Surd} {opening offset} (h : s.shell t opening offset = .ok u) : 0 ≤ t.sign := by
  simp only [shell, Res.asked_eq_ok] at h
  exact size_of_bind h

/-- Every edge is cut back only by a size above 0. -/
theorem size_of_chamferAll {s u : Solid} {d : Surd} {corners} (h : s.chamferAll d corners = .ok u) : 0 < d.sign := by
  simp only [chamferAll, Res.during_eq_ok] at h
  split at h
  · obtain ⟨_, h, -⟩ := bind_eq_ok.1 h
    cases h
  · omega

/-- A sheet is thickened only by sizes of 0 or more on both sides. -/
theorem size_of_thickened {s : Sheet} {u : Solid} {out in_ : Surd} {sharp} (h : s.thickened out in_ sharp = .ok u) :
    0 ≤ out.sign ∧ 0 ≤ in_.sign := by
  simp only [Sheet.thickened, Res.asked_eq_ok] at h
  obtain ⟨_, -, h⟩ := bind_eq_ok.1 h
  obtain ⟨_, h1, h⟩ := bind_eq_ok.1 h
  obtain ⟨_, h2, -⟩ := bind_eq_ok.1 h
  exact ⟨size_of_near h1, size_of_near h2⟩

/-! ### A size of 0 or more arrives -/

/-- A block of side 4. -/
def die : Solid := .block (vec 0 0 0) (vec 4 4 4)

/-- A cylinder of radius 2 and height 4. -/
def rod : Solid := .cylinder (vec 0 0 0) (vec 0 0 4) 2

private def arrives (t : Surd) : Bool := [die.grown t, die.shrunk t, die.opened t, rod.filled t, die.hollowed t fun _ => false,
  die.wrapped t fun _ => false, ({ of := die } : Sheet).thickened t t].all (·.toOption.any (·.exactness == .exact))

set_option maxRecDepth 100000 in
private theorem run : (arrives 0 && arrives 1) = true := by decide +kernel

private theorem of_any {r : Res Solid} (h : r.toOption.any (·.exactness == .exact) = true) :
    ∃ u, r = .ok u ∧ u.exactness = .exact := by
  cases r with
  | error _ => cases h
  | ok u => exact ⟨u, rfl, by revert h; simp only [Except.toOption, Option.any]; cases u.exactness <;> decide⟩

/-- **A block, and for `Solid.filled` a cylinder, is offset by 0 and by 1 in each of the seven ways**, and each result is marked `exact`. -/
theorem offsets_arrive : ∀ t ∈ [(0 : Surd), 1], ∀ r ∈ [die.grown t, die.shrunk t, die.opened t, rod.filled t,
    die.hollowed t fun _ => false, die.wrapped t fun _ => false, ({ of := die } : Sheet).thickened t t],
    ∃ u, r = .ok u ∧ u.exactness = .exact := by
  have h := run
  rw [Bool.and_eq_true] at h
  intro t ht r hr
  have k : arrives t = true := by
    rcases List.mem_pair.1 ht with rfl | rfl
    exacts [h.1, h.2]
  exact of_any (List.all_eq_true.1 k r hr)

/-! ### The marks that are kept -/

private theorem each_le {t : Surd} : ∀ {s u : Solid}, shrunk.each t s = .ok (some u) → u.exactness ≤ s.exactness
  | .prim .., _, _ => Exactness.le_exact _
  | .refused _, _, h | .union .., _, h | .diff .., _, h => by cases h
  | .inter a b, u, h => by
    simp only [shrunk.each] at h
    obtain ⟨x, hx, h⟩ := bind_eq_ok.1 h
    obtain ⟨y, hy, h⟩ := bind_eq_ok.1 h
    split at h
    · cases h
      exact le_min (Exactness.le_trans (Exactness.min_le_left _ _) (each_le hx))
        (Exactness.le_trans (Exactness.min_le_right _ _) (each_le hy))
    · cases h
  | .note n s, u, h => by
    simp only [shrunk.each] at h
    obtain ⟨x, hx, h⟩ := bind_eq_ok.1 h
    cases x with
    | none => cases h
    | some x =>
      cases h
      exact le_min (Exactness.min_le_left _ _) (Exactness.le_trans (Exactness.min_le_right _ _) (each_le hx))

/-- **A shrunk solid is no more exact than the marks in the recipe of the solid.** -/
theorem mark_of_shrunk {s u : Solid} {t : Surd} (h : s.shrunk t = .ok u) : u.exactness ≤ s.exactness := by
  have k := h
  simp only [shrunk, Res.asked_eq_ok] at h
  obtain ⟨_, -, h⟩ := bind_eq_ok.1 h
  split at h
  · cases h
  obtain ⟨x, hx, h⟩ := bind_eq_ok.1 h
  cases x with
  | some x => cases h; exact each_le hx
  | none =>
    obtain ⟨b, hb, _⟩ := bind_eq_ok.1 h
    exact Exactness.le_trans (Spec.shrunkMark_holds s u b t hx hb k) (Brep.exactness_le_of_make hb)

private theorem noted_le_of_peeled : ∀ {s : Solid} {l t} (f : Note → Note) (x : Solid), (∀ n, (f n).mark = n.mark) →
    s.peeled = (l, t) → x.exactness ≤ t.exactness → (x.noted (l.map f)).exactness ≤ s.exactness
  | .note n s, l, t, f, x, hf, h, hx => by
    cases e : s.peeled with
    | mk l' t' =>
      simp only [peeled, e] at h
      cases h
      simp only [List.map_cons, noted, List.foldr_cons, exactness, hf]
      exact le_min (Exactness.min_le_left _ _)
        (Exactness.le_trans (Exactness.min_le_right _ _) (noted_le_of_peeled f x hf e hx))
  | .prim .., _, _, _, _, _, h, hx | .refused _, _, _, _, _, _, h, hx | .union .., _, _, _, _, _, h, hx
  | .inter .., _, _, _, _, _, h, hx | .diff .., _, _, _, _, _, h, hx => by cases h; exact hx

/-- **A grown solid is no more exact than the marks in the recipe of the solid.** -/
theorem mark_of_grown {s u : Solid} {t : Surd} (h : s.grown t = .ok u) : u.exactness ≤ s.exactness := by
  by_cases rod : ∃ notes sides box x, s.peeled = (notes, .prim sides box) ∧ grownRod sides t = .ok (some x)
  · obtain ⟨notes, sides, box, x, hp, hx⟩ := rod
    simp only [grown, hp, hx, Res.asked_eq_ok] at h
    cases h
    exact noted_le_of_peeled _ x (fun _ => rfl) hp (Exactness.le_exact _)
  · have hn : ∀ notes sides box x, s.peeled = (notes, .prim sides box) → grownRod sides t ≠ .ok (some x) :=
      fun _ _ _ _ hp hx => rod ⟨_, _, _, _, hp, hx⟩
    cases hb : Brep.make s with
    | ok b => exact Exactness.le_trans (Spec.grownMark_holds s u b t hn hb h) (Brep.exactness_le_of_make hb)
    | error _ =>
      exfalso
      simp only [grown, hb, Res.asked_eq_ok] at h
      repeat' (first
        | exact hn _ _ _ _ ‹_› ‹_›
        | cases h
        | obtain ⟨_, _, h⟩ := bind_eq_ok.1 h
        | split at h)

/-- **An opened solid is no more exact than the marks in the recipe of the solid.** -/
theorem mark_of_opened {s u : Solid} {r : Surd} (h : s.opened r = .ok u) : u.exactness ≤ s.exactness := by
  obtain ⟨_, hv, h⟩ := bind_eq_ok.1 (Res.calledAs_eq_ok.1 (Res.calledAs_eq_ok.1 h))
  exact Exactness.le_trans (mark_of_grown h) (mark_of_shrunk hv)

/-- **A filled solid is no more exact than the marks in the recipe of the solid.** -/
theorem mark_of_filled {s u : Solid} {r : Surd} (h : s.filled r = .ok u) : u.exactness ≤ s.exactness := by
  obtain ⟨_, hv, h⟩ := bind_eq_ok.1 (Res.calledAs_eq_ok.1 (Res.calledAs_eq_ok.1 h))
  exact Exactness.le_trans (mark_of_shrunk h) (mark_of_grown hv)

/-! ### An exact mark that is deserved -/

private theorem ball_eq {c : P3} {r : Surd} (h : (Solid.ball c r).no = none) :
    ∃ b, Solid.ball c r = .prim [(.sphere c (r * r), false)] b := by
  unfold Solid.ball at h ⊢
  split_ifs at h ⊢
  · simp [no] at h
  · exact ⟨_, rfl⟩

private theorem cylinder_eq {p q : P3} {r : Surd} (h : (Solid.cylinder p q r).no = none) :
    ∃ b, Solid.cylinder p q r = .prim [(.cyl p (q - p) (r * r), false), (.plane (q - p) ((q - p).dot q), false),
      (.plane (-(q - p)) (-((q - p).dot p)), false)] b := by
  unfold Solid.cylinder at h ⊢
  dsimp only at h ⊢
  split_ifs at h ⊢
  · simp [no] at h
  · exact ⟨_, rfl⟩

/-- What the ball of radius 3 about the origin and the cylinder of radius 3/2 from `(1, 0, -2)` to `(1, 0, 2)` have in common. -/
def lens : Solid := .ball (vec 0 0 0) 3 ∩ .cylinder (vec 1 0 (-2)) (vec 1 0 2) (.ofRat (3 / 2))

set_option maxRecDepth 100000 in
private theorem lens_run : ((lens.shrunk 1).toOption.any (·.exactness == .exact) &&
    (lens.opened 1).toOption.any (·.exactness == .exact) && lens.no.isNone) = true := by decide +kernel

/-- **`lens` shrunk by 1 is its points at least 1 from its outside, and is marked `exact`; opened by 1, it is marked `exact`.** -/
theorem lens_shrunk : ∃ u v, lens.shrunk 1 = .ok u ∧ u.regular = Spec.reg (Spec.deep 1 lens.regular) ∧ u.exactness = .exact ∧
    lens.opened 1 = .ok v ∧ v.exactness = .exact := by
  have h := lens_run
  simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at h
  obtain ⟨⟨h1, h2⟩, no⟩ := h
  obtain ⟨u, hu, eu⟩ := of_any h1
  obtain ⟨v, hv, ev⟩ := of_any h2
  have no' : ((Solid.ball (vec 0 0 0) 3).no <|> (Solid.cylinder (vec 1 0 (-2)) (vec 1 0 2) (.ofRat (3 / 2))).no) = none := no
  rw [Option.orElse_eq_orElse, Option.orElse_eq_or, Option.or_eq_none_iff] at no'
  obtain ⟨a, ea⟩ := ball_eq no'.1
  obtain ⟨b, eb⟩ := cylinder_eq no'.2
  have e : lens = .inter _ _ := congrArg₂ Solid.inter ea eb
  have fit : lens.Fit := by unfold lens; fit
  have tested : ∀ f ∈ lens.surfsOf, f.Tested := by
    rw [e]
    simp [surfsOf, Surf.Tested]
  have v1 : (1 : Surd).val = 1 := Surd.val_one
  have v3 : (3 : Surd).val = 3 := by rw [show (3 : Surd) = Surd.ofRat 3 from rfl, Surd.val_ofRat]; norm_num
  have right := Spec.shrunkConvex_holds lens u 1 (by rw [e]; simp [Spec.ConvexRecipe]) fit
    (fun f m => Spec.acceptedProper_holds _ fit no f m (tested f m)) (Surd.fit_ofRat 1) (by rw [v1]; norm_num)
    (fun c r2 m => by
      rw [e] at m
      simp only [surfsOf, List.map_cons, List.map_nil, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        Surf.sphere.injEq, reduceCtorEq] at m
      rw [m.2, Surd.val_mul (a := 3) (b := 3) (Surd.fit_ofRat 3).real (Surd.fit_ofRat 3).real, v1, v3]
      norm_num)
    (fun c a r2 m => by
      rw [e] at m
      simp only [surfsOf, List.map_cons, List.map_nil, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        Surf.cyl.injEq, reduceCtorEq, false_or] at m
      rw [m.2.2, Surd.val_mul (Surd.fit_ofRat _).real (Surd.fit_ofRat _).real, v1, Surd.val_ofRat]
      norm_num) hu
  rw [v1] at right
  exact ⟨u, v, hu, right, eu, hv, ev⟩

end Solid

end LeanKernel
