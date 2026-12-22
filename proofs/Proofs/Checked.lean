import LeanKernel.Checked
import Proofs.Anchors
import Proofs.Reported

/-!
# What a checked report says

This file proves what `Solid.checkedReport` shows. A report that passes has a volume that lies between the two bounds,
and where the boxes of the recipe contain its parts, the volume of the solid lies between them too, so the two are no
further apart than the bounds. A report that is refused is wrong: for such a recipe, its volume is not that of the
solid, or its area is below zero. So the check refuses no right report of a recipe whose boxes contain its parts.

Nothing is asked of the numbers of the recipe or of the report, as the kernel tests them (`Solid.fit_of_report`).

## Main statements

* `LeanKernel.Report.checked_between`: the volume of a report that passes lies between the bounds.
* `LeanKernel.Report.checked_error`: a report that is refused has a volume outside the bounds, or a volume or an area
  below zero.
* `LeanKernel.Solid.checkedReport_between`: where the report of a recipe passes, its volume and the volume of the solid
  lie between the same two numbers.
* `LeanKernel.Solid.checkedReport_error`: where the report of a recipe is refused by the check, it is wrong.
* `LeanKernel.unitBlock_between`: the unit block passes, so the conditions can be met.

## Tags

volume, bounds, report, check, contradiction
-/

open MeasureTheory

namespace LeanKernel

/-- Where `Val.against` gives a sign, it is the sign of the difference. -/
theorem Val.against_spec {v : Val} {q : ℚ} {k : ℤ} (h : v.against v.enclose q = some k) :
    (SignType.sign (v.val - q) : ℤ) = k := by
  unfold Val.against at h
  split at h
  · cases h
  next w =>
  have f : v.Fit := Val.fits_iff.1 (by simpa using w)
  have e := Val.enclose_spec f
  split at h
  · next l =>
    obtain rfl := Option.some.inj h
    have l : (q : ℝ) < v.enclose.lo := by exact_mod_cast l
    rw [_root_.sign_pos (by linarith [e.1])]
    rfl
  split at h
  · next l =>
    obtain rfl := Option.some.inj h
    have l : (v.enclose.hi : ℝ) < q := by exact_mod_cast l
    rw [_root_.sign_neg (by linarith [e.2])]
    rfl
  · have c := Val.ofSurd_spec (Surd.fit_ofRat q)
    have := Val.sign?_spec h
    rwa [(Val.sub_spec f c.1).2, c.2, Surd.val_ofRat] at this

/-- Where `Val.against` gives no more than zero, the measure is no more than the number. -/
theorem Val.le_of_against {v : Val} {q : ℚ} (h : (v.against v.enclose q).any (· ≤ 0) = true) : v.val ≤ q := by
  obtain ⟨k, e, h⟩ := (Option.any_eq_true _ _).1 h
  have s := Val.against_spec e
  by_contra n
  rw [_root_.sign_pos (by linarith)] at s
  simp only [decide_eq_true_iff] at h
  simp at s
  omega

/-- Where `Val.against` gives no less than zero, the measure is no less than the number. -/
theorem Val.ge_of_against {v : Val} {q : ℚ} (h : (v.against v.enclose q).any (· ≥ 0) = true) : (q : ℝ) ≤ v.val := by
  obtain ⟨k, e, h⟩ := (Option.any_eq_true _ _).1 h
  have s := Val.against_spec e
  by_contra n
  rw [_root_.sign_neg (by linarith)] at s
  simp only [ge_iff_le, decide_eq_true_iff] at h
  simp at s
  omega

/-- Where `Val.against` gives -1, the measure is below the number. -/
theorem Val.lt_of_against {v : Val} {q : ℚ} (h : v.against v.enclose q = some (-1)) : v.val < q := by
  have s := Val.against_spec h
  by_contra n
  rcases (sub_nonneg.2 (not_lt.1 n)).eq_or_lt with z | p
  · rw [← z] at s
    simp at s
  · rw [_root_.sign_pos p] at s
    simp at s

/-- Where `Val.against` gives 1, the measure is above the number. -/
theorem Val.gt_of_against {v : Val} {q : ℚ} (h : v.against v.enclose q = some 1) : (q : ℝ) < v.val := by
  have s := Val.against_spec h
  by_contra n
  rcases (sub_nonpos.2 (not_lt.1 n)).eq_or_lt with z | p
  · rw [z] at s
    simp at s
  · rw [_root_.sign_neg p] at s
    simp at s

/-- The volume of a report that passes lies between the bounds. -/
theorem Report.checked_between {r r' : Report} {b : Option (ℚ × ℚ)} {lo hi : ℚ}
    (h : r.checked b = .ok (.between r' lo hi)) :
    r' = r ∧ b = some (lo, hi) ∧ (lo : ℝ) ≤ r.volume.val ∧ r.volume.val ≤ hi := by
  unfold Report.checked at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  repeat' split at h
  all_goals first
    | cases h; done
    | (rename_i c; cases c)
    | (rename_i c
       cases h
       simp only [Bool.and_eq_true] at c
       exact ⟨rfl, rfl, Val.ge_of_against c.1, Val.le_of_against c.2⟩)

/-- A report that is refused has a volume outside the bounds, or a volume or an area below zero. -/
theorem Report.checked_error {r : Report} {b : Option (ℚ × ℚ)} {why : Refusal} (h : r.checked b = .error why) :
    why.kind = .contradicted ∧ (r.volume.val < 0 ∨ (∃ a, r.area = some a ∧ a.val < 0) ∨
      ∃ lo hi, b = some (lo, hi) ∧ (r.volume.val < lo ∨ hi < r.volume.val)) := by
  unfold Report.checked at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  split at h
  · next c =>
    cases h
    exact ⟨rfl, .inl (by simpa using Val.lt_of_against c)⟩
  have ends : ∀ {lo hi : ℚ}, (r.volume.against r.volume.enclose lo = some (-1) ||
      r.volume.against r.volume.enclose hi = some 1) = true → r.volume.val < lo ∨ hi < r.volume.val := fun c => by
    simp only [Bool.or_eq_true, decide_eq_true_iff] at c
    exact c.imp Val.lt_of_against Val.gt_of_against
  cases e : r.area with
  | none =>
    simp only [e] at h
    split at h
    · cases h
    split_ifs at h with c <;> cases h <;> exact ⟨rfl, .inr (.inr ⟨_, _, rfl, ends c⟩)⟩
  | some a =>
    simp only [e] at h
    split_ifs at h with n
    · cases h
      exact ⟨rfl, .inr (.inl ⟨a, rfl, by simpa using Val.lt_of_against n⟩)⟩
    split at h
    · cases h
    split_ifs at h with c <;> cases h <;> exact ⟨rfl, .inr (.inr ⟨_, _, rfl, ends c⟩)⟩

/-- Where the report of a recipe passes, its volume lies between the bounds. Where besides the boxes of the recipe
contain its parts, the volume of the solid lies between them too. -/
theorem Solid.checkedReport_between {s : Solid} {n : ℕ} {r : Report} {lo hi : ℚ}
    (h : s.checkedReport n = .ok (.between r lo hi)) :
    s.report = .ok r ∧ r.volume.val ∈ Set.Icc (lo : ℝ) hi ∧ (s.Boxed → volume.real s.body ∈ Set.Icc (lo : ℝ) hi) := by
  unfold Solid.checkedReport at h
  cases e : s.report with
  | error why => rw [e] at h; cases h
  | ok q =>
    rw [e] at h
    obtain ⟨rfl, b, l, u⟩ := Report.checked_between (r := q) h
    exact ⟨rfl, ⟨l, u⟩, fun hb => volumeBetween_spec (fit_of_report e).1 hb b⟩

/-- Where the report `r` of a recipe is refused by the check and the boxes of the recipe contain its parts, `r` is
wrong: its volume is not the volume of the solid, or its area is below zero. -/
theorem Solid.checkedReport_error {s : Solid} {n : ℕ} {r : Report} {why : Refusal} (e : s.report = .ok r)
    (h : s.checkedReport n = .error why) (hb : s.Boxed) :
    r.volume.val ≠ volume.real s.body ∨ ∃ a, r.area = some a ∧ a.val < 0 := by
  unfold Solid.checkedReport at h
  rw [e] at h
  obtain ⟨-, l | l | ⟨lo, hi, b, l⟩⟩ := Report.checked_error (r := r) h
  · exact .inl fun q => absurd measureReal_nonneg (not_le.2 (q ▸ l))
  · exact .inr l
  · have k := volumeBetween_spec (fit_of_report e).1 hb b
    refine .inl fun q => ?_
    rw [q] at l
    rcases l with l | l <;> linarith [k.1, k.2]

/-- The report of the unit block passes, and its boxes contain its parts, so the conditions of
`Solid.checkedReport_between` can be met. -/
theorem unitBlock_between : Anchor.unitBlock.Boxed ∧
    ∃ r, Anchor.unitBlock.checkedReport 4 = .ok (.between r (1 - 9 / 2 ^ 40) 1) := by
  obtain ⟨r, e, v, a⟩ := Solid.exists_report Anchor.unitBlock_volume? Anchor.unitBlock_area?
  have b : Anchor.unitBlock.volumeBetween 4 = some (1 - 9 / 2 ^ 40, 1) := by
    have h : (Anchor.unitBlock.volumeBetween 4).any (fun b => b.1 == 1 - 9 / 2 ^ 40 && b.2 == 1) = true := by
      decide +kernel
    obtain ⟨⟨x, y⟩, e, h⟩ := (Option.any_eq_true _ _).1 h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    rw [e, h.1, h.2]
  refine ⟨Anchor.unitBlock_boxed, r, ?_⟩
  have v0 : (rat 1).against (rat 1).enclose 0 = some 1 := by decide +kernel
  have v2 : (rat 1).against (rat 1).enclose (1 - 9 / 2 ^ 40) = some 1 := by decide +kernel
  have v1 : (rat 1).against (rat 1).enclose 1 = some 0 := by decide +kernel
  have a0 : (rat 6).against (rat 6).enclose 0 = some 1 := by decide +kernel
  simp [Solid.checkedReport, e, b, Report.checked, v, a, v0, v1, v2, a0, bind, Except.bind, pure, Except.pure]

end LeanKernel
