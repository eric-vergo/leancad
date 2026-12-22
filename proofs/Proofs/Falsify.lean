import Proofs.Anchors
import Proofs.Kinds
import Proofs.Reported
import Proofs.ValSign

/-!
# Reports against the statements about them

`Spec.volume` (`Proofs/Specs.lean`) and `Spec.sameMeaning` (`Proofs/Meaning.lean`) are goals about the
reports that the kernel does not mark approximate. In this file we give programs that look for a report that contradicts
them, and prove that finding one refutes the statements. We also prove what comparing a volume with bounds
shows for a recipe whose boxes hold its parts, whatever the mark of its report (`Spec.volumeChecked`).

**That a program finds nothing proves nothing**: a report that is wrong by less than the bounds tell, or
wrong alike in both orders, is not found.

## Main definitions

* `LeanKernel.Falsify.Conditions`: what `Spec.volume` asks of a recipe.
* `LeanKernel.Falsify.foundVolume?`: the volume that the kernel reports for a recipe, where it does
  not mark the report approximate. The programs read no other report.
* `LeanKernel.Falsify.negative`, `LeanKernel.Falsify.below`, `LeanKernel.Falsify.above`,
  `LeanKernel.Falsify.under`: programs that find a negative volume, two volumes that differ, a volume above
  the bounds of a recipe that holds the first, and one below the bounds of a recipe that the first holds.

## Main statements

* `LeanKernel.Falsify.not_volume_of_negative`, `LeanKernel.Falsify.not_volume_of_below`,
  `LeanKernel.Falsify.not_volume_of_above`, `LeanKernel.Falsify.not_volume_of_under`: what
  each program finds refutes `Spec.volume`.
* `LeanKernel.Falsify.not_sameMeaning_of_below`: two volumes found to differ, for recipes with one
  regularized point set, refute `Spec.sameMeaning`.
* `LeanKernel.Solid.volumeBetween_regular`: the volume of the regularized point set lies between the bounds.
* `LeanKernel.Spec.volumeChecked_holds`: the statement `Spec.volumeChecked`.

## Tags

specification, counterexample, evaluation, volume, bounds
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

/-- The volume that the kernel reports for `s`, where it does not mark the report approximate. -/
def foundVolume? (s : Solid) : Option Val :=
  match s.report with
  | .ok r => if r.exactness ≠ .approximate then some r.volume else none
  | .error _ => none

/-- The report behind `foundVolume?`. -/
theorem of_foundVolume? {s : Solid} {v : Val} (h : foundVolume? s = some v) :
    ∃ r, s.report = .ok r ∧ r.exactness ≠ .approximate ∧ r.volume = v := by
  unfold foundVolume? at h
  split at h
  · next r hr =>
    split_ifs at h with e
    exact ⟨r, hr, e, Option.some.inj h⟩
  · cases h

/-- Whether the kernel gives a report for `s`, not marked approximate, whose volume it finds negative. -/
def negative (s : Solid) : Bool := (foundVolume? s).any (·.sign? == some (-1))

/-- Whether the kernel gives reports for `s` and `t`, neither marked approximate, and the enclosure of the
first volume lies below that of the second. -/
def below (s t : Solid) : Bool :=
  match foundVolume? s, foundVolume? t with
  | some v, some w => v.enclose.hi < w.enclose.lo
  | _, _ => false

/-- Whether the kernel gives a report for `s`, not marked approximate, with a volume above the upper bound
that `n` bisections give on the volume of `t`. -/
def above (s t : Solid) (n : ℕ) : Bool :=
  match foundVolume? s, t.volumeBetween n with
  | some v, some b => b.2 < v.enclose.lo
  | _, _ => false

/-- Whether the kernel gives a report for `s`, not marked approximate, with a volume below the lower bound
that `n` bisections give on the volume of `t`. -/
def under (s t : Solid) (n : ℕ) : Bool :=
  match foundVolume? s, t.volumeBetween n with
  | some v, some b => v.enclose.hi < b.1
  | _, _ => false

/-- A volume found negative refutes the volume statement. -/
theorem not_volume_of_negative {s : Solid} (c : Conditions s) (h : negative s = true) :
    ¬ Spec.volume := by
  intro v
  obtain ⟨a, ha, h⟩ := (Option.any_eq_true _ _).1 h
  obtain ⟨r, hr, e, rfl⟩ := of_foundVolume? ha
  have k := Val.sign?_spec (beq_iff_eq.1 h)
  rcases (v s r c.fit c.proper c.boxed c.bounded hr e).1.eq_or_lt with z | l
  · simp [← z] at k
  · simp [_root_.sign_pos l] at k

/-- Where the enclosures of two volumes are found apart, the volumes differ. -/
theorem exists_lt_of_below {s t : Solid} (h : below s t = true) :
    ∃ r r', s.report = .ok r ∧ t.report = .ok r' ∧ r.exactness ≠ .approximate ∧
      r'.exactness ≠ .approximate ∧
      r.volume.val < r'.volume.val := by
  unfold below at h
  split at h
  · next v w hv hw =>
    obtain ⟨r, hr, e, rfl⟩ := of_foundVolume? hv
    obtain ⟨r', hr', e', rfl⟩ := of_foundVolume? hw
    have a := (Val.enclose_spec (Solid.fit_of_report hr).2.1).2
    have b := (Val.enclose_spec (Solid.fit_of_report hr').2.1).1
    have l : ((r.volume.enclose.hi : ℚ) : ℝ) < r'.volume.enclose.lo := by
      exact_mod_cast of_decide_eq_true h
    exact ⟨r, r', hr, hr', e, e', a.trans_lt (l.trans_le b)⟩
  · cases h

/-- Two recipes with one regularized point set and volumes found to differ refute the statement that the
reports depend on the meaning only. -/
theorem not_sameMeaning_of_below {s t : Solid} (cs : Conditions s) (ct : Conditions t)
    (e : s.regular = t.regular) (h : below s t = true) : ¬ Spec.sameMeaning := by
  intro m
  obtain ⟨r, r', hr, hr', x, x', l⟩ := exists_lt_of_below h
  exact l.ne (m s t r r' cs.fit cs.proper cs.boxed cs.bounded ct.fit ct.proper ct.boxed ct.bounded
    hr hr' x x' e).1

/-- Two recipes with one regularized point set and volumes found to differ refute the volume
statement. -/
theorem not_volume_of_below {s t : Solid} (cs : Conditions s) (ct : Conditions t)
    (e : s.regular = t.regular) (h : below s t = true) : ¬ Spec.volume := by
  intro v
  obtain ⟨r, r', hr, hr', x, x', l⟩ := exists_lt_of_below h
  have a := v s r cs.fit cs.proper cs.boxed cs.bounded hr x
  have b := v t r' ct.fit ct.proper ct.boxed ct.bounded hr' x'
  exact l.ne ((ENNReal.ofReal_eq_ofReal_iff a.1 b.1).1 (a.2.symm.trans (e ▸ b.2)))

end Falsify

/-- The volume of the regularized point set of a tame recipe inside its boxes lies between the two numbers
that the kernel gives. -/
theorem Solid.volumeBetween_regular {s : Solid} (hs : s.Fit) (ht : s.Tame) (hb : s.Boxed) {n : ℕ}
    {lo hi : ℚ} (h : s.volumeBetween n = some (lo, hi)) :
    lo ≤ volume.real s.regular ∧ volume.real s.regular ≤ hi := by
  have e : volume.real s.regular = volume.real s.body := by
    rw [measureReal_def, Spec.regularVolume_holds s ht, Solid.volume_points, measureReal_def]
  rw [e]
  exact Solid.volumeBetween_spec hs hb h

theorem Spec.volumeChecked_holds : Spec.volumeChecked := by
  intro s r n lo hi hs hp hb _ h ⟨l, u⟩
  have a := Solid.volumeBetween_regular hs (hp.tame hs) hb h
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- A volume found above the bounds of a recipe that holds the first refutes the volume statement. -/
theorem Falsify.not_volume_of_above {s t : Solid} {n : ℕ} (cs : Conditions s) (ct : Conditions t)
    (sub : s.points ⊆ t.points) (h : above s t n = true) : ¬ Spec.volume := by
  intro v
  unfold above at h
  split at h
  · next w b hw hb =>
    obtain ⟨r, hr, e, rfl⟩ := of_foundVolume? hw
    have a := v s r cs.fit cs.proper cs.boxed cs.bounded hr e
    have lo := (Val.enclose_spec (Solid.fit_of_report hr).2.1).1
    have hi := (Solid.volumeBetween_regular ct.fit (ct.proper.tame ct.fit) ct.boxed (lo := b.1)
      (hi := b.2) hb).2
    have l : ((b.2 : ℚ) : ℝ) < r.volume.enclose.lo := by exact_mod_cast of_decide_eq_true h
    have m : volume.real s.regular ≤ volume.real t.regular := by
      rw [measureReal_def, measureReal_def, Spec.regularVolume_holds s (cs.proper.tame cs.fit),
        Spec.regularVolume_holds t (ct.proper.tame ct.fit)]
      exact measureReal_mono sub ct.bounded.measure_lt_top.ne
    have k : volume.real s.regular = r.volume.val := by
      rw [measureReal_def, a.2, ENNReal.toReal_ofReal a.1]
    linarith
  · cases h

/-- A volume found below the bounds of a recipe that the first holds refutes the volume statement. -/
theorem Falsify.not_volume_of_under {s t : Solid} {n : ℕ} (cs : Conditions s) (ct : Conditions t)
    (sub : t.points ⊆ s.points) (h : under s t n = true) : ¬ Spec.volume := by
  intro v
  unfold under at h
  split at h
  · next w b hw hb =>
    obtain ⟨r, hr, e, rfl⟩ := of_foundVolume? hw
    have a := v s r cs.fit cs.proper cs.boxed cs.bounded hr e
    have hi := (Val.enclose_spec (Solid.fit_of_report hr).2.1).2
    have lo := (Solid.volumeBetween_regular ct.fit (ct.proper.tame ct.fit) ct.boxed (lo := b.1)
      (hi := b.2) hb).1
    have l : (r.volume.enclose.hi : ℝ) < ((b.1 : ℚ) : ℝ) := by exact_mod_cast of_decide_eq_true h
    have m : volume.real t.regular ≤ volume.real s.regular := by
      rw [measureReal_def, measureReal_def, Spec.regularVolume_holds s (cs.proper.tame cs.fit),
        Spec.regularVolume_holds t (ct.proper.tame ct.fit)]
      exact measureReal_mono sub cs.bounded.measure_lt_top.ne
    have k : volume.real s.regular = r.volume.val := by
      rw [measureReal_def, a.2, ENNReal.toReal_ofReal a.1]
    linarith
  · cases h

end LeanKernel
