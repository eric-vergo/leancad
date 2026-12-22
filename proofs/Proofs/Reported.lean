import LeanKernel.Measure
import Proofs.ValSign
import Proofs.WellFormed

/-!
# What a report rests on

The theorems about the kernel's exact numbers, enclosures and closed forms ask that the numbers are well formed. This
file proves that where the kernel gives a report or a part of a closed surface, it has tested that itself, so that
nothing is asked of the recipe there. `Val.sign?_spec` says the same of a sign.

## Main statements

* `LeanKernel.Solid.fit_of_no`: a recipe that `Solid.no` gives no reason against is well formed.
* `LeanKernel.Solid.fit_of_report`: a recipe with a report is well formed, and so are the volume and the area reported.
* `LeanKernel.Face.overWhole_spec`: `Face.overWhole` gives the part of a closed surface that differs from a sum by the multiple of
  the whole that it says.

## Tags

report, well formed, sign, measure
-/

namespace LeanKernel

/-- A recipe that the kernel accepts is well formed. -/
theorem Solid.fit_of_no {s : Solid} (h : s.no = none) : s.Fit := by
  induction s with
  | prim sides b =>
    simp only [Solid.no, Option.map_eq_none_iff, List.find?_eq_none] at h
    intro x hx
    have := h x hx
    exact Surf.fits_iff.1 (by simpa using fun f : x.1.fits = false => this (by simp [f]))
  | union a b iha ihb | inter a b iha ihb | diff a b iha ihb =>
    simp only [Solid.no, Option.orElse_eq_none] at h
    exact ⟨iha h.1, ihb h.2⟩
  | refused why => trivial
  | note n s ih => exact ih h

/-- Where the kernel measures a boundary, the volume and the area it gives are well formed. -/
theorem Brep.fit_of_measure {b : Brep} {r : Report} (h : b.measure = .ok r) :
    r.volume.Fit ∧ ∀ a, r.area = some a → a.Fit := by
  unfold Brep.measure at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  repeat' split at h
  all_goals first
    | cases h; done
    | rename_i c; cases c
    | rename_i c
      cases h
      simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at c
      refine ⟨Val.fits_iff.1 c.1, fun a e => Val.fits_iff.1 ?_⟩
      have := c.2
      simp only at e
      rw [e] at this
      simpa using this

/-- Where the kernel gives a report for a recipe, the recipe is well formed, and so are its volume and area. -/
theorem Solid.fit_of_report {s : Solid} {r : Report} (h : s.report = .ok r) :
    s.Fit ∧ r.volume.Fit ∧ ∀ a, r.area = some a → a.Fit := by
  constructor
  · refine Solid.fit_of_no ?_
    cases e : s.no with
    | none => rfl
    | some why =>
      have : s.report = .error why := by
        simp [Solid.report, Brep.make, Brep.checked, e, bind, Except.bind, throwThe, MonadExceptOf.throw]
      rw [this] at h
      cases h
  · unfold Solid.report at h
    cases e : Brep.make s with
    | error why => rw [e] at h; cases h
    | ok b => rw [e] at h; exact Brep.fit_of_measure h

/-- A measure `x - k y` as the kernel computes it. -/
theorem Val.less_spec {x y : Val} (hx : x.Fit) (hy : y.Fit) (k : ℤ) :
    (x - Val.ofSurd (Surd.ofRat k) * y).Fit ∧ (x - Val.ofSurd (Surd.ofRat k) * y).val = x.val - k * y.val := by
  have c := Val.ofSurd_spec (Surd.fit_ofRat (k : ℚ))
  have m := Val.mul_spec c.1 hy
  have s := Val.sub_spec hx m.1
  refine ⟨s.1, ?_⟩
  rw [s.2, m.2, c.2, Surd.val_ofRat]
  push_cast
  rfl

/-- The quotient that `Face.overWhole` rounds down for the lower end of an enclosure is no more than the true one. -/
private theorem floor_mul_le {l : ℚ} {w : Iv} {S W : ℝ} (hl : (l : ℝ) ≤ S) (hw : w.Holds W) (p : 0 < w.lo) :
    ((l / (if l < 0 then w.lo else w.hi)).floor : ℝ) * W ≤ S := by
  have p' : (0 : ℝ) < w.lo := by exact_mod_cast p
  have q' : (0 : ℝ) < w.hi := p'.trans_le (hw.1.trans hw.2)
  have q : 0 < w.hi := by exact_mod_cast q'
  have f := Rat.le_floor_iff.1 (le_refl (l / (if l < 0 then w.lo else w.hi)).floor)
  set k := (l / (if l < 0 then w.lo else w.hi)).floor with hk
  split_ifs at f with c
  · have g : (k : ℚ) * w.lo ≤ l := (le_div_iff₀ p).1 f
    have k0 : (k : ℚ) ≤ 0 := f.trans (div_nonpos_of_nonpos_of_nonneg c.le p.le)
    have g' : (k : ℝ) * w.lo ≤ l := by exact_mod_cast g
    have k0' : (k : ℝ) ≤ 0 := by exact_mod_cast k0
    exact (mul_le_mul_of_nonpos_left hw.1 k0').trans (g'.trans hl)
  · have g : (k : ℚ) * w.hi ≤ l := (le_div_iff₀ q).1 f
    have k0 : 0 ≤ k := Rat.le_floor_iff.2 (by
      rw [ite_eq_right c]; simpa using div_nonneg (not_lt.1 c) q.le)
    have g' : (k : ℝ) * w.hi ≤ l := by exact_mod_cast g
    have k0' : (0 : ℝ) ≤ k := by exact_mod_cast k0
    exact (mul_le_mul_of_nonneg_left hw.2 k0').trans (g'.trans hl)

/-- The quotient that `Face.overWhole` rounds down for the upper end of an enclosure is more than the true one, less 1. -/
private theorem lt_floor_mul {l : ℚ} {w : Iv} {S W : ℝ} (hl : S ≤ l) (hw : w.Holds W) (p : 0 < w.lo) :
    S < ((l / (if l < 0 then w.hi else w.lo)).floor + 1 : ℝ) * W := by
  have p' : (0 : ℝ) < w.lo := by exact_mod_cast p
  have q' : (0 : ℝ) < w.hi := p'.trans_le (hw.1.trans hw.2)
  have q : 0 < w.hi := by exact_mod_cast q'
  have f : l / (if l < 0 then w.hi else w.lo) < ((l / (if l < 0 then w.hi else w.lo)).floor + 1 : ℤ) := by
    by_contra c
    have := Rat.le_floor_iff.2 (not_lt.1 c)
    omega
  set k := (l / (if l < 0 then w.hi else w.lo)).floor with hk
  split_ifs at f with c
  · have g : l < ((k + 1 : ℤ) : ℚ) * w.hi := (div_lt_iff₀ q).1 f
    have k0 : k < 0 := by
      by_contra n
      have := Rat.le_floor_iff.1 (hk ▸ not_lt.1 n)
      rw [ite_eq_left c] at this
      exact absurd (div_neg_of_neg_of_pos c q) (not_lt.2 (by simpa using this))
    have g' : (l : ℝ) < (k + 1 : ℝ) * w.hi := by exact_mod_cast g
    have k0' : (k + 1 : ℝ) ≤ 0 := by exact_mod_cast Int.add_one_le_iff.2 k0
    exact (hl.trans_lt g').trans_le (mul_le_mul_of_nonpos_left hw.2 k0')
  · have g : l < ((k + 1 : ℤ) : ℚ) * w.lo := (div_lt_iff₀ p).1 f
    have k0 : (0 : ℚ) < ((k + 1 : ℤ) : ℚ) := (div_nonneg (not_lt.1 c) p.le).trans_lt f
    have g' : (l : ℝ) < (k + 1 : ℝ) * w.lo := by exact_mod_cast g
    have k0' : (0 : ℝ) < (k + 1 : ℝ) := by exact_mod_cast k0
    exact (hl.trans_lt g').trans_le (mul_le_mul_of_nonneg_left hw.1 k0'.le)

/-- Where `Face.overWhole` reduces an area by `k` times that of the whole surface, what it gives is at least zero and less
than the whole. -/
theorem Face.overWhole_spec {what : String} {whole sum part : Val} {k : ℤ}
    (h : Face.overWhole what whole sum = .ok (part, k)) :
    part.val = sum.val - k * whole.val ∧ 0 ≤ part.val ∧ part.val < whole.val := by
  unfold Face.overWhole at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  generalize hj : (sum.enclose.lo / (if sum.enclose.lo < 0 then whole.enclose.lo else whole.enclose.hi)).floor = j at h
  generalize hm : (sum.enclose.hi / (if sum.enclose.hi < 0 then whole.enclose.hi else whole.enclose.lo)).floor = m at h
  generalize hv : (if j = m then Iv.ofRat (-1) else (sum - Val.ofSurd (Surd.ofRat m) * whole).enclose) = v at h
  split at h
  · cases h
  next c =>
  split at h
  · cases h
  next z =>
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, not_or, Bool.not_eq_false, not_le, not_lt] at c
  obtain ⟨⟨⟨fw, fs⟩, w0⟩, few⟩ := c
  have fw := Val.fits_iff.1 fw
  have fs := Val.fits_iff.1 fs
  have hs := Val.enclose_spec fs
  have hw := Val.enclose_spec fw
  have least := floor_mul_le hs.1 hw w0
  have most := lt_floor_mul hs.2 hw w0
  rw [hj] at least
  rw [hm] at most
  have pos : 0 < whole.val := lt_of_lt_of_le (by exact_mod_cast w0) hw.1
  have jm : j ≤ m := by
    have : (j : ℝ) < m + 1 := lt_of_mul_lt_mul_right (least.trans_lt most) pos.le
    exact Int.lt_add_one_iff.1 (by exact_mod_cast this)
  obtain ⟨e1, e2⟩ := Prod.mk.inj (Except.ok.inj h)
  rw [← e1, e2, (Val.less_spec fs fw k).2]
  refine ⟨rfl, ?_⟩
  by_cases same : j = m
  · have : k = j := by
      rw [← e2, ← hv, ite_eq_left same]
      exact ite_eq_right (by norm_num [Iv.ofRat])
    subst this
    rw [← same] at most
    constructor <;> linarith
  · have next : m = j + 1 := by omega
    rw [ite_eq_right same] at hv
    have ho := Val.enclose_spec (Val.less_spec fs fw m).1
    rw [(Val.less_spec fs fw m).2, hv] at ho
    have nm : (m : ℝ) = j + 1 := by exact_mod_cast next
    by_cases up : v.lo > 0
    · rw [ite_eq_left up] at e2
      have up' : (0 : ℝ) < v.lo := by exact_mod_cast up
      have := ho.1
      rw [← e2]
      constructor <;> linarith
    · rw [ite_eq_right up] at e2
      have down : v.hi < 0 := by
        by_contra n
        exact z (by simp [Iv.hasZero, not_lt.1 up, not_lt.1 n])
      have down' : (v.hi : ℝ) < 0 := by exact_mod_cast down
      have := ho.2
      rw [← e2]
      rw [nm] at this
      constructor <;> linarith

end LeanKernel
