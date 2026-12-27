import Examples.Dial
import Proofs.DialCell
import Proofs.DialTurn

/-!
# Material in a dial window

Look through the rectangular opening at any height above the disc. Moving the opening
to seat `k` on the stationary dial is equivalent to turning the dial back by `k` pitches.
Every point of the selected letter is visible and every other seat misses the opening.

## Main statements

* `LeanKernel.Dial.layout_visible` applies to any number of positions over the reals.
* `LeanKernel.Dial.visible` concerns the actual solid returned by `make`.
* `LeanKernel.Dial.supported` puts the whole opening over the disc.
-/

namespace LeanKernel.Dial

variable {n : ℕ}

/-- The backing disc in real coordinates. -/
def backing (n : ℕ) : Set Space :=
  {x | (-1 ≤ x 2 ∧ x 2 ≤ 0) ∧ x 0 ^ 2 + x 1 ^ 2 ≤ ((n : ℝ) + 2) ^ 2}

/-- A disc and all the reliefs at their exact angles. -/
def layout (g : Fin n → Solid) : Set Space :=
  backing n ∪ {x | ∃ i, x ∈ pose i '' (g i).points}

/-- Look at one horizontal section through the opening, in the reader's frame. -/
def through (material : Set Space) (k : Fin n) (z : ℝ) : Set (ℝ × ℝ) :=
  {p | aperture p ∧ pose k (spot p.1 p.2 z) ∈ material}

/-- Material read through the window in the actual recipe. -/
def window (d : Solid) (k : Fin n) (z : ℝ) : Set (ℝ × ℝ) :=
  through d.points k z

/-- A dial made from local reliefs, read at any height in the relief. -/
def Visible : Prop :=
  ∀ {n : ℕ} (g : Fin n → Solid) (d : Solid),
    (∀ i, (g i).Fit) → (∀ i, InCell (g i)) → make g = .ok d →
    ∀ (k : Fin n) (z : ℝ), 0 < z → z ≤ 1 → window d k z = sectionAt (g k) z

/-- The guard concerns the frame alone and can be checked before making any lettering. -/
def Ready (n : ℕ) : Prop :=
  (disc n).no = none ∧ ∀ i : Fin n, (place i (.prim [] none)).toOption.isSome

/-- Non-vacuity of the construction, independently of the shape of each letter. -/
def Builds : Prop :=
  ∀ {n : ℕ} (g : Fin n → Solid), Ready n → (∀ i, (g i).no = none) →
    ∃ d, make g = .ok d

/-! ## The disc -/

theorem disc_points (ok : (disc n).no = none) : (disc n).points = backing n := by
  have zero : (0 : Surd).Fit := Surd.fit_ofRat 0
  have one : (1 : Surd).Fit := Surd.fit_ofRat 1
  have f : (vec 0 0 (-1)).Fit := ⟨zero, zero, (Surd.neg_fit one).1⟩
  have t : (vec 0 0 0).Fit := ⟨zero, zero, zero⟩
  have a : Spec.pt (vec 0 0 (-1)) = ![0, 0, -1] := by
    simp [Spec.pt, vec, Surd.val_nil, Surd.val_neg, Surd.val_one]
  have b : Spec.pt (vec 0 0 0) = ![0, 0, 0] := by
    simp [Spec.pt, vec, Surd.val_nil]
  unfold disc
  rw [Solid.points_eq_preimage_body, Spec.cylinder_holds _ _ _ f t (Surd.fit_ofRat _) ok]
  ext p
  rw [Set.mem_preimage, Set.mem_ofPred_eq]
  simp only [a, b, Surd.val_ofRat, Nat.cast_add, Nat.cast_ofNat]
  constructor
  · rintro ⟨u, ⟨hu, hu'⟩, plane, radial⟩
    simp [Spec.dot, Fin.sum_univ_succ] at plane
    change p 2 + 1 - u = 0 at plane
    simp [Spec.dist2, Fin.sum_univ_succ] at radial
    change (-1 ≤ p 2 ∧ p 2 ≤ 0) ∧ p 0 ^ 2 + p 1 ^ 2 ≤ ((n : ℝ) + 2) ^ 2
    refine ⟨⟨by linarith, by linarith⟩, ?_⟩
    nlinarith
  · rintro ⟨⟨hz, hz'⟩, hr⟩
    refine ⟨p 2 + 1, ⟨by linarith, by linarith⟩, ?_, ?_⟩
    · simp [Spec.dot, Fin.sum_univ_succ]
      exact sub_self (p 2)
    · simp [Spec.dist2, Fin.sum_univ_succ]
      linarith

/-- The disc backs the entire aperture at every depth from its underside to its face. -/
theorem supported (ok : (disc n).no = none) (k : Fin n) (p : ℝ × ℝ)
    (h : aperture p) (z : ℝ) (hz : -1 ≤ z ∧ z ≤ 0) :
    pose k (spot p.1 p.2 z) ∈ (disc n).points := by
  rw [disc_points ok, backing, Set.mem_ofPred_eq, pose_z, pose_radius]
  change (-1 ≤ z ∧ z ≤ 0) ∧
    ((n : ℝ) + p.1) ^ 2 + p.2 ^ 2 ≤ ((n : ℝ) + 2) ^ 2
  obtain ⟨⟨hx, hx'⟩, hy⟩ := h
  obtain ⟨hy, hy'⟩ := abs_le.mp hy
  refine ⟨hz, ?_⟩
  nlinarith [Nat.cast_nonneg (α := ℝ) n]

/-! ## The placed union -/

private theorem lay_points (g : Fin n → Solid) (fit : ∀ i, (g i).Fit)
    (is : List (Fin n)) (d : Solid) (made : lay g is = .ok d) (x : Space) :
    x ∈ d.points ↔ x ∈ (disc n).points ∨ ∃ i ∈ is, x ∈ pose i '' (g i).points := by
  induction is generalizing d with
  | nil =>
    change Except.ok _ = Except.ok _ at made
    cases made
    simp
  | cons i is ih =>
    cases hi : place i (g i) with
    | error err => simp [lay, hi, bind, Except.bind] at made
    | ok s =>
      cases hrest : lay g is with
      | error err => simp [lay, hi, hrest, bind, Except.bind] at made
      | ok rest =>
        simp only [lay, hi, hrest, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at made
        subst d
        change x ∈ s.points ∪ rest.points ↔ _
        rw [Set.mem_union, place_points (fit i) hi, ih rest hrest]
        simp only [List.mem_cons, or_and_right, exists_or, exists_eq_left]
        tauto

theorem make_points (g : Fin n → Solid) (d : Solid) (fit : ∀ i, (g i).Fit)
    (made : make g = .ok d) : d.points = layout g := by
  unfold make at made
  cases h : (disc n).no with
  | some err => simp [h] at made
  | none =>
    rw [h] at made
    ext x
    rw [lay_points g fit (List.finRange n) d made x, disc_points h]
    simp [layout]

/-- Even real turns unavailable to the kernel have separated cells. -/
theorem layout_visible (g : Fin n → Solid) (inside : ∀ i, InCell (g i))
    (k : Fin n) (z : ℝ) (hz : 0 < z) : through (layout g) k z = sectionAt (g k) z := by
  ext p
  let q := spot p.1 p.2 z
  constructor
  · rintro ⟨ha, base | ⟨i, r, hr, e⟩⟩
    · have below : pose k q 2 ≤ 0 := base.1.2
      rw [pose_z] at below
      exact (hz.not_ge below).elim
    · have hc := inside i r hr
      have same : i = k := separated (p := r) (q := q) ⟨hc.1.1, hc.2⟩ ⟨ha.1.1, ha.2⟩ e
      subst i
      have eq : r = q := pose_injective k e
      rw [eq] at hr
      exact hr
  · intro h
    exact ⟨inside k q h, Or.inr ⟨k, q, h, rfl⟩⟩

theorem visible : Visible := by
  intro n g d fit inside made k z hz _
  unfold window
  rw [make_points g d fit made]
  exact layout_visible g inside k z hz


theorem builds : Builds := by
  intro n g ready ok
  unfold make
  rw [ready.1]
  suffices ∀ is : List (Fin n), ∃ d, lay g is = .ok d from this (List.finRange n)
  intro is
  induction is with
  | nil => exact ⟨_, rfl⟩
  | cons i is ih =>
    obtain ⟨s, hs⟩ := place_success (ok i) (ready.2 i)
    obtain ⟨d, hd⟩ := ih
    exact ⟨s ∪ d, by rw [lay, hs, hd]; rfl⟩

theorem decimal_ready : Ready 10 := ⟨by decide +kernel, decimal_frames⟩

theorem binary_ready : Ready 2 := ⟨by decide +kernel, binary_frames⟩

/-- Precisely the checks made by the validating version of the constructor. -/
theorem checked_iff (g : Fin n → Solid) (d : Solid) :
    checked g = .ok d ↔ (∀ k, (g k).no = none) ∧ make g = .ok d ∧ d.no = none := by
  have no : (List.finRange n).findSome? (fun i => (g i).no) = none ↔
      ∀ k, (g k).no = none := by simp [List.findSome?_eq_none_iff]
  unfold checked
  constructor
  · intro h
    cases hn : (List.finRange n).findSome? (fun i => (g i).no) with
    | some e => simp [hn] at h
    | none =>
      refine ⟨no.mp hn, ?_⟩
      cases hm : make g with
      | error e => simp [hn, hm] at h
      | ok s =>
        cases hs : s.no with
        | some e => simp [hn, hm, hs] at h
        | none =>
          have eq : s = d := by simpa only [hn, hm, hs, Except.ok.injEq] using h
          subst s
          exact ⟨rfl, hs⟩
  · rintro ⟨ok, made, accepted⟩
    rw [no.mpr ok, made]
    simp only [accepted]

/-- The readout is backed at half the disc thickness. Above the relief there is
no material on the view ray. At each positive relief height the test is precisely
membership in the unplaced letter at that height. -/
theorem ray (g : Fin n → Solid) (d : Solid) (made : checked g = .ok d)
    (inside : ∀ i, InCell (g i)) (height : ∀ i, ∀ x ∈ (g i).points, x 2 ≤ 1)
    (k : Fin n) (p : ℝ × ℝ) (h : aperture p) :
    pose k (spot p.1 p.2 (-1 / 2)) ∈ d.points ∧
      (∀ z : ℝ, 1 < z → pose k (spot p.1 p.2 z) ∉ d.points) ∧
      (∀ z : ℝ, 0 < z → z ≤ 1 →
        (pose k (spot p.1 p.2 z) ∈ d.points ↔ spot p.1 p.2 z ∈ (g k).points)) := by
  obtain ⟨ok, built, -⟩ := (checked_iff g d).mp made
  have valid : (disc n).no = none := by
    unfold make at built
    cases hd : (disc n).no with
    | none => rfl
    | some e => simp [hd] at built
  rw [make_points g d (fun i => Solid.fit_of_no (ok i)) built]
  have read (z : ℝ) (hz : 0 < z) :
      pose k (spot p.1 p.2 z) ∈ layout g ↔ spot p.1 p.2 z ∈ (g k).points := by
    have e := Set.ext_iff.mp (layout_visible g inside k z hz) p
    exact ⟨fun hp => e.mp ⟨h, hp⟩, fun hp => (e.mpr hp).2⟩
  refine ⟨Or.inl ?_, ?_, fun z hz _ => read z hz⟩
  · rw [← disc_points valid]
    exact supported valid k p h _ (by norm_num)
  · intro z hz hit
    exact hz.not_ge (height k _ ((read z (by linarith)).mp hit))

end LeanKernel.Dial
