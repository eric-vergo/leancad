import Examples.DialCut
import Proofs.DialExamples

/-!
# Reading an engraving

The visible mark is where material is absent inside the aperture. The entire cut
has the same shape from just above the floor through the face of the dial.
The results concern the point sets of the constructed recipes.

Authors: Eric Vergo and GPT-6.3 Astra (OpenAI)
-/

namespace LeanKernel.Dial

variable {n : ℕ} {font : Char → Solid}

/-- Read the cut at half its depth, using only the final part and the chosen stop. -/
noncomputable def engravedView (d : Solid) (k : Fin n) : Set (ℝ × ℝ) :=
  {p | aperture p ∧ pose k (spot p.1 p.2 (1 / 4)) ∉ d.points}

/-- The floor and backing remain. The space above the face is clear. At each depth
in the cut, the absent material agrees with the image in both directions. -/
def EngravedRay (d : Solid) (k : Fin n) (image : Set (ℝ × ℝ)) : Prop :=
  ∀ p : ℝ × ℝ, aperture p →
    (∀ z : ℝ, -1 ≤ z → z ≤ 0 → pose k (spot p.1 p.2 z) ∈ d.points) ∧
    (∀ z : ℝ, 1 / 2 < z → pose k (spot p.1 p.2 z) ∉ d.points) ∧
    ∀ z : ℝ, 0 < z → z ≤ 1 / 2 →
      (pose k (spot p.1 p.2 z) ∉ d.points ↔ p ∈ image)

/-- Each such alphabet yields a checked decimal tool and an accepted engraved dial. -/
def DecimalCut : Prop :=
  ∀ {font : Char → Solid}, Alphabet font →
    ∃ d, checked (letters 10 font) = .ok d ∧ (engrave 10 d).no = none ∧
      ∀ k : Fin 10, engravedView (engrave 10 d) k = ink font k.val.digitChar ∧
        EngravedRay (engrave 10 d) k (ink font k.val.digitChar)

/-- The same tool construction and depth test work for the two binary positions. -/
def BinaryCut : Prop :=
  ∀ {font : Char → Solid}, Alphabet font →
    ∃ d, checked (letters 2 font) = .ok d ∧ (engrave 2 d).no = none ∧
      ∀ k : Fin 2, engravedView (engrave 2 d) k = ink font k.val.digitChar ∧
        EngravedRay (engrave 2 d) k (ink font k.val.digitChar)

/-- A rectangular stroke in each of two opposite seats. The test probes the face,
the middle of both cuts, uncut metal, the floor and the clearance above the metal. -/
private def cutExample : Bool :=
  let bar := Solid.block (vec 0 (.ofRat (-1 / 4)) 0) (vec 1 (.ofRat (1 / 4)) 1)
  match checked (fun _ : Fin 2 => bar) with
  | .error _ => false
  | .ok tool =>
    let d := engrave 2 tool
    let has (x y z : Rat) := d.holds (vec (.ofRat x) (.ofRat y) (.ofRat z))
    d.no.isNone && !has (5 / 2) 0 (1 / 2) && !has (5 / 2) 0 (1 / 4) &&
      !has (-5 / 2) 0 (1 / 4) && has (5 / 2) (3 / 4) (1 / 4) &&
      has (5 / 2) 0 0 && !has (5 / 2) (3 / 4) (3 / 4)

#guard cutExample

/-- The cap fills the same circle as the backing disc, from the floor through the face. -/
theorem cap_points (ok : (cap n).no = none) (p : Space) :
    p ∈ (cap n).points ↔ (0 ≤ p 2 ∧ p 2 ≤ 1 / 2) ∧
      p 0 ^ 2 + p 1 ^ 2 ≤ ((n : ℝ) + 2) ^ 2 := by
  have zero : (0 : Surd).Fit := Surd.fit_ofRat 0
  have f : (vec 0 0 0).Fit := ⟨zero, zero, zero⟩
  have t : (vec 0 0 (.ofRat (1 / 2))).Fit := ⟨zero, zero, Surd.fit_ofRat _⟩
  have a : Spec.pt (vec 0 0 0) = ![0, 0, 0] := by
    simp [Spec.pt, vec, Surd.val_nil]
  have b : Spec.pt (vec 0 0 (.ofRat (1 / 2))) = ![0, 0, 1 / 2] := by
    norm_num [Spec.pt, vec, Surd.val_nil, Surd.val_ofRat]
  unfold cap
  rw [Solid.points_eq_preimage_body, Spec.cylinder_holds _ _ _ f t (Surd.fit_ofRat _) ok,
    Set.mem_preimage, Set.mem_ofPred_eq]
  simp only [a, b, Surd.val_ofRat, Nat.cast_add, Nat.cast_ofNat]
  have third : Matrix.vecHead (Matrix.vecTail (Matrix.vecTail p.ofLp)) = p 2 := rfl
  constructor
  · rintro ⟨u, ⟨hu, hu'⟩, plane, radial⟩
    norm_num [Spec.dot, Fin.sum_univ_succ] at plane
    rw [third] at plane
    norm_num [Spec.dist2, Fin.sum_univ_succ] at radial
    refine ⟨⟨by linarith, by linarith⟩, ?_⟩
    nlinarith
  · rintro ⟨⟨hz, hz'⟩, hr⟩
    refine ⟨2 * p 2, ⟨by linarith, by linarith⟩, ?_, ?_⟩
    · norm_num [Spec.dot, Fin.sum_univ_succ]
      rw [third]
      ring
    · norm_num [Spec.dist2, Fin.sum_univ_succ]
      convert hr using 1; ring

/-- Before cutting, all points in each window at a fixed height lie on the same
side of the face and floor of the cap. -/
private theorem cap_at (ok : (cap n).no = none) (k : Fin n)
    (p : ℝ × ℝ) (hp : aperture p) (z : ℝ) :
    pose k (spot p.1 p.2 z) ∈ (cap n).points ↔ 0 ≤ z ∧ z ≤ 1 / 2 := by
  rw [cap_points ok, pose_radius]
  refine and_iff_left_of_imp fun _ => ?_
  change ((n : ℝ) + p.1) ^ 2 + p.2 ^ 2 ≤ ((n : ℝ) + 2) ^ 2
  obtain ⟨⟨hx, hx'⟩, hy⟩ := hp
  obtain ⟨hy, hy'⟩ := abs_le.mp hy
  nlinarith [Nat.cast_nonneg (α := ℝ) n]

/-- An accepted tool with a constant image cuts that image throughout the cap.
The statement is independent of the number of positions. -/
theorem engraved_sight {d : Solid} (back : (disc n).no = none) (top : (cap n).no = none)
    (tool : d.no = none) (reads : Sight n font d) :
    (engrave n d).no = none ∧
      ∀ k : Fin n, engravedView (engrave n d) k = ink font k.val.digitChar ∧
        EngravedRay (engrave n d) k (ink font k.val.digitChar) := by
  constructor
  · change ((disc n).no <|> ((cap n).no <|> d.no)) = none
    rw [back, top, tool]
    rfl
  intro k
  have above (p : ℝ × ℝ) (z : ℝ) (hz : 0 < z) :
      pose k (spot p.1 p.2 z) ∉ (disc n).points := by
    rw [disc_points back]
    exact fun h => hz.not_ge h.1.2
  have section' (p : ℝ × ℝ) (z : ℝ) (hz : 0 < z) (hz' : z ≤ 1 / 2) :
      p ∈ ink font k.val.digitChar ↔
        aperture p ∧ pose k (spot p.1 p.2 z) ∈ d.points := by
    rw [← (reads k).2.1 z hz (by linarith)]
    rfl
  have ray : EngravedRay (engrave n d) k (ink font k.val.digitChar) := by
    intro p hp
    refine ⟨fun z lo hi => Or.inl (supported back k p hp z ⟨lo, hi⟩), ?_, ?_⟩
    · intro z hz hit
      rcases hit with base | cut
      · exact above p z (by linarith) base
      · exact hz.not_ge (((cap_at top k p hp z).mp cut.1).2)
    · intro z hz hz'
      have full := (cap_at top k p hp z).mpr ⟨hz.le, hz'⟩
      rw [section' p z hz hz']
      constructor
      · intro absent
        exact ⟨hp, Classical.byContradiction fun missing => absent (Or.inr ⟨full, missing⟩)⟩
      · rintro ⟨_, present⟩ (floor | other)
        · exact above p z hz floor
        · exact other.2 present
  refine ⟨?_, ray⟩
  ext p
  constructor
  · rintro ⟨hp, absent⟩
    exact ((ray p hp).2.2 (1 / 4) (by norm_num) (by norm_num)).mp absent
  · intro h
    have hp := ((section' p (1 / 4) (by norm_num) (by norm_num)).mp h).1
    exact ⟨hp, ((ray p hp).2.2 (1 / 4) (by norm_num) (by norm_num)).mpr h⟩

/-- All ten characters can be engraved on the same checked dial. -/
theorem engraved_decimal (a : Alphabet font) :
    ∃ d, checked (letters 10 font) = .ok d ∧ (engrave 10 d).no = none ∧
      ∀ k : Fin 10, engravedView (engrave 10 d) k = ink font k.val.digitChar ∧
        EngravedRay (engrave 10 d) k (ink font k.val.digitChar) := by
  obtain ⟨d, made, reads, cert⟩ := (both_dials a).1
  exact ⟨d, made, engraved_sight decimal_ready.1 (by decide +kernel) cert.1 reads⟩

/-- Both binary characters can be engraved on the same checked dial. -/
theorem engraved_binary (a : Alphabet font) :
    ∃ d, checked (letters 2 font) = .ok d ∧ (engrave 2 d).no = none ∧
      ∀ k : Fin 2, engravedView (engrave 2 d) k = ink font k.val.digitChar ∧
        EngravedRay (engrave 2 d) k (ink font k.val.digitChar) := by
  obtain ⟨d, made, reads, cert⟩ := (both_dials a).2
  exact ⟨d, made, engraved_sight binary_ready.1 (by decide +kernel) cert.1 reads⟩

example : DecimalCut := @engraved_decimal
example : BinaryCut := @engraved_binary

end LeanKernel.Dial
