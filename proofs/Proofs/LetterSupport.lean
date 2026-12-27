import Proofs.LetterPrism
import Proofs.Reported
import Proofs.Points
import Examples.FaceText

/-!
# Material behind a lettering patch

The host check follows the original solid recipe. For a recess it shows that
there is material to cut throughout the rectangle at half depth. For a raised
word it shows that the space at that height is clear. The section theorem
therefore needs only the successful result of the operation.

Authors: Eric Vergo and GPT-6.3 Astra (OpenAI)
-/

namespace LeanKernel.Lettering

/-- A successful mark establishes the material or clearance needed at half depth. -/
def SupportedFace : Prop :=
  ∀ (host : Solid) (patch : Patch) (style : Style) (table : Table)
    (word : String) (result : Solid), mark host patch style table word = .ok result →
    window patch.width patch.height ⊆ available host patch style

/-- The section of the change is precisely the placed outline, including the
holes of each character. The stamps retain the string order and width checks. -/
def MarkSection : Prop :=
  ∀ (host : Solid) (patch : Patch) (style : Style) (table : Table)
    (word : String) (result : Solid), mark host patch style table word = .ok result →
    ∃ ss, Printed patch style table word ss ∧ changed host result patch style = row ss

/-- The rim of the O and the stroke of the I are cut. The centre of the O survives. -/
def CutWord : Prop :=
  ∃ result ss, mark Sample.plate Sample.top Sample.recess Sample.glyphs "OI" = .ok result ∧
    Printed Sample.top Sample.recess Sample.glyphs "OI" ss ∧
    changed Sample.plate result Sample.top Sample.recess = row ss ∧
    (3 / 2, 4) ∈ row ss ∧ (3, 4) ∉ row ss ∧ (13 / 2, 4) ∈ row ss

private theorem throughout_ok {near far : List P3} {x : Space}
    (between : BetweenFaces near far x) (openNear : Bool) (host : Solid) (fit : host.Fit) :
    ∀ b : Bool, throughout near far openNear b host = true →
      if b then x ∈ host.points else x ∉ host.points := by
  induction host with
  | prim sides box =>
    intro b ok
    cases b with
    | true =>
      change sides.all (across near far openNear true) = true at ok
      intro s hs
      exact (across_ok between (fit s hs) (List.all_eq_true.mp ok s hs)).mpr rfl
    | false =>
      change sides.any (across near far openNear false) = true at ok
      obtain ⟨s, hs, no⟩ := List.any_eq_true.mp ok
      intro h
      exact Bool.false_ne_true ((across_ok between (fit s hs) no).mp (h s hs))
  | union a b ia ib =>
    intro goal ok
    cases goal with
    | true =>
      change (throughout near far openNear true a || throughout near far openNear true b) = true at ok
      rcases Bool.or_eq_true_iff.mp ok with left | right
      · exact Or.inl (ia fit.1 true left)
      · exact Or.inr (ib fit.2 true right)
    | false =>
      change (throughout near far openNear false a && throughout near far openNear false b) = true at ok
      obtain ⟨left, right⟩ := Bool.and_eq_true_iff.mp ok
      intro h
      exact Or.elim h (ia fit.1 false left) (ib fit.2 false right)
  | inter a b ia ib =>
    intro goal ok
    cases goal with
    | true =>
      change (throughout near far openNear true a && throughout near far openNear true b) = true at ok
      obtain ⟨left, right⟩ := Bool.and_eq_true_iff.mp ok
      exact And.intro (ia fit.1 true left) (ib fit.2 true right)
    | false =>
      change (throughout near far openNear false a || throughout near far openNear false b) = true at ok
      intro h
      rcases Bool.or_eq_true_iff.mp ok with left | right
      · exact (ia fit.1 false left) h.1
      · exact (ib fit.2 false right) h.2
  | diff a b ia ib =>
    intro goal ok
    cases goal with
    | true =>
      change (throughout near far openNear true a && throughout near far openNear false b) = true at ok
      obtain ⟨left, right⟩ := Bool.and_eq_true_iff.mp ok
      exact And.intro (ia fit.1 true left) (ib fit.2 false right)
    | false =>
      change (throughout near far openNear false a || throughout near far openNear true b) = true at ok
      intro h
      rcases Bool.or_eq_true_iff.mp ok with left | right
      · exact (ia fit.1 false left) h.1
      · exact h.2 (ib fit.2 true right)
  | note _ _ ih => exact ih fit
  | refused why => intro b h; cases h

/-- The accepted host supplies the full rectangle at the observation level. -/
theorem supported_face : SupportedFace := by
  intro host patch style table word result made q hq
  obtain ⟨_, _, _, _, fo, fi, fj, fk, hd, _, cut, ok, cover, _⟩ :=
    mark_ok host patch style table word result made
  have between := sample_between (p := patch) (s := style)
    (fit_frame fo) (fit_frame fi) (fit_frame fj) (fit_frame fk) hd cut hq
  unfold supported at cover
  obtain ⟨back, front⟩ := Bool.and_eq_true_iff.mp cover
  unfold available
  rw [Set.mem_ofPred_eq]
  cases role : style.role with
  | raised =>
    simp only [limit, role] at between
    exact throughout_ok between true host (Solid.fit_of_no ok) false front
  | cut =>
    simp only [limit, role] at between
    exact throughout_ok between false host (Solid.fit_of_no ok) true back

/-- At half depth, the whole change of material is the ordered row of glyphs. -/
theorem mark_section : MarkSection := by
  intro host patch style table word result made
  exact on_face host patch style table word result made
    (supported_face host patch style table word result made)

private def probe (x : ℚ) : P3 :=
  vec (.ofRat x) (.ofRat 4) (.ofRat (-1 / 2))

private theorem probe_eq (x : ℚ) :
    sample Sample.top Sample.recess (x, 4) = (probe x).toSpace := by
  ext i
  fin_cases i <;> norm_num [sample, Sample.top, Sample.recess, Sample.relief, FaceFrame.xy,
    V3.toSpace, vec, level, probe, Surd.val_ofRat, Surd.val_one, Surd.val_nil]

private def seen (s : Solid) : Bool :=
  s.no.isNone && s.flipped.isEmpty && !s.holds (probe (3 / 2)) &&
    s.holds (probe 3) && !s.holds (probe (13 / 2))

private theorem sample_checked :
    (mark Sample.plate Sample.top Sample.recess Sample.glyphs "OI").toOption.any seen = true := by
  decide +kernel

/-- A successful two-letter cut, with the rim, opening and second stroke
observed on the resulting plate. -/
theorem cut_word : CutWord := by
  have observed := sample_checked
  cases made : mark Sample.plate Sample.top Sample.recess Sample.glyphs "OI" with
  | error why => rw [made] at observed; cases observed
  | ok result =>
    rw [made] at observed
    change seen result = true at observed
    have checks : result.no = none ∧ result.flipped = [] ∧
        result.holds (probe (3 / 2)) = false ∧ result.holds (probe 3) = true ∧
        result.holds (probe (13 / 2)) = false := by
      simpa [seen, and_assoc] using observed
    obtain ⟨ok, unflipped, rim, hole, bar⟩ := checks
    obtain ⟨ss, printed, sectionEq⟩ := mark_section _ _ _ _ _ _ made
    refine ⟨result, ss, made, printed, sectionEq, ?_⟩
    have read (x : ℚ) (hx : ((x : ℝ), 4) ∈ window Sample.top.width Sample.top.height) :
        ((x : ℝ), 4) ∈ row ss ↔ result.holds (probe x) = false := by
      have host := supported_face _ _ _ _ _ _ made hx
      change sample Sample.top Sample.recess (x, 4) ∈ Sample.plate.points at host
      have test := Spec.pointTest_holds result (probe x) (Solid.fit_of_no ok)
        ⟨Surd.fit_ofRat _, Surd.fit_ofRat _, Surd.fit_ofRat _⟩ (by simp [unflipped])
      rw [← sectionEq]
      change (sample Sample.top Sample.recess (x, 4) ∈ Sample.plate.points ∧
        sample Sample.top Sample.recess (x, 4) ∉ result.points) ↔ _
      rw [and_iff_right host, probe_eq, ← test]
      simp
    refine ⟨?_, ?_, ?_⟩
    · simpa using (read (3 / 2) (by norm_num [window, Sample.top])).mpr rim
    · have middle := read 3 (by norm_num [window, Sample.top])
      simpa [hole] using middle
    · simpa using (read (13 / 2) (by norm_num [window, Sample.top])).mpr bar

end LeanKernel.Lettering
