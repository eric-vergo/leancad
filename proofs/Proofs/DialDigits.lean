import Examples.DialDigits
import Proofs.DialCell
import Proofs.DialValidity

/-!
# Recognizing raised seven-segment numerals

Each of the seven bars has a point inside it and outside every other bar. Sampling
material at those points recovers the segments of each character. The ten decimal
characters differ by at least one sample. Every horizontal slice gives the same image.

Authors: Eric Vergo and GPT-6.3 Astra
-/

namespace LeanKernel.Dial.DialDigits

/-- All ten reliefs pass the kernel checks, have only planes or walls and stay inside
the window at every height. -/
def ValidDigits : Prop :=
  ∀ k : Fin 10,
    let s := glyph k.val.digitChar
    s.no = none ∧ s.Fit ∧ PlanesWalls s ∧ InCell s ∧
    (∀ p ∈ s.points, p 2 ≤ 1) ∧
    (∀ z : ℝ, 0 ≤ z → z ≤ 1 → sectionAt s z = ink glyph k.val.digitChar)

/-- The visible material itself determines the digit of Lean's notation. -/
def DistinctDigits : Prop :=
  Function.Injective (fun k : Fin 10 => ink glyph k.val.digitChar)

/-- Every individual bar passes both surface checks. -/
private theorem bar_ok : ∀ i : Fin 7,
    (bar i).no = none ∧ (bar i).surfsOf.all wallFace = true := by
  decide +kernel

/-- Combining accepted bars creates no further constraints. -/
private theorem bars_ok (is : List (Fin 7)) :
    (Solid.unions (is.map bar)).no = none ∧ PlanesWalls (Solid.unions (is.map bar)) := by
  induction is with
  | nil => unfold PlanesWalls; decide +kernel
  | cons i is ih =>
    cases is with
    | nil => exact bar_ok i
    | cons j js =>
      let rest := Solid.unions ((j :: js).map bar)
      change ((bar i).no <|> rest.no) = none ∧
        ((bar i).surfsOf ++ rest.surfsOf).all wallFace = true
      have h : rest.surfsOf.all wallFace = true := ih.2
      have h' : rest.no = none := ih.1
      rw [(bar_ok i).1, h', List.all_append, (bar_ok i).2, h]
      exact ⟨rfl, rfl⟩

/-- Every decimal glyph passes the surface checker. -/
theorem ok (k : Fin 10) : (glyph k.val.digitChar).no = none :=
  (bars_ok _).1

/-- The checked coordinates are well formed. -/
theorem fit (k : Fin 10) : (glyph k.val.digitChar).Fit :=
  Solid.fit_of_no (ok k)

/-- The only constraints on the glyphs are of kinds preserved by placement. -/
theorem planesWalls (k : Fin 10) : PlanesWalls (glyph k.val.digitChar) :=
  (bars_ok _).2

/-- The two closed coordinate intervals of one bar. -/
private def covers (i : Fin 7) (x y : ℝ) : Prop :=
  (rect i).left ≤ x ∧ x ≤ (rect i).right ∧ (rect i).bottom ≤ y ∧ y ≤ (rect i).top

/-- Read the constraints of the block as closed intervals of real coordinates. -/
private theorem bar_points (i : Fin 7) (p : Space) :
    p ∈ (bar i).points ↔ covers i (p 0) (p 1) ∧ 0 ≤ p 2 ∧ p 2 ≤ 1 := by
  let r := rect i
  let lo := vec (.ofRat r.left) (.ofRat r.bottom) 0
  let hi := vec (.ofRat r.right) (.ofRat r.top) 1
  have a : Spec.pt lo = ![(r.left : ℝ), (r.bottom : ℝ), 0] := by
    simp [lo, Spec.pt, vec, Surd.val_ofRat, Surd.val_nil]
  have b : Spec.pt hi = ![(r.right : ℝ), (r.top : ℝ), 1] := by
    simp [hi, Spec.pt, vec, Surd.val_ofRat, Surd.val_one]
  change p ∈ (Solid.block lo hi).points ↔ _
  rw [Solid.points_block lo hi (bar_ok i).1, a, b, Set.mem_preimage, Set.mem_Icc]
  constructor
  · rintro ⟨hl, hr⟩
    exact ⟨⟨hl 0, hr 0, hl 1, hr 1⟩, hl 2, hr 2⟩
  · rintro ⟨⟨x, x', y, y'⟩, z, z'⟩
    constructor
    · intro j
      fin_cases j
      exacts [x, y, z]
    · intro j
      fin_cases j
      exacts [x', y', z']

/-- A point of a character is in exactly the vertical slab over the chosen bars. -/
private theorem glyph_points (c : Char) (p : Space) :
    p ∈ (glyph c).points ↔
      ∃ i ∈ segments c, covers i (p 0) (p 1) ∧ 0 ≤ p 2 ∧ p 2 ≤ 1 := by
  simp [glyph, Solid.points_unions, bar_points, and_assoc, and_comm]

/-- The rational endpoints lie inside the window. -/
private theorem bounds : ∀ i : Fin 7, 0 ≤ (rect i).left ∧ (rect i).right ≤ 1 ∧
    -1 ≤ (rect i).bottom ∧ (rect i).top ≤ 1 := by
  decide +kernel

/-- Every material point projects into the cell. -/
theorem inCell (k : Fin 10) : InCell (glyph k.val.digitChar) := by
  intro p hp
  obtain ⟨i, _, ⟨a, b, c, d⟩, _⟩ := (glyph_points _ p).mp hp
  obtain ⟨l, r, bot, top⟩ := bounds i
  exact ⟨⟨le_trans (by exact_mod_cast l) a, le_trans b (by exact_mod_cast r)⟩,
    abs_le.mpr ⟨le_trans (by exact_mod_cast bot) c, le_trans d (by exact_mod_cast top)⟩⟩

/-- No bar rises above the specified relief height. -/
theorem height (k : Fin 10) (p : Space) (h : p ∈ (glyph k.val.digitChar).points) :
    p 2 ≤ 1 := by
  obtain ⟨_, _, _, _, upper⟩ := (glyph_points _ _).mp h
  exact upper

/-- Each slice in the slab is the same union of planar rectangles. -/
private theorem slice (c : Char) (z : ℝ) (lo : 0 ≤ z) (hi : z ≤ 1) (q : ℝ × ℝ) :
    q ∈ sectionAt (glyph c) z ↔ ∃ i ∈ segments c, covers i q.1 q.2 := by
  change spot q.1 q.2 z ∈ (glyph c).points ↔ _
  rw [glyph_points]
  exact ⟨fun ⟨i, h, a, _⟩ => ⟨i, h, a⟩, fun ⟨i, h, a⟩ => ⟨i, h, a, lo, hi⟩⟩

/-- Any section across the relief gives the same image. -/
theorem uniform (k : Fin 10) (z : ℝ) (lo : 0 ≤ z) (hi : z ≤ 1) :
    sectionAt (glyph k.val.digitChar) z = ink glyph k.val.digitChar := by
  ext q
  exact (slice _ z lo hi q).trans (slice _ _ (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num) q).symm

/-- The accepted reliefs meet the size and shape requirements at all ten stops. -/
theorem valid : ValidDigits :=
  fun k => ⟨ok k, fit k, planesWalls k, inCell k, height k, uniform k⟩

/-- The centre of each bar, in exact rational coordinates. -/
private def centre (i : Fin 7) : ℚ × ℚ :=
  (((rect i).left + (rect i).right) / 2, ((rect i).bottom + (rect i).top) / 2)

/-- The centre of a bar lies in its own rectangle and none of the six others. -/
private theorem isolated : ∀ i j : Fin 7,
    ((rect j).left ≤ (centre i).1 ∧ (centre i).1 ≤ (rect j).right ∧
     (rect j).bottom ≤ (centre i).2 ∧ (centre i).2 ≤ (rect j).top) ↔ j = i := by
  decide +kernel

/-- A point at which the material can be probed to test just one segment. -/
noncomputable def sample (i : Fin 7) : ℝ × ℝ := ((centre i).1, (centre i).2)

/-- Inspecting the material at the centre of a bar reads its presence in the character. -/
theorem sample_mem (i : Fin 7) (c : Char) : sample i ∈ ink glyph c ↔ i ∈ segments c := by
  have own (j : Fin 7) : covers j (sample i).1 (sample i).2 ↔ j = i := by
    dsimp only [covers, sample]
    exact_mod_cast isolated i j
  unfold ink
  rw [slice _ _ (by norm_num) (by norm_num)]
  simp [own]

/-- No decimal character has an empty outline. -/
theorem nonempty (k : Fin 10) : (ink glyph k.val.digitChar).Nonempty := by
  have active : ∀ j : Fin 10, ∃ i : Fin 7, i ∈ segments j.val.digitChar := by
    decide +kernel
  obtain ⟨i, hi⟩ := active k
  exact ⟨sample i, (sample_mem i _).mpr hi⟩

/-- The active segments distinguish all pairs of decimal characters. -/
private theorem codes : ∀ k l : Fin 10,
    (∀ i : Fin 7, i ∈ segments k.val.digitChar ↔ i ∈ segments l.val.digitChar) → k = l := by
  decide +kernel

/-- Equal visible sections force the same digit. -/
theorem injective : Function.Injective (fun k : Fin 10 => ink glyph k.val.digitChar) := by
  intro k l h
  change ink glyph k.val.digitChar = ink glyph l.val.digitChar at h
  apply codes
  intro i
  rw [← sample_mem, ← sample_mem, h]

end LeanKernel.Dial.DialDigits
