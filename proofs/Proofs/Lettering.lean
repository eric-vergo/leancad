import LeanKernel.Lettering
import Proofs.LetterShapes
import Proofs.Similar
import Proofs.WellFormed
import Proofs.Stroke

/-!
# Reading raised and cut text at half depth

The observation uses only the face coordinates, the depth and the two solids.
The predicted shapes come from the contour regions of the characters, in
string order. Each component loses its own holes before the union is taken.

## Main statements

* `half_depth` gives the exact change at half depth for any successful mark.
* `on_face` gives the whole outline when the face has material to cut or room
  for the relief at the observed depth.

Authors: Eric Vergo and GPT-6.3 Astra (OpenAI)
-/

namespace LeanKernel.Lettering

/-- The planar region of one character, with its holes and islands. -/
def ink (s : Stamp) : Set (ℝ × ℝ) := {q | ∃ o ∈ s.parts, q ∈ shape o}

/-- The placed regions of the characters. -/
def row (ss : List Stamp) : Set (ℝ × ℝ) := {q | ∃ s ∈ ss, q ∈ ink s}

/-- The observation height is negative inside the part and positive above it. -/
def level (style : Style) : ℚ :=
  match style.role with
  | .cut => -style.depth / 2
  | .raised => style.depth / 2

/-- The coordinates of the point being read at half depth in the given frame. -/
noncomputable def sample (patch : Patch) (style : Style) (q : ℝ × ℝ) : Space :=
  let f := patch.frame
  f.o.toSpace + q.1 • f.i.toSpace + q.2 • f.j.toSpace + (level style : ℝ) • f.k.toSpace

/-- The points at the chosen level where the host has material to remove
or room to add material. -/
def available (host : Solid) (patch : Patch) (style : Style) : Set (ℝ × ℝ) :=
  {q | match style.role with
    | .cut => sample patch style q ∈ host.points
    | .raised => sample patch style q ∉ host.points}

/-- The actual points removed or added, in the coordinates of the face. -/
def changed (host result : Solid) (patch : Patch) (style : Style) : Set (ℝ × ℝ) :=
  {q | match style.role with
    | .cut => sample patch style q ∈ host.points \ result.points
    | .raised => sample patch style q ∈ result.points \ host.points}

/-- The stamps record the characters and their positions. Each uses the
checked contours from the table and obeys the physical width bound. -/
def Printed (patch : Patch) (style : Style) (table : Table) (word : String)
    (ss : List Stamp) : Prop :=
  layout patch style table word = .ok ss ∧
  Ordered patch style table style.x word.toList ss ∧ ss.map Stamp.char = word.toList ∧
  (∀ s ∈ ss, Spacing s.loops style.least ∧ Solid.outlines (convert s.loops) = .ok s.parts) ∧
  row ss ⊆ window patch.width patch.height

/-- What changes at half depth, even without any assumption about the host. -/
def HalfDepth : Prop :=
  ∀ (host : Solid) (patch : Patch) (style : Style) (table : Table)
    (word : String) (result : Solid), mark host patch style table word = .ok result →
    ∃ ss, Printed patch style table word ss ∧
      changed host result patch style = row ss ∩ available host patch style

/-- Every character appears in the section on a patch with material to
remove or room to add material throughout the rectangle at the chosen level. -/
def OnFace : Prop :=
  ∀ (host : Solid) (patch : Patch) (style : Style) (table : Table)
    (word : String) (result : Solid), mark host patch style table word = .ok result →
    window patch.width patch.height ⊆ available host patch style →
    ∃ ss, Printed patch style table word ss ∧ changed host result patch style = row ss

/-- Extract the physical coordinate bounds independently of the number of
preceding characters or their advances. -/
private theorem bounds {patch : Patch} {style : Style} {table : Table} {x : ℚ}
    {cs : List Char} {ss : List Stamp} (order : Ordered patch style table x cs ss) :
    ∀ s ∈ ss, ∀ p ∈ s.loops.flatten,
      (0 ≤ p.1 ∧ p.1 ≤ patch.width) ∧ 0 ≤ p.2 ∧ p.2 ≤ patch.height := by
  induction cs generalizing ss x with
  | nil =>
    cases ss with
    | nil => simp
    | cons => exact False.elim order
  | cons c cs ih =>
    cases ss with
    | nil => exact False.elim order
    | cons s ss =>
      obtain ⟨_, _, _, _, _, _, _, check, _, tail⟩ := order
      intro r hr p hp
      rcases List.mem_cons.mp hr with rfl | later
      · obtain ⟨a, b, c, d, _⟩ := check p hp
        exact ⟨⟨a, b⟩, c, d⟩
      · exact ih tail r later p hp

private theorem vertices {patch : Patch} {style : Style} {table : Table}
    {word : String} {ss : List Stamp} (order : Ordered patch style table style.x word.toList ss)
    (s : Stamp) (hs : s ∈ ss) :
    ∀ l ∈ convert s.loops, ∀ p ∈ l, Vertex patch.width patch.height p := by
  intro l hl p hp
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hl
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  have bound := bounds order s hs q (List.mem_flatten.mpr ⟨r, hr, hq⟩)
  refine ⟨⟨Surd.fit_ofRat _, Surd.fit_ofRat _⟩, ?_⟩
  simp only [window, Set.mem_ofPred_eq, Surd.val_ofRat]
  exact_mod_cast bound

private theorem level_range {style : Style} (hd : 0 < style.depth) :
    bottom style ≤ level style ∧ level style ≤ style.depth := by
  cases role : style.role <;> simp only [bottom, level, role] <;> constructor <;> linarith

/-- The section of the one tool is the union of the planar regions in the
ordered stamps. This describes the entire plane, even outside the rectangle. -/
private theorem tool_section {patch : Patch} {style : Style} {table : Table}
    {word : String} {ss : List Stamp} (hd : 0 < style.depth)
    (lay : layout patch style table word = .ok ss) (ok : (tool style ss).no = none) :
    Printed patch style table word ss ∧ (tool style ss).Fit ∧
      ∀ q : ℝ × ℝ, spot q.1 q.2 (level style) ∈ (tool style ss).points ↔ q ∈ row ss := by
  obtain ⟨order, chars, checks⟩ := layout_ok patch style table word ss lay
  let lo := Surd.ofRat (bottom style)
  let hi := Surd.ofRat style.depth
  unfold tool at ok
  have no := Solid.no_unions ok
  have each (s : Stamp) (hs : s ∈ ss) (o : Solid.Perforated) (ho : o ∈ s.parts) :=
    component_section (Surd.fit_ofRat (bottom style)) (Surd.fit_ofRat style.depth)
      (vertices order s hs) (checks s hs).2 ho
      (no _ (List.mem_flatMap.mpr ⟨s, hs, List.mem_map.mpr ⟨o, ho, rfl⟩⟩))
  refine ⟨⟨lay, order, chars, ?_, ?_⟩, ?_, ?_⟩
  · exact fun s hs => ⟨width_checked _ _ (checks s hs).1, (checks s hs).2⟩
  · rintro q ⟨s, hs, o, ho, hit⟩
    exact (each s hs o ho).2.1 hit
  · exact Solid.fit_of_no ok
  · have height : lo.val ≤ (level style : ℝ) ∧ (level style : ℝ) ≤ hi.val := by
      simp only [lo, hi, Surd.val_ofRat]
      exact_mod_cast level_range hd
    intro q
    rw [tool, Solid.points_unions]
    constructor
    · intro hit
      obtain ⟨a, ha, inside⟩ := Set.mem_iUnion₂.mp hit
      obtain ⟨s, hs, mem⟩ := List.mem_flatMap.mp ha
      obtain ⟨o, ho, rfl⟩ := List.mem_map.mp mem
      exact ⟨s, hs, o, ho, (((each s hs o ho).2.2 _).mp inside).1⟩
    · rintro ⟨s, hs, o, ho, inside⟩
      exact Set.mem_iUnion₂.mpr ⟨o.extrude lo hi,
        List.mem_flatMap.mpr ⟨s, hs, List.mem_map.mpr ⟨o, ho, rfl⟩⟩,
        ((each s hs o ho).2.2 _).mpr ⟨inside, height⟩⟩

/-- The frame coordinates passed the kernel's well-formedness checks. -/
theorem fit_frame {v : P3} (ok : v.fits = true) : v.Fit := by
  simp only [V3.fits, Bool.and_eq_true, Surd.fits_iff] at ok
  exact ⟨ok.1.1, ok.1.2, ok.2⟩

/-- Half-depth change in the actual placed part. The point-set interpretation
records exactly which edges belong to holes. -/
theorem half_depth : HalfDepth := by
  intro host patch style table word result made
  obtain ⟨ss, placed, lay, _, fo, fi, fj, fk, hd, _, _, _, _, ok, moved, _, final⟩ :=
    mark_ok host patch style table word result made
  obtain ⟨print, fit, section_eq⟩ := tool_section hd lay ok
  obtain ⟨U, hr, frame, points⟩ := exists_scaling_of_placed fit (fit_frame fo)
    (fit_frame fi) (fit_frame fj) (fit_frame fk) moved
  refine ⟨ss, print, ?_⟩
  ext q
  have image : sample patch style q ∈ placed.points ↔ q ∈ row ss := by
    let x := spot q.1 q.2 (level style)
    have pos : scaling U hr patch.frame.o.toSpace x = sample patch style q := frame x
    rw [← pos, points, (scaling U hr patch.frame.o.toSpace).injective.mem_set_image]
    exact section_eq q
  rw [final]
  cases role : style.role <;>
    simp only [changed, available, finish, role, Set.mem_ofPred_eq, Set.mem_inter_iff]
  · change (sample patch style q ∈ host.points ∨ sample patch style q ∈ placed.points) ∧
      sample patch style q ∉ host.points ↔ _
    exact ⟨fun ⟨mem, free⟩ => ⟨image.mp (mem.resolve_left free), free⟩,
      fun ⟨hit, free⟩ => ⟨Or.inr (image.mpr hit), free⟩⟩
  · change sample patch style q ∈ host.points ∧
      ¬ (sample patch style q ∈ host.points ∧ sample patch style q ∉ placed.points) ↔ _
    exact ⟨fun ⟨mem, gone⟩ =>
      ⟨image.mp (Classical.byContradiction fun miss => gone ⟨mem, miss⟩), mem⟩,
      fun ⟨hit, mem⟩ => ⟨mem, fun kept => kept.2 (image.mpr hit)⟩⟩

/-- When material is present for a cut, or absent for a relief, the change
at half depth is the complete string of characters in the face plane. -/
theorem on_face : OnFace := by
  intro host patch style table word result made face
  obtain ⟨ss, printed, eq⟩ := half_depth host patch style table word result made
  exact ⟨ss, printed, eq.trans (Set.inter_eq_left.mpr (printed.2.2.2.2.trans face))⟩

end LeanKernel.Lettering
