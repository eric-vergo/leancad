import LeanKernel.Stroke
import LeanKernel.Planes

/-!
# Raised and cut text on a plane

Supply a table of polygonal outlines in units of the text height. Each character
has an advance, including a space. Place the row in a rectangular patch of a
flat face. The first axis reads along the row, the second points up and the
third points out of the material. Dimensions other than those in the table
are in the part's units.

Authors: Eric Vergo and GPT-6.3 Astra (OpenAI)
-/

namespace LeanKernel.Lettering

/-- Each contour closes back to its first vertex. Winding determines holes. -/
structure Glyph where
  advance : Rat
  contours : List (List (Rat × Rat))

/-- A missing entry differs from an explicit space with an empty outline. -/
abbrev Table := Char → Option Glyph

/-- The origin is the lower left corner. The back extends along the inward normal. -/
structure Patch where
  frame : FaceFrame
  width : Rat
  height : Rat
  back : Rat

/-- Add material in front of the face or remove it behind the face. -/
inductive Role where
  | raised
  | cut
deriving DecidableEq, Repr

/-- Text height, relief or recess depth, minimum feature width, lower left
corner of the first cell and additional spacing between cells. -/
structure Style where
  size : Rat
  depth : Rat
  least : Rat
  x : Rat
  y : Rat
  gap : Rat
  role : Role

/-- One character in a laid out string. Its vertices are in physical face coordinates. -/
structure Stamp where
  char : Char
  x : Rat
  loops : List (List (Rat × Rat))
  parts : List Solid.Perforated

/-- Place a character at horizontal position `x` in the frame of the face. -/
def draw (style : Style) (x : Rat) (g : Glyph) : List (List (Rat × Rat)) :=
  g.contours.map fun l => l.map fun p => (x + style.size * p.1, style.y + style.size * p.2)

/-- The kernel represents the same positions by exact surds. -/
def convert (loops : List (List (Rat × Rat))) : List (List Solid.P2) :=
  loops.map fun l => l.map fun p => (.ofRat p.1, .ofRat p.2)

/-- Horizontal position just beyond the cell. -/
def right (style : Style) (x : Rat) (g : Glyph) : Rat := x + style.size * g.advance

/-- The cell lies in the patch. Its contours lie in the cell and leave
enough space for the adjacent letters, counting the additional spacing. -/
def fitsCell (patch : Patch) (style : Style) (x : Rat) (g : Glyph) (p : Rat × Rat) : Prop :=
  0 ≤ p.1 ∧ p.1 ≤ patch.width ∧ 0 ≤ p.2 ∧ p.2 ≤ patch.height ∧
  x ≤ p.1 ∧ p.1 ≤ right style x g ∧ style.y ≤ p.2 ∧ p.2 ≤ style.y + style.size ∧
  style.least ≤ style.gap + 2 * (p.1 - x) ∧
  style.least ≤ style.gap + 2 * (right style x g - p.1)

instance (patch : Patch) (style : Style) (x : Rat) (g : Glyph) (p : Rat × Rat) :
    Decidable (fitsCell patch style x g p) := by unfold fitsCell; infer_instance

/-- Resolve, check and group the contours of each character in string order. -/
def arrange (patch : Patch) (style : Style) (table : Table) :
    Rat → List Char → Res (List Stamp)
  | _, [] => .ok []
  | x, c :: cs =>
    match table c with
    | none => refuse .invalid s!"no outline for character {repr c}"
    | some g =>
      if ¬ 0 < g.advance then refuse .invalid s!"nonpositive advance for {repr c}"
      else if patch.width < right style x g then
        refuse .invalid s!"character {repr c} extends beyond the face patch"
      else
        let loops := draw style x g
        if ¬ loops.flatten.all (fun p => decide (fitsCell patch style x g p)) then
          refuse .invalid s!"character {repr c} leaves its cell or lacks space beside it"
        else if ¬ wide loops style.least then
          refuse .invalid s!"character {repr c} has a stroke, edge or gap below {style.least}"
        else match Solid.outlines (convert loops) with
        | .error why => .error (why.asked "lettering" s!"character {repr c}")
        | .ok parts =>
          if c ≠ ' ' ∧ parts.isEmpty then refuse .invalid s!"empty outline for {repr c}"
          else match arrange patch style table (right style x g + style.gap) cs with
          | .error why => .error why
          | .ok rest => .ok (⟨c, x, loops, parts⟩ :: rest)

/-- Lay out a nonempty row with at least one visible character. -/
def layout (patch : Patch) (style : Style) (table : Table) (word : String) :
    Res (List Stamp) :=
  if ¬ (0 < patch.width ∧ 0 < patch.height ∧ 0 < patch.back) then
    refuse .invalid "the face patch needs positive width, height and backing thickness"
  else if ¬ (0 < style.size ∧ 0 < style.depth ∧ 0 < style.least ∧ 0 ≤ style.gap) then
    refuse .invalid "text needs positive size, depth and minimum width, and nonnegative spacing"
  else if style.role = .cut ∧ patch.back ≤ style.depth then
    refuse .invalid "the cut would reach the back of the face patch"
  else if ¬ (0 ≤ style.x ∧ 0 ≤ style.y ∧ style.y + style.size ≤ patch.height) then
    refuse .invalid "text outside the face patch"
  else if word.toList.all (· == ' ') then refuse .invalid "text without a visible character"
  else arrange patch style table style.x word.toList

/-- The cutter starts behind the face and reaches clear through it. -/
def bottom (style : Style) : Rat :=
  match style.role with
  | .raised => 0
  | .cut => -style.depth

/-- Extrude the outer contours with their own holes, then unite all characters. -/
def tool (style : Style) (stamps : List Stamp) : Solid :=
  Solid.unions (stamps.flatMap fun s =>
    s.parts.map fun o => o.extrude (.ofRat (bottom style)) (.ofRat style.depth))

/-- Combine the one placed tool with the original part. -/
def finish (role : Role) (host placed : Solid) : Solid :=
  match role with
  | .raised => host ∪ placed
  | .cut => host \ placed

/-- The four corners at distance `z` along the outward normal. -/
def corners (p : Patch) (z : Rat) : List P3 :=
  let f := p.frame
  let a := f.o + f.k.smul (.ofRat z)
  let u := f.i.smul (.ofRat p.width)
  let v := f.j.smul (.ofRat p.height)
  [a, a + u, a + v, a + u + v]

/-- A plane is affine on the prism. To prove exclusion in front of the face,
equality is allowed on the face itself but never on the far rectangle. -/
def across (near far : List P3) (openNear inside : Bool) (side : Surf × Bool) : Bool :=
  let (s, flip) := side
  match s with
  | .plane .. =>
    let sign := fun p => if flip then -(s.side p) else s.side p
    if inside then (near ++ far).all fun p => if flip then sign p < 0 else sign p ≤ 0
    else (near.all fun p => if openNear then sign p ≥ 0 else sign p > 0) &&
      far.all fun p => sign p > 0
  | _ =>
    match Solid.joinBoxes ((near ++ far).map Box.point) with
    | none => false
    | some b => s.sideIv b.ivs == some (inside != flip)

/-- Each branch gives a sufficient condition over the entire prism. In particular
the complement of a closed primitive requires strict exclusion. -/
def throughout (near far : List P3) (openNear : Bool) : Bool → Solid → Bool
  | inside, .prim sides _ =>
    if inside then sides.all (across near far openNear true)
    else sides.any (across near far openNear false)
  | inside, .union a b =>
    if inside then throughout near far openNear true a || throughout near far openNear true b
    else throughout near far openNear false a && throughout near far openNear false b
  | inside, .inter a b =>
    if inside then throughout near far openNear true a && throughout near far openNear true b
    else throughout near far openNear false a || throughout near far openNear false b
  | inside, .diff a b =>
    if inside then throughout near far openNear true a && throughout near far openNear false b
    else throughout near far openNear false a || throughout near far openNear true b
  | inside, .note _ s => throughout near far openNear inside s
  | _, .refused _ => false

/-- Check for material throughout the backing and clearance in front.
An undecided result refuses even a valid patch, for instance one spanning a
seam between two blocks when neither block covers the whole patch. -/
def supported (host : Solid) (patch : Patch) (depth : Rat) : Bool :=
  let face := corners patch 0
  throughout face (corners patch (-patch.back)) false true host &&
    throughout face (corners patch depth) true false host

/-- Check the row and its support. Return the placed solid and the face
outlines used to make it, so a preview can reuse the layout. -/
def make (host : Solid) (patch : Patch) (style : Style) (table : Table) (word : String) :
    Res (List Stamp × Solid) :=
  let f := patch.frame
  match layout patch style table word with
  | .error why => .error why
  | .ok stamps =>
    if ¬ (f.o.fits && f.i.fits && f.j.fits && f.k.fits) then
      refuse .invalid "a face frame with ill-formed coordinates"
    else match f.check with
    | .error why => .error why
    | .ok () =>
      match host.no with
      | some why => .error why
      | none =>
        if ¬ supported host patch style.depth then
          refuse .undecided "the host is not shown to fill the face patch with clearance in front"
        else
          let localTool := tool style stamps
          match localTool.no with
          | some why => .error why
          | none =>
            match localTool.placed f.o f.i f.j f.k with
            | .error why => .error why
            | .ok placed =>
              match placed.no with
              | some why => .error why
              | none => .ok (stamps, finish style.role host placed)

/-- Raise or cut a string in the rectangular patch of a planar face. -/
def mark (host : Solid) (patch : Patch) (style : Style) (table : Table) (word : String) :
    Res Solid :=
  match make host patch style table word with
  | .error why => .error why
  | .ok (_, result) => .ok result

/-- Positions, table lookups, physical vertices and the advance to the next cell. -/
def Ordered (patch : Patch) (style : Style) (table : Table) :
    Rat → List Char → List Stamp → Prop
  | _, [], [] => True
  | x, c :: cs, s :: ss =>
    ∃ g, table c = some g ∧ 0 < g.advance ∧ right style x g ≤ patch.width ∧
      s.char = c ∧ s.x = x ∧ s.loops = draw style x g ∧
      (∀ p ∈ s.loops.flatten, fitsCell patch style x g p) ∧
      (c ≠ ' ' → s.parts.isEmpty = false) ∧
      Ordered patch style table (right style x g + style.gap) cs ss
  | _, _, _ => False

/-- A patch accepted for lettering has positive dimensions. -/
def LayoutSize : Prop :=
  ∀ (patch : Patch) (style : Style) (table : Table) (word : String) (stamps : List Stamp),
    layout patch style table word = .ok stamps →
      0 < patch.width ∧ 0 < patch.height ∧ 0 < patch.back

/-- Successful layout preserves text order and the checked outline of every glyph. -/
def LayoutOK : Prop :=
  ∀ (patch : Patch) (style : Style) (table : Table) (word : String) (stamps : List Stamp),
    layout patch style table word = .ok stamps →
    Ordered patch style table style.x word.toList stamps ∧
      stamps.map Stamp.char = word.toList ∧
      ∀ s ∈ stamps, wide s.loops style.least = true ∧ Solid.outlines (convert s.loops) = .ok s.parts

/-- Frame, support, tool and placement checks for the result of a successful mark. -/
def MarkOK : Prop :=
  ∀ (host : Solid) (patch : Patch) (style : Style) (table : Table)
      (word : String) (result : Solid), mark host patch style table word = .ok result →
    let f := patch.frame
    ∃ stamps placed,
      layout patch style table word = .ok stamps ∧ f.check = .ok () ∧
      f.o.fits = true ∧ f.i.fits = true ∧ f.j.fits = true ∧ f.k.fits = true ∧
      0 < style.depth ∧ 0 < style.least ∧ (style.role = .cut → style.depth < patch.back) ∧
      host.no = none ∧
      supported host patch style.depth = true ∧ (tool style stamps).no = none ∧
      (tool style stamps).placed f.o f.i f.j f.k = .ok placed ∧ placed.no = none ∧
      result = finish style.role host placed

/-- The patch has room behind its face. -/
theorem layout_size : LayoutSize := by
  intro patch style table word stamps h
  unfold layout at h
  split at h
  · cases h
  rename_i pos
  exact Decidable.byContradiction pos

private theorem layout_checks {patch : Patch} {style : Style} {table : Table} {word : String}
    {stamps : List Stamp} (h : layout patch style table word = .ok stamps) :
    0 < style.depth ∧ 0 < style.least ∧ (style.role = .cut → style.depth < patch.back) ∧
    arrange patch style table style.x word.toList = .ok stamps := by
  unfold layout at h
  split at h
  · cases h
  split at h
  · cases h
  rename_i sizes
  split at h
  · cases h
  rename_i depth
  split at h
  · cases h
  split at h
  · cases h
  obtain ⟨_, hd, hw, _⟩ := Decidable.byContradiction sizes
  exact ⟨hd, hw, fun cut => Rat.not_le.mp fun le => depth ⟨cut, le⟩, h⟩

private theorem arrange_ok (patch : Patch) (style : Style) (table : Table)
    (x : Rat) (cs : List Char) (stamps : List Stamp)
    (h : arrange patch style table x cs = .ok stamps) :
    Ordered patch style table x cs stamps ∧ stamps.map Stamp.char = cs ∧
      ∀ s ∈ stamps, wide s.loops style.least = true ∧ Solid.outlines (convert s.loops) = .ok s.parts := by
  induction cs generalizing x stamps with
  | nil =>
    rw [arrange] at h
    cases h
    exact ⟨trivial, rfl, fun _ hm => nomatch hm⟩
  | cons c cs ih =>
    simp only [arrange] at h
    split at h
    · cases h
    rename_i g lookup
    split at h
    · cases h
    rename_i adv
    split at h
    · cases h
    rename_i endCell
    split at h
    · cases h
    rename_i bounds
    split at h
    · cases h
    rename_i width
    split at h
    · cases h
    rename_i parts grouped
    split at h
    · cases h
    rename_i visible
    split at h
    · cases h
    rename_i rest next
    cases h
    obtain ⟨order, chars, valid⟩ := ih _ rest next
    refine ⟨?_, congrArg (List.cons c) chars, ?_⟩
    · rw [Ordered]
      refine ⟨g, lookup, Decidable.byContradiction adv, Rat.not_lt.mp endCell,
        rfl, rfl, rfl, ?_, ?_, order⟩
      · intro p hp
        exact of_decide_eq_true (List.all_eq_true.mp (Decidable.byContradiction bounds) p hp)
      · intro ne
        exact Bool.eq_false_iff.mpr fun empty => visible ⟨ne, empty⟩
    · intro s mem
      rcases List.mem_cons.mp mem with rfl | later
      · exact ⟨Decidable.byContradiction width, grouped⟩
      · exact valid _ later

/-- The accepted stamps preserve every character and its checked contours. -/
theorem layout_ok : LayoutOK := by
  intro patch style table word stamps h
  exact arrange_ok patch style table style.x word.toList stamps (layout_checks h).2.2.2

/-- Recover the actual layout, checked frame and tool from the final solid. -/
theorem mark_ok : MarkOK := by
  intro host patch style table word result h
  cases hm : make host patch style table word with
  | error why => rw [mark, hm] at h; cases h
  | ok pair =>
    obtain ⟨stamps, s⟩ := pair
    rw [mark, hm] at h
    cases h
    simp only [make] at hm
    split at hm
    · cases hm
    rename_i row lay
    split at hm
    · cases hm
    rename_i coords
    split at hm
    · cases hm
    rename_i frame
    split at hm
    · cases hm
    rename_i hostOk
    split at hm
    · cases hm
    rename_i backing
    split at hm
    · cases hm
    rename_i toolOk
    split at hm
    · cases hm
    rename_i placed moved
    split at hm
    · cases hm
    rename_i placedOk
    have resultEq := congrArg Prod.snd (Except.ok.inj hm)
    obtain ⟨hd, hw, hc, _⟩ := layout_checks lay
    have fits := Decidable.byContradiction coords
    simp only [Bool.and_eq_true] at fits
    exact ⟨row, placed, lay, frame, fits.1.1.1, fits.1.1.2, fits.1.2, fits.2, hd, hw, hc,
      hostOk, Decidable.byContradiction backing, toolOk, moved, placedOk, resultEq.symm⟩

end LeanKernel.Lettering
