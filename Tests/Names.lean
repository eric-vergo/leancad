import LeanKernel.Ops
import LeanKernel.Round
import LeanKernel.Slide

/-!
# Tests of the names that faces keep

In this file we collect the tests of names of single faces: what is named in a recipe is still named on the same face
after a chamfer, a round, a shell, an offset, a draft or a sweep, a face that an operation makes has the name given to
the operation, and a name that cannot be told is given up.

Each test names a face by its surface. Each operation is also run on the recipe without names, and must give the same
recipe and the same report.

## Tags

name, tag, face, test
-/

open LeanKernel Solid

namespace NameTests

def q (a : Int) (b : Nat := 1) : Surd := .ofRat (mkRat a b)
def x : P3 := vec 1 0 0
def y : P3 := vec 0 1 0
def z : P3 := vec 0 0 1

/-- The tags of the faces of `s` on the surface `t`, one list for each face. -/
def on (s : Res Solid) (t : Surf) : Option (List (List String)) := do
  let s ← s.toOption
  let b ← (Brep.make s).toOption
  return ((b.faceTags s).filter fun f => (b.surfs[f.surf]?).any fun u => (u.same t).isSome).map (·.tags)

/-- The kind and the tags of each face of `s` that lies on none of the surfaces of `old`. -/
def besides (s : Res Solid) (old : Solid) : Option (List (String × List String)) := do
  let s ← s.toOption
  let b ← (Brep.make s).toOption
  return (b.faceTags s).filterMap fun f => do
    let u ← b.surfs[f.surf]?
    if u.among old.surfsOf then none else some (u.kind, f.tags)

/-- Whether `change` gives the same recipe and the same report for `s` and for `s` without its notes. -/
def quiet (s : Solid) (change : Solid → Res Solid) : Bool :=
  match change s, change s.bare with
  | .ok t, .ok u => reprStr t.bare == reprStr u.bare && match t.report, u.report with
    | .ok r, .ok q => (r.volume - q.volume).isZero && r.faces == q.faces && r.edges == q.edges &&
        r.vertices == q.vertices && r.exactness == q.exactness
    | _, _ => false
  | _, _ => false

/-- A block of 4 by 3 by 2 with a name on every face. -/
def named : Solid :=
  let faces : List (P3 × Surd × String) :=
    [(x, 4, "right"), (-x, 0, "left"), (y, 3, "back"), (-y, 0, "front"), (z, 2, "top"), (-z, 0, "bottom")]
  faces.foldl (fun s (n, d, t) => s.taggedOn (facing n d) t) (block (vec 0 0 0) (vec 4 3 2))

/-- Whether the six faces of `named` have their names in `s`, each on one face, and nothing else on them. -/
def kept (s : Res Solid) (but : List String := []) : Bool :=
  let faces : List (Surf × String) := [(.plane x 4, "right"), (.plane x 0, "left"), (.plane y 3, "back"), (.plane y 0, "front"),
    (.plane z 2, "top"), (.plane z 0, "bottom")]
  (faces.filter (!but.contains ·.2)).all fun (t, n) => on s t == some [[n]]

/-- A plate with a bore, the bore named. -/
def plate : Solid := block (vec 0 0 0) (vec 10 6 2) \ (cylinder (vec 3 3 (-1)) (vec 3 3 3) 1).tagged "bore"
def bore (r : Surd := 1) : Surf := .cyl (vec 3 3 0) z (r * r)

def edge (p : P3) : Bool := p.x == 4 && p.z == 2
def plateEdge (p : P3) : Bool := p.x == 10 && p.z == 2
def none_ (_ : Surf) : Bool := false

/-- An L of two blocks in one part, its step as high as the wall that a shell of 1 has under it. -/
def stepped : Solid :=
  ((block (vec 0 0 0) (vec 8 6 4) \ block (vec 4 (-1) 1) (vec 9 7 5)).taggedOn (facing z 4) "top").taggedOn
    (fun s => ((Surf.plane z 1).same s).isSome) "step"

/-- The operations that the tests run on `named`, on edges and faces of it. -/
def ops : List (String × (Solid → Res Solid)) := [
  ("chamfered", (·.bevelled edge none_ (.two 1 1))),
  ("chamfered with a bevel that grows", (·.bevelledTo edge none_ fun p => .two (q 1 4 + p.y * q 1 8) (q 1 4))),
  ("blended", (·.blended edge none_ (.two 1 1) (q 1 2))),
  ("filleted", (·.filleted edge (q 1 2))),
  ("filleted at a corner", (·.filleted (fun p => p.x == 4 && p.z == 2 || p.x == 4 && p.y == 3 || p.y == 3 && p.z == 2) (q 1 2))),
  ("rounded", (·.rounded fun p => if edge p then some (q 1 2) else none)),
  ("eased", (·.eased edge fun p => q 1 4 + p.y * q 1 16)),
  ("hollowed", (·.hollowed (q 1 4) (facing z 2)))]

def checks : List (String × Bool) :=
  let round := fun (s : Solid) => s.naming "round" (·.filleted plateEdge 1)
  let move := fun (n : P3) (d e : Surd) (t : Surf) => (pure (some (match t.same (.plane n d) with
    | some turned => if turned then .plane (-n) (-e) else .plane n e
    | none => t)) : Res (Option Surf))
  let around : P3 → Solid → Res Solid := fun o s => s.placed o x (-y) z
  [("the faces of a named block have their names", kept (.ok named)),
   ("a block chamfered: each old face keeps its name, the new one has the edit's",
     let s := named.naming "chamfer" (·.bevelled edge none_ (.two 1 1))
     kept s && besides s named == some [("plane", ["chamfer"])]),
   ("without a name for the edit, the new face has none",
     let s := named.bevelled edge none_ (.two 1 1)
     kept s && besides s named == some [("plane", [])]),
   ("a block with one name, chamfered: the new face has that name and the edit's",
     besides (((block (vec 0 0 0) (vec 4 3 2)).tagged "block").naming "chamfer" (·.bevelled edge none_ (.two 1 1))) named ==
       some [("plane", ["chamfer", "block"])]),
   ("two edits one after the other, each with its name",
     let s := named.naming "chamfer" (·.bevelled edge none_ (.two 1 1))
     let s := s.bind (·.naming "round" (·.filleted (fun p => p.x == 0 && p.z == 2) (q 1 2)))
     kept s && besides s named == some [("plane", ["chamfer"]), ("cylinder", ["round"])]),
   ("two edits in one, with one name",
     let s := named.naming "edges" fun s => do
       (← s.bevelled edge none_ (.two 1 1)).filleted (fun p => p.x == 0 && p.z == 2) (q 1 2)
     kept s && besides s named == some [("plane", ["edges"]), ("cylinder", ["edges"])]),
   ("a plate with a named bore and a round: the bore and the round have their names, and no other face has one",
     let s := round plate
     on s (bore) == some [["bore"]] && besides s plate == some [("cylinder", ["round"])] &&
       (s.toOption.bind fun s => (Brep.make s).toOption.map fun b => ((b.faceTags s).filter (!·.tags.isEmpty)).length) == some 2),
   ("a face split in two by a slot keeps its name on both parts",
     on (.ok (named \ block (vec 1 (-1) 1) (vec 2 4 3))) (.plane z 2) == some [["top"]] &&
       on (.ok (named \ block (vec 1 (-1) (-1)) (vec 2 4 3))) (.plane y 0) == some [["front"]]),
   ("a face moved keeps its name, and the others theirs",
     let s := named.edited (move z 2 3)
     kept s ["top"] && on s (.plane z 3) == some [["top"]]),
   ("a face moved to where another was takes only its own name",
     let s := named.edited fun t => if (t.same (.plane x 4)).isSome then pure (some (.plane x 6)) else
       move x 0 4 t
     on s (.plane x 4) == some [["left"]] && on s (.plane x 6) == some [["right"]]),
   ("two faces that become one have both names",
     on (.ok ((block (vec 0 0 0) (vec 4 3 2)).taggedOn (facing z 2) "a" ∪
       (block (vec 4 0 0) (vec 8 3 2)).taggedOn (facing z 2) "b")) (.plane z 2) == some [["a", "b"]]),
   ("two faces moved into one plane cannot be told apart, and keep only the name that both had",
     let s := ((block (vec 0 0 0) (vec 4 3 2)).taggedOn (facing z 2) "low" ∪
       (block (vec 5 0 0) (vec 8 3 3)).taggedOn (facing z 3) "high").tagged "part"
     let s := s.edited (move z 3 2)
     on s (.plane z 2) == some [["part"]] && on s (.plane z 0) == some [["part"]]),
   ("a named bore that an edit fills takes its name away",
     let s := plate.edited fun t => pure (if t matches .cyl .. then none else some t)
     s.toOption.any fun s => !s.tags.contains "bore"),
   ("a bore made wider keeps its name",
     on (plate.edited fun t => pure (some (match t with | .cyl c a _ => .cyl c a 4 | t => t))) (bore 2) == some [["bore"]]),
   ("a mirrored plate has its bore's name where the bore is, and its round's",
     let s := (round plate).bind (around (vec 0 0 0))
     on s (.cyl (vec 3 (-3) 0) z 1) == some [["bore"]] && on s (bore) == some [] &&
       on s (.cyl (vec 9 0 1) y 1) == some [["round"]]),
   ("a block grown: each face has its name on the face it has become, and what rounds its edges the edit's",
     let s := named.naming "soft" (·.grown (q 1 2))
     on s (.plane z (q 5 2)) == some [["top"]] && on s (.plane x (q 9 2)) == some [["right"]] &&
       on s (.plane x (q (-1) 2)) == some [["left"]] && on s (.sphere (vec 4 3 2) (q 1 4)) == some [["soft"]] &&
       on s (.cyl (vec 4 0 2) y (q 1 4)) == some [["soft"]]),
   ("a block shrunk has the names of its faces",
     let s := named.shrunk (q 1 2)
     on s (.plane z (q 3 2)) == some [["top"]] && on s (.plane x (q 1 2)) == some [["left"]]),
   ("a block with its faces moved out, its edges sharp: each name is on the face it has become",
     let s := named.sharply 1 none_
     on s (.plane z 3) == some [["top"]] && on s (.plane z (-1)) == some [["bottom"]] && on s (.plane x 5) == some [["right"]] &&
       on s (.plane x (-1)) == some [["left"]] && on s (.plane y 4) == some [["back"]] && on s (.plane y (-1)) == some [["front"]]),
   ("a face that comes to lie where another was takes its own name there, not the other's",
     let s := ((block (vec 0 0 0) (vec 10 10 4) \ block (vec 3 3 3) (vec 5 5 5)).taggedOn (facing z 4) "top").taggedOn
       (fun s => ((Surf.plane z 3).same s).isSome) "floor"
     on (s.sharply (-1) none_) (.plane z 3) == some [["top"]] && on (s.sharply (-1) none_) (.plane z 2) == some [["floor"]]),
   ("a wall's inside that comes to lie in the plane of a named face takes no name, and the plane gives its own up",
     let at_ := fun (d : Surd) (s : Surf) => ((Surf.plane z d).same s).isSome
     let s := (block (vec 0 0 0) (vec 9 6 3) \ block (vec 5 (-1) 2) (vec 10 7 4)).taggedOn (at_ 2) "step"
     on (s.shell 1 none_) (.plane z 2) == some [[], []] && on (s.shell (q 1 2) none_) (.plane z 2) == some [["step"]]),
   ("nor does a face without a name that is moved into one plane with a named one",
     let at_ := fun (d : Surd) (s : Surf) => ((Surf.plane z d).same s).isSome
     let s := ((block (vec 0 0 0) (vec 6 3 6) \ block (vec 1 (-1) 1) (vec 3 4 3)) \ block (vec 4 (-1) 2) (vec 7 4 5)).taggedOn
       (at_ 2) "floor"
     on (s.sharply (q 1 2) none_) (.plane z (q 5 2)) == some [[], []] &&
       on (s.sharply (q 1 4) none_) (.plane z (q 9 4)) == some [["floor"]]),
   ("a shell with sharp edges: the faces outside keep their names, and those inside have none",
     let s := named.shell (q 1 4) (facing z 2)
     kept s && besides s named == some (List.replicate 5 ("plane", []))),
   ("a tag of the whole part is on both sides of its shell",
     besides ((block (vec 0 0 0) (vec 4 3 2)).tagged "part" |>.shell (q 1 4) (facing z 2)) named ==
       some (List.replicate 5 ("plane", ["part"]))),
   ("a block with every edge cut back: its faces keep their names, the twelve new ones have the edit's",
     let s := named.naming "edges" (·.chamferAll (q 1 4) false)
     kept s && besides s named == some (List.replicate 12 ("plane", ["edges"]))),
   ("names change nothing else in what is moved, shelled or cut back at every edge",
     quiet named (·.sharply 1 none_) && quiet named (·.shell (q 1 4) (facing z 2)) && quiet named (·.chamferAll (q 1 4) false)),
   ("a rod grown has the names of its wall and its ends",
     let s := ((cylinder (vec 0 0 0) (vec 0 0 4) 1).taggedOn (· matches .cyl ..) "wall").taggedOn (facing z 4) "end"
     on (s.grown 1) (.cyl (vec 0 0 0) z 4) == some [["wall"]] && on (s.grown 1) (.plane z 5) == some [["end"]] &&
       on (s.grown 1) (.plane z (-1)) == some [[]]),
   ("a block hollowed: the faces outside keep their names, and those inside have the edit's",
     let s := named.naming "wall" (·.hollowed (q 1 4) (facing z 2))
     kept s && besides s named == some (List.replicate 5 ("plane", ["wall"]))),
   ("a wall that comes to lie in the plane of a named face takes no name from it, and leaves it none",
     let s := stepped.hollowed 1 (facing z 4)
     on s (.plane z 4) == some [["top"]] && (on s (.plane z 1)).any fun l => !l.isEmpty && l.all (·.isEmpty)),
   ("a block drafted keeps the names of the sides that lean and of those that do not",
     let s := named.drafted (facing x 4) z 0 (q 4 5) (q 3 5)
     kept s ["right"] && besides s named == some [("plane", ["right"])]),
   ("a side that a draft leans into the plane of a named face takes no name from it, and leaves it none",
     let slope : Surf := .plane (vec 4 0 3) 16
     let s := fun (post : Solid) => post ∪ ((block (vec 0 5 0) (vec 6 8 2) ∩ halfSpace (vec 4 0 3) 16).taggedOn
       (fun t => (slope.same t).isSome) "slope")
     let lean : Solid → Res Solid := (·.drafted (facing x 4) z 0 (q 4 5) (q 3 5))
     let post := block (vec 0 0 0) (vec 4 3 2)
     on (.ok (s post)) slope == some [["slope"]] && on (lean (s post)) slope == some [[]] &&
       on (lean (s (post.tagged "post"))) slope == some [[]] &&
       on (lean ((s post).tagged "part")) slope == some [["part"]]),
   ("a side that a draft leans away bares a named face behind it, which has its name",
     let s := block (vec 0 0 0) (vec 4 3 2) ∪ (block (vec 0 0 0) (vec 3 3 2)).taggedOn (facing x 3) "inner"
     let s := s.drafted (facing x 4) z 0 (q 4 5) (q 3 5)
     on s (.plane x 3) == some [["inner"]]),
   ("names change nothing else in what is drafted", quiet named (·.drafted (facing x 4) z 0 (q 4 5) (q 3 5))),
   ("a block slid: the face in front has gone along, the one behind has stayed",
     let s := slid named (vec 0 0 3)
     kept s ["top"] && on s (.plane z 5) == some [["top"]]),
   ("a block turned whole keeps the names of its ends, and its sides give theirs up",
     let s := spin named (vec (-1) 0 0) z
     on s (.plane z 2) == some [["top"]] && on s (.plane z 0) == some [["bottom"]] &&
       (besides s named).any fun l => !l.isEmpty && l.all (·.2.isEmpty)),
   ("no name of `naming`'s own is left in what it gives",
     (named.naming "a" (·.filleted edge (q 1 2))).toOption.any fun s =>
       s.tags.all (["a", "right", "left", "back", "front", "top", "bottom"].contains ·)),
   ("a name that starts as those of `naming` do is left as it is",
     let s := (plate.tagged "##0").naming "#" (·.filleted plateEdge 1)
     on s (bore) == some [["##0", "bore"]] && besides s plate == some [("cylinder", ["#", "##0"])]),
   ("an operation that refuses refuses alike with a name", match plate.naming "round" (·.filleted plateEdge 0) with
     | .error e => e.operation == some "filleted" && e.why == "a round of radius 0 cannot be made: its radius is not above 0"
     | .ok _ => false)] ++
  ops.flatMap fun (name, f) => [
    (s!"{name}: every face keeps its name, and each new face has the edit's",
      let s := named.naming "edit" f
      kept s && (besides s named).any fun l => !l.isEmpty && l.all (·.2 == ["edit"])),
    (s!"{name}: names change nothing else", quiet named f && quiet named (·.naming "edit" f))]

/-- Runs the tests and says how many failed. -/
def run (say : String → IO Unit) : IO Nat := do
  let done := checks.map fun (name, ok) => (name, ok)
  let mut failed := 0
  for (name, ok) in done do
    if !ok then
      failed := failed + 1
      say s!"FAILED {name}"
  say s!"{done.length} checks of the names that faces keep"
  return failed

end NameTests
