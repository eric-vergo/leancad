import BrepBench
import LeanKernel.Account

/-!
# The `kernel` executable

`kernel` builds every case, and `kernel NAME …` builds only the cases whose names contain one of the given words. For
each case it prints one line of JSON: the case's measures in closed form and as decimals, and how exact the closed forms
and the counts are (`exactness`: the case's `Exactness`, from its boundary and from the marks in its recipe,
`Solid.account`), or the reason it has none. The decimals are rounded to 20 places, however exact the closed
forms are.
Where a face has no exact measure, the volume and the area are `null`, and `reason` says why (`Solid.account`). The number of
faces is `null` too where it is not told.
Where the volume is missing, but the case's recipe gives a bounding box and no part of it is refused or bounded by a surface that
is not proper, the line gives a lower and an upper bound on it as `volume_between`, from `Solid.volumeBetween`. The theorem
`Solid.volumeBetween_spec` says that the function's two numbers are bounds wherever the boxes in the recipe contain its
parts. This program does not test that.
`kernel bounds …` instead gives closer bounds where the volume is approximate or missing but there is a boundary, as
`volume_within`, from `Solid.volumeWithin`, or as `no_bounds` the reason why there are none. That takes up to a minute for a case.
That the volume of the recipe lies between them is proved (`Solid.volumeWithin_spec`). An approximate volume outside them is
not given.
-/

open LeanKernel

def quote (s : String) : String := "\"" ++ (s.replace "\\" "\\\\").replace "\"" "\\\"" ++ "\""

def faceCount (f : String × Int) : String := quote f.1 ++ ": " ++ toString f.2

/-- The boundary's counts, the kinds of faces where they are told, and the mark. -/
def counts (faces : Option (List (String × Int))) (edges vertices : Nat) (mark : Exactness) : String :=
  ", \"faces\": " ++ ((faces.map fun l => "{" ++ String.intercalate ", " (l.map faceCount) ++ "}").getD "null") ++
  ", \"edges\": " ++ toString edges ++ ", \"vertices\": " ++ toString vertices ++
  ", \"exactness\": " ++ quote (toString mark)

def told (a : Account) : String :=
  let counts := counts a.faces a.edges a.vertices a.exactness
  match a.measures with
  | .error why => "\"status\": \"ok\", \"closed\": true, \"volume\": null, \"area\": null, \"reason\": " ++ quote why.why ++ counts
  | .ok (v, area) =>
    let places : Option String := match area with
      | none => some "null"
      | some a => a.decimal? 20
    match v.decimal? 20, places with
    | some volume, some places =>
      "\"status\": \"ok\", \"closed\": true" ++
      ", \"volume\": " ++ volume ++ ", \"area\": " ++ places ++
      ", \"volume_exact\": " ++ quote (toString v) ++ ", \"area_exact\": " ++ quote ((area.map toString).getD "none") ++ counts
    | _, _ => "\"status\": \"refused\", \"reason\": " ++ quote "the volume or the area is not told to the 20 places it is written to"

/-- For a solid `s` whose volume was not computed, `range s` gives a lower and an upper bound on its volume
(`Solid.volumeBetween`), which hold where the boxes in the recipe contain its parts. -/
def range (s : Solid) : String :=
  match s.volumeBetween 16 with
  | some (lo, hi) => s!", \"volume_between\": [{places lo false}, {places hi true}]"
  | none => ""

/-- The account `a` of the solid `s`, with bounds on the volume where the account gives none that is exact or rounded: those of
`Solid.volumeWithin` if `close` holds, and otherwise, where there is no volume, those of `range`. -/
def line (close : Bool) (s : Solid) (a : Account) : String :=
  if a.measures.toOption.isSome && a.exactness != .approximate then told a else
    if !close then told a ++ (if a.measures.toOption.isSome then "" else range s) else
    match s.volumeWithin with
    | .error why => told a ++ ", \"no_bounds\": " ++ quote why.why
    | .ok w => match a.beside w with
      | .error why => "\"status\": \"refused\", \"reason\": " ++ quote why.why
      | .ok a => told a ++ s!", \"volume_within\": [{places w.lo false}, {places w.hi true}]"

/-- `kernel bounds …` also bounds volumes closely, and `kernel step DIR …`, or `kernel bounds step DIR …`, also writes each case's
solid as STEP into the directory `DIR`. -/
def main (args : List String) : IO UInt32 := do
  let (close, args) := match args with
    | "bounds" :: rest => (true, rest)
    | _ => (false, args)
  let (dir, args) := match args with
    | "step" :: dir :: rest => (some dir, rest)
    | _ => (none, args)
  for c in BrepBench.all do
    let name := c.name
    if !args.isEmpty && !args.any fun a => (name.splitOn a).length > 1 then continue
    let t0 ← IO.monoNanosNow
    let solid := c.solid ()
    -- The measures and the file come from one boundary.
    let brep := solid.bind Brep.make
    let account := brep.bind (·.account)
    let line := match solid, account with
      | .ok s, .ok a => line close s a
      | .ok s, .error why => "\"status\": \"refused\", \"reason\": " ++ quote why.why ++ range s
      | .error why, _ => "\"status\": \"refused\", \"reason\": " ++ quote why.why
    let t1 ← if line.length > 0 then IO.monoNanosNow else pure 0
    IO.println ("{\"case\": " ++ quote name ++ ", " ++ line ++ ", \"ms\": " ++ toString ((t1 - t0) / 1000000) ++ "}")
    (← IO.getStdout).flush
    if let some dir := dir then
      match brep.bind (·.step name) with
      | .ok text => IO.FS.writeFile (dir ++ "/" ++ name.replace "/" "_" ++ ".step") text
      | .error why => IO.eprintln (name ++ ": " ++ why.why)
  return 0
