import BrepBench

/-!
# The `kernel` executable

`kernel` builds every case, and `kernel NAME …` builds only the cases whose names contain one of the given words. For
each case it prints one line of JSON: the case's measures in closed form and as decimals, and how exact the closed forms
and the counts are (`exactness`: the case's `Exactness`, from its boundary and from the marks in its recipe,
`Solid.report`), or the reason it has none. The decimals are rounded to 20 places, however exact the closed
forms are.
Where it has none, but the case's recipe gives a bounding box and no part of it is refused or bounded by a surface that
is not proper, the line then gives a lower and an upper bound on its volume, from `Solid.volumeBetween`. The theorem
`Solid.volumeBetween_spec` says that the function's two numbers are bounds wherever the boxes in the recipe contain its
parts. This program does not test that.
-/

open LeanKernel

def quote (s : String) : String := "\"" ++ (s.replace "\\" "\\\\").replace "\"" "\\\"" ++ "\""

def faceCount (f : String × Int) : String := quote f.1 ++ ": " ++ toString f.2

def told : Res Report → String
  | .error why => "\"status\": \"refused\", \"reason\": " ++ quote why.why
  | .ok r =>
    let area : Option String := match r.area with
      | none => some "null"
      | some a => a.decimal? 20
    match r.volume.decimal? 20, area with
    | some volume, some area =>
    "\"status\": \"ok\", \"closed\": true" ++
    ", \"volume\": " ++ volume ++ ", \"area\": " ++ area ++
    ", \"volume_exact\": " ++ quote (toString r.volume) ++ ", \"area_exact\": " ++ quote ((r.area.map toString).getD "none") ++
    ", \"faces\": {" ++ String.intercalate ", " (r.faces.map faceCount) ++
    "}, \"edges\": " ++ toString r.edges ++ ", \"vertices\": " ++ toString r.vertices ++
    ", \"exactness\": " ++ quote (toString r.exactness)
    | _, _ => "\"status\": \"refused\", \"reason\": " ++ quote "the volume or the area is not told to the 20 places it is written to"

/-- `places q up` is the rational `q` written to 6 decimal places. It is rounded down, so that it is never more than
`q`, or, when `up` holds, rounded up, so that it is never less. -/
def places (q : Rat) (up : Bool) : String :=
  let n : Nat := 10 ^ 6
  let k := if up then (q * (n : Rat)).ceil else (q * (n : Rat)).floor
  (if k < 0 then "-" else "") ++ toString (k.natAbs / n) ++ "." ++ ("000000" ++ toString (k.natAbs % n)).takeEnd 6

/-- For a solid `s` whose volume was not computed, `range s` gives a lower and an upper bound on its volume
(`Solid.volumeBetween`), which hold where the boxes in the recipe contain its parts. -/
def range (s : Solid) : String :=
  match s.volumeBetween 16 with
  | some (lo, hi) => s!", \"volume_between\": [{places lo false}, {places hi true}]"
  | none => ""

/-- `kernel step DIR …` also writes each case's solid as STEP into the directory `DIR`. -/
def main (args : List String) : IO UInt32 := do
  let (dir, args) := match args with
    | "step" :: dir :: rest => (some dir, rest)
    | _ => (none, args)
  for c in BrepBench.all do
    let name := c.name
    if !args.isEmpty && !args.any fun a => (name.splitOn a).length > 1 then continue
    let t0 ← IO.monoNanosNow
    let solid := c.solid ()
    let report := solid.bind Solid.report
    let line := told report ++ match solid, report with
      | .ok s, .error _ => range s
      | _, _ => ""
    let t1 ← if line.length > 0 then IO.monoNanosNow else pure 0
    IO.println ("{\"case\": " ++ quote name ++ ", " ++ line ++ ", \"ms\": " ++ toString ((t1 - t0) / 1000000) ++ "}")
    (← IO.getStdout).flush
    if let some dir := dir then
      match solid.bind (·.step name) with
      | .ok text => IO.FS.writeFile (dir ++ "/" ++ name.replace "/" "_" ++ ".step") text
      | .error why => IO.eprintln (name ++ ": " ++ why.why)
  return 0
