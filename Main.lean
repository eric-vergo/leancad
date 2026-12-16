/-
`kernel` builds every case; `kernel NAME …` builds only those whose names contain one of the given words.
Prints one line of JSON per case: its measures in closed form and as decimals, or the reason it has none, and then, where
its recipe gives a bounding box, two numbers its volume is proved to lie between (`volumeBetween_spec`).
-/
import BrepBench
open LeanKernel

def quote (s : String) : String := "\"" ++ (s.replace "\\" "\\\\").replace "\"" "\\\"" ++ "\""

def faceCount (f : String × Int) : String := quote f.1 ++ ": " ++ toString f.2

def told : Res Report → String
  | .error why => "\"status\": \"refused\", \"reason\": " ++ quote why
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
    "}, \"edges\": " ++ toString r.edges ++ ", \"vertices\": " ++ toString r.vertices
    | _, _ => "\"status\": \"refused\", \"reason\": " ++ quote "the volume or the area is not told to the 20 places it is written to"

/-- A rational to 6 decimal places, rounded down (never more than it) or, with `up`, up (never less). -/
def places (q : Rat) (up : Bool) : String :=
  let n : Nat := 10 ^ 6
  let k := if up then (q * (n : Rat)).ceil else (q * (n : Rat)).floor
  (if k < 0 then "-" else "") ++ toString (k.natAbs / n) ++ "." ++ ("000000" ++ toString (k.natAbs % n)).takeEnd 6

/-- For a solid whose volume was not computed, the two bounds its volume is proved to lie between. -/
def range (s : Solid) : String :=
  match s.volumeBetween 16 with
  | some (lo, hi) => s!", \"volume_between\": [{places lo false}, {places hi true}]"
  | none => ""

/-- `kernel step DIR …` writes each case's solid as STEP into a directory too. -/
def main (args : List String) : IO UInt32 := do
  let (dir, args) := match args with
    | "step" :: dir :: rest => (some dir, rest)
    | _ => (none, args)
  for { name, solid, .. } in BrepBench.all do
    if !args.isEmpty && !args.any fun a => (name.splitOn a).length > 1 then continue
    let t0 ← IO.monoNanosNow
    let solid := solid ()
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
      | .error why => IO.eprintln (name ++ ": " ++ why)
  return 0
