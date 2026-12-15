/-
`kernel` builds every case; `kernel NAME …` those whose names hold one of the words given.
One line of JSON to a case: its measures in closed form and as decimals.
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
    "\"status\": \"ok\", \"closed\": " ++ toString r.closed ++
    ", \"volume\": " ++ volume ++ ", \"area\": " ++ area ++
    ", \"volume_exact\": " ++ quote (toString r.volume) ++ ", \"area_exact\": " ++ quote ((r.area.map toString).getD "none") ++
    ", \"faces\": {" ++ String.intercalate ", " (r.faces.map faceCount) ++
    "}, \"edges\": " ++ toString r.edges ++ ", \"vertices\": " ++ toString r.vertices
    | _, _ => "\"status\": \"refused\", \"reason\": " ++ quote "the volume or the area is not told to the 20 places it is written to"

/-- `kernel step DIR …` writes each case's solid as STEP into a directory too. -/
def main (args : List String) : IO UInt32 := do
  let (dir, args) := match args with
    | "step" :: dir :: rest => (some dir, rest)
    | _ => (none, args)
  for { name, solid, .. } in BrepBench.all do
    if !args.isEmpty && !args.any fun a => (name.splitOn a).length > 1 then continue
    let t0 ← IO.monoNanosNow
    let solid := solid ()
    let line := told (solid.bind Solid.report)
    let t1 ← if line.length > 0 then IO.monoNanosNow else pure 0
    IO.println ("{\"case\": " ++ quote name ++ ", " ++ line ++ ", \"ms\": " ++ toString ((t1 - t0) / 1000000) ++ "}")
    (← IO.getStdout).flush
    if let some dir := dir then
      match solid.bind (·.step name) with
      | .ok text => IO.FS.writeFile (dir ++ "/" ++ name.replace "/" "_" ++ ".step") text
      | .error why => IO.eprintln (name ++ ": " ++ why)
  return 0
