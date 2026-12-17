import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.boolean.pin_fin_heat_sink

/-- A heat sink of 150 square pins, milled from one block by 27 channels cut one after another. -/
def solid (_ : Unit) : Res Solid :=
  let n := fun (k : Nat) => Surd.ofRat k
  let alongY := [((-1 : Surd), (1 : Surd))] ++ (List.range 14).map (fun i => (n (4 * i + 3), n (4 * i + 5))) ++ [(59, 61)]
  let alongX := [((-1 : Surd), (1 : Surd))] ++ (List.range 9).map (fun j => (n (4 * j + 3), n (4 * j + 5))) ++ [(39, 41)]
  .ok (cuts (block o (vec 60 40 14)) (alongY.map (fun (a, b) => block (vec a (-1) 4) (vec b 41 15)) ++
    alongX.map (fun (a, b) => block (vec (-1) a 4) (vec 61 b 15))))

def volume (_ : Unit) : Val := 60 * 40 * 4 + 150 * 2 * 2 * 10

def area (_ : Unit) : Val := 2 * 60 * 40 + 2 * (60 + 40) * 4 + 150 * 4 * 2 * 10

end BrepBench.boolean.pin_fin_heat_sink
