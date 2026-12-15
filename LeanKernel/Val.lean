/-
A measure in closed form: a sum of exact numbers times powers of `π` and arc cosines.
-/
import LeanKernel.Interval
namespace LeanKernel

/-- `π^pow` times the arc cosines of `arcs`. -/
structure Mono where
  pow : Nat
  arcs : List Surd
deriving BEq, DecidableEq, Repr, Inhabited

structure Val where
  terms : List (Mono × Surd)
deriving BEq, DecidableEq, Repr, Inhabited

namespace Val

def insert (m : Mono) (c : Surd) : List (Mono × Surd) → List (Mono × Surd)
  | [] => if c.isZero then [] else [(m, c)]
  | (n, d) :: rest =>
    if c.isZero then (n, d) :: rest
    else if m = n then (if (c + d).isZero then rest else (n, c + d) :: rest)
    else if m.arcs.length < n.arcs.length || m.arcs.length = n.arcs.length && m.pow < n.pow then
      (m, c) :: (n, d) :: rest
    else (n, d) :: insert m c rest

def ofSurd (c : Surd) : Val := ⟨insert ⟨0, []⟩ c []⟩
instance : Coe Surd Val := ⟨ofSurd⟩
instance (n : Nat) : OfNat Val n := ⟨ofSurd (Surd.ofRat n)⟩

def add (a b : Val) : Val := ⟨a.terms.foldr (fun t acc => insert t.1 t.2 acc) b.terms⟩
def neg (a : Val) : Val := ⟨a.terms.map fun t => (t.1, -t.2)⟩
def mul (a b : Val) : Val :=
  ⟨a.terms.foldr (fun t acc => b.terms.foldr (fun s acc =>
    insert ⟨t.1.pow + s.1.pow, t.1.arcs ++ s.1.arcs⟩ (t.2 * s.2) acc) acc) []⟩

instance : Add Val := ⟨add⟩
instance : Neg Val := ⟨neg⟩
instance : Sub Val := ⟨fun a b => a + -b⟩
instance : Mul Val := ⟨mul⟩

def pi : Val := ⟨[(⟨1, []⟩, 1)]⟩
def sum (l : List Val) : Val := l.foldr (· + ·) 0

/-- The arc cosine, as a part of `π` where the cosine is one of the known ones. -/
def acos (x : Surd) : Val :=
  let neg := Surd.sign x < 0
  let a := if neg then -x else x
  let part := fun (q : Rat) => ofSurd (Surd.ofRat q) * pi
  let v := if a.isZero then part (1 / 2)
    else if a = 1 then 0
    else if a = Surd.ofRat (1 / 2) then part (1 / 3)
    else if a = ⟨[(2, 1 / 2)]⟩ then part (1 / 4)
    else if a = ⟨[(3, 1 / 2)]⟩ then part (1 / 6)
    else ⟨[(⟨0, [a]⟩, 1)]⟩
  if neg then pi - v else v

def encloseTo (n : Nat) (a : Val) : Iv :=
  let turn : Iv := if n = Iv.bits then Iv.pi else Iv.piTo n
  a.terms.foldl (fun acc (m, c) =>
    let p := (List.range m.pow).foldl (fun (acc : Iv) _ => acc.mul turn n) (Iv.ofSurd c n)
    acc + m.arcs.foldl (fun (acc : Iv) x => acc.mul (Iv.acos (Iv.ofSurd x n) n) n) p) (Iv.ofRat 0)

/-- What it lies in, clear of zero: whoever asks goes by its sign, and what is all but nothing (a face that has shrunk
almost to a point) is told from nothing only by more bits. With zero in it still, it is taken to be zero. -/
def enclose (a : Val) : Iv :=
  let x := a.encloseTo Iv.bits
  if a.terms.isEmpty || !x.hasZero then x else
    (([3, 9] : List Nat).findSome? fun k =>
      let y := a.encloseTo (k * Iv.bits)
      if y.hasZero then none else some y).getD x

/-- As a decimal of `n` places, within a unit of the last: by more bits where those it has do not tell them (a
place is less than four bits), and none where eight times as many still do not. -/
def decimal? (a : Val) (n : Nat) : Option String :=
  (a.enclose.decimal? n).orElse fun _ =>
    ([1, 2, 4, 8] : List Nat).findSome? fun k => (a.encloseTo (k * max Iv.bits (4 * n))).decimal? n

def toString (a : Val) : String :=
  match a.terms with
  | [] => "0"
  | ts => (ts.zipIdx.map fun ((m, c), i) =>
      let one := c.terms.length ≤ 1
      let minus := one && Surd.sign c < 0
      let c := if minus then -c else c
      let sgn := if minus then (if i = 0 then "-" else " - ") else (if i = 0 then "" else " + ")
      let names := (if m.pow = 0 then [] else [if m.pow = 1 then "π" else s!"π^{m.pow}"]) ++
        m.arcs.map fun x => s!"acos({x})"
      let coef := if one then s!"{c}" else s!"({c})"
      let all := if c = 1 && !names.isEmpty then names else if names.isEmpty then [s!"{c}"] else coef :: names
      sgn ++ String.intercalate "·" all).foldl (· ++ ·) ""

instance : ToString Val := ⟨toString⟩

end Val
end LeanKernel
