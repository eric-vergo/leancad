/-
A measure, exactly: a sum of exact numbers times powers of `π`, arc cosines, for logarithms area cosines, and where there is no
closed form the integrals that they come to.
-/
import LeanKernel.Integral
namespace LeanKernel

/-- `π^pow` times the arc cosines of `arcs`, each the area cosine `ln (x + √(x² - 1))` where the number is above 1. -/
structure Mono where
  pow : Nat
  arcs : List Surd
  swings : List Swing := []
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

def ofSurd (c : Surd) : Val := ⟨insert ⟨0, [], []⟩ c []⟩
instance : Coe Surd Val := ⟨ofSurd⟩
instance (n : Nat) : OfNat Val n := ⟨ofSurd (Surd.ofRat n)⟩

def add (a b : Val) : Val := ⟨a.terms.foldr (fun t acc => insert t.1 t.2 acc) b.terms⟩
def neg (a : Val) : Val := ⟨a.terms.map fun t => (t.1, -t.2)⟩
def mul (a b : Val) : Val :=
  ⟨a.terms.foldr (fun t acc => b.terms.foldr (fun s acc =>
    insert ⟨t.1.pow + s.1.pow, t.1.arcs ++ s.1.arcs, t.1.swings ++ s.1.swings⟩ (t.2 * s.2) acc) acc) []⟩

instance : Add Val := ⟨add⟩
instance : Neg Val := ⟨neg⟩
instance : Sub Val := ⟨fun a b => a + -b⟩
instance : Mul Val := ⟨mul⟩

def pi : Val := ⟨[(⟨1, [], []⟩, 1)]⟩
def sum (l : List Val) : Val := l.foldr (· + ·) 0

/-- The arc cosine, as a part of `π` where the cosine is one of the known ones. -/
def acos (x : Surd) : Val :=
  let neg := Surd.sign x < 0
  let a := if neg then -x else x
  let part := fun (q : Rat) => ofSurd (Surd.ofRat q) * pi
  let v := if a.isZero then part (1 / 2)
    else if a = 1 then 0
    else if a = Surd.ofRat (1 / 2) then part (1 / 3)
    else if a = .flat ⟨[(2, 1 / 2)]⟩ then part (1 / 4)
    else if a = .flat ⟨[(3, 1 / 2)]⟩ then part (1 / 6)
    else ⟨[(⟨0, [a], []⟩, 1)]⟩
  if neg then pi - v else v

/-- The area cosine of a number from 1 up: `ln y` is that of `(y + 1 / y) / 2`. -/
def acosh (x : Surd) : Val := if x = 1 then 0 else ⟨[(⟨0, [x], []⟩, 1)]⟩

/-- The logarithm of a number above zero. -/
def log (x : Surd) : Val :=
  let v := acosh ((x + x.inv) / 2)
  if Surd.lt x 1 then -v else v

/-- Whether one of `arcs` is for an area cosine. -/
def wide (x : Surd) : Bool := Surd.lt 1 x

def encloseTo (n : Nat) (a : Val) : Iv :=
  let turn : Iv := if n = Iv.bits then Iv.pi else Iv.piTo n
  a.terms.foldl (fun acc (m, c) =>
    let p := (List.range m.pow).foldl (fun (acc : Iv) _ => acc.mul turn n) (Iv.ofSurd c n)
    let p := m.swings.foldl (fun (acc : Iv) x => acc.mul (x.enclose n) n) p
    acc + m.arcs.foldl (fun (acc : Iv) x => acc.mul (if wide x then Iv.acosh (Iv.ofSurd x n) n else Iv.acos (Iv.ofSurd x n) n) n) p) (Iv.ofRat 0)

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

/-- Two turns `(cos a, sin a)` and `(cos b, sin b)` made one, `(cos (a + b), sin (a + b))`; `wide` ones by `cosh` and
`sinh`. -/
def times (wide : Bool) (a b : Surd × Surd) : Surd × Surd :=
  ((if wide then a.1 * b.1 + a.2 * b.2 else a.1 * b.1 - a.2 * b.2), a.1 * b.2 + a.2 * b.1)

/-- A turn taken `n` times, by halves. -/
def power (wide : Bool) (z : Surd × Surd) (n : Nat) : Surd × Surd :=
  if n = 0 then (1, 0) else
  let h := power wide (times wide z z) (n / 2)
  if n % 2 = 1 then times wide z h else h
termination_by n
decreasing_by omega

/-- What an arc is enclosed in: `π` where there is no cosine. -/
def arcIv (wide : Bool) (x : Option Surd) (n : Nat := Iv.bits) : Iv :=
  match x with
  | none => Iv.piTo n
  | some x => if wide then Iv.acosh (Iv.ofSurd x n) n else Iv.acos (Iv.ofSurd x n) n

/-- A turn and the next arc's, `n` times: none where its sine is no sum of roots. -/
def turnStep (wide : Bool) (z : Surd × Surd) (p : Option Surd × Int) : Option (Surd × Surd) := do
  let one ← match p.1 with
    | none => some ((-1, 0) : Surd × Surd)
    | some x => (if wide then x * x - 1 else 1 - x * x).root?.map (x, ·)
  let one := if p.2 < 0 then (one.1, -one.2) else one
  return times wide z (power wide one p.2.natAbs)

/-- What a sum of whole multiples of arcs is enclosed in. -/
def arcSum (wide : Bool) (l : List (Option Surd × Int)) : Iv :=
  l.foldl (fun acc p => acc + Iv.ofRat p.2 * arcIv wide p.1) (Iv.ofRat 0)

/-- Whether `Σ n·acos(x) + k·π` is nothing, the numbers `n` and `k` whole and `π` where there is no cosine. The turns
`x + i√(1 - x²)`, each to the power of its `n`, come to `(-1)^k` just where the sum is a whole number of full turns;
and it is none of them where it lies within less than one about zero. The same of area cosines, `wide`, by
`x + j√(x² - 1)` with `j² = 1`, which come round to 1 at nothing alone. -/
def noTurn (wide : Bool) (l : List (Option Surd × Int)) : Bool :=
  let at_ := arcSum wide l
  l.foldlM (turnStep wide) (1, 0) == some (1, 0) && (wide || at_.hasZero && at_.hi - at_.lo < 2 * Iv.pi.lo)

/-- The dot product of rational rows. -/
def dotQ (a b : List Rat) : Rat := (List.zipWith (· * ·) a b).foldl (· + ·) 0

/-- Rows made orthogonal, each less its parts along those before it (Gram and Schmidt), and those parts. -/
def orthogonal (b : List (List Rat)) : List (List Rat) × List (List Rat) :=
  b.foldl (fun (star, mu) bi =>
    let m := star.map fun s => dotQ bi s / dotQ s s
    (star ++ [(star.zip m).foldl (fun acc (s, f) => List.zipWith (fun x y => x - f * y) acc s) bi], mu ++ [m])) ([], [])

/-- A basis of independent whole rows reduced from the `k`-th on (Lenstra, Lenstra and Lovász, with `δ = 3/4`): each
row less the whole multiples of those before it that take it nearest their span, and two swapped where the later is
much the shorter. A swap takes the product of the Gram determinants, a whole number of at least one, down to under
three quarters of itself, so the `fuel` that `reduced` gives is never all used. -/
def lll (fuel k : Nat) (b : Array (List Int)) : Array (List Int) :=
  match fuel with
  | 0 => b
  | fuel + 1 =>
    if b.size ≤ k then b else
    let q := fun (x : List Int) => x.map fun (y : Int) => (y : Rat)
    let star := (orthogonal ((b.extract 0 k).toList.map q)).1
    let bk := (List.range k).reverse.foldl (fun (bk : List Int) j =>
      let f := (dotQ (q bk) star[j]! / dotQ star[j]! star[j]! + 1 / 2).floor
      List.zipWith (fun x y => x - f * y) bk b[j]!) b[k]!
    let b := b.set! k bk
    if k = 0 then lll fuel 1 b else
    let (star, mu) := orthogonal ((b.extract 0 (k + 1)).toList.map q)
    let m := mu[k]![k - 1]!
    if dotQ star[k]! star[k]! ≥ (3 / 4 - m * m) * dotQ star[k - 1]! star[k - 1]! then lll fuel (k + 1) b
    else lll fuel (max (k - 1) 1) (b.swapIfInBounds (k - 1) k)

/-- `lll` to the end: with `n` rows of squared length at most `B` the product of the Gram determinants is at most
`B^(n(n+1)/2)`, so there are fewer than `3 n (n+1)/2 (log₂ B + 1)` swaps, and as many steps on again, and `n`. -/
def reduced (b : List (List Int)) : List (List Int) :=
  let n := b.length
  let big := b.foldl (fun m x => max m (x.foldl (fun s (y : Int) => s + y.natAbs * y.natAbs) 0)) 1
  (lll (n + 3 * n * (n + 1) * (Nat.log2 big + 1)) 0 b.toArray).toList

/-- Whole vectors `n` that may take the numbers enclosed by `at_` to nothing, `Σ nᵢ vᵢ = 0`: those of a reduced basis
of the rows `(eᵢ, ⌊s vᵢ⌉)`, `s` as large as the enclosures to `Iv.bits` are fine, along which the sum is enclosed about
zero by enclosures twice as fine. The basis's other rows are as long as `s` to a power, and their sums as small as
the same power of `1/s`: about as small as they are enclosed to the bits the rows were made with, but not to twice as
many. Only found, not proved: whoever asks proves each before going by it. -/
def relations (at_ : Nat → List Iv) : List (List Int) :=
  let v := at_ Iv.bits
  let wide := v.foldl (fun m x => max m (x.hi - x.lo)) 0
  let s : Rat := if wide > 0 then ((1 / wide).floor : Int) else (2 ^ Iv.bits : Nat)
  let n := v.length
  let rows := v.zipIdx.map fun (x, i) =>
    (List.range n).map (fun j => if i = j then (1 : Int) else 0) ++ [((x.lo + x.hi) / 2 * s + 1 / 2).floor]
  let fine := at_ (2 * Iv.bits)
  (reduced rows).map (·.take n) |>.filter fun k => k.any (· ≠ 0) &&
    ((List.zipWith (fun (x : Iv) (k : Int) => Iv.ofRat k * x) fine k).foldl (· + ·) (Iv.ofRat 0)).hasZero

/-- A row less the multiples of those of a basis that clear it where each has its first number that is not nothing. -/
def clearBy (basis : List (Nat × List Rat)) (x : List Rat) : List Rat :=
  basis.foldl (fun x pr => let f := x.getD pr.1 0 / pr.2.getD pr.1 1; List.zipWith (fun a b => a - f * b) x pr.2) x

/-- A basis with one row more, cleared by it, where anything of it is left. -/
def addRow (basis : List (Nat × List Rat)) (r : List Rat) : List (Nat × List Rat) :=
  let r := clearBy basis r
  match r.findIdx? (· ≠ 0) with
  | some p => basis ++ [(p, r)]
  | none => basis

/-- Whether `c` is a sum of rational multiples of the `rows` (Gauss). -/
def inSpan (rows : List (List Rat)) (c : List Rat) : Bool :=
  rows.all (·.length = c.length) && (clearBy (rows.foldl addRow []) c).all (· = 0)

/-- `noTurn` for any rational numbers: the sum is nothing where it is one of whole relations among its arcs (and `π`),
each proved by `noTurn`, in rational parts. Taken so many times that they are whole, the numbers themselves may be
far too large to raise a turn to (they are as long as those they are made of, as `tan 2°`), where the relations are
short (`acos x + acos y = π/2`). Which relations there are, `relations` finds; that they hold, `noTurn` proves. -/
def related (wide : Bool) (l : List (Option Surd × Rat)) : Bool :=
  let xs := l.map (·.1)
  let c := l.map (·.2)
  c.all (· = 0) ||
  let proved := (relations fun b => xs.map (arcIv wide · b)).filter fun n => noTurn wide (xs.zip n)
  inSpan (proved.map (·.map fun (k : Int) => (k : Rat))) c

/-- Each of a list once, told apart as it is written: what are the same number written two ways are two, so that
none is left out of the parts that are kept to it. -/
def once {α : Type} [DecidableEq α] (l : List α) : List α := l.foldr (fun x acc => if x ∈ acc then acc else x :: acc) []

/-- What an exact number is times the roots `m`. -/
def coeff (c : Surd) (m : Nat × List Surd) : Rat := ((c.parts.filter (·.1 = m)).map (·.2)).sum

/-- Whether it is nothing: told exactly, so never said of what is only near it. Arc cosines are brought together with `π`
(`acos(1/3) + acos(-1/3) - π`); where that would take a root that is no sum of roots, or products of them, it is not said. -/
def isZero (a : Val) : Bool :=
  -- (What is times one integral and what is times another each come to nothing by themselves: that two of them, or a few,
  -- go into one another is not said.)
  (once (a.terms.map (·.1.swings))).all fun own =>
  let ts := a.terms.filter (·.1.swings = own)
  -- (A power of `π` goes with the arc cosines of one power less. A number alone is beside neither.)
  ts.all (·.1.arcs.length ≤ 1) &&
  (once (ts.map fun t => t.1.pow + t.1.arcs.length)).all fun p =>
    let ts := ts.filter fun t => t.1.pow + t.1.arcs.length = p
    if ts.all (·.1.arcs.isEmpty) then (ts.foldl (fun (s : Surd) t => s + t.2) 0).isZero else
    -- (What is times one root, and what is times another, each come to nothing by themselves; arcs and logarithms each
    -- by themselves.)
    (once (ts.flatMap fun t => t.2.parts.map (·.1))).all fun m =>
      let l := (ts.map fun t => (t.1.arcs.head?, coeff t.2 m)).filter (·.2 ≠ 0)
      related true (l.filter (·.1.any wide)) && related false (l.filter (!·.1.any wide))

def toString (a : Val) : String :=
  match a.terms with
  | [] => "0"
  | ts => (ts.zipIdx.map fun ((m, c), i) =>
      let one := c.parts.length ≤ 1
      let minus := one && Surd.sign c < 0
      let c := if minus then -c else c
      let sgn := if minus then (if i = 0 then "-" else " - ") else (if i = 0 then "" else " + ")
      let names := (if m.pow = 0 then [] else [if m.pow = 1 then "π" else s!"π^{m.pow}"]) ++
        (m.arcs.map fun x => if wide x then s!"acosh({x})" else s!"acos({x})") ++ m.swings.map Swing.toString
      let coef := if one then s!"{c}" else s!"({c})"
      let all := if c = 1 && !names.isEmpty then names else if names.isEmpty then [s!"{c}"] else coef :: names
      sgn ++ String.intercalate "·" all).foldl (· ++ ·) ""

instance : ToString Val := ⟨toString⟩

end Val
end LeanKernel
