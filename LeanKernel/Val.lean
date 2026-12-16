import LeanKernel.Integral

/-!
# Exact measures

In this file we define `Val`, an exact measure. It is a sum of exact numbers times powers of `π`, arc cosines, inverse
hyperbolic cosines for logarithms, and, where there is no closed form, the integrals that they come to.

## Main definitions

* `LeanKernel.Mono`: a product of a power of `π`, arc cosines and integrals.
* `LeanKernel.Val`: an exact measure.
* `LeanKernel.Val.enclose`: an enclosure of a measure that excludes zero.
* `LeanKernel.Val.isZero`: an exact test for zero.

## Tags

exact arithmetic, closed form, arc cosine, logarithm, zero test
-/

namespace LeanKernel

/-- `π^pow` times the arc cosines of `arcs`. Where the number is greater than 1, its factor is the inverse hyperbolic
cosine `ln (x + √(x² - 1))` instead. -/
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

/-- `acos x` is the arc cosine of `x`. Where the cosine is one of the known values, it is a fraction of `π`. -/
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

/-- `acosh x` is the inverse hyperbolic cosine of a number `x` from 1 up. The logarithm `ln y` is the inverse
hyperbolic cosine of `(y + 1 / y) / 2`. -/
def acosh (x : Surd) : Val := if x = 1 then 0 else ⟨[(⟨0, [x], []⟩, 1)]⟩

/-- `log x` is the logarithm of a positive number `x`. -/
def log (x : Surd) : Val :=
  let v := acosh ((x + x.inv) / 2)
  if Surd.lt x 1 then -v else v

/-- `wide x` holds when the element `x` of `arcs` stands for an inverse hyperbolic cosine. -/
def wide (x : Surd) : Bool := Surd.lt 1 x

def encloseTo (n : Nat) (a : Val) : Iv :=
  let turn : Iv := if n = Iv.bits then Iv.pi else Iv.piTo n
  a.terms.foldl (fun acc (m, c) =>
    let p := (List.range m.pow).foldl (fun (acc : Iv) _ => acc.mul turn n) (Iv.ofSurd c n)
    let p := m.swings.foldl (fun (acc : Iv) x => acc.mul (x.enclose n) n) p
    acc + m.arcs.foldl (fun (acc : Iv) x => acc.mul (if wide x then Iv.acosh (Iv.ofSurd x n) n else Iv.acos (Iv.ofSurd x n) n) n) p) (Iv.ofRat 0)

/-- `a.enclose` is an enclosure of `a` that excludes zero. Callers go by its sign, and a value that is almost zero, such
as that of a face that has shrunk almost to a point, is distinguished from zero only with more bits. If the enclosure
still contains zero, the value is taken to be zero. -/
def enclose (a : Val) : Iv :=
  let x := a.encloseTo Iv.bits
  if a.terms.isEmpty || !x.hasZero then x else
    (([3, 9] : List Nat).findSome? fun k =>
      let y := a.encloseTo (k * Iv.bits)
      if y.hasZero then none else some y).getD x

/-- `a.decimal? n` is `a` as a decimal with `n` places, within one unit in the last. Where the current bits don't
determine the places, we use more bits, since a decimal place is less than four bits. It is `none` where eight times as
many still don't determine them. -/
def decimal? (a : Val) (n : Nat) : Option String :=
  (a.enclose.decimal? n).orElse fun _ =>
    ([1, 2, 4, 8] : List Nat).findSome? fun k => (a.encloseTo (k * max Iv.bits (4 * n))).decimal? n

/-- `noTurn wide l` holds when `Σ n·acos(x) + k·π` is zero, with `n` and `k` rational, and `π` where there is no
cosine. Scaled until the coefficients are integers, the unit complex numbers `x + i√(1 - x²)`, each raised to its `n`,
multiply to `(-1)^k` exactly when the sum is a whole number of full turns. The sum is zero turns, and no other number of
turns, when it lies within less than one turn of zero. The same holds for inverse hyperbolic cosines (`wide`), using
`x + j√(x² - 1)` with `j² = 1`, whose product is 1 only at zero. -/
def noTurn (wide : Bool) (l : List (Option Surd × Rat)) : Bool :=
  let den := l.foldl (fun (d : Nat) t => d.lcm t.2.den) 1
  let whole := l.map fun (x, q) => (x, (q * den).num)
  let part := whole.foldl (fun g t => g.gcd t.2.natAbs) 0
  let whole := whole.map fun (x, n) => (x, n / part)
  let times := fun (a b : Surd × Surd) => ((if wide then a.1 * b.1 + a.2 * b.2 else a.1 * b.1 - a.2 * b.2), a.1 * b.2 + a.2 * b.1)
  let turn := whole.foldlM (init := ((1, 0) : Surd × Surd)) fun z (x, n) => do
    let one ← match x with
      | none => some ((-1, 0) : Surd × Surd)
      | some x => (if wide then x * x - 1 else 1 - x * x).root?.map (x, ·)
    let one := if n < 0 then (one.1, -one.2) else one
    return times z ((Nat.toDigits 2 n.natAbs).foldl (fun z bit => let z := times z z; if bit = '1' then times z one else z) (1, 0))
  let sum := sum (whole.map fun (x, n) => ⟨[(⟨if x.isNone then 1 else 0, x.toList, []⟩, Surd.ofRat n)]⟩)
  let at_ := sum.encloseTo Iv.bits
  turn == some (1, 0) && (wide || at_.hasZero && at_.hi - at_.lo < 2 * Iv.pi.lo)

/-- `a.isZero` holds when `a` is zero. This is decided exactly, so it never holds for a value that is only close to
zero. Arc cosines are combined with `π`, as in `acos(1/3) + acos(-1/3) - π`. Where that would need a root that is not a
sum of roots or of their products, `isZero` is false. -/
def isZero (a : Val) : Bool :=
  -- The terms multiplying one integral and those multiplying another must each sum to zero on their own. We do not
  -- consider that two of them, or a few, may be related.
  (a.terms.map (·.1.swings)).eraseDups.all fun own =>
  let a : Val := ⟨a.terms.filter (·.1.swings = own)⟩
  -- A power of `π` is grouped with the arc cosines of one power less. A plain number is grouped with neither.
  a.terms.all (fun (m, _) => m.arcs.length ≤ 1) &&
  let l := a.terms.map fun (m, c) => (m.pow + m.arcs.length, m.arcs.head?, c)
  (l.map (·.1)).eraseDups.all fun p =>
    let l := l.filter (·.1 = p)
    if l.all fun (_, x, _) => x.isNone then (l.foldl (fun (s : Surd) t => s + t.2.2) 0).isZero else
    -- The terms multiplying one root, and those multiplying another, each sum to zero on their own.
    (l.flatMap fun (_, _, c) => c.parts.map (·.1)).eraseDups.all fun m =>
      let l := l.filterMap fun (_, x, c) => (c.parts.lookup m).map (x, ·)
      -- Arc cosines and logarithms each sum to zero on their own.
      let (up, round) := l.partition fun (x, _) => x.any wide
      (up.isEmpty || noTurn true up) && (round.isEmpty || noTurn false round)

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
