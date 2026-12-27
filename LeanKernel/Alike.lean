import LeanKernel.Brep

/-!
# Two recipes compared

Whether two recipes are shown to have the same points, by the sides of their surfaces: the recipes are read as rules over
one table of surfaces, and the sides are chosen one by one until the rules agree. A choice that no point can have is left
out. For recipes of planes, the comparison is proved right in `proofs/Proofs/Alike.lean`.
-/

namespace LeanKernel

/-- `r.asks within` is a surface whose side the rule `r` needs, where the sides that `within` tells leave it undecided. -/
def Rule.asks (within : Nat → Option Bool) : Rule → Option Nat
  | .lit i _ => if (within i).isNone then some i else none
  | .all l => (l.find? fun (i, _) => (within i).isNone).map (·.1)
  | .or a b | .and a b | .but a b =>
    if (Brep.tell within a).isNone then a.asks within else b.asks within

namespace Solid

/-- `tighter r rows` is the open half-spaces `r :: rows`, without those of `rows` that hold all of `r`, as they have its
normal and no smaller bound. -/
def tighter (r : P3 × Surd) (rows : List (P3 × Surd)) : List (P3 × Surd) :=
  r :: rows.filter fun (n, d) => !(n == r.1 && r.2.le d)

/-- Which sides of numbered surfaces are taken, and the open half-spaces that the sides of the planes among them are. -/
abbrev Taken := Array (Option Bool) × List (P3 × Surd)

/-- `taken planes at_ i v` is `at_` with the side `v` of the surface numbered `i`, inside it or not, or `none` where no
point has it with the sides taken before. Only the sides of planes are compared so, by `planes`, which has their normals and bounds. -/
def taken (planes : Array (Option (P3 × Surd))) (at_ : Taken) (i : Nat) (v : Bool) : Option Taken :=
  let known := at_.1.setIfInBounds i (some v)
  match (planes[i]?).join with
  | none => some (known, at_.2)
  | some (n, d) =>
    let rows := tighter (if v then (n, d) else (-n, -d)) at_.2
    if feasible rows (strict := true) then some (known, rows) else none

/-- `alikeGo planes but a b fuel left at_` is whether the rules `a` and `b` agree at every point that `but` does not hold and
that has the sides `at_`. It takes both sides of a surface that the rules still ask about, and leaves a side out where no
point has it (`taken`). The answer is how many of the `left` steps remain, or the sides where the rules do not agree, or
`none` where the steps run out. -/
def alikeGo (planes : Array (Option (P3 × Surd))) (but a b : Rule) : Nat → Nat → Taken → Except (Option Taken) Nat
  | 0, _, _ | _, 0, _ => .error none
  | fuel + 1, left + 1, at_ =>
    let within := fun i => (at_.1[i]?).join
    let (x, y, z) := (Brep.tell within a, Brep.tell within b, Brep.tell within but)
    if z == some true || (x.isSome && x == y) then .ok left else
      match if x.isNone then a.asks within else if y.isNone then b.asks within else if z.isNone then but.asks within else none with
      | none => .error (some at_)
      | some i =>
        let turn : Nat → Bool → Except (Option Taken) Nat := fun left v => match taken planes at_ i v with
          | none => .ok left
          | some at_ => alikeGo planes but a b fuel left at_
        match turn left true with
        | .ok left => turn left false
        | .error e => .error e

/-- The recipe with every point. -/
def everything : Solid := prim [] none

/-- The recipe with no point. -/
def nothing : Solid := diff everything everything

/-- `s.unlike t but` is `ok` where the recipe `t`, written with surfaces of `s` alone, is shown to have the points that `s` has, off
those surfaces and outside the parts `but`. Those are written with the same surfaces, each a list of sides as `prim` takes
it. It is shown by at most `budget` choices of a side (`alikeGo`). Otherwise it is a region where they are found to differ,
as whether it is inside a surface of theirs, or `none` where none is found. Of curved surfaces it is not known which
sides meet, so the region may be empty there. -/
def unlike (s t : Solid) (but : List (List (Surf × Bool)) := []) (budget : Nat := 100000) :
    Except (Option (Surf → Option Bool)) Unit :=
  let own := fun (f : Surf) => s.surfsOf.any fun g => decide (g = f)
  let but := but.foldl (fun x l => union x (prim l none)) nothing
  if !(t.no.isNone && but.no.isNone && t.surfsOf.all own && but.surfsOf.all own) then .error none else
    let (tab, a) := s.number none []
    let (tab, b) := t.number none tab
    let (tab, but) := but.number none tab
    let planes := (tab.map fun (f, _) => match f with | .plane n d => some (n, d) | _ => none).toArray
    match alikeGo planes but a b (tab.length + 1) budget (Array.replicate tab.length none, []) with
    | .ok _ => .ok ()
    | .error none => .error none
    | .error (some at_) =>
      -- Of a surface that did not matter, a side is taken that has points with the others.
      let (known, _) := (List.range tab.length).foldl (init := at_) fun at_ i =>
        if ((at_.1[i]?).join).isSome then at_ else ((taken planes at_ i true).or (taken planes at_ i false)).getD at_
      .error (some fun f => (tab.zipIdx).findSome? fun ((t, _), i) => do
        let turned ← f.same t
        return (← (known[i]?).join) != turned)

/-- `s.alike t but` is whether `s` and `t` are shown to have the same points off the surfaces of `s`, outside the parts `but`
(`unlike`). -/
def alike (s t : Solid) (but : List (List (Surf × Bool)) := []) (budget : Nat := 100000) : Bool :=
  (s.unlike t but budget).isOk

end Solid
end LeanKernel
