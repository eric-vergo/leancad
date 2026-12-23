import LeanKernel.TightPoly

/-!
# Surfaces as recipes over the signs of their polynomials

The side of a surface such as the rim of an elliptic hole follows from the signs of several polynomials. This file writes such a
surface as a recipe over the sets where each of its polynomials is not positive. A cell in which some of the signs are open is then
one in which a recipe of smooth surfaces is measured, with as few cells as for any other.

## Main definitions

* `LeanKernel.Tight.Kind.tree`: the recipe for a kind of surface.
* `LeanKernel.Tight.opened`: a recipe over surfaces as one over the signs of all their polynomials.

## Tags

implicit surface, sign, decision tree
-/

namespace LeanKernel
namespace Tight

/-- How many polynomials tell the side of a surface of this kind. -/
def Kind.count : Kind → Nat
  | .plain => 1
  | .cone | .torus | .lemon | .wall => 2
  | .spun => 3
  | .husk _ => 4
  | .eave | .plate => 5
  | .lathe => 6
  | .bead _ => 7

/-- The recipe that has `a` where the polynomial with the number `i` is negative, and `b` where it is positive. -/
def Tree.fork (i : Nat) (a b : Tree) : Tree :=
  if a = b then a else ((Tree.lit i false).both' a).either' (b.but' (.lit i false))

/-- The recipe for a kind of surface over the numbers `at_` and up, where the signs of the polynomials with the numbers in `l` are
still open, and those with `neg` are negative, and those with `pos` positive. -/
def Kind.tree (k : Kind) (at_ : Nat) : List Nat → (Nat → Bool) → (Nat → Bool) → Tree
  | [], neg, pos => match k.known neg pos with | .decided x => .all x | _ => .all false
  | i :: l, neg, pos => match k.known neg pos with
    | .decided x => .all x
    | _ => Tree.fork (at_ + i) (k.tree at_ l (fun j => j == i || neg j) pos) (k.tree at_ l neg fun j => j == i || pos j)

/-- The numbers of the polynomials of a kind, that of the surface last, as its sign often doesn't matter. -/
def Kind.order (k : Kind) : List Nat := (List.range (k.count - 1)).map (· + 1) ++ [0]

/-- A recipe over surfaces of the kinds `kind i` as one over the signs of their polynomials, where that with the number `j` of the
surface `i` has the number `8 i + j`. -/
def Tree.opened (kind : Nat → Kind) : Tree → Tree
  | all x => all x
  | lit i flip =>
    let t := (kind i).tree (8 * i) (kind i).order (fun _ => false) fun _ => false
    if flip then (Tree.all true).but' t else t
  | both a b => (a.opened kind).both' (b.opened kind)
  | either a b => (a.opened kind).either' (b.opened kind)
  | but a b => (a.opened kind).but' (b.opened kind)

/-- A recipe over surfaces, with their polynomials, as one over the signs of all the polynomials. -/
def opened (tree : Tree) (sheets : Array Sheet) : Tree × Array (Option Sheet) :=
  (tree.opened fun i => (sheets[i]?.map (·.kind)).getD .plain,
    .ofFn (n := 8 * sheets.size) fun x => (sheets[x.val / 8]?.bind (·.polys[x.val % 8]?)).map fun p => ⟨.plain, [p]⟩)

end Tight
end LeanKernel
