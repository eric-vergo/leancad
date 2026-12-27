import LeanKernel.FoundAgain
import Proofs.Same

/-!
# Faces and edges found again

In this file we say what `Brep.facesAgain` and `Brep.edgesAgain` find in a changed part, and what the pick that is written for it means.
A place is found exactly where one face or edge there, and no other, is the same as the one of before, and that one is the same as no
other one of before. Two sides of the surfaces of a boundary are never both the same as one side of another boundary, where no surface
is listed twice.

What `Brep.sameFace` says of the points of the two faces is not proved here.

## Main definitions

* `LeanKernel.IsOnly`: two things of two lists that are the same, and the same as no other one.

## Main statements

* `LeanKernel.Spec.foundAgain`: what is found.
* `LeanKernel.Spec.foundPick`: the pick that is written means just what was found.
* `LeanKernel.Spec.foundLeft`: what a pick no longer means.
* `LeanKernel.Spec.sameRelation`: `Surf.same` is symmetric and transitive, with the ways that the surfaces face.
* `LeanKernel.Spec.sameSideUnique`: a side of a surface is the same as at most one of another boundary, and the other way.

Each is a `Prop`, proved by the theorem named after it with `_holds`.

## Tags

face, edge, pick, search, surface equality
-/

namespace LeanKernel

/-- The thing at the place `k` of `old` and the one at the place `j` of `new` are the same by `same`, and neither is the same as another
one in the other list. -/
def IsOnly {α : Type} (same : α → α → Bool) (old new : List α) (k j : ℕ) : Prop :=
  ∃ x y, old[k]? = some x ∧ new[j]? = some y ∧ same x y ∧
    (∀ j' y', new[j']? = some y' → same x y' → j' = j) ∧ ∀ k' x', old[k']? = some x' → same x' y → k' = k

namespace Spec

/-- The search gives a place for each place asked for exactly where both boundaries are better than approximate and the two things are
the same, and the same as no other. -/
def foundAgain : Prop := ∀ (b c : Brep) (l js : List ℕ),
  let known := b.exactness ≠ .approximate ∧ c.exactness ≠ .approximate
  (b.facesAgain c l = .ok js ↔ known ∧ List.Forall₂ (IsOnly (b.sameFace c) b.faceSides c.faceSides) l js) ∧
  (b.facesKept c l = .ok js ↔ known ∧ List.Forall₂ (IsOnly (b.sharesStrip c) b.faceSides c.faceSides) l js) ∧
  (b.edgesAgain c l = .ok js ↔ known ∧ List.Forall₂ (IsOnly (Edge.again b c) b.edges c.edges) l js)

/-- A pick that is written means just the faces or edges that were found, by the search for picks that a recipe uses. It is of the
same kind as the old pick and asks for as many. -/
def foundPick : Prop := ∀ (b c : Brep) (t : Solid) (l : List ℕ),
  (∀ a also n q keeps, b.facePickAgain c t (.face a also n) l keeps = .ok q → (∃ a' also', q = .face a' also' n) ∧
    ∃ js js', (if keeps then b.facesKept c l else b.facesAgain c l) = .ok js ∧ c.pickFaces t [q] = .ok js' ∧ ∀ j, j ∈ js' ↔ j ∈ js) ∧
  (∀ p q, b.edgePickAgain c t p l = .ok q → (∀ a n, p = .around a n → ∃ a', q = .around a' n) ∧
    ∃ js js', b.edgesAgain c l = .ok js ∧ c.pickEdges t [q] = .ok js' ∧ ∀ j, j ∈ js' ↔ j ∈ js)

/-- A face or an edge is left by a pick exactly where the old one is found and is not one of those that the pick means now. -/
def foundLeft : Prop := ∀ (b c : Brep) (l now : List ℕ) (k j : ℕ),
  ((k, j) ∈ b.facesLeft c l now ↔ k ∈ l ∧ j ∉ now ∧ b.facesAgain c [k] = .ok [j]) ∧
  ((k, j) ∈ b.edgesLeft c l now ↔ k ∈ l ∧ j ∉ now ∧ b.edgesAgain c [k] = .ok [j])

/-- Equality of surfaces is symmetric and transitive. Where two surfaces are found equal to a third one, they are found equal, and
they face the same way where both face as the third one or neither does. The numbers of the surfaces are taken to be fit. -/
def sameRelation : Prop := ∀ r s t : Surf, r.Fit → s.Fit → t.Fit → ∀ x y,
  (r.same s = some x → s.same r = some x) ∧ (r.same s = some x → s.same t = some y → r.same t = some (x != y))

/-- Where no surface is listed twice in either boundary, a side of a surface of one is the same as at most one of the other. So a face
is the same as at most one face, and shares a strip with at most one, and no search is refused for two of them. -/
def sameSideUnique : Prop := ∀ b c : Brep, (∀ s ∈ b.surfs, s.Fit) → (∀ s ∈ c.surfs, s.Fit) →
  b.surfs.Pairwise (fun s t => s.same t = none) → c.surfs.Pairwise (fun s t => s.same t = none) →
  ∀ i j i' j', b.sameSide c i j → b.sameSide c i' j' → (i = i' ↔ j = j')

end Spec
end LeanKernel
