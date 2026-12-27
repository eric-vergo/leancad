import LeanKernel.Copies
import Proofs.Numbered

/-!
# Recipes that are shown to be the same

`Pattern.alike` compares two recipes part by part. In this file we prove that recipes which it finds the same have the same points, those of
their surfaces included. It rests on `Surf.same` for planes, spheres, cylinders, cones, tori and elliptic
cylinders, which is proved right for them, and on equal numbers for a surface of another kind.

## Main statements

* `LeanKernel.Surf.alike_spec`: surfaces that are found alike have each point on the same side.
* `LeanKernel.joined_spec`: a recipe is the union, or the intersection, of its parts.
* `LeanKernel.alike_spec`: recipes that are found alike have the same points.

## Tags

recipe, normal form, union, intersection, symmetry
-/

open Set

namespace LeanKernel

theorem Surf.alike_spec {s t : Surf} (hs : s.Fit) (ht : t.Fit) (h : s.alike t = true) (p : V3 ℝ) : s.sideAt p = t.sideAt p := by
  unfold Surf.alike at h
  split at h
  case h_7 => rw [of_decide_eq_true h]
  all_goals
    have h := eq_of_beq h
    cases t <;> try (simp [Surf.same] at h; done)
  · have := same_plane hs.1 ht.1 hs.2 ht.2 h p; simpa using this.symm
  · exact (same_sphere hs.1 ht.1 hs.2 ht.2 h p).2.symm
  · exact (same_cyl hs.1 ht.1 hs.2.1 ht.2.1 hs.2.2 ht.2.2 h p).2.symm
  · exact (same_cone hs.1 ht.1 hs.2.1 ht.2.1 hs.2.2 ht.2.2 h p).2.symm
  · exact (same_torus hs.1 ht.1 hs.2.1 ht.2.1 hs.2.2.1 ht.2.2.1 hs.2.2.2 ht.2.2.2 h p).2.symm
  · exact (same_tube hs.1 ht.1 hs.2.1 ht.2.1 hs.2.2 ht.2.2 h p).2.symm

/-- The point `p` is in the recipe, or outside it where its outside is meant. -/
def Meant (x : Bool × Solid) (p : Space) : Prop := (p ∈ x.2.points) ↔ x.1 = false

/-- What the parts `l` are together: their union or their intersection. -/
def Together (any : Bool) (l : List (Bool × Solid)) (p : Space) : Prop :=
  if any then ∃ x ∈ l, Meant x p else ∀ x ∈ l, Meant x p

theorem together_append {any : Bool} {l m : List (Bool × Solid)} {p : Space} :
    Together any (l ++ m) p ↔ if any then Together any l p ∨ Together any m p else Together any l p ∧ Together any m p := by
  cases any <;> simp [Together, or_and_right, exists_or, or_imp, forall_and]

theorem together_one {any : Bool} {x : Bool × Solid} {p : Space} : Together any [x] p ↔ Meant x p := by
  cases any <;> simp [Together]

theorem joined_spec (p : Space) : ∀ (s : Solid) (any out : Bool), Together any (s.joined any out) p ↔ Meant (out, s) p
  | .union a b, any, out => by
    have ha := joined_spec p a any out
    have hb := joined_spec p b any out
    unfold Solid.joined
    split
    · exact together_one
    · rw [together_append, ha, hb]
      cases any <;> cases out <;> simp_all [Meant, Solid.points]
  | .inter a b, any, out => by
    have ha := joined_spec p a any out
    have hb := joined_spec p b any out
    unfold Solid.joined
    split
    · rw [together_append, ha, hb]
      cases any <;> cases out <;> simp_all [Meant, Solid.points]; tauto
    · exact together_one
  | .diff a b, any, out => by
    have ha := joined_spec p a any out
    have hb := joined_spec p b any !out
    unfold Solid.joined
    split
    · rw [together_append, ha, hb]
      cases any <;> cases out <;> simp_all [Meant, Solid.points]; tauto
    · exact together_one
  | .prim sides box, any, out => by
    unfold Solid.joined
    split
    · next h =>
      obtain rfl := eq_of_beq h
      have one : ∀ x : Surf × Bool, Meant (any, .prim [x] none) p ↔ ((if x.2 then p ∉ x.1.points else p ∈ x.1.points) ↔ any = false) :=
        fun x => by simp [Meant, Solid.points]
      unfold Together
      simp only [List.mem_map, exists_exists_and_eq_and, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, one]
      cases any
      · simp [Meant, Solid.points]
      · simp only [Meant, Solid.points, mem_ofPred_eq, ite_true, Bool.true_eq_false, iff_false, not_forall, exists_prop]
    · exact together_one
  | .refused _, any, out => together_one
  | .note _ s, any, out => joined_spec p s any out

theorem fit_joined : ∀ {s : Solid} {any out : Bool}, s.Fit → ∀ x ∈ s.joined any out, x.2.Fit := by
  intro s
  induction s with
  | union a b iha ihb | inter a b iha ihb | diff a b iha ihb =>
    intro any out hs x hx
    unfold Solid.joined at hx
    split at hx <;> simp only [List.mem_append, List.mem_singleton] at hx
    all_goals first
      | (subst hx; exact hs)
      | (rcases hx with hx | hx; exacts [iha hs.1 x hx, ihb hs.2 x hx])
  | prim sides box =>
    intro any out hs x hx
    unfold Solid.joined at hx
    split at hx
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      intro z hz
      exact List.mem_singleton.1 hz ▸ hs y hy
    · exact List.mem_singleton.1 hx ▸ hs
  | refused e => intro any out hs x hx; exact List.mem_singleton.1 hx ▸ hs
  | note n s ih => intro any out hs x hx; exact ih hs x hx

/-- What `Pattern.alike` finds of two lists: each member of the one is matched to one of the other. -/
theorem matched {X : Type} {f : X → X → Bool} {R : X → X → Prop} {l m : List X} {found : List ℕ}
    (hR : ∀ x ∈ l, ∀ y ∈ m, f x y = true → R x y) (hf : (l.mapM fun x => m.findIdx? (f x)) = some found)
    (h : (m.zipIdx.all fun (y, i) => found.contains i || l.any (f · y)) = true) :
    (∀ x ∈ l, ∃ y ∈ m, R x y) ∧ ∀ y ∈ m, ∃ x ∈ l, R x y := by
  have F := Solid.forall₂_mem (Solid.forall₂_of_mapM hf)
  have there : ∀ {x i}, m.findIdx? (f x) = some i → ∃ y, m[i]? = some y ∧ f x y = true := by
    intro x i e
    obtain ⟨hi, k, _⟩ := List.findIdx?_eq_some_iff_getElem.1 e
    exact ⟨_, List.getElem?_eq_getElem hi, k⟩
  refine ⟨fun x hx => ?_, fun y hy => ?_⟩
  · obtain ⟨i, _, e⟩ := F.1 x hx
    obtain ⟨y, hy, k⟩ := there e
    exact ⟨y, List.mem_of_getElem? hy, hR x hx y (List.mem_of_getElem? hy) k⟩
  · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hy
    have := List.all_eq_true.1 h (y, i) (List.mem_zipIdx_iff_getElem?.2 hi)
    simp only [Bool.or_eq_true, List.contains_iff_mem, List.any_eq_true] at this
    rcases this with k | ⟨x, hx, k⟩
    · obtain ⟨x, hx, e⟩ := F.2 i k
      obtain ⟨z, hz, k⟩ := there e
      cases hi.symm.trans hz
      exact ⟨x, hx, hR x hx y hy k⟩
    · exact ⟨x, hx, hR x hx y hy k⟩

theorem together_congr {any : Bool} {l m : List (Bool × Solid)} {p : Space} (L : ∀ x ∈ l, ∃ y ∈ m, (Meant x p ↔ Meant y p))
    (M : ∀ y ∈ m, ∃ x ∈ l, (Meant x p ↔ Meant y p)) : Together any l p ↔ Together any m p := by
  unfold Together
  split
  · exact ⟨fun ⟨x, hx, k⟩ => let ⟨y, hy, e⟩ := L x hx; ⟨y, hy, e.1 k⟩, fun ⟨y, hy, k⟩ => let ⟨x, hx, e⟩ := M y hy; ⟨x, hx, e.2 k⟩⟩
  · exact ⟨fun k y hy => let ⟨x, hx, e⟩ := M y hy; e.1 (k x hx), fun k x hx => let ⟨y, hy, e⟩ := L x hx; e.2 (k y hy)⟩

theorem alike_spec (p : Space) : ∀ {n : ℕ} {x y : Bool × Solid}, x.2.Fit → y.2.Fit → Pattern.alike n x y = true →
    (Meant x p ↔ Meant y p)
  | 0, _, _, _, _, h => by simp [Pattern.alike] at h
  | n + 1, (out, a), (out', b), ha, hb, h => by
    unfold Pattern.alike at h
    split at h
    · next s flip _ t flip' _ =>
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      have e := Surf.alike_spec (ha _ List.mem_cons_self) (hb _ List.mem_cons_self) h.1 (coords p)
      have k := h.2
      have sign : ∀ x : SignType, x ≤ 0 ↔ ¬x = 1 := by decide
      cases flip <;> cases out <;> cases flip' <;> cases out' <;> simp_all [Meant, Solid.points, Surf.points]
    · simp at h
    · dsimp only at h
      split at h
      · simp at h
      · next found hf =>
        obtain ⟨L, M⟩ := matched (R := fun x y => Meant x p ↔ Meant y p)
          (fun x hx y hy k => alike_spec p (fit_joined ha x hx) (fit_joined hb y hy) k) hf h
        exact (joined_spec p a _ out).symm.trans ((together_congr L M).trans (joined_spec p b _ out'))

end LeanKernel
