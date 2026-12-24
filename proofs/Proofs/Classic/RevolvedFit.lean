import Proofs.ArcTurned

/-!
# The numbers of a revolved outline

In this file we prove that the recipe that `Solid.revolvePath` gives for an outline of segments and circular arcs is made of
well-formed numbers where the outline is. So what is proved of placed recipes holds for it.

## Main statements

* `LeanKernel.Solid.fit_revolvePath`: the statement above.

## Tags

solid of revolution, well-formed recipe
-/

namespace LeanKernel

open Planar Spec
open Solid (Leg P2 Cap)

namespace Solid

theorem fit_unions : ∀ {l : List Solid}, (∀ s ∈ l, s.Fit) → (unions l).Fit
  | [], _ => by
    simp only [unions, Solid.Fit, List.forall_mem_cons, Surf.Fit, V3.Fit, vec]
    exact ⟨⟨⟨Surd.fit_ofRat 0, Surd.fit_ofRat 0, Surd.fit_ofRat 1⟩, Surd.fit_ofRat 0⟩,
      ⟨⟨Surd.fit_ofRat 0, Surd.fit_ofRat 0, (Surd.neg_fit (Surd.fit_ofRat 1)).1⟩, (Surd.neg_fit (Surd.fit_ofRat 1)).1⟩, by simp⟩
  | [a], h => h a (List.mem_singleton_self a)
  | a :: b :: l, h => ⟨h a List.mem_cons_self, fit_unions fun s m => h s (List.mem_cons_of_mem _ m)⟩

theorem fit_cuts : ∀ {l : List Solid} {a : Solid}, a.Fit → (∀ s ∈ l, s.Fit) → (cuts a l).Fit
  | [], _, h, _ => h
  | b :: l, a, h, k => fit_cuts (l := l) (a := a \ b) (And.intro h (k b List.mem_cons_self)) fun s m => k s (List.mem_cons_of_mem _ m)

theorem fit_odd : ∀ {n : ℕ} {l : List Solid}, (∀ s ∈ l, s.Fit) → (odd n l).Fit
  | 0, _, h => fit_unions h
  | n + 1, l, h => by
    unfold odd
    split_ifs
    · exact fit_unions h
    · have a := fit_odd (n := n) fun s m => h s (List.mem_of_mem_take (i := l.length / 2) m)
      have b := fit_odd (n := n) fun s m => h s (List.mem_of_mem_drop (i := l.length / 2) m)
      exact ⟨⟨a, b⟩, b, a⟩

theorem fit_turnedSide {a b : P2} (fa : FitP a) (fb : FitP b) {s : Surf × Bool} (h : turnedSide a b = some s) : s.1.Fit := by
  have z : (0 : Surd).Fit := Surd.fit_ofRat 0
  have o : (1 : Surd).Fit := Surd.fit_ofRat 1
  have fα := (Surd.sub_fit fb.2 fa.2).1
  have fβ := (Surd.sub_fit fa.1 fb.1).1
  have fγ := (Surd.add_fit (Surd.mul_fit fα fa.1).1 (Surd.mul_fit fβ fa.2).1).1
  have fk := (Surd.div_spec fβ fα).1
  unfold turnedSide at h
  dsimp only at h
  split_ifs at h
  · obtain rfl := Option.some.inj h; exact ⟨⟨z, z, fβ⟩, fγ⟩
  · obtain rfl := Option.some.inj h; exact ⟨⟨z, z, z⟩, ⟨z, z, o⟩, (Surd.mul_fit fa.1 fa.1).1⟩
  · obtain rfl := Option.some.inj h
    exact ⟨⟨z, z, (Surd.div_spec fγ fβ).1⟩, ⟨z, z, (Surd.neg_fit fk).1⟩, (Surd.mul_fit fk fk).1⟩

theorem fit_revolvedPart {part : List P2} (f : ∀ p ∈ part, FitP p) (box : Option Box) : (revolvedPart part box).Fit := by
  intro s m
  obtain ⟨⟨a, b⟩, ms, e⟩ := List.mem_filterMap.1 m
  have k := mem_of_mem_sides ms
  exact fit_turnedSide (f a k.1) (f b k.2) e

end Solid

section

variable {start : P2} {legs : List Leg} (fs : FitP start) (fl : ∀ l ∈ legs, legFit l) (ar : ∀ l ∈ legs, IsArc l)
include fs fl ar

theorem Planar.fit_within {flat : List P2 → Solid} {round : Cap → Solid} (hflat : ∀ part, (∀ p ∈ part, FitP p) → (flat part).Fit)
    (hround : ∀ a c t b, (a, .arc c t b) ∈ Leg.pieces start legs → (round (arcCap a c t b)).Fit) :
    (Solid.within start legs flat round).Fit := by
  have fC := fit_cornersOf fs fl
  have caps : ∀ y ∈ capsOf (Leg.pieces start legs), (round y.2.2).Fit := fun ⟨i, t, cap⟩ my => by
    obtain ⟨x, hx, e⟩ := mem_capsOf.1 my
    have mx := List.mem_of_getElem? hx
    obtain ⟨a, c, b, rfl, rfl⟩ := capMark_arc (isArc_pieces ar x mx) e
    exact hround a c t b mx
  rw [within_eq]
  split_ifs
  · refine Solid.fit_cuts (Solid.fit_unions fun s m => ?_) fun s m => ?_
    · rcases List.mem_append.1 m with m | m
      · obtain ⟨part, mp, rfl⟩ := List.mem_map.1 m
        exact hflat part (solidParts_spec (fun p m => fC p (mem_of_mem_ccw m)) part mp).1
      · obtain ⟨y, my, rfl⟩ := List.mem_map.1 m
        exact caps y (List.mem_filter.1 my).1
    · obtain ⟨y, my, rfl⟩ := List.mem_map.1 m
      exact caps y (List.mem_filter.1 my).1
  · refine Solid.fit_odd fun s m => ?_
    rcases List.mem_append.1 m with m | m
    · obtain ⟨t, mt, rfl⟩ := List.mem_map.1 m
      obtain ⟨a, b, c, rfl, ⟨ma, mb, mc⟩, -⟩ := fan_spec fC t mt
      refine hflat _ fun p m => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at m
      rcases m with rfl | rfl | rfl
      exacts [fC _ ma, fC _ mb, fC _ mc]
    · obtain ⟨y, my, rfl⟩ := List.mem_map.1 m
      exact caps y my

/-- The recipe of a revolved outline of segments and circular arcs has well-formed numbers where the outline has. -/
theorem Solid.fit_revolvePath {s : Solid} (ok : Solid.revolvePath start legs = .ok s) : s.Fit := by
  obtain ⟨h, -, -, box, box', more, surf, rfl, hsurf⟩ := revolvePath_eq ok
  refine fit_within fs fl ar (fun part f => fit_revolvedPart f _) fun a c t b m => ?_
  have z : (0 : Surd).Fit := Surd.fit_ofRat 0
  have o : (1 : Surd).Fit := Surd.fit_ofRat 1
  obtain ⟨fa, fc1, fc2, fb⟩ := fit_pieces fs fl _ m
  have d1 := (Surd.sub_fit fa.1 fc1).1
  have d2 := (Surd.sub_fit fa.2 fc2).1
  have r2 := (Surd.add_fit (Surd.mul_fit d1 d1).1 (Surd.mul_fit d2 d2).1).1
  obtain ⟨g1, g2⟩ := fit_arcCap (ccw := t) fa ⟨fc1, fc2, fb⟩
  rw [(hsurf a c t b).1, (hsurf a c t b).2]
  unfold revolvedCap
  split
  · rename_i f hf
    intro x mx
    rw [List.append_nil] at mx
    rcases List.mem_cons.1 mx with rfl | mx
    · split_ifs at hf
      · obtain rfl := Except.ok.inj hf; exact ⟨⟨z, z, fc2⟩, r2⟩
      · cases e : rootOf "an arc's radius" ((a.1 - c.1) * (a.1 - c.1) + (a.2 - c.2) * (a.2 - c.2)) with
        | error w => rw [e] at hf; cases hf
        | ok r =>
          rw [e] at hf
          obtain rfl := Except.ok.inj hf
          exact ⟨⟨z, z, fc2⟩, ⟨z, z, o⟩, fc1, (rootOf_spec r2 e).1⟩
    · split_ifs at mx
      · cases mx
      · exact Solid.fit_turnedSide g1 g2 (Option.mem_toList.1 mx)
  · trivial

end

end LeanKernel
