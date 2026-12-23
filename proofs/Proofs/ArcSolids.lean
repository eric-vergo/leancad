import Proofs.ArcSide
import Proofs.Within

/-!
# Extruded outlines with arcs

In this file we prove that the regularized point set of an outline of segments and circular arcs that
`Solid.extrudePath` accepts is the points over the region that the outline encloses, between the two heights
(`Spec.extrudeArcs`).

## Main statements

* `LeanKernel.Spec.extrudeArcs_holds`: the statement above.
* `LeanKernel.Planar.region_eq`: the region of an outline, as the statements have it, from its sides as the kernel reads
  them.
* `LeanKernel.Planar.closure_interior_of_thin`: a set that is an open set but for a thin set has the closure of the open
  set for its regularization.

## Tags

extrusion, circular arc, regularized set
-/

open Set Filter Topology

namespace LeanKernel.Planar

open Spec
open Solid (Leg P2 Cap)

/-! ### Thin sets and closures -/

/-- A set that has, off a thin set, the points of an open set, and no point off its closure, has that closure for the
closure of its interior. -/
theorem closure_interior_of_thin {X : Type*} [TopologicalSpace X] {U A N : Set X} (hU : IsOpen U) (hN : Thin N)
    (h1 : ∀ x ∉ N, x ∈ U → x ∈ A) (h2 : ∀ x ∉ N, x ∈ A → x ∈ closure U) : closure (interior A) = closure U := by
  have off : ∀ {V : Set X}, IsOpen V → V ⊆ closure (V ∩ Nᶜ) := fun {V} hV => hN.dense.open_subset_closure_inter hV
  refine subset_antisymm (closure_minimal ?_ isClosed_closure) (closure_minimal ?_ isClosed_closure)
  · exact (off isOpen_interior).trans (closure_minimal (fun x hx => h2 x hx.2 (interior_subset hx.1)) isClosed_closure)
  · exact (off hU).trans (closure_mono (interior_maximal (fun x hx => h1 x hx.2 hx.1)
      (hU.inter hN.closed.isOpen_compl)))

/-- What a map puts in a thin set of the plane is thin, where the map can be undone near each value, beside it. -/
theorem Thin.preimage {N : Set (ℝ × ℝ)} (hN : Thin N) {X : Type*} [TopologicalSpace X] {π : X → ℝ × ℝ}
    (hπ : Continuous π) (h : ∀ x, ∃ L : ℝ × ℝ → X, Continuous L ∧ L (π x) = x ∧
      ∃ U : Set (ℝ × ℝ), IsOpen U ∧ π x ∈ closure U ∧ ∀ p ∈ U, π (L p) = p) : Thin (π ⁻¹' N) := by
  refine ⟨hN.closed.preimage hπ, fun x => mem_closure_iff.2 fun V hV m => ?_⟩
  obtain ⟨L, hL, e, U, hU, k, inv⟩ := h x
  obtain ⟨p, hp, q, n⟩ := hN.exists_of_mem_closure hU k (hL.continuousAt.eventually_mem (hV.mem_nhds (e.symm ▸ m)))
  exact ⟨L p, q, fun j => n (by rwa [mem_preimage, inv p hp] at j)⟩

/-- The point below a point of space. -/
def below (x : Space) : ℝ × ℝ := (x 0, x 1)

theorem continuous_below : Continuous below := by unfold below; fun_prop

theorem Thin.below {N : Set (ℝ × ℝ)} (hN : Thin N) : Thin (below ⁻¹' N) :=
  hN.preimage continuous_below fun x => ⟨fun p => spot p.1 p.2 (x 2), continuous_spot (by fun_prop) (by fun_prop)
    (by fun_prop), spot_eta x, univ, isOpen_univ, by simp, fun _ _ => rfl⟩

/-- The points over the closure of a set, between two heights with their ends, are the closure of those over the set
strictly between the heights. -/
theorem closure_prism {U : Set (ℝ × ℝ)} {lo hi : ℝ} (lt : lo < hi) :
    closure {x : Space | below x ∈ U ∧ x 2 ∈ Ioo lo hi} = {x | below x ∈ closure U ∧ lo ≤ x 2 ∧ x 2 ≤ hi} := by
  have c1 : Continuous fun x : Space => x 2 := by fun_prop
  refine subset_antisymm (closure_minimal (fun x hx => ⟨subset_closure hx.1, hx.2.1.le, hx.2.2.le⟩)
    ((isClosed_closure.preimage continuous_below).inter (isClosed_Icc.preimage c1))) fun x hx => ?_
  have Lc : Continuous fun q : (ℝ × ℝ) × ℝ => spot q.1.1 q.1.2 q.2 :=
    continuous_spot (by fun_prop) (by fun_prop) (by fun_prop)
  have m : (below x, x 2) ∈ closure (U ×ˢ Ioo lo hi) := by
    rw [closure_prod_eq, closure_Ioo lt.ne]
    exact hx
  rw [← spot_eta x]
  refine closure_mono ?_ (image_closure_subset_closure_image Lc (mem_image_of_mem _ m))
  rintro _ ⟨q, hq, rfl⟩
  exact hq

/-! ### The region of an outline -/

/-- The points of legs in their order are those of the legs that the kernel does not leave out, and the two ends. -/
theorem points_filter : ∀ {L : List (P2 × Leg)} {p q : ℝ × ℝ}, (∀ x ∈ L, FitP x.1 ∧ legFit x.2) →
    (∀ x ∈ L, long x = true → pt2 x.2.stop ∈ legPoints (pt2 x.1) x.2) → Linked p L q →
    (⋃ x ∈ L, legPoints (pt2 x.1) x.2) ∪ {p, q} = (⋃ x ∈ L.filter long, legPoints (pt2 x.1) x.2) ∪ {p, q}
  | [], _, _, _, _, _ => rfl
  | (a, l) :: L, p, q, fit, st, h => by
    have ih := points_filter (fun x m => fit x (List.mem_cons_of_mem _ m)) (fun x m => st x (List.mem_cons_of_mem _ m)) h.2
    by_cases k : long (a, l) = true
    · have s : pt2 l.stop ∈ legPoints (pt2 a) l := st _ (List.mem_cons_self ..) k
      rw [List.filter_cons_of_pos k]
      simp only [List.mem_cons, iUnion_iUnion_eq_or_left]
      have e : ∀ T : Set (ℝ × ℝ), legPoints (pt2 a) l ∪ T ∪ {p, q} =
          legPoints (pt2 a) l ∪ {p} ∪ (T ∪ {pt2 l.stop, q}) := fun T => by
        ext z
        simp only [mem_union, mem_insert_iff, mem_singleton_iff]
        constructor
        · tauto
        · rintro ((h | h) | h | rfl | h) <;> tauto
      rw [e, e, ih]
    · rw [List.filter_cons_of_neg k]
      cases l with
      | arc | bend => simp [long] at k
      | «to» b =>
        have f := fit _ (List.mem_cons_self ..)
        have ab : pt2 a = pt2 b := (p2_beq f.1 f.2).1 (by simpa [long, bne] using k)
        have ap : pt2 a = p := h.1
        have ih : (⋃ x ∈ L, legPoints (pt2 x.1) x.2) ∪ {pt2 b, q} =
          (⋃ x ∈ L.filter long, legPoints (pt2 x.1) x.2) ∪ {pt2 b, q} := ih
        have bp : pt2 b = p := ab.symm.trans ap
        have seg : legPoints (pt2 a) (.to b) = {p} := by
          change segment ℝ (pt2 a) (pt2 b) = {p}
          rw [ap, bp, segment_same]
        simp only [List.mem_cons, iUnion_iUnion_eq_or_left]
        rw [seg]
        rw [bp] at ih
        rw [← ih]
        ext z
        simp only [mem_union, mem_insert_iff, mem_singleton_iff]
        tauto

theorem snd_follow : ∀ (legs : List Leg) (a : P2), (follow a legs).map Prod.snd = legs
  | [], _ => rfl
  | l :: legs, _ => by rw [follow, List.map_cons, snd_follow legs]

theorem follow_append (l : Leg) : ∀ (legs : List Leg) (a : P2), follow a (legs ++ [l]) = follow a legs ++ [(lastStop a legs, l)]
  | [], _ => rfl
  | m :: legs, a => by rw [List.cons_append, follow, follow_append l legs, follow, lastStop, List.cons_append]

section Outline

variable {start : P2} {legs : List Leg} (fs : FitP start) (fl : ∀ l ∈ legs, legFit l) (ar : ∀ l ∈ legs, IsArc l)
  {at_ : P2 → P3} (h : Leg.notSimple start legs at_ = none)
include fs fl ar h

/-- Each side that the kernel takes has its ends. -/
theorem ends_mem_pieces : ∀ x ∈ Leg.pieces start legs,
    pt2 x.1 ∈ legPoints (pt2 x.1) x.2 ∧ pt2 x.2.stop ∈ legPoints (pt2 x.1) x.2 := by
  intro x mx
  have g := (ring_of_notSimple fs fl ar h).good _ (List.mem_map_of_mem mx)
  have g1 := g.start_mem; have g2 := g.stop_mem
  rw [archOf_curve (isArc_pieces ar x mx)] at g1 g2
  rw [archOf_a] at g1; rw [archOf_b] at g2
  exact ⟨g1, g2⟩

theorem start_mem_curves : pt2 start ∈ curves ((Leg.pieces start legs).map archOf) := by
  have K := pieces_linked fs fl
  obtain ⟨h0, -⟩ := passed h
  have e := List.getElem?_eq_getElem (List.length_pos_iff.2 h0)
  have m := List.mem_of_getElem? e
  refine mem_iUnion₂.2 ⟨_, List.mem_map_of_mem m, ?_⟩
  rw [archOf_curve (isArc_pieces ar _ m)]
  exact mem_of_eq_of_mem (K.get_first e).symm (ends_mem_pieces fs fl ar h _ m).1

/-- The points of the legs that the kernel leaves out are among those of the others. -/
theorem follow_eq_curves : (⋃ x ∈ follow start (closedLegs start legs), legPoints (pt2 x.1) x.2) =
    curves ((Leg.pieces start legs).map archOf) := by
  have arP := isArc_pieces (start := start) ar
  have F := fit_follow fs (fit_closedLegs fs fl)
  have good := ends_mem_pieces fs fl ar h
  have C : curves ((Leg.pieces start legs).map archOf) = ⋃ x ∈ Leg.pieces start legs, legPoints (pt2 x.1) x.2 := by
    simp only [curves, List.mem_map, iUnion_exists, biUnion_and', iUnion_iUnion_eq_right]
    exact iUnion₂_congr fun x mx => archOf_curve (arP x mx)
  have E := points_filter F (fun x mx k => (good x (by rw [pieces_eq]; exact List.mem_filter.2 ⟨mx, k⟩)).2)
    (linked_closed fs fl)
  have first := start_mem_curves fs fl ar h
  rw [C] at first
  rw [← pieces_eq, pair_eq_singleton, union_eq_self_of_subset_right (s := ⋃ x ∈ Leg.pieces start legs, _)
    (singleton_subset_iff.2 first)] at E
  rw [C]
  refine subset_antisymm (subset_union_left.trans E.subset) (iUnion₂_subset fun x mx => ?_)
  rw [pieces_eq] at mx
  exact subset_iUnion₂_of_subset x (List.mem_filter.1 mx).1 subset_rfl

/-- The points of an outline, each leg from where the one before it stops, and the last joined to the start, are those of
the sides that the kernel takes. -/
theorem pieces_eq_curves : (⋃ P ∈ Spec.pieces start (legs ++ [.to start]), P) = curves ((Leg.pieces start legs).map archOf) := by
  rw [← follow_eq_curves fs fl ar h]
  have P : ∀ l : List Leg, (⋃ P ∈ Spec.pieces start l, P) = ⋃ x ∈ follow start l, legPoints (pt2 x.1) x.2 := fun l => by
    have := (linked_follow l start).pieces
    rw [snd_follow] at this
    rw [this]
    simp only [List.mem_map, iUnion_exists, biUnion_and', iUnion_iUnion_eq_right]
  rw [P]
  by_cases k : ((start :: legs.map Leg.stop).getLast? == some start) = true
  · have last : pt2 (lastStop start legs) = pt2 start := by
      rw [getLast?_starts] at k
      have f : FitP (lastStop start legs) := by
        have : lastStop start legs = start ∨ ∃ l ∈ legs, lastStop start legs = l.stop := by
          have m := List.mem_of_getLast? (getLast?_starts legs start)
          rcases List.mem_cons.1 m with e | m
          · exact .inl e
          · obtain ⟨l, ml, e⟩ := List.mem_map.1 m
            exact .inr ⟨l, ml, e.symm⟩
        rcases this with e | ⟨l, ml, e⟩ <;> rw [e]
        exacts [fs, legFit.stop (fl l ml)]
      exact (p2_beq f fs).1 (by simpa using k)
    have c : closedLegs start legs = legs := by unfold closedLegs; rw [ite_eq_left k, List.append_nil]
    have seg : legPoints (pt2 (lastStop start legs)) (.to start) = {pt2 start} := by
      change segment ℝ (pt2 (lastStop start legs)) (pt2 start) = _
      rw [last, segment_same]
    have first := follow_eq_curves fs fl ar h ▸ start_mem_curves fs fl ar h
    rw [c] at first ⊢
    rw [follow_append]
    simp only [List.mem_append, List.mem_singleton, iUnion_or, iUnion_union_distrib, iUnion_iUnion_eq_left]
    rw [seg, union_eq_self_of_subset_right (singleton_subset_iff.2 first)]
  · have c : closedLegs start legs = legs ++ [.to start] := by unfold closedLegs; rw [ite_eq_right k]
    rw [c]

/-- The start of an outline, and where each of its legs stops, are among its points. -/
theorem corners_mem_curves : pt2 start ∈ curves ((Leg.pieces start legs).map archOf) ∧
    ∀ l ∈ legs, pt2 l.stop ∈ curves ((Leg.pieces start legs).map archOf) := by
  have good := ends_mem_pieces fs fl ar h
  refine ⟨start_mem_curves fs fl ar h, ?_⟩
  · intro l ml
    obtain ⟨x, mx, rfl⟩ : ∃ x ∈ follow start (closedLegs start legs), x.2 = l := by
      have : l ∈ (follow start (closedLegs start legs)).map Prod.snd := by
        rw [snd_follow]; exact List.mem_append_left _ ml
      simpa using this
    rw [← follow_eq_curves fs fl ar h]
    refine mem_iUnion₂.2 ⟨x, mx, ?_⟩
    by_cases k : long x = true
    · exact (good x (by rw [pieces_eq]; exact List.mem_filter.2 ⟨mx, k⟩)).2
    · obtain ⟨a, _ | _ | _⟩ := x
      · exact right_mem_segment ..
      · simp [long] at k
      · simp [long] at k

/-- The region of an outline is the closure of the points inside its sides as the kernel reads them. -/
theorem region_eq : region start (legs ++ [.to start]) = closure (inside (curves ((Leg.pieces start legs).map archOf))) := by
  rw [← pieces_eq_curves fs fl ar h]; rfl

end Outline

/-! ### The cap of an arc, extruded -/

theorem mem_cap_arc {a c b : P2} {ccw : Bool} (fa : FitP a) (f : legFit (.arc c ccw b)) (z : ℝ × ℝ) :
    z ∈ (archOf (a, .arc c ccw b)).cap ↔ dsq (pt2 c) z ≤ ((a.1 - c.1) * (a.1 - c.1) + (a.2 - c.2) * (a.2 - c.2)).val ∧
      0 ≤ cross2 (pt2 (arcCap a c ccw b).a) (pt2 (arcCap a c ccw b).b) z := by
  have a1 := eq_self fa.1; have a2 := eq_self fa.2
  have c1 := eq_self f.1; have c2 := eq_self f.2.1
  have r : ((a.1 - c.1) * (a.1 - c.1) + (a.2 - c.2) * (a.2 - c.2)).Eq
    ((a.1.val - c.1.val) * (a.1.val - c.1.val) + (a.2.val - c.2.val) * (a.2.val - c.2.val)) := by values
  have e : dsq (pt2 c) (pt2 a) = (a.1.val - c.1.val) * (a.1.val - c.1.val) + (a.2.val - c.2.val) * (a.2.val - c.2.val) := by
    simp only [dsq, pt2]
  rw [chord_arcCap, r.2, ← e]
  rfl

theorem sub_coords (a b : V3 ℝ) : a - b = ⟨a.x - b.x, a.y - b.y, a.z - b.z⟩ := rfl

/-- The side of a cylinder along the z axis is that of its circle. -/
theorem mem_cyl {o : P2} {r2 : Surd} (x : Space) :
    x ∈ (Surf.cyl (vec o.1 o.2 0) (vec 0 0 1) r2).points ↔ dsq (pt2 o) (below x) ≤ r2.val := by
  have z0 : (0 : Surd).val = 0 := Surd.val_nil
  have o1 : (1 : Surd).val = 1 := Surd.val_one
  have e : x ∈ (Surf.cyl (vec o.1 o.2 0) (vec 0 0 1) r2).points ↔
    (Surf.cyl (vec o.1 o.2 0) (vec 0 0 1) r2).poly (coords x) ≤ 0 := sign_le_zero
  rw [e, poly_cyl ⟨Surd.fit_ofRat 0, Surd.fit_ofRat 0, Surd.fit_ofRat 1⟩]
  simp only [V3.dot, sub_coords, V3.real, vec, coords, z0, o1, dsq, pt2, below]
  constructor <;> intro h <;> ring_nf at h ⊢ <;> linarith

/-- A list of sides that has a side where its ends differ. -/
theorem mem_round {lo hi : Surd} {cap : Cap} (fa : FitP cap.a) (fb : FitP cap.b) (s : Surf) (box : Option Box) (x : Space) :
    x ∈ (Solid.prim ((s, false) :: (if cap.a == cap.b then [] else [((Surf.plane (vec (cap.b.2 - cap.a.2) (cap.a.1 - cap.b.1) 0)
        ((vec (cap.b.2 - cap.a.2) (cap.a.1 - cap.b.1) 0).dot (vec cap.a.1 cap.a.2 0))), false)]) ++
      [(.plane (vec 0 0 1) hi, false), (.plane (vec 0 0 (-1)) (-lo), false)]) box).points ↔
      x ∈ s.points ∧ 0 ≤ cross2 (pt2 cap.a) (pt2 cap.b) (below x) ∧ lo.val ≤ x 2 ∧ x 2 ≤ hi.val := by
  have cons : ∀ l, x ∈ (Solid.prim ((s, false) :: l) box).points ↔ x ∈ s.points ∧ x ∈ (Solid.prim l box).points := fun l => by
    simp only [Solid.points, mem_ofPred_eq, List.forall_mem_cons]
    rfl
  rw [List.cons_append, cons]
  refine and_congr_right fun _ => ?_
  by_cases k : (cap.a == cap.b) = true
  · have w := Solid.points_walls (lo := lo) (hi := hi) (l := []) (by simp) box
    rw [ite_eq_left k]
    rw [List.map_nil] at w
    rw [w, (p2_beq fa fb).1 k]
    have : cross2 (pt2 cap.b) (pt2 cap.b) (below x) = 0 := by simp only [cross2]; ring
    simp [this]
  · have w := Solid.points_walls (lo := lo) (hi := hi) (l := [(cap.a, cap.b)]) (by simpa using ⟨fa, fb⟩) box
    rw [ite_eq_right k]
    rw [List.map_cons, List.map_nil] at w
    rw [w]
    simp [below]

end LeanKernel.Planar

namespace LeanKernel.Spec

open Solid (Leg)
open Planar

theorem extrudeArcs_holds : extrudeArcs := by
  intro start legs lo hi f1 f2 fl ar flo fhi no
  have fs : FitP start := ⟨f1, f2⟩
  unfold Solid.extrudePath at no ⊢
  split_ifs at no ⊢ with h1 h2
  · simp [Solid.no] at no
  · simp [Solid.no] at no
  have lt : lo.val < hi.val := by
    have a : ¬ hi.val < lo.val := fun k => h2 ((Surd.lt_spec fhi flo).2 k)
    refine lt_of_le_of_ne (not_lt.1 a) fun e => h1 ?_
    rw [Surd.isZero_spec (Surd.sub_fit fhi flo).1, Surd.val_sub, e, sub_self]
  split at no
  · simp [Solid.no] at no
  rename_i h
  have good := (ring_of_notSimple fs fl ar h).good
  have hK := isClosed_curves good
  have P := isArc_pieces (start := start) ar
  obtain ⟨N, hN, H⟩ := stands_within fs fl ar h no (π := below) (Z := {x | lo.val ≤ x 2 ∧ x 2 ≤ hi.val})
    kept_fit fs (fun l ml => legFit.stop (fl l ml)) (fun part fp _ _ _ => by
      refine ⟨∅, Thin.empty, fun x _ => ?_⟩
      dsimp only
      rw [Solid.points_walls fun s ms => have m := mem_of_mem_sides ms; ⟨fp _ m.1, fp _ m.2⟩]
      rfl) (fun a c t b m _ => by
      have f := fit_pieces fs fl _ m
      obtain ⟨g1, g2⟩ := fit_arcCap (ccw := t) f.1 f.2
      refine ⟨∅, Thin.empty, fun x _ => ?_⟩
      rw [mem_cap_arc f.1 f.2]
      refine (mem_round g1 g2 _ _ x).trans ?_
      rw [mem_cyl, and_assoc]
      rfl)
  rw [region_eq fs fl ar h]
  refine Eq.trans (closure_interior_of_thin (U := {x | below x ∈ Planar.inside (curves ((Leg.pieces start legs).map archOf)) ∧
    x 2 ∈ Ioo lo.val hi.val}) ?_ hN.below (fun x n hx => ?_) fun x n hx => ?_) (closure_prism lt)
  · exact ((isOpen_inside hK).preimage continuous_below).inter
      (isOpen_Ioo.preimage (by fun_prop : Continuous fun x : Space => x 2))
  · exact (H x n).2 ⟨hx.1, hx.2.1.le, hx.2.2.le⟩
  · rw [closure_prism lt]
    exact ⟨subset_closure ((H x n).1 hx).1, ((H x n).1 hx).2⟩

end LeanKernel.Spec
