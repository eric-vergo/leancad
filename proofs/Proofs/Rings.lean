import Proofs.Caps
import Proofs.ClosedCurve

/-!
# Which points a simple closed outline with curved sides encloses

In this file we count the winding number of a simple closed outline with curved sides from the polygon of its chords and
from its caps. It is `τ`, which is `1` or `-1`, about each point inside the outline and zero about each point outside
it, but for the points of a thin set. Where each cap is clear of the chords of the other sides, the polygon of the
chords has a winding number that is zero or `τ`, and the points inside the outline are those that the polygon goes
round, with the caps on its outside and without the caps on its inside.

## Main definitions

* `LeanKernel.Planar.Ring`: a simple closed outline of straight and curved sides.
* `LeanKernel.Planar.Others`: two sides at different places of an outline.
* `LeanKernel.Planar.chords`: the winding number of the polygon of the chords.

## Main statements

* `LeanKernel.Planar.Ring.exists_turns`: the winding number tells the points inside from those outside.
* `LeanKernel.Planar.Ring.in_cap`: the winding number of the chords in a cap.
* `LeanKernel.Planar.Ring.turns_eq_iff`: the points inside, by the polygon of the chords and the caps.
* `LeanKernel.Planar.Ring.room`: there is room beside each chord.

## Tags

winding number, circular segment, simple closed curve
-/

open Set Filter Topology

namespace LeanKernel.Planar

namespace Arch

/-- A side is a segment between two points. -/
structure IsStraight (p : Arch) : Prop where
  ne : p.a ≠ p.b
  curve_eq : p.curve = segment ℝ p.a p.b
  cap_eq : p.cap = ∅
  turn_eq : p.turn = 0

theorem IsStraight.eq {p : Arch} (h : p.IsStraight) : p = straight (p.a, p.b) := by
  obtain ⟨a, b, c, d, e⟩ := p
  obtain ⟨-, h1, h2, h3⟩ := h
  simp only at h1 h2 h3
  subst h1 h2 h3
  rfl

theorem IsStraight.good {p : Arch} (h : p.IsStraight) : p.Good := h.eq ▸ good_straight _

theorem IsStraight.hasWay {p : Arch} (h : p.IsStraight) : p.HasWay := by
  have inj : ∀ s t : ℝ, p.a + s • (p.b - p.a) = p.a + t • (p.b - p.a) → s = t := fun s t e => by
    have : (s - t) • (p.b - p.a) = 0 := by rw [sub_smul, sub_eq_zero]; exact add_left_cancel e
    exact sub_eq_zero.1 ((smul_eq_zero.1 this).resolve_right (sub_ne_zero.2 h.ne.symm))
  refine ⟨fun t => p.a + t • (p.b - p.a), by fun_prop, fun s _ t _ e => inj s t e, by simp, by simp, ?_, ?_⟩
  · rw [h.curve_eq, segment_eq_image']
  · refine fun s hs => ⟨fun e => hs.1.ne' (inj s 0 (by simpa using e)), fun e => hs.2.ne (inj s 1 (by simpa using e))⟩

end Arch

/-- Two sides at different places of an outline. -/
def Others (ps : List Arch) (p q : Arch) : Prop := ∃ i j : ℕ, i ≠ j ∧ ps[i]? = some p ∧ ps[j]? = some q

theorem Others.symm {ps : List Arch} {p q : Arch} : Others ps p q → Others ps q p
  | ⟨i, j, h, h1, h2⟩ => ⟨j, i, h.symm, h2, h1⟩

theorem others_of_split {l m : List Arch} {p q : Arch} (h : q ∈ l ++ m) : Others (l ++ p :: m) p q := by
  rcases List.mem_append.1 h with h | h
  · obtain ⟨j, hj, e⟩ := List.mem_iff_getElem.1 h
    exact ⟨l.length, j, hj.ne', by simp, by rw [List.getElem?_append_left hj, List.getElem?_eq_getElem hj, e]⟩
  · obtain ⟨j, hj, e⟩ := List.mem_iff_getElem.1 h
    refine ⟨l.length, l.length + (j + 1), by omega, by simp, ?_⟩
    rw [List.getElem?_append_right (by omega), show l.length + (j + 1) - l.length = j + 1 by omega,
      List.getElem?_cons_succ, List.getElem?_eq_getElem hj, e]

/-- A simple closed outline of straight and curved sides: each side starts where the one before it stops, and two sides
meet only at the corner between them. A side that ends where it starts is the only one. -/
structure Ring (ps : List Arch) : Prop where
  pos : 0 < ps.length
  link : ps.map (·.b) = (ps.map (·.a)).rotate 1
  side : ∀ p ∈ ps, p.Capped ∨ p.IsStraight
  meets : ∀ i j p q, i < j → ps[i]? = some p → ps[j]? = some q → ∀ z ∈ p.curve, z ∈ q.curve →
    j = i + 1 ∧ z = p.b ∨ i = 0 ∧ j + 1 = ps.length ∧ z = p.a
  proper : 1 < ps.length → ∀ p ∈ ps, p.a ≠ p.b

/-- The winding number of the polygon of the chords of an outline. -/
noncomputable def chords (ps : List Arch) (z : ℝ × ℝ) : ℤ := (ps.map fun p => crossing z p.a p.b).sum

/-- The polygon of the chords, as an outline of straight sides. -/
def flat (ps : List Arch) : List Arch := (ps.map fun p => (p.a, p.b)).map straight

theorem turns_flat (ps : List Arch) (z : ℝ × ℝ) : turns (flat ps) z = chords ps z := by
  simp only [turns, flat, chords, List.map_map, Function.comp_def, count_straight]

namespace Ring

variable {ps : List Arch} (h : Ring ps)
include h

theorem good : ∀ p ∈ ps, p.Good := fun p m => (h.side p m).elim (·.toGood) (·.good)

theorem hasWay : ∀ p ∈ ps, p.HasWay := fun p m => (h.side p m).elim (·.way) (·.hasWay)

theorem round : Round ps := fun f => by
  have e : ps.map (fun p => f p.b) = (ps.map fun p => f p.a).rotate 1 := by
    have := congrArg (List.map f) h.link
    rwa [List.map_rotate, List.map_map, List.map_map] at this
  have s := (List.rotate_perm (ps.map fun p => f p.a) 1).sum_eq
  rw [← e] at s
  have k := Multiset.sum_map_sub (m := (ps : Multiset Arch)) (f := fun p => f p.b) (g := fun p => f p.a)
  simp only [Multiset.map_coe, Multiset.sum_coe] at k
  rw [k, s, sub_self]

theorem round_flat : Round (flat ps) := fun f => by
  have := h.round f
  simpa only [flat, List.map_map, Function.comp_def, straight] using this

/-- A side starts where the one before it stops, and the first where the last stops. -/
theorem next {i : ℕ} {p q : Arch} (hp : ps[i]? = some p) (hq : ps[(i + 1) % ps.length]? = some q) : p.b = q.a := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 hp
  obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.1 hq
  have e := congrArg (fun l => l[i]?) h.link
  simp only [List.getElem?_map, hp, Option.map_some] at e
  rw [List.getElem?_rotate (by simpa using hi), List.getElem?_map, List.length_map, hq] at e
  simpa using e

/-- Two sides meet only where the one stops and the other starts. -/
theorem corner {p q : Arch} (o : Others ps p q) {z : ℝ × ℝ} (hp : z ∈ p.curve) (hq : z ∈ q.curve) :
    z = p.b ∧ z = q.a ∨ z = p.a ∧ z = q.b := by
  have go : ∀ (i j : ℕ) (p q : Arch), i < j → ps[i]? = some p → ps[j]? = some q → z ∈ p.curve → z ∈ q.curve →
      z = p.b ∧ z = q.a ∨ z = p.a ∧ z = q.b := by
    intro i j p q ij e1 e2 hp hq
    obtain ⟨hj, -⟩ := List.getElem?_eq_some_iff.1 e2
    rcases h.meets i j p q ij e1 e2 z hp hq with ⟨rfl, k⟩ | ⟨rfl, k, k'⟩
    · exact .inl ⟨k, k.trans (h.next e1 (by rwa [Nat.mod_eq_of_lt hj]))⟩
    · exact .inr ⟨k', k'.trans (h.next e2 (by rwa [k, Nat.mod_self])).symm⟩
  obtain ⟨i, j, ij, e1, e2⟩ := o
  rcases lt_or_gt_of_ne ij with ij | ij
  · exact go i j p q ij e1 e2 hp hq
  · exact (go j i q p ij e2 e1 hq hp).symm.imp And.symm And.symm

/-- The outline cuts off one component. -/
theorem one : ∀ x ∈ inside (curves ps), ∀ y ∈ inside (curves ps),
    connectedComponentIn (curves ps)ᶜ x = connectedComponentIn (curves ps)ᶜ y := by
  have way : ∀ i, ∃ γ : ℝ → ℝ × ℝ, ∀ hi : i < ps.length, ContinuousOn γ (Icc 0 1) ∧ InjOn γ (Ico 0 1) ∧
      γ 0 = ps[i].a ∧ γ 1 = ps[i].b ∧ γ '' Icc 0 1 = ps[i].curve ∧
        ∀ s ∈ Ioo (0 : ℝ) 1, γ s ≠ ps[i].a ∧ γ s ≠ ps[i].b := fun i => by
    by_cases hi : i < ps.length
    · obtain ⟨γ, hγ⟩ := h.hasWay _ (List.getElem_mem hi)
      exact ⟨γ, fun _ => hγ⟩
    · exact ⟨fun _ => 0, fun k => absurd k hi⟩
  choose γ hγ using way
  have get : ∀ i (hi : i < ps.length), ps[i]? = some ps[i] := fun i hi => List.getElem?_eq_getElem hi
  have mem : ∀ i (hi : i < ps.length), ∀ s ∈ Icc (0 : ℝ) 1, γ i s ∈ ps[i].curve := fun i hi s hs =>
    (hγ i hi).2.2.2.2.1 ▸ mem_image_of_mem _ hs
  have c : ClosedCurve γ ps.length := by
    refine ⟨h.pos, fun i hi => (hγ i hi).1, fun i hi => (hγ i hi).2.1, fun i hi => ?_, ?_, fun two i hi s hs => ?_,
      fun i j ij hj s hs t ht e => ?_⟩
    · rw [(hγ i (by omega)).2.2.2.1, (hγ (i + 1) hi).2.2.1]
      exact h.next (get i (by omega)) (by rw [Nat.mod_eq_of_lt hi]; exact get _ hi)
    · have := h.pos
      rw [(hγ (ps.length - 1) (by omega)).2.2.2.1, (hγ 0 h.pos).2.2.1]
      exact h.next (get _ (by omega)) (by rw [show ps.length - 1 + 1 = ps.length by omega, Nat.mod_self]; exact get _ h.pos)
    · rw [(hγ i hi).2.2.2.1]
      rcases eq_or_lt_of_le hs.1 with k | k
      · rw [← k, (hγ i hi).2.2.1]; exact h.proper two _ (List.getElem_mem hi)
      · exact ((hγ i hi).2.2.2.2.2 s ⟨k, hs.2⟩).2
    · have m2 := mem j hj t ht
      have m1 : γ j t ∈ ps[i].curve := e ▸ mem i (by omega) s hs
      rcases h.meets i j _ _ ij (get i (by omega)) (get j hj) _ m1 m2 with ⟨rfl, k⟩ | ⟨rfl, k, k'⟩
      · refine .inl ⟨rfl, ?_⟩
        rw [(hγ (i + 1) hj).2.2.1, k]
        exact h.next (get i (by omega)) (by rw [Nat.mod_eq_of_lt hj]; exact get _ hj)
      · exact .inr ⟨rfl, k, k'.trans (hγ 0 h.pos).2.2.1.symm⟩
  have hK : curves ps = ⋃ i ∈ Finset.range ps.length, γ i '' Icc 0 1 := by
    ext z
    simp only [curves, mem_iUnion, Finset.mem_range, exists_prop]
    constructor
    · rintro ⟨p, mp, hz⟩
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 mp
      exact ⟨i, hi, (hγ i hi).2.2.2.2.1 ▸ hz⟩
    · rintro ⟨i, hi, hz⟩
      exact ⟨_, List.getElem_mem hi, (hγ i hi).2.2.2.2.1 ▸ hz⟩
  exact fun x hx y hy => c.component_unique hK hx.1 hy.1 hx.2 hy.2

omit h in
theorem turns_split {p : Arch} {l m : List Arch} {z : ℝ × ℝ} (hz : ∀ q ∈ l ++ m, z ∉ q.cap) (hp : z ∈ p.cap) :
    turns (l ++ p :: m) z = chords (l ++ p :: m) z + p.turn := by
  have k : ∀ n : List Arch, (∀ q ∈ n, z ∉ q.cap) → (n.map (·.count z)).sum = (n.map fun p => crossing z p.a p.b).sum :=
    fun n hn => congrArg List.sum (List.map_congr_left fun q mq => by simp [Arch.count, hn q mq])
  have c : p.count z = crossing z p.a p.b + p.turn := by simp [Arch.count, hp]
  simp only [turns, chords, List.map_append, List.map_cons, List.sum_append, List.sum_cons,
    k l fun q m => hz q (List.mem_append_left _ m), k m fun q m => hz q (List.mem_append_right _ m), c]
  ring

omit h in
theorem turns_none {z : ℝ × ℝ} (hz : ∀ q ∈ ps, z ∉ q.cap) : turns ps z = chords ps z :=
  congrArg List.sum (List.map_congr_left fun q mq => by simp [Arch.count, hz q mq])

/-- The point `top` of a curved side is on no other side. -/
theorem off_others {p q : Arch} (o : Others ps p q) {y : ℝ × ℝ} (hy : y ∈ p.curve) (ha : y ≠ p.a) (hb : y ≠ p.b) :
    y ∉ q.curve := fun k => (h.corner o hy k).elim (fun e => hb e.1) fun e => ha e.1

/-- The winding number of a simple closed outline is `1` about each point inside, or `-1` about each, and zero about
each point outside, but for the points of a thin set. -/
theorem exists_turns : ∃ τ : ℤ, (τ = 1 ∨ τ = -1) ∧ ∀ z ∉ web ps, (z ∈ inside (curves ps) → turns ps z = τ) ∧
    (z ∉ inside (curves ps) → turns ps z = 0) := by
  refine exists_turns_eq h.good h.round h.one ?_
  have thin := thin_web h.good
  obtain ⟨p, mp⟩ := List.exists_mem_of_length_pos h.pos
  have hp := h.side p mp
  obtain ⟨l, m, rfl⟩ := List.append_of_mem mp
  rcases hp with hp | hp
  · obtain ⟨y, hy, off, ya, yb⟩ := hp.exists_top
    obtain ⟨k, hk⟩ := turns_across h.good h.round (fun q mq => h.off_others (others_of_split mq) hy ya yb) off
    have in_ : y ∈ closure (interior p.cap) := by rw [hp.closure_interior]; exact hp.curve_sub hy
    have out : y ∈ closure p.capᶜ := by
      rw [closure_compl]; exact hp.curve_out y hy
    obtain ⟨z1, c1, e1, o1⟩ := thin.exists_of_mem_closure isOpen_interior in_ hk
    obtain ⟨z2, c2, e2, o2⟩ := thin.exists_of_mem_closure hp.closed_cap.isOpen_compl out hk
    have e1 := (e1 o1).1 (interior_subset c1)
    have e2 := (e2 o2).2 c2
    rcases hp.turned with t | t
    · exact ⟨z1, z2, o1, o2, by rw [e1, e2, t]⟩
    · exact ⟨z2, z1, o2, o1, by rw [e1, e2, t]; ring⟩
  · have mid := midpoint_mem_openSegment p.a p.b
    have ms := openSegment_subset_segment ℝ _ _ mid
    have ya : midpoint ℝ p.a p.b ≠ p.a := fun e => hp.ne (left_mem_openSegment_iff.1 (e ▸ mid))
    have yb : midpoint ℝ p.a p.b ≠ p.b := fun e => hp.ne (right_mem_openSegment_iff.1 (e ▸ mid))
    obtain ⟨k, hk⟩ := turns_beside_straight (fun q mq => h.good q (by
      rcases List.mem_append.1 mq with n | n
      · exact List.mem_append_left _ n
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ n))) h.round hp.cap_eq
      (fun q mq => h.off_others (others_of_split mq) (hp.curve_eq ▸ ms) ya yb) ms ya yb
    have y0 := cross2_eq_zero_of_mem ms
    obtain ⟨z1, c1, e1, o1⟩ := thin.exists_of_mem_closure (isOpen_left p.a p.b 1) (mem_closure_left hp.ne y0 (by norm_num)) hk
    obtain ⟨z2, c2, e2, o2⟩ := thin.exists_of_mem_closure (isOpen_left p.a p.b (-1)) (mem_closure_left hp.ne y0 (by norm_num)) hk
    refine ⟨z1, z2, o1, o2, ?_⟩
    simp only [mem_ofPred_eq] at c1 c2
    rw [e1 o1, e2 o2, ite_eq_left (by linarith), ite_eq_right (by linarith)]
    ring

/-! ### Outlines whose caps are clear of the chords -/

variable (ne : ∀ p ∈ ps, p.a ≠ p.b) (clear : ∀ p q, Others ps p q → p.Capped → p.Clears q.a q.b)
include ne clear

theorem not_mem_cap {p q : Arch} (mp : p ∈ ps) (mq : q ∈ ps) (o : Others ps p q) (hp : p.Capped) {z : ℝ × ℝ}
    (hz : z ∈ interior p.cap) : z ∉ q.cap := by
  intro k
  rcases h.side q mq with hq | hq
  · have d := disjoint_caps hp hq (ne p mp) (ne q mq) (clear p q o hp) (clear q p o.symm hq) fun z h1 h2 =>
      (h.corner o h1 h2).elim (fun e => .inr e.1) fun e => .inl e.1
    rw [← hq.closure_interior] at k
    obtain ⟨w, w1, w2⟩ := mem_closure_iff.1 k _ isOpen_interior hz
    exact Set.disjoint_left.1 d w1 w2
  · rw [hq.cap_eq] at k; exact k

omit h clear in
theorem web_flat : web (flat ps) ⊆ web ps := by
  refine iUnion₂_subset fun q mq => ?_
  simp only [flat, List.mem_map] at mq
  obtain ⟨_, ⟨p, mp, rfl⟩, rfl⟩ := mq
  refine subset_iUnion₂_of_subset p mp fun z hz => .inr ?_
  exact hz.elim (fun k => ⟨ne p mp, cross2_eq_zero_of_mem k⟩) id

omit h ne in
/-- No chord goes into a cap. -/
theorem off_flat {p : Arch} (mp : p ∈ ps) (hp : p.Capped) {z : ℝ × ℝ} (hz : z ∈ interior p.cap) :
    z ∉ curves (flat ps) := by
  intro k
  obtain ⟨q, mq, k⟩ := mem_iUnion₂.1 k
  simp only [flat, List.mem_map] at mq
  obtain ⟨_, ⟨q, mq, rfl⟩, rfl⟩ := mq
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 mp
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 mq
  by_cases ij : i = j
  · subst ij; exact hp.chord_out z k hz
  · exact (clear _ _ ⟨i, j, ij, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj⟩ hp).outside z k hz

variable {τ : ℤ} (hτ : τ = 1 ∨ τ = -1) (val : ∀ z ∉ web ps, turns ps z = 0 ∨ turns ps z = τ)
include hτ val

/-- In the cap of a side that turns as the outline does, the polygon of the chords has the winding number zero, and in
one of a side that turns against it, that of the outline. -/
theorem in_cap {p : Arch} (mp : p ∈ ps) (hp : p.Capped) {z : ℝ × ℝ} (hz : z ∈ interior p.cap) (oz : z ∉ web ps) :
    chords ps z = if p.turn = τ then 0 else τ := by
  obtain ⟨y, hy, ys, ya, yb⟩ := hp.exists_top
  obtain ⟨l, m, e⟩ := List.append_of_mem mp
  have oth : ∀ q ∈ l ++ m, Others ps p q := fun q mq => e ▸ others_of_split mq
  have mem : ∀ q ∈ l ++ m, q ∈ ps := fun q mq => by
    rw [e]; simp only [List.mem_append, List.mem_cons] at mq ⊢; tauto
  obtain ⟨k, hk⟩ := turns_across (e ▸ h.good) (e ▸ h.round) (fun q mq => h.off_others (oth q mq) hy ya yb) ys
  rw [← e] at hk
  have in_ : y ∈ closure (interior p.cap) := by rw [hp.closure_interior]; exact hp.curve_sub hy
  have out : y ∈ closure p.capᶜ := by rw [closure_compl]; exact hp.curve_out y hy
  have thin := thin_web h.good
  obtain ⟨z1, c1, e1, o1⟩ := thin.exists_of_mem_closure isOpen_interior in_ hk
  obtain ⟨z2, c2, e2, o2⟩ := thin.exists_of_mem_closure hp.closed_cap.isOpen_compl out hk
  have e1 := (e1 o1).1 (interior_subset c1)
  have e2 := (e2 o2).2 c2
  have w1 : chords ps z1 = k := by
    have := turns_split (l := l) (m := m) (fun q mq => h.not_mem_cap ne clear mp (mem q mq) (oth q mq) hp c1) (interior_subset c1)
    rw [← e] at this
    linarith
  have w : chords ps z = chords ps z1 := by
    rw [← turns_flat, ← turns_flat]
    refine turns_eq_of_component (good_ends _) h.round_flat (fun k => o1 (web_flat ne k))
      (fun k => oz (web_flat ne k)) ?_
    exact hp.convex.interior.isPreconnected.subset_connectedComponentIn c1
      (fun x hx => off_flat clear mp hp hx) hz
  have v1 := val z1 o1
  have v2 := val z2 o2
  rw [w, w1]
  rw [e1] at v1
  rw [e2] at v2
  rcases hτ with rfl | rfl <;> rcases hp.turned with t | t <;> rw [t] at v1 ⊢ <;> norm_num <;> omega

omit hτ val ne clear in
/-- Off the web, a point in a cap is inside it. -/
theorem mem_interior_cap {p : Arch} (mp : p ∈ ps) (np : p.a ≠ p.b) {z : ℝ × ℝ} (oz : z ∉ web ps) (hz : z ∈ p.cap) :
    z ∈ interior p.cap := by
  by_contra n
  refine oz (mem_iUnion₂.2 ⟨p, mp, ?_⟩)
  exact ((h.good p mp).edge ⟨subset_closure hz, n⟩).imp id fun k => ⟨np, cross2_eq_zero_of_mem k⟩

omit h hτ val ne clear in
theorem capped_of_mem (h : Ring ps) {p : Arch} (mp : p ∈ ps) {z : ℝ × ℝ} (hz : z ∈ p.cap) : p.Capped :=
  (h.side p mp).resolve_right fun k => by rw [k.cap_eq] at hz; exact hz

theorem chords_val {z : ℝ × ℝ} (oz : z ∉ web ps) : chords ps z = 0 ∨ chords ps z = τ := by
  by_cases c : ∃ p ∈ ps, z ∈ p.cap
  · obtain ⟨p, mp, hz⟩ := c
    rw [h.in_cap ne clear hτ val mp (capped_of_mem h mp hz) (h.mem_interior_cap mp (ne p mp) oz hz) oz]
    split_ifs <;> simp
  · push Not at c
    exact turns_none c ▸ val z oz

/-- The points inside the outline are those that the polygon of the chords goes round, with the caps of the sides that
turn as the outline does, and without the caps of those that turn against it. -/
theorem turns_eq_iff {z : ℝ × ℝ} (oz : z ∉ web ps) : turns ps z = τ ↔
    (chords ps z ≠ 0 ∨ ∃ p ∈ ps, p.turn = τ ∧ z ∈ p.cap) ∧ ¬∃ p ∈ ps, p.turn ≠ τ ∧ z ∈ p.cap := by
  have t0 : τ ≠ 0 := by rcases hτ with rfl | rfl <;> norm_num
  by_cases c : ∃ p ∈ ps, z ∈ p.cap
  · obtain ⟨p, mp, hz⟩ := c
    have hp := capped_of_mem h mp hz
    have hi := h.mem_interior_cap mp (ne p mp) oz hz
    have w := h.in_cap ne clear hτ val mp hp hi oz
    obtain ⟨l, m, e⟩ := List.append_of_mem mp
    have oth : ∀ q ∈ l ++ m, z ∉ q.cap := fun q mq =>
      h.not_mem_cap ne clear mp (by rw [e]; simp only [List.mem_append, List.mem_cons] at mq ⊢; tauto)
        (e ▸ others_of_split mq) hp hi
    have s := turns_split oth hz
    rw [← e, w] at s
    by_cases t : p.turn = τ
    · rw [ite_eq_left t] at s
      refine iff_of_true (by rw [s, t, zero_add]) ⟨.inr ⟨p, mp, t, hz⟩, ?_⟩
      rintro ⟨q, mq, tq, hq⟩
      rw [e] at mq
      rcases List.mem_append.1 mq with k | k
      · exact oth q (List.mem_append_left _ k) hq
      · rcases List.mem_cons.1 k with rfl | k
        · exact tq t
        · exact oth q (List.mem_append_right _ k) hq
    · rw [ite_eq_right t] at s
      refine iff_of_false (fun k => ?_) fun k => k.2 ⟨p, mp, t, hz⟩
      rcases hp.turned with u | u <;> rw [k, u] at s <;> omega
  · push Not at c
    rw [turns_none c]
    refine ⟨fun e => ⟨.inl (e ▸ t0), fun ⟨p, mp, _, hz⟩ => c p mp hz⟩, fun ⟨k, _⟩ => ?_⟩
    rcases k with k | ⟨p, mp, _, hz⟩
    · exact (h.chords_val ne clear hτ val oz).resolve_left k
    · exact absurd hz (c p mp)

omit hτ val in
/-- Beside each chord there is room. -/
theorem room {p : Arch} (mp : p ∈ ps) : Room p.a p.b (curves (flat ps)) := by
  rcases h.side p mp with hp | hp
  · refine ⟨-p.turn, by rcases hp.turned with t | t <;> rw [t] <;> norm_num, fun y hy => ?_⟩
    have ms := openSegment_subset_segment ℝ _ _ hy
    have off : y ∉ p.curve := fun k => by
      rcases hp.meet y k ms with rfl | rfl
      · exact ne p mp (left_mem_openSegment_iff.1 hy)
      · exact ne p mp (right_mem_openSegment_iff.1 hy)
    filter_upwards [(hp.beside y ms off).2.eventually_nhds] with z hz k
    refine off_flat clear mp hp (mem_interior_iff_mem_nhds.2 ?_)
    have : ∀ᶠ w in 𝓝 z, 0 < -(p.turn : ℝ) * cross2 p.a p.b w := (isOpen_left p.a p.b (-(p.turn : ℝ))).mem_nhds k
    filter_upwards [hz, this] with w h1 h2 using h1.2 h2.le
  · refine ⟨1, .inl rfl, fun y hy => ?_⟩
    have ms := openSegment_subset_segment ℝ _ _ hy
    have ya : y ≠ p.a := fun e => hp.ne (left_mem_openSegment_iff.1 (e ▸ hy))
    have yb : y ≠ p.b := fun e => hp.ne (right_mem_openSegment_iff.1 (e ▸ hy))
    obtain ⟨l, m, e⟩ := List.append_of_mem mp
    have away : ∀ q ∈ l ++ m, y ∉ segment ℝ q.a q.b := fun q mq k => by
      have o : Others ps p q := e ▸ others_of_split mq
      have mq' : q ∈ ps := by rw [e]; simp only [List.mem_append, List.mem_cons] at mq ⊢; tauto
      have oc := h.off_others o (hp.curve_eq ▸ ms) ya yb
      rcases h.side q mq' with hq | hq
      · have b := (clear q p o.symm hq).beyond y (mem_openSegment_of_ne_left_right (fun e => oc (e ▸ hq.start_mem))
          (fun e => oc (e ▸ hq.stop_mem)) k) ms
        have z := zero_of_inner hy (cross2_eq_zero_of_mem k) b.1 b.2.1
        exact b.2.2.elim (fun k => k.ne' z.1) fun k => k.ne' z.2
      · exact oc (hq.curve_eq ▸ k)
    have cl : IsClosed (⋃ q ∈ l ++ m, segment ℝ q.a q.b) :=
      (List.finite_toSet (l ++ m)).isClosed_biUnion fun q _ => isClosed_segment q.a q.b
    filter_upwards [cl.isOpen_compl.mem_nhds fun k => by
      obtain ⟨q, mq, k⟩ := mem_iUnion₂.1 k; exact away q mq k] with z hz k hc
    obtain ⟨q, mq, hc⟩ := mem_iUnion₂.1 hc
    simp only [flat, List.mem_map] at mq
    obtain ⟨_, ⟨q, mq, rfl⟩, rfl⟩ := mq
    rw [e] at mq
    by_cases mem : q ∈ l ++ m
    · exact hz (mem_iUnion₂.2 ⟨q, mem, hc⟩)
    · have : q = p := by
        simp only [List.mem_append, List.mem_cons, not_or] at mq mem; tauto
      subst this
      rw [one_mul] at k
      exact k.ne' (cross2_eq_zero_of_mem hc)

omit hτ val clear in
/-- No two sides start at one point. -/
theorem nodup : (ps.map (·.a)).Nodup := by
  refine List.nodup_iff_getElem?_ne_getElem?.2 fun i j ij hj e => ?_
  rw [List.length_map] at hj
  rw [List.getElem?_map, List.getElem?_map, List.getElem?_eq_getElem hj, List.getElem?_eq_getElem (by omega)] at e
  have e : ps[i].a = ps[j].a := by simpa using e
  have o : Others ps ps[i] ps[j] := ⟨i, j, ij.ne, List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem hj⟩
  have mi := List.getElem_mem (l := ps) (n := i) (by omega)
  have mj := List.getElem_mem hj
  rcases h.corner o (h.good _ mi).start_mem (e ▸ (h.good _ mj).start_mem) with k | k
  · exact ne _ mi k.1
  · exact ne _ mj (e ▸ k.2)

end Ring

end LeanKernel.Planar
