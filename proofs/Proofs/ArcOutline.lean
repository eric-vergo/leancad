import Proofs.LegsApart
import Proofs.Rings

/-!
# The outlines that the kernel accepts

In this file we prove that an outline of segments and circular arcs that passes the kernel's test
(`Solid.Leg.notSimple`) is a simple closed curve (`Spec.extrudeArcsSimple`, `Spec.revolveArcsSimple`), and that its
sides, as the planar theory takes them, are a ring (`Planar.Ring`).

## Main definitions

* `LeanKernel.Planar.Linked`: legs each of which starts where the one before it stops.
* `LeanKernel.Planar.archOf`: a leg as a side with its cap.

## Main statements

* `LeanKernel.Planar.pieces_linked`: the outline as the kernel reads it goes from its start back to it.
* `LeanKernel.Planar.ring_of_notSimple`: the sides of an outline that the kernel accepts are a ring.
* `LeanKernel.Spec.extrudeArcsSimple_holds`, `LeanKernel.Spec.revolveArcsSimple_holds`.

## Tags

simple closed curve, circular arc, outline
-/

open Set

namespace LeanKernel.Planar

open Spec
open Solid (Leg P2)

/-! ### Legs in their order -/

/-- Each leg starts where the one before it stops, the first at `p`, and the last stops at `q`. -/
def Linked (p : ℝ × ℝ) : List (P2 × Leg) → ℝ × ℝ → Prop
  | [], q => p = q
  | (a, l) :: L, q => pt2 a = p ∧ Linked (pt2 l.stop) L q

/-- Each leg with the point that it starts from. -/
def follow (a : P2) : List Leg → List (P2 × Leg)
  | [] => []
  | l :: legs => (a, l) :: follow l.stop legs

/-- The point where the last leg stops. -/
def lastStop (a : P2) : List Leg → P2
  | [] => a
  | l :: legs => lastStop l.stop legs

theorem linked_follow : ∀ (legs : List Leg) (a : P2), Linked (pt2 a) (follow a legs) (pt2 (lastStop a legs))
  | [], _ => rfl
  | l :: legs, _ => ⟨rfl, linked_follow legs l.stop⟩

theorem getLast?_starts : ∀ (legs : List Leg) (a : P2), (a :: legs.map Leg.stop).getLast? = some (lastStop a legs)
  | [], _ => rfl
  | l :: legs, a => by
    rw [List.map_cons, List.getLast?_cons_cons]
    exact getLast?_starts legs l.stop

theorem zip_starts : ∀ (legs : List Leg) (a : P2) (tail : List Leg), tail.length ≤ 1 →
    (a :: legs.map Leg.stop).zip (legs ++ tail) = follow a (legs ++ tail)
  | [], a, tail, h => by
    match tail, h with
    | [], _ => rfl
    | [l], _ => rfl
  | l :: legs, a, tail, h => by
    simp only [List.map_cons, List.cons_append, List.zip_cons_cons, follow]
    rw [zip_starts legs l.stop tail h]

theorem lastStop_append (l : Leg) : ∀ (legs : List Leg) (a : P2), lastStop a (legs ++ [l]) = l.stop
  | [], _ => rfl
  | m :: legs, _ => lastStop_append l legs m.stop

/-- What the kernel leaves out of an outline: straight legs of no length. -/
def long : P2 × Leg → Bool
  | (a, .to b) => a != b
  | _ => true

theorem Linked.filter : ∀ {L : List (P2 × Leg)} {p q : ℝ × ℝ}, (∀ x ∈ L, FitP x.1 ∧ legFit x.2) → Linked p L q →
    Linked p (L.filter long) q
  | [], _, _, _, h => h
  | (a, l) :: L, p, q, fit, h => by
    have ih := Linked.filter (fun x m => fit x (List.mem_cons_of_mem _ m)) h.2
    by_cases k : long (a, l) = true
    · rw [List.filter_cons_of_pos k]
      exact ⟨h.1, ih⟩
    · rw [List.filter_cons_of_neg k]
      cases l with
      | arc | bend => simp [long] at k
      | «to» b =>
        have f := fit _ (List.mem_cons_self ..)
        have : pt2 a = pt2 b := (p2_beq f.1 f.2).1 (by simpa [long, bne] using k)
        have e : p = pt2 (Leg.to b).stop := h.1.symm.trans this
        exact e ▸ ih

theorem Linked.get_next : ∀ {L : List (P2 × Leg)} {p q : ℝ × ℝ} {i : ℕ} {x y : P2 × Leg}, Linked p L q →
    L[i]? = some x → L[i + 1]? = some y → pt2 y.1 = pt2 x.2.stop
  | [], _, _, _, _, _, _, h, _ => by simp at h
  | [_], _, _, 0, _, _, _, _, h => by simp at h
  | x :: y :: L, _, _, 0, x', y', h, h1, h2 => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h1
    simp only [zero_add, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at h2
    subst h1 h2
    exact h.2.1
  | _ :: L, _, _, i + 1, _, _, h, h1, h2 => Linked.get_next h.2 (by simpa using h1) (by simpa using h2)

theorem Linked.get_first {L : List (P2 × Leg)} {p q : ℝ × ℝ} {x : P2 × Leg} (h : Linked p L q) (h1 : L[0]? = some x) :
    pt2 x.1 = p := by
  cases L with
  | nil => simp at h1
  | cons y L =>
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h1
    exact h1 ▸ h.1

theorem Linked.get_last : ∀ {L : List (P2 × Leg)} {p q : ℝ × ℝ} {i : ℕ} {x : P2 × Leg}, Linked p L q →
    L[i]? = some x → i + 1 = L.length → pt2 x.2.stop = q
  | [], _, _, _, _, _, h, _ => by simp at h
  | [_], _, _, 0, _, h, h1, _ => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h1
    exact h1 ▸ h.2
  | _ :: _ :: _, _, _, 0, _, _, _, h => by simp at h
  | _ :: L, _, _, i + 1, _, h, h1, h2 => Linked.get_last h.2 (by simpa using h1) (by simpa using h2)

theorem Linked.stops : ∀ {L : List (P2 × Leg)} {p q : ℝ × ℝ}, Linked p L q →
    p :: L.map (fun x => pt2 x.2.stop) = L.map (fun x => pt2 x.1) ++ [q]
  | [], _, _, h => by rw [show _ = _ from h]; rfl
  | (a, l) :: L, _, _, h => by
    rw [List.map_cons, List.map_cons, List.cons_append, ← Linked.stops h.2, h.1]

/-- The points of the legs, as the statements have them. -/
theorem Linked.pieces : ∀ {L : List (P2 × Leg)} {a : P2} {q : ℝ × ℝ}, Linked (pt2 a) L q →
    Spec.pieces a (L.map Prod.snd) = L.map fun x => legPoints (pt2 x.1) x.2
  | [], _, _, _ => rfl
  | (a', l) :: L, a, q, h => by
    have : Spec.pieces a (((a', l) :: L).map Prod.snd) = legPoints (pt2 a) l :: Spec.pieces l.stop (L.map Prod.snd) := rfl
    rw [this, Linked.pieces h.2, List.map_cons, h.1]

/-- The legs that the kernel takes, before it leaves out those of no length. -/
def closedLegs (start : P2) (legs : List Leg) : List Leg :=
  legs ++ if (start :: legs.map Leg.stop).getLast? == some start then [] else [Leg.to start]

theorem pieces_eq (start : P2) (legs : List Leg) :
    Leg.pieces start legs = (follow start (closedLegs start legs)).filter long := by
  unfold Leg.pieces closedLegs
  dsimp only
  rw [zip_starts _ _ _ (by split_ifs <;> simp)]
  congr 1

theorem fit_follow : ∀ {legs : List Leg} {a : P2}, FitP a → (∀ l ∈ legs, legFit l) →
    ∀ x ∈ follow a legs, FitP x.1 ∧ legFit x.2
  | [], _, _, _, _, h => by cases h
  | l :: legs, a, fa, fl, x, h => by
    have k := fl l (List.mem_cons_self ..)
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨fa, k⟩
    · exact fit_follow (legFit.stop k) (fun m mm => fl m (List.mem_cons_of_mem _ mm)) x h

theorem mem_follow : ∀ {legs : List Leg} {a : P2}, ∀ x ∈ follow a legs, x.2 ∈ legs
  | [], _, _, h => by cases h
  | l :: legs, a, x, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (mem_follow x h)

theorem mem_closedLegs {start : P2} {legs : List Leg} : ∀ l ∈ closedLegs start legs, l ∈ legs ∨ l = .to start := by
  intro l h
  rcases List.mem_append.1 h with h | h
  · exact .inl h
  · split_ifs at h
    · cases h
    · exact .inr (List.mem_singleton.1 h)

section Outline

variable {start : P2} {legs : List Leg} (fs : FitP start) (fl : ∀ l ∈ legs, legFit l)
include fs fl

theorem fit_closedLegs : ∀ l ∈ closedLegs start legs, legFit l := fun l h =>
  (mem_closedLegs l h).elim (fl l) fun e => e ▸ fs

theorem linked_closed : Linked (pt2 start) (follow start (closedLegs start legs)) (pt2 start) := by
  have h := linked_follow (closedLegs start legs) start
  have e : pt2 (lastStop start (closedLegs start legs)) = pt2 start := by
    unfold closedLegs
    split_ifs with k
    · rw [getLast?_starts] at k
      rw [List.append_nil]
      refine (p2_beq ?_ fs).1 (by simpa using k)
      have : ∀ (legs : List Leg) (a : P2), FitP a → (∀ l ∈ legs, legFit l) → FitP (lastStop a legs) := by
        intro legs
        induction legs with
        | nil => exact fun a fa _ => fa
        | cons l legs ih =>
          exact fun a fa fl => ih _ (legFit.stop (fl l (List.mem_cons_self ..))) fun m mm => fl m (List.mem_cons_of_mem _ mm)
      exact this legs start fs fl
    · rw [lastStop_append]; rfl
  rwa [e] at h

/-- The outline as the kernel reads it goes from its start back to it. -/
theorem pieces_linked : Linked (pt2 start) (Leg.pieces start legs) (pt2 start) := by
  rw [pieces_eq]
  exact (linked_closed fs fl).filter (fit_follow fs (fit_closedLegs fs fl))

theorem fit_pieces : ∀ x ∈ Leg.pieces start legs, FitP x.1 ∧ legFit x.2 := fun x h => by
  rw [pieces_eq] at h
  exact fit_follow fs (fit_closedLegs fs fl) x (List.mem_filter.1 h).1

omit fs fl in
theorem isArc_pieces (ar : ∀ l ∈ legs, IsArc l) : ∀ x ∈ Leg.pieces start legs, IsArc x.2 := fun x h => by
  rw [pieces_eq] at h
  rcases mem_closedLegs _ (mem_follow x (List.mem_filter.1 h).1) with k | k
  · exact ar _ k
  · rw [k]; trivial

theorem ne_pieces {a b : P2} (h : (a, Leg.to b) ∈ Leg.pieces start legs) : pt2 a ≠ pt2 b := fun e => by
  have f := fit_pieces fs fl _ h
  rw [pieces_eq] at h
  have := (List.mem_filter.1 h).2
  have k : (a == b) = true := (p2_beq f.1 f.2).2 e
  simp_all [long, bne]

end Outline

/-! ### What the kernel's test passes -/

/-- The points that the kernel takes two legs of an outline of `n` legs to share. -/
def sharedEnds (n i j : ℕ) (a : P2) (l : Leg) : List P2 :=
  (if j = i + 1 then [l.stop] else []) ++ if i = 0 ∧ j + 1 = n then [a] else []

private theorem orElse_none {α : Type} {a b : Option α} : (a <|> b) = none ↔ a = none ∧ b = none := by
  cases a <;> simp

/-- What the kernel's test of an outline says of it where it passes. -/
theorem passed {start : P2} {legs : List Leg} {at_ : P2 → P3} (h : Leg.notSimple start legs at_ = none) :
    Leg.pieces start legs ≠ [] ∧ (∀ x ∈ Leg.pieces start legs, Leg.unfit x.1 x.2 = none) ∧
      (1 < (Leg.pieces start legs).length → ∀ x ∈ Leg.pieces start legs, (x.2.stop == x.1) = false) ∧
        ∀ i j x y, i < j → (Leg.pieces start legs)[i]? = some x → (Leg.pieces start legs)[j]? = some y →
          Leg.meets x y (sharedEnds (Leg.pieces start legs).length i j x.1 x.2) = some [] := by
  unfold Leg.notSimple at h
  generalize Leg.pieces start legs = L at h ⊢
  dsimp only at h
  have h0 : L ≠ [] := by
    rintro rfl
    simp at h
  rw [ite_eq_right (by simpa using h0), orElse_none, orElse_none] at h
  obtain ⟨h1, h2, h3⟩ := h
  have mem : ∀ {x i}, L[i]? = some x → (x, i) ∈ L.zipIdx := fun h => List.mk_mem_zipIdx_iff_getElem?.2 h
  refine ⟨h0, fun x mx => ?_, fun two x mx => ?_, fun i j x y ij hi hj => ?_⟩
  · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 mx
    simpa using List.findSome?_eq_none_iff.1 h1 (x, i) (mem hi)
  · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 mx
    rw [ite_eq_right (by rw [List.length_zipIdx]; omega)] at h2
    have := List.findSome?_eq_none_iff.1 h2 (x, i) (mem hi)
    simpa [bne] using this
  · have k1 := List.findSome?_eq_none_iff.1 h3 (x, i) (mem hi)
    have m2 : (y, j) ∈ L.zipIdx.drop (i + 1) := List.mem_iff_getElem?.2 ⟨j - (i + 1), by
      rw [List.getElem?_drop, List.getElem?_zipIdx, show i + 1 + (j - (i + 1)) = j by omega, hj]; simp⟩
    have k2 := List.findSome?_eq_none_iff.1 k1 (y, j) m2
    dsimp only at k2
    have e : ((if j = i + 1 then [x.2.stop] else []) ++
        if (decide (i = 0) && decide (j + 1 = L.zipIdx.length)) = true then [x.1] else []) =
          sharedEnds L.length i j x.1 x.2 := by
      simp only [sharedEnds, List.length_zipIdx, Bool.and_eq_true, decide_eq_true_eq]
    rw [e] at k2
    split at k2
    · cases k2
    · assumption
    · cases k2

section Accepted

variable {start : P2} {legs : List Leg} (fs : FitP start) (fl : ∀ l ∈ legs, legFit l) (ar : ∀ l ∈ legs, IsArc l)
  {at_ : P2 → P3} (h : Leg.notSimple start legs at_ = none)
include fs fl ar h

theorem sound_pieces (two : 1 < (Leg.pieces start legs).length) : ∀ x ∈ Leg.pieces start legs, Sound x.1 x.2 := by
  intro x mx
  obtain ⟨-, h1, h2, -⟩ := passed h
  obtain ⟨f1, f2⟩ := fit_pieces fs fl x mx
  refine ⟨f1, f2, isArc_pieces ar x mx, h1 x mx, fun e => ?_⟩
  have := h2 two x mx
  rw [(p2_beq (legFit.stop f2) f1).2 e.symm] at this
  cases this

/-- Two legs of an outline that the kernel accepts meet only at the corner between them. -/
theorem meets_pieces {i j : ℕ} {x y : P2 × Leg} (ij : i < j) (hi : (Leg.pieces start legs)[i]? = some x)
    (hj : (Leg.pieces start legs)[j]? = some y) {z : ℝ × ℝ} (h1 : z ∈ legPoints (pt2 x.1) x.2)
    (h2 : z ∈ legPoints (pt2 y.1) y.2) :
    j = i + 1 ∧ z = pt2 x.2.stop ∨ i = 0 ∧ j + 1 = (Leg.pieces start legs).length ∧ z = pt2 x.1 := by
  have jl := (List.getElem?_eq_some_iff.1 hj).1
  have sx := sound_pieces fs fl ar h (by omega) x (List.mem_of_getElem? hi)
  have sy := sound_pieces fs fl ar h (by omega) y (List.mem_of_getElem? hj)
  have K := pieces_linked fs fl
  have next : j = i + 1 → pt2 y.1 = pt2 x.2.stop := by rintro rfl; exact K.get_next hi hj
  have last : i = 0 ∧ j + 1 = (Leg.pieces start legs).length → pt2 y.2.stop = pt2 x.1 := by
    rintro ⟨rfl, e⟩
    rw [K.get_last hj e, K.get_first hi]
  have mem : ∀ s ∈ sharedEnds (Leg.pieces start legs).length i j x.1 x.2, j = i + 1 ∧ s = x.2.stop ∨
      (i = 0 ∧ j + 1 = (Leg.pieces start legs).length) ∧ s = x.1 := by
    intro s ms
    rcases List.mem_append.1 ms with m | m <;> split_ifs at m with k
    · exact .inl ⟨k, List.mem_singleton.1 m⟩
    · cases m
    · exact .inr ⟨k, List.mem_singleton.1 m⟩
    · cases m
  obtain ⟨s, ms, rfl⟩ := meets_spec sx sy (S := sharedEnds (Leg.pieces start legs).length i j x.1 x.2) (fun s ms => by
      rcases mem s ms with ⟨-, rfl⟩ | ⟨-, rfl⟩
      exacts [legFit.stop sx.fit, sx.start]) (fun s ms => by
      rcases mem s ms with ⟨k, rfl⟩ | ⟨k, rfl⟩
      exacts [⟨.inr rfl, .inl (next k).symm⟩, ⟨.inl rfl, .inr (last k).symm⟩]) (by
      by_cases k1 : j = i + 1
      · by_cases k2 : i = 0 ∧ j + 1 = (Leg.pieces start legs).length
        · exact .inr ⟨next k1, last k2⟩
        · refine .inl fun s ms t mt => ?_
          rcases mem s ms with ⟨-, rfl⟩ | ⟨k, -⟩
          · rcases mem t mt with ⟨-, rfl⟩ | ⟨k, -⟩
            exacts [rfl, absurd k k2]
          · exact absurd k k2
      · refine .inl fun s ms t mt => ?_
        rcases mem s ms with ⟨k, -⟩ | ⟨-, rfl⟩
        · exact absurd k k1
        · rcases mem t mt with ⟨k, -⟩ | ⟨-, rfl⟩
          exacts [absurd k k1, rfl]) ((passed h).2.2.2 i j x y ij hi hj) h1 h2
  rcases mem s ms with ⟨k, rfl⟩ | ⟨k, rfl⟩
  exacts [.inl ⟨k, rfl⟩, .inr ⟨k.1, k.2, rfl⟩]

/-- An outline of segments and circular arcs that the kernel accepts is a simple closed curve. -/
theorem simplyClosed_of_notSimple : SimplyClosed start ((Leg.pieces start legs).map Prod.snd) := by
  have K := pieces_linked fs fl
  obtain ⟨h0, -⟩ := passed h
  have pos := List.length_pos_iff.2 h0
  refine ⟨?_, fun i j ij P hP Q hQ z hz => ?_⟩
  · rw [List.getLast?_map, List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
    simp only [Option.map_some, Option.some.injEq]
    exact K.get_last (List.getElem?_eq_getElem (by omega)) (by omega)
  · rw [K.pieces, List.getElem?_map, Option.mem_def, Option.map_eq_some_iff] at hP hQ
    obtain ⟨x, hx, rfl⟩ := hP
    obtain ⟨y, hy, rfl⟩ := hQ
    rcases meets_pieces fs fl ar h ij hx hy hz.1 hz.2 with ⟨k, rfl⟩ | ⟨rfl, k, rfl⟩
    · exact .inl ⟨k, by rw [List.getElem?_map, hx]; rfl⟩
    · exact .inr ⟨rfl, by rw [List.length_map]; exact k, K.get_first hx⟩

end Accepted

/-! ### The sides of the planar theory -/

/-- A leg as a side with what it cuts off beyond its chord. A conic arc has no such side here. -/
noncomputable def archOf : P2 × Leg → Arch
  | (a, .arc c ccw b) => arcSide (pt2 c) (pt2 a) (turnOf ccw) (pt2 b)
  | (a, l) => straight (pt2 a, pt2 l.stop)

theorem archOf_a (x : P2 × Leg) : (archOf x).a = pt2 x.1 := by obtain ⟨a, _ | _ | _⟩ := x <;> rfl
theorem archOf_b (x : P2 × Leg) : (archOf x).b = pt2 x.2.stop := by obtain ⟨a, _ | _ | _⟩ := x <;> rfl

theorem archOf_curve {x : P2 × Leg} (h : IsArc x.2) : (archOf x).curve = legPoints (pt2 x.1) x.2 := by
  obtain ⟨a, _ | _ | _⟩ := x
  · rfl
  · exact (legPoints_arc _ _ _ _).symm
  · exact h.elim

section Accepted

variable {start : P2} {legs : List Leg} (fs : FitP start) (fl : ∀ l ∈ legs, legFit l) (ar : ∀ l ∈ legs, IsArc l)
  {at_ : P2 → P3} (h : Leg.notSimple start legs at_ = none)
include fs fl ar h

/-- The sides of an outline of segments and circular arcs that the kernel accepts are a ring. -/
theorem ring_of_notSimple : Ring ((Leg.pieces start legs).map archOf) := by
  have K := pieces_linked fs fl
  obtain ⟨h0, h1, -⟩ := passed h
  have pos := List.length_pos_iff.2 h0
  refine ⟨by rwa [List.length_map], ?_, fun p mp => ?_, fun i j p q ij hp hq z z1 z2 => ?_, fun two p mp => ?_⟩
  · simp only [List.map_map, Function.comp_def, archOf_a, archOf_b]
    have k := K.stops
    have first := fun x => K.get_first (x := x)
    generalize Leg.pieces start legs = L at *
    match L, h0 with
    | x :: L, _ =>
      rw [List.map_cons (f := fun x : P2 × Leg => pt2 x.1), List.cons_append, List.cons.injEq] at k
      rw [k.2, List.map_cons, List.rotate_cons_succ, List.rotate_zero, k.1]
  · obtain ⟨⟨a, l⟩, mx, rfl⟩ := List.mem_map.1 mp
    have f := fit_pieces fs fl _ mx
    cases l with
    | bend => exact (isArc_pieces ar _ mx).elim
    | «to» b => exact .inr ⟨ne_pieces fs fl mx, rfl, rfl, rfl⟩
    | arc c t b => exact .inl (capped_arc f.1 f.2 (h1 _ mx))
  · rw [List.getElem?_map, Option.map_eq_some_iff] at hp hq
    obtain ⟨x, hx, rfl⟩ := hp
    obtain ⟨y, hy, rfl⟩ := hq
    rw [archOf_curve (isArc_pieces ar _ (List.mem_of_getElem? hx))] at z1
    rw [archOf_curve (isArc_pieces ar _ (List.mem_of_getElem? hy))] at z2
    rw [archOf_a, archOf_b, List.length_map]
    exact meets_pieces fs fl ar h ij hx hy z1 z2
  · obtain ⟨x, mx, rfl⟩ := List.mem_map.1 mp
    rw [archOf_a, archOf_b]
    exact (sound_pieces fs fl ar h (by simpa using two) x mx).ne

end Accepted

end LeanKernel.Planar

namespace LeanKernel.Spec

open Solid (Leg)

theorem extrudeArcsSimple_holds : extrudeArcsSimple := by
  intro start legs lo hi f1 f2 fl ar no
  unfold Solid.extrudePath at no
  split_ifs at no with h1 h2
  · simp [Solid.no] at no
  · simp [Solid.no] at no
  · split at no
    · simp [Solid.no] at no
    · rename_i k
      exact Planar.simplyClosed_of_notSimple ⟨f1, f2⟩ fl ar k

theorem revolveArcsSimple_holds : revolveArcsSimple := by
  intro start legs s f1 f2 fl ar no
  cases k : Leg.notSimple start legs (fun p => vec p.1 0 p.2) with
  | none => exact Planar.simplyClosed_of_notSimple ⟨f1, f2⟩ fl ar k
  | some why =>
    unfold Solid.revolvePath at no
    simp only [k] at no
    cases no

end LeanKernel.Spec
