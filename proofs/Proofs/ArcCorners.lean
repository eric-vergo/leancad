import Proofs.ArcOutline
import Proofs.ChordParts

/-!
# The polygon of the chords, and caps that are clear of it

In this file we read what `Solid.within` makes of an outline that the kernel accepts: the corners of the polygon of its
chords, and the cap of each arc with the test that it is clear of the other chords.

## Main definitions

* `LeanKernel.Planar.dedup`, `LeanKernel.Planar.cornersOf`: the corners as `Solid.within` lists them.
* `LeanKernel.Planar.capOf`: the cap of a leg as `Solid.within` has it.

## Main statements

* `LeanKernel.Planar.map_cornersOf`: the corners are the points where the legs start.
* `LeanKernel.Planar.clears_of_clear`: a cap that passes the kernel's test is clear of the chord.

## Tags

outline, polygon, circular segment
-/

open Set

namespace LeanKernel.Planar

open Spec
open Solid (Leg P2)

theorem _root_.LeanKernel.Surd.Eq.nonpos_iff {x : Surd} {v : ℝ} (a : x.Eq v) : x.sign ≤ 0 ↔ v ≤ 0 := by
  rw [← not_lt, ← not_lt, a.zero_lt_iff]

/-! ### The corners -/

/-- A list with each point that repeats the one before it left out. -/
def dedup (l : List P2) : List P2 := l.foldr (fun p acc => if acc.head? == some p then acc else p :: acc) []

/-- The corners of the polygon of the chords, as `Solid.within` lists them. -/
def cornersOf (start : P2) (legs : List Leg) : List P2 :=
  if (dedup (start :: legs.map Leg.stop)).getLast? == some start && (dedup (start :: legs.map Leg.stop)).length > 1 then
    (dedup (start :: legs.map Leg.stop)).dropLast else dedup (start :: legs.map Leg.stop)

theorem dedup_cons (a : P2) (l : List P2) :
    dedup (a :: l) = if (dedup l).head? == some a then dedup l else a :: dedup l := rfl

theorem mem_of_mem_dedup : ∀ {l : List P2} {p : P2}, p ∈ dedup l → p ∈ l
  | [], _, h => h
  | a :: l, p, h => by
    rw [dedup_cons] at h
    split_ifs at h
    · exact List.mem_cons_of_mem _ (mem_of_mem_dedup h)
    · rcases List.mem_cons.1 h with rfl | h
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (mem_of_mem_dedup h)

theorem head_dedup : ∀ (l : List P2) (a : P2), (∀ p ∈ a :: l, FitP p) →
    ∃ b r, dedup (a :: l) = b :: r ∧ pt2 b = pt2 a ∧ FitP b
  | [], a, h => ⟨a, [], rfl, rfl, h a (List.mem_cons_self ..)⟩
  | c :: l, a, h => by
    obtain ⟨b, r, e, eb, fb⟩ := head_dedup l c fun p m => h p (List.mem_cons_of_mem _ m)
    have fa := h a (List.mem_cons_self ..)
    rw [dedup_cons, e]
    split_ifs with k
    · exact ⟨b, r, rfl, (p2_beq fb fa).1 (by simpa using k), fb⟩
    · exact ⟨a, _, rfl, rfl, fa⟩

theorem dedup_cons_cons {a c : P2} {l : List P2} (h : ∀ p ∈ a :: c :: l, FitP p) :
    (pt2 c = pt2 a → dedup (a :: c :: l) = dedup (c :: l)) ∧
      (pt2 c ≠ pt2 a → dedup (a :: c :: l) = a :: dedup (c :: l)) := by
  obtain ⟨b, r, e, eb, fb⟩ := head_dedup l c fun p m => h p (List.mem_cons_of_mem _ m)
  have fa := h a (List.mem_cons_self ..)
  have k : ((dedup (c :: l)).head? == some a) = true ↔ pt2 c = pt2 a := by
    rw [e, ← eb]
    simpa using p2_beq fb fa
  rw [dedup_cons]
  exact ⟨fun n => ite_eq_left (k.2 n), fun n => ite_eq_right (mt k.1 n)⟩

theorem fit_stops {legs : List Leg} {a : P2} (fa : FitP a) (fl : ∀ l ∈ legs, legFit l) :
    ∀ p ∈ a :: legs.map Leg.stop, FitP p := by
  intro p m
  rcases List.mem_cons.1 m with rfl | m
  · exact fa
  · obtain ⟨l, ml, rfl⟩ := List.mem_map.1 m
    exact legFit.stop (fl l ml)

/-- Where no leg that the kernel takes ends where it starts, the points that are left are the starts of those legs, and
where the last leg stops. -/
theorem map_dedup : ∀ {legs : List Leg} {a : P2}, FitP a → (∀ l ∈ legs, legFit l) →
    (∀ x ∈ (follow a legs).filter long, pt2 x.1 ≠ pt2 x.2.stop) →
    (dedup (a :: legs.map Leg.stop)).map pt2 =
      ((follow a legs).filter long).map (fun x => pt2 x.1) ++ [pt2 (lastStop a legs)]
  | [], _, _, _, _ => rfl
  | l :: legs, a, fa, fl, ne => by
    have fs := legFit.stop (fl l (List.mem_cons_self ..))
    have fl' : ∀ m ∈ legs, legFit m := fun m mm => fl m (List.mem_cons_of_mem _ mm)
    have D := dedup_cons_cons (fit_stops (legs := l :: legs) fa fl)
    have ih := map_dedup fs fl' fun x m => ne x (by
      rw [follow, List.filter_cons]; split_ifs
      · exact List.mem_cons_of_mem _ m
      · exact m)
    rw [List.map_cons, follow]
    by_cases k : pt2 l.stop = pt2 a
    · have : long (a, l) = false := by
        by_contra n
        exact ne (a, l) (by rw [follow, List.filter_cons_of_pos (by simpa using n)]; exact List.mem_cons_self ..) k.symm
      rw [D.1 k, List.filter_cons_of_neg (by simp [this]), ih]; rfl
    · have : long (a, l) = true := by
        cases l with
        | arc | bend => rfl
        | «to» b => simpa [long, bne, Leg.stop] using mt (p2_beq fa fs).1 (Ne.symm k)
      rw [D.2 k, List.filter_cons_of_pos this, List.map_cons, ih]; rfl

/-- Where all the points are one, one is left. -/
theorem dedup_const : ∀ {l : List P2} {a : P2}, (∀ p ∈ a :: l, FitP p) → (∀ p ∈ l, pt2 p = pt2 a) →
    (dedup (a :: l)).map pt2 = [pt2 a]
  | [], _, _, _ => rfl
  | b :: l, a, fit, h => by
    have e := h b (List.mem_cons_self ..)
    rw [(dedup_cons_cons fit).1 e, dedup_const (fun p m => fit p (List.mem_cons_of_mem _ m))
      (fun p m => (h p (List.mem_cons_of_mem _ m)).trans e.symm), e]

section Outline

variable {start : P2} {legs : List Leg} (fs : FitP start) (fl : ∀ l ∈ legs, legFit l)
include fs fl

theorem fit_cornersOf : ∀ p ∈ cornersOf start legs, FitP p := by
  intro p m
  refine fit_stops fs fl p (mem_of_mem_dedup ?_)
  unfold cornersOf at m
  split_ifs at m
  · exact List.mem_of_mem_dropLast m
  · exact m

omit fs fl in
theorem mem_cornersOf {p : P2} (m : p ∈ cornersOf start legs) : p = start ∨ ∃ l ∈ legs, p = l.stop := by
  have : p ∈ start :: legs.map Leg.stop := by
    refine mem_of_mem_dedup ?_
    unfold cornersOf at m
    split_ifs at m
    · exact List.mem_of_mem_dropLast m
    · exact m
  rcases List.mem_cons.1 this with h | h
  · exact .inl h
  · obtain ⟨l, ml, e⟩ := List.mem_map.1 h
    exact .inr ⟨l, ml, e.symm⟩

/-- The corners of the polygon of the chords are the points where the legs start that the kernel takes. -/
theorem map_cornersOf (ne : Leg.pieces start legs ≠ [])
    (loop : 1 < (Leg.pieces start legs).length → ∀ x ∈ Leg.pieces start legs, pt2 x.1 ≠ pt2 x.2.stop) :
    (cornersOf start legs).map pt2 = (Leg.pieces start legs).map fun x => pt2 x.1 := by
  have fd := fit_stops fs fl
  have fD : ∀ p ∈ dedup (start :: legs.map Leg.stop), FitP p := fun p m => fd p (mem_of_mem_dedup m)
  have K := pieces_linked fs fl
  by_cases one : ∀ x ∈ Leg.pieces start legs, pt2 x.1 ≠ pt2 x.2.stop
  · -- Each leg goes somewhere.
    rw [pieces_eq] at one ne ⊢
    have L := getLast?_starts legs start
    have fL : FitP (lastStop start legs) := fd _ (List.mem_of_getLast? L)
    have last : ((start :: legs.map Leg.stop).getLast? == some start) = true ↔ pt2 (lastStop start legs) = pt2 start := by
      rw [L]; simpa using p2_beq fL fs
    have app : follow start (legs ++ [Leg.to start]) = follow start legs ++ [(lastStop start legs, Leg.to start)] := by
      have : ∀ (legs : List Leg) (a : P2) (l : Leg), follow a (legs ++ [l]) = follow a legs ++ [(lastStop a legs, l)] := by
        intro legs
        induction legs with
        | nil => intro a l; rfl
        | cons m legs ih => intro a l; simp only [List.cons_append, follow, ih, lastStop]
      exact this _ _ _
    have ne' : ∀ x ∈ (follow start legs).filter long, pt2 x.1 ≠ pt2 x.2.stop := fun x m => one x (by
      unfold closedLegs
      split_ifs
      · rwa [List.append_nil]
      · rw [app, List.filter_append]; exact List.mem_append_left _ m)
    have D := map_dedup fs fl ne'
    -- What the kernel asks of the last point.
    have Dl : ((dedup (start :: legs.map Leg.stop)).getLast? == some start) = true ↔ pt2 (lastStop start legs) = pt2 start := by
      have e := congrArg List.getLast? D
      rw [List.getLast?_map, List.getLast?_append, List.getLast?_singleton, Option.some_or, Option.map_eq_some_iff] at e
      obtain ⟨p, hp, e⟩ := e
      rw [hp, ← e]
      simpa using p2_beq (fD p (List.mem_of_getLast? hp)) fs
    unfold cornersOf
    by_cases c : pt2 (lastStop start legs) = pt2 start
    · have cl : closedLegs start legs = legs := by unfold closedLegs; rw [ite_eq_left (last.2 c), List.append_nil]
      rw [cl] at ne ⊢
      have len : (dedup (start :: legs.map Leg.stop)).length > 1 := by
        have := congrArg List.length D
        rw [List.length_map, List.length_append, List.length_map] at this
        have := List.length_pos_iff.2 ne
        simp only [List.length_singleton] at *
        omega
      rw [ite_eq_left (by rw [Dl.2 c]; simpa using len), List.map_dropLast, D, List.dropLast_concat]
    · have cl : closedLegs start legs = legs ++ [Leg.to start] := by
        unfold closedLegs; rw [ite_eq_right (mt last.1 c)]
      rw [cl, app, List.filter_append, List.map_append,
        ite_eq_right (by rw [Bool.and_eq_true, not_and]; exact fun k => absurd (Dl.1 k) c), D]
      have : long (lastStop start legs, Leg.to start) = true := by
        simpa [long, bne] using mt (p2_beq fL fs).1 c
      rw [List.filter_cons_of_pos this]; rfl
  · -- The outline is one leg that ends where it starts.
    push Not at one
    obtain ⟨x, mx, hx⟩ := one
    have len : (Leg.pieces start legs).length = 1 := by
      have := List.length_pos_iff.2 ne
      by_contra n
      exact loop (by omega) x mx hx
    obtain ⟨y, hy⟩ := List.length_eq_one_iff.1 len
    have K0 := K.get_first (x := y) (by rw [hy]; rfl)
    -- All the other legs stay where they are.
    have all : ∀ (ls : List Leg) (a : P2), FitP a → (∀ l ∈ ls, legFit l) →
        (∀ x ∈ (follow a ls).filter long, pt2 x.1 = pt2 x.2.stop) → ∀ p ∈ ls.map Leg.stop, pt2 p = pt2 a := by
      intro ls
      induction ls with
      | nil => intro a _ _ _ p m; cases m
      | cons l ls ih =>
        intro a fa fl h p m
        have fs := legFit.stop (fl l (List.mem_cons_self ..))
        have e : pt2 l.stop = pt2 a := by
          by_cases k : long (a, l) = true
          · exact (h (a, l) (by rw [follow, List.filter_cons_of_pos k]; exact List.mem_cons_self ..)).symm
          · cases l with
            | arc | bend => exact absurd rfl k
            | «to» b => exact ((p2_beq fa fs).1 (by simpa [long, bne, Leg.stop] using k)).symm
        rw [List.map_cons] at m
        rcases List.mem_cons.1 m with rfl | m
        · exact e
        · refine (ih l.stop fs (fun m mm => fl m (List.mem_cons_of_mem _ mm)) (fun x m => h x ?_) p m).trans e
          rw [follow, List.filter_cons]; split_ifs
          · exact List.mem_cons_of_mem _ m
          · exact m
    have stay := all (closedLegs start legs) start fs (fit_closedLegs fs fl) fun x m => by
      rw [← pieces_eq, hy, List.mem_singleton] at m
      rw [hy, List.mem_singleton] at mx
      rw [m, ← mx]; exact hx
    have D := dedup_const fd fun p m => stay p (by
      unfold closedLegs
      rw [List.map_append]; exact List.mem_append_left _ m)
    have l1 := congrArg List.length D
    rw [List.length_map, List.length_singleton] at l1
    unfold cornersOf
    rw [ite_eq_right (by rw [l1]; simp), D, hy, List.map_singleton, K0]

/-- The sides of the polygon of the chords are the chords of the legs. -/
theorem ends_cornersOf (ne : Leg.pieces start legs ≠ [])
    (loop : 1 < (Leg.pieces start legs).length → ∀ x ∈ Leg.pieces start legs, pt2 x.1 ≠ pt2 x.2.stop) :
    ends (cornersOf start legs) = (Leg.pieces start legs).map fun x => (pt2 x.1, pt2 x.2.stop) := by
  have M := map_cornersOf fs fl ne loop
  have K := (pieces_linked fs fl).stops
  have first := fun x => (pieces_linked fs fl).get_first (x := x)
  have e : ends (cornersOf start legs) = Solid.sides ((cornersOf start legs).map pt2) := by
    unfold ends Solid.sides
    rw [← List.map_drop, ← List.map_take, ← List.map_append, List.zip_map]
    rfl
  rw [e, M]
  generalize Leg.pieces start legs = L at *
  match L, ne with
  | x :: L, _ =>
    have x0 := first x rfl
    rw [List.map_cons (f := fun x : P2 × Leg => pt2 x.1), List.cons_append, List.cons.injEq] at K
    rw [List.map_cons, sides_cons, ← List.map_cons (f := fun x : P2 × Leg => pt2 x.1), x0, ← K.2, List.zip_map']

end Outline

/-! ### The caps -/

/-- The cap of an arc as `Solid.within` has it. -/
def arcCap (a c : P2) (ccw : Bool) (b : P2) : Solid.Cap :=
  ⟨⟨1, 0, 1, -2 * c.1, -2 * c.2, c.1 * c.1 + c.2 * c.2 - ((a.1 - c.1) * (a.1 - c.1) + (a.2 - c.2) * (a.2 - c.2))⟩,
    if ccw then b else a, if ccw then a else b,
    .inl (c, (a.1 - c.1) * (a.1 - c.1) + (a.2 - c.2) * (a.2 - c.2))⟩

section Cap

variable {a c b : P2} {ccw : Bool} (fa : FitP a) (f : legFit (.arc c ccw b))
include fa f

theorem conic_arcCap : (arcCap a c ccw b).conic.Fit ∧
    ∀ z, conicAt (arcCap a c ccw b).conic z = dsq (pt2 c) z - dsq (pt2 c) (pt2 a) := by
  have a1 := eq_self fa.1; have a2 := eq_self fa.2
  have c1 := eq_self f.1; have c2 := eq_self f.2.1
  have h4 : (-2 * c.1).Eq (-2 * c.1.val) := by values
  have h5 : (-2 * c.2).Eq (-2 * c.2.val) := by values
  have h6 : (c.1 * c.1 + c.2 * c.2 - ((a.1 - c.1) * (a.1 - c.1) + (a.2 - c.2) * (a.2 - c.2))).Eq
      (c.1.val * c.1.val + c.2.val * c.2.val - ((a.1.val - c.1.val) * (a.1.val - c.1.val) +
        (a.2.val - c.2.val) * (a.2.val - c.2.val))) := by values
  refine ⟨⟨eq_one.1, eq_zero.1, eq_one.1, h4.1, h5.1, h6.1⟩, fun z => ?_⟩
  simp only [conicAt, arcCap, eq_one.2, eq_zero.2, h4.2, h5.2, h6.2, dsq, pt2]
  ring

omit fa f in
theorem chord_arcCap (z : ℝ × ℝ) : cross2 (pt2 (arcCap a c ccw b).a) (pt2 (arcCap a c ccw b).b) z =
    -(turnOf ccw : ℝ) * cross2 (pt2 a) (pt2 b) z := by
  cases ccw
  · simp [arcCap, turnOf]
  · simp only [arcCap, turnOf, ite_true, Int.cast_one, cross2]; ring

theorem fit_arcCap : FitP (arcCap a c ccw b).a ∧ FitP (arcCap a c ccw b).b := by
  cases ccw
  · exact ⟨fa, f.2.2⟩
  · exact ⟨f.2.2, fa⟩

theorem interior_arc (h : Leg.unfit a (.arc c ccw b) = none) (ab : pt2 a ≠ pt2 b) {z : ℝ × ℝ}
    (hz : z ∈ interior (archOf (a, .arc c ccw b)).cap) :
    dsq (pt2 c) z < dsq (pt2 c) (pt2 a) ∧ 0 < -(turnOf ccw : ℝ) * cross2 (pt2 a) (pt2 b) z := by
  have C : (archOf (a, .arc c ccw b)).Capped := capped_arc fa f h
  obtain ⟨-, on⟩ := arc_unfit fa f h
  obtain ⟨h1, h2⟩ : dsq (pt2 c) z ≤ dsq (pt2 c) (pt2 a) ∧ 0 ≤ -(turnOf ccw : ℝ) * cross2 (pt2 a) (pt2 b) z :=
    interior_subset hz
  constructor
  · refine lt_of_le_of_ne h1 fun e => C.curve_out z ?_ hz
    rw [archOf_curve (x := (a, .arc c ccw b)) trivial]
    exact (mem_legPoints_arc fa f h).2 ⟨e, h2⟩
  · refine lt_of_le_of_ne h2 fun e => C.chord_out z ?_ hz
    have s0 : -(turnOf ccw : ℝ) ≠ 0 := by rcases turnOf_or ccw with e | e <;> rw [e] <;> norm_num
    exact mem_chord on ab ((mul_eq_zero.1 e.symm).resolve_left s0) h1

/-- A segment that the kernel finds to be nowhere inside the circle of a cap is so. -/
theorem off_of_misses {p q : P2} (fp : FitP p) (fq : FitP q) (k : (arcCap a c ccw b).misses p q = true) :
    ∀ z ∈ segment ℝ (pt2 p) (pt2 q), dsq (pt2 c) (pt2 a) ≤ dsq (pt2 c) z := by
  obtain ⟨fc, vc⟩ := conic_arcCap (ccw := ccw) fa f
  have p1 := eq_self fp.1; have p2 := eq_self fp.2
  have q1 := eq_self fq.1; have q2 := eq_self fq.2
  unfold Solid.Cap.misses at k
  dsimp only at k
  have fm : FitP ((p.1 + q.1) / 2, (p.2 + q.2) / 2) :=
    ⟨((p1.add q1).div (eqNat 2)).1, ((p2.add q2).div (eqNat 2)).1⟩
  have F := conicAt_eq fc fp
  have G := conicAt_eq fc fq
  have H := conicAt_eq fc fm
  have M := (eqNat 2).mul ((F.add G).sub ((eqNat 2).mul H))
  have K := (G.sub F).sub M
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, ge_iff_le] at k
  rw [F.nonneg_iff, G.nonneg_iff, K.nonneg_iff, (K.add ((eqNat 2).mul M)).nonpos_iff,
    ((((eqNat 4).mul M).mul F).sub (K.mul K)).nonneg_iff, vc, vc, vc] at k
  -- The value along the chord is a polynomial of the second degree.
  have mid : pt2 ((p.1 + q.1) / 2, (p.2 + q.2) / 2) =
      (((pt2 p).1 + (pt2 q).1) / 2, ((pt2 p).2 + (pt2 q).2) / 2) :=
    Prod.ext ((p1.add q1).div (eqNat 2)).2 ((p2.add q2).div (eqNat 2)).2
  rw [mid] at k
  have along : ∀ u v : ℝ, u + v = 1 → ∀ F0 G0 H0 : ℝ, F0 = dsq (pt2 c) (pt2 p) - dsq (pt2 c) (pt2 a) →
      G0 = dsq (pt2 c) (pt2 q) - dsq (pt2 c) (pt2 a) →
      H0 = dsq (pt2 c) (((pt2 p).1 + (pt2 q).1) / 2, ((pt2 p).2 + (pt2 q).2) / 2) - dsq (pt2 c) (pt2 a) →
      dsq (pt2 c) (u • pt2 p + v • pt2 q) - dsq (pt2 c) (pt2 a) =
        F0 + (G0 - F0 - 2 * (F0 + G0 - 2 * H0)) * v + 2 * (F0 + G0 - 2 * H0) * v * v := by
    rintro u v uv _ _ _ rfl rfl rfl
    obtain rfl : u = 1 - v := by linarith
    simp only [dsq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  have size : ∀ F0 G0 H0 : ℝ, F0 = dsq (pt2 c) (pt2 p) - dsq (pt2 c) (pt2 a) →
      G0 = dsq (pt2 c) (pt2 q) - dsq (pt2 c) (pt2 a) →
      H0 = dsq (pt2 c) (((pt2 p).1 + (pt2 q).1) / 2, ((pt2 p).2 + (pt2 q).2) / 2) - dsq (pt2 c) (pt2 a) →
      0 ≤ 2 * (F0 + G0 - 2 * H0) := by
    rintro _ _ _ rfl rfl rfl
    have := dsq_nonneg (pt2 p) (pt2 q)
    have e : dsq (pt2 p) (pt2 q) = 2 * (dsq (pt2 c) (pt2 p) - dsq (pt2 c) (pt2 a) +
        (dsq (pt2 c) (pt2 q) - dsq (pt2 c) (pt2 a)) - 2 * (dsq (pt2 c) (((pt2 p).1 + (pt2 q).1) / 2,
          ((pt2 p).2 + (pt2 q).2) / 2) - dsq (pt2 c) (pt2 a))) := by simp only [dsq]; ring
    linarith
  generalize hF : dsq (pt2 c) (pt2 p) - dsq (pt2 c) (pt2 a) = F0 at k
  generalize hG : dsq (pt2 c) (pt2 q) - dsq (pt2 c) (pt2 a) = G0 at k
  generalize hH : dsq (pt2 c) (((pt2 p).1 + (pt2 q).1) / 2, ((pt2 p).2 + (pt2 q).2) / 2) - dsq (pt2 c) (pt2 a) = H0 at k
  have along := fun u v uv => along u v uv F0 G0 H0 hF.symm hG.symm hH.symm
  have size := size F0 G0 H0 hF.symm hG.symm hH.symm
  have two : (OfNat.ofNat 2 : ℝ) = 2 := rfl
  generalize hK : G0 - F0 - 2 * (F0 + G0 - 2 * H0) = K0 at along k
  generalize hM : 2 * (F0 + G0 - 2 * H0) = M0 at along size k
  rintro z ⟨u, v, u0, v0, uv, rfl⟩
  have e := along u v uv
  suffices 0 ≤ F0 + K0 * v + M0 * v * v by linarith
  obtain ⟨⟨k1, k2⟩, (k3 | k3) | k3⟩ := k
  · have := mul_nonneg k3 v0; have := mul_nonneg (mul_nonneg size v0) v0
    linarith
  · obtain rfl : v = 1 - u := by linarith
    have := mul_nonneg (neg_nonneg.2 k3) u0; have := mul_nonneg (mul_nonneg size u0) u0
    have g : G0 = F0 + K0 + M0 := by rw [← hK, ← hM]; ring
    nlinarith
  · rcases size.eq_or_lt with m0 | m0
    · rw [← m0] at k3 ⊢
      have : K0 = 0 := by nlinarith [mul_self_nonneg K0]
      rw [this]; linarith
    · by_contra n
      nlinarith [mul_pos m0 (neg_pos.2 (not_le.1 n)), mul_self_nonneg (2 * M0 * v + K0)]

/-- The point where a segment with an end on either side of the chord's line crosses it. -/
theorem crossing_spec {p q : P2} (fp : FitP p) (fq : FitP q) :
    let s := fun z => -(turnOf ccw : ℝ) * cross2 (pt2 a) (pt2 b) z
    FitP ((arcCap a c ccw b).crossing p q) ∧ pt2 ((arcCap a c ccw b).crossing p q) =
      (s (pt2 q) / (s (pt2 q) - s (pt2 p))) • pt2 p + (-s (pt2 p) / (s (pt2 q) - s (pt2 p))) • pt2 q := by
  intro s
  obtain ⟨f1, f2⟩ := fit_arcCap (ccw := ccw) fa f
  have p1 := eq_self fp.1; have p2 := eq_self fp.2
  have q1 := eq_self fq.1; have q2 := eq_self fq.2
  have off : ∀ {z : P2}, FitP z → (((arcCap a c ccw b).b.1 - (arcCap a c ccw b).a.1) * (z.2 - (arcCap a c ccw b).a.2) -
      ((arcCap a c ccw b).b.2 - (arcCap a c ccw b).a.2) * (z.1 - (arcCap a c ccw b).a.1)).Eq (s (pt2 z)) := fun {z} fz => by
    have z1 := eq_self fz.1; have z2 := eq_self fz.2
    have a1 := eq_self f1.1; have a2 := eq_self f1.2
    have b1 := eq_self f2.1; have b2 := eq_self f2.2
    have e := (((b1.sub a1).mul (z2.sub a2)).sub ((b2.sub a2).mul (z1.sub a1)))
    exact ⟨e.1, e.2.trans (chord_arcCap (a := a) (c := c) (b := b) (ccw := ccw) (pt2 z))⟩
  have x := off fp; have y := off fq
  have m1 := ((p1.mul y).sub (q1.mul x)).div (y.sub x)
  have m2 := ((p2.mul y).sub (q2.mul x)).div (y.sub x)
  refine ⟨⟨m1.1, m2.1⟩, Prod.ext (m1.2.trans ?_) (m2.2.trans ?_)⟩
  all_goals
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, pt2]
    ring

/-- A cap is clear of a segment that leaves its chord's line to the cap's side and is nowhere inside the circle there. -/
theorem clears_of_off (h : Leg.unfit a (.arc c ccw b) = none) (ab : pt2 a ≠ pt2 b) {x y : ℝ × ℝ}
    (off : ∀ z ∈ segment ℝ x y, 0 ≤ -(turnOf ccw : ℝ) * cross2 (pt2 a) (pt2 b) z → dsq (pt2 c) (pt2 a) ≤ dsq (pt2 c) z) :
    (archOf (a, .arc c ccw b)).Clears x y := by
  obtain ⟨-, on⟩ := arc_unfit fa f h
  refine ⟨fun z hz hi => ?_, fun y hy hz => ?_⟩
  · have i := interior_arc fa f h ab hi
    exact absurd i.1 (not_lt.2 (off z hz i.2.le))
  · obtain ⟨u, v, u0, v0, uv, rfl⟩ := hy
    change u • pt2 a + v • pt2 b ∈ _ at hz
    have zero : cross2 (pt2 a) (pt2 b) (u • pt2 a + v • pt2 b) = 0 := by
      rw [cross2_combo uv]; simp only [cross2]; ring
    refine absurd (off _ hz (by rw [zero, mul_zero])) (not_le.2 ?_)
    rw [dsq_combo _ _ _ uv, on]
    have := mul_pos (mul_pos u0 v0) (dsq_pos ab.symm)
    have e : u * dsq (pt2 c) (pt2 a) + v * dsq (pt2 c) (pt2 a) = dsq (pt2 c) (pt2 a) := by rw [← add_mul, uv, one_mul]
    linarith

/-- What crosses the chord's line and is nowhere inside the circle from there on is so on the cap's whole side of that line. -/
theorem off_of_crossing {p q : P2} (fp : FitP p) (fq : FitP q)
    (hp : -(turnOf ccw : ℝ) * cross2 (pt2 a) (pt2 b) (pt2 p) < 0) (hq : 0 < -(turnOf ccw : ℝ) * cross2 (pt2 a) (pt2 b) (pt2 q))
    (k : (arcCap a c ccw b).misses ((arcCap a c ccw b).crossing p q) q = true) :
    ∀ z ∈ segment ℝ (pt2 p) (pt2 q), 0 ≤ -(turnOf ccw : ℝ) * cross2 (pt2 a) (pt2 b) z → dsq (pt2 c) (pt2 a) ≤ dsq (pt2 c) z := by
  obtain ⟨fm, em⟩ := crossing_spec (ccw := ccw) fa f fp fq
  have off := off_of_misses fa f fm fq k
  rintro z ⟨u, v, u0, v0, uv, rfl⟩ hz
  refine off _ ?_
  rw [cross2_combo uv] at hz
  rw [em]
  dsimp only
  generalize hX : -(turnOf ccw : ℝ) * cross2 (pt2 a) (pt2 b) (pt2 p) = X at *
  generalize hY : -(turnOf ccw : ℝ) * cross2 (pt2 a) (pt2 b) (pt2 q) = Y at *
  have hz : 0 ≤ u * X + v * Y := by rw [← hX, ← hY]; linarith
  have d : 0 < Y - X := by linarith
  refine ⟨u * (Y - X) / Y, (u * X + v * Y) / Y, by positivity, by positivity, ?_, ?_⟩
  · field_simp
    linear_combination Y * uv
  · ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> field_simp <;> ring

/-- A cap that passes the kernel's test is clear of the chord. -/
theorem clears_of_clear (h : Leg.unfit a (.arc c ccw b) = none) (ab : pt2 a ≠ pt2 b) {p q : P2} (fp : FitP p)
    (fq : FitP q) (k : (arcCap a c ccw b).clear (p, q) = true) :
    (archOf (a, .arc c ccw b)).Clears (pt2 p) (pt2 q) := by
  obtain ⟨f1, f2⟩ := fit_arcCap (ccw := ccw) fa f
  have T : (archOf (a, .arc c ccw b)).turn = turnOf ccw := rfl
  have A : (archOf (a, .arc c ccw b)).a = pt2 a := rfl
  have B : (archOf (a, .arc c ccw b)).b = pt2 b := rfl
  have L : ∀ {r : P2}, FitP r → Solid.left (arcCap a c ccw b).a (arcCap a c ccw b).b r =
      ((SignType.sign (-(turnOf ccw : ℝ) * cross2 (pt2 a) (pt2 b) (pt2 r)) : SignType) : ℤ) := fun fr => by
    rw [left_spec f1 f2 fr, chord_arcCap]
  have neg : ∀ {x : ℝ}, ((SignType.sign x : SignType) : ℤ) < 0 → x < 0 := fun {x} h => by
    by_contra n
    exact absurd h (not_lt.2 (sign_cast_nonneg_iff.2 (not_lt.1 n)))
  have pos : ∀ {x : ℝ}, 0 < ((SignType.sign x : SignType) : ℤ) → 0 < x := fun {x} h => by
    by_contra n
    exact absurd h (not_lt.2 (sign_cast_nonpos_iff.2 (not_lt.1 n)))
  unfold Solid.Cap.clear at k
  dsimp only at k
  rw [L fp, L fq] at k
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at k
  rcases k with ((⟨⟨k1, k2⟩, k3⟩ | k) | ⟨⟨k1, k2⟩, k3⟩) | ⟨⟨k1, k2⟩, k3⟩
  · -- The chord is beyond the chord of the cap.
    have k1 := sign_cast_nonpos_iff.1 k1
    have k2 := sign_cast_nonpos_iff.1 k2
    constructor
    · rintro z ⟨u, v, u0, v0, uv, rfl⟩ hz
      have := (interior_arc fa f h ab hz).2
      rw [cross2_combo uv] at this
      nlinarith [mul_nonneg u0 (neg_nonneg.2 k1), mul_nonneg v0 (neg_nonneg.2 k2)]
    · intro y _ _
      rw [T, A, B]
      refine ⟨by linarith, by linarith, ?_⟩
      rcases k3 with k3 | k3
      · exact .inl (by linarith [neg k3])
      · exact .inr (by linarith [neg k3])
  · -- The chord is nowhere inside the circle.
    exact clears_of_off fa f h ab fun z hz _ => off_of_misses fa f fp fq k z hz
  · -- The chord crosses the line of the cap's chord, and is nowhere inside the circle beyond it.
    exact clears_of_off fa f h ab (off_of_crossing fa f fp fq (neg k1) (pos k2) k3)
  · exact clears_of_off fa f h ab fun z hz =>
      off_of_crossing fa f fq fp (neg k1) (pos k2) k3 z (segment_symm ℝ (pt2 p) (pt2 q) ▸ hz)

end Cap

end LeanKernel.Planar
