import Proofs.ArcCorners
import Proofs.Fan

/-!
# What the kernel puts together over an outline with arcs

In this file we prove that `Solid.within`, for an outline of segments and circular arcs that the kernel accepts, holds
the points over the inside of the outline, but for those over a thin set of the plane. What the solids are that it puts
together does not matter here: they may be prisms or solids of revolution. We take them by a map `π` of space to the
plane of the outline, and by what else they ask of a point.

## Main definitions

* `LeanKernel.Planar.Stands`: the solid holds the points over a set of the plane, but for those over a thin set.

## Main statements

* `LeanKernel.Planar.stands_within`: `Solid.within` stands over the inside of the outline.

## Tags

extrusion, solid of revolution, circular arc, even-odd rule
-/

open Set Filter Topology

namespace LeanKernel.Planar

open Spec
open Solid (Leg P2 Cap)

/-! ### The recipe -/

/-- The cap of a leg that has one, with whether it turns to the left, as `Solid.within` lists it. -/
def capMark : P2 × Leg → Option (Bool × Cap)
  | (_, .to _) => none
  | (a, .arc c turn b) => some (turn, arcCap a c turn b)
  | (a, .bend p w2 b) => some (Solid.left a b p < 0,
      ⟨Conic.blend (if Solid.left a b p < 0 then b else a) p (if Solid.left a b p < 0 then a else b) w2,
        if Solid.left a b p < 0 then b else a, if Solid.left a b p < 0 then a else b, .inr (p, w2)⟩)

/-- The caps of an outline with the places of their legs. -/
def capsOf (L : List (P2 × Leg)) : List (ℕ × Bool × Cap) := (L.map capMark).zipIdx.filterMap fun (x, i) => x.map (i, ·)

/-- Whether each cap is clear of the chords of the other legs. -/
def apartOf (L : List (P2 × Leg)) : Bool := (capsOf L).all fun (i, _, cap) =>
  L.zipIdx.all fun (x, j) => i == j || cap.clear (x.1, x.2.stop)

/-- Whether a cap turns the way that the corners do. -/
def withTurn (start : P2) (legs : List Leg) (turn : Bool) : Bool :=
  turn == decide ((Solid.twiceArea (cornersOf start legs)).sign ≥ 0)

/-- The sides that `Solid.within` lists: the ends of each leg, with its cap if it has one. -/
def listed (L : List (P2 × Leg)) : List ((P2 × P2) × Option (Bool × Cap)) :=
  L.filterMap fun (a, l) => match l with
      | .to b => if a == b then none else some ((a, b), (none : Option (Bool × Cap)))
      | .arc c turn b =>
        let r2 := (a.1 - c.1) * (a.1 - c.1) + (a.2 - c.2) * (a.2 - c.2)
        let (s, t) := if turn then (b, a) else (a, b)
        some ((a, b), some (turn, ⟨⟨1, 0, 1, -2 * c.1, -2 * c.2, c.1 * c.1 + c.2 * c.2 - r2⟩, s, t, .inl (c, r2)⟩))
      | .bend p w2 b =>
        let turn := Solid.left a b p < 0
        let (s, t) := if turn then (b, a) else (a, b)
        some ((a, b), some (turn, ⟨Conic.blend s p t w2, s, t, .inr (p, w2)⟩))

theorem listed_eq (L : List (P2 × Leg)) : listed L =
    (L.filter fun | (a, .to b) => a != b | _ => true).map fun x => ((x.1, x.2.stop), capMark x) := by
  unfold listed
  induction L with
  | nil => rfl
  | cons x L ih =>
    obtain ⟨a, l⟩ := x
    cases l with
    | «to» b =>
      by_cases k : (a == b) = true
      · rw [List.filterMap_cons_none (by simp [k]), List.filter_cons_of_neg (by simp [bne, k]), ih]
      · rw [List.filterMap_cons_some (b := ((a, b), none)) (by simp [k]), List.filter_cons_of_pos (by simpa [bne] using k),
          ih]
        rfl
    | arc c turn b =>
      rw [List.filterMap_cons_some (b := ((a, b), capMark (a, .arc c turn b))) (by cases turn <;> rfl),
        List.filter_cons_of_pos rfl, ih]
      rfl
    | bend p w2 b =>
      rw [List.filterMap_cons_some (b := ((a, b), capMark (a, .bend p w2 b)))
        (by by_cases k : Solid.left a b p < 0 <;> simp [k, capMark]), List.filter_cons_of_pos rfl, ih]
      rfl

/-- What `Solid.within` makes of its corners and the sides that it lists. -/
def joined (corners : List P2) (all : List ((P2 × P2) × Option (Bool × Cap))) (flat : List P2 → Solid)
    (round : Cap → Solid) : Solid :=
  let caps := all.zipIdx.filterMap fun ((_, x), i) => x.map (i, ·)
  let parts := solidParts (Solid.convexParts corners.length (Solid.ccw corners))
  let apart := caps.all fun (i, _, cap) => all.zipIdx.all fun ((side, _), j) => i == j || cap.clear side
  if !(Solid.twiceArea corners).isZero && apart && Solid.cutWhole (Solid.ccw corners) parts then
    let (added, cut) := caps.partition fun (_, turn, _) => turn == ((Solid.twiceArea corners).sign ≥ 0)
    Solid.cuts (Solid.unions (parts.map flat ++ added.map fun (_, _, cap) => round cap))
      (cut.map fun (_, _, cap) => round cap)
  else
    let l := (fan corners).map flat ++ caps.map fun (_, _, cap) => round cap
    Solid.odd l.length l

theorem within_eq (start : P2) (legs : List Leg) (flat : List P2 → Solid) (round : Cap → Solid) :
    Solid.within start legs flat round =
      if (!(Solid.twiceArea (cornersOf start legs)).isZero && apartOf (Leg.pieces start legs) &&
          Solid.cutWhole (Solid.ccw (cornersOf start legs))
            (solidParts (Solid.convexParts (cornersOf start legs).length (Solid.ccw (cornersOf start legs))))) = true then
        Solid.cuts (Solid.unions ((solidParts (Solid.convexParts (cornersOf start legs).length
            (Solid.ccw (cornersOf start legs)))).map flat ++
          ((capsOf (Leg.pieces start legs)).filter fun y => withTurn start legs y.2.1 == true).map fun y => round y.2.2))
          (((capsOf (Leg.pieces start legs)).filter fun y => withTurn start legs y.2.1 == false).map fun y => round y.2.2)
      else Solid.odd ((fan (cornersOf start legs)).map flat ++
          (capsOf (Leg.pieces start legs)).map fun y => round y.2.2).length
        ((fan (cornersOf start legs)).map flat ++ (capsOf (Leg.pieces start legs)).map fun y => round y.2.2) := by
  have e : Solid.within start legs flat round = joined (cornersOf start legs) (listed
    ((start :: legs.map Leg.stop).zip (legs ++ if ((start :: legs.map Leg.stop).getLast? == some start) = true
      then [] else [Leg.to start]))) flat round := rfl
  rw [e, listed_eq]
  change joined (cornersOf start legs) ((Leg.pieces start legs).map fun x => ((x.1, x.2.stop), capMark x)) flat round = _
  generalize hL : Leg.pieces start legs = L
  have caps : ((L.map fun x => ((x.1, x.2.stop), capMark x)).zipIdx.filterMap fun ((_, x), i) => x.map (i, ·)) =
      capsOf L := by
    unfold capsOf
    rw [List.zipIdx_map, List.zipIdx_map, List.filterMap_map, List.filterMap_map]
    rfl
  have apart : ((capsOf L).all fun (i, _, cap) => (L.map fun x => ((x.1, x.2.stop), capMark x)).zipIdx.all
      fun ((side, _), j) => i == j || cap.clear side) = apartOf L := by
    unfold apartOf
    rw [List.zipIdx_map]
    simp only [List.all_map]
    rfl
  unfold joined
  dsimp only
  rw [caps, apart, List.partition_eq_filter_filter]
  have f1 : ((capsOf L).filter fun y => withTurn start legs y.2.1 == true) =
      (capsOf L).filter fun y => y.2.1 == decide ((Solid.twiceArea (cornersOf start legs)).sign ≥ 0) :=
    List.filter_congr fun y _ => by simp [withTurn]
  have f2 : ((capsOf L).filter fun y => withTurn start legs y.2.1 == false) =
      (capsOf L).filter (not ∘ fun y => y.2.1 == decide ((Solid.twiceArea (cornersOf start legs)).sign ≥ 0)) :=
    List.filter_congr fun y _ => by simp only [withTurn, Function.comp_apply]; cases (y.2.1 == _) <;> rfl
  rw [f1, f2]

/-! ### Solids over a set of the plane -/

/-- The solid holds the points that `π` puts in `A` and that are in `Z`, but for those that it puts in some thin set. -/
def Stands (π : Space → ℝ × ℝ) (Z : Set Space) (s : Solid) (A : Set (ℝ × ℝ)) : Prop :=
  ∃ N : Set (ℝ × ℝ), Thin N ∧ ∀ x, π x ∉ N → (x ∈ s.points ↔ π x ∈ A ∧ x ∈ Z)

theorem exists_thin {ι X : Type*} {L : List ι} {π : X → ℝ × ℝ} {φ : ι → X → Prop}
    (h : ∀ i ∈ L, ∃ N : Set (ℝ × ℝ), Thin N ∧ ∀ x, π x ∉ N → φ i x) :
    ∃ N : Set (ℝ × ℝ), Thin N ∧ ∀ x, π x ∉ N → ∀ i ∈ L, φ i x := by
  choose! N hN k using h
  refine ⟨⋃ i ∈ L, N i, Thin.biUnion hN, fun x hx i mi => k i mi x fun m => hx (mem_iUnion₂.2 ⟨i, mi, m⟩)⟩

theorem points_cuts : ∀ (l : List Solid) (a : Solid) (x : Space),
    x ∈ (Solid.cuts a l).points ↔ x ∈ a.points ∧ ∀ s ∈ l, x ∉ s.points
  | [], a, x => by simp [Solid.cuts]
  | b :: l, a, x => by
    have e : Solid.cuts a (b :: l) = Solid.cuts (a \ b) l := rfl
    have d : x ∈ (a \ b).points ↔ x ∈ a.points ∧ x ∉ b.points := Iff.rfl
    rw [e, points_cuts l, d, List.forall_mem_cons, and_assoc]

theorem no_cuts : ∀ {l : List Solid} {a : Solid}, (Solid.cuts a l).no = none → a.no = none ∧ ∀ s ∈ l, s.no = none
  | [], _, h => ⟨h, by simp⟩
  | b :: l, a, h => by
    have h : (Solid.cuts (a \ b) l).no = none := h
    obtain ⟨h1, h2⟩ := no_cuts h
    have h1 : (a.no <|> b.no) = none := h1
    have k : a.no = none ∧ b.no = none := by revert h1; cases a.no <;> simp
    exact ⟨k.1, List.forall_mem_cons.2 ⟨k.2, h2⟩⟩

/-! ### The caps in the list -/

theorem mem_capsOf {L : List (P2 × Leg)} {i : ℕ} {y : Bool × Cap} :
    (i, y) ∈ capsOf L ↔ ∃ x, L[i]? = some x ∧ capMark x = some y := by
  unfold capsOf
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨⟨m, j⟩, mm, e⟩
    have g := List.mk_mem_zipIdx_iff_getElem?.1 mm
    rw [List.getElem?_map, Option.map_eq_some_iff] at g
    obtain ⟨x, hx, rfl⟩ := g
    obtain ⟨z, hz, e⟩ := Option.map_eq_some_iff.1 e
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    exact ⟨x, hx, hz⟩
  · rintro ⟨x, hx, hy⟩
    exact ⟨(capMark x, i), List.mk_mem_zipIdx_iff_getElem?.2 (by rw [List.getElem?_map, hx]; rfl), by simp [hy]⟩

theorem capMark_arc {x : P2 × Leg} {t : Bool} {cap : Cap} (ar : IsArc x.2) (h : capMark x = some (t, cap)) :
    ∃ a c b, x = (a, .arc c t b) ∧ cap = arcCap a c t b := by
  obtain ⟨a, _ | ⟨c, t', b⟩ | _⟩ := x
  · cases h
  · simp only [capMark, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨a, c, b, rfl, rfl⟩
  · exact ar.elim

theorem capMark_ne_none {x : P2 × Leg} (ar : IsArc x.2) (h : (archOf x).cap.Nonempty) :
    ∃ y, capMark x = some y ∧ (archOf x).turn = turnOf y.1 := by
  obtain ⟨a, _ | ⟨c, t, b⟩ | _⟩ := x
  · obtain ⟨z, hz⟩ := h; exact hz.elim
  · exact ⟨_, rfl, rfl⟩
  · exact ar.elim

open Classical in
/-- The winding number of an outline is that of its chords and the number of its caps that hold the point, but for an
even number. -/
theorem parity {X : Type*} {f : Cap → Set X} {x : X} {z : ℝ × ℝ} : ∀ {L : List (P2 × Leg)}, (∀ y ∈ L, IsArc y.2) →
    (∀ y ∈ L, ∀ t cap, capMark y = some (t, cap) → (x ∈ f cap ↔ z ∈ (archOf y).cap)) → ∀ n : ℕ,
    ∃ k : ℤ, turns (L.map archOf) z = chords (L.map archOf) z +
      tally ((((L.map capMark).zipIdx n).filterMap fun (x, i) => x.map (i, ·)).map fun y => f y.2.2) x + 2 * k
  | [], _, _, _ => ⟨0, rfl⟩
  | y :: L, ar, h, n => by
    obtain ⟨k, e⟩ := parity (fun w m => ar w (List.mem_cons_of_mem _ m)) (fun w m => h w (List.mem_cons_of_mem _ m)) (n + 1)
    have h := h y (List.mem_cons_self ..)
    have ar := ar y (List.mem_cons_self ..)
    have t1 : turns ((y :: L).map archOf) z = (archOf y).count z + turns (L.map archOf) z := by simp [turns]
    have t2 : chords ((y :: L).map archOf) z = crossing z (archOf y).a (archOf y).b + chords (L.map archOf) z := by
      simp [chords]
    rw [t1, t2, e, List.map_cons, List.zipIdx_cons]
    obtain ⟨a, b | ⟨c, t, b⟩ | _⟩ := y
    · rw [List.filterMap_cons_none (by rfl)]
      refine ⟨k, ?_⟩
      have : (archOf (a, .to b)).count z = crossing z (archOf (a, .to b)).a (archOf (a, .to b)).b := count_straight _ _
      rw [this]; ring
    · rw [List.filterMap_cons_some (b := (n, t, arcCap a c t b)) (by rfl), List.map_cons]
      have T : (archOf (a, .arc c t b)).turn = turnOf t := rfl
      have h := h t _ rfl
      unfold Arch.count
      by_cases m : z ∈ (archOf (a, .arc c t b)).cap
      · rw [ite_eq_left m, tally_cons_of_mem _ (h.2 m), T]
        rcases turnOf_or t with e | e <;> rw [e]
        · exact ⟨k, by push_cast; ring⟩
        · exact ⟨k - 1, by push_cast; ring⟩
      · rw [ite_eq_right m, tally_cons_of_notMem _ (mt h.1 m)]
        exact ⟨k, by ring⟩
    · exact ar.elim

/-- The point is in the solid of one of the caps that turn one way just when it is over one of these. -/
theorem mem_caps {x : Space} {z : ℝ × ℝ} {T : Prop} {round : Cap → Solid} {L : List (P2 × Leg)} (ar : ∀ y ∈ L, IsArc y.2)
    (h : ∀ y ∈ L, ∀ t cap, capMark y = some (t, cap) → (x ∈ (round cap).points ↔ z ∈ (archOf y).cap ∧ T)) {τ : ℤ}
    {sel : Bool → Bool} (dir : ∀ t, sel t = true ↔ turnOf t = τ) (u : Bool) :
    (∃ s ∈ ((capsOf L).filter fun y => sel y.2.1 == u).map fun y => round y.2.2, x ∈ s.points) ↔
      (∃ p ∈ L.map archOf, (p.turn = τ ↔ u = true) ∧ z ∈ p.cap) ∧ T := by
  constructor
  · rintro ⟨_, ms, hs⟩
    obtain ⟨⟨i, t, cap⟩, my, rfl⟩ := List.mem_map.1 ms
    obtain ⟨my, k⟩ := List.mem_filter.1 my
    obtain ⟨y, hy, e⟩ := mem_capsOf.1 my
    have mL := List.mem_of_getElem? hy
    have q := (h y mL t cap e).1 hs
    obtain ⟨a, c, b, rfl, rfl⟩ := capMark_arc (ar y mL) e
    refine ⟨⟨archOf (a, .arc c t b), List.mem_map.2 ⟨_, mL, rfl⟩, ?_, q.1⟩, q.2⟩
    have T : (archOf (a, .arc c t b)).turn = turnOf t := rfl
    have k : sel t = u := by simpa using k
    rw [T, ← dir t, k]
  · rintro ⟨⟨_, mp, k, hz⟩, hZ⟩
    obtain ⟨y, my, rfl⟩ := List.mem_map.1 mp
    obtain ⟨⟨t, cap⟩, e, T⟩ := capMark_ne_none (ar y my) ⟨_, hz⟩
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 my
    refine ⟨_, List.mem_map.2 ⟨(i, t, cap), List.mem_filter.2 ⟨mem_capsOf.2 ⟨y, hi, e⟩, ?_⟩, rfl⟩,
      (h y my t cap e).2 ⟨hz, hZ⟩⟩
    rw [T, ← dir t] at k
    exact beq_iff_eq.2 (Bool.eq_iff_iff.2 k)

/-! ### The inside of the outline -/

section Within

variable {start : P2} {legs : List Leg} (fs : FitP start) (fl : ∀ l ∈ legs, legFit l) (ar : ∀ l ∈ legs, IsArc l)
  {at_ : P2 → P3} (h : Leg.notSimple start legs at_ = none)
include fs fl ar h

/-- A cap that the kernel finds apart is clear of the chords of the other legs. -/
theorem clears_of_apart (k : apartOf (Leg.pieces start legs) = true)
    (ne : ∀ p ∈ (Leg.pieces start legs).map archOf, p.a ≠ p.b) :
    ∀ p q, Others ((Leg.pieces start legs).map archOf) p q → p.Capped → p.Clears q.a q.b := by
  rintro p q ⟨i, j, ij, hi, hj⟩ hp
  rw [List.getElem?_map, Option.map_eq_some_iff] at hi hj
  obtain ⟨x, hx, rfl⟩ := hi
  obtain ⟨y, hy, rfl⟩ := hj
  have mx := List.mem_of_getElem? hx
  have my := List.mem_of_getElem? hy
  obtain ⟨⟨t, cap⟩, e, -⟩ := capMark_ne_none (isArc_pieces ar x mx) (hp.body.mono interior_subset)
  have k1 := List.all_eq_true.1 k _ (mem_capsOf.2 ⟨x, hx, e⟩)
  have k2 := List.all_eq_true.1 k1 (y, j) (List.mk_mem_zipIdx_iff_getElem?.2 hy)
  obtain ⟨a, c, b, rfl, rfl⟩ := capMark_arc (isArc_pieces ar x mx) e
  have f := fit_pieces fs fl _ mx
  have g := fit_pieces fs fl _ my
  rw [archOf_a, archOf_b]
  refine clears_of_clear f.1 f.2 ((passed h).2.1 _ mx) (ne _ (List.mem_map_of_mem mx)) g.1 (legFit.stop g.2) ?_
  simpa [ij] using k2

/-- What `Solid.within` makes of an outline of segments and circular arcs that the kernel accepts stands over the inside
of the outline, where the solids that it makes of the convex parts and caps stand over these. -/
theorem stands_within {flat : List P2 → Solid} {round : Cap → Solid} (no : (Solid.within start legs flat round).no = none)
    {π : Space → ℝ × ℝ} {Z : Set Space} {Q : P2 → Prop} (kept : Solid.Kept Q) (qs : Q start)
    (ql : ∀ l ∈ legs, Q l.stop)
    (hflat : ∀ part, (∀ p ∈ part, Q p) → Solid.Turns part →
      (∃ a ∈ part, ∃ b ∈ part, ∃ c ∈ part, Solid.left a b c ≠ 0) → (flat part).no = none →
        Stands π Z (flat part) (leftOf pt2 part))
    (hround : ∀ a c t b, (a, .arc c t b) ∈ Leg.pieces start legs → (round (arcCap a c t b)).no = none →
      Stands π Z (round (arcCap a c t b)) (archOf (a, .arc c t b)).cap) :
    Stands π Z (Solid.within start legs flat round) (inside (curves ((Leg.pieces start legs).map archOf))) := by
  have R := ring_of_notSimple fs fl ar h
  have P0 := (passed h).1
  have loop : 1 < (Leg.pieces start legs).length → ∀ x ∈ Leg.pieces start legs, pt2 x.1 ≠ pt2 x.2.stop :=
    fun two x mx => (sound_pieces fs fl ar h two x mx).ne
  have E : ends (cornersOf start legs) = ((Leg.pieces start legs).map archOf).map fun p => (p.a, p.b) := by
    rw [ends_cornersOf fs fl P0 loop, List.map_map]
    exact List.map_congr_left fun x _ => by simp only [Function.comp_apply, archOf_a, archOf_b]
  have fC := fit_cornersOf fs fl
  have qC : ∀ p ∈ cornersOf start legs, Q p := fun p m => by
    rcases mem_cornersOf m with rfl | ⟨l, ml, rfl⟩
    exacts [qs, ql l ml]
  obtain ⟨τ, hτ, val⟩ := R.exists_turns
  have thin := thin_web R.good
  have arP := isArc_pieces (start := start) ar
  -- The caps, each over its own.
  have caps : (∀ y ∈ capsOf (Leg.pieces start legs), (round y.2.2).no = none) → ∃ N : Set (ℝ × ℝ), Thin N ∧
      ∀ x, π x ∉ N → ∀ y ∈ Leg.pieces start legs, ∀ t cap, capMark y = some (t, cap) →
        (x ∈ (round cap).points ↔ π x ∈ (archOf y).cap ∧ x ∈ Z) := fun nc => by
    refine exists_thin fun y my => ?_
    rcases e : capMark y with _ | ⟨t, cap⟩
    · exact ⟨∅, Thin.empty, fun x _ t cap k => by cases k⟩
    · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 my
      have n := nc _ (mem_capsOf.2 ⟨y, hi, e⟩)
      obtain ⟨a, c, b, rfl, rfl⟩ := capMark_arc (arP y my) e
      obtain ⟨N, hN, k⟩ := hround a c t b my n
      refine ⟨N, hN, fun x hx t' cap' e' => ?_⟩
      simp only [Option.some.injEq, Prod.mk.injEq] at e'
      rw [← e'.2]
      exact k x hx
  rw [within_eq] at no ⊢
  split_ifs at no ⊢ with cond
  · -- The polygon of the chords comes apart into convex parts.
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at cond
    obtain ⟨⟨area, apart⟩, cut⟩ := cond
    have area : (Solid.twiceArea (cornersOf start legs)).val ≠ 0 := fun e => by
      rw [(Surd.isZero_spec (twiceArea_spec fC).1).2 e] at area; cases area
    have two : 1 < (Leg.pieces start legs).length := by
      by_contra n
      have len := congrArg List.length (map_cornersOf fs fl P0 loop)
      rw [List.length_map, List.length_map] at len
      refine area ?_
      rw [twiceArea_val fC]
      match hc : cornersOf start legs, len with
      | [], _ => rfl
      | [c], _ => simp [Solid.sides, Planar.loop, area2]; ring
      | c :: d :: r, len => simp only [List.length_cons] at len; omega
    have ne := R.proper (by rw [List.length_map]; exact two)
    have clear := clears_of_apart fs fl ar h apart ne
    have nd : ((cornersOf start legs).map pt2).Nodup := by
      have := R.nodup ne
      rw [List.map_map] at this
      rw [map_cornersOf fs fl P0 loop]
      convert this using 2
      exact funext fun x => (archOf_a x).symm
    have val' : ∀ z ∉ web ((Leg.pieces start legs).map archOf), turns ((Leg.pieces start legs).map archOf) z = 0 ∨
        turns ((Leg.pieces start legs).map archOf) z = τ := fun z hz => by
      by_cases m : z ∈ inside (curves ((Leg.pieces start legs).map archOf))
      exacts [.inr ((val z hz).1 m), .inl ((val z hz).2 m)]
    obtain ⟨way, N1, hN1, H1⟩ := Ring.parts E R ne clear hτ val' fC nd area cut
    obtain ⟨no1, no2⟩ := no_cuts no
    have no1 := Solid.no_unions no1
    have spec := solidParts_spec (fuel := (cornersOf start legs).length) (u := Solid.ccw (cornersOf start legs))
      fun p m => fC p (mem_of_mem_ccw m)
    have specQ := convexParts_spec kept (fuel := (cornersOf start legs).length) (l := Solid.ccw (cornersOf start legs))
      (hubs := []) fun p m => qC p (mem_of_mem_ccw m)
    -- The parts, each over its own.
    obtain ⟨N2, hN2, H2⟩ := exists_thin (π := π) (φ := fun part x => x ∈ (flat part).points ↔ π x ∈ leftOf pt2 part ∧ x ∈ Z)
      fun part mp => hflat part (specQ part (List.mem_filter.1 mp).1).1 (spec part mp).2.1 (spec part mp).2.2.2.1
        (no1 _ (List.mem_append_left _ (List.mem_map_of_mem mp)))
    -- A cap is added where it turns as the outline does, and cut otherwise.
    have dir : ∀ t : Bool, withTurn start legs t = true ↔ turnOf t = τ := by
      intro t
      unfold withTurn
      have s : (Solid.twiceArea (cornersOf start legs)).sign ≥ 0 ↔ τ = 1 := by
        rw [← way, ge_iff_le, (eq_self (twiceArea_spec fC).1).nonneg_iff]
        exact ⟨fun k => lt_of_le_of_ne k area.symm, le_of_lt⟩
      rcases hτ with rfl | rfl <;> cases t <;> simp [s, turnOf]
    obtain ⟨N3, hN3, H3⟩ := caps fun ⟨i, t, cap⟩ my => by
      by_cases k : withTurn start legs t = true
      · exact no1 _ (List.mem_append_right _ (List.mem_map.2 ⟨_, List.mem_filter.2 ⟨my, by simpa using k⟩, rfl⟩))
      · exact no2 _ (List.mem_map.2 ⟨_, List.mem_filter.2 ⟨my, by simpa using k⟩, rfl⟩)
    refine ⟨web ((Leg.pieces start legs).map archOf) ∪ (N1 ∪ (N2 ∪ N3)), thin.union (hN1.union (hN2.union hN3)),
      fun x hx => ?_⟩
    simp only [mem_union, not_or] at hx
    obtain ⟨x0, x1, x2, x3⟩ := hx
    have H1 := H1 _ x1
    have H2 := H2 x x2
    have H3 := H3 x x3
    have T : π x ∈ inside (curves ((Leg.pieces start legs).map archOf)) ↔ turns ((Leg.pieces start legs).map archOf) (π x) = τ := by
      refine ⟨(val _ x0).1, fun e => ?_⟩
      by_contra n
      rw [(val _ x0).2 n] at e
      rcases hτ with rfl | rfl <;> simp at e
    rw [T, R.turns_eq_iff ne clear hτ val' x0, H1, points_cuts, Solid.points_unions]
    have C1 := mem_caps arP H3 dir true
    have C2 := mem_caps arP H3 dir false
    simp only [iff_true, iff_false, Bool.false_eq_true] at C1 C2
    have D : (∃ s ∈ (solidParts (Solid.convexParts (cornersOf start legs).length (Solid.ccw (cornersOf start legs)))).map flat,
        x ∈ s.points) ↔ (∃ part ∈ solidParts (Solid.convexParts (cornersOf start legs).length
          (Solid.ccw (cornersOf start legs))), π x ∈ leftOf pt2 part) ∧ x ∈ Z := by
      constructor
      · rintro ⟨_, ms, hs⟩
        obtain ⟨part, mp, rfl⟩ := List.mem_map.1 ms
        have q := (H2 part mp).1 hs
        exact ⟨⟨part, mp, q.1⟩, q.2⟩
      · rintro ⟨⟨part, mp, hz⟩, hZ⟩
        exact ⟨_, List.mem_map_of_mem mp, (H2 part mp).2 ⟨hz, hZ⟩⟩
    have C2' := not_congr C2
    push Not at C2'
    rw [mem_iUnion₂]
    simp only [exists_prop, List.mem_append, or_and_right, exists_or]
    rw [D, C1, C2']
    by_cases hZ : x ∈ Z
    · simp only [hZ, and_true, not_true, imp_false]
    · simp [hZ]
  · -- The point is counted.
    have no := Solid.no_odd no
    obtain ⟨N1, hN1, H1⟩ := winding_fan fC
    obtain ⟨N2, hN2, H2⟩ := exists_thin (L := fan (cornersOf start legs)) (π := π)
      (φ := fun t x => x ∈ (flat t).points ↔ π x ∈ leftOf pt2 t ∧ x ∈ Z) fun t mt => by
        obtain ⟨a, b, c, rfl, ⟨ma, mb, mc⟩, W⟩ := fan_spec fC t mt
        have fa := fC a ma; have fb := fC b mb; have fc := fC c mc
        have L0 : Solid.left a b c ≠ 0 := fun k => W.ne' ((left_eq_zero fa fb fc).1 k)
        refine hflat _ (fun p m => ?_) ?_ ⟨a, by simp, b, by simp, c, by simp, L0⟩
          (no _ (List.mem_append_left _ (List.mem_map_of_mem mt)))
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at m
          rcases m with rfl | rfl | rfl
          exacts [qC _ ma, qC _ mb, qC _ mc]
        · exact turns_triangle fa fb fc (by rw [left_spec fa fb fc, _root_.sign_pos W]; decide)
    obtain ⟨N3, hN3, H3⟩ := caps fun y my => no _ (List.mem_append_right _ (List.mem_map.2 ⟨y, my, rfl⟩))
    refine ⟨web ((Leg.pieces start legs).map archOf) ∪ (N1 ∪ (N2 ∪ N3)), thin.union (hN1.union (hN2.union hN3)),
      fun x hx => ?_⟩
    simp only [mem_union, not_or] at hx
    obtain ⟨x0, x1, x2, x3⟩ := hx
    have H1 := H1 _ x1
    have H2 := H2 x x2
    have H3 := H3 x x3
    rw [Solid.points_odd le_rfl, List.map_append, tally_append, List.map_map, List.map_map]
    by_cases hZ : x ∈ Z
    · simp only [hZ, and_true] at H2 H3 ⊢
      obtain ⟨k, e⟩ := parity (x := x) (z := π x) (f := fun cap => (round cap).points) arP H3 0
      have t1 : tally ((fan (cornersOf start legs)).map (Solid.points ∘ flat)) x =
          tally ((fan (cornersOf start legs)).map (leftOf pt2)) (π x) := tally_congr H2
      have t2 : tally ((capsOf (Leg.pieces start legs)).map (Solid.points ∘ fun y => round y.2.2)) x =
          tally ((((Leg.pieces start legs).map capMark).zipIdx 0 |>.filterMap fun (x, i) => x.map (i, ·)).map
            fun y => (round y.2.2).points) x := rfl
      rw [winding_eq_chords E] at H1
      rw [t1]
      change Odd (_ + tally ((capsOf (Leg.pieces start legs)).map (Solid.points ∘ fun y => round y.2.2)) x) ↔ _
      rw [t2]
      generalize tally (List.map (leftOf pt2) _) (π x) = m at H1 ⊢
      generalize tally (List.map _ _) x = n at e ⊢
      have o : Odd (m + n) ↔ Odd (turns ((Leg.pieces start legs).map archOf) (π x)) := by
        rw [e]
        generalize chords _ _ = c at H1
        rw [Int.odd_iff, Nat.odd_iff] at H1
        rw [Int.odd_iff, Nat.odd_iff]
        omega
      rw [o]
      constructor
      · intro k
        by_contra q
        rw [(val _ x0).2 q] at k
        simp at k
      · intro q
        rw [(val _ x0).1 q]
        rcases hτ with rfl | rfl <;> decide
    · have z1 : tally ((fan (cornersOf start legs)).map (Solid.points ∘ flat)) x = 0 :=
        tally_eq_zero fun t mt k => hZ ((H2 t mt).1 k).2
      have z2 : tally ((capsOf (Leg.pieces start legs)).map (Solid.points ∘ fun y => round y.2.2)) x = 0 :=
        tally_eq_zero fun ⟨i, t, cap⟩ my k => by
          obtain ⟨y, hy, e⟩ := mem_capsOf.1 my
          exact hZ ((H3 y (List.mem_of_getElem? hy) t cap e).1 k).2
      rw [z1]
      change Odd (0 + tally ((capsOf (Leg.pieces start legs)).map (Solid.points ∘ fun y => round y.2.2)) x) ↔ _
      rw [z2]
      simp [hZ]

end Within

end LeanKernel.Planar
