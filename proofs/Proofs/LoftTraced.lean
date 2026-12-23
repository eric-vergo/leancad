import Proofs.LoftMade
import Proofs.Loops
import Proofs.Tight

/-!
# The enclosures of a loft hold its outlines

In this file we prove that the pieces that the kernel makes of an outline of straight sides, with enclosures, hold closed curves
that trace the outline, wherever it is cut.

## Main definitions

* `LeanKernel.Loft.Holds`: enclosures of straight sides hold a polygon.
* `LeanKernel.Loft.pointAt`: the point of a polygon at a place, of which the whole part says from which corner on.

## Main statements

* `LeanKernel.Loft.traced_spec`: the sides of an outline with enclosures.
* `LeanKernel.Loft.places_spec`: these cut at places.

## Tags

loft, outline, enclosure
-/

open Set

namespace LeanKernel

namespace Loft

open Spec Planar

local notation "B" => Loft.Outline.bits

/-! ### Sides from the legs -/

/-- Straight sides one after the other, from `a` to `b`. -/
noncomputable def Chain : ℝ × ℝ → List (Solid.P2 × Solid.P2) → ℝ × ℝ → Prop
  | a, [], b => a = b
  | a, s :: l, b => pt2 s.1 = a ∧ Chain (pt2 s.2) l b

/-- The points of straight sides. -/
noncomputable def covered (l : List (Solid.P2 × Solid.P2)) : Set (ℝ × ℝ) := ⋃ s ∈ l, segment ℝ (pt2 s.1) (pt2 s.2)

theorem along_spec' : ∀ {legs : List Solid.Leg} {p : Solid.P2} {L : List Outline.Piece}, FitP p → (∀ g ∈ legs, legFit g) →
    (∀ g ∈ legs, ∃ q, g = .to q) → Outline.pieces.along p legs = .ok L →
    ∃ l : List (Solid.P2 × Solid.P2), L = l.map (fun s => .line s.1 s.2) ∧ (∀ s ∈ l, FitP s.1 ∧ FitP s.2) ∧
      Chain (pt2 p) l (pt2 ((p :: legs.map Solid.Leg.stop).getLast (by simp))) ∧
      insert (pt2 p) (covered l) = insert (pt2 p) (⋃ P ∈ pieces p legs, P)
  | [], p, L, _, _, _, h => by
    rw [Outline.pieces.along] at h
    cases h
    exact ⟨[], rfl, by simp, rfl, by simp [covered, pieces]⟩
  | g :: legs, p, L, hp, fit, str, h => by
    obtain ⟨q, rfl⟩ := str g (List.mem_cons_self ..)
    have hq : FitP q := fit _ (List.mem_cons_self ..)
    rw [Outline.pieces.along] at h
    obtain ⟨L', hL, h⟩ := bind_ok h
    obtain ⟨l, rfl, l1, l2, l3⟩ :=
      along_spec' hq (fun g m => fit g (List.mem_cons_of_mem _ m)) (fun g m => str g (List.mem_cons_of_mem _ m)) hL
    have P : (⋃ P ∈ pieces p (.to q :: legs), P) = segment ℝ (pt2 p) (pt2 q) ∪ ⋃ P ∈ pieces q legs, P := by
      simp [pieces, legPoints, Solid.Leg.stop]
    have last : (p :: (Solid.Leg.to q :: legs).map Solid.Leg.stop).getLast (by simp) = (q :: legs.map Solid.Leg.stop).getLast
        (by simp) := by
      simp [Solid.Leg.stop]
    have mq := right_mem_segment ℝ (pt2 p) (pt2 q)
    have key : ∀ {A C : Set (ℝ × ℝ)}, insert (pt2 q) A = insert (pt2 q) C →
        segment ℝ (pt2 p) (pt2 q) ∪ A = segment ℝ (pt2 p) (pt2 q) ∪ C := fun {A C} e => by
      rw [← insert_eq_of_mem mq, insert_union, ← union_insert, e, union_insert, ← insert_union]
    rw [last, P]
    split_ifs at h with c <;> cases h
    · refine ⟨(p, q) :: l, rfl, List.forall_mem_cons.2 ⟨⟨hp, hq⟩, l1⟩, ⟨rfl, l2⟩, ?_⟩
      have : covered ((p, q) :: l) = segment ℝ (pt2 p) (pt2 q) ∪ covered l := by simp [covered]
      rw [this, key l3]
    · have e : pt2 p = pt2 q := (p2_beq hp hq).1 (by simpa [bne] using c)
      refine ⟨l, rfl, l1, e ▸ l2, ?_⟩
      rw [e, l3, segment_same, singleton_union, insert_eq_of_mem (mem_insert _ _)]

/-! ### Enclosures of a polygon -/

/-- The numbers of `spans` hold the sides of the closed polygon with the corners `C 0`, …. -/
structure Holds (k : ℤ) (spans : Array Span) (C : ℕ → ℝ × ℝ) : Prop where
  pos : 0 < spans.size
  side : ∀ j < spans.size, (Piece.line (C j) (C ((j + 1) % spans.size))).In k spans[j]!

/-- The points of the sides. -/
noncomputable def sidesOf (n : ℕ) (C : ℕ → ℝ × ℝ) : Set (ℝ × ℝ) := ⋃ j ∈ Finset.range n, segment ℝ (C j) (C ((j + 1) % n))

theorem Holds.back {k : ℤ} {s : Array Span} {C : ℕ → ℝ × ℝ} (h : Holds k s C) :
    Holds k (s.reverse.map Span.back) (fun j => C ((s.size - j) % s.size)) ∧
      sidesOf s.size (fun j => C ((s.size - j) % s.size)) = sidesOf s.size C := by
  have n0 := h.pos
  -- The side `j` is the side `n - 1 - j` of the other.
  have e : ∀ j < s.size, (s.size - j) % s.size = (s.size - 1 - j + 1) % s.size ∧
      (s.size - (j + 1) % s.size) % s.size = s.size - 1 - j := fun j hj => by
    refine ⟨by congr 1; omega, ?_⟩
    rcases Nat.lt_or_ge (j + 1) s.size with g | g
    · rw [Nat.mod_eq_of_lt g, Nat.mod_eq_of_lt (by omega)]; omega
    · rw [show j + 1 = s.size by omega, Nat.mod_self, Nat.sub_zero, Nat.mod_self]; omega
  refine ⟨⟨by simpa using n0, fun j hj => ?_⟩, ?_⟩
  · have hj : j < s.size := by simpa using hj
    obtain ⟨e1, e2⟩ := e j hj
    simp only [Array.size_map, Array.size_reverse]
    rw [e1, e2]
    have := h.side (s.size - 1 - j) (by omega)
    rw [getElem!_pos _ _ (by simpa using hj)]
    rw [getElem!_pos _ _ (by omega)] at this
    simp only [Array.getElem_map, Array.getElem_reverse]
    generalize s[s.size - 1 - j] = x at this
    cases x with
    | line p q => exact ⟨this.2.2.1, this.2.2.2, this.1, this.2.1⟩
    | arc => exact this.elim
    | oval => exact this.elim
  · ext z
    simp only [sidesOf, mem_iUnion, Finset.mem_range, exists_prop]
    constructor
    · rintro ⟨j, hj, m⟩
      obtain ⟨e1, e2⟩ := e j hj
      rw [e1, e2, segment_symm] at m
      exact ⟨s.size - 1 - j, by omega, m⟩
    · rintro ⟨j, hj, m⟩
      obtain ⟨e1, e2⟩ := e (s.size - 1 - j) (by omega)
      refine ⟨s.size - 1 - j, by omega, ?_⟩
      rw [e1, e2, segment_symm, show s.size - 1 - (s.size - 1 - j) = j by omega]
      exact m

theorem small_spec {k : ℤ} {x : Iv} {r : ℝ} (h : x.Holds r) :
    (Fix.ofIv B (let q : ℚ := if k ≥ 0 then mkRat 1 (2 ^ k.toNat) else (2 ^ (-k).toNat : ℕ); ⟨x.lo * q, x.hi * q⟩)).Holds B
      (r / 2 ^ k) := by
  have e : ((if k ≥ 0 then mkRat 1 (2 ^ k.toNat) else ((2 ^ (-k).toNat : ℕ) : ℚ) : ℚ) : ℝ) = ((2 : ℝ) ^ k)⁻¹ := by
    split_ifs with c
    · obtain ⟨m, e⟩ := Int.eq_ofNat_of_zero_le c
      rw [e, Rat.mkRat_eq_div]; simp
    · obtain ⟨m, e⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -k by omega)
      rw [e, show k = -(m : ℤ) by omega]; simp
  have p : (0 : ℝ) < ((2 : ℝ) ^ k)⁻¹ := by positivity
  refine Fix.holds_ofIv ⟨?_, ?_⟩
  · dsimp only; rw [Rat.cast_mul, e, div_eq_mul_inv]; exact mul_le_mul_of_nonneg_right h.1 p.le
  · dsimp only; rw [Rat.cast_mul, e, div_eq_mul_inv]; exact mul_le_mul_of_nonneg_right h.2 p.le

/-- The corners of a closed chain of sides. -/
theorem chain_corners : ∀ {l : List (Solid.P2 × Solid.P2)} {a b : ℝ × ℝ}, Chain a l b → ∀ j < l.length,
    pt2 l[j]!.1 = (if j = 0 then a else pt2 l[j - 1]!.2) ∧ (j + 1 = l.length → pt2 l[j]!.2 = b)
  | s :: l, a, b, h, 0, _ => by
    refine ⟨h.1, fun e => ?_⟩
    have : l = [] := List.eq_nil_of_length_eq_zero (by simpa using e.symm)
    subst this
    exact h.2
  | s :: l, a, b, h, j + 1, hj => by
    obtain ⟨h1, h2⟩ := chain_corners h.2 j (by simpa using hj)
    refine ⟨?_, fun e => by simpa using h2 (by simpa using e)⟩
    rw [ite_eq_right (by omega)]
    cases j with
    | zero => simpa using h1
    | succ j => simpa using h1

/-- An outline of straight sides in enclosures holds a closed polygon that traces it. An outline that is one point has one side,
from it to itself. -/
theorem traced_spec {k : ℤ} {s : Outline} {t : Outline.Traced} (str : s.Polygonal) (hs : FitP s.start)
    (fit : ∀ g ∈ s.legs, legFit g)
    (h : s.traced k = .ok t) :
    ∃ C, Holds k t.spans C ∧ sidesOf t.spans.size C = (⋃ P ∈ pieces s.start (s.legs ++ [.to s.start]), P) ∧
      (s.point?.isSome → t.spans.size = 1) := by
  unfold Outline.traced at h
  dsimp only at h
  have two : ∀ {p : Solid.P2}, FitP p → ∀ {more : ℕ},
      Piece.In.length k (pt2 p).1 (Fix.ofIv B (let q : ℚ := if k ≥ 0 then mkRat 1 (2 ^ k.toNat) else (2 ^ (-k).toNat : ℕ);
      ⟨(Iv.ofSurd p.1 more).lo * q, (Iv.ofSurd p.1 more).hi * q⟩)) ∧
        Piece.In.length k (pt2 p).2 (Fix.ofIv B (let q : ℚ := if k ≥ 0 then mkRat 1 (2 ^ k.toNat) else (2 ^ (-k).toNat : ℕ);
      ⟨(Iv.ofSurd p.2 more).lo * q, (Iv.ofSurd p.2 more).hi * q⟩)) := fun {p} hp more =>
    ⟨small_spec (Iv.ofSurd_spec more hp.1.real), small_spec (Iv.ofSurd_spec more hp.2.real)⟩
  split at h
  · -- A point.
    rename_i p e
    have e' : s.legs = [.to p] ∧ (p == s.start) = true ∧ p = p := by
      unfold Outline.point? at e
      split at e
      · rename_i q hq
        split_ifs at e with c
        cases e
        exact ⟨hq, c, rfl⟩
      · cases e
    obtain ⟨e1, e2, -⟩ := e'
    have hp : FitP p := by have := fit (.to p) (by rw [e1]; simp); exact this
    have ps := (p2_beq hp hs).1 e2
    cases h
    refine ⟨fun _ => pt2 p, ⟨by simp, fun j hj => ?_⟩, ?_, fun _ => by simp⟩
    · have : j = 0 := by simpa using hj
      subst this
      exact ⟨(two hp).1, (two hp).2, (two hp).1, (two hp).2⟩
    · simp [sidesOf, e1, pieces, legPoints, Solid.Leg.stop, ps]
  · rename_i np
    obtain ⟨L, hL, h⟩ := bind_ok h
    unfold Outline.pieces at hL
    obtain ⟨L', hL', hL⟩ := bind_ok hL
    split_ifs at hL with em
    · exact (bind_ok hL).elim fun _ x => nomatch x.1
    cases hL
    obtain ⟨l, rfl, l1, l2, l3⟩ := along_spec' hs (fun g m => by
        rcases List.mem_append.1 m with m | m
        · exact fit g m
        · obtain rfl := List.mem_singleton.1 m; exact hs) (fun g m => by
        rcases List.mem_append.1 m with m | m
        · exact str g m
        · obtain rfl := List.mem_singleton.1 m; exact ⟨_, rfl⟩) hL'
    have last : ((s.start :: (s.legs ++ [Solid.Leg.to s.start]).map Solid.Leg.stop).getLast (by simp)) = s.start :=
      by simp [Solid.Leg.stop]
    rw [last] at l2
    have ne : l ≠ [] := fun e => by simp [e] at em
    have n0 : 0 < l.length := List.length_pos_iff.2 ne
    obtain ⟨S, hS, h⟩ := bind_ok h
    obtain ⟨s1, s2⟩ := list_mapM_ok hS
    have s1 : S.length = l.length := by simpa using s1
    -- The sides hold the polygon with the corners where they start.
    have H : Holds k S.toArray (fun j => pt2 l[j]!.1) := by
      refine ⟨by simpa [s1] using n0, fun j hj => ?_⟩
      have hj : j < l.length := by simpa [s1] using hj
      have next : pt2 l[(j + 1) % S.toArray.size]!.1 = pt2 l[j]!.2 := by
        rw [List.size_toArray, s1]
        obtain ⟨-, e⟩ := chain_corners l2 j hj
        rcases Nat.lt_or_ge (j + 1) l.length with g | g
        · rw [Nat.mod_eq_of_lt g, (chain_corners l2 (j + 1) g).1]; simp
        · have g : j + 1 = l.length := by omega
          rw [g, Nat.mod_self, (chain_corners l2 0 n0).1, e g]; simp
      obtain ⟨b, hb, e⟩ := s2 j (.line l[j].1 l[j].2) (by simp [hj])
      have at_ : S.toArray[j]! = b := by rw [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, List.getElem?_toArray, hb]; rfl
      cases Except.ok.inj e
      obtain ⟨f1, f2⟩ := l1 l[j] (List.getElem_mem hj)
      rw [next, getElem!_pos l j hj]
      rw [at_]
      exact ⟨(two f1).1, (two f1).2, (two f2).1, (two f2).2⟩
    have cov : sidesOf S.toArray.size (fun j => pt2 l[j]!.1) = ⋃ P ∈ pieces s.start (s.legs ++ [.to s.start]), P := by
      have a : sidesOf S.toArray.size (fun j => pt2 l[j]!.1) = covered l := by
        ext z
        simp only [sidesOf, covered, mem_iUnion, Finset.mem_range, exists_prop, List.size_toArray, s1]
        have next : ∀ j < l.length, pt2 l[(j + 1) % l.length]!.1 = pt2 l[j]!.2 := fun j hj => by
          obtain ⟨-, e⟩ := chain_corners l2 j hj
          rcases Nat.lt_or_ge (j + 1) l.length with g | g
          · rw [Nat.mod_eq_of_lt g, (chain_corners l2 (j + 1) g).1]; simp
          · have g : j + 1 = l.length := by omega
            rw [g, Nat.mod_self, (chain_corners l2 0 n0).1, e g]; simp
        constructor
        · rintro ⟨j, hj, m⟩
          rw [next j hj] at m
          exact ⟨l[j]!, by rw [getElem!_pos l j hj]; exact List.getElem_mem hj, m⟩
        · rintro ⟨x, mx, m⟩
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem mx
          exact ⟨j, hj, by rwa [next j hj, getElem!_pos l j hj]⟩
      have m1 : pt2 s.start ∈ covered l := by
        have : l[0]! ∈ l := by rw [getElem!_pos l 0 n0]; exact List.getElem_mem n0
        refine mem_iUnion₂.2 ⟨_, this, ?_⟩
        have e := (chain_corners l2 0 n0).1
        rw [ite_eq_left rfl] at e
        rw [← e]; exact left_mem_segment ℝ _ _
      have m2 : pt2 s.start ∈ ⋃ P ∈ pieces s.start (s.legs ++ [.to s.start]), P := by
        have e := str
        unfold Outline.Polygonal at e
        generalize s.legs = L at e ⊢
        cases L with
        | nil => simp [pieces, legPoints]
        | cons g m =>
          obtain ⟨q, rfl⟩ := e g (List.mem_cons_self ..)
          refine mem_iUnion₂.2 ⟨segment ℝ (pt2 s.start) (pt2 q), by simp [pieces, legPoints], left_mem_segment ℝ _ _⟩
      rw [a, ← insert_eq_of_mem m1, l3, insert_eq_of_mem m2]
    have back := H.back
    obtain ⟨-, h⟩ := guard_ok nofun h
    generalize Outline.twiceArea (S.toArray.flatMap (·.halves B)) = area at h
    have no : ∀ q : Prop, s.point?.isSome → q := fun q w => by
      obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 w
      exact (np p hp).elim
    have done : ∀ t : Outline.Traced,
        t.spans = (if area.hi < 0 then (S.toArray.reverse.map Span.back, area.neg) else (S.toArray, area)).1 →
        ∃ C, Holds k t.spans C ∧ sidesOf t.spans.size C = (⋃ P ∈ pieces s.start (s.legs ++ [.to s.start]), P) ∧
          (s.point?.isSome → t.spans.size = 1) := fun t e => by
      rw [e]
      split_ifs
      · exact ⟨_, back.1, by simpa using back.2.trans cov, no _⟩
      · exact ⟨_, H, cov, no _⟩
    split at h
    · cases h; exact done _ rfl
    · split at h
      · split at h
        · cases h; exact done _ rfl
        · cases h
      · cases h

/-! ### Cuts -/

/-- The point of the polygon with the corners `C 0`, …, `C (n - 1)` at the place `x`. -/
noncomputable def pointAt (n : ℕ) (C : ℕ → ℝ × ℝ) (x : ℚ) : ℝ × ℝ :=
  (1 - ((x - (x.floor.toNat : ℕ) : ℚ) : ℝ)) • C x.floor.toNat + ((x - (x.floor.toNat : ℕ) : ℚ) : ℝ) • C ((x.floor.toNat + 1) % n)

theorem floor_nat (c : ℕ) : (c : ℚ).floor.toNat = c := by
  rw [show ((c : ℕ) : ℚ) = ((c : ℤ) : ℚ) by push_cast; rfl, Rat.floor_intCast, Int.toNat_natCast]

theorem pointAt_nat {n : ℕ} {C : ℕ → ℝ × ℝ} (c : ℕ) : pointAt n C (c : ℕ) = C c := by
  have := floor_nat c
  simp [pointAt, this]

theorem sub_spec {k : ℤ} {s : Span} {a b : ℝ × ℝ} (h : (Piece.line a b).In k s) (u v : ℚ) :
    (Piece.line ((1 - (u : ℝ)) • a + (u : ℝ) • b) ((1 - (v : ℝ)) • a + (v : ℝ) • b)).In k (s.sub B u v) := by
  cases s with
  | arc => exact h.elim
  | oval => exact h.elim
  | line p q =>
    obtain ⟨h1, h2, h3, h4⟩ := h
    have one : ∀ {p q : Fix} {x y : ℝ}, p.Holds B (x / 2 ^ k) → q.Holds B (y / 2 ^ k) → ∀ u : ℚ,
        (if u = 0 then p else if u = 1 then q else p + Fix.mul B (q - p) (Fix.ofRat B u)).Holds B
          (((1 - (u : ℝ)) * x + u * y) / 2 ^ k) := by
      intro p q x y hp hq u
      split_ifs with c d
      · subst c; simpa using hp
      · subst d; simpa using hq
      · convert Fix.holds_add hp (Fix.holds_mul (Fix.holds_sub hq hp) (Fix.holds_ofRat u)) using 1
        ring
    exact ⟨one h1 h3 u, one h2 h4 u, one h1 h3 v, one h2 h4 v⟩

/-- An outline of straight sides cut at places in turn holds the same closed curve, in pieces between these places. -/
theorem places_spec {k : ℤ} {t : Outline.Traced} {cuts : Outline.Cuts} {r : Array Span} {C : ℕ → ℝ × ℝ} (H : Holds k t.spans C)
    (h : t.cut cuts = .ok r) :
    ∃ P : ℕ → ℝ × ℝ, Holds k r P ∧ sidesOf r.size P = sidesOf t.spans.size C := by
  have n0 := H.pos
  cases cuts with
  | ways l =>
    -- Directions are for circles only.
    have h0 := H.side 0 n0
    rw [getElem!_pos t.spans 0 n0] at h0
    simp only [Outline.Traced.cut, Outline.circleAt] at h
    split at h
    · rename_i e
      rw [getElem?_pos t.spans 0 n0] at e
      rw [Option.some.inj e] at h0
      exact h0.elim
    · cases h
  | places l =>
    simp only [Outline.Traced.cut] at h
    split_ifs at h with c
    swap
    · exact (bind_ok h).elim fun _ x => nomatch x.1
    generalize hn : t.spans.size = n at *
    simp only [Outline.inTurn, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq,
      Array.contains_iff_mem] at c
    obtain ⟨c1, c2⟩ := c
    have m0 : 0 < l.size := by
      obtain ⟨i, hi, -⟩ := Array.getElem_of_mem (c2 0 n0)
      omega
    have e := Except.ok.inj h
    have rs : r.size = l.size := by rw [← e]; simp
    -- The leg on which a place is, and the share of it.
    have on : ∀ j < l.size, l[j]!.floor.toNat < n ∧ (0 : ℚ) ≤ l[j]! - (l[j]!.floor.toNat : ℕ) ∧
        l[j]! - (l[j]!.floor.toNat : ℕ) < 1 := fun j hj => by
      obtain ⟨⟨g0, g1⟩, -⟩ := c1 j hj
      have f0 : 0 ≤ l[j]!.floor := Rat.le_floor_iff.2 (by simpa using g0)
      have f1 : ((l[j]!.floor.toNat : ℕ) : ℚ) = (l[j]!.floor : ℚ) := by
        have : ((l[j]!.floor.toNat : ℕ) : ℤ) = l[j]!.floor := Int.toNat_of_nonneg f0
        exact_mod_cast this
      have f2 : (l[j]!.floor : ℚ) ≤ l[j]! := Rat.floor_le _
      have f3 : l[j]! < (l[j]!.floor : ℚ) + 1 := by exact_mod_cast Rat.lt_floor_add_one _
      refine ⟨?_, by rw [f1]; linarith, by rw [f1]; linarith⟩
      have : ((l[j]!.floor.toNat : ℕ) : ℚ) < (n : ℕ) := by rw [f1]; linarith
      exact_mod_cast this
    -- The end of the piece from a place.
    have stop : ∀ j < l.size, pointAt n C l[(j + 1) % l.size]! =
        (1 - (((if l[(j + 1) % l.size]!.floor == l[j]!.floor && l[j]! < l[(j + 1) % l.size]! then l[(j + 1) % l.size]! -
          (l[j]!.floor.toNat : ℕ) else 1 : ℚ)) : ℝ)) • C l[j]!.floor.toNat +
        (((if l[(j + 1) % l.size]!.floor == l[j]!.floor && l[j]! < l[(j + 1) % l.size]! then l[(j + 1) % l.size]! -
          (l[j]!.floor.toNat : ℕ) else 1 : ℚ)) : ℝ) • C ((l[j]!.floor.toNat + 1) % n) := fun j hj => by
      split_ifs with d
      · simp only [Bool.and_eq_true, beq_iff_eq] at d
        rw [pointAt, d.1]
      · obtain ⟨-, g | g⟩ := c1 j hj
        · exact absurd (by simpa using g) d
        · rw [g, pointAt_nat]; simp
    have side : ∀ j < l.size, (Piece.line (pointAt n C l[j]!) (pointAt n C l[(j + 1) % l.size]!)).In k r[j]! := fun j hj => by
      have a := sub_spec (H.side _ (hn ▸ (on j hj).1)) (l[j]! - (l[j]!.floor.toNat : ℕ))
        (if l[(j + 1) % l.size]!.floor == l[j]!.floor && l[j]! < l[(j + 1) % l.size]! then l[(j + 1) % l.size]! -
          (l[j]!.floor.toNat : ℕ) else 1)
      rw [hn, ← stop j hj] at a
      rw [← e, getElem!_pos (Array.map _ (Array.range l.size)) j (by simpa using hj), Array.getElem_map, Array.getElem_range]
      exact a
    refine ⟨fun j => pointAt n C l[j]!, ⟨by omega, fun j hj => by rw [rs]; exact side j (by omega)⟩, ?_⟩
    rw [rs]
    -- A share of a leg.
    have line : ∀ (a b : ℝ × ℝ) {u v s : ℝ}, u ≤ s → s ≤ v →
        (1 - s) • a + s • b ∈ segment ℝ ((1 - u) • a + u • b) ((1 - v) • a + v • b) := by
      intro a b u v s h1 h2
      rcases (h1.trans h2).eq_or_lt with g | g
      · obtain rfl : u = s := le_antisymm h1 (by linarith)
        exact left_mem_segment ℝ _ _
      · have p : 0 < v - u := sub_pos.2 g
        refine ⟨(v - s) / (v - u), (s - u) / (v - u), div_nonneg (by linarith) p.le, div_nonneg (by linarith) p.le, by field_simp; ring, ?_⟩
        match_scalars <;> field_simp <;> ring
    have mem : ∀ (a b : ℝ × ℝ) {u : ℝ}, 0 ≤ u → u ≤ 1 → (1 - u) • a + u • b ∈ segment ℝ a b := fun a b u h0 h1 =>
      ⟨1 - u, u, by linarith, h0, by ring, rfl⟩
    ext z
    simp only [sidesOf, mem_iUnion, Finset.mem_range, exists_prop]
    constructor
    · rintro ⟨j, hj, m⟩
      obtain ⟨o1, o2, o3⟩ := on j hj
      refine ⟨_, o1, (convex_segment _ _).segment_subset (mem _ _ (by exact_mod_cast o2) (by exact_mod_cast o3.le)) ?_ m⟩
      rw [stop j hj]
      split_ifs with d
      · simp only [Bool.and_eq_true, beq_iff_eq] at d
        obtain ⟨-, q2, q3⟩ := on ((j + 1) % l.size) (Nat.mod_lt _ m0)
        rw [d.1] at q2 q3
        exact mem _ _ (by exact_mod_cast q2) (by exact_mod_cast q3.le)
      · exact mem _ _ (by simp) (by simp)
    · rintro ⟨i, hi, s, s', h0, h1, hs, rfl⟩
      obtain rfl : s = 1 - s' := by linarith
      -- The last place on the leg `i` no further along than the point.
      let J := (Finset.range l.size).filter fun j => l[j]!.floor.toNat = i ∧ ((l[j]! - (i : ℕ) : ℚ) : ℝ) ≤ s'
      have ne : J.Nonempty := by
        obtain ⟨j, hj, e⟩ := Array.getElem_of_mem (c2 i hi)
        refine ⟨j, Finset.mem_filter.2 ⟨Finset.mem_range.2 hj, ?_, ?_⟩⟩
        · rw [getElem!_pos l j hj, e]; exact floor_nat i
        · rw [getElem!_pos l j hj, e, sub_self, Rat.cast_zero]; exact h1
      obtain ⟨j, mj, most⟩ := J.exists_max_image (fun j => l[j]!) ne
      obtain ⟨hj, fi, le⟩ := Finset.mem_filter.1 mj
      have hj := Finset.mem_range.1 hj
      refine ⟨j, hj, ?_⟩
      rw [stop j hj, pointAt, fi]
      refine line _ _ le ?_
      split_ifs with d
      · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at d
        by_contra g
        refine absurd (most _ (Finset.mem_filter.2
          ⟨Finset.mem_range.2 (Nat.mod_lt (j + 1) m0), by rw [d.1, fi], (not_le.1 g).le⟩)) (not_le.2 d.2)
      · simp; linarith

/-! ### Both halves -/

/-- The entries of an array with one more before it, or after it, or both. -/
theorem ends_get {α : Type} [Inhabited α] (p q : Bool) (x y : α) (m : Array α) {s : Array α}
    (hs : s = (if p then #[x] else #[]) ++ m ++ (if q then #[y] else #[])) :
    (p → s[0]! = x) ∧ (∀ i < m.size, s[(if p then 1 else 0) + i]! = m[i]!) ∧ (q → s[(if p then 1 else 0) + m.size]! = y) := by
  subst hs
  have e : ∀ (l : Array α) (i : ℕ), l[i]! = l[i]?.getD default := fun l i => by
    rw [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?]
  simp only [e, Array.getElem?_append, Array.size_append]
  cases p <;> cases q <;> simp <;> intro i hi <;> simp [hi]

/-- The pieces between the points `P 0`, …. -/
def sides (n : ℕ) (P : ℕ → ℝ × ℝ) (j : ℕ) : Piece := .line (P j) (P ((j + 1) % n))

theorem sides_points {n : ℕ} (P : ℕ → ℝ × ℝ) :
    {x | ∃ j < n, ∃ u ∈ Icc (0 : ℝ) 1, x = (sides n P j).at_ u} = sidesOf n P := by
  ext x
  simp only [sidesOf, mem_iUnion, Finset.mem_range, exists_prop, sides, Piece.at_, mem_setOf_eq, segment_eq_image, mem_image]
  exact exists_congr fun j => and_congr_right fun _ => exists_congr fun u => and_congr_right fun _ => eq_comm

end Loft

namespace Spec

open Loft

theorem Straight.steps {ok : Loft.Outline → Prop} {l : List Loft.Outline} {matching : Loft.Matching} {t : Loft}
    (h : Straight ok l matching t)
    (poly : ∀ s, ok s → s.Polygonal) : Made t ∧ ∃ P : ℕ → ℕ → ℝ × ℝ, ∀ i < l.length, Holds t.scale t.spans[i]! (P i) ∧
      sidesOf t.around (P i) = (⋃ Q ∈ pieces l[i]!.start (l[i]!.legs ++ [.to l[i]!.start]), Q) ∧
        (l[i]!.point?.isSome → ∀ j < t.around, P i j = P i 0) := by
  obtain ⟨m, traced, cuts, real, f⟩ := from_through h.flat h.made
  refine ⟨m, ?_⟩
  have hs : t.heights.size = l.length := by rw [f.heights]; simp
  have ho := f.orderly
  have two := ho.two
  simp only [List.size_toArray] at two
  have get : ∀ i, l.toArray[i]! = l[i]! := fun i => by
    rw [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem!_eq_getElem?_getD]
  -- The number of the first outline that is not a point, and of those.
  generalize ha : (if t.tips.1 then 1 else 0 : ℕ) = a at *
  have rs := f.size; have rc := f.pieces; have sp := f.spans
  simp only [List.size_toArray] at rs rc sp
  rw [ha] at rs rc
  -- Where the pieces of an outline are.
  have a1 : a ≤ 1 := by rw [← ha]; split_ifs <;> omega
  have r0 : 0 < real.size := by
    obtain ⟨i, hi, q⟩ := ho.one
    simp only [List.size_toArray] at hi
    have lo := f.low; have hh := f.high
    simp only [List.size_toArray] at hh
    rw [rs, ← ha]
    by_contra g
    split_ifs at g with g1 g2 g2 <;> try omega
    rcases (show i = 0 ∨ i = l.length - 1 by omega) with rfl | rfl
    · rw [← lo, g2] at q; cases q
    · rw [← hh, g1] at q; cases q
  have ends := ends_get _ _ _ _ _ sp
  have mid : ∀ i < real.size, t.spans[a + i]! = real[i]! := fun i hi => by
    rw [← ha]; exact ends.2.1 i hi
  have all : ∀ i < l.length, ∃ P : ℕ → ℝ × ℝ, Holds t.scale t.spans[i]! P ∧
      sidesOf t.around P = (⋃ Q ∈ pieces l[i]!.start (l[i]!.legs ++ [.to l[i]!.start]), Q) ∧
        (l[i]!.point?.isSome → ∀ j < t.around, P j = P 0) := by
    intro i hi
    have mi : l[i]! ∈ l := by rw [getElem!_pos l i hi]; exact List.getElem_mem hi
    obtain ⟨f1, f2, f3⟩ := h.fit _ mi
    have tr := f.traces i (by simpa using hi)
    rw [get] at tr
    obtain ⟨C, H, cov, pt⟩ := traced_spec (poly _ (h.kind _ mi)) ⟨f1, f2⟩ f3 tr
    have ar : (t.spans[i]!).size = t.around := m.even i (by rw [m.spans, hs]; exact hi)
    -- An end that is a point: all its pieces are that point.
    have tip : l[i]!.point?.isSome → t.spans[i]! = (real[0]!.map fun _ => traced[i]!.spans[0]!) →
        ∃ P : ℕ → ℝ × ℝ, Holds t.scale t.spans[i]! P ∧
          sidesOf t.around P = (⋃ Q ∈ pieces l[i]!.start (l[i]!.legs ++ [.to l[i]!.start]), Q) ∧
            (l[i]!.point?.isSome → ∀ j < t.around, P j = P 0) := by
      intro p e
      have one := pt p
      have h0 := H.side 0 H.pos
      rw [one] at h0 cov
      have pos : 0 < t.around := by
        obtain ⟨_, H', -, -⟩ : ∃ P : ℕ → ℝ × ℝ, Holds t.scale real[0]! P ∧ True ∧ True := by
          have ia : a + 0 < l.length := by rw [rs] at r0; split_ifs at r0 <;> omega
          have ma : l[a + 0]! ∈ l := by rw [getElem!_pos l _ ia]; exact List.getElem_mem ia
          obtain ⟨g1, g2, g3⟩ := h.fit _ ma
          have tr := f.traces (a + 0) (by simpa using ia)
          rw [get] at tr
          obtain ⟨C, H, -, -⟩ := traced_spec (poly _ (h.kind _ ma)) ⟨g1, g2⟩ g3 tr
          obtain ⟨P, H', -⟩ := places_spec H (rc 0 r0)
          exact ⟨P, H', trivial, trivial⟩
        have := H'.pos
        rwa [← ar, e, Array.size_map]
      refine ⟨fun _ => C 0, ⟨by rw [ar]; exact pos, fun j hj => ?_⟩, ?_, fun _ _ _ => rfl⟩
      · rw [e] at hj ⊢
        rw [getElem!_pos (Array.map _ _) j hj, Array.getElem_map]
        exact h0
      · rw [← cov]
        ext z
        simp only [sidesOf, mem_iUnion, Finset.mem_range, exists_prop, segment_same, mem_singleton_iff]
        constructor
        · rintro ⟨_, _, e⟩
          exact ⟨0, by omega, by rw [Nat.mod_one, segment_same]; exact e⟩
        · rintro ⟨w, hw, e⟩
          obtain rfl : w = 0 := by omega
          rw [Nat.mod_one, segment_same] at e
          exact ⟨0, pos, e⟩
    by_cases i0 : i < a
    · have t1 : t.tips.1 = true := by by_contra g; rw [← ha, ite_eq_right g] at i0; omega
      obtain rfl : i = 0 := by omega
      refine tip (by have := f.low; rwa [t1, get, eq_comm] at this) ?_
      exact ends.1 t1
    by_cases i1 : i < a + real.size
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 i0)
      have hj : j < real.size := by omega
      obtain ⟨P, H', cov'⟩ := places_spec H (rc j hj)
      rw [← mid j hj] at H' cov'
      refine ⟨P, H', by rw [← ar, cov', cov], fun p => ?_⟩
      -- An outline between the points at the ends is none.
      exfalso
      have lo := f.low; have hh := f.high
      simp only [List.size_toArray, get] at lo hh
      rcases Nat.eq_zero_or_pos (a + j) with z | z
      · have : t.tips.1 = false := by by_contra g; rw [ite_eq_left (by simpa using g)] at ha; omega
        rw [z, ← lo, this] at p; cases p
      rcases Nat.lt_or_ge (a + j + 1) l.length with z' | z'
      · have := ho.between _ z (by simpa using z')
        rw [get, p] at this; cases this
      · have : t.tips.2 = false := by by_contra g; rw [ite_eq_left (by simpa using g)] at rs; omega
        rw [show a + j = l.length - 1 by omega, ← hh, this] at p; cases p
    · have t2 : t.tips.2 = true := by by_contra g; rw [ite_eq_right g] at rs; omega
      rw [ite_eq_left t2] at rs
      obtain rfl : i = l.length - 1 := by omega
      refine tip (by have := f.high; simp only [List.size_toArray, get] at this; rwa [t2, eq_comm] at this) ?_
      have := ends.2.2 t2
      rwa [ha, show a + real.size = l.length - 1 by omega] at this
  choose! P hP using all
  exact ⟨P, hP⟩

/-- The enclosures of a loft hold outlines of straight sides. -/
theorem loftFits_polygonal : loftFits Loft.Outline.Polygonal := by
  intro l matching t h
  obtain ⟨m, P, hP⟩ := h.steps fun _ => id
  obtain ⟨-, traced, cuts, real, f⟩ := from_through h.flat h.made
  have hs : t.heights.size = l.length := by rw [f.heights]; simp
  have ar : ∀ i < l.length, (t.spans[i]!).size = t.around := fun i hi => m.even i (by rw [m.spans, hs]; exact hi)
  have lo := f.low; have hh := f.high
  simp only [List.size_toArray] at lo hh
  have two := m.two
  refine ⟨by rw [f.heights]; simp, fun i => sides t.around (P i), ⟨fun i hi j hj => ?_, fun i hi j hj => ?_, fun p => ?_,
    fun p => ?_⟩, fun i hi s e => ?_⟩
  · rw [hs] at hi
    have := (hP i hi).1.side j (by rw [ar i hi]; exact hj)
    rwa [ar i hi] at this
  · simp [sides, Piece.at_]
  · have c := (hP 0 (by omega)).2.2 (by rw [lo] at p; simpa using p)
    exact ⟨P 0 0, fun j hj => by simp only [sides]; rw [c j hj, c _ (Nat.mod_lt _ (by omega))]⟩
  · have c := (hP (l.length - 1) (by omega)).2.2 (by rw [hh] at p; simpa using p)
    rw [hs]
    exact ⟨P (l.length - 1) 0, fun j hj => by simp only [sides]; rw [c j hj, c _ (Nat.mod_lt _ (by omega))]⟩
  · have : l[i]! = s := by
      rw [getElem!_pos l i hi]
      rw [getElem?_pos l i hi] at e
      exact Option.some.inj e
    rw [sides_points, (hP i hi).2.1, this]

/-- The volume of a loft with a straight skin through outlines of straight sides is finite and lies between the kernel's two
numbers. -/
theorem loftVolume_polygonal : loftVolume Loft.Outline.Polygonal := by
  intro l matching t h c fits
  obtain ⟨m, P, hP⟩ := h.steps fun _ => id
  obtain ⟨-, traced, cuts, real, f⟩ := from_through h.flat h.made
  have hs : t.heights.size = l.length := by rw [f.heights]; simp
  refine m.within (fun i hi j hj => ?_) fits
  rw [hs] at hi
  have := (hP i hi).1.side j (by rw [m.even i (by rw [m.spans, hs]; exact hi)]; exact hj)
  revert this
  generalize (t.spans[i]!)[j]! = s
  cases s with
  | line p q => exact fun _ => ⟨p, q, rfl⟩
  | arc => exact fun h => h.elim
  | oval => exact fun h => h.elim

/-- For outlines of straight sides as they are given there are closed curves that trace them, and the volume of the solid between
these lies between the kernel's two numbers. Which points of two outlines belong together is the kernel's choice
(`Spec.loftBetween`). -/
theorem loftBetween_polygonal : loftBetween Loft.Outline.Polygonal := loftBetween_of loftVolume_polygonal loftFits_polygonal

end Spec

namespace Loft

/-- The volume of `S` is no further from the number that is written for a loft than what is written after the ±. -/
theorem Within.shown {t : Loft} {S : Set R3} (h : t.Within S) :
    |MeasureTheory.volume.real S - (t.bounds.shown.1 * Tight.Answer.place t.bounds.shown.2.2 : ℚ)| ≤
      (t.bounds.shown.2.1 * Tight.Answer.place t.bounds.shown.2.2 : ℚ) := by
  have w := t.bounds.shown_spec
  have w1 := (Rat.cast_le (K := ℝ)).2 w.1; have w2 := (Rat.cast_le (K := ℝ)).2 w.2
  rw [Rat.cast_sub] at w1; rw [Rat.cast_add] at w2
  have h1 : (t.bounds.lo : ℝ) ≤ _ := h.2.1
  have h2 : _ ≤ (t.bounds.hi : ℝ) := h.2.2
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- A loft with a straight skin through untilted outlines of straight sides: closed curves trace the outlines as they are given,
and the volume of the solid between them is finite and no further from the number that is written than what is written after
the ±. -/
theorem volume_shown {l : List Outline} {matching : Matching} {t : Loft} (h : Spec.Straight Outline.Polygonal l matching t) :
    ∃ c, t.Fits c ∧ Traces t.around c l ∧ MeasureTheory.volume (t.body c) ≠ ⊤ ∧
      |MeasureTheory.volume.real (t.body c) - (t.bounds.shown.1 * Tight.Answer.place t.bounds.shown.2.2 : ℚ)| ≤
        (t.bounds.shown.2.1 * Tight.Answer.place t.bounds.shown.2.2 : ℚ) :=
  let ⟨_, c, h1, h2, h3⟩ := Spec.loftBetween_polygonal l matching t h
  ⟨c, h1, h2, h3.1, h3.shown⟩

end Loft

end LeanKernel
