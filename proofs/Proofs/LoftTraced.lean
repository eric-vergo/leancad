import Proofs.LoftPieces
import Proofs.LoftVolume
import Proofs.Tight

/-!
# The enclosures of a loft hold its outlines

In this file we prove that the pieces that the kernel makes of an outline, with enclosures, hold a closed curve of lines and arcs
that traces the outline, wherever it is cut. With the volume from `Proofs.LoftVolume` the whole statement about lofts with a
straight skin follows.

## Main definitions

* `LeanKernel.Loft.pointAt`: the point of a closed curve at a place, of which the whole part says on which piece.

## Main statements

* `LeanKernel.Loft.traced_spec`: the pieces of an outline with enclosures.
* `LeanKernel.Loft.recut_spec`: these cut at places, or a circle cut in directions.
* `LeanKernel.Spec.loftFits_holds`, `LeanKernel.Spec.loftBetween_holds`: the enclosures of a loft hold its outlines, and the
volume of the solid between these lies between the kernel's two numbers.
* `LeanKernel.Loft.volume_shown`: the same for the number that is written with its ±.

## Tags

loft, outline, enclosure
-/

open Set

namespace LeanKernel

namespace Loft

open Spec Planar

local notation "B" => Loft.Outline.bits

/-! ### Pieces from the legs -/

/-- Where a leg starts, and where it ends. -/
def Outline.Piece.first : Outline.Piece → Solid.P2
  | .line p _ => p
  | .arc _ _ _ p _ => p
def Outline.Piece.last : Outline.Piece → Solid.P2
  | .line _ q => q
  | .arc _ _ _ _ q => q

/-- The points of a leg. -/
noncomputable def Outline.Piece.shape : Outline.Piece → Set (ℝ × ℝ)
  | .line p q => segment ℝ (pt2 p) (pt2 q)
  | .arc c _ w p q => legPoints (pt2 p) (.arc c w q)

/-- What is checked of a leg: its numbers are fit, and the ends of an arc are at its radius from its centre. -/
def Outline.Piece.Sound : Outline.Piece → Prop
  | .line p q => FitP p ∧ FitP q
  | .arc c r2 _ p q => (FitP c ∧ FitP p ∧ FitP q ∧ r2.Fit) ∧ r2.val = dsq (pt2 c) (pt2 p) ∧
    dsq (pt2 c) (pt2 p) = dsq (pt2 c) (pt2 q) ∧
    r2.val ≠ 0

theorem Outline.Piece.Sound.ends {P : Outline.Piece} (h : P.Sound) : pt2 P.first ∈ P.shape ∧ pt2 P.last ∈ P.shape := by
  cases P with
  | line p q => exact ⟨left_mem_segment ℝ _ _, right_mem_segment ℝ _ _⟩
  | arc c r2 w p q => exact ends_mem_arc w h.2.2.1

/-- Legs one after the other, from `a` to `b`. -/
noncomputable def Chain : ℝ × ℝ → List Outline.Piece → ℝ × ℝ → Prop
  | a, [], b => a = b
  | a, s :: l, b => pt2 s.first = a ∧ Chain (pt2 s.last) l b

/-- The points of legs. -/
noncomputable def covered (l : List Outline.Piece) : Set (ℝ × ℝ) := ⋃ s ∈ l, s.shape

theorem far_spec {c p : Solid.P2} (hc : FitP c) (hp : FitP p) :
    ((p.1 - c.1) * (p.1 - c.1) + (p.2 - c.2) * (p.2 - c.2)).Eq (dsq (pt2 c) (pt2 p)) := by
  have c1 := Planar.eq_self hc.1; have c2 := Planar.eq_self hc.2
  have p1 := Planar.eq_self hp.1; have p2 := Planar.eq_self hp.2
  unfold dsq pt2
  values

/-- What the kernel makes of the legs from `p` on. -/
theorem legs_spec : ∀ {legs : List Solid.Leg} {p : Solid.P2} {L : List Outline.Piece}, FitP p → (∀ g ∈ legs, legFit g) →
    Outline.pieces.along p legs = .ok L →
    (∀ P ∈ L, P.Sound) ∧ Chain (pt2 p) L (pt2 ((p :: legs.map Solid.Leg.stop).getLast (by simp))) ∧
      insert (pt2 p) (covered L) = insert (pt2 p) (⋃ P ∈ pieces p legs, P)
  | [], p, L, _, _, h => by
    rw [Outline.pieces.along] at h
    cases h
    exact ⟨by simp, rfl, by simp [covered, pieces]⟩
  | g :: legs, p, L, hp, fit, h => by
    have hq : FitP g.stop := Planar.legFit.stop (fit g (List.mem_cons_self ..))
    have last : (p :: (g :: legs).map Solid.Leg.stop).getLast (by simp) = (g.stop :: legs.map Solid.Leg.stop).getLast
        (by simp) := by
      simp
    have all : (⋃ P ∈ pieces p (g :: legs), P) = legPoints (pt2 p) g ∪ ⋃ P ∈ pieces g.stop legs, P := by simp [pieces]
    have key : ∀ {S A C : Set (ℝ × ℝ)}, pt2 g.stop ∈ S → insert (pt2 g.stop) A = insert (pt2 g.stop) C → S ∪ A = S ∪ C :=
      fun {S A C} mq e => by
        rw [← insert_eq_of_mem mq, insert_union, ← union_insert, e, union_insert, ← insert_union]
    rw [last, all]
    have cons : ∀ {P : Outline.Piece} {L' : List Outline.Piece}, Outline.pieces.along g.stop legs = .ok L' → P.Sound →
        P.first = p →
        P.last = g.stop → P.shape = legPoints (pt2 p) g → (∀ Q ∈ P :: L', Q.Sound) ∧
          Chain (pt2 p) (P :: L') (pt2 ((g.stop :: legs.map Solid.Leg.stop).getLast (by simp))) ∧
          insert (pt2 p) (covered (P :: L')) = insert (pt2 p) (legPoints (pt2 p) g ∪ ⋃ P ∈ pieces g.stop legs, P) := by
      intro P L' hL so e1 e2 e3
      obtain ⟨l1, l2, l3⟩ := legs_spec hq (fun g m => fit g (List.mem_cons_of_mem _ m)) hL
      refine ⟨List.forall_mem_cons.2 ⟨so, l1⟩, ⟨by rw [e1], by rw [e2]; exact l2⟩, ?_⟩
      have : covered (P :: L') = P.shape ∪ covered L' := by simp [covered]
      rw [this, e3, key (by rw [← e3, ← e2]; exact so.ends.2) l3]
    cases g with
    | «to» q =>
      rw [Outline.pieces.along] at h
      obtain ⟨L', hL, h⟩ := bind_ok h
      split_ifs at h with c <;> cases h
      · exact cons hL ⟨hp, hq⟩ rfl rfl rfl
      · have hq : FitP q := hq
        have e : pt2 p = pt2 q := (p2_beq hp hq).1 (by simpa [bne] using c)
        obtain ⟨l1, l2, l3⟩ := legs_spec hq (fun g m => fit g (List.mem_cons_of_mem _ m)) hL
        refine ⟨l1, by rw [e]; exact l2, ?_⟩
        rw [e]
        simp only [legPoints, segment_same, singleton_union, insert_eq_of_mem (mem_insert _ _)]
        exact l3
    | arc c w q =>
      have fc := fit _ (List.mem_cons_self ..)
      have hc : FitP c := ⟨fc.1, fc.2.1⟩
      have hq : FitP q := hq
      have f1 := far_spec hc hq; have f2 := far_spec hc hp
      rw [Outline.pieces.along] at h
      dsimp only at h
      obtain ⟨n0, h⟩ := guard_ok nofun h
      obtain ⟨e, h⟩ := guard_ok nofun h
      obtain ⟨L', hL, h⟩ := bind_ok h
      cases h
      have e : dsq (pt2 c) (pt2 q) = dsq (pt2 c) (pt2 p) := by
        have := (Surd.beq_spec f1.1 f2.1).1 (by simpa [bne] using e)
        rwa [f1.2, f2.2] at this
      refine cons hL ⟨⟨hc, hp, hq, f1.1⟩, by rw [f1.2, e], e.symm, fun z => n0 ((Surd.isZero_spec f1.1).2 z)⟩ rfl rfl rfl
    | bend =>
      rw [Outline.pieces.along] at h
      · cases h

/-! ### Enclosures of a leg -/

theorem shrunk_spec {k : ℤ} {x : Iv} {r : ℝ} (h : x.Holds r) :
    (Outline.shrunk k x).Holds B (r / 2 ^ k) := by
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


theorem shrunk1_spec {k : ℤ} {x : Surd} (h : x.Real) : Piece.In.length k x.val (Outline.shrunk1 k x) :=
  shrunk_spec (Iv.ofSurd_spec _ h)

theorem shrunk2_spec {k : ℤ} {p : Solid.P2} (h : FitP p) :
    Piece.In.length k (pt2 p).1 (Outline.shrunk2 k p).1 ∧ Piece.In.length k (pt2 p).2 (Outline.shrunk2 k p).2 :=
  ⟨shrunk1_spec h.1.real, shrunk1_spec h.2.real⟩

theorem bearing_spec {k : ℤ} {c p : Solid.P2} {a : Fix} (hc : FitP c) (hp : FitP p) (h : Outline.bearing k c p = .ok a) :
    ∃ θ, a.Holds B θ ∧ onCircle (pt2 c) √(dsq (pt2 c) (pt2 p)) θ = pt2 p := by
  unfold Outline.bearing at h
  split at h
  swap
  · cases h
  rename_i a' e
  cases h
  have s1 : (p.1 - c.1).Eq (p.1.val - c.1.val) := by
    have := Planar.eq_self hc.1; have := Planar.eq_self hp.1; values
  have s2 : (p.2 - c.2).Eq (p.2.val - c.2.val) := by
    have := Planar.eq_self hc.2; have := Planar.eq_self hp.2; values
  have h1 := shrunk1_spec (k := k) s1.1.real; have h2 := shrunk1_spec (k := k) s2.1.real
  rw [s1.2] at h1; rw [s2.2] at h2
  obtain ⟨θ, hθ, e1, e2⟩ := Fix.angle_spec h1 h2 e
  have d : (0 : ℝ) < 2 ^ k := by positivity
  generalize (2 : ℝ) ^ k = D at d e1 e2
  have r : √((p.1.val - c.1.val) / D * ((p.1.val - c.1.val) / D) + (p.2.val - c.2.val) / D * ((p.2.val - c.2.val) / D)) =
      √(dsq (pt2 c) (pt2 p)) / D := by
    rw [show (p.1.val - c.1.val) / D * ((p.1.val - c.1.val) / D) + (p.2.val - c.2.val) / D * ((p.2.val - c.2.val) / D) =
      dsq (pt2 c) (pt2 p) / D ^ 2 by simp only [dsq, pt2]; field_simp, Real.sqrt_div (dsq_nonneg _ _), Real.sqrt_sq d.le]
  rw [r, div_mul_eq_mul_div, div_left_inj' d.ne'] at e1 e2
  refine ⟨θ, hθ, ?_⟩
  refine Prod.ext ?_ ?_
  · change c.1.val + _ = p.1.val
    rw [← e1]; ring
  · change c.2.val + _ = p.2.val
    rw [← e2]; ring

theorem holds_turn : ((Fix.pi B).times 2).Holds B (2 * Real.pi) := by
  have := Fix.holds_times (Fix.holds_pi (b := B)) 2
  rw [mul_comm]
  exact_mod_cast this

/-- The numbers of a leg in enclosures hold it. -/
theorem span_spec {k : ℤ} {P : Outline.Piece} {s : Span} (h : P.Sound) (e : P.span k = .ok s) :
    ∃ c : Piece, c.In k s ∧ c.at_ 0 = pt2 P.first ∧ c.at_ 1 = pt2 P.last ∧ c.at_ '' Icc 0 1 = P.shape ∧
      ∀ C r2 w p q, P = .arc C r2 w p q → ∃ a e, c = .arc (pt2 C) √r2.val a e ∧ if w then a < e else e < a := by
  cases P with
  | line p q =>
    cases e
    refine ⟨.line (pt2 p) (pt2 q), ⟨(shrunk2_spec h.1).1, (shrunk2_spec h.1).2, (shrunk2_spec h.2).1, (shrunk2_spec h.2).2⟩,
      by simp [Piece.at_, Outline.Piece.first], by simp [Piece.at_, Outline.Piece.last], ?_, fun _ _ _ _ _ g => nomatch g⟩
    simp only [Outline.Piece.shape, segment_eq_image]; rfl
  | arc C r2 w p q =>
    obtain ⟨⟨hc, hp, hq, hr⟩, v, d, n0⟩ := h
    have R0 : √r2.val ≠ 0 := (Real.sqrt_pos.2 (lt_of_le_of_ne (v ▸ dsq_nonneg _ _) (Ne.symm n0))).ne'
    have rad : Piece.In.length k √r2.val
        (Outline.shrunk k (Iv.sqrtOfSquare (Iv.ofSurd r2 (2 * Outline.finer k)) (Outline.finer k))) :=
      shrunk_spec (Iv.sqrtOfSquare_spec _ (Iv.ofSurd_spec _ hr.real) (v ▸ dsq_nonneg _ _))
    have pp := Real.two_pi_pos
    -- An arc between two angles that are up to a turn apart.
    have fin : ∀ {α ε : ℝ} {a' e' : Fix}, a'.Holds B α → e'.Holds B ε → onCircle (pt2 C) √r2.val α = pt2 p →
        onCircle (pt2 C) √r2.val ε = pt2 q →
        (if w then 0 < ε - α ∧ ε - α ≤ 2 * Real.pi else 0 < α - ε ∧ α - ε ≤ 2 * Real.pi) →
        s = .arc (Outline.shrunk2 k C)
          (Outline.shrunk k (Iv.sqrtOfSquare (Iv.ofSurd r2 (2 * Outline.finer k)) (Outline.finer k))) a' e' →
        ∃ c : Piece, c.In k s ∧ c.at_ 0 = pt2 p ∧ c.at_ 1 = pt2 q ∧ c.at_ '' Icc 0 1 = legPoints (pt2 p) (.arc C w q) ∧
          ∀ C' r2' w' p' q', Outline.Piece.arc C r2 w p q = .arc C' r2' w' p' q' →
            ∃ a e, c = .arc (pt2 C') √r2'.val a e ∧ if w' then a < e else e < a := by
      intro α ε a' e' ha he h1 h2 t rfl
      refine ⟨.arc (pt2 C) √r2.val α ε, ⟨(shrunk2_spec hc).1, (shrunk2_spec hc).2, rad, ha, he⟩, by rw [at_arc]; simpa using h1,
        by rw [at_arc]; simpa using h2, by rw [← h1]; exact (legPoints_onCircle R0 t h2).symm, fun _ _ _ _ _ g => ?_⟩
      cases g
      refine ⟨α, ε, rfl, ?_⟩
      cases w <;> simp only [Bool.false_eq_true, ite_true, ite_false] at t ⊢ <;> linarith [t.1]
    unfold Outline.Piece.span at e
    dsimp only at e
    obtain ⟨a, ha, e⟩ := bind_ok e
    obtain ⟨α, hα, eα⟩ := bearing_spec hc hp ha
    rw [← v] at eα
    have one : ∀ θ, onCircle (pt2 C) √r2.val (θ + 2 * Real.pi) = onCircle (pt2 C) √r2.val θ := fun θ => by
      have := onCircle_period (pt2 C) √r2.val θ 1
      rwa [Int.cast_one, one_mul] at this
    have less : ∀ θ, onCircle (pt2 C) √r2.val (θ - 2 * Real.pi) = onCircle (pt2 C) √r2.val θ := fun θ => by
      rw [← one, sub_add_cancel]
    by_cases same : (p == q) = true
    · -- A whole turn.
      rw [ite_eq_left same] at e
      cases e
      have pq := (p2_beq hp hq).1 same
      cases w
      · exact fin hα (Fix.holds_sub hα holds_turn) eα (by rw [less, eα, pq])
          (by simp only [Bool.false_eq_true, ite_false]; constructor <;> linarith) rfl
      · exact fin hα (Fix.holds_add hα holds_turn) eα (by rw [one, eα, pq])
          (by simp only [ite_true]; constructor <;> linarith) rfl
    · rw [ite_eq_right same] at e
      obtain ⟨b, hb, e⟩ := bind_ok e
      obtain ⟨β, hβ, eβ⟩ := bearing_spec hc hq hb
      rw [← d, ← v] at eβ
      obtain ⟨g, e⟩ := guard_ok nofun e
      cases e
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_le] at g
      obtain ⟨⟨g1, g2⟩, g3⟩ := g
      have hd := Fix.holds_sub hβ hα
      have l1 := Fix.pos_of_holds (Fix.holds_sub holds_turn hd) g2
      have l2 := Fix.pos_of_holds (Fix.holds_add holds_turn hd) g3
      have neg : (b - a).hi < 0 → β - α < 0 := fun g => by
        have := Fix.pos_of_holds (Fix.holds_neg hd) (show 0 < (b - a).neg.lo by simp only [Fix.neg]; omega)
        linarith
      have sign : 0 < (b - a).lo ∨ (b - a).hi < 0 := by
        simp only [Fix.hasZero, Bool.and_eq_true, decide_eq_true_eq] at g1
        omega
      cases w
      · by_cases l : (b - a).hi < 0
        · have := neg l
          exact fin hα hβ eα eβ (by simp only [Bool.false_eq_true, ite_false]; constructor <;> linarith) (by simp [l])
        · have := Fix.pos_of_holds hd (sign.resolve_right l)
          exact fin hα (Fix.holds_sub hβ holds_turn) eα ((less β).trans eβ)
            (by simp only [Bool.false_eq_true, ite_false]; constructor <;> linarith) (by simp [l])
      · by_cases l : 0 < (b - a).lo
        · have := Fix.pos_of_holds hd l
          exact fin hα hβ eα eβ (by simp only [ite_true]; constructor <;> linarith) (by simp [l])
        · have := neg (sign.resolve_left l)
          exact fin hα (Fix.holds_add hβ holds_turn) eα ((one β).trans eβ)
            (by simp only [ite_true]; constructor <;> linarith) (by simp [l])

/-- The ends of legs that make a closed curve. -/
theorem chain_ends : ∀ {l : List Outline.Piece} {a b : ℝ × ℝ}, Chain a l b → ∀ j (hj : j < l.length),
    (j = 0 → pt2 l[j].first = a) ∧ (∀ h : j + 1 < l.length, pt2 l[j].last = pt2 l[j + 1].first) ∧
      (j + 1 = l.length → pt2 l[j].last = b)
  | s :: l, a, b, h, 0, _ => by
    refine ⟨fun _ => h.1, fun h' => ?_, fun e => ?_⟩
    · exact ((chain_ends h.2 0 (by simpa using h')).1 rfl).symm
    · have : l = [] := List.eq_nil_of_length_eq_zero (by simpa using e.symm)
      subst this
      exact h.2
  | s :: l, a, b, h, j + 1, hj => by
    obtain ⟨-, h2, h3⟩ := chain_ends h.2 j (by simpa using hj)
    exact ⟨fun e => absurd e (by omega), fun h' => by simpa using h2 (by simpa using h'),
      fun e => by simpa using h3 (by simpa using e)⟩

/-- For a whole circle all legs are arcs of it, and run the same way. -/
theorem round_spec {L : List Outline.Piece} {c₀ : Solid.P2} (so : ∀ P ∈ L, P.Sound) (h : Outline.round? L = some c₀) :
    ∃ (R : ℝ) (w : Bool), R ≠ 0 ∧ ∀ P ∈ L, ∃ c r2 p q, P = .arc c r2 w p q ∧ pt2 c = pt2 c₀ ∧ √r2.val = R := by
  unfold Outline.round? at h
  split at h
  swap
  · cases h
  rename_i c r2 w p q rest
  split_ifs at h with al
  cases h
  have s0 := so _ (List.mem_cons_self ..)
  refine ⟨√r2.val, w, (Real.sqrt_pos.2 (lt_of_le_of_ne (s0.2.1 ▸ dsq_nonneg _ _) (Ne.symm s0.2.2.2))).ne', List.forall_mem_cons.2
    ⟨⟨_, _, _, _, rfl, rfl, rfl⟩, fun P m => ?_⟩⟩
  have a := List.all_eq_true.1 al P m
  have sP := so P (List.mem_cons_of_mem _ m)
  cases P with
  | line => cases a
  | arc c' r2' w' p' q' =>
    simp only [Bool.and_eq_true, beq_iff_eq] at a
    obtain ⟨⟨a1, a2⟩, rfl⟩ := a
    exact ⟨_, _, _, _, rfl, ((p2_beq s0.1.1 sP.1.1).1 a1).symm, by rw [(Surd.beq_spec s0.1.2.2.2 sP.1.2.2.2).1 a2]⟩

/-- What the enclosures of an outline hold, where it is a whole circle: arcs of a circle that are all of it. -/
def Whole (n : ℕ) (c : ℕ → Piece) : Prop :=
  ∃ C R, R ≠ 0 ∧ (∃ a e, c 0 = .arc C R a e) ∧ dots n c = range (onCircle C R)

/-- The legs of an outline in enclosures hold a closed curve that traces it. An outline that is one point has one piece, from it
to itself. -/
theorem traced_spec {k : ℤ} {s : Outline} {t : Outline.Traced} (hs : FitP s.start) (fit : ∀ g ∈ s.legs, legFit g)
    (h : s.traced k = .ok t) :
    ∃ c, HeldCurve k t.spans c ∧ dots t.spans.size c = (⋃ P ∈ pieces s.start (s.legs ++ [.to s.start]), P) ∧
      (s.point?.isSome → t.spans.size = 1 ∧ ∃ p, c 0 = .line p p) ∧ (t.whole = true → Whole t.spans.size c) := by
  unfold Outline.traced at h
  dsimp only at h
  split at h
  · -- A point.
    rename_i p e
    have e' : s.legs = [.to p] ∧ (p == s.start) = true := by
      unfold Outline.point? at e
      split at e
      · rename_i q hq
        split_ifs at e with c
        cases e
        exact ⟨hq, c⟩
      · cases e
    obtain ⟨e1, e2⟩ := e'
    have hp : FitP p := by have := fit (.to p) (by rw [e1]; simp); exact this
    have ps := (p2_beq hp hs).1 e2
    cases h
    have two := shrunk2_spec (k := k) hp
    refine ⟨fun _ => .line (pt2 p) (pt2 p), ⟨by simp, fun j hj => ?_, fun j _ => by simp [Piece.at_]⟩, ?_,
      fun _ => ⟨by simp, _, rfl⟩, fun w => nomatch w⟩
    · have : j = 0 := by simpa using hj
      subst this
      exact ⟨two.1, two.2, two.1, two.2⟩
    · have all : (⋃ P ∈ pieces s.start (s.legs ++ [.to s.start]), P) = {pt2 p} := by
        have : (⋃ P ∈ pieces s.start (s.legs ++ [.to s.start]), P) =
            segment ℝ (pt2 s.start) (pt2 p) ∪ segment ℝ (pt2 p) (pt2 s.start) := by
          rw [e1]; simp [pieces, legPoints]; rfl
        rw [this, ← ps, segment_same, union_self]
      rw [all]
      ext x
      simp only [dots, Piece.at_, ← add_smul, sub_add_cancel, one_smul, mem_ofPred_eq, mem_singleton_iff]
      exact ⟨fun ⟨_, _, _, _, e⟩ => e, fun e => ⟨0, by simp, 0, by simp, e⟩⟩
  · rename_i np
    obtain ⟨L, hL, h⟩ := bind_ok h
    unfold Outline.pieces at hL
    obtain ⟨L', hL', hL⟩ := bind_ok hL
    obtain ⟨em, hL⟩ := guard_ok nofun hL
    cases hL
    obtain ⟨so, l2, l3⟩ := legs_spec hs (fun g m => by
        rcases List.mem_append.1 m with m | m
        · exact fit g m
        · obtain rfl := List.mem_singleton.1 m; exact hs) hL'
    have last : ((s.start :: (s.legs ++ [Solid.Leg.to s.start]).map Solid.Leg.stop).getLast (by simp)) = s.start :=
      by simp [Solid.Leg.stop]
    rw [last] at l2
    have n0 : 0 < L.length := List.length_pos_iff.2 fun e => by simp [e] at em
    obtain ⟨S, hS, h⟩ := bind_ok h
    obtain ⟨s1, s2⟩ := list_mapM_ok hS
    have each : ∀ j, ∃ c : Piece, ∀ hj : j < L.length, c.In k S.toArray[j]! ∧ c.at_ 0 = pt2 L[j].first ∧ c.at_ 1 = pt2 L[j].last ∧
        c.at_ '' Icc 0 1 = L[j].shape ∧
          ∀ C r2 w p q, L[j] = .arc C r2 w p q → ∃ a e, c = .arc (pt2 C) √r2.val a e ∧ if w then a < e else e < a := by
      intro j
      by_cases hj : j < L.length
      · obtain ⟨b, hb, e⟩ := s2 j L[j] (by simp [hj])
        have ej : S.toArray[j]! = b := by
          rw [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, List.getElem?_toArray, hb]; rfl
        obtain ⟨c, hc⟩ := span_spec (so _ (List.getElem_mem hj)) e
        exact ⟨c, fun _ => ej ▸ hc⟩
      · exact ⟨.line 0 0, fun h => absurd h hj⟩
    choose c hc using each
    have sz : S.toArray.size = L.length := by simpa using s1
    have H : HeldCurve k S.toArray c := by
      refine ⟨by omega, fun j hj => (hc j (by omega)).1, fun j hj => ?_⟩
      have hj : j < L.length := by omega
      obtain ⟨-, e1, e2⟩ := chain_ends l2 j hj
      rw [sz, (hc j hj).2.2.1]
      rcases Nat.lt_or_ge (j + 1) L.length with g | g
      · rw [Nat.mod_eq_of_lt g, (hc _ g).2.1, e1 g]
      · have g : j + 1 = L.length := by omega
        rw [g, Nat.mod_self, (hc 0 n0).2.1, e2 g, (chain_ends l2 0 n0).1 rfl]
    have cov : dots S.toArray.size c = ⋃ P ∈ pieces s.start (s.legs ++ [.to s.start]), P := by
      have a : dots S.toArray.size c = covered L := by
        ext z
        simp only [dots, covered, mem_iUnion, exists_prop, sz, mem_ofPred_eq]
        constructor
        · rintro ⟨j, hj, u, hu, rfl⟩
          exact ⟨L[j], List.getElem_mem hj, by rw [← (hc j hj).2.2.2.1]; exact mem_image_of_mem _ hu⟩
        · rintro ⟨x, mx, m⟩
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem mx
          rw [← (hc j hj).2.2.2.1] at m
          obtain ⟨u, hu, rfl⟩ := m
          exact ⟨j, hj, u, hu, rfl⟩
      have m1 : pt2 s.start ∈ covered L :=
        mem_iUnion₂.2 ⟨_, List.getElem_mem n0, by rw [← (chain_ends l2 0 n0).1 rfl]; exact (so _ (List.getElem_mem n0)).ends.1⟩
      -- The leg that closes the outline ends there.
      have m2 : ∀ (l : List Solid.Leg) (p : Solid.P2), pt2 s.start ∈ ⋃ P ∈ pieces p (l ++ [.to s.start]), P := by
        intro l
        induction l with
        | nil => intro p; simp [pieces, legPoints, right_mem_segment]
        | cons g l ih =>
          intro p
          have : (⋃ P ∈ pieces p (g :: l ++ [.to s.start]), P) = legPoints (pt2 p) g ∪ ⋃ P ∈ pieces g.stop (l ++ [.to s.start]),
              P := by
            simp [pieces]
          rw [this]; exact .inr (ih _)
      rw [a, ← insert_eq_of_mem m1, l3, insert_eq_of_mem (m2 _ _)]
    have back := H.back
    obtain ⟨-, h⟩ := guard_ok nofun h
    have whole : ∀ c₀, Outline.round? L = some c₀ → Whole S.toArray.size c ∧
        Whole S.toArray.size fun j => (c (S.toArray.size - 1 - j)).back := by
      intro c₀ e
      obtain ⟨R, w, R0, al⟩ := round_spec so e
      have arcs : ∀ j < S.toArray.size, ∃ a e, c j = .arc (pt2 c₀) R a e ∧ if w then a < e else e < a := fun j hj => by
        have hj : j < L.length := by omega
        obtain ⟨C, r2, p, q, e, e1, e2⟩ := al _ (List.getElem_mem hj)
        obtain ⟨a, b, h1, h2⟩ := (hc j hj).2.2.2.2 _ _ _ _ _ e
        exact ⟨a, b, by rw [h1, e1, e2], h2⟩
      have p0 := H.pos
      have all : dots S.toArray.size c = range (onCircle (pt2 c₀) R) := by
        cases w
        · rw [← back.2]
          refine dots_circle p0 R0 (fun j hj => by simpa using back.1.next j (by simpa using hj)) fun j hj => ?_
          obtain ⟨a, e, h1, h2⟩ := arcs (S.toArray.size - 1 - j) (by omega)
          exact ⟨e, a, by rw [h1]; rfl, by simpa using h2⟩
        · exact dots_circle p0 R0 H.next fun j hj => by simpa using arcs j hj
      refine ⟨⟨_, R, R0, ?_, all⟩, _, R, R0, ?_, back.2.trans all⟩
      · obtain ⟨a, e, h1, -⟩ := arcs 0 p0; exact ⟨a, e, h1⟩
      · obtain ⟨a, e, h1, -⟩ := arcs (S.toArray.size - 1 - 0) (by omega)
        refine ⟨e, a, ?_⟩
        change (c (S.toArray.size - 1 - 0)).back = _
        rw [h1]; rfl
    have no : ∀ q : Prop, s.point?.isSome → q := fun q w => by
      obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 w
      exact (np p hp).elim
    generalize Outline.twiceArea (S.toArray.flatMap (·.halves B)) = area at h
    have done : ∀ t : Outline.Traced, (t.whole = true → ∃ c₀, Outline.round? L = some c₀) →
        t.spans = (if area.hi < 0 then (S.toArray.reverse.map Span.back, area.neg) else (S.toArray, area)).1 →
        ∃ c, HeldCurve k t.spans c ∧ dots t.spans.size c = (⋃ P ∈ pieces s.start (s.legs ++ [.to s.start]), P) ∧
          (s.point?.isSome → t.spans.size = 1 ∧ ∃ p, c 0 = .line p p) ∧ (t.whole = true → Whole t.spans.size c) := fun t w e => by
      rw [e]
      split_ifs
      · exact ⟨_, back.1, by simpa using back.2.trans cov, no _, fun g => by
          obtain ⟨c₀, e⟩ := w g
          simpa using (whole c₀ e).2⟩
      · exact ⟨_, H, cov, no _, fun g => by
          obtain ⟨c₀, e⟩ := w g
          exact (whole c₀ e).1⟩
    split at h
    · rename_i c₀ e
      obtain ⟨-, h⟩ := guard_ok nofun h
      cases h; exact done _ (fun _ => ⟨c₀, e⟩) rfl
    · split at h
      · split at h
        · cases h; exact done _ (fun w => nomatch w) rfl
        · cases h
      · cases h

/-! ### Cuts -/

/-- The point of the closed curve of the pieces `c 0`, …, at the place `x`. -/
noncomputable def pointAt (c : ℕ → Piece) (x : ℚ) : ℝ × ℝ := (c x.floor.toNat).at_ ((x - (x.floor.toNat : ℕ) : ℚ) : ℝ)

theorem floor_nat (c : ℕ) : (c : ℚ).floor.toNat = c := by
  rw [show ((c : ℕ) : ℚ) = ((c : ℤ) : ℚ) by push_cast; rfl, Rat.floor_intCast, Int.toNat_natCast]

theorem pointAt_nat {c : ℕ → Piece} (j : ℕ) : pointAt c (j : ℕ) = (c j).at_ 0 := by
  have := floor_nat j
  simp [pointAt, this]

/-- An outline cut at places in turn holds the same closed curve, in pieces between these places. -/
theorem places_spec {k : ℤ} {t : Outline.Traced} {l : Array ℚ} {r : Array Span} {c : ℕ → Piece} (H : HeldCurve k t.spans c)
    (h : t.cut (.places l) = .ok r) : ∃ c', HeldCurve k r c' ∧ dots r.size c' = dots t.spans.size c := by
  have n0 := H.pos
  simp only [Outline.Traced.cut] at h
  obtain ⟨tu, g⟩ := unless_ok nofun h
  clear h
  generalize hn : t.spans.size = n at *
  simp only [Outline.inTurn, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq,
    Array.contains_iff_mem] at tu
  obtain ⟨c1, c2⟩ := tu
  have m0 : 0 < l.size := by
    obtain ⟨i, hi, -⟩ := Array.getElem_of_mem (c2 0 n0)
    omega
  have e := Except.ok.inj g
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
  -- The share at which the piece from a place ends.
  let till : ℕ → ℚ := fun j => if l[(j + 1) % l.size]!.floor == l[j]!.floor && l[j]! < l[(j + 1) % l.size]! then
    l[(j + 1) % l.size]! - (l[j]!.floor.toNat : ℕ) else 1
  have stop : ∀ j < l.size, pointAt c l[(j + 1) % l.size]! = (c l[j]!.floor.toNat).at_ (till j : ℝ) := fun j hj => by
    simp only [till]
    split_ifs with d
    · simp only [Bool.and_eq_true, beq_iff_eq] at d
      rw [pointAt, d.1]
    · obtain ⟨-, g | g⟩ := c1 j hj
      · exact absurd (by simpa using g) d
      · rw [g, pointAt_nat, Rat.cast_one, H.next _ (by rw [hn]; exact (on j hj).1), hn]
  have range_ : ∀ j < l.size, (l[j]! - (l[j]!.floor.toNat : ℕ) : ℚ) ≤ till j ∧ till j ≤ 1 := fun j hj => by
    obtain ⟨-, -, o3⟩ := on j hj
    simp only [till]
    split_ifs with d
    · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at d
      obtain ⟨-, -, q3⟩ := on ((j + 1) % l.size) (Nat.mod_lt _ m0)
      rw [d.1] at q3
      exact ⟨by linarith [d.2], q3.le⟩
    · exact ⟨o3.le, le_rfl⟩
  let c' : ℕ → Piece := fun j => (c l[j]!.floor.toNat).sub ((l[j]! - (l[j]!.floor.toNat : ℕ) : ℚ) : ℝ) (till j : ℝ)
  refine ⟨c', ⟨by omega, fun j hj => ?_, fun j hj => ?_⟩, ?_⟩
  · have hj : j < l.size := by omega
    have a := (H.side _ (hn ▸ (on j hj).1)).sub (l[j]! - (l[j]!.floor.toNat : ℕ)) (till j)
    rw [← e, getElem!_pos (Array.map _ (Array.range l.size)) j (by simpa using hj), Array.getElem_map, Array.getElem_range]
    exact a
  · have hj : j < l.size := by omega
    have := stop j hj
    rw [rs]
    simp only [c', Piece.at_sub, sub_self, zero_mul, one_mul, zero_add, sub_zero, add_zero]
    exact this.symm
  rw [rs]
  ext z
  simp only [dots, mem_ofPred_eq, c', Piece.at_sub]
  constructor
  · rintro ⟨j, hj, s, hs, rfl⟩
    obtain ⟨o1, o2, o3⟩ := on j hj
    obtain ⟨r1, r2⟩ := range_ j hj
    have r1 : ((l[j]! - (l[j]!.floor.toNat : ℕ) : ℚ) : ℝ) ≤ till j := by exact_mod_cast r1
    have r2 : (till j : ℝ) ≤ 1 := by exact_mod_cast r2
    have o2 : (0 : ℝ) ≤ ((l[j]! - (l[j]!.floor.toNat : ℕ) : ℚ) : ℝ) := by exact_mod_cast o2
    exact ⟨_, o1, _, ⟨by nlinarith [hs.1, hs.2], by nlinarith [hs.1, hs.2]⟩, rfl⟩
  · rintro ⟨i, hi, s, hs, rfl⟩
    -- The last place on the leg `i` no further along than the point.
    let J := (Finset.range l.size).filter fun j => l[j]!.floor.toNat = i ∧ ((l[j]! - (i : ℕ) : ℚ) : ℝ) ≤ s
    have ne : J.Nonempty := by
      obtain ⟨j, hj, e⟩ := Array.getElem_of_mem (c2 i hi)
      refine ⟨j, Finset.mem_filter.2 ⟨Finset.mem_range.2 hj, ?_, ?_⟩⟩
      · rw [getElem!_pos l j hj, e]; exact floor_nat i
      · rw [getElem!_pos l j hj, e, sub_self, Rat.cast_zero]; exact hs.1
    obtain ⟨j, mj, most⟩ := J.exists_max_image (fun j => l[j]!) ne
    obtain ⟨hj, fi, le⟩ := Finset.mem_filter.1 mj
    have hj := Finset.mem_range.1 hj
    have up : s ≤ (till j : ℝ) := by
      simp only [till]
      split_ifs with d
      · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at d
        by_contra g
        rw [fi] at g
        exact absurd (most _ (Finset.mem_filter.2
          ⟨Finset.mem_range.2 (Nat.mod_lt (j + 1) m0), by rw [d.1, fi], (not_le.1 g).le⟩)) (not_le.2 d.2)
      · simpa using hs.2
    refine ⟨j, hj, ?_⟩
    rw [fi]
    generalize ((l[j]! - (i : ℕ) : ℚ) : ℝ) = a at le
    generalize (till j : ℝ) = b at up
    rcases (le.trans up).eq_or_lt with g | g
    · exact ⟨0, by simp, by congr 1; linarith⟩
    · have p : 0 < b - a := sub_pos.2 g
      refine ⟨(s - a) / (b - a), ⟨div_nonneg (by linarith) p.le, (div_le_one p).2 (by linarith)⟩, ?_⟩
      congr 1; field_simp; ring

/-- A whole circle cut in directions that run once around holds the same circle, in arcs between these directions. -/
theorem ways_spec {k : ℤ} {t : Outline.Traced} {l : Array Fix} {r : Array Span} {c : ℕ → Piece} (H : HeldCurve k t.spans c)
    (w : t.whole = true → Whole t.spans.size c) (h : t.cut (.ways l) = .ok r) :
    ∃ c', HeldCurve k r c' ∧ dots r.size c' = dots t.spans.size c := by
  simp only [Outline.Traced.cut] at h
  obtain ⟨wh, h⟩ := unless_ok nofun h
  obtain ⟨C, R, R0, ⟨a, e, c0⟩, al⟩ := w wh
  unfold Outline.circleAt at h
  split at h
  swap
  · cases h
  rename_i c₀ r₀ _ _ s0
  obtain ⟨tu, h⟩ := unless_ok nofun h
  simp only [Bool.and_eq_true, Bool.not_eq_true', Array.all_eq_true, decide_eq_true_eq] at tu
  obtain ⟨ne, tu⟩ := tu
  have m0 : 0 < l.size := Nat.pos_of_ne_zero fun z => by simp [Array.eq_empty_of_size_eq_zero z] at ne
  obtain ⟨h1, h2⟩ := array_mapM_ok h
  have rs : r.size = l.size := by simpa using h1
  have hr := H.side 0 H.pos
  rw [getElem?_pos t.spans 0 H.pos] at s0
  rw [c0, getElem!_pos t.spans 0 H.pos, Option.some.inj s0] at hr
  -- Any number in the enclosure of a direction serves for it.
  let θ : ℕ → ℝ := fun i => if i < l.size then (l[i]!.lo : ℝ) / 2 ^ B else (l[0]!.lo : ℝ) / 2 ^ B + 2 * Real.pi
  have some_ : ∀ i < l.size, (l[i]!).Holds B ((l[i]!.lo : ℝ) / 2 ^ B) := fun i hi => by
    have := tu i hi
    rw [← getElem!_pos l i hi] at this
    exact Fix.holds_lo this
  have holds : ∀ i ≤ l.size, ((l.push (l[0]! + (Fix.pi B).times 2))[i]!).Holds B (θ i) := fun i hi => by
    simp only [θ]
    rw [getElem!_pos _ i (by rw [Array.size_push]; omega), Array.getElem_push]
    split_ifs with g
    · rw [← getElem!_pos l i g]; exact some_ i g
    · exact Fix.holds_add (some_ 0 m0) holds_turn
  have each : ∀ i < l.size,
      r[i]! = .arc c₀ r₀ (l.push (l[0]! + (Fix.pi B).times 2))[i]! (l.push (l[0]! + (Fix.pi B).times 2))[i + 1]! ∧
      θ i < θ (i + 1) := fun i hi => by
    have := h2 i (by simpa using hi)
    rw [getElem!_pos (Array.range l.size) i (by simpa using hi), Array.getElem_range] at this
    obtain ⟨g, this⟩ := guard_ok nofun this
    refine ⟨(Except.ok.inj this).symm, ?_⟩
    have := Fix.pos_of_holds (Fix.holds_sub (holds (i + 1) hi) (holds i hi.le)) (not_le.1 g)
    linarith
  have H' : HeldCurve k r fun i => .arc C R (θ i) (θ (i + 1)) := by
    refine ⟨by omega, fun i hi => ?_, fun i hi => ?_⟩
    · rw [(each i (by omega)).1]
      exact ⟨hr.1, hr.2.1, hr.2.2.1, holds i (by omega), holds (i + 1) (by omega)⟩
    · rw [rs] at hi ⊢
      simp only [at_arc, one_mul, zero_mul, add_zero, add_sub_cancel]
      rcases Nat.lt_or_ge (i + 1) l.size with g | g
      · rw [Nat.mod_eq_of_lt g]
      · have g : i + 1 = l.size := by omega
        rw [g, Nat.mod_self]
        simp only [θ, lt_irrefl, ite_false, m0, ite_true]
        have := onCircle_period C R ((l[0]!.lo : ℝ) / 2 ^ B) 1
        rwa [Int.cast_one, one_mul] at this
  exact ⟨_, H', (dots_circle H'.pos R0 H'.next fun i hi => ⟨_, _, rfl, (each i (by omega)).2⟩).trans al.symm⟩

theorem recut_spec {k : ℤ} {t : Outline.Traced} {cuts : Outline.Cuts} {r : Array Span} {c : ℕ → Piece} (H : HeldCurve k t.spans c)
    (w : t.whole = true → Whole t.spans.size c) (h : t.cut cuts = .ok r) :
    ∃ c', HeldCurve k r c' ∧ dots r.size c' = dots t.spans.size c := by
  cases cuts with
  | places l => exact places_spec H h
  | ways l => exact ways_spec H w h

/-! ### All outlines -/

/-- The entries of an array with one more before it, or after it, or both. -/
theorem ends_get {α : Type} [Inhabited α] (p q : Bool) (x y : α) (m : Array α) {s : Array α}
    (hs : s = (if p then #[x] else #[]) ++ m ++ (if q then #[y] else #[])) :
    (p → s[0]! = x) ∧ (∀ i < m.size, s[(if p then 1 else 0) + i]! = m[i]!) ∧ (q → s[(if p then 1 else 0) + m.size]! = y) := by
  subst hs
  have e : ∀ (l : Array α) (i : ℕ), l[i]! = l[i]?.getD default := fun l i => by
    rw [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?]
  simp only [e, Array.getElem?_append, Array.size_append]
  cases p <;> cases q <;> simp <;> intro i hi <;> simp [hi]

end Loft

namespace Spec

open Loft

/-- What is given of a loft of either kind of skin, which is free or upright at its ends. -/
structure Given (l : List Loft.Outline) (skin : Loft.Skin) (matching : Loft.Matching) (below above : Loft.End)
    (low high : Option ℚ)
    (t : Loft) : Prop where
  flat : ∀ s ∈ l, s.tilt = none
  fit : ∀ s ∈ l, s.start.1.Fit ∧ s.start.2.Fit ∧ ∀ g ∈ s.legs, legFit g
  low : below.rest? = some low
  high : above.rest? = some high
  made : Loft.through l (skin := skin) (matching := matching) (below := below) (above := above) = .ok t

variable {l : List Loft.Outline} {skin : Loft.Skin} {matching : Loft.Matching} {below above : Loft.End}
  {low high : Option ℚ} {t : Loft}

theorem Given.curves (h : Given l skin matching below above low high t) :
    ∃ c : ℕ → ℕ → Piece, ∀ i < l.length, HeldCurve t.scale t.spans[i]! (c i) ∧
      dots t.around (c i) = (⋃ Q ∈ pieces l[i]!.start (l[i]!.legs ++ [.to l[i]!.start]), Q) ∧
        (l[i]!.point?.isSome → ∃ p, ∀ j < t.around, c i j = .line p p) := by
  obtain ⟨m, -, -, traced, cuts, real, f⟩ := from_steps h.flat h.low h.high h.made
  have hs : t.spans.size = l.length := by rw [f.count]; simp
  obtain ⟨_, _, ho⟩ := f.orderly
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
  have all : ∀ i < l.length, ∃ c : ℕ → Piece, HeldCurve t.scale t.spans[i]! c ∧
      dots t.around c = (⋃ Q ∈ pieces l[i]!.start (l[i]!.legs ++ [.to l[i]!.start]), Q) ∧
        (l[i]!.point?.isSome → ∃ p, ∀ j < t.around, c j = .line p p) := by
    have trace : ∀ i < l.length, ∃ c, HeldCurve t.scale traced[i]!.spans c ∧ dots traced[i]!.spans.size c =
        (⋃ P ∈ pieces l[i]!.start (l[i]!.legs ++ [.to l[i]!.start]), P) ∧
          (l[i]!.point?.isSome → traced[i]!.spans.size = 1 ∧ ∃ p, c 0 = .line p p) ∧
            (traced[i]!.whole = true → Whole traced[i]!.spans.size c) := fun i hi => by
      obtain ⟨f1, f2, f3⟩ := h.fit l[i]! (by rw [getElem!_pos l i hi]; exact List.getElem_mem hi)
      have tr := f.traces i (by simpa using hi)
      rw [get] at tr
      exact traced_spec ⟨f1, f2⟩ f3 tr
    intro i hi
    obtain ⟨c, H, cov, pt, wh⟩ := trace i hi
    have ar : (t.spans[i]!).size = t.around := m.even i (by rw [hs]; exact hi)
    -- An end that is a point: all its pieces are that point.
    have tip : l[i]!.point?.isSome → t.spans[i]! = (real[0]!.map fun _ => traced[i]!.spans[0]!) →
        ∃ c : ℕ → Piece, HeldCurve t.scale t.spans[i]! c ∧
          dots t.around c = (⋃ Q ∈ pieces l[i]!.start (l[i]!.legs ++ [.to l[i]!.start]), Q) ∧
            (l[i]!.point?.isSome → ∃ p, ∀ j < t.around, c j = .line p p) := by
      intro p e
      obtain ⟨one, q, hq⟩ := pt p
      have h0 := H.side 0 H.pos
      have pos := m.around_pos
      refine ⟨fun _ => c 0, ⟨by rw [ar]; exact pos, fun j hj => ?_, fun j hj => by simp [hq, Piece.at_]⟩, ?_,
        fun _ => ⟨q, fun _ _ => hq⟩⟩
      · rw [e] at hj ⊢
        rw [getElem!_pos (Array.map _ _) j hj, Array.getElem_map]
        exact h0
      · rw [← cov, one]
        ext z
        constructor
        · rintro ⟨_, _, u, hu, e⟩; exact ⟨0, one_pos, u, hu, e⟩
        · rintro ⟨w, hw, u, hu, e⟩
          obtain rfl : w = 0 := by omega
          exact ⟨0, pos, u, hu, e⟩
    by_cases i0 : i < a
    · have t1 : t.tips.1 = true := by by_contra g; rw [← ha, ite_eq_right g] at i0; omega
      obtain rfl : i = 0 := by omega
      refine tip (by have := f.low; rwa [t1, get, eq_comm] at this) ?_
      exact ends.1 t1
    by_cases i1 : i < a + real.size
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 i0)
      have hj : j < real.size := by omega
      obtain ⟨P, H', cov'⟩ := recut_spec H wh (rc j hj)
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
  have all : ∀ i, ∃ c : ℕ → Piece, i < l.length → HeldCurve t.scale t.spans[i]! c ∧
      dots t.around c = (⋃ Q ∈ pieces l[i]!.start (l[i]!.legs ++ [.to l[i]!.start]), Q) ∧
        (l[i]!.point?.isSome → ∃ p, ∀ j < t.around, c j = .line p p) := fun i => by
    by_cases hi : i < l.length
    · obtain ⟨c, hc⟩ := all i hi; exact ⟨c, fun _ => hc⟩
    · exact ⟨fun _ => .line 0 0, fun h => absurd h hi⟩
  choose P hP using all
  exact ⟨P, hP⟩

/-- The enclosures of a loft hold the outlines as they are given. -/
theorem Given.keeps (h : Given l skin matching below above low high t) :
    t.spans.size = l.length ∧ ∃ c, t.Keeps c ∧ Loft.Traces t.around c l := by
  obtain ⟨c, hc⟩ := h.curves
  obtain ⟨m, -, -, traced, cuts, real, f⟩ := from_steps h.flat h.low h.high h.made
  have hs : t.spans.size = l.length := by rw [f.count]; simp
  have ar : ∀ i < l.length, (t.spans[i]!).size = t.around := fun i hi => m.even i (by rw [hs]; exact hi)
  have lo := f.low; have hh := f.high
  simp only [List.size_toArray] at lo hh
  have two := m.many
  refine ⟨hs, c, ⟨fun i hi j hj => ?_, fun i hi j hj => ?_, fun p => ?_, fun p => ?_⟩, fun i hi s e => ?_⟩
  · rw [hs] at hi
    exact (hc i hi).1.side j (by rw [ar i hi]; exact hj)
  · rw [hs] at hi
    have := (hc i hi).1.next j (by rw [ar i hi]; exact hj)
    rwa [ar i hi] at this
  · exact (hc 0 (by omega)).2.2 (by rw [lo] at p; simpa using p)
  · rw [hs]
    exact (hc (l.length - 1) (by omega)).2.2 (by rw [hh] at p; simpa using p)
  · have : l[i]! = s := by
      rw [getElem!_pos l i hi]
      rw [getElem?_pos l i hi] at e
      exact Option.some.inj e
    rw [← this]; exact (hc i hi).2.1

theorem loftFits_holds : loftFits := fun _ _ _ h => by
  have g : Given _ .straight _ .free .free none none _ := ⟨h.flat, h.fit, rfl, rfl, h.made⟩
  obtain ⟨-, s, -⟩ := from_steps h.flat rfl rfl h.made
  obtain ⟨-, c, k, tr⟩ := g.keeps
  exact ⟨by rw [(s rfl).2]; simp, c, k.fits (s rfl).1.1, tr⟩

/-- For outlines of lines and arcs as they are given there are closed curves that trace them, and the volume of the solid between
these lies between the kernel's two numbers. Which points of two outlines belong together is the kernel's choice
(`Spec.loftBetween`). An outline with another curve makes no loft. -/
theorem loftBetween_holds : loftBetween := loftBetween_of loftVolume_holds loftFits_holds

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

/-- A loft with a straight skin through untilted outlines of lines and arcs: closed curves trace the outlines as they are given,
and the volume of the solid between them is finite and no further from the number that is written than what is written after
the ±. -/
theorem volume_shown {l : List Outline} {matching : Matching} {t : Loft}
    (h : Spec.Straight l matching t) :
    ∃ c, t.Fits c ∧ Traces t.around c l ∧ MeasureTheory.volume (t.straightBody c) ≠ ⊤ ∧
      |MeasureTheory.volume.real (t.straightBody c) - (t.bounds.shown.1 * Tight.Answer.place t.bounds.shown.2.2 : ℚ)| ≤
        (t.bounds.shown.2.1 * Tight.Answer.place t.bounds.shown.2.2 : ℚ) :=
  let ⟨_, c, h1, h2, h3⟩ := Spec.loftBetween_holds l matching t h
  ⟨c, h1, h2, h3.1, h3.shown⟩

end Loft

end LeanKernel
