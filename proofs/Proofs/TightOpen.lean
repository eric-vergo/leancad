import LeanKernel.TightOpen
import Proofs.TightSearch
import Mathlib.Analysis.Convex.Measure

/-!
# Surfaces as recipes over signs are right

The kernel writes a surface whose side follows from the signs of several polynomials as a recipe over the sets where each of them is
not positive. This file proves that the recipe has the surface's side at almost every point. Where some of the values are zero, the
side of the surface is that for some choice of signs in place of the zeros, and the recipe is read with this choice. Only on the
cylinder over a bead's ellipse there may be none, and it has no volume.

## Main statements

* `LeanKernel.Tight.Kind.eval_tree`: the recipe for a kind of surface has the side that follows from the signs.
* `LeanKernel.Tight.parts_reach`: a surface's side is that for some choice of signs in place of zeros.
* `LeanKernel.Tight.opened_carries`: the recipe over the signs has the volume of the recipe over the surfaces.

## Tags

implicit surface, sign, decision tree
-/

open MeasureTheory Topology

namespace LeanKernel
namespace Tight

local instance : MeasurableSpace SignType := ⊤
local instance : MeasurableSingletonClass SignType := ⟨fun _ => trivial⟩

/-! ### Signs that are all known -/

/-- The side, where it is known. -/
def Known.side : Known → Option Bool
  | .decided x => some x
  | _ => none

theorem Known.side_eq {k : Known} {x : Bool} : k.side = some x ↔ k = .decided x := by cases k <;> simp [Known.side]

/-- The side that follows from the signs, where `f i` says that the value with the number `i` is below zero, and it is above otherwise. -/
def Kind.told (k : Kind) (f : ℕ → Bool) : Option Bool := (k.known f fun i => !f i).side

/-- What is known of a surface depends on the values that tell its side alone. -/
theorem Kind.known_congr {k : Kind} {neg pos neg' pos' : ℕ → Bool} (h : ∀ i < k.count, neg i = neg' i ∧ pos i = pos' i) :
    k.known neg pos = k.known neg' pos' := by
  have a := fun i l => (h i l).1
  have b := fun i l => (h i l).2
  clear h
  cases k <;> (try (rename_i q; cases q)) <;> simp (disch := decide) only [Kind.known, Kind.known.ruled, a, b]

/-- More signs do not change what the rules for `p ρ + q` say. -/
theorem ruled_mono {neg pos neg' pos' : ℕ → Bool} (hn : ∀ i, neg i = true → neg' i = true) (hp : ∀ i, pos i = true → pos' i = true)
    (no : ∀ i, neg' i = true → pos' i = false) {p q v : ℕ} {x : Bool} (h : Kind.known.ruled neg pos p q v = .decided x) :
    Kind.known.ruled neg' pos' p q v = .decided x := by
  simp only [Kind.known.ruled] at h ⊢
  grind

/-- A side that follows from some signs follows from more of them. -/
theorem Kind.known_mono {k : Kind} {neg pos neg' pos' : ℕ → Bool} (hn : ∀ i, neg i = true → neg' i = true)
    (hp : ∀ i, pos i = true → pos' i = true) (no : ∀ i, neg' i = true → pos' i = false) {x : Bool}
    (h : k.known neg pos = .decided x) : k.known neg' pos' = .decided x := by
  cases k <;> simp only [Kind.known] at h ⊢
  case spun => exact ruled_mono hn hp no h
  case lathe =>
    have r := fun {p q v x} => ruled_mono hn hp no (p := p) (q := q) (v := v) (x := x)
    generalize e : Kind.known.ruled neg pos 4 5 3 = a at h
    generalize e' : Kind.known.ruled neg pos 1 2 0 = b at h
    rcases a with (_ | _) | _ | _ <;> rcases b with (_ | _) | _ | _ <;> simp_all <;>
      rcases Kind.known.ruled neg' pos' 4 5 3 with (_ | _) | _ | _ <;> rfl
  all_goals grind

/-- The entry with the number `i`. -/
def pick (l : List Bool) (i : ℕ) : Bool := l[i]?.getD false

/-- The ways to choose signs in place of the zeros, where `true` stands for a value below zero. -/
def fills : List SignType → List (List Bool)
  | [] => [[]]
  | s :: l => (if s = 0 then [true, false] else [decide (s = -1)]).flatMap fun x => (fills l).map (x :: ·)

/-- What is known where the values have the signs `l`. -/
def Kind.seen (k : Kind) (l : List SignType) : Known := k.known (fun i => l[i]? = some (-1)) fun i => l[i]? = some 1

theorem of_mem_fills : ∀ {l : List SignType} {g : List Bool}, g ∈ fills l → ∀ i s, l[i]? = some s → (s = -1 → pick g i = true) ∧ (s = 1 → pick g i = false)
  | [], _, _, i, s, e => by simp at e
  | s :: l, g, h, i, s', e => by
    obtain ⟨x, hx, h⟩ := List.mem_flatMap.1 h
    obtain ⟨g, h', rfl⟩ := List.mem_map.1 h
    cases i with
    | zero =>
      obtain rfl : s = s' := by simpa using e
      cases s <;> simp_all [pick]
    | succ i =>
      have := of_mem_fills h' i s' (by simpa using e)
      simpa [pick] using this

/-- Whatever side the known signs allow is that for some choice of the rest. -/
def Kind.free (k : Kind) (l : List SignType) : Bool :=
  [true, false].all fun x => (k.seen l).side.any (· != x) || (fills l).any fun g => k.told (pick g) == some x

/-- `may s x` holds where `x` can stand for the sign `s`, with `true` for a value below zero. Either can stand for zero. -/
def may (s : SignType) (x : Bool) : Prop := (s = -1 → x = true) ∧ (s = 1 → x = false)

instance (s : SignType) (x : Bool) : Decidable (may s x) := inferInstanceAs (Decidable (_ ∧ _))

theorem cons_fills {s : SignType} {x : Bool} {l : List SignType} {g : List Bool} (h : may s x) (k : g ∈ fills l) : x :: g ∈ fills (s :: l) := by
  refine List.mem_flatMap.2 ⟨x, ?_, List.mem_map_of_mem k⟩
  cases s <;> simp_all [may]

/-- The rules for `p ρ + q` say all that the signs tell. -/
theorem spun_reach : ∀ (v p q : SignType) (x : Bool), (Kind.spun.seen [v, p, q]).side = some (!x) ∨
    ∃ a b c : Bool, may v a ∧ may p b ∧ may q c ∧ Kind.spun.told (pick [a, b, c]) = some x := by
  decide +kernel

/-- The side of a turned cubic, from what the rules for `p ρ + q` say of its two sums. -/
def lathed : Option Bool → Option Bool → Option Bool
  | some true, _ | _, some false => some false
  | some false, x => x
  | _, _ => none

/-- A turned cubic takes the rules for `p ρ + q` twice, and each says all that its own signs tell. -/
theorem lathe_free (a b c d e f : SignType) : Kind.lathe.free [a, b, c, d, e, f] = true := by
  have seen : (Kind.lathe.seen [a, b, c, d, e, f]).side = lathed (Kind.spun.seen [d, e, f]).side (Kind.spun.seen [a, b, c]).side := by
    simp only [Kind.seen, Kind.known, Kind.known.ruled, List.getElem?_cons_zero, List.getElem?_cons_succ]
    split_ifs <;> rfl
  have told : ∀ a b c d e f : Bool,
      Kind.lathe.told (pick [a, b, c, d, e, f]) = lathed (Kind.spun.told (pick [d, e, f])) (Kind.spun.told (pick [a, b, c])) := by
    decide +kernel
  have some_ : ∀ s : SignType, ∃ x, may s x := by decide
  refine List.all_eq_true.2 fun x _ => Bool.or_eq_true_iff.2 ?_
  have reach : ∀ {a' b' c' d' e' f' : Bool}, may a a' → may b b' → may c c' → may d d' → may e e' → may f f' →
      Kind.lathe.told (pick [a', b', c', d', e', f']) = some x →
      ((fills [a, b, c, d, e, f]).any fun g => Kind.lathe.told (pick g) == some x) = true := fun ha hb hc hd he hf h =>
    List.any_eq_true.2 ⟨_, cons_fills ha (cons_fills hb (cons_fills hc (cons_fills hd (cons_fills he (cons_fills hf (List.mem_singleton.2 rfl)))))),
      beq_iff_eq.2 h⟩
  have right : ∀ u, lathed u (some false) = some false := by decide
  rw [seen]
  cases x with
  | false =>
    rcases spun_reach d e f true with u | ⟨d', e', f', hd, he, hf, u⟩
    · rcases spun_reach a b c false with w | ⟨a', b', c', ha, hb, hc, w⟩
      · left; rw [u, w]; rfl
      · obtain ⟨d', hd⟩ := some_ d; obtain ⟨e', he⟩ := some_ e; obtain ⟨f', hf⟩ := some_ f
        exact .inr (reach ha hb hc hd he hf (by rw [told, w, right]))
    · obtain ⟨a', ha⟩ := some_ a; obtain ⟨b', hb⟩ := some_ b; obtain ⟨c', hc⟩ := some_ c
      exact .inr (reach ha hb hc hd he hf (by rw [told, u]; rfl))
  | true =>
    rcases spun_reach d e f false with u | ⟨d', e', f', hd, he, hf, u⟩
    · left; rw [u]; rfl
    · rcases spun_reach a b c true with w | ⟨a', b', c', ha, hb, hc, w⟩
      · left; rw [w, Bool.not_true, right]; rfl
      · exact .inr (reach ha hb hc hd he hf (by rw [told, u, w]; rfl))

/-- For a kind whose rules say all that the signs tell. -/
theorem free_all : ∀ {k : Kind} {l : List SignType}, l.length = k.count → k ≠ .eave → k ≠ .plate → (∀ o, k ≠ .bead o) → k.free l = true
  | .plain, [a], _, _, _, _ => by clear * - a; revert a; decide +kernel
  | .cone, [a, b], _, _, _, _ => by clear * - a b; revert a b; decide +kernel
  | .torus, [a, b], _, _, _, _ => by clear * - a b; revert a b; decide +kernel
  | .lemon, [a, b], _, _, _, _ => by clear * - a b; revert a b; decide +kernel
  | .wall, [a, b], _, _, _, _ => by clear * - a b; revert a b; decide +kernel
  | .spun, [a, b, c], _, _, _, _ => by clear * - a b c; revert a b c; decide +kernel
  | .lathe, [a, b, c, d, e, f], _, _, _, _ => lathe_free a b c d e f
  | .husk i, [a, b, c, d], _, _, _, _ => by clear * - i a b c d; revert i a b c d; decide +kernel
  | .eave, _, _, h, _, _ => absurd rfl h
  | .plate, _, _, _, h, _ => absurd rfl h
  | .bead o, _, _, _, _, h => absurd rfl (h o)

theorem eave_reach : ∀ a b c d z e : SignType, ((fills [a, b, c, d, e]).any fun g =>
    Kind.eave.told (pick g) == some (decide (Surf.eaveSide a b c d z e ≤ 0))) = true := by decide +kernel

theorem plate_reach : ∀ a b c d z e : SignType, ((fills [a, b, c, d, e]).any fun g =>
    Kind.plate.told (pick g) == some (decide (Surf.plateSide a b c d z e ≤ 0))) = true := by decide +kernel

/-- Signs can be chosen in place of zeros so that the point is on the near side of the husk just where its side is `-1`. -/
theorem husk_reach : ∀ v c2 c1 c0 : SignType, ∃ x y z : Bool, may v x ∧ may c2 y ∧ may c1 z ∧
    (x || (y && z)) = decide (Surf.huskSide false v 1 c2 c1 c0 = -1) := by decide +kernel

/-- The other signs of a bead can be chosen so as well, where the side `f` of the husk is known. -/
theorem bead_side : ∀ (o : Bool) (b f n x m t : SignType), b ≠ 0 → ∃ b' n' x' m' : Bool, may b b' ∧ may n n' ∧ may x x' ∧ may m m' ∧
    (if m' || (if o then b' else !b') then false else !decide (f = -1) || n' || (!x' && !n')) = decide (Surf.beadSide o b f n x m t ≤ 0) := by
  decide +kernel

theorem bead_reach (o : Bool) (a b c d z e f g t : SignType) (h : b ≠ 0) : ((fills [a, b, c, d, e, f, g]).any fun h =>
    (Kind.bead o).told (pick h) == some (decide (Surf.beadSide o b (Surf.huskSide false a 1 c d z) e f g t ≤ 0))) = true := by
  obtain ⟨a', c', d', ha, hc, hd, near⟩ := husk_reach a c d z
  obtain ⟨b', e', f', g', hb, he, hf, hg, side⟩ := bead_side o b (Surf.huskSide false a 1 c d z) e f g t h
  refine List.any_eq_true.2 ⟨_, cons_fills ha (cons_fills hb (cons_fills hc (cons_fills hd (cons_fills he (cons_fills hf (cons_fills hg
    (List.mem_singleton.2 rfl))))))), ?_⟩
  rw [← side, ← near]
  clear * -
  revert o a' b' c' d' e' f' g'
  decide +kernel

/-! ### The recipe for a kind of surface -/

theorem eval_fork (i : ℕ) (a b : Tree) (f : ℕ → Bool) : (Tree.fork i a b).eval f = if f i then a.eval f else b.eval f := by
  unfold Tree.fork
  split_ifs with h k k
  · rfl
  · rw [h]
  · simp [Tree.eval_both, Tree.eval_either, Tree.eval_but, Tree.eval, k]
  · simp [Tree.eval_both, Tree.eval_either, Tree.eval_but, Tree.eval, k]

/-- What is known from some signs is what follows from all of them. -/
theorem Kind.told_of_known {k : Kind} {neg pos f : ℕ → Bool} (hn : ∀ i, neg i = true → f i = true) (hp : ∀ i, pos i = true → f i = false)
    {x : Bool} (h : k.known neg pos = .decided x) : k.told f = some x :=
  Known.side_eq.2 (Kind.known_mono hn (fun i l => by rw [hp i l]; rfl) (fun i l => by rw [l]; rfl) h)

/-- The recipe for a kind of surface has the side that follows from the signs. -/
theorem Kind.eval_tree {k : Kind} {at_ : ℕ} {f : ℕ → Bool} {x : Bool} (h : k.told (fun i => f (at_ + i)) = some x) :
    ∀ {l : List ℕ} {neg pos : ℕ → Bool}, (∀ i, neg i = true → f (at_ + i) = true) → (∀ i, pos i = true → f (at_ + i) = false) →
      (∀ i < k.count, i ∈ l ∨ neg i = true ∨ pos i = true) → (k.tree at_ l neg pos).eval f = x
  | [], neg, pos, hn, hp, all => by
    have e : k.known neg pos = .decided x := by
      rw [← Known.side_eq, ← h, Kind.told]
      congr 1
      refine Kind.known_congr fun i b => ?_
      have := hn i; have := hp i
      rcases (all i b).resolve_left (by simp) with c | c
      · have : pos i = false := by cases e : pos i <;> simp_all
        simp_all
      · have : neg i = false := by cases e : neg i <;> simp_all
        simp_all
    unfold Kind.tree; rw [e]; rfl
  | i :: l, neg, pos, hn, hp, all => by
    unfold Kind.tree
    split
    · rename_i y e
      have := Kind.told_of_known (f := fun i => f (at_ + i)) hn hp e
      rw [h] at this
      exact (Option.some.inj this).symm
    · rw [eval_fork]
      split_ifs with c
      · refine Kind.eval_tree h (fun j m => ?_) hp fun j b => ?_
        · rcases Bool.or_eq_true_iff.1 m with m | m
          · rw [beq_iff_eq.1 m]; exact c
          · exact hn j m
        · rcases all j b with m | m | m
          · rcases List.mem_cons.1 m with rfl | m
            · simp
            · exact .inl m
          · simp [m]
          · simp [m]
      · refine Kind.eval_tree h hn (fun j m => ?_) fun j b => ?_
        · rcases Bool.or_eq_true_iff.1 m with m | m
          · rw [beq_iff_eq.1 m]; simpa using c
          · exact hp j m
        · rcases all j b with m | m | m
          · rcases List.mem_cons.1 m with rfl | m
            · simp
            · exact .inl m
          · simp [m]
          · simp [m]

theorem Kind.mem_order (k : Kind) {i : ℕ} (h : i < k.count) : i ∈ k.order := by
  unfold Kind.order
  rcases i with _ | i
  · simp
  · simp only [List.mem_append, List.mem_map, List.mem_range]; exact .inl ⟨i, by omega, rfl⟩

/-! ### Zeros -/

/-- The signs of the values that tell a side. -/
noncomputable def Kind.signs (k : Kind) (r : ℕ → ℝ) : List SignType := (List.range k.count).map fun i => SignType.sign (r i)

/-- The side `x` is that for some choice of signs in place of zeros. -/
def Kind.Reaches (k : Kind) (l : List SignType) (x : Bool) : Prop := ∃ g ∈ fills l, k.told (pick g) = some x

theorem Kind.reaches_of_any {k : Kind} {l : List SignType} {x : Bool} (h : ((fills l).any fun g => k.told (pick g) == some x) = true) :
    k.Reaches l x := by
  obtain ⟨g, m, e⟩ := List.any_eq_true.1 h
  exact ⟨g, m, by simpa using e⟩

theorem Kind.signs_get {k : Kind} {r : ℕ → ℝ} {i : ℕ} (h : i < k.count) : (k.signs r)[i]? = some (SignType.sign (r i)) := by simp [Kind.signs, h]

/-- For a kind whose rules say all that the signs tell, what the values tell is reached. -/
theorem Tells.reaches {k : Kind} {r : ℕ → ℝ} {inside : Prop} [Decidable inside] (h : Tells k r inside) (h1 : k ≠ .eave) (h2 : k ≠ .plate)
    (h3 : ∀ o, k ≠ .bead o) : k.Reaches (k.signs r) (decide inside) := by
  have f := free_all (l := k.signs r) (by simp [Kind.signs]) h1 h2 h3
  have f := List.all_eq_true.1 f (decide inside) (by cases decide inside <;> simp)
  rcases Bool.or_eq_true_iff.1 f with f | f
  · exfalso
    cases e : (k.seen (k.signs r)).side with
    | none => simp [e] at f
    | some y =>
      have m := h (fun i => decide ((k.signs r)[i]? = some (-1))) (fun i => decide ((k.signs r)[i]? = some 1))
        (fun i l => by
          have l := of_decide_eq_true l
          have b : i < k.count := by simpa [Kind.signs] using (List.getElem?_eq_some_iff.1 l).1
          rw [Kind.signs_get b] at l; exact sign_eq_neg_one_iff.1 (Option.some.inj l))
        fun i l => by
          have l := of_decide_eq_true l
          have b : i < k.count := by simpa [Kind.signs] using (List.getElem?_eq_some_iff.1 l).1
          rw [Kind.signs_get b] at l; exact sign_eq_one_iff.1 (Option.some.inj l)
      have e' := Known.side_eq.1 e
      unfold Kind.seen at e'
      rw [e'] at m
      have m : inside ↔ y = true := m
      rw [e] at f
      cases y <;> simp_all
  · exact Kind.reaches_of_any f

/-- A surface's side is that for some choice of signs in place of zeros. A bead's is where the point is not on the cylinder over its
ellipse. -/
theorem parts_reach {s : Surf} (hs : s.Fit) (p : V3 ℝ) (o : (∃ o, (Surf.parts s p).1 = .bead o) → values s p 1 ≠ 0) :
    (Surf.parts s p).1.Reaches ((Surf.parts s p).1.signs (values s p)) (decide (s.sideAt p ≤ 0)) := by
  cases s with
  | eave c u w a =>
    obtain ⟨c0, e⟩ : ∃ c0 : SignType, (Surf.eave c u w a).sideAt p = (let r := values (.eave c u w a) p
      Surf.eaveSide (SignType.sign (r 0)) (SignType.sign (r 1)) (SignType.sign (r 2)) (SignType.sign (r 3)) c0 (SignType.sign (r 4))) := ⟨_, rfl⟩
    rw [e]
    exact Kind.reaches_of_any (eave_reach _ _ _ _ c0 _)
  | plate c u w a =>
    obtain ⟨c0, e⟩ : ∃ c0 : SignType, (Surf.plate c u w a).sideAt p = (let r := values (.plate c u w a) p
      Surf.plateSide (SignType.sign (r 0)) (SignType.sign (r 1)) (SignType.sign (r 2)) (SignType.sign (r 3)) c0 (SignType.sign (r 4))) := ⟨_, rfl⟩
    rw [e]
    exact Kind.reaches_of_any (plate_reach _ _ _ _ c0 _)
  | bead c u w g outer =>
    obtain ⟨c0, t, e⟩ : ∃ c0 t : SignType, (Surf.bead c u w g outer).sideAt p = (let r := values (.bead c u w g outer) p
      Surf.beadSide outer (SignType.sign (r 1)) (Surf.huskSide false (SignType.sign (r 0)) 1 (SignType.sign (r 2)) (SignType.sign (r 3)) c0)
        (SignType.sign (r 4)) (SignType.sign (r 5)) (SignType.sign (r 6)) t) := ⟨_, _, rfl⟩
    rw [e]
    exact Kind.reaches_of_any (bead_reach outer _ _ _ _ c0 _ _ _ t (sign_ne_zero.2 (o ⟨outer, rfl⟩)))
  | torus c a R r =>
    refine (parts_tell hs p).reaches ?_ ?_ (fun o => ?_) <;> (change (if R.sign > 0 then Kind.torus else Kind.lemon) ≠ _; split_ifs <;> simp)
  | _ => exact (parts_tell hs p).reaches (by simp [Surf.parts]) (by simp [Surf.parts]) (by simp [Surf.parts])

/-! ### The values as functions of the point -/

theorem values_continuous (s : Surf) (j : ℕ) : Continuous fun p : R3 => values s (V3.at_ p) j := by
  have more : ∀ {l : R3 → List ℝ}, (∀ p, (l p).length ≤ j) → Continuous fun p => ((l p)[j]?).getD 0 := fun {l} h => by
    simp only [List.getElem?_eq_none (h _), Option.getD_none]; exact continuous_const
  unfold values
  cases s with
  | husk c x y z long r =>
    obtain ⟨k0, k1, k2, k3, -⟩ := Solid.husked_continuous c x y z long r
    rcases j with _ | _ | _ | _ | j
    exacts [k0, k1, k2, k3, more fun _ => by simp [Surf.parts]]
  | eave c x y a =>
    obtain ⟨k0, k1, k2, k3, -, k4⟩ := Solid.eaved_continuous c x y a
    rcases j with _ | _ | _ | _ | _ | j
    exacts [k0, k1, k2, k3, k4, more fun _ => by simp [Surf.parts]]
  | plate c x y r =>
    obtain ⟨k0, k1, k2, k3, -, k4⟩ := Solid.plated_continuous c x y r
    rcases j with _ | _ | _ | _ | _ | j
    exacts [k0, k1, k2, k3, k4, more fun _ => by simp [Surf.parts]]
  | bead c x y a =>
    obtain ⟨⟨k0, k1, k2, k3, -⟩, k4, k5, k6, -⟩ := Solid.beaded_continuous c x y a
    rcases j with _ | _ | _ | _ | _ | _ | _ | j
    exacts [k0, k1, k2, k3, k4, k5, k6, more fun _ => by simp [Surf.parts]]
  | spun c a q =>
    have k := Solid.turning_continuous c a q
    rcases j with _ | _ | _ | j
    exacts [(k.2.1.mul k.2.1).sub ((k.1.mul k.1).mul k.2.2), k.1, k.2.1, more fun _ => by simp [Surf.parts]]
  | lathe c a o g w b =>
    have k := Solid.lathed_continuous c a o g w b
    rcases j with _ | _ | _ | _ | _ | _ | j
    exacts [(k.2.1.mul k.2.1).sub ((k.1.mul k.1).mul k.2.2.1), k.1, k.2.1,
      (k.2.2.2.2.mul k.2.2.2.2).sub ((k.2.2.2.1.mul k.2.2.2.1).mul k.2.2.1), k.2.2.2.1, k.2.2.2.2, more fun _ => by simp [Surf.parts]]
  | cone c a k2 =>
    rcases j with _ | _ | j
    · change Continuous fun p : R3 => (Surf.cone c a k2).poly (V3.at_ p)
      simp only [Surf.poly, V3.dot, V3.of, V3.at_, Solid.sub_parts]; fun_prop
    · change Continuous fun p : R3 => (V3.of a).dot (V3.at_ p - V3.of c)
      simp only [V3.dot, V3.of, V3.at_, Solid.sub_parts]; fun_prop
    · exact more fun _ => by simp [Surf.parts]
  | torus c a R r =>
    rcases j with _ | _ | j
    · change Continuous fun p : R3 => (Surf.torus c a R r).poly (V3.at_ p)
      simp only [Surf.poly, V3.dot, V3.of, V3.at_, Solid.sub_parts]; fun_prop
    · change Continuous fun p : R3 => Surf.twice c R r (V3.at_ p)
      simp only [Surf.twice, V3.dot, V3.of, V3.at_, Solid.sub_parts]; fun_prop
    · exact more fun _ => by simp [Surf.parts]
  | wall c x y b =>
    rcases j with _ | _ | j
    · change Continuous fun p : R3 => (Surf.wall c x y b).poly (V3.at_ p)
      simp only [wall_poly, Surf.flat, V3.dot, V3.of, V3.at_, Solid.sub_parts]; fun_prop
    · change Continuous fun p : R3 => (Surf.flat x y (V3.at_ p - V3.of c) : ℝ × ℝ).1
      simp only [Surf.flat, V3.dot, V3.of, V3.at_, Solid.sub_parts]; fun_prop
    · exact more fun _ => by simp [Surf.parts]
  | _ =>
    rcases j with _ | j
    · simp only [Surf.parts, List.getElem?_cons_zero, Option.getD_some, Surf.poly, Surf.shares, V3.dot, V3.of, V3.at_, Solid.sub_parts]
      fun_prop
    · exact more fun _ => by simp [Surf.parts]

/-- The cylinder over an ellipse has no volume: it bounds a convex set. -/
theorem ellipse_null (f g : R3 →ₗ[ℝ] ℝ) (c : R3) : volume {p : R3 | f (p - c) * f (p - c) + g (p - c) * g (p - c) = 1} = 0 := by
  have cv : Convex ℝ {p : R3 | f (p - c) * f (p - c) + g (p - c) * g (p - c) ≤ 1} := by
    intro p hp q hq a b ha hb hab
    simp only [Set.mem_ofPred_eq] at hp hq ⊢
    have e : a • p + b • q - c = a • (p - c) + b • (q - c) := by
      have : c = (a + b) • c := by rw [hab, one_smul]
      nth_rw 1 [this]; module
    rw [e, map_add, map_add, map_smul, map_smul, map_smul, map_smul]
    simp only [smul_eq_mul]
    obtain rfl : b = 1 - a := by linarith
    nlinarith [sq_nonneg (f (p - c) - f (q - c)), sq_nonneg (g (p - c) - g (q - c)), mul_nonneg ha hb]
  refine measure_mono_null (fun p hp => ?_) (cv.addHaar_frontier volume)
  refine ⟨subset_closure hp.le, fun h => ?_⟩
  -- Further out from the axis the sum is larger.
  have go : Filter.Tendsto (fun x : ℝ => c + x • (p - c)) (𝓝 1) (𝓝 p) := by
    have : Continuous fun x : ℝ => c + x • (p - c) := by fun_prop
    simpa using this.tendsto 1
  obtain ⟨ε, ε0, k⟩ := Metric.eventually_nhds_iff.1 (go (mem_interior_iff_mem_nhds.1 h))
  have := k (y := 1 + ε / 2) (by rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos ε0)]; exact half_lt_self ε0)
  simp only [Set.mem_ofPred_eq, add_sub_cancel_left, map_smul, smul_eq_mul] at this
  have hp : f (p - c) * f (p - c) + g (p - c) * g (p - c) = 1 := hp
  nlinarith [mul_pos ε0 ε0]

/-- The points that are just as far out as a bead's ellipse have no volume. -/
theorem bead_null {s : Surf} (p : V3 ℝ) (h : ∃ o, (Surf.parts s p).1 = .bead o) : volume {t : R3 | values s (V3.at_ t) 1 = 0} = 0 := by
  obtain ⟨o, h⟩ := h
  cases s with
  | bead c u w a outer =>
    let f : P3 → R3 →ₗ[ℝ] ℝ := fun v => (Arith.of (1 / v.dot v) : ℝ) • (v.x.val • LinearMap.proj 0 + v.y.val • LinearMap.proj 1 + v.z.val • LinearMap.proj 2)
    have e : {t : R3 | values (.bead c u w a outer) (V3.at_ t) 1 = 0} =
        {t : R3 | f u (t - ![c.x.val, c.y.val, c.z.val]) * f u (t - ![c.x.val, c.y.val, c.z.val]) +
          f w (t - ![c.x.val, c.y.val, c.z.val]) * f w (t - ![c.x.val, c.y.val, c.z.val]) = 1} := by
      ext t
      have k : ∀ v : P3, f v (t - ![c.x.val, c.y.val, c.z.val]) = Arith.of (1 / v.dot v) * (V3.of v).dot (V3.at_ t - V3.of c) := fun v => by
        simp only [f, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.proj_apply, smul_eq_mul]; rfl
      have one : (Arith.of 1 : ℝ) = 1 := (Surd.val_ofRat 1).trans (by norm_num)
      change ((Arith.of (1 / u.dot u) : ℝ) * (V3.of u).dot (V3.at_ t - V3.of c)) * _ + _ - (Arith.of 1 : ℝ) = 0 ↔ _
      rw [Set.mem_ofPred_eq, k, k, one, sub_eq_zero]
    rw [e]; exact ellipse_null _ _ _
  | torus c a R r => simp only [Surf.parts] at h; split_ifs at h
  | _ => simp [Surf.parts] at h

/-! ### Recipes -/

/-- The recipe over the signs has the side of the one over the surfaces. -/
theorem eval_opened {kind : ℕ → Kind} {f g : ℕ → Bool} (h : ∀ i, (kind i).told (fun j => g (8 * i + j)) = some (f i)) :
    ∀ t : Tree, (t.opened kind).eval g = t.eval f
  | .all _ => rfl
  | .lit i flip => by
    have e := Kind.eval_tree (h i) (l := (kind i).order) (neg := fun _ => false) (pos := fun _ => false) (by simp) (by simp)
      fun j b => .inl ((kind i).mem_order b)
    unfold Tree.opened
    cases flip
    · simpa [Tree.eval] using e
    · simp [Tree.eval_but, Tree.eval, e]
  | .both a b => by simp only [Tree.opened, Tree.eval_both, Tree.eval, eval_opened h a, eval_opened h b]
  | .either a b => by simp only [Tree.opened, Tree.eval_either, Tree.eval, eval_opened h a, eval_opened h b]
  | .but a b => by simp only [Tree.opened, Tree.eval_but, Tree.eval, eval_opened h a, eval_opened h b]

theorem Kind.count_lt (k : Kind) : k.count < 8 := by cases k <;> simp [Kind.count]

/-- A choice of signs in place of zeros for which the side is `x`, if there is one. -/
noncomputable def chosen (k : Kind) (l : List SignType) (x : Bool) : List Bool := open Classical in if h : k.Reaches l x then h.choose else []

/-- The side of the value with the number `j`: its sign, and for a zero the choice for which the surface has the side `x`. -/
noncomputable def sided (k : Kind) (v : ℕ → ℝ) (x : Bool) (j : ℕ) : Bool :=
  if v j = 0 then pick (chosen k (k.signs v) x) j else decide (v j < 0)

theorem sided_told {k : Kind} {v : ℕ → ℝ} {x : Bool} (h : k.Reaches (k.signs v) x) : k.told (sided k v x) = some x := by
  have c : chosen k (k.signs v) x = h.choose := by unfold chosen; rw [dite_eq_left h]
  obtain ⟨m, e⟩ := h.choose_spec
  rw [← c] at m e
  rw [← e]
  unfold Kind.told
  congr 1
  refine Kind.known_congr fun i b => ?_
  have := of_mem_fills m i _ (Kind.signs_get b)
  have s : sided k v x i = pick (chosen k (k.signs v) x) i := by
    unfold sided
    split_ifs with z
    · rfl
    · rcases lt_or_gt_of_ne z with l | l
      · rw [this.1 (sign_neg l)]; simpa using l
      · rw [this.2 (sign_pos l)]; simpa using l.le
  simp [s]

theorem sided_measurable {k : Kind} {v : R3 → ℕ → ℝ} (hv : ∀ j, Measurable fun t => v t j) {x : R3 → Bool} (hx : Measurable x) (j : ℕ) :
    Measurable fun t => sided k (v t) (x t) j := by
  have sg : Measurable (SignType.sign : ℝ → SignType) := by
    refine measurable_to_countable' fun x => ?_
    cases x
    · convert measurableSet_singleton (0 : ℝ) using 1; ext x; simp [sign_eq_zero_iff]
    · convert measurableSet_Iio (a := (0 : ℝ)) using 1; ext x; exact sign_eq_neg_one_iff
    · convert measurableSet_Ioi (a := (0 : ℝ)) using 1; ext x; exact sign_eq_one_iff
  have all : Measurable fun t => ((fun i : Fin 8 => SignType.sign (v t i)), x t) := (measurable_pi_iff.2 fun i : Fin 8 => sg.comp (hv i)).prodMk hx
  let g : (Fin 8 → SignType) × Bool → Bool := fun s => pick (chosen k ((List.range k.count).map fun i => s.1 (Fin.ofNat 8 i)) s.2) j
  have e : (fun t => pick (chosen k (k.signs (v t)) (x t)) j) = fun t => g ((fun i : Fin 8 => SignType.sign (v t i)), x t) := by
    funext t
    have : k.signs (v t) = (List.range k.count).map fun i => SignType.sign (v t (Fin.ofNat 8 i : Fin 8)) := by
      refine List.map_congr_left fun i m => ?_
      have := (List.mem_range.1 m).trans k.count_lt
      simp [Fin.ofNat, Nat.mod_eq_of_lt this]
    simp only [g]; rw [this]
  unfold sided
  refine Measurable.ite (hv j (measurableSet_singleton 0)) ?_ ?_
  · rw [e]; exact (measurable_of_countable g).comp all
  · exact measurable_to_bool (by convert hv j (measurableSet_Iio (a := (0 : ℝ))) using 1; ext t; simp)

/-- What a recipe over surfaces is over the signs of their polynomials. Here `x` gives the sides of the surfaces and `v` the values that tell
them, at each point, and `z` is a set of no volume where a side is not that for any choice of signs in place of zeros. -/
theorem opened_carries {tree : Tree} {sheets : Array Sheet} {x : R3 → ℕ → Bool} (hx : ∀ i, MeasurableSet {t | x t i = true}) {v : R3 → ℕ → ℕ → ℝ}
    (hv : ∀ i j, Measurable fun t => v t i j) (shows : ∀ t ∈ cell, ∀ (i : ℕ) (s : Sheet), sheets[i]? = some s → s.Shows (V3.at_ t) (v t i)) {z : Set R3}
    (hz : volume z = 0) (reach : ∀ t ∈ cell, t ∉ z → ∀ (i : ℕ) (s : Sheet), sheets[i]? = some s → s.kind.Reaches (s.kind.signs (v t i)) (x t i)) :
    Carries 1 0 (opened tree sheets).1 (opened tree sheets).2 ((one : ℤ) * volume.real (region tree x ∩ cell)) := by
  let kind : ℕ → Kind := fun i => (sheets[i]?.map (·.kind)).getD .plain
  let G : R3 → ℕ → Bool := fun t n => if (sheets[n / 8]?).isSome then sided (kind (n / 8)) (v t (n / 8)) (x t (n / 8)) (n % 8) else x t (n / 8)
  have bx : ∀ i, Measurable fun t => x t i := fun i => measurable_to_bool (by convert hx i using 1; ext t; simp)
  refine ⟨G, fun n => ?_, fun t ht n s e => ?_, ?_⟩
  · have : Measurable fun t => G t n := by
      simp only [G]; split_ifs
      · exact sided_measurable (hv _) (bx _) _
      · exact bx _
    exact this (measurableSet_singleton true)
  · -- Each polynomial tells its own sign.
    simp only [opened, Array.getElem?_ofFn] at e
    split_ifs at e with b
    simp only [Option.some.injEq, Option.map_eq_some_iff, Option.bind_eq_some_iff] at e
    obtain ⟨p, ⟨s', e, ep⟩, rfl⟩ := e
    obtain ⟨r, h1, h2, near⟩ := shows t ht _ _ e _ _ ep
    refine ⟨fun _ => r, fun neg pos a c => side_means a c ?_, fun j q eq => ?_⟩
    · have g : G t n = sided (kind (n / 8)) (v t (n / 8)) (x t (n / 8)) (n % 8) := by simp only [G]; rw [ite_eq_left (by rw [e]; rfl)]
      rw [g, sided]
      refine ⟨fun l => ?_, fun l => ?_⟩
      · have l := h1.1 l
        rw [ite_eq_right l.ne]; simp [l]
      · have l := h2.1 l
        rw [ite_eq_right l.ne']; simp [l.le]
    · obtain ⟨rfl, rfl⟩ : j = 0 ∧ q = p := by cases j <;> simp_all
      exact near
  · have same : region (opened tree sheets).1 G ∩ cell =ᵐ[volume] (region tree x ∩ cell : Set R3) := by
      have h : ∀ᵐ t ∂(volume : Measure R3), t ∉ z := measure_eq_zero_iff_ae_notMem.1 hz
      filter_upwards [h] with t n
      refine and_congr_left fun ht => ?_
      have : ((opened tree sheets).1).eval (G t) = tree.eval (x t) := by
        refine eval_opened (fun i => ?_) tree
        have q : ∀ j < (kind i).count, (8 * i + j) / 8 = i ∧ (8 * i + j) % 8 = j := fun j b => by
          have := b.trans (kind i).count_lt; omega
        change (kind i).told _ = _
        cases e : sheets[i]? with
        | none =>
          have k : kind i = .plain := by simp [kind, e]
          rw [k]
          have : G t (8 * i + 0) = x t i := by
            have : (8 * i + 0) / 8 = i := by omega
            simp only [G]; rw [this, ite_eq_right (by rw [e]; simp)]
          cases c : x t i <;> simp_all [Kind.told, Kind.known, Known.side]
        | some s =>
          have k : kind i = s.kind := by simp [kind, e]
          have := sided_told (reach t ht n i s e)
          rw [k, ← this]
          unfold Kind.told
          congr 1
          refine Kind.known_congr fun j b => ?_
          rw [← k] at b
          have g : G t (8 * i + j) = sided s.kind (v t i) (x t i) j := by
            simp only [G]; rw [(q j b).1, (q j b).2, ite_eq_left (by rw [e]; rfl), k]
          simp [g]
      change (((opened tree sheets).1).eval (G t) = true) ↔ _
      rw [this]; rfl
    rw [measureReal_congr same]; simp

end Tight
end LeanKernel
