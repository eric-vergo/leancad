import Proofs.TightNear

/-!
# Surfaces and recipes over a cell

The kernel follows the surfaces of a recipe through a cell by their polynomials, and leaves out of the recipe what is decided there.
This file proves that the signs of the polynomials tell the sides of the surfaces, and that what is left of the recipe is the
recipe, at each point of the cell.

## Main definitions

* `LeanKernel.Tight.Tells`: some numbers tell by their signs whether something is inside, by the rules for a kind of surface.
* `LeanKernel.Tight.Sheet.At`: the polynomials of a sheet tell that at a point of the cell.

## Main statements

* `LeanKernel.Tight.parts_tell`: the values of a surface tell its side.
* `LeanKernel.Tight.treeOf_spec`: a recipe over numbered surfaces is the recipe.
* `LeanKernel.Tight.told_spec`: a recipe without what is decided in a cell is the recipe there.

## Tags

implicit surface, recipe, interval arithmetic, point classification
-/

namespace LeanKernel
namespace Tight

/-! ### What signs tell -/

/-- What it means that something is known of the side of a surface, where `inside` states that a point is inside and `r` are the
values there. Nothing is said of a point where the value of a sheet is zero. -/
def Known.Means (r : ℕ → ℝ) (inside : Prop) : Known → Prop
  | .decided w => inside ↔ w = true
  | .sheet i flip => (r i < 0 → (inside ↔ flip = false)) ∧ (0 < r i → (inside ↔ flip = true))
  | .unknown => True

/-- The values `r` tell whether a point is inside, by the rules for the kind `k`: whatever is known of their signs, what the rules
conclude is right. -/
def Tells (k : Kind) (r : ℕ → ℝ) (inside : Prop) : Prop :=
  ∀ neg pos : ℕ → Bool, (∀ i, neg i = true → r i < 0) → (∀ i, pos i = true → 0 < r i) → (k.known neg pos).Means r inside

/-- Only the signs of the values matter. -/
theorem Tells.scale {k : Kind} {r s : ℕ → ℝ} {inside : Prop} (h : Tells k r inside) (p : ∀ i, (s i < 0 ↔ r i < 0) ∧ (0 < s i ↔ 0 < r i)) :
    Tells k s inside := fun neg pos n q => by
  have := h neg pos (fun i e => (p i).1.1 (n i e)) fun i e => (p i).2.1 (q i e)
  revert this
  cases k.known neg pos with
  | sheet i flip => exact fun h => ⟨fun l => h.1 ((p i).1.1 l), fun l => h.2 ((p i).2.1 l)⟩
  | _ => exact id

/-- A single value tells what its sign says. -/
theorem side_means {r : ℕ → ℝ} {inside : Prop} {neg pos : ℕ → Bool} (n : ∀ i, neg i = true → r i < 0) (p : ∀ i, pos i = true → 0 < r i)
    {i : ℕ} {flip : Bool} (h : (r i < 0 → (inside ↔ flip = false)) ∧ (0 < r i → (inside ↔ flip = true))) :
    Known.Means r inside (if neg i then .decided (!flip) else if pos i then .decided flip else .sheet i flip) := by
  split_ifs with a b
  · simpa [Known.Means] using h.1 (n i a)
  · exact h.2 (p i b)
  · exact h

/-- The rules for `p ρ + q`, with `v` for `q² - p² ρ²`. -/
theorem ruled_means {r : ℕ → ℝ} {neg pos : ℕ → Bool} (n : ∀ i, neg i = true → r i < 0) (p : ∀ i, pos i = true → 0 < r i) (i j k : ℕ) :
    (Kind.known.ruled neg pos i j k).Means r (Surf.spunSide (SignType.sign (r i)) (SignType.sign (r j)) (SignType.sign (r k)) ≤ 0) := by
  have in_ : ∀ x y v : SignType, x = -1 ∧ (v = -1 ∨ y = -1) ∨ v = 1 ∧ y = -1 → Surf.spunSide x y v = -1 := by decide
  have out : ∀ x y v : SignType, x = 1 ∧ (v = -1 ∨ y = 1) ∨ v = 1 ∧ y = 1 → Surf.spunSide x y v = 1 := by decide
  have m : ∀ {i}, neg i = true → SignType.sign (r i) = -1 := fun h => sign_neg (n _ h)
  have q : ∀ {i}, pos i = true → SignType.sign (r i) = 1 := fun h => sign_pos (p _ h)
  simp only [Kind.known.ruled, Bool.or_eq_true, Bool.and_eq_true]
  split_ifs with a b c d
  · rw [in_ _ _ _ (a.imp (And.imp m (Or.imp m m)) (And.imp q m))]; simp [Known.Means]
  · rw [out _ _ _ (b.imp (And.imp q (Or.imp m q)) (And.imp q q))]; simp [Known.Means]
  · rw [m c.1, q c.2]
    exact ⟨fun l => by rw [sign_neg l]; decide, fun l => by rw [sign_pos l]; decide⟩
  · rw [q d.1, m d.2]
    exact ⟨fun l => by rw [sign_neg l]; decide, fun l => by rw [sign_pos l]; decide⟩
  · trivial

theorem ruled_strict {r : ℕ → ℝ} {neg pos : ℕ → Bool} (n : ∀ i, neg i = true → r i < 0) (p : ∀ i, pos i = true → 0 < r i) {i j k : ℕ}
    (h : Kind.known.ruled neg pos i j k = .decided true) : Surf.spunSide (SignType.sign (r i)) (SignType.sign (r j)) (SignType.sign (r k)) = -1 := by
  have in_ : ∀ x y v : SignType, x = -1 ∧ (v = -1 ∨ y = -1) ∨ v = 1 ∧ y = -1 → Surf.spunSide x y v = -1 := by decide
  have m : ∀ {i}, neg i = true → SignType.sign (r i) = -1 := fun h => sign_neg (n _ h)
  have q : ∀ {i}, pos i = true → SignType.sign (r i) = 1 := fun h => sign_pos (p _ h)
  simp only [Kind.known.ruled, Bool.or_eq_true, Bool.and_eq_true] at h
  split_ifs at h with a b c d
  · exact in_ _ _ _ (a.imp (And.imp m (Or.imp m m)) (And.imp q m))
  · cases h

/-- The values of a surface at a point, by number. -/
noncomputable def values (s : Surf) (p : V3 ℝ) (i : ℕ) : ℝ := ((Surf.parts s p).2)[i]?.getD 0

theorem parts_kind {α : Type} [Arith α] (s : Surf) (p : V3 α) (q : V3 ℝ) : (Surf.parts s p).1 = (Surf.parts s q).1 := by cases s <;> rfl

theorem means_ite {r : ℕ → ℝ} {inside : Prop} {b : Bool} {x y : Known} (h : b = true → x.Means r inside) (k : b = false → y.Means r inside) :
    Known.Means r inside (if b then x else y) := by
  cases b
  · exact k rfl
  · exact h rfl

theorem means_true {r : ℕ → ℝ} {x : SignType} (h : x = -1) : Known.Means r (x ≤ 0) (.decided true) := by subst h; simp [Known.Means]
theorem means_false {r : ℕ → ℝ} {x : SignType} (h : x = 1) : Known.Means r (x ≤ 0) (.decided false) := by subst h; simp [Known.Means]

/-- The values of a surface tell its side by their signs. -/
theorem parts_tell {s : Surf} (hs : s.Fit) (p : V3 ℝ) : Tells (Surf.parts s p).1 (values s p) (s.sideAt p ≤ 0) := by
  intro neg pos n q
  have m : ∀ {i}, neg i = true → SignType.sign (values s p i) = -1 := fun h => sign_neg (n _ h)
  have l : ∀ {i}, pos i = true → SignType.sign (values s p i) = 1 := fun h => sign_pos (q _ h)
  -- What a sheet needs, where the side is a function of its sign.
  have sheet : ∀ {f : SignType → SignType} {i : ℕ}, f (-1) = -1 → f 1 = 1 → Known.Means (values s p) (f (SignType.sign (values s p i)) ≤ 0)
      (if neg i then .decided (!false) else if pos i then .decided false else .sheet i false) := fun {f i} h k =>
    side_means n q ⟨fun l => by rw [sign_neg l, h]; decide, fun l => by rw [sign_pos l, k]; decide⟩
  have flipped : ∀ {f : SignType → SignType} {i : ℕ}, f (-1) = 1 → f 1 = -1 → Known.Means (values s p) (f (SignType.sign (values s p i)) ≤ 0)
      (if neg i then .decided (!true) else if pos i then .decided true else .sheet i true) := fun {f i} h k =>
    side_means n q ⟨fun l => by rw [sign_neg l, h]; decide, fun l => by rw [sign_pos l, k]; decide⟩
  have or2 : ∀ {a b : Bool}, (a || b) = true → a = true ∨ b = true := fun h => by simpa using h
  have and2 : ∀ {a b : Bool}, (a && b) = true → a = true ∧ b = true := fun h => by simpa using h
  cases s with
  | cone c a k2 =>
    have e : (Surf.cone c a k2).sideAt p = if values (.cone c a k2) p 1 < 0 then 1 else SignType.sign (values (.cone c a k2) p 0) := rfl
    rw [e]
    refine means_ite (fun a => means_false ?_) fun _ => means_ite (fun b => ?_) fun _ => trivial
    · rcases or2 a with a | a
      · rw [ite_eq_left (n 1 a)]
      · rw [l a]; exact ite_self _
    · rw [ite_eq_right (q 1 b).le.not_gt]
      exact sheet (f := id) rfl rfl
  | torus c a R r =>
    have z : ∀ s : SignType, (s : ℤ) > 0 ↔ s = 1 := by decide
    have rp : R.sign > 0 ↔ 0 < R.val := by rw [Surd.sign_spec hs.2.2.1, z, sign_eq_one_iff]
    have sq : R.val = 0 → values (.torus c a R r) p 0 = values (.torus c a R r) p 1 * values (.torus c a R r) p 1 := by
      intro o
      have f : (4 * R * R).val = 0 := by
        have four : (4 : Surd).Fit := Surd.fit_ofRat 4
        rw [Surd.val_mul (Surd.mul_fit four hs.2.2.1).1.real hs.2.2.1.real, o, mul_zero]
      change (Surf.torus c a R r).poly p = Surf.twice c R r p * Surf.twice c R r p
      change _ - (4 * R * R).val * _ = _
      rw [f, zero_mul, sub_zero]; rfl
    have e : (Surf.torus c a R r).sideAt p = (let v := SignType.sign (values (.torus c a R r) p 0); let k := values (.torus c a R r) p 1
      if R.val < 0 then (if k < 0 then -v else if k = 0 ∧ v = 0 then 0 else 1) else if k < 0 then -1 else v) := rfl
    have kind : (Surf.parts (.torus c a R r) p).1 = if R.sign > 0 then .torus else .lemon := rfl
    rw [kind, e]
    dsimp only
    by_cases r0 : R.sign > 0
    · rw [ite_eq_left r0, ite_eq_right (rp.1 r0).le.not_gt]
      refine means_ite (fun a => means_true ?_) fun _ => means_ite (fun b => ?_) fun _ => trivial
      · rcases or2 a with a | a
        · rw [ite_eq_left (n 1 a)]
        · rw [m a]; exact ite_self _
      · rw [ite_eq_right (q 1 b).le.not_gt]
        exact sheet (f := id) rfl rfl
    · have r1 := not_lt.1 (fun h => r0 (rp.2 h))
      rw [ite_eq_right r0]
      rcases r1.lt_or_eq with r2 | r2
      · rw [ite_eq_left r2]
        refine means_ite (fun a => means_false ?_) fun _ => means_ite (fun b => ?_) fun _ => trivial
        · rcases or2 a with a | a
          · rw [ite_eq_right (q 1 a).le.not_gt, ite_eq_right fun h => (q 1 a).ne' h.1]
          · rw [m a]; simp
        · rw [ite_eq_left (n 1 b)]
          exact flipped (f := fun x => -x) (by decide) rfl
      · -- Where the larger radius is zero, the polynomial is a square.
        have s := sq r2
        rw [ite_eq_right r2.not_lt]
        have no : ¬ values (.torus c a R r) p 0 < 0 := by rw [s]; exact (mul_self_nonneg _).not_gt
        refine means_ite (fun a => means_false ?_) fun _ => means_ite (fun b => ?_) fun _ => trivial
        · rcases or2 a with a | a
          · rw [ite_eq_right (q 1 a).le.not_gt, s, sign_pos (mul_pos (q 1 a) (q 1 a))]
          · exact absurd (n 0 a) no
        · rw [ite_eq_left (n 1 b)]
          exact side_means n q ⟨fun l => absurd l no, fun _ => by decide⟩
  | wall c x y w =>
    have e : (Surf.wall c x y w).sideAt p = if values (.wall c x y w) p 1 < 0 then 1 else SignType.sign (values (.wall c x y w) p 0) := rfl
    rw [e]
    refine means_ite (fun a => means_false ?_) fun _ => means_ite (fun b => ?_) fun _ => trivial
    · rcases or2 a with a | a
      · rw [ite_eq_left (n 1 a)]
      · rw [l a]; exact ite_self _
    · rw [ite_eq_right (q 1 b).le.not_gt]
      exact sheet (f := id) rfl rfl
  | spun c a g => exact ruled_means n q 1 2 0
  | lathe c a o v w b =>
    have e : (Surf.lathe c a o v w b).sideAt p = (let r := values (.lathe c a o v w b) p
      if Surf.spunSide (SignType.sign (r 4)) (SignType.sign (r 5)) (SignType.sign (r 3)) < 0 then 1
      else Surf.spunSide (SignType.sign (r 1)) (SignType.sign (r 2)) (SignType.sign (r 0))) := rfl
    have h1 := ruled_means n q 4 5 3
    have h2 := ruled_means n q 1 2 0
    rw [e]
    dsimp only
    change Known.Means _ _ (match Kind.known.ruled neg pos 4 5 3, Kind.known.ruled neg pos 1 2 0 with
      | .decided true, _ | _, .decided false => .decided false
      | .decided false, x => x
      | _, _ => .unknown)
    have h0 := fun h => ruled_strict n q (i := 4) (j := 5) (k := 3) h
    revert h0 h1 h2
    generalize Kind.known.ruled neg pos 4 5 3 = x
    generalize Kind.known.ruled neg pos 1 2 0 = y
    generalize Surf.spunSide (SignType.sign (values (.lathe c a o v w b) p 1)) _ _ = d
    generalize Surf.spunSide (SignType.sign (values (.lathe c a o v w b) p 4)) _ _ = f
    intro h1 h2 h0
    have no : y = .decided false → Known.Means (values (.lathe c a o v w b) p) ((if f < 0 then 1 else d) ≤ 0) (.decided false) := fun e => by
      subst e
      have : ¬ d ≤ 0 := fun h => absurd (h2.1 h) (by decide)
      simp only [Known.Means, Bool.false_eq_true, iff_false]
      split_ifs
      · decide
      · exact this
    have on : x = .decided false → (if f < 0 then 1 else d) = d := fun e => by
      subst e; exact ite_eq_right fun h => absurd (h1.1 h.le) (by decide)
    rcases x with (_ | _) | ⟨i, k⟩ | _ <;> rcases y with (_ | _) | ⟨j, k⟩ | _ <;>
      first | exact no rfl | (rw [on rfl]; exact h2) | (rw [h0 rfl, ite_eq_left (by decide)]; exact means_false rfl) | trivial
  | husk c u v w long s =>
    have sg : decide (s.sign < 0) = decide (s.val < 0) := decide_eq_decide.2 (sign_lt hs.2.2.2.2)
    obtain ⟨c0, e⟩ : ∃ c0 : SignType, (Surf.husk c u v w long s).sideAt p = (let r := values (.husk c u v w long s) p
      Surf.huskSide (decide (s.val < 0)) (SignType.sign (r 0)) (SignType.sign (r 1)) (SignType.sign (r 2)) (SignType.sign (r 3)) c0) := ⟨_, rfl⟩
    have far : ∀ c2 c1 c0 : SignType, c2 = 1 ∨ c1 = 1 → (Surf.huskSide false 1 1 c2 c1 c0 = 1 ∧ Surf.huskSide true 1 (-1) c2 c1 c0 = -1) ∧
        (Surf.huskSide false (-1) 1 c2 c1 c0 = -1 ∧ Surf.huskSide true (-1) (-1) c2 c1 c0 = 1) := by decide
    have out : ∀ v o c2 c1 c0 : SignType, (o = 1 ∨ v = -1 ∨ c2 = -1 ∧ c1 = -1 → Surf.huskSide true v o c2 c1 c0 = 1) ∧
        (o = -1 ∨ v = -1 ∨ c2 = -1 ∧ c1 = -1 → Surf.huskSide false v o c2 c1 c0 = -1) := by decide
    rw [e, ← sg]
    dsimp only
    refine means_ite (fun a => ?_) fun a => ?_ <;> rw [a] <;>
      refine means_ite (fun b => ?_) fun _ => means_ite (fun b => ?_) fun _ => trivial
    · exact means_false ((out _ _ _ _ _).1 ((or2 b).imp l fun b => (or2 b).imp m fun b => (and2 b).imp m m))
    · rw [m (and2 b).1]
      have f := far _ _ c0 ((or2 (and2 b).2).imp l l)
      exact flipped (f := fun x => Surf.huskSide true x _ _ _ _) f.2.2 f.1.2
    · exact means_true ((out _ _ _ _ _).2 ((or2 b).imp m fun b => (or2 b).imp m fun b => (and2 b).imp m m))
    · rw [l (and2 b).1]
      have f := far _ _ c0 ((or2 (and2 b).2).imp l l)
      exact sheet (f := fun x => Surf.huskSide false x _ _ _ _) f.2.1 f.1.1
  | eave c u w a =>
    obtain ⟨c0, e⟩ : ∃ c0 : SignType, (Surf.eave c u w a).sideAt p = (let r := values (.eave c u w a) p
      Surf.eaveSide (SignType.sign (r 0)) (SignType.sign (r 1)) (SignType.sign (r 2)) (SignType.sign (r 3)) c0 (SignType.sign (r 4))) := ⟨_, rfl⟩
    have far : ∀ c2 c1 c0 : SignType, c2 = 1 ∨ c1 = 1 → (Surf.eaveSide 1 1 c2 c1 c0 (-1) = 1 ∧ Surf.eaveSide 1 (-1) c2 c1 c0 1 = -1) ∧
        (Surf.eaveSide (-1) 1 c2 c1 c0 (-1) = -1 ∧ Surf.eaveSide (-1) (-1) c2 c1 c0 1 = 1) := by decide
    have up : ∀ v o c2 c1 c0 : SignType, o = 1 ∨ v = -1 ∨ c2 = -1 ∧ c1 = -1 → Surf.eaveSide v o c2 c1 c0 1 = 1 := by decide
    have down : ∀ v o c2 c1 c0 : SignType, o = -1 ∨ v = -1 ∨ c2 = -1 ∧ c1 = -1 → Surf.eaveSide v o c2 c1 c0 (-1) = -1 := by decide
    rw [e]
    dsimp only
    refine means_ite (fun a => ?_) fun _ => means_ite (fun a => ?_) fun _ => trivial
    · rw [l a]
      refine means_ite (fun b => ?_) fun _ => means_ite (fun b => ?_) fun _ => trivial
      · exact means_false (up _ _ _ _ _ ((or2 b).imp l fun b => (or2 b).imp m fun b => (and2 b).imp m m))
      · rw [m (and2 b).1]
        have f := far _ _ c0 ((or2 (and2 b).2).imp l l)
        exact flipped (f := fun x => Surf.eaveSide x _ _ _ _ 1) f.2.2 f.1.2
    · rw [m a]
      refine means_ite (fun b => ?_) fun _ => means_ite (fun b => ?_) fun _ => trivial
      · exact means_true (down _ _ _ _ _ ((or2 b).imp m fun b => (or2 b).imp m fun b => (and2 b).imp m m))
      · rw [l (and2 b).1]
        have f := far _ _ c0 ((or2 (and2 b).2).imp l l)
        exact sheet (f := fun x => Surf.eaveSide x _ _ _ _ (-1)) f.2.1 f.1.1
  | plate c u w s =>
    obtain ⟨c0, e⟩ : ∃ c0 : SignType, (Surf.plate c u w s).sideAt p = (let r := values (.plate c u w s) p
      Surf.plateSide (SignType.sign (r 0)) (SignType.sign (r 1)) (SignType.sign (r 2)) (SignType.sign (r 3)) c0 (SignType.sign (r 4))) := ⟨_, rfl⟩
    have flat : ∀ v c2 c1 c0 e : SignType, Surf.plateSide v (-1) c2 c1 c0 e = -e := by decide
    have near : ∀ v c2 c1 c0 e : SignType, v = -1 ∨ c2 = -1 ∧ c1 = -1 → Surf.plateSide v 1 c2 c1 c0 e = -1 := by decide
    have far : ∀ c2 c1 c0 e : SignType, c2 = 1 ∨ c1 = 1 → Surf.plateSide 1 1 c2 c1 c0 e = 1 ∧ Surf.plateSide (-1) 1 c2 c1 c0 e = -1 := by decide
    rw [e]
    dsimp only
    refine means_ite (fun a => ?_) fun _ => means_ite (fun a => ?_) fun _ => trivial
    · rw [m a, flat]
      exact flipped (f := fun x => -x) (by decide) rfl
    · rw [l a]
      refine means_ite (fun b => ?_) fun _ => means_ite (fun b => ?_) fun _ => trivial
      · exact means_true (near _ _ _ _ _ ((or2 b).imp m fun b => (and2 b).imp m m))
      · have f := fun x => far _ _ c0 x ((or2 b).imp l l)
        exact sheet (f := fun x => Surf.plateSide x _ _ _ _ _) (f _).2 (f _).1
  | bead c u w g outer =>
    obtain ⟨c0, t, e⟩ : ∃ c0 t : SignType, (Surf.bead c u w g outer).sideAt p = (let r := values (.bead c u w g outer) p
      Surf.beadSide outer (SignType.sign (r 1)) (Surf.huskSide false (SignType.sign (r 0)) 1 (SignType.sign (r 2)) (SignType.sign (r 3)) c0)
        (SignType.sign (r 4)) (SignType.sign (r 5)) (SignType.sign (r 6)) t) := ⟨_, _, rfl⟩
    have past : ∀ c2 c1 c0 : SignType, c2 = 1 ∨ c1 = 1 → Surf.huskSide false 1 1 c2 c1 c0 = 1 := by decide
    have near : ∀ v c2 c1 c0 : SignType, v = -1 ∨ c2 = -1 ∧ c1 = -1 → Surf.huskSide false v 1 c2 c1 c0 = -1 := by decide
    have out : ∀ outer (o f n x m t : SignType), m = -1 ∨ o = (if outer then -1 else 1) → Surf.beadSide outer o f n x m t = 1 := by decide +kernel
    have in_ : ∀ outer (o f n x t : SignType), o = (if outer then 1 else -1) → f = 1 ∨ n = -1 ∨ x = 1 ∧ n = 1 →
        Surf.beadSide outer o f n x 1 t = -1 := by decide +kernel
    have low : ∀ outer (o n t : SignType), o = (if outer then 1 else -1) → Surf.beadSide outer o (-1) n (-1) 1 t = n := by decide
    rw [e]
    change Known.Means _ _ (Kind.known (.bead outer) neg pos)
    clear e
    dsimp only
    generalize values (.bead c u w g outer) p = r at *
    refine means_ite (fun a => means_false ?_) fun _ => means_ite (fun _ => trivial) fun a => ?_
    · refine out _ _ _ _ _ _ _ ((or2 a).imp m fun a => ?_)
      cases outer
      · exact l a
      · exact m a
    · have a := and2 (by simpa using a : (pos 6 && if outer then pos 1 else neg 1) = true)
      have o : SignType.sign (r 1) = if outer then 1 else -1 := by
        cases outer
        · exact m a.2
        · exact l a.2
      rw [l a.1]
      refine means_ite (fun b => means_true ?_) fun _ => means_ite (fun b => ?_) fun _ => trivial
      · refine in_ _ _ _ _ _ _ o ?_
        rcases or2 b with b | b
        · rcases or2 b with b | b
          · exact .inl (by rw [l (and2 b).1]; exact past _ _ _ ((or2 (and2 b).2).imp l l))
          · exact .inr (.inl (m b))
        · exact .inr (.inr ((and2 b).imp l l))
      · rw [near _ _ _ _ ((or2 (and2 b).1).imp m fun b => (and2 b).imp m m), m (and2 b).2, low _ _ _ _ o]
        exact sheet (f := id) rfl rfl
  | _ => exact sheet (f := id) rfl rfl

/-! ### Sheets -/

/-- The polynomials of a sheet tell, at the point `t` of the cell, whether something is inside. -/
def Sheet.At (s : Sheet) (t : V3 ℝ) (inside : Prop) : Prop :=
  ∃ r : ℕ → ℝ, Tells s.kind r inside ∧ ∀ i p, s.polys[i]? = some p → Poly.Near p t (r i)

/-- The polynomials of a sheet have the signs of the values `v` at the point `t` of the cell, up to their errors. -/
def Sheet.Shows (s : Sheet) (t : V3 ℝ) (v : ℕ → ℝ) : Prop :=
  ∀ i p, s.polys[i]? = some p → ∃ r : ℝ, (r < 0 ↔ v i < 0) ∧ (0 < r ↔ 0 < v i) ∧ Poly.Near p t r

theorem Sheet.Shows.at_ {s : Sheet} {t : V3 ℝ} {v : ℕ → ℝ} (h : s.Shows t v) {inside : Prop} (k : Tells s.kind v inside) : s.At t inside := by
  have : ∀ i, ∃ r : ℝ, ((r < 0 ↔ v i < 0) ∧ (0 < r ↔ 0 < v i)) ∧ ∀ p, s.polys[i]? = some p → Poly.Near p t r := fun i => by
    cases e : s.polys[i]? with
    | none => exact ⟨v i, by simp, by simp⟩
    | some p =>
      obtain ⟨r, h1, h2, n⟩ := h i p e
      exact ⟨r, ⟨h1, h2⟩, fun q eq => by obtain rfl := Option.some.inj eq; exact n⟩
  choose r hr hn using this
  exact ⟨r, k.scale hr, hn⟩

theorem Sheet.At.moved {s : Sheet} {a : ℕ} {m r : ℤ} (r0 : 0 ≤ r) (h : |m| + r ≤ one) {u : V3 ℝ} (hu : Linear.Within u) {inside : Prop}
    (k : s.At (Poly.into a m r u) inside) : (s.moved a m r).At u inside := by
  obtain ⟨v, t, n⟩ := k
  refine ⟨v, t, fun i p e => ?_⟩
  simp only [Sheet.moved, List.getElem?_map, Option.map_eq_some_iff] at e
  obtain ⟨p, e, rfl⟩ := e
  exact Poly.near_moved r0 h hu (n i p e)

/-- What is known of a sheet is right, and where one polynomial is left, it tells the rest. -/
theorem Sheet.At.known {s : Sheet} {t : V3 ℝ} (ht : Linear.Within t) {inside : Prop} (h : s.At t inside) :
    (∀ w, s.known = .decided w → (inside ↔ w = true)) ∧
    ∀ i flip, s.known = .sheet i flip → ∀ p, s.polys[i]? = some p → Sheet.At ⟨.plain, [if flip then p.neg else p]⟩ t inside := by
  obtain ⟨r, k, n⟩ := h
  have b : ∀ i, ((((s.polys.map Poly.range).toArray)[i]?.getD (0, 0)).2 < 0 → r i < 0) ∧
      (0 < (((s.polys.map Poly.range).toArray)[i]?.getD (0, 0)).1 → 0 < r i) := fun i => by
    simp only [List.getElem?_toArray, List.getElem?_map]
    cases e : s.polys[i]? with
    | none => simp
    | some p =>
      have := Poly.range_spec ht (n i p e)
      exact ⟨fun l => this.2.trans_lt (by exact_mod_cast l), fun l => lt_of_lt_of_le (by exact_mod_cast l) this.1⟩
  have m : s.known.Means r inside := k _ _ (fun i l => (b i).1 (of_decide_eq_true l)) fun i l => (b i).2 (of_decide_eq_true l)
  refine ⟨fun w e => by rw [e] at m; exact m, fun i flip e p ep => ?_⟩
  rw [e] at m
  refine ⟨fun _ => if flip then -r i else r i, fun neg pos a c => ?_, fun j q eq => ?_⟩
  · refine side_means a c ?_
    cases flip
    · simpa [Known.Means] using m
    · have := m.1; have := m.2
      simp only [ite_true, Left.neg_neg_iff, Left.neg_pos_iff]
      exact ⟨fun l => by simpa using m.2 l, fun l => by simpa using m.1 l⟩
  · obtain ⟨rfl, rfl⟩ : j = 0 ∧ q = if flip then p.neg else p := by
      cases j <;> simp_all
    cases flip
    · exact n i p ep
    · exact Poly.near_neg (n i p ep)

/-! ### Recipes -/

namespace Tree

theorem eval_both (a b : Tree) (f : ℕ → Bool) : (both' a b).eval f = (a.eval f && b.eval f) := by
  unfold both'; split <;> simp [eval]
theorem eval_either (a b : Tree) (f : ℕ → Bool) : (either' a b).eval f = (a.eval f || b.eval f) := by
  unfold either'; split <;> simp [eval]
theorem eval_but (a b : Tree) (f : ℕ → Bool) : (but' a b).eval f = (a.eval f && !b.eval f) := by
  unfold but'; split <;> simp [eval]

/-- A recipe with some surfaces decided is the recipe with these sides. -/
theorem eval_cut (known : ℕ → Option Bool) (f : ℕ → Bool) : ∀ t : Tree, (t.cut known).eval f = t.eval fun i => (known i).getD (f i)
  | all _ => rfl
  | lit i flip => by
    simp only [cut]
    split
    · rename_i x e; simp [eval, e]
    · rename_i e; simp [eval, e]
  | both a b => by
    have ha := eval_cut known f a; have hb := eval_cut known f b
    simp only [cut]
    split
    · rename_i e; rw [e] at ha; simp [eval, ← ha]
    · rw [eval_both, ha, hb]; rfl
  | either a b => by
    have ha := eval_cut known f a; have hb := eval_cut known f b
    simp only [cut]
    split
    · rename_i e; rw [e] at ha; simp [eval, ← ha]
    · rw [eval_either, ha, hb]; rfl
  | but a b => by
    have ha := eval_cut known f a; have hb := eval_cut known f b
    simp only [cut]
    split
    · rename_i e; rw [e] at ha; simp [eval, ← ha]
    · rw [eval_but, ha, hb]; rfl

/-- The surfaces that the recipe names. -/
def Names (i : ℕ) : Tree → Prop
  | all _ => False
  | lit j _ => j = i
  | both a b | either a b | but a b => a.Names i ∨ b.Names i

theorem mem_go (i : ℕ) : ∀ (t : Tree) (l : List ℕ), i ∈ used.go t l ↔ i ∈ l ∨ t.Names i
  | all _, l => by simp [used.go, Names]
  | lit j _, l => by
    simp only [used.go, Names]
    split_ifs with h
    · refine ⟨.inl, ?_⟩
      rintro (h | rfl)
      · exact h
      · simpa using h
    · simp [eq_comm, or_comm]
  | both a b, l | either a b, l | but a b, l => by simp only [used.go, Names, mem_go i b, mem_go i a, or_assoc]

theorem mem_used {i : ℕ} {t : Tree} : i ∈ t.used ↔ t.Names i := by simp [used, mem_go]

/-- Only the surfaces that the recipe names matter. -/
theorem eval_congr {f g : ℕ → Bool} : ∀ {t : Tree}, (∀ i, t.Names i → f i = g i) → t.eval f = t.eval g
  | all _, _ => rfl
  | lit i _, h => by simp [eval, h i rfl]
  | both a b, h | either a b, h | but a b, h => by
    simp only [eval]; rw [eval_congr (t := a) fun i k => h i (.inl k), eval_congr (t := b) fun i k => h i (.inr k)]

/-- Leaving out surfaces that make no difference changes nothing. -/
theorem eval_lean (t : Tree) (most : ℕ) (f : ℕ → Bool) : (t.lean most).eval f = t.eval f := by
  unfold lean
  dsimp only
  split_ifs with h
  · rfl
  clear h
  generalize t.used = l
  induction l generalizing t with
  | nil => rfl
  | cons i l ih =>
    rw [List.foldl_cons, ih]
    split_ifs with same
    · -- The choice of sides that is the one of `f`.
      let x := Nat.ofBits fun k : Fin t.used.length => f t.used[k]
      have e : ∀ y : Bool, t.eval (fun j => if j == i then y else match t.used.findIdx? (· == j) with | some k => x.testBit k | none => false) =
          t.eval fun j => if j = i then y else f j := fun y => by
        refine eval_congr fun j n => ?_
        by_cases ji : j = i
        · simp [ji]
        · have m := mem_used.2 n
          cases g : t.used.findIdx? (· == j) with
          | none => rw [List.findIdx?_eq_none_iff] at g; simpa using g j m
          | some k =>
            obtain ⟨hk, h, -⟩ := List.findIdx?_eq_some_iff_getElem.1 g
            have h : t.used[k] = j := by simpa using h
            simp only [beq_iff_eq, ji, ite_false, x]
            rw [Nat.testBit_ofBits_lt _ _ hk]
            exact congrArg f h
      have s := List.all_eq_true.1 same x (List.mem_range.2 (Nat.ofBits_lt_two_pow _))
      have s := (e true).symm.trans ((beq_iff_eq.1 s).trans (e false))
      have own : (fun j => if j = i then f i else f j) = f := by funext j; split_ifs with h <;> simp [h]
      have both_ : ∀ y, t.eval (fun j => if j = i then y else f j) = t.eval f := fun y => by
        rw [← congrArg t.eval own]; generalize f i = z
        cases y <;> cases z
        exacts [rfl, s.symm, s, rfl]
      rw [eval_cut, ← both_ true]
      exact congrArg t.eval (by funext j; by_cases h : j = i <;> simp [h])
    · rfl

end Tree

/-- Each surface of the first list has the same number in the second. -/
def Ext (l m : Array Surf) : Prop := ∀ (i : ℕ) (s : Surf), l[i]? = some s → m[i]? = some s

open Classical in
/-- Whether a point is inside the surface with a number. -/
noncomputable def sides (l : Array Surf) (q : V3 ℝ) (i : ℕ) : Bool := decide (∃ s, l[i]? = some s ∧ s.sideAt q ≤ 0)

theorem sides_eq {l : Array Surf} {q : V3 ℝ} {i : ℕ} {s : Surf} (h : l[i]? = some s) : sides l q i = true ↔ s.sideAt q ≤ 0 := by
  simp [sides, h]

theorem Ext.push (l : Array Surf) (s : Surf) : Ext l (l.push s) := fun i x h => by
  obtain ⟨b, h⟩ := Array.getElem?_eq_some_iff.1 h
  rw [Array.getElem?_push_lt b, h]

theorem Ext.trans {l m k : Array Surf} (h : Ext l m) (g : Ext m k) : Ext l k := fun i s e => g i s (h i s e)

theorem prim_spec (q : V3 ℝ) : ∀ (r : List (Surf × Bool)) (t : Tree) (l : Array Surf),
    let e := r.foldl (fun (t, l) (s, flip) => match l.findIdx? (decide <| · = s) with
      | some i => (t.both' (.lit i flip), l)
      | none => (t.both' (.lit l.size flip), l.push s)) (t, l)
    Ext l e.2 ∧ ∀ m, Ext e.2 m → (e.1.eval (sides m q) = true ↔
      t.eval (sides m q) = true ∧ ∀ s ∈ r, if s.2 then ¬ s.1.sideAt q ≤ 0 else s.1.sideAt q ≤ 0)
  | [], t, l => ⟨fun _ _ h => h, fun m _ => by simp⟩
  | (s, flip) :: r, t, l => by
    have lit : ∀ (m : Array Surf) (i : ℕ), m[i]? = some s →
        ((t.both' (.lit i flip)).eval (sides m q) = true ↔ t.eval (sides m q) = true ∧ if flip then ¬ s.sideAt q ≤ 0 else s.sideAt q ≤ 0) := fun m i h => by
      have := sides_eq (q := q) h
      rw [Tree.eval_both, Bool.and_eq_true]
      refine and_congr_right fun _ => ?_
      cases flip
      · simpa [Tree.eval] using this
      · simp only [Tree.eval, ite_true, ← this]; simp
    dsimp only
    rw [List.foldl_cons]
    cases g : l.findIdx? (decide <| · = s) with
    | some i =>
      have h := prim_spec q r (t.both' (.lit i flip)) l
      refine ⟨h.1, fun m k => ?_⟩
      obtain ⟨b, e, -⟩ := Array.findIdx?_eq_some_iff_getElem.1 g
      have e : l[i]? = some s := by rw [Array.getElem?_eq_getElem b]; exact congrArg some (of_decide_eq_true e)
      rw [h.2 m k, lit m i (k _ _ (h.1 _ _ e)), List.forall_mem_cons, and_assoc]
    | none =>
      have h := prim_spec q r (t.both' (.lit l.size flip)) (l.push s)
      refine ⟨(Ext.push l s).trans h.1, fun m k => ?_⟩
      rw [h.2 m k, lit m l.size (k _ _ (h.1 _ _ (by simp))), List.forall_mem_cons, and_assoc]

/-- A recipe over numbered surfaces is the recipe, also when more surfaces are numbered after them. -/
theorem treeOf_spec (p : R3) : ∀ (s : Solid) (l : Array Surf), Ext l (treeOf s l).2 ∧
    ∀ m, Ext (treeOf s l).2 m → ((treeOf s l).1.eval (sides m (V3.at_ p)) = true ↔ p ∈ s.body)
  | .prim r _, l => by
    have h := prim_spec (V3.at_ p) r (.all true) l
    exact ⟨h.1, fun m k => (h.2 m k).trans (by simp [Tree.eval, Solid.body])⟩
  | .union a b, l => by
    have ha := treeOf_spec p a l; have hb := treeOf_spec p b (treeOf a l).2
    refine ⟨ha.1.trans hb.1, fun m k => ?_⟩
    change ((treeOf a l).1.either' (treeOf b (treeOf a l).2).1).eval _ = true ↔ _
    rw [Tree.eval_either, Bool.or_eq_true, ha.2 m (hb.1.trans k), hb.2 m k]; rfl
  | .inter a b, l => by
    have ha := treeOf_spec p a l; have hb := treeOf_spec p b (treeOf a l).2
    refine ⟨ha.1.trans hb.1, fun m k => ?_⟩
    change ((treeOf a l).1.both' (treeOf b (treeOf a l).2).1).eval _ = true ↔ _
    rw [Tree.eval_both, Bool.and_eq_true, ha.2 m (hb.1.trans k), hb.2 m k]; rfl
  | .diff a b, l => by
    have ha := treeOf_spec p a l; have hb := treeOf_spec p b (treeOf a l).2
    refine ⟨ha.1.trans hb.1, fun m k => ?_⟩
    change ((treeOf a l).1.but' (treeOf b (treeOf a l).2).1).eval _ = true ↔ _
    rw [Tree.eval_but, Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, ha.2 m (hb.1.trans k), hb.2 m k]; rfl
  | .refused _, l => ⟨fun _ _ h => h, fun m _ => by simp [treeOf, Tree.eval, Solid.body]⟩
  | .note _ s, l => treeOf_spec p s l

/-- The surfaces of a recipe are fit. -/
theorem treeOf_fit : ∀ {s : Solid} {l : Array Surf}, s.Fit → (∀ x ∈ l, x.Fit) → ∀ x ∈ (treeOf s l).2, x.Fit
  | .prim r _, l, h, k => by
    have : ∀ (r : List (Surf × Bool)) (t : Tree) (l : Array Surf), (∀ s ∈ r, s.1.Fit) → (∀ x ∈ l, x.Fit) →
        ∀ x ∈ (r.foldl (fun (t, l) (s, flip) => match l.findIdx? (decide <| · = s) with
          | some i => (t.both' (.lit i flip), l)
          | none => (t.both' (.lit l.size flip), l.push s)) (t, l)).2, x.Fit := fun r => by
      induction r with
      | nil => exact fun _ _ _ k => k
      | cons a r ih =>
        intro t l h k
        rw [List.foldl_cons]
        dsimp only
        cases l.findIdx? (decide <| · = a.1) with
        | some i => exact ih _ _ (fun s m => h s (by simp [m])) k
        | none => exact ih _ _ (fun s m => h s (by simp [m])) fun x m => (Array.mem_push.1 m).elim (k x) fun e => e ▸ h a (by simp)
    exact this r _ l h k
  | .union a b, _, h, k | .inter a b, _, h, k | .diff a b, _, h, k => treeOf_fit (s := b) h.2 (treeOf_fit (s := a) h.1 k)
  | .refused _, _, _, k => k
  | .note _ s, _, h, k => treeOf_fit (s := s) h k

/-- The sheets tell the sides `f` of the numbered surfaces at the point `t` of the cell. -/
def AllAt (sheets : Array (Option Sheet)) (t : V3 ℝ) (f : ℕ → Bool) : Prop := ∀ (i : ℕ) (s : Sheet), sheets[i]? = some (some s) → s.At t (f i = true)

theorem AllAt.moved {sheets : Array (Option Sheet)} {a : ℕ} {m r : ℤ} (r0 : 0 ≤ r) (h : |m| + r ≤ one) {u : V3 ℝ} (hu : Linear.Within u)
    {f : ℕ → Bool} (k : AllAt sheets (Poly.into a m r u) f) : AllAt (sheets.map (·.map (·.moved a m r))) u f := fun i s e => by
  simp only [Array.getElem?_map, Option.map_eq_some_iff] at e
  obtain ⟨x, e, s, rfl, rfl⟩ := e
  exact (k i s e).moved r0 h hu

/-- What is left of a recipe in a cell is the recipe, at each point of the cell. -/
theorem told_spec {tree : Tree} {sheets : Array (Option Sheet)} {t : V3 ℝ} (ht : Linear.Within t) {f : ℕ → Bool} (h : AllAt sheets t f) :
    (told tree sheets).1.eval f = tree.eval f ∧ AllAt (told tree sheets).2 t f := by
  constructor
  · unfold told
    dsimp only
    rw [Tree.eval_lean, Tree.eval_cut]
    refine congrArg tree.eval (funext fun i => ?_)
    simp only [Array.getElem?_map]
    cases e : sheets[i]? with
    | none => rfl
    | some s => cases s with
      | none => rfl
      | some s =>
        have := ((h i s e).known ht).1
        simp only [Option.map_some, Option.getD_some]
        split
        · rename_i w k
          have := this w (Option.some.inj k)
          cases w <;> cases g : f i <;> simp_all
        · rfl
  · intro i s e
    unfold told at e
    simp only [Array.getElem?_mapIdx, Option.map_eq_some_iff, Array.getElem?_map] at e
    obtain ⟨x, e1, e2⟩ := e
    rw [e1] at e2
    split_ifs at e2
    simp only [Option.map_some] at e2
    split at e2
    · rename_i j flip y k
      have k := Option.some.inj k
      simp only [Option.map_some, Option.getD_some] at k
      split at e2
      · rename_i p ep
        obtain rfl := Option.some.inj e2
        exact ((h i y e1).known ht).2 j flip k p ep
      · obtain rfl := Option.some.inj e2; exact h i _ e1
    · subst e2; exact h i _ e1

end Tight
end LeanKernel
