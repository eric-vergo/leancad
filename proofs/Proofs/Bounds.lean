/-
The volume of any recipe lies between the two numbers the kernel gives for it.

A recipe's points are told by the sides of its surfaces, as `side_spec` proves the kernel tells them, whatever its
surfaces are and however it is put together.
-/
import LeanKernel.Bounds
import Proofs.Side
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

open MeasureTheory

namespace LeanKernel

abbrev R3 := Fin 3 → ℝ
def V3.at_ (p : R3) : V3 ℝ := ⟨p 0, p 1, p 2⟩

/-- A recipe's points, the surfaces that bound it with them. -/
def Solid.body : Solid → Set R3
  | .prim sides _ => {p | ∀ s ∈ sides, if s.2 then ¬ s.1.sideAt (V3.at_ p) ≤ 0 else s.1.sideAt (V3.at_ p) ≤ 0}
  | .union a b => a.body ∪ b.body
  | .inter a b => a.body ∩ b.body
  | .diff a b => a.body \ b.body
  | .refused _ => ∅

/-- The numbers of all its surfaces are fit. -/
def Solid.Fit : Solid → Prop
  | .prim sides _ => ∀ s ∈ sides, s.1.Fit
  | .union a b | .inter a b | .diff a b => a.Fit ∧ b.Fit
  | .refused _ => True

/-- The points of a box, its three low sides left out: so that its halves share none. -/
def Box.set (b : Box) : Set R3 :=
  Set.univ.pi fun i => Set.Ioc (![(b.lo.1 : ℝ), b.lo.2.1, b.lo.2.2] i) (![(b.hi.1 : ℝ), b.hi.2.1, b.hi.2.2] i)

theorem Box.mem_set {b : Box} {p : R3} : p ∈ b.set ↔
    ((b.lo.1 : ℝ) < p 0 ∧ p 0 ≤ b.hi.1) ∧ ((b.lo.2.1 : ℝ) < p 1 ∧ p 1 ≤ b.hi.2.1) ∧ ((b.lo.2.2 : ℝ) < p 2 ∧ p 2 ≤ b.hi.2.2) := by
  simp [Box.set, Fin.forall_fin_succ]

/-- Its two corners are in order. -/
def Box.Right (b : Box) : Prop := b.lo.1 ≤ b.hi.1 ∧ b.lo.2.1 ≤ b.hi.2.1 ∧ b.lo.2.2 ≤ b.hi.2.2

theorem Box.volume_nonneg {b : Box} (h : b.Right) : 0 ≤ b.volume :=
  mul_nonneg (mul_nonneg (sub_nonneg.2 h.1) (sub_nonneg.2 h.2.1)) (sub_nonneg.2 h.2.2)

theorem Box.volume_spec {b : Box} (h : b.Right) : MeasureTheory.volume b.set = ENNReal.ofReal b.volume := by
  have x : (0 : ℝ) ≤ b.hi.1 - b.lo.1 := sub_nonneg.2 (by exact_mod_cast h.1)
  have y : (0 : ℝ) ≤ b.hi.2.1 - b.lo.2.1 := sub_nonneg.2 (by exact_mod_cast h.2.1)
  rw [Box.set, Real.volume_pi_Ioc, Fin.prod_univ_three, Box.volume]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val]
  rw [← ENNReal.ofReal_mul x, ← ENNReal.ofReal_mul (mul_nonneg x y)]
  push_cast; rfl

theorem Box.measurable (b : Box) : MeasurableSet b.set := MeasurableSet.univ_pi fun _ => measurableSet_Ioc

theorem Box.holds {b : Box} {p : R3} (h : p ∈ b.set) : b.ivs.Rel Iv.Holds (V3.at_ p) := by
  obtain ⟨x, y, z⟩ := Box.mem_set.1 h
  exact ⟨⟨x.1.le, x.2⟩, ⟨y.1.le, y.2⟩, ⟨z.1.le, z.2⟩⟩

namespace Solid

theorem sideways_spec {b : V3 Iv} {p : V3 ℝ} (k : b.Rel Iv.Holds p) : ∀ {sides : List (Surf × Bool)}, (∀ s ∈ sides, s.1.Fit) →
    let In := fun (l : List (Surf × Bool)) => ∀ s ∈ l, if s.2 then ¬ s.1.sideAt p ≤ 0 else s.1.sideAt p ≤ 0
    match allOver.sideways b sides with
    | none => ¬ In sides
    | some l => (In sides ↔ In l) ∧ ∀ s ∈ l, s.1.Fit
  | [], _ => by simp [allOver.sideways]
  | (s, flip) :: rest, h => by
    have i := sideways_spec k (sides := rest) fun t m => h t (List.mem_cons_of_mem _ m)
    have hs := h (s, flip) List.mem_cons_self
    dsimp only at i ⊢
    unfold allOver.sideways
    cases e : s.sideIv b with
    | none =>
      dsimp only
      cases f : allOver.sideways b rest with
      | none => rw [f] at i; simp only [Option.map_none]; exact fun n => i fun t m => n t (List.mem_cons_of_mem _ m)
      | some l =>
        rw [f] at i; simp only [Option.map_some]
        exact ⟨by rw [List.forall_mem_cons, List.forall_mem_cons, i.1], List.forall_mem_cons.2 ⟨hs, i.2⟩⟩
    | some w =>
      have q := sideIv_spec hs k e
      dsimp only
      by_cases c : w = flip
      · rw [ite_eq_left c]; subst c
        intro n; have n := n (s, w) List.mem_cons_self
        dsimp only at n; rw [q] at n
        have m : (-1 : SignType) ≤ 0 := by decide
        have o : ¬ (1 : SignType) ≤ 0 := by decide
        cases w <;> simp [m, o] at n
      · rw [ite_eq_right c]
        have t : (if flip then ¬ s.sideAt p ≤ 0 else s.sideAt p ≤ 0) := by
          have m : (-1 : SignType) ≤ 0 := by decide
          have o : ¬ (1 : SignType) ≤ 0 := by decide
          rw [q]; cases w <;> cases flip <;> first | exact absurd rfl c | simp [m, o]
        cases f : allOver.sideways b rest with
        | none => rw [f] at i; exact fun n => i fun t m => n t (List.mem_cons_of_mem _ m)
        | some l => rw [f] at i; exact ⟨by rw [List.forall_mem_cons, ← i.1]; exact ⟨And.right, fun r => ⟨t, r⟩⟩, i.2⟩

/-- **What is told of a recipe all over a box is so at each of its points.** -/
theorem over_spec {b : V3 Iv} {p : R3} (k : b.Rel Iv.Holds (V3.at_ p)) : ∀ {s : Solid}, s.Fit →
    match allOver b s with
    | .inl w => p ∈ s.body ↔ w = true
    | .inr t => (p ∈ s.body ↔ p ∈ t.body) ∧ t.Fit
  | .refused _, _ => by simp [allOver, body]
  | .prim sides x, h => by
    have i := sideways_spec k (sides := sides) h
    dsimp only at i
    unfold allOver
    cases f : allOver.sideways b sides with
    | none => rw [f] at i; simpa [body] using i
    | some l =>
      rw [f] at i
      cases l with
      | nil => simpa [body] using i.1
      | cons t l => exact i
  | .union x y, h => by
    have i := over_spec k h.1; have j := over_spec k h.2
    unfold allOver
    generalize allOver b x = u at i ⊢; generalize allOver b y = v at j ⊢
    rcases u with (_ | _) | s <;> rcases v with (_ | _) | t <;>
      simp_all [body, Fit, Set.mem_union]
  | .inter x y, h => by
    have i := over_spec k h.1; have j := over_spec k h.2
    unfold allOver
    generalize allOver b x = u at i ⊢; generalize allOver b y = v at j ⊢
    rcases u with (_ | _) | s <;> rcases v with (_ | _) | t <;>
      simp_all [body, Fit, Set.mem_inter_iff]
  | .diff x y, h => by
    have i := over_spec k h.1; have j := over_spec k h.2
    unfold allOver
    generalize allOver b x = u at i ⊢; generalize allOver b y = v at j ⊢
    rcases u with (_ | _) | s <;> rcases v with (_ | _) | t <;>
      simp_all [body, Fit, Set.mem_diff]

theorem sideways_fit {b : V3 Iv} : ∀ {sides l : List (Surf × Bool)}, allOver.sideways b sides = some l → ∀ t ∈ l, t ∈ sides
  | [], l, h => by simp [allOver.sideways] at h; simp [← h]
  | (s, flip) :: rest, l, h => by
    unfold allOver.sideways at h
    cases e : s.sideIv b with
    | none =>
      rw [e] at h; dsimp only at h
      obtain ⟨m, g, rfl⟩ := Option.map_eq_some_iff.1 h
      intro t k; rcases List.mem_cons.1 k with rfl | k
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (sideways_fit g t k)
    | some w =>
      rw [e] at h; dsimp only at h; split_ifs at h
      exact fun t k => List.mem_cons_of_mem _ (sideways_fit h t k)

theorem allOver_fit {b : V3 Iv} : ∀ {s t : Solid}, s.Fit → allOver b s = .inr t → t.Fit
  | .refused _, _, _, h => by simp [allOver] at h
  | .prim sides x, t, f, h => by
    unfold allOver at h
    cases e : allOver.sideways b sides with
    | none => rw [e] at h; simp at h
    | some l =>
      rw [e] at h
      cases l with
      | nil => simp at h
      | cons u l => obtain rfl := Sum.inr.inj h; exact fun s m => f s (sideways_fit e s m)
  | .union x y, t, f, h => by
    have i := fun t => allOver_fit (b := b) (t := t) f.1; have j := fun t => allOver_fit (b := b) (t := t) f.2
    unfold allOver at h
    rcases p : allOver b x with (_ | _) | u <;> rcases q : allOver b y with (_ | _) | v <;> rw [p, q] at h <;> simp at h <;>
      subst h <;> first | exact i _ p | exact j _ q | exact ⟨i _ p, j _ q⟩
  | .inter x y, t, f, h => by
    have i := fun t => allOver_fit (b := b) (t := t) f.1; have j := fun t => allOver_fit (b := b) (t := t) f.2
    unfold allOver at h
    rcases p : allOver b x with (_ | _) | u <;> rcases q : allOver b y with (_ | _) | v <;> rw [p, q] at h <;> simp at h <;>
      subst h <;> first | exact i _ p | exact j _ q | exact ⟨i _ p, j _ q⟩
  | .diff x y, t, f, h => by
    have i := fun t => allOver_fit (b := b) (t := t) f.1; have j := fun t => allOver_fit (b := b) (t := t) f.2
    unfold allOver at h
    rcases p : allOver b x with (_ | _) | u <;> rcases q : allOver b y with (_ | _) | v <;> rw [p, q] at h <;> simp at h <;>
      subst h <;> first | exact i _ p | exact ⟨i _ p, j _ q⟩ | exact ⟨by simp [Fit], j _ q⟩

/-- The halves of a box part it. -/
theorem halves_spec {b : Box} (h : b.Right) : ∃ x y, b.halves = [x, y] ∧ x.Right ∧ y.Right ∧ b.set = x.set ∪ y.set ∧
    Disjoint x.set y.set := by
  have key : ∀ {x y : Box} (i : Fin 3) (m : ℝ), b.set = x.set ∪ y.set → (∀ p ∈ x.set, p i ≤ m) → (∀ p ∈ y.set, m < p i) →
      b.set = x.set ∪ y.set ∧ Disjoint x.set y.set := fun i m e l u =>
    ⟨e, Set.disjoint_left.2 fun p a c => (u p c).not_ge (l p a)⟩
  obtain ⟨h1, h2, h3⟩ := h
  unfold Box.halves; dsimp only
  split_ifs
  · refine ⟨_, _, rfl, ⟨by dsimp; linarith, h2, h3⟩, ⟨by dsimp; linarith, h2, h3⟩, key 0 (((b.lo.1 + b.hi.1) / 2 : ℚ) : ℝ) ?_ ?_ ?_⟩
    · have u : (b.lo.1 : ℝ) ≤ ((b.lo.1 + b.hi.1) / 2 : ℚ) := by exact_mod_cast (by linarith : b.lo.1 ≤ (b.lo.1 + b.hi.1) / 2)
      have v : (((b.lo.1 + b.hi.1) / 2 : ℚ) : ℝ) ≤ b.hi.1 := by exact_mod_cast (by linarith : (b.lo.1 + b.hi.1) / 2 ≤ b.hi.1)
      ext p; simp only [Set.mem_union, Box.mem_set]
      constructor
      · rintro ⟨⟨a, c⟩, r⟩
        rcases le_or_gt (p 0) (((b.lo.1 + b.hi.1) / 2 : ℚ) : ℝ) with t | t
        · exact .inl ⟨⟨a, t⟩, r⟩
        · exact .inr ⟨⟨t, c⟩, r⟩
      · rintro (⟨⟨a, c⟩, r⟩ | ⟨⟨a, c⟩, r⟩)
        · exact ⟨⟨a, c.trans v⟩, r⟩
        · exact ⟨⟨u.trans_lt a, c⟩, r⟩
    · exact fun p m => (Box.mem_set.1 m).1.2
    · exact fun p m => (Box.mem_set.1 m).1.1
  · refine ⟨_, _, rfl, ⟨h1, by dsimp; linarith, h3⟩, ⟨h1, by dsimp; linarith, h3⟩, key 1 (((b.lo.2.1 + b.hi.2.1) / 2 : ℚ) : ℝ) ?_ ?_ ?_⟩
    · have u : (b.lo.2.1 : ℝ) ≤ ((b.lo.2.1 + b.hi.2.1) / 2 : ℚ) := by exact_mod_cast (by linarith : b.lo.2.1 ≤ (b.lo.2.1 + b.hi.2.1) / 2)
      have v : (((b.lo.2.1 + b.hi.2.1) / 2 : ℚ) : ℝ) ≤ b.hi.2.1 := by exact_mod_cast (by linarith : (b.lo.2.1 + b.hi.2.1) / 2 ≤ b.hi.2.1)
      ext p; simp only [Set.mem_union, Box.mem_set]
      constructor
      · rintro ⟨q, ⟨a, c⟩, r⟩
        rcases le_or_gt (p 1) (((b.lo.2.1 + b.hi.2.1) / 2 : ℚ) : ℝ) with t | t
        · exact .inl ⟨q, ⟨a, t⟩, r⟩
        · exact .inr ⟨q, ⟨t, c⟩, r⟩
      · rintro (⟨q, ⟨a, c⟩, r⟩ | ⟨q, ⟨a, c⟩, r⟩)
        · exact ⟨q, ⟨a, c.trans v⟩, r⟩
        · exact ⟨q, ⟨u.trans_lt a, c⟩, r⟩
    · exact fun p m => (Box.mem_set.1 m).2.1.2
    · exact fun p m => (Box.mem_set.1 m).2.1.1
  · refine ⟨_, _, rfl, ⟨h1, h2, by dsimp; linarith⟩, ⟨h1, h2, by dsimp; linarith⟩, key 2 (((b.lo.2.2 + b.hi.2.2) / 2 : ℚ) : ℝ) ?_ ?_ ?_⟩
    · have u : (b.lo.2.2 : ℝ) ≤ ((b.lo.2.2 + b.hi.2.2) / 2 : ℚ) := by exact_mod_cast (by linarith : b.lo.2.2 ≤ (b.lo.2.2 + b.hi.2.2) / 2)
      have v : (((b.lo.2.2 + b.hi.2.2) / 2 : ℚ) : ℝ) ≤ b.hi.2.2 := by exact_mod_cast (by linarith : (b.lo.2.2 + b.hi.2.2) / 2 ≤ b.hi.2.2)
      ext p; simp only [Set.mem_union, Box.mem_set]
      constructor
      · rintro ⟨q, r, a, c⟩
        rcases le_or_gt (p 2) (((b.lo.2.2 + b.hi.2.2) / 2 : ℚ) : ℝ) with t | t
        · exact .inl ⟨q, r, a, t⟩
        · exact .inr ⟨q, r, t, c⟩
      · rintro (⟨q, r, a, c⟩ | ⟨q, r, a, c⟩)
        · exact ⟨q, r, a, c.trans v⟩
        · exact ⟨q, r, u.trans_lt a, c⟩
    · exact fun p m => (Box.mem_set.1 m).2.2.2
    · exact fun p m => (Box.mem_set.1 m).2.2.1

/-- **The volume of what of any recipe is in a box lies between the two numbers the kernel gives.** -/
theorem bounds_spec : ∀ (n : ℕ) {s : Solid} {b : Box}, s.Fit → b.Right → 0 ≤ (bounds n s b).1 ∧ 0 ≤ (bounds n s b).2 ∧
    ENNReal.ofReal (bounds n s b).1 ≤ volume (s.body ∩ b.set) ∧ volume (s.body ∩ b.set) ≤ ENNReal.ofReal (bounds n s b).2 := by
  intro n
  induction n with
  | zero =>
    intro s b hs hb
    have v := Box.volume_spec hb; have v0 := Box.volume_nonneg hb
    have o := fun (p : R3) (m : p ∈ b.set) => over_spec (Box.holds m) hs
    unfold bounds
    rcases e : allOver b.ivs s with (_ | _) | t <;> simp only [e] at o ⊢
    · have z : s.body ∩ b.set = ∅ := Set.eq_empty_of_forall_notMem fun p m => by simpa using (o p m.2).1 m.1
      simp [z]
    · have z : s.body ∩ b.set = b.set := Set.inter_eq_right.2 fun p m => (o p m).2 trivial
      rw [z, v]; exact ⟨v0, v0, le_rfl, le_rfl⟩
    · exact ⟨le_rfl, v0, by simp, (measure_mono Set.inter_subset_right).trans v.le⟩
  | succ n ih =>
    intro s b hs hb
    have v := Box.volume_spec hb; have v0 := Box.volume_nonneg hb
    have o := fun (p : R3) (m : p ∈ b.set) => over_spec (Box.holds m) hs
    unfold bounds
    rcases e : allOver b.ivs s with (_ | _) | t <;> simp only [e] at o ⊢
    · have z : s.body ∩ b.set = ∅ := Set.eq_empty_of_forall_notMem fun p m => by simpa using (o p m.2).1 m.1
      simp [z]
    · have z : s.body ∩ b.set = b.set := Set.inter_eq_right.2 fun p m => (o p m).2 trivial
      rw [z, v]; exact ⟨v0, v0, le_rfl, le_rfl⟩
    · obtain ⟨x, y, f, hx, hy, u, d⟩ := halves_spec hb
      have ht := allOver_fit hs e
      have z : s.body ∩ b.set = t.body ∩ b.set := Set.ext fun p =>
        ⟨fun m => ⟨(o p m.2).1.1 m.1, m.2⟩, fun m => ⟨(o p m.2).1.2 m.1, m.2⟩⟩
      obtain ⟨x1, x2, x3, x4⟩ := ih ht hx
      obtain ⟨y1, y2, y3, y4⟩ := ih ht hy
      have w : volume (t.body ∩ b.set) = volume (t.body ∩ x.set) + volume (t.body ∩ y.set) := by
        rw [← measure_inter_add_sdiff (t.body ∩ b.set) x.measurable]
        congr 2
        · rw [u]; ext p; simp only [Set.mem_inter_iff, Set.mem_union]; tauto
        · rw [u]; ext p
          have k : p ∈ x.set → p ∉ y.set := fun a => Set.disjoint_left.1 d a
          simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_diff]; tauto
      rw [f, z, w]; dsimp only; push_cast
      refine ⟨add_nonneg x1 y1, add_nonneg x2 y2, ?_, ?_⟩
      · rw [ENNReal.ofReal_add (by exact_mod_cast x1) (by exact_mod_cast y1)]; exact add_le_add x3 y3
      · rw [ENNReal.ofReal_add (by exact_mod_cast x2) (by exact_mod_cast y2)]; exact add_le_add x4 y4

end Solid
end LeanKernel
