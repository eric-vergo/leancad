import Examples.DialTurn
import Proofs.Degrees
import Proofs.Similar
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# The positions of a dial

Each digit starts in a strip of width two on the positive x-axis. Move the strip out by
the number of positions, then rotate it. Distinct positions have disjoint strips, including
their edges. The result uses `Solid.points` of the placement made by the kernel.
-/

namespace LeanKernel.Dial

open Real

variable {n : ℕ}

/-- The part of the local face that can carry ink. The depth is unrestricted. -/
def cell (p : Space) : Prop := 0 ≤ p 0 ∧ |p 1| ≤ 1

/-- The angular position of the digit, in radians. -/
noncomputable def angle (k : Fin n) : ℝ := k.val * (2 * π / n)

/-- A point of the original mark in the dial's frame. -/
noncomputable def pose (k : Fin n) (p : Space) : Space :=
  WithLp.toLp 2 ![((n : ℝ) + p 0) * cos (angle k) - p 1 * sin (angle k),
    ((n : ℝ) + p 0) * sin (angle k) + p 1 * cos (angle k), p 2]

/-- The placement is exactly the image of the mark under the stated translation and rotation. -/
def Placed : Prop :=
  ∀ {n : ℕ} {k : Fin n} {s t : Solid}, s.Fit → place k s = .ok t →
    t.points = pose k '' s.points

/-- No two positions can put material from the strip at the same point. -/
def Separate : Prop :=
  ∀ {n : ℕ} {i j : Fin n} {p q : Space}, cell p → cell q → pose i p = pose j q → i = j

/-- The kernel checks the frame independently of the placed surfaces. A frame accepted for
an empty list of constraints can carry every recipe with no refused part. -/
def Accepts : Prop :=
  ∀ {n : ℕ} {k : Fin n} {s : Solid}, s.no = none →
    (place k (.prim [] none)).toOption.isSome → ∃ t, place k s = .ok t

/-! ## Geometry of the strips -/

theorem pose_x (k : Fin n) (p : Space) :
    pose k p 0 = (n + p 0) * cos (angle k) - p 1 * sin (angle k) := rfl

theorem pose_y (k : Fin n) (p : Space) :
    pose k p 1 = (n + p 0) * sin (angle k) + p 1 * cos (angle k) := rfl

theorem pose_z (k : Fin n) (p : Space) : pose k p 2 = p 2 := rfl

/-- Turning about the axis preserves squared distance from it. -/
theorem pose_radius (k : Fin n) (p : Space) :
    (pose k p 0) ^ 2 + (pose k p 1) ^ 2 = ((n : ℝ) + p 0) ^ 2 + (p 1) ^ 2 := by
  rw [pose_x, pose_y]
  linear_combination (((n : ℝ) + p 0) ^ 2 + (p 1) ^ 2) * sin_sq_add_cos_sq (angle k)

/-- Coordinate along the tangent to the dial at angle `a`. -/
private noncomputable def tangent (a : ℝ) (p : Space) := p 1 * cos a - p 0 * sin a

private theorem tangent_pose (k : Fin n) (p : Space) (a : ℝ) :
    tangent a (pose k p) = (n + p 0) * sin (angle k - a) + p 1 * cos (angle k - a) := by
  rw [tangent, pose_x, pose_y, sin_sub, cos_sub]
  ring

/-- A point in a known strip has unique local coordinates. -/
theorem pose_injective (k : Fin n) : Function.Injective (pose k) := by
  intro p q he
  have hy := congrArg (tangent (angle k)) he
  have hx := congrArg (tangent (angle k - π / 2)) he
  simp only [tangent_pose, sub_self, sin_zero, cos_zero, mul_zero, zero_add, mul_one] at hy
  simp only [tangent_pose, sub_sub_cancel, sin_pi_div_two, cos_pi_div_two, mul_zero, add_zero,
    mul_one, add_right_inj] at hx
  have hz := congrArg (fun v : Space => v 2) he
  ext i
  fin_cases i
  · exact hx
  · exact hy
  · exact hz

/-- Jordan's inequality on the half angle from either end of a half revolution. -/
private theorem margin {i j : Fin n} (h : i < j) :
    2 ≤ (n : ℝ) * sin ((angle j - angle i) / 2) := by
  have hn : 0 < (n : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt i.isLt
  have lo : (i.val : ℝ) + 1 ≤ j.val := by
    exact_mod_cast Nat.succ_le_of_lt (show i.val < j.val from h)
  have hi : (j.val : ℝ) + 1 ≤ n := by exact_mod_cast Nat.succ_le_of_lt j.isLt
  have left : π / n ≤ (angle j - angle i) / 2 := by
    unfold angle
    field_simp
    nlinarith [mul_nonneg (sub_nonneg.mpr lo) pi_pos.le]
  have right : π / n ≤ π - (angle j - angle i) / 2 := by
    unfold angle
    field_simp
    nlinarith [mul_nonneg (sub_nonneg.mpr hi) pi_pos.le,
      mul_nonneg (Nat.cast_nonneg (α := ℝ) i.val) pi_pos.le]
  have bound (a : ℝ) (ha : π / n ≤ a) (hb : a ≤ π / 2) : 2 ≤ (n : ℝ) * sin a := by
    calc
      _ = (n : ℝ) * (2 / π * (π / n)) := by field_simp
      _ ≤ (n : ℝ) * (2 / π * a) := by gcongr
      _ ≤ (n : ℝ) * sin a := by
        exact mul_le_mul_of_nonneg_left (mul_le_sin (le_trans (by positivity) ha) hb) hn.le
  by_cases half : (angle j - angle i) / 2 ≤ π / 2
  · exact bound _ left half
  · simpa only [sin_pi_sub] using bound _ right (by linarith)

/-- In the direction tangent at the midpoint between two stations, their strips are apart. -/
private theorem apart {i j : Fin n} {p q : Space} (h : i < j) (hp : cell p) (hq : cell q) :
    pose i p ≠ pose j q := by
  intro he
  let a := (angle j - angle i) / 2
  let mid := (angle i + angle j) / 2
  have ei : angle i - mid = -a := by unfold mid a; ring
  have ej : angle j - mid = a := by unfold mid a; ring
  have same := congrArg (tangent mid) he
  rw [tangent_pose, tangent_pose, ei, ej, sin_neg, cos_neg] at same
  have gap : 2 ≤ (n : ℝ) * sin a := margin h
  have pos : 0 ≤ sin a := by
    by_contra! neg
    exact (not_lt_of_ge (le_trans (by norm_num : (0 : ℝ) ≤ 2) gap))
      (mul_neg_of_pos_of_neg (by exact_mod_cast Nat.zero_lt_of_lt i.isLt) neg)
  have bound (r : Space) (hr : cell r) : |r 1 * cos a| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_mul hr.2 (abs_cos_le_one _) (abs_nonneg _) zero_le_one).trans (by norm_num)
  linarith [mul_nonneg hp.1 pos, mul_nonneg hq.1 pos, (abs_le.mp (bound p hp)).2,
    (abs_le.mp (bound q hq)).1]

/-- The strips, including their edges, are disjoint across all distinct positions. -/
theorem separated {i j : Fin n} {p q : Space} (hp : cell p) (hq : cell q)
    (he : pose i p = pose j q) : i = j := by
  rcases lt_trichotomy i j with lt | eq | gt
  · exact (apart lt hp hq he).elim
  · exact eq
  · exact (apart gt hq hp he.symm).elim

/-! ## The kernel frame -/

private theorem pitch_turn {k : Fin n} {pitch : Surd × Surd}
    (h : rooted (360 / (n : ℚ)) = some pitch) :
    Val.IsTurn cos sin (Val.power false pitch k.val) (angle k) := by
  have e : ((↑(360 / (n : ℚ)) : ℝ) * π / 180) = 2 * π / n := by
    push_cast
    ring
  have hv := rooted_spec h
  rw [e] at hv
  exact Val.power_spec Val.law_round k.val hv

private theorem points_turn {k : Fin n} {s t : Solid} (hs : s.Fit) (c d : Surd)
    (turn : Val.IsTurn cos sin (c, d) (angle k))
    (h : s.placed (vec (Surd.ofRat n * c) (Surd.ofRat n * d) 0)
      (vec c d 0) (vec (-d) c 0) (vec 0 0 1) = .ok t) :
    t.points = pose k '' s.points := by
  obtain ⟨hc, hd, vc, vd⟩ := turn
  change c.Fit at hc
  change d.Fit at hd
  change c.val = _ at vc
  change d.val = _ at vd
  have hr := Surd.fit_ofRat (n : ℚ)
  have z : (0 : Surd).Fit := Surd.fit_ofRat 0
  have o : (1 : Surd).Fit := Surd.fit_ofRat 1
  obtain ⟨U, r, map, image⟩ := exists_scaling_of_placed hs
    (o := vec (Surd.ofRat n * c) (Surd.ofRat n * d) 0)
    (i := vec c d 0) (j := vec (-d) c 0) (k := vec 0 0 1)
    ⟨(Surd.mul_fit hr hc).1, (Surd.mul_fit hr hd).1, z⟩
    ⟨hc, hd, z⟩ ⟨(Surd.neg_fit hd).1, hc, z⟩ ⟨z, z, o⟩ h
  rw [image]
  congr 1
  funext p
  rw [map]
  ext i
  fin_cases i <;> simp [V3.toSpace, vec, pose, Surd.val_ofRat, Surd.val_neg, Surd.val_one,
    Surd.val_nil, Surd.val_mul hr.real hc.real, Surd.val_mul hr.real hd.real, vc, vd] <;> ring

/-- The exact rotation of each point gives precisely the material of the placed recipe. -/
theorem place_points {k : Fin n} {s t : Solid} (hs : s.Fit) (h : place k s = .ok t) :
    t.points = pose k '' s.points := by
  unfold place at h
  split at h
  · contradiction
  · rename_i pitch hp
    exact points_turn hs _ _ (pitch_turn (k := k) hp) h

/-! ## Acceptance of placements -/

private theorem mapped_success (f : Surf → Surf) (g : Box → Box) (s : Solid)
    (hs : s.no = none) : ∃ t, s.mapped (fun x => .ok (f x, false)) g = .ok t := by
  induction s with
  | prim sides b =>
    have e : List.mapM
        (fun x : Surf × Bool => (Except.ok (f x.1, x.2) : Res (Surf × Bool))) sides =
        .ok (sides.map fun x => (f x.1, x.2)) := List.mapM_pure
    simp [Solid.mapped, e]
  | refused why => cases hs
  | note n s ih =>
    obtain ⟨t, ht⟩ := ih hs
    rw [Solid.mapped, ht]
    exact ⟨_, rfl⟩
  | union a b iha ihb | inter a b iha ihb | diff a b iha ihb =>
    have hab : a.no = none ∧ b.no = none := by
      change (a.no <|> b.no) = none at hs
      cases h : a.no <;> simp_all
    obtain ⟨u, hu⟩ := iha hab.1
    obtain ⟨v, hv⟩ := ihb hab.2
    rw [Solid.mapped, hu, hv]
    exact ⟨_, rfl⟩

private theorem frame_accepts (s : Solid) (o i j k : P3) (hs : s.no = none)
    (h : ((Solid.prim [] none).placed o i j k).toOption.isSome) :
    ∃ t, s.placed o i j k = .ok t := by
  unfold Solid.placed at h ⊢
  simp only [bind, Except.bind] at h ⊢
  split_ifs at h ⊢
  all_goals try contradiction
  split at h
  · contradiction
  · exact mapped_success _ _ _ hs

/-- Once a frame passes, the same placement succeeds on any recipe without a refusal. -/
theorem place_success {k : Fin n} {s : Solid} (hs : s.no = none)
    (hk : (place k (.prim [] none)).toOption.isSome) : ∃ t, place k s = .ok t := by
  unfold place at hk ⊢
  cases h : rooted (360 / (n : ℚ)) <;> rw [h] at hk
  · contradiction
  · exact frame_accepts _ _ _ _ _ hs hk

/-- Both binary positions admit exact placement. -/
theorem binary_frames : ∀ k : Fin 2, (place k (.prim [] none)).toOption.isSome := by
  decide +kernel

/-- All ten decimal positions admit exact placement. -/
theorem decimal_frames : ∀ k : Fin 10, (place k (.prim [] none)).toOption.isSome := by
  decide +kernel

theorem separate_holds : Separate := @separated

theorem placed_holds : Placed := @place_points

theorem accepts_holds : Accepts := @place_success

end LeanKernel.Dial
