import Proofs.Crosses

/-!
# Planes through three of a set of points

Take finitely many points of space that are not all in one plane, and a point that some plane separates from them.
In this file we prove that a plane through three of the points separates it from them too: all the points are on one
side of that plane, and the point is strictly on the other side. So the half-spaces of such planes, each taken on the
side of the points, have no point in common outside the convex hull of the points.

The proof turns the separating plane about the points it passes through. Each turn keeps the points on one side and
the outer point on the other, and stops at one point more.

## Main statements

* `LeanKernel.exists_pivot`: among functions that are at most zero on a list, a step along a second function reaches
  a new zero.
* `LeanKernel.exists_facet`: a point beyond a plane of the points is beyond a plane through three of them.

## Tags

convex hull, supporting plane, facet, separation
-/

namespace LeanKernel

/-- Let `φ` be at most zero on a list, and let `ψ` be positive somewhere on it. Then for some `t ≥ 0` the function
`φ + t ψ` is at most zero on the list, and zero at an element where `ψ` is positive. -/
theorem exists_pivot {α : Type*} {l : List α} {φ ψ : α → ℝ} (h : ∀ x ∈ l, φ x ≤ 0) (k : ∃ x ∈ l, 0 < ψ x) :
    ∃ t : ℝ, 0 ≤ t ∧ (∀ x ∈ l, φ x + t * ψ x ≤ 0) ∧ ∃ x ∈ l, 0 < ψ x ∧ φ x + t * ψ x = 0 := by
  have fin : {x | x ∈ l ∧ 0 < ψ x}.Finite := l.finite_toSet.subset fun x hx => hx.1
  obtain ⟨x₀, hx₀⟩ := k
  obtain ⟨a, ⟨al, ap⟩, amin⟩ := Set.exists_min_image _ (fun x => -φ x / ψ x) fin ⟨x₀, hx₀⟩
  have t0 : 0 ≤ -φ a / ψ a := div_nonneg (neg_nonneg.2 (h a al)) ap.le
  refine ⟨-φ a / ψ a, t0, fun x xl => ?_, a, al, ap, ?_⟩
  · rcases le_or_gt (ψ x) 0 with n | p
    · nlinarith [h x xl, mul_nonneg t0 (neg_nonneg.2 n)]
    · have := (le_div_iff₀ p).1 (amin x ⟨xl, p⟩)
      linarith
  · field_simp
    ring

/-- A vector perpendicular to three vectors that span space is zero. -/
theorem eq_zero_of_dot_eq_zero {a b c m : V3 ℝ} (h : a.dot (b.cross c) ≠ 0) (ha : m.dot a = 0) (hb : m.dot b = 0)
    (hc : m.dot c = 0) : m.x = 0 ∧ m.y = 0 ∧ m.z = 0 := by
  simp only [V3.dot, V3.cross] at h ha hb hc
  refine ⟨?_, ?_, ?_⟩ <;> refine (mul_eq_zero.1 ?_).resolve_left h
  · linear_combination (b.y * c.z - b.z * c.y) * ha + (c.y * a.z - c.z * a.y) * hb + (a.y * b.z - a.z * b.y) * hc
  · linear_combination (b.z * c.x - b.x * c.z) * ha + (c.z * a.x - c.x * a.z) * hb + (a.z * b.x - a.x * b.z) * hc
  · linear_combination (b.x * c.y - b.y * c.x) * ha + (c.x * a.y - c.y * a.x) * hb + (a.x * b.y - a.y * b.x) * hc

/-- A vector is split along two vectors and their cross product. -/
theorem cross_dot_split (a b n v : V3 ℝ) :
    (a.cross b).dot (a.cross b) * n.dot v = n.dot a * (b.cross (a.cross b)).dot v +
      n.dot b * ((a.cross b).cross a).dot v + n.dot (a.cross b) * (a.cross b).dot v := by
  simp only [V3.dot, V3.cross]
  ring

/-- The plane through `p`, `q` and `r`, taken from `q`, is the plane taken from `p` with its normal reversed. -/
theorem facet_swap (p q r x : V3 ℝ) :
    ((p - q).cross (r - q)).dot (x - q) = -((q - p).cross (r - p)).dot (x - p) := by
  simp only [V3.dot, V3.cross, sub_x, sub_y, sub_z]
  ring

/-- Let no plane hold all the points of `P`, and let `y` be a point strictly beyond a plane that has all of `P` on
one side. Then three points `p`, `q` and `r` of `P` span a plane, with normal `(q - p) × (r - p)`, that has all of `P`
on one side and `y` strictly on the other. -/
theorem exists_facet {P : List (V3 ℝ)} {n y : V3 ℝ} {d : ℝ}
    (nf : ∀ m c : V3 ℝ, (∀ x ∈ P, m.dot (x - c) = 0) → m.x = 0 ∧ m.y = 0 ∧ m.z = 0)
    (below : ∀ x ∈ P, n.dot x ≤ d) (above : d < n.dot y) :
    ∃ p ∈ P, ∃ q ∈ P, ∃ r ∈ P, ((q - p).cross (r - p)).dot ((q - p).cross (r - p)) ≠ 0 ∧
      ((∀ x ∈ P, ((q - p).cross (r - p)).dot (x - p) ≤ 0) ∧ 0 < ((q - p).cross (r - p)).dot (y - p) ∨
        (∀ x ∈ P, 0 ≤ ((q - p).cross (r - p)).dot (x - p)) ∧ ((q - p).cross (r - p)).dot (y - p) < 0) := by
  -- The plane is moved until it passes through a point `p`.
  have ne : ∃ x, x ∈ P := by
    by_contra e
    exact one_ne_zero (nf ⟨1, 0, 0⟩ ⟨0, 0, 0⟩ fun x hx => absurd ⟨x, hx⟩ e).1
  obtain ⟨p, hp, pmax⟩ := Set.exists_max_image {x | x ∈ P} (fun x => n.dot x) P.finite_toSet ne
  have dsub : ∀ a b c : V3 ℝ, a.dot (b - c) = a.dot b - a.dot c := fun a b c => by
    simp only [V3.dot, sub_x, sub_y, sub_z]; ring
  have A1 : ∀ x ∈ P, n.dot (x - p) ≤ 0 := fun x hx => by rw [dsub]; linarith [pmax x hx]
  have A2 : 0 < n.dot (y - p) := by rw [dsub]; linarith [below p hp]
  clear below above pmax
  -- It is turned about `p`, with `y - p` fixed, until it passes through a second point `q`.
  obtain ⟨n, q, hq, B1, B2, B3, B4⟩ : ∃ n q : V3 ℝ, q ∈ P ∧ (∀ x ∈ P, n.dot (x - p) ≤ 0) ∧ 0 < n.dot (y - p) ∧
      n.dot (q - p) = 0 ∧ (q - p).dot (q - p) ≠ 0 := by
    obtain ⟨m, mu, x₀, hx₀, mx₀⟩ : ∃ m : V3 ℝ, m.dot (y - p) = 0 ∧ ∃ x ∈ P, 0 < m.dot (x - p) := by
      by_contra hc
      push Not at hc
      have z : ∀ a b c : ℝ, (⟨a, b, c⟩ : V3 ℝ).dot (y - p) = 0 → a = 0 ∧ b = 0 ∧ c = 0 := fun a b c e =>
        nf ⟨a, b, c⟩ p fun x hx => le_antisymm (hc ⟨a, b, c⟩ e x hx) (by
          have := hc ⟨-a, -b, -c⟩ (by simp only [V3.dot] at e ⊢; linarith) x hx
          simp only [V3.dot] at this ⊢; linarith)
      have z1 := z 0 (y - p).z (-(y - p).y) (by simp only [V3.dot]; ring)
      have z2 := z (-(y - p).z) 0 (y - p).x (by simp only [V3.dot]; ring)
      simp only [V3.dot] at A2
      rw [z1.2.1, z2.2.2, neg_eq_zero.1 z1.2.2] at A2
      simp at A2
    obtain ⟨t, -, le, q, hq, mq, eq⟩ := exists_pivot (φ := fun x => n.dot (x - p)) (ψ := fun x => m.dot (x - p)) A1
      ⟨x₀, hx₀, mx₀⟩
    have e : ∀ v : V3 ℝ, (⟨n.x + t * m.x, n.y + t * m.y, n.z + t * m.z⟩ : V3 ℝ).dot v = n.dot v + t * m.dot v :=
      fun v => by simp only [V3.dot]; ring
    refine ⟨⟨n.x + t * m.x, n.y + t * m.y, n.z + t * m.z⟩, q, hq, fun x hx => by rw [e]; exact le x hx,
      by rw [e, mu]; linarith, by rw [e]; exact eq, fun z => ?_⟩
    obtain ⟨zx, zy, zz⟩ := dot_self.1 z
    simp only [V3.dot, zx, zy, zz] at mq
    simp at mq
  clear A1 A2
  -- It is turned about the line through `p` and `q`, with `y` fixed, until it passes through a third point `r`.
  obtain ⟨n, r, hr, C1, C2, C3, C4, C5⟩ : ∃ n r : V3 ℝ, r ∈ P ∧ (∀ x ∈ P, n.dot (x - p) ≤ 0) ∧ 0 < n.dot (y - p) ∧
      n.dot (q - p) = 0 ∧ n.dot (r - p) = 0 ∧ ((q - p).cross (r - p)).dot ((q - p).cross (r - p)) ≠ 0 := by
    obtain ⟨m, mq, my, mr, x₀, hx₀, mx₀⟩ : ∃ m : V3 ℝ, m.dot (q - p) = 0 ∧ m.dot (y - p) = 0 ∧
        (∀ r : V3 ℝ, m.dot (r - p) ≠ 0 → ((q - p).cross (r - p)).dot ((q - p).cross (r - p)) ≠ 0) ∧
        ∃ x ∈ P, 0 < m.dot (x - p) := by
      have perp : ∀ s : ℝ, (((q - p).cross (y - p)).smul s).dot (q - p) = 0 ∧
          (((q - p).cross (y - p)).smul s).dot (y - p) = 0 ∧ ∀ r : V3 ℝ,
            (((q - p).cross (y - p)).smul s).dot (r - p) ≠ 0 →
              ((q - p).cross (r - p)).dot ((q - p).cross (r - p)) ≠ 0 := fun s => by
        refine ⟨by simp only [V3.dot, V3.cross, V3.smul]; ring, by simp only [V3.dot, V3.cross, V3.smul]; ring,
          fun r h z => h ?_⟩
        obtain ⟨zx, zy, zz⟩ := dot_self.1 z
        simp only [V3.cross] at zx zy zz
        simp only [V3.dot, V3.cross, V3.smul]
        linear_combination (-s * (y - p).x) * zx + (-s * (y - p).y) * zy + (-s * (y - p).z) * zz
      by_cases hz : ∀ x ∈ P, ((q - p).cross (y - p)).dot (x - p) = 0
      · -- Else all the points are in the plane through `p`, `q` and `y`, or `y` is on the line through `p` and `q`.
        obtain ⟨zx, zy, zz⟩ := nf _ p hz
        simp only [V3.cross] at zx zy zz
        have : (q - p).dot (q - p) * n.dot (y - p) = (y - p).dot (q - p) * n.dot (q - p) := by
          simp only [V3.dot]
          linear_combination (n.z * (q - p).y - n.y * (q - p).z) * zx + (n.x * (q - p).z - n.z * (q - p).x) * zy +
            (n.y * (q - p).x - n.x * (q - p).y) * zz
        rw [B3, mul_zero] at this
        exact absurd (mul_eq_zero.1 this) (not_or.2 ⟨B4, B2.ne'⟩)
      · push Not at hz
        obtain ⟨x₀, hx₀, k⟩ := hz
        rcases lt_or_gt_of_ne k with l | g
        · exact ⟨_, (perp (-1)).1, (perp (-1)).2.1, (perp (-1)).2.2, x₀, hx₀, by
            simp only [V3.dot, V3.smul] at l ⊢; linarith⟩
        · exact ⟨_, (perp 1).1, (perp 1).2.1, (perp 1).2.2, x₀, hx₀, by
            simp only [V3.dot, V3.smul] at g ⊢; linarith⟩
    obtain ⟨t, -, le, r, hr, mr', eq⟩ := exists_pivot (φ := fun x => n.dot (x - p)) (ψ := fun x => m.dot (x - p)) B1
      ⟨x₀, hx₀, mx₀⟩
    have e : ∀ v : V3 ℝ, (⟨n.x + t * m.x, n.y + t * m.y, n.z + t * m.z⟩ : V3 ℝ).dot v = n.dot v + t * m.dot v :=
      fun v => by simp only [V3.dot]; ring
    exact ⟨⟨n.x + t * m.x, n.y + t * m.y, n.z + t * m.z⟩, r, hr, fun x hx => by rw [e]; exact le x hx,
      by rw [e, my]; linarith, by rw [e, B3, mq]; ring, by rw [e]; exact eq, mr r mr'.ne'⟩
  -- The plane now passes through three points, and its normal is along `(q - p) × (r - p)`.
  refine ⟨p, hp, q, hq, r, hr, C5, ?_⟩
  have split : ∀ v : V3 ℝ, ((q - p).cross (r - p)).dot ((q - p).cross (r - p)) * n.dot v =
      n.dot ((q - p).cross (r - p)) * ((q - p).cross (r - p)).dot v := fun v => by
    rw [cross_dot_split, C3, C4]; ring
  have pos : 0 < ((q - p).cross (r - p)).dot ((q - p).cross (r - p)) :=
    lt_of_le_of_ne (add_nonneg (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) (mul_self_nonneg _)) C5.symm
  have hy := split (y - p)
  rcases lt_trichotomy (n.dot ((q - p).cross (r - p))) 0 with l | z | g
  · refine .inr ⟨fun x hx => ?_, ?_⟩
    · have := split (x - p)
      nlinarith [mul_nonpos_of_nonneg_of_nonpos pos.le (C1 x hx)]
    · nlinarith [mul_pos pos C2]
  · rw [z, zero_mul] at hy
    exact absurd (mul_eq_zero.1 hy) (not_or.2 ⟨pos.ne', C2.ne'⟩)
  · refine .inl ⟨fun x hx => ?_, ?_⟩
    · have := split (x - p)
      nlinarith [mul_nonpos_of_nonneg_of_nonpos pos.le (C1 x hx)]
    · nlinarith [mul_pos pos C2]

end LeanKernel
