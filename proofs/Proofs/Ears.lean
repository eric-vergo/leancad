import Proofs.Arches

/-!
# Cutting ears off an outline that touches itself

The chords of an outline with curved sides make a polygon that can touch itself: a corner can lie on the chord of an
arc. In this file we prove that where the kernel cuts ears off such a polygon (`Solid.earParts`), what is left has no
negative winding number if the polygon had none.

What we ask of the polygon is `Room` beside each of its sides: near each inner point of a side, one of the two sides of
its line is free of the polygon. The cap of an arc gives this room beside its chord. Two sides that have room do not
cross, so no side enters an ear. We show that the polygon keeps this property as an ear is cut off.

## Main definitions

* `LeanKernel.Planar.Room`: a side of the segment between two points is free of a set.

## Main statements

* `LeanKernel.Planar.Room.not_enter`: no side enters an ear.
* `LeanKernel.Planar.Room.across_ear`: a side keeps its room when the ear is cut off.

## Tags

ear clipping, weakly simple polygon, winding number
-/

open Set Filter Topology

namespace LeanKernel.Planar

/-- Near each inner point of the segment from `p` to `q`, one side of its line is free of `K`. -/
def Room (p q : ℝ × ℝ) (K : Set (ℝ × ℝ)) : Prop := ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
  ∀ y ∈ openSegment ℝ p q, ∀ᶠ z in 𝓝 y, 0 < σ * cross2 p q z → z ∉ K

/-- The points strictly inside a triangle. -/
def core (a b c : ℝ × ℝ) : Set (ℝ × ℝ) := {x | 0 < cross2 a b x ∧ 0 < cross2 b c x ∧ 0 < cross2 c a x}

/-- The points of a triangle, its sides included. -/
def tri (a b c : ℝ × ℝ) : Set (ℝ × ℝ) := {x | 0 ≤ cross2 a b x ∧ 0 ≤ cross2 b c x ∧ 0 ≤ cross2 c a x}

theorem cross2_swap (p q z : ℝ × ℝ) : cross2 q p z = -cross2 p q z := by simp only [cross2]; ring

theorem Room.symm {p q : ℝ × ℝ} {K : Set (ℝ × ℝ)} (h : Room p q K) : Room q p K := by
  obtain ⟨σ, s, h⟩ := h
  refine ⟨-σ, by rcases s with rfl | rfl <;> simp, fun y hy => ?_⟩
  rw [openSegment_symm] at hy
  refine (h y hy).mono fun z hz k => hz ?_
  rw [cross2_swap] at k
  linarith

theorem Room.mono {p q : ℝ × ℝ} {K L : Set (ℝ × ℝ)} (h : Room p q K) (k : L ⊆ K) : Room p q L := by
  obtain ⟨σ, s, h⟩ := h
  exact ⟨σ, s, fun y hy => (h y hy).mono fun z hz r m => hz r (k m)⟩

/-- Along a segment that leaves the line through `p` and `q` for one side, there are points on that side near its
start. -/
theorem frequently_leave {p q y e : ℝ × ℝ} (h0 : cross2 p q y = 0) {σ : ℝ} (h1 : 0 < σ * cross2 p q e) :
    ∃ᶠ z in 𝓝 y, 0 < σ * cross2 p q z ∧ z ∈ segment ℝ y e := by
  have c : Tendsto (fun t : ℝ => y + t • (e - y)) (𝓝[>] 0) (𝓝 y) :=
    (Continuous.tendsto' (by fun_prop) 0 y (by simp)).mono_left nhdsWithin_le_nhds
  refine c.frequently (Eventually.frequently ?_)
  filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
  refine ⟨?_, segment_eq_image' ℝ y e ▸ ⟨t, ⟨ht.1.le, ht.2⟩, rfl⟩⟩
  rw [cross2_step, h0]
  nlinarith [mul_pos ht.1 h1]

/-- A segment through a line at an inner point, not along it, has points near there on each side of the line. -/
theorem frequently_pass {a b p q x y : ℝ × ℝ} (hy : y ∈ openSegment ℝ p q) (h0 : cross2 a b y = 0)
    (hx : x ∈ segment ℝ p q) (h1 : cross2 a b x ≠ 0) {σ : ℝ} (s : σ ≠ 0) :
    ∃ᶠ z in 𝓝 y, 0 < σ * cross2 a b z ∧ z ∈ segment ℝ p q := by
  have cv := convex_segment (𝕜 := ℝ) p q
  -- One of the two ends is on the side asked for.
  obtain ⟨u, v, u0, v0, uv, rfl⟩ := hy
  have e : cross2 a b (u • p + v • q) = u * cross2 a b p + v * cross2 a b q := by
    simp only [cross2, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    linear_combination ((b.1 - a.1) * a.2 - (b.2 - a.2) * a.1) * uv
  have ne : cross2 a b p ≠ 0 ∨ cross2 a b q ≠ 0 := by
    by_contra n
    push Not at n
    obtain ⟨u', v', _, _, uv', rfl⟩ := hx
    refine h1 ?_
    have : cross2 a b (u' • p + v' • q) = u' * cross2 a b p + v' * cross2 a b q := by
      simp only [cross2, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      linear_combination ((b.1 - a.1) * a.2 - (b.2 - a.2) * a.1) * uv'
    rw [this, n.1, n.2]; ring
  have ym : u • p + v • q ∈ segment ℝ p q := ⟨u, v, u0.le, v0.le, uv, rfl⟩
  have z : u * (σ * cross2 a b p) + v * (σ * cross2 a b q) = 0 := by rw [e] at h0; linear_combination σ * h0
  have side : 0 < σ * cross2 a b p ∨ 0 < σ * cross2 a b q := by
    by_contra n
    push Not at n
    have n1 := mul_nonneg u0.le (neg_nonneg.2 n.1)
    have n2 := mul_nonneg v0.le (neg_nonneg.2 n.2)
    have e1 : u * (σ * cross2 a b p) = 0 := by linarith
    have e2 : v * (σ * cross2 a b q) = 0 := by linarith
    simp only [mul_eq_zero, u0.ne', v0.ne', s, false_or] at e1 e2
    exact ne.elim (absurd e1) (absurd e2)
  rcases side with k | k
  · exact (frequently_leave h0 k).mono fun z hz => ⟨hz.1, cv.segment_subset ym (left_mem_segment ..) hz.2⟩
  · exact (frequently_leave h0 k).mono fun z hz => ⟨hz.1, cv.segment_subset ym (right_mem_segment ..) hz.2⟩

theorem cross2_add_smul (a b y d : ℝ × ℝ) (t : ℝ) :
    cross2 a b (y + t • d) = cross2 a b y + t * ((b.1 - a.1) * d.2 - (b.2 - a.2) * d.1) := by
  simp only [cross2, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

/-- The value of a side's line at a point, from those at the corners of a triangle. -/
theorem cross2_bary (a b c x p q : ℝ × ℝ) : cross2 a b c * cross2 p q x =
    cross2 b c x * cross2 p q a + cross2 c a x * cross2 p q b + cross2 a b x * cross2 p q c := by
  simp only [cross2]; ring

theorem cross2_eq_zero_of_mem {p q x : ℝ × ℝ} (h : x ∈ segment ℝ p q) : cross2 p q x = 0 := by
  rw [segment_eq_image'] at h
  obtain ⟨t, -, rfl⟩ := h
  simp only [cross2, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
  ring

section Ear

variable {a b c p q : ℝ × ℝ} {K : Set (ℝ × ℝ)}

/-- No segment that has room enters an ear whose own two sides have room, if none of its ends is in the ear but for one
at `a` or `c`. -/
theorem Room.not_enter (W : 0 < cross2 a b c) (rab : Room a b K) (rbc : Room b c K) (r : Room p q K)
    (sab : segment ℝ a b ⊆ K) (sbc : segment ℝ b c ⊆ K) (spq : segment ℝ p q ⊆ K)
    (hp : p ∉ tri a b c) (hq : q ∉ tri a b c ∨ q = a ∨ q = c) {x : ℝ × ℝ} (hx : x ∈ segment ℝ p q)
    (hc : x ∈ core a b c) : False := by
  obtain ⟨x1, x2, x3⟩ := hc
  have zc : cross2 c a c = 0 := by simp only [cross2]; ring
  have za : cross2 c a a = 0 := by simp only [cross2]; ring
  have xm := hx
  have cv := convex_segment (𝕜 := ℝ) p q
  -- The segment leaves the ear through one of its two sides.
  obtain ⟨y, hy, y3, on⟩ : ∃ y ∈ openSegment ℝ p q, 0 < cross2 c a y ∧ (y ∈ segment ℝ a b ∨ y ∈ segment ℝ b c) := by
    have go : ∀ e, e ∈ segment ℝ p q → (e = p ∨ e = q) → e ∉ tri a b c → 0 ≤ cross2 c a e →
        ∃ y ∈ openSegment ℝ p q, 0 < cross2 c a y ∧ (y ∈ segment ℝ a b ∨ y ∈ segment ℝ b c) := by
      intro e me ee out e3
      obtain ⟨y, my, ne, on⟩ := exists_leave W x1 x2 x3.le e3 out
      have yx : y ≠ x := by
        rintro rfl
        rcases on with on | on
        · exact x1.ne' (cross2_eq_zero_of_mem on)
        · exact x2.ne' (cross2_eq_zero_of_mem on)
      have y3 : 0 < cross2 c a y := by
        rw [segment_eq_image'] at my
        obtain ⟨t, ⟨t0, t1⟩, rfl⟩ := my
        have t1 : t < 1 := lt_of_le_of_ne t1 fun k => ne (by simp [k])
        change 0 < cross2 c a (x + t • (e - x))
        rw [cross2_step]
        nlinarith [mul_nonneg t0 e3, mul_pos (sub_pos.2 t1) x3]
      have ym : y ∈ segment ℝ p q := cv.segment_subset hx me my
      refine ⟨y, ?_, y3, on⟩
      -- The other end is beyond `x`.
      obtain ⟨u, v, u0, v0, uv, rfl⟩ := mem_openSegment_of_ne_left_right yx.symm ne.symm my
      obtain ⟨u', v', u0', v0', uv', rfl⟩ := hx
      rcases ee with rfl | rfl
      · rcases eq_or_lt_of_le v0' with k | k
        · refine absurd ?_ ne
          obtain rfl : u' = 1 := by linarith
          rw [← k, zero_smul, add_zero, one_smul, ← add_smul, uv, one_smul]
        · exact ⟨u * u' + v, u * v', by positivity, by positivity, by linear_combination u * uv' + uv, by
            simp only [smul_add, add_smul, mul_smul]; abel⟩
      · rcases eq_or_lt_of_le u0' with k | k
        · refine absurd ?_ ne
          obtain rfl : v' = 1 := by linarith
          rw [← k, zero_smul, zero_add, one_smul, ← add_smul, uv, one_smul]
        · exact ⟨u * u', u * v' + v, by positivity, by positivity, by linear_combination u * uv' + uv, by
            simp only [smul_add, add_smul, mul_smul]; abel⟩
    rcases le_or_gt 0 (cross2 c a p) with k | k
    · exact go p (left_mem_segment ..) (.inl rfl) hp k
    · have k' : 0 < cross2 c a q := by
        obtain ⟨u, v, u0, v0, uv, rfl⟩ := hx
        have e : cross2 c a (u • p + v • q) = u * cross2 c a p + v * cross2 c a q := by
          simp only [cross2, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
          linear_combination ((a.1 - c.1) * c.2 - (a.2 - c.2) * c.1) * uv
        rw [e] at x3
        by_contra n
        nlinarith [mul_nonneg u0 (neg_nonneg.2 k.le), mul_nonneg v0 (neg_nonneg.2 (not_lt.1 n))]
      refine go q (right_mem_segment ..) (.inr rfl) (hq.resolve_right ?_) k'.le
      rintro (rfl | rfl)
      · exact k'.ne' za
      · exact k'.ne' zc
  have ya : y ≠ a := fun e => y3.ne' (e ▸ za)
  have yc : y ≠ c := fun e => y3.ne' (e ▸ zc)
  by_cases yb : y = b
  · -- Through the corner of the ear: its two sides are on the two sides of the segment.
    subst yb
    obtain ⟨σ, s, h⟩ := r
    have h := h y hy
    have y0 := cross2_eq_zero_of_mem (openSegment_subset_segment ℝ p q hy)
    have x0 := cross2_eq_zero_of_mem xm
    have B := cross2_bary a y c x p q
    rw [x0, y0, mul_zero, mul_zero, add_zero] at B
    have ne : cross2 p q a ≠ 0 := fun k => by
      rw [k, mul_zero, zero_add] at B
      have k' : cross2 p q c = 0 := (mul_eq_zero.1 B.symm).resolve_left x1.ne'
      have pq : p ≠ q := fun e => by
        rw [e, segment_same] at xm
        rw [e, openSegment_same] at hy
        obtain rfl := mem_singleton_iff.1 hy
        obtain rfl := mem_singleton_iff.1 xm
        exact x1.ne' (by simp only [cross2]; ring)
      exact W.ne' (cross2_eq_zero_of_line pq k y0 k')
    have two : 0 < σ * cross2 p q a ∨ 0 < σ * cross2 p q c := by
      by_contra n
      push Not at n
      have s0 : σ ≠ 0 := by rcases s with rfl | rfl <;> norm_num
      have n1 : σ * cross2 p q a < 0 := lt_of_le_of_ne n.1 (mul_ne_zero s0 ne)
      have B : 0 = cross2 y c x * (σ * cross2 p q a) + cross2 a y x * (σ * cross2 p q c) := by
        linear_combination σ * B
      nlinarith [mul_pos x2 (neg_pos.2 n1), mul_nonneg x1.le (neg_nonneg.2 n.2)]
    rcases two with k | k
    · obtain ⟨z, h1, h2, h3⟩ := (h.and_frequently (frequently_leave y0 k)).exists
      exact h1 h2 (sab (segment_symm ℝ y a ▸ h3))
    · obtain ⟨z, h1, h2, h3⟩ := (h.and_frequently (frequently_leave y0 k)).exists
      exact h1 h2 (sbc h3)
  · rcases on with on | on
    · obtain ⟨σ, s, h⟩ := rab
      obtain ⟨z, h1, h2, h3⟩ := ((h y (mem_openSegment_of_ne_left_right (Ne.symm ya) (Ne.symm yb) on)).and_frequently
        (frequently_pass hy (cross2_eq_zero_of_mem on) xm x1.ne' (σ := σ)
          (by rcases s with rfl | rfl <;> norm_num))).exists
      exact h1 h2 (spq h3)
    · obtain ⟨σ, s, h⟩ := rbc
      obtain ⟨z, h1, h2, h3⟩ := ((h y (mem_openSegment_of_ne_left_right (Ne.symm yb) (Ne.symm yc) on)).and_frequently
        (frequently_pass hy (cross2_eq_zero_of_mem on) xm x2.ne' (σ := σ)
          (by rcases s with rfl | rfl <;> norm_num))).exists
      exact h1 h2 (spq h3)

/-- The third side of an ear has room on the side of the ear, where the outline does not enter the ear. -/
theorem room_new (W : 0 < cross2 a b c) {L : Set (ℝ × ℝ)} (free : ∀ x ∈ L, x ∉ core a b c) :
    Room a c (L ∪ segment ℝ a c) := by
  refine ⟨-1, .inr rfl, fun y hy => ?_⟩
  have h1 : 0 < cross2 a b y ∧ 0 < cross2 b c y := by
    obtain ⟨u, v, u0, v0, uv, rfl⟩ := hy
    have e1 : cross2 a b (u • a + v • c) = v * cross2 a b c := by
      simp only [cross2, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      linear_combination ((b.1 - a.1) * a.2 - (b.2 - a.2) * a.1) * uv
    have e2 : cross2 b c (u • a + v • c) = u * cross2 a b c := by
      simp only [cross2, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      linear_combination ((c.1 - b.1) * b.2 - (c.2 - b.2) * b.1) * uv
    rw [e1, e2]
    exact ⟨mul_pos v0 W, mul_pos u0 W⟩
  have m : y ∈ {z | 0 < cross2 a b z} ∩ {z | 0 < cross2 b c z} := h1
  filter_upwards [((isOpen_lt continuous_const (continuous_cross2 a b)).inter
    (isOpen_lt continuous_const (continuous_cross2 b c))).mem_nhds m] with z hz k
  have k3 : 0 < cross2 c a z := by rw [cross2_swap]; linarith
  rintro (hL | hL)
  · exact free z hL ⟨hz.1, hz.2, k3⟩
  · rw [cross2_eq_zero_of_mem hL] at k
    simp at k

/-- The end of a segment that goes from one point through another lies beyond it, if it is not between the two. -/
theorem mem_openSegment_beyond {y b : ℝ × ℝ} (hy : y ∈ openSegment ℝ p q) (yb : b ≠ y) (h0 : cross2 p q b = 0)
    (op : p ∉ segment ℝ y b) (oq : q ∉ segment ℝ y b) : b ∈ openSegment ℝ p q := by
  have pq : p ≠ q := by
    rintro rfl
    rw [openSegment_same] at hy
    exact op (by rw [mem_singleton_iff.1 hy]; exact left_mem_segment ..)
  obtain ⟨u, v, u0, v0, uv, rfl⟩ := hy
  have d : 0 < (q.1 - p.1) * (q.1 - p.1) + (q.2 - p.2) * (q.2 - p.2) := by
    refine lt_of_le_of_ne (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) fun z => pq ?_
    have h1 := mul_self_nonneg (q.1 - p.1)
    have h2 := mul_self_nonneg (q.2 - p.2)
    have e1 := mul_self_eq_zero.1 (by linarith : (q.1 - p.1) * (q.1 - p.1) = 0)
    have e2 := mul_self_eq_zero.1 (by linarith : (q.2 - p.2) * (q.2 - p.2) = 0)
    exact Prod.ext (by linarith) (by linarith)
  obtain ⟨s, rfl⟩ : ∃ s : ℝ, b = p + s • (q - p) := by
    refine ⟨((b.1 - p.1) * (q.1 - p.1) + (b.2 - p.2) * (q.2 - p.2)) /
      ((q.1 - p.1) * (q.1 - p.1) + (q.2 - p.2) * (q.2 - p.2)), ?_⟩
    simp only [cross2] at h0
    refine Prod.ext ?_ ?_
    · simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_sub, smul_eq_mul]
      rw [div_mul_eq_mul_div, ← sub_eq_iff_eq_add', eq_div_iff d.ne']
      linear_combination (-(q.2 - p.2)) * h0
    · simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_sub, smul_eq_mul]
      rw [div_mul_eq_mul_div, ← sub_eq_iff_eq_add', eq_div_iff d.ne']
      linear_combination (q.1 - p.1) * h0
  have ey : u • p + v • q = p + v • (q - p) := by
    obtain rfl : u = 1 - v := by linarith
    simp only [smul_sub, sub_smul, one_smul]; abel
  rw [ey] at op oq
  have mem : ∀ r : ℝ, ∀ θ ∈ Icc (0 : ℝ) 1, r = v + θ * (s - v) → p + r • (q - p) ∈
      segment ℝ (p + v • (q - p)) (p + s • (q - p)) := fun r θ hθ e => by
    rw [segment_eq_image']
    refine ⟨θ, hθ, ?_⟩
    rw [e]
    simp only [add_smul, mul_smul, sub_smul, smul_sub, smul_add]; abel
  have s0 : 0 < s := by
    by_contra n
    have p1 : 0 < v - s := by linarith
    refine op ?_
    have := mem 0 (v / (v - s)) ⟨by positivity, (div_le_one p1).2 (by linarith)⟩ (by field_simp; ring)
    simpa using this
  have s1 : s < 1 := by
    by_contra n
    have p1 : 0 < s - v := by linarith
    refine oq ?_
    have := mem 1 ((1 - v) / (s - v)) ⟨div_nonneg (by linarith) p1.le, (div_le_one p1).2 (by linarith)⟩
      (by field_simp; ring)
    simpa using this
  exact ⟨1 - s, s, by linarith, s0, by ring, by simp only [smul_sub, sub_smul, one_smul]; abel⟩

/-- Near an inner point of a segment, the points along its line are on it. -/
theorem eventually_mem_segment {y : ℝ × ℝ} (hy : y ∈ openSegment ℝ p q) :
    ∀ᶠ t : ℝ in 𝓝 0, y + t • (q - p) ∈ segment ℝ p q := by
  rw [openSegment_eq_image'] at hy
  obtain ⟨θ, hθ, rfl⟩ := hy
  have m : ∀ᶠ t : ℝ in 𝓝 0, θ + t ∈ Icc (0 : ℝ) 1 := by
    have c : Tendsto (fun t : ℝ => θ + t) (𝓝 0) (𝓝 θ) := Continuous.tendsto' (by fun_prop) 0 θ (by simp)
    exact c.eventually (Icc_mem_nhds hθ.1 hθ.2)
  refine m.mono fun t ht => ?_
  rw [segment_eq_image']
  exact ⟨θ + t, ht, by simp only [add_smul]; abel⟩

/-- A segment enters an ear at an inner point `y` of the segment, where along it each side of the ear has `y` strictly on
its left or is passed there to its left. -/
private theorem enter {y : ℝ × ℝ} (hy : y ∈ openSegment ℝ p q) (e : ℝ)
    (h1 : 0 < cross2 a b y ∨ cross2 a b y = 0 ∧ 0 < e * ((b.1 - a.1) * (q.2 - p.2) - (b.2 - a.2) * (q.1 - p.1)))
    (h2 : 0 < cross2 b c y ∨ cross2 b c y = 0 ∧ 0 < e * ((c.1 - b.1) * (q.2 - p.2) - (c.2 - b.2) * (q.1 - p.1)))
    (h3 : 0 < cross2 c a y ∨ cross2 c a y = 0 ∧ 0 < e * ((a.1 - c.1) * (q.2 - p.2) - (a.2 - c.2) * (q.1 - p.1))) :
    ∃ x ∈ segment ℝ p q, x ∈ core a b c := by
  have each : ∀ {v w : ℝ × ℝ}, (0 < cross2 v w y ∨ cross2 v w y = 0 ∧
      0 < e * ((w.1 - v.1) * (q.2 - p.2) - (w.2 - v.2) * (q.1 - p.1))) →
      ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < cross2 v w (y + (t * e) • (q - p)) := by
    intro v w h
    have f : ∀ t : ℝ, cross2 v w (y + (t * e) • (q - p)) =
        cross2 v w y + t * (e * ((w.1 - v.1) * (q.2 - p.2) - (w.2 - v.2) * (q.1 - p.1))) := fun t => by
      rw [cross2_add_smul]; simp only [Prod.fst_sub, Prod.snd_sub]; ring
    simp only [f]
    rcases h with h | ⟨h, k⟩
    · have c : Tendsto (fun t : ℝ => cross2 v w y + t * (e * ((w.1 - v.1) * (q.2 - p.2) - (w.2 - v.2) * (q.1 - p.1))))
          (𝓝 0) (𝓝 (cross2 v w y)) := Continuous.tendsto' (by fun_prop) 0 _ (by simp)
      exact (c.mono_left nhdsWithin_le_nhds).eventually (lt_mem_nhds h)
    · filter_upwards [self_mem_nhdsWithin] with t ht
      rw [h, zero_add]
      exact mul_pos ht k
  have on : ∀ᶠ t : ℝ in 𝓝[>] 0, y + (t * e) • (q - p) ∈ segment ℝ p q :=
    ((Continuous.tendsto' (by fun_prop) 0 0 (by simp) : Tendsto (fun t : ℝ => t * e) (𝓝 0) (𝓝 0)).mono_left
      nhdsWithin_le_nhds).eventually (eventually_mem_segment hy)
  obtain ⟨t, k, k1, k2, k3⟩ := (on.and ((each h1).and ((each h2).and (each h3)))).exists
  exact ⟨_, k, k1, k2, k3⟩

/-- The case of `Room.across_ear` at a corner `v` of the third side `v u`, on the segment. -/
private theorem corner_room {v u : ℝ × ℝ} (hv : v ∈ openSegment ℝ p q) (vb : segment ℝ v b ⊆ K) (bu : segment ℝ b u ⊆ K)
    (ne : b ≠ v) (op : p ∉ segment ℝ v b) (oq : q ∉ segment ℝ v b) {σ : ℝ}
    (h : ∀ y ∈ openSegment ℝ p q, ∀ᶠ z in 𝓝 y, 0 < σ * cross2 p q z → z ∉ K)
    (opposite : cross2 p q b * cross2 p q u < 0 → False) : ¬ 0 < σ * cross2 p q u := by
  intro su
  have v0 := cross2_eq_zero_of_mem (openSegment_subset_segment ℝ p q hv)
  by_cases b0 : cross2 p q b = 0
  · obtain ⟨z, h1, h2, h3⟩ := ((h b (mem_openSegment_beyond hv ne b0 op oq)).and_frequently
      (frequently_leave b0 su)).exists
    exact h1 h2 (bu h3)
  · by_cases sb : 0 < σ * cross2 p q b
    · obtain ⟨z, h1, h2, h3⟩ := ((h v hv).and_frequently (frequently_leave v0 sb)).exists
      exact h1 h2 (vb h3)
    · refine opposite ?_
      have s0 : σ ≠ 0 := by rintro rfl; simp at su
      have k : σ * cross2 p q b < 0 := lt_of_le_of_ne (not_lt.1 sb) (mul_ne_zero s0 b0)
      by_contra n
      nlinarith [mul_neg_of_neg_of_pos k su, mul_nonneg (mul_self_nonneg σ) (not_lt.1 n)]

/-- A segment beside which there is room, and which does not enter an ear, keeps its room when the third side of the ear
is added. -/
theorem Room.across_ear (W : 0 < cross2 a b c) (sab : segment ℝ a b ⊆ K) (sbc : segment ℝ b c ⊆ K) (pq : p ≠ q)
    (r : Room p q K) (hp : p ∉ tri a b c ∨ p = a ∨ p = c) (hq : q ∉ tri a b c ∨ q = a ∨ q = c)
    (never : ∀ x ∈ segment ℝ p q, x ∉ core a b c) : Room p q (K ∪ segment ℝ a c) := by
  obtain ⟨σ, s, h⟩ := r
  refine ⟨σ, s, fun y hy => ?_⟩
  have cl : IsClosed (segment ℝ a c) := by
    rw [← convexHull_pair]; exact (Set.toFinite {a, c}).isClosed_convexHull ℝ
  by_cases m : y ∈ segment ℝ a c
  swap
  · filter_upwards [h y hy, cl.isOpen_compl.mem_nhds m] with z h1 h2 k hz
    exact hz.elim (h1 k) h2
  have y0 := cross2_eq_zero_of_mem (openSegment_subset_segment ℝ p q hy)
  have ab : a ≠ b := fun e => W.ne' (by rw [e]; simp only [cross2]; ring)
  have bc : b ≠ c := fun e => W.ne' (by rw [e]; simp only [cross2]; ring)
  have ac : a ≠ c := fun e => W.ne' (by rw [e]; simp only [cross2]; ring)
  have on1 : ∀ z ∈ segment ℝ a b, z ∈ tri a b c := by
    rintro _ ⟨u, v, u0, v0, uv, rfl⟩
    have e1 : cross2 a b (u • a + v • b) = 0 := cross2_eq_zero_of_mem ⟨u, v, u0, v0, uv, rfl⟩
    have e2 : cross2 b c (u • a + v • b) = u * cross2 a b c := by
      simp only [cross2, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      linear_combination ((c.1 - b.1) * b.2 - (c.2 - b.2) * b.1) * uv
    have e3 : cross2 c a (u • a + v • b) = v * cross2 a b c := by
      simp only [cross2, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      linear_combination ((a.1 - c.1) * a.2 - (a.2 - c.2) * a.1) * uv
    exact ⟨e1.ge, e2 ▸ mul_nonneg u0 W.le, e3 ▸ mul_nonneg v0 W.le⟩
  have on2 : ∀ z ∈ segment ℝ b c, z ∈ tri a b c := by
    rintro _ ⟨u, v, u0, v0, uv, rfl⟩
    have e1 : cross2 a b (u • b + v • c) = v * cross2 a b c := by
      simp only [cross2, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      linear_combination ((b.1 - a.1) * b.2 - (b.2 - a.2) * b.1) * uv
    have e2 : cross2 b c (u • b + v • c) = 0 := cross2_eq_zero_of_mem ⟨u, v, u0, v0, uv, rfl⟩
    have e3 : cross2 c a (u • b + v • c) = u * cross2 a b c := by
      simp only [cross2, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      linear_combination ((a.1 - c.1) * c.2 - (a.2 - c.2) * c.1) * uv
    exact ⟨e1 ▸ mul_nonneg v0 W.le, e2.ge, e3 ▸ mul_nonneg u0 W.le⟩
  have cab : c ∉ segment ℝ a b := fun k => W.ne' (cross2_eq_zero_of_mem k)
  have abc : a ∉ segment ℝ b c := fun k => W.ne' (by
    have := cross2_eq_zero_of_mem k
    simp only [cross2] at this ⊢; linarith)
  -- Neither end of the third side is on the side of the segment that is free.
  have key : ¬ 0 < σ * cross2 p q a ∧ ¬ 0 < σ * cross2 p q c := by
    have py : p ≠ y := fun e => pq (left_mem_openSegment_iff.1 (by rwa [← e] at hy))
    have qy : q ≠ y := fun e => pq (right_mem_openSegment_iff.1 (by rwa [← e] at hy))
    -- The values at the corners, by the direction of the segment.
    have at_ : ∀ v, cross2 p q v = (q.1 - p.1) * (v.2 - y.2) - (q.2 - p.2) * (v.1 - y.1) := fun v => by
      simp only [cross2] at y0 ⊢; linarith
    by_cases ya : y = a
    · subst ya
      have no : ∀ e, (e ∉ tri y b c ∨ e = y ∨ e = c) → e ≠ y → e ∉ segment ℝ y b := by
        rintro e (k | k | rfl) n m
        exacts [k (on1 e m), n k, cab m]
      refine ⟨by rw [y0, mul_zero]; exact lt_irrefl 0,
        corner_room hy sab sbc ab.symm (no p hp py) (no q hq qy) h fun k => ?_⟩
      obtain ⟨x, h1, h2⟩ := enter (a := y) (b := b) (c := c) hy (cross2 p q c)
        (.inr ⟨by simp only [cross2]; ring, by rw [at_ b] at k; linarith⟩) (.inl (by simp only [cross2] at W ⊢; linarith))
        (.inr ⟨by simp only [cross2]; ring, by
          have ne : cross2 p q c ≠ 0 := by rintro e; simp [e] at k
          have := mul_self_pos.2 ne
          nth_rw 2 [at_ c] at this; linarith⟩)
      exact never x h1 h2
    · by_cases yc : y = c
      · subst yc
        have no : ∀ e, (e ∉ tri a b y ∨ e = a ∨ e = y) → e ≠ y → e ∉ segment ℝ y b := by
          rintro e (k | rfl | k) n m
          exacts [k (on2 e (segment_symm ℝ y b ▸ m)), abc (segment_symm ℝ y b ▸ m), n k]
        refine ⟨corner_room hy (segment_symm ℝ b y ▸ sbc) (segment_symm ℝ a b ▸ sab) bc (no p hp py) (no q hq qy) h
          fun k => ?_, by rw [y0, mul_zero]; exact lt_irrefl 0⟩
        obtain ⟨x, h1, h2⟩ := enter (a := a) (b := b) (c := y) hy (cross2 p q b) (.inl W)
          (.inr ⟨by simp only [cross2]; ring, by
            have ne : cross2 p q b ≠ 0 := by rintro e; simp [e] at k
            have := mul_self_pos.2 ne
            nth_rw 2 [at_ b] at this; linarith⟩)
          (.inr ⟨by simp only [cross2]; ring, by rw [at_ a] at k; linarith⟩)
        exact never x h1 h2
      · -- At an inner point of the third side the segment would enter the ear.
        obtain ⟨u, v, u0, v0, uv, e⟩ := mem_openSegment_of_ne_left_right (Ne.symm ya) (Ne.symm yc) m
        have zero : u * cross2 p q a + v * cross2 p q c = 0 := by
          rw [← y0, ← e]
          simp only [cross2, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
          linear_combination (-((q.1 - p.1) * p.2 - (q.2 - p.2) * p.1)) * uv
        have e1 : cross2 a b y = v * cross2 a b c := by
          rw [← e]
          simp only [cross2, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
          linear_combination ((b.1 - a.1) * a.2 - (b.2 - a.2) * a.1) * uv
        have e2 : cross2 b c y = u * cross2 a b c := by
          rw [← e]
          simp only [cross2, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
          linear_combination ((c.1 - b.1) * b.2 - (c.2 - b.2) * b.1) * uv
        have same : cross2 p q c - cross2 p q a = 0 := by
          by_contra ne
          obtain ⟨x, h1, h2⟩ := enter (a := a) (b := b) (c := c) hy (cross2 p q c - cross2 p q a)
            (.inl (e1 ▸ mul_pos v0 W)) (.inl (e2 ▸ mul_pos u0 W))
            (.inr ⟨by rw [cross2_swap, cross2_eq_zero_of_mem m, neg_zero], by
              have := mul_self_pos.2 ne
              nth_rw 2 [at_ c, at_ a] at this; linarith⟩)
          exact never x h1 h2
        have a0 : cross2 p q a = 0 := by linear_combination zero - v * same - cross2 p q a * uv
        have c0 : cross2 p q c = 0 := by linarith
        rw [a0, c0, mul_zero]
        exact ⟨lt_irrefl 0, lt_irrefl 0⟩
  filter_upwards [h y hy] with z h1 k hz
  rcases hz with hz | hz
  · exact h1 k hz
  · obtain ⟨u, v, u0, v0, uv, rfl⟩ := hz
    have e : cross2 p q (u • a + v • c) = u * cross2 p q a + v * cross2 p q c := by
      simp only [cross2, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      linear_combination ((q.1 - p.1) * p.2 - (q.2 - p.2) * p.1) * uv
    rw [e] at k
    nlinarith [mul_nonneg u0 (neg_nonneg.2 (not_lt.1 key.1)), mul_nonneg v0 (neg_nonneg.2 (not_lt.1 key.2))]

end Ear

end LeanKernel.Planar
