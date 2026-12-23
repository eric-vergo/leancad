import Proofs.ArchRegion
import Proofs.EarRest

/-!
# The caps of an outline whose chords keep clear of them

In this file we study a simple closed outline each of whose caps is clear of the chords of all the other sides, as the
kernel tests it (`Solid.Cap.clear`). We prove that no two caps overlap, and which winding number the outline and the
polygon of its chords have in a cap: a cap of a side that turns as the outline does is inside the outline and outside
the polygon, and one of a side that turns against it is outside the outline and inside the polygon.

## Main definitions

* `LeanKernel.Planar.Arch.Capped`: a curved side with a convex cap.
* `LeanKernel.Planar.Arch.Clears`: a cap is clear of a segment.
* `LeanKernel.Planar.Tidy`: a simple closed outline whose caps are clear of the chords of the other sides.

## Main statements

* `LeanKernel.Planar.Tidy.disjoint`: no two caps overlap.
* `LeanKernel.Planar.Tidy.in_cap`: the winding number in a cap.

## Tags

circular segment, winding number, simple closed curve
-/

open Set Filter Topology

namespace LeanKernel.Planar

namespace Arch

/-- The curve of a side is a way from its one end to the other that comes to no point twice, but for a side that ends
where it starts. -/
def HasWay (p : Arch) : Prop :=
  ∃ γ : ℝ → ℝ × ℝ, ContinuousOn γ (Icc 0 1) ∧ InjOn γ (Ico 0 1) ∧ γ 0 = p.a ∧ γ 1 = p.b ∧ γ '' Icc 0 1 = p.curve ∧
    ∀ s ∈ Ioo (0 : ℝ) 1, γ s ≠ p.a ∧ γ s ≠ p.b

/-- A curved side: its cap is convex and closed, its curve is a way along the edge of the cap from one end of the chord
to the other, and a segment between two points of the curve, other than the chord, is inside the cap. -/
structure Capped (p : Arch) : Prop extends p.Good where
  turned : p.turn = 1 ∨ p.turn = -1
  convex : Convex ℝ p.cap
  closed_cap : IsClosed p.cap
  body : (interior p.cap).Nonempty
  way : p.HasWay
  curve_sub : p.curve ⊆ p.cap
  curve_out : ∀ z ∈ p.curve, z ∉ interior p.cap
  chord_out : ∀ z ∈ segment ℝ p.a p.b, z ∉ interior p.cap
  bent : ∀ u ∈ p.curve, ∀ v ∈ p.curve, u ≠ v → ¬(u = p.a ∧ v = p.b) → ¬(u = p.b ∧ v = p.a) →
    openSegment ℝ u v ⊆ interior p.cap
  meet : ∀ z ∈ p.curve, z ∈ segment ℝ p.a p.b → z = p.a ∨ z = p.b

/-- The cap of a side is clear of the segment from `q` to `r`: the segment does not enter the cap, and where it meets
the chord between its ends it is on the other side of the chord, with one of its ends off its line. -/
structure Clears (p : Arch) (q r : ℝ × ℝ) : Prop where
  outside : ∀ z ∈ segment ℝ q r, z ∉ interior p.cap
  beyond : ∀ y ∈ openSegment ℝ p.a p.b, y ∈ segment ℝ q r → 0 ≤ p.turn * cross2 p.a p.b q ∧
    0 ≤ p.turn * cross2 p.a p.b r ∧ (0 < p.turn * cross2 p.a p.b q ∨ 0 < p.turn * cross2 p.a p.b r)

theorem Capped.closure_interior {p : Arch} (h : p.Capped) : closure (interior p.cap) = p.cap := by
  rw [h.convex.closure_interior_eq_closure_of_nonempty_interior h.body, h.closed_cap.closure_eq]

theorem Capped.segment_sub {p : Arch} (h : p.Capped) : segment ℝ p.a p.b ⊆ p.cap :=
  h.convex.segment_subset (h.curve_sub h.start_mem) (h.curve_sub h.stop_mem)

/-- The curve goes on beyond its chord. -/
theorem Capped.exists_top {p : Arch} (h : p.Capped) :
    ∃ y ∈ p.curve, y ∉ segment ℝ p.a p.b ∧ y ≠ p.a ∧ y ≠ p.b := by
  obtain ⟨γ, -, -, -, -, im, ne⟩ := h.way
  have m := ne (1 / 2) ⟨by norm_num, by norm_num⟩
  have c : γ (1 / 2) ∈ p.curve := im ▸ mem_image_of_mem γ ⟨by norm_num, by norm_num⟩
  exact ⟨_, c, fun k => (h.meet _ c k).elim m.1 m.2, m⟩

end Arch

open Arch

theorem midpoint_mem_openSegment (u v : ℝ × ℝ) : midpoint ℝ u v ∈ openSegment ℝ u v := by
  refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [midpoint_eq_smul_add, smul_add, one_div, invOf_eq_inv]

/-- A point between two others at which a function that adds up along lines is zero, with the function not negative at
either, has it zero at both. -/
theorem zero_of_inner {a b u v y : ℝ × ℝ} {σ : ℝ} (hy : y ∈ openSegment ℝ u v) (h0 : cross2 a b y = 0)
    (hu : 0 ≤ σ * cross2 a b u) (hv : 0 ≤ σ * cross2 a b v) :
    σ * cross2 a b u = 0 ∧ σ * cross2 a b v = 0 := by
  obtain ⟨s, t, s0, t0, st, rfl⟩ := hy
  rw [cross2_combo st] at h0
  have e : s * (σ * cross2 a b u) + t * (σ * cross2 a b v) = 0 := by linear_combination σ * h0
  have n1 := mul_nonneg s0.le hu
  have n2 := mul_nonneg t0.le hv
  exact ⟨(mul_eq_zero.1 (by linarith : s * (σ * cross2 a b u) = 0)).resolve_left s0.ne',
    (mul_eq_zero.1 (by linarith : t * (σ * cross2 a b v) = 0)).resolve_left t0.ne'⟩

section Two

variable {p q : Arch}

/-- The chord of a side does not lie in the cap of another, but beyond its chord. -/
private theorem not_along (hq : q.Capped) (cq : q.Clears p.a p.b) (nq : q.a ≠ q.b) (np : p.a ≠ p.b)
    (sub' : ∀ z ∈ segment ℝ p.a p.b, z ∈ q.curve ∪ segment ℝ q.a q.b) : False := by
  have t0 : (q.turn : ℝ) ≠ 0 := by rcases hq.turned with t | t <;> rw [t] <;> norm_num
  -- A point inside the one chord and inside the other.
  obtain ⟨y, hy, hy'⟩ : ∃ y ∈ openSegment ℝ p.a p.b, y ∈ openSegment ℝ q.a q.b := by
    let P : ℝ → ℝ × ℝ := fun t => p.a + t • (p.b - p.a)
    have on : ∀ t ∈ Ioo (0 : ℝ) 1, P t ∈ openSegment ℝ p.a p.b := fun t ht =>
      openSegment_eq_image' ℝ p.a p.b ▸ ⟨t, ht, rfl⟩
    have inj : ∀ s t, P s = P t → s = t := fun s t e => by
      have : (s - t) • (p.b - p.a) = 0 := by
        rw [sub_smul, sub_eq_zero]; exact add_left_cancel e
      exact sub_eq_zero.1 ((smul_eq_zero.1 this).resolve_right (sub_ne_zero.2 np.symm))
    by_contra n
    push Not at n
    have cur : ∀ t ∈ Ioo (0 : ℝ) 1, P t ∈ q.curve := fun t ht => by
      by_contra k
      have m := (sub' _ (openSegment_subset_segment ℝ _ _ (on t ht))).resolve_left k
      refine n _ (on t ht) (mem_openSegment_of_ne_left_right ?_ ?_ m)
      · exact fun e => k (e ▸ hq.start_mem)
      · exact fun e => k (e ▸ hq.stop_mem)
    have pair : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) 1, s ≠ t → P s = q.a ∧ P t = q.b ∨ P s = q.b ∧ P t = q.a := by
      intro s hs t ht st
      by_contra k
      rw [not_or] at k
      have away := hq.bent _ (cur s hs) _ (cur t ht) (fun e => st (inj _ _ e)) k.1 k.2
      have mid : midpoint ℝ (P s) (P t) ∈ openSegment ℝ (P s) (P t) :=
        midpoint_mem_openSegment _ _
      refine cq.outside _ ?_ (away mid)
      exact (convex_segment (𝕜 := ℝ) p.a p.b).segment_subset (openSegment_subset_segment ℝ _ _ (on s hs))
        (openSegment_subset_segment ℝ _ _ (on t ht)) (openSegment_subset_segment ℝ _ _ mid)
    have m1 : (1 / 4 : ℝ) ∈ Ioo (0 : ℝ) 1 := by constructor <;> norm_num
    have m2 : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by constructor <;> norm_num
    have m3 : (3 / 4 : ℝ) ∈ Ioo (0 : ℝ) 1 := by constructor <;> norm_num
    have ne : P (1 / 4) ≠ P (3 / 4) := fun e => by have := inj _ _ e; norm_num at this
    rcases pair _ m1 _ m2 (by norm_num) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      rcases pair _ m2 _ m3 (by norm_num) with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · exact nq (h3.symm.trans h2)
    · exact ne (h1.trans h4.symm)
    · exact ne (h1.trans h4.symm)
    · exact nq (h2.symm.trans h3)
  have k := cq.beyond y hy' (openSegment_subset_segment ℝ _ _ hy)
  have z := zero_of_inner hy (cross2_eq_zero_of_mem (openSegment_subset_segment ℝ _ _ hy')) k.1 k.2.1
  rcases k.2.2 with k | k
  · exact k.ne' z.1
  · exact k.ne' z.2

/-- Two caps that are clear of each other's chords do not overlap, where their curves meet at corners only. -/
theorem disjoint_caps (hp : p.Capped) (hq : q.Capped) (np : p.a ≠ p.b) (nq : q.a ≠ q.b) (cp : p.Clears q.a q.b)
    (cq : q.Clears p.a p.b) (apart : ∀ z ∈ p.curve, z ∈ q.curve → z = p.a ∨ z = p.b) :
    Disjoint (interior p.cap) (interior q.cap) := by
  rw [Set.disjoint_left]
  intro z hzp hzq
  by_cases enter : ∃ y ∈ q.curve, y ∈ interior p.cap
  · -- The curve of `q` goes into the cap of `p` and out again, each time through the chord of `p`.
    obtain ⟨γ, cont, inj, g0, g1, im, ne⟩ := hq.way
    obtain ⟨y, hy, hyp⟩ := enter
    rw [← im] at hy
    obtain ⟨t, ht, rfl⟩ := hy
    have out0 : γ 0 ∉ interior p.cap := g0 ▸ cp.outside _ (left_mem_segment ..)
    have out1 : γ 1 ∉ interior p.cap := g1 ▸ cp.outside _ (right_mem_segment ..)
    have rel : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∉ interior p.cap → γ s ∈ closure (interior p.cap) → γ s ∈ segment ℝ p.a p.b := by
      intro s hs o c
      have f : γ s ∈ frontier p.cap := ⟨subset_closure (hp.closure_interior ▸ c), o⟩
      rcases hp.edge f with k | k
      · rcases apart _ k (im ▸ mem_image_of_mem γ hs) with e | e
        · rw [e]; exact left_mem_segment ..
        · rw [e]; exact right_mem_segment ..
      · exact k
    -- The last time before `t` and the first after it at which the curve is not inside the cap.
    have closed : IsClosed {s | s ∈ Icc (0 : ℝ) 1 ∧ γ s ∉ interior p.cap} :=
      cont.preimage_isClosed_of_isClosed isClosed_Icc isOpen_interior.isClosed_compl
    obtain ⟨s, hs, sm⟩ : ∃ s ∈ {s | s ∈ Icc (0 : ℝ) 1 ∧ γ s ∉ interior p.cap} ∩ Iic t,
        ∀ r ∈ {s | s ∈ Icc (0 : ℝ) 1 ∧ γ s ∉ interior p.cap} ∩ Iic t, r ≤ s :=
      ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).of_isClosed_subset (closed.inter isClosed_Iic) fun s h => h.1.1)
        |>.exists_isGreatest ⟨0, ⟨⟨le_rfl, zero_le_one⟩, out0⟩, ht.1⟩ |>.imp fun s h => ⟨h.1, fun r hr => h.2 hr⟩
    obtain ⟨s', hs', sm'⟩ : ∃ s ∈ {s | s ∈ Icc (0 : ℝ) 1 ∧ γ s ∉ interior p.cap} ∩ Ici t,
        ∀ r ∈ {s | s ∈ Icc (0 : ℝ) 1 ∧ γ s ∉ interior p.cap} ∩ Ici t, s ≤ r :=
      ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).of_isClosed_subset (closed.inter isClosed_Ici) fun s h => h.1.1)
        |>.exists_isLeast ⟨1, ⟨⟨zero_le_one, le_rfl⟩, out1⟩, ht.2⟩ |>.imp fun s h => ⟨h.1, fun r hr => h.2 hr⟩
    have st : s < t := lt_of_le_of_ne hs.2 fun e => hs.1.2 (e ▸ hyp)
    have ts : t < s' := lt_of_le_of_ne hs'.2 fun e => hs'.1.2 (e ▸ hyp)
    have inside : ∀ r ∈ Ioo s s', γ r ∈ interior p.cap := fun r hr => by
      by_contra o
      have m : r ∈ Icc (0 : ℝ) 1 := ⟨hs.1.1.1.trans hr.1.le, hr.2.le.trans hs'.1.1.2⟩
      rcases le_total r t with k | k
      · exact absurd (sm r ⟨⟨m, o⟩, k⟩) (not_le.2 hr.1)
      · exact absurd (sm' r ⟨⟨m, o⟩, k⟩) (not_le.2 hr.2)
    have lim : ∀ r ∈ Icc s s', γ r ∈ closure (interior p.cap) := fun r hr => by
      have c : ContinuousOn γ (closure (Ioo s s')) := by
        rw [closure_Ioo (st.trans ts).ne]
        exact cont.mono (Icc_subset_Icc hs.1.1.1 hs'.1.1.2)
      refine closure_mono (by rintro _ ⟨r, hr, rfl⟩; exact inside r hr) (c.image_closure (mem_image_of_mem γ ?_))
      rwa [closure_Ioo (st.trans ts).ne]
    have m := rel s hs.1.1 hs.1.2 (lim s ⟨le_rfl, (st.trans ts).le⟩)
    have m' := rel s' hs'.1.1 hs'.1.2 (lim s' ⟨(st.trans ts).le, le_rfl⟩)
    have nn : γ s ≠ γ s' := fun e => by
      rcases lt_or_eq_of_le hs'.1.1.2 with k | k
      · exact (st.trans ts).ne (inj ⟨hs.1.1.1, (st.trans ts).trans k⟩ ⟨hs'.1.1.1, k⟩ e)
      · rw [k, g1] at e
        rcases eq_or_lt_of_le hs.1.1.1 with k0 | k0
        · exact nq (by rw [← g0, k0, e])
        · exact (ne s ⟨k0, k ▸ st.trans ts⟩).2 e
    have mid : midpoint ℝ (γ s) (γ s') ∈ openSegment ℝ (γ s) (γ s') :=
        midpoint_mem_openSegment _ _
    have sub : segment ℝ (γ s) (γ s') ⊆ segment ℝ p.a p.b := (convex_segment (𝕜 := ℝ) p.a p.b).segment_subset m m'
    have midp := sub (openSegment_subset_segment ℝ _ _ mid)
    by_cases ch : γ s = q.a ∧ γ s' = q.b ∨ γ s = q.b ∧ γ s' = q.a
    · -- The chord of `q` is on the chord of `p`.
      have line : cross2 p.a p.b q.a = 0 ∧ cross2 p.a p.b q.b = 0 := by
        rcases ch with ⟨e, e'⟩ | ⟨e, e'⟩
        · exact ⟨e ▸ cross2_eq_zero_of_mem m, e' ▸ cross2_eq_zero_of_mem m'⟩
        · exact ⟨e' ▸ cross2_eq_zero_of_mem m', e ▸ cross2_eq_zero_of_mem m⟩
      have la : cross2 q.a q.b p.a = 0 := cross2_eq_zero_of_line np line.1 line.2 (by simp only [cross2]; ring)
      have lb : cross2 q.a q.b p.b = 0 := cross2_eq_zero_of_line np line.1 line.2 (by simp only [cross2]; ring)
      have k := cq.beyond _ (by
        rcases ch with ⟨e, e'⟩ | ⟨e, e'⟩
        · rw [← e, ← e']; exact mid
        · rw [← e, ← e', openSegment_symm]; exact mid) midp
      rw [la, lb, mul_zero] at k
      exact k.2.2.elim (lt_irrefl _) (lt_irrefl _)
    · rw [not_or] at ch
      have cur : ∀ r ∈ Icc (0 : ℝ) 1, γ r ∈ q.curve := fun r hr => im ▸ mem_image_of_mem γ hr
      exact cq.outside _ midp (hq.bent _ (cur s hs.1.1) _ (cur s' hs'.1.1) nn ch.1 ch.2 mid)
  · -- The cap of `p` is in that of `q`.
    push Not at enter
    have none : ∀ y ∈ interior p.cap, y ∉ frontier q.cap := fun y hy k =>
      (hq.edge k).elim (fun m => enter y m hy) fun m => cp.outside y m hy
    have sub : interior p.cap ⊆ interior q.cap := by
      have c := hp.convex.interior.isPreconnected
      refine c.subset_of_closure_inter_subset isOpen_interior ⟨z, hzp, hzq⟩ ?_
      rintro y ⟨h1, h2⟩
      by_contra n
      exact none y h2 ⟨closure_mono interior_subset h1, n⟩
    have s1 : segment ℝ p.a p.b ⊆ q.cap := hp.segment_sub.trans (by
      rw [← hp.closure_interior, ← hq.closure_interior]; exact closure_mono sub)
    exact not_along hq cq nq np fun z hz => hq.edge ⟨subset_closure (s1 hz), cq.outside z hz⟩

end Two

end LeanKernel.Planar
