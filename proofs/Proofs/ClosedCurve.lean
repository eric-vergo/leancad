import Proofs.Outline

/-!
# Closed curves made of pieces

In this file we join the pieces of a closed curve that does not meet itself into one way round, so that the Jordan curve
theorem says that the curve cuts off one component of the plane.

## Main definitions

* `LeanKernel.Planar.ClosedCurve`: pieces, each gone along in the unit of time, that make up a simple closed curve.

## Main statements

* `LeanKernel.Planar.ClosedCurve.component_unique`: the points that such a curve cuts off are one component.

## Tags

Jordan curve theorem, simple closed curve
-/

open Set Filter Topology

namespace LeanKernel.Planar

/-- Pieces `γ 0`, …, `γ (n - 1)`, each from the time `0` to the time `1`, that make up a closed curve which comes to no
point twice before it is back at its start. A piece that ends where it starts is the only one. -/
structure ClosedCurve (γ : ℕ → ℝ → ℝ × ℝ) (n : ℕ) : Prop where
  pos : 0 < n
  cont : ∀ i < n, ContinuousOn (γ i) (Icc 0 1)
  inj : ∀ i < n, InjOn (γ i) (Ico 0 1)
  next : ∀ i, i + 1 < n → γ i 1 = γ (i + 1) 0
  back : γ (n - 1) 1 = γ 0 0
  early : 1 < n → ∀ i < n, ∀ s ∈ Ico (0 : ℝ) 1, γ i s ≠ γ i 1
  apart : ∀ i j, i < j → j < n → ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, γ i s = γ j t →
    j = i + 1 ∧ γ j t = γ j 0 ∨ i = 0 ∧ j + 1 = n ∧ γ j t = γ 0 0

namespace ClosedCurve

variable {γ : ℕ → ℝ → ℝ × ℝ} {n : ℕ}

/-- The way round the pieces, one unit of time to each. -/
private noncomputable def round (γ : ℕ → ℝ → ℝ × ℝ) (n : ℕ) (t : ℝ) : ℝ × ℝ :=
  γ 0 0 + ∑ i ∈ Finset.range n, (γ i (max 0 (min 1 (t - i))) - γ i 0)

private theorem clamp_mem (t : ℝ) : max 0 (min 1 t) ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

private theorem continuous_round (h : ClosedCurve γ n) : Continuous (round γ n) := by
  unfold round
  refine continuous_const.add (continuous_finsetSum _ fun i hi => ?_)
  refine Continuous.sub ?_ continuous_const
  exact (h.cont i (Finset.mem_range.1 hi)).comp_continuous (by fun_prop) fun t => clamp_mem _

private theorem round_eq (h : ClosedCurve γ n) {k : ℕ} (hk : k < n) {t : ℝ} (h0 : (k : ℝ) ≤ t) (h1 : t ≤ k + 1) :
    round γ n t = γ k (t - k) := by
  have e : ∑ i ∈ Finset.range n, (γ i (max 0 (min 1 (t - i))) - γ i 0) =
      ∑ i ∈ Finset.range (k + 1), (γ i (max 0 (min 1 (t - i))) - γ i 0) := by
    refine (Finset.sum_subset (Finset.range_mono hk) fun i _ hi => ?_).symm
    have : (k : ℝ) + 1 ≤ i := by exact_mod_cast not_lt.1 fun q => hi (Finset.mem_range.2 q)
    rw [max_eq_left ((min_le_right _ _).trans (by linarith)), sub_self]
  rw [round, e, Finset.sum_range_succ, min_eq_right (by linarith), max_eq_right (by linarith)]
  have f : ∑ i ∈ Finset.range k, (γ i (max 0 (min 1 (t - i))) - γ i 0) = γ k 0 - γ 0 0 := by
    rw [← Finset.sum_range_sub (fun i => γ i 0)]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi := Finset.mem_range.1 hi
    have : (i : ℝ) + 1 ≤ k := by exact_mod_cast hi
    rw [min_eq_left (by linarith), max_eq_right zero_le_one, h.next i (by omega)]
  rw [f]
  abel

private theorem round_ends (h : ClosedCurve γ n) : round γ n 0 = round γ n n := by
  have p := h.pos
  rw [round_eq h (k := 0) p (by simp) (by simp), round_eq h (k := n - 1) (by omega) (by simp)
    (by rw [Nat.cast_sub (by omega)]; simp)]
  rw [Nat.cast_sub (by omega)]
  simp [h.back]

private theorem round_injOn (h : ClosedCurve γ n) : InjOn (round γ n) (Ico 0 (n : ℝ)) := by
  have place : ∀ t ∈ Ico (0 : ℝ) n, ∃ k : ℕ, k < n ∧ (k : ℝ) ≤ t ∧ t < k + 1 := fun t ht =>
    ⟨⌊t⌋₊, (Nat.floor_lt ht.1).2 ht.2, Nat.floor_le ht.1, Nat.lt_floor_add_one t⟩
  have lt : ∀ {i j : ℕ} {s t : ℝ}, i < j → j < n → (i : ℝ) ≤ s → s < i + 1 → (j : ℝ) ≤ t → t < j + 1 →
      round γ n s ≠ round γ n t := by
    intro i j s t ij jn s0 s1 t0 t1 e
    have hi := ij.trans jn
    rw [round_eq h hi s0 s1.le, round_eq h jn t0 t1.le] at e
    have ms : s - i ∈ Ico (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have mt : t - j ∈ Ico (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    rcases h.apart i j ij jn _ ⟨ms.1, ms.2.le⟩ _ ⟨mt.1, mt.2.le⟩ e with ⟨rfl, k⟩ | ⟨rfl, k, z⟩
    · exact h.early (by omega) i hi _ ms (by rw [e, k, h.next i jn])
    · obtain rfl : j = n - 1 := by omega
      exact h.early (by omega) _ jn _ mt (by rw [z, h.back])
  intro s hs t ht e
  obtain ⟨i, hi, s0, s1⟩ := place s hs
  obtain ⟨j, hj, t0, t1⟩ := place t ht
  rcases lt_trichotomy i j with ij | rfl | ij
  · exact absurd e (lt ij hj s0 s1 t0 t1)
  · rw [round_eq h hi s0 s1.le, round_eq h hi t0 t1.le] at e
    have := h.inj i hi ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ e
    linarith
  · exact absurd e.symm (lt ij hi t0 t1 s0 s1)

private theorem round_image (h : ClosedCurve γ n) :
    round γ n '' Ico 0 (n : ℝ) = ⋃ i ∈ Finset.range n, γ i '' Icc 0 1 := by
  have p := h.pos
  ext z
  simp only [mem_iUnion, Finset.mem_range, exists_prop]
  constructor
  · rintro ⟨t, ht, rfl⟩
    have a := Nat.floor_le ht.1
    have b := Nat.lt_floor_add_one t
    have c := (Nat.floor_lt ht.1).2 ht.2
    exact ⟨⌊t⌋₊, c, t - ⌊t⌋₊, ⟨by linarith, by linarith⟩, (round_eq h c a b.le).symm⟩
  · rintro ⟨k, kn, s, ⟨s0, s1⟩, rfl⟩
    have kn' : (k : ℝ) + 1 ≤ n := by exact_mod_cast kn
    have e := round_eq h (t := k + s) kn (by linarith) (by linarith)
    rw [add_sub_cancel_left] at e
    rcases lt_or_eq_of_le (show (k : ℝ) + s ≤ n by linarith) with l | l
    · exact ⟨k + s, ⟨by positivity, l⟩, e⟩
    · exact ⟨0, ⟨le_rfl, by exact_mod_cast p⟩, by rw [round_ends h, ← l, e]⟩

/-- The Jordan curve theorem for such a curve: two points that it cuts off are in one component. -/
theorem component_unique (h : ClosedCurve γ n) {K : Set (ℝ × ℝ)} (hK : K = ⋃ i ∈ Finset.range n, γ i '' Icc 0 1)
    {x y : ℝ × ℝ} (hx : x ∉ K) (hy : y ∉ K) (bx : Bornology.IsBounded (connectedComponentIn Kᶜ x))
    (by_ : Bornology.IsBounded (connectedComponentIn Kᶜ y)) :
    connectedComponentIn Kᶜ x = connectedComponentIn Kᶜ y :=
  component_unique_of_walk (by exact_mod_cast h.pos) (continuous_round h) (round_ends h) (round_injOn h)
    ((round_image h).trans hK.symm) hx hy bx by_

end ClosedCurve

end LeanKernel.Planar
