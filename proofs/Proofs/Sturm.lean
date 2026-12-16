import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.LocalExtr
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic

/-!
# Sturm's theorem

In this file we prove **Sturm's theorem**, as generalized by Tarski. The sign changes along a remainder sequence at one
number, minus those at another, count the roots of the first polynomial between the two, each weighted by the sign of
another polynomial there.

## Main definitions

* `Sturm.Linked`: a sequence in which every three consecutive entries satisfy `f + h = q g`.
* `Sturm.S y l`: twice the number of sign changes along the sequence `l` at `y`.

## Main statements

* `Sturm.S_root`: at a simple root of `p`, the sign-change count changes by the sign of `q` there.
* `Sturm.tarski`: **Sturm's theorem**, as generalized by Tarski.

## Implementation notes

Along the line, the number of sign changes changes only at a root of the first polynomial, and there by that sign. So
the sign changes and the roots passed so far, taken together, are the same everywhere.

## Tags

Sturm sequence, Sturm–Tarski theorem, real roots, sign changes, Tarski query
-/

open Polynomial Topology Filter

namespace Sturm

/-- A sequence in which every three consecutive entries satisfy `f + h = q g`, with zero after the last one. -/
inductive Linked : List ℝ[X] → Prop
  | one (f) : Linked [f]
  | cons {f g l} (h : ∃ q, f + l.headD 0 = q * g) (t : Linked (g :: l)) : Linked (f :: g :: l)

noncomputable def sg (f : ℝ[X]) (y : ℝ) : ℤ := (SignType.sign (f.eval y) : ℤ)

/-- Twice the number of sign changes along a sequence at `y`. A zero counts as half a change from either sign. -/
noncomputable def S (y : ℝ) : List ℝ[X] → ℤ
  | f :: g :: l => |sg f y - sg g y| + S y (g :: l)
  | _ => 0

theorem sg_near {f : ℝ[X]} {c : ℝ} (h : f.eval c ≠ 0) : ∀ᶠ y in 𝓝 c, sg f y = sg f c := by
  have k := f.continuous.continuousAt (x := c)
  rcases lt_or_gt_of_ne h with h | h
  · filter_upwards [k.eventually_lt continuousAt_const h] with y hy
    simp only [sg]; rw [sign_neg hy, sign_neg h]
  · filter_upwards [continuousAt_const.eventually_lt k h] with y hy
    simp only [sg]; rw [sign_pos hy, sign_pos h]

theorem sg_cases (f : ℝ[X]) (y : ℝ) : sg f y = -1 ∨ sg f y = 0 ∨ sg f y = 1 := by
  unfold sg; cases SignType.sign (f.eval y) <;> simp

theorem sg_zero {f : ℝ[X]} {y : ℝ} : sg f y = 0 ↔ f.eval y = 0 := by
  have z : ∀ s : SignType, (s : ℤ) = 0 ↔ s = 0 := by decide
  rw [sg, z, sign_eq_zero_iff]

theorem sg_neg {f g : ℝ[X]} {y : ℝ} (h : f.eval y = -g.eval y) : sg f y = -sg g y := by
  unfold sg; rw [h, Left.sign_neg]; cases SignType.sign (g.eval y) <;> rfl

/-- Where the first polynomial is nonzero, the sign-change count is locally constant. -/
theorem S_near {c : ℝ} : ∀ {l : List ℝ[X]} {f : ℝ[X]}, Linked (f :: l) → f.eval c ≠ 0 →
    ∀ᶠ y in 𝓝 c, S y (f :: l) = S c (f :: l)
  | [], f, _, _ => by simp [S]
  | g :: l, f, h, hf => by
    cases h with
    | cons hq t =>
      by_cases hg : g.eval c = 0
      · obtain ⟨q, hq⟩ := hq
        have e := congrArg (eval c) hq
        rw [eval_add, eval_mul, hg, mul_zero] at e
        cases l with
        | nil => simp at e; exact absurd e hf
        | cons k l =>
          have e : k.eval c = -f.eval c := by simp at e; linarith
          have hk : k.eval c ≠ 0 := by rw [e]; exact neg_ne_zero.2 hf
          cases t with
          | cons _ t =>
            filter_upwards [sg_near hf, sg_near hk, S_near t hk] with y y1 y2 y3
            have o := sg_neg e
            have f0 : sg f c ≠ 0 := fun z => hf (sg_zero.1 z)
            simp only [S]
            rw [y1, y2, y3, o, sg_zero.2 hg]
            rcases sg_cases f c with a | a | a
            · rw [a]; rcases sg_cases g y with b | b | b <;> rw [b] <;> first | (norm_num; done) | (norm_num; ring)
            · exact absurd a f0
            · rw [a]; rcases sg_cases g y with b | b | b <;> rw [b] <;> first | (norm_num; done) | (norm_num; ring)
      · filter_upwards [sg_near hf, sg_near hg, S_near t hg] with y y1 y2 y3
        simp only [S]; rw [y1, y2, y3]
termination_by l => l.length

/-! ### A common factor of all of them -/

theorem Linked.divide {c : ℝ} : ∀ {l : List ℝ[X]} {f : ℝ[X]}, Linked (f :: l) → f.eval c = 0 → (∀ g ∈ l.head?, g.eval c = 0) →
    ∃ u m, Linked (u :: m) ∧ f :: l = (u :: m).map ((X - C c) * ·)
  | [], f, _, hf, _ => by
    obtain ⟨u, hu⟩ := dvd_iff_isRoot.2 hf
    exact ⟨u, [], .one u, by simp [hu]⟩
  | g :: l, f, h, hf, hg => by
    have hg : g.eval c = 0 := hg g (by simp)
    cases h with
    | cons hq t =>
      obtain ⟨q, hq⟩ := hq
      have e := congrArg (eval c) hq
      rw [eval_add, eval_mul, hg, hf, mul_zero, zero_add] at e
      obtain ⟨v, m, hv, ev⟩ := Linked.divide t hg (fun k hk => by cases l with
        | nil => simp at hk
        | cons a l => simp at hk e; exact hk ▸ e)
      obtain ⟨u, hu⟩ := dvd_iff_isRoot.2 hf
      rw [List.map_cons, List.cons.injEq] at ev
      refine ⟨u, v :: m, .cons ⟨q, ?_⟩ hv, by rw [List.map_cons, List.map_cons, hu, ev.1, ev.2]⟩
      have d : l.headD 0 = (X - C c) * m.headD 0 := by rw [ev.2]; cases m <;> simp
      apply mul_left_cancel₀ (X_sub_C_ne_zero c)
      rw [mul_add, ← hu, ← d, hq, ev.1]; ring

theorem S_divide {d : ℝ[X]} {y : ℝ} (h : d.eval y ≠ 0) : ∀ l : List ℝ[X], S y (l.map (d * ·)) = S y l
  | [] => rfl
  | [f] => rfl
  | f :: g :: l => by
    have i := S_divide h (g :: l)
    simp only [List.map_cons] at i ⊢
    simp only [S]
    rw [i]
    have m : ∀ f : ℝ[X], sg (d * f) y = sg d y * sg f y := by
      intro f; unfold sg; rw [eval_mul, sign_mul]
      cases SignType.sign (d.eval y) <;> cases SignType.sign (f.eval y) <;> rfl
    rw [m, m, ← mul_sub, abs_mul]
    have : |sg d y| = 1 := by
      rcases sg_cases d y with a | a | a
      · rw [a]; rfl
      · exact absurd (sg_zero.1 a) h
      · rw [a]; rfl
    rw [this, one_mul]

/-! ### Passing a root -/

variable {p q : ℝ[X]} {l : List ℝ[X]}

/-- At a simple root of `p`, the sign-change count changes by the sign of `q` there. -/
theorem S_root {c : ℝ} (h : Linked (p :: derivative p * q :: l)) (hp : p.eval c = 0) (hd : (derivative p).eval c ≠ 0) :
    ∃ v, (∀ᶠ y in 𝓝[<] c, S y (p :: derivative p * q :: l) = v + sg q c) ∧
      ∀ᶠ y in 𝓝[>] c, S y (p :: derivative p * q :: l) = v - sg q c := by
  obtain ⟨u, hu⟩ := dvd_iff_isRoot.2 hp
  have du : u.eval c = (derivative p).eval c := by rw [hu]; simp
  have left : ∀ᶠ y in 𝓝[<] c, sg (X - C c) y = -1 := eventually_nhdsWithin_of_forall fun y (hy : y < c) => by
    simp only [sg, eval_sub, eval_X, eval_C]; rw [sign_neg (by linarith)]; rfl
  have right : ∀ᶠ y in 𝓝[>] c, sg (X - C c) y = 1 := eventually_nhdsWithin_of_forall fun y (hy : c < y) => by
    simp only [sg, eval_sub, eval_X, eval_C]; rw [sign_pos (by linarith)]; rfl
  by_cases hq : q.eval c = 0
  · -- All of them are zero there. With that factor divided out, the count is locally constant.
    obtain ⟨v, m, hv, e⟩ := h.divide hp (by simp [hq])
    have vu : v = u := mul_left_cancel₀ (X_sub_C_ne_zero c) (by rw [← hu]; simp at e; exact e.1.symm)
    have n := S_near hv (c := c) (by rw [vu, du]; exact hd)
    rw [sg_zero.2 hq, e]
    refine ⟨S c (v :: m), ?_, ?_⟩ <;> simp only [add_zero, sub_zero]
    · filter_upwards [n.filter_mono nhdsWithin_le_nhds, left] with y y1 y2
      rw [S_divide (fun z => by rw [sg_zero.2 z] at y2; omega), y1]
    · filter_upwards [n.filter_mono nhdsWithin_le_nhds, right] with y y1 y2
      rw [S_divide (fun z => by rw [sg_zero.2 z] at y2; omega), y1]
  · cases h with
    | cons _ t =>
      have hg : (derivative p * q).eval c ≠ 0 := by rw [eval_mul]; exact mul_ne_zero hd hq
      have m : ∀ f g : ℝ[X], ∀ y, sg (f * g) y = sg f y * sg g y := by
        intro f g y; unfold sg; rw [eval_mul, sign_mul]
        cases SignType.sign (f.eval y) <;> cases SignType.sign (g.eval y) <;> rfl
      have hu' : u.eval c ≠ 0 := du ▸ hd
      have us : sg u c = sg (derivative p) c := by unfold sg; rw [du]
      have d0 : sg (derivative p) c ≠ 0 := fun z => hd (sg_zero.1 z)
      have q0 : sg q c ≠ 0 := fun z => hq (sg_zero.1 z)
      have both := (sg_near hu').and ((sg_near hg).and (S_near t hg))
      refine ⟨1 + S c (derivative p * q :: l), ?_, ?_⟩
      · filter_upwards [both.filter_mono nhdsWithin_le_nhds, left] with y y1 y2
        have pe : sg p y = -sg (derivative p) c := by rw [(congrArg (sg · y) hu : sg p y = _), m, y2, y1.1, us]; ring
        simp only [S]; rw [pe, y1.2.1, y1.2.2, m]
        rcases sg_cases (derivative p) c with a | a | a <;> rcases sg_cases q c with b | b | b <;>
          first | exact absurd a d0 | exact absurd b q0 | (rw [a, b]; first | (norm_num; done) | (norm_num; ring) | (simp; ring))
      · filter_upwards [both.filter_mono nhdsWithin_le_nhds, right] with y y1 y2
        have pe : sg p y = sg (derivative p) c := by rw [(congrArg (sg · y) hu : sg p y = _), m, y2, y1.1, us]; ring
        simp only [S]; rw [pe, y1.2.1, y1.2.2, m]
        rcases sg_cases (derivative p) c with a | a | a <;> rcases sg_cases q c with b | b | b <;>
          first | exact absurd a d0 | exact absurd b q0 | (rw [a, b]; first | (norm_num; done) | (norm_num; ring) | (simp; ring))

/-! ### Along the whole line -/

/-- A function that is constant near each point, except perhaps at the point itself, takes the same value at any two
points where it is also constant on a full neighbourhood. -/
theorem glue {G : ℝ → ℤ} (h : ∀ c, ∃ v, ∀ᶠ y in 𝓝[≠] c, G y = v) {a b : ℝ} (ha : ∀ᶠ y in 𝓝 a, G y = G a)
    (hb : ∀ᶠ y in 𝓝 b, G y = G b) : G a = G b := by
  choose H hH using h
  have same : ∀ {c v}, (∀ᶠ y in 𝓝[≠] c, G y = v) → H c = v := fun {c v} k => by
    obtain ⟨y, y1, y2⟩ := ((hH c).and k).exists
    exact y1.symm.trans y2
  have lc : IsLocallyConstant H := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro c
    have k := eventually_eventually_nhdsWithin.2 (hH c)
    rw [eventually_nhdsWithin_iff] at k
    filter_upwards [k] with y hy
    by_cases e : y = c
    · rw [e]
    · refine same ?_
      have k := hy e
      rw [(isOpen_compl_singleton (x := c)).nhdsWithin_eq e] at k
      exact k.filter_mono nhdsWithin_le_nhds
  rw [← same (ha.filter_mono nhdsWithin_le_nhds), ← same (hb.filter_mono nhdsWithin_le_nhds)]
  exact lc.apply_eq_of_preconnectedSpace a b

/-- **Sturm's theorem**, as generalized by Tarski. -/
theorem tarski (h : Linked (p :: derivative p * q :: l)) (p0 : p ≠ 0) (once : ∀ c, p.eval c = 0 → (derivative p).eval c ≠ 0)
    {a b : ℝ} (ab : a ≤ b) (ha : p.eval a ≠ 0) (hb : p.eval b ≠ 0) :
    S a (p :: derivative p * q :: l) - S b (p :: derivative p * q :: l) =
      2 * ∑ c ∈ p.roots.toFinset with a < c ∧ c < b, sg q c := by
  classical
  -- We take the sign changes together with twice the signs at the roots passed.
  let P : ℝ → ℤ := fun t => ∑ c ∈ p.roots.toFinset with c < t, sg q c
  have mem : ∀ {c}, c ∈ p.roots.toFinset ↔ p.eval c = 0 := by simp [p0]
  -- Near a point there is no root other than the point itself.
  have alone : ∀ c, ∀ᶠ y in 𝓝 c, ∀ r ∈ p.roots.toFinset, r ≠ c → (r < y ↔ r < c) := by
    intro c
    rw [eventually_all_finset]
    intro r _
    by_cases e : r = c
    · simp [e]
    rcases lt_or_gt_of_ne e with e | e
    · filter_upwards [lt_mem_nhds e] with y hy _; simp [e, hy]
    · filter_upwards [gt_mem_nhds e] with y hy _; simp [e.not_gt, hy.not_gt]
  have still : ∀ {c}, p.eval c ≠ 0 → ∀ᶠ y in 𝓝 c, P y = P c := by
    intro c hc
    filter_upwards [alone c] with y hy
    refine Finset.sum_congr (Finset.filter_congr fun r hr => hy r hr ?_) fun _ _ => rfl
    rintro rfl; exact hc (mem.1 hr)
  have G : ∀ {c}, p.eval c ≠ 0 → ∀ᶠ y in 𝓝 c, S y (p :: derivative p * q :: l) + 2 * P y =
      S c (p :: derivative p * q :: l) + 2 * P c := by
    intro c hc
    filter_upwards [still hc, S_near h hc] with y y1 y2
    rw [y1, y2]
  have k := glue (G := fun y => S y (p :: derivative p * q :: l) + 2 * P y) (fun c => by
    by_cases hc : p.eval c = 0
    · obtain ⟨v, hl, hr⟩ := S_root h hc (once c hc)
      refine ⟨v + sg q c + 2 * P c, ?_⟩
      rw [← Set.Iio_union_Ioi, nhdsWithin_union, eventually_sup]
      constructor
      · filter_upwards [hl, (alone c).filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with y y1 y2 (y3 : y < c)
        have : P y = P c := by
          refine Finset.sum_congr (Finset.filter_congr fun r hr => ?_) fun _ _ => rfl
          by_cases e : r = c
          · simp [e, y3.not_gt]
          · exact y2 r hr e
        rw [y1, this]
      · filter_upwards [hr, (alone c).filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with y y1 y2 (y3 : c < y)
        have : P y = sg q c + P c := by
          have i : c ∉ p.roots.toFinset.filter (· < c) := by simp
          rw [← Finset.sum_insert i]
          refine Finset.sum_congr ?_ fun _ _ => rfl
          ext r
          simp only [Finset.mem_filter, Finset.mem_insert]
          by_cases e : r = c
          · simp only [e, y3, mem.2 hc, and_self, true_or]
          · simp only [e, false_or]
            exact and_congr_right fun hr => y2 r hr e
        rw [y1, this]; ring
    · exact ⟨_, (G hc).filter_mono nhdsWithin_le_nhds⟩) (G ha) (G hb)
  have split : P b = P a + ∑ c ∈ p.roots.toFinset with a < c ∧ c < b, sg q c := by
    simp only [P]
    rw [← Finset.sum_union]
    · refine Finset.sum_congr ?_ fun _ _ => rfl
      ext r
      simp only [Finset.mem_filter, Finset.mem_union]
      constructor
      · rintro ⟨hr, rb⟩
        rcases lt_trichotomy r a with e | e | e
        · exact .inl ⟨hr, e⟩
        · exact absurd (mem.1 (e ▸ hr)) ha
        · exact .inr ⟨hr, e, rb⟩
      · rintro (⟨hr, e⟩ | ⟨hr, _, e⟩)
        · exact ⟨hr, e.trans_le ab⟩
        · exact ⟨hr, e⟩
    · rw [Finset.disjoint_left]
      intro r h1 h2
      simp only [Finset.mem_filter] at h1 h2
      exact absurd h1.2 h2.2.1.not_gt
  rw [split] at k
  linarith

end Sturm
