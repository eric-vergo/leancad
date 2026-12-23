import Proofs.Meet

/-!
# Intersections of profiles

This file proves that `Section.meet` is sound. Every point it gives for the profiles of two surfaces about one axis,
as a height and the square of the distance `ρ` from the axis, lies on both profiles, off the axis.

## Main definitions

* `LeanKernel.OnRound`: a point lies on the circle `(ρ - R)² + A (h - h₀)² = r²`.
* `LeanKernel.Found e P`: `e` is a well-formed pair `(h, ρ²)` for some positive `ρ` with `P ρ h`.
* `LeanKernel.Section.Holds`: a point lies on a profile.

## Main statements

* `LeanKernel.height_spec`, `LeanKernel.slant_spec`, `LeanKernel.rounds_spec`: the intersections of a circle with a
  horizontal line, with a line, and with another circle.
* `LeanKernel.across_spec`: the intersections of a line with a conic.
* `LeanKernel.cone_lines`: a cone through the axis contains two lines.
* `LeanKernel.section_meet_sound`: every point `Section.meet` gives lies on both profiles.

## Tags

surface of revolution, profile, circle, conic, cone, intersection
-/

open scoped LeanKernel.Quick

namespace LeanKernel
open Surd

theorem pos_iff {r : Surd} (fr : r.Fit) : r.sign > 0 ↔ 0 < r.val := by
  rw [Surd.sign_spec fr]
  rcases lt_trichotomy r.val 0 with k | k | k
  · simp [sign_neg k]; linarith
  · simp [k]
  · simp [sign_pos k]; exact k

theorem neg_iff {r : Surd} (fr : r.Fit) : r.sign < 0 ↔ r.val < 0 := by
  rw [Surd.sign_spec fr]
  rcases lt_trichotomy r.val 0 with k | k | k
  · simp [sign_neg k]; exact k
  · simp [k]
  · simp [sign_pos k]; linarith

/-- `OnRound A R h0 r ρ h` holds when `(ρ, h)` lies on the circle `(ρ - R)² + A (h - h₀)² = r²`. -/
def OnRound (A R h0 r ρ h : ℝ) : Prop := (ρ - R) ^ 2 + A * (h - h0) ^ 2 = r ^ 2

/-- `Found e P` holds when `e` is a well-formed pair `(h, ρ²)` for some positive `ρ` with `P ρ h`. -/
def Found (e : Surd × Surd) (P : ℝ → ℝ → Prop) : Prop :=
  e.1.Fit ∧ e.2.Fit ∧ ∃ ρ : ℝ, 0 < ρ ∧ ρ ^ 2 = e.2.val ∧ P ρ e.1.val

theorem height_spec {a2 R h0 r h : Surd} (fa : a2.Fit) (fR : R.Fit) (f0 : h0.Fit) (fr : r.Fit) (fh : h.Fit)
    {l : List (Surd × Surd)} (e : Section.height a2 R h0 r h = .ok l) :
    (∀ x ∈ l, x.1 = h ∧ Found x (OnRound a2.val R.val h0.val r.val)) ∧
    ∀ ρ, 0 < ρ → OnRound a2.val R.val h0.val r.val ρ h.val → ∃ x ∈ l, x.1 = h ∧ x.2.val = ρ ^ 2 := by
  have mf := fun {x y : Surd} (hx : x.Fit) (hy : y.Fit) => (mul_fit hx hy).1
  have mv := fun {x y : Surd} (hx : x.Fit) (hy : y.Fit) => val_mul hx.real hy.real
  have fd := (sub_fit fh f0).1
  have fo := (sub_fit (mf fr fr) (mf (mf fa fd) fd)).1
  have vo : (r * r - a2 * (h - h0) * (h - h0)).val = r.val ^ 2 - a2.val * (h.val - h0.val) ^ 2 := by
    rw [val_sub, mv fr fr, mv (mf fa fd) fd, mv fa fd, val_sub]; ring
  have at_ : ∀ rho : Surd, rho.Fit → ∀ x, x ∈ (if rho.sign > 0 then [(h, rho * rho)] else []) ↔
      0 < rho.val ∧ x = (h, rho * rho) := fun rho fr x => by
    split_ifs with k <;> simp [pos_iff fr] at k ⊢ <;> [exact fun _ => k; exact fun k' => absurd k' (not_lt.2 k)]
  unfold Section.height at e
  simp only at e
  by_cases n : (r * r - a2 * (h - h0) * (h - h0)).sign < 0
  · rw [if_pos n] at e; cases e
    refine ⟨by simp, fun ρ ρ0 on => ?_⟩
    rw [neg_iff fo, vo] at n
    unfold OnRound at on; nlinarith [sq_nonneg (ρ - R.val)]
  rw [if_neg n] at e
  cases eo : rootOf "a ring's section" (r * r - a2 * (h - h0) * (h - h0)) with
  | error _ => rw [eo] at e; cases e
  | ok off =>
  rw [eo] at e
  dsimp only [bind, Except.bind, pure, Except.pure] at e
  cases (Except.ok.inj e)
  obtain ⟨ff, vf⟩ := rootOf_spec fo eo
  rw [vo] at vf
  have o0 : 0 ≤ r.val ^ 2 - a2.val * (h.val - h0.val) ^ 2 := by rw [neg_iff fo, vo] at n; linarith
  have of2 : off.val ^ 2 = r.val ^ 2 - a2.val * (h.val - h0.val) ^ 2 := by rw [vf, Real.sq_sqrt o0]
  have on : ∀ ρ : ℝ, OnRound a2.val R.val h0.val r.val ρ h.val ↔ (ρ - R.val) ^ 2 = off.val ^ 2 := fun ρ => by
    unfold OnRound; rw [of2]; constructor <;> intro k <;> linarith
  have ok : ∀ rho : Surd, rho.Fit → (rho.val - R.val) ^ 2 = off.val ^ 2 → ∀ x, 0 < rho.val ∧ x = (h, rho * rho) →
      x.1 = h ∧ Found x (OnRound a2.val R.val h0.val r.val) := fun rho fr' k x ⟨p, ex⟩ => by
    subst ex; exact ⟨rfl, fh, mf fr' fr', rho.val, p, by rw [mv fr' fr']; ring, (on _).2 k⟩
  by_cases z : off.isZero = true
  · rw [if_pos z]
    have z' := (isZero_spec ff).1 z
    refine ⟨fun x m => ok R fR (by rw [z']; ring) x ((at_ R fR x).1 m), fun ρ ρ0 o => ?_⟩
    rw [on, z'] at o
    have : ρ = R.val := by nlinarith [sq_nonneg (ρ - R.val)]
    subst this
    exact ⟨(h, R * R), (at_ R fR _).2 ⟨ρ0, rfl⟩, rfl, by rw [mv fR fR]; ring⟩
  · rw [if_neg z]
    have fp := (add_fit fR ff).1
    have fm := (sub_fit fR ff).1
    refine ⟨fun x m => ?_, fun ρ ρ0 o => ?_⟩
    · rcases List.mem_append.1 m with m | m
      · exact ok _ fp (by rw [val_add]; ring) x ((at_ _ fp x).1 m)
      · exact ok _ fm (by rw [val_sub]; ring) x ((at_ _ fm x).1 m)
    · rw [on] at o
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 o with k | k
      · exact ⟨_, List.mem_append_left _ ((at_ _ fp _).2 ⟨by rw [val_add]; linarith, rfl⟩), rfl,
          by rw [mv fp fp, val_add]; nlinarith⟩
      · exact ⟨_, List.mem_append_right _ ((at_ _ fm _).2 ⟨by rw [val_sub]; linarith, rfl⟩), rfl,
          by rw [mv fm fm, val_sub]; nlinarith⟩

/-- The points at the heights `hs` on the line `ρ = m h + b`, kept where `ρ` is positive. -/
theorem line_found {m b : Surd} (fm : m.Fit) (fb : b.Fit) {hs : List Surd} {P : ℝ → ℝ → Prop}
    (hP : ∀ h ∈ hs, h.Fit ∧ P (m.val * h.val + b.val) h.val) :
    (∀ x ∈ hs.filterMap (fun h => if (m * h + b).sign > 0 then some (h, (m * h + b) * (m * h + b)) else none),
      Found x (fun ρ H => ρ = m.val * H + b.val ∧ P ρ H)) ∧
    ∀ H ρ, 0 < ρ → ρ = m.val * H + b.val → (∃ h ∈ hs, h.val = H) →
      ∃ x ∈ hs.filterMap (fun h => if (m * h + b).sign > 0 then some (h, (m * h + b) * (m * h + b)) else none),
        x.1.val = H ∧ x.2.val = ρ ^ 2 := by
  have mf := fun {x y : Surd} (hx : x.Fit) (hy : y.Fit) => (mul_fit hx hy).1
  have mv := fun {x y : Surd} (hx : x.Fit) (hy : y.Fit) => val_mul hx.real hy.real
  have fr : ∀ h : Surd, h.Fit → (m * h + b).Fit ∧ (m * h + b).val = m.val * h.val + b.val := fun h fh =>
    ⟨(add_fit (mf fm fh) fb).1, by rw [val_add, mv fm fh]⟩
  refine ⟨fun x mx => ?_, fun H ρ ρ0 e ⟨h, mh, vh⟩ => ?_⟩
  · obtain ⟨h, mh, fx⟩ := List.mem_filterMap.1 mx
    obtain ⟨fh, ph⟩ := hP h mh
    obtain ⟨f1, v1⟩ := fr h fh
    split_ifs at fx with k
    cases fx
    exact ⟨fh, mf f1 f1, _, (pos_iff f1).1 k, by rw [mv f1 f1]; ring, by rw [v1], by rw [v1]; exact ph⟩
  · obtain ⟨fh, -⟩ := hP h mh
    obtain ⟨f1, v1⟩ := fr h fh
    subst vh
    refine ⟨(h, (m * h + b) * (m * h + b)), List.mem_filterMap.2 ⟨h, mh, ?_⟩, rfl, by rw [mv f1 f1, v1, e]; ring⟩
    rw [if_pos ((pos_iff f1).2 (by rw [v1, ← e]; exact ρ0))]

theorem slant_spec {a2 m b R h0 r : Surd} (fa : a2.Fit) (fm : m.Fit) (fb : b.Fit) (fR : R.Fit) (f0 : h0.Fit) (fr : r.Fit)
    {l : List (Surd × Surd)} (e : Section.slant a2 m b R h0 r = .ok l) :
    (∀ x ∈ l, Found x (fun ρ H => ρ = m.val * H + b.val ∧ OnRound a2.val R.val h0.val r.val ρ H)) ∧
    (0 < a2.val → ∀ H ρ, 0 < ρ → ρ = m.val * H + b.val → OnRound a2.val R.val h0.val r.val ρ H →
      ∃ x ∈ l, x.1.val = H ∧ x.2.val = ρ ^ 2) := by
  have mf := fun {x y : Surd} (hx : x.Fit) (hy : y.Fit) => (mul_fit hx hy).1
  have mv := fun {x y : Surd} (hx : x.Fit) (hy : y.Fit) => val_mul hx.real hy.real
  have two : (2 : Surd).Fit := Surd.fit_ofRat 2
  have v2 : (2 : Surd).val = 2 := by rw [show (2 : Surd) = Surd.ofRat 2 from rfl, Surd.val_ofRat]; norm_num
  unfold Section.slant at e
  dsimp only at e
  cases eh : Curve.roots (m * m + a2) (2 * (m * (b - R) - a2 * h0)) ((b - R) * (b - R) + a2 * h0 * h0 - r * r) with
  | error _ => rw [eh] at e; cases e
  | ok hs =>
  rw [eh] at e
  dsimp only [bind, Except.bind, pure, Except.pure] at e
  cases (Except.ok.inj e)
  have fd := (sub_fit fb fR).1
  have fA := (add_fit (mf fm fm) fa).1
  have fB := mf two (sub_fit (mf fm fd) (mf fa f0)).1
  have fC := (sub_fit (add_fit (mf fd fd) (mf (mf fa f0) f0)).1 (mf fr fr)).1
  obtain ⟨S, K⟩ := curve_roots_spec fA fB fC eh
  have vA : (m * m + a2).val = m.val ^ 2 + a2.val := by rw [val_add, mv fm fm]; ring
  have vB : (2 * (m * (b - R) - a2 * h0)).val = 2 * (m.val * (b.val - R.val) - a2.val * h0.val) := by
    rw [mv two (sub_fit (mf fm fd) (mf fa f0)).1, v2, val_sub, mv fm fd, mv fa f0, val_sub]
  have vC : ((b - R) * (b - R) + a2 * h0 * h0 - r * r).val =
      (b.val - R.val) ^ 2 + a2.val * h0.val ^ 2 - r.val ^ 2 := by
    rw [val_sub, val_add, mv fd fd, mv (mf fa f0) f0, mv fa f0, mv fr fr, val_sub]; ring
  rw [vA, vB, vC] at S K
  have eq : ∀ H, OnRound a2.val R.val h0.val r.val (m.val * H + b.val) H ↔
      (m.val ^ 2 + a2.val) * H ^ 2 + 2 * (m.val * (b.val - R.val) - a2.val * h0.val) * H +
        ((b.val - R.val) ^ 2 + a2.val * h0.val ^ 2 - r.val ^ 2) = 0 := fun H => by
    unfold OnRound; constructor <;> intro k <;> linear_combination k
  have L := line_found fm fb (P := OnRound a2.val R.val h0.val r.val) (hs := hs)
    (fun h mh => ⟨(S h mh).1, (eq _).2 (S h mh).2⟩)
  refine ⟨fun x m => (L.1 x m), fun a0 H ρ ρ0 er on => L.2 H ρ ρ0 er ?_⟩
  rw [er] at on
  exact K (fun k => by nlinarith [sq_nonneg m.val]) H ((eq H).1 on)

theorem across_spec {m b : Surd} {q : Conic} (fm : m.Fit) (fb : b.Fit) (hq : q.Fit) {l : List (Surd × Surd)}
    (e : Section.across m b q = .ok l) :
    (∀ x ∈ l, Found x (fun ρ H => ρ = m.val * H + b.val ∧ q.cv ρ H = 0)) ∧
    (¬ (q.xx.val * m.val ^ 2 + q.xy.val * m.val + q.yy.val = 0 ∧
        2 * q.xx.val * m.val * b.val + q.xy.val * b.val + q.x.val * m.val + q.y.val = 0) →
      ∀ H ρ, 0 < ρ → ρ = m.val * H + b.val → q.cv ρ H = 0 → ∃ x ∈ l, x.1.val = H ∧ x.2.val = ρ ^ 2) := by
  obtain ⟨qa, qb, qc, qd, qe, qf⟩ := hq
  have mf := fun {x y : Surd} (hx : x.Fit) (hy : y.Fit) => (mul_fit hx hy).1
  have mv := fun {x y : Surd} (hx : x.Fit) (hy : y.Fit) => val_mul hx.real hy.real
  have af := fun {x y : Surd} (hx : x.Fit) (hy : y.Fit) => (add_fit hx hy).1
  have two : (2 : Surd).Fit := Surd.fit_ofRat 2
  have v2 : (2 : Surd).val = 2 := by rw [show (2 : Surd) = Surd.ofRat 2 from rfl, Surd.val_ofRat]; norm_num
  unfold Section.across at e
  cases eh : Curve.roots (q.xx * m * m + q.xy * m + q.yy) (2 * q.xx * m * b + q.xy * b + q.x * m + q.y) (q.at_ b 0) with
  | error _ => rw [eh] at e; cases e
  | ok hs =>
  rw [eh] at e
  dsimp only [bind, Except.bind, pure, Except.pure] at e
  cases (Except.ok.inj e)
  have fA := af (af (mf (mf qa fm) fm) (mf qb fm)) qc
  have fB := af (af (af (mf (mf (mf two qa) fm) fb) (mf qb fb)) (mf qd fm)) qe
  have a0 := at_val ⟨qa, qb, qc, qd, qe, qf⟩ fb Poly.fit_zero
  obtain ⟨S, K⟩ := curve_roots_spec fA fB a0.1 eh
  have vA : (q.xx * m * m + q.xy * m + q.yy).val = q.xx.val * m.val ^ 2 + q.xy.val * m.val + q.yy.val := by
    rw [val_add, val_add, mv (mf qa fm) fm, mv qa fm, mv qb fm]; ring
  have vB : (2 * q.xx * m * b + q.xy * b + q.x * m + q.y).val =
      2 * q.xx.val * m.val * b.val + q.xy.val * b.val + q.x.val * m.val + q.y.val := by
    rw [val_add, val_add, val_add, mv (mf (mf two qa) fm) fb, mv (mf two qa) fm, mv two qa, v2, mv qb fb, mv qd fm]
  rw [vA, vB, a0.2, Poly.val_zero] at S K
  have eq : ∀ H, q.cv (m.val * H + b.val) H = (q.xx.val * m.val ^ 2 + q.xy.val * m.val + q.yy.val) * H ^ 2 +
      (2 * q.xx.val * m.val * b.val + q.xy.val * b.val + q.x.val * m.val + q.y.val) * H + q.cv b.val 0 := fun H => by
    simp only [Conic.cv, sq]; ring
  have L := line_found fm fb (P := fun ρ H => q.cv ρ H = 0) (hs := hs)
    (fun h mh => ⟨(S h mh).1, by rw [eq]; exact (S h mh).2⟩)
  refine ⟨L.1, fun nd H ρ ρ0 er on => L.2 H ρ ρ0 er (K nd H ?_)⟩
  rw [er, eq] at on; exact on

/-- A point on one circle lies on a second circle exactly when it lies on the line given by the difference of their
equations. -/
theorem rounds_line {A R h r R' h' r' ρ H : ℝ} (o : OnRound A R h r ρ H) :
    OnRound A R' h' r' ρ H ↔ 2 * (R - R') * ρ + 2 * A * (h - h') * H =
      R * R - R' * R' + A * (h * h - h' * h') - r * r + r' * r' := by
  unfold OnRound at *; constructor <;> intro k
  · linear_combination k - o
  · linear_combination o + k

theorem rounds_spec {a2 R h r R' h' r' : Surd} (fa : a2.Fit) (fR : R.Fit) (fh : h.Fit) (fr : r.Fit) (fR' : R'.Fit)
    (fh' : h'.Fit) (fr' : r'.Fit) {l : List (Surd × Surd)} (e : Section.rounds a2 R h r R' h' r' = .ok l) :
    (∀ x ∈ l, Found x (fun ρ H => OnRound a2.val R.val h.val r.val ρ H ∧ OnRound a2.val R'.val h'.val r'.val ρ H)) ∧
    (0 < a2.val → ¬ (R.val = R'.val ∧ h.val = h'.val ∧ r.val ^ 2 = r'.val ^ 2) →
      ∀ H ρ, 0 < ρ → OnRound a2.val R.val h.val r.val ρ H → OnRound a2.val R'.val h'.val r'.val ρ H →
        ∃ x ∈ l, x.1.val = H ∧ x.2.val = ρ ^ 2) := by
  have mf := fun {x y : Surd} (hx : x.Fit) (hy : y.Fit) => (mul_fit hx hy).1
  have mv := fun {x y : Surd} (hx : x.Fit) (hy : y.Fit) => val_mul hx.real hy.real
  have two : (2 : Surd).Fit := Surd.fit_ofRat 2
  have v2 : (2 : Surd).val = 2 := by rw [show (2 : Surd) = Surd.ofRat 2 from rfl, Surd.val_ofRat]; norm_num
  have fk : (R * R - R' * R' + a2 * (h * h - h' * h') - r * r + r' * r').Fit :=
    (add_fit (sub_fit (add_fit (sub_fit (mf fR fR) (mf fR' fR')).1 (mf fa (sub_fit (mf fh fh) (mf fh' fh')).1)).1
      (mf fr fr)).1 (mf fr' fr')).1
  have vk : (R * R - R' * R' + a2 * (h * h - h' * h') - r * r + r' * r').val =
      R.val * R.val - R'.val * R'.val + a2.val * (h.val * h.val - h'.val * h'.val) - r.val * r.val + r'.val * r'.val := by
    rw [val_add, val_sub, val_add, val_sub, mv fR fR, mv fR' fR', mv fa (sub_fit (mf fh fh) (mf fh' fh')).1, val_sub,
      mv fh fh, mv fh' fh', mv fr fr, mv fr' fr']
  have fdR := mf two (sub_fit fR fR').1
  have vdR : (2 * (R - R')).val = 2 * (R.val - R'.val) := by rw [mv two (sub_fit fR fR').1, v2, val_sub]
  have fdh := mf (mf two fa) (sub_fit fh fh').1
  have vdh : (2 * a2 * (h - h')).val = 2 * a2.val * (h.val - h'.val) := by
    rw [mv (mf two fa) (sub_fit fh fh').1, mv two fa, v2, val_sub]
  unfold Section.rounds at e
  dsimp only at e
  by_cases zR : (2 * (R - R')).isZero = true
  · rw [if_pos zR] at e
    have zR' := (isZero_spec fdR).1 zR
    rw [vdR] at zR'
    by_cases zh : (2 * a2 * (h - h')).isZero = true
    · rw [if_pos zh] at e; cases e
      refine ⟨by simp, fun a0 nd H ρ ρ0 o o' => absurd ?_ nd⟩
      have zh' := (isZero_spec fdh).1 zh; rw [vdh] at zh'
      have e1 : R.val = R'.val := by linarith
      have e2 : h.val = h'.val := by
        rcases mul_eq_zero.1 zh' with k | k
        · linarith
        · linarith
      refine ⟨e1, e2, ?_⟩
      have := (rounds_line o).1 o'; rw [e1, e2] at this; nlinarith
    · rw [if_neg zh] at e
      have dq := div_spec fk fdh
      have dh0 : 2 * a2.val * (h.val - h'.val) ≠ 0 := fun k => zh ((isZero_spec fdh).2 (by rw [vdh]; exact k))
      obtain ⟨S, K⟩ := height_spec fa fR fh fr dq.1 e
      have d2 : a2.val ≠ 0 := fun k => dh0 (by rw [k]; ring)
      have d3 : h.val - h'.val ≠ 0 := fun k => dh0 (by rw [k]; ring)
      refine ⟨fun x m => ?_, fun a0 nd H ρ ρ0 o o' => ?_⟩
      · obtain ⟨f1, f2, ρ, ρ0, e2, on⟩ := (S x m).2
        refine ⟨f1, f2, ρ, ρ0, e2, on, (rounds_line on).2 ?_⟩
        rw [(S x m).1, dq.2, vk, vdh, zR']; field_simp; ring
      · have ln := (rounds_line o).1 o'
        rw [zR'] at ln
        obtain ⟨x, mx, x1, x2⟩ := K ρ ρ0 (by
          rw [dq.2, vk, vdh, show (R.val * R.val - R'.val * R'.val + a2.val * (h.val * h.val - h'.val * h'.val) - r.val * r.val +
            r'.val * r'.val) / (2 * a2.val * (h.val - h'.val)) = H by rw [div_eq_iff dh0]; linarith]; exact o)
        refine ⟨x, mx, by rw [x1, dq.2, vk, vdh, div_eq_iff dh0]; linarith, x2⟩
  · rw [if_neg zR] at e
    have dR0 : 2 * (R.val - R'.val) ≠ 0 := fun k => zR ((isZero_spec fdR).2 (by rw [vdR]; exact k))
    have d1 : R.val - R'.val ≠ 0 := fun k => dR0 (by rw [k]; ring)
    have dm := div_spec fdh fdR
    have db := div_spec fk fdR
    obtain ⟨S, K⟩ := slant_spec fa (neg_fit dm.1).1 db.1 fR fh fr e
    have vm : (-(2 * a2 * (h - h') / (2 * (R - R')))).val = -(2 * a2.val * (h.val - h'.val) / (2 * (R.val - R'.val))) := by
      rw [val_neg, dm.2, vdh, vdR]
    have vb : (( R * R - R' * R' + a2 * (h * h - h' * h') - r * r + r' * r') / (2 * (R - R'))).val =
        (R.val * R.val - R'.val * R'.val + a2.val * (h.val * h.val - h'.val * h'.val) - r.val * r.val + r'.val * r'.val) /
          (2 * (R.val - R'.val)) := by rw [db.2, vk, vdR]
    rw [vm, vb] at S K
    refine ⟨fun x m => ?_, fun a0 nd H ρ ρ0 o o' => K a0 H ρ ρ0 ?_ o⟩
    · obtain ⟨f1, f2, ρ, ρ0, e2, er, on⟩ := S x m
      refine ⟨f1, f2, ρ, ρ0, e2, on, (rounds_line on).2 ?_⟩
      have c1 : 2 * (R.val - R'.val) * (2 * a2.val * (h.val - h'.val) / (2 * (R.val - R'.val))) =
          2 * a2.val * (h.val - h'.val) := by field_simp
      have c2 : 2 * (R.val - R'.val) * ((R.val * R.val - R'.val * R'.val + a2.val * (h.val * h.val - h'.val * h'.val) -
          r.val * r.val + r'.val * r'.val) / (2 * (R.val - R'.val))) = R.val * R.val - R'.val * R'.val +
          a2.val * (h.val * h.val - h'.val * h'.val) - r.val * r.val + r'.val * r'.val := by field_simp
      rw [er]; linear_combination (-x.1.val) * c1 + c2
    · have ln := (rounds_line o).1 o'
      field_simp; linarith

/-- `s.kind` is the index of the kind of the profile `s`, among the five kinds. -/
def Section.kind : Section → Nat
  | .level .. => 0 | .square .. => 1 | .round .. => 2 | .conic .. => 3 | .cubic .. => 4

/-- `s.Holds A ρ h` holds when the point at distance `ρ` from the axis and at height `h` lies on the profile `s`, where
`A` is the squared length of the axis. -/
def Section.Holds (A : ℝ) : Section → ℝ → ℝ → Prop
  | .level h0, _, h => h = h0.val
  | .square p q s, ρ, h => ρ ^ 2 = p.val + q.val * h + s.val * h ^ 2
  | .round R h0 r, ρ, h => OnRound A R.val h0.val r.val ρ h
  | .conic q, ρ, h => q.cv ρ h = 0
  | .cubic o v w b, ρ, h => ∃ t : ℝ, ρ = o.1.val + t ^ 2 * v.1.val + (t ^ 3 + b.val * t) * w.1.val ∧
      h = o.2.val + t ^ 2 * v.2.val + (t ^ 3 + b.val * t) * w.2.val

def Section.Fit : Section → Prop
  | .level h => h.Fit
  | .square p q s => p.Fit ∧ q.Fit ∧ s.Fit
  | .round R h r => R.Fit ∧ h.Fit ∧ r.Fit
  | .conic q => q.Fit
  | .cubic o v w b => o.1.Fit ∧ o.2.Fit ∧ v.1.Fit ∧ v.2.Fit ∧ w.1.Fit ∧ w.2.Fit ∧ b.Fit

theorem conic?_spec {a2 : Surd} (fa : a2.Fit) {s : Section} (hs : s.Fit) {c : Conic} (e : s.conic? a2 = some c) :
    c.Fit ∧ ∀ ρ h, c.cv ρ h = 0 ↔ s.Holds a2.val ρ h := by
  have mf := fun {x y : Surd} (hx : x.Fit) (hy : y.Fit) => (mul_fit hx hy).1
  have mv := fun {x y : Surd} (hx : x.Fit) (hy : y.Fit) => val_mul hx.real hy.real
  have two : (2 : Surd).Fit := Surd.fit_ofRat 2
  have v2 : (2 : Surd).val = 2 := by rw [show (2 : Surd) = Surd.ofRat 2 from rfl, Surd.val_ofRat]; norm_num
  have one : (1 : Surd).Fit := Surd.fit_ofRat 1
  cases s with
  | level h => cases e
  | cubic o v w b => cases e
  | conic q => cases e; exact ⟨hs, fun _ _ => Iff.rfl⟩
  | square p q s =>
    cases e
    obtain ⟨fp, fq, fs⟩ := hs
    refine ⟨⟨one, Poly.fit_zero, (neg_fit fs).1, Poly.fit_zero, (neg_fit fq).1, (neg_fit fp).1⟩, fun ρ h => ?_⟩
    simp only [Conic.cv, sq, Section.Holds, val_neg, Surd.val_one, Poly.val_zero]
    constructor <;> intro k <;> linarith
  | round R h r =>
    cases e
    obtain ⟨fR, fh, fr⟩ := hs
    refine ⟨⟨one, Poly.fit_zero, fa, (neg_fit (mf two fR)).1, (neg_fit (mf (mf two fa) fh)).1,
      (sub_fit (add_fit (mf fR fR) (mf (mf fa fh) fh)).1 (mf fr fr)).1⟩, fun ρ H => ?_⟩
    simp only [Conic.cv, sq, Section.Holds, OnRound, val_neg, Surd.val_one, Poly.val_zero, val_sub, val_add, mv two fR,
      mv (mf two fa) fh, mv two fa, v2, mv fR fR, mv (mf fa fh) fh, mv fa fh, mv fr fr]
    constructor <;> intro k <;> linarith

theorem Found.mono {x : Surd × Surd} {P Q : ℝ → ℝ → Prop} (h : Found x P) (k : ∀ ρ, 0 < ρ → P ρ x.1.val → Q ρ x.1.val) :
    Found x Q := by
  obtain ⟨f1, f2, ρ, ρ0, e, p⟩ := h; exact ⟨f1, f2, ρ, ρ0, e, k ρ ρ0 p⟩

/-- Every point `Conic.meet` gives for two profiles that are conics lies on both. -/
theorem others_of {a2 : Surd} (fa : a2.Fit) {s t : Section} (hs : s.Fit) (ht : t.Fit) {p q : Conic}
    (hp : s.conic? a2 = some p) (hq : t.conic? a2 = some q) {l} (e : p.meet q = .ok l) :
    ∀ x ∈ l, Found x (fun ρ H => s.Holds a2.val ρ H ∧ t.Holds a2.val ρ H) := by
  obtain ⟨fp, ep⟩ := conic?_spec fa hs hp
  obtain ⟨fq, eq⟩ := conic?_spec fa ht hq
  intro x m
  obtain ⟨f1, f2, ρ, ρ0, e2, P, Q⟩ := (meet_spec fp fq e).1 x m
  exact ⟨f1, f2, ρ, ρ0, e2, (ep _ _).1 P, (eq _ _).1 Q⟩

theorem level_conic {a2 h : Surd} {q : Conic} (fh : h.Fit) (hq : q.Fit) {l}
    (e : Section.meet a2 (.level h) (.conic q) = .ok (some l)) :
    ∀ x ∈ l, Found x (fun ρ H => (Section.level h).Holds a2.val ρ H ∧ (Section.conic q).Holds a2.val ρ H) := by
  have mf := fun {x y : Surd} (hx : x.Fit) (hy : y.Fit) => (mul_fit hx hy).1
  have mv := fun {x y : Surd} (hx : x.Fit) (hy : y.Fit) => val_mul hx.real hy.real
  unfold Section.meet at e
  dsimp only at e
  cases er : Curve.roots q.xx (q.xy * h + q.x) (q.at_ 0 h) with
  | error _ => rw [er] at e; cases e
  | ok rs =>
  rw [er] at e
  dsimp only [bind, Except.bind, pure, Except.pure] at e
  cases (Except.ok.inj e)
  obtain ⟨qa, qb, qc, qd, qe, qf⟩ := hq
  have a0 := at_val ⟨qa, qb, qc, qd, qe, qf⟩ Poly.fit_zero fh
  obtain ⟨S, -⟩ := curve_roots_spec qa (add_fit (mf qb fh) qd).1 a0.1 er
  intro x m
  simp only [List.mem_map, List.mem_filter, decide_eq_true_eq] at m
  obtain ⟨r, ⟨mr, sg⟩, rfl⟩ := m
  obtain ⟨fr, vr⟩ := S r mr
  rw [val_add, mv qb fh, a0.2, Poly.val_zero] at vr
  refine ⟨fh, mf fr fr, r.val, (pos_iff fr).1 sg, by rw [mv fr fr]; ring, rfl, ?_⟩
  simp only [Section.Holds, Conic.cv, sq] at vr ⊢; linarith

/-- A cone `ρ² = p + q h + s h²` with `q² = 4 p s` and `s` positive contains the two lines `ρ = ±(k h + q / 2k)`, where
`k² = s`. -/
theorem cone_lines {p q s k : ℝ} (k0 : 0 < k) (ks : k ^ 2 = s) (d : q * q - 4 * p * s = 0) (ρ H : ℝ) :
    (ρ = k * H + q / (2 * k) ∨ ρ = -k * H + -(q / (2 * k))) → ρ ^ 2 = p + q * H + s * H ^ 2 := by
  have : p = q ^ 2 / (4 * k ^ 2) := by
    rw [eq_div_iff (by positivity), ks]; linear_combination -d
  rintro (e | e) <;> rw [e, this, ← ks] <;> field_simp <;> ring

theorem Found.swap {x : Surd × Surd} {P Q : ℝ → ℝ → Prop} (h : Found x fun ρ H => P ρ H ∧ Q ρ H) :
    Found x fun ρ H => Q ρ H ∧ P ρ H := h.mono fun _ _ ⟨a, b⟩ => ⟨b, a⟩

theorem square_conic {a2 p q s : Surd} {c : Conic} (fa : a2.Fit) (fp : p.Fit) (fq : q.Fit) (fs : s.Fit) (hc : c.Fit)
    {S T : Section} (st : S = .square p q s ∧ T = .conic c ∨ S = .conic c ∧ T = .square p q s) {l}
    (e : Section.meet a2 S T = .ok (some l)) :
    ∀ x ∈ l, Found x (fun ρ H => (Section.square p q s).Holds a2.val ρ H ∧ (Section.conic c).Holds a2.val ρ H) := by
  have mf := fun {x y : Surd} (hx : x.Fit) (hy : y.Fit) => (mul_fit hx hy).1
  have mv := fun {x y : Surd} (hx : x.Fit) (hy : y.Fit) => val_mul hx.real hy.real
  have two : (2 : Surd).Fit := Surd.fit_ofRat 2
  have four : (4 : Surd).Fit := Surd.fit_ofRat 4
  have v2 : (2 : Surd).val = 2 := by rw [show (2 : Surd) = Surd.ofRat 2 from rfl, Surd.val_ofRat]; norm_num
  have v4 : (4 : Surd).val = 4 := by rw [show (4 : Surd) = Surd.ofRat 4 from rfl, Surd.val_ofRat]; norm_num
  rcases st with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> unfold Section.meet at e <;> dsimp only at e
  all_goals
    by_cases cy : (q.isZero && s.isZero) = true
    · rw [if_pos cy] at e
      simp only [Bool.and_eq_true] at cy
      cases er : rootOf "a cylinder's radius" p with
      | error _ => rw [er] at e; cases e
      | ok b =>
      rw [er] at e; dsimp only [bind, Except.bind] at e
      cases ea : Section.across 0 b c with
      | error _ => rw [ea] at e; cases e
      | ok L =>
      rw [ea] at e; dsimp only [pure, Except.pure] at e
      cases (Except.ok.inj e)
      obtain ⟨fb, vb⟩ := rootOf_spec fp er
      intro x m
      refine ((across_spec Poly.fit_zero fb hc ea).1 x m).mono fun ρ ρ0 ⟨er', P⟩ => ⟨?_, P⟩
      simp only [Section.Holds, (isZero_spec fq).1 cy.1, (isZero_spec fs).1 cy.2, Poly.val_zero] at er' ⊢
      rw [er', vb, zero_mul, zero_add, Real.sq_sqrt (by
        by_contra k; push_neg at k; rw [vb, Real.sqrt_eq_zero'.2 k.le] at er'; linarith)]; ring
    rw [if_neg cy] at e
    by_cases co : (decide (s.sign > 0) && (q * q - 4 * p * s).isZero) = true
    · rw [if_pos co] at e
      simp only [Bool.and_eq_true, decide_eq_true_eq] at co
      have s0 := (pos_iff fs).1 co.1
      have fd := (sub_fit (mf fq fq) (mf (mf four fp) fs)).1
      have d := (isZero_spec fd).1 co.2
      rw [val_sub, mv fq fq, mv (mf four fp) fs, mv four fp, v4] at d
      cases ek : rootOf "a cone's angle" s with
      | error _ => rw [ek] at e; cases e
      | ok k =>
      rw [ek] at e; dsimp only [bind, Except.bind] at e
      obtain ⟨fk, vk⟩ := rootOf_spec fs ek
      have k0 : 0 < k.val := by rw [vk]; exact Real.sqrt_pos.2 s0
      have ks : k.val ^ 2 = s.val := by rw [vk, Real.sq_sqrt s0.le]
      have db := div_spec fq (mf two fk)
      have vb : (q / (2 * k)).val = q.val / (2 * k.val) := by rw [db.2, mv two fk, v2]
      cases e1 : Section.across k (q / (2 * k)) c with
      | error _ => rw [e1] at e; cases e
      | ok L1 =>
      rw [e1] at e; dsimp only [bind, Except.bind] at e
      cases e2 : Section.across (-k) (-(q / (2 * k))) c with
      | error _ => rw [e2] at e; cases e
      | ok L2 =>
      rw [e2] at e; dsimp only [pure, Except.pure] at e
      cases (Except.ok.inj e)
      intro x m
      rcases List.mem_append.1 m with m | m
      · refine ((across_spec fk db.1 hc e1).1 x m).mono fun ρ ρ0 ⟨er', P⟩ => ⟨?_, P⟩
        rw [vb] at er'
        exact cone_lines k0 ks (by linear_combination d) ρ _ (.inl er')
      · refine ((across_spec (neg_fit fk).1 (neg_fit db.1).1 hc e2).1 x m).mono fun ρ ρ0 ⟨er', P⟩ => ⟨?_, P⟩
        rw [val_neg, val_neg, vb] at er'
        exact cone_lines k0 ks (by linear_combination d) ρ _ (.inr er')
    rw [if_neg co] at e
    split at e
    · rename_i P Q hpq
      simp only [Prod.mk.injEq] at hpq
      cases em : P.meet Q with
      | error _ => rw [em] at e; cases e
      | ok L =>
      rw [em] at e; dsimp only [bind, Except.bind, pure, Except.pure] at e
      cases (Except.ok.inj e)
      first
      | exact others_of fa (s := .square p q s) (t := .conic c) ⟨fp, fq, fs⟩ hc hpq.1 hpq.2 em
      | exact fun x m => (others_of fa (s := .conic c) (t := .square p q s) hc ⟨fp, fq, fs⟩ hpq.1 hpq.2 em x m).swap
    · cases e

theorem level_cubic {a2 h b : Surd} {o v w : Surd × Surd} (fh : h.Fit)
    (hc : (Section.cubic o v w b).Fit) {l} (e : Section.meet a2 (.level h) (.cubic o v w b) = .ok (some l)) :
    ∀ x ∈ l, Found x (fun ρ H => (Section.level h).Holds a2.val ρ H ∧ (Section.cubic o v w b).Holds a2.val ρ H) := by
  obtain ⟨o1, o2, v1, v2, w1, w2, fb⟩ := hc
  have mf := fun {x y : Surd} (hx : x.Fit) (hy : y.Fit) => (mul_fit hx hy).1
  have mv := fun {x y : Surd} (hx : x.Fit) (hy : y.Fit) => val_mul hx.real hy.real
  have af := fun {x y : Surd} (hx : x.Fit) (hy : y.Fit) => (add_fit hx hy).1
  unfold Section.meet at e
  dsimp only at e
  set P := Poly.trim [o.2 - h, b * w.2, v.2, w.2] with hP
  have tP := Poly.trim_spec (l := [o.2 - h, b * w.2, v.2, w.2]) (fun x m => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl | rfl
    exacts [(sub_fit o2 fh).1, mf fb w2, v2, w2])
  rw [← hP] at tP
  cases es : solved 4 P with
  | error _ => rw [es] at e; cases e
  | ok ts =>
  rw [es] at e; dsimp only [bind, Except.bind, pure, Except.pure] at e
  cases (Except.ok.inj e)
  have P0 : P.real ≠ 0 := fun k => by
    have z := (Poly.isZero_spec tP.1).2 k
    unfold solved at es; rw [if_pos z] at es; cases es
  have dg : P.real.natDegree ≤ 4 := by
    have := (Poly.degree_spec tP.1 P0).1; have := tP.2.2; simp at this; omega
  have S := (solved_spec 4 tP.1 P0 dg es).1
  have ev : ∀ t, P.real.eval t = (o.2.val - h.val) + t * ((b * w.2).val + t * (v.2.val + t * w.2.val)) := fun t => by
    rw [tP.2.1]; simp [val_sub]; left; ring
  intro x m
  obtain ⟨t, mt, fx⟩ := List.mem_filterMap.1 m
  obtain ⟨ft, rt⟩ := S t mt
  rw [ev, mv fb w2] at rt
  have fr := af (af o1 (mf (mf ft ft) v1)) (mf (af (mf (mf ft ft) ft) (mf fb ft)) w1)
  split_ifs at fx with k
  cases fx
  refine ⟨fh, mf fr fr, _, (pos_iff fr).1 k, by rw [mv fr fr]; ring, rfl, t.val, ?_, ?_⟩
  · rw [val_add, val_add, mv (mf ft ft) v1, mv ft ft, mv (af (mf (mf ft ft) ft) (mf fb ft)) w1, val_add,
      mv (mf ft ft) ft, mv ft ft, mv fb ft]; ring
  · linear_combination -rt

/-- At a height where `ρ² = p + q h + s h²` is positive, the point lies on the profile `Section.square p q s`. -/
theorem square_at {A : ℝ} {p q s h : Surd} (fp : p.Fit) (fq : q.Fit) (fs : s.Fit) (fh : h.Fit) (k : (p + q * h + s * h * h).sign > 0)
    {Q : ℝ → ℝ → Prop} (hQ : ∀ ρ, ρ ^ 2 = p.val + q.val * h.val + s.val * h.val ^ 2 → Q ρ h.val) :
    Found (h, p + q * h + s * h * h) (fun ρ H => (Section.square p q s).Holds A ρ H ∧ Q ρ H) := by
  have mf := fun {x y : Surd} (hx : x.Fit) (hy : y.Fit) => (mul_fit hx hy).1
  have mv := fun {x y : Surd} (hx : x.Fit) (hy : y.Fit) => val_mul hx.real hy.real
  have fr := (add_fit (add_fit fp (mf fq fh)).1 (mf (mf fs fh) fh)).1
  have r0 := (pos_iff fr).1 k
  have vr : (p + q * h + s * h * h).val = p.val + q.val * h.val + s.val * h.val ^ 2 := by
    rw [val_add, val_add, mv fq fh, mv (mf fs fh) fh, mv fs fh]; ring
  have e : √(p + q * h + s * h * h).val ^ 2 = p.val + q.val * h.val + s.val * h.val ^ 2 := by rw [Real.sq_sqrt r0.le, vr]
  exact ⟨fh, fr, √(p + q * h + s * h * h).val, Real.sqrt_pos.2 r0, Real.sq_sqrt r0.le, e, hQ _ e⟩

theorem level_square {a2 h p q s : Surd} (fh : h.Fit) (fp : p.Fit) (fq : q.Fit) (fs : s.Fit) {l}
    (e : Section.meet a2 (.level h) (.square p q s) = .ok (some l)) :
    ∀ x ∈ l, Found x (fun ρ H => (Section.level h).Holds a2.val ρ H ∧ (Section.square p q s).Holds a2.val ρ H) := by
  unfold Section.meet at e
  dsimp only [pure, Except.pure] at e
  cases (Except.ok.inj e)
  intro x m
  split_ifs at m with k
  · rw [List.mem_singleton.1 m]
    exact (square_at fp fq fs fh k (Q := fun _ H => H = h.val) (A := a2.val) (fun _ _ => rfl)).mono
      fun ρ _ ⟨a, b⟩ => ⟨b, a⟩
  · simp at m

theorem level_round {a2 h R h0 r : Surd} (fa : a2.Fit) (fh : h.Fit) (fR : R.Fit) (f0 : h0.Fit) (fr : r.Fit) {l}
    (e : Section.meet a2 (.level h) (.round R h0 r) = .ok (some l)) :
    ∀ x ∈ l, Found x (fun ρ H => (Section.level h).Holds a2.val ρ H ∧ (Section.round R h0 r).Holds a2.val ρ H) := by
  unfold Section.meet at e
  dsimp only at e
  cases eh : Section.height a2 R h0 r h with
  | error _ => rw [eh] at e; cases e
  | ok L =>
  rw [eh] at e; dsimp only [bind, Except.bind, pure, Except.pure] at e
  cases (Except.ok.inj e)
  intro x m
  obtain ⟨x1, F⟩ := (height_spec fa fR f0 fr fh eh).1 x m
  exact F.mono fun ρ _ o => ⟨by show x.1.val = h.val; rw [x1], o⟩

theorem square_square {a2 p q s p' q' s' : Surd} (fp : p.Fit) (fq : q.Fit) (fs : s.Fit) (fp' : p'.Fit) (fq' : q'.Fit)
    (fs' : s'.Fit) {l} (e : Section.meet a2 (.square p q s) (.square p' q' s') = .ok (some l)) :
    ∀ x ∈ l, Found x (fun ρ H => (Section.square p q s).Holds a2.val ρ H ∧ (Section.square p' q' s').Holds a2.val ρ H) := by
  unfold Section.meet at e
  dsimp only at e
  cases er : Curve.roots (s - s') (q - q') (p - p') with
  | error _ => rw [er] at e; cases e
  | ok hs =>
  rw [er] at e; dsimp only [bind, Except.bind, pure, Except.pure] at e
  cases (Except.ok.inj e)
  obtain ⟨S, -⟩ := curve_roots_spec (sub_fit fs fs').1 (sub_fit fq fq').1 (sub_fit fp fp').1 er
  intro x m
  obtain ⟨h, mh, fx⟩ := List.mem_filterMap.1 m
  obtain ⟨fh, rh⟩ := S h mh
  rw [val_sub, val_sub, val_sub] at rh
  split_ifs at fx with k
  cases fx
  exact (square_at fp fq fs fh k (A := a2.val) (Q := (Section.square p' q' s').Holds a2.val) fun ρ e => by
    show _ = _; rw [e]; linear_combination rh).mono fun ρ _ x => x

theorem round_round {a2 R h r R' h' r' : Surd} (fa : a2.Fit) (fR : R.Fit) (fh : h.Fit) (fr : r.Fit) (fR' : R'.Fit)
    (fh' : h'.Fit) (fr' : r'.Fit) {l} (e : Section.meet a2 (.round R h r) (.round R' h' r') = .ok (some l)) :
    ∀ x ∈ l, Found x (fun ρ H => (Section.round R h r).Holds a2.val ρ H ∧ (Section.round R' h' r').Holds a2.val ρ H) := by
  unfold Section.meet at e
  dsimp only at e
  cases er : Section.rounds a2 R h r R' h' r' with
  | error _ => rw [er] at e; cases e
  | ok L =>
  rw [er] at e; dsimp only [bind, Except.bind, pure, Except.pure] at e
  cases (Except.ok.inj e)
  exact (rounds_spec fa fR fh fr fR' fh' fr' er).1

theorem conic_conic {a2 : Surd} {c d : Conic} (fa : a2.Fit) (hc : c.Fit) (hd : d.Fit) {l}
    (e : Section.meet a2 (.conic c) (.conic d) = .ok (some l)) :
    ∀ x ∈ l, Found x (fun ρ H => (Section.conic c).Holds a2.val ρ H ∧ (Section.conic d).Holds a2.val ρ H) := by
  unfold Section.meet at e
  dsimp only [Section.conic?] at e
  cases em : c.meet d with
  | error _ => rw [em] at e; cases e
  | ok L =>
  rw [em] at e; dsimp only [bind, Except.bind, pure, Except.pure] at e
  cases (Except.ok.inj e)
  exact others_of fa (s := .conic c) (t := .conic d) hc hd rfl rfl em

theorem conic_round_meet {a2 R h r : Surd} {c : Conic} (fa : a2.Fit) (hc : c.Fit) (hr : (Section.round R h r).Fit) {l}
    (e : Section.meet a2 (.conic c) (.round R h r) = .ok (some l)) :
    ∀ x ∈ l, Found x (fun ρ H => (Section.conic c).Holds a2.val ρ H ∧ (Section.round R h r).Holds a2.val ρ H) := by
  unfold Section.meet at e
  dsimp only [Section.conic?] at e
  cases em : c.meet ⟨1, 0, a2, -(2 * R), -(2 * a2 * h), R * R + a2 * h * h - r * r⟩ with
  | error _ => rw [em] at e; cases e
  | ok L =>
  rw [em] at e; dsimp only [bind, Except.bind, pure, Except.pure] at e
  cases (Except.ok.inj e)
  exact others_of fa (s := .conic c) (t := .round R h r) hc hr rfl rfl em

theorem round_conic_meet {a2 R h r : Surd} {c : Conic} (fa : a2.Fit) (hc : c.Fit) (hr : (Section.round R h r).Fit) {l}
    (e : Section.meet a2 (.round R h r) (.conic c) = .ok (some l)) :
    ∀ x ∈ l, Found x (fun ρ H => (Section.round R h r).Holds a2.val ρ H ∧ (Section.conic c).Holds a2.val ρ H) := by
  unfold Section.meet at e
  dsimp only [Section.conic?] at e
  cases em : Conic.meet ⟨1, 0, a2, -(2 * R), -(2 * a2 * h), R * R + a2 * h * h - r * r⟩ c with
  | error _ => rw [em] at e; cases e
  | ok L =>
  rw [em] at e; dsimp only [bind, Except.bind, pure, Except.pure] at e
  cases (Except.ok.inj e)
  exact others_of fa (s := .round R h r) (t := .conic c) hr hc rfl rfl em

theorem square_round {a2 p q s R h0 r : Surd} (fa : a2.Fit) (a0 : 0 < a2.val) (fp : p.Fit) (fq : q.Fit) (fs : s.Fit)
    (fR : R.Fit) (f0 : h0.Fit) (fr : r.Fit) {S T : Section}
    (st : S = .square p q s ∧ T = .round R h0 r ∨ S = .round R h0 r ∧ T = .square p q s) {l}
    (e : Section.meet a2 S T = .ok (some l)) :
    ∀ x ∈ l, Found x (fun ρ H => (Section.square p q s).Holds a2.val ρ H ∧ (Section.round R h0 r).Holds a2.val ρ H) := by
  have mf := fun {x y : Surd} (hx : x.Fit) (hy : y.Fit) => (mul_fit hx hy).1
  have mv := fun {x y : Surd} (hx : x.Fit) (hy : y.Fit) => val_mul hx.real hy.real
  have two : (2 : Surd).Fit := Surd.fit_ofRat 2
  have four : (4 : Surd).Fit := Surd.fit_ofRat 4
  have v2 : (2 : Surd).val = 2 := by rw [show (2 : Surd) = Surd.ofRat 2 from rfl, Surd.val_ofRat]; norm_num
  have v4 : (4 : Surd).val = 4 := by rw [show (4 : Surd) = Surd.ofRat 4 from rfl, Surd.val_ofRat]; norm_num
  rcases st with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> unfold Section.meet at e <;> dsimp only at e
  all_goals
    by_cases cy : (q.isZero && s.isZero) = true
    · rw [if_pos cy] at e
      simp only [Bool.and_eq_true] at cy
      cases er : rootOf "a cylinder's radius" p with
      | error _ => rw [er] at e; cases e
      | ok b =>
      rw [er] at e; dsimp only [bind, Except.bind] at e
      cases ea : Section.slant a2 0 b R h0 r with
      | error _ => rw [ea] at e; cases e
      | ok L =>
      rw [ea] at e; dsimp only [pure, Except.pure] at e
      cases (Except.ok.inj e)
      obtain ⟨fb, vb⟩ := rootOf_spec fp er
      intro x m
      refine ((slant_spec fa Poly.fit_zero fb fR f0 fr ea).1 x m).mono fun ρ ρ0 ⟨er', P⟩ => ⟨?_, P⟩
      simp only [Section.Holds, (isZero_spec fq).1 cy.1, (isZero_spec fs).1 cy.2, Poly.val_zero] at er' ⊢
      rw [er', vb, zero_mul, zero_add, Real.sq_sqrt (by
        by_contra k; push_neg at k; rw [vb, Real.sqrt_eq_zero'.2 k.le] at er'; linarith)]; ring
    rw [if_neg cy] at e
    by_cases ba : (s == -a2) = true
    · rw [if_pos ba] at e
      have sv : s.val = -a2.val := by rw [(beq_spec fs (neg_fit fa).1).1 ba, val_neg]
      have dh := div_spec fq (mf two fa)
      have vh : (q / (2 * a2)).val = q.val / (2 * a2.val) := by rw [dh.2, mv two fa, v2]
      have fx := (add_fit fp (mf (mf fa dh.1) dh.1)).1
      cases er : rootOf "a ball's radius" (p + a2 * (q / (2 * a2)) * (q / (2 * a2))) with
      | error _ => rw [er] at e; cases e
      | ok rb =>
      rw [er] at e; dsimp only [bind, Except.bind] at e
      cases ea : Section.rounds a2 0 (q / (2 * a2)) rb R h0 r with
      | error _ => rw [ea] at e; cases e
      | ok L =>
      rw [ea] at e; dsimp only [pure, Except.pure] at e
      cases (Except.ok.inj e)
      obtain ⟨fb, vb⟩ := rootOf_spec fx er
      have vx : (p + a2 * (q / (2 * a2)) * (q / (2 * a2))).val = p.val + a2.val * (q.val / (2 * a2.val)) ^ 2 := by
        rw [val_add, mv (mf fa dh.1) dh.1, mv fa dh.1, vh]; ring
      intro x m
      refine ((rounds_spec fa Poly.fit_zero dh.1 fb fR f0 fr ea).1 x m).mono fun ρ ρ0 ⟨B, P⟩ => ⟨?_, P⟩
      simp only [OnRound, Poly.val_zero, vh, vb, vx] at B
      have nn : 0 ≤ p.val + a2.val * (q.val / (2 * a2.val)) ^ 2 := by
        by_contra k; push_neg at k; rw [Real.sqrt_eq_zero'.2 k.le] at B; nlinarith [sq_nonneg (x.1.val - q.val / (2 * a2.val))]
      rw [Real.sq_sqrt nn] at B
      show _ = _
      have c2 : 2 * a2.val * (q.val / (2 * a2.val)) = q.val := by field_simp
      rw [sv]; linear_combination B + x.1.val * c2
    rw [if_neg ba] at e
    by_cases co : (decide (s.sign > 0) && (q * q - 4 * p * s).isZero) = true
    · rw [if_pos co] at e
      simp only [Bool.and_eq_true, decide_eq_true_eq] at co
      have s0 := (pos_iff fs).1 co.1
      have fd := (sub_fit (mf fq fq) (mf (mf four fp) fs)).1
      have d := (isZero_spec fd).1 co.2
      rw [val_sub, mv fq fq, mv (mf four fp) fs, mv four fp, v4] at d
      cases ek : rootOf "a cone's angle" s with
      | error _ => rw [ek] at e; cases e
      | ok k =>
      rw [ek] at e; dsimp only [bind, Except.bind] at e
      obtain ⟨fk, vk⟩ := rootOf_spec fs ek
      have k0 : 0 < k.val := by rw [vk]; exact Real.sqrt_pos.2 s0
      have ks : k.val ^ 2 = s.val := by rw [vk, Real.sq_sqrt s0.le]
      have dt := div_spec fq (mf two fs)
      have ft := (neg_fit dt.1).1
      have vt : (k * -(q / (2 * s))).val = -(q.val / (2 * k.val)) := by
        rw [mv fk ft, val_neg, dt.2, mv two fs, v2, ← ks]; field_simp
      cases e1 : Section.slant a2 k (-(k * -(q / (2 * s)))) R h0 r with
      | error _ => rw [e1] at e; cases e
      | ok L1 =>
      rw [e1] at e; dsimp only [bind, Except.bind] at e
      cases e2 : Section.slant a2 (-k) (k * -(q / (2 * s))) R h0 r with
      | error _ => rw [e2] at e; cases e
      | ok L2 =>
      rw [e2] at e; dsimp only [pure, Except.pure] at e
      cases (Except.ok.inj e)
      intro x m
      rcases List.mem_append.1 m with m | m
      · refine ((slant_spec fa fk (neg_fit (mf fk ft)).1 fR f0 fr e1).1 x m).mono fun ρ ρ0 ⟨er', P⟩ => ⟨?_, P⟩
        rw [val_neg, vt, neg_neg] at er'
        exact cone_lines k0 ks (by linear_combination d) ρ _ (.inl er')
      · refine ((slant_spec fa (neg_fit fk).1 (mf fk ft) fR f0 fr e2).1 x m).mono fun ρ ρ0 ⟨er', P⟩ => ⟨?_, P⟩
        rw [val_neg, vt] at er'
        exact cone_lines k0 ks (by linear_combination d) ρ _ (.inr er')
    rw [if_neg co] at e
    split at e
    · rename_i P Q hpq
      simp only [Prod.mk.injEq] at hpq
      cases em : P.meet Q with
      | error _ => rw [em] at e; cases e
      | ok L =>
      rw [em] at e; dsimp only [bind, Except.bind, pure, Except.pure] at e
      cases (Except.ok.inj e)
      first
      | exact others_of fa (s := .square p q s) (t := .round R h0 r) ⟨fp, fq, fs⟩ ⟨fR, f0, fr⟩ hpq.1 hpq.2 em
      | exact fun x m => (others_of fa (s := .round R h0 r) (t := .square p q s) ⟨fR, f0, fr⟩ ⟨fp, fq, fs⟩ hpq.1 hpq.2 em x m).swap
    · cases e

/-- For profiles of different kinds, `Section.meet` does not depend on their order, except for a `square` with a
`round` or a `conic`, or a `conic` with a `round`. These can end in `Conic.meet` of two conics in the order given. -/
theorem meet_swap {a2 : Surd} {s t : Section}
    (k : s.kind ≠ t.kind ∧ s.kind * t.kind ≠ 2 ∧ s.kind * t.kind ≠ 3 ∧ s.kind * t.kind ≠ 6) :
    Section.meet a2 s t = Section.meet a2 t s := by
  cases s <;> cases t <;> simp [Section.kind] at k <;> simp only [Section.meet]

theorem meet_cubic {a2 : Surd} {s t : Section} (k : (s matches .cubic ..) ∧ ¬ (t matches .level _) ∨
      ¬ (s matches .level _) ∧ (t matches .cubic ..)) : Section.meet a2 s t = pure none := by
  cases s <;> cases t <;> simp at k <;> simp only [Section.meet]

/-- Every point `Section.meet` gives lies on both profiles, at a positive distance `ρ` from the axis. It is given by its
height and `ρ²`. -/
theorem section_meet_sound {a2 : Surd} (fa : a2.Fit) (a0 : 0 < a2.val) {s t : Section} (hs : s.Fit) (ht : t.Fit)
    {l : List (Surd × Surd)} (e : Section.meet a2 s t = .ok (some l)) :
    ∀ x ∈ l, Found x (fun ρ H => s.Holds a2.val ρ H ∧ t.Holds a2.val ρ H) := by
  cases s with
  | level h =>
    cases t with
    | level h' => simp only [Section.meet, pure, Except.pure, Except.ok.injEq, Option.some.injEq] at e; subst e; simp
    | square p q s => exact level_square hs ht.1 ht.2.1 ht.2.2 e
    | round R h0 r => exact level_round fa hs ht.1 ht.2.1 ht.2.2 e
    | conic c => exact level_conic hs ht e
    | cubic o v w b => exact level_cubic hs ht e
  | square p q s =>
    cases t with
    | level h => exact fun x m => (level_square ht hs.1 hs.2.1 hs.2.2 (by rwa [meet_swap (by simp [Section.kind])] at e) x m).swap
    | square p' q' s' => exact square_square hs.1 hs.2.1 hs.2.2 ht.1 ht.2.1 ht.2.2 e
    | round R h0 r => exact square_round fa a0 hs.1 hs.2.1 hs.2.2 ht.1 ht.2.1 ht.2.2 (.inl ⟨rfl, rfl⟩) e
    | conic c => exact square_conic fa hs.1 hs.2.1 hs.2.2 ht (.inl ⟨rfl, rfl⟩) e
    | cubic o v w b => rw [meet_cubic (by simp)] at e; cases e
  | round R h0 r =>
    cases t with
    | level h => exact fun x m => (level_round fa ht hs.1 hs.2.1 hs.2.2 (by rwa [meet_swap (by simp [Section.kind])] at e) x m).swap
    | square p q s => exact fun x m => (square_round fa a0 ht.1 ht.2.1 ht.2.2 hs.1 hs.2.1 hs.2.2 (.inr ⟨rfl, rfl⟩) e x m).swap
    | round R' h' r' => exact round_round fa hs.1 hs.2.1 hs.2.2 ht.1 ht.2.1 ht.2.2 e
    | conic c => exact round_conic_meet fa ht hs e
    | cubic o v w b => rw [meet_cubic (by simp)] at e; cases e
  | conic c =>
    cases t with
    | level h => exact fun x m => (level_conic ht hs (by rwa [meet_swap (by simp [Section.kind])] at e) x m).swap
    | square p q s => exact fun x m => (square_conic fa ht.1 ht.2.1 ht.2.2 hs (.inr ⟨rfl, rfl⟩) e x m).swap
    | round R h0 r => exact conic_round_meet fa hs ht e
    | conic d => exact conic_conic fa hs ht e
    | cubic o v w b => rw [meet_cubic (by simp)] at e; cases e
  | cubic o v w b =>
    cases t with
    | level h => exact fun x m => (level_cubic ht hs (by rwa [meet_swap (by simp [Section.kind])] at e) x m).swap
    | _ => rw [meet_cubic (by simp)] at e; cases e

end LeanKernel
