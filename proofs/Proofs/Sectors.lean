import Mathlib.Basic.Real.Basic
import Mathlib.Basic.Sign.Basic
import Mathlib.Tactic

/-!
# Sectors of lines through a point of the plane

Lines through the origin of the plane cut it into sectors. This is the view of an edge of planes along the edge: the
view that shows the edge as a point shows each plane through it as a line, an edge view, as in descriptive geometry's
dihedral angle (Hawk, *Descriptive Geometry*, 6.1). `sample_signs`: every vector lies on the same side of each
line as one of finitely many samples, which are zero, the directions along and across each line, and the sums of two
of those. So a set made of half-planes of the lines is told by its points at the samples alone.

The proof: a vector `w` off every ray lies strictly between the ray nearest it clockwise and the ray nearest it
anticlockwise; no line passes between those two, so their sum is on the same side of each line as `w`.
-/

namespace LeanKernel.Sectors

/-- The dot product of two vectors of the plane. -/
def dt (a b : ℝ × ℝ) : ℝ := a.1 * b.1 + a.2 * b.2

/-- The cross product of two vectors of the plane: positive when `b` is anticlockwise of `a`. -/
def cr (a b : ℝ × ℝ) : ℝ := a.1 * b.2 - a.2 * b.1

/-- `a` turned a quarter anticlockwise. -/
def perp (a : ℝ × ℝ) : ℝ × ℝ := (-a.2, a.1)

/-- The directions along and across each line through the origin square to `n`, both ways. -/
def rays (ns : List (ℝ × ℝ)) : List (ℝ × ℝ) := ns.flatMap fun n => [n, -n, perp n, -perp n]

/-- Zero, the rays, and the sums of two rays. -/
def samples (ns : List (ℝ × ℝ)) : List (ℝ × ℝ) :=
  (0 :: rays ns).flatMap fun a => (0 :: rays ns).map (a + ·)

theorem mem_rays {ns : List (ℝ × ℝ)} {n : ℝ × ℝ} (h : n ∈ ns) :
    n ∈ rays ns ∧ -n ∈ rays ns ∧ perp n ∈ rays ns ∧ -perp n ∈ rays ns := by
  simp only [rays, List.mem_flatMap]
  exact ⟨⟨n, h, by simp⟩, ⟨n, h, by simp⟩, ⟨n, h, by simp⟩, ⟨n, h, by simp⟩⟩

theorem mem_samples {ns : List (ℝ × ℝ)} {a b : ℝ × ℝ} (ha : a ∈ 0 :: rays ns) (hb : b ∈ 0 :: rays ns) :
    a + b ∈ samples ns := List.mem_flatMap.2 ⟨a, ha, List.mem_map.2 ⟨b, hb, rfl⟩⟩

/-- A vector is its parts along `r` and across it. -/
theorem split (r w : ℝ × ℝ) : dt r r • w = dt r w • r + cr r w • perp r := by
  ext <;> simp [dt, cr, perp] <;> ring

theorem cancel {a k : ℝ} {w v : ℝ × ℝ} (h : a • w = k • v) (a0 : a ≠ 0) : w = (k / a) • v := by
  rw [div_eq_inv_mul, ← smul_smul, ← h, smul_smul, inv_mul_cancel₀ a0, one_smul]

theorem dt_self_pos {n : ℝ × ℝ} (h : n ≠ 0) : 0 < dt n n := by
  obtain ⟨a, b⟩ := n
  simp only [dt]
  by_contra h'
  apply h
  have : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
  have : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
  simp_all

theorem sign_smul {c : ℝ} (hc : 0 < c) (n r : ℝ × ℝ) :
    SignType.sign (dt n (c • r)) = SignType.sign (dt n r) := by
  have : dt n (c • r) = c * dt n r := by simp [dt]; ring
  rw [this, sign_mul, sign_pos hc, one_mul]

/-- Two numbers that are not of strictly opposite signs: any positive mixture of them has the sign of their sum. -/
theorem sign_mix {α β A B : ℝ} (α0 : 0 < α) (β0 : 0 < β) (h1 : ¬(0 < A ∧ B < 0)) (h2 : ¬(A < 0 ∧ 0 < B)) :
    SignType.sign (α * A + β * B) = SignType.sign (A + B) := by
  rcases lt_trichotomy A 0 with a | a | a <;> rcases lt_trichotomy B 0 with b | b | b
  · rw [sign_neg (by nlinarith), sign_neg (by linarith)]
  · subst b; rw [sign_neg (by nlinarith), sign_neg (by linarith)]
  · exact absurd ⟨a, b⟩ h2
  · subst a; rw [sign_neg (by nlinarith), sign_neg (by linarith)]
  · subst a b; simp
  · subst a; rw [sign_pos (by nlinarith), sign_pos (by linarith)]
  · exact absurd ⟨a, b⟩ h1
  · subst b; rw [sign_pos (by nlinarith), sign_pos (by linarith)]
  · rw [sign_pos (by nlinarith), sign_pos (by linarith)]

theorem sample_signs (ns : List (ℝ × ℝ)) (w : ℝ × ℝ) :
    ∃ s ∈ samples ns, ∀ n ∈ ns, SignType.sign (dt n s) = SignType.sign (dt n w) := by
  classical
  have z0 : (0 : ℝ × ℝ) ∈ 0 :: rays ns := List.mem_cons_self
  have inR : ∀ {r}, r ∈ rays ns → r ∈ 0 :: rays ns := List.mem_cons_of_mem _
  -- On a ray, or zero: that ray is a sample.
  by_cases along : ∃ r ∈ 0 :: rays ns, ∃ c : ℝ, 0 < c ∧ w = c • r
  · obtain ⟨r, hr, c, c0, rfl⟩ := along
    exact ⟨r + 0, mem_samples hr z0, fun n _ => by rw [add_zero, sign_smul c0]⟩
  simp only [not_exists, not_and] at along
  have w0 : w ≠ 0 := fun e => along 0 z0 1 one_pos (by rw [e, smul_zero])
  have ww := dt_self_pos w0
  -- A vector on the side of `r` with nothing across it is along `r`.
  have onRay : ∀ r ∈ 0 :: rays ns, 0 < dt r w → cr r w = 0 → False := by
    intro r hr d c
    have r0 : r ≠ 0 := by rintro rfl; simp [dt] at d
    have e := split r w
    rw [c, zero_smul, add_zero] at e
    exact along r hr _ (div_pos d (dt_self_pos r0)) (cancel e (dt_self_pos r0).ne')
  -- `w` is on no line.
  have off : ∀ n ∈ ns, n ≠ 0 → dt n w ≠ 0 := by
    intro n hn n0 h
    obtain ⟨-, -, p, q⟩ := mem_rays hn
    have e := split n w
    rw [h, zero_smul, zero_add] at e
    have w' := cancel e (dt_self_pos n0).ne'
    rcases lt_trichotomy (cr n w) 0 with c | c | c
    · exact along _ (inR q) _ (div_pos (neg_pos.2 c) (dt_self_pos n0)) (by rw [smul_neg, ← neg_smul, neg_div, neg_neg]; exact w')
    · exact w0 (by rw [w', c, zero_div, zero_smul])
    · exact along _ (inR p) _ (div_pos c (dt_self_pos n0)) w'
  by_cases none : ∀ n ∈ ns, n = 0
  · exact ⟨0 + 0, mem_samples z0 z0, fun n hn => by rw [none n hn]; simp [dt]⟩
  simp only [not_forall] at none
  obtain ⟨n₀, h₀, n₀0⟩ := none
  obtain ⟨a₁, a₂, a₃, a₄⟩ := mem_rays h₀
  have p0 := off n₀ h₀ n₀0
  have q0 : cr n₀ w ≠ 0 := by
    intro c
    rcases lt_or_gt_of_ne p0 with p | p
    · exact onRay _ (inR a₂) (by simp [dt] at p ⊢; linarith) (by simp [cr] at c ⊢; linarith)
    · exact onRay _ (inR a₁) p c
  have dp : dt (perp n₀) w = cr n₀ w := by simp [dt, cr, perp]; ring
  have cp : cr (perp n₀) w = -dt n₀ w := by simp [dt, cr, perp]; ring
  have dn : ∀ r, dt (-r) w = -dt r w := fun r => by simp [dt]; ring
  have cn : ∀ r, cr (-r) w = -cr r w := fun r => by simp [cr]; ring
  -- The rays strictly within a quarter turn clockwise of `w`, and anticlockwise.
  set C := (rays ns).toFinset.filter fun r => 0 < cr r w ∧ 0 < dt r w
  set C' := (rays ns).toFinset.filter fun r => cr r w < 0 ∧ 0 < dt r w
  have mC : ∀ {r}, r ∈ rays ns → 0 < cr r w → 0 < dt r w → r ∈ C := fun h c d =>
    Finset.mem_filter.2 ⟨List.mem_toFinset.2 h, c, d⟩
  have mC' : ∀ {r}, r ∈ rays ns → cr r w < 0 → 0 < dt r w → r ∈ C' := fun h c d =>
    Finset.mem_filter.2 ⟨List.mem_toFinset.2 h, c, d⟩
  have neC : C.Nonempty := by
    rcases lt_or_gt_of_ne p0 with p | p <;> rcases lt_or_gt_of_ne q0 with q | q
    · exact ⟨_, mC a₂ (by rw [cn]; linarith) (by rw [dn]; linarith)⟩
    · exact ⟨_, mC a₃ (by rw [cp]; linarith) (by rw [dp]; linarith)⟩
    · exact ⟨_, mC a₄ (by rw [cn, cp]; linarith) (by rw [dn, dp]; linarith)⟩
    · exact ⟨_, mC a₁ q p⟩
  have neC' : C'.Nonempty := by
    rcases lt_or_gt_of_ne p0 with p | p <;> rcases lt_or_gt_of_ne q0 with q | q
    · exact ⟨_, mC' a₄ (by rw [cn, cp]; linarith) (by rw [dn, dp]; linarith)⟩
    · exact ⟨_, mC' a₂ (by rw [cn]; linarith) (by rw [dn]; linarith)⟩
    · exact ⟨_, mC' a₁ q p⟩
    · exact ⟨_, mC' a₃ (by rw [cp]; linarith) (by rw [dp]; linarith)⟩
  -- The nearest of each: the one of greatest cotangent of its angle to `w`.
  obtain ⟨r, hr, rmax⟩ := C.exists_max_image (fun r => dt r w / cr r w) neC
  obtain ⟨r', hr', rmax'⟩ := C'.exists_max_image (fun r => dt r w / -cr r w) neC'
  obtain ⟨hr, rc, rd⟩ := Finset.mem_filter.1 hr
  obtain ⟨hr', rc', rd'⟩ := Finset.mem_filter.1 hr'
  replace hr := List.mem_toFinset.1 hr
  replace hr' := List.mem_toFinset.1 hr'
  set K := cr r r'
  have lag : dt w w * K = dt r w * -cr r' w + cr r w * dt r' w := by simp only [K, dt, cr]; ring
  have K0 : 0 < K := by
    have : 0 < dt w w * K := by rw [lag]; nlinarith
    exact pos_of_mul_pos_right this ww.le
  have cramer : ∀ n, K * dt n w = -cr r' w * dt n r + cr r w * dt n r' := fun n => by
    simp only [K, dt, cr]; ring
  -- No line passes strictly between `r` and `r'`.
  have between : ∀ m : ℝ × ℝ, perp m ∈ rays ns → -perp m ∈ rays ns → 0 < dt m r → dt m r' < 0 → False := by
    intro m pm qm A B
    set z := dt m r • r' - dt m r' • r
    have dz : dt m z = 0 := by
      simp only [z, dt, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
    have m0 : m ≠ 0 := by rintro rfl; simp [dt] at A
    have e := split m z
    rw [dz, zero_smul, zero_add] at e
    have z' := cancel e (dt_self_pos m0).ne'
    set c := cr m z / dt m m
    -- `ρ`, the ray of the line `m` that `z` points along.
    obtain ⟨ρ, hρ, k, k0, zk⟩ : ∃ ρ ∈ rays ns, ∃ k : ℝ, 0 < k ∧ z = k • ρ := by
      rcases lt_trichotomy c 0 with h | h | h
      · exact ⟨_, qm, -c, neg_pos.2 h, by rw [z', smul_neg, ← neg_smul, neg_neg]⟩
      · exfalso
        have : cr r z = dt m r * K := by
          simp only [z, K, cr, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
        rw [z', h, zero_smul] at this
        simp only [cr, Prod.fst_zero, Prod.snd_zero, mul_zero, sub_zero] at this
        nlinarith
      · exact ⟨_, pm, c, h, z'⟩
    have dρ : k * dt ρ w = dt m r * dt r' w - dt m r' * dt r w := by
      have : dt z w = k * dt ρ w := by rw [zk]; simp [dt]; ring
      rw [← this]
      simp only [z, dt, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
    have cρ : k * cr ρ w = dt m r * cr r' w - dt m r' * cr r w := by
      have : cr z w = k * cr ρ w := by rw [zk]; simp [cr]; ring
      rw [← this]
      simp only [z, cr, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
    have dρ0 : 0 < dt ρ w := by
      have : 0 < k * dt ρ w := by rw [dρ]; nlinarith
      exact pos_of_mul_pos_right this k0.le
    rcases lt_trichotomy (cr ρ w) 0 with c' | c' | c'
    · have := rmax' ρ (mC' hρ c' dρ0)
      rw [div_le_div_iff₀ (by linarith) (by linarith)] at this
      have key : k * (dt ρ w * -cr r' w - dt r' w * -cr ρ w) = -dt m r' * (dt w w * K) := by
        rw [lag]; linear_combination (-cr r' w) * dρ + dt r' w * cρ
      nlinarith [mul_pos ww K0, mul_pos (neg_pos.2 B) (mul_pos ww K0)]
    · exact onRay ρ (inR hρ) dρ0 c'
    · have := rmax ρ (mC hρ c' dρ0)
      rw [div_le_div_iff₀ c' rc] at this
      have key : k * (dt ρ w * cr r w - dt r w * cr ρ w) = dt m r * (dt w w * K) := by
        rw [lag]; linear_combination (cr r w) * dρ - dt r w * cρ
      nlinarith [mul_pos ww K0, mul_pos A (mul_pos ww K0)]
  refine ⟨r + r', mem_samples (inR hr) (inR hr'), fun n hn => ?_⟩
  obtain ⟨-, -, pn, qn⟩ := mem_rays hn
  have h1 : ¬(0 < dt n r ∧ dt n r' < 0) := fun ⟨A, B⟩ => between n pn qn A B
  have h2 : ¬(dt n r < 0 ∧ 0 < dt n r') := fun ⟨A, B⟩ => between (-n)
    (by simpa [perp] using qn) (by simpa [perp] using pn) (by simp [dt] at A ⊢; linarith) (by simp [dt] at B ⊢; linarith)
  have : dt n (r + r') = dt n r + dt n r' := by simp [dt]; ring
  rw [this, ← sign_mix (neg_pos.2 rc') rc h1 h2, ← cramer, sign_mul, sign_pos K0, one_mul]

end LeanKernel.Sectors
