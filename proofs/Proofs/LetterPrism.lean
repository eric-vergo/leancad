import Proofs.Lettering
import Proofs.Primitives

/-!
# The half-depth section lies between the checked corner rectangles

For a linear functional, some corner maximizes its value on each rectangle.
The sample lies partway between them. A bound strict on the far rectangle
stays strict at the sample even if equality holds on the near rectangle.

## Main statements

* `sample_between` puts the reading point between the two checked rectangles.
* `across_ok` applies a plane or interval certificate to the point.

Authors: Eric Vergo and GPT-6.3 Astra (OpenAI)
-/

namespace LeanKernel.Lettering

/-- A supporting bound on both sets of corners holds at the point. If the
bound on the far corners is strict, the point satisfies it strictly. -/
structure BetweenFaces (near far : List P3) (x : Space) : Prop where
  fit : ∀ p ∈ near ++ far, p.Fit
  upper : ∀ (n : V3 ℝ) (d : ℝ), (∀ p ∈ near, n.dot p.real ≤ d) →
    (∀ p ∈ far, n.dot p.real ≤ d) → n.dot (coords x) ≤ d
  strict : ∀ (n : V3 ℝ) (d : ℝ), (∀ p ∈ near, n.dot p.real ≤ d) →
    (∀ p ∈ far, n.dot p.real < d) → n.dot (coords x) < d

/-- The far rectangle is on the back of the patch for a recess and at the
top of the relief for a raised character. -/
def limit (patch : Patch) (style : Style) : ℚ :=
  match style.role with
  | .cut => -patch.back
  | .raised => style.depth

/-- Both kinds of sample lie between the checked sets of corners. -/
def SampleBetween : Prop :=
  ∀ {p : Patch} {s : Style} {q : ℝ × ℝ},
    p.frame.o.Fit → p.frame.i.Fit → p.frame.j.Fit → p.frame.k.Fit →
    0 < s.depth → (s.role = .cut → s.depth < p.back) →
    q ∈ window p.width p.height →
    BetweenFaces (corners p 0) (corners p (limit p s)) (sample p s q)

/-- The sign required for one primitive side is valid at the sample. -/
def AcrossOK : Prop :=
  ∀ {near far : List P3} {x : Space}, BetweenFaces near far x →
    ∀ {s : Surf × Bool}, s.1.Fit → ∀ {openNear inside : Bool},
    across near far openNear inside s = true →
      ((if s.2 then x ∉ s.1.points else x ∈ s.1.points) ↔ inside = true)

private theorem dot_scale (n v : V3 ℝ) (r : ℝ) : n.dot (v.smul r) = r * n.dot v := by
  simp only [V3.dot, smul_x, smul_y, smul_z]
  ring

private theorem corners_fit {p : Patch} (ho : p.frame.o.Fit) (hi : p.frame.i.Fit)
    (hj : p.frame.j.Fit) (hk : p.frame.k.Fit) (z : ℚ) : ∀ a ∈ corners p z, a.Fit := by
  have origin := fit_add3 ho (fit_smul (Surd.fit_ofRat z) hk)
  have u := fit_smul (Surd.fit_ofRat p.width) hi
  have v := fit_smul (Surd.fit_ofRat p.height) hj
  intro a ha
  simp only [corners, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl
  · exact origin
  · exact fit_add3 origin u
  · exact fit_add3 origin v
  · exact fit_add3 (fit_add3 origin u) v

private noncomputable def atLevel (n : V3 ℝ) (f : FaceFrame) (q : ℝ × ℝ) (z : ℚ) : ℝ :=
  n.dot f.o.real + (z : ℝ) * n.dot f.k.real + q.1 * n.dot f.i.real + q.2 * n.dot f.j.real

private theorem corner_bound {p : Patch} {q : ℝ × ℝ} (hi : p.frame.i.Fit)
    (hj : p.frame.j.Fit) (hk : p.frame.k.Fit) (hq : q ∈ window p.width p.height)
    (n : V3 ℝ) (z : ℚ) : ∃ a ∈ corners p z, atLevel n p.frame q z ≤ n.dot a.real := by
  let a := p.frame.o + p.frame.k.smul (.ofRat z)
  let u := p.frame.i.smul (.ofRat p.width)
  let v := p.frame.j.smul (.ofRat p.height)
  have ha : n.dot a.real = n.dot p.frame.o.real + (z : ℝ) * n.dot p.frame.k.real := by
    unfold a
    rw [real_add, real_smul (Surd.fit_ofRat z) hk,
      Surd.val_ofRat, dot_add, dot_scale]
  have hu : n.dot u.real = (p.width : ℝ) * n.dot p.frame.i.real := by
    unfold u
    rw [real_smul (Surd.fit_ofRat p.width) hi, Surd.val_ofRat, dot_scale]
  have hv : n.dot v.real = (p.height : ℝ) * n.dot p.frame.j.real := by
    unfold v
    rw [real_smul (Surd.fit_ofRat p.height) hj, Surd.val_ofRat, dot_scale]
  unfold atLevel
  rw [← ha]
  rcases le_total 0 (n.dot p.frame.i.real) with hx | hx
  · have ux := mul_le_mul_of_nonneg_right hq.1.2 hx
    rcases le_total 0 (n.dot p.frame.j.real) with hy | hy
    · refine ⟨a + u + v, by simp [corners, a, u, v], ?_⟩
      rw [real_add (a + u) v, real_add a u, dot_add, dot_add, hu, hv]
      linarith only [ux, mul_le_mul_of_nonneg_right hq.2.2 hy]
    · refine ⟨a + u, by simp [corners, a, u], ?_⟩
      rw [real_add a u, dot_add, hu]
      linarith only [ux, mul_nonpos_of_nonneg_of_nonpos hq.2.1 hy]
  · have ux := mul_nonpos_of_nonneg_of_nonpos hq.1.1 hx
    rcases le_total 0 (n.dot p.frame.j.real) with hy | hy
    · refine ⟨a + v, by simp [corners, a, v], ?_⟩
      rw [real_add a v, dot_add, hv]
      linarith only [ux, mul_le_mul_of_nonneg_right hq.2.2 hy]
    · refine ⟨a, by simp [corners, a], ?_⟩
      linarith only [ux, mul_nonpos_of_nonneg_of_nonpos hq.2.1 hy]

private theorem fraction {p : Patch} {s : Style} (hd : 0 < s.depth)
    (cut : s.role = .cut → s.depth < p.back) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ (level s : ℝ) = t * (limit p s : ℝ) := by
  cases h : s.role with
  | cut =>
    have pos : (0 : ℝ) < s.depth := by exact_mod_cast hd
    have less : (s.depth : ℝ) < p.back := by exact_mod_cast cut h
    have back := pos.trans less
    refine ⟨(s.depth : ℝ) / 2 / p.back, by positivity, ?_, ?_⟩
    · exact (div_lt_iff₀ back).mpr (by linarith)
    · simp only [level, limit, h, Rat.cast_div, Rat.cast_neg, Rat.cast_ofNat, mul_neg,
        div_mul_cancel₀ _ back.ne', neg_div]
  | raised =>
    refine ⟨1 / 2, by norm_num, by norm_num, ?_⟩
    simp only [level, limit, h, Rat.cast_div, Rat.cast_ofNat]
    ring

/-- The half-depth reading lies strictly between the front and far planes,
including when its projection falls on an edge of the patch. -/
theorem sample_between : SampleBetween := by
  intro p s q ho hi hj hk hd cut hq
  obtain ⟨t, pos, less, eq⟩ := fraction (p := p) hd cut
  have left := sub_nonneg.mpr less.le
  have bound (n : V3 ℝ) : ∃ a ∈ corners p 0, ∃ b ∈ corners p (limit p s),
      n.dot (coords (sample p s q)) ≤ (1 - t) * n.dot a.real + t * n.dot b.real := by
    obtain ⟨a, ma, ha⟩ := corner_bound hi hj hk hq n 0
    obtain ⟨b, mb, hb⟩ := corner_bound hi hj hk hq n (limit p s)
    refine ⟨a, ma, b, mb, le_trans (le_of_eq ?_)
      (add_le_add (mul_le_mul_of_nonneg_left ha left) (mul_le_mul_of_nonneg_left hb pos.le))⟩
    change n.dot (p.frame.o.real + p.frame.i.real.smul q.1 + p.frame.j.real.smul q.2 +
      p.frame.k.real.smul (level s : ℝ)) = _
    simp only [dot_add, dot_scale, atLevel, Rat.cast_zero, eq]
    ring
  constructor
  · intro a ma
    rcases List.mem_append.mp ma with m | m
    · exact corners_fit ho hi hj hk 0 a m
    · exact corners_fit ho hi hj hk (limit p s) a m
  · intro n d hn hf
    obtain ⟨a, ma, b, mb, e⟩ := bound n
    linarith only [e, mul_le_mul_of_nonneg_left (hn a ma) left,
      mul_le_mul_of_nonneg_left (hf b mb) pos.le]
  · intro n d hn hf
    obtain ⟨a, ma, b, mb, e⟩ := bound n
    linarith only [e, mul_le_mul_of_nonneg_left (hn a ma) left,
      mul_lt_mul_of_pos_left (hf b mb) pos]

section
variable {near far : List P3} {x : Space}

private theorem neg_dot (n v : V3 ℝ) : (n.smul (-1)).dot v = -n.dot v := by
  rw [dot_comm, dot_scale, dot_comm v n, neg_one_mul]

private theorem lower (b : BetweenFaces near far x) (n : V3 ℝ) (d : ℝ)
    (hn : ∀ p ∈ near, d ≤ n.dot p.real) (hf : ∀ p ∈ far, d ≤ n.dot p.real) :
    d ≤ n.dot (coords x) := by
  have h := b.upper (n.smul (-1)) (-d)
    (fun p m => by rw [neg_dot]; exact neg_le_neg (hn p m))
    (fun p m => by rw [neg_dot]; exact neg_le_neg (hf p m))
  rwa [neg_dot, neg_le_neg_iff] at h

private theorem strict_lower (b : BetweenFaces near far x) (n : V3 ℝ) (d : ℝ)
    (hn : ∀ p ∈ near, d ≤ n.dot p.real) (hf : ∀ p ∈ far, d < n.dot p.real) :
    d < n.dot (coords x) := by
  have h := b.strict (n.smul (-1)) (-d)
    (fun p m => by rw [neg_dot]; exact neg_le_neg (hn p m))
    (fun p m => by rw [neg_dot]; exact neg_lt_neg (hf p m))
  rwa [neg_dot, neg_lt_neg_iff] at h

private theorem in_box (b : BetweenFaces near far x) {box : Box}
    (join : Solid.joinBoxes ((near ++ far).map Box.point) = some box) :
    box.ivs.Rel Iv.Holds (coords x) := by
  have allPoints (p : P3) (m : p ∈ near ++ far) : box.ivs.Rel Iv.Holds p.real :=
    joinBoxes_spec (Solid.point_spec (b.fit p m)) (List.mem_map.mpr ⟨p, m, rfl⟩) join
  have holds (n : V3 ℝ) (i : Iv) (h : ∀ p ∈ near ++ far, i.Holds (n.dot p.real)) :
      i.Holds (n.dot (coords x)) :=
    ⟨lower b n _ (fun p m => (h p (List.mem_append.mpr (.inl m))).1)
        (fun p m => (h p (List.mem_append.mpr (.inr m))).1),
      b.upper n _ (fun p m => (h p (List.mem_append.mpr (.inl m))).2)
        (fun p m => (h p (List.mem_append.mpr (.inr m))).2)⟩
  constructor
  · simpa [V3.dot] using holds ⟨1, 0, 0⟩ box.ivs.x
      (fun p m => by simpa [V3.dot] using (allPoints p m).1)
  constructor
  · simpa [V3.dot] using holds ⟨0, 1, 0⟩ box.ivs.y
      (fun p m => by simpa [V3.dot] using (allPoints p m).2.1)
  · simpa [V3.dot] using holds ⟨0, 0, 1⟩ box.ivs.z
      (fun p m => by simpa [V3.dot] using (allPoints p m).2.2)

private theorem interval_test (b : BetweenFaces near far x) {s : Surf} (f : s.Fit)
    {inside flip : Bool}
    (checked : (match Solid.joinBoxes ((near ++ far).map Box.point) with
      | none => false
      | some box => s.sideIv box.ivs == some (inside != flip)) = true) :
    ((if flip then x ∉ s.points else x ∈ s.points) ↔ inside = true) := by
  cases join : Solid.joinBoxes ((near ++ far).map Box.point) with
  | none => rw [join] at checked; contradiction
  | some box =>
    rw [join] at checked
    have sign := sideIv_spec f (in_box b join)
      (show s.sideIv box.ivs = some (inside != flip) from eq_of_beq checked)
    have neg : (-1 : SignType) ≤ 0 := by decide
    have pos : ¬ (1 : SignType) ≤ 0 := by decide
    cases inside <;> cases flip <;> simp [Surf.points, sign, neg, pos]

private theorem plane_test (b : BetweenFaces near far x) {n : P3} {d : Surd}
    (f : (Surf.plane n d).Fit) {openNear inside flip : Bool}
    (checked : across near far openNear inside (.plane n d, flip) = true) :
    ((if flip then x ∉ (Surf.plane n d).points else x ∈ (Surf.plane n d).points) ↔
      inside = true) := by
  have sign (p : P3) (m : p ∈ near ++ far) :
      (Surf.plane n d).side p =
        ((SignType.sign (n.real.dot p.real - d.val) : SignType) : ℤ) :=
    side_spec f (b.fit p m)
  have mem : x ∈ (Surf.plane n d).points ↔ n.real.dot (coords x) ≤ d.val :=
    Spec.sideAt_plane_nonpos n d (coords x)
  cases inside with
  | true =>
    cases flip with
    | false =>
      have test : ∀ p ∈ near ++ far, (Surf.plane n d).side p ≤ 0 := by
        simpa only [across, Bool.false_eq_true, ↓reduceIte, List.all_eq_true,
          decide_eq_true_eq] using checked
      have bound (p : P3) (m : p ∈ near ++ far) : n.real.dot p.real ≤ d.val := by
        have t := test p m
        rwa [sign p m, sign_cast_nonpos_iff, sub_nonpos] at t
      have k := b.upper n.real d.val (fun p m => bound p (List.mem_append.mpr (.inl m)))
        (fun p m => bound p (List.mem_append.mpr (.inr m)))
      simp [mem.mpr k]
    | true =>
      have test : ∀ p ∈ near ++ far, -(Surf.plane n d).side p < 0 := by
        simpa only [across, ↓reduceIte, List.all_eq_true, decide_eq_true_eq] using checked
      have bound (p : P3) (m : p ∈ near ++ far) : d.val < n.real.dot p.real := by
        have t := test p m
        rwa [sign p m, neg_lt_zero, sign_cast_pos_iff, sub_pos] at t
      have k := strict_lower b n.real d.val
        (fun p m => (bound p (List.mem_append.mpr (.inl m))).le)
        (fun p m => bound p (List.mem_append.mpr (.inr m)))
      simp [mem, k.not_ge]
  | false =>
    let side := fun a => if flip then -(Surf.plane n d).side a else (Surf.plane n d).side a
    have test : (∀ a ∈ near, 0 ≤ side a) ∧ (∀ a ∈ far, 0 < side a) := by
      cases openNear <;>
        simp only [across, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, List.all_eq_true,
          decide_eq_true_eq, ge_iff_le, gt_iff_lt] at checked
      · exact ⟨fun a m => (checked.1 a m).le, checked.2⟩
      · exact checked
    unfold side at test
    cases flip with
    | false =>
      have k := strict_lower b n.real d.val (by
        intro a m
        have t : 0 ≤ (Surf.plane n d).side a := test.1 a m
        rwa [sign a (List.mem_append.mpr (.inl m)), sign_cast_nonneg_iff, sub_nonneg] at t)
        (by
          intro a m
          have t : 0 < (Surf.plane n d).side a := test.2 a m
          rwa [sign a (List.mem_append.mpr (.inr m)), sign_cast_pos_iff, sub_pos] at t)
      simp [mem, k.not_ge]
    | true =>
      have k := b.strict n.real d.val (by
        intro a m
        have t : 0 ≤ -(Surf.plane n d).side a := test.1 a m
        rwa [sign a (List.mem_append.mpr (.inl m)), neg_nonneg, sign_cast_nonpos_iff,
          sub_nonpos] at t)
        (by
          intro a m
          have t : 0 < -(Surf.plane n d).side a := test.2 a m
          rwa [sign a (List.mem_append.mpr (.inr m)), neg_pos, sign_cast_neg_iff, sub_neg] at t)
      simp [mem.mpr k.le]

end

/-- The corner checks for planes and the interval checks for other surfaces
give the required side of the primitive throughout the reading rectangle. -/
theorem across_ok : AcrossOK := by
  intro near far x b s fit openNear inside checked
  rcases s with ⟨surf, flip⟩
  dsimp only at fit ⊢
  cases surf
  case plane n d => exact plane_test b (n := n) (d := d) fit (openNear := openNear) checked
  all_goals exact interval_test b (s := _) fit (inside := inside) (flip := flip) checked

end LeanKernel.Lettering
