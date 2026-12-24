import Proofs.ChamferTaken
import Proofs.Same

/-!
# A test that the kernel has read an edge right

`Spec.chamfer_of_edgeTold` has the condition that the kernel reads the edge right from its boundary of the solid. In
this file we give a program that tests this in exact arithmetic for one cross-section (`Solid.Corner.readsRight`), and
prove that it is right. So a chamfer for which the test says yes takes away what it should.

The test says no where something touches the edge at an end, or where the solid goes on past an end.

## Main statements

* `LeanKernel.Spec.edgeRead_of_readsRight`: an edge that passes the test is read right.
* `LeanKernel.Spec.chamfer_of_readsRight`: the chamfer of such an edge.

## Tags

chamfer, edge, boundary, exact test
-/

open Set Topology

namespace LeanKernel.Solid

/-- The direction or point `w` of the cross-section `c`, in space. -/
def Corner.out (c : Corner) (w : P2) : P3 := c.frame.2.1.smul w.1 + c.frame.2.2.smul w.2

/-- Whether a number is written without a root under a root, and with no root of zero. Then it is fit. -/
def _root_.LeanKernel.Surd.isPlainFit : Surd → Bool
  | .flat x => x.terms.all (·.1 ≠ 0)
  | .ext .. => false

/-- Whether the coordinates of a point pass `Surd.isPlainFit`. -/
def _root_.LeanKernel.V3.isPlainFit (p : P3) : Bool := p.x.isPlainFit && p.y.isPlainFit && p.z.isPlainFit

/-- Whether a surface is a plane whose numbers pass `Surd.isPlainFit`. -/
def _root_.LeanKernel.Surf.isPlainPlane : Surf → Bool
  | .plane n d => n.isPlainFit && d.isPlainFit
  | _ => false

/-- Whether the numbers of an end of an edge pass `Surd.isPlainFit`, and only planes stop it. -/
def Stop.isPlain (t : Stop) : Bool :=
  t.at_.isPlainFit && t.on.isPlainFit && t.faces.all fun l => l.all fun f => f.1.isPlainPlane

/-- Whether the numbers of a cross-section pass `Surd.isPlainFit`. -/
def Corner.isPlain (c : Corner) : Bool :=
  c.frame.1.isPlainFit && c.frame.2.1.isPlainFit && c.frame.2.2.isPlainFit && c.first.into.1.isPlainFit &&
    c.first.into.2.isPlainFit && c.second.into.1.isPlainFit && c.second.into.2.isPlainFit

/-- Whether the boundary `b` of `s` names the face of the edge from `p` along `v` right that leaves the edge in the
direction `u`, where the other leaves it in the direction `u'`. -/
def faceRight (s : Solid) (b : Brep) (use : Use) (convex : Bool) (p v u u' : P3) : Bool :=
  match b.surfs[use.surf]? with
  | some (.plane k d) =>
    s.surfsOf.any (fun g => decide (g.same (.plane k d) = some false) &&
        match g with | .plane .. => true | _ => false) &&
      (k.dot p - d).isZero && (k.dot v).isZero && (k.dot u).isZero && !(k.dot u').isZero &&
      decide ((k.dot u').sign < 0) == (use.out == convex)
  | _ => false

/-- Whether the end `t` of an edge is square, with nothing that only touches the edge there, and `w` leads out of it. -/
def Stop.endRight (t : Stop) (w : P3) : Bool :=
  t.beside.isEmpty && !t.goesOn && decide ((t.on.dot w).sign > 0) &&
    (t.on.dot w * t.on.dot w - t.on.dot t.on * w.dot w).isZero

/-- What `Corner.readsRight` tests of the faces, the directions and the ends. -/
def Corner.geometry (c : Corner) (s : Solid) (b : Brep) : Bool :=
  match c.ends with
  | none => false
  | some (x, y) =>
    let v := y.at_ - x.at_
    let mid := (c.frame.1 - x.at_) - (y.at_ - c.frame.1)
    c.axis.isNone && c.convex && (c.frame.2.1.dot c.frame.2.1 - 1).isZero && (c.frame.2.2.dot c.frame.2.2 - 1).isZero &&
      (c.frame.2.1.dot c.frame.2.2).isZero && (c.frame.2.1.dot v).isZero && (c.frame.2.2.dot v).isZero &&
      !(v.dot v).isZero && (mid.dot mid).isZero &&
      !(c.first.into.1 * c.second.into.2 - c.first.into.2 * c.second.into.1).isZero &&
      faceRight s b c.uses.1 true x.at_ v (c.out c.first.into) (c.out c.second.into) &&
      faceRight s b c.uses.2 true x.at_ v (c.out c.second.into) (c.out c.first.into) &&
      x.endRight (x.at_ - y.at_) && y.endRight (y.at_ - x.at_)

/-- Whether the cross-section `c` that the kernel takes from its boundary `b` of `s` is that of the straight edge
between its two ends, where every surface is a plane and no number has a root under a root. The arithmetic is exact. -/
def Corner.readsRight (c : Corner) (s : Solid) (b : Brep) : Bool :=
  c.isPlain && b.surfs.all (·.isPlainPlane) && c.ends.all (fun (x, y) => x.isPlain && y.isPlain) && c.geometry s b

/-- The numbers of a cross-section are fit. -/
def Corner.Fit (c : Corner) : Prop :=
  (c.frame.1.Fit ∧ c.frame.2.1.Fit ∧ c.frame.2.2.Fit) ∧ (c.first.into.1.Fit ∧ c.first.into.2.Fit) ∧
    c.second.into.1.Fit ∧ c.second.into.2.Fit

/-- The numbers of an end of an edge are fit. -/
def Stop.Fit (t : Stop) : Prop := t.at_.Fit ∧ t.on.Fit ∧ ∀ l ∈ t.faces, ∀ f ∈ l, f.1.Fit

end LeanKernel.Solid

namespace LeanKernel.Spec

open Solid

theorem fit_of_isPlainFit : ∀ {x : Surd}, x.isPlainFit = true → x.Fit
  | .flat _, h => fun t ht => by simpa using List.all_eq_true.1 h t ht

theorem fit3_of_isPlainFit {p : P3} (h : p.isPlainFit = true) : p.Fit := by
  simp only [V3.isPlainFit, Bool.and_eq_true] at h
  exact ⟨fit_of_isPlainFit h.1.1, fit_of_isPlainFit h.1.2, fit_of_isPlainFit h.2⟩

theorem fit_of_isPlainPlane : ∀ {f : Surf}, f.isPlainPlane = true → f.Fit
  | .plane .., h => ⟨fit3_of_isPlainFit (Bool.and_eq_true_iff.1 h).1, fit_of_isPlainFit (Bool.and_eq_true_iff.1 h).2⟩

theorem fit_of_isPlain {t : Stop} (h : t.isPlain = true) : t.Fit := by
  simp only [Stop.isPlain, Bool.and_eq_true, List.all_eq_true] at h
  exact ⟨fit3_of_isPlainFit h.1.1, fit3_of_isPlainFit h.1.2, fun l hl f hf => fit_of_isPlainPlane (h.2 l hl f hf)⟩

theorem corner_fit_of_isPlain {c : Corner} (h : c.isPlain = true) : c.Fit := by
  simp only [Corner.isPlain, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
  exact ⟨⟨fit3_of_isPlainFit h1, fit3_of_isPlainFit h2, fit3_of_isPlainFit h3⟩,
    ⟨fit_of_isPlainFit h4, fit_of_isPlainFit h5⟩, fit_of_isPlainFit h6, fit_of_isPlainFit h7⟩

variable {a b v w : P3}

theorem dot_val (ha : a.Fit) (hb : b.Fit) : (a.dot b).val = inner ℝ a.toSpace b.toSpace := by
  rw [real_dot ha hb, ← coords_toSpace_inner, coords_toSpace]

theorem isZero_dot_iff (ha : a.Fit) (hb : b.Fit) : (a.dot b).isZero = true ↔ inner ℝ a.toSpace b.toSpace = 0 := by
  rw [Surd.isZero_spec (fit_dot ha hb), dot_val ha hb]

theorem isZero_sub_iff {x y : Surd} (hx : x.Fit) (hy : y.Fit) : (x - y).isZero = true ↔ x.val = y.val := by
  rw [Surd.isZero_spec (Surd.sub_fit hx hy).1, Surd.val_sub, sub_eq_zero]

theorem toSpace_out {c : Corner} (hc : c.Fit) {u : P2} (hu : u.1.Fit ∧ u.2.Fit) :
    (c.out u).toSpace = across c u ∧ (c.out u).Fit :=
  ⟨by rw [Corner.out, toSpace_add, toSpace_smul hc.1.2.1 hu.1, toSpace_smul hc.1.2.2 hu.2, across],
    fit_add3 (fit_smul hu.1 hc.1.2.1) (fit_smul hu.2 hc.1.2.2)⟩

theorem faceRead_of_faceRight {s : Solid} {b : Brep} {use : Use} {p q u u' : P3} (hs : s.Fit)
    (hb : ∀ f ∈ b.surfs, f.Fit)
    (hp : p.Fit) (hq : q.Fit) (hu : u.Fit) (hu' : u'.Fit) (h : faceRight s b use true p (q - p) u u' = true) :
    FaceRead s b use p.toSpace q.toSpace u.toSpace u'.toSpace true := by
  unfold faceRight at h
  split at h
  swap
  · cases h
  rename_i k d hk
  have ff : (Surf.plane k d).Fit := hb _ (List.mem_of_getElem? hk)
  have fv : (q - p).Fit := fit_sub3 hq hp
  simp only [Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq, Bool.not_eq_true', beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨g, mg, sg, pg⟩, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩ := h
  rw [isZero_sub_iff (fit_dot ff.1 hp) ff.2, dot_val ff.1 hp] at h1
  rw [isZero_dot_iff ff.1 fv] at h2
  rw [isZero_dot_iff ff.1 hu] at h3
  have side : ∀ τ α β : ℝ, inner ℝ k.toSpace (beside p.toSpace q.toSpace u.toSpace u'.toSpace τ α β) - d.val =
      β * (k.dot u').val := fun τ α β => by
    rw [beside, ← toSpace_sub, inner_add_right, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
      inner_smul_right, h1, h2, h3, dot_val ff.1 hu']
    ring
  refine ⟨g, mg, .plane k d, hk, ff, sg, ⟨k, d, rfl⟩, fun τ α => ?_, fun τ α β hβ => ?_⟩
  · split at pg
    · rename_i n e
      have fg := PlaneEdges.surfs_fit hs _ mg
      have := same_plane fg.1 ff.1 fg.2 ff.2 sg (coords (beside p.toSpace q.toSpace u.toSpace u'.toSpace τ α 0))
      rw [ite_eq_right (by decide), one_mul] at this
      rw [← this, sideAt_plane, side, zero_mul, sign_zero]
    · cases pg
  · have k0 : (k.dot u').val ≠ 0 := fun e => by
      rw [(Surd.isZero_spec (fit_dot ff.1 hu')).2 e] at h4; cases h4
    have e : (k.dot u').sign < 0 ↔ (k.dot u').val < 0 := by
      have : ∀ σ : SignType, ((σ : ℤ) < 0 ↔ σ = -1) := by decide
      rw [Surd.sign_spec (fit_dot ff.1 hu'), this, sign_eq_neg_one_iff]
    have neg : β * (k.dot u').val < 0 ↔ (k.dot u').val < 0 :=
      ⟨fun h => by by_contra k; exact absurd h (not_lt.2 (mul_nonneg hβ.le (not_lt.1 k))), mul_neg_of_pos_of_neg hβ⟩
    have l : ∀ σ : SignType, (σ < 0 ↔ σ = -1) := by decide
    rw [sideAt_plane, side, l, sign_eq_neg_one_iff, neg, ← e, ← decide_eq_true_iff (p := (k.dot u').sign < 0), h5]
    simp

theorem endRead_of_endRight {s : Solid} {t : Stop} {p q : P3} {u₁ u₂ : Space} (ht : t.Fit) (hp : p.Fit) (hq : q.Fit)
    (e : t.at_ = p) (h : t.endRight (p - q) = true) : EndRead s t p.toSpace q.toSpace u₁ u₂ true := by
  have fw : (p - q).Fit := fit_sub3 hp hq
  simp only [Stop.endRight, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.isEmpty_iff] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  have f1 := fit_dot ht.2.1 fw
  have g : ∀ σ : SignType, ((σ : ℤ) > 0 ↔ σ = 1) := by decide
  rw [Surd.sign_spec f1, g, sign_eq_one_iff, dot_val ht.2.1 fw, toSpace_sub] at h3
  rw [isZero_sub_iff (Surd.mul_fit f1 f1).1 (Surd.mul_fit (fit_dot ht.2.1 ht.2.1) (fit_dot fw fw)).1,
    Surd.val_mul f1.real f1.real, Surd.val_mul (fit_dot ht.2.1 ht.2.1).real (fit_dot fw fw).real, dot_val ht.2.1 fw,
    dot_val ht.2.1 ht.2.1, dot_val fw fw, toSpace_sub, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h4
  refine ⟨ht, congrArg _ e, ?_, by simp [h1], fun _ h => by simp [h2] at h⟩
  set A := t.on.toSpace
  set B := p.toSpace - q.toSpace
  have B0 : 0 < ‖B‖ := norm_pos_iff.2 fun h => by rw [h, inner_zero_right] at h3; exact h3.false
  have A0 : 0 < ‖A‖ := norm_pos_iff.2 fun h => by rw [h, inner_zero_left] at h3; exact h3.false
  have k : inner ℝ A B = ‖A‖ * ‖B‖ := by
    refine (pow_left_inj₀ h3.le (by positivity) two_ne_zero).1 ?_
    rw [mul_pow, ← h4, sq]
  refine ⟨‖A‖ / ‖B‖, by positivity, ?_⟩
  have := inner_eq_norm_mul_iff_real.1 k
  rw [div_eq_inv_mul, mul_smul, ← this, smul_smul, inv_mul_cancel₀ B0.ne', one_smul]

/-- An edge that passes the test `Corner.readsRight` is read right, and is a straight edge. -/
theorem edgeRead_of_readsRight {s : Solid} {b : Brep} {c : Corner} {x y : Stop} (hs : s.Fit)
    (he : c.ends = some (x, y)) (h : c.readsRight s b = true) :
    let p := x.at_.toSpace
    let q := y.at_.toSpace
    let u₁ := across c c.first.into
    let u₂ := across c c.second.into
    EdgeRead s b c x y c.frame.1 p q u₁ u₂ true ∧ p ≠ q ∧ inner ℝ u₁ (q - p) = 0 ∧ inner ℝ u₂ (q - p) = 0 ∧
      LinearIndependent ℝ ![u₁, u₂] ∧ c.frame.1.toSpace = midpoint ℝ p q := by
  intro p q u₁ u₂
  simp only [Corner.readsRight, he, Option.all_some, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, h⟩ := h
  have hb : ∀ f ∈ b.surfs, f.Fit := fun f hf => fit_of_isPlainPlane (h2 f hf)
  have hx := fit_of_isPlain h3
  have hy := fit_of_isPlain h4
  have hc := corner_fit_of_isPlain h1
  obtain ⟨⟨fo, fi, fn⟩, f1, f2⟩ := id hc
  have fv : (y.at_ - x.at_).Fit := fit_sub3 hy.1 hx.1
  have fm : (c.frame.1 - x.at_ - (y.at_ - c.frame.1)).Fit := fit_sub3 (fit_sub3 fo hx.1) (fit_sub3 hy.1 fo)
  have one : (1 : Surd).Fit := Surd.fit_ofRat 1
  have one' : (1 : Surd).val = 1 := (Surd.val_ofRat 1).trans (by norm_num)
  simp only [Corner.geometry, he, Bool.and_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨ax, cv⟩, i1⟩, n1⟩, i0⟩, iv⟩, nv⟩, v0⟩, md⟩, dt⟩, g1⟩, g2⟩, e1⟩, e2⟩ := h
  rw [isZero_sub_iff (fit_dot fi fi) one, dot_val fi fi, one', real_inner_self_eq_norm_sq] at i1
  rw [isZero_sub_iff (fit_dot fn fn) one, dot_val fn fn, one', real_inner_self_eq_norm_sq] at n1
  rw [isZero_dot_iff fi fn] at i0
  rw [isZero_dot_iff fi fv, toSpace_sub] at iv
  rw [isZero_dot_iff fn fv, toSpace_sub] at nv
  rw [isZero_dot_iff fm fm, inner_self_eq_zero, toSpace_sub, toSpace_sub, toSpace_sub] at md
  have nz : ∀ {z : Surd}, z.Fit → z.isZero = false → z.val ≠ 0 := fun hz h e => by
    rw [(Surd.isZero_spec hz).2 e] at h; cases h
  have v0 := nz (fit_dot fv fv) v0
  rw [dot_val fv fv, toSpace_sub, inner_self_ne_zero, sub_ne_zero] at v0
  have m1 := Surd.mul_fit f1.1 f2.2
  have m2 := Surd.mul_fit f1.2 f2.1
  have dt := nz (Surd.sub_fit m1.1 m2.1).1 dt
  rw [Surd.val_sub, Surd.val_mul f1.1.real f2.2.real, Surd.val_mul f1.2.real f2.1.real] at dt
  have unit : ∀ {r : ℝ}, 0 ≤ r → r ^ 2 = 1 → r = 1 := fun h0 h => by nlinarith
  have i1 := unit (norm_nonneg _) i1
  have n1 := unit (norm_nonneg _) n1
  have sq : ∀ w : P2, inner ℝ (across c w) (q - p) = 0 := fun w => by
    rw [across, inner_add_left, inner_smul_left, inner_smul_left, iv, nv, mul_zero, mul_zero, add_zero]
  have o1 := toSpace_out hc f1
  have o2 := toSpace_out hc f2
  have g1 := faceRead_of_faceRight hs hb hx.1 hy.1 o1.2 o2.2 g1
  have g2 := faceRead_of_faceRight hs hb hx.1 hy.1 o2.2 o1.2 g2
  rw [o1.1, o2.1] at g1 g2
  refine ⟨⟨ax, cv, hc, rfl, ⟨i1, n1, i0⟩, ⟨iv, nv⟩, rfl, rfl, g1, g2, he, endRead_of_endRight hx hx.1 hy.1 rfl e1,
    endRead_of_endRight hy hy.1 hx.1 rfl e2⟩, v0.symm, sq _, sq _, ?_, ?_⟩
  · refine LinearIndependent.pair_iff.2 fun r t h => ?_
    have ii : inner ℝ c.frame.2.1.toSpace c.frame.2.1.toSpace = (1 : ℝ) := by
      rw [real_inner_self_eq_norm_sq, i1, one_pow]
    have nn : inner ℝ c.frame.2.2.toSpace c.frame.2.2.toSpace = (1 : ℝ) := by
      rw [real_inner_self_eq_norm_sq, n1, one_pow]
    have a1 := congrArg (inner ℝ c.frame.2.1.toSpace) h
    have a2 := congrArg (inner ℝ c.frame.2.2.toSpace) h
    simp only [u₁, u₂, across, inner_add_right, inner_smul_right, ii, nn, i0, real_inner_comm c.frame.2.1.toSpace,
      inner_zero_right] at a1 a2
    constructor
    · refine (mul_eq_zero.1 (?_ : r * (c.first.into.1.val * c.second.into.2.val -
        c.first.into.2.val * c.second.into.1.val) = 0)).resolve_right dt
      linear_combination c.second.into.2.val * a1 - c.second.into.1.val * a2
    · refine (mul_eq_zero.1 (?_ : t * (c.first.into.1.val * c.second.into.2.val -
        c.first.into.2.val * c.second.into.1.val) = 0)).resolve_right dt
      linear_combination c.first.into.1.val * a2 - c.first.into.2.val * a1
  · rw [midpoint_eq_smul_add, invOf_eq_inv]
    have : (2 : ℝ) • c.frame.1.toSpace = p + q := by
      rw [two_smul, ← sub_eq_zero]
      rw [← md]
      abel
    rw [← this, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]

/-- **The chamfer of an edge that passes the test.** For a solid of flat faces, where `Corner.readsRight` says yes for
the one cross-section that the kernel takes, the chamfer takes away the part of the corner that it should, and nothing
else. -/
theorem chamfer_of_readsRight {s t : Solid} {b : Brep} {pick : P3 → Bool} {first : Surf → Bool} {c : Corner}
    {x y : Stop} {d e : Surd} (hs : s.Fit) (hp : s.Proper) (flat : Flat s) (fd : d.Fit) (fe : e.Fit)
    (d0 : 0 < d.val) (e0 : 0 < e.val) (made : Brep.make s = .ok b)
    (one : corners' b pick first = .ok [c]) (he : c.ends = some (x, y)) (told : c.readsRight s b = true)
    (hC : interior s.regular ∩ chamferPrism x.at_.toSpace y.at_.toSpace (across c c.first.into) (across c c.second.into)
      d.val e.val ⊆ slabOf x.at_.toSpace y.at_.toSpace)
    (h : s.bevelled pick first (.two d e) = .ok t) :
    t.regular = reg (s.regular \ chamferPrism x.at_.toSpace y.at_.toSpace (across c c.first.into)
      (across c c.second.into) d.val e.val) := by
  obtain ⟨E, ne, s1, s2, li, mid⟩ := edgeRead_of_readsRight hs he told
  obtain ⟨b', l, hb', hl, ht⟩ := bevelled_ok h
  rw [made] at hb'
  cases hb'
  rw [one] at hl
  cases hl
  obtain ⟨at0, ov, k⟩ := cornersOn_line one List.mem_cons_self E.straight
  obtain ⟨-, -, f, bf, -, -, pf, -⟩ := E.face₁
  obtain ⟨-, -, g, bg, -, -, pg, -⟩ := E.face₂
  obtain ⟨-, k1, k2⟩ := k f g bf bg
  obtain ⟨r, hr, ht⟩ := ht c rfl (k1 pf) (k2 pg)
  change reg t.points = _
  rw [ht]
  exact cut_of_read hs hp flat (no_of_make made) fd fe d0 e0 ne s1 s2 li mid E at0 ov (k1 pf) (k2 pg) hC hr

end LeanKernel.Spec
