import Proofs.Crosses
import Proofs.Hull

/-!
# Equal surfaces

This file proves that `Surf.same` is correct for planes, spheres, cylinders, cones, tori and elliptic cylinders. When it finds two such
surfaces equal, every point is on the same side of both. When it finds two planes equal but facing opposite ways, every
point is on opposite sides of them.

## Main statements

* `LeanKernel.same_plane`: two planes that `Surf.same` finds equal give the same side, or the opposite side.
* `LeanKernel.same_sphere`, `LeanKernel.same_cyl`, `LeanKernel.same_cone`, `LeanKernel.same_torus`, `LeanKernel.same_tube`: two spheres,
  cylinders, cones, tori or elliptic cylinders that `Surf.same` finds equal give the same side at every point.

## Tags

surface equality, plane, sphere, cylinder, cone, torus, orientation
-/

namespace LeanKernel
open Surd

theorem zero_parts {v : P3} (h : v.Fit) (z : v.isZero = true) : v.real.x = 0 ∧ v.real.y = 0 ∧ v.real.z = 0 :=
  dot_self.1 ((isZero_dot h).1 z)

theorem same_plane {n m : P3} {d e : Surd} (hn : n.Fit) (hm : m.Fit) (hd : d.Fit) (he : e.Fit) {b : Bool}
    (h : (Surf.plane n d).same (.plane m e) = some b) (v : V3 ℝ) :
    (Surf.plane m e).sideAt v = (if b then -1 else 1) * (Surf.plane n d).sideAt v := by
  simp only [Surf.same] at h
  split_ifs at h with c
  simp only [Option.some.injEq] at h; subst h
  simp only [V3.along, Bool.and_eq_true, bne_iff_ne, ne_eq] at c
  obtain ⟨⟨k, par⟩, w⟩ := c
  have nm := fit_dot hn hm
  rw [sign_spec nm, real_dot hn hm] at k ⊢
  obtain ⟨cx, cy, cz⟩ := zero_parts (fit_cross hn hm) par
  rw [real_cross hn hm] at cx cy cz
  obtain ⟨wx, wy, wz⟩ := zero_parts (fit_sub3 (fit_smul hd hm) (fit_smul he hn)) w
  rw [real_sub3, real_smul hd hm, real_smul he hn] at wx wy wz
  simp only [V3.cross, V3.smul, sub_x, sub_y, sub_z] at cx cy cz wx wy wz
  have key : n.real.dot n.real * (m.real.dot v - e.val) = n.real.dot m.real * (n.real.dot v - d.val) := by
    simp only [V3.dot]
    linear_combination (v.z * n.real.y - v.y * n.real.z) * cx + (v.x * n.real.z - v.z * n.real.x) * cy
      + (v.y * n.real.x - v.x * n.real.y) * cz + n.real.x * wx + n.real.y * wy + n.real.z * wz
  have nn : 0 < n.real.dot n.real := by
    have z : 0 ≤ n.real.dot n.real := by simp only [V3.dot]; nlinarith [mul_self_nonneg n.real.x, mul_self_nonneg n.real.y, mul_self_nonneg n.real.z]
    rcases z.lt_or_eq with p | p
    · exact p
    · obtain ⟨a, b', c'⟩ := dot_self.1 p.symm
      exact absurd (by simp [V3.dot, a, b', c']) (fun q : n.real.dot m.real = 0 => k (by rw [q]; simp))
  simp only [plane_side]
  have s := congrArg SignType.sign key
  rw [sign_mul, sign_mul, sign_pos nn, one_mul] at s
  rw [s]
  rcases lt_trichotomy (n.real.dot m.real) 0 with l | z | g
  · simp [sign_neg l]
  · simp [z] at k
  · simp [sign_pos g]

theorem real_eq {c c' : P3} (h : c.Fit) (h' : c'.Fit) (e : (c == c') = true) : c.real = c'.real := by
  have e' : (c.x == c'.x && (c.y == c'.y && c.z == c'.z)) = true := e
  simp only [Bool.and_eq_true] at e'
  exact V3.ext' ((beq_spec h.1 h'.1).1 e'.1) ((beq_spec h.2.1 h'.2.1).1 e'.2.1) ((beq_spec h.2.2 h'.2.2).1 e'.2.2)

theorem same_sphere {c c' : P3} {r r' : Surd} (hc : c.Fit) (hc' : c'.Fit) (hr : r.Fit) (hr' : r'.Fit) {b : Bool}
    (h : (Surf.sphere c r).same (.sphere c' r') = some b) (v : V3 ℝ) :
    b = false ∧ (Surf.sphere c' r').sideAt v = (Surf.sphere c r).sideAt v := by
  simp only [Surf.same] at h
  split_ifs at h with e
  simp only [Option.some.injEq, Bool.and_eq_true] at h e; subst h
  refine ⟨rfl, ?_⟩
  show SignType.sign _ = SignType.sign _
  simp only [Surf.poly, of_real, real_eq hc hc' e.1]
  change _ = SignType.sign (_ - r.val); rw [(beq_spec hr hr').1 e.2]; rfl

/-- The squared distance from an axis is the same whichever point and direction of the axis it is computed from. -/
theorem axis_eq {a a' w w' : V3 ℝ} {l μ : ℝ} (A : a.dot a ≠ 0) (L : l ≠ 0) (ha : a' = a.smul l) (hw : w' = w + a.smul μ) :
    w'.dot w' - 1 / a'.dot a' * (a'.dot w' * a'.dot w') = w.dot w - 1 / a.dot a * (a.dot w * a.dot w) := by
  subst ha hw
  simp only [V3.dot, V3.smul, add_x, add_y, add_z] at A ⊢
  have A' : a.x ^ 2 + a.y ^ 2 + a.z ^ 2 ≠ 0 := by simpa [sq] using A
  field_simp
  ring

/-- If `a` is nonzero and `a × b = 0`, then `b` is a multiple of `a`. -/
theorem smul_of_cross {a b : V3 ℝ} (A : a.dot a ≠ 0) (cx : a.y * b.z - a.z * b.y = 0) (cy : a.z * b.x - a.x * b.z = 0)
    (cz : a.x * b.y - a.y * b.x = 0) : b = a.smul (a.dot b / a.dot a) := by
  apply V3.ext' <;> simp only [V3.smul] <;> field_simp <;> simp only [V3.dot] at A ⊢
  · linear_combination a.z * cy - a.y * cz
  · linear_combination a.x * cz - a.z * cx
  · linear_combination a.y * cx - a.x * cy

theorem same_cyl {c c' a a' : P3} {r r' : Surd} (hc : c.Fit) (hc' : c'.Fit) (ha : a.Fit) (ha' : a'.Fit) (hr : r.Fit)
    (hr' : r'.Fit) {b : Bool} (h : (Surf.cyl c a r).same (.cyl c' a' r') = some b) (v : V3 ℝ) :
    b = false ∧ (Surf.cyl c' a' r').sideAt v = (Surf.cyl c a r).sideAt v := by
  simp only [Surf.same] at h
  split_ifs at h with e
  simp only [Option.some.injEq, V3.along, Bool.and_eq_true, bne_iff_ne, ne_eq] at h e; subst h
  obtain ⟨⟨⟨k, par⟩, par'⟩, er⟩ := e
  refine ⟨rfl, ?_⟩
  rw [sign_spec (fit_dot ha ha'), real_dot ha ha'] at k
  have k' : a.real.dot a'.real ≠ 0 := fun z => k (by rw [z]; simp)
  obtain ⟨cx, cy, cz⟩ := zero_parts (fit_cross ha ha') par
  rw [real_cross ha ha'] at cx cy cz
  obtain ⟨dx, dy, dz⟩ := zero_parts (fit_cross ha (fit_sub3 hc hc')) par'
  rw [real_cross ha (fit_sub3 hc hc'), real_sub3] at dx dy dz
  simp only [V3.cross, sub_x, sub_y, sub_z] at cx cy cz dx dy dz
  have A : a.real.dot a.real ≠ 0 := by
    intro z; obtain ⟨x, y, w⟩ := dot_self.1 z; exact k' (by simp [V3.dot, x, y, w])
  have e1 := smul_of_cross A cx cy cz
  have e2 := smul_of_cross (b := c.real - c'.real) A dx dy dz
  have L : a.real.dot a'.real / a.real.dot a.real ≠ 0 := div_ne_zero k' A
  show SignType.sign _ = SignType.sign _
  simp only [Surf.poly, of_real]
  change SignType.sign (_ - (1 / a'.dot a').val * _ - r'.val) = SignType.sign (_ - (1 / a.dot a).val * _ - r.val)
  rw [val_inv (fit_dot ha' ha'), val_inv (fit_dot ha ha), real_dot ha' ha', real_dot ha ha, ← (beq_spec hr hr').1 er]
  congr 2
  refine axis_eq A L e1 (μ := a.real.dot (c.real - c'.real) / a.real.dot a.real) ?_
  rw [← e2]; apply V3.ext' <;> simp only [sub_x, sub_y, sub_z, add_x, add_y, add_z] <;> ring

/-- The squared component of a vector along an axis, divided by the squared length of the axis, is the same for any
nonzero multiple of the axis. -/
theorem proj_eq {a a' w : V3 ℝ} {l X : ℝ} (A : a.dot a ≠ 0) (L : l ≠ 0) (ha : a' = a.smul l) :
    X / a'.dot a' * (a'.dot w * a'.dot w) = X / a.dot a * (a.dot w * a.dot w) := by
  subst ha
  simp only [V3.dot, V3.smul] at A ⊢
  have A' : a.x ^ 2 + a.y ^ 2 + a.z ^ 2 ≠ 0 := by simpa [sq] using A
  field_simp

theorem of_val (x : Surd) : (Arith.of x : ℝ) = x.val := rfl

theorem dot_smul (a w : V3 ℝ) (l : ℝ) : (a.smul l).dot w = l * a.dot w := by simp only [V3.dot, V3.smul]; ring

/-- If `a.parallel a'` holds and `a · a'` is nonzero, as `Surf.same` checks, then `a` is nonzero and `a'` is the
multiple `(a · a' / a · a) a` of `a`. -/
theorem along_spec {a a' : P3} (ha : a.Fit) (ha' : a'.Fit) (k : a.real.dot a'.real ≠ 0) (par : a.parallel a' = true) :
    a.real.dot a.real ≠ 0 ∧ a'.real = a.real.smul (a.real.dot a'.real / a.real.dot a.real) := by
  obtain ⟨cx, cy, cz⟩ := zero_parts (fit_cross ha ha') par
  rw [real_cross ha ha'] at cx cy cz
  simp only [V3.cross] at cx cy cz
  have A : a.real.dot a.real ≠ 0 := by
    intro z; obtain ⟨x, y, w⟩ := dot_self.1 z; exact k (by simp [V3.dot, x, y, w])
  exact ⟨A, smul_of_cross A cx cy cz⟩

theorem same_cone {c c' a a' : P3} {k k' : Surd} (hc : c.Fit) (hc' : c'.Fit) (ha : a.Fit) (ha' : a'.Fit) (hk : k.Fit)
    (hk' : k'.Fit) {b : Bool} (h : (Surf.cone c a k).same (.cone c' a' k') = some b) (v : V3 ℝ) :
    b = false ∧ (Surf.cone c' a' k').sideAt v = (Surf.cone c a k).sideAt v := by
  simp only [Surf.same] at h
  split_ifs at h with e
  simp only [Option.some.injEq, Bool.and_eq_true, decide_eq_true_eq] at h e; subst h
  obtain ⟨⟨⟨ec, par⟩, pos⟩, ek⟩ := e
  refine ⟨rfl, ?_⟩
  rw [sign_spec (fit_dot ha ha'), real_dot ha ha'] at pos
  have p : 0 < a.real.dot a'.real := by
    rcases lt_trichotomy (a.real.dot a'.real) 0 with l | z | g
    · rw [sign_neg l] at pos; simp at pos
    · rw [z] at pos; simp at pos
    · exact g
  obtain ⟨A, e1⟩ := along_spec ha ha' p.ne' par
  have P : 0 < a.real.dot a.real := lt_of_le_of_ne (by
    simp only [V3.dot]; nlinarith [mul_self_nonneg a.real.x, mul_self_nonneg a.real.y, mul_self_nonneg a.real.z]) A.symm
  have L : 0 < a.real.dot a'.real / a.real.dot a.real := div_pos p P
  have one : (1 : Surd).Fit := Surd.fit_ofRat 1
  have ep : (Surf.cone c' a' k').poly v = (Surf.cone c a k).poly v := by
    simp only [Surf.poly, of_real, of_val]
    rw [(div_spec (add_fit one hk').1 (fit_dot ha' ha')).2, (div_spec (add_fit one hk).1 (fit_dot ha ha)).2, val_add, val_add,
      (beq_spec hk hk').1 ek, real_dot ha' ha', real_dot ha ha, ← real_eq hc hc' ec, proj_eq A L.ne' e1]
  have ew : (a'.real.dot (v - c'.real) < 0) = (a.real.dot (v - c.real) < 0) := by
    rw [e1, dot_smul, ← real_eq hc hc' ec]
    exact propext ⟨fun q => by nlinarith, fun q => by nlinarith⟩
  simp only [Surf.sideAt, of_real, ep, ew]
  by_cases q : (V3.real a).dot (v - V3.real c) < 0 <;> simp only [q, if_true, if_false]

theorem same_torus {c c' a a' : P3} {R R' r r' : Surd} (hc : c.Fit) (hc' : c'.Fit) (ha : a.Fit) (ha' : a'.Fit) (hR : R.Fit)
    (hR' : R'.Fit) (hr : r.Fit) (hr' : r'.Fit) {b : Bool} (h : (Surf.torus c a R r).same (.torus c' a' R' r') = some b)
    (v : V3 ℝ) : b = false ∧ (Surf.torus c' a' R' r').sideAt v = (Surf.torus c a R r).sideAt v := by
  simp only [Surf.same] at h
  split_ifs at h with e
  simp only [Option.some.injEq, V3.along, Bool.and_eq_true, bne_iff_ne, ne_eq] at h e; subst h
  obtain ⟨⟨⟨ec, ⟨k, par⟩⟩, eR⟩, er⟩ := e
  refine ⟨rfl, ?_⟩
  rw [sign_spec (fit_dot ha ha'), real_dot ha ha'] at k
  have k' : a.real.dot a'.real ≠ 0 := fun z => k (by rw [z]; simp)
  obtain ⟨A, e1⟩ := along_spec ha ha' k' par
  have L : a.real.dot a'.real / a.real.dot a.real ≠ 0 := div_ne_zero k' A
  have m := fun {x y : Surd} (h : x.Fit) (k : y.Fit) => val_mul h.real k.real
  have four : (4 : Surd).Fit := Surd.fit_ofRat 4
  have eR' := (beq_spec hR hR').1 eR
  have er' := (beq_spec hr hr').1 er
  have ek : (R' * R' - r' * r').val = (R * R - r * r).val := by rw [val_sub, val_sub, m hR hR, m hr hr, m hR' hR', m hr' hr', eR', er']
  have et : Surf.twice c' R' r' v = Surf.twice c R r v := by
    simp only [Surf.twice, of_real, of_val]; rw [ek, ← real_eq hc hc' ec]
  have ep : (Surf.torus c' a' R' r').poly v = (Surf.torus c a R r).poly v := by
    simp only [Surf.poly, of_real, of_val]
    rw [ek, m (mul_fit four hR).1 hR, m (mul_fit four hR').1 hR', m four hR, m four hR', val_inv (fit_dot ha' ha'),
      val_inv (fit_dot ha ha), real_dot ha' ha', real_dot ha ha, ← real_eq hc hc' ec, proj_eq A L e1, eR']
  simp only [Surf.sideAt, ep, et, eR']

/-- How far a point `v` from a point of the axis is along `u`, in units of `u`, where `w` is the other semi-axis of an elliptic cylinder. -/
private noncomputable def share (u w v : V3 ℝ) : ℝ := 1 / u.dot (w.cross (u.cross w)) * (w.cross (u.cross w)).dot v

private theorem share_neg_left (u w v : V3 ℝ) : share ⟨-u.x, -u.y, -u.z⟩ w v = -share u w v := by
  have e : (⟨-u.x, -u.y, -u.z⟩ : V3 ℝ).dot (w.cross ((⟨-u.x, -u.y, -u.z⟩ : V3 ℝ).cross w)) = u.dot (w.cross (u.cross w)) := by
    simp only [V3.dot, V3.cross]; ring
  rw [share, share, e]
  simp only [V3.dot, V3.cross]; ring

private theorem share_neg_right (u w v : V3 ℝ) : share u ⟨-w.x, -w.y, -w.z⟩ v = share u w v := by
  have e : (⟨-w.x, -w.y, -w.z⟩ : V3 ℝ).cross (u.cross ⟨-w.x, -w.y, -w.z⟩) = w.cross (u.cross w) := by
    apply V3.ext' <;> simp only [V3.cross] <;> ring
  rw [share, share, e]

private theorem share_add (u w v d : V3 ℝ) (hu : d.dot u = 0) (hw : d.dot w = 0) : share u w (v + d) = share u w v := by
  have e : (w.cross (u.cross w)).dot d = 0 := by
    simp only [V3.dot, V3.cross] at hu hw ⊢
    linear_combination (w.x * w.x + w.y * w.y + w.z * w.z) * hu - (u.x * w.x + u.y * w.y + u.z * w.z) * hw
  have k : (w.cross (u.cross w)).dot (v + d) = (w.cross (u.cross w)).dot v + (w.cross (u.cross w)).dot d := by
    simp only [V3.dot, add_x, add_y, add_z]; ring
  rw [share, share, k, e, add_zero]

private theorem tube_side {c u w : P3} (hu : u.Fit) (hw : w.Fit) (v : V3 ℝ) : (Surf.tube c u w).sideAt v =
    SignType.sign (share u.real w.real (v - c.real) * share u.real w.real (v - c.real) +
      share w.real u.real (v - c.real) * share w.real u.real (v - c.real) - 1) := by
  have a := fit_cross hu hw
  have m := fit_cross hw a
  have n := fit_cross a hu
  have en : (u.real.cross w.real).cross u.real = u.real.cross (w.real.cross u.real) := by
    apply V3.ext' <;> simp only [V3.cross] <;> ring
  show SignType.sign _ = SignType.sign _
  simp only [Surf.poly, of_real]
  change SignType.sign ((1 / u.dot (w.cross (u.cross w))).val * _ * ((1 / u.dot (w.cross (u.cross w))).val * _) +
    (1 / w.dot ((u.cross w).cross u)).val * _ * ((1 / w.dot ((u.cross w).cross u)).val * _) - (1 : Surd).val) = _
  rw [val_inv (fit_dot hu m), val_inv (fit_dot hw n), real_dot hu m, real_dot hw n, real_cross hw a, real_cross a hu, real_cross hu hw, en,
    Surd.val_one]
  rfl

theorem same_tube {c c' u u' w w' : P3} (hc : c.Fit) (hc' : c'.Fit) (hu : u.Fit) (hu' : u'.Fit) (hw : w.Fit) (hw' : w'.Fit) {b : Bool}
    (h : (Surf.tube c u w).same (.tube c' u' w') = some b) (v : V3 ℝ) :
    b = false ∧ (Surf.tube c' u' w').sideAt v = (Surf.tube c u w).sideAt v := by
  simp only [Surf.same] at h
  split_ifs at h with e
  simp only [Option.some.injEq, Bool.and_eq_true, Bool.or_eq_true] at h e; subst h
  obtain ⟨⟨du, dw⟩, e⟩ := e
  refine ⟨rfl, ?_⟩
  have hd := fit_sub3 hc hc'
  rw [Surd.isZero_spec (fit_dot hd hu), real_dot hd hu, real_sub3] at du
  rw [Surd.isZero_spec (fit_dot hd hw), real_dot hd hw, real_sub3] at dw
  have one : ∀ {a a' : P3}, a.Fit → a'.Fit → (a == a') = true ∨ (a == -a') = true →
      a'.real = a.real ∨ a'.real = ⟨-a.real.x, -a.real.y, -a.real.z⟩ := fun {a a'} ha ha' k =>
    k.imp (fun k => (real_eq ha ha' k).symm) fun k => by
    have k := real_eq ha (fit_neg3 ha') k
    rw [real_neg3] at k
    rw [k]
    simp only [neg_neg]
  have shift : v - c'.real = v - c.real + (c.real - c'.real) := by
    apply V3.ext' <;> simp only [sub_x, sub_y, sub_z, add_x, add_y, add_z] <;> ring
  rw [tube_side hu hw, tube_side hu' hw', shift]
  rcases e with ⟨eu, ew⟩ | ⟨eu, ew⟩
  · rcases one hu hu' eu with eu | eu <;> rcases one hw hw' ew with ew | ew <;>
      simp only [eu, ew, share_neg_left, share_neg_right, share_add _ _ _ _ du dw, share_add _ _ _ _ dw du, neg_mul_neg]
  · rcases one hu hw' eu with eu | eu <;> rcases one hw hu' ew with ew | ew <;>
      simp only [eu, ew, share_neg_left, share_neg_right, share_add _ _ _ _ du dw, share_add _ _ _ _ dw du, neg_mul_neg] <;>
      rw [add_comm (share w.real u.real _ * _)]

end LeanKernel
