import Proofs.Placed
import Proofs.Slant

/-!
# Intersections of a plane and a saddle

In this file we prove that the intersection curves `planeSaddle` finds between a plane and a saddle (a hyperbolic
paraboloid `c + x u + y v + x y w`) lie on both surfaces. Depending on the plane, they are two lines, the two branches
of a hyperbola, a single line, or a parabola.

## Main statements

* `LeanKernel.saddle_both`: a point `c + X u + Y v + X Y w` that satisfies the plane's equation lies on both surfaces.
* `LeanKernel.planeSaddle_spec`: every point of every curve `planeSaddle` returns lies on the plane and on the saddle.

## Tags

plane section, saddle, hyperbolic paraboloid, hyperbola, parabola, intersection curve
-/

namespace LeanKernel

section
variable {p q : P3} {P Q : V3 ℝ}
theorem rel_of (h : p.Fit) : p.Rel Is p.real := ⟨⟨h.1, rfl⟩, ⟨h.2.1, rfl⟩, ⟨h.2.2, rfl⟩⟩
theorem rel_add (h : p.Rel Is P) (k : q.Rel Is Q) : (p + q).Rel Is (P + Q) :=
  ⟨is_alike.add h.1 k.1, is_alike.add h.2.1 k.2.1, is_alike.add h.2.2 k.2.2⟩
theorem rel_sub (h : p.Rel Is P) (k : q.Rel Is Q) : (p - q).Rel Is (P - Q) :=
  ⟨is_alike.sub h.1 k.1, is_alike.sub h.2.1 k.2.1, is_alike.sub h.2.2 k.2.2⟩
theorem rel_smul {s : Surd} {a : ℝ} (hs : Is s a) (h : p.Rel Is P) : (p.smul s).Rel Is (P.smul a) :=
  ⟨is_alike.mul hs h.1, is_alike.mul hs h.2.1, is_alike.mul hs h.2.2⟩
theorem rel_neg (h : p.Rel Is P) : (-p).Rel Is (P.smul (-1)) := by
  refine ⟨⟨(Surd.neg_fit h.1.1).1, ?_⟩, ⟨(Surd.neg_fit h.2.1.1).1, ?_⟩, ⟨(Surd.neg_fit h.2.2.1).1, ?_⟩⟩ <;>
    simp only [smul_x, smul_y, smul_z]
  · change (-p.x).val = _; rw [Surd.val_neg, h.1.2]; ring
  · change (-p.y).val = _; rw [Surd.val_neg, h.2.1.2]; ring
  · change (-p.z).val = _; rw [Surd.val_neg, h.2.2.2]; ring
end

/-- A point `c + X u + Y v + X Y w` of the saddle that satisfies the plane's equation lies on both surfaces. -/
theorem saddle_both {n c u v w : P3} {d : Surd} (hu : u.Fit) (hv : v.Fit) (hw : w.Fit)
    (det : u.real.dot (v.real.cross w.real) ≠ 0) {X Y : ℝ} {P : V3 ℝ}
    (hP : P = c.real + u.real.smul X + v.real.smul Y + w.real.smul (X * Y))
    (hpl : n.real.dot u.real * X + n.real.dot v.real * Y + n.real.dot w.real * (X * Y) = d.val - n.real.dot c.real) :
    (Surf.plane n d).poly P = 0 ∧ (Surf.saddle c u v w).poly P = 0 := by
  have ofv : ∀ x : Surd, (Arith.of x : ℝ) = x.val := fun _ => rfl
  subst hP
  constructor
  · simp only [Surf.poly, of_real, ofv]
    simp only [V3.dot, add_x, add_y, add_z, smul_x, smul_y, smul_z] at hpl ⊢
    linear_combination hpl
  · simp only [Surf.poly, Surf.shares, of_real, ofv, val_inv (fit_dot hu (fit_cross hv hw)), real_dot hu (fit_cross hv hw),
      real_cross hv hw, real_cross hw hu, real_cross hu hv]
    simp only [V3.dot, V3.cross, add_x, add_y, add_z, sub_x, sub_y, sub_z, smul_x, smul_y, smul_z] at det ⊢
    field_simp
    ring

/-- Every point of the curves `planeSaddle` returns lies on the plane and on the saddle, at every nonzero parameter `s`
(only the hyperbola's branches need `s ≠ 0`). This holds when the saddle's three vectors `u`, `v`, `w` are linearly
independent and the plane's normal `n` is not perpendicular to all three. -/
theorem planeSaddle_spec {n c u v w : P3} {d : Surd} (hn : n.Fit) (hc : c.Fit) (hu : u.Fit) (hv : v.Fit) (hw : w.Fit)
    (hd : d.Fit) (det : u.real.dot (v.real.cross w.real) ≠ 0)
    (n0 : ¬(n.real.dot u.real = 0 ∧ n.real.dot v.real = 0 ∧ n.real.dot w.real = 0)) {g : Curve}
    (hg : g ∈ planeSaddle n d c u v w) {s : Surd} (hs : s.Fit) (s0 : s.val ≠ 0) :
    ((Surf.plane n d).poly (g.point (.t s))).val = 0 ∧ ((Surf.saddle c u v w).poly (g.point (.t s))).val = 0 := by
  have I : (n.dot u).Eq (n.real.dot u.real) := ⟨fit_dot hn hu, real_dot hn hu⟩
  have J : (n.dot v).Eq (n.real.dot v.real) := ⟨fit_dot hn hv, real_dot hn hv⟩
  have K : (n.dot w).Eq (n.real.dot w.real) := ⟨fit_dot hn hw, real_dot hn hw⟩
  have E : (d - n.dot c).Eq (d.val - n.real.dot c.real) := (show d.Eq d.val from ⟨hd, rfl⟩).sub ⟨fit_dot hn hc, real_dot hn hc⟩
  have S : s.Eq s.val := ⟨hs, rfl⟩
  have fin : ∀ {P : P3} {Q : V3 ℝ} (X Y : ℝ), P.Rel Is Q →
      Q = c.real + u.real.smul X + v.real.smul Y + w.real.smul (X * Y) → n.real.dot u.real * X + n.real.dot v.real * Y + n.real.dot w.real * (X * Y) = d.val - n.real.dot c.real →
      ((Surf.plane n d).poly P).val = 0 ∧ ((Surf.saddle c u v w).poly P).val = 0 := by
    intro P Q X Y R hQ hpl
    obtain ⟨e1, e2⟩ := saddle_both (n := n) (d := d) hu hv hw det hQ hpl
    exact ⟨((is_alike.poly (s := .plane n d) ⟨hn, hd⟩ R).2).trans e1, ((is_alike.poly (s := .saddle c u v w) ⟨hc, hu, hv, hw⟩ R).2).trans e2⟩
  generalize n.real.dot u.real = i at I n0 fin
  generalize n.real.dot v.real = j at J n0 fin
  generalize n.real.dot w.real = k at K n0 fin
  have ext : ∀ {A B : V3 ℝ}, A.x = B.x → A.y = B.y → A.z = B.z → A = B := fun a b c => V3.ext' a b c
  unfold planeSaddle at hg
  dsimp only at hg
  split_ifs at hg with hk hC hj hi
  · -- Two lines.
    have kz : k ≠ 0 := fun e => by simp [(Surd.isZero_spec K.1).2 (K.2.trans e)] at hk
    have C0 := (Surd.isZero_spec ((K.mul E).add (I.mul J)).1).1 hC
    rw [((K.mul E).add (I.mul J)).2] at C0
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl
    · have A := (J.div K).neg
      refine fin (-(j / k)) s.val (rel_add (rel_add (rel_of hc) (rel_smul A (rel_of hu)))
        (rel_smul S (rel_add (rel_of hv) (rel_smul A (rel_of hw))))) ?_ ?_
      · apply ext <;> simp only [add_x, add_y, add_z, smul_x, smul_y, smul_z] <;> ring
      · field_simp; linear_combination (-1 : ℝ) * C0
    · have A := (I.div K).neg
      refine fin s.val (-(i / k)) (rel_add (rel_add (rel_of hc) (rel_smul A (rel_of hv)))
        (rel_smul S (rel_add (rel_of hu) (rel_smul A (rel_of hw))))) ?_ ?_
      · apply ext <;> simp only [add_x, add_y, add_z, smul_x, smul_y, smul_z] <;> ring
      · field_simp; linear_combination (-1 : ℝ) * C0
  · -- A hyperbola, with its two branches.
    have kz : k ≠ 0 := fun e => by simp [(Surd.isZero_spec K.1).2 (K.2.trans e)] at hk
    have C := (K.mul E).add (I.mul J)
    have Cz : k * (d.val - n.real.dot c.real) + i * j ≠ 0 := fun e => hC ((Surd.isZero_spec C.1).2 (C.2.trans e))
    have one : (1 : Surd).Eq 1 := Swing.one_eq
    have Sinv : s.inv.Eq s.val⁻¹ := Surd.inv_spec hs
    have RO := rel_add (rel_sub (rel_sub (rel_of hc) (rel_smul (J.div K) (rel_of hu))) (rel_smul (I.div K) (rel_of hv)))
      (rel_smul ((C.add (I.mul J)).div (K.mul K)) (rel_of hw))
    have RU := rel_sub (rel_smul (one.div K) (rel_of hu)) (rel_smul (I.div (K.mul K)) (rel_of hw))
    have RW := rel_sub (rel_smul (C.div K) (rel_of hv)) (rel_smul ((J.mul C).div (K.mul K)) (rel_of hw))
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl
    · refine fin ((s.val - j) / k) (((k * (d.val - n.real.dot c.real) + i * j) / s.val - i) / k)
        (rel_add (rel_add RO (rel_smul S RU)) (rel_smul Sinv RW)) ?_ ?_
      · apply ext <;> simp only [add_x, add_y, add_z, sub_x, sub_y, sub_z, smul_x, smul_y, smul_z] <;> field_simp <;> ring
      · field_simp; ring
    · refine fin ((-s.val - j) / k) (((k * (d.val - n.real.dot c.real) + i * j) / (-s.val) - i) / k)
        (rel_add (rel_add RO (rel_smul S (rel_neg RU))) (rel_smul Sinv (rel_neg RW))) ?_ ?_
      · apply ext <;> simp only [add_x, add_y, add_z, sub_x, sub_y, sub_z, smul_x, smul_y, smul_z] <;> field_simp <;> ring
      · field_simp; ring
  · -- With `k` and `j` zero: a line along `v`.
    have kz : k = 0 := by simpa using K.2.symm.trans ((Surd.isZero_spec K.1).1 (by simpa using hk))
    have jz : j = 0 := J.2.symm.trans ((Surd.isZero_spec J.1).1 hj)
    have iz : i ≠ 0 := fun e => n0 ⟨e, jz, kz⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    subst hg
    have A := E.div I
    refine fin ((d.val - n.real.dot c.real) / i) s.val (rel_add (rel_add (rel_of hc) (rel_smul A (rel_of hu)))
      (rel_smul S (rel_add (rel_of hv) (rel_smul A (rel_of hw))))) ?_ ?_
    · apply ext <;> simp only [add_x, add_y, add_z, smul_x, smul_y, smul_z] <;> ring
    · rw [kz, jz]; field_simp; ring
  · -- With `k` and `i` zero: a line along `u`.
    have kz : k = 0 := by simpa using K.2.symm.trans ((Surd.isZero_spec K.1).1 (by simpa using hk))
    have iz : i = 0 := I.2.symm.trans ((Surd.isZero_spec I.1).1 hi)
    have jz : j ≠ 0 := fun e => hj ((Surd.isZero_spec J.1).2 (J.2.trans e))
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    subst hg
    have A := E.div J
    refine fin s.val ((d.val - n.real.dot c.real) / j) (rel_add (rel_add (rel_of hc) (rel_smul A (rel_of hv)))
      (rel_smul S (rel_add (rel_of hu) (rel_smul A (rel_of hw))))) ?_ ?_
    · apply ext <;> simp only [add_x, add_y, add_z, smul_x, smul_y, smul_z] <;> ring
    · rw [kz, iz]; field_simp; ring
  · -- With `k` zero: a parabola.
    have kz : k = 0 := by simpa using K.2.symm.trans ((Surd.isZero_spec K.1).1 (by simpa using hk))
    have jz : j ≠ 0 := fun e => hj ((Surd.isZero_spec J.1).2 (J.2.trans e))
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    subst hg
    refine fin s.val ((d.val - n.real.dot c.real - i * s.val) / j)
      (rel_add (rel_add (rel_add (rel_of hc) (rel_smul (E.div J) (rel_of hv)))
        (rel_smul S (rel_add (rel_sub (rel_of hu) (rel_smul (I.div J) (rel_of hv))) (rel_smul (E.div J) (rel_of hw)))))
        (rel_smul (S.mul S) (rel_smul (I.div J).neg (rel_of hw)))) ?_ ?_
    · apply ext <;> simp only [add_x, add_y, add_z, sub_x, sub_y, sub_z, smul_x, smul_y, smul_z] <;> field_simp <;> ring
    · rw [kz]; field_simp; ring

end LeanKernel
