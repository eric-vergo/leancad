/-
`squared`, an ellipse's half axes from any two ways of it: the two turned by one angle, square to each other, the longer first.
-/
import Proofs.Half
import Proofs.Moment
import Proofs.Placed

namespace LeanKernel
open Real

/-- `U` and `W` are `u` and `w` turned by the angle of the cosine `c` and the sine `s`. -/
def Rotated (u w U W : V3 ℝ) (c s : ℝ) : Prop :=
  c ^ 2 + s ^ 2 = 1 ∧ U = V3.smul c u + V3.smul s w ∧ W = V3.smul c w + V3.smul (-s) u

theorem V3.dot_self_nonneg (v : V3 ℝ) : 0 ≤ v.dot v := by simp only [V3.dot]; nlinarith [sq_nonneg v.x, sq_nonneg v.y, sq_nonneg v.z]

/-- **`squared` gives the half axes of the ellipse `c + cos θ u + sin θ w`**: `u` and `w` turned by one angle, square to
each other, the longer first. -/
theorem squared_spec {u w U W : P3} (hu : u.Fit) (hw : w.Fit) (e : squared u w = .ok (U, W)) :
    U.Fit ∧ W.Fit ∧ (∃ c s, Rotated u.real w.real U.real W.real c s) ∧ U.real.dot W.real = 0 ∧
      W.real.dot W.real ≤ U.real.dot U.real := by
  have D : ∀ {p q : P3}, p.Fit → q.Fit → (V3.dot p q).Eq (p.real.dot q.real) := fun hp hq => ⟨fit_dot hp hq, real_dot hp hq⟩
  -- The longer first: else turned on a right angle.
  have L : ∀ {U0 W0 : P3}, U0.Fit → W0.Fit → (∃ c s, Rotated u.real w.real U0.real W0.real c s) →
      U0.real.dot W0.real = 0 →
      (if (V3.dot U0 U0 - V3.dot W0 W0).sign < 0 then (W0, -U0) else (U0, W0)) = (U, W) →
      U.Fit ∧ W.Fit ∧ (∃ c s, Rotated u.real w.real U.real W.real c s) ∧ U.real.dot W.real = 0 ∧
        W.real.dot W.real ≤ U.real.dot U.real := by
    intro U0 W0 h1 h2 ⟨c, s, cs, eU, eW⟩ o k
    have sg := ((D h1 h1).sub (D h2 h2)).neg_iff
    split_ifs at k with l
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj k
      refine ⟨h2, fit_neg3 h1, ⟨-s, c, by linear_combination cs, ?_, ?_⟩, ?_, ?_⟩
      · rw [eW]; apply V3.ext' <;> simp only [V3.smul, V3.add_x, V3.add_y, V3.add_z] <;> ring
      · rw [real_neg3, eU]; apply V3.ext' <;> simp only [V3.smul, V3.add_x, V3.add_y, V3.add_z] <;> ring
      · rw [real_neg3]; simp only [V3.dot] at o ⊢; linear_combination -o
      · have nn : ∀ v : V3 ℝ, (⟨-v.x, -v.y, -v.z⟩ : V3 ℝ).dot ⟨-v.x, -v.y, -v.z⟩ = v.dot v := fun v => by
          simp only [V3.dot]; ring
        rw [real_neg3, nn]; linarith [sg.1 l]
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj k
      exact ⟨h1, h2, ⟨c, s, cs, eU, eW⟩, o, not_lt.1 fun k => l (sg.2 (by linarith))⟩
  unfold squared at e
  simp only at e
  by_cases z : (V3.dot u w).isZero = true
  · rw [if_pos z] at e
    exact L hu hw ⟨1, 0, by norm_num, by apply V3.ext' <;> simp [V3.smul, V3.add_x, V3.add_y, V3.add_z],
      by apply V3.ext' <;> simp [V3.smul, V3.add_x, V3.add_y, V3.add_z]⟩ ((D hu hw).isZero.1 z) (Except.ok.inj e)
  rw [if_neg z] at e
  have eh : (V3.dot u u - V3.dot w w).Eq (u.real.dot u.real - w.real.dot w.real) := (D hu hu).sub (D hw hw)
  have ed : (2 * V3.dot u w).Eq (2 * u.real.dot w.real) := (show (2 : Surd).Eq 2 from Swing.two_eq).mul (D hu hw)
  have d0 : 2 * u.real.dot w.real ≠ 0 := fun k => z ((D hu hw).isZero.2 (by linarith))
  obtain ⟨ρ, eρ, -, e⟩ := root_run' ((eh.mul eh).add (ed.mul ed)) e
  have ex := eh.add eρ
  obtain ⟨l, el, -, e⟩ := root_run' ((ex.mul ex).add (ed.mul ed)) e
  have li : l.inv.Eq _ := ⟨(Surd.inv_spec el.1).1, by rw [(Surd.inv_spec el.1).2, el.2]⟩
  generalize hρ : √((u.real.dot u.real - w.real.dot w.real) * (u.real.dot u.real - w.real.dot w.real) +
    2 * u.real.dot w.real * (2 * u.real.dot w.real)) = ρ' at ex li
  have ρρ : ρ' * ρ' = (u.real.dot u.real - w.real.dot w.real) * (u.real.dot u.real - w.real.dot w.real) +
      2 * u.real.dot w.real * (2 * u.real.dot w.real) := by
    rw [← hρ]; exact Real.mul_self_sqrt (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _))
  generalize hx : u.real.dot u.real - w.real.dot w.real + ρ' = x at ex li
  generalize hd : 2 * u.real.dot w.real = d at ed li d0
  generalize hl : √(x * x + d * d) = l' at li
  have ll : l' * l' = x * x + d * d := by
    rw [← hl]; exact Real.mul_self_sqrt (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _))
  have l0 : l' ≠ 0 := fun k => d0 (by rw [k] at ll; nlinarith [sq_nonneg x, sq_nonneg d])
  have F0 : ((u.smul (V3.dot u u - V3.dot w w + ρ) + w.smul (2 * V3.dot u w)).smul l.inv).Fit :=
    fit_smul li.1 (fit_add3 (fit_smul ex.1 hu) (fit_smul ed.1 hw))
  have G0 : ((w.smul (V3.dot u u - V3.dot w w + ρ) - u.smul (2 * V3.dot u w)).smul l.inv).Fit :=
    fit_smul li.1 (fit_sub3 (fit_smul ex.1 hw) (fit_smul ed.1 hu))
  have TU : ((u.smul (V3.dot u u - V3.dot w w + ρ) + w.smul (2 * V3.dot u w)).smul l.inv).real =
      V3.smul (x * l'⁻¹) u.real + V3.smul (d * l'⁻¹) w.real := by
    rw [real_smul li.1 (fit_add3 (fit_smul ex.1 hu) (fit_smul ed.1 hw)), real_add, real_smul ex.1 hu,
      real_smul ed.1 hw, li.2, ex.2, ed.2]
    apply V3.ext' <;> simp only [V3.smul, V3.add_x, V3.add_y, V3.add_z] <;> ring
  have TW : ((w.smul (V3.dot u u - V3.dot w w + ρ) - u.smul (2 * V3.dot u w)).smul l.inv).real =
      V3.smul (x * l'⁻¹) w.real + V3.smul (-(d * l'⁻¹)) u.real := by
    rw [real_smul li.1 (fit_sub3 (fit_smul ex.1 hw) (fit_smul ed.1 hu)), real_sub3, real_smul ex.1 hw,
      real_smul ed.1 hu, li.2, ex.2, ed.2]
    apply V3.ext' <;> simp only [V3.smul, V3.add_x, V3.add_y, V3.add_z, V3.sub_x, V3.sub_y, V3.sub_z] <;> ring
  refine L F0 G0 ⟨x * l'⁻¹, d * l'⁻¹, by field_simp; linear_combination -ll, TU, TW⟩ ?_ (Except.ok.inj e)
  rw [TU, TW]
  have dot_turn : ∀ (a b c f : ℝ), (V3.smul a u.real + V3.smul b w.real).dot (V3.smul c w.real + V3.smul f u.real) =
      a * c * u.real.dot w.real + a * f * u.real.dot u.real + b * c * w.real.dot w.real + b * f * u.real.dot w.real :=
    fun a b c f => by simp only [V3.dot, V3.smul, V3.add_x, V3.add_y, V3.add_z]; ring
  rw [dot_turn]
  rw [← hx] ; rw [← hd] at *
  linear_combination (u.real.dot w.real * l'⁻¹ ^ 2) * ρρ

end LeanKernel
