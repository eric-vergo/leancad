import Proofs.Placing

/-!
# A surface given by its laws alone

In this file we give a surface that is not of the kernel's type `Surf`: the points `p` with `|p - c|⁴ = w`, whose
polynomial has degree four. We prove its laws, and get from the generic proofs what they prove of the kernel's own
surfaces: its inside is a Borel set, the part of a box inside it lies between the two computed fractions, and its placed
inside is the image of its inside. So those proofs take no more of a surface than its laws, and the laws can be met by a
surface that they were not written for.

## Main definitions

* `LeanKernel.LawsCases.laws`: the laws of the surface.
* `LeanKernel.LawsCases.interval`, `LeanKernel.LawsCases.slopes`, `LeanKernel.LawsCases.placement`: its test of a box,
  its polynomial and its placements.

## Tags

example, implicit surface, laws, quartic
-/

open MeasureTheory

namespace LeanKernel.LawsCases

/-- The polynomial `|p - c|⁴ - w`, in any of the kernel's arithmetics. -/
def poly {α : Type} [Arith α] (c : P3) (w : Surd) (p : V3 α) : α :=
  let d := p - V3.of c
  d.dot d * d.dot d - Arith.of w

theorem poly_alike {α β : Type} [Arith α] [Arith β] {R : α → β → Prop} (h : Alike R) {c : P3} {w : Surd}
    (hc : c.Fit) (hw : w.Fit) {p : V3 α} {q : V3 β} (k : p.Rel R q) : R (poly c w p) (poly c w q) :=
  have d := h.sub3 k (h.of3 hc)
  h.sub (h.mul (h.dot d d) (h.dot d d)) (h.of hw)

theorem sign_nonpos {x : ℝ} : SignType.sign x ≤ 0 ↔ x ≤ 0 := sign_nonpos_iff

/-- The laws of the surface `|p - c|⁴ = w`. -/
noncomputable def laws (c : P3) (w : Surd) : Surf.Laws where
  side p := (poly c w p).sign
  sideAt p := SignType.sign (poly c w p)
  Fit := c.Fit ∧ w.Fit
  side_spec h p hp := by
    have v := poly_alike is_alike h.1 h.2 (is_real hp)
    rw [Surd.sign_spec v.1, v.2]
  measurableSet_inside := by
    simp only [sign_nonpos]
    refine measurableSet_le (Continuous.measurable ?_) measurable_const
    simp only [poly, V3.dot, V3.of, Solid.sub_parts]
    fun_prop

/-- The test of a box: the sign of the polynomial's enclosure over it. -/
noncomputable def interval (c : P3) (w : Surd) : (laws c w).Interval where
  sideIv b := if (poly c w b).hi < 0 then some true else if 0 < (poly c w b).lo then some false else none
  sideIv_spec h b p k r e := by
    have v := poly_alike holds_alike h.1 h.2 k
    change SignType.sign (poly c w p) = _
    split_ifs at e with n q <;> cases e
    · have n' : ((poly c w b).hi : ℝ) < 0 := by exact_mod_cast n
      exact _root_.sign_neg (v.2.trans_lt n')
    · have q' : (0 : ℝ) < (poly c w b).lo := by exact_mod_cast q
      exact _root_.sign_pos (q'.trans_le v.1)

/-- The polynomial decides the side everywhere. -/
noncomputable def slopes (c : P3) (w : Surd) : (laws c w).Slopes where
  plain _ := true
  polyAt := poly c w
  linear := poly c w
  plain_spec _ _ _ _ _ := sign_nonpos
  linear_spec h _ d _ _ k := poly_alike (Linear.near_alike d) h.1 h.2 k

/-- Placed by a frame of squared length `l2`, the surface is `|p - c'|⁴ = l2² w` about the placed point `c'`. -/
noncomputable def placement (c : P3) (w : Surd) : (laws c w).Placement where
  placed o i j k l2 _ := laws (o + V3.way i j k c) (w * (l2 * l2))
  placed_spec h o i j k l2 _ ho hi hj hk h2 _ f _ pos p := by
    have e : poly (o + V3.way i j k c) (w * (l2 * l2)) (o.real + V3.way i.real j.real k.real p) =
        l2.val * l2.val * poly c w p := by
      change V3.dot (_ - (o + V3.way i j k c).real) (_ - (o + V3.way i j k c).real) *
        V3.dot (_ - (o + V3.way i j k c).real) (_ - (o + V3.way i j k c).real) - (w * (l2 * l2)).val =
          l2.val * l2.val * (V3.dot (p - c.real) (p - c.real) * V3.dot (p - c.real) (p - c.real) - w.val)
      rw [LeanKernel.real_add, real_way hi hj hk h.1, way_sub, f.dot, Surd.val_mul h.2.real (Surd.mul_fit h2 h2).1.real,
        Surd.val_mul h2.real h2.real]
      ring
    change SignType.sign _ = SignType.sign _
    rw [e, sign_scaled (mul_pos pos pos)]

variable {c : P3} {w : Surd}

/-! ### What the generic proofs give -/

/-- The inside of the surface is a Borel set. -/
example (flip : Bool) : MeasurableSet ((laws c w).cut flip) := (laws c w).measurableSet_cut flip

/-- The part of a box inside the surface lies between the two computed fractions of the box. -/
example (hc : c.Fit) (hw : w.Fit) {b : Box} (hb : b.Right) (flip : Bool) :
    Solid.Share b ((laws c w).cut flip) (((slopes c w).share b flip).getD (0, 1)) :=
  (slopes c w).share_getD hb ⟨hc, hw⟩ flip

/-- The two fractions say something: of this box, which the surface `|p|⁴ = 1` cuts, they leave out neither its inside
nor its outside. -/
example : ((slopes ⟨0, 0, 0⟩ 1).share ⟨(3 / 4, 0, 0), (5 / 4, 1 / 8, 1 / 8)⟩ false).any
    (fun q => 0 < q.1 && q.2 < 1) = true := by
  decide +kernel

/-- Turned, moved and scaled by a square frame, the inside of the surface is the image of its inside. -/
example (hc : c.Fit) (hw : w.Fit) {o i j k : P3} {l2 l : Surd} (ho : o.Fit) (hi : i.Fit) (hj : j.Fit) (hk : k.Fit)
    (h2 : l2.Fit) (hl : l.Fit) (f : Frame i.real j.real k.real l2.val) (ll : l.val = √l2.val) (pos : 0 < l2.val) :
    (laws (o + V3.way i j k c) (w * (l2 * l2))).cut false =
      (fun x : R3 => Spec.pt o + x 0 • Spec.pt i + x 1 • Spec.pt j + x 2 • Spec.pt k) '' (laws c w).cut false :=
  (placement c w).cut_placed ⟨hc, hw⟩ ho hi hj hk h2 hl f ll pos false

end LeanKernel.LawsCases
