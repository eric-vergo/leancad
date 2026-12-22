import LeanKernel.Edit
import Proofs.Sheet

/-!
# Fillets and chamfers between planar faces

This file proves that the fillet disc `touching` finds between two planar faces is tangent to both. Each point of
tangency lies on that face's line through the edge, and the centre lies one radius away from it, perpendicular to the
face. It also proves where `Bevel.ends` puts the ends of a chamfer between planar faces.

## Main definitions

* `LeanKernel.crossOut p n m k`: the intersection of the two faces' lines, each offset by `k`.

## Main statements

* `LeanKernel.touching_flat_spec`: the fillet disc between two planar faces is tangent to both face lines.
* `LeanKernel.ends_flat`: where the ends of a chamfer between planar faces lie.
* `LeanKernel.on_line`: the second end of a chamfer given by a length and an angle lies on the second face's line.

## Tags

fillet, chamfer, tangent disc, offset line, planar face
-/

namespace LeanKernel
open Surd Solid

/-- `crossOut p n m k` is the intersection of the two faces' lines through `p`, each offset by `k` along its normal. -/
def crossOut (p : P2) (n m : P2) (k : Surd) : P2 :=
  let d := dot2 n p + k; let e := dot2 m p + k; let det := n.1 * m.2 - n.2 * m.1
  ((d * m.2 - n.2 * e) / det, (n.1 * e - d * m.1) / det)

theorem touching_flat {p : P2} {s t : Side} (hs : s.centre = none) (ht : t.centre = none) {r : Surd} {convex : Bool}
    {o a b : P2} (h : touching p s t r convex = .ok (o, a, b)) :
    (s.out.1 * t.out.2 - s.out.2 * t.out.1).isZero = false ∧ o = crossOut p s.out t.out (if convex then -r else r) ∧
      a = add2 o s.out (-(if convex then -r else r)) ∧ b = add2 o t.out (-(if convex then -r else r)) := by
  simp only [touching, hs, ht] at h
  generalize (if convex = true then -r else r) = k at h ⊢
  cases z : (s.out.1 * t.out.2 - s.out.2 * t.out.1).isZero
  · simp only [pure_bind, z, Bool.false_eq_true, ite_false] at h
    have h := Except.ok.inj h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    refine ⟨rfl, ?_, rfl, rfl⟩
    split_ifs with c
    · revert c; simp only [List.filter]; split <;> simp_all [crossOut]
    · rfl
  · simp [z] at h

/-- `pv q` is the real value of the planar point `q`, and `pfit q` states that its coordinates are well-formed. -/
noncomputable def pv (q : P2) : ℝ × ℝ := (q.1.val, q.2.val)
def pfit (q : P2) : Prop := q.1.Fit ∧ q.2.Fit

/-- Between two planar faces, the disc that `touching` finds is tangent to each face's line through the edge, with its
centre at signed distance `k` along that face's outward normal from the point of tangency. Here `k` is `-r` for a
convex edge and `r` otherwise. -/
theorem touching_flat_spec {p : P2} {s t : Side} (hs : s.centre = none) (ht : t.centre = none) {r : Surd} {convex : Bool}
    {o a b : P2} (h : touching p s t r convex = .ok (o, a, b)) (hp : pfit p) (hn : pfit s.out) (hm : pfit t.out)
    (hr : r.Fit) (un : s.out.1.val ^ 2 + s.out.2.val ^ 2 = 1) (um : t.out.1.val ^ 2 + t.out.2.val ^ 2 = 1) :
    let k := (if convex then -r else r).val
    let n := pv s.out; let m := pv t.out
    n.1 * (pv a).1 + n.2 * (pv a).2 = n.1 * (pv p).1 + n.2 * (pv p).2 ∧
    m.1 * (pv b).1 + m.2 * (pv b).2 = m.1 * (pv p).1 + m.2 * (pv p).2 ∧
    (pv o).1 - (pv a).1 = k * n.1 ∧ (pv o).2 - (pv a).2 = k * n.2 ∧
    (pv o).1 - (pv b).1 = k * m.1 ∧ (pv o).2 - (pv b).2 = k * m.2 ∧ (k = r.val ∨ k = -r.val) := by
  obtain ⟨z, rfl, rfl, rfl⟩ := touching_flat hs ht h
  intro k n m
  have fk : (if convex then -r else r).Fit := by split_ifs; exacts [(neg_fit hr).1, hr]
  have ek : (if convex then -r else r).val = k := rfl
  have kr : k = r.val ∨ k = -r.val := by simp only [k]; split_ifs; exacts [.inr (val_neg _), .inl rfl]
  have mf := fun {x y : Surd} (hx : x.Fit) (hy : y.Fit) => (mul_fit hx hy).1
  have mv := fun {x y : Surd} (hx : x.Fit) (hy : y.Fit) => val_mul hx.real hy.real
  -- The coordinates of the intersection point are well-formed.
  have fd : (dot2 s.out p + (if convex then -r else r)).Fit := (add_fit (add_fit (mf hn.1 hp.1) (mf hn.2 hp.2)).1 fk).1
  have fe : (dot2 t.out p + (if convex then -r else r)).Fit := (add_fit (add_fit (mf hm.1 hp.1) (mf hm.2 hp.2)).1 fk).1
  have fdet := (sub_fit (mf hn.1 hm.2) (mf hn.2 hm.1)).1
  have det0 : (s.out.1 * t.out.2 - s.out.2 * t.out.1).val ≠ 0 := fun q => by rw [(isZero_spec fdet).2 q] at z; cases z
  rw [val_sub, mv hn.1 hm.2, mv hn.2 hm.1] at det0
  have x1 := div_spec (sub_fit (mf fd hm.2) (mf hn.2 fe)).1 fdet
  have x2 := div_spec (sub_fit (mf hn.1 fe) (mf fd hm.1)).1 fdet
  have dv : (dot2 s.out p + (if convex then -r else r)).val = n.1 * (pv p).1 + n.2 * (pv p).2 + k := by
    simp only [dot2, val_add, mv hn.1 hp.1, mv hn.2 hp.2]; rfl
  have ev : (dot2 t.out p + (if convex then -r else r)).val = m.1 * (pv p).1 + m.2 * (pv p).2 + k := by
    simp only [dot2, val_add, mv hm.1 hp.1, mv hm.2 hp.2]; rfl
  have o1 : (pv (crossOut p s.out t.out (if convex then -r else r))).1 =
      ((n.1 * (pv p).1 + n.2 * (pv p).2 + k) * m.2 - n.2 * (m.1 * (pv p).1 + m.2 * (pv p).2 + k)) / (n.1 * m.2 - n.2 * m.1) := by
    show (_ / _ : Surd).val = _
    rw [x1.2, val_sub, val_sub, mv fd hm.2, mv hn.2 fe, mv hn.1 hm.2, mv hn.2 hm.1, dv, ev]; rfl
  have o2 : (pv (crossOut p s.out t.out (if convex then -r else r))).2 =
      (n.1 * (m.1 * (pv p).1 + m.2 * (pv p).2 + k) - (n.1 * (pv p).1 + n.2 * (pv p).2 + k) * m.1) / (n.1 * m.2 - n.2 * m.1) := by
    show (_ / _ : Surd).val = _
    rw [x2.2, val_sub, val_sub, mv hn.1 fe, mv fd hm.1, mv hn.1 hm.2, mv hn.2 hm.1, dv, ev]; rfl
  have fo : pfit (crossOut p s.out t.out (if convex then -r else r)) := ⟨x1.1, x2.1⟩
  have nk := (neg_fit fk).1
  have av : ∀ w : P2, pfit w → pv (add2 (crossOut p s.out t.out (if convex then -r else r)) w (-(if convex then -r else r))) =
      ((pv (crossOut p s.out t.out (if convex then -r else r))).1 - (pv w).1 * k,
        (pv (crossOut p s.out t.out (if convex then -r else r))).2 - (pv w).2 * k) := fun w hw => by
    simp only [add2, pv, val_add, mv hw.1 nk, mv hw.2 nk, val_neg, ek]; ring_nf
  rw [av _ hn, av _ hm]
  simp only [pv] at o1 o2 ⊢
  rw [o1, o2]
  simp only [n, m, pv] at un um det0 ⊢
  have det1 : -(t.out.1.val * s.out.2.val) + s.out.1.val * t.out.2.val ≠ 0 := fun q => det0 (by linarith)
  have hno : s.out.1.val * (((s.out.1.val * p.1.val + s.out.2.val * p.2.val + k) * t.out.2.val - s.out.2.val *
      (t.out.1.val * p.1.val + t.out.2.val * p.2.val + k)) / (s.out.1.val * t.out.2.val - s.out.2.val * t.out.1.val)) +
      s.out.2.val * ((s.out.1.val * (t.out.1.val * p.1.val + t.out.2.val * p.2.val + k) - (s.out.1.val * p.1.val +
      s.out.2.val * p.2.val + k) * t.out.1.val) / (s.out.1.val * t.out.2.val - s.out.2.val * t.out.1.val)) =
      s.out.1.val * p.1.val + s.out.2.val * p.2.val + k := by rw [mul_div_assoc', mul_div_assoc', ← add_div, div_eq_iff det0]; ring
  have hmo : t.out.1.val * (((s.out.1.val * p.1.val + s.out.2.val * p.2.val + k) * t.out.2.val - s.out.2.val *
      (t.out.1.val * p.1.val + t.out.2.val * p.2.val + k)) / (s.out.1.val * t.out.2.val - s.out.2.val * t.out.1.val)) +
      t.out.2.val * ((s.out.1.val * (t.out.1.val * p.1.val + t.out.2.val * p.2.val + k) - (s.out.1.val * p.1.val +
      s.out.2.val * p.2.val + k) * t.out.1.val) / (s.out.1.val * t.out.2.val - s.out.2.val * t.out.1.val)) =
      t.out.1.val * p.1.val + t.out.2.val * p.2.val + k := by rw [mul_div_assoc', mul_div_assoc', ← add_div, div_eq_iff det0]; ring
  refine ⟨?_, ?_, by ring, by ring, by ring, by ring, kr⟩
  · linear_combination hno - k * un
  · linear_combination hmo - k * um

/-- The ends of a chamfer between planar faces. Given by two lengths, they lie that far along each face from the edge.
Given by a length and an angle, as its cosine and sine or as an `Angle`, the first lies that far along the first face,
and the second is where the line from the first along a direction `u`, not parallel to the second face, meets the
second face's line through the edge. -/
theorem ends_flat {p : P2} {s t : Side} (hs : s.centre = none) (ht : t.centre = none) {bv : Bevel} {a c : P2}
    (h : bv.ends p s t = .ok (a, c)) :
    (∀ d e, bv = .two d e → a = add2 p s.into d ∧ c = add2 p t.into e) ∧
    (∀ d cos sin, (bv = .angle d cos sin ∨ ∃ m, bv = .angled d ⟨cos, sin, m⟩) → a = add2 p s.into d ∧
      ∃ u : P2, (dot2 u t.out).isZero = false ∧ c = add2 a u (dot2 (p.1 - a.1, p.2 - a.2) t.out / dot2 u t.out)) := by
  cases bv with
  | two d e =>
    simp only [Bevel.ends, Side.chord, hs, ht, pure_bind] at h
    have h := Except.ok.inj h
    simp only [Prod.mk.injEq] at h
    exact ⟨fun d' e' q => (by cases q; exact ⟨h.1.symm, h.2.symm⟩),
      fun _ _ _ q => (by rcases q with q | ⟨_, q⟩ <;> cases q)⟩
  | angle d cos sin =>
    simp only [Bevel.ends, Side.chord, hs, ht, pure_bind, Option.isSome_none, Bool.false_eq_true, ite_false] at h
    refine ⟨fun _ _ q => (by cases q), fun d' cos' sin' q => ?_⟩
    rcases q with q | ⟨_, q⟩
    · cases q
      split_ifs at h
      all_goals first
        | (cases h; done)
        | (cases h; exact ⟨rfl, _, by simpa using ‹¬ (dot2 _ t.out).isZero = true›, rfl⟩)
    · cases q
  | angled d θ =>
    obtain ⟨cos, sin, m⟩ := θ
    simp only [Bevel.ends, Side.chord, hs, ht, pure_bind, Option.isSome_none, Bool.false_eq_true, ite_false] at h
    refine ⟨fun _ _ q => (by cases q), fun d' cos' sin' q => ?_⟩
    rcases q with q | ⟨_, q⟩
    · cases q
    · cases q
      split_ifs at h
      all_goals cases h
      all_goals exact ⟨rfl, _, by simpa using ‹¬ (dot2 _ t.out).isZero = true›, rfl⟩

/-- The second end of a chamfer given by a length and an angle lies on the second face's line through the edge. -/
theorem on_line {p a u n : P2} (hp : pfit p) (ha : pfit a) (hu : pfit u) (hn : pfit n) (k : (dot2 u n).isZero = false) :
    let c := add2 a u (dot2 (p.1 - a.1, p.2 - a.2) n / dot2 u n)
    n.1.val * c.1.val + n.2.val * c.2.val = n.1.val * p.1.val + n.2.val * p.2.val := by
  intro c
  have mf := fun {x y : Surd} (hx : x.Fit) (hy : y.Fit) => (mul_fit hx hy).1
  have mv := fun {x y : Surd} (hx : x.Fit) (hy : y.Fit) => val_mul hx.real hy.real
  have fun' : (dot2 u n).Fit := (add_fit (mf hu.1 hn.1) (mf hu.2 hn.2)).1
  have fx : (dot2 (p.1 - a.1, p.2 - a.2) n).Fit := (add_fit (mf (sub_fit hp.1 ha.1).1 hn.1) (mf (sub_fit hp.2 ha.2).1 hn.2)).1
  have q := div_spec fx fun'
  have k0 : (dot2 u n).val ≠ 0 := fun z => by rw [(isZero_spec fun').2 z] at k; cases k
  have e1 : (u.1 * (dot2 (p.1 - a.1, p.2 - a.2) n / dot2 u n)).val = u.1.val * ((dot2 (p.1 - a.1, p.2 - a.2) n).val /
      (dot2 u n).val) := by rw [mv hu.1 q.1, q.2]
  have e2 : (u.2 * (dot2 (p.1 - a.1, p.2 - a.2) n / dot2 u n)).val = u.2.val * ((dot2 (p.1 - a.1, p.2 - a.2) n).val /
      (dot2 u n).val) := by rw [mv hu.2 q.1, q.2]
  simp only [c, add2, val_add, e1, e2]
  simp only [dot2, val_add, mv hu.1 hn.1, mv hu.2 hn.2, mv (sub_fit hp.1 ha.1).1 hn.1, mv (sub_fit hp.2 ha.2).1 hn.2,
    val_sub] at k0 ⊢
  have key : (u.1.val * n.1.val + u.2.val * n.2.val) * (((p.1.val - a.1.val) * n.1.val + (p.2.val - a.2.val) * n.2.val) /
      (u.1.val * n.1.val + u.2.val * n.2.val)) = (p.1.val - a.1.val) * n.1.val + (p.2.val - a.2.val) * n.2.val :=
    mul_div_cancel₀ _ k0
  linear_combination key

end LeanKernel
