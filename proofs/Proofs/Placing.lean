import Proofs.ChamferAll
import Proofs.Laws
import Proofs.Second

/-!
# Placed solids are the images of the solid

`Spec.placed`: `s.placed o i j k`, for a square frame `i`, `j`, `k`, is the image of `s` by
`x ↦ o + x₀ i + x₁ j + x₂ k`.

* `mapped_body`: mapping every surface of a recipe so that each puts the image of a point on the side the point was
  keeps the recipe: the image of a point is in the result just where the point is in the recipe.
* `frame_bij`: a square frame of nonzero length maps space onto itself one to one.
* `Surf.Laws.Placement.cut_placed`: the inside of a placed surface is the image of the surface's inside, for any surface
  that is given by its laws.
* `placed_holds`: with the law `Surf.placement` for each surface, the theorem.
-/

namespace LeanKernel

open Matrix Spec Set

/-- Where a map of surfaces puts the image of each point on the side the point was, the image of a point is in the
mapped recipe just where the point is in the recipe. -/
theorem mapped_body {G : Surf → Surf} {g : Box → Box} {φ : R3 → R3}
    (hside : ∀ t : Surf, t.Fit → ∀ x, (G t).sideAt (V3.at_ (φ x)) = t.sideAt (V3.at_ x)) :
    ∀ (s s' : Solid), s.Fit → s.mapped (fun t => .ok (G t, false)) g = .ok s' → ∀ x, φ x ∈ s'.body ↔ x ∈ s.body := by
  intro s
  induction s with
  | prim sides box =>
    intro s' hs h x
    simp [Solid.mapped] at h
    obtain ⟨a, ha, rfl⟩ := h
    have m : List.mapM (fun x : Surf × Bool => (Except.ok (G x.1, x.2) : Res (Surf × Bool))) sides =
        .ok (sides.map fun x => (G x.1, x.2)) := List.mapM_pure
    obtain rfl := Except.ok.inj (ha.symm.trans m)
    simp only [Solid.body, List.forall_mem_map, Set.mem_ofPred_eq]
    exact forall₂_congr fun p hp => by rw [hside p.1 (hs p hp)]
  | union a b iha ihb =>
    intro s' hs h x
    rcases ha : Solid.mapped (fun t => Except.ok (G t, false)) g a with _ | a'
    · simp only [Solid.mapped, ha, bind, Except.bind] at h; cases h
    rcases hb : Solid.mapped (fun t => Except.ok (G t, false)) g b with _ | b' <;> simp only [Solid.mapped, ha, hb, bind, Except.bind] at h
    · cases h
    cases h
    simp only [Solid.body, Set.mem_union, iha a' hs.1 ha x, ihb b' hs.2 hb x]
  | inter a b iha ihb =>
    intro s' hs h x
    rcases ha : Solid.mapped (fun t => Except.ok (G t, false)) g a with _ | a'
    · simp only [Solid.mapped, ha, bind, Except.bind] at h; cases h
    rcases hb : Solid.mapped (fun t => Except.ok (G t, false)) g b with _ | b' <;> simp only [Solid.mapped, ha, hb, bind, Except.bind] at h
    · cases h
    cases h
    simp only [Solid.body, Set.mem_inter_iff, iha a' hs.1 ha x, ihb b' hs.2 hb x]
  | diff a b iha ihb =>
    intro s' hs h x
    rcases ha : Solid.mapped (fun t => Except.ok (G t, false)) g a with _ | a'
    · simp only [Solid.mapped, ha, bind, Except.bind] at h; cases h
    rcases hb : Solid.mapped (fun t => Except.ok (G t, false)) g b with _ | b' <;> simp only [Solid.mapped, ha, hb, bind, Except.bind] at h
    · cases h
    cases h
    simp only [Solid.body, Set.mem_sdiff, iha a' hs.1 ha x, ihb b' hs.2 hb x]
  | refused why => intro s' _ h; cases h
  | note n s ih =>
    intro s' hs h x
    rcases e : Solid.mapped (fun t => Except.ok (G t, false)) g s with _ | t <;>
      simp only [Solid.mapped, e, bind, Except.bind, pure, Except.pure] at h
    · cases h
    cases h
    exact ih t hs e x

/-- The spec's map is the kernel's `o + way`, point by point. -/
theorem at_place (o i j k : P3) (x : R3) :
    V3.at_ (pt o + x 0 • pt i + x 1 • pt j + x 2 • pt k) = o.real + V3.way i.real j.real k.real (V3.at_ x) := by
  apply V3.ext' <;>
  simp only [V3.at_, V3.way, pt, V3.real, add_x, add_y, add_z, smul_x, smul_y, smul_z, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;>
  ring

/-- A frame of three mutually perpendicular vectors of equal nonzero length maps space onto itself one to one: its
matrix `M`, of rows `i`, `j` and `k`, has `M Mᵀ = L`, and so `Mᵀ M = L` too. -/
theorem frame_bij {i j k : P3} {L : ℝ} (f : Frame i.real j.real k.real L) (L0 : L ≠ 0) (o : R3) :
    Function.Bijective fun x : R3 => o + x 0 • pt i + x 1 • pt j + x 2 • pt k := by
  set M : Matrix (Fin 3) (Fin 3) ℝ := ![pt i, pt j, pt k]
  have d : ∀ a b : P3, pt a ⬝ᵥ pt b = a.real.dot b.real := fun a b => by rw [pt_eq, pt_eq, vec3_dotProduct]; rfl
  have MM : M * Mᵀ = L • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    ext a b
    show M a ⬝ᵥ M b = _
    fin_cases a <;> fin_cases b <;>
      simp [M, d, f.ii, f.jj, f.kk, f.ij, f.jk, f.ki, dot_comm j.real i.real, dot_comm k.real j.real,
        dot_comm i.real k.real]
  have MtM : Mᵀ * M = L • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    have r : M * (L⁻¹ • Mᵀ) = 1 := by rw [Matrix.mul_smul, MM, smul_smul, inv_mul_cancel₀ L0, one_smul]
    have l := mul_eq_one_comm.1 r
    rw [Matrix.smul_mul] at l
    calc Mᵀ * M = L • (L⁻¹ • (Mᵀ * M)) := by rw [smul_smul, mul_inv_cancel₀ L0, one_smul]
      _ = L • 1 := by rw [l]
  have t : ∀ v : R3, v 0 • pt i + v 1 • pt j + v 2 • pt k = Mᵀ *ᵥ v := fun v => by
    ext c
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    change _ = pt i c * v 0 + pt j c * v 1 + pt k c * v 2
    ring
  have e : ∀ x : R3, o + x 0 • pt i + x 1 • pt j + x 2 • pt k = o + Mᵀ *ᵥ x := fun x => by
    rw [← t]; abel
  constructor
  · intro x x' h
    simp only [e, add_right_inj] at h
    have := congrArg (M *ᵥ ·) h
    simp only [Matrix.mulVec_mulVec, MM, Matrix.smul_mulVec, Matrix.one_mulVec] at this
    exact (smul_right_injective _ L0) this
  · intro y
    refine ⟨L⁻¹ • (M *ᵥ (y - o)), ?_⟩
    simp only [e, Matrix.mulVec_smul, Matrix.mulVec_mulVec, MtM, Matrix.smul_mulVec, Matrix.one_mulVec, smul_smul,
      inv_mul_cancel₀ L0, one_smul]
    abel

/-- The points inside a surface that a square frame of positive length has placed, or outside it, are the image of the
points inside the surface, or outside it, for any surface that is given by its laws. -/
theorem Surf.Laws.Placement.cut_placed {L : Surf.Laws} (P : L.Placement) (hL : L.Fit) {o i j k : P3} {l2 l : Surd}
    (ho : o.Fit) (hi : i.Fit) (hj : j.Fit) (hk : k.Fit) (h2 : l2.Fit) (hl : l.Fit)
    (f : Frame i.real j.real k.real l2.val) (ll : l.val = √l2.val) (pos : 0 < l2.val) (flip : Bool) :
    (P.placed o i j k l2 l).cut flip =
      (fun x : R3 => pt o + x 0 • pt i + x 1 • pt j + x 2 • pt k) '' L.cut flip := by
  have bij := frame_bij f pos.ne' (pt o)
  have mem : ∀ x : R3, pt o + x 0 • pt i + x 1 • pt j + x 2 • pt k ∈ (P.placed o i j k l2 l).cut flip ↔
      x ∈ L.cut flip := fun x => by
    simp only [Surf.Laws.cut, Set.mem_ofPred_eq, at_place, P.placed_spec hL ho hi hj hk h2 hl f ll pos]
  ext y
  obtain ⟨x, rfl⟩ := bij.2 y
  rw [mem x]
  exact ⟨fun h => ⟨x, h, rfl⟩, fun ⟨x', h, e⟩ => bij.1 e ▸ h⟩

theorem placed_holds : placed := by
  intro s s' o i j k hs ho hi hj hk h
  unfold Solid.placed at h
  simp only [bind, Except.bind] at h
  split_ifs at h with c1 c2
  split at h
  · cases h
  rename_i l hl
  simp only [bne, Bool.or_eq_true, not_or, Bool.not_eq_true, Bool.not_eq_false'] at c1
  obtain ⟨⟨⟨⟨cj, ck⟩, cij⟩, cjk⟩, cki⟩ := c1
  have fii := fit_dot hi hi
  have jj := (Surd.beq_spec (fit_dot hj hj) fii).1 cj
  have kk := (Surd.beq_spec (fit_dot hk hk) fii).1 ck
  have ij := (Surd.isZero_spec (fit_dot hi hj)).1 cij
  have jk := (Surd.isZero_spec (fit_dot hj hk)).1 cjk
  have ki := (Surd.isZero_spec (fit_dot hk hi)).1 cki
  have F : Frame i.real j.real k.real (V3.dot i i).val :=
    ⟨(real_dot hi hi).symm, (real_dot hj hj).symm.trans jj, (real_dot hk hk).symm.trans kk,
      (real_dot hi hj).symm.trans ij, (real_dot hj hk).symm.trans jk, (real_dot hk hi).symm.trans ki⟩
  have pos : 0 < (V3.dot i i).val := by
    have n : (V3.dot i i).val ≠ 0 := fun e => c2 ((Surd.isZero_spec fii).2 e)
    have : 0 ≤ (V3.dot i i).val := by
      rw [real_dot hi hi]; simp only [V3.dot]; nlinarith [mul_self_nonneg i.real.x, mul_self_nonneg i.real.y,
        mul_self_nonneg i.real.z]
    exact lt_of_le_of_ne this (Ne.symm n)
  obtain ⟨⟨lF, lv⟩, -⟩ := rootOf_eq fii hl
  have hb := mapped_body (G := fun t => t.placed o i j k (V3.dot i i) l)
    (φ := fun x => pt o + x 0 • pt i + x 1 • pt j + x 2 • pt k)
    (fun t ht x => by rw [at_place]; exact t.placement.placed_spec ht ho hi hj hk fii lF F lv pos (V3.at_ x)) s s' hs h
  have bij := frame_bij F pos.ne' (pt o)
  ext y
  obtain ⟨x, rfl⟩ := bij.2 y
  rw [hb x]
  constructor
  · intro hx; exact ⟨x, hx, rfl⟩
  · rintro ⟨x', hx', e⟩; rwa [bij.1 e] at hx' 

end LeanKernel
