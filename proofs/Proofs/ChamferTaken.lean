import Proofs.EdgeCut
import Proofs.Features
import Proofs.Marks
import Proofs.Numbered
import Proofs.Piece

/-!
# A chamfer takes away what it should

In this file we prove that `Solid.bevelled` with one straight convex edge between flat faces takes away the part of
the corner that the chamfer changes, and nothing else, for a solid of flat faces. The solid can have any number of
faces, and the edge any angle below half a turn. Past the edge's ends the solid has nothing in the changed part of the
corner.

One condition stays: the kernel has to read the edge right from its boundary of the solid (`Spec.EdgeTold`). It is a
condition on the one edge and call. The kernel proposes with floats how far past an end of the edge the change goes, and
the theorem holds for every place at that end or past it, which is all that `Stop.reach` is asked for.

The proof follows the kernel. `Corner.piece` gives the swept triangle of the chamfer, and `Corner.between` ends it
past the edge's ends. Where faces of the solid stop it, `Solid.agrees` has shown that the solid is just what those
faces keep.

## Main statements

* `LeanKernel.Spec.chamfer_of_edgeTold`: the chamfer of one edge.
* `LeanKernel.Spec.chamferTakesFor_of_edgesTold`: the same for every edge of a solid whose boundary tells its edges
  right.

## Tags

chamfer, edge, bevel, half-space
-/

open Set Topology LeanKernel.Planar

namespace LeanKernel.Spec

open Solid

/-! ### The cross-section -/

theorem toSpace_add (a b : P3) : (a + b).toSpace = a.toSpace + b.toSpace := by
  ext i; fin_cases i <;> exact Surd.val_add _ _

theorem toSpace_sub (a b : P3) : (a - b).toSpace = a.toSpace - b.toSpace := by
  ext i; fin_cases i <;> exact Surd.val_sub _ _

theorem toSpace_smul {a : P3} {c : Surd} (ha : a.Fit) (hc : c.Fit) : (a.smul c).toSpace = c.val • a.toSpace := by
  ext i
  fin_cases i
  · exact Surd.val_mul hc.real ha.1.real
  · exact Surd.val_mul hc.real ha.2.1.real
  · exact Surd.val_mul hc.real ha.2.2.real

theorem coords_toSpace_inner (n : P3) (z : Space) : n.real.dot (coords z) = inner ℝ n.toSpace z :=
  (inner_toSpace n z).symm

/-- The side of a plane on which a point is, by the inner product. -/
theorem sideAt_plane (n : P3) (d : Surd) (z : Space) :
    (Surf.plane n d).sideAt (coords z) = SignType.sign (inner ℝ n.toSpace z - d.val) := by
  rw [plane_side, inner_toSpace]

/-- The vector product of two vectors of the cross-section. -/
def det2 (a b : ℝ × ℝ) : ℝ := a.1 * b.2 - a.2 * b.1

variable {c : Corner} {a b u w : P2}

theorem left_val (ha : a.1.Fit ∧ a.2.Fit) (hb : b.1.Fit ∧ b.2.Fit) :
    (0 < Solid.left a b (0, 0) ↔ 0 < det2 (PlaneEdges.val2 a) (PlaneEdges.val2 b)) ∧
    (Solid.left a b (0, 0) < 0 ↔ det2 (PlaneEdges.val2 a) (PlaneEdges.val2 b) < 0) := by
  have f0 : (0 : Surd).Fit := Surd.fit_ofRat 0
  have m := fun {x y : Surd} (h : x.Fit) (k : y.Fit) => Surd.val_mul h.real k.real
  have g := fun {x y : Surd} (h : x.Fit) (k : y.Fit) => (Surd.sub_fit h k).1
  have h := (Surd.sub_fit (Surd.mul_fit (g hb.1 ha.1) (g f0 ha.2)).1 (Surd.mul_fit (g hb.2 ha.2) (g f0 ha.1)).1).1
  have e : ((b.1 - a.1) * (0 - a.2) - (b.2 - a.2) * (0 - a.1)).val = det2 (PlaneEdges.val2 a) (PlaneEdges.val2 b) := by
    rw [Surd.val_sub, m (g hb.1 ha.1) (g f0 ha.2), m (g hb.2 ha.2) (g f0 ha.1), Surd.val_sub, Surd.val_sub,
      Surd.val_sub, Surd.val_sub, PlaneEdges.zero_val]
    simp only [det2, PlaneEdges.val2]; ring
  have k : ∀ σ : SignType, (0 < (σ : ℤ) ↔ σ = 1) ∧ ((σ : ℤ) < 0 ↔ σ = -1) := by decide
  change (0 < ((b.1 - a.1) * (0 - a.2) - (b.2 - a.2) * (0 - a.1)).sign ↔ _) ∧
    (((b.1 - a.1) * (0 - a.2) - (b.2 - a.2) * (0 - a.1)).sign < 0 ↔ _)
  rw [Surd.sign_spec h, (k _).1, (k _).2, sign_eq_one_iff, sign_eq_neg_one_iff, e]
  exact ⟨Iff.rfl, Iff.rfl⟩

theorem val2_eq (ha : a.1.Fit ∧ a.2.Fit) (hb : b.1.Fit ∧ b.2.Fit) (h : (a == b) = true) :
    PlaneEdges.val2 a = PlaneEdges.val2 b := by
  have h : (a.1 == b.1 && a.2 == b.2) = true := h
  rw [Bool.and_eq_true] at h
  exact Prod.ext ((Surd.beq_spec ha.1 hb.1).1 h.1) ((Surd.beq_spec ha.2 hb.2).1 h.2)

/-- On which side of a line of the cross-section a point is. -/
theorem mem_line (hc : c.frame.1.Fit ∧ c.frame.2.1.Fit ∧ c.frame.2.2.Fit) (hn : ‖c.frame.2.1.toSpace‖ = 1 ∧
    ‖c.frame.2.2.toSpace‖ = 1 ∧ inner ℝ c.frame.2.1.toSpace c.frame.2.2.toSpace = 0) (ha : a.1.Fit ∧ a.2.Fit)
    (hb : b.1.Fit ∧ b.2.Fit) {z : Space} {ζ : ℝ × ℝ}
    (h1 : inner ℝ c.frame.2.1.toSpace (z - c.frame.1.toSpace) = ζ.1)
    (h2 : inner ℝ c.frame.2.2.toSpace (z - c.frame.1.toSpace) = ζ.2) : z ∈ (c.line a b).1.points ↔
      0 ≤ det2 (PlaneEdges.val2 b - PlaneEdges.val2 a) (ζ - PlaneEdges.val2 a) := by
  obtain ⟨fo, fi, fn⟩ := hc
  obtain ⟨i1, n1, i0⟩ := hn
  have i1' : inner ℝ c.frame.2.1.toSpace c.frame.2.1.toSpace = (1 : ℝ) := by
    rw [real_inner_self_eq_norm_sq, i1]; norm_num
  have n1' : inner ℝ c.frame.2.2.toSpace c.frame.2.2.toSpace = (1 : ℝ) := by
    rw [real_inner_self_eq_norm_sq, n1]; norm_num
  have g1 := (Surd.sub_fit hb.1 ha.1).1
  have g2 := (Surd.sub_fit hb.2 ha.2).1
  have fm := fit_sub3 (fit_smul g2 fi) (fit_smul g1 fn)
  have fp := fit_add3 (fit_add3 fo (fit_smul ha.1 fi)) (fit_smul ha.2 fn)
  have i0' : inner ℝ c.frame.2.2.toSpace c.frame.2.1.toSpace = (0 : ℝ) := by rw [real_inner_comm, i0]
  rw [Corner.line, mem_across fm fp, ← sub_nonneg, ← inner_sub_right, toSpace_sub, toSpace_smul fi g2,
    toSpace_smul fn g1,
    toSpace_add, toSpace_add, toSpace_smul fi ha.1, toSpace_smul fn ha.2, Surd.val_sub, Surd.val_sub]
  have e : c.frame.1.toSpace + a.1.val • c.frame.2.1.toSpace + a.2.val • c.frame.2.2.toSpace - z =
      a.1.val • c.frame.2.1.toSpace + a.2.val • c.frame.2.2.toSpace - (z - c.frame.1.toSpace) := by abel
  rw [e]
  generalize z - c.frame.1.toSpace = y at h1 h2
  simp only [inner_sub_left, inner_sub_right, inner_add_right, inner_smul_left, inner_smul_right, i1', n1', i0, i0', h1,
    h2,
    RCLike.conj_to_real, det2, PlaneEdges.val2, Prod.fst_sub, Prod.snd_sub]
  constructor <;> intro k <;> linarith

/-- The triangle of the edge and the points `u` and `w`, swept along the edge, in the coordinates of those points. -/
theorem mem_triangle (hc : c.frame.1.Fit ∧ c.frame.2.1.Fit ∧ c.frame.2.2.Fit) (hn : ‖c.frame.2.1.toSpace‖ = 1 ∧
    ‖c.frame.2.2.toSpace‖ = 1 ∧ inner ℝ c.frame.2.1.toSpace c.frame.2.2.toSpace = 0) (hu : u.1.Fit ∧ u.2.Fit)
    (hw : w.1.Fit ∧ w.2.Fit) (hD : 0 < det2 (PlaneEdges.val2 u) (PlaneEdges.val2 w)) {z : Space} {l k : ℝ}
    (h1 : inner ℝ c.frame.2.1.toSpace (z - c.frame.1.toSpace) = l * u.1.val + k * w.1.val)
    (h2 : inner ℝ c.frame.2.2.toSpace (z - c.frame.1.toSpace) = l * u.2.val + k * w.2.val) :
    z ∈ (prim [c.line u w, c.line w (0, 0), c.line (0, 0) u] none).points ↔ 0 ≤ l ∧ 0 ≤ k ∧ l + k ≤ 1 := by
  have f0 : ((0, 0) : P2).1.Fit ∧ ((0, 0) : P2).2.Fit := ⟨Surd.fit_ofRat 0, Surd.fit_ofRat 0⟩
  have z0 : PlaneEdges.val2 (0, 0) = 0 := by ext <;> exact PlaneEdges.zero_val
  have L := fun {a b : P2} (ha : a.1.Fit ∧ a.2.Fit) (hb : b.1.Fit ∧ b.2.Fit) =>
    mem_line hc hn ha hb (ζ := (l * u.1.val + k * w.1.val, l * u.2.val + k * w.2.val)) h1 h2
  have e : z ∈ (prim [c.line u w, c.line w (0, 0), c.line (0, 0) u] none).points ↔
      z ∈ (c.line u w).1.points ∧ z ∈ (c.line w (0, 0)).1.points ∧ z ∈ (c.line (0, 0) u).1.points := by
    simp only [points, mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    rfl
  rw [e, L hu hw, L hw f0, L f0 hu, z0]
  simp only [det2, PlaneEdges.val2, Prod.fst_sub, Prod.snd_sub, Prod.fst_zero, Prod.snd_zero] at hD ⊢
  set D := u.1.val * w.2.val - u.2.val * w.1.val with hD'
  have e1 : (w.1.val - u.1.val) * (l * u.2.val + k * w.2.val - u.2.val) -
      (w.2.val - u.2.val) * (l * u.1.val + k * w.1.val - u.1.val) = D * (1 - l - k) := by rw [hD']; ring
  have e2 : (0 - w.1.val) * (l * u.2.val + k * w.2.val - w.2.val) -
      (0 - w.2.val) * (l * u.1.val + k * w.1.val - w.1.val) =
      D * l := by rw [hD']; ring
  have e3 : (u.1.val - 0) * (l * u.2.val + k * w.2.val - 0) -
      (u.2.val - 0) * (l * u.1.val + k * w.1.val - 0) = D * k := by
    rw [hD']; ring
  rw [e1, e2, e3, mul_nonneg_iff_of_pos_left hD, mul_nonneg_iff_of_pos_left hD, mul_nonneg_iff_of_pos_left hD]
  constructor
  · rintro ⟨a, b, c⟩; exact ⟨b, c, by linarith⟩
  · rintro ⟨a, b, c⟩; exact ⟨by linarith, a, b⟩

/-! ### What is known of the sides -/

/-- Points `v` with weights not below zero that sum to 1 and give the value of each affine function at `z`. -/
def Hold (V : List P3) (z : Space) : Prop := ∀ (n : Space) (r : ℝ),
  ((∀ v ∈ V, inner ℝ n v.toSpace ≤ r) → inner ℝ n z ≤ r) ∧ ((∀ v ∈ V, r ≤ inner ℝ n v.toSpace) → r ≤ inner ℝ n z)

theorem sideOver_spec {V : List P3} (hV : ∀ v ∈ V, v.Fit) {z : Space} (h : Hold V z) {f : Surf} (hf : f.IsPlane)
    (h0 : f.sideAt (coords z) ≠ 0) {v : Bool} (hv : sideOver V f = some v) : f.sideAt (coords z) < 0 ↔ v = true := by
  obtain ⟨n, d, rfl, hn, hd⟩ := hf
  have le : ∀ σ : SignType, ((σ : ℤ).sign ≤ 0 ↔ σ ≤ 0) := by decide
  have ge : ∀ σ : SignType, ((σ : ℤ).sign ≥ 0 ↔ 0 ≤ σ) := by decide
  have at_ : ∀ x ∈ V, (Surf.plane n d).side x = (SignType.sign (inner ℝ n.toSpace x.toSpace - d.val) : ℤ) :=
      fun x hx => by
    rw [side_spec (s := .plane n d) (show Surf.Fit (.plane n d) from ⟨hn, hd⟩) (hV x hx), ← coords_toSpace,
      sideAt_plane]
  rw [sideAt_plane] at h0 ⊢
  unfold sideOver at hv
  dsimp only at hv
  split_ifs at hv with _ k k
  · cases hv
    simp only [List.all_map, List.all_eq_true, Function.comp_apply, decide_eq_true_eq] at k
    have := (h n.toSpace d.val).1 fun x hx => by
      have := k x hx
      rw [at_ x hx, le, _root_.sign_nonpos_iff] at this
      linarith
    have := lt_of_le_of_ne this fun e => h0 (by rw [e, sub_self, sign_zero])
    simpa [sign_eq_neg_one_iff] using this
  · cases hv
    simp only [List.all_map, List.all_eq_true, Function.comp_apply, decide_eq_true_eq] at k
    have := (h n.toSpace d.val).2 fun x hx => by
      have := k x hx
      rw [at_ x hx, ge, _root_.sign_nonneg_iff] at this
      linarith
    simpa [sign_eq_neg_one_iff] using this

/-- What the kernel knows of the sides around a change is right, where the edge's own faces have the point on the side
that their normals tell. -/
theorem told_spec {g : Ground} {hull : List P2} {l : List P3} {z : Space}
    (own : ∀ x ∈ g.own, x.1.IsPlane ∧ (x.1.sideAt (coords z) < 0 ↔ x.2 = true))
    (hV : ∀ v ∈ l.flatMap fun z => hull.map fun r => z + c.frame.2.1.smul r.1 + c.frame.2.2.smul r.2, v.Fit)
    (hz : Hold (l.flatMap fun z => hull.map fun r => z + c.frame.2.1.smul r.1 + c.frame.2.2.smul r.2) z)
    {f : Surf} {v : Bool} (hf : f.IsPlane) (h0 : f.sideAt (coords z) ≠ 0) (h : c.told g hull l f = some v) :
    f.sideAt (coords z) < 0 ↔ v = true := by
  unfold Corner.told at h
  rcases Option.or_eq_some_iff.1 h with h | ⟨-, h⟩
  · obtain ⟨⟨t, k⟩, m, h⟩ := List.exists_of_findSome?_eq_some h
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨turned, hs, rfl⟩ := h
    obtain ⟨⟨n, d, rfl, hn, hd⟩, hk⟩ := own _ m
    obtain ⟨n', d', rfl, hn', hd'⟩ := hf
    have side := same_plane hn hn' hd hd' hs (coords z)
    dsimp only at hk
    rw [side] at h0 ⊢
    clear * - h0 hk
    generalize (Surf.plane n d).sideAt (coords z) = x at h0 hk
    exact (by decide : ∀ (x : SignType) (turned k : Bool), (if turned then -1 else 1) * x ≠ 0 → (x < 0 ↔ k = true) →
      ((if turned then -1 else 1) * x < 0 ↔ (k != turned) = true)) x turned k h0 hk
  · exact sideOver_spec hV hz hf h0 h

/-- The place that `Stop.reach` gives for an end of an edge is at that end or past it. -/
theorem reach_spec {t : Stop} (ha : t.at_.Fit) (ho : t.on.Fit) {i n : P3} {hull : List P2} {q : P3}
    (h : t.reach i n hull = .ok q) : q.Fit ∧ ∃ d : ℝ, 0 ≤ d ∧ q.toSpace = t.at_.toSpace + d • t.on.toSpace := by
  unfold Stop.reach at h
  split at h
  · cases h
    exact ⟨ha, 0, le_rfl, by rw [zero_smul, add_zero]⟩
  · split at h
    · rename_i d hd
      cases h
      have k := List.find?_some hd
      simp only [Bool.and_eq_true, decide_eq_true_eq] at k
      have fd : (Surd.ofRat d).Fit := Surd.fit_ofRat d
      exact ⟨fit_add3 ha (fit_smul fd ho), d, by exact_mod_cast k.1, by
        rw [toSpace_add, toSpace_smul ho fd, Surd.val_ofRat]⟩
    · cases h

theorem forward_of {t : Stop} (ha : t.at_.Fit) (ho : t.on.Fit) (i n : P3) (hull : List P2) :
    t.Forward i n hull := fun q hq => by
  obtain ⟨fq, d, hd, e⟩ := reach_spec ha ho hq
  refine ⟨fq, ?_⟩
  rw [e, inner_add_right, inner_smul_right]
  have := mul_nonneg hd (real_inner_self_nonneg (x := t.on.toSpace))
  linarith

/-- The surfaces of a solid of planes make up a thin set. -/
theorem thin_surfs {s : Solid} (hs : s.Fit) (hp : s.Proper) :
    Thin {z : Space | ∃ f ∈ s.surfsOf, f.sideAt (coords z) = 0} := by
  have e : {z : Space | ∃ f ∈ s.surfsOf, f.sideAt (coords z) = 0} =
      ⋃ f ∈ s.surfsOf, {z : Space | f.sideAt (coords z) = 0} := by ext; simp
  rw [e]
  refine Thin.biUnion fun f hf => ?_
  have T := hp.tame hs f hf
  have o : IsOpen {z : Space | f.sideAt (coords z) = 0}ᶜ := by
    have : {z : Space | f.sideAt (coords z) = 0}ᶜ = {z | f.sideAt (coords z) < 0} ∪ {z | 0 < f.sideAt (coords z)} := by
      ext z; exact lt_or_lt_iff_ne.symm
    rw [this]
    exact T.isOpen_inside.union T.isOpen_outside
  exact ⟨isOpen_compl_iff.1 o,
    interior_eq_empty_iff_dense_compl.1 (MeasureTheory.Measure.interior_eq_empty_of_null T.volume_on)⟩

theorem no_of_make {s : Solid} {b : Brep} (h : Brep.make s = .ok b) : s.no = none := by
  unfold Brep.make Brep.checked at h
  cases k : s.no with
  | none => rfl
  | some w =>
    rw [k] at h
    cases h

/-! ### The cut -/

section Mix

variable {x y z l v θ r : ℝ}

private theorem mix3_le (hl : 0 ≤ l) (hv : 0 ≤ v) (h0 : 0 ≤ 1 - l - v) (hx : x ≤ r) (hy : y ≤ r) (hz : z ≤ r) :
    l * x + v * y + (1 - l - v) * z ≤ r := by
  linarith [mul_le_mul_of_nonneg_left hx hl, mul_le_mul_of_nonneg_left hy hv, mul_le_mul_of_nonneg_left hz h0]

private theorem le_mix3 (hl : 0 ≤ l) (hv : 0 ≤ v) (h0 : 0 ≤ 1 - l - v) (hx : r ≤ x) (hy : r ≤ y) (hz : r ≤ z) :
    r ≤ l * x + v * y + (1 - l - v) * z := by
  linarith [mul_le_mul_of_nonneg_left hx hl, mul_le_mul_of_nonneg_left hy hv, mul_le_mul_of_nonneg_left hz h0]

private theorem mix_le (h1 : 0 ≤ 1 - θ) (h0 : 0 ≤ θ) (hx : x ≤ r) (hy : y ≤ r) : (1 - θ) * x + θ * y ≤ r := by
  linarith [mul_le_mul_of_nonneg_left hx h1, mul_le_mul_of_nonneg_left hy h0]

private theorem le_mix (h1 : 0 ≤ 1 - θ) (h0 : 0 ≤ θ) (hx : r ≤ x) (hy : r ≤ y) : r ≤ (1 - θ) * x + θ * y := by
  linarith [mul_le_mul_of_nonneg_left hx h1, mul_le_mul_of_nonneg_left hy h0]

end Mix

theorem beside_swap (p q u₁ u₂ : Space) (τ α β : ℝ) : beside q p u₁ u₂ τ α β = beside p q u₁ u₂ (1 - τ) α β := by
  simp only [beside, sub_smul, one_smul, smul_sub]; abel

theorem beside_comm (p q u₁ u₂ : Space) (τ α β : ℝ) : beside p q u₂ u₁ τ β α = beside p q u₁ u₂ τ α β := by
  simp only [beside]; abel

theorem chamferPrism_swap (p q u₁ u₂ : Space) (d e : ℝ) : chamferPrism q p u₁ u₂ d e = chamferPrism p q u₁ u₂ d e := by
  have h : ∀ p q : Space, chamferPrism q p u₁ u₂ d e ⊆ chamferPrism p q u₁ u₂ d e := by
    rintro p q _ ⟨τ, α, β, a, b, k, rfl⟩
    exact ⟨1 - τ, α, β, a, b, k, beside_swap ..⟩
  exact (h p q).antisymm (h q p)

theorem corner_swap (p q u₁ u₂ : Space) : corner q p u₁ u₂ = corner p q u₁ u₂ := by
  have h : ∀ p q : Space, corner q p u₁ u₂ ⊆ corner p q u₁ u₂ := by
    rintro p q _ ⟨τ, α, β, a, b, rfl⟩
    exact ⟨1 - τ, α, β, a, b, beside_swap ..⟩
  exact (h p q).antisymm (h q p)

theorem slabOf_swap (p q : Space) : slabOf q p = slabOf p q := by
  ext x
  have e : inner ℝ (x - q) (p - q) = ‖q - p‖ ^ 2 - inner ℝ (x - p) (q - p) := by
    rw [← real_inner_self_eq_norm_sq, ← inner_sub_left, ← neg_sub q p, inner_neg_right, ← inner_neg_left]
    congr 1; abel
  simp only [slabOf, mem_ofPred_eq, e, mem_Icc, norm_sub_rev p q]
  constructor <;> rintro ⟨a, b⟩ <;> constructor <;> linarith

/-- The solid does not go on past an end of the edge, where it has nothing there in what the change takes. -/
theorem goesOn_false {s : Solid} {x : Stop} {p q u₁ u₂ : Space} {C : Set Space} (E : EndRead s x p q u₁ u₂ true)
    (near : ∀ᶠ z in 𝓝 p, z ∈ corner p q u₁ u₂ → z ∈ C) (hC : interior s.regular ∩ C ⊆ slabOf p q) :
    x.goesOn = false := by
  by_contra k
  obtain ⟨z, ⟨hz1, hz2, hz3⟩, hz4⟩ := ((E.past rfl (by simpa using k)).and_eventually near).exists
  exact absurd (hC ⟨hz1, hz4 (interior_subset hz2)⟩).1 (not_le.2 hz3)

/-- Near an end of the edge, the corner is in what a chamfer changes. -/
theorem near_chamferPrism {p q u₁ u₂ : Space} {d e : ℝ} (ne : p ≠ q) (h1 : inner ℝ u₁ (q - p) = 0)
    (h2 : inner ℝ u₂ (q - p) = 0) (li : LinearIndependent ℝ ![u₁, u₂]) (τ : ℝ) :
    ∀ᶠ z in 𝓝 (beside p q u₁ u₂ τ 0 0), z ∈ corner p q u₁ u₂ → z ∈ chamferPrism p q u₁ u₂ d e := by
  obtain ⟨T, A, B, -, cA, cB, hz, hc⟩ := exists_coords ne h1 h2 li
  have near : ∀ᶠ z in 𝓝 (beside p q u₁ u₂ τ 0 0), A z / d + B z / e < 1 := by
    refine ((cA.div_const d).add (cB.div_const e)).continuousAt.eventually_lt continuousAt_const ?_
    have h0 := hc τ 0 0
    change A _ / d + B _ / e < 1
    rw [h0.2.1, h0.2.2]; norm_num
  filter_upwards [near] with z h
  rintro ⟨τ, α, β, a, b, e'⟩
  have hA := (hc τ α β).2.1
  have hB := (hc τ α β).2.2
  rw [← e'] at hA hB
  exact ⟨τ, α, β, a, b, by rwa [hA, hB] at h, e'⟩

theorem beside_start (p q u₁ u₂ : Space) : beside p q u₁ u₂ 0 0 0 = p := by simp [beside]

theorem beside_end (p q u₁ u₂ : Space) : beside p q u₁ u₂ 1 0 0 = q := by simp [beside]

/-- What a change of a convex edge takes away. -/
theorem put_convex {c : Corner} (h : c.convex = true) (s t : Solid) : c.put s (some t) = s \ t := by
  rw [Corner.put, if_pos h]

/-- Where the kernel reads the edge right, what `Corner.piece` gives for a change of a convex edge between flat faces
whose cross-section is the triangle of the edge, the point `a` at `d` along the first face and the point `k` at `e`
along the second, less the inside of `keep`. It is in that triangle, and it has all that `s` has of a set `C` in it, if
`C` has all of the corner near the edge's ends and nothing of `s` past them. -/
theorem taken_of_read {s : Solid} {b : Brep} {x y : Stop} {m : P3} {p q u₁ u₂ : Space} {a k : P2} {d e : ℝ}
    {keep : Option Surf} {C : Set Space} {r : Option Solid} (hs : s.Fit) (hp : s.Proper) (flat : Flat s)
    (no : s.no = none) (fa : a.1.Fit ∧ a.2.Fit) (fk : k.1.Fit ∧ k.2.Fit)
    (va : a.1.val = c.first.into.1.val * d ∧ a.2.val = c.first.into.2.val * d)
    (vk : k.1.val = c.second.into.1.val * e ∧ k.2.val = c.second.into.2.val * e)
    (d0 : 0 < d) (e0 : 0 < e) (ne : p ≠ q) (s1 : inner ℝ u₁ (q - p) = 0) (s2 : inner ℝ u₂ (q - p) = 0)
    (li : LinearIndependent ℝ ![u₁, u₂]) (hm : m.toSpace = midpoint ℝ p q)
    (E : EdgeRead s b c x y m p q u₁ u₂ true) (at0 : c.at_ = (0, 0)) (ov : c.oval = none) (c1 : c.first.centre = none)
    (c2 : c.second.centre = none) (hP' : C ⊆ chamferPrism p q u₁ u₂ d e)
    (np : ∀ᶠ z in 𝓝 p, z ∈ corner p q u₁ u₂ → z ∈ C) (nq : ∀ᶠ z in 𝓝 q, z ∈ corner p q u₁ u₂ → z ∈ C)
    (hC : interior s.regular ∩ C ⊆ slabOf p q) (h : c.piece (s, b) a k keep = .ok r) :
    ∃ P : Solid, (c.put s r).points = s.points \ (match keep with | none => P.points | some f => P.points \ f.points) ∧
      (∀ τ α β, beside p q u₁ u₂ τ α β ∈ P.points → 0 ≤ α ∧ 0 ≤ β ∧ α / d + β / e ≤ 1) ∧
      ∀ z ∈ interior s.points, z ∈ C → z ∈ interior (corner p q u₁ u₂) →
        z ∉ {z : Space | ∃ f ∈ s.surfsOf, f.sideAt (coords z) = 0} → z ∈ P.points := by
  obtain ⟨fo, fi, fn⟩ := E.fit.1
  have f0 : (0 : Surd).Fit := Surd.fit_ofRat 0
  set I := c.frame.2.1.toSpace with hI
  set N := c.frame.2.2.toSpace with hN
  have u1 : u₁ = c.first.into.1.val • I + c.first.into.2.val • N := E.into₁.symm
  have u2 : u₂ = c.second.into.1.val • I + c.second.into.2.val • N := E.into₂.symm
  -- The two points of the chamfer and the edge span a triangle.
  have X : det2 (PlaneEdges.val2 a) (PlaneEdges.val2 k) ≠ 0 := by
    intro hX
    simp only [det2, PlaneEdges.val2, va.1, va.2, vk.1, vk.2] at hX
    have hX : c.first.into.1.val * c.second.into.2.val - c.first.into.2.val * c.second.into.1.val = 0 := by
      have : (d * e) *
          (c.first.into.1.val * c.second.into.2.val - c.first.into.2.val * c.second.into.1.val) = 0 := by
        linear_combination hX
      exact (mul_eq_zero.1 this).resolve_left (mul_pos d0 e0).ne'
    have pair := LinearIndependent.pair_iff.1 li
    obtain ⟨-, z1⟩ := pair c.second.into.1.val (-c.first.into.1.val) (by
      have : c.second.into.1.val • u₁ + (-c.first.into.1.val) • u₂ =
          (-(c.first.into.1.val * c.second.into.2.val - c.first.into.2.val * c.second.into.1.val)) • N := by
        rw [u1, u2]; module
      rw [this, hX, neg_zero, zero_smul])
    obtain ⟨-, z2⟩ := pair c.second.into.2.val (-c.first.into.2.val) (by
      have : c.second.into.2.val • u₁ + (-c.first.into.2.val) • u₂ =
          (c.first.into.1.val * c.second.into.2.val - c.first.into.2.val * c.second.into.1.val) • I := by
        rw [u1, u2]; module
      rw [this, hX, zero_smul])
    refine li.ne_zero 0 ?_
    simp only [Matrix.cons_val_zero]
    rw [u1, neg_eq_zero.1 z1, neg_eq_zero.1 z2]; simp
  have mid : c.frame.1.toSpace = p + (1 / 2 : ℝ) • (q - p) := by
    rw [E.middle, hm, midpoint_eq_smul_add, invOf_eq_inv]; module
  -- The kernel takes them in the order in which the edge is on the left.
  obtain ⟨u, w, ord, fu, fw, D, co⟩ : ∃ u w : P2, ((u, w) = (a, k) ∧ ¬ Solid.left a k (0, 0) < 0 ∨
      (u, w) = (k, a) ∧ Solid.left a k (0, 0) < 0) ∧ (u.1.Fit ∧ u.2.Fit) ∧ (w.1.Fit ∧ w.2.Fit) ∧
      0 < det2 (PlaneEdges.val2 u) (PlaneEdges.val2 w) ∧ ∀ τ α β, ∃ l v : ℝ,
        (0 ≤ l ∧ 0 ≤ v ∧ l + v ≤ 1 ↔ 0 ≤ α ∧ 0 ≤ β ∧ α / d + β / e ≤ 1) ∧
        beside p q u₁ u₂ τ α β = c.frame.1.toSpace + (τ - 1 / 2) • (q - p) + l • (u.1.val • I + u.2.val • N) +
          v • (w.1.val • I + w.2.val • N) := by
    have sa : ∀ α, 0 ≤ α / d ↔ 0 ≤ α := fun α =>
      ⟨fun h => by simpa [div_mul_cancel₀ _ d0.ne'] using mul_nonneg h d0.le, fun h => div_nonneg h d0.le⟩
    have sb : ∀ β, 0 ≤ β / e ↔ 0 ≤ β := fun β =>
      ⟨fun h => by simpa [div_mul_cancel₀ _ e0.ne'] using mul_nonneg h e0.le, fun h => div_nonneg h e0.le⟩
    have ea : ∀ α : ℝ, (α / d) • (a.1.val • I + a.2.val • N) = α • u₁ := fun α => by
      rw [u1, va.1, va.2]
      match_scalars <;> field_simp
    have eb : ∀ β : ℝ, (β / e) • (k.1.val • I + k.2.val • N) = β • u₂ := fun β => by
      rw [u2, vk.1, vk.2]
      match_scalars <;> field_simp
    rcases lt_or_gt_of_ne X with g | g
    · refine ⟨k, a, .inr ⟨rfl, (left_val fa fk).2.2 g⟩, fk, fa, ?_, fun τ α β => ⟨β / e, α / d, ?_, ?_⟩⟩
      · simp only [det2] at g ⊢; linarith
      · rw [sa, sb, add_comm (β / _)]; tauto
      · rw [ea, eb, mid, beside]; module
    · refine ⟨a, k, .inl ⟨rfl, fun h => (((left_val fa fk).2.1 h).trans g).false⟩, fa, fk, g,
        fun τ α β => ⟨α / d, β / e, ?_, ?_⟩⟩
      · rw [sa, sb]
      · rw [ea, eb, mid, beside]; module
  have z2 : PlaneEdges.val2 (0, 0) = 0 := by ext <;> exact PlaneEdges.zero_val
  have beq : ∀ {a b : P2}, (a.1.Fit ∧ a.2.Fit) → (b.1.Fit ∧ b.2.Fit) →
      det2 (PlaneEdges.val2 a) (PlaneEdges.val2 b) ≠ 0 ∨ PlaneEdges.val2 a ≠ PlaneEdges.val2 b → (a == b) = false := by
    intro a b fa fb hne
    by_contra h
    have h := val2_eq fa fb (by simpa using h)
    refine hne.elim (fun k => k ?_) fun k => k h
    rw [h, det2]; ring
  have f00 : ((0, 0) : P2).1.Fit ∧ ((0, 0) : P2).2.Fit := ⟨f0, f0⟩
  have nu : PlaneEdges.val2 u ≠ 0 := fun h => by rw [h, det2] at D; simp at D
  have nw : PlaneEdges.val2 w ≠ 0 := fun h => by rw [h, det2] at D; simp at D
  obtain ⟨P, rfl, hP⟩ := piece_ok at0 E.straight ov c1 c2 ord ((left_val fu fw).1.2 D) (beq fu fw (.inl D.ne'))
    (beq fu f00 (.inr (by rwa [z2]))) (beq fw f00 (.inr (by rwa [z2])))
    (beq f00 fu (.inr (by rw [z2]; exact nu.symm))) h
  -- The swept triangle in the coordinates beside the edge.
  have i1' : inner ℝ I I = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, E.unit.1]; norm_num
  have n1' : inner ℝ N N = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, E.unit.2.1]; norm_num
  have i0 : inner ℝ I N = (0 : ℝ) := E.unit.2.2
  have i0' : inner ℝ N I = (0 : ℝ) := by rw [real_inner_comm, i0]
  have sI : inner ℝ I (q - p) = (0 : ℝ) := E.square.1
  have sN : inner ℝ N (q - p) = (0 : ℝ) := E.square.2
  have tri : ∀ τ α β, beside p q u₁ u₂ τ α β ∈ (prim [c.line u w, c.line w (0, 0), c.line (0, 0) u] none).points ↔
      0 ≤ α ∧ 0 ≤ β ∧ α / d + β / e ≤ 1 := fun τ α β => by
    obtain ⟨l, v, hl, hz⟩ := co τ α β
    have e' : beside p q u₁ u₂ τ α β - c.frame.1.toSpace = (τ - 1 / 2) • (q - p) + l • (u.1.val • I + u.2.val • N) +
          v • (w.1.val • I + w.2.val • N) := by rw [hz]; abel
    rw [← hl]
    refine mem_triangle E.fit.1 E.unit fu fw D ?_ ?_ <;> rw [e'] <;>
      simp only [← hI, ← hN, inner_add_right, inner_smul_right, sI, sN, i1', n1', i0, i0'] <;> ring
  have flat' : s.Planar := fun f hf => by
    obtain ⟨n, d, rfl⟩ := flat f hf
    have ff := PlaneEdges.surfs_fit hs _ hf
    have hn : n.toSpace ≠ 0 := hp _ hf
    exact ⟨n, d, rfl, ff.1, ff.2, (isZero3_eq_false ff.1).2 fun h =>
      inner_self_ne_zero.2 hn ((inner_toSpace n n.toSpace).trans h)⟩
  have be : ∀ {x : Stop} {p q : Space} {u₁ u₂ : Space}, EndRead s x p q u₁ u₂ true → x.beside = [] := by
    intro x p q u₁ u₂ E
    refine List.eq_nil_iff_forall_not_mem.2 fun f hf => ?_
    obtain ⟨m, k⟩ := E.touched f hf
    obtain ⟨n, d, e⟩ := flat _ m
    exact k n d e
  obtain ⟨sub, sup⟩ := Corner.between_points E.ends E.straight E.kind (goesOn_false E.end₁ np hC)
    (goesOn_false E.end₂ (by rwa [corner_swap]) (by rwa [slabOf_swap])) (be E.end₁) (be E.end₂)
    ⟨E.end₁.fit.2.1, E.end₁.fit.1⟩
    ⟨E.end₂.fit.2.1, E.end₂.fit.1⟩ (forward_of E.end₁.fit.1 E.end₁.fit.2.1 _ _ _)
    (forward_of E.end₂.fit.1 E.end₂.fit.2.1 _ _ _) hP
  simp only [List.mem_singleton, iUnion_iUnion_eq_left] at sub sup
  refine ⟨P, ?_, fun τ α β h => (tri _ _ _).1 (sub h), fun z hzA hzC hin hzN => ?_⟩
  · rw [put_convex E.kind]
    cases keep with
    | none => rfl
    | some f =>
      change s.points \ (P.points \ _) = _
      congr 2
      simp only [points, List.mem_singleton, forall_eq]
      rfl
  · have slab := hC ⟨interior_maximal subset_closure isOpen_interior hzA, hzC⟩
    obtain ⟨τ, α, β, a0, b0, k1, rfl⟩ := hP' hzC
    obtain ⟨α0, β0⟩ := pos_of_mem_interior ne s1 s2 li hin
    have L : 0 < ‖q - p‖ ^ 2 := by have := norm_pos_iff.2 (sub_ne_zero.2 ne.symm); positivity
    have e1 : inner ℝ (q - p) (beside p q u₁ u₂ τ α β - p) = τ * ‖q - p‖ ^ 2 := by
      have : beside p q u₁ u₂ τ α β - p = τ • (q - p) + α • u₁ + β • u₂ := by rw [beside]; abel
      rw [this, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right, inner_smul_right,
        real_inner_comm, real_inner_comm u₁, real_inner_comm u₂, s1, s2, real_inner_self_eq_norm_sq]; ring
    rw [slabOf, mem_ofPred_eq, real_inner_comm, e1] at slab
    have τ0 : 0 ≤ τ := by by_contra h; nlinarith [slab.1]
    have τ1 : τ ≤ 1 := by by_contra h; nlinarith [slab.2]
    obtain ⟨a1, pa, oa⟩ := E.end₁.out
    obtain ⟨a2, pb, ob⟩ := E.end₂.out
    refine sup _ ((tri _ _ _).2 ⟨a0, b0, k1.le⟩) ?_ ?_ fun p' q' both hp' hq' hof hag => ?_
    · rw [E.end₁.place, oa, ← sub_nonneg, ← inner_sub_right, inner_smul_left]
      have : inner ℝ (p - q) (p - beside p q u₁ u₂ τ α β) = τ * ‖q - p‖ ^ 2 := by
        rw [← e1, ← inner_neg_neg, neg_sub, neg_sub]
      rw [this]
      simp only [RCLike.conj_to_real]; positivity
    · rw [E.end₂.place, ob, ← sub_nonneg, ← inner_sub_right, inner_smul_left]
      have : inner ℝ (q - p) (q - beside p q u₁ u₂ τ α β) = (1 - τ) * ‖q - p‖ ^ 2 := by
        have : q - beside p q u₁ u₂ τ α β = (q - p) - (beside p q u₁ u₂ τ α β - p) := by abel
        rw [this, inner_sub_right, e1, real_inner_self_eq_norm_sq]; ring
      rw [this]
      have : 0 ≤ 1 - τ := by linarith
      simp only [RCLike.conj_to_real]; positivity
    · obtain ⟨fp, d1, d1', ep⟩ := reach_spec E.end₁.fit.1 E.end₁.fit.2.1 hp'
      obtain ⟨fq, d2, d2', eq⟩ := reach_spec E.end₂.fit.1 E.end₂.fit.2.1 hq'
      have ep : p'.toSpace = p - (d1 * a1) • (q - p) := by rw [ep, E.end₁.place, oa]; module
      have eq : q'.toSpace = q + (d2 * a2) • (q - p) := by rw [eq, E.end₂.place, ob]; module
      have D1 : 0 ≤ d1 * a1 := mul_nonneg d1' pa.le
      have D2 : 0 ≤ d2 * a2 := mul_nonneg d2' pb.le
      have corner_ : ∀ {v : P3} {r : P2}, v.Fit → r.1.Fit ∧ r.2.Fit →
          (v + c.frame.2.1.smul r.1 + c.frame.2.2.smul r.2).Fit ∧
          (v + c.frame.2.1.smul r.1 + c.frame.2.2.smul r.2).toSpace = v.toSpace + (r.1.val • I + r.2.val • N) :=
        fun fv fr => ⟨fit_add3 (fit_add3 fv (fit_smul fr.1 fi)) (fit_smul fr.2 fn), by
          rw [toSpace_add, toSpace_add, toSpace_smul fi fr.1, toSpace_smul fn fr.2, add_assoc]⟩
      refine (agrees_spec flat' no (fun l hl f hf => ?_) hag (z := beside p q u₁ u₂ τ α β)
        (fun f hf h0 => hzN ⟨f, hf, h0⟩)
        fun f v hf h0 hv => told_spec ?_ ?_ ?_ hf h0 hv).1 (interior_subset hzA)
      · obtain ⟨m, hm, hfm⟩ := hof l hl f hf
        exact (List.mem_append.1 hm).elim (fun hm => E.end₁.fit.2.2 m hm f hfm) fun hm => E.end₂.fit.2.2 m hm f hfm
      · obtain ⟨-, -, f1, g1, t1, -, m1, -, o1⟩ := E.face₁
        obtain ⟨-, -, f2, g2, t2, -, m2, -, o2⟩ := E.face₂
        have pl : ∀ {f : Surf}, f.Fit → (∃ n d, f = .plane n d) → f.IsPlane := by
          rintro _ hf ⟨n, d, rfl⟩
          exact ⟨n, d, rfl, hf.1, hf.2⟩
        have := o2 τ β α α0
        rw [beside_comm] at this
        simp only [Corner.own, List.filterMap_cons, List.filterMap_nil, g1, g2, Option.map_some, List.mem_cons,
          List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        exact ⟨⟨pl t1 m1, o1 τ α β β0⟩, pl t2 m2, this⟩
      · simp only [List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
          List.append_nil, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        exact ⟨(corner_ fp fu).1, (corner_ fp fw).1, (corner_ fp f00).1, (corner_ fq fu).1, (corner_ fq fw).1,
          (corner_ fq f00).1⟩
      · obtain ⟨l, v, hl, hzz⟩ := co τ α β
        obtain ⟨l0, v0, lv⟩ := hl.2 ⟨a0, b0, k1.le⟩
        rw [mid] at hzz
        intro n r
        simp only [List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
          List.append_nil, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, (corner_ fp fu).2,
          (corner_ fp fw).2, (corner_ fp f00).2, (corner_ fq fu).2, (corner_ fq fw).2, (corner_ fq f00).2, ep, eq, hzz]
        generalize u.1.val • I + u.2.val • N = Uv
        generalize w.1.val • I + w.2.val • N = Wv
        simp only [PlaneEdges.zero_val, zero_smul, add_zero, inner_add_right, inner_sub_right, inner_smul_right]
        generalize d1 * a1 = E1 at *
        generalize d2 * a2 = E2 at *
        generalize inner ℝ n p = np
        generalize inner ℝ n q = nq
        generalize inner ℝ n Uv = gu
        generalize inner ℝ n Wv = gw
        -- The two ends at which the cross-section is taken, and where between them the point is.
        set P' := np - E1 * (nq - np) with hP'
        set Q' := nq + E2 * (nq - np) with hQ'
        have S : 0 < 1 + E1 + E2 := by linarith
        have θ0 : 0 ≤ (τ + E1) / (1 + E1 + E2) := by positivity
        have θ1 : 0 ≤ 1 - (τ + E1) / (1 + E1 + E2) := by
          rw [sub_nonneg, div_le_one S]; linarith
        have val : np + 1 / 2 * (nq - np) + (τ - 1 / 2) * (nq - np) + l * gu + v * gw =
            (1 - (τ + E1) / (1 + E1 + E2)) * (l * (P' + gu) + v * (P' + gw) + (1 - l - v) * P') +
            (τ + E1) / (1 + E1 + E2) * (l * (Q' + gu) + v * (Q' + gw) + (1 - l - v) * Q') := by
          rw [hP', hQ']; field_simp; ring
        have r0 : 0 ≤ 1 - l - v := by linarith
        generalize (τ + E1) / (1 + E1 + E2) = θ at θ0 θ1 val
        rw [val]
        constructor <;> rintro ⟨h1, h2, h3, h4, h5, h6⟩
        · exact mix_le θ1 θ0 (mix3_le l0 v0 r0 h1 h2 h3) (mix3_le l0 v0 r0 h4 h5 h6)
        · exact le_mix θ1 θ0 (le_mix3 l0 v0 r0 h1 h2 h3) (le_mix3 l0 v0 r0 h4 h5 h6)

/-- Where the kernel reads the edge right, what it takes for a chamfer of a convex edge between flat faces is what the
chamfer should take. -/
theorem cut_of_read {s : Solid} {b : Brep} {x y : Stop} {m : P3} {p q u₁ u₂ : Space} {d e : Surd}
    {r : Option Solid} (hs : s.Fit) (hp : s.Proper) (flat : Flat s) (no : s.no = none) (fd : d.Fit) (fe : e.Fit)
    (d0 : 0 < d.val) (e0 : 0 < e.val) (ne : p ≠ q) (s1 : inner ℝ u₁ (q - p) = 0) (s2 : inner ℝ u₂ (q - p) = 0)
    (li : LinearIndependent ℝ ![u₁, u₂]) (hm : m.toSpace = midpoint ℝ p q)
    (E : EdgeRead s b c x y m p q u₁ u₂ true) (at0 : c.at_ = (0, 0)) (ov : c.oval = none) (c1 : c.first.centre = none)
    (c2 : c.second.centre = none) (hC : interior s.regular ∩ chamferPrism p q u₁ u₂ d.val e.val ⊆ slabOf p q)
    (h : c.piece (s, b) (add2 c.at_ c.first.into d) (add2 c.at_ c.second.into e) none = .ok r) :
    reg (c.put s r).points = reg (s.regular \ chamferPrism p q u₁ u₂ d.val e.val) := by
  obtain ⟨⟨i1, i2⟩, j1, j2⟩ := E.fit.2
  have f0 : (0 : Surd).Fit := Surd.fit_ofRat 0
  have mul := fun {x y : Surd} (h : x.Fit) (k : y.Fit) => Surd.val_mul h.real k.real
  rw [at0] at h
  have n1 := near_chamferPrism (d := d.val) (e := e.val) ne s1 s2 li 0
  have n2 := near_chamferPrism (d := d.val) (e := e.val) ne s1 s2 li 1
  rw [beside_start] at n1
  rw [beside_end] at n2
  obtain ⟨P, put, sub, sup⟩ := taken_of_read hs hp flat no
    ⟨(Surd.add_fit f0 (Surd.mul_fit i1 fd).1).1, (Surd.add_fit f0 (Surd.mul_fit i2 fd).1).1⟩
    ⟨(Surd.add_fit f0 (Surd.mul_fit j1 fe).1).1, (Surd.add_fit f0 (Surd.mul_fit j2 fe).1).1⟩
    (by constructor <;> rw [add2, Surd.val_add, PlaneEdges.zero_val, zero_add, mul (by assumption) fd])
    (by constructor <;> rw [add2, Surd.val_add, PlaneEdges.zero_val, zero_add, mul (by assumption) fe])
    d0 e0 ne s1 s2 li hm E at0 ov c1 c2 Subset.rfl n1 n2 hC h
  obtain ⟨T, A, B, -, -, -, hz, -⟩ := exists_coords ne s1 s2 li
  rw [put]
  refine reg_diff_of_cut (thin_surfs hs hp) (chamferPrism_subset ne s1 s2 li d0 e0) (fun z hzP => ?_)
    fun z hzA hzC hzN => sup z hzA (interior_subset hzC) (interior_mono ?_ hzC) hzN
  · dsimp only at hzP
    rw [hz z] at hzP ⊢
    obtain ⟨a, b, k⟩ := sub _ _ _ hzP
    exact mem_closure_chamferPrism a b k
  · rintro _ ⟨τ, α, β, a, b, _, e⟩
    exact ⟨τ, α, β, a, b, e⟩

/-- What `bevelled` gives for one straight edge between flat faces: the solid less what `Corner.piece` gives. -/
theorem bevelled_ok {s t : Solid} {pick : P3 → Bool} {first : Surf → Bool} {d e : Surd}
    (h : s.bevelled pick first (.two d e) = .ok t) : ∃ b l, Brep.make s = .ok b ∧ corners' b pick first = .ok l ∧
      ∀ c, l = [c] → c.first.centre = none → c.second.centre = none → ∃ r,
        c.piece (s, b) (add2 c.at_ c.first.into d) (add2 c.at_ c.second.into e) none = .ok r ∧
        t.points = (c.put s r).points := by
  have h := Res.calledAs_eq_ok.1 h
  simp only [bevelledEach, Res.asked_eq_ok] at h
  obtain ⟨b, hb, h⟩ := bind_ok h
  obtain ⟨found, hf, h⟩ := bind_ok h
  obtain ⟨_, -, h⟩ := bind_ok h
  obtain ⟨made, hm, h⟩ := bind_ok h
  obtain ⟨_, -, h⟩ := bind_ok h
  obtain ⟨_, -, h⟩ := bind_ok h
  cases h
  simp only [List.mapM_cons, List.mapM_nil] at hf
  obtain ⟨⟨k, ends⟩, hf, h⟩ := bind_ok hf
  obtain ⟨l, hl, hf⟩ := bind_ok hf
  obtain ⟨ends', he, hf⟩ := bind_ok hf
  cases hf
  cases h
  refine ⟨b, l, hb, hl, ?_⟩
  rintro c rfl c1 c2
  simp only [List.mapM_cons, List.mapM_nil, Bevel.ends, Side.chord, c1, c2, pure_bind] at he
  cases he
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.foldlM_cons, List.foldlM_nil] at hm
  obtain ⟨_, hu, hm⟩ := bind_ok hm
  obtain ⟨r, hr, hu⟩ := bind_ok hu
  cases hu
  cases hm
  refine ⟨r, hr, ?_⟩
  rw [points_withMark', ← points_bare, bare_carrying, points_bare]

/-- **A chamfer of a convex edge that ends square**, on a solid of flat faces, takes away what it should, where the
kernel reads that edge right. That is a condition on the one edge and call. -/
theorem chamfer_of_edgeTold {s t : Solid} {pick : P3 → Bool} {first : Surf → Bool} {d e : Surd}
    {m : P3} {p q u₁ u₂ : Space} (hs : s.Fit) (hp : s.Proper) (flat : Flat s) (fd : d.Fit) (fe : e.Fit) (d0 : 0 < d.val)
    (e0 : 0 < e.val) (ne : p ≠ q) (s1 : inner ℝ u₁ (q - p) = 0) (s2 : inner ℝ u₂ (q - p) = 0)
    (li : LinearIndependent ℝ ![u₁, u₂]) (mid : m.toSpace = midpoint ℝ p q)
    (told : EdgeTold s pick first m p q u₁ u₂ true)
    (hf : TakesFirst s first {x | ∃ τ α, 0 ≤ α ∧ x = beside p q u₁ u₂ τ α 0}
      {x | ∃ τ β, 0 ≤ β ∧ x = beside p q u₁ u₂ τ 0 β} true)
    (hC : interior s.regular ∩ chamferPrism p q u₁ u₂ d.val e.val ⊆ slabOf p q)
    (h : s.bevelled pick first (.two d e) = .ok t) (ha : t.exactness ≠ .approximate) :
    t.regular = reg (s.regular \ chamferPrism p q u₁ u₂ d.val e.val) := by
  obtain ⟨b, l, hb, hl, ht⟩ := bevelled_ok h
  have hb' : b.exactness ≠ .approximate := fun k => ha (by
    have := Spec.bevelledMark_holds s t b pick first (.two d e) hb h
    rw [k] at this
    exact (by intro x; cases x <;> decide : ∀ x : Exactness, x ≤ .approximate → x = .approximate) _ this)
  obtain ⟨c, x, y, rfl, E⟩ := told b l hb hb' hl
  have no := no_of_make hb
  -- The first face of the cross-section is the one that `first` takes.
  have order : ∀ {x y : Stop} {p' q' v₁ v₂ : Space}, EdgeRead s b c x y m p' q' v₁ v₂ true → c.at_ = (0, 0) ∧
      c.oval = none ∧ c.first.centre = none ∧ c.second.centre = none ∧ ∃ f' ∈ s.surfsOf, ∃ g' ∈ s.surfsOf, ∃ f g,
        f.Fit ∧ g.Fit ∧ f'.same f = some false ∧ g'.same g = some false ∧
        (∀ τ α, f'.sideAt (coords (beside p' q' v₁ v₂ τ α 0)) = 0) ∧
        (∀ τ α, g'.sideAt (coords (beside p' q' v₂ v₁ τ α 0)) = 0) ∧
        (∀ τ α β, 0 < β → (f.sideAt (coords (beside p' q' v₁ v₂ τ α β)) < 0 ↔ c.uses.1.out = true)) ∧
        (∀ τ α β, 0 < β → (g.sideAt (coords (beside p' q' v₂ v₁ τ α β)) < 0 ↔ c.uses.2.out = true)) ∧
        (first (g.facingOut c.uses.2.out) = true → first (f.facingOut c.uses.1.out) = true) := fun E => by
    obtain ⟨at0, ov, k⟩ := cornersOn_line hl List.mem_cons_self E.straight
    obtain ⟨f', mf, f, bf, tf, ef, pf, zf, wf⟩ := E.face₁
    obtain ⟨g', mg, g, bg, tg, eg, pg, zg, wg⟩ := E.face₂
    obtain ⟨k0, k1, k2⟩ := k f g bf bg
    exact ⟨at0, ov, k1 pf, k2 pg, f', mf, g', mg, f, g, tf, tg, ef, eg, zf, zg, wf, wg, k0⟩
  have S1 : inner ℝ u₁ (p - q) = 0 := by rw [← neg_sub, inner_neg_right, s1, neg_zero]
  have S2 : inner ℝ u₂ (p - q) = 0 := by rw [← neg_sub, inner_neg_right, s2, neg_zero]
  -- The kernel cannot have taken the faces the other way round.
  have not : ∀ {x y : Stop} {p' q' : Space}, (∀ u₁ u₂ τ α β, ∃ σ, beside p q u₁ u₂ τ α β = beside p' q' u₁ u₂ σ α β) →
      ¬ EdgeRead s b c x y m p' q' u₂ u₁ true := fun sw E => by
    obtain ⟨-, -, -, -, f', mf, g', mg, f, g, tf, tg, ef, eg, zf, zg, wf, wg, k⟩ := order E
    have g1 : first (g.facingOut c.uses.2.out) = true := (hf g' mg g tg eg _).1 ⟨by
      rintro _ ⟨τ, α, -, rfl⟩
      obtain ⟨σ, e⟩ := sw u₁ u₂ τ α 0
      rw [e]; exact zg _ _, by
      rintro _ ⟨τ, β, hβ, rfl⟩ nz
      obtain ⟨σ, e⟩ := sw u₁ u₂ τ 0 β
      rw [e] at nz ⊢
      exact wg _ _ _ (hβ.lt_of_ne fun h => nz (by rw [← h]; exact zg _ _))⟩
    have f1 : first (f.facingOut c.uses.1.out) = false := (hf f' mf f tf ef _).2 ⟨by
      rintro _ ⟨τ, α, -, rfl⟩
      rw [← beside_comm]
      obtain ⟨σ, e⟩ := sw u₂ u₁ τ α 0
      rw [e]; exact zf _ _, by
      rintro _ ⟨τ, β, hβ, rfl⟩ nz
      rw [← beside_comm] at nz ⊢
      obtain ⟨σ, e⟩ := sw u₂ u₁ τ 0 β
      rw [e] at nz ⊢
      exact wf _ _ _ (hβ.lt_of_ne fun h => nz (by rw [← h]; exact zf _ _))⟩
    rw [k g1] at f1
    cases f1
  have same : ∀ u₁ u₂ τ α β, ∃ σ, beside p q u₁ u₂ τ α β = beside p q u₁ u₂ σ α β := fun _ _ τ _ _ => ⟨τ, rfl⟩
  have swap : ∀ u₁ u₂ τ α β, ∃ σ, beside p q u₁ u₂ τ α β = beside q p u₁ u₂ σ α β :=
    fun _ _ τ _ _ => ⟨1 - τ, beside_swap ..⟩
  rcases E with E | E | E | E
  · obtain ⟨at0, ov, c1, c2, -⟩ := order E
    obtain ⟨r, hr', ht⟩ := ht c rfl c1 c2
    change reg t.points = _
    rw [ht]
    exact cut_of_read hs hp flat no fd fe d0 e0 ne s1 s2 li mid E at0 ov c1 c2 hC hr'
  · obtain ⟨at0, ov, c1, c2, -⟩ := order E
    obtain ⟨r, hr', ht⟩ := ht c rfl c1 c2
    change reg t.points = _
    have := cut_of_read hs hp flat no fd fe d0 e0 ne.symm S1 S2 li (mid.trans (midpoint_comm ..)) E
      at0 ov c1 c2 (by rw [chamferPrism_swap, slabOf_swap]; exact hC) hr'
    rw [ht, this, chamferPrism_swap]
  · exact (not same E).elim
  · exact (not swap E).elim

/-- `ChamferTakesFor` holds for a solid of flat faces whose boundary tells its edges right. -/
theorem chamferTakesFor_of_edgesTold {s : Solid} (hs : s.Fit) (hp : s.Proper) (flat : Flat s)
    (told : EdgesToldFor s) : ChamferTakesFor s :=
  fun _ pick first _ _ m p q u₁ u₂ fd fe d0 e0 S hpick hf hC h ha =>
    chamfer_of_edgeTold hs hp flat fd fe d0 e0 S.ne S.square₁ S.square₂ S.independent S.middle
      (told pick first m p q u₁ u₂ true S hpick) hf hC h ha

end LeanKernel.Spec
