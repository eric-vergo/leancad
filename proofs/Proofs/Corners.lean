import LeanKernel.Slide
import Proofs.Same

/-!
# Faces and vertices of convex polyhedra

In this file we prove that the half-spaces and vertices the kernel reads off a convex polyhedron are correct. Every
point of a solid satisfies each half-space `n · x ≤ d` that `Solid.flatSides` returns for it, and every vertex that
`Solid.cornersOf` returns satisfies all the half-spaces and lies on three of their planes whose normals are linearly
independent, so that the three planes meet in that point alone. We also prove that `Solid.span` returns an interval of
heights on which a list of linear constraints holds.

## Main definitions

* `LeanKernel.spanStep`: one step of the fold in `Solid.span`.

## Main statements

* `LeanKernel.flatSides_spec`: every point of the solid lies in each half-space `flatSides` returns.
* `LeanKernel.cramer`: the point given by Cramer's rule lies on each of three planes.
* `LeanKernel.cornersOf_spec`: every vertex `cornersOf` returns lies in all the half-spaces and on three independent
  planes.
* `LeanKernel.span_spec`: the interval `span` returns is nonempty, lies within the given bounds, and satisfies every
  constraint.

## Tags

convex polyhedron, half-space, vertex, Cramer's rule, linear constraints
-/

namespace LeanKernel
open Surd

/-- Each element of the result of an `Option`-valued `mapM` is the image of some element of the input list. -/
theorem mapM_of {α β : Type} {f : α → Option β} : ∀ {l : List α} {r : List β}, l.mapM f = some r → ∀ y ∈ r, ∃ x ∈ l, f x = some y
  | [], r, h, y, m => by
    have : r = [] := (Option.some.inj h).symm
    subst this; simp at m
  | a :: l, r, h, y, m => by
    rw [List.mapM_cons] at h
    cases e : f a with
    | none => simp [e] at h
    | some b =>
    cases e' : l.mapM f with
    | none => simp [e, e'] at h
    | some bs =>
    simp only [e, e'] at h
    have h : b :: bs = r := Option.some.inj h
    subst h
    rcases List.mem_cons.1 m with rfl | m
    · exact ⟨a, List.mem_cons_self .., e⟩
    · obtain ⟨x, mx, ex⟩ := mapM_of e' y m; exact ⟨x, List.mem_cons_of_mem _ mx, ex⟩

/-- The sign of a real number is at most zero exactly when the number is nonpositive. -/
theorem sign_le_zero {v : ℝ} : (SignType.sign v ≤ 0) ↔ v ≤ 0 := by
  rcases lt_trichotomy v 0 with l | z | g
  · simp [sign_neg l, l.le]
  · simp [z]
  · simp [sign_pos g, not_le.2 g]

/-- Each half-space `n · x ≤ d` that `flatSides` returns for a solid has well-formed `n` and `d`, and every point of the
solid satisfies it. -/
theorem flatSides_spec : ∀ {s : Solid} {l : List (P3 × Surd)}, s.Fit → Solid.flatSides s = some l →
    (∀ q ∈ l, q.1.Fit ∧ q.2.Fit) ∧ ∀ x ∈ s.body, ∀ q ∈ l, q.1.real.dot (V3.at_ x) ≤ q.2.val
  | .prim sides box, l, hs, h => by
    simp only [Solid.flatSides] at h
    have each := mapM_of h
    refine ⟨fun q m => ?_, fun x mx q m => ?_⟩ <;> obtain ⟨⟨f, out⟩, ms, e⟩ := each q m <;>
      cases f <;> simp only [Option.some.injEq, reduceCtorEq] at e <;> subst e
    · obtain ⟨hn, hd⟩ := hs _ ms
      cases out
      · exact ⟨hn, hd⟩
      · exact ⟨fit_neg3 hn, (neg_fit hd).1⟩
    · have k := mx _ ms
      simp only [plane_side, sign_le_zero] at k
      cases out
      · simpa using k
      · simp only [ite_true, Bool.false_eq_true, not_le] at k ⊢
        obtain ⟨hn, hd⟩ := hs _ ms
        rw [real_neg3, val_neg]; simp only [V3.dot] at k ⊢; linarith
  | .inter a b, l, hs, h => by
    simp only [Solid.flatSides] at h
    cases ea : a.flatSides with
    | none => simp [ea] at h
    | some la =>
    cases eb : b.flatSides with
    | none => simp [ea, eb] at h
    | some lb =>
    simp only [ea, eb] at h; have h : la ++ lb = l := Option.some.inj h; subst h
    have A := flatSides_spec hs.1 ea; have B := flatSides_spec hs.2 eb
    refine ⟨fun q m => ?_, fun x mx q m => ?_⟩
    · rcases List.mem_append.1 m with m | m
      · exact A.1 q m
      · exact B.1 q m
    · rcases List.mem_append.1 m with m | m
      · exact A.2 x mx.1 q m
      · exact B.2 x mx.2 q m
  | .note _ s, _, hs, h => flatSides_spec (s := s) hs h
  | .union _ _, _, _, h | .diff _ _, _, _, h | .refused _, _, _, h => by simp [Solid.flatSides] at h

/-- Every element kept by a fold that keeps the first occurrence of each value comes from the accumulator or from the
list. -/
theorem mem_firsts : ∀ (l acc : List P3) {x : P3}, x ∈ l.foldl (fun acc p => if acc.contains p then acc else acc ++ [p]) acc →
    x ∈ acc ∨ x ∈ l
  | [], _, _, h => .inl h
  | s :: l, acc, x, h => by
    rcases mem_firsts l _ h with m | m
    · dsimp only at m
      split_ifs at m
      · exact .inl m
      · rcases List.mem_append.1 m with m | m
        · exact .inl m
        · exact .inr (by simp at m; simp [m])
    · exact .inr (List.mem_cons_of_mem _ m)

/-- The intersection point of three planes given by Cramer's rule lies on each of them. -/
theorem cramer {u v w : V3 ℝ} {du dv dw : ℝ} (h : u.dot (v.cross w) ≠ 0) :
    let p := (((v.cross w).smul du + (w.cross u).smul dv + (u.cross v).smul dw).smul (1 / u.dot (v.cross w)))
    u.dot p = du ∧ v.dot p = dv ∧ w.dot p = dw := by
  intro p
  have m : ∀ a : V3 ℝ, a.dot p = 1 / u.dot (v.cross w) *
      a.dot ((v.cross w).smul du + (w.cross u).smul dv + (u.cross v).smul dw) := fun a => by
    simp only [p, V3.dot, V3.smul, add_x, add_y, add_z]; ring
  refine ⟨?_, ?_, ?_⟩ <;> rw [m] <;> field_simp <;> simp only [V3.dot, V3.cross, V3.smul, add_x, add_y, add_z] <;> ring

/-- Each vertex `cornersOf` returns is well-formed, lies in all the half-spaces, and lies on three of their planes whose
normals are linearly independent. -/
theorem cornersOf_spec {sides : List (P3 × Surd)} (fit : ∀ q ∈ sides, q.1.Fit ∧ q.2.Fit) {p : P3} (h : p ∈ Solid.cornersOf sides) :
    p.Fit ∧ (∀ q ∈ sides, q.1.real.dot p.real ≤ q.2.val) ∧ ∃ u ∈ sides, ∃ v ∈ sides, ∃ w ∈ sides,
      u.1.real.dot (v.1.real.cross w.1.real) ≠ 0 ∧ u.1.real.dot p.real = u.2.val ∧ v.1.real.dot p.real = v.2.val ∧
      w.1.real.dot p.real = w.2.val := by
  unfold Solid.cornersOf at h
  rcases mem_firsts _ _ h with h | h
  · simp at h
  simp only [List.mem_flatMap, List.mem_filterMap, List.mem_range] at h
  obtain ⟨i, -, j, -, k, -, e⟩ := h
  cases hu : sides[i]? with
  | none => simp [hu] at e
  | some U =>
  cases hv : sides[j]? with
  | none => simp [hu, hv] at e
  | some V =>
  cases hw : sides[k]? with
  | none => simp [hu, hv, hw] at e
  | some W =>
  obtain ⟨u, du⟩ := U; obtain ⟨v, dv⟩ := V; obtain ⟨w, dw⟩ := W
  simp only [hu, hv, hw] at e
  split_ifs at e
  all_goals simp at e
  obtain ⟨dz, ins, rfl⟩ := e
  have mu := List.mem_of_getElem? hu; have mv := List.mem_of_getElem? hv; have mw := List.mem_of_getElem? hw
  obtain ⟨fu, fdu⟩ := fit _ mu; obtain ⟨fv, fdv⟩ := fit _ mv; obtain ⟨fw, fdw⟩ := fit _ mw
  have fd := fit_dot fu (fit_cross fv fw)
  have dv' : (u.dot (v.cross w)).val = u.real.dot (v.real.cross w.real) := by rw [real_dot fu (fit_cross fv fw), real_cross fv fw]
  have d0 : u.real.dot (v.real.cross w.real) ≠ 0 := fun z => by
    rw [← dv'] at z; rw [(isZero_spec fd).2 z] at dz; cases dz
  have fs := fit_add3 (fit_add3 (fit_smul fdu (fit_cross fv fw)) (fit_smul fdv (fit_cross fw fu))) (fit_smul fdw (fit_cross fu fv))
  have fp := fit_smul (fit_inv fd) fs
  have ep : (((v.cross w).smul du + (w.cross u).smul dv + (u.cross v).smul dw).smul (1 / u.dot (v.cross w))).real =
      ((v.real.cross w.real).smul du.val + (w.real.cross u.real).smul dv.val + (u.real.cross v.real).smul dw.val).smul
        (1 / u.real.dot (v.real.cross w.real)) := by
    rw [real_smul (fit_inv fd) fs, val_inv fd, dv', real_add, real_add, real_smul fdu (fit_cross fv fw),
      real_smul fdv (fit_cross fw fu), real_smul fdw (fit_cross fu fv), real_cross fv fw, real_cross fw fu, real_cross fu fv]
  obtain ⟨cu, cv, cw⟩ := cramer (du := du.val) (dv := dv.val) (dw := dw.val) d0
  refine ⟨fp, fun ⟨a, b⟩ m => ?_, (u, du), mu, (v, dv), mv, (w, dw), mw, d0, ?_, ?_, ?_⟩
  · have k := ins a b m
    obtain ⟨fa, fb⟩ := fit _ m
    have k' := k
    rw [sign_spec (sub_fit (fit_dot fa fp) fb).1, val_sub, real_dot fa fp] at k'
    exact sub_nonpos.1 (sign_cast_nonpos_iff.1 k')
  all_goals rw [ep]; assumption

/-- One step of the fold in `Solid.span`, written as in its definition. -/
def spanStep : Surd × Surd → Surd × Surd → Option (Surd × Surd) := fun (lo, hi) (α, β) =>
  if β.isZero then (if α.sign ≤ 0 then some (lo, hi) else none)
  else let h := -α / β; if β.sign > 0 then some (lo, if Surd.lt h hi then h else hi)
    else some (if Surd.lt lo h then h else lo, hi)

/-- The fold in `span` only narrows the interval, and every constraint holds on the interval it ends with. -/
theorem span_fold {l : List (Surd × Surd)} (fit : ∀ q ∈ l, q.1.Fit ∧ q.2.Fit) : ∀ {lo hi a b : Surd}, lo.Fit → hi.Fit →
    l.foldlM spanStep (lo, hi) = some (a, b) →
    a.Fit ∧ b.Fit ∧ lo.val ≤ a.val ∧ b.val ≤ hi.val ∧ ∀ q ∈ l, ∀ t : ℝ, a.val ≤ t → t ≤ b.val → q.1.val + q.2.val * t ≤ 0 := by
  induction l with
  | nil => intro lo hi a b hlo hhi h; cases h; exact ⟨hlo, hhi, le_rfl, le_rfl, by simp⟩
  | cons q l ih =>
    intro lo hi a b hlo hhi h
    obtain ⟨α, β⟩ := q
    obtain ⟨fα, fβ⟩ := fit _ (List.mem_cons_self ..)
    rw [List.foldlM_cons] at h
    have keep : ∀ {lo' hi' : Surd}, lo'.Fit → hi'.Fit → lo.val ≤ lo'.val → hi'.val ≤ hi.val →
        (∀ t : ℝ, lo'.val ≤ t → t ≤ hi'.val → α.val + β.val * t ≤ 0) → spanStep (lo, hi) (α, β) = some (lo', hi') →
        a.Fit ∧ b.Fit ∧ lo.val ≤ a.val ∧ b.val ≤ hi.val ∧
          ∀ q ∈ (α, β) :: l, ∀ t : ℝ, a.val ≤ t → t ≤ b.val → q.1.val + q.2.val * t ≤ 0 := by
      intro lo' hi' f1 f2 l1 l2 one e
      rw [e] at h
      obtain ⟨fa, fb, la, hb, all⟩ := ih (fun q m => fit q (List.mem_cons_of_mem _ m)) f1 f2 h
      refine ⟨fa, fb, l1.trans la, hb.trans l2, fun q m t at_ bt => ?_⟩
      rcases List.mem_cons.1 m with rfl | m
      · exact one t (la.trans at_) (bt.trans hb)
      · exact all q m t at_ bt
    have ez := isZero_spec fβ
    have sβ := sign_spec fβ; have sα := sign_spec fα
    by_cases z : β.isZero = true
    · by_cases n : α.sign ≤ 0
      · refine keep hlo hhi le_rfl le_rfl (fun t _ _ => ?_) (by simp only [spanStep]; rw [if_pos z, if_pos n])
        rw [ez.1 z, zero_mul, add_zero]; rw [sα] at n; exact sign_cast_nonpos_iff.1 n
      · have e : spanStep (lo, hi) (α, β) = none := by simp only [spanStep]; rw [if_pos z, if_neg n]
        rw [e] at h; cases h
    · have β0 : β.val ≠ 0 := fun e => z (ez.2 e)
      have fh := (div_spec (neg_fit fα).1 fβ)
      rw [val_neg] at fh
      by_cases p : β.sign > 0
      · have bp : 0 < β.val := by
          rw [sβ] at p; rcases lt_trichotomy β.val 0 with l | e | g
          · rw [sign_neg l] at p; simp at p
          · exact absurd e β0
          · exact g
        have lt := lt_spec fh.1 hhi
        refine keep hlo (hi' := if Surd.lt (-α / β) hi then -α / β else hi) (by split_ifs; exacts [fh.1, hhi]) le_rfl
          (by split_ifs with c; exacts [(lt.1 c).le, le_rfl]) ?_ (by simp only [spanStep]; rw [if_neg z, if_pos p])
        intro t _ th
        have : t ≤ -α.val / β.val := by
          split_ifs at th with c
          · rwa [fh.2] at th
          · rw [← fh.2]; exact th.trans (not_lt.1 fun k => c (lt.2 k))
        have := (le_div_iff₀ bp).1 this
        linarith
      · have bn : β.val < 0 := by
          rw [sβ] at p; rcases lt_trichotomy β.val 0 with l | e | g
          · exact l
          · exact absurd e β0
          · rw [sign_pos g] at p; simp at p
        have lt := lt_spec hlo fh.1
        refine keep (lo' := if Surd.lt lo (-α / β) then -α / β else lo) (by split_ifs; exacts [fh.1, hlo]) hhi
          (by split_ifs with c; exacts [(lt.1 c).le, le_rfl]) le_rfl ?_ (by simp only [spanStep]; rw [if_neg z, if_neg p])
        intro t th _
        have : -α.val / β.val ≤ t := by
          split_ifs at th with c
          · rwa [fh.2] at th
          · rw [← fh.2]; exact (not_lt.1 fun k => c (lt.2 k)).trans th
        have := (div_le_iff_of_neg bn).1 this
        linarith

/-- The interval `[a, b]` that `span lo hi l` returns has `a < b` and lies within `[lo, hi]`, and every height `t` in it
satisfies `α + β t ≤ 0` for every pair `(α, β)` in `l`. -/
theorem span_spec {lo hi a b : Surd} {l : List (Surd × Surd)} (fit : ∀ q ∈ l, q.1.Fit ∧ q.2.Fit) (hlo : lo.Fit) (hhi : hi.Fit)
    (h : Solid.span lo hi l = some (a, b)) : a.val < b.val ∧ lo.val ≤ a.val ∧ b.val ≤ hi.val ∧
      ∀ q ∈ l, ∀ t : ℝ, a.val ≤ t → t ≤ b.val → q.1.val + q.2.val * t ≤ 0 := by
  unfold Solid.span at h
  change (do let r ← l.foldlM spanStep (lo, hi); if Surd.lt r.1 r.2 then some r else none) = some (a, b) at h
  cases e : l.foldlM spanStep (lo, hi) with
  | none => simp [e] at h
  | some r =>
  obtain ⟨a', b'⟩ := r
  rw [e] at h
  change (if Surd.lt a' b' then some (a', b') else none) = some (a, b) at h
  obtain ⟨fa, fb, la, hb, all⟩ := span_fold fit hlo hhi e
  split_ifs at h with c
  cases h
  exact ⟨(lt_spec fa fb).1 c, la, hb, all⟩

end LeanKernel
