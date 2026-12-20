import Proofs.Roots
import Proofs.Simplest

/-!
# Sums and products of roots

In this file we prove that the kernel's sums, products, negatives and reciprocals of roots of polynomials (`Alg`) are
the sums, products, negatives and reciprocals of the real numbers they denote.

The kernel finds the polynomial of a sum or product by elimination, and checks it by evaluating it again in the ring of
polynomials in `y` and `z` modulo the two polynomials (`Alg.run`). The proof rests on that check alone: the elements
of the ring, evaluated at the two roots (`Alg.val`), are multiplied by the sum or the product of the roots by each step
(`sumStep_spec`, `mulStep_spec`), so the polynomial checked is zero at that sum or product (`annihilator_spec`).
How the polynomial is found is not part of the proof.

## Main statements

* `LeanKernel.Alg.neg_spec`, `LeanKernel.Alg.add_spec`, `LeanKernel.Alg.mul_spec`, `LeanKernel.Alg.inv_spec`: the
  negative, sum, product and reciprocal of roots, where the kernel gives them, are those of the real numbers.
* `LeanKernel.Alg.addSurd_spec`, `LeanKernel.Alg.mulSurd_spec`: the same with an exact number.
* `LeanKernel.Alg.ofSurd_spec`: an exact number as a root is that number.

## Tags

algebraic number, sum, product, reciprocal, minimal polynomial, annihilating polynomial
-/

open Polynomial Sturm

namespace LeanKernel

/-! ### Statements -/

/-- The negative of a root is the negative of the real number it is. -/
def Spec.algNeg : Prop := ∀ {x : Alg} {r : ℝ}, x.Is r → x.neg.Is (-r)

/-- A sum of two roots, where the kernel gives one, is the sum of the real numbers they are. -/
def Spec.algAdd : Prop := ∀ {x y z : Alg} {r s : ℝ}, x.Is r → y.Is s → x.add y = some z → z.Is (r + s)

/-- A product of two roots, where the kernel gives one, is the product of the real numbers they are. -/
def Spec.algMul : Prop := ∀ {x y z : Alg} {r s : ℝ}, x.Is r → y.Is s → x.mul y = some z → z.Is (r * s)

/-- The reciprocal of a root, where the kernel gives one, is the reciprocal of a nonzero real number. -/
def Spec.algInv : Prop := ∀ {x z : Alg} {r : ℝ}, x.Is r → x.inv = some z → r ≠ 0 ∧ z.Is r⁻¹

/-- The sum of a root and an exact number, where the kernel gives one, is the sum of the real numbers they are. -/
def Spec.algAddSurd : Prop :=
  ∀ {x z : Alg} {r : ℝ} {c : Surd}, x.Is r → c.Fit → x.addSurd c = some z → z.Is (r + c.val)

/-- The product of a root and an exact number, where the kernel gives one, is the product of the real numbers they
are. -/
def Spec.algMulSurd : Prop :=
  ∀ {x z : Alg} {r : ℝ} {c : Surd}, x.Is r → c.Fit → x.mulSurd c = some z → z.Is (r * c.val)

end LeanKernel

namespace LeanKernel.Alg

/-! ### The ring of polynomials modulo two polynomials -/

/-- The value of an element of the ring at `y = r` and `z = s`. -/
noncomputable def val (r s : ℝ) : List Poly → ℝ
  | [] => 0
  | x :: a => x.real.eval s + r * val r s a

/-- Every entry of an element is fit. -/
def Fits (a : List Poly) : Prop := ∀ x ∈ a, x.Fit

/-- A fit polynomial before a fit element. -/
theorem Fits.cons {x : Poly} {a : List Poly} (hx : x.Fit) (ha : Fits a) : Fits (x :: a) := fun y m => by
  rcases List.mem_cons.1 m with rfl | m
  · exact hx
  · exact ha y m

theorem Fits.head {x : Poly} {a : List Poly} (h : Fits (x :: a)) : x.Fit := h x List.mem_cons_self
theorem Fits.tail {x : Poly} {a : List Poly} (h : Fits (x :: a)) : Fits a := fun y m => h y (List.mem_cons_of_mem _ m)

/-- The value of two elements joined, the second shifted up by the length of the first. -/
theorem val_append {r s : ℝ} (a b : List Poly) : val r s (a ++ b) = val r s a + r ^ a.length * val r s b := by
  induction a with
  | nil => simp [val]
  | cons x a ih => simp only [List.cons_append, val, ih, List.length_cons, pow_succ]; ring

/-- `plus` adds values. -/
theorem plus_spec {r s : ℝ} : ∀ {a b : List Poly}, Fits a → Fits b →
    Fits (plus a b) ∧ val r s (plus a b) = val r s a + val r s b
  | [], b, _, hb => ⟨by simpa [plus] using hb, by simp [plus, val]⟩
  | x :: a, [], ha, _ => ⟨by simpa [plus] using ha, by simp [plus, val]⟩
  | x :: a, y :: b, ha, hb => by
    have i := plus_spec (r := r) (s := s) ha.tail hb.tail
    have e := Poly.add_spec ha.head hb.head
    refine ⟨Fits.cons e.1 i.1, ?_⟩
    simp only [plus, val, i.2, e.2, eval_add]; ring

/-- `lower` takes `k top` times the first coefficients of `cs`, in `y`, from the value. -/
theorem lower_spec {r s : ℝ} {k : Surd} {top : Poly} (hk : k.Fit) (ht : top.Fit) :
    ∀ {a : List Poly} {cs : List Surd}, Fits a → Poly.FitRow cs → a.length ≤ cs.length →
      Fits (lower k top a cs) ∧
        val r s (lower k top a cs) = val r s a - k.val * top.real.eval s * (Poly.row (cs.take a.length)).eval r
  | [], cs, _, _, _ => ⟨by simp [lower, Fits], by simp [lower, val]⟩
  | x :: a, [], _, _, hl => absurd hl (by simp)
  | x :: a, c :: cs, ha, hc, hl => by
    have i := lower_spec (r := r) (s := s) hk ht ha.tail hc.tail (by simpa using hl)
    have m := Surd.mul_fit hk hc.head
    have sc := Poly.scale_spec m.1 ht
    have sb := Poly.sub_spec ha.head sc.1
    refine ⟨Fits.cons sb.1 i.1, ?_⟩
    simp only [lower, val, i.2, sb.2, sc.2, eval_sub, eval_mul, eval_C, List.length_cons, List.take_succ_cons,
      Poly.row_cons, eval_add, eval_X, Surd.val_mul hk.real hc.head.real]
    ring

/-- The polynomial `X`, by which `byZ` multiplies. -/
theorem x_spec : (⟨[0, 1]⟩ : Poly).Fit ∧ (⟨[0, 1]⟩ : Poly).real = X := by
  refine ⟨⟨fun a k => ?_, fun a k => ?_⟩, ?_⟩
  · simp at k; rcases k with rfl | rfl
    · exact Poly.fit_zero
    · exact Poly.fit_one
  · simp at k; rw [← k, Surd.val_one]; exact one_ne_zero
  · simp [Poly.real, Poly.val_zero, Surd.val_one]

/-- `byY` multiplies the value by `r`, a root of `p`. -/
theorem byY_spec {p : Poly} (hp : p.Fit) (p0 : p.real ≠ 0) {r s : ℝ} (hr : p.real.eval r = 0) {a : List Poly}
    (ha : Fits a) : Fits (byY p a) ∧ val r s (byY p a) = r * val r s a := by
  have hb : Fits ((⟨[]⟩ : Poly) :: a) := Fits.cons Poly.fit_nil ha
  have vb : val r s ((⟨[]⟩ : Poly) :: a) = r * val r s a := by simp [val, Poly.real]
  unfold byY
  dsimp only
  split_ifs with e
  · generalize hbd : ((⟨[]⟩ : Poly) :: a) = b at hb vb e
    have ne : b ≠ [] := by rw [← hbd]; simp
    obtain ⟨L, top, rfl⟩ : ∃ L top, b = L ++ [top] := ⟨_, _, (List.dropLast_append_getLast ne).symm⟩
    rw [List.dropLast_concat, List.getLastD_concat]
    have hL : Fits L := fun x m => hb x (List.mem_append_left _ m)
    have ht : top.Fit := hb top (by simp)
    have D := Poly.degree_spec hp p0
    have len : L.length = p.degree := by simp at e; omega
    have pc : p.c = p.c.take p.degree ++ [p.lead] := by
      have n : p.c ≠ [] := fun z => p0 (by simp [Poly.real, z])
      rw [Poly.degree, ← List.dropLast_eq_take, Poly.lead, List.getLast?_eq_some_getLast n, Option.getD_some]
      exact (List.dropLast_append_getLast n).symm
    have k := Surd.div_spec Poly.fit_one D.2.1
    have l := lower_spec (r := r) (s := s) k.1 ht hL hp.1 (by unfold Poly.degree at len; omega)
    refine ⟨l.1, ?_⟩
    have row := congrArg (Polynomial.eval r) (congrArg Poly.row pc)
    rw [Poly.row_append] at row
    change p.real.eval r = _ at row
    rw [hr, eval_add, eval_mul, eval_pow, eval_X, List.length_take, Poly.row_cons, Poly.row_nil] at row
    rw [l.2, len, ← vb, val_append, k.2, Surd.val_one, len]
    have ln : p.degree ≤ p.c.length := by unfold Poly.degree; omega
    rw [min_eq_left ln] at row
    simp only [mul_zero, add_zero, eval_C] at row
    rw [show (Poly.row (List.take p.degree p.c)).eval r = -(r ^ p.degree * p.lead.val) by linarith]
    have l0 := D.2.2.2
    simp only [val]
    field_simp
    ring
  · exact ⟨hb, vb⟩

/-- `byZ` multiplies the value by `s`, a root of `q`. -/
theorem byZ_spec {q : Poly} (hq : q.Fit) (q0 : q.real ≠ 0) {r s : ℝ} (hs : q.real.eval s = 0) :
    ∀ {a : List Poly}, Fits a → Fits (byZ q a) ∧ val r s (byZ q a) = s * val r s a
  | [], _ => ⟨by simp [byZ, Fits], by simp [byZ, val]⟩
  | x :: a, ha => by
    have i := byZ_spec hq q0 hs (r := r) ha.tail
    have m := Poly.mul_spec ha.head x_spec.1
    have d := Poly.divMod_spec m.1 hq q0
    refine ⟨Fits.cons d.2.1 (by simpa [byZ] using i.1), ?_⟩
    have e := congrArg (Polynomial.eval s) d.2.2.1
    rw [m.2, x_spec.2, eval_add, eval_mul, eval_mul, hs, mul_zero, zero_add, eval_X] at e
    have i2 : val r s (List.map (fun x => (Poly.divMod (Poly.mul x ⟨[0, 1]⟩) q).2) a) = s * val r s a := i.2
    simp only [byZ, List.map_cons, val, ← e, i2]
    ring

/-- `sumStep` multiplies the value by `r + s`. -/
theorem sumStep_spec {p q : Poly} (hp : p.Fit) (p0 : p.real ≠ 0) (hq : q.Fit) (q0 : q.real ≠ 0) {r s : ℝ}
    (hr : p.real.eval r = 0) (hs : q.real.eval s = 0) {a : List Poly} (ha : Fits a) :
    Fits (sumStep p q a) ∧ val r s (sumStep p q a) = (r + s) * val r s a := by
  have y := byY_spec hp p0 hr (s := s) ha
  have z := byZ_spec hq q0 hs (r := r) ha
  have e := plus_spec (r := r) (s := s) y.1 z.1
  exact ⟨e.1, by rw [sumStep, e.2, y.2, z.2]; ring⟩

/-- `mulStep` multiplies the value by `r s`. -/
theorem mulStep_spec {p q : Poly} (hp : p.Fit) (p0 : p.real ≠ 0) (hq : q.Fit) (q0 : q.real ≠ 0) {r s : ℝ}
    (hr : p.real.eval r = 0) (hs : q.real.eval s = 0) {a : List Poly} (ha : Fits a) :
    Fits (mulStep p q a) ∧ val r s (mulStep p q a) = (r * s) * val r s a := by
  have y := byY_spec hp p0 hr (s := s) ha
  have z := byZ_spec hq q0 hs (r := r) y.1
  exact ⟨z.1, by rw [mulStep, z.2, y.2]; ring⟩

/-- A step that multiplies by `t`, on fit elements. -/
def Times (step : List Poly → List Poly) (r s t : ℝ) : Prop :=
  ∀ a, Fits a → Fits (step a) ∧ val r s (step a) = t * val r s a

/-- `run step f` has the value of `f` at `t`, where `step` multiplies values by `t`. -/
theorem run_spec {step : List Poly → List Poly} {r s t : ℝ} (h : Times step r s t) {f : Poly} (hf : Poly.FitRow f.c) :
    Fits (run step f) ∧ val r s (run step f) = f.real.eval t := by
  unfold run Poly.real
  generalize f.c = l at hf
  induction l with
  | nil => exact ⟨by simp [Fits], by simp [val]⟩
  | cons c l ih =>
    have i := ih hf.tail
    have st := h _ i.1
    have k := Poly.const_spec hf.head
    have e := plus_spec (r := r) (s := s) (a := [Poly.const c]) (Fits.cons k.1 (by simp [Fits])) st.1
    refine ⟨e.1, ?_⟩
    rw [List.foldr_cons, e.2, st.2, i.2]
    simp [val, k.2]

/-- An element whose entries are all zero has the value zero. -/
theorem val_zeros {r s : ℝ} : ∀ {a : List Poly}, Fits a → a.all Poly.isZero = true → val r s a = 0
  | [], _, _ => rfl
  | x :: a, ha, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    rw [val, (Poly.isZero_spec ha.head).1 h.1, val_zeros ha.tail h.2]; simp

end LeanKernel.Alg

namespace LeanKernel.Alg

/-! ### The polynomial found, and its check -/

/-- A property that each step of a fold keeps holds of its result. -/
theorem foldl_inv {α β : Type*} {P : α → Prop} {F : α → β → α} :
    ∀ (l : List β) {a : α}, P a → (∀ a, ∀ b ∈ l, P a → P (F a b)) → P (l.foldl F a)
  | [], _, h, _ => h
  | b :: l, a, h, k => foldl_inv l (k a b List.mem_cons_self h) fun a' b' m => k a' b' (List.mem_cons_of_mem _ m)

/-- An entry of a fit row, or the zero past its end, is fit. -/
theorem getD_fit {l : List Surd} (h : Poly.FitRow l) (j : ℕ) : (l.getD j 0).Fit := by
  rw [List.getD_eq_getElem?_getD]
  cases e : l[j]? with
  | none => exact Poly.fit_zero
  | some a => exact h a (List.mem_of_getElem? e)

/-- The coefficients of a fit element are fit. -/
theorem entries_fit {a : List Poly} (h : Fits a) (m n : ℕ) : Poly.FitRow (entries m n a) := by
  intro c hc
  simp only [entries, List.mem_flatMap, List.mem_map] at hc
  obtain ⟨i, -, j, -, rfl⟩ := hc
  have : (a.getD i ⟨[]⟩).Fit := by
    rw [List.getD_eq_getElem?_getD]
    cases e : a[i]? with
    | none => exact Poly.fit_nil
    | some x => exact h x (List.mem_of_getElem? e)
  exact getD_fit this.1 j

/-- Elimination keeps every number fit. -/
theorem reduceBy_fit {basis : List (ℕ × List Surd × List Surd)}
    (hb : ∀ b ∈ basis, Poly.FitRow b.2.1 ∧ Poly.FitRow b.2.2) {v w : List Surd} (hv : Poly.FitRow v)
    (hw : Poly.FitRow w) : Poly.FitRow (reduceBy basis v w).1 ∧ Poly.FitRow (reduceBy basis v w).2 := by
  unfold reduceBy
  refine foldl_inv (P := fun vw : List Surd × List Surd => Poly.FitRow vw.1 ∧ Poly.FitRow vw.2) basis ⟨hv, hw⟩ ?_
  rintro ⟨v, w⟩ b m ⟨hv, hw⟩
  have k := Surd.div_spec (getD_fit hv b.1) (getD_fit (hb b m).1 b.1)
  dsimp only
  split_ifs
  · exact ⟨hv, hw⟩
  · exact ⟨(Poly.both_spec Poly.less hv (Poly.map_spec (hb b m).1 (Poly.times k.1)).1).1,
      (Poly.both_spec Poly.less hw (Poly.map_spec (hb b m).2 (Poly.times k.1)).1).1⟩

/-- What `place` puts in is the row or was there. -/
theorem mem_place {row : ℕ × List Surd × List Surd} :
    ∀ {l : List (ℕ × List Surd × List Surd)} {b}, b ∈ place row l → b = row ∨ b ∈ l
  | [], b, h => by simpa [place] using h
  | c :: l, b, h => by
    unfold place at h
    split_ifs at h
    · simpa using h
    · rcases List.mem_cons.1 h with rfl | h
      · exact .inr List.mem_cons_self
      · rcases mem_place h with rfl | h
        · exact .inl rfl
        · exact .inr (List.mem_cons_of_mem _ h)

/-- The polynomial that `search` finds has fit coefficients. -/
theorem search_go {step : List Poly → List Poly} (hs : ∀ a, Fits a → Fits (step a)) (m n : ℕ) :
    ∀ (fuel k : ℕ) {u : List Poly} {basis : List (ℕ × List Surd × List Surd)} {f : Poly}, Fits u →
      (∀ b ∈ basis, Poly.FitRow b.2.1 ∧ Poly.FitRow b.2.2) → search.go step m n fuel k u basis = some f → f.Fit
  | 0, _, _, _, _, _, _, h => by simp [search.go] at h
  | fuel + 1, k, u, basis, f, hu, hb, h => by
    rw [search.go] at h
    have hw : Poly.FitRow (List.replicate k (0 : Surd) ++ [1]) := by
      intro c hc
      rcases List.mem_append.1 hc with hc | hc
      · rw [(List.mem_replicate.1 hc).2]; exact Poly.fit_zero
      · rw [List.mem_singleton.1 hc]; exact Poly.fit_one
    have R := reduceBy_fit hb (entries_fit hu m n) hw
    split at h
    · obtain rfl := Option.some.inj h
      exact (Poly.trim_spec R.2).1
    · refine search_go hs m n fuel (k + 1) (hs u hu) (fun b mb => ?_) h
      rcases mem_place mb with rfl | mb
      · exact R
      · exact hb b mb

/-- The polynomial that the kernel finds and checks is not zero, and is zero where `step` multiplies by. -/
theorem annihilator_spec {step : List Poly → List Poly} {r s t : ℝ} (h : Times step r s t) {m n : ℕ} {f : Poly}
    (e : annihilator step m n = some f) : f.Fit ∧ f.real ≠ 0 ∧ f.real.eval t = 0 := by
  unfold annihilator at e
  cases hf : search step m n with
  | none => rw [hf] at e; exact absurd e (by simp)
  | some g =>
    rw [hf] at e
    change (if g.isZero = true then none else if (run step g).all Poly.isZero = true then some g else none) =
      some f at e
    have gf := search_go (fun a ha => (h a ha).1) m n _ 0 (by simpa [Fits] using (Poly.const_spec Poly.fit_one).1)
      (by simp) hf
    split_ifs at e with z k
    obtain rfl := Option.some.inj e
    refine ⟨gf, fun w => z ((Poly.isZero_spec gf).2 w), ?_⟩
    have R := run_spec h gf.1
    rw [← R.2, val_zeros R.1 k]

/-! ### The square-free part -/

/-- The square-free part of a polynomial has its roots, each once. -/
theorem squarefree_spec {f : Poly} (hf : f.Fit) (f0 : f.real ≠ 0) : f.squarefree.Fit ∧ f.squarefree.real ≠ 0 ∧
    Poly.Once f.squarefree.real ∧ ∀ c, f.squarefree.real.eval c = 0 ↔ f.real.eval c = 0 := by
  have d := Poly.deriv_spec hf
  obtain ⟨cf, l', el, hd, lk⟩ := Poly.chain_spec hf d.1
  obtain ⟨g, gl, g1, g2, g3⟩ := Poly.linked_last lk
  rw [← el, List.getLast?_map, Option.map_eq_some_iff] at gl
  obtain ⟨t, tl, rfl⟩ := gl
  rw [hd, d.2] at g2 g3
  have tf : t.Fit := cf t (List.mem_of_getLast? tl)
  have t0 : t.real ≠ 0 := fun z => f0 (zero_dvd_iff.1 (z ▸ g1))
  unfold Poly.squarefree
  dsimp only
  rw [tl, Option.getD_some]
  split_ifs with k
  · obtain ⟨v, hv⟩ := natDegree_eq_zero.1 (show t.real.natDegree = 0 by
      have := Poly.degree_spec tf t0; unfold Poly.degree at k; omega)
    have v0 : v ≠ 0 := fun z => t0 (by rw [← hv, z, C_0])
    have o := Poly.once_of (s := f.real * C v⁻¹) f0
      (by rw [← hv, mul_assoc, ← C_mul, inv_mul_cancel₀ v0, C_1, mul_one]) g2 g3
    refine ⟨hf, f0, fun c hc => ?_, fun _ => Iff.rfl⟩
    have := o.1 c (by simp [hc])
    simp [v0] at this; exact this
  · have m := Poly.divMod_spec hf tf t0
    have rz : (Poly.divMod f t).2.real = 0 := by
      by_contra n
      have e : (Poly.divMod f t).2.real = f.real - (Poly.divMod f t).1.real * t.real := by rw [m.2.2.1]; ring
      have dv : t.real ∣ (Poly.divMod f t).2.real := e ▸ dvd_sub g1 (dvd_mul_left _ _)
      have le := natDegree_le_of_dvd dv n
      have R := Poly.degree_spec m.2.1 n
      have := m.2.2.2
      have := Poly.degree_spec tf t0
      omega
    have e : f.real = (Poly.divMod f t).1.real * t.real := by rw [← add_zero (_ * _), ← rz]; exact m.2.2.1
    have o := Poly.once_of f0 e g2 g3
    exact ⟨m.1, fun z => f0 (by rw [e, z, zero_mul]), o.1, o.2⟩

/-! ### Picking out the root -/

/-- A rational as a root is that rational. -/
theorem ofRat_spec (q : ℚ) : (ofRat q).Is q := .inl ⟨rfl, rfl⟩

/-- The polynomial of a root is not zero, and is zero at the root. -/
theorem poly_spec {x : Alg} {r : ℝ} (h : x.Is r) : x.poly.Fit ∧ x.poly.real ≠ 0 ∧ x.poly.real.eval r = 0 := by
  unfold poly
  split_ifs with e
  · rcases h with ⟨-, rfl⟩ | ⟨lt, -⟩
    · have L := lin_spec x.lo
      exact ⟨L.1, by rw [L.2]; exact X_sub_C_ne_zero _, by rw [L.2]; simp⟩
    · exact absurd e lt.ne
  · rcases h with ⟨e', -⟩ | ⟨-, hp, p0, -, -, -, one⟩
    · exact absurd e' e
    · exact ⟨hp, p0, ((one r).2 rfl).1⟩

/-- A rational between two bounds of a root that is a root of its polynomial is that root. -/
theorem Is.eq_of_root {x : Alg} {r : ℝ} (h : x.Is r) (e : x.lo ≠ x.hi) {q : ℚ} (lo : x.lo ≤ q) (hi : q ≤ x.hi)
    (z : x.p.real.eval (q : ℝ) = 0) : (q : ℝ) = r := by
  rcases h with ⟨e', -⟩ | ⟨-, -, -, -, ha, hb, one⟩
  · exact absurd e' e
  refine (one q).1 ⟨z, lt_of_le_of_ne (by exact_mod_cast lo) fun k => ha (k ▸ z), lt_of_le_of_ne (by exact_mod_cast hi)
    fun k => hb (k ▸ z)⟩

/-- The fraction that `Alg.exactly` tries lies between the bounds. -/
theorem simplest_between (n : ℕ) {lo hi : ℚ} (h : lo ≤ hi) :
    lo ≤ (if 0 < lo then simplest n lo hi else if hi < 0 then -simplest n (-hi) (-lo) else 0) ∧
      (if 0 < lo then simplest n lo hi else if hi < 0 then -simplest n (-hi) (-lo) else 0) ≤ hi := by
  split_ifs with a b
  · exact simplest_mem n lo hi a h
  · have := simplest_mem n (-hi) (-lo) (by linarith) (by linarith)
    constructor <;> linarith
  · constructor <;> linarith

/-- The last step of `Alg.exactly` keeps the root. -/
theorem exactly_tail {y : Alg} {r : ℝ} (hy : y.Is r) :
    (let n := 2 * (y.lo.den.log2 + y.hi.den.log2) + 2
     let q := if 0 < y.lo then simplest n y.lo y.hi else if y.hi < 0 then -simplest n (-y.hi) (-y.lo) else 0
     if y.lo ≠ y.hi ∧ (y.p.eval (Surd.ofRat q)).sign = 0 then ofRat q else y).Is r := by
  have b := hy.bounds
  have m := simplest_between (2 * (y.lo.den.log2 + y.hi.den.log2) + 2)
    (show y.lo ≤ y.hi by exact_mod_cast b.1.trans b.2)
  dsimp only
  generalize (if 0 < y.lo then simplest (2 * (y.lo.den.log2 + y.hi.den.log2) + 2) y.lo y.hi
    else if y.hi < 0 then -simplest (2 * (y.lo.den.log2 + y.hi.den.log2) + 2) (-y.hi) (-y.lo) else 0) = q at m ⊢
  split_ifs with c
  · obtain ⟨c1, c2⟩ := c
    have hp : y.p.Fit := by
      rcases hy with ⟨e, -⟩ | ⟨-, hp, -⟩
      · exact absurd e c1
      · exact hp
    rw [Poly.sign_sg hp] at c2
    rw [← Is.eq_of_root hy c1 m.1 m.2 (sg_zero.1 c2)]
    exact ofRat_spec _
  · exact hy

/-- `exactly` keeps the root. -/
theorem exactly_spec {x : Alg} {r : ℝ} (h : x.Is r) : x.exactly.Is r := by
  unfold exactly
  dsimp only
  split
  · exact exactly_tail (narrow_spec h _)
  · exact exactly_tail h

/-- What `settle` gives for a square-free polynomial and an interval that holds its root `t` is `t`. -/
theorem settle_spec {g : Poly} (hg : g.Fit) (g0 : g.real ≠ 0) (once : Poly.Once g.real) {t : ℝ}
    (ht : g.real.eval t = 0) {lo hi : ℚ} (hlo : (lo : ℝ) ≤ t) (hhi : t ≤ hi) {z : Alg}
    (h : settle g ((Poly.chain g (Poly.deriv g)).map fun q => (q, q.encl)) lo hi = some z) : z.Is t := by
  classical
  unfold settle at h
  split_ifs at h with e c
  · obtain rfl := Option.some.inj h
    have : t = lo := le_antisymm (by rw [e]; exact hhi) hlo
    rw [this]; exact ofRat_spec lo
  · obtain rfl := Option.some.inj h
    apply exactly_spec
    obtain ⟨c1, c2, c3⟩ := c
    have ga : g.real.eval (lo : ℝ) ≠ 0 := fun z => c1 (by rw [Poly.sign_sg hg]; exact sg_zero.2 z)
    have gb : g.real.eval (hi : ℝ) ≠ 0 := fun z => c2 (by rw [Poly.sign_sg hg]; exact sg_zero.2 z)
    have tl : (lo : ℝ) < t := lt_of_le_of_ne hlo fun k => ga (k ▸ ht)
    have th : t < hi := lt_of_le_of_ne hhi fun k => gb (k ▸ ht)
    have lh : lo < hi := by exact_mod_cast tl.trans th
    rw [Poly.lostIn_spec (Poly.chain_spec hg (Poly.deriv_spec hg).1).1, Poly.lost_one hg g0 once lh.le ga gb] at c3
    have mem : ∀ {c}, c ∈ (g.real.roots.toFinset.filter fun c => (lo : ℝ) < c ∧ c < hi) ↔
        g.real.eval c = 0 ∧ (lo : ℝ) < c ∧ c < hi := by simp [g0]
    obtain ⟨u, hu⟩ := Finset.card_eq_one.1 (show _ = 1 by exact_mod_cast c3)
    have one : ∀ c, (g.real.eval c = 0 ∧ (lo : ℝ) < c ∧ c < hi) ↔ c = u := fun c => by rw [← mem, hu]; simp
    obtain rfl : t = u := (one t).1 ⟨ht, tl, th⟩
    exact .inr ⟨lh, hg, g0, once, ga, gb, one⟩

/-- What `pick` gives is the root that each interval holds, however often the operands are halved. -/
theorem pick_spec {image : Alg → Alg → Option (ℚ × ℚ)} {g : Poly} {ch : List (Poly × List Iv)} {r s t : ℝ}
    (hs : ∀ {x y : Alg} {lo hi : ℚ} {z : Alg}, x.Is r → y.Is s → image x y = some (lo, hi) →
      settle g ch lo hi = some z → z.Is t) :
    ∀ (fuel : ℕ) {x y z : Alg}, x.Is r → y.Is s → pick image g ch fuel x y = some z → z.Is t
  | 0, _, _, _, _, _, h => by simp [pick] at h
  | fuel + 1, x, y, z, hx, hy, h => by
    rw [pick] at h
    split at h
    · rename_i z' e
      obtain rfl := Option.some.inj h
      obtain ⟨⟨lo, hi⟩, e1, e2⟩ := Option.bind_eq_some_iff.1 e
      exact hs hx hy e1 e2
    · exact pick_spec hs fuel (halve_spec hx) (halve_spec hy) h

/-- What `finish` gives for a polynomial with the root `t` is `t`, when every interval it takes holds `t`. -/
theorem finish_spec {f : Poly} (hf : f.Fit) (f0 : f.real ≠ 0) {image : Alg → Alg → Option (ℚ × ℚ)} {w : ℚ}
    {r s t : ℝ} (ht : f.real.eval t = 0)
    (hi : ∀ {x y : Alg} {lo hi : ℚ}, x.Is r → y.Is s → image x y = some (lo, hi) → (lo : ℝ) ≤ t ∧ t ≤ hi)
    {x y z : Alg} (hx : x.Is r) (hy : y.Is s) (h : finish f image w x y = some z) : z.Is t := by
  obtain ⟨gf, g0, go, gr⟩ := squarefree_spec hf f0
  exact pick_spec (fun hx hy e k => settle_spec gf g0 go ((gr t).2 ht) (hi hx hy e).1 (hi hx hy e).2 k) _ hx hy h

end LeanKernel.Alg

namespace LeanKernel.Alg

/-! ### Negatives, reciprocals and exact numbers -/

/-- `Poly.flip` gives the coefficients of `p(-t)`. -/
theorem flip_spec : ∀ {l : List Surd}, Poly.FitRow l → Poly.FitRow (Poly.flip l) ∧
    Poly.row (Poly.flip l) = (Poly.row l).comp (-X)
  | [], _ => ⟨fun a m => by simp [Poly.flip] at m, by simp [Poly.flip]⟩
  | a :: l, h => by
    have i := flip_spec h.tail
    have m := Poly.map_spec (g := fun x => -x) (k := -1) i.1 fun hx =>
      ⟨(Surd.neg_fit hx).1, by rw [Surd.val_neg]; ring⟩
    refine ⟨fun x k => ?_, ?_⟩
    · rcases List.mem_cons.1 k with rfl | k
      · exact h.head
      · exact m.1 x k
    · simp only [Poly.flip, Poly.row_cons, m.2, i.2, add_comp, C_comp, mul_comp, X_comp]
      simp

/-- A nonzero polynomial stays nonzero at `-X`. -/
theorem neg_comp_ne_zero {p : ℝ[X]} (h : p ≠ 0) : p.comp (-X) ≠ 0 := by
  intro z
  rcases comp_eq_zero_iff.1 z with z | ⟨-, k⟩
  · exact h z
  · have := congrArg (fun q : ℝ[X] => q.coeff 1) k
    simp at this

/-- The negative of a root is the negative of the real number. -/
theorem neg_spec {x : Alg} {r : ℝ} (hx : x.Is r) : x.neg.Is (-r) := by
  unfold neg
  split_ifs with e
  · rcases hx with ⟨-, rfl⟩ | ⟨lt, -⟩
    · rw [show -(x.lo : ℝ) = ((-x.lo : ℚ) : ℝ) by push_cast; ring]; exact ofRat_spec _
    · exact absurd e lt.ne
  rcases hx with ⟨e', -⟩ | ⟨lt, hp, p0, once, ha, hb, one⟩
  · exact absurd e' e
  have F := flip_spec hp.1
  have T := Poly.trim_spec F.1
  have R : (Poly.trim (Poly.flip x.p.c)).real = x.p.real.comp (-X) := T.2.1.trans F.2
  refine .inr ⟨by simpa using lt, T.1, R ▸ neg_comp_ne_zero p0, fun c hc => ?_, ?_, ?_, fun c => ?_⟩
  · rw [R, eval_comp] at hc
    simp only [eval_neg, eval_X] at hc
    rw [R, derivative_comp]
    simpa using once (-c) hc
  · rw [R, eval_comp]; simpa using hb
  · rw [R, eval_comp]; simpa using ha
  · rw [R, eval_comp]
    simp only [eval_neg, eval_X, Rat.cast_neg]
    rw [show c = -r ↔ -c = r by constructor <;> intro h <;> linarith, ← one (-c)]
    constructor <;> rintro ⟨z, u, v⟩ <;> exact ⟨z, by linarith, by linarith⟩

/-- The coefficients reversed, at `1/r` and times `rᵐ`, give `r p(r)`, for `m` the number of coefficients. -/
theorem reverse_eval {r : ℝ} (hr : r ≠ 0) :
    ∀ l : List Surd, (Poly.row l.reverse).eval r⁻¹ * r ^ l.length = r * (Poly.row l).eval r
  | [] => by simp
  | a :: l => by
    have i := reverse_eval hr l
    rw [List.reverse_cons, Poly.row_append, List.length_cons, pow_succ, List.length_reverse]
    simp only [eval_add, eval_mul, eval_pow, eval_X, Poly.row_cons, Poly.row_nil, eval_C, mul_zero, add_zero]
    have : (Poly.row l.reverse).eval r⁻¹ * r ^ l.length = r * (Poly.row l).eval r := i
    calc ((Poly.row l.reverse).eval r⁻¹ + r⁻¹ ^ l.length * a.val) * (r ^ l.length * r)
        = (Poly.row l.reverse).eval r⁻¹ * r ^ l.length * r + (r⁻¹ * r) ^ l.length * a.val * r := by ring
      _ = r * (a.val + r * (Poly.row l).eval r) := by rw [this, inv_mul_cancel₀ hr, one_pow]; ring

/-- The reciprocal of a root, where the kernel gives one, is the reciprocal of a real number that is not zero. -/
theorem inv_spec {x z : Alg} {r : ℝ} (hx : x.Is r) (h : x.inv = some z) : r ≠ 0 ∧ z.Is r⁻¹ := by
  unfold inv at h
  split_ifs at h with e e0 c
  · rcases hx with ⟨-, rfl⟩ | ⟨lt, -⟩
    · obtain rfl := Option.some.inj h
      refine ⟨by exact_mod_cast e0, ?_⟩
      rw [show ((x.lo : ℝ))⁻¹ = ((x.lo⁻¹ : ℚ) : ℝ) by push_cast; ring]; exact ofRat_spec _
    · exact absurd e lt.ne
  rcases hx with ⟨e', -⟩ | ⟨lt, hp, p0, once, ha, hb, one⟩
  · exact absurd e' e
  have hx : x.Is r := .inr ⟨lt, hp, p0, once, ha, hb, one⟩
  obtain ⟨pr, lr, rh⟩ := (one r).2 rfl
  have r0 : r ≠ 0 := by
    rintro rfl
    have ev := Poly.eval_spec hp Poly.fit_zero
    rw [Poly.val_zero] at ev
    exact c ⟨by exact_mod_cast lr, by exact_mod_cast rh, by rw [Surd.sign_eq_zero ev.1, ev.2, pr]⟩
  refine ⟨r0, ?_⟩
  dsimp only at h
  split_ifs at h with f0
  have F : Poly.FitRow x.p.c.reverse := fun a m => hp.1 a (List.mem_reverse.1 m)
  have T := Poly.trim_spec F
  have f0' : (Poly.trim x.p.c.reverse).real ≠ 0 := fun k => f0 ((Poly.isZero_spec T.1).2 k)
  have root : (Poly.trim x.p.c.reverse).real.eval r⁻¹ = 0 := by
    have := reverse_eval r0 x.p.c
    rw [show (Poly.row x.p.c).eval r = 0 from pr, mul_zero] at this
    rw [T.2.1]
    exact (mul_eq_zero.1 this).resolve_right (pow_ne_zero _ r0)
  refine finish_spec T.1 f0' root (s := r) (fun {x' y' lo hi} hx' _ k => ?_) hx hx h
  split_ifs at k with d
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj k)
  obtain ⟨b1, b2⟩ := hx'.bounds
  push_cast
  rcases d with d | d
  · have d' : (0 : ℝ) < x'.lo := by exact_mod_cast d
    exact ⟨inv_anti₀ (d'.trans_le b1) b2, inv_anti₀ d' b1⟩
  · have d' : (x'.hi : ℝ) < 0 := by exact_mod_cast d
    exact ⟨(inv_le_inv_of_neg d' (b2.trans_lt d')).2 b2,
      (inv_le_inv_of_neg (b2.trans_lt d') (b1.trans_lt (b2.trans_lt d'))).2 b1⟩

/-- An exact number as a root is that number. -/
theorem ofSurd_spec {c : Surd} (hc : c.Fit) : (ofSurd c).Is c.val := by
  have H := Iv.ofSurd_spec 0 hc.real
  have L : (⟨[-c, 1]⟩ : Poly).Fit ∧ (⟨[-c, 1]⟩ : Poly).real = X - C c.val := by
    refine ⟨⟨fun a k => ?_, fun a k => ?_⟩, ?_⟩
    · simp at k; rcases k with rfl | rfl
      · exact (Surd.neg_fit hc).1
      · exact Poly.fit_one
    · simp at k; rw [← k, Surd.val_one]; exact one_ne_zero
    · simp [Poly.real, Surd.val_neg, Surd.val_one]; ring
  have ev : ∀ q : ℚ, ((⟨[-c, 1]⟩ : Poly).eval (Surd.ofRat q)).sign = 0 ↔ (q : ℝ) = c.val := fun q => by
    rw [Poly.sign_sg L.1, sg_zero, L.2]; simp [sub_eq_zero]
  unfold ofSurd
  dsimp only
  split_ifs with a b
  · rcases a with a | a
    · rw [show c.val = (Iv.ofSurd c 0).lo from le_antisymm (a ▸ H.2) H.1]; exact ofRat_spec _
    · rw [← (ev _).1 a]; exact ofRat_spec _
  · rw [← (ev _).1 b]; exact ofRat_spec _
  · obtain ⟨a1, a2⟩ := not_or.1 a
    have lo : ((Iv.ofSurd c 0).lo : ℝ) < c.val := lt_of_le_of_ne H.1 fun k => a2 ((ev _).2 k)
    have hi : c.val < (Iv.ofSurd c 0).hi := lt_of_le_of_ne H.2 fun k => b ((ev _).2 k.symm)
    refine .inr ⟨by exact_mod_cast lo.trans hi, L.1, by rw [L.2]; exact X_sub_C_ne_zero _, fun d _ => ?_, ?_, ?_,
      fun d => ?_⟩
    · rw [L.2]; simp
    · rw [L.2]; simp [sub_eq_zero]; exact lo.ne
    · rw [L.2]; simp [sub_eq_zero]; exact hi.ne'
    · rw [L.2]; simp only [eval_sub, eval_X, eval_C, sub_eq_zero]
      constructor
      · exact And.left
      · rintro rfl; exact ⟨rfl, lo, hi⟩

/-! ### Sums and products -/

/-- The sum of two roots, where the kernel gives one, is the sum of the real numbers. -/
theorem add_spec {x y z : Alg} {r s : ℝ} (hx : x.Is r) (hy : y.Is s) (h : x.add y = some z) : z.Is (r + s) := by
  unfold add at h
  split_ifs at h with e
  · obtain rfl := Option.some.inj h
    rcases hx with ⟨-, rfl⟩ | ⟨lt, -⟩
    · rcases hy with ⟨-, rfl⟩ | ⟨lt', -⟩
      · rw [show (x.lo : ℝ) + y.lo = ((x.lo + y.lo : ℚ) : ℝ) by push_cast; ring]; exact ofRat_spec _
      · exact absurd e.2 lt'.ne
    · exact absurd e.1 lt.ne
  obtain ⟨f, hf, k⟩ := Option.bind_eq_some_iff.1 h
  have P := poly_spec hx
  have Q := poly_spec hy
  have A := annihilator_spec (fun a ha => sumStep_spec P.1 P.2.1 Q.1 Q.2.1 P.2.2 Q.2.2 (s := s) ha) hf
  refine finish_spec A.1 A.2.1 A.2.2 (fun {x' y' lo hi} hx' hy' k => ?_) hx hy k
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj k)
  have a := hx'.bounds
  have b := hy'.bounds
  push_cast
  constructor <;> linarith

/-- A product with `x` lies between the products with the bounds of `x`. -/
theorem between_mul {a b x k : ℝ} (h1 : a ≤ x) (h2 : x ≤ b) :
    min (a * k) (b * k) ≤ x * k ∧ x * k ≤ max (a * k) (b * k) := by
  rcases le_total 0 k with h | h
  · exact ⟨min_le_left _ _ |>.trans (by nlinarith), (by nlinarith : x * k ≤ b * k).trans (le_max_right _ _)⟩
  · exact ⟨min_le_right _ _ |>.trans (by nlinarith), (by nlinarith : x * k ≤ a * k).trans (le_max_left _ _)⟩

/-- `between_mul`, with the factor on the left. -/
theorem between_mul' {a b x k : ℝ} (h1 : a ≤ x) (h2 : x ≤ b) :
    min (k * a) (k * b) ≤ k * x ∧ k * x ≤ max (k * a) (k * b) := by
  simpa only [mul_comm k] using between_mul (k := k) h1 h2

/-- The product of two roots lies between the least and the greatest of the products of their bounds. -/
theorem corners_spec {x y : Alg} {r s : ℝ} (hx : x.Is r) (hy : y.Is s) :
    ((corners x y).1 : ℝ) ≤ r * s ∧ r * s ≤ (corners x y).2 := by
  obtain ⟨a1, a2⟩ := hx.bounds
  obtain ⟨b1, b2⟩ := hy.bounds
  have u := between_mul (k := s) a1 a2
  have v := between_mul' (k := (x.lo : ℝ)) b1 b2
  have w := between_mul' (k := (x.hi : ℝ)) b1 b2
  unfold corners
  push_cast
  exact ⟨(min_le_min v.1 w.1).trans u.1, u.2.trans (max_le_max v.2 w.2)⟩

/-- The product of two roots, where the kernel gives one, is the product of the real numbers. -/
theorem mul_spec {x y z : Alg} {r s : ℝ} (hx : x.Is r) (hy : y.Is s) (h : x.mul y = some z) : z.Is (r * s) := by
  unfold mul at h
  split_ifs at h with e e0
  · obtain rfl := Option.some.inj h
    rcases hx with ⟨-, rfl⟩ | ⟨lt, -⟩
    · rcases hy with ⟨-, rfl⟩ | ⟨lt', -⟩
      · rw [show (x.lo : ℝ) * y.lo = ((x.lo * y.lo : ℚ) : ℝ) by push_cast; ring]; exact ofRat_spec _
      · exact absurd e.2 lt'.ne
    · exact absurd e.1 lt.ne
  · obtain rfl := Option.some.inj h
    have : r * s = ((0 : ℚ) : ℝ) := by
      rcases e0 with ⟨k, k0⟩ | ⟨k, k0⟩
      · rcases hx with ⟨-, rfl⟩ | ⟨lt, -⟩
        · simp [k0]
        · exact absurd k lt.ne
      · rcases hy with ⟨-, rfl⟩ | ⟨lt, -⟩
        · simp [k0]
        · exact absurd k lt.ne
    rw [this]; exact ofRat_spec _
  obtain ⟨f, hf, k⟩ := Option.bind_eq_some_iff.1 h
  have P := poly_spec hx
  have Q := poly_spec hy
  have A := annihilator_spec (fun a ha => mulStep_spec P.1 P.2.1 Q.1 Q.2.1 P.2.2 Q.2.2 (s := s) ha) hf
  refine finish_spec A.1 A.2.1 A.2.2 (fun {x' y' lo hi} hx' hy' k => ?_) hx hy k
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj k)
  exact corners_spec hx' hy'

/-- The sum of a root and an exact number, where the kernel gives one, is the sum of the real numbers. -/
theorem addSurd_spec {x z : Alg} {r : ℝ} {c : Surd} (hx : x.Is r) (hc : c.Fit) (h : x.addSurd c = some z) :
    z.Is (r + c.val) :=
  add_spec hx (ofSurd_spec hc) h

/-- The product of a root and an exact number, where the kernel gives one, is the product of the real numbers. -/
theorem mulSurd_spec {x z : Alg} {r : ℝ} {c : Surd} (hx : x.Is r) (hc : c.Fit) (h : x.mulSurd c = some z) :
    z.Is (r * c.val) :=
  mul_spec hx (ofSurd_spec hc) h

end LeanKernel.Alg

namespace LeanKernel.Alg

/-! ### The statements are not vacuous -/

/-- `√a`, for `1 < a < 4`, as the root of `x² - a` between 1 and 2. -/
def sqrtOf (a : ℚ) : Alg := ⟨Poly.trim [Surd.ofRat (-a), 0, 1], 1, 2⟩

/-- `sqrtOf a` is `√a`. -/
theorem sqrtOf_spec {a : ℚ} (h1 : 1 < a) (h4 : a < 4) : (sqrtOf a).Is √(a : ℝ) := by
  have F : Poly.FitRow [Surd.ofRat (-a), 0, 1] := by
    intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · exact Surd.fit_ofRat _
    · exact Poly.fit_zero
    · exact Poly.fit_one
  have T := Poly.trim_spec F
  have R : (sqrtOf a).p.real = X ^ 2 - C (a : ℝ) := by
    rw [sqrtOf, T.2.1]
    simp [Surd.val_ofRat, Poly.val_zero, Surd.val_one]; ring
  have a0 : (0 : ℝ) < a := by exact_mod_cast (zero_lt_one.trans h1)
  have ra : (1 : ℝ) < a := by exact_mod_cast h1
  have rb : (a : ℝ) < 4 := by exact_mod_cast h4
  refine .inr ⟨by norm_num [sqrtOf], T.1, ?_, fun c hc => ?_, ?_, ?_, fun c => ?_⟩
  · intro z
    have := congrArg (Polynomial.eval 0) z
    rw [R] at this; simp at this; linarith
  · rw [R] at hc ⊢
    simp at hc ⊢
    rintro rfl; simp at hc; linarith
  · rw [R]; simp [sqrtOf]; linarith
  · rw [R]; simp [sqrtOf]; norm_num; linarith
  · rw [R]
    simp only [sqrtOf, eval_sub, eval_pow, eval_X, eval_C, Rat.cast_one, Rat.cast_ofNat]
    constructor
    · rintro ⟨z, u, v⟩
      rw [← Real.sqrt_sq (by linarith : (0 : ℝ) ≤ c), show c ^ 2 = a by linarith]
    · rintro rfl
      refine ⟨by rw [Real.sq_sqrt a0.le]; ring, ?_, ?_⟩
      · rw [Real.lt_sqrt zero_le_one]; linarith
      · rw [Real.sqrt_lt' two_pos]; linarith

/-- The statements are not vacuous: for `√2` and `√3`, each the root of its polynomial between 1 and 2, the kernel
gives a sum, a product and a reciprocal, which `add_spec`, `mul_spec` and `inv_spec` then describe. -/
theorem sqrtOf_two_three : (sqrtOf 2).Is √2 ∧ (sqrtOf 3).Is √3 ∧ ((sqrtOf 2).add (sqrtOf 3)).isSome ∧
    ((sqrtOf 2).mul (sqrtOf 3)).isSome ∧ (sqrtOf 2).inv.isSome := by
  refine ⟨by exact_mod_cast sqrtOf_spec (by norm_num) (by norm_num),
    by exact_mod_cast sqrtOf_spec (by norm_num) (by norm_num), by decide +kernel, by decide +kernel, by decide +kernel⟩

end LeanKernel.Alg

namespace LeanKernel

/-- `Spec.algNeg` holds. -/
theorem Spec.algNeg_holds : Spec.algNeg := Alg.neg_spec
/-- `Spec.algAdd` holds. -/
theorem Spec.algAdd_holds : Spec.algAdd := Alg.add_spec
/-- `Spec.algMul` holds. -/
theorem Spec.algMul_holds : Spec.algMul := Alg.mul_spec
/-- `Spec.algInv` holds. -/
theorem Spec.algInv_holds : Spec.algInv := Alg.inv_spec
/-- `Spec.algAddSurd` holds. -/
theorem Spec.algAddSurd_holds : Spec.algAddSurd := Alg.addSurd_spec
/-- `Spec.algMulSurd` holds. -/
theorem Spec.algMulSurd_holds : Spec.algMulSurd := Alg.mulSurd_spec

end LeanKernel
