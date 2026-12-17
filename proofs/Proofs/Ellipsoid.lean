import Proofs.Half
import Proofs.Moment
import Proofs.Height

/-!
# The surface area of an ellipsoid

In this file we prove that `Val.ellipsoid` computes the surface area of an ellipsoid from its semi-axes exactly, by
**Legendre's formula** in terms of incomplete elliptic integrals of the first and second kinds.

## Main definitions

* `LeanKernel.legendre a b c`: Legendre's formula for the area of the ellipsoid with semi-axes `a ≥ b ≥ c`.

## Main statements

* `LeanKernel.sorted_three`: `Val.ellipsoid` sorts the semi-axes by their values.
* `LeanKernel.ellipsoid_spec`: `Val.ellipsoid` is Legendre's area of the ellipsoid with the given positive semi-axes.

## Tags

ellipsoid, surface area, Legendre's formula, elliptic integral
-/

namespace LeanKernel
open Real

/-- `Val.ellipsoid` sorts well-formed semi-axes in increasing order of their values. -/
theorem sorted_three {l : List Surd} (fl : ∀ x ∈ l, x.Fit) {c b a : Surd}
    (h : l.mergeSort (fun a b => !Surd.lt b a) = [c, b, a]) :
    c ∈ l ∧ b ∈ l ∧ a ∈ l ∧ c.val ≤ b.val ∧ b.val ≤ a.val := by
  have mem : ∀ x, x ∈ [c, b, a] → x ∈ l := fun x m => by rw [← h] at m; exact List.mem_mergeSort.1 m
  -- Sort the numbers as well-formed values first, then transfer the order to the numbers themselves.
  let L : List {x : Surd // x.Fit} := l.attach.map fun x => ⟨x.1, fl x.1 x.2⟩
  have hL : L.map Subtype.val = l := by simp [L]
  let le := fun (x y : {x : Surd // x.Fit}) => !Surd.lt y.1 x.1
  have P := List.pairwise_mergeSort (le := le)
    (fun x y z h1 h2 => by
      simp only [le, Bool.not_eq_true', Bool.eq_false_iff, Ne] at *
      rw [Surd.lt_spec y.2 x.2] at h1; rw [Surd.lt_spec z.2 y.2] at h2; rw [Surd.lt_spec z.2 x.2]; linarith)
    (fun x y => by
      simp only [le, Bool.or_eq_true, Bool.not_eq_true']
      by_contra k; push Not at k
      simp only [Bool.not_eq_false] at k
      rw [Surd.lt_spec y.2 x.2] at k; rw [Surd.lt_spec x.2 y.2] at k; linarith [k.1, k.2]) L
  have M := List.map_mergeSort (r := le) (s := fun a b => !Surd.lt b a) (f := Subtype.val) (l := L) (fun _ _ _ _ => rfl)
  rw [hL, h] at M
  have P' : ([c, b, a] : List Surd).Pairwise fun x y => ∃ hx : x.Fit, ∃ hy : y.Fit, le ⟨x, hx⟩ ⟨y, hy⟩ = true := by
    rw [← M, List.pairwise_map]
    exact P.imp fun {x y} k => ⟨x.2, y.2, k⟩
  rw [List.pairwise_cons, List.pairwise_cons] at P'
  obtain ⟨hc, hb, cb⟩ := P'.1 b (by simp)
  obtain ⟨_, ha, ba⟩ := P'.2.1 a (by simp)
  simp only [le, Bool.not_eq_true'] at cb ba
  refine ⟨mem c (by simp), mem b (by simp), mem a (by simp), ?_, ?_⟩
  · exact not_lt.1 fun k => by rw [← Surd.lt_spec hb hc] at k; simp [k] at cb
  · exact not_lt.1 fun k => by rw [← Surd.lt_spec ha hb] at k; simp [k] at ba

/-- `legendre a b c` is **Legendre's formula** for the surface area of the ellipsoid with longest semi-axis `a`, middle
semi-axis `b` and shortest semi-axis `c`. It is `4πa²` for a sphere, and otherwise
`2πc² + 2πab/sin φ · (sin²φ E(φ, m) + cos²φ F(φ, m))`, with `cos φ = c/a` and `m = a²(b² − c²)/(b²(a² − c²))`. -/
noncomputable def legendre (a b c : ℝ) : ℝ :=
  if a - c = 0 then 4 * a * a * π else
  let s2 := 1 - c * c / (a * a)
  let m := (b * b - c * c) / (b * b * s2)
  2 * π * (c * c) + 2 * a * b / √s2 * π *
    (s2 * (∫ t in (0 : ℝ)..arcsin √s2, √(1 - m * sin t ^ 2)) +
      (1 - s2) * ∫ t in (0 : ℝ)..arcsin √s2, 1 / √(1 - m * sin t ^ 2))

/-- `Val.ellipsoid` is exactly Legendre's area of the ellipsoid with the given semi-axes, all of them positive. -/
theorem ellipsoid_spec {l : List Surd} (fl : ∀ x ∈ l, x.Fit) (pl : ∀ x ∈ l, 0 < x.val) {v : Val}
    (h : Val.ellipsoid l = .ok v) :
    ∃ c b a : Surd, l.Perm [c, b, a] ∧ c.val ≤ b.val ∧ b.val ≤ a.val ∧ v.Eq (legendre a.val b.val c.val) := by
  unfold Val.ellipsoid at h
  generalize hs : l.mergeSort (fun a b => !Surd.lt b a) = L at h
  rcases L with _ | ⟨c, _ | ⟨b, _ | ⟨a, _ | ⟨d, L⟩⟩⟩⟩
  all_goals try (simp [throw, throwThe, MonadExceptOf.throw] at h; done)
  dsimp only at h
  obtain ⟨mc, mb, ma, cb, ba⟩ := sorted_three fl hs
  refine ⟨c, b, a, by rw [← hs]; exact (List.mergeSort_perm _ _).symm, cb, ba, ?_⟩
  have ea : a.Eq a.val := ⟨fl a ma, rfl⟩
  have eb : b.Eq b.val := ⟨fl b mb, rfl⟩
  have ec : c.Eq c.val := ⟨fl c mc, rfl⟩
  have a0 := pl a ma; have b0 := pl b mb; have c0 := pl c mc
  unfold legendre
  by_cases z : (a - c).isZero = true
  · rw [if_pos z] at h
    rw [if_pos ((ea.sub ec).isZero.1 z)]
    cases h
    exact (((eqNat 4).mul ea).mul ea).form.mul Val.pi_spec
  · rw [if_neg z] at h
    have z' : ¬ a.val - c.val = 0 := fun k => z ((ea.sub ec).isZero.2 k)
    rw [if_neg z']
    have es2 := Swing.one_eq.sub ((ec.mul ec).div (ea.mul ea))
    obtain ⟨r, er, s0, h⟩ := root_run' es2 h
    obtain ⟨E, hE, h⟩ := bind_ok h
    obtain ⟨F, hF, h⟩ := bind_ok h
    cases h
    set s2 := 1 - c.val * c.val / (a.val * a.val) with hs2
    have ca : c.val < a.val := lt_of_le_of_ne (cb.trans ba) fun k => z' (by rw [k]; ring)
    have q : c.val * c.val / (a.val * a.val) < 1 := by
      rw [div_lt_one (by positivity)]; nlinarith
    have q0 : 0 < c.val * c.val / (a.val * a.val) := by positivity
    have s2p : 0 < s2 := by linarith
    have s21 : s2 < 1 := by linarith
    have rs : 0 < √s2 := Real.sqrt_pos.2 s2p
    have r1 : √s2 < 1 := by rw [Real.sqrt_lt' one_pos]; linarith
    have em := (eb.mul eb |>.sub (ec.mul ec)).div ((eb.mul eb).mul es2)
    have m0 : 0 ≤ (b.val * b.val - c.val * c.val) / (b.val * b.val * s2) := by
      apply div_nonneg; nlinarith; positivity
    have m1 : (b.val * b.val - c.val * c.val) / (b.val * b.val * s2) ≤ 1 := by
      rw [div_le_one (by positivity), hs2]
      have : b.val * b.val * (c.val * c.val / (a.val * a.val)) ≤ c.val * c.val := by
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        have := mul_le_mul ba ba b0.le a0.le
        nlinarith [mul_pos c0 c0]
      nlinarith
    have SE := secondKind_spec em.1 er.1 (by rw [er.2]; exact rs.le) (by rw [er.2]; exact r1.le) (by rw [em.2]; exact m1) hE
    have SF := firstKind_spec em.1 er.1 (by rw [er.2]; exact rs.le) (by rw [er.2]; exact r1) (by rw [em.2]; exact m0)
      (by rw [em.2]; exact m1) hF
    rw [er.2, em.2] at SE SF
    have tp : (2 * Val.pi).Eq (2 * π) := (show (2 : Val).Eq 2 from (eqNat 2).form).mul Val.pi_spec
    exact (tp.mul (ec.mul ec).form).add
      (((((eqNat 2).mul ea).mul eb).div er).form.mul Val.pi_spec |>.mul
        ((es2.form.mul SE).add ((Swing.one_eq.sub es2).form.mul SF)))

end LeanKernel
