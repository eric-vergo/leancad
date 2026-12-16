/-
**What `hull` makes holds its points, and all between them.** Each of its planes is one through three of the points
that has every point on its one side, and that side is kept: so each point is in the solid, and the solid, met of
half-spaces, is convex. What a convex solid passes through as it slides is then within `slidHull` of its corners.

(That it is no larger, that no point outside the points' convex hull is in it, is not proved here.)
-/
import LeanKernel.Ops
import Proofs.Placed
import Proofs.Bounds
import Mathlib.Analysis.Convex.Hull

namespace LeanKernel
open Surd

/-- A point of space, from its three numbers. -/
def toR3 (v : V3 ℝ) : R3 := ![v.x, v.y, v.z]

theorem at_toR3 (v : V3 ℝ) : V3.at_ (toR3 v) = v := by cases v; rfl

section
variable {a b : P3}
theorem fit_sub3 (h : a.Fit) (k : b.Fit) : (a - b).Fit :=
  ⟨(sub_fit h.1 k.1).1, (sub_fit h.2.1 k.2.1).1, (sub_fit h.2.2 k.2.2).1⟩
theorem real_sub3 (a b : P3) : (a - b).real = a.real - b.real := by apply V3.ext' <;> exact val_sub _ _
theorem fit_neg3 (h : a.Fit) : (-a).Fit := ⟨(neg_fit h.1).1, (neg_fit h.2.1).1, (neg_fit h.2.2).1⟩
theorem real_neg3 (a : P3) : (-a).real = ⟨-a.real.x, -a.real.y, -a.real.z⟩ := by
  apply V3.ext' <;> exact val_neg _
end

/-- A plane with every one of the points on its side, or on it. -/
def Below (pts : List P3) (n : P3) (d : Surd) : Prop :=
  n.Fit ∧ d.Fit ∧ ∀ x ∈ pts, n.real.dot x.real - d.val ≤ 0

theorem sign_nonpos {v : ℝ} (h : ((SignType.sign v : SignType) : ℤ) ≤ 0) : v ≤ 0 := by
  rcases lt_trichotomy v 0 with l | e | g
  · exact l.le
  · exact e.le
  · rw [sign_pos g] at h; simp at h

theorem sign_nonneg' {v : ℝ} (h : 0 ≤ ((SignType.sign v : SignType) : ℤ)) : 0 ≤ v := by
  rcases lt_trichotomy v 0 with l | e | g
  · rw [sign_neg l] at h; simp at h
  · exact e.ge
  · exact g.le

theorem mem_pairs {α : Type} {p q : α} : ∀ {l : List α}, (p, q) ∈ Brep.pairs l → p ∈ l ∧ q ∈ l
  | [], h => by simp [Brep.pairs] at h
  | x :: rest, h => by
    simp only [Brep.pairs, List.mem_append, List.mem_map, Prod.mk.injEq] at h
    rcases h with ⟨y, m, rfl, rfl⟩ | h
    · exact ⟨List.mem_cons_self .., List.mem_cons_of_mem _ m⟩
    · have := mem_pairs h; exact ⟨List.mem_cons_of_mem _ this.1, List.mem_cons_of_mem _ this.2⟩

/-- What a fold that keeps some of a list keeps is of the list. -/
theorem mem_keep {α : Type} (keep : List α → α → Bool) :
    ∀ (l acc : List α) {x : α}, x ∈ l.foldl (fun acc s => if keep acc s then acc else s :: acc) acc → x ∈ acc ∨ x ∈ l
  | [], _, _, h => .inl h
  | s :: l, acc, x, h => by
    rcases mem_keep keep l _ h with m | m
    · dsimp only at m
      split_ifs at m
      · exact .inl m
      · rcases List.mem_cons.1 m with rfl | m
        · exact .inr (List.mem_cons_self ..)
        · exact .inl m
    · exact .inr (List.mem_cons_of_mem _ m)

/-- Every point is kept, as it is written. -/
theorem keep_all : ∀ (l acc : List P3) {x : P3}, x ∈ acc ∨ x ∈ l →
    x ∈ l.foldl (fun acc p => if acc.any (fun q => decide (q = p)) then acc else p :: acc) acc
  | [], _, _, h => by simpa using h
  | s :: l, acc, x, h => by
    apply keep_all l
    simp only [List.mem_cons] at h
    dsimp only
    split_ifs with e
    · rcases h with m | rfl | m
      · exact .inl m
      · obtain ⟨q, mq, eq⟩ := List.any_eq_true.1 e
        exact .inl (by simpa using (of_decide_eq_true eq) ▸ mq)
      · exact .inr m
    · rcases h with m | rfl | m
      · exact .inl (List.mem_cons_of_mem _ m)
      · exact .inl (List.mem_cons_self ..)
      · exact .inr m

/-- A plane through three of the points, kept with the side the points are on. -/
theorem plane_of {pts : List P3} (fit : ∀ x ∈ pts, x.Fit) {p q r : P3} (hp : p ∈ pts) (hq : q ∈ pts) (hr : r ∈ pts)
    {s : Surf} (h : (let n := (q - p).cross (r - p)
      if n.isZero then none else
        let d := n.dot p
        let s := pts.map fun x => (n.dot x - d).sign
        if s.all (· ≤ 0) then some (Surf.plane n d) else if s.all (· ≥ 0) then some (.plane (-n) (-d)) else none) = some s) :
    ∃ n d, s = .plane n d ∧ Below pts n d := by
  have nf : ((q - p).cross (r - p)).Fit := fit_cross (fit_sub3 (fit q hq) (fit p hp)) (fit_sub3 (fit r hr) (fit p hp))
  have df := fit_dot nf (fit p hp)
  have v : ∀ x ∈ pts, ((((q - p).cross (r - p)).dot x - ((q - p).cross (r - p)).dot p).sign : ℤ) =
      ((SignType.sign (((q - p).cross (r - p)).real.dot x.real - (((q - p).cross (r - p)).dot p).val) : SignType) : ℤ) := by
    intro x mx
    rw [sign_spec (sub_fit (fit_dot nf (fit x mx)) df).1, val_sub, real_dot nf (fit x mx)]
  simp only at h
  split_ifs at h with z below above
  · simp only [Option.some.injEq] at h; subst h
    refine ⟨_, _, rfl, nf, df, fun x mx => sign_nonpos ?_⟩
    rw [← v x mx]
    exact of_decide_eq_true (List.all_eq_true.1 below _ (List.mem_map_of_mem mx))
  · simp only [Option.some.injEq] at h; subst h
    refine ⟨_, _, rfl, fit_neg3 nf, (neg_fit df).1, fun x mx => ?_⟩
    have := sign_nonneg' (by rw [← v x mx]; exact of_decide_eq_true (List.all_eq_true.1 above _ (List.mem_map_of_mem mx)))
    rw [real_neg3, val_neg]; simp only [V3.dot] at this ⊢; linarith

/-- What `hull` makes is the points' side of planes, each with all the points on that side. -/
theorem hull_eq {points : List P3} (fit : ∀ x ∈ points, x.Fit) :
    ∃ (L : List Surf) (box : Option Box), Solid.hull points = .prim (L.map (·, false)) box ∧
      ∀ pl ∈ L, ∃ n d, pl = Surf.plane n d ∧ Below points n d := by
  refine ⟨_, _, rfl, ?_⟩
  intro pl mpl
  have sub : ∀ x ∈ points.foldl (fun acc p => if acc.any (fun q => decide (q = p)) then acc else p :: acc) [], x ∈ points :=
    fun x m => (mem_keep (fun acc p => acc.any fun q => decide (q = p)) points [] m).resolve_left (by simp)
  have fit' := fun x m => fit x (sub x m)
  rcases mem_keep _ _ _ mpl with h | h
  · simp at h
  obtain ⟨⟨p, q⟩, mpq, h⟩ := List.mem_flatMap.1 h
  obtain ⟨r, mr, e⟩ := List.mem_filterMap.1 h
  obtain ⟨n, d, rfl, nf, df, below⟩ := plane_of fit' (mem_pairs mpq).1 (mem_pairs mpq).2 mr e
  exact ⟨n, d, rfl, nf, df, fun x mx => below x (keep_all points [] (.inr mx))⟩

theorem plane_side {n : P3} {d : Surd} (v : V3 ℝ) : (Surf.plane n d).sideAt v = SignType.sign (n.real.dot v - d.val) := rfl

/-- **Every point of the convex hull of the points is in what `hull` makes.** -/
theorem hull_holds {points : List P3} (fit : ∀ x ∈ points, x.Fit) :
    convexHull ℝ {y | ∃ x ∈ points, y = toR3 x.real} ⊆ (Solid.hull points).body := by
  obtain ⟨L, box, e, hL⟩ := hull_eq fit
  rw [e]
  apply convexHull_min
  · rintro y ⟨x, mx, rfl⟩
    simp only [Solid.body, Set.mem_setOf_eq, List.mem_map]
    rintro _ ⟨pl, mpl, rfl⟩
    obtain ⟨n, d, rfl, -, -, below⟩ := hL pl mpl
    simp only [Bool.false_eq_true, ite_false, at_toR3, plane_side]
    exact sign_nonpos_iff.2 (below x mx)
  · intro a ha b hb s t hs ht hst
    simp only [Solid.body, Set.mem_setOf_eq, List.mem_map] at ha hb ⊢
    rintro _ ⟨pl, mpl, rfl⟩
    obtain ⟨n, d, rfl, -, -, -⟩ := hL pl mpl
    have A := ha _ ⟨_, mpl, rfl⟩; have B := hb _ ⟨_, mpl, rfl⟩
    simp only [Bool.false_eq_true, ite_false, plane_side, sign_nonpos_iff] at A B ⊢
    simp only [V3.at_, V3.dot, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at A B ⊢
    have e : d.val = s * d.val + t * d.val := by rw [← add_mul, hst, one_mul]
    nlinarith [mul_nonneg hs (neg_nonneg.2 A), mul_nonneg ht (neg_nonneg.2 B)]

/-- **What a convex solid with these corners passes through as it slides by `d` is in what `slidHull` makes.** -/
theorem slidHull_holds {points : List P3} {d : P3} (fit : ∀ x ∈ points, x.Fit) (hd : d.Fit) {x : P3} (mx : x ∈ points)
    {u : ℝ} (u0 : 0 ≤ u) (u1 : u ≤ 1) : toR3 (x.real + d.real.smul u) ∈ (Solid.slidHull points d).body := by
  have f : ∀ y ∈ points ++ points.map (· + d), y.Fit := by
    intro y my
    rcases List.mem_append.1 my with m | m
    · exact fit y m
    · obtain ⟨z, mz, rfl⟩ := List.mem_map.1 m; exact fit_add3 (fit z mz) hd
  apply hull_holds f
  have a : toR3 x.real ∈ {y | ∃ x ∈ points ++ points.map (· + d), y = toR3 x.real} := ⟨x, List.mem_append_left _ mx, rfl⟩
  have b : toR3 (x + d).real ∈ {y | ∃ x ∈ points ++ points.map (· + d), y = toR3 x.real} :=
    ⟨x + d, List.mem_append_right _ (List.mem_map_of_mem mx), rfl⟩
  have := (convex_convexHull ℝ _) (subset_convexHull ℝ _ a) (subset_convexHull ℝ _ b) (sub_nonneg.2 u1) u0 (by ring)
  convert this using 1
  rw [real_add]
  funext i; fin_cases i <;> simp [toR3, V3.smul, add_x, add_y, add_z] <;> ring

end LeanKernel
