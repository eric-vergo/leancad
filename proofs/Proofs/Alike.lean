import Proofs.Infinity
import Proofs.Kinds
import Proofs.Numbered
import Proofs.RegularClosed

/-!
# Two recipes with the same points

The kernel compares two recipes by the sides of their surfaces (`Solid.unlike`, `Solid.alike`). In this file we prove, for
recipes whose surfaces are planes and circular cylinders, that what it shows holds: off the surfaces, and outside the parts that it is told to leave out,
the two recipes have the same points. So where nothing is left out, they are one solid (`Solid.regular`).

## Main statements

* `LeanKernel.Solid.feasible_open_spec`: open half-spaces that `feasible` finds nothing in have no point in common.
* `LeanKernel.Solid.alike_spec`: recipes that `alike` shows to be alike have the same points off their surfaces.
* `LeanKernel.Solid.alike_regular`: they are the same solid, with the same volume.

## Tags

recipe, plane, cylinder, Fourier–Motzkin elimination, Boolean formula
-/

open Set MeasureTheory

namespace LeanKernel

namespace Rule

/-- A rule that is undecided asks about a surface whose side is not told. -/
theorem asks_isNone {within : ℕ → Option Bool} : ∀ {r : Rule} {i : ℕ}, r.asks within = some i → within i = none
  | .lit j _, i, h => by
    simp only [asks, Option.ite_none_right_eq_some, Option.some.injEq] at h
    obtain ⟨h, rfl⟩ := h
    simpa using h
  | .all l, i, h => by
    simp only [asks, Option.map_eq_some_iff] at h
    obtain ⟨x, h, rfl⟩ := h
    simpa using List.find?_some h
  | .or a b, i, h | .and a b, i, h | .but a b, i, h => by
    simp only [asks] at h
    split_ifs at h
    · exact asks_isNone (r := a) h
    · exact asks_isNone (r := b) h

end Rule

namespace Solid

/-- The point `x` is in the open half-space `r`, whose numbers are fit. -/
def RowWithin (x : V3 ℝ) (r : P3 × Surd) : Prop := r.1.Fit ∧ r.2.Fit ∧ r.1.real.dot x < r.2.val

/-- Every point in all the open rows is in every row that `eliminate` makes of them. -/
theorem eliminate_within {c : P3 → Surd} {cr : V3 ℝ → ℝ} (hc : Coord c cr) {rows : List (P3 × Surd)} {x : V3 ℝ}
    (h : ∀ r ∈ rows, RowWithin x r) : ∀ r ∈ eliminate c rows, RowWithin x r := by
  intro r hr
  simp only [eliminate, List.mem_append, List.mem_filter, List.mem_flatMap, List.mem_map] at hr
  rcases hr with ⟨hr, -⟩ | ⟨⟨n, d⟩, ⟨hnd, pn⟩, ⟨m, e⟩, ⟨hme, pm⟩, rfl⟩
  · exact h r hr
  obtain ⟨fn, fd, ln⟩ := h _ hnd
  obtain ⟨fm, fe, lm⟩ := h _ hme
  obtain ⟨f1, f2, e1, e2⟩ := combine_real hc fn fm fd fe
  refine ⟨f1, f2, ?_⟩
  simp only at ln lm pn pm ⊢
  rw [e1, e2, dot_combine]
  have a : 0 < (c n).val := (Surd.decide_sign_pos (hc.fit n fn)).1 (by simpa using pn)
  have b : (c m).val < 0 := (sign_lt (hc.fit m fm)).1 (by simpa using pm)
  have := mul_lt_mul_of_pos_left ln (neg_pos.2 b)
  have := mul_lt_mul_of_pos_left lm a
  linarith

/-- Where `feasible` finds nothing in the open half-spaces, no point is in all of them. -/
theorem feasible_open_spec {rows : List (P3 × Surd)} {budget : ℕ} (h : feasible rows budget true = false) {x : V3 ℝ}
    (hx : ∀ r ∈ rows, RowWithin x r) : False := by
  unfold feasible at h
  simp only [↓reduceIte] at h
  split_ifs at h
  have hf : ∀ r ∈ rows, r.1.Fit ∧ r.2.Fit := fun r hr => ⟨(hx r hr).1, (hx r hr).2.1⟩
  have f1 := eliminate_fit coord_x hf
  have H := eliminate_within coord_y (eliminate_within coord_x hx)
  have zy := eliminate_self coord_y f1
  have zx := eliminate_keeps coord_y coord_x (fun r hr => ⟨(f1 r hr).1, (f1 r hr).2, eliminate_self coord_x hf r hr⟩)
  set l := eliminate V3.y (eliminate V3.x rows)
  have read : ∀ r ∈ l, r.1.z.Fit ∧ r.2.Fit ∧ r.1.z.val * x.z < r.2.val := by
    intro r hr
    obtain ⟨a, b, c⟩ := H r hr
    refine ⟨a.2.2, b, ?_⟩
    have e : r.1.real.dot x = r.1.z.val * x.z := by
      rw [V3.dot, zx r hr, zy r hr]; simp [V3.real]
    rwa [e] at c
  rw [Bool.and_eq_false_iff] at h
  rcases h with h | h
  · rw [List.all_eq_false] at h
    obtain ⟨r, hr, k⟩ := h
    obtain ⟨fz, fd, c⟩ := read r hr
    simp only [ne_eq, gt_iff_lt, Bool.or_eq_true, decide_eq_true_eq, not_or, not_not] at k
    rw [(Surd.sign_eq_zero fz).1 k.1, zero_mul] at c
    exact k.2 ((Surd.sign_pos_iff fd).2 c)
  · split at h
    · rename_i hi lo e1 e2
      have m1 := foldl_pick_mem (fun x y => by split_ifs <;> simp) e1
      have m2 := foldl_pick_mem (fun x y => by split_ifs <;> simp) e2
      simp only [List.mem_filterMap] at m1 m2
      obtain ⟨r, hr, k1⟩ := m1
      obtain ⟨q, hq, k2⟩ := m2
      obtain ⟨fz, fd, c⟩ := read r hr
      obtain ⟨gz, gd, c'⟩ := read q hq
      split_ifs at k1 with p1
      split_ifs at k2 with p2
      simp only [Option.some.injEq] at k1 k2
      subst k1 k2
      have d1 := Surd.div_spec fd fz
      have d2 := Surd.div_spec gd gz
      simp only [gt_iff_lt, decide_eq_false_iff_not] at h
      rw [Surd.sign_pos_iff (Surd.sub_fit d1.1 d2.1).1, Surd.val_sub, d1.2, d2.2, not_lt] at h
      have z1 : 0 < r.1.z.val := (Surd.sign_pos_iff fz).1 p1
      have z2 : q.1.z.val < 0 := (sign_lt gz).1 p2
      have a1 : x.z < r.2.val / r.1.z.val := by rw [lt_div_iff₀ z1]; linarith
      have a2 : q.2.val / q.1.z.val < x.z := by rw [div_lt_iff_of_neg z2]; linarith
      linarith
    · simp at h

/-- The sides `at_` are those of the point `x`, where `e` tells the sides of the surfaces there. -/
structure Taken.Holds (at_ : Taken) (e : ℕ → Bool) (x : V3 ℝ) : Prop where
  known : Brep.Fills e fun i => (at_.1[i]?).join
  rows : ∀ r ∈ at_.2, RowWithin x r

/-- The normals and bounds `planes` are those of planes that the point `x` is off, with `e` telling its side of each. -/
def PlanesAt (planes : Array (Option (P3 × Surd))) (e : ℕ → Bool) (x : V3 ℝ) : Prop :=
  ∀ i n d, (planes[i]?).join = some (n, d) → n.Fit ∧ d.Fit ∧ if e i then n.real.dot x < d.val else d.val < n.real.dot x

/-- The side that a point has is not left out. -/
theorem taken_spec {planes : Array (Option (P3 × Surd))} {e : ℕ → Bool} {x : V3 ℝ} (hp : PlanesAt planes e x) {at_ : Taken}
    (h : at_.Holds e x) (i : ℕ) : ∃ at', taken planes at_ i (e i) = some at' ∧ at'.Holds e x := by
  have known : Brep.Fills e fun j => ((at_.1.setIfInBounds i (some (e i)))[j]?).join := fun j v k => by
    dsimp only at k
    rw [Array.getElem?_setIfInBounds] at k
    split_ifs at k with c c'
    · subst c; simpa using k
    · simp at k
    · exact h.known j v k
  unfold taken
  cases hi : (planes[i]?).join with
  | none => exact ⟨_, rfl, known, h.rows⟩
  | some r =>
    obtain ⟨n, d⟩ := r
    obtain ⟨fn, fd, side⟩ := hp i n d hi
    have rows : ∀ r ∈ tighter (if e i then (n, d) else (-n, -d)) at_.2, RowWithin x r := by
      intro r hr
      rcases List.mem_cons.1 hr with rfl | hr
      · cases hv : e i
        · rw [hv] at side
          have side : d.val < n.real.dot x := by simpa using side
          refine ⟨fit_neg3 fn, (Surd.neg_fit fd).1, ?_⟩
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [Surd.val_neg]
          simp only [V3.dot, V3.real] at side ⊢
          change (-n.x).val * x.x + (-n.y).val * x.y + (-n.z).val * x.z < _
          rw [Surd.val_neg, Surd.val_neg, Surd.val_neg]
          linarith
        · rw [hv] at side
          exact ⟨fn, fd, by simpa using side⟩
      · exact h.rows r (List.mem_of_mem_filter hr)
    change ∃ at', (if feasible (tighter (if e i then (n, d) else (-n, -d)) at_.2) 4096 true then
      some (at_.1.setIfInBounds i (some (e i)), tighter (if e i then (n, d) else (-n, -d)) at_.2) else none) = some at' ∧ _
    generalize tighter (if e i then (n, d) else (-n, -d)) at_.2 = l at rows ⊢
    by_cases c : feasible l 4096 true = true
    · exact ⟨_, ite_eq_left c, known, rows⟩
    · exact (feasible_open_spec (Bool.eq_false_iff.2 c) rows).elim

/-- Where `alikeGo` shows two rules to agree, they do at every point that has the sides taken and that `but` does not hold. -/
theorem alikeGo_spec {planes : Array (Option (P3 × Surd))} {but a b : Rule} {e : ℕ → Bool} {x : V3 ℝ}
    (hp : PlanesAt planes e x) :
    ∀ {fuel left : ℕ} {at_ : Taken} {k : ℕ}, at_.Holds e x → alikeGo planes but a b fuel left at_ = .ok k →
      but.eval e = true ∨ a.eval e = b.eval e
  | 0, _, _, _, _, h => by simp [alikeGo] at h
  | _ + 1, 0, _, _, _, h => by simp [alikeGo] at h
  | fuel + 1, left + 1, at_, k, H, h => by
    simp only [alikeGo] at h
    split at h
    next c =>
      rw [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, beq_iff_eq] at c
      rcases c with c | ⟨c, c'⟩
      · exact .inl (Brep.tell_spec H.known c)
      · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 c
        exact .inr ((Brep.tell_spec H.known hv).trans (Brep.tell_spec H.known (c' ▸ hv)).symm)
    next =>
      generalize ho : (if (Brep.tell (fun i => (at_.1[i]?).join) a).isNone = true then _ else _) = o at h
      cases o with
      | none => cases h
      | some i =>
        dsimp only at h
        obtain ⟨at', ht, H'⟩ := taken_spec hp H i
        have go : ∀ {left k : ℕ}, (match taken planes at_ i (e i) with
            | none => .ok left
            | some at_ => alikeGo planes but a b fuel left at_ : Except (Option Taken) ℕ) = .ok k →
            but.eval e = true ∨ a.eval e = b.eval e := fun {left k} h => by
          rw [ht] at h
          exact alikeGo_spec hp H' h
        cases hv : e i <;> rw [hv] at go
        · split at h
          · exact go h
          · cases h
        · split at h
          next l hl => exact go hl
          · cases h

theorem points_nothing : nothing.points = ∅ := Set.sdiff_self

theorem mem_points_foldl {z : Space} : ∀ (l : List (List (Surf × Bool))) (u : Solid),
    z ∈ (l.foldl (fun x l => union x (prim l none)) u).points ↔ z ∈ u.points ∨ ∃ p ∈ l, z ∈ (prim p none).points
  | [], u => by simp
  | p :: l, u => by
    rw [List.foldl_cons, mem_points_foldl l]
    change (z ∈ u.points ∨ z ∈ (prim p none).points) ∨ _ ↔ _
    simp only [List.mem_cons, exists_eq_or_imp, or_assoc]

/-- `f` is a plane or a circular cylinder, neither degenerate, and its numbers are fit. -/
def _root_.LeanKernel.Surf.Straight (f : Surf) : Prop := (∃ n d, f = .plane n d ∧ n.Fit ∧ d.Fit ∧ n.isZero = false) ∨
  ∃ c a r2, f = .cyl c a r2 ∧ (Surf.cyl c a r2).Fit ∧ a.isZero = false ∧ r2.val ≠ 0

/-- The recipe's surfaces are planes and circular cylinders, such as those of a plate with holes and bosses. -/
def Straight (s : Solid) : Prop := ∀ f ∈ s.surfsOf, f.Straight

theorem Planar.straight {s : Solid} (h : s.Planar) : s.Straight := fun f hf => .inl (h f hf)

theorem compared_straight : Surf.Compared Surf.Straight fun f => f.IsPlane ∨ ∃ c a r2, f = .cyl c a r2 ∧ (Surf.cyl c a r2).Fit where
  short := by
    rintro _ (⟨n, d, rfl, hn, hd, h0⟩ | ⟨c, a, r2, rfl, ⟨hc, ha, hr⟩, h0, -⟩)
    · exact (IsPlane.short hn hd h0).imp_left .inl
    · obtain ⟨fl, nl⟩ := lead_spec ha h0
      obtain ⟨fa, va⟩ := Surd.abs_spec fl
      obtain ⟨fi, vi⟩ := Surd.inv_spec fa
      have ne : a.lead.abs.inv.val ≠ 0 := by rw [vi, va]; positivity
      have fs : (a.smul a.lead.abs.inv).Fit := fit_smul fi ha
      have A : a.real.dot a.real ≠ 0 := fun z => Bool.eq_false_iff.1 h0 ((isZero_dot ha).2 z)
      refine ⟨.inr ⟨_, _, _, rfl, hc, fs, hr⟩, fun v => ?_⟩
      show SignType.sign _ = SignType.sign _
      simp only [Surf.poly, of_real]
      change SignType.sign (_ - (1 / (a.smul a.lead.abs.inv).dot (a.smul a.lead.abs.inv)).val * _ - r2.val) =
        SignType.sign (_ - (1 / a.dot a).val * _ - r2.val)
      rw [val_inv (fit_dot fs fs), val_inv (fit_dot ha ha), real_dot fs fs, real_dot ha ha]
      congr 2
      refine axis_eq A ne (real_smul fi ha) (μ := 0) ?_
      apply V3.ext' <;> simp [V3.smul, add_x, add_y, add_z]
  same := by
    rintro _ _ b (⟨m, e, rfl, hm, he⟩ | ⟨c, a, r, rfl, hc, ha, hr⟩) (⟨n, d, rfl, hn, hd, -⟩ | ⟨c', a', r', rfl, ⟨hc', ha', hr'⟩, -⟩) h v
    · exact same_plane hm hn he hd h v
    · cases h
    · cases h
    · obtain ⟨rfl, e⟩ := same_cyl hc hc' ha ha' hr hr' h v
      simpa using e

/-- **What `alike` shows holds.** Where the recipe `t` is shown to be alike with `s`, whose surfaces are planes and circular cylinders, the
two have the same points off these surfaces, outside the parts `but`. -/
theorem alike_spec {s t : Solid} {but : List (List (Surf × Bool))} {budget : ℕ} (hs : s.Straight) (no : s.no = none)
    (h : s.alike t but budget = true) {z : Space} (hz : ∀ f ∈ s.surfsOf, f.sideAt (coords z) ≠ 0) :
    (∃ l ∈ but, z ∈ (prim l none).points) ∨ (z ∈ t.points ↔ z ∈ s.points) := by
  unfold alike unlike at h
  dsimp only at h
  split at h
  · cases h
  next c =>
  set u := but.foldl (fun x l => union x (prim l none)) nothing with hu
  simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true, Option.isNone_iff_eq_none, List.all_eq_true,
    List.any_eq_true, decide_eq_true_eq, exists_eq_right] at c
  obtain ⟨⟨⟨nt, nu⟩, st⟩, su⟩ := c
  have A := number_compared compared_straight hs no none (tab := []) (by simp)
  have B := number_compared compared_straight (s := t) (fun f hf => hs f (st f hf)) nt none A.plane
  have C := number_compared compared_straight (s := u) (fun f hf => hs f (su f hf)) nu none B.plane
  generalize s.number none [] = X at A B C h
  obtain ⟨T1, a⟩ := X
  generalize t.number none T1 = X at B C h
  obtain ⟨T2, b⟩ := X
  generalize u.number none T2 = X at C h
  obtain ⟨T3, r⟩ := X
  dsimp only at A B C h
  set e := insideOf (T3.map (·.1)) (coords z) with he
  have off : ∀ f ∈ T3.map (·.1), f.sideAt (coords z) ≠ 0 := fun f hf h0 => by
    rcases C.own f hf with k | ⟨g, m, k⟩
    · rcases B.own f k with k | ⟨g, m, k⟩
      · rcases A.own f k with k | ⟨g, m, k⟩
        · simp at k
        · exact hz g m (k _ h0)
      · exact hz g (st g m) (k _ h0)
    · exact hz g (su g m) (k _ h0)
  have ea : a.eval e = true ↔ z ∈ s.points := by
    rw [← A.tells z hz, Rule.eval_congr fun i hi =>
      insideOf_prefix (B.more.trans C.more) (by simpa using A.uses i hi)]
  have eb : b.eval e = true ↔ z ∈ t.points := by
    rw [← B.tells z fun f hf => hz f (st f hf), Rule.eval_congr fun i hi => insideOf_prefix C.more (by simpa using B.uses i hi)]
  have er : r.eval e = true ↔ z ∈ u.points := C.tells z fun f hf => hz f (su f hf)
  have hp : PlanesAt (T3.map fun (f, _) => match f with | .plane n d => some (n, d) | _ => none).toArray e (coords z) := by
    intro i n d hi
    by_cases k : i < T3.length
    · have mem : T3[i].1 ∈ T3.map (·.1) := List.mem_map_of_mem (List.getElem_mem k)
      rcases C.plane _ (List.getElem_mem k) with ⟨n', d', q, fn, fd⟩ | ⟨c, a, r2, q, -⟩
      swap
      · simp [List.getElem?_eq_getElem k, q] at hi
      have o := off _ mem
      have v : e i = decide (T3[i].1.sideAt (coords z) < 0) := by
        rw [he, insideOf, List.getElem?_map, List.getElem?_eq_getElem k, Option.map_some, Option.any_some]
      simp only [List.getElem?_toArray, List.getElem?_map, List.getElem?_eq_getElem k, Option.map_some, Option.join_some, q,
        Option.some.injEq, Prod.mk.injEq] at hi
      obtain ⟨rfl, rfl⟩ := hi
      rw [q, plane_side] at o v
      refine ⟨fn, fd, ?_⟩
      rw [v]
      simp only [decide_eq_true_eq, sign_eq_neg_one_iff, SignType.neg_iff, ne_eq, sign_eq_zero_iff] at o ⊢
      split_ifs with w
      · linarith
      · exact sub_pos.1 (lt_of_le_of_ne (not_lt.1 w) (Ne.symm o))
    · simp [List.getElem?_eq_none (not_lt.1 k)] at hi
  split at h
  next k hk =>
    have := alikeGo_spec hp ⟨fun i v q => ?_, by simp⟩ hk
    · rcases this with k | k
      · rw [er, hu, mem_points_foldl, points_nothing] at k
        exact .inl (k.resolve_left (notMem_empty z))
      · exact .inr (by rw [← ea, ← eb, k])
    · dsimp only at q
      rw [Array.getElem?_replicate] at q
      split_ifs at q <;> simp at q
  · cases h
  · cases h

/-- A flat recipe with fit numbers that the kernel accepts has planes with normals that are not zero. -/
theorem Flat.planar {s : Solid} (h : s.Flat) (hs : s.Fit) (no : s.no = none) : s.Planar := fun f hf => by
  obtain ⟨n, d, rfl⟩ := h f hf
  have hp : (Surf.plane n d).Proper := Spec.acceptedProper_holds s hs no _ hf trivial
  obtain ⟨fn, fd⟩ : n.Fit ∧ d.Fit := s.fit_of_mem hs hf
  refine ⟨n, d, rfl, fn, fd, Bool.eq_false_iff.2 fun z => ?_⟩
  exact (toSpace_ne_zero_iff n).1 hp ((isZero_dot fn).1 z)

/-- A recipe of planes and circular cylinders is tame. -/
theorem Straight.tame {s : Solid} (h : s.Straight) : s.Tame := fun f hf => by
  rcases h f hf with ⟨n, d, rfl, fn, -, z⟩ | ⟨c, a, r2, rfl, fc, -, hr⟩
  · exact Surf.tame_plane d ((toSpace_ne_zero_iff n).2 fun k => Bool.eq_false_iff.1 z ((isZero_dot fn).2 k))
  · exact Surf.tame_cyl fc hr

/-- A recipe of planes with normals that are not zero is tame. -/
theorem Planar.tame {s : Solid} (h : s.Planar) : s.Tame := fun f hf => by
  obtain ⟨n, d, rfl, fn, -, z⟩ := h f hf
  exact Surf.tame_plane d ((toSpace_ne_zero_iff n).2 fun k => Bool.eq_false_iff.1 z ((isZero_dot fn).2 k))

/-- The recipe `t` is written with surfaces of `s` alone. -/
theorem alike_surfs {s t : Solid} {but : List (List (Surf × Bool))} {budget : ℕ} (h : s.alike t but budget = true) :
    ∀ f ∈ t.surfsOf, f ∈ s.surfsOf := by
  unfold alike unlike at h
  dsimp only at h
  split at h
  · cases h
  next c =>
  simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true, Option.isNone_iff_eq_none, List.all_eq_true,
    List.any_eq_true, decide_eq_true_eq, exists_eq_right] at c
  exact c.1.2

/-- Recipes with the same points off the surfaces of one of them, which are planes and cylinders and hold those of the other, are one solid. -/
theorem regular_eq_of_off {s t : Solid} (hs : s.Straight) (st : ∀ f ∈ t.surfsOf, f ∈ s.surfsOf)
    (h : ∀ z : Space, (∀ f ∈ s.surfsOf, f.sideAt (coords z) ≠ 0) → (z ∈ t.points ↔ z ∈ s.points)) :
    t.regular = s.regular ∧ volume t.points = volume s.points := by
  have ae : t.points =ᵐ[volume] s.points := by
    have : ∀ᵐ z : Space, z ∉ s.seams := measure_eq_zero_iff_ae_notMem.1 hs.tame.volume_seams
    filter_upwards [this] with z hz
    refine (h z fun f hf h0 => hz ?_)
    exact mem_iUnion₂.2 ⟨f, hf, h0⟩
  exact ⟨regular_eq_regular_of_ae (fun f hf => hs.tame f (st f hf)) hs.tame ae, measure_congr ae⟩

/-- **Alike recipes are one solid**, with one volume, where nothing is left out. -/
theorem alike_regular {s t : Solid} {budget : ℕ} (hs : s.Straight) (no : s.no = none) (h : s.alike t [] budget = true) :
    t.regular = s.regular ∧ volume t.points = volume s.points :=
  regular_eq_of_off hs (alike_surfs h) fun _ hz => (alike_spec hs no h hz).resolve_left (by simp)

/-! ### A block with two steps -/

/-- The block 10 by 4 by 4 with the steps from `x = 1` to `3` and from `5` to `7`, or with the first of them alone. -/
def stepped (both : Bool) : Solid :=
  let s := .union (.block (vec 0 0 0) (vec 10 4 4)) (.block (vec 1 1 4) (vec 3 3 6))
  let step := .block (vec 5 1 4) (vec 7 3 6)
  if both then .union s step else s

/-- The comparison notices a step that is lost, and finds a solid alike with itself written in another order. -/
example : (stepped true).alike (stepped false) = false ∧
    (stepped true).alike (.union (.block (vec 5 1 4) (vec 7 3 6)) (stepped false)) = true := by decide +kernel

end Solid
end LeanKernel
