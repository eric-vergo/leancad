import Proofs.Extent
import Batteries.Lean.LawfulMonad
import Proofs.TightOpen
import Proofs.TightRound
import Proofs.TightSearch

/-!
# Tight bounds on a volume are right

This file proves that a solid's volume lies between the two numbers of `Solid.volumeWithin`, also when the search is stopped
earlier.

## Main statements

* `LeanKernel.Solid.volumeWithin_spec`: the volume lies between the two numbers.
* `LeanKernel.Solid.volumeWithinUntil_spec`: the same for a search that is stopped by an action.
* `LeanKernel.Tight.Answer.shown_spec`: the numbers that are written as `n ± e` cover both bounds.
* `LeanKernel.Solid.volumeWithin_shown`: the volume is as near to the number that is written as is said after the ±.
* `LeanKernel.Tight.Search.advance_good`: after any number of steps the search has right bounds.

## Tags

volume, bounds, adaptive quadrature
-/

open MeasureTheory

namespace LeanKernel
namespace Tight

/-! ### The cells that are kept -/

theorem flatten_set {α : Type} {c : α} {r : List α} : ∀ {l : List (List α)} {k : ℕ}, l[k]? = some (c :: r) → l.flatten.Perm (c :: (l.set k r).flatten)
  | [], k, h => by simp at h
  | x :: l, 0, h => by obtain rfl : x = c :: r := by simpa using h
                       simp
  | x :: l, k + 1, h => by
    rw [List.flatten_cons, List.set_cons_succ, List.flatten_cons]
    exact ((flatten_set (l := l) (by simpa using h)).append_left x).trans List.perm_middle

theorem flatten_modify {α : Type} (c : α) : ∀ (l : List (List α)) (k : ℕ), k < l.length → (l.modify k (c :: ·)).flatten.Perm (c :: l.flatten)
  | [], k, h => by simp at h
  | x :: l, 0, _ => by simp
  | x :: l, k + 1, h => by
    rw [List.modify_succ_cons, List.flatten_cons, List.flatten_cons]
    exact ((flatten_modify c l k (by simpa using h)).append_left x).trans List.perm_middle

/-- A cell of a queue has the volume `v`. -/
def Cell.Kept (c : Cell) (v : ℝ) : Prop := 0 ≤ c.part ∧ (c.lo : ℝ) ≤ v ∧ v ≤ c.hi ∧ Carries c.part c.deep c.tree c.sheets v

/-- The cells of a queue and those that were left out of it have volumes that add up to `v`. -/
def Queue.Good (q : Queue) (v : ℝ) : Prop :=
  ∃ (l : List (Cell × ℝ)) (lo hi : ℤ) (w : ℝ), (l.map Prod.fst).Perm q.rows.toList.flatten ∧ (∀ x ∈ l, x.1.Kept x.2) ∧
    (lo : ℝ) ≤ w ∧ w ≤ hi ∧ q.lo = lo + (l.map (·.1.lo)).sum ∧ q.hi = hi + (l.map (·.1.hi)).sum ∧ v = w + (l.map (·.2)).sum

theorem Queue.Good.bounds {q : Queue} {v : ℝ} (h : q.Good v) : (q.lo : ℝ) ≤ v ∧ v ≤ q.hi := by
  obtain ⟨l, lo, hi, w, -, k, h1, h2, e1, e2, rfl⟩ := h
  have : ∀ l : List (Cell × ℝ), (∀ x ∈ l, x.1.Kept x.2) →
      (((l.map (·.1.lo)).sum : ℤ) : ℝ) ≤ (l.map (·.2)).sum ∧ (l.map (·.2)).sum ≤ ((l.map (·.1.hi)).sum : ℤ) := fun l => by
    induction l with
    | nil => simp
    | cons a l ih =>
      intro h
      have := ih fun x m => h x (List.mem_cons_of_mem _ m)
      have a := h _ List.mem_cons_self
      simp only [List.map_cons, List.sum_cons, Int.cast_add]
      exact ⟨add_le_add a.2.1 this.1, add_le_add a.2.2.1 this.2⟩
  have := this l k
  rw [e1, e2, Int.cast_add, Int.cast_add]
  exact ⟨add_le_add h1 this.1, add_le_add h2 this.2⟩

theorem Queue.good_empty : Queue.Good {} 0 := ⟨[], 0, 0, 0, by simp, by simp, by simp, by simp, rfl, rfl, by simp⟩

theorem put_good {q : Queue} {v w : ℝ} {c : Cell} (h : q.Good v) (k : c.Good w) : (q.put c).Good (v + w) := by
  obtain ⟨l, lo, hi, u, p, f, h1, h2, e1, e2, rfl⟩ := h
  -- A cell that is not kept is added to those left out.
  have left : ∀ {q' : Queue}, q'.rows = q.rows → q'.lo = q.lo + c.lo → q'.hi = q.hi + c.hi → q'.Good (u + (l.map (·.2)).sum + w) := fun r a b =>
    ⟨l, lo + c.lo, hi + c.hi, u + w, by rw [r]; exact p, f, by push_cast; exact add_le_add h1 k.2.1, by push_cast; exact add_le_add h2 k.2.2.1,
      by rw [a, e1]; ring, by rw [b, e2]; ring, by ring⟩
  unfold Queue.put
  dsimp only
  split_ifs with s
  · exact left rfl rfl rfl
  · simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, not_or] at s
    generalize min (Nat.log2 _) _ = i
    by_cases b : i < q.rows.size
    · refine ⟨(c, w) :: l, lo, hi, u, ?_, ?_, h1, h2, ?_, ?_, ?_⟩
      · simp only [Array.toList_modify, List.map_cons]
        exact (p.cons c).trans (flatten_modify c _ i (by simpa using b)).symm
      · exact List.forall_mem_cons.2 ⟨⟨k.1, k.2.1, k.2.2.1, k.2.2.2 s.2⟩, f⟩
      · simp only [List.map_cons, List.sum_cons]; rw [e1]; ring
      · simp only [List.map_cons, List.sum_cons]; rw [e2]; ring
      · simp only [List.map_cons, List.sum_cons]; ring
    · refine left ?_ rfl rfl
      refine Array.ext (by simp) fun j h1 h2 => ?_
      rw [Array.getElem_modify, ite_eq_right (by omega)]

theorem putAll_good {l : List Cell} {w : ℝ} (h : Splits l w) : ∀ {q : Queue} {v : ℝ}, q.Good v → (l.foldl Queue.put q).Good (v + w) := by
  induction h with
  | nil => intro q v k; simpa using k
  | cons a _ ih => intro q v k; rw [List.foldl_cons, ← add_assoc]; exact ih (put_good k a)

theorem row_good {q : Queue} {k : ℕ} {c : Cell} {rest : List Cell} {v : ℝ} (r : q.rows[k]! = c :: rest) (h : q.Good v) : ∃ w, c.Kept w ∧
    Queue.Good { q with
      rows := q.rows.set! k rest, top := k, lo := q.lo - c.lo, hi := q.hi - c.hi, numbers := q.numbers - Held.numbers c.sheets } (v - w) := by
  obtain ⟨l, lo, hi, u, p, f, h1, h2, e1, e2, rfl⟩ := h
  have r : q.rows.toList[k]? = some (c :: rest) := by
    rw [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?] at r
    rw [Array.getElem?_toList]
    revert r; generalize q.rows[k]? = o
    cases o <;> simp
  have p := p.trans (flatten_set r)
  obtain ⟨y, m, e⟩ := List.mem_map.1 (p.mem_iff.2 List.mem_cons_self)
  obtain ⟨s, t, rfl⟩ := List.append_of_mem m
  obtain ⟨y, w⟩ := y
  obtain rfl : y = c := e
  refine ⟨w, f _ m, s ++ t, lo, hi, u, ?_, fun x m => f x (by simp only [List.mem_append, List.mem_cons] at m ⊢; tauto), h1, h2, ?_, ?_, ?_⟩
  · simp only [Array.set!_eq_setIfInBounds, Array.toList_setIfInBounds]
    refine (List.perm_cons y).1 (List.Perm.trans ?_ p)
    rw [List.map_append, List.map_append, List.map_cons]
    exact List.perm_middle.symm
  · dsimp only; rw [e1]; simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons]; ring
  · dsimp only; rw [e2]; simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons]; ring
  · simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons]; ring

theorem pop_good : ∀ (k : ℕ) {q q' : Queue} {c : Cell} {v : ℝ}, q.pop k = some (c, q') → q.Good v → ∃ w, c.Kept w ∧ q'.Good (v - w) := by
  intro k
  induction k with
  | zero =>
    intro q q' c v e h
    rw [Queue.pop] at e
    split at e
    · rename_i r
      simp only [Option.some.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      exact row_good r h
    · simp at e
  | succ k ih =>
    intro q q' c v e h
    rw [Queue.pop] at e
    split at e
    · rename_i r
      simp only [Option.some.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      exact row_good r h
    · simp at e; exact ih e h

/-! ### The box -/

/-- The middle of a box. -/
noncomputable def middle (b : Box) : R3 := ![(((b.lo.1 + b.hi.1) / 2 : ℚ) : ℝ), ((b.lo.2.1 + b.hi.2.1) / 2 : ℚ), ((b.lo.2.2 + b.hi.2.2) / 2 : ℚ)]

/-- Half the size of a box along each axis. -/
noncomputable def halved (b : Box) : R3 := ![(((b.hi.1 - b.lo.1) / 2 : ℚ) : ℝ), ((b.hi.2.1 - b.lo.2.1) / 2 : ℚ), ((b.hi.2.2 - b.lo.2.2) / 2 : ℚ)]

/-- The point of the box that the point `t` of the cell stands for. -/
noncomputable def place (b : Box) (t : R3) : R3 := fun i => middle b i + halved b i * t i

theorem place_continuous (b : Box) : Continuous (place b) := continuous_pi fun i => by unfold place; fun_prop

theorem halved_pos {b : Box} (hb : b.solid = true) : ∀ i, 0 < halved b i := by
  simp only [Box.solid, Bool.and_eq_true, decide_eq_true_eq] at hb
  have p : ∀ {lo hi : ℚ}, lo < hi → (0 : ℝ) < ((hi - lo) / 2 : ℚ) := fun l => by
    have : (0 : ℚ) < _ := div_pos (sub_pos.2 l) two_pos
    exact_mod_cast this
  intro i
  fin_cases i
  exacts [p hb.1.1, p hb.1.2, p hb.2]

theorem halved_prod (b : Box) : ∏ i, halved b i = b.volume / 8 := by
  rw [Fin.prod_univ_three, Box.volume]
  change (((b.hi.1 - b.lo.1) / 2 : ℚ) : ℝ) * ((b.hi.2.1 - b.lo.2.1) / 2 : ℚ) * ((b.hi.2.2 - b.lo.2.2) / 2 : ℚ) = _
  push_cast; ring

theorem place_mem {b : Box} (hb : b.solid = true) (t : R3) : place b t ∈ b.set ↔ t ∈ cell := by
  simp only [Box.solid, Bool.and_eq_true, decide_eq_true_eq] at hb
  have k : ∀ {lo hi : ℚ}, lo < hi → ∀ x : ℝ, ((lo : ℝ) < ((lo + hi) / 2 : ℚ) + ((hi - lo) / 2 : ℚ) * x ∧
      (((lo + hi) / 2 : ℚ) : ℝ) + ((hi - lo) / 2 : ℚ) * x ≤ hi) ↔ (-1 < x ∧ x ≤ 1) := by
    intro lo hi l x
    have : (lo : ℝ) < hi := by exact_mod_cast l
    push_cast
    constructor <;> rintro ⟨a, b⟩ <;> constructor <;> nlinarith
  rw [Box.mem_set, mem_cell]
  refine (and_congr (k hb.1.1 (t 0)) (and_congr (k hb.1.2 (t 1)) (k hb.2 (t 2)))).trans ⟨fun h i => ?_, fun h => ⟨h 0, h 1, h 2⟩⟩
  fin_cases i
  exacts [h.1, h.2.1, h.2.2]

theorem place_volume {b : Box} (hb : b.solid = true) (S : Set R3) : volume.real (S ∩ b.set) = b.volume / 8 * volume.real (place b ⁻¹' S ∩ cell) := by
  have e : place b ⁻¹' S ∩ cell = place b ⁻¹' (S ∩ b.set) := by
    ext t; exact and_congr_right fun _ => (place_mem hb t).symm
  have v : volume (place b ⁻¹' (S ∩ b.set)) = _ := volume_stretch (middle b) (halved_pos hb) (S ∩ b.set)
  have p := halved_prod b
  have q : 0 < ∏ i, halved b i := Finset.prod_pos fun i _ => halved_pos hb i
  rw [e, Measure.real, Measure.real, v, ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_nonneg.2 q.le), ← p, mul_inv_cancel_left₀ q.ne']

/-- The sides of the surfaces in a list, at the point that `f` gives, as a recipe over the signs of their polynomials. -/
theorem listed_carries {tree : Tree} {l : Array Surf} (fit : ∀ s ∈ l, s.Fit) {sheet : Surf → Sheet}
    (kind : ∀ (s : Surf) (p : V3 ℝ), (sheet s).kind = (Surf.parts s p).1)
    {f : R3 → R3} (hf : Continuous f)
    (null : ∀ s ∈ l, (∃ o, (Surf.parts s (V3.at_ 0)).1 = .bead o) → volume (f ⁻¹' {t : R3 | values s (V3.at_ t) 1 = 0} ∩ cell) = 0)
    (shows : ∀ t ∈ cell, ∀ s ∈ l, (sheet s).Shows (V3.at_ t) (values s (V3.at_ (f t)))) :
    Carries 1 0 (opened tree (l.map sheet)).1 (opened tree (l.map sheet)).2
      ((one : ℤ) * volume.real (region tree (fun t => sides l (V3.at_ (f t))) ∩ cell)) := by
  -- Where a point is just as far out as the ellipse of a bead, there may be no choice of signs.
  let K : Set Surf := {s | s ∈ l.toList ∧ ∃ o, (Surf.parts s (V3.at_ 0)).1 = .bead o}
  let z : Set R3 := ⋃ s ∈ K, f ⁻¹' {t : R3 | values s (V3.at_ t) 1 = 0} ∩ cell
  have fin : K.Finite := l.toList.finite_toSet.subset fun s h => h.1
  have z0 : volume z = 0 := (measure_biUnion_null_iff fin.countable).2 fun s h => null s (Array.mem_toList_iff.1 h.1) h.2
  refine opened_carries (v := fun t i => values (l[i]?.getD (.plane ⟨0, 0, 0⟩ 0)) (V3.at_ (f t))) (fun i => ?_)
    (fun i j => ((values_continuous _ j).comp hf).measurable) (fun t ht i x e => ?_) z0 fun t ht tz i x e => ?_
  · cases e : l[i]? with
    | none => simp [sides, e]
    | some x =>
      convert hf.measurable (Solid.cutOff_measurable x false) using 1
      ext t; simp [cutOff, sides_eq e]
  · simp only [Array.getElem?_map, Option.map_eq_some_iff] at e
    obtain ⟨s, e, rfl⟩ := e
    rw [e]; exact shows t ht s (Array.mem_of_getElem? e)
  · simp only [Array.getElem?_map, Option.map_eq_some_iff] at e
    obtain ⟨s, e, rfl⟩ := e
    have m := Array.mem_of_getElem? e
    have d : sides l (V3.at_ (f t)) i = decide (s.sideAt (V3.at_ (f t)) ≤ 0) := Bool.eq_iff_iff.2 (by simp [sides_eq e])
    rw [e, kind s (V3.at_ (f t)), d, Option.getD_some]
    refine parts_reach (fit s m) _ fun h => ?_
    intro v
    exact tz (Set.mem_biUnion (x := s) ⟨Array.mem_toList_iff.2 m, by rwa [← kind s, kind s (V3.at_ (f t))]⟩ ⟨v, ht⟩)

/-- At the start the polynomials tell the sides of the surfaces, throughout the box. -/
theorem start_carries {s : Solid} (hs : s.Fit) {b : Box} (hb : b.solid = true) :
    Carries 1 0 (opened (treeOf s #[]).1 ((treeOf s #[]).2.map (Surf.sheet · (across b)))).1
      (opened (treeOf s #[]).1 ((treeOf s #[]).2.map (Surf.sheet · (across b)))).2 ((one : ℤ) * volume.real (place b ⁻¹' s.body ∩ cell)) := by
  have : region (treeOf s #[]).1 (fun t => sides (treeOf s #[]).2 (V3.at_ (place b t))) = place b ⁻¹' s.body := by
    ext t
    exact (treeOf_spec (place b t) s #[]).2 _ fun _ _ h => h
  rw [← this]
  refine listed_carries (treeOf_fit (l := #[]) hs (by simp)) (kind := fun s p => by cases s <;> rfl) (place_continuous b) (fun x _ k => ?_) fun t ht x m => ?_
  · have v := volume_stretch (middle b) (halved_pos hb) {t : R3 | values x (V3.at_ t) 1 = 0}
    rw [bead_null _ k, mul_zero] at v
    exact measure_mono_null Set.inter_subset_left v
  · exact Held.sheet_shows (P := id) (y := V3.at_ t) (cell_within ht) (fun {p r} h => ⟨1, zero_lt_one, by simpa using h⟩)
      (Held.parts_alike (cube_alike _) (treeOf_fit (l := #[]) hs (by simp) x m)
        ⟨Held.coord_spec (a := 0), Held.coord_spec (a := 1), Held.coord_spec (a := 2)⟩)

/-- At the start the polynomials over the plane tell the sides of surfaces of revolution. -/
theorem round_carries {s : Solid} (hs : s.Fit) {b : Box} {x : Axle} (h : axleOf (treeOf s #[]).2.toList b = some x) :
    Carries 1 0 (opened (treeOf s #[]).1 ((treeOf s #[]).2.map x.sheet)).1 (opened (treeOf s #[]).1 ((treeOf s #[]).2.map x.sheet)).2
      ((one : ℤ) * volume.real (place x.room ⁻¹' ((fun t : R3 => x.put (t 0, t 1)) ⁻¹' s.body) ∩ cell)) := by
  have fit : ∀ f ∈ (treeOf s #[]).2.toList, f.Fit := fun f m => treeOf_fit (l := #[]) hs (by simp) f (Array.mem_toList_iff.1 m)
  obtain ⟨hx, all, solid, ⟨l0, -, -⟩, -, -⟩ := axleOf_spec fit h
  have : region (treeOf s #[]).1 (fun t => sides (treeOf s #[]).2 (V3.at_ (x.put (place x.room t 0, place x.room t 1)))) =
      place x.room ⁻¹' ((fun t : R3 => x.put (t 0, t 1)) ⁻¹' s.body) := by
    ext t
    exact (treeOf_spec (x.put (place x.room t 0, place x.room t 1)) s #[]).2 _ fun _ _ h => h
  rw [← this]
  have fit' := treeOf_fit (l := #[]) hs (by simp)
  refine listed_carries (f := fun t => x.put (place x.room t 0, place x.room t 1)) fit' (kind := fun s p => by cases s <;> rfl)
    (x.put_continuous.comp ?_) (fun f m k => ?_) fun t ht f m => ?_
  · have := place_continuous x.room
    exact ((continuous_apply 0).comp this).prodMk ((continuous_apply 1).comp this)
  · -- A bead is no surface of revolution.
    have := all f (Array.mem_toList_iff.2 m)
    cases f with
    | bead => simp [Surf.about] at this
    | torus c a R r => simp only [Surf.parts] at k; split_ifs at k <;> simp at k
    | _ => simp [Surf.parts] at k
  · have p := (Box.mem_set.1 ((place_mem solid t).2 ht)).1.1
    rw [l0, Rat.cast_zero] at p
    exact Axle.sheet_shows hx (cell_within ht) (Held.coord_spec (a := 0)) (Held.coord_spec (a := 1)) p.le (fit' f m) (all f (Array.mem_toList_iff.2 m))

/-! ### The search -/

namespace Search

/-- The solid's volume is `u` units, for a unit between the numbers of `g`. -/
def Counts (s : Solid) (g : ℚ × ℚ) (u : ℝ) : Prop :=
  volume s.body ≠ ⊤ ∧ ∃ m : ℝ, 0 ≤ m ∧ (g.1 : ℝ) ≤ m ∧ m ≤ g.2 ∧ volume.real s.body = u * m

/-- What the search has found so far is right. -/
def Good (t : Search) : Prop := t.s.Fit ∧ t.b.solid = true ∧ match t.stage with
  | .holding p => p.Shows (Held.In t.s t.b)
  | .measuring q g => ∃ u, Counts t.s g u ∧ q.Good u
  | .seeking _ | .none _ => True

theorem cube_solid : (cube 0).solid = true := by decide +kernel

theorem start_good {s : Solid} {ask : Ask} {t : Search} (h : start s ask = .ok t) : t.Good ∧ t.s = s := by
  unfold start at h
  split at h
  · cases h
  · rename_i e
    have fit := Solid.fit_of_no e
    obtain rfl := Except.ok.inj h
    split
    · dsimp only
      split_ifs with b
      · exact ⟨⟨fit, b, Held.of_shows _ fit _⟩, rfl⟩
      · exact ⟨⟨fit, cube_solid, trivial⟩, rfl⟩
    · exact ⟨⟨fit, cube_solid, trivial⟩, rfl⟩

theorem another_good {t : Search} (fit : t.s.Fit) (solid : t.b.solid = true) : t.another.Good ∧ t.another.s = t.s := by
  unfold another
  split
  · split_ifs with b
    · exact ⟨⟨fit, b, Held.of_shows _ fit _⟩, rfl⟩
    · exact ⟨⟨fit, solid, trivial⟩, rfl⟩
  · split_ifs <;> exact ⟨⟨fit, solid, trivial⟩, rfl⟩

/-- The queue at the start holds all of it. -/
theorem all_good {tree : Tree} {sheets : Array (Option Sheet)} {v : ℝ} (c : Carries 1 0 tree sheets v) :
    (Queue.put {} ⟨1, 0, tree, sheets, 0, 8 * one, 4, 0⟩).Good v := by
  have w := c.within zero_le_one
  have := put_good Queue.good_empty (c := ⟨1, 0, tree, sheets, 0, 8 * one, 4, 0⟩)
    ⟨zero_le_one, by simpa using w.1, by simpa [over2] using w.2, fun _ => c⟩
  rwa [zero_add] at this

theorem volume_nonneg {b : Box} (h : b.solid = true) : (0 : ℝ) ≤ b.volume := by
  have : 0 ≤ b.volume := Box.volume_nonneg (by
    simp only [Box.solid, Bool.and_eq_true, decide_eq_true_eq] at h; exact ⟨h.1.1.le, h.1.2.le, h.2.le⟩)
  exact_mod_cast this

/-- A solid that lies in a box has the volume that it has in the box, which is finite. -/
theorem volume_inside {s : Solid} {b : Box} (inside : Held.In s b) :
    volume s.body ≠ ⊤ ∧ volume.real s.body = volume.real (s.body ∩ b.widened.set) := by
  have ae : (s.body : Set R3) =ᵐ[volume] (s.body ∩ b.widened.set : Set R3) := by
    have := ae_eq_set_inter (show s.body =ᵐ[volume] s.body by rfl) b.widened.shut
    rwa [show s.body ∩ {p | b.widened.ivs.Rel Iv.Holds (V3.at_ p)} = s.body from Set.inter_eq_left.2 inside] at this
  exact ⟨by rw [measure_congr ae]; exact Box.finite _ _, measureReal_congr ae⟩

theorem box_counts {s : Solid} {b : Box} (solid : b.solid = true) (inside : Held.In s b) :
    Counts s (b.widened.volume / (8 * one), b.widened.volume / (8 * one)) ((one : ℤ) * volume.real (place b.widened ⁻¹' s.body ∩ cell)) := by
  obtain ⟨fin, e⟩ := volume_inside inside
  have ws := Held.widened_solid solid
  have v := volume_nonneg ws
  have o := one_pos
  refine ⟨fin, ((b.widened.volume / (8 * one) : ℚ) : ℝ), by push_cast; positivity, le_rfl, le_rfl, ?_⟩
  rw [e, place_volume ws]
  push_cast; field_simp

theorem round_counts {s : Solid} (hs : s.Fit) {b : Box} {x : Axle} (h : axleOf (treeOf s #[]).2.toList b.widened = some x) (inside : Held.In s b) :
    Counts s (x.unit.lo * (x.room.volume / 2 / (8 * one)), x.unit.hi * (x.room.volume / 2 / (8 * one)))
      ((one : ℤ) * volume.real (place x.room ⁻¹' ((fun t : R3 => x.put (t 0, t 1)) ⁻¹' s.body) ∩ cell)) := by
  have fit : ∀ f ∈ (treeOf s #[]).2.toList, f.Fit := fun f m => treeOf_fit (l := #[]) hs (by simp) f (Array.mem_toList_iff.1 m)
  have solid := (axleOf_spec fit h).2.2.1
  obtain ⟨u, hu, u0, e⟩ := round_body hs h inside
  have v := volume_nonneg solid
  have o := one_pos
  have g : (0 : ℝ) ≤ ((x.room.volume / 2 / (8 * one) : ℚ) : ℝ) := by push_cast; positivity
  refine ⟨(volume_inside inside).1, u * ((x.room.volume / 2 / (8 * one) : ℚ) : ℝ), mul_nonneg u0 g, ?_, ?_, ?_⟩
  · rw [Rat.cast_mul]; exact mul_le_mul_of_nonneg_right hu.1 g
  · rw [Rat.cast_mul]; exact mul_le_mul_of_nonneg_right hu.2 g
  · rw [e, place_volume solid]
    push_cast; field_simp

theorem step_good {t : Search} (h : t.Good) : t.step.Good ∧ t.step.s = t.s := by
  obtain ⟨fit, solid, h⟩ := h
  unfold step
  split
  · rename_i e
    rw [e] at h
    dsimp only
    split
    · rename_i x k
      exact ⟨⟨fit, solid, _, round_counts fit k h, all_good (round_carries fit k)⟩, rfl⟩
    · exact ⟨⟨fit, solid, _, box_counts solid h, all_good (start_carries fit (Held.widened_solid solid))⟩, rfl⟩
  · exact another_good fit solid
  · rename_i p _ _ e
    rw [e] at h
    split_ifs
    · exact ⟨⟨fit, solid, Held.step_shows h⟩, rfl⟩
    · exact another_good fit solid
  · split
    · exact ⟨⟨fit, solid, trivial⟩, rfl⟩
    · exact another_good (t := { t with others := _ }) fit solid
  · rename_i q g e
    rw [e] at h
    obtain ⟨u, count, h⟩ := h
    split
    · refine ⟨⟨fit, solid, ?_⟩, rfl⟩
      rw [e]; exact ⟨u, count, h⟩
    · rename_i c q' e'
      obtain ⟨w, k, left⟩ := pop_good _ e' h
      have := putAll_good (next_spec k.1 k.2.2.2) left
      rw [sub_add_cancel] at this
      exact ⟨⟨fit, solid, u, count, this⟩, rfl⟩
  · exact ⟨⟨fit, solid, h⟩, rfl⟩

theorem advance_good : ∀ (n : ℕ) {t : Search}, t.Good → (t.advance n).Good ∧ (t.advance n).s = t.s
  | 0, _, h => ⟨h, rfl⟩
  | n + 1, t, h => by
    unfold advance
    split_ifs
    · exact ⟨h, rfl⟩
    · have k := step_good h
      have := advance_good n k.1
      exact ⟨this.1, this.2.trans k.2⟩

/-- A search that is stopped by an action is, as each result of the action, the search after some steps. -/
theorem runUntil_good {m : Type → Type} [Monad m] [LawfulMonad m] (stop : m Bool) : ∀ (n : ℕ) {t : Search}, t.Good →
    ∃ x : m {u : Search // u.Good ∧ u.s = t.s}, Subtype.val <$> x = t.runUntil stop n
  | 0, t, h => ⟨pure ⟨t, h, rfl⟩, by rw [map_pure]; rfl⟩
  | n + 1, t, h => by
    have k := step_good h
    obtain ⟨x, e⟩ := runUntil_good stop n k.1
    refine ⟨stop >>= fun b => if t.over || b then pure ⟨t, h, rfl⟩ else (fun u => ⟨u.1, u.2.1, u.2.2.trans k.2⟩) <$> x, ?_⟩
    unfold runUntil
    rw [map_bind]
    refine bind_congr fun b => ?_
    split_ifs
    · rw [map_pure]
    · rw [← e, ← comp_map]; rfl

theorem result_spec {t : Search} (h : t.Good) {a : Answer} (e : t.result = .ok a) :
    volume t.s.body ≠ ⊤ ∧ (a.lo : ℝ) ≤ volume.real t.s.body ∧ volume.real t.s.body ≤ a.hi := by
  obtain ⟨-, solid, h⟩ := h
  unfold result at e
  split at e
  · rename_i q g e'
    rw [e'] at h
    obtain ⟨u, ⟨fin, m, m0, lo, hi, v⟩, good⟩ := h
    obtain rfl := Except.ok.inj e
    have b := good.bounds
    refine ⟨fin, ?_⟩
    rw [v]
    dsimp only
    push_cast
    constructor
    · refine le_trans ?_ (mul_le_mul_of_nonneg_right b.1 m0)
      rcases le_total (0 : ℝ) q.lo with z | z
      · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_left lo z)
      · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_left hi z)
    · refine (mul_le_mul_of_nonneg_right b.2 m0).trans ?_
      rcases le_total (0 : ℝ) q.hi with z | z
      · exact (mul_le_mul_of_nonneg_left hi z).trans (le_max_right _ _)
      · exact (mul_le_mul_of_nonpos_left lo z).trans (le_max_left _ _)
  all_goals cases e

end Search

/-! ### The numbers that are written -/

theorem Answer.place_eq (d : ℤ) : Answer.place d = (10 : ℚ) ^ (-d) := by
  unfold Answer.place
  split_ifs with h
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h
    rw [Rat.mkRat_eq_div]; simp [zpow_neg]
  · obtain ⟨n, e⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -d by omega)
    rw [e]; simp

/-- What is written as `n ± e` units of a decimal covers both bounds. -/
theorem Answer.shown_spec (a : Answer) :
    a.shown.1 * Answer.place a.shown.2.2 - a.shown.2.1 * Answer.place a.shown.2.2 ≤ a.lo ∧
      a.hi ≤ a.shown.1 * Answer.place a.shown.2.2 + a.shown.2.1 * Answer.place a.shown.2.2 := by
  unfold Answer.shown
  dsimp only
  split_ifs with h
  · have h1 := (le_max_right _ _).trans h
    have h1 : max a.hi (-a.lo) ≤ 0 := by
      by_contra n
      exact absurd h1 (not_le.2 (div_pos (not_le.1 n) (by positivity)))
    have := (le_max_left _ _).trans h1; have := (le_max_right _ _).trans h1
    simp only [Int.cast_zero, zero_mul, sub_zero, add_zero]
    constructor <;> linarith
  · generalize List.foldl _ _ (List.range 4) = d
    dsimp only
    have p : 0 < Answer.place d := by rw [Answer.place_eq]; positivity
    generalize (((a.lo + a.hi) / 2) / Answer.place d + 1 / 2).floor = n
    have c := Rat.le_ceil (x := max (a.hi - n * Answer.place d) (n * Answer.place d - a.lo) / Answer.place d)
    rw [div_le_iff₀ p] at c
    have c1 := (le_max_left _ _).trans c; have c2 := (le_max_right _ _).trans c
    constructor
    · exact sub_le_comm.1 c2
    · exact sub_le_iff_le_add'.1 c1

end Tight

/-- A solid's volume is finite and lies between the bounds that the kernel gives. -/
theorem Solid.volumeWithin_spec {s : Solid} {ask : Tight.Ask} {a : Tight.Answer} (h : s.volumeWithin ask = .ok a) :
    volume s.body ≠ ⊤ ∧ (a.lo : ℝ) ≤ volume.real s.body ∧ volume.real s.body ≤ a.hi := by
  unfold volumeWithin at h
  cases e : Tight.Search.start s ask with
  | error r => rw [e] at h; cases h
  | ok t =>
    rw [e] at h
    obtain ⟨g, rfl⟩ := Tight.Search.start_good e
    have k := Tight.Search.advance_good t.steps g
    have := Tight.Search.result_spec k.1 h
    rwa [k.2] at this

/-- A solid's volume is no further from the number that is written than what is written after the ±. -/
theorem Solid.volumeWithin_shown {s : Solid} {ask : Tight.Ask} {a : Tight.Answer} (h : s.volumeWithin ask = .ok a) :
    |volume.real s.body - (a.shown.1 * Tight.Answer.place a.shown.2.2 : ℚ)| ≤ (a.shown.2.1 * Tight.Answer.place a.shown.2.2 : ℚ) := by
  have v := (volumeWithin_spec h).2
  have w := a.shown_spec
  have w1 := (Rat.cast_le (K := ℝ)).2 w.1; have w2 := (Rat.cast_le (K := ℝ)).2 w.2
  rw [Rat.cast_sub] at w1; rw [Rat.cast_add] at w2
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- The same for each result of a search that is stopped by an action, whatever the action does and whenever it says to stop: the
search is an action whose results all come with the proof that their bounds are right. -/
theorem Solid.volumeWithinUntil_spec {m : Type → Type} [Monad m] [LawfulMonad m] (s : Solid) (stop : m Bool) (ask : Tight.Ask) :
    ∃ x : m {r : Res Tight.Answer // ∀ a, r = .ok a → volume s.body ≠ ⊤ ∧ (a.lo : ℝ) ≤ volume.real s.body ∧ volume.real s.body ≤ a.hi},
      Subtype.val <$> x = s.volumeWithinUntil stop ask := by
  unfold volumeWithinUntil
  split
  · rename_i r _
    exact ⟨pure ⟨.error r, fun a h => by cases h⟩, by rw [map_pure]⟩
  · rename_i t e
    obtain ⟨g, rfl⟩ := Tight.Search.start_good e
    obtain ⟨x, h⟩ := Tight.Search.runUntil_good stop t.steps g
    refine ⟨(fun u => ⟨u.1.result, fun a k => by have := Tight.Search.result_spec u.2.1 k; rwa [u.2.2] at this⟩) <$> x, ?_⟩
    rw [← h, bind_pure_comp, ← comp_map, ← comp_map]; rfl

/-- The laws of monads that the theorem asks for hold for the actions that programs are made of. -/
example (s : Solid) (stop : IO Bool) (ask : Tight.Ask) := s.volumeWithinUntil_spec stop ask

end LeanKernel
