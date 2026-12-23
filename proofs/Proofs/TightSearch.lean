import Proofs.TightCells

/-!
# The search for bounds on a volume

The kernel cuts a box into cells, and always cuts the one next that leaves the most undecided. This file proves that the sum of the
bounds of all cells bounds the volume in the box, through each step.

## Main definitions

* `LeanKernel.Tight.Carries`: a recipe over numbered surfaces, with their polynomials over a cell, has a volume in the cell.
* `LeanKernel.Tight.Queue.Good`: the cells of a queue have a volume, and its bounds are right.

## Main statements

* `LeanKernel.Tight.settle_spec`, `LeanKernel.Tight.next_spec`: the cells that a cell is cut into have the same volume.

## Tags

volume, bisection, adaptive quadrature
-/

open MeasureTheory

namespace LeanKernel
namespace Tight

/-- **Staged, not proved.** The bounds of a cell in which the surfaces are graphs are right. -/
def DrawnSpec : Prop := ∀ {tree : Tree} {ids : List ℕ} {l : List Poly} {a : ℕ} {q : (ℤ × ℤ) × ℕ} {G : R3 → ℕ → Bool},
  drawn tree ids l a = some q → (∀ i, MeasurableSet {x | G x i = true}) → List.Forall₂ (fun i p => p.Cuts {x | G x i = true}) ids l →
    (∀ i, tree.Names i → i ∈ ids) → Part (region tree G) q.1

/-! ### Cells -/

/-- There are sides of the numbered surfaces for each point such that the polynomials tell them, and the recipe over them has the
volume `v` in the cell, as a share `part / 2 ^ deep` of the box. -/
def Carries (part : ℤ) (deep : ℕ) (tree : Tree) (sheets : Array (Option Sheet)) (v : ℝ) : Prop :=
  ∃ G : R3 → ℕ → Bool, (∀ i, MeasurableSet {x | G x i = true}) ∧ (∀ t ∈ cell, AllAt sheets (V3.at_ t) (G t)) ∧
    v = part / 2 ^ deep * ((one : ℤ) * volume.real (region tree G ∩ cell))

/-- The bounds of a cell hold the volume `v`, which is that of what is left of the recipe in it if it can be cut again. -/
def Cell.Good (c : Cell) (v : ℝ) : Prop :=
  0 ≤ c.part ∧ (c.lo : ℝ) ≤ v ∧ v ≤ c.hi ∧ (c.axis ≠ 3 → Carries c.part c.deep c.tree c.sheets v)

/-- The cells of a list have volumes that add up to `v`. -/
inductive Splits : List Cell → ℝ → Prop
  | nil : Splits [] 0
  | cons {c : Cell} {l : List Cell} {v w : ℝ} : c.Good v → Splits l w → Splits (c :: l) (v + w)

theorem Splits.one {c : Cell} {v : ℝ} (h : c.Good v) : Splits [c] v := by simpa using Splits.cons h .nil

theorem Splits.append {l m : List Cell} {v w : ℝ} (h : Splits l v) (k : Splits m w) : Splits (l ++ m) (v + w) := by
  induction h with
  | nil => simpa using k
  | cons a _ ih => rw [List.cons_append, add_assoc]; exact .cons a ih

theorem under2_le (x : ℤ) (k : ℕ) : (under2 x k : ℝ) ≤ x / 2 ^ k := by
  have h : ((2 ^ k : ℤ) * (x / 2 ^ k) : ℤ) ≤ x := Int.mul_ediv_self_le (by positivity)
  have h : (2 : ℝ) ^ k * ((x / 2 ^ k : ℤ) : ℝ) ≤ x := by exact_mod_cast h
  rw [under2, Int.shiftRight_eq_div_pow, le_div_iff₀ (by positivity)]
  push_cast; linarith

theorem le_over2 (x : ℤ) (k : ℕ) : (x : ℝ) / 2 ^ k ≤ over2 x k := by
  have := under2_le (-x) k
  unfold under2 at this; unfold over2
  push_cast at this ⊢; rw [neg_div] at this; linarith

/-- The bounds in units of a cell, in units of the box. -/
theorem scaled_bounds {part : ℤ} (h : 0 ≤ part) (deep : ℕ) {q : ℤ × ℤ} {S : Set R3} (k : Part S q) :
    (under2 (q.1 * part) deep : ℝ) ≤ part / 2 ^ deep * ((one : ℤ) * volume.real (S ∩ cell)) ∧
      part / 2 ^ deep * ((one : ℤ) * volume.real (S ∩ cell)) ≤ over2 (q.2 * part) deep := by
  have p : (0 : ℝ) ≤ part / 2 ^ deep := div_nonneg (by exact_mod_cast h) (by positivity)
  have a := mul_le_mul_of_nonneg_left k.1 p; have b := mul_le_mul_of_nonneg_left k.2 p
  have c := under2_le (q.1 * part) deep; have d := le_over2 (q.2 * part) deep
  push_cast at c d
  constructor
  · refine c.trans (le_trans (le_of_eq ?_) a); ring
  · refine (le_trans b (le_of_eq ?_)).trans d; ring

theorem region_congr {t u : Tree} {G : R3 → ℕ → Bool} (h : ∀ x ∈ cell, t.eval (G x) = u.eval (G x)) : region t G ∩ cell = region u G ∩ cell := by
  ext x; simp only [region, Set.mem_inter_iff, Set.mem_ofPred_eq]
  exact and_congr_left fun m => by rw [h x m]

theorem Carries.told {part : ℤ} {deep : ℕ} {tree : Tree} {sheets : Array (Option Sheet)} {v : ℝ} (h : Carries part deep tree sheets v) :
    Carries part deep (told tree sheets).1 (told tree sheets).2 v := by
  obtain ⟨G, m, a, e⟩ := h
  have k := fun t (ht : t ∈ cell) => told_spec (tree := tree) (cell_within ht) (a t ht)
  exact ⟨G, m, fun t ht => (k t ht).2, by rw [e, region_congr fun t ht => (k t ht).1]⟩

/-! ### Cuts -/

/-- A cell between the places `x` and `y` along the axis `a`. -/
theorem slab {a : ℕ} {x y : ℤ} {sheets : Array (Option Sheet)} {G : R3 → ℕ → Bool} (h : ∀ t ∈ cell, AllAt sheets (V3.at_ t) (G t))
    (m : ∀ i, MeasurableSet {x | G x i = true}) (hx : -one ≤ x) (hy : y ≤ one) (l : x < y) (e : 2 ∣ x + y) {part part' : ℤ} {deep deep' : ℕ}
    (r : (part' : ℝ) / 2 ^ deep' = part / 2 ^ deep * real ((y - x) / 2)) (tree : Tree) :
    Carries part' deep' tree (between a x y sheets)
      (part / 2 ^ deep * ((one : ℤ) * volume.real (region tree G ∩ {t | real x < t (axis a) ∧ t (axis a) ≤ real y} ∩ cell))) := by
  have o := one_pos
  have d2 : (2 : ℤ) ∣ y - x := by omega
  have em : ((x + y) / 2 : ℤ) = ((x : ℝ) + y) / 2 := by rw [Int.cast_div e (by norm_num)]; push_cast; rfl
  have er : ((y - x) / 2 : ℤ) = ((y : ℝ) - x) / 2 := by rw [Int.cast_div d2 (by norm_num)]; push_cast; rfl
  have em' : real ((x + y) / 2) = (real x + real y) / 2 := by unfold real; rw [em]; ring
  have er' : real ((y - x) / 2) = (real y - real x) / 2 := by unfold real; rw [er]; ring
  have x1 : -1 ≤ real x := by unfold real; rw [le_div_iff₀ o]; have : ((-one : ℤ) : ℝ) ≤ x := by exact_mod_cast hx
                              push_cast at this; linarith
  have y1 : real y ≤ 1 := by unfold real; rw [div_le_iff₀ o]; have : (y : ℝ) ≤ (one : ℤ) := by exact_mod_cast hy
                             linarith
  have xy : real x < real y := div_lt_div_of_pos_right (by exact_mod_cast l) o
  have r0 : 0 ≤ (y - x) / 2 := by omega
  have inside : |(x + y) / 2| + (y - x) / 2 ≤ one := by
    rcases abs_cases ((x + y) / 2) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> omega
  refine ⟨fun t => G (slide a (real ((x + y) / 2)) (real ((y - x) / 2)) t), fun i => ?_, fun t ht => ?_, ?_⟩
  · exact (slide_continuous a _ _).measurable (m i)
  · refine AllAt.moved r0 inside (cell_within ht) ?_
    rw [← at_slide]
    refine h _ (mem_cell.2 fun i => ?_)
    have := mem_cell.1 ht i
    unfold slide
    split_ifs
    · rw [em', er']; constructor <;> nlinarith
    · exact this
  · rw [slice a x1 y1 xy, r, er', em']
    have : region tree (fun t => G (slide a ((real x + real y) / 2) ((real y - real x) / 2) t)) =
      slide a ((real x + real y) / 2) ((real y - real x) / 2) ⁻¹' region tree G := rfl
    rw [this]; ring

/-! ### The bounds of a cell -/

theorem single_cuts {sheets : Array (Option Sheet)} {i : ℕ} {p : Poly} (h : single sheets i = some p) {G : R3 → ℕ → Bool}
    (k : ∀ t ∈ cell, AllAt sheets (V3.at_ t) (G t)) : p.Cuts {x | G x i = true} := fun t ht => by
  unfold single at h
  split at h
  · rename_i s e
    split_ifs at h with pl
    have pl : s.kind = .plain := by revert pl; cases s.kind <;> first | exact fun _ => rfl | exact fun h => by cases h
    obtain ⟨r, tells, near⟩ := k t ht i s e
    rw [List.head?_eq_getElem?] at h
    refine ⟨r 0, near 0 p h, ?_, ?_⟩
    · intro l
      have := tells (fun i => decide (r i < 0)) (fun i => decide (0 < r i)) (fun i l => of_decide_eq_true l) fun i l => of_decide_eq_true l
      simpa [pl, Kind.known, l, Known.Means] using this
    · intro l
      have := tells (fun i => decide (r i < 0)) (fun i => decide (0 < r i)) (fun i l => of_decide_eq_true l) fun i l => of_decide_eq_true l
      simpa [pl, Kind.known, l, l.le, not_lt.2 l.le, Known.Means] using this
  · cases h

theorem Part.and {S : Set R3} {q r : ℤ × ℤ} (h : Part S q) (k : Part S r) : Part S (max q.1 r.1, min q.2 r.2) :=
  ⟨by push_cast; exact max_le h.1 k.1, by push_cast; exact le_min h.2 k.2⟩

theorem mapM_some {α β : Type} {f : α → Option β} : ∀ {l : List α} {m : List β}, l.mapM f = some m → List.Forall₂ (fun a b => f a = some b) l m
  | [], m, h => by simp at h; subst h; exact .nil
  | a :: l, m, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨b, e, m, k, rfl⟩ := h
    exact .cons e (mapM_some k)

theorem measured_spec (D : DrawnSpec) {tree : Tree} {sheets : Array (Option Sheet)} {G : R3 → ℕ → Bool} (m : ∀ i, MeasurableSet {x | G x i = true})
    (k : ∀ t ∈ cell, AllAt sheets (V3.at_ t) (G t)) : Part (region tree G) (measured tree tree.used sheets).1 := by
  have whole : Part (region tree G) (shared (fun i => ((single sheets i).map Poly.share).getD (0, 8 * one)) tree) := by
    refine shared_spec m (fun i => ?_) tree
    cases e : single sheets i with
    | none => exact part_whole _
    | some p => exact share_spec (single_cuts e k)
  unfold measured
  dsimp only
  generalize aims _ = x
  obtain ⟨ax, steep⟩ := x
  dsimp only
  generalize e : (steep.bind fun a => (List.mapM (single sheets) tree.used).bind (drawn tree tree.used · a)) = found
  cases found with
  | none => exact whole
  | some y =>
    obtain ⟨b, ax'⟩ := y
    simp only [Option.bind_eq_some_iff] at e
    obtain ⟨a, -, l, el, ed⟩ := e
    exact (D ed m ((mapM_some el).imp fun _ _ h => single_cuts h k) fun i n => Tree.mem_used.2 n).and whole

/-! ### The cells that a cell is cut into -/

theorem Carries.within {part : ℤ} (hp : 0 ≤ part) {deep : ℕ} {tree : Tree} {sheets : Array (Option Sheet)} {v : ℝ} (h : Carries part deep tree sheets v) :
    0 ≤ v ∧ v ≤ over2 (8 * one * part) deep := by
  obtain ⟨G, -, -, e⟩ := h
  have b := scaled_bounds hp deep (part_whole (region tree G))
  rw [← e] at b
  refine ⟨?_, b.2⟩
  rw [e]
  exact mul_nonneg (div_nonneg (by exact_mod_cast hp) (by positivity)) (mul_nonneg one_pos.le measureReal_nonneg)

theorem settle_spec (D : DrawnSpec) : ∀ (fuel : ℕ) {part : ℤ} {deep : ℕ} {tree : Tree} {sheets : Array (Option Sheet)} {v : ℝ}, 0 ≤ part →
    Carries part deep tree sheets v → Splits (settle fuel part deep tree sheets) v
  | 0, part, deep, tree, sheets, v, hp, h => by
    have := h.within hp
    exact .one ⟨hp, by simpa using this.1, this.2, fun _ => h⟩
  | fuel + 1, part, deep, tree, sheets, v, hp, h => by
    have h := h.told
    unfold settle
    generalize told tree sheets = x at h ⊢
    obtain ⟨tree, now⟩ := x
    dsimp only at h ⊢
    split
    · -- Nothing is left to decide.
      rename_i x
      obtain ⟨G, -, -, e⟩ := h
      refine .one ⟨hp, ?_, ?_, fun n => absurd rfl n⟩
      · cases x
        · simp [under2, e, region, Tree.eval]
        · have b := scaled_bounds hp deep (S := region (.all true) G) (q := (8 * one, 8 * one)) (by simp [region, Tree.eval, Part, cell_real, mul_comm])
          rw [← e] at b; exact b.1
      · cases x
        · simp [over2, e, region, Tree.eval]
        · have b := scaled_bounds hp deep (S := region (.all true) G) (q := (8 * one, 8 * one)) (by simp [region, Tree.eval, Part, cell_real, mul_comm])
          rw [← e] at b; exact b.2
    · split
      · -- A plane cuts the cell in two.
        rename_i a t _
        obtain ⟨G, m, k, e⟩ := h
        generalize hn : t >>> (bits - 52) <<< (bits - 52) = near
        have dn : (2 ^ 48 : ℤ) ∣ near := by
          rw [← hn, Int.shiftLeft_eq]; exact Dvd.intro_left _ rfl
        have do_ : (2 ^ 48 : ℤ) ∣ one := by decide
        have ds : (2 ^ 48 : ℤ) ∣ sliver := by decide
        have o0 : 0 < one := by decide
        have s0 : 0 < sliver := by decide
        set x := max (-one) (min one (near - sliver)) with hx
        set y := max (-one) (min one (near + sliver)) with hy
        have dx : (2 ^ 48 : ℤ) ∣ x := by omega
        have dy : (2 ^ 48 : ℤ) ∣ y := by omega
        have x0 : -one ≤ x := by omega
        have xy : x ≤ y := by omega
        have y0 : y ≤ one := by omega
        have share : ∀ {x y : ℤ}, (2 ^ 48 : ℤ) ∣ x → (2 ^ 48 : ℤ) ∣ y → x ≤ y → 0 ≤ part * (((y - x) / 2) >>> (bits - 53)) ∧
            ((part * (((y - x) / 2) >>> (bits - 53)) : ℤ) : ℝ) / 2 ^ (deep + 53) = part / 2 ^ deep * real ((y - x) / 2) := by
          intro x y dx dy xy
          have d : (2 ^ 47 : ℤ) ∣ (y - x) / 2 := by omega
          have e : ((y - x) / 2) >>> (bits - 53) = (y - x) / 2 / 2 ^ 47 := by rw [Int.shiftRight_eq_div_pow]; rfl
          rw [e]
          obtain ⟨c, hc⟩ := d
          have c0 : 0 ≤ c := by omega
          rw [hc, Int.mul_ediv_cancel_left _ (by norm_num)]
          refine ⟨mul_nonneg hp c0, ?_⟩
          have : ((one : ℤ) : ℝ) = 2 ^ 100 := by norm_num [one, bits]
          unfold real; rw [this, pow_add]; push_cast; field_simp; norm_num
        have mr := region_measurable m tree
        have r1 : real (-one) = -1 := by unfold real; push_cast; rw [neg_div, div_self one_pos.ne']
        have mono : ∀ {x y : ℤ}, x ≤ y → real x ≤ real y := fun l => div_le_div_of_nonneg_right (by exact_mod_cast l) one_pos.le
        -- What a side of the plane holds.
        have side : ∀ {x y : ℤ}, (2 ^ 48 : ℤ) ∣ x → (2 ^ 48 : ℤ) ∣ y → -one ≤ x → x ≤ y → y ≤ one →
            Splits (if x < y then settle fuel (part * (((y - x) / 2) >>> (bits - 53))) (deep + 53) tree (between a x y now) else [])
              (part / 2 ^ deep * ((one : ℤ) * volume.real (region tree G ∩ {t | real x < t (axis a) ∧ t (axis a) ≤ real y} ∩ cell))) := by
          intro x y dx dy x0 xy y0
          split_ifs with l
          · exact settle_spec D fuel (share dx dy xy).1 (slab k m x0 y0 l (by omega) (share dx dy xy).2 tree)
          · obtain rfl : x = y := by omega
            have : {t : R3 | real x < t (axis a) ∧ t (axis a) ≤ real x} = ∅ := by ext t; simp
            rw [this]; simpa using Splits.nil
        have thin : Splits (if x < y then [⟨part * (((y - x) / 2) >>> (bits - 53)), deep + 53, .all false, #[], 0,
            over2 (8 * one * (part * (((y - x) / 2) >>> (bits - 53)))) (deep + 53), 3, 0⟩] else [])
              (part / 2 ^ deep * ((one : ℤ) * volume.real (region tree G ∩ {t | real x < t (axis a) ∧ t (axis a) ≤ real y} ∩ cell))) := by
          split_ifs with l
          · have c := Carries.within (share dx dy xy).1 (slab (a := a) k m x0 y0 l (by omega) (share dx dy xy).2 tree)
            exact .one ⟨(share dx dy xy).1, by simpa using c.1, c.2, fun n => absurd rfl n⟩
          · have e : x = y := by omega
            have : {t : R3 | real y < t (axis a) ∧ t (axis a) ≤ real y} = ∅ := by ext t; simp
            rw [e, this]; simpa using Splits.nil
        rw [← whole_slab a, ← r1, ← real_one, slabs a mr (mono (x0.trans xy)) (mono y0), slabs a mr (mono x0) (mono xy)] at e
        have all := ((side dy (by simpa using do_) (x0.trans xy) y0 le_rfl).append thin).append (side (by simpa using do_) dx le_rfl x0 (xy.trans y0))
        rw [e]
        convert all using 1
        ring
      · -- The cell is measured.
        obtain ⟨G, m, k, e⟩ := h
        have b := scaled_bounds hp deep (measured_spec D (tree := tree) m k)
        rw [← e] at b
        exact .one ⟨hp, b.1, b.2, fun _ => ⟨G, m, k, e⟩⟩

theorem next_spec (D : DrawnSpec) {c : Cell} {v : ℝ} (hp : 0 ≤ c.part) (h : Carries c.part c.deep c.tree c.sheets v) : Splits c.next v := by
  unfold Cell.next
  split_ifs
  · exact settle_spec D _ hp h
  obtain ⟨G, m, k, e⟩ := h
  dsimp only
  generalize hc : max (-3) (min 3 c.cut) = cut
  have c0 : -3 ≤ cut := by omega
  have c1 : cut ≤ 3 := by omega
  have o4 : one / 4 = 2 ^ 98 := by decide
  have o : one = 2 ^ 100 := by decide
  have or : ((one : ℤ) : ℝ) = 2 ^ 100 := by rw [o]; norm_num
  rw [o4]
  have r1 : real (-one) = -1 := by unfold real; push_cast; rw [neg_div, div_self one_pos.ne']
  have l0 : -one < cut * 2 ^ 98 := by omega
  have l1 : cut * 2 ^ 98 < one := by omega
  have mono : ∀ {x y : ℤ}, x ≤ y → real x ≤ real y := fun l => div_le_div_of_nonneg_right (by exact_mod_cast l) one_pos.le
  rw [← whole_slab c.axis, ← r1, ← real_one, slabs c.axis (region_measurable m c.tree) (mono l0.le) (mono l1.le), mul_add, mul_add] at e
  rw [e]
  refine .append (settle_spec D _ (mul_nonneg hp (by omega)) (slab k m le_rfl l1.le l0 (by omega) ?_ c.tree))
    (settle_spec D _ (mul_nonneg hp (by omega)) (slab k m l0.le le_rfl l1 (by omega) ?_ c.tree))
  · have : (cut * 2 ^ 98 - -one) / 2 = (cut + 4) * 2 ^ 97 := by omega
    unfold real; rw [this, or, pow_add]; push_cast; field_simp; ring
  · have : (one - cut * 2 ^ 98) / 2 = (4 - cut) * 2 ^ 97 := by omega
    unfold real; rw [this, or, pow_add]; push_cast; field_simp; ring

end Tight
end LeanKernel
