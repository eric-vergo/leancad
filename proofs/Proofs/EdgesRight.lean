import Proofs.PlaneEdges
import Proofs.Second

/-!
# The edges `chamferAll` cuts are the edges

`edgesRight`: what `PlaneEdges.edges` lists is `EdgesRight`, so `Spec.chamferAll` holds (`chamferAll_holds`).

* Each listed edge passed `isEdge`, which is `EdgeCheck` (`isEdge_iff`), so it is an edge (`edge_of_check`); its two
  unit vectors are square to it and point into the faces (`into_spec`): `listed_of`.
* Each edge lies on two of the planes (`plane_of_edge₁`), whose line the kernel cuts where the other planes cross it
  (`crossings`). Inside the edge is a point where only planes along the line are level (`uncrossed`); the kernel's
  piece around it (`piece_around`) has no crossing between, so each plane keeps its sign there (`affine_cell`), and
  `check_of_wedge` passes the piece: `found`.
-/

namespace LeanKernel.Solid.PlaneEdges

open Matrix Spec

/-- When a `mapM` succeeds, each output comes from an input, and each input gives an output. -/
theorem mapM_ok {α β ε : Type} {g : α → Except ε β} :
    ∀ {l : List α} {l' : List β}, l.mapM g = .ok l' →
      (∀ b ∈ l', ∃ a ∈ l, g a = .ok b) ∧ ∀ a ∈ l, ∃ b ∈ l', g a = .ok b
  | [], l', h => by
    simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at h
    subst h; simp
  | a :: l, l', h => by
    simp only [List.mapM_cons, bind, Except.bind] at h
    split at h
    · cases h
    rename_i b hb
    split at h
    · cases h
    rename_i m hm
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    obtain ⟨i1, i2⟩ := mapM_ok hm
    refine ⟨fun c hc => ?_, fun c hc => ?_⟩
    · rcases List.mem_cons.1 hc with rfl | hc
      · exact ⟨a, List.mem_cons_self, hb⟩
      · obtain ⟨x, hx, e⟩ := i1 c hc; exact ⟨x, List.mem_cons_of_mem _ hx, e⟩
    · rcases List.mem_cons.1 hc with rfl | hc
      · exact ⟨b, List.mem_cons_self, hb⟩
      · obtain ⟨x, hx, e⟩ := i2 c hc; exact ⟨x, List.mem_cons_of_mem _ hx, e⟩

/-- Across an edge along `e` between planes of normals `n` and `m`, `n × e` meets `m`. -/
theorem cross_meets {n m e : R3} (ne : n ⬝ᵥ e = 0) (me : m ⬝ᵥ e = 0) (cr : n ⨯₃ m ≠ 0) (e0 : e ≠ 0) :
    (n ⨯₃ e) ⬝ᵥ m ≠ 0 := by
  have t : (n ⨯₃ e) ⬝ᵥ m = -(e ⬝ᵥ (n ⨯₃ m)) := by
    simp only [cross_apply, vec3_dotProduct]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    ring
  rw [t, neg_ne_zero]
  intro z
  have k : e ⨯₃ (n ⨯₃ m) = 0 := by
    rw [cross_cross_eq_smul_sub_smul', dotProduct_comm e m, me, ne, zero_smul, zero_smul,
      sub_zero]
  have l := cross_dot_cross e (n ⨯₃ m) e (n ⨯₃ m)
  rw [k, zero_dotProduct, z, zero_mul, sub_zero] at l
  exact (mul_ne_zero (dot_self_pos e0).ne' (dot_self_pos cr).ne') l.symm

/-- The unit vector the kernel takes from an edge along `e` into the face of normal `n`, square to the edge and to
`n`, on the side away from the other face's normal `m`. -/
theorem into_spec {n m e i : P3} (hn : n.Fit) (hm : m.Fit) (he : e.Fit) (ne : pt n ⬝ᵥ pt e = 0)
    (me : pt m ⬝ᵥ pt e = 0) (n0 : pt n ≠ 0) (e0 : pt e ≠ 0) (cr : pt n ⨯₃ pt m ≠ 0)
    (h : into e n m = .ok i) :
    i.Fit ∧ pt i ⬝ᵥ pt i = 1 ∧ pt i ⬝ᵥ pt n = 0 ∧ pt i ⬝ᵥ pt e = 0 ∧ pt i ⬝ᵥ pt m < 0 := by
  set w := n.cross e
  have hw : w.Fit := fit_cross hn he
  have pw : pt w = pt n ⨯₃ pt e := pt_cross hn he
  have wm := cross_meets ne me cr e0
  -- `W`: `w`, turned away from `m`.
  set w' := if (w.dot m).sign > 0 then -w else w
  have hw' : w'.Fit := by simp only [w']; split_ifs; exacts [fit_neg3 hw, hw]
  have W : pt w' ⬝ᵥ pt w' = pt w ⬝ᵥ pt w ∧ pt w' ⬝ᵥ pt n = 0 ∧ pt w' ⬝ᵥ pt e = 0 ∧ pt w' ⬝ᵥ pt m < 0 := by
    have a : pt w ⬝ᵥ pt n = 0 := by rw [pw, dotProduct_comm]; exact dot_self_cross _ _
    have b : pt w ⬝ᵥ pt e = 0 := by rw [pw, dotProduct_comm]; exact dot_cross_self _ _
    have sg := sign_le (fit_dot hw hm)
    rw [val_dot hw hm] at sg
    simp only [w']
    split_ifs with c
    · rw [pt_neg]
      simp only [neg_dotProduct, dotProduct_neg, neg_neg, a, b, neg_zero, true_and, neg_neg_iff_pos]
      exact not_le.1 fun z => absurd (sg.2 z) (not_le.2 c)
    · refine ⟨rfl, a, b, lt_of_le_of_ne (sg.1 (not_lt.1 c)) (by rw [pw]; exact wm)⟩
  have ww : 0 < pt w ⬝ᵥ pt w := by
    rw [pw, cross_dot_cross, ne, dotProduct_comm (pt e) (pt n), ne, mul_zero, sub_zero]
    exact mul_pos (dot_self_pos n0) (dot_self_pos e0)
  simp only [into, bind, Except.bind] at h
  split at h
  · cases h
  rename_i r hr
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  obtain ⟨⟨rF, rv⟩, -⟩ := rootOf_eq (fit_dot hw' hw') hr
  obtain ⟨iF, iv⟩ := Surd.inv_spec rF
  rw [val_dot hw' hw', W.1] at rv
  have r0 : 0 < r.val := by rw [rv]; exact Real.sqrt_pos.2 ww
  have pi : pt (w'.smul r.inv) = r.val⁻¹ • pt w' := by rw [pt_smul iF hw', iv]
  refine ⟨fit_smul iF hw', ?_, ?_, ?_, ?_⟩
  · rw [pi, smul_dotProduct, dotProduct_smul, W.1, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← sq, inv_pow, rv,
      Real.sq_sqrt ww.le, inv_mul_cancel₀ ww.ne']
  · rw [pi, smul_dotProduct, W.2.1, smul_zero]
  · rw [pi, smul_dotProduct, W.2.2.1, smul_zero]
  · rw [pi, smul_dotProduct, smul_eq_mul]
    exact mul_neg_of_pos_of_neg (inv_pos.2 r0) W.2.2.2

theorem pairs_mem {α : Type} : ∀ {l : List α} {x : α × α}, x ∈ Brep.pairs l → x.1 ∈ l ∧ x.2 ∈ l
  | [], _, h => by simp [Brep.pairs] at h
  | a :: l, x, h => by
    simp only [Brep.pairs, List.mem_append, List.mem_map] at h
    rcases h with ⟨b, hb, rfl⟩ | h
    · exact ⟨List.mem_cons_self, List.mem_cons_of_mem _ hb⟩
    · exact (pairs_mem h).imp (List.mem_cons_of_mem _) (List.mem_cons_of_mem _)

/-- Keeping each member once keeps only members. -/
theorem once_mem {l : List Surd} : ∀ {acc : List Surd} {x : Surd},
    x ∈ l.foldl (fun l t => if l.any (· == t) then l else t :: l) acc → x ∈ acc ∨ x ∈ l := by
  induction l with
  | nil => intro acc x h; exact .inl h
  | cons a l ih =>
    intro acc x h
    rcases ih h with h | h
    · dsimp only at h
      split_ifs at h
      · exact .inl h
      · rcases List.mem_cons.1 h with rfl | h
        · exact .inr List.mem_cons_self
        · exact .inl h
    · exact .inr (List.mem_cons_of_mem _ h)

/-- The point the kernel takes on the line where two planes meet. -/
def base (a b : P3 × Surd) : P3 :=
  let dir := a.1.cross b.1
  ((b.1.cross dir).smul a.2 + (dir.cross a.1).smul b.2).smul (1 / dir.dot dir)

/-- Where the planes cross the line where `a` and `b` meet, with repeats. -/
def raw (planes : List (P3 × Surd)) (a b : P3 × Surd) : List Surd :=
  planes.filterMap fun (c, dc) =>
    let cd := c.dot (a.1.cross b.1)
    if cd.isZero then none else some ((dc - c.dot (base a b)) / cd)

/-- The crossings the kernel finds on the line where `a` and `b` meet. -/
def crossings (planes : List (P3 × Surd)) (a b : P3 × Surd) : List Surd :=
  (raw planes a b).foldl (fun l t => if l.any (· == t) then l else t :: l) []

theorem base_fit {a b : P3 × Surd} (ha : a.1.Fit ∧ a.2.Fit) (hb : b.1.Fit ∧ b.2.Fit) : (base a b).Fit := by
  have hd := fit_cross ha.1 hb.1
  exact fit_smul (Surd.div_spec (Surd.fit_ofRat 1) (fit_dot hd hd)).1
    (fit_add3 (fit_smul ha.2 (fit_cross hb.1 hd)) (fit_smul hb.2 (fit_cross hd ha.1)))

theorem crossings_fit {planes : List (P3 × Surd)} (hp : ∀ x ∈ planes, x.1.Fit ∧ x.2.Fit) {a b : P3 × Surd}
    (ha : a.1.Fit ∧ a.2.Fit) (hb : b.1.Fit ∧ b.2.Fit) : ∀ t ∈ crossings planes a b, t.Fit := by
  intro t ht
  rcases once_mem ht with h | h
  · simp at h
  simp only [raw, List.mem_filterMap] at h
  obtain ⟨⟨c, dc⟩, hc, e⟩ := h
  simp only [Option.ite_none_left_eq_some, Option.some.injEq] at e
  obtain ⟨-, rfl⟩ := e
  have hd := fit_cross ha.1 hb.1
  exact (Surd.div_spec (Surd.sub_fit (hp _ hc).2 (fit_dot (hp _ hc).1 (base_fit ha hb))).1
    (fit_dot (hp _ hc).1 hd)).1

theorem pieces_fit {planes : List (P3 × Surd)} (hp : ∀ x ∈ planes, x.1.Fit ∧ x.2.Fit) {a b : P3 × Surd}
    (ha : a.1.Fit ∧ a.2.Fit) (hb : b.1.Fit ∧ b.2.Fit) : ∀ pq ∈ pieces planes a b, pq.1.Fit ∧ pq.2.Fit := by
  have T := crossings_fit hp ha hb
  have f1 := Surd.fit_ofRat 1
  have B := base_fit ha hb
  have hd := fit_cross ha.1 hb.1
  have At : ∀ {t : Surd}, t.Fit → (base a b + (a.1.cross b.1).smul t).Fit := fun h => fit_add3 B (fit_smul h hd)
  intro pq hpq
  dsimp only [pieces] at hpq
  split_ifs at hpq
  · rw [List.mem_singleton] at hpq
    subst hpq
    exact ⟨B, At f1⟩
  · simp only [List.mem_append, List.mem_flatMap, List.mem_filterMap, Option.ite_none_right_eq_some,
      Option.some.injEq] at hpq
    rcases hpq with ⟨t, ht, t', ht', -, rfl⟩ | ⟨t, ht, h⟩
    · exact ⟨At (T t ht), At (T t' ht')⟩
    · rcases h with h | h <;> split_ifs at h <;> simp only [List.mem_singleton, List.not_mem_nil] at h
      · subst h; exact ⟨At (Surd.sub_fit (T t ht) f1).1, At (T t ht)⟩
      · subst h; exact ⟨At (T t ht), At (Surd.add_fit (T t ht) f1).1⟩

/-- Along a line, a plane's height `α + β x` keeps its sign on a piece `[t, t']` where no root lies strictly
between it and `τ`, and only a plane holding the whole line is level at `τ`. -/
theorem affine_cell {ts : List ℝ} {τ t t' α β : ℝ} (τts : τ ∉ ts) (tt : t < t')
    (H : ∀ u ∈ ts, (u < τ → u ≤ t) ∧ (τ < u → t' ≤ u)) (root : β = 0 ∨ -α / β ∈ ts) :
    (α + β * τ = 0 → α = 0 ∧ β = 0) ∧
    (α + β * τ ≠ 0 → ¬(α + β * t = 0 ∧ α + β * t' = 0) ∧ 0 ≤ (α + β * t) * (α + β * t') ∧
      SignType.sign ((α + β * t) + (α + β * t')) = SignType.sign (α + β * τ)) := by
  rcases root with b | hroot
  · subst b
    simp only [zero_mul, add_zero]
    refine ⟨fun h => ⟨h, by trivial⟩, fun h => ⟨fun k => h k.1, mul_self_nonneg α, ?_⟩⟩
    rcases lt_trichotomy α 0 with c | c | c
    · rw [_root_.sign_neg c, _root_.sign_neg (by linarith)]
    · exact absurd c h
    · rw [_root_.sign_pos c, _root_.sign_pos (by linarith)]
  · by_cases b : β = 0
    · subst b
      simp only [zero_mul, add_zero]
      refine ⟨fun h => ⟨h, by trivial⟩, fun h => ⟨fun k => h k.1, mul_self_nonneg α, ?_⟩⟩
      rcases lt_trichotomy α 0 with c | c | c
      · rw [_root_.sign_neg c, _root_.sign_neg (by linarith)]
      · exact absurd c h
      · rw [_root_.sign_pos c, _root_.sign_pos (by linarith)]
    set r := -α / β with hr
    have g : ∀ x, α + β * x = β * (x - r) := fun x => by rw [hr]; field_simp; ring
    have rτ : r ≠ τ := fun e => τts (e ▸ hroot)
    simp only [g]
    refine ⟨fun h => absurd (sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_left b)).symm rτ, fun _ => ?_⟩
    rcases lt_or_gt_of_ne rτ with c | c
    · have rt := (H r hroot).1 c
      refine ⟨fun k => b ?_, ?_, ?_⟩
      · rcases mul_eq_zero.1 k.2 with k | k
        · exact k
        · linarith
      · have : 0 ≤ (t - r) * (t' - r) := mul_nonneg (by linarith) (by linarith)
        nlinarith [mul_self_nonneg β]
      · rw [← mul_add, sign_mul, sign_mul, _root_.sign_pos (by linarith : 0 < t - r + (t' - r)),
          _root_.sign_pos (by linarith : 0 < τ - r)]
    · have rt := (H r hroot).2 c
      refine ⟨fun k => b ?_, ?_, ?_⟩
      · rcases mul_eq_zero.1 k.1 with k | k
        · exact k
        · linarith
      · have : 0 ≤ (t - r) * (t' - r) := mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
        nlinarith [mul_self_nonneg β]
      · rw [← mul_add, sign_mul, sign_mul, _root_.sign_neg (by linarith : t - r + (t' - r) < 0),
          _root_.sign_neg (by linarith : τ - r < 0)]

/-- The pieces of a line, from the parameters `ts` where it is crossed. -/
def piecesOf (ts : List Surd) (at_ : Surd → P3) (x₀ : P3) : List (P3 × P3) :=
  let between := ts.flatMap fun t => ts.filterMap fun t' =>
    if t.lt t' && ts.all (fun u => !(t.lt u && u.lt t')) then some (at_ t, at_ t') else none
  let ends := ts.flatMap fun t =>
    (if ts.all (fun u => !u.lt t) then [(at_ (t - 1), at_ t)] else []) ++
      (if ts.all (fun u => !t.lt u) then [(at_ t, at_ (t + 1))] else [])
  if ts.isEmpty then [(x₀, at_ 1)] else between ++ ends

theorem pieces_eq (planes : List (P3 × Surd)) (a b : P3 × Surd) :
    pieces planes a b = piecesOf (crossings planes a b) (fun t => base a b + (a.1.cross b.1).smul t) (base a b) :=
  rfl

/-- Around any parameter `τ` that is not a crossing, the kernel has a piece `[t, t']` with no crossing strictly
between it and `τ`. -/
theorem piece_around {ts : List Surd} (T : ∀ u ∈ ts, u.Fit) {at_ : Surd → P3} {x₀ : P3} {L : ℝ → R3}
    (hat : ∀ s, s.Fit → pt (at_ s) = L s.val) (h0 : pt x₀ = L 0) {τ : ℝ} (τts : τ ∉ ts.map Surd.val) :
    ∃ pq ∈ piecesOf ts at_ x₀, ∃ t t' : ℝ, t < t' ∧ pt pq.1 = L t ∧ pt pq.2 = L t' ∧
      ∀ u ∈ ts, (u.val < τ → u.val ≤ t) ∧ (τ < u.val → t' ≤ u.val) := by
  have f1 : (1 : Surd).Fit := Surd.fit_ofRat 1
  have lt : ∀ {u v : Surd}, u ∈ ts → v ∈ ts → (u.lt v = true ↔ u.val < v.val) := fun hu hv =>
    Surd.lt_spec (T _ hu) (T _ hv)
  have ne : ∀ u ∈ ts, u.val ≠ τ := fun u hu e => τts (List.mem_map.2 ⟨u, hu, e⟩)
  have fin : ∀ P : Surd → Prop, {u | u ∈ ts ∧ P u}.Finite := fun P =>
    (List.finite_toSet ts).subset fun u hu => hu.1
  unfold piecesOf
  dsimp only
  by_cases e : ts.isEmpty
  · refine ⟨_, by rw [ite_eq_left e]; exact List.mem_singleton_self _, 0, 1, one_pos, h0, ?_, ?_⟩
    · rw [hat 1 f1, one_val]
    · intro u hu; rw [List.isEmpty_iff.1 e] at hu; cases hu
  rw [ite_eq_right e]
  obtain ⟨w, hw⟩ := List.exists_mem_of_ne_nil ts (fun z => e (List.isEmpty_iff.2 z))
  by_cases below : ∃ u ∈ ts, u.val < τ
  · obtain ⟨t, ⟨ht, tτ⟩, tmax⟩ := Set.exists_max_image {u | u ∈ ts ∧ u.val < τ} Surd.val (fin _)
      (let ⟨u, hu, uτ⟩ := below; ⟨u, hu, uτ⟩)
    by_cases above : ∃ u ∈ ts, τ < u.val
    · obtain ⟨t', ⟨ht', τt'⟩, tmin⟩ := Set.exists_min_image {u | u ∈ ts ∧ τ < u.val} Surd.val (fin _)
        (let ⟨u, hu, uτ⟩ := above; ⟨u, hu, uτ⟩)
      refine ⟨(at_ t, at_ t'), List.mem_append.2 (.inl ?_), t.val, t'.val, by linarith, hat t (T t ht), hat t' (T t' ht'),
        fun u hu => ⟨fun c => tmax u ⟨hu, c⟩, fun c => tmin u ⟨hu, c⟩⟩⟩
      refine List.mem_flatMap.2 ⟨t, ht, List.mem_filterMap.2 ⟨t', ht', ?_⟩⟩
      rw [ite_eq_left]
      simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff]
      refine ⟨(lt ht ht').2 (by linarith), fun u hu => ?_⟩
      rw [← Bool.not_eq_true, ← Bool.not_eq_true, lt ht hu, lt hu ht']
      rcases lt_or_gt_of_ne (ne u hu) with c | c
      · exact .inl (not_lt.2 (tmax u ⟨hu, c⟩))
      · exact .inr (not_lt.2 (tmin u ⟨hu, c⟩))
    · push Not at above
      refine ⟨(at_ t, at_ (t + 1)), List.mem_append.2 <| .inr (List.mem_flatMap.2 ⟨t, ht, List.mem_append.2 (.inr ?_)⟩), t.val, t.val + 1,
        by linarith, hat t (T t ht), by rw [show pt (at_ (t + 1)) = _ from hat (t + 1) (Surd.add_fit (T t ht) f1).1, Surd.val_add, one_val], fun u hu =>
          ⟨fun c => tmax u ⟨hu, c⟩, fun c => absurd (above u hu) (not_le.2 c)⟩⟩
      rw [ite_eq_left]
      · exact List.mem_singleton_self _
      simp only [List.all_eq_true, Bool.not_eq_true']
      intro u hu
      rw [← Bool.not_eq_true, lt ht hu]
      rcases lt_or_gt_of_ne (ne u hu) with c | c
      · exact not_lt.2 (tmax u ⟨hu, c⟩)
      · exact absurd (above u hu) (not_le.2 c)
  · push Not at below
    obtain ⟨t', ⟨ht', -⟩, tmin⟩ := Set.exists_min_image {u | u ∈ ts ∧ True} Surd.val (fin _) ⟨w, hw, trivial⟩
    refine ⟨(at_ (t' - 1), at_ t'), List.mem_append.2 <| .inr (List.mem_flatMap.2 ⟨t', ht', List.mem_append.2 (.inl ?_)⟩), t'.val - 1,
      t'.val, by linarith, by rw [show pt (at_ (t' - 1)) = _ from hat (t' - 1) (Surd.sub_fit (T t' ht') f1).1, Surd.val_sub, one_val], hat t' (T t' ht'),
        fun u hu => ⟨fun c => absurd (below u hu) (not_le.2 c), fun _ => tmin u ⟨hu, trivial⟩⟩⟩
    rw [ite_eq_left]
    · exact List.mem_singleton_self _
    simp only [List.all_eq_true, Bool.not_eq_true']
    intro u hu
    rw [← Bool.not_eq_true, lt hu ht']
    exact not_lt.2 (tmin u ⟨hu, trivial⟩)

/-- Keeping each member once keeps a member of each value. -/
theorem once_keeps {l : List Surd} (hl : ∀ x ∈ l, x.Fit) : ∀ {acc : List Surd}, (∀ x ∈ acc, x.Fit) → ∀ {x : Surd},
    x ∈ acc ∨ x ∈ l → ∃ y ∈ l.foldl (fun l t => if l.any (· == t) then l else t :: l) acc, y.val = x.val := by
  induction l with
  | nil =>
    intro acc _ x h
    rcases h with h | h
    exacts [⟨x, h, rfl⟩, absurd h List.not_mem_nil]
  | cons a l ih =>
    intro acc hacc x h
    simp only [List.foldl_cons]
    have ha := hl a List.mem_cons_self
    have hl' := fun y hy => hl y (List.mem_cons_of_mem _ hy)
    by_cases c : acc.any (· == a) = true
    · rw [ite_eq_left c]
      rcases h with h | h
      · exact ih hl' hacc (.inl h)
      rcases List.mem_cons.1 h with rfl | h
      · obtain ⟨y, hy, e⟩ := List.any_eq_true.1 c
        obtain ⟨z, hz, ez⟩ := ih hl' hacc (.inl hy)
        exact ⟨z, hz, ez.trans ((Surd.beq_spec (hacc y hy) ha).1 e)⟩
      · exact ih hl' hacc (.inr h)
    · rw [ite_eq_right c]
      have hacc' : ∀ y ∈ a :: acc, y.Fit := fun y hy => (List.mem_cons.1 hy).elim (· ▸ ha) (hacc y)
      rcases h with h | h
      · exact ih hl' hacc' (.inl (List.mem_cons_of_mem _ h))
      rcases List.mem_cons.1 h with rfl | h
      · exact ih hl' hacc' (.inl List.mem_cons_self)
      · exact ih hl' hacc' (.inr h)

theorem planes_of {s : Solid} {planes : List (P3 × Surd)} (h : s.surfsOf.mapM planeOf = .ok planes) :
    (∀ f ∈ s.surfsOf, ∃ n d, f = .plane n d ∧ (n, d) ∈ planes) ∧ ∀ x ∈ planes, Surf.plane x.1 x.2 ∈ s.surfsOf := by
  obtain ⟨i1, i2⟩ := mapM_ok h
  refine ⟨fun f hf => ?_, fun x hx => ?_⟩
  · obtain ⟨b, hb, e⟩ := i2 f hf
    cases f
    case plane n d =>
      simp only [planeOf, pure, Except.pure, Except.ok.injEq] at e
      exact ⟨n, d, rfl, e ▸ hb⟩
    all_goals (simp only [planeOf] at e; cases e)
  · obtain ⟨f, hf, e⟩ := i1 x hx
    cases f
    case plane n d =>
      simp only [planeOf, pure, Except.pure, Except.ok.injEq] at e
      exact e ▸ hf
    all_goals (simp only [planeOf] at e; cases e)

theorem pairs_complete {α : Type} : ∀ {l : List α} {x y : α}, x ∈ l → y ∈ l → x ≠ y →
    (x, y) ∈ Brep.pairs l ∨ (y, x) ∈ Brep.pairs l
  | [], _, _, h, _, _ => absurd h List.not_mem_nil
  | a :: l, x, y, hx, hy, ne => by
    simp only [Brep.pairs]
    rcases List.mem_cons.1 hx with rfl | hx' <;> rcases List.mem_cons.1 hy with rfl | hy'
    · exact absurd rfl ne
    · exact .inl (List.mem_append.2 (.inl (List.mem_map.2 ⟨y, hy', rfl⟩)))
    · exact .inr (List.mem_append.2 (.inl (List.mem_map.2 ⟨x, hx', rfl⟩)))
    · rcases pairs_complete hx' hy' ne with h | h
      · exact .inl (List.mem_append.2 (.inr h))
      · exact .inr (List.mem_append.2 (.inr h))

/-- A point on two planes that meet is on their line through any other such point (Hawk, 6.1). -/
theorem on_line {A B x y : R3} (D0 : A ⨯₃ B ≠ 0) (ax : A ⬝ᵥ x = A ⬝ᵥ y) (bx : B ⬝ᵥ x = B ⬝ᵥ y) :
    x = y + ((A ⨯₃ B) ⬝ᵥ (x - y) / ((A ⨯₃ B) ⬝ᵥ (A ⨯₃ B))) • (A ⨯₃ B) := by
  set D := A ⨯₃ B
  have av : A ⬝ᵥ (x - y) = 0 := by rw [dotProduct_sub, ax, sub_self]
  have bv : B ⬝ᵥ (x - y) = 0 := by rw [dotProduct_sub, bx, sub_self]
  have k : D ⨯₃ (x - y) = 0 := by rw [cross_cross_eq_smul_sub_smul, av, bv, zero_smul, zero_smul, sub_zero]
  have k2 := cross_cross_eq_smul_sub_smul' D D (x - y)
  rw [k, map_zero] at k2
  have e : (D ⬝ᵥ D) • (x - y) = (D ⬝ᵥ (x - y)) • D := (sub_eq_zero.1 k2.symm).symm
  rw [div_eq_inv_mul, mul_smul, ← e, smul_smul, inv_mul_cancel₀ (dot_self_pos D0).ne', one_smul]
  abel

theorem pt_base {a b : P3 × Surd} (ha : a.1.Fit ∧ a.2.Fit) (hb : b.1.Fit ∧ b.2.Fit) :
    pt (base a b) = (1 / ((pt a.1 ⨯₃ pt b.1) ⬝ᵥ (pt a.1 ⨯₃ pt b.1))) •
      (a.2.val • (pt b.1 ⨯₃ (pt a.1 ⨯₃ pt b.1)) + b.2.val • ((pt a.1 ⨯₃ pt b.1) ⨯₃ pt a.1)) := by
  have hd := fit_cross ha.1 hb.1
  have f1 : (1 : Surd).Fit := Surd.fit_ofRat 1
  have q := Surd.div_spec f1 (fit_dot hd hd)
  unfold base
  rw [pt_smul q.1 (fit_add3 (fit_smul ha.2 (fit_cross hb.1 hd)) (fit_smul hb.2 (fit_cross hd ha.1))), q.2, one_val,
    val_dot hd hd, pt_add, pt_smul ha.2 (fit_cross hb.1 hd), pt_smul hb.2 (fit_cross hd ha.1), pt_cross hb.1 hd,
    pt_cross hd ha.1, pt_cross ha.1 hb.1]

/-- The base point is on both planes, and the line's direction along both. -/
theorem base_on {a b : P3 × Surd} (ha : a.1.Fit ∧ a.2.Fit) (hb : b.1.Fit ∧ b.2.Fit)
    (D0 : pt a.1 ⨯₃ pt b.1 ≠ 0) (x : ℝ) :
    pt a.1 ⬝ᵥ (pt (base a b) + x • (pt a.1 ⨯₃ pt b.1)) = a.2.val ∧
      pt b.1 ⬝ᵥ (pt (base a b) + x • (pt a.1 ⨯₃ pt b.1)) = b.2.val := by
  have dd := (dot_self_pos D0).ne'
  have t1 : pt a.1 ⬝ᵥ pt b.1 ⨯₃ (pt a.1 ⨯₃ pt b.1) = (pt a.1 ⨯₃ pt b.1) ⬝ᵥ (pt a.1 ⨯₃ pt b.1) := by
    rw [triple_product_permutation, triple_product_permutation]
  have t2 : pt b.1 ⬝ᵥ (pt a.1 ⨯₃ pt b.1) ⨯₃ pt a.1 = (pt a.1 ⨯₃ pt b.1) ⬝ᵥ (pt a.1 ⨯₃ pt b.1) := by
    rw [triple_product_permutation]
  rw [pt_base ha hb]
  simp only [dotProduct_add, dotProduct_smul, smul_eq_mul, t1, t2, dot_cross_self, dot_self_cross]
  constructor <;> field_simp <;> ring

theorem raw_fit {planes : List (P3 × Surd)} (hp : ∀ x ∈ planes, x.1.Fit ∧ x.2.Fit) {a b : P3 × Surd}
    (ha : a.1.Fit ∧ a.2.Fit) (hb : b.1.Fit ∧ b.2.Fit) : ∀ x ∈ raw planes a b, x.Fit := by
  intro x hx
  simp only [raw, List.mem_filterMap, Option.ite_none_left_eq_some, Option.some.injEq] at hx
  obtain ⟨c, hc, -, rfl⟩ := hx
  exact (Surd.div_spec (Surd.sub_fit (hp _ hc).2 (fit_dot (hp _ hc).1 (base_fit ha hb))).1
    (fit_dot (hp _ hc).1 (fit_cross ha.1 hb.1))).1

/-- Each crossing is where one of the planes, not along the line, crosses it. -/
theorem crossing_val {planes : List (P3 × Surd)} (hp : ∀ x ∈ planes, x.1.Fit ∧ x.2.Fit) {a b : P3 × Surd}
    (ha : a.1.Fit ∧ a.2.Fit) (hb : b.1.Fit ∧ b.2.Fit) {u : Surd} (hu : u ∈ crossings planes a b) :
    ∃ c ∈ planes, pt c.1 ⬝ᵥ (pt a.1 ⨯₃ pt b.1) ≠ 0 ∧
      u.val = (c.2.val - pt c.1 ⬝ᵥ pt (base a b)) / (pt c.1 ⬝ᵥ (pt a.1 ⨯₃ pt b.1)) := by
  rcases once_mem hu with h | h
  · simp at h
  simp only [raw, List.mem_filterMap, Option.ite_none_left_eq_some, Option.some.injEq] at h
  obtain ⟨c, hc, z, rfl⟩ := h
  have hd := fit_cross ha.1 hb.1
  have cd := fit_dot (hp _ hc).1 hd
  rw [Surd.isZero_spec cd, val_dot (hp _ hc).1 hd, pt_cross ha.1 hb.1] at z
  refine ⟨c, hc, z, ?_⟩
  have cb := fit_dot (hp _ hc).1 (base_fit ha hb)
  rw [(Surd.div_spec (Surd.sub_fit (hp _ hc).2 cb).1 cd).2, Surd.val_sub, val_dot (hp _ hc).1 (base_fit ha hb),
    val_dot (hp _ hc).1 hd, pt_cross ha.1 hb.1]

/-- Each plane not along the line crosses it at one of the crossings. -/
theorem crossing_mem {planes : List (P3 × Surd)} (hp : ∀ x ∈ planes, x.1.Fit ∧ x.2.Fit) {a b : P3 × Surd}
    (ha : a.1.Fit ∧ a.2.Fit) (hb : b.1.Fit ∧ b.2.Fit) {c : P3 × Surd} (hc : c ∈ planes)
    (z : pt c.1 ⬝ᵥ (pt a.1 ⨯₃ pt b.1) ≠ 0) : ∃ u ∈ crossings planes a b,
      u.val = (c.2.val - pt c.1 ⬝ᵥ pt (base a b)) / (pt c.1 ⬝ᵥ (pt a.1 ⨯₃ pt b.1)) := by
  have hd := fit_cross ha.1 hb.1
  have cd := fit_dot (hp _ hc).1 hd
  have cb := fit_dot (hp _ hc).1 (base_fit ha hb)
  have mem : (c.2 - c.1.dot (base a b)) / c.1.dot (a.1.cross b.1) ∈ raw planes a b := by
    simp only [raw, List.mem_filterMap, Option.ite_none_left_eq_some, Option.some.injEq]
    refine ⟨c, hc, ?_, rfl⟩
    rw [Surd.isZero_spec cd, val_dot (hp _ hc).1 hd, pt_cross ha.1 hb.1]
    exact z
  obtain ⟨u, hu, e⟩ := once_keeps (raw_fit hp ha hb) (fun x hx => absurd hx List.not_mem_nil) (.inr mem)
  refine ⟨u, hu, ?_⟩
  rw [e, (Surd.div_spec (Surd.sub_fit (hp _ hc).2 cb).1 cd).2, Surd.val_sub, val_dot (hp _ hc).1 (base_fit ha hb),
    val_dot (hp _ hc).1 hd, pt_cross ha.1 hb.1]

theorem wedge_scale {n₁ n₂ : R3} {d₁ d₂ k₁ k₂ : ℝ} (k1 : 0 < k₁) (k2 : 0 < k₂) (convex : Bool) :
    Spec.wedge (k₁ • n₁) (k₂ • n₂) (k₁ * d₁) (k₂ * d₂) convex = Spec.wedge n₁ n₂ d₁ d₂ convex := by
  have e : ∀ {k d : ℝ} {n x : R3}, 0 < k → (dot (k • n) x ≤ k * d ↔ dot n x ≤ d) := fun k0 => by
    rw [dot_def, smul_dotProduct, smul_eq_mul, mul_le_mul_iff_right₀ k0, dot_def]
  unfold Spec.wedge
  cases convex <;> simp only [Bool.false_eq_true, ↓reduceIte, e k1, e k2]

theorem cross_smul_smul (a b : ℝ) (x y : R3) : Spec.cross (a • x) (b • y) = (a * b) • Spec.cross x y := by
  unfold Spec.cross
  ext i
  fin_cases i <;> simp <;> ring

/-- Every convex edge of the solid on the planes `a` and `b` passes the kernel's check on a piece of their line,
with the planes turned to face as the edge's faces do. -/
theorem found {s : Solid} (hs : s.Fit) {planes : List (P3 × Surd)} (hP : s.surfsOf.mapM planeOf = .ok planes)
    {a b : P3 × Surd} (hab : (a, b) ∈ Brep.pairs planes) {p q n₁ n₂ : R3} {d₁ d₂ : ℝ}
    (E : Spec.Edge s p q n₁ n₂ d₁ d₂ true) {c₁ c₂ : ℝ} (c₁0 : c₁ ≠ 0) (c₂0 : c₂ ≠ 0)
    (hA : pt a.1 = c₁ • n₁) (hB : pt b.1 = c₂ • n₂) (hdA : a.2.val = c₁ * d₁) (hdB : b.2.val = c₂ * d₂) :
    ∃ T ∈ tries planes, isEdge s T.1 T.2.1 T.2.2.1 T.2.2.2.1 T.2.2.2.2.1 T.2.2.2.2.2 true = true ∧
      pt T.2.2.1 = |c₁| • n₁ ∧ pt T.2.2.2.1 = |c₂| • n₂ ∧ T.2.2.2.2.1.val = |c₁| * d₁ ∧
        T.2.2.2.2.2.val = |c₂| * d₂ := by
  obtain ⟨pf, pin⟩ := planes_of hP
  have F := surfs_fit hs
  have hp : ∀ x ∈ planes, x.1.Fit ∧ x.2.Fit := fun x hx => F _ (pin x hx)
  have ha := hp a (pairs_mem hab).1
  have hb := hp b (pairs_mem hab).2
  have ⟨pq, cr, h1p, h2p, h1q, h2q, near⟩ := E
  rw [dot_def] at h1p h2p h1q h2q
  have k1 : 0 < |c₁| := abs_pos.2 c₁0
  have k2 : 0 < |c₂| := abs_pos.2 c₂0
  set D := pt a.1 ⨯₃ pt b.1 with hD
  have D0 : D ≠ 0 := by
    rw [hD, hA, hB, cross_apply]
    change Spec.cross (c₁ • n₁) (c₂ • n₂) ≠ 0
    rw [cross_smul_smul]
    exact smul_ne_zero (mul_ne_zero c₁0 c₂0) cr
  obtain ⟨L, hL⟩ : ∃ L : ℝ → R3, ∀ x, L x = pt (base a b) + x • D := ⟨_, fun _ => rfl⟩
  have nL : ∀ x, n₁ ⬝ᵥ L x = d₁ ∧ n₂ ⬝ᵥ L x = d₂ := fun x => by
    have := base_on ha hb D0 x
    rw [← hL, hA, hB, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul, hdA, hdB] at this
    exact ⟨mul_left_cancel₀ c₁0 this.1, mul_left_cancel₀ c₂0 this.2⟩
  have onP : ∀ {x : R3}, n₁ ⬝ᵥ x = d₁ → n₂ ⬝ᵥ x = d₂ → ∃ τ, x = L τ := fun {x} e1 e2 => by
    have b1 := (nL 0).1
    have b2 := (nL 0).2
    rw [hL, zero_smul, add_zero] at b1 b2
    refine ⟨_, (on_line D0 ?_ ?_).trans (hL _).symm⟩
    · rw [hA, smul_dotProduct, smul_dotProduct, e1, b1]
    · rw [hB, smul_dotProduct, smul_dotProduct, e2, b2]
  obtain ⟨τp, rfl⟩ := onP h1p h2p
  obtain ⟨τq, rfl⟩ := onP h1q h2q
  have Lsub : ∀ x y, L y - L x = (y - x) • D := fun x y => by rw [hL, hL, sub_smul]; abel
  have τne : τp ≠ τq := fun e => pq (by rw [e])
  -- Along the line, each plane's height is affine, and where it is not constant it is zero at a crossing.
  have aff : ∀ f ∈ s.surfsOf, ∃ α β : ℝ, (∀ x, LeanKernel.lin f (L x) = α + β * x) ∧
      LeanKernel.normalOf f ⬝ᵥ D = β ∧ (β = 0 ∨ -α / β ∈ (crossings planes a b).map Surd.val) := by
    intro f hf
    obtain ⟨n, d, rfl, hnd⟩ := pf f hf
    refine ⟨pt n ⬝ᵥ pt (base a b) - d.val, pt n ⬝ᵥ D, fun x => ?_, rfl, ?_⟩
    · simp only [LeanKernel.lin, hL, dot_def, dotProduct_add, dotProduct_smul, smul_eq_mul]
      ring
    · by_cases z : pt n ⬝ᵥ D = 0
      · exact .inl z
      · obtain ⟨u, hu, e⟩ := crossing_mem hp ha hb hnd z
        refine .inr (List.mem_map.2 ⟨u, hu, ?_⟩)
        rw [e, neg_sub]
  -- A point inside the edge where only the planes along the line are level.
  obtain ⟨t₀, ht₀, hun⟩ := uncrossed s.surfsOf (L τp) (L τq)
  have hm : (1 - t₀) • L τp + t₀ • L τq = L ((1 - t₀) * τp + t₀ * τq) := by
    rw [hL, hL, hL]
    module
  generalize (1 - t₀) * τp + t₀ * τq = τ at hm
  have mseg : L τ ∈ openSegment ℝ (L τp) (L τq) := ⟨1 - t₀, t₀, by linarith [ht₀.2], ht₀.1, by ring, hm⟩
  have τts : τ ∉ (crossings planes a b).map Surd.val := by
    intro h
    obtain ⟨u, hu, e⟩ := List.mem_map.1 h
    obtain ⟨c, hc, z, uv⟩ := crossing_val hp ha hb hu
    have hf := pin c hc
    obtain ⟨α, β, g, hβ, -⟩ := aff _ hf
    have g0 : LeanKernel.lin (Surf.plane c.1 c.2) (L τ) = 0 := by
      simp only [LeanKernel.lin, hL, dot_def, dotProduct_add, dotProduct_smul, smul_eq_mul]
      rw [← e, uv]
      field_simp
      ring
    refine hun _ hf (fun ⟨z1, z2⟩ => z ?_) (hm ▸ g0)
    rw [g] at z1 z2
    have : β * (τp - τq) = 0 := by linarith
    exact hβ.trans ((mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 τne))
  -- The kernel's piece of the line around that point.
  have hat : ∀ u : Surd, u.Fit → pt (base a b + (a.1.cross b.1).smul u) = L u.val := fun u hu => by
    rw [pt_add, pt_smul hu (fit_cross ha.1 hb.1), pt_cross ha.1 hb.1, hL]
  have h0 : pt (base a b) = L 0 := by rw [hL, zero_smul, add_zero]
  obtain ⟨⟨P, Q⟩, hPQ, t, t', tt, hP1, hP2, H⟩ := piece_around (crossings_fit hp ha hb) hat h0 τts
  rw [← pieces_eq] at hPQ
  dsimp only at hP1 hP2
  have H' : ∀ u ∈ (crossings planes a b).map Surd.val, (u < τ → u ≤ t) ∧ (τ < u → t' ≤ u) := by
    intro u hu
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hu
    exact H v hv
  have cell : ∀ f ∈ s.surfsOf,
      (LeanKernel.lin f (L τ) = 0 → ∀ x, LeanKernel.lin f (L x) = 0 ∧ LeanKernel.normalOf f ⬝ᵥ D = 0) ∧
      (LeanKernel.lin f (L τ) ≠ 0 → ¬(LeanKernel.lin f (L t) = 0 ∧ LeanKernel.lin f (L t') = 0) ∧
        0 ≤ LeanKernel.lin f (L t) * LeanKernel.lin f (L t') ∧
        SignType.sign (LeanKernel.lin f (L t) + LeanKernel.lin f (L t')) = SignType.sign (LeanKernel.lin f (L τ))) := by
    intro f hf
    obtain ⟨α, β, g, hβ, root⟩ := aff f hf
    have A := affine_cell τts tt H' root
    simp only [g]
    refine ⟨fun h x => ?_, A.2⟩
    obtain ⟨a0, b0⟩ := A.1 h
    exact ⟨by rw [a0, b0]; ring, hβ.trans b0⟩
  -- The planes turned to face as the edge's faces do.
  have sgn : ∀ {c : ℝ}, c ≠ 0 → ∃ σ : Surd, σ ∈ [(1 : Surd), -1] ∧ σ.Fit ∧ σ.val * c = |c| := by
    intro c c0
    rcases lt_or_gt_of_ne c0 with h | h
    · exact ⟨-1, by simp, (Surd.neg_fit (Surd.fit_ofRat 1)).1, by rw [Surd.val_neg, one_val, abs_of_neg h]; ring⟩
    · exact ⟨1, by simp, Surd.fit_ofRat 1, by rw [one_val, abs_of_pos h, one_mul]⟩
  obtain ⟨σ, hσ, σF, σv⟩ := sgn c₁0
  obtain ⟨ρ, hρ, ρF, ρv⟩ := sgn c₂0
  have N1 : pt (a.1.smul σ) = |c₁| • n₁ := by rw [pt_smul σF ha.1, hA, smul_smul, σv]
  have N2 : pt (b.1.smul ρ) = |c₂| • n₂ := by rw [pt_smul ρF hb.1, hB, smul_smul, ρv]
  have V1 : (σ * a.2).val = |c₁| * d₁ := by rw [Surd.val_mul σF.real ha.2.real, hdA, ← mul_assoc, σv]
  have V2 : (ρ * b.2).val = |c₂| * d₂ := by rw [Surd.val_mul ρF.real hb.2.real, hdB, ← mul_assoc, ρv]
  refine ⟨(P, Q, a.1.smul σ, b.1.smul ρ, σ * a.2, ρ * b.2), ?_, ?_, N1, N2, V1, V2⟩
  · unfold tries
    refine List.mem_flatMap.2 ⟨(a, b), hab, ?_⟩
    have hz : ¬zero (a.1.cross b.1) = true := by
      rw [zero_iff (fit_cross ha.1 hb.1), pt_cross ha.1 hb.1]
      exact D0
    dsimp only
    rw [ite_eq_right hz]
    refine List.mem_flatMap.2 ⟨(P, Q), hPQ, List.mem_map.2 ⟨(σ, ρ), ?_, rfl⟩⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hσ hρ ⊢
    rcases hσ with rfl | rfl <;> rcases hρ with rfl | rfl <;> simp
  · have PF := (pieces_fit hp ha hb _ hPQ).1
    have QF := (pieces_fit hp ha hb _ hPQ).2
    have n1F := fit_smul σF ha.1
    have n2F := fit_smul ρF hb.1
    refine (isEdge_iff hs true PF QF n1F n2F (Surd.mul_fit σF ha.2).1 (Surd.mul_fit ρF hb.2).1).2 ?_
    have VL := viewLines_of hs PF QF n1F n2F
    rw [hP1, hP2, N1, N2] at VL
    dsimp only
    rw [hP1, hP2, N1, N2, V1, V2]
    have Ltt : L t ≠ L t' := fun e => by
      have := Lsub t t'
      rw [e, sub_self] at this
      exact smul_ne_zero (sub_ne_zero.2 (ne_of_gt tt)) D0 this.symm
    have nN : ∀ x, dot (|c₁| • n₁) (L x) = |c₁| * d₁ ∧ dot (|c₂| • n₂) (L x) = |c₂| * d₂ := fun x => by
      rw [dot_def, dot_def, smul_dotProduct, smul_dotProduct, (nL x).1, (nL x).2, smul_eq_mul, smul_eq_mul]
      exact ⟨rfl, rfl⟩
    have crN : Spec.cross (|c₁| • n₁) (|c₂| • n₂) ≠ 0 := by
      rw [cross_smul_smul]
      exact smul_ne_zero (mul_ne_zero k1.ne' k2.ne') cr
    refine check_of_wedge ⟨fun f hf => let ⟨n, d, e, _⟩ := pf f hf; ⟨n, d, e⟩, Ltt, crN, (nN t).1, (nN t).2,
      (nN t').1, (nN t').2, fun f hf h => ?_⟩ VL (m := L τ) (nN τ).1 (nN τ).2 (fun f hf h => ?_)
      (fun f hf w => ?_) ?_
    · by_cases z : LeanKernel.lin f (L τ) = 0
      · exact absurd ⟨((cell f hf).1 z t).1, ((cell f hf).1 z t').1⟩ h
      · exact ((cell f hf).2 z).2.1
    · rw [Lsub, dot_def, dotProduct_smul, ((cell f hf).1 h t).2, smul_zero]
    · unfold sideM sideOn
      by_cases z : LeanKernel.lin f (L τ) = 0
      · have := (cell f hf).1 z
        rw [ite_eq_left z, ite_eq_left ⟨(this t).1, (this t').1⟩]
      · have := (cell f hf).2 z
        rw [ite_eq_right z, ite_eq_right this.1, this.2.2]
    · obtain ⟨ε, ε0, hε⟩ := near _ mseg
      exact ⟨ε, ε0, fun x hx => by rw [wedge_scale k1 k2]; exact hε x hx⟩

theorem tries_fit {planes : List (P3 × Surd)} (hp : ∀ x ∈ planes, x.1.Fit ∧ x.2.Fit) :
    ∀ T ∈ tries planes, T.1.Fit ∧ T.2.1.Fit ∧ T.2.2.1.Fit ∧ T.2.2.2.1.Fit ∧ T.2.2.2.2.1.Fit ∧ T.2.2.2.2.2.Fit := by
  intro T hT
  unfold tries at hT
  obtain ⟨⟨a, b⟩, hab, hT⟩ := List.mem_flatMap.1 hT
  have ha := hp a (pairs_mem hab).1
  have hb := hp b (pairs_mem hab).2
  dsimp only at hT
  split_ifs at hT
  · cases hT
  obtain ⟨⟨P, Q⟩, hPQ, hT⟩ := List.mem_flatMap.1 hT
  obtain ⟨⟨σ, ρ⟩, hσρ, rfl⟩ := List.mem_map.1 hT
  have hs : σ.Fit ∧ ρ.Fit := by
    have f1 : (1 : Surd).Fit := Surd.fit_ofRat 1
    have g1 : (-1 : Surd).Fit := (Surd.neg_fit f1).1
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hσρ
    rcases hσρ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨by assumption, by assumption⟩
  have PQ := pieces_fit hp ha hb _ hPQ
  exact ⟨PQ.1, PQ.2, fit_smul hs.1 ha.1, fit_smul hs.2 hb.1, (Surd.mul_fit hs.1 ha.2).1, (Surd.mul_fit hs.2 hb.2).1⟩

/-- What passes the kernel's check, with its two unit vectors into the faces, is a listed edge. -/
theorem listed_of {s : Solid} (hs : s.Fit) {P Q N₁ N₂ i j : P3} {e₁ e₂ : Surd} (hP : P.Fit) (hQ : Q.Fit)
    (h1 : N₁.Fit) (h2 : N₂.Fit) (k1 : e₁.Fit) (k2 : e₂.Fit) (h : isEdge s P Q N₁ N₂ e₁ e₂ true = true)
    (hi : into (Q - P) N₁ N₂ = .ok i) (hj : into (Q - P) N₂ N₁ = .ok j) :
    i.Fit ∧ j.Fit ∧ Listed s (P, Q, i, j) (pt N₁) (pt N₂) e₁.val e₂.val := by
  have SE := edge_of_check ((isEdge_iff hs true hP hQ h1 h2 k1 k2).1 h)
  have ⟨pq, cr, a1, a2, b1, b2, _⟩ := SE
  have he := fit_sub3 hQ hP
  have cr' : pt N₁ ⨯₃ pt N₂ ≠ 0 := by rw [cross_apply]; exact cr
  have cr'' : pt N₂ ⨯₃ pt N₁ ≠ 0 := by rw [← cross_anticomm, neg_ne_zero]; exact cr'
  have n1 : pt N₁ ≠ 0 := fun z => cr' (by rw [z, map_zero, LinearMap.zero_apply])
  have n2 : pt N₂ ≠ 0 := fun z => cr'' (by rw [z, map_zero, LinearMap.zero_apply])
  have e0 : pt (Q - P) ≠ 0 := by rw [pt_sub]; exact sub_ne_zero.2 (Ne.symm pq)
  have o1 : pt N₁ ⬝ᵥ pt (Q - P) = 0 := by rw [pt_sub]; exact perp_of_on a1 b1
  have o2 : pt N₂ ⬝ᵥ pt (Q - P) = 0 := by rw [pt_sub]; exact perp_of_on a2 b2
  obtain ⟨iF, ii, i1, ie, i2⟩ := into_spec h1 h2 he o1 o2 n1 e0 cr' hi
  obtain ⟨jF, jj, j2, je, j1⟩ := into_spec h2 h1 he o2 o1 n2 e0 cr'' hj
  rw [pt_sub] at ie je
  exact ⟨iF, jF, SE, ii, i1, ie, i2, jj, j2, je, j1⟩

/-- The edges `PlaneEdges.edges` gives are right. -/
theorem edgesRight {s : Solid} (hs : s.Fit) {es : List (P3 × P3 × P3 × P3)} (h : edges s = .ok es) :
    EdgesRight s es := by
  simp only [edges, bind, Except.bind] at h
  split at h
  · cases h
  rename_i planes hP
  split at h
  · cases h
  obtain ⟨pf, pin⟩ := planes_of hP
  have F := surfs_fit hs
  have hp : ∀ x ∈ planes, x.1.Fit ∧ x.2.Fit := fun x hx => F _ (pin x hx)
  obtain ⟨o1, o2⟩ := mapM_ok h
  -- What one passing try gives.
  have out : ∀ T ∈ tries planes, isEdge s T.1 T.2.1 T.2.2.1 T.2.2.2.1 T.2.2.2.2.1 T.2.2.2.2.2 true = true →
      ∀ E, (do return (T.1, T.2.1, ← into (T.2.1 - T.1) T.2.2.1 T.2.2.2.1,
        ← into (T.2.1 - T.1) T.2.2.2.1 T.2.2.1) : Res _) = .ok E →
      E.1.Fit ∧ E.2.1.Fit ∧ E.2.2.1.Fit ∧ E.2.2.2.Fit ∧
        Listed s E (pt T.2.2.1) (pt T.2.2.2.1) T.2.2.2.2.1.val T.2.2.2.2.2.val := by
    intro T hT ok E hE
    obtain ⟨P, Q, N₁, N₂, e₁, e₂⟩ := T
    have ⟨PF, QF, n1, n2, k1, k2⟩ := tries_fit hp _ hT
    simp only [bind, Except.bind, pure, Except.pure] at hE
    split at hE
    · cases hE
    rename_i i hi
    split at hE
    · cases hE
    rename_i j hj
    cases hE
    obtain ⟨iF, jF, L⟩ := listed_of hs PF QF n1 n2 k1 k2 ok hi hj
    exact ⟨PF, QF, iF, jF, L⟩
  refine ⟨fun E hE => ?_, fun p q n₁ n₂ d₁ d₂ e => ?_⟩
  · obtain ⟨T, hT, hE⟩ := o1 E hE
    obtain ⟨hT, ok⟩ := List.mem_filter.1 hT
    obtain ⟨P, Q, N₁, N₂, e₁, e₂⟩ := T
    have ⟨a, b, c, d, L⟩ := out _ hT ok E hE
    exact ⟨a, b, c, d, _, _, _, _, L⟩
  · have flat : s.Flat := fun f hf => let ⟨n, d, e, _⟩ := pf f hf; ⟨n, d, e⟩
    have plane : ∀ {n₁ n₂ : R3} {d₁ d₂ : ℝ}, Spec.Edge s p q n₁ n₂ d₁ d₂ true →
        ∃ A ∈ planes, ∃ c : ℝ, c ≠ 0 ∧ pt A.1 = c • n₁ ∧ A.2.val = c * d₁ := fun {n₁ n₂ d₁ d₂} e => by
      obtain ⟨f, hf, lp, -, c, c0, hc⟩ := plane_of_edge₁ flat e
      obtain ⟨n, d, rfl, hnd⟩ := pf f hf
      refine ⟨(n, d), hnd, c, c0, hc, ?_⟩
      have h1 := e.2.2.1
      simp only [LeanKernel.lin, LeanKernel.normalOf] at lp hc
      rw [hc, dot_def, smul_dotProduct, ← dot_def, h1, smul_eq_mul, sub_eq_zero] at lp
      exact lp.symm
    obtain ⟨A, hA, c₁, c₁0, eA, dA⟩ := plane e
    obtain ⟨B, hB, c₂, c₂0, eB, dB⟩ := plane (edge_swap e)
    have AB : A ≠ B := by
      rintro rfl
      apply e.2.1
      have : (c₁ * c₂) • Spec.cross n₁ n₂ = (c₂ * c₂) • Spec.cross n₂ n₂ := by
        rw [← cross_smul_smul, ← cross_smul_smul, ← eA, ← eB, eA]
      have z : Spec.cross n₂ n₂ = 0 := by unfold Spec.cross; ext i; fin_cases i <;> simp <;> ring
      rw [z, smul_zero] at this
      exact (smul_eq_zero.1 this).resolve_left (mul_ne_zero c₁0 c₂0)
    have pick : ∀ {T}, T ∈ tries planes → isEdge s T.1 T.2.1 T.2.2.1 T.2.2.2.1 T.2.2.2.2.1 T.2.2.2.2.2 true = true →
        ∃ E ∈ es, Listed s E (pt T.2.2.1) (pt T.2.2.2.1) T.2.2.2.2.1.val T.2.2.2.2.2.val := fun {T} hT ok => by
      obtain ⟨E, hE, g⟩ := o2 T (List.mem_filter.2 ⟨hT, ok⟩)
      obtain ⟨P, Q, N₁, N₂, e₁, e₂⟩ := T
      exact ⟨E, hE, (out _ hT ok E g).2.2.2.2⟩
    rcases pairs_complete hA hB AB with hab | hab
    · obtain ⟨T, hT, ok, N1, N2, V1, V2⟩ := found hs hP hab e c₁0 c₂0 eA eB dA dB
      obtain ⟨E, hE, L⟩ := pick hT ok
      rw [N1, N2, V1, V2] at L
      exact ⟨E, hE, |c₁|, |c₂|, abs_pos.2 c₁0, abs_pos.2 c₂0, .inl L⟩
    · obtain ⟨T, hT, ok, N1, N2, V1, V2⟩ := found hs hP hab (edge_swap e) c₂0 c₁0 eB eA dB dA
      obtain ⟨E, hE, L⟩ := pick hT ok
      rw [N1, N2, V1, V2] at L
      exact ⟨E, hE, |c₁|, |c₂|, abs_pos.2 c₁0, abs_pos.2 c₂0, .inr L⟩

end LeanKernel.Solid.PlaneEdges

namespace LeanKernel.Spec

/-- `Solid.chamferAll` cuts back every convex edge of a solid made of planes by the mitre of its two faces, and
nothing else. -/
theorem chamferAll_holds : chamferAll := fun _ _ _ hs hd d0 h =>
  chamferAll_of_edges hd d0 h fun _ hes => Solid.PlaneEdges.edgesRight hs hes

end LeanKernel.Spec
