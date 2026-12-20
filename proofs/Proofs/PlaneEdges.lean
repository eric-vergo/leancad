import Proofs.EdgePlanes
import Proofs.ChamferAll

/-!
# The kernel's edge check is `EdgeCheck`

`PlaneEdges.isEdge` computes, with exact numbers, just what `EdgeCheck` states over the reals: `isEdge_iff`. So by
`edge_of_check` what it passes is an edge, and by `check_of_wedge` it passes every edge.
-/

namespace LeanKernel.Solid.PlaneEdges

open Matrix Spec

/-- A vector of the kernel's plane as real numbers. -/
noncomputable def val2 (a : P2) : ℝ × ℝ := (a.1.val, a.2.val)

theorem zero_val : (0 : Surd).val = 0 := Surd.val_ofRat 0

theorem one_val : (1 : Surd).val = 1 := Surd.val_ofRat 1

theorem surfs_fit {s : Solid} (h : s.Fit) : ∀ f ∈ s.surfsOf, f.Fit := by
  induction s with
  | prim sides _ =>
    intro f hf
    simp only [Solid.surfsOf, List.mem_map] at hf
    obtain ⟨x, hx, rfl⟩ := hf
    exact h x hx
  | union a b iha ihb | inter a b iha ihb | diff a b iha ihb =>
    intro f hf
    simp only [Solid.surfsOf, List.mem_append] at hf
    exact hf.elim (iha h.1 f) (ihb h.2 f)
  | refused => intro f hf; simp [Solid.surfsOf] at hf
  | note n s ih => exact ih h

theorem lin_fit {f : Surf} (hf : f.Fit) {x : P3} (hx : x.Fit) :
    (lin f x).Fit ∧ (lin f x).val = LeanKernel.lin f (pt x) := by
  cases f
  case plane n d =>
    exact ⟨(Surd.sub_fit (fit_dot hf.1 hx) hf.2).1, by rw [lin, Surd.val_sub, val_dot hf.1 hx]; rfl⟩
  all_goals exact ⟨Surd.fit_ofRat 0, zero_val⟩

theorem normal_fit {f : Surf} (hf : f.Fit) : (normalOf f).Fit ∧ pt (normalOf f) = LeanKernel.normalOf f := by
  cases f
  case plane n d => exact ⟨hf.1, rfl⟩
  all_goals exact ⟨⟨Surd.fit_ofRat 0, Surd.fit_ofRat 0, Surd.fit_ofRat 0⟩, by
    funext i; fin_cases i <;> simp [pt, normalOf, LeanKernel.normalOf, vec, zero_val]⟩

theorem view_fit {u e n : P3} (hu : u.Fit) (he : e.Fit) (hn : n.Fit) :
    ((view u e n).1.Fit ∧ (view u e n).2.Fit) ∧ val2 (view u e n) = LeanKernel.view (pt u) (pt e) (pt n) := by
  refine ⟨⟨fit_dot hn hu, fit_dot hn (fit_cross he hu)⟩, ?_⟩
  simp only [val2, view, LeanKernel.view]
  rw [val_dot hn hu, val_dot hn (fit_cross he hu), pt_cross he hu]
  rfl

theorem dt_fit {a b : P2} (ha : a.1.Fit ∧ a.2.Fit) (hb : b.1.Fit ∧ b.2.Fit) :
    (dt a b).Fit ∧ (dt a b).val = Sectors.dt (val2 a) (val2 b) := by
  refine ⟨(Surd.add_fit (Surd.mul_fit ha.1 hb.1).1 (Surd.mul_fit ha.2 hb.2).1).1, ?_⟩
  rw [dt, Surd.val_add, Surd.val_mul ha.1.real hb.1.real, Surd.val_mul ha.2.real hb.2.real]
  rfl

/-- The kernel's samples are the samples of `Sectors`. -/
theorem samples_val (ls : List P2) : (samples ls).map val2 = Sectors.samples (ls.map val2) := by
  have r : ((0, 0) :: ls.flatMap fun (x, y) => [(x, y), (-x, -y), (-y, x), (y, -x)] : List P2).map val2 =
      0 :: Sectors.rays (ls.map val2) := by
    simp only [List.map_cons, Sectors.rays, List.flatMap_map, List.map_flatMap, List.map_nil, val2, Surd.val_neg,
      Sectors.perp, Prod.neg_mk, Prod.fst_zero, Prod.snd_zero, zero_val, neg_neg, Prod.mk_zero_zero]
  simp only [samples, Sectors.samples, List.map_flatMap, ← r, List.flatMap_map, List.map_map]
  congr 1; funext a; congr 1; funext b
  simp [val2, Surd.val_add]

theorem samples_fit {ls : List P2} (h : ∀ a ∈ ls, a.1.Fit ∧ a.2.Fit) : ∀ w ∈ samples ls, w.1.Fit ∧ w.2.Fit := by
  have f0 := Surd.fit_ofRat 0
  have r : ∀ a ∈ ((0, 0) :: ls.flatMap fun (x, y) => [(x, y), (-x, -y), (-y, x), (y, -x)] : List P2),
      a.1.Fit ∧ a.2.Fit := by
    intro a ha
    simp only [List.mem_cons, List.mem_flatMap, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | ⟨⟨x, y⟩, hb, hb'⟩
    · exact ⟨f0, f0⟩
    · obtain ⟨fx, fy⟩ := h _ hb
      rcases hb' with rfl | rfl | rfl | rfl
      · exact ⟨fx, fy⟩
      · exact ⟨(Surd.neg_fit fx).1, (Surd.neg_fit fy).1⟩
      · exact ⟨(Surd.neg_fit fy).1, fx⟩
      · exact ⟨fy, (Surd.neg_fit fx).1⟩
  intro w hw
  simp only [samples, List.mem_flatMap, List.mem_map] at hw
  obtain ⟨a, ha, b, hb, rfl⟩ := hw
  exact ⟨(Surd.add_fit (r a ha).1 (r b hb).1).1, (Surd.add_fit (r a ha).2 (r b hb).2).1⟩

theorem sign_le {x : Surd} (h : x.Fit) : x.sign ≤ 0 ↔ x.val ≤ 0 := by
  rw [Surd.sign_spec h]
  rcases lt_trichotomy x.val 0 with c | c | c
  · rw [_root_.sign_neg c]; simp [c.le]
  · rw [c, sign_zero]; simp
  · rw [_root_.sign_pos c]; simp [not_le.2 c]

theorem sign_ge {x : Surd} (h : x.Fit) : x.sign ≥ 0 ↔ 0 ≤ x.val := by
  rw [Surd.sign_spec h]
  rcases lt_trichotomy x.val 0 with c | c | c
  · rw [_root_.sign_neg c]; simp [not_le.2 c]
  · rw [c, sign_zero]; simp
  · rw [_root_.sign_pos c]; simp [c.le]

/-- The kernel's verdict from integer sides is the verdict from the same signs. -/
theorem verdict_iff {s : Solid} {σ : Surf → ℤ} {τ : Surf → SignType} (h : ∀ f ∈ s.surfsOf, σ f = τ f) :
    verdict s σ = true ↔ s.verdict τ := by
  induction s with
  | prim sides _ =>
    simp only [verdict, Solid.verdict, List.all_eq_true]
    refine forall₂_congr fun x hx => ?_
    rw [h x.1 (by simp only [Solid.surfsOf]; exact List.mem_map_of_mem hx)]
    cases x.2 <;> cases τ x.1 <;> decide
  | union a b iha ihb =>
    simp only [Solid.surfsOf, List.mem_append] at h
    simp only [verdict, Solid.verdict, Bool.or_eq_true, iha fun f hf => h f (.inl hf), ihb fun f hf => h f (.inr hf)]
  | inter a b iha ihb =>
    simp only [Solid.surfsOf, List.mem_append] at h
    simp only [verdict, Solid.verdict, Bool.and_eq_true, iha fun f hf => h f (.inl hf), ihb fun f hf => h f (.inr hf)]
  | diff a b iha ihb =>
    simp only [Solid.surfsOf, List.mem_append] at h
    simp only [verdict, Solid.verdict, Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true,
      iha fun f hf => h f (.inl hf), ihb fun f hf => h f (.inr hf)]
  | refused => simp [verdict, Solid.verdict]
  | note n s ih => exact ih h

theorem zero_iff {v : P3} (h : v.Fit) : zero v = true ↔ pt v = 0 := by
  simp only [zero, Bool.and_eq_true, Surd.isZero_spec h.1, Surd.isZero_spec h.2.1, Surd.isZero_spec h.2.2]
  constructor
  · rintro ⟨⟨a, b⟩, c⟩; funext i; fin_cases i <;> simp [pt, a, b, c]
  · intro e
    have := congrFun e
    exact ⟨⟨by simpa [pt] using this 0, by simpa [pt] using this 1⟩, by simpa [pt] using this 2⟩

theorem flat_iff (s : Solid) : (s.surfsOf.all fun f => f matches .plane ..) = true ↔ s.Flat := by
  simp only [List.all_eq_true, Solid.Flat]
  refine forall₂_congr fun f _ => ?_
  cases f <;> simp

theorem on_iff {f : Surf} (hf : f.Fit) {p q : P3} (hp : p.Fit) (hq : q.Fit) :
    ((lin f p).isZero && (lin f q).isZero) = true ↔ LeanKernel.lin f (pt p) = 0 ∧ LeanKernel.lin f (pt q) = 0 := by
  rw [Bool.and_eq_true, Surd.isZero_spec (lin_fit hf hp).1, Surd.isZero_spec (lin_fit hf hq).1, (lin_fit hf hp).2,
    (lin_fit hf hq).2]

/-- The lines the kernel takes for the view along the segment from `p` to `q`. -/
def linesOf (s : Solid) (p q n₁ n₂ : P3) : List P2 :=
  view n₁ (q - p) n₁ :: view n₁ (q - p) n₂ ::
    (s.surfsOf.filter fun f => (lin f p).isZero && (lin f q).isZero).map fun f => view n₁ (q - p) (normalOf f)

theorem lines_fit {s : Solid} (hs : s.Fit) {p q n₁ n₂ : P3} (hp : p.Fit) (hq : q.Fit) (h1 : n₁.Fit) (h2 : n₂.Fit) :
    ∀ a ∈ linesOf s p q n₁ n₂, a.1.Fit ∧ a.2.Fit := by
  have he := fit_sub3 hq hp
  intro a ha
  simp only [linesOf, List.mem_cons, List.mem_map, List.mem_filter] at ha
  rcases ha with rfl | rfl | ⟨f, ⟨hf, -⟩, rfl⟩
  · exact (view_fit h1 he h1).1
  · exact (view_fit h1 he h2).1
  · exact (view_fit h1 he (normal_fit (surfs_fit hs f hf)).1).1

theorem viewLines_of {s : Solid} (hs : s.Fit) {p q n₁ n₂ : P3} (hp : p.Fit) (hq : q.Fit) (h1 : n₁.Fit)
    (h2 : n₂.Fit) : ViewLines s (pt p) (pt q) (pt n₁) (pt n₂) ((linesOf s p q n₁ n₂).map val2) := by
  have he := fit_sub3 hq hp
  have V := fun {n : P3} (hn : n.Fit) => (view_fit h1 he hn).2
  rw [pt_sub] at V
  refine ⟨?_, ?_, fun f hf z1 z2 => ?_⟩
  · rw [← V h1]; exact List.mem_map_of_mem List.mem_cons_self
  · rw [← V h2]; exact List.mem_map_of_mem (List.mem_cons_of_mem _ List.mem_cons_self)
  · have nf := normal_fit (surfs_fit hs f hf)
    rw [← nf.2, ← V nf.1]
    refine List.mem_map_of_mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ?_))
    exact List.mem_map_of_mem (List.mem_filter.2 ⟨hf, (on_iff (surfs_fit hs f hf) hp hq).2 ⟨z1, z2⟩⟩)

/-- The kernel's check computes `EdgeCheck` exactly. -/
theorem isEdge_iff {s : Solid} (hs : s.Fit) {p q n₁ n₂ : P3} {d₁ d₂ : Surd} (convex : Bool) (hp : p.Fit)
    (hq : q.Fit) (h1 : n₁.Fit) (h2 : n₂.Fit) (k1 : d₁.Fit) (k2 : d₂.Fit) :
    isEdge s p q n₁ n₂ d₁ d₂ convex = true ↔
      EdgeCheck s (pt p) (pt q) (pt n₁) (pt n₂) d₁.val d₂.val convex ((linesOf s p q n₁ n₂).map val2) := by
  have he := fit_sub3 hq hp
  have F := surfs_fit hs
  have V := fun {n : P3} (hn : n.Fit) => (view_fit h1 he hn).2
  rw [pt_sub] at V
  have D := fun {a b : P3} {d : Surd} (ha : a.Fit) (hb : b.Fit) (hd : d.Fit) =>
    (Surd.beq_spec (fit_dot ha hb) hd).trans (by rw [val_dot ha hb] : (a.dot b).val = d.val ↔ _)
  -- The side and the wedge at a sample, from exact signs.
  have side : ∀ w : P2, w.1.Fit ∧ w.2.Fit → ∀ f ∈ s.surfsOf,
      (if (lin f p).isZero = true ∧ (lin f q).isZero = true then (dt (view n₁ (q - p) (normalOf f)) w).sign
        else (lin f p + lin f q).sign) = (sideOn (pt p) (pt q) (pt n₁) (val2 w) f : ℤ) := by
    intro w hw f hf
    have nf := normal_fit (F f hf)
    have lp := lin_fit (F f hf) hp
    have lq := lin_fit (F f hf) hq
    have on' : (lin f p).isZero = true ∧ (lin f q).isZero = true ↔
        LeanKernel.lin f (pt p) = 0 ∧ LeanKernel.lin f (pt q) = 0 := by
      rw [← Bool.and_eq_true]; exact on_iff (F f hf) hp hq
    unfold sideOn
    by_cases t : LeanKernel.lin f (pt p) = 0 ∧ LeanKernel.lin f (pt q) = 0
    · have dtf := dt_fit (view_fit h1 he nf.1).1 hw
      rw [ite_eq_left (on'.2 t), ite_eq_left t, Surd.sign_spec dtf.1, dtf.2, V nf.1, nf.2]
    · have a := (Surd.add_fit lp.1 lq.1).1
      rw [ite_eq_right (fun h => t (on'.1 h)), ite_eq_right t, Surd.sign_spec a, Surd.val_add, lp.2,
        lq.2]
  have inside : ∀ w : P2, w.1.Fit ∧ w.2.Fit → ∀ {n : P3}, n.Fit →
      ((dt (view n₁ (q - p) n) w).sign ≤ 0 ↔
        Sectors.dt (LeanKernel.view (pt n₁) (pt q - pt p) (pt n)) (val2 w) ≤ 0) := by
    intro w hw n hn
    have dtf := dt_fit (view_fit h1 he hn).1 hw
    rw [sign_le dtf.1, dtf.2, V hn]
  unfold isEdge EdgeCheck OnLine
  simp only [Bool.and_eq_true, Bool.not_eq_true', and_assoc]
  refine and_congr ?_ (and_congr ?_ (and_congr ?_ (and_congr (D h1 hp k1) (and_congr (D h2 hp k2)
    (and_congr (D h1 hq k1) (and_congr (D h2 hq k2) (and_congr ?_ ?_)))))))
  · simp only [List.all_eq_true, Solid.Flat]
    refine forall₂_congr fun f _ => ?_
    cases f <;> simp
  · rw [← Bool.not_eq_true, zero_iff he, pt_sub, sub_eq_zero]
    exact ⟨fun h e => h e.symm, fun h e => h e.symm⟩
  · rw [← Bool.not_eq_true, zero_iff (fit_cross h1 h2), pt_cross h1 h2, cross_apply]
    rfl
  · simp only [List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq]
    refine forall₂_congr fun f hf => ?_
    have lp := lin_fit (F f hf) hp
    have lq := lin_fit (F f hf) hq
    rw [on_iff (F f hf) hp hq, sign_ge (Surd.mul_fit lp.1 lq.1).1, Surd.val_mul lp.1.real lq.1.real, lp.2, lq.2,
      or_iff_not_imp_left]
  · have key : ((samples (linesOf s p q n₁ n₂)).all fun w =>
        (verdict s fun f => if (lin f p).isZero = true ∧ (lin f q).isZero = true then
            (dt (view n₁ (q - p) (normalOf f)) w).sign else (lin f p + lin f q).sign) ==
          if convex = true then decide ((dt (view n₁ (q - p) n₁) w).sign ≤ 0) &&
            decide ((dt (view n₁ (q - p) n₂) w).sign ≤ 0)
          else decide ((dt (view n₁ (q - p) n₁) w).sign ≤ 0) || decide ((dt (view n₁ (q - p) n₂) w).sign ≤ 0)) =
          true ↔ ∀ w ∈ Sectors.samples ((linesOf s p q n₁ n₂).map val2),
            (s.verdict (sideOn (pt p) (pt q) (pt n₁) w) ↔
              wedgeView (LeanKernel.view (pt n₁) (pt q - pt p) (pt n₁))
                (LeanKernel.view (pt n₁) (pt q - pt p) (pt n₂)) convex w) := by
      rw [List.all_eq_true, ← samples_val, List.forall_mem_map]
      refine forall₂_congr fun w hw => ?_
      have hw' := samples_fit (lines_fit hs hp hq h1 h2) w hw
      rw [beq_iff_eq, Bool.eq_iff_iff, verdict_iff (side w hw')]
      refine Iff.rfl.iff ?_
      unfold wedgeView
      cases convex <;> simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true,
        decide_eq_true_eq, inside w hw' h1, inside w hw' h2]
    exact key.trans ⟨fun h => ⟨viewLines_of hs hp hq h1 h2, h⟩, fun h => h.2⟩

end LeanKernel.Solid.PlaneEdges
