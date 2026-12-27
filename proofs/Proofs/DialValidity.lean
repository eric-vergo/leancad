import Proofs.DialTurn
import Proofs.Kinds
import Proofs.WellFormed

/-!
# Acceptance of dial marks

A plane needs a nonzero normal. A wall made by extruding a curve needs two independent
directions. The turn preserves both conditions. The result concerns the executable check
`Solid.no` on the recipe after placement.
-/

namespace LeanKernel.Dial

/-- The surfaces admitted on the relief. -/
def wallFace : Surf → Bool
  | .plane .. | .trough .. | .wall .. | .tube .. => true
  | _ => false

/-- Every constraint uses a plane or an extruded curve. -/
def PlanesWalls (s : Solid) : Prop := s.surfsOf.all wallFace

/-- Any pitch the kernel can write in roots gives valid frames at every position. -/
def Frames : Prop :=
  ∀ {n : ℕ}, (rooted (360 / (n : ℚ))).isSome →
    ∀ k : Fin n, (place k (.prim [] none)).toOption.isSome

/-- Acceptance of the mark passes to its placement. -/
def Valid : Prop :=
  ∀ {n : ℕ} {k : Fin n} {s t : Solid}, PlanesWalls s → s.no = none →
    place k s = .ok t → t.no = none

/-! ## Unit frames -/

private theorem content_nonneg (x : Surd) : 0 ≤ x.content := by
  have m (s t : ℕ) : 0 ≤ mkRat s t := by
    rw [Rat.mkRat_eq_div]
    positivity
  cases x with
  | ext => exact m _ _
  | flat a =>
    have fold (l : List (ℕ × ℚ)) (c : ℚ) (hc : 0 ≤ c) :
        0 ≤ l.foldl
          (fun r t => mkRat (r.num.natAbs.gcd t.2.num.natAbs) (r.den.lcm t.2.den)) c := by
      induction l generalizing c with
      | nil => exact hc
      | cons _ _ ih => exact ih _ (m _ _)
    exact fold _ _ le_rfl

private theorem unit_root {x : Surd} (h : x.Fit) (hx : x.val = 1) :
    ∃ u, rootOf "a frame's length" x = .ok u := by
  have pos : 0 < x.content := lt_of_le_of_ne (content_nonneg x)
    (fun e => one_ne_zero (hx.symm.trans (Surd.content_spec e.symm)))
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (sqrtRat?_isSome pos)
  have sign : x.sign = 1 := by
    rw [Surd.sign_spec h, hx]
    simp
  unfold rootOf Surd.root?
  cases x.sqrt? <;> simp [sign, Surd.sqrtRat?, hy]

private structure UnitFrame (i j k : P3) : Prop where
  fi : i.Fit
  fj : j.Fit
  fk : k.Fit
  frame : Frame i.real j.real k.real 1

private theorem dial_frame {c d : Surd} {a : ℝ} (h : Val.IsTurn Real.cos Real.sin (c, d) a) :
    UnitFrame (vec c d 0) (vec (-d) c 0) (vec 0 0 1) := by
  obtain ⟨hc, hd, vc, vd⟩ := h
  change c.val = _ at vc
  change d.val = _ at vd
  have z : (0 : Surd).Fit := Surd.fit_ofRat 0
  refine ⟨⟨hc, hd, z⟩, ⟨(Surd.neg_fit hd).1, hc, z⟩, ⟨z, z, Surd.fit_ofRat 1⟩, ?_⟩
  constructor <;> simp [vec, V3.dot, V3.real, Surd.val_neg, Surd.val_nil,
    Surd.val_one, vc, vd] <;> nlinarith [Real.sin_sq_add_cos_sq a]

private theorem accepts_unit {i j k : P3} (u : UnitFrame i j k) (o : P3) :
    ((Solid.prim [] none).placed o i j k).toOption.isSome := by
  obtain ⟨hi, hj, hk, f⟩ := u
  have fi := fit_dot hi hi
  have ii := (real_dot hi hi).trans f.ii
  have eqJ := (Surd.beq_spec (fit_dot hj hj) fi).2 ((real_dot hj hj).trans (f.jj.trans ii.symm))
  have eqK := (Surd.beq_spec (fit_dot hk hk) fi).2 ((real_dot hk hk).trans (f.kk.trans ii.symm))
  have ij := (Surd.isZero_spec (fit_dot hi hj)).2 ((real_dot hi hj).trans f.ij)
  have jk := (Surd.isZero_spec (fit_dot hj hk)).2 ((real_dot hj hk).trans f.jk)
  have ki := (Surd.isZero_spec (fit_dot hk hi)).2 ((real_dot hk hi).trans f.ki)
  have nz : (i.dot i).isZero = false := by
    cases h : (i.dot i).isZero with
    | false => rfl
    | true => exact (one_ne_zero (ii.symm.trans ((Surd.isZero_spec fi).1 h))).elim
  obtain ⟨l, hl⟩ := unit_root fi ii
  simp only [Solid.placed, bne, eqJ, eqK, ij, jk, ki, nz, hl]
  rfl

/-- One exact pitch suffices for every placement on a dial of this size. -/
theorem frames {n : ℕ} (h : (rooted (360 / (n : ℚ))).isSome) (k : Fin n) :
    (place k (.prim [] none)).toOption.isSome := by
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp h
  have t := Val.power_spec Val.law_round k.val (rooted_spec hp)
  unfold place
  rw [hp]
  exact accepts_unit (dial_frame t) _

theorem frames_holds : Frames := @frames

/-! ## Nondegeneracy of the transformed constraints -/

variable {o i j k : P3}

private theorem gram (a b : V3 ℝ) :
    (a.cross b).dot (a.cross b) = a.dot a * b.dot b - (a.dot b) ^ 2 := by
  simp only [V3.cross, V3.dot]
  ring

private theorem UnitFrame.spans (u : UnitFrame i j k) {v w : P3}
    (hv : v.Fit) (hw : w.Fit)
    (h : LinearIndependent ℝ ![v.toSpace, w.toSpace]) :
    LinearIndependent ℝ ![(V3.way i j k v).toSpace, (V3.way i j k w).toSpace] := by
  rw [linearIndependent_pair_iff, gram] at h ⊢
  rw [real_way u.fi u.fj u.fk hv, real_way u.fi u.fj u.fk hw]
  simpa only [u.frame.dot, one_mul] using h

private theorem UnitFrame.normal (u : UnitFrame i j k) {v : P3}
    (hv : v.Fit) (h : v.toSpace ≠ 0) : (V3.way i j k v).toSpace ≠ 0 := by
  rw [toSpace_ne_zero_iff] at h ⊢
  rw [real_way u.fi u.fj u.fk hv, u.frame.dot, one_mul]
  exact h

private theorem placed_face (u : UnitFrame i j k) (ho : o.Fit) (l : Surd)
    {s : Surf} (wall : wallFace s) (fit : s.Fit) (ok : s.proper) :
    let t := s.placed o i j k (i.dot i) l
    t.Fit ∧ t.Proper := by
  have hw := fun {p : P3} (hp : p.Fit) => fit_way u.fi u.fj u.fk hp
  have hc := fun {p : P3} (hp : p.Fit) => fit_add3 ho (hw hp)
  have proper := (Surf.proper_iff fit (by cases s <;> trivial)).mp ok
  cases s with
  | plane n d =>
    exact ⟨⟨hw fit.1, (Surd.add_fit (Surd.mul_fit fit.2 (fit_dot u.fi u.fi)).1
      (fit_dot (hw fit.1) ho)).1⟩, u.normal fit.1 proper⟩
  | trough c v w | tube c v w =>
    exact ⟨⟨hc fit.1, hw fit.2.1, hw fit.2.2⟩, u.spans fit.2.1 fit.2.2 proper⟩
  | wall c v w b =>
    exact ⟨⟨hc fit.1, hw fit.2.1, hw fit.2.2.1, fit.2.2.2⟩,
      u.spans fit.2.1 fit.2.2.1 proper⟩
  | _ => cases wall

/-! ## Acceptance of the transformed recipe -/

private theorem valid_map (f : Surf → Surf) (g : Box → Box)
    (valid : ∀ s : Surf, wallFace s → s.Fit → s.proper → (f s).Fit ∧ (f s).Proper)
    {s t : Solid} (walls : PlanesWalls s) (ok : s.no = none)
    (h : s.mapped (fun x => .ok (f x, false)) g = .ok t) :
    t.no = none := by
  induction s generalizing t with
  | prim sides b =>
    have e : List.mapM
        (fun x : Surf × Bool => (Except.ok (f x.1, x.2) : Res (Surf × Bool))) sides =
        .ok (sides.map fun x => (f x.1, x.2)) := List.mapM_pure
    simp [Solid.mapped, e] at h
    subst t
    simp only [PlanesWalls, Solid.surfsOf, List.all_eq_true, List.forall_mem_map] at walls
    simp only [Solid.no, Option.map_eq_none_iff, List.find?_eq_none, List.forall_mem_map] at ok ⊢
    intro x hx
    have src : x.1.fits = true ∧ x.1.proper = true := by simpa using ok x hx
    obtain ⟨hf, hp⟩ := valid x.1 (walls x hx) (Surf.fits_iff.mp src.1) src.2
    simp [Surf.fits_iff.mpr hf, hp.proper_eq_true hf]
  | refused why => cases ok
  | note n s ih =>
    cases e : s.mapped (fun x => .ok (f x, false)) g with
    | error => simp [Solid.mapped, e, bind, Except.bind] at h
    | ok y =>
      simp only [Solid.mapped, e, bind, Except.bind, pure, Except.pure] at h
      cases h
      exact ih (t := y) walls ok e
  | union a b iha ihb | inter a b iha ihb | diff a b iha ihb =>
    simp only [Solid.no, Option.orElse_eq_none] at ok
    have ws : PlanesWalls a ∧ PlanesWalls b := by
      simpa [PlanesWalls, Solid.surfsOf] using walls
    cases ha : a.mapped (fun x => .ok (f x, false)) g with
    | error => simp [Solid.mapped, ha, bind, Except.bind] at h
    | ok x =>
      cases hb : b.mapped (fun x => .ok (f x, false)) g with
      | error => simp [Solid.mapped, ha, hb, bind, Except.bind] at h
      | ok y =>
        simp only [Solid.mapped, ha, hb, bind, Except.bind, pure, Except.pure] at h
        cases h
        simp only [Solid.no, Option.orElse_eq_none]
        exact ⟨iha ws.1 ok.1 ha, ihb ws.2 ok.2 hb⟩

private theorem valid_placed (u : UnitFrame i j k) (ho : o.Fit) {s t : Solid}
    (walls : PlanesWalls s) (ok : s.no = none) (h : s.placed o i j k = .ok t) :
    t.no = none := by
  unfold Solid.placed at h
  simp only [bind, Except.bind] at h
  split_ifs at h
  split at h
  · contradiction
  · rename_i l _
    exact valid_map _ _ (fun _ => placed_face u ho l) walls ok h

/-- Placing an accepted relief at any dial position preserves the kernel's acceptance. -/
theorem place_valid {n : ℕ} {k : Fin n} {s t : Solid} (walls : PlanesWalls s)
    (ok : s.no = none) (h : place k s = .ok t) : t.no = none := by
  unfold place at h
  split at h
  · contradiction
  · rename_i p hp
    have turn := Val.power_spec Val.law_round k.val (rooted_spec hp)
    have r := Surd.fit_ofRat (n : ℚ)
    exact valid_placed (dial_frame turn)
      (o := vec (Surd.ofRat n * _) (Surd.ofRat n * _) 0)
      ⟨(Surd.mul_fit r turn.1).1, (Surd.mul_fit r turn.2.1).1, Surd.fit_ofRat 0⟩ walls ok h

theorem valid_holds : Valid := @place_valid

end LeanKernel.Dial
