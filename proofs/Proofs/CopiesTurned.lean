import Proofs.AlikeParts
import Proofs.Copies

/-!
# Copies by all rotations of a group

A pattern of rotations with a direction makes fewer copies than the group has rotations, where the thing is the same after some of the turns
about that direction. In this file we prove that nothing is lost by it: the copies together are the images of the thing by all rotations of the
group.

What is copied by `Solid.repeated`, and copies of bodies (`Bodies.copied`, `Bodies.repeated`), are not covered here, nor a pattern with some of
its copies left out. For these there is `Spec.cutCopiesPoints` and what is like it, which speaks of the copies that are made.

## Main definitions

* `LeanKernel.Rotation.about`: the turn of space by a rotation about a point.

## Main statements

* `LeanKernel.Spec.keepsPoints_holds`: a thing that `Pattern.keeps` shows to be kept by a turn has the same points after it.
* `LeanKernel.Spec.cutTurns_holds`, `LeanKernel.Spec.joinTurns_holds`, `LeanKernel.Spec.copiedTurns_holds`: a part with the copies of a tool cut
  away, with those of a piece joined to it, or joined to its own copies.

## Tags

rotation, symmetry, group, pattern, copy
-/

open Set

namespace LeanKernel

/-- The turn of space by the rotation `g` about the point `centre`. -/
noncomputable def Rotation.about (g : Rotation) (centre x : Space) : Space :=
  centre + ((x - centre) 0 • g.i.toSpace + (x - centre) 1 • g.j.toSpace + (x - centre) 2 • g.k.toSpace)

namespace Spec

/-- Surfaces that are shown to be alike have every point of space on the same side. -/
def alikeSurfaces : Prop := ∀ s t : Surf, s.Fit → t.Fit → s.alike t = true → ∀ p, s.sideAt p = t.sideAt p

/-- A thing that is shown to be kept by a turn has the same points after it, those of its surface included. -/
def keepsPoints : Prop := ∀ (thing : Solid) (G : RotationGroup) (g : Rotation) (centre : P3), thing.Fit → centre.Fit → g ∈ G.all →
  Pattern.keeps thing g centre = true → g.about centre.toSpace '' thing.points = thing.points

/-- A part with a tool cut away by a group of rotations is the part less the images of the tool by all rotations of the group. -/
def cutTurns : Prop := ∀ (s tool t : Solid) (G : RotationGroup) (dir : Option P3) (centre : P3) (f : String), tool.Fit → centre.Fit →
  (∀ v ∈ dir, v.Fit) → s.cutCopies tool (.turns G dir centre) [] f = .ok t →
    t.points = s.points \ {x | ∃ g ∈ G.all, x ∈ g.about centre.toSpace '' tool.points}

/-- A part with a piece joined by a group of rotations is the part and the images of the piece by all rotations of the group. -/
def joinTurns : Prop := ∀ (s piece t : Solid) (G : RotationGroup) (dir : Option P3) (centre : P3) (f : String), piece.Fit → centre.Fit →
  (∀ v ∈ dir, v.Fit) → s.joinCopies piece (.turns G dir centre) [] f = .ok t →
    t.points = s.points ∪ {x | ∃ g ∈ G.all, x ∈ g.about centre.toSpace '' piece.points}

/-- A part copied by a group of rotations is its images by all rotations of the group. -/
def copiedTurns : Prop := ∀ (s t : Solid) (G : RotationGroup) (dir : Option P3) (centre : P3) (f : String), s.Fit → centre.Fit →
  (∀ v ∈ dir, v.Fit) → s.copied (.turns G dir centre) [] f = .ok t →
    t.points = {x | ∃ g ∈ G.all, x ∈ g.about centre.toSpace '' s.points}

end Spec

theorem Spec.alikeSurfaces_holds : Spec.alikeSurfaces := fun _ _ hs ht h => Surf.alike_spec hs ht h

private theorem bind_eq_ok {ε α β : Type} {m : Except ε α} {f : α → Except ε β} {t : β} :
    m >>= f = .ok t ↔ ∃ x, m = .ok x ∧ f x = .ok t := by
  cases m <;> simp [bind, Except.bind]

private theorem mapM_forall₂ {α β : Type} {f : α → Res β} : ∀ {l : List α} {r : List β}, l.mapM f = .ok r →
    List.Forall₂ (fun x y => f x = .ok y) l r
  | [], _, h => by cases h; exact .nil
  | x :: l, r, h => by
    simp only [List.mapM_cons] at h
    obtain ⟨y, hy, h⟩ := bind_eq_ok.1 h
    obtain ⟨ys, hs, h⟩ := bind_eq_ok.1 h
    cases h
    exact .cons hy (mapM_forall₂ hs)

/-! ### A placed recipe has fit numbers -/

theorem Surf.fit_placed {s : Surf} (hs : s.Fit) {o i j k : P3} {l2 l : Surd} (ho : o.Fit) (hi : i.Fit) (hj : j.Fit) (hk : k.Fit)
    (h2 : l2.Fit) (hl : l.Fit) : (s.placed o i j k l2 l).Fit := by
  have W := fun {a : P3} (h : a.Fit) => fit_way hi hj hk h
  have A := fun {a : P3} (h : a.Fit) => fit_add3 ho (W h)
  have M := fun {x y : Surd} (h : x.Fit) (k : y.Fit) => (Surd.mul_fit h k).1
  cases s with
  | plane n d => exact ⟨W hs.1, (Surd.add_fit (M hs.2 h2) (fit_dot (W hs.1) ho)).1⟩
  | sphere c r => exact ⟨A hs.1, M hs.2 h2⟩
  | cyl c a r => exact ⟨A hs.1, W hs.2.1, M hs.2.2 h2⟩
  | cone c a r => exact ⟨A hs.1, W hs.2.1, hs.2.2⟩
  | torus c a R r => exact ⟨A hs.1, W hs.2.1, M hs.2.2.1 hl, M hs.2.2.2 hl⟩
  | quad c a p q s => exact ⟨A hs.1, W hs.2.1, M hs.2.2.1 h2, M hs.2.2.2.1 h2, M hs.2.2.2.2 h2⟩
  | tube c u w | trough c u w => exact ⟨A hs.1, W hs.2.1, W hs.2.2⟩
  | wall c v w b => exact ⟨A hs.1, W hs.2.1, W hs.2.2.1, hs.2.2.2⟩
  | horn c u w m | egg c u w m | saddle c u w m => exact ⟨A hs.1, W hs.2.1, W hs.2.2.1, W hs.2.2.2⟩
  | eave c u w a => exact ⟨A hs.1, W hs.2.1, W hs.2.2.1, W hs.2.2.2⟩
  | bead c u w a outer => exact ⟨A hs.1, W hs.2.1, W hs.2.2.1, W hs.2.2.2⟩
  | husk c u v w long s => exact ⟨A hs.1, W hs.2.1, W hs.2.2.1, W hs.2.2.2.1, hs.2.2.2.2⟩
  | plate c u w s => exact ⟨A hs.1, W hs.2.1, W hs.2.2.1, hs.2.2.2⟩
  | spun c a q =>
    obtain ⟨hc, ha, x1, x2, x3, x4, x5, x6⟩ := hs
    exact ⟨A hc, W ha, x1, M x2 hl, M x3 h2, M x4 hl, M x5 h2, M x6 h2⟩
  | lathe c a o v w b =>
    obtain ⟨hc, ha, x1, x2, x3, x4⟩ := hs
    exact ⟨A hc, W ha, ⟨M x1.1 hl, x1.2⟩, ⟨M x2.1 hl, x2.2⟩, ⟨M x3.1 hl, x3.2⟩, x4⟩

theorem Solid.fit_mapped {G : Surf → Surf} {g : Box → Box} (hG : ∀ t : Surf, t.Fit → (G t).Fit) :
    ∀ {s s' : Solid}, s.Fit → s.mapped (fun t => .ok (G t, false)) g = .ok s' → s'.Fit := by
  intro s
  induction s with
  | prim sides box =>
    intro s' hs h
    unfold Solid.mapped at h
    obtain ⟨a, ha, h⟩ := bind_eq_ok.1 h
    cases h
    intro y hy
    obtain ⟨x, hx, e⟩ := (Solid.forall₂_mem (mapM_forall₂ ha)).2 y hy
    cases e
    exact hG _ (hs x hx)
  | union a b iha ihb | inter a b iha ihb | diff a b iha ihb =>
    intro s' hs h
    unfold Solid.mapped at h
    obtain ⟨a', ha, h⟩ := bind_eq_ok.1 h
    obtain ⟨b', hb, h⟩ := bind_eq_ok.1 h
    cases h
    exact ⟨iha hs.1 ha, ihb hs.2 hb⟩
  | refused why => intro s' _ h; cases h
  | note n s ih =>
    intro s' hs h
    unfold Solid.mapped at h
    obtain ⟨t, ht, h⟩ := bind_eq_ok.1 h
    cases h
    exact (ih hs ht : t.Fit)

theorem Solid.fit_placed {s s' : Solid} {o i j k : P3} (hs : s.Fit) (ho : o.Fit) (hi : i.Fit) (hj : j.Fit) (hk : k.Fit)
    (h : s.placed o i j k = .ok s') : s'.Fit := by
  unfold Solid.placed at h
  simp only [bind, Except.bind] at h
  split_ifs at h with c1 c2
  split at h
  · cases h
  rename_i l hl
  have fii := fit_dot hi hi
  exact Solid.fit_mapped (fun t ht => Surf.fit_placed ht ho hi hj hk fii (rootOf_eq fii hl).1.1) hs h

/-! ### Turns of space -/

private theorem coords_injective {x y : Space} (h : coords x = coords y) : x = y := by
  have h0 := congrArg V3.x h
  have h1 := congrArg V3.y h
  have h2 := congrArg V3.z h
  ext n
  fin_cases n
  exacts [h0, h1, h2]

namespace Rotation

theorem coords_about (g : Rotation) (c : P3) (x : Space) : coords (g.about c.toSpace x) = c.real + g.map (coords x - c.real) := by
  apply V3.ext' <;> simp only [add_x, add_y, add_z, map, V3.way, smul_x, smul_y, smul_z, sub_x, sub_y, sub_z] <;>
    simp [about, coords, V3.toSpace, V3.real]

/-- One turn after another is the turn by what the two rotations are together. -/
theorem about_about {g h k : Rotation} (e : ∀ p, k.map p = g.map (h.map p)) (c : P3) (x : Space) :
    g.about c.toSpace (h.about c.toSpace x) = k.about c.toSpace x := by
  apply coords_injective
  have : ∀ v : V3 ℝ, c.real + v - c.real = v := fun v => by apply V3.ext' <;> simp only [add_x, add_y, add_z, sub_x, sub_y, sub_z] <;> ring
  rw [coords_about, coords_about, coords_about, this, e]

theorem about_one (c : P3) (x : Space) : one.about c.toSpace x = x := by
  apply coords_injective
  rw [coords_about, map_one]
  apply V3.ext' <;> simp only [add_x, add_y, add_z, sub_x, sub_y, sub_z] <;> ring

/-- The frame that a pattern of turns gives a copy is that of the turn about the centre. -/
theorem frame_about {g : Rotation} (hg : g.Fit) {c : P3} (hc : c.Fit) (x : Space) :
    (c - g.on c).toSpace + x 0 • g.i.toSpace + x 1 • g.j.toSpace + x 2 • g.k.toSpace = g.about c.toSpace x := by
  apply coords_injective
  have o : ∀ y : P3, coords y.toSpace = y.real := coords_toSpace
  have e : coords ((c - g.on c).toSpace + x 0 • g.i.toSpace + x 1 • g.j.toSpace + x 2 • g.k.toSpace) =
      (c - g.on c).real + g.map (coords x) := by
    apply V3.ext' <;> simp only [add_x, add_y, add_z, map, V3.way, smul_x, smul_y, smul_z] <;>
      simp [coords, V3.toSpace, V3.real] <;> ring
  rw [e, coords_about, real_sub3, real_on hg hc]
  apply V3.ext' <;> simp only [add_x, add_y, add_z, sub_x, sub_y, sub_z, map, V3.way, smul_x, smul_y, smul_z] <;> ring

end Rotation

theorem Spec.keepsPoints_holds : Spec.keepsPoints := by
  intro thing G g centre hs hc hg h
  have fg := RotationGroup.fit hg
  have fo := Solid.fit_sub3 hc (Rotation.fit_on fg hc)
  have fb := Solid.fit_bare hs
  unfold Pattern.keeps at h
  split at h
  · simp at h
  · next turned ht =>
    obtain ⟨U, hr, hU, hp⟩ := exists_scaling_of_placed fb fo fg.1 fg.2.1 fg.2.2 ht
    have same : turned.points = thing.bare.points := by
      ext p
      simpa [Meant] using alike_spec p (Solid.fit_placed fb fo fg.1 fg.2.1 fg.2.2 ht) fb h
    rw [hp, Solid.points_bare] at same
    refine Eq.trans (image_congr fun x _ => ?_) same
    rw [hU, Rotation.frame_about fg hc]

/-! ### The places of a pattern of turns -/

namespace RotationGroup

private theorem head_one (G : RotationGroup) : (G.all.head?.any (·.same .one)) = true := by
  cases G <;> decide +kernel

theorem all_head (G : RotationGroup) : G.all.head? = some .one := by
  have := G.head_one
  cases h : G.all.head? with
  | none => simp [h] at this
  | some g => rw [h, Option.any_some] at this; rw [Rotation.eq_of_same this]

theorem one_mem (G : RotationGroup) : .one ∈ G.all := List.mem_of_mem_head? G.all_head

/-- The first place that `toEach` lists is where the vector is. -/
theorem toEach_head (G : RotationGroup) (v : P3) : ((G.toEach v).map (·.1)).head? = some .one := by
  have go : ∀ (l : List Rotation) (acc : List (Rotation × P3)) (q : Rotation × P3), acc.getLast? = some q →
      (l.foldl (fun l g => let p := g.on v; if l.any (·.2 == p) then l else (g, p) :: l) acc).getLast? = some q := by
    intro l
    induction l with
    | nil => intro acc q h; exact h
    | cons g l ih =>
      intro acc q h
      refine ih _ q ?_
      dsimp only
      split
      · exact h
      · cases acc with
        | nil => simp at h
        | cons a acc => simpa [List.getLast?_cons_cons] using h
  have h := G.all_head
  unfold toEach
  cases e : G.all with
  | nil => simp [e] at h
  | cons g l =>
    obtain rfl : g = .one := by simpa [e] using h
    have := go l [(.one, Rotation.one.on v)] _ rfl
    simp only [List.foldl_cons, List.any_nil, Bool.false_eq_true, ite_false, List.head?_map, List.head?_reverse, this, Option.map_some]
    rfl

/-- The place beside a rotation in `toEach` is where it takes the vector. -/
theorem on_of_mem_toEach (G : RotationGroup) (v : P3) : ∀ q ∈ G.toEach v, q.2 = q.1.on v := by
  have go : ∀ (l : List Rotation) (acc : List (Rotation × P3)), (∀ q ∈ acc, q.2 = q.1.on v) →
      ∀ q ∈ l.foldl (fun l g => let p := g.on v; if l.any (·.2 == p) then l else (g, p) :: l) acc, q.2 = q.1.on v := by
    intro l
    induction l with
    | nil => intro acc h; exact h
    | cons g l ih =>
      intro acc h
      refine ih _ ?_
      dsimp only
      split
      · exact h
      · intro q hq
        rcases List.mem_cons.1 hq with rfl | hq
        exacts [rfl, h q hq]
  exact fun q hq => go G.all [] (by simp) q (List.mem_reverse.1 hq)

/-- Each rotation of the group is that to one of the places after one that keeps the vector. -/
theorem exists_place (G : RotationGroup) {v : P3} (hv : v.Fit) {u : Rotation} (hu : u ∈ G.all) :
    ∃ g ∈ (G.toEach v).map (·.1), ∃ h ∈ .one :: G.about v, ∀ p, u.map p = g.map (h.map p) := by
  obtain ⟨p, hp, e⟩ := (G.toEach_spec hv (u.map v.real)).2 ⟨u, hu, rfl⟩
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
  have hg := G.mem_of_mem_toEach v q hq
  rw [G.on_of_mem_toEach v q hq, Rotation.real_on (fit hg) hv] at e
  obtain ⟨closed, back⟩ := Spec.rotationsClosed_holds G
  obtain ⟨w, hw, wg⟩ := back _ hg
  obtain ⟨z, _, zw⟩ := back _ hw
  have gw : ∀ p, q.1.map (w.map p) = p := fun p => by rw [← zw (q.1.map (w.map p)), wg, zw]
  obtain ⟨t, ht, tm⟩ := closed w hw u hu
  refine ⟨q.1, List.mem_map_of_mem hq, t, ?_, fun p => by rw [tm, gw]⟩
  by_cases o : t = .one
  · exact List.mem_cons.2 (.inl o)
  refine List.mem_cons_of_mem _ (List.mem_filter.2 ⟨ht, ?_⟩)
  have k : (t.on v).real = v.real := by rw [Rotation.real_on (fit ht) hv, tm, ← e, wg]
  have ft := Rotation.fit_on (fit ht) hv
  have : (t.on v == v) = true := by
    change ((t.on v).x == v.x && ((t.on v).y == v.y && (t.on v).z == v.z)) = true
    simp only [Bool.and_eq_true]
    exact ⟨(Surd.beq_spec ft.1 hv.1).2 (congrArg V3.x k), (Surd.beq_spec ft.2.1 hv.2.1).2 (congrArg V3.y k),
      (Surd.beq_spec ft.2.2 hv.2.2).2 (congrArg V3.z k)⟩
  simp [this, o]

end RotationGroup

/-- A turn that is left out gives what an earlier one gives. -/
private theorem covered {l own : List Rotation} {A : Rotation → Set Space}
    (step : ∀ k ∈ .one :: l, ∀ t ∈ own, A (k.after t) = A k) : ∀ (n : ℕ) (h : Rotation), l[n]? = some h →
      ∃ k ∈ .one :: ((l.zipIdx.filter fun (h, n) => !(.one :: l.take n).any fun (k : Rotation) => own.any fun t => k.after t = h).map (·.1)),
        A h = A k := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro h hn
    by_cases c : ((.one :: l.take n).any fun (k : Rotation) => own.any fun t => k.after t = h) = true
    · obtain ⟨k, hk, c⟩ := List.any_eq_true.1 c
      obtain ⟨t, ht, c⟩ := List.any_eq_true.1 c
      obtain rfl := of_decide_eq_true c
      rcases List.mem_cons.1 hk with rfl | hk
      · exact ⟨.one, List.mem_cons_self, step _ List.mem_cons_self t ht⟩
      · obtain ⟨m, hm⟩ := List.mem_iff_getElem?.1 hk
        obtain ⟨lt, hm⟩ : m < n ∧ l[m]? = some k := by
          rw [List.getElem?_take] at hm
          split at hm
          · exact ⟨by assumption, hm⟩
          · simp at hm
        obtain ⟨r, hr, e⟩ := ih m lt k hm
        exact ⟨r, hr, (step k (List.mem_cons_of_mem _ (List.mem_of_getElem? hm)) t ht).trans e⟩
    · refine ⟨h, List.mem_cons_of_mem _ (List.mem_map.2 ⟨(h, n), List.mem_filter.2 ⟨List.mem_zipIdx_iff_getElem?.2 hn, ?_⟩, rfl⟩), rfl⟩
      simpa using c

namespace Pattern

private theorem left_nil {m l : List Copy} {places : Bool} (h : left m [] places = .ok l) : l = m := by
  unfold left at h
  simp only [List.find?_nil, List.any_nil, Bool.not_false, List.filter_true] at h
  split at h
  · simp [bind, Except.bind] at h
  · exact (Except.ok.inj h).symm

/-- The copy of a pattern of turns for the rotation `q.1`, the `q.2`-th of its list. -/
private def placeOf (centre : P3) (q : Rotation × ℕ) : Copy :=
  { number := s!"{q.2 + 1}", first := q.2 = 0, o := centre - q.1.on centre, i := q.1.i, j := q.1.j, k := q.1.k }

private theorem map_placeOf {centre : P3} (hc : centre.Fit) {l : List Rotation} (hl : l.head? = some .one) (fit : ∀ g ∈ l, g.Fit)
    {q : Rotation × ℕ} (hq : q ∈ l.zipIdx) (x : Space) : (placeOf centre q).map x = q.1.about centre.toSpace x := by
  obtain ⟨g, n⟩ := q
  have hg := List.mem_zipIdx_iff_getElem?.1 hq
  by_cases z : n = 0
  · subst z
    obtain rfl : g = .one := by rw [List.head?_eq_getElem?] at hl; exact Option.some.inj (hg.symm.trans hl)
    rw [Rotation.about_one]
    simp [Copy.map, placeOf]
  · rw [← Rotation.frame_about (fit g (List.mem_of_getElem? hg)) hc]
    simp [Copy.map, placeOf, z]

/-- The copies that a pattern of turns makes of a thing are together its images by all rotations of the group. -/
theorem images_turns {G : RotationGroup} {dir : Option P3} {centre : P3} {thing : Solid} {l : List Copy} (hs : thing.Fit) (hc : centre.Fit)
    (hd : ∀ v ∈ dir, v.Fit) (h : (Pattern.turns G dir centre).copiesFor thing [] = .ok l) :
    {x | ∃ c ∈ l, x ∈ c.map '' thing.points} = {x | ∃ g ∈ G.all, x ∈ g.about centre.toSpace '' thing.points} := by
  unfold copiesFor at h
  obtain ⟨m, hm, h⟩ := bind_eq_ok.1 h
  simp only [copies] at hm
  split at hm
  · simp [bind, Except.bind] at hm
  cases dir with
  | none =>
    obtain rfl := left_nil h
    cases hm
    ext x
    constructor
    · rintro ⟨c, hk, hx⟩
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hk
      refine ⟨q.1, List.fst_mem_of_mem_zipIdx hq, ?_⟩
      rwa [← image_congr fun x _ => map_placeOf hc G.all_head (fun g => RotationGroup.fit) hq x]
    · rintro ⟨g, hg, hx⟩
      obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 hg
      have hq := (List.mem_zipIdx_iff_getElem? (x := (g, n))).2 hn
      refine ⟨placeOf centre (g, n), List.mem_map_of_mem hq, ?_⟩
      rwa [image_congr fun x _ => map_placeOf hc G.all_head (fun g => RotationGroup.fit) hq x]
  | some v =>
    have hv := hd v rfl
    have inG : ∀ g ∈ (G.toEach v).map (·.1), g ∈ G.all := fun g hg => by
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hg
      exact G.mem_of_mem_toEach v q hq
    have P := fun {q} (hq : q ∈ ((G.toEach v).map (·.1)).zipIdx) =>
      map_placeOf hc (G.toEach_head v) (fun g hg => RotationGroup.fit (inG g hg)) hq
    obtain rfl : m = ((G.toEach v).map (·.1)).zipIdx.map (placeOf centre) := (Except.ok.inj hm).symm
    have aboutG : ∀ g ∈ .one :: G.about v, g ∈ G.all := fun g hg => by
      rcases List.mem_cons.1 hg with rfl | hg
      exacts [G.one_mem, (List.mem_filter.1 hg).1]
    dsimp only at h
    generalize ht : (((G.about v).zipIdx.filter fun (h, n) => !(.one :: (G.about v).take n).any fun (k : Rotation) =>
      ((G.about v).filter (keeps thing · centre)).any fun t => k.after t = h).map (·.1)) = turns at h
    have sub : ∀ g ∈ .one :: turns, g ∈ G.all := fun g hg => by
      rcases List.mem_cons.1 hg with rfl | hg
      · exact G.one_mem
      · rw [← ht] at hg
        obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hg
        exact aboutG _ (List.mem_cons_of_mem _ (List.fst_mem_of_mem_zipIdx (List.mem_filter.1 hq).1))
    have cover : ∀ h ∈ .one :: G.about v, ∃ k ∈ .one :: turns,
        h.about centre.toSpace '' thing.points = k.about centre.toSpace '' thing.points := by
      intro h hh
      rcases List.mem_cons.1 hh with rfl | hh
      · exact ⟨.one, List.mem_cons_self, rfl⟩
      obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 hh
      rw [← ht]
      refine covered (A := fun g => g.about centre.toSpace '' thing.points) (fun k hk t ht => ?_) n h hn
      obtain ⟨ha, kept⟩ := List.mem_filter.1 ht
      have tG := aboutG t (List.mem_cons_of_mem _ ha)
      have e := Spec.keepsPoints_holds thing G t centre hs hc tG kept
      conv_rhs => rw [← e, image_image]
      exact image_congr fun x _ => (Rotation.about_about (Rotation.map_after (RotationGroup.fit tG) (RotationGroup.fit (aboutG k hk))) centre x).symm
    -- The copies are those by each rotation to a place after each of the turns.
    have made : (∀ c ∈ l, ∃ g ∈ (G.toEach v).map (·.1), ∃ h ∈ .one :: turns,
        ∀ x, c.map x = g.about centre.toSpace (h.about centre.toSpace x)) ∧
        ∀ g ∈ (G.toEach v).map (·.1), ∀ h ∈ .one :: turns, ∃ c ∈ l,
          ∀ x, c.map x = g.about centre.toSpace (h.about centre.toSpace x) := by
      split at h
      · next no =>
        obtain rfl := List.isEmpty_iff.1 no
        obtain rfl := left_nil h
        refine ⟨fun c hk => ?_, fun g hg h hh => ?_⟩
        · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hk
          exact ⟨q.1, List.fst_mem_of_mem_zipIdx hq, .one, List.mem_cons_self, fun x => by rw [Rotation.about_one, P hq]⟩
        · obtain rfl := List.mem_singleton.1 hh
          obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 hg
          have hq := (List.mem_zipIdx_iff_getElem? (x := (g, n))).2 hn
          exact ⟨_, List.mem_map_of_mem hq, fun x => by rw [Rotation.about_one, P hq]⟩
      · obtain rfl := left_nil h
        have after : ∀ {g h : Rotation} (c : Copy), g ∈ G.all → h ∈ G.all → c.first = false → c.o = centre - (g.after h).on centre →
            c.i = (g.after h).i → c.j = (g.after h).j → c.k = (g.after h).k →
            ∀ x, c.map x = g.about centre.toSpace (h.about centre.toSpace x) := by
          intro g h c hg hh e0 e1 e2 e3 e4 x
          have fg := RotationGroup.fit hg
          have fh := RotationGroup.fit hh
          rw [Rotation.about_about (Rotation.map_after fh fg), ← Rotation.frame_about (Rotation.fit_after fh fg) hc, Copy.map, e0, e1, e2, e3, e4]
          rfl
        refine ⟨fun c hk => ?_, fun g hg h hh => ?_⟩
        · obtain ⟨b, hb, hk⟩ := List.mem_flatMap.1 hk
          obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hb
          have hg := List.fst_mem_of_mem_zipIdx hq
          rcases List.mem_cons.1 hk with rfl | hk
          · exact ⟨q.1, hg, .one, List.mem_cons_self, fun x => by rw [Rotation.about_one, ← P hq]; rfl⟩
          · obtain ⟨⟨h, n⟩, hh, rfl⟩ := List.mem_map.1 hk
            have hh := List.mem_cons_of_mem .one (List.fst_mem_of_mem_zipIdx hh)
            exact ⟨q.1, hg, h, hh, after _ (inG _ hg) (sub h hh) rfl rfl rfl rfl rfl⟩
        · obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 hg
          have hq := (List.mem_zipIdx_iff_getElem? (x := (g, n))).2 hn
          have hb := List.mem_map_of_mem (f := placeOf centre) hq
          rcases List.mem_cons.1 hh with rfl | hh'
          · exact ⟨_, List.mem_flatMap.2 ⟨_, hb, List.mem_cons_self⟩, fun x => by rw [Rotation.about_one, ← P hq]; rfl⟩
          · obtain ⟨m, hm⟩ := List.mem_iff_getElem?.1 hh'
            have hm := (List.mem_zipIdx_iff_getElem? (x := (h, m))).2 hm
            exact ⟨_, List.mem_flatMap.2 ⟨_, hb, List.mem_cons_of_mem _ (List.mem_map_of_mem hm)⟩,
              after _ (inG g hg) (sub h hh) rfl rfl rfl rfl rfl⟩
    ext x
    constructor
    · rintro ⟨c, hk, y, hy, rfl⟩
      obtain ⟨g, hg, h, hh, e⟩ := made.1 c hk
      obtain ⟨u, hu, m⟩ := (Spec.rotationsClosed_holds G).1 g (inG g hg) h (sub h hh)
      exact ⟨u, hu, y, hy, by rw [e, Rotation.about_about m]⟩
    · rintro ⟨u, hu, hx⟩
      obtain ⟨g, hg, h, hh, m⟩ := G.exists_place hv hu
      obtain ⟨k, hk, e⟩ := cover h hh
      obtain ⟨c, hl, ec⟩ := made.2 g hg k hk
      refine ⟨c, hl, ?_⟩
      rw [image_congr fun x _ => ec x, ← image_image (g.about centre.toSpace), ← e, image_image]
      rwa [image_congr fun x _ => Rotation.about_about m centre x]

end Pattern

/-! ### Parts with copies -/

/-- What copies place of a recipe, names aside, is its images by their maps. -/
private theorem placed_union {s : Solid} {g : Copy → Solid} (hs : s.Fit) (hg : ∀ c, (g c).bare = s.bare) {c : List Copy}
    {r : List Solid} (hc : ∀ x ∈ c, x.Fit) (h : List.Forall₂ (fun x y => x.place (g x) = .ok y) c r) :
    {x | ∃ b ∈ r, x ∈ b.points} = {x | ∃ k ∈ c, x ∈ k.map '' s.points} := by
  induction h with
  | nil => simp
  | @cons k y _ _ h _ ih =>
    obtain ⟨e, he, hp, -⟩ := Copy.place_spec (hc k List.mem_cons_self) (Solid.fit_of_bare (hg k) hs) h
    rw [Solid.points_of_bare (hg k), image_congr fun x _ => he x] at hp
    ext x
    have := congrArg (x ∈ ·) (ih fun x hx => hc x (List.mem_cons_of_mem _ hx))
    simp only [mem_ofPred_eq, eq_iff_iff] at this
    simp only [List.mem_cons, exists_eq_or_imp, mem_ofPred_eq, hp, this]

theorem Spec.cutTurns_holds : Spec.cutTurns := fun s tool t G dir centre f ht hc hd h => by
  simp only [Solid.cutCopies, Res.during_eq_ok] at h
  obtain ⟨c, hk, h⟩ := bind_eq_ok.1 h
  obtain ⟨r, hr, h⟩ := bind_eq_ok.1 h
  cases h
  rw [Solid.points_cuts, placed_union ht (g := fun c => tool.numberedBy f c.number true) (fun c => Solid.bare_numberedBy ..)
    (Pattern.fit_copiesFor (p := .turns G dir centre) hc hk) (mapM_forall₂ hr), Pattern.images_turns ht hc hd hk]

theorem Spec.joinTurns_holds : Spec.joinTurns := fun s piece t G dir centre f hp hc hd h => by
  simp only [Solid.joinCopies, Res.during_eq_ok] at h
  obtain ⟨c, hk, h⟩ := bind_eq_ok.1 h
  obtain ⟨r, hr, h⟩ := bind_eq_ok.1 h
  cases h
  rw [Solid.points_foldl_union, ← Pattern.images_turns hp hc hd hk, ← placed_union hp (g := fun c => piece.numberedBy f c.number true)
    (fun c => Solid.bare_numberedBy ..) (Pattern.fit_copiesFor (p := .turns G dir centre) hc hk) (mapM_forall₂ hr)]
  ext x
  simp

theorem Spec.copiedTurns_holds : Spec.copiedTurns := fun s t G dir centre f hs hc hd h => by
  simp only [Solid.copied, Res.during_eq_ok] at h
  obtain ⟨c, hk, h⟩ := bind_eq_ok.1 h
  obtain ⟨r, hr, h⟩ := bind_eq_ok.1 h
  have e := placed_union hs (g := fun c => if c.first then s else s.numberedBy f c.number false)
    (fun c => by split <;> first | rfl | exact Solid.bare_numberedBy ..) (Pattern.fit_copiesFor (p := .turns G dir centre) hc hk)
    (mapM_forall₂ hr)
  cases r with
  | nil => cases h
  | cons a r =>
    cases h
    exact (Solid.points_foldl_union r a).trans (e.trans (Pattern.images_turns hs hc hd hk))

/-! ### Things that are kept, and one that is not -/

open Solid in
/-- A square block and a cylinder on a four-fold axis of the cube are shown to be kept by the three turns about it. A slot is not shown to be kept
by the quarter turn. -/
theorem keeps_examples :
    ((RotationGroup.cube.about (vec 0 0 1)).length == 3 && (RotationGroup.cube.about (vec 0 0 1)).all fun g =>
      Pattern.keeps (block (vec (-1) (-1) 3) (vec 1 1 7)) g (vec 0 0 0) &&
        Pattern.keeps (cylinder (vec 0 0 3) (vec 0 0 7) 1) g (vec 0 0 0)) = true ∧
    Pattern.keeps (block (vec (-2) (-1) 3) (vec 2 1 7)) RotationGroup.quarter (vec 0 0 0) = false := by
  decide +kernel

end LeanKernel
