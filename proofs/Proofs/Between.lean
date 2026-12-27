import LeanKernel.Edit
import Proofs.ArcTurned
import Proofs.Bare
import Proofs.Names
import Proofs.Profiles
import Proofs.Shrunk

/-!
# How far a change along an edge goes

`Corner.between` sweeps the cross-section of a chamfer or a round along an edge and ends it past the edge's ends. In
this file we prove what it gives for a straight convex edge past whose ends the solid does not go on. The result lies
in the swept cross-section. It has all of that between the planes through the ends, but for points that the faces at
the ends cut off, and it lets them do so only where `Solid.agrees` shows that the solid is what they keep.

## Main statements

* `LeanKernel.Solid.Corner.between_points`: the points of the result.

## Tags

chamfer, fillet, edge, sweep
-/

open Set

namespace LeanKernel.Solid

/-- The points that the faces `l` at an end keep, where there are any. -/
def Keeps (l : List (List (Surf × Bool))) (z : Space) : Prop := l = [] ∨ ∃ k ∈ l, z ∈ (prim k none).points

theorem points_made {f : Solid → Solid} (hf : ∀ t, (f t).points = t.points) (s : List Solid) :
    (unions (s.map f)).points = ⋃ t ∈ s, t.points := by
  simp [points_unions, hf]

theorem points_inter' (a b : Solid) : (a ∩ b).points = a.points ∩ b.points := rfl

theorem points_withMark' (s : Solid) (m : Exactness) : (s.withMark m).points = s.points := by
  unfold withMark
  split <;> rfl

theorem mem_prim_append {l m : List (Surf × Bool)} {z : Space} :
    z ∈ (prim (l ++ m) none).points ↔ z ∈ (prim l none).points ∧ z ∈ (prim m none).points := by
  simp only [points, mem_ofPred_eq, List.mem_append, or_imp, forall_and]

theorem foldl_sub {F : Solid → Stop → Solid} (hF : ∀ s t, (F s t).points ⊆ s.points) :
    ∀ (l : List Stop) (s : Solid), (l.foldl F s).points ⊆ s.points
  | [], _ => Subset.rfl
  | t :: l, s => (foldl_sub hF l _).trans (hF s t)

theorem mem_foldl {F : Solid → Stop → Solid} {z : Space} (hF : ∀ s t, z ∈ s.points → Keeps t.faces z →
    z ∈ (F s t).points) :
    ∀ (l : List Stop) (s : Solid), z ∈ s.points → (∀ t ∈ l, Keeps t.faces z) → z ∈ (l.foldl F s).points
  | [], _, h, _ => h
  | t :: l, s, h, k => mem_foldl hF l _ (hF s t h (k t List.mem_cons_self)) fun u m => k u (List.mem_cons_of_mem _ m)

/-- The plane across the edge through `p` has inside it the points no further along than `p`. -/
theorem mem_across {n p : P3} (hn : n.Fit) (hp : p.Fit) {z : Space} :
    z ∈ (Surf.plane n (n.dot p)).points ↔ inner ℝ n.toSpace z ≤ inner ℝ n.toSpace p.toSpace := by
  rw [Surf.mem_points_plane, real_dot hn hp, inner_toSpace n p.toSpace]
  rfl

/-- `t.Forward i n hull` says that the place past the end `t` that `Stop.reach` gives is not before the end. -/
def _root_.LeanKernel.Solid.Stop.Forward (t : Stop) (i n : P3) (hull : List P2) : Prop :=
  ∀ q, t.reach i n hull = .ok q → q.Fit ∧ inner ℝ t.on.toSpace t.at_.toSpace ≤ inner ℝ t.on.toSpace q.toSpace

theorem findSomeM?_ok {α β : Type} {f : α → Res (Option β)} {b : β} :
    ∀ {l : List α}, l.findSomeM? f = .ok (some b) → ∃ a, f a = .ok (some b)
  | [], h => by cases h
  | a :: l, h => by
    simp only [List.findSomeM?] at h
    obtain ⟨r, hr, h⟩ := bind_ok h
    cases r with
    | none => exact findSomeM?_ok h
    | some c => cases h; exact ⟨a, hr⟩

local macro "rebox" : tactic =>
  `(tactic| (rintro (_ | _ | _ | _ | _ | ⟨_, _ | _ | _ | _ | _ | _⟩) <;> rfl))

/-- On which side of a surface a change between the ends `l` is known to be: by the edge's own faces, or by the corners
of its cross-section at both ends. -/
def Corner.told (c : Corner) (g : Ground) (hull : List P2) (l : List P3) (s : Surf) : Option Bool :=
  (g.own.findSome? fun (t, k) => (t.same s).map (k != ·)).or
    (sideOver (l.flatMap fun z => hull.map fun r => z + c.frame.2.1.smul r.1 + c.frame.2.2.smul r.2) s)

/-- What `Corner.between` gives for a straight convex edge past whose ends the solid does not go on: it lies in the
cross-section `s` swept along the edge, and has all of that between the planes through the ends, but for what the
faces at the ends cut off where they are shown to be all that the solid has there. -/
theorem Corner.between_points {c : Corner} {g : Ground} {a b : P2} {l hull : List P2} {s : List Solid} {x y : Stop}
    {keep : Option Surf} {P : Solid} (he : c.ends = some (x, y)) (ha : c.axis = none) (hc : c.convex = true)
    (gx : x.goesOn = false) (gy : y.goesOn = false) (bx : x.beside = []) (by_ : y.beside = [])
    (fx : x.on.Fit ∧ x.at_.Fit) (fy : y.on.Fit ∧ y.at_.Fit) (rx : x.Forward c.frame.2.1 c.frame.2.2 hull)
    (ry : y.Forward c.frame.2.1 c.frame.2.2 hull) (h : c.between g (a :: b :: l) hull s keep = .ok P) :
    P.points ⊆ ⋃ t ∈ s, t.points ∧ ∀ z ∈ ⋃ t ∈ s, t.points,
      inner ℝ x.on.toSpace z ≤ inner ℝ x.on.toSpace x.at_.toSpace →
      inner ℝ y.on.toSpace z ≤ inner ℝ y.on.toSpace y.at_.toSpace →
      (∀ p q both, x.reach c.frame.2.1 c.frame.2.2 hull = .ok p → y.reach c.frame.2.1 c.frame.2.2 hull = .ok q →
        (∀ l ∈ both, ∀ f ∈ l, ∃ k ∈ x.faces ++ y.faces, f ∈ k) →
        g.solid.agrees (c.told g hull [p, q]) both = true → ∃ l ∈ both, z ∈ (prim l none).points) →
      z ∈ P.points := by
  unfold Corner.told
  set U := ⋃ t ∈ s, t.points with hU
  unfold Corner.between at h
  rw [he, ha] at h
  extract_lets made less within' own whole' parted cap flat turn wide off big aside jp at h
  obtain ⟨cut, h⟩ : ∃ cut, jp cut = .ok P := by
    split at h
    · exact ⟨_, h⟩
    · obtain ⟨_, -, h⟩ := bind_ok h
      exact ⟨_, h⟩
    · exact ⟨_, h⟩
  simp -zeta only [jp] at h
  clear * - h he ha hc gx gy bx by_ fx fy rx ry hU
  have whole : ∀ (t : Stop) (z : Space), Keeps t.faces z →
      z ∈ (prim (match t.faces with | [l] => l | _ => []) none).points :=
    fun t z k => by
      split
      · next l e =>
        rcases k with k | ⟨m, hm, hz⟩
        · rw [e] at k; cases k
        · rw [e, List.mem_singleton] at hm
          exact hm ▸ hz
      · simp [points]
  have within : ∀ (s : Solid) (t : Stop), ((match t.faces with
      | [] => s | [l] => s ∩ prim l none | l => s ∩ unions (l.map (prim · none))) : Solid).points ⊆ s.points ∧
      ∀ z ∈ s.points, Keeps t.faces z → z ∈ ((match t.faces with
        | [] => s | [l] => s ∩ prim l none | l => s ∩ unions (l.map (prim · none))) : Solid).points := fun s t => by
    split
    · exact ⟨Subset.rfl, fun z h _ => h⟩
    · next l e =>
      refine ⟨inter_subset_left, fun z h k => ⟨h, ?_⟩⟩
      rcases k with k | ⟨m, hm, hz⟩
      · rw [e] at k; cases k
      · rw [e, List.mem_singleton] at hm
        exact hm ▸ hz
    · next n1 n2 =>
      refine ⟨inter_subset_left, fun z h k => ⟨h, ?_⟩⟩
      rcases k with k | ⟨m, hm, hz⟩
      · exact absurd k n1
      · rw [points_unions]
        exact mem_iUnion₂.2 ⟨_, List.mem_map_of_mem hm, hz⟩
  generalize c.frame.2.1 = i at h rx ry ⊢
  generalize c.frame.2.2 = n at h rx ry ⊢
  extract_lets beside ov side span caps now plain' held more run part jp both at h
  have hb : beside = [] := by simp only [beside, bx, by_, List.append_nil]
  have hmade : ∀ b, (made b).points = U := fun b => points_made (by rebox) s
  have hspan : ∀ t u p q m, (span t u p q m).points ⊆ U := fun t u p q m => by
    simp only [span, points_inter', hmade]
    exact inter_subset_left
  have go : ∀ (p q : P3) (m : List (Surf × Bool)) (r : List Solid) (L : List Stop), p.Fit → q.Fit →
      inner ℝ x.on.toSpace x.at_.toSpace ≤ inner ℝ x.on.toSpace p.toSpace →
      inner ℝ y.on.toSpace y.at_.toSpace ≤ inner ℝ y.on.toSpace q.toSpace → (∀ t ∈ r, t.points ⊆ U) →
      (parted L (unions (span x y p q m :: r))).points ⊆ U ∧ ∀ z ∈ U,
        inner ℝ x.on.toSpace z ≤ inner ℝ x.on.toSpace x.at_.toSpace →
        inner ℝ y.on.toSpace z ≤ inner ℝ y.on.toSpace y.at_.toSpace → z ∈ (prim m none).points →
        (∀ t ∈ L, Keeps t.faces z) → z ∈ (parted L (unions (span x y p q m :: r))).points := by
    intro p q m r L fp fq hp hq hr
    refine ⟨(foldl_sub (fun s t => (within s t).1) _ _).trans ?_, fun z hz h1 h2 hm k =>
      mem_foldl (fun s t h k => (within s t).2 z h k) _ _ ?_ fun t m => k t (List.mem_filter.1 m).1⟩
    · simp only [points_unions, iUnion_subset_iff, List.mem_cons, forall_eq_or_imp]
      exact ⟨hspan _ _ _ _ _, hr⟩
    · rw [points_unions]
      refine mem_iUnion₂.2 ⟨_, List.mem_cons_self, ?_⟩
      simp only [span, hb, List.append_nil, points_inter', hmade]
      refine ⟨hz, mem_prim_append.2 ⟨?_, hm⟩⟩
      simp only [points, mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        Bool.false_eq_true, ite_false]
      exact ⟨(mem_across fx.1 fp).2 (h1.trans hp), (mem_across fy.1 fq).2 (h2.trans hq)⟩
  -- An end that nothing is known to stop has no faces.
  have hcap : ∀ t : Stop, t.goesOn = false → cap t = false → t.faces = [] := fun t gt h => by
    simp only [cap, Corner.capped, hc, gt, Bool.true_and, Bool.not_false, Bool.not_eq_false'] at h
    simpa using h
  have hplain : plain' () = .ok P → P.points ⊆ U ∧ ∀ z ∈ U,
      inner ℝ x.on.toSpace z ≤ inner ℝ x.on.toSpace x.at_.toSpace →
      inner ℝ y.on.toSpace z ≤ inner ℝ y.on.toSpace y.at_.toSpace → Keeps x.faces z → Keeps y.faces z →
      z ∈ P.points := fun h => by
    obtain ⟨p, hp, h⟩ := bind_ok h
    obtain ⟨q, hq, h⟩ := bind_ok h
    cases h
    obtain ⟨fp, hp⟩ := rx p hp
    obtain ⟨fq, hq⟩ := ry q hq
    obtain ⟨a, b⟩ := go p q (whole' x ++ whole' y) [] [x, y] fp fq hp hq (by simp)
    exact ⟨a, fun z hz h1 h2 k1 k2 => b z hz h1 h2 (mem_prim_append.2 ⟨whole x z k1, whole y z k2⟩)
      (by simpa using ⟨k1, k2⟩)⟩
  -- What is given is the region itself, once it is looked at (`Corner.ownOnly`).
  have halone : ∀ {r t : Solid}, (do c.ownOnly g.solid r (less r); return r : Res Solid) = .ok t → r = t := fun h => by
    obtain ⟨_, -, h⟩ := bind_ok h
    exact Except.ok.inj h
  have hjp : jp () = .ok P → P.points ⊆ U ∧ ∀ z ∈ U,
      inner ℝ x.on.toSpace z ≤ inner ℝ x.on.toSpace x.at_.toSpace →
      inner ℝ y.on.toSpace z ≤ inner ℝ y.on.toSpace y.at_.toSpace → z ∈ P.points := fun h => by
    simp -zeta only [jp] at h
    split at h
    · next hn =>
      have hn : cap x = false ∧ cap y = false := by
        simp only [caps, Bool.and_eq_true, List.isEmpty_iff] at hn
        simpa using hn.1.1
      obtain ⟨r, hr, h⟩ := bind_ok h
      cases halone h
      obtain ⟨a, b⟩ := hplain hr
      exact ⟨a, fun z hz h1 h2 => b z hz h1 h2 (.inl (hcap x gx hn.1)) (.inl (hcap y gy hn.2))⟩
    have hpart : ∀ (t : Stop), t.goesOn = false → t.at_.Fit → t.Forward i n hull → ∀ p r, part t = .ok (p, r) → p.Fit ∧
        inner ℝ t.on.toSpace t.at_.toSpace ≤ inner ℝ t.on.toSpace p.toSpace ∧ ∀ u ∈ r, u.points ⊆ U := by
      intro t gt ft rt p r h
      simp -zeta only [part] at h
      split at h
      · cases h
        exact ⟨ft, le_rfl, by simp⟩
      next hne =>
      extract_lets jp₁ unit plane jp₂ now' at h
      simp -zeta only [now'] at h
      split at h
      · have h2 : ∀ k, jp₂ k = .ok (p, r) → p.Fit ∧
            inner ℝ t.on.toSpace t.at_.toSpace ≤ inner ℝ t.on.toSpace p.toSpace ∧ ∀ u ∈ r, u.points ⊆ U := fun k h => by
          simp -zeta only [jp₂] at h
          split at h
          · cases h
            refine ⟨ft, le_rfl, fun u hu => ?_⟩
            split_ifs at hu
            · rw [List.mem_singleton.1 hu]
              exact (within _ t).1.trans (hspan _ _ _ _ _)
            · simp at hu
          · obtain ⟨k, hk, h⟩ := bind_ok h
            split at h
            · cases h
              refine ⟨ft, le_rfl, ?_⟩
              obtain ⟨d, hd⟩ := findSomeM?_ok hk
              extract_lets q r' forward at hd
              obtain ⟨_, -, hd⟩ := bind_ok hd
              split at hd
              · cases hd
                simp only [List.mem_singleton, forall_eq, points_withMark']
                split_ifs
                · exact hspan _ _ _ _ _
                · simp [points_unions]
              · cases hd
            · cases h
        split at h
        · obtain ⟨k, -, h⟩ := bind_ok h
          exact h2 k h
        · obtain ⟨k, -, h⟩ := bind_ok h
          exact h2 k h
      · next hc' =>
        -- With a convex edge that ends here, an end with faces is always one of these.
        refine absurd ?_ hc'
        simp only [cap, Corner.capped, hc, gt, Bool.true_and, Bool.not_false]
        simpa using hne
    obtain ⟨⟨p, r⟩, hp, h⟩ := bind_ok h
    obtain ⟨⟨q, r'⟩, hq, h⟩ := bind_ok h
    cases halone h
    obtain ⟨fp, hp, hr⟩ := hpart x gx fx.2 rx p r hp
    obtain ⟨fq, hq, hr'⟩ := hpart y gy fy.2 ry q r' hq
    have hheld : ∀ t ∈ held, t.faces = [] := fun t m => by
      obtain ⟨m, k⟩ := List.mem_filter.1 m
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at k
      simp only [List.mem_cons, List.not_mem_nil, or_false] at m
      rcases m with rfl | rfl
      · exact hcap _ gx k.1
      · exact hcap _ gy k.1
    obtain ⟨a, b⟩ := go p q more (r ++ r') held fp fq hp hq fun t m => (List.mem_append.1 m).elim (hr t) (hr' t)
    refine ⟨a, fun z hz h1 h2 => b z hz h1 h2 ?_ fun t m => .inl (hheld t m)⟩
    simp only [points, mem_ofPred_eq, more, List.mem_flatMap]
    rintro w ⟨t, m, hw⟩
    simp [whole', hheld t m] at hw
  split at h
  · next hall =>
    split at h
    · next p q hpq =>
      split at h
      · next hag =>
        obtain ⟨a, b⟩ := hplain h
        have hof : ∀ l ∈ both, ∀ f ∈ l, ∃ k ∈ x.faces ++ y.faces, f ∈ k := by
          intro l hl f hf
          have none : (∀ l ∈ x.faces, ∀ f ∈ l, ∃ k ∈ x.faces ++ y.faces, f ∈ k) ∧
              ∀ l ∈ y.faces, ∀ f ∈ l, ∃ k ∈ x.faces ++ y.faces, f ∈ k :=
            ⟨fun l hl f hf => ⟨l, List.mem_append_left _ hl, hf⟩, fun l hl f hf => ⟨l, List.mem_append_right _ hl, hf⟩⟩
          cases cx : cap x <;> cases cy : cap y <;>
            simp only [both, caps, cx, cy, List.filter_cons, List.filter_nil, ite_true, Bool.false_eq_true, ite_false,
              List.foldl_cons, List.foldl_nil, List.flatMap_cons, List.flatMap_nil, List.nil_append, List.append_nil,
              List.map_id', List.mem_flatMap, List.mem_map, List.mem_singleton] at hl
          · subst hl; cases hf
          · exact none.2 l hl f hf
          · exact none.1 l hl f hf
          · obtain ⟨u, hu, w, hw, rfl⟩ := hl
            exact (List.mem_append.1 hf).elim (none.1 u hu f) (none.2 w hw f)
        refine ⟨a, fun z hz h1 h2 hk => ?_⟩
        simp only [Prod.mk.injEq] at hpq
        obtain ⟨l, hl, k⟩ := hk p q both hpq.1 hpq.2 hof hag
        simp only [Bool.and_eq_true, List.all_cons, List.all_nil, Bool.and_true, Bool.or_eq_true, List.isEmpty_iff]
          at hall
        cases cx : cap x <;> cases cy : cap y
        · exact b z hz h1 h2 (.inl (hcap x gx cx)) (.inl (hcap y gy cy))
        · simp only [both, caps, cx, cy, List.filter_cons, List.filter_nil, ite_true, Bool.false_eq_true,
            ite_false] at hl
          exact b z hz h1 h2 (.inl (hcap x gx cx)) (.inr ⟨l, hl, k⟩)
        · simp only [both, caps, cx, cy, List.filter_cons, List.filter_nil, ite_true, Bool.false_eq_true,
            ite_false] at hl
          exact b z hz h1 h2 (.inr ⟨l, hl, k⟩) (.inl (hcap y gy cy))
        · simp only [both, caps, cx, cy, List.filter_cons, List.filter_nil, ite_true, List.foldl_cons, List.foldl_nil,
            List.flatMap_cons, List.flatMap_nil, List.nil_append, List.append_nil, List.map_id', List.mem_flatMap,
            List.mem_map] at hl
          obtain ⟨u, hu, w, hw, rfl⟩ := hl
          exact b z hz h1 h2 (.inr ⟨u, hu, (mem_prim_append.1 k).1⟩) (.inr ⟨w, hw, (mem_prim_append.1 k).2⟩)
      · exact ⟨(hjp h).1, fun z hz h1 h2 _ => (hjp h).2 z hz h1 h2⟩
    · exact ⟨(hjp h).1, fun z hz h1 h2 _ => (hjp h).2 z hz h1 h2⟩
  · exact ⟨(hjp h).1, fun z hz h1 h2 _ => (hjp h).2 z hz h1 h2⟩

end LeanKernel.Solid
