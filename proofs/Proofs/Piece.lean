import Proofs.Between
import Proofs.PlaneEdges

/-!
# The steps of a chamfer

In this file we follow the kernel through the chamfer of a straight edge between flat faces: which cross-section it
takes (`cornersOn`), and which triangle it sweeps along the edge (`Corner.piece`).

## Main statements

* `LeanKernel.Solid.cornersOn_line`: the cross-section of a straight edge, with the face that is asked for first.
* `LeanKernel.Solid.piece_ok`: what is swept.

## Tags

chamfer, edge, cross-section
-/

open Set

namespace LeanKernel.Solid

theorem filterMapM_ok {α β : Type} {f : α → Res (Option β)} : ∀ {l : List α} {m : List β},
    l.filterMapM f = .ok m → ∀ b ∈ m, ∃ a ∈ l, f a = .ok (some b)
  | [], m, h, b, hb => by
    simp only [List.filterMapM_nil] at h
    cases h; cases hb
  | a :: l, m, h, b, hb => by
    rw [List.filterMapM_cons] at h
    obtain ⟨r, hr, h⟩ := bind_ok h
    cases r with
    | none =>
      obtain ⟨x, hx, k⟩ := filterMapM_ok h b hb
      exact ⟨x, List.mem_cons_of_mem _ hx, k⟩
    | some y =>
      obtain ⟨m', hm, h⟩ := bind_ok h
      cases h
      rcases List.mem_cons.1 hb with rfl | hb
      · exact ⟨a, List.mem_cons_self, hr⟩
      · obtain ⟨x, hx, k⟩ := filterMapM_ok hm b hb
        exact ⟨x, List.mem_cons_of_mem _ hx, k⟩

theorem beside_surf {b : Brep} {e : Edge} {p way : P3} {u : Use} {s : Surf} {n i : P3}
    (h : LeanKernel.Solid.beside b e p way u = .ok (s, n, i)) : b.surfs[u.surf]? = some s := by
  unfold LeanKernel.Solid.beside at h
  split at h
  · next f hf =>
    dsimp only at h
    repeat' split at h
    all_goals first
      | cases h
      | obtain ⟨_, -, h⟩ := bind_ok h
        obtain ⟨_, -, h⟩ := bind_ok h
        cases h
        exact hf
  · cases h

theorem put_first {first : Surf → Bool} {P : Use × Surf × P3 × P3 → Prop} {A B : Use × Surf × P3 × P3}
    {r : (Use × Surf × P3 × P3) × (Use × Surf × P3 × P3)}
    (h : ite ((first (B.2.1.facingOut B.1.out) && !first (A.2.1.facingOut A.1.out)) = true) (B, A) (A, B) = r)
    (hA : P A) (hB : P B) :
    P r.1 ∧ P r.2 ∧ (first (r.2.2.1.facingOut r.2.1.out) = true → first (r.1.2.1.facingOut r.1.1.out) = true) := by
  split_ifs at h with k
  · cases h
    simp only [Bool.and_eq_true] at k
    exact ⟨hB, hA, fun _ => k.1⟩
  · cases h
    refine ⟨hA, hB, fun k' => ?_⟩
    simpa [k'] using k

theorem mem_of_mapM {b : Brep} {e : Edge} {p way : P3} : ∀ {l : List Use} {m : List (Use × Surf × P3 × P3)},
    l.mapM (fun u => do return (u, ← LeanKernel.Solid.beside b e p way u)) = .ok m →
    ∀ x ∈ m, b.surfs[x.1.surf]? = some x.2.1
  | [], m, h, x, hx => by simp only [List.mapM_nil] at h; cases h; cases hx
  | u :: l, m, h, x, hx => by
    rw [List.mapM_cons] at h
    obtain ⟨y, hy, h⟩ := bind_ok h
    obtain ⟨m', hm, h⟩ := bind_ok h
    cases h
    rcases List.mem_cons.1 hx with rfl | hx
    · obtain ⟨⟨s, n, i⟩, hz, h⟩ := bind_ok hy
      cases h
      exact beside_surf hz
    · exact mem_of_mapM hm x hx

/-- What `cornersOn` gives for a straight edge: a cross-section about the edge, with the face that `first` picks first,
asked as it faces out of the solid, and sides that are straight on flat faces. -/
theorem cornersOn_line {b : Brep} {pick : Edge → Bool} {first : Surf → Bool} {l : List Corner} {c : Corner}
    (h : cornersOn b pick first = .ok l) (hc : c ∈ l) (ax : c.axis = none) :
    c.at_ = (0, 0) ∧ c.oval = none ∧ ∀ f g, b.surfs[c.uses.1.surf]? = some f → b.surfs[c.uses.2.surf]? = some g →
      (first (g.facingOut c.uses.2.out) = true → first (f.facingOut c.uses.1.out) = true) ∧
      ((∃ n d, f = .plane n d) → c.first.centre = none) ∧ ((∃ n d, g = .plane n d) → c.second.centre = none) := by
  unfold cornersOn at h
  obtain ⟨m, hm, h⟩ := bind_ok h
  have hc : c ∈ m := by
    split at h
    · cases h
    · cases h; exact hc
  obtain ⟨e, -, he⟩ := filterMapM_ok hm c hc
  clear hm h
  extract_lets at_ p at he
  split at he
  · cases he
  obtain ⟨by_, hby, he⟩ := bind_ok he
  split at he
  · next us s n i ut t m' j =>
    have two := mem_of_mapM hby
    have hs := two (us, s, n, i) List.mem_cons_self
    have ht := two (ut, t, m', j) (List.mem_cons_of_mem _ List.mem_cons_self)
    generalize hr : ite ((first (t.facingOut ut.out) && !first (s.facingOut us.out)) = true) _ _ = r at he
    obtain ⟨⟨us', s', n', i'⟩, ut', t', m'', j'⟩ := r
    have H := put_first (P := fun x => b.surfs[x.1.surf]? = some x.2.1) (A := (us, s, n, i))
      (B := (ut, t, m', j)) hr hs ht
    dsimp only at H
    clear hr hs ht two hby
    dsimp -zeta only at he
    extract_lets convex ends at he
    split at he
    · extract_lets flat _ at he
      obtain ⟨x', hx, he⟩ := bind_ok he
      obtain ⟨y', hy, he⟩ := bind_ok he
      obtain ⟨_, -, he⟩ := bind_ok he
      cases he
      refine ⟨rfl, rfl, fun f g hf hg => ?_⟩
      obtain rfl : s' = f := Option.some.inj (H.1.symm.trans hf)
      obtain rfl : t' = g := Option.some.inj (H.2.1.symm.trans hg)
      refine ⟨H.2.2, ?_, ?_⟩
      · rintro ⟨n, d, rfl⟩
        cases hx; rfl
      · rintro ⟨n, d, rfl⟩
        cases hy; rfl
    · obtain ⟨_, -, he⟩ := bind_ok he
      obtain ⟨_, -, he⟩ := bind_ok he
      obtain ⟨_, -, he⟩ := bind_ok he
      obtain ⟨_, -, he⟩ := bind_ok he
      obtain ⟨_, -, he⟩ := bind_ok he
      cases he
      cases ax
    · obtain ⟨_, -, he⟩ := bind_ok he
      obtain ⟨_, -, he⟩ := bind_ok he
      obtain ⟨_, -, he⟩ := bind_ok he
      obtain ⟨_, -, he⟩ := bind_ok he
      obtain ⟨_, -, he⟩ := bind_ok he
      split at he
      · obtain ⟨_, -, he⟩ := bind_ok he
        cases he
        cases ax
      · cases he
    all_goals cases he
  · cases he

/-- The same for `corners'`, which picks edges by their marks. -/
theorem corners'_line {b : Brep} {pick : P3 → Bool} {first : Surf → Bool} {l : List Corner} {c : Corner}
    (h : corners' b pick first = .ok l) (hc : c ∈ l) (ax : c.axis = none) :
    c.at_ = (0, 0) ∧ c.oval = none ∧ ∀ f g, b.surfs[c.uses.1.surf]? = some f → b.surfs[c.uses.2.surf]? = some g →
      (first (g.facingOut c.uses.2.out) = true → first (f.facingOut c.uses.1.out) = true) ∧
      ((∃ n d, f = .plane n d) → c.first.centre = none) ∧ ((∃ n d, g = .plane n d) → c.second.centre = none) :=
  cornersOn_line h hc ax

/-- The half-space on the left of the line from `a` to `b` of the cross-section of a straight edge. -/
def Corner.line (c : Corner) (a b : P2) : Surf × Bool :=
  (.plane (c.frame.2.1.smul (b.2 - a.2) - c.frame.2.2.smul (b.1 - a.1))
    ((c.frame.2.1.smul (b.2 - a.2) - c.frame.2.2.smul (b.1 - a.1)).dot
      (c.frame.1 + c.frame.2.1.smul a.1 + c.frame.2.2.smul a.2)), false)

theorem half_ok {c : Corner} (ax : c.axis = none) (ov : c.oval = none) {a b : P2} (ne : (a == b) = false) :
    c.half a b = pure (some (c.line a b)) := by
  unfold Corner.half
  simp only [ax, ov, ne, Bool.false_eq_true, ite_false]
  rfl

theorem ok_bind' {α β : Type} (a : α) (f : α → Res β) : ((.ok a : Res α) >>= f) = f a := rfl

/-- The faces of the edge of `c`, each with whether its outward normal is that of its surface. -/
def Corner.own (c : Corner) (b : Brep) : List (Surf × Bool) :=
  [c.uses.1, c.uses.2].filterMap fun u => (b.surfs[u.surf]?).map (·, u.out)

/-- What `Corner.piece` gives for a change of a straight edge between flat faces, where the edge lies on the left of
the line from `u` to `w`: the triangle of the edge and the two points, swept along the edge, less the inside of `keep`,
which is a round's cylinder. -/
theorem piece_ok {c : Corner} {g : Solid × Brep} {a b u w : P2} {keep : Option Surf} {r : Option Solid}
    (at0 : c.at_ = (0, 0))
    (ax : c.axis = none) (ov : c.oval = none) (c1 : c.first.centre = none) (c2 : c.second.centre = none)
    (hab : (u, w) = (a, b) ∧ ¬ left a b (0, 0) < 0 ∨ (u, w) = (b, a) ∧ left a b (0, 0) < 0)
    (hD : 0 < left u w (0, 0)) (uw : (u == w) = false) (u0 : (u == (0, 0)) = false) (w0 : (w == (0, 0)) = false)
    (u0' : ((0, 0) == u) = false) (h : c.piece g a b keep = .ok r) :
    ∃ P, r = some (match (generalizing := false) keep with | none => P | some f => P \ prim [(f, false)] none) ∧
      c.between ⟨g.1, g.2, c.own g.2⟩ [u, w, (0, 0)] [u, w, (0, 0)]
      [prim [c.line u w, c.line w (0, 0), c.line (0, 0) u] none] keep = .ok P := by
  have beq0 : (((0, 0) : P2) == (0, 0)) = true := by decide
  have hD0 : left u w (0, 0) ≠ 0 := hD.ne'
  have hDl : ¬ left u w (0, 0) < 0 := not_lt.2 hD.le
  unfold Corner.piece at h
  rcases hab with ⟨e, k⟩ | ⟨e, k⟩ <;>
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    simp only [at0, k, c1, c2, ite_true, ite_false, u0, w0, beq0, hD0, hDl,
      Bool.false_eq_true, List.map_nil, List.nil_append, List.append_nil, List.zip_cons_cons, List.zip_nil_right,
      List.map_cons, List.cons_append, List.filterMap_cons, List.filterMap_nil, List.filterMapM_cons,
      List.filterMapM_nil, List.mapM_cons, List.mapM_nil, half_ok ax ov uw, half_ok ax ov w0, half_ok ax ov u0',
      pure_bind, List.all_nil, List.isEmpty_nil, Bool.and_self, id, Option.toList] at h
    obtain ⟨P, hP, h⟩ := bind_ok h
    cases h
    exact ⟨P, rfl, hP⟩

end LeanKernel.Solid
