import Proofs.Decide
import Proofs.Nested
import Proofs.Points
import Proofs.Same

/-!
# A recipe over its numbered surfaces

The kernel numbers the distinct surfaces of a recipe (`Solid.number`) and reads the recipe as a rule over them. In this
file we prove, for recipes whose surfaces the kernel compares rightly (`Surf.Compared`), as it does planes, that the rule says of each
point off the surfaces whether it is in the solid. We also prove that `Solid.agrees` is right: where it shows a solid to be a union of intersections of
half-spaces on some region, the solid is that there.

## Main statements

* `LeanKernel.Solid.number_compared`: the rule of a recipe tells its points.
* `LeanKernel.Solid.number_spec`: the rule of a flat recipe tells its points.
* `LeanKernel.Solid.agrees_spec`: what `agrees` shows holds at every point off the surfaces.

## Tags

recipe, table of surfaces, plane, Boolean formula
-/

open Set

namespace LeanKernel

/-- `f` is a plane whose numbers are fit. -/
def Surf.IsPlane (f : Surf) : Prop := ∃ n d, f = .plane n d ∧ n.Fit ∧ d.Fit

/-- Whether the point `v` is strictly inside the surface numbered `i` among the surfaces `T`. -/
noncomputable def insideOf (T : List Surf) (v : V3 ℝ) (i : ℕ) : Bool := (T[i]?).any fun f => decide (f.sideAt v < 0)

theorem insideOf_prefix {T T' : List Surf} (h : T <+: T') {v : V3 ℝ} {i : ℕ} (hi : i < T.length) :
    insideOf T' v i = insideOf T v i := by
  obtain ⟨l, rfl⟩ := h
  rw [insideOf, insideOf, List.getElem?_append_left hi]

theorem IsPlane.short {n : P3} {d : Surd} (hn : n.Fit) (hd : d.Fit) (h : n.isZero = false) :
    (Surf.plane n d).short.IsPlane ∧ ∀ v, (Surf.plane n d).short.sideAt v = (Surf.plane n d).sideAt v := by
  obtain ⟨fl, nl⟩ := lead_spec hn h
  obtain ⟨fa, va⟩ := Surd.abs_spec fl
  obtain ⟨fi, vi⟩ := Surd.inv_spec fa
  have pos : 0 < n.lead.abs.inv.val := by rw [vi, va]; positivity
  refine ⟨⟨_, _, rfl, fit_smul fi hn, (Surd.mul_fit hd fi).1⟩, fun v => ?_⟩
  change (Surf.plane (n.smul n.lead.abs.inv) (d * n.lead.abs.inv)).sideAt v = _
  rw [plane_side, plane_side, real_smul fi hn, Surd.val_mul hd.real fi.real]
  have e : (n.real.smul n.lead.abs.inv.val).dot v - d.val * n.lead.abs.inv.val =
      n.lead.abs.inv.val * (n.real.dot v - d.val) := by
    simp only [V3.dot, V3.smul]; ring
  rw [e, sign_mul, sign_pos pos, one_mul]

/-- The kernel compares surfaces of the kind `P` with those of the kind `Q` rightly: the short form of one of kind `P` is of kind `Q` and
has the same sides, and where `Surf.same` takes a surface of kind `Q` for one of kind `P`, their sides are the same or opposite. -/
structure Surf.Compared (P Q : Surf → Prop) : Prop where
  short : ∀ {f : Surf}, P f → Q f.short ∧ ∀ v, f.short.sideAt v = f.sideAt v
  same : ∀ {f g : Surf} {b : Bool}, Q f → P g → f.same g = some b → ∀ v, g.sideAt v = (if b then -1 else 1) * f.sideAt v

theorem compared_planes : Surf.Compared (fun f => ∃ n d, f = .plane n d ∧ n.Fit ∧ d.Fit ∧ n.isZero = false) Surf.IsPlane where
  short := by rintro _ ⟨n, d, rfl, hn, hd, h0⟩; exact IsPlane.short hn hd h0
  same := by rintro _ _ b ⟨m, e, rfl, hm, he⟩ ⟨n, d, rfl, hn, hd, -⟩ h v; exact same_plane hm hn he hd h v

theorem Table.put_spec {P Q : Surf → Prop} (k : Surf.Compared P Q) {s : Surf} (hs : P s) {at_ : Option Place} :
    ∀ {t t' : Table} {i : ℕ} {flip : Bool}, (∀ x ∈ t, Q x.1) → t.put s at_ = (t', i, flip) →
      (∀ x ∈ t', Q x.1) ∧ t.map (·.1) <+: t'.map (·.1) ∧
      (∀ f ∈ t'.map (·.1), f ∈ t.map (·.1) ∨ ∀ v, f.sideAt v = 0 → s.sideAt v = 0) ∧
      ∃ f, (t'.map (·.1))[i]? = some f ∧ ∀ v, f.sideAt v = (if flip then -1 else 1) * s.sideAt v := by
  intro t
  induction t with
  | nil =>
    intro t' i flip _ h
    simp only [Table.put, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    obtain ⟨a, b⟩ := k.short hs
    exact ⟨by simpa using a, by simp, by simp [b], _, rfl, by simp [b]⟩
  | cons x t ih =>
    obtain ⟨f, l⟩ := x
    intro t' i flip ht h
    simp only [Table.put] at h
    split at h
    · next b hb =>
      cases h
      have side := fun v => k.same (ht _ List.mem_cons_self) hs hb v
      refine ⟨by simpa using ht, by simp, fun f hf => .inl (by simpa using hf), _, rfl, fun v => ?_⟩
      rw [side]
      cases flip <;> simp
    · next hb =>
      rcases hp : Table.put s at_ t with ⟨r, j, _⟩
      rw [hp] at h
      cases h
      obtain ⟨a, b, c, f, hf, side⟩ := ih (fun x hx => ht x (List.mem_cons_of_mem _ hx)) hp
      refine ⟨?_, ?_, ?_, f, by simpa using hf, side⟩
      · intro x hx
        rcases List.mem_cons.1 hx with rfl | hx
        · exact ht _ List.mem_cons_self
        · exact a x hx
      · simpa using b
      · intro g hg
        simp only [List.map_cons, List.mem_cons] at hg ⊢
        rcases hg with rfl | hg
        · exact .inl (.inl rfl)
        · exact (c g hg).imp .inr id

namespace Solid

/-- The recipe's surfaces are planes with normals that are not zero, and their numbers are fit. -/
def Planar (s : Solid) : Prop := ∀ f ∈ s.surfsOf, ∃ n d, f = .plane n d ∧ n.Fit ∧ d.Fit ∧ n.isZero = false

/-- What `s.number limit tab` gives is right: `T` goes on from the table `tab`, and the rule `r` tells the points of
`s` off its surfaces. The surfaces in the table are of the kind `Q`, which is planes where nothing else is said. -/
structure Numbers (s : Solid) (tab T : Table) (r : Rule) (Q : Surf → Prop := Surf.IsPlane) : Prop where
  plane : ∀ x ∈ T, Q x.1
  more : tab.map (·.1) <+: T.map (·.1)
  own : ∀ f ∈ T.map (·.1), f ∈ tab.map (·.1) ∨ ∃ g ∈ s.surfsOf, ∀ v, f.sideAt v = 0 → g.sideAt v = 0
  uses : ∀ i ∈ r.uses, i < T.length
  tells : ∀ z : Space, (∀ f ∈ s.surfsOf, f.sideAt (coords z) ≠ 0) →
    (r.eval (insideOf (T.map (·.1)) (coords z)) = true ↔ z ∈ s.points)

private theorem side_flip : ∀ (x : SignType) (turned flip : Bool), x ≠ 0 →
    (decide ((if turned then -1 else 1) * x < 0) ≠ (flip != turned) ↔ (x < 0 ↔ flip = false)) := by decide

private theorem side_point : ∀ (x : SignType) (flip : Bool), x ≠ 0 →
    ((x < 0 ↔ flip = false) ↔ if flip then ¬ x ≤ 0 else x ≤ 0) := by decide

private theorem side_place : ∀ (x : SignType) (turned flip : Bool), x ≠ 0 →
    (decide (x < 0) = !(flip != turned) ↔ ((if turned then -1 else 1) * x < 0 ↔ flip = false)) := by decide

private theorem side_ne : ∀ (x : SignType) (turned : Bool), x ≠ 0 → (if turned then -1 else 1) * x ≠ 0 := by decide

theorem prim_go {P Q : Surf → Prop} (known : Surf.Compared P Q) {at_ : Option Place} : ∀ {sides : List (Surf × Bool)} {tab : Table} {l : List (ℕ × Bool)},
    (∀ x ∈ sides, P x.1) → (∀ x ∈ tab, Q x.1) →
    (∀ x ∈ l, x.1 < tab.length) →
    let R := sides.foldl (fun (acc : Table × List (Nat × Bool)) (s, flip) =>
      let (tab, i, turned) := acc.1.put s at_
      (tab, (i, flip != turned) :: acc.2)) (tab, l)
    (∀ x ∈ R.1, Q x.1) ∧ tab.map (·.1) <+: R.1.map (·.1) ∧
    (∀ f ∈ R.1.map (·.1), f ∈ tab.map (·.1) ∨ ∃ g ∈ sides, ∀ v, f.sideAt v = 0 → g.1.sideAt v = 0) ∧
    (∀ x ∈ R.2, x.1 < R.1.length) ∧ ∀ v, (∀ x ∈ sides, x.1.sideAt v ≠ 0) →
      ((∀ x ∈ R.2, insideOf (R.1.map (·.1)) v x.1 ≠ x.2) ↔ (∀ x ∈ l, insideOf (tab.map (·.1)) v x.1 ≠ x.2) ∧
        ∀ x ∈ sides, (x.1.sideAt v < 0 ↔ x.2 = false))
  | [], tab, l, _, ht, hl => ⟨ht, List.prefix_rfl, fun f hf => .inl hf, hl, fun v _ => by simp⟩
  | (s, flip) :: sides, tab, l, hs, ht, hl => by
    rcases hp : tab.put s at_ with ⟨tab', i, turned⟩
    obtain ⟨a, b, c, f, hf, side⟩ := Table.put_spec known (hs _ List.mem_cons_self) ht hp
    have hi : i < tab'.length := by
      have := (List.getElem?_eq_some_iff.1 hf).1
      simpa using this
    have hl' : ∀ x ∈ (i, flip != turned) :: l, x.1 < tab'.length := by
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact hi
      · exact (hl x hx).trans_le (by simpa using b.length_le)
    obtain ⟨a', b', c', d', e'⟩ := prim_go known (at_ := at_) (fun x hx => hs x (List.mem_cons_of_mem _ hx)) a hl'
    simp only [List.foldl_cons, hp]
    refine ⟨a', b.trans b', fun g hg => ?_, d', fun v hv => ?_⟩
    · rcases c' g hg with k | ⟨h, m, k⟩
      · exact (c g k).imp id fun k => ⟨_, List.mem_cons_self, k⟩
      · exact .inr ⟨h, List.mem_cons_of_mem _ m, k⟩
    · rw [e' v fun x hx => hv x (List.mem_cons_of_mem _ hx)]
      have old : (∀ x ∈ l, insideOf (tab'.map (·.1)) v x.1 ≠ x.2) ↔ ∀ x ∈ l, insideOf (tab.map (·.1)) v x.1 ≠ x.2 :=
        forall₂_congr fun x hx => by rw [insideOf_prefix b (by simpa using hl x hx)]
      have new : insideOf (tab'.map (·.1)) v i ≠ (flip != turned) ↔ (s.sideAt v < 0 ↔ flip = false) := by
        have h0 : s.sideAt v ≠ 0 := hv _ List.mem_cons_self
        rw [insideOf, hf, Option.any_some, side]
        exact side_flip _ _ _ h0
      simp only [List.mem_cons, forall_eq_or_imp, old, new]
      tauto

/-- The rule of a recipe over its table tells its points, for every kind of surface that the kernel compares rightly. -/
theorem number_compared {P Q : Surf → Prop} (known : Surf.Compared P Q) : ∀ {s : Solid} (_ : ∀ f ∈ s.surfsOf, P f) (_ : s.no = none)
    (limit : Option Place) {tab : Table} (_ : ∀ x ∈ tab, Q x.1),
    s.Numbers tab (s.number limit tab).1 (s.number limit tab).2 Q := by
  have two : ∀ {a b c : Solid} {tab T U : Table} {x y r : Rule}, a.Numbers tab T x Q → b.Numbers T U y Q →
      c.surfsOf = a.surfsOf ++ b.surfsOf → r.uses = x.uses ∪ y.uses →
      (∀ (z : Space) (e : ℕ → Bool), (x.eval e = true ↔ z ∈ a.points) → (y.eval e = true ↔ z ∈ b.points) →
        (r.eval e = true ↔ z ∈ c.points)) → c.Numbers tab U r Q := by
    intro a b c tab T U x y r A B hc hr h
    refine ⟨B.plane, A.more.trans B.more, fun f hf => ?_, fun i hi => ?_, fun z hz => ?_⟩
    · rw [hc]
      rcases B.own f hf with k | ⟨g, m, k⟩
      · rcases A.own f k with k | ⟨g, m, k⟩
        · exact .inl k
        · exact .inr ⟨g, List.mem_append_left _ m, k⟩
      · exact .inr ⟨g, List.mem_append_right _ m, k⟩
    · rw [hr] at hi
      rcases hi with hi | hi
      · exact (A.uses i hi).trans_le (by simpa using B.more.length_le)
      · exact B.uses i hi
    · rw [hc] at hz
      refine h z _ ?_ (B.tells z fun f hf => hz f (List.mem_append_right _ hf))
      rw [← A.tells z fun f hf => hz f (List.mem_append_left _ hf)]
      rw [Rule.eval_congr fun i hi => insideOf_prefix B.more (by simpa using A.uses i hi)]
  intro s
  induction s with
  | prim sides box =>
    intro hs no limit tab ht
    have key := prim_go known (at_ := do (← limit).meet (← (Solid.prim sides box).place)) (sides := sides) (l := [])
      (fun x hx => hs x.1 (List.mem_map_of_mem hx)) ht (by simp)
    obtain ⟨a, b, c, d, e⟩ := key
    refine ⟨a, b, fun f hf => (c f hf).imp id fun ⟨g, m, k⟩ => ⟨g.1, List.mem_map_of_mem m, k⟩, ?_, fun z hz => ?_⟩
    · rintro i ⟨x, hx, rfl⟩
      exact d x hx
    · have off : ∀ x ∈ sides, x.1.sideAt (coords z) ≠ 0 := fun x hx => hz _ (List.mem_map_of_mem hx)
      have := e (coords z) off
      simp only [Solid.number, Rule.eval, List.all_eq_true, bne_iff_ne]
      refine this.trans ?_
      simp only [List.not_mem_nil, false_imp_iff, implies_true, true_and, Solid.points, mem_ofPred_eq]
      refine forall₂_congr fun x hx => ?_
      have h0 := off x hx
      change _ ↔ if x.2 then ¬ x.1.sideAt (coords z) ≤ 0 else x.1.sideAt (coords z) ≤ 0
      exact side_point _ _ h0
  | union a b iha ihb =>
    intro hs no limit tab ht
    have no : a.no = none ∧ b.no = none := by simpa [Solid.no] using no
    have A := iha (fun f hf => hs f (List.mem_append_left _ hf)) no.1 limit ht
    exact two A (ihb (fun f hf => hs f (List.mem_append_right _ hf)) no.2 limit A.plane) rfl rfl
      fun z e h k => (Bool.or_eq_true ..).to_iff.trans (or_congr h k)
  | inter a b iha ihb =>
    intro hs no limit tab ht
    have no : a.no = none ∧ b.no = none := by simpa [Solid.no] using no
    have A := iha (fun f hf => hs f (List.mem_append_left _ hf)) no.1 (do (← limit).meet (← b.place)) ht
    exact two A (ihb (fun f hf => hs f (List.mem_append_right _ hf)) no.2 _ A.plane) rfl rfl
      fun z e h k => (Bool.and_eq_true ..).to_iff.trans (and_congr h k)
  | diff a b iha ihb =>
    intro hs no limit tab ht
    have no : a.no = none ∧ b.no = none := by simpa [Solid.no] using no
    have A := iha (fun f hf => hs f (List.mem_append_left _ hf)) no.1 limit ht
    exact two A (ihb (fun f hf => hs f (List.mem_append_right _ hf)) no.2 _ A.plane) rfl rfl
      fun z e h k => (Bool.and_eq_true ..).to_iff.trans
        (and_congr h ((Bool.not_eq_true' _).to_iff.trans ((Bool.not_eq_true _).symm.to_iff.trans (not_congr k))))
  | refused w =>
    intro _ no
    simp [Solid.no] at no
  | note n s ih =>
    intro hs no limit tab ht
    have A := ih hs no limit ht
    exact ⟨A.plane, A.more, A.own, A.uses, A.tells⟩

theorem number_spec {s : Solid} (hs : s.Planar) (no : s.no = none) (limit : Option Place) {tab : Table}
    (ht : ∀ x ∈ tab, x.1.IsPlane) : s.Numbers tab (s.number limit tab).1 (s.number limit tab).2 :=
  number_compared compared_planes hs no limit ht

/-- The point `z` is strictly on the side that each member of `l` keeps. -/
private def Kept (l : List (Surf × Bool)) (z : Space) : Prop := ∀ x ∈ l, (x.1.sideAt (coords z) < 0 ↔ x.2 = false)

theorem forall₂_of_mapM {α β : Type} {f : α → Option β} : ∀ {l : List α} {m : List β}, l.mapM f = some m →
    List.Forall₂ (fun a b => f a = some b) l m
  | [], m, h => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    exact h ▸ .nil
  | a :: l, m, h => by
    simp only [List.mapM_cons, Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨b, hb, m', hm, rfl⟩ := h
    exact .cons hb (forall₂_of_mapM hm)

theorem forall₂_mem {α β : Type} {R : α → β → Prop} {l : List α} {m : List β} (h : List.Forall₂ R l m) :
    (∀ a ∈ l, ∃ b ∈ m, R a b) ∧ ∀ b ∈ m, ∃ a ∈ l, R a b := by
  induction h with
  | nil => simp
  | cons r _ ih =>
    simp only [List.mem_cons, forall_eq_or_imp, exists_eq_or_imp]
    exact ⟨⟨.inl r, fun a m => .inr (ih.1 a m)⟩, .inl r, fun b m => .inr (ih.2 b m)⟩

theorem agrees_go {T : Table} {r : Rule} {parts : List (List (ℕ × Bool))} {e : ℕ → Bool}
    (hr : ∀ i ∈ r.uses, i < T.length) :
    ∀ {free : List ℕ} {known : Array (Option Bool)}, known.size = T.length →
      Brep.Fills e (fun i => (known[i]?).join) →
      (∀ l ∈ parts, ∀ x ∈ l, x.1 < T.length ∧ (((known[x.1]?).join).isSome = true ∨ x.1 ∈ free)) →
      agrees.go T r parts free known = true → (r.eval e = true ↔ ∃ l ∈ parts, ∀ x ∈ l, e x.1 = !x.2)
  | [], known, _, F, hp, h => by
    simp only [agrees.go, beq_iff_eq] at h
    rw [Brep.settle_spec hr F h, List.any_eq_true]
    refine exists_congr fun l => and_congr_right fun hl => ?_
    rw [List.all_eq_true]
    refine forall₂_congr fun x hx => ?_
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 ((hp l hl x hx).2.resolve_right (by simp))
    simp only [hv, beq_iff_eq, Option.some.injEq, F _ _ hv]
  | i :: free, known, n, F, hp, h => by
    simp only [agrees.go, Bool.and_eq_true] at h
    have next : agrees.go T r parts free (known.setIfInBounds i (some (e i))) = true := by
      cases e i
      · exact h.2
      · exact h.1
    have get : ∀ j, ((known.setIfInBounds i (some (e i)))[j]?).join =
        if i = j ∧ i < known.size then some (e i) else (known[j]?).join := fun j => by
      rw [Array.getElem?_setIfInBounds]
      rcases eq_or_ne i j with rfl | c
      · by_cases k : i < known.size
        · rw [ite_eq_left rfl, ite_eq_left k, ite_eq_left ⟨rfl, k⟩]; rfl
        · rw [ite_eq_left rfl, ite_eq_right k, ite_eq_right fun h => k h.2, Array.getElem?_eq_none (not_lt.1 k)]
      · rw [ite_eq_right c, ite_eq_right fun h => c h.1]
    refine agrees_go hr (by simpa using n) (fun j v k => ?_) (fun l hl x hx => ?_) next
    · dsimp only at k
      rw [get] at k
      split_ifs at k with c
      · cases k; rw [c.1]
      · exact F j v k
    · obtain ⟨a, b⟩ := hp l hl x hx
      refine ⟨a, ?_⟩
      rw [get]
      by_cases c : i = x.1
      · rw [ite_eq_left ⟨c, by rw [n, c]; exact a⟩]; exact .inl rfl
      · rw [ite_eq_right fun k => c k.1]
        exact b.imp id fun b => (List.mem_cons.1 b).resolve_left (Ne.symm c)

/-- What `agrees` shows holds at each point `z` off the surfaces, where `side` is right about the sides at `z`. -/
theorem agrees_spec {s : Solid} (hs : s.Planar) (no : s.no = none) {side : Surf → Option Bool}
    {parts : List (List (Surf × Bool))} (hp : ∀ l ∈ parts, ∀ x ∈ l, x.1.Fit) (h : s.agrees side parts = true)
    {z : Space} (hz : ∀ f ∈ s.surfsOf, f.sideAt (coords z) ≠ 0)
    (told : ∀ (f : Surf) (v : Bool), f.IsPlane → f.sideAt (coords z) ≠ 0 → side f = some v →
      (f.sideAt (coords z) < 0 ↔ v = true)) : z ∈ s.points ↔ ∃ l ∈ parts, z ∈ (prim l none).points := by
  have N := number_spec hs no (some ⟨none, []⟩) (tab := []) (by simp)
  unfold agrees at h
  rcases hn : s.number (some ⟨none, []⟩) [] with ⟨T, r⟩
  rw [hn] at N
  simp only [hn] at h
  set e := insideOf (T.map (·.1)) (coords z) with he
  have off : ∀ f ∈ T.map (·.1), f.sideAt (coords z) ≠ 0 := fun f hf => by
    rcases N.own f hf with k | ⟨g, m, k⟩
    · simp at k
    · exact fun h0 => hz g m (k _ h0)
  -- The places of the parts' surfaces in the table, with their sides.
  have found : ∀ x : Surf × Bool, x.1.Fit → ∀ i f,
      ((T.map (·.1)).zipIdx.findSome? fun (t, i) => (t.same x.1).map fun turned => (i, x.2 != turned)) = some (i, f) →
      i < T.length ∧ x.1.sideAt (coords z) ≠ 0 ∧ (e i = !f ↔ (x.1.sideAt (coords z) < 0 ↔ x.2 = false)) := by
    rintro ⟨g, flip⟩ hg i f hf
    obtain ⟨⟨t, j⟩, m, hj⟩ := List.exists_of_findSome?_eq_some hf
    obtain ⟨hj', ht⟩ := List.mem_zipIdx' m
    simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hj
    obtain ⟨turned, hs', rfl, rfl⟩ := hj
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 (ht ▸ List.getElem_mem hj')
    obtain ⟨n', d', e', hn', hd'⟩ := N.plane y hy
    rw [e'] at hs'
    obtain ⟨n, d, rfl⟩ : ∃ n d, g = .plane n d := by
      cases g <;> first | exact ⟨_, _, rfl⟩ | cases hs'
    obtain ⟨hn, hd⟩ := hg
    have side := same_plane hn' hn hd' hd hs' (coords z)
    have g0 := off y.1 (List.mem_map_of_mem hy)
    have : e j = decide (y.1.sideAt (coords z) < 0) := by
      rw [he, insideOf, List.getElem?_eq_getElem hj', ← ht, Option.any_some]
    rw [e'] at g0
    refine ⟨by simpa using hj', ?_, ?_⟩
    · dsimp only
      rw [side]
      exact side_ne _ _ g0
    rw [this, side, e']
    exact side_place _ _ _ g0
  split at h
  · cases h
  next parts' hm =>
  have pair := forall₂_mem (forall₂_of_mapM hm)
  -- The rule's own parts are those of `parts`, over the numbers of their surfaces.
  have each : ∀ l ∈ parts, ∀ l', l.mapM (fun x : Surf × Bool => ((T.map (·.1)).zipIdx).findSome? fun (t, i) =>
      (t.same x.1).map fun turned => (i, x.2 != turned)) = some l' →
      (∀ x ∈ l', x.1 < T.length) ∧ (∀ x ∈ l, x.1.sideAt (coords z) ≠ 0) ∧ ((∀ x ∈ l', e x.1 = !x.2) ↔ Kept l z) := by
    intro l hl l' h'
    obtain ⟨on, back⟩ := forall₂_mem (forall₂_of_mapM h')
    refine ⟨fun x hx => ?_, fun x hx => ?_, fun H x hx => ?_, fun H x hx => ?_⟩
    · obtain ⟨y, hy, k⟩ := back x hx
      exact (found y (hp l hl y hy) _ _ k).1
    · obtain ⟨y, hy, k⟩ := on x hx
      exact (found x (hp l hl x hx) _ _ k).2.1
    · obtain ⟨y, hy, k⟩ := on x hx
      exact (found x (hp l hl x hx) _ _ k).2.2.1 (H y hy)
    · obtain ⟨y, hy, k⟩ := back x hx
      exact (found y (hp l hl y hy) _ _ k).2.2.2 (H y hy)
  rw [Bool.and_eq_true] at h
  have value : ∀ i (hi : i < T.length), e i = decide (T[i].1.sideAt (coords z) < 0) := fun i hi => by
    rw [he, insideOf, List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some, Option.any_some]
  have key := agrees_go (e := e) N.uses (by simp) (fun i v k => ?_) (fun l' hl' x hx => ?_) h.2
  · rw [← N.tells z hz, key]
    constructor
    · rintro ⟨l', hl', H⟩
      obtain ⟨l, hl, k⟩ := pair.2 l' hl'
      obtain ⟨-, k0, k1⟩ := each l hl l' k
      exact ⟨l, hl, fun x hx => (side_point _ _ (k0 x hx)).1 (k1.1 H x hx)⟩
    · rintro ⟨l, hl, H⟩
      obtain ⟨l', hl', k⟩ := pair.1 l hl
      obtain ⟨-, k0, k1⟩ := each l hl l' k
      exact ⟨l', hl', k1.2 fun x hx => (side_point _ _ (k0 x hx)).2 (H x hx)⟩
  · by_cases hi : i < T.length
    · simp only [List.getElem?_toArray, List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some,
        Option.join_some] at k
      rw [value i hi]
      have := told _ v (N.plane _ (List.getElem_mem hi)) (off _ (List.mem_map_of_mem (List.getElem_mem hi))) k
      cases v <;> simpa using this
    · simp [List.getElem?_eq_none (not_lt.1 hi)] at k
  · obtain ⟨l, hl, k⟩ := pair.2 l' hl'
    refine ⟨(each l hl l' k).1 x hx, ?_⟩
    rw [or_iff_not_imp_left]
    intro no
    rw [List.mem_filter, List.mem_eraseDups]
    refine ⟨List.mem_map_of_mem (List.mem_flatten_of_mem hl' hx), ?_⟩
    simpa using no

end Solid
end LeanKernel
