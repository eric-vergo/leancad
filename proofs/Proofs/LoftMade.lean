import Proofs.LoftSame
import Proofs.Height

/-!
# What the kernel has checked of a loft that it makes

In this file we prove that a loft free at both ends that `Loft.through` makes of outlines that are not tilted has what
`Loft.Made` asks for, and we name the steps that it comes from.

## Main definitions

* `LeanKernel.Loft.From`: the steps: the outlines with enclosures, and these cut into pieces.

## Main statements

* `LeanKernel.Loft.from_steps`: a loft comes from these steps, and has what `Loft.Made` asks for.

## Tags

loft, enclosure
-/

namespace LeanKernel.Loft

open Tight

local notation "B" => Loft.Outline.bits

theorem during_ok {α : Type} {op : String} {r : Res α} {a : α} (h : r.during op = .ok a) : r = .ok a := by
  cases r with
  | error => cases h
  | ok => exact h

/-- When a `mapM` over a list succeeds, each entry of the result comes from that of the list. -/
theorem list_mapM_ok {α β : Type} {g : α → Res β} : ∀ {l : List α} {l' : List β}, l.mapM g = .ok l' →
    l'.length = l.length ∧ ∀ (i : ℕ) (a : α), l[i]? = some a → ∃ b, l'[i]? = some b ∧ g a = .ok b
  | [], l', h => by rw [List.mapM_nil] at h; cases h; simp
  | a :: l, l', h => by
    rw [List.mapM_cons] at h
    obtain ⟨b, hb, h⟩ := bind_ok h
    obtain ⟨m, hm, h⟩ := bind_ok h
    cases h
    obtain ⟨h1, h2⟩ := list_mapM_ok hm
    refine ⟨by simp [h1], fun i x hx => ?_⟩
    cases i with
    | zero => obtain rfl : a = x := by simpa using hx
              exact ⟨b, by simp, hb⟩
    | succ i => simpa using h2 i x (by simpa using hx)

/-- When a `mapM` over an array succeeds, each entry of the result comes from that of the array. -/
theorem array_mapM_ok {α β : Type} [Inhabited α] [Inhabited β] {g : α → Res β} {l : Array α} {l' : Array β}
    (h : l.mapM g = .ok l') :
    l'.size = l.size ∧ ∀ i < l.size, g l[i]! = .ok l'[i]! := by
  rw [Array.mapM_eq_mapM_toList] at h
  cases e : l.toList.mapM g with
  | error => rw [e] at h; cases h
  | ok m =>
    rw [e] at h
    cases h
    obtain ⟨h1, h2⟩ := list_mapM_ok e
    refine ⟨by simpa using h1, fun i hi => ?_⟩
    obtain ⟨b, hb, e⟩ := h2 i l[i] (by simp [hi])
    rw [getElem!_pos l i hi, e, Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, List.getElem?_toArray, hb]
    rfl

/-- A step that refuses where `c` holds has not been taken in a result. -/
theorem guard_ok {α β : Type} {c : Prop} [Decidable c] {r : Res α} {f : α → Res β} {x : Res β} {b : β} (e : ∀ a, r ≠ .ok a)
    (h : (if c then r >>= f else x) = .ok b) : ¬ c ∧ x = .ok b := by
  split_ifs at h with d
  · obtain ⟨a, ha, -⟩ := bind_ok h
    exact absurd ha (e a)
  · exact ⟨d, h⟩

/-- The same where the rest is done if `c` holds. -/
theorem unless_ok {α β : Type} {c : Prop} [Decidable c] {r : Res α} {f : α → Res β} {x : Res β} {b : β} (e : ∀ a, r ≠ .ok a)
    (h : (if c then x else r >>= f) = .ok b) : c ∧ x = .ok b := by
  split_ifs at h with d
  · exact ⟨d, h⟩
  · obtain ⟨a, ha, -⟩ := bind_ok h
    exact absurd ha (e a)

/-- What `orderly` leaves of a list of outlines. -/
structure Orderly (l : Array Outline) : Prop where
  two : 2 ≤ l.size
  rise : ∀ i, i + 1 < l.size → l[i]!.height < l[i + 1]!.height
  between : ∀ i, 0 < i → i + 1 < l.size → l[i]!.point?.isSome = false
  one : ∃ i < l.size, l[i]!.point?.isSome = false

theorem orderly_ok {l : Array Outline} {skin : Skin} {below above : End} (h : orderly l skin below above = .ok ()) :
    Orderly l := by
  unfold orderly at h
  dsimp only at h
  obtain ⟨c1, h⟩ := guard_ok nofun h
  obtain ⟨-, h⟩ := guard_ok nofun h
  split at h
  · exact (bind_ok h).elim fun _ x => nomatch x.1
  rename_i none
  obtain ⟨c3, h⟩ := guard_ok nofun h
  obtain ⟨c4, h⟩ := guard_ok nofun h
  refine ⟨by omega, fun i hi => ?_, fun i h0 hi => ?_, ?_⟩
  · have := List.find?_eq_none.1 (Option.eq_none_iff_forall_ne_some.2 none) i (List.mem_range.2 (by omega))
    simpa only [decide_eq_true_eq, not_le] using this
  · by_contra q
    refine c3 (List.any_eq_true.2 ⟨i, List.mem_range.2 (by omega), ?_⟩)
    rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
    exact ⟨⟨by simpa only [Bool.not_eq_false] using q, h0⟩, by omega⟩
  · by_contra q
    refine c4 (Array.all_eq_true.2 fun i hi => ?_)
    by_contra n
    exact q ⟨i, hi, by rw [getElem!_pos l i hi]; simpa only [Bool.not_eq_true] using n⟩

theorem matched_ok {l : Array Outline.Traced} {how : Matching} {r : Array (Array Span)} (h : Outline.matched l how = .ok r) :
    ∃ cuts, Outline.cutsOf l how = .ok cuts ∧ cuts.size = l.size ∧ r.size = l.size ∧ ∀ i < l.size,
      (l[i]!).cut (cuts[i]!) = .ok r[i]! := by
  unfold Outline.matched at h
  obtain ⟨cuts, hc, h⟩ := bind_ok h
  dsimp only at h
  obtain ⟨c, h⟩ := guard_ok nofun h
  have c : cuts.size = l.size := by simpa using c
  obtain ⟨h1, h2⟩ := array_mapM_ok h
  have sz : (l.zip cuts).size = l.size := by simp [c]
  refine ⟨cuts, hc, c, by rw [h1, sz], fun i hi => ?_⟩
  have := h2 i (by rw [sz]; exact hi)
  rw [getElem!_pos _ _ (by rw [sz]; exact hi)] at this
  rw [getElem!_pos l i hi, getElem!_pos cuts i (by omega)]
  simpa using this

theorem finished_ok {t t' : Loft} (h : t.finished = .ok t') : t' = t ∧ t.fitting = true ∧ ((shown t).run.run {}).1 = .ok () := by
  unfold finished at h
  dsimp only at h
  obtain ⟨c1, h⟩ := unless_ok nofun h
  obtain ⟨-, h⟩ := unless_ok nofun h
  split at h
  · rename_i e
    cases h
    exact ⟨rfl, c1, e⟩
  · obtain ⟨-, h⟩ := guard_ok nofun h
    cases h

/-- The numbers of the weights of a straight skin. -/
theorem weigh_straight (z : Array ℚ) (n : ℕ) :
    weigh z n .straight none none = (z, (Array.range (z.size - 1)).map fun k => (Array.range n).map fun i =>
    #[if i = k then 1 else 0, (if i = k + 1 then 1 else 0) - (if i = k then 1 else 0), 0, 0]) := by
  unfold weigh
  simp only [show (Skin.straight == Skin.straight) = true from rfl, ite_true, Array.map_map]
  refine Prod.ext rfl (Array.ext (by simp) fun k h1 h2 => ?_)
  have hk : k < z.size - 1 := by simpa using h1
  have a : k < z.size := by omega
  have b : k + 1 < z.size := by omega
  simp only [Array.getElem_map, Array.getElem_range]
  refine Array.ext (by simp) fun i h3 h4 => ?_
  have g : ∀ {m : ℕ}, m < z.size →
      ((Array.range z.size).map fun k => if (i == k) = true then (1 : ℚ) else 0)[m]! = if i = m then 1 else 0 := fun hm => by
    rw [getElem!_pos _ _ (by simpa using hm)]; simp
  simp only [Array.getElem_map, Array.getElem_range, Function.comp_apply]
  rw [getElem!_pos _ _ (by simpa using hk)]
  simp only [Array.getElem_map, Array.getElem_range, g a, g b]

/-- What `isNatural` has checked. -/
theorem isNatural_spec {z : Array ℚ} {w : Array (Array Cubic)} (h : isNatural z w = true) : w.size + 1 = z.size ∧
    ∀ k < w.size, (w[k]!).size = z.size ∧ ∀ i < z.size,
      let p := (w[k]!)[i]!; let q := (w[k + 1]!)[i]!
      p[0]! = (if i = k then 1 else 0) ∧ p[0]! + p[1]! + p[2]! + p[3]! = (if i = k + 1 then 1 else 0) ∧ (k = 0 → p[2]! = 0) ∧
        (k + 1 = w.size → p[2]! + 3 * p[3]! = 0) ∧ (k + 1 < w.size →
          (p[1]! + 2 * p[2]! + 3 * p[3]!) * (z[k + 2]! - z[k + 1]!) = q[1]! * (z[k + 1]! - z[k]!) ∧
          (p[2]! + 3 * p[3]!) * (z[k + 2]! - z[k + 1]!) ^ 2 = q[2]! * (z[k + 1]! - z[k]!) ^ 2) := by
  simp only [isNatural, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range, Bool.or_eq_true, bne_iff_ne] at h
  refine ⟨h.1, fun k hk => ⟨(h.2 k hk).1, fun i hi => ?_⟩⟩
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := (h.2 k hk).2 i hi
  refine ⟨h1, h2, fun e => h3.resolve_left (not_not.2 e), fun e => ?_, fun e => ?_⟩
  · rw [ite_eq_left e] at h4; simpa using h4
  · rw [ite_eq_right (by omega)] at h4; simpa using h4

/-- The heights of a smooth skin that is free at both ends. -/
theorem weigh_smooth {z : Array ℚ} (two : 2 ≤ z.size) (n : ℕ) : (weigh z n .smooth none none).1 = z := by
  unfold weigh
  simp only [show (Skin.smooth == Skin.straight) = false from rfl, Bool.false_eq_true, ite_false]
  obtain ⟨l⟩ := z
  match l, two with
  | a :: b :: l, _ =>
    refine Array.toList_inj.1 ?_
    simp only [Array.toList_append, Array.append_empty, Array.toList_extract, List.size_toArray, List.length_cons]
    have e : (a :: b :: l) = a :: ((b :: l).take (l.length) ++ [(b :: l).getLast (by simp)]) := by
      rw [show l.length = (b :: l).length - 1 by simp, ← List.dropLast_eq_take, List.dropLast_append_getLast]
    conv_rhs => rw [e]
    simp [List.extract, List.getLast_eq_getElem]

/-- The steps that a loft through the outlines `l` comes from. -/
structure From (l : Array Outline) (matching : Matching) (t : Loft) (traced : Array Outline.Traced) (cuts : Array Outline.Cuts)
    (real : Array (Array Span)) : Prop where
  orderly : Orderly l
  unit : unitOf l.toList = .ok t.scale
  heights : t.heights = l.map (·.height)
  low : t.tips.1 = l[0]!.point?.isSome
  high : t.tips.2 = l[l.size - 1]!.point?.isSome
  traces : ∀ i < l.size, l[i]!.traced t.scale = .ok traced[i]!
  sizes : traced.size = l.size
  cut : Outline.cutsOf (traced.extract (if t.tips.1 then 1 else 0) (if t.tips.2 then l.size - 1 else l.size)) matching = .ok cuts
  size : real.size = (if t.tips.2 then l.size - 1 else l.size) - (if t.tips.1 then 1 else 0)
  pieces : ∀ i < real.size, (traced[(if t.tips.1 then 1 else 0) + i]!).cut (cuts[i]!) = .ok real[i]!
  spans : t.spans = (if t.tips.1 then #[real[0]!.map fun _ => traced[0]!.spans[0]!] else #[]) ++ real ++
    (if t.tips.2 then #[real[0]!.map fun _ => traced[l.size - 1]!.spans[0]!] else #[])

theorem from_steps {l : List Outline} {skin : Skin} {matching : Matching} {t : Loft} (flat : ∀ s ∈ l, s.tilt = none)
    (h : through l (skin := skin) (matching := matching) (below := .free) (above := .free) = .ok t) :
    Made t ∧ (skin = .straight → Straight t) ∧ (skin = .smooth → isNatural t.heights t.weights = true) ∧ ∃ traced cuts real,
      From l.toArray matching t traced cuts real := by
  unfold through at h
  have h := during_ok h
  obtain ⟨k, hk, h⟩ := bind_ok h
  obtain ⟨_, ho, unit⟩ := bind_ok hk
  have ho := orderly_ok ho
  dsimp only at h
  obtain ⟨planes, hp, h⟩ := bind_ok h
  obtain ⟨traced, ht, h⟩ := bind_ok h
  obtain ⟨real, hr, h⟩ := bind_ok h
  obtain ⟨low, hl, h⟩ := bind_ok h
  cases hl
  obtain ⟨high, hh, h⟩ := bind_ok h
  cases hh
  obtain ⟨w, hw, h⟩ := bind_ok h
  dsimp only at h hw
  obtain ⟨p1, p2⟩ := array_mapM_ok hp
  obtain ⟨t1, t2⟩ := array_mapM_ok ht
  obtain ⟨cuts, hc, c1, c2, c3⟩ := matched_ok hr
  -- No plane is tilted.
  have none_ : ∀ i < planes.size, planes[i]! = none := fun i hi => by
    have := p2 i (p1 ▸ hi)
    have f : (l.toArray[i]!).tilt = none := by
      rw [getElem!_pos l.toArray i (p1 ▸ hi)]
      exact flat _ (by simp)
    simp only [Outline.plane?, f] at this
    exact (Except.ok.inj this).symm
  have two := ho.two
  generalize hL : l.toArray = L at *
  have pt : ∀ i < L.size, (L.map (·.point?.isSome))[i]! = (L[i]!).point?.isSome := fun i hi => by simp [hi]
  have e0 := pt 0 (by omega)
  have e1 := pt (L.size - 1) (by omega)
  simp only [Array.size_map] at h hw hr hc c1 c2 c3
  rw [e0, e1] at h hw hr hc c1 c2 c3
  generalize ha : (L[0]!).point?.isSome = a at *
  generalize hb : (L[L.size - 1]!).point?.isSome = b at *
  have both : a = true → b = true → L.size ≠ 2 := fun a1 b1 two => by
    obtain ⟨i, hi, q⟩ := ho.one
    rcases (show i = 0 ∨ i = L.size - 1 by omega) with rfl | rfl
    · rw [ha, a1] at q; cases q
    · rw [hb, b1] at q; cases q
  have ex : (traced.extract (if a = true then 1 else 0) (if b = true then L.size - 1 else L.size)).size =
      (if b = true then L.size - 1 else L.size) - (if a = true then 1 else 0) := by
    rw [Array.size_extract, t1]; split_ifs <;> omega
  rw [ex] at c1 c2 c3
  -- Untilted outlines stay as they are.
  generalize hS : ((if a = true then #[real[0]!.map fun _ => traced[0]!.spans[0]!] else #[]) ++ real ++
    (if b = true then #[real[0]!.map fun _ => traced[L.size - 1]!.spans[0]!] else #[]) : Array (Array Span)) = S at *
  have sS : S.size = L.size := by
    rw [← hS]
    simp only [Array.size_append]
    rw [c2]
    split_ifs <;> simp <;> omega
  have same : ∀ f : Array Span × Option Plane → Array Span, (∀ l, f (l, none) = l) → (S.zip planes).map f ++ #[] ++ #[] = S := by
    intro f hf
    rw [Array.append_empty, Array.append_empty]
    refine Array.ext (by simp [sS, p1]) fun i h1 h2 => ?_
    have hi : i < planes.size := by omega
    have := none_ i hi
    rw [getElem!_pos planes i hi] at this
    simp [this, hf]
  rw [same _ fun _ => rfl] at h hw
  have weights : w = weigh (L.map (·.height)) S.size skin none none ∧
      (skin = .smooth → isNatural (L.map (·.height)) w.2 = true) := by
    unfold layered at hw
    dsimp only at hw
    obtain ⟨-, hw⟩ := guard_ok nofun hw
    cases skin with
    | straight => exact ⟨(Except.ok.inj hw).symm, nofun⟩
    | smooth =>
      simp only [show (Skin.smooth == Skin.smooth) = true from rfl, Option.isNone_none, Bool.and_self, ite_true] at hw
      obtain ⟨c, hw⟩ := unless_ok nofun hw
      have e := Except.ok.inj hw
      exact ⟨e.symm, fun _ => e ▸ c⟩
  obtain ⟨we, nat⟩ := weights
  have h1 : w.1 = L.map (·.height) := by
    rw [we]
    cases skin with
    | straight => rw [weigh_straight]
    | smooth => exact weigh_smooth (by simpa using two) _
  have line : skin = .straight → w.2 = (Array.range (L.size - 1)).map fun k => (Array.range S.size).map fun i =>
      #[if i = k then 1 else 0, (if i = k + 1 then 1 else 0) - (if i = k then 1 else 0), 0, 0] := fun e => by
    subst e; rw [we, weigh_straight, Array.size_map]
  -- What both kinds of weights have.
  have rows : w.2.size + 1 = L.size ∧ ∀ k < w.2.size, (w.2[k]!).size = L.size ∧ ∀ i < L.size,
      ((w.2[k]!)[i]!)[0]! = (if i = k then 1 else 0) ∧
      ((w.2[k]!)[i]!)[0]! + ((w.2[k]!)[i]!)[1]! + ((w.2[k]!)[i]!)[2]! + ((w.2[k]!)[i]!)[3]! = if i = k + 1 then 1 else 0 := by
    cases skin with
    | straight =>
      rw [line rfl]
      refine ⟨by simp; omega, fun k hk => ?_⟩
      rw [getElem!_pos _ k hk, Array.getElem_map, Array.getElem_range]
      refine ⟨by simp [sS], fun i hi => ?_⟩
      rw [getElem!_pos _ i (by simpa [sS] using hi), Array.getElem_map, Array.getElem_range]
      constructor <;> simp
    | smooth =>
      obtain ⟨a, b⟩ := isNatural_spec (nat rfl)
      simp only [Array.size_map] at a b
      exact ⟨a, fun k hk => ⟨(b k hk).1, fun i hi => ⟨((b k hk).2 i hi).1, ((b k hk).2 i hi).2.1⟩⟩⟩
  clear hw we
  obtain ⟨w1, w2⟩ := w
  dsimp only at h1 rows line nat
  subst h1
  have flat' : (planes ++ (#[] ++ #[] : Array (Array Span)).map fun _ => (none : Option Plane)).any (·.isSome) = false := by
    rw [Array.any_eq_false]
    intro i hi
    have hi' : i < planes.size := by simpa using hi
    have := none_ i hi'
    rw [getElem!_pos planes i hi'] at this
    simp [this]
  dsimp only at h
  have ti : ∀ t : Loft, t.planes = planes ++ (#[] ++ #[] : Array (Array Span)).map (fun _ => (none : Option Plane)) →
      t.isTilted = false :=
    fun t e => by rw [isTilted, e]; exact flat'
  rw [ite_eq_right (by rw [ti _ rfl]; simp)] at h
  obtain ⟨rfl, fit, sh⟩ := finished_ok h
  simp only [fitting, Bool.and_eq_true, decide_eq_true_eq] at fit
  refine ⟨⟨by simpa using two, fun i hi => ?_, by simp [sS], fun i hi => ?_, by simpa using rows.1,
    fun k hk => by simpa using (rows.2 k hk).1, fun k hk i hi => ((rows.2 k hk).2 i (by simpa using hi)).1,
    fun k hk i hi => ((rows.2 k hk).2 i (by simpa using hi)).2, rfl, ti _ rfl, fit.2, by simpa using both,
    by simp; omega, sh⟩, fun e k hk => ?_, nat, traced, cuts, real, ho, by rw [← hL]; exact unit, rfl, ha.symm, hb.symm, t2, t1, hc, c2, fun i hi => ?_, hS.symm⟩
  · simp only [Array.size_map] at hi ⊢
    have := ho.rise i hi
    rw [getElem!_pos L i (by omega), getElem!_pos L (i + 1) hi] at this
    rw [getElem!_pos _ i (by simp; omega), getElem!_pos _ (i + 1) (by simpa using hi)]
    simpa using this
  · have := Array.all_eq_true.1 fit.1 i hi
    dsimp only at hi ⊢
    rw [getElem!_pos S i hi]
    simpa [around] using this
  · dsimp only at hk ⊢
    rw [line e] at hk ⊢
    rw [getElem!_pos _ k hk]
    simp [sS]
  · rw [c2] at hi
    have := c3 i hi
    rwa [getElem!_pos _ i (by rw [ex]; exact hi), Array.getElem_extract,
      ← getElem!_pos traced _ (by rw [t1]; split_ifs at hi ⊢ <;> omega)] at this

/-- The same for a straight skin. -/
theorem from_through {l : List Outline} {matching : Matching} {t : Loft} (flat : ∀ s ∈ l, s.tilt = none)
    (h : through l (skin := .straight) (matching := matching) = .ok t) :
    Made t ∧ Straight t ∧ ∃ traced cuts real, From l.toArray matching t traced cuts real :=
  let ⟨m, s, _, f⟩ := from_steps flat h
  ⟨m, s rfl, f⟩

end LeanKernel.Loft
