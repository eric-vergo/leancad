import Proofs.LoftSame
import Proofs.Height

/-!
# What the kernel has checked of a loft that it makes

In this file we prove that a loft, free or upright at its ends, that `Loft.through` makes of outlines that are not tilted has what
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
structure Orderly (l : Array Outline) (below above : End) : Prop where
  two : 2 ≤ l.size
  rise : ∀ i, i + 1 < l.size → l[i]!.height < l[i + 1]!.height
  between : ∀ i, 0 < i → i + 1 < l.size → l[i]!.point?.isSome = false
  one : ∃ i < l.size, l[i]!.point?.isSome = false
  low : l[0]!.point?.isSome = true → below = .free
  high : l[l.size - 1]!.point?.isSome = true → above = .free

theorem orderly_ok {l : Array Outline} {skin : Skin} {below above : End} (h : orderly l skin below above = .ok ()) :
    Orderly l below above ∧ (skin = .straight → below = .free ∧ above = .free) := by
  unfold orderly at h
  dsimp only at h
  obtain ⟨c1, h⟩ := guard_ok nofun h
  obtain ⟨c2, h⟩ := guard_ok nofun h
  split at h
  · exact (bind_ok h).elim fun _ x => nomatch x.1
  rename_i none
  obtain ⟨c3, h⟩ := guard_ok nofun h
  obtain ⟨c4, h⟩ := guard_ok nofun h
  obtain ⟨c5, h⟩ := guard_ok nofun h
  have free : ∀ e : End, (e != .free) = false → e = .free := fun e h => by
    cases e with
    | free => rfl
    | square | leaning => cases h
  simp only [Bool.or_eq_true, Bool.and_eq_true, not_or, not_and, Bool.not_eq_true] at c2 c5
  refine ⟨⟨by omega, fun i hi => ?_, fun i h0 hi => ?_, ?_, fun p => free _ (c5.1 p), fun p => free _ (c5.2 p)⟩, fun e => ?_⟩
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
  · subst e
    exact ⟨free _ (c2 rfl).1, free _ (c2 rfl).2⟩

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

/-- What `isSpline` has checked, for the numbers `a` and `b` of layers in which the skin is held. -/
structure SplineAt (z : Array ℚ) (low high : Option ℚ) (h : Array ℚ) (w : Array (Array Cubic)) (a b : ℕ) : Prop where
  lowFree : low = none → a = 0
  highFree : high = none → b = 0
  size : h.size = z.size + a + b
  layers : w.size + 1 = h.size
  first : h[0]! = z[0]!
  last : h[z.size + a + b - 1]! = z[z.size - 1]!
  knots : ∀ i < z.size, h[a + i]! = z[i]! + (if i = 0 then low.getD 0 else 0) - (if i + 1 = z.size then high.getD 0 else 0)
  rise : ∀ k < w.size, h[k]! < h[k + 1]!
  rows : ∀ k < w.size, (w[k]!).size = z.size
  below : ∀ k < w.size, ∀ i < z.size, ((w[k]!)[i]!)[0]! = if i = min (k - a) (z.size - 1) then 1 else 0
  above : ∀ k < w.size, ∀ i < z.size, ((w[k]!)[i]!)[0]! + ((w[k]!)[i]!)[1]! + ((w[k]!)[i]!)[2]! + ((w[k]!)[i]!)[3]! =
    if i = min (k + 1 - a) (z.size - 1) then 1 else 0
  still : ∀ k < w.size, k < a ∨ a + z.size ≤ k + 1 → ∀ i < z.size,
    ((w[k]!)[i]!)[1]! = 0 ∧ ((w[k]!)[i]!)[2]! = 0 ∧ ((w[k]!)[i]!)[3]! = 0
  start : a < w.size → ∀ i < z.size, (if low.isSome then ((w[a]!)[i]!)[1]! else ((w[a]!)[i]!)[2]!) = 0
  stop : ∀ k < w.size, k + 2 = a + z.size → ∀ i < z.size,
    (if high.isSome then ((w[k]!)[i]!)[1]! + 2 * ((w[k]!)[i]!)[2]! + 3 * ((w[k]!)[i]!)[3]! else
      ((w[k]!)[i]!)[2]! + 3 * ((w[k]!)[i]!)[3]!) = 0
  joins : ∀ k < w.size, a ≤ k → k + 2 < a + z.size → ∀ i < z.size,
    (((w[k]!)[i]!)[1]! + 2 * ((w[k]!)[i]!)[2]! + 3 * ((w[k]!)[i]!)[3]!) * (h[k + 2]! - h[k + 1]!) =
        ((w[k + 1]!)[i]!)[1]! * (h[k + 1]! - h[k]!) ∧
      (((w[k]!)[i]!)[2]! + 3 * ((w[k]!)[i]!)[3]!) * (h[k + 2]! - h[k + 1]!) ^ 2 =
        ((w[k + 1]!)[i]!)[2]! * (h[k + 1]! - h[k]!) ^ 2

theorem isSplineAt_spec {z : Array ℚ} {low high : Option ℚ} {h : Array ℚ} {w : Array (Array Cubic)} {a b : ℕ} (two : 2 ≤ z.size)
    (a0 : low = none → a = 0) (b0 : high = none → b = 0) (e : isSplineAt z low high h w a b = true) :
    SplineAt z low high h w a b := by
  unfold isSplineAt at e
  dsimp only at e
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range, decide_eq_true_eq] at e
  obtain ⟨⟨⟨⟨⟨e1, e2⟩, e3⟩, e4⟩, e5⟩, e6⟩ := e
  refine ⟨a0, b0, e1, e2, e3, e4, e5, fun k hk => (e6 k hk).1.1, fun k hk => (e6 k hk).1.2,
    fun k hk i hi => ((e6 k hk).2 i hi).1.1, fun k hk i hi => ((e6 k hk).2 i hi).1.2, fun k hk q i hi => ?_,
    fun hk i hi => ?_, fun k hk q i hi => ?_, fun k hk q q' i hi => ?_⟩
  · have := ((e6 k hk).2 i hi).2
    rw [ite_eq_left q] at this
    simpa [and_assoc] using this
  · have := ((e6 a hk).2 i hi).2
    rw [ite_eq_right (by omega)] at this
    simp only [Bool.and_eq_true, bne_self_eq_false, Bool.false_or] at this
    have := this.1
    split_ifs at this ⊢ <;> simpa using this
  · have := ((e6 k hk).2 i hi).2
    rw [ite_eq_right (by omega), ite_eq_left q] at this
    simp only [Bool.and_eq_true] at this
    have := this.2
    split_ifs at this ⊢ <;> simpa using this
  · have := ((e6 k hk).2 i hi).2
    rw [ite_eq_right (by omega), ite_eq_right (show ¬ k + 2 = a + z.size by omega)] at this
    simp only [Bool.and_eq_true, beq_iff_eq] at this
    exact this.2

theorem isSpline_spec {z : Array ℚ} {low high : Option ℚ} {h : Array ℚ} {w : Array (Array Cubic)} (two : 2 ≤ z.size)
    (e : isSpline z low high h w = true) : ∃ a b, SplineAt z low high h w a b := by
  refine ⟨_, _, isSplineAt_spec two (fun e => ?_) (fun e => ?_) e⟩ <;> simp [e]

/-- An end that is free or upright moves no outline. -/
theorem held_rest {e : End} {r : Option ℚ} (h : e.rest? = some r) {l : Array Span} {k : ℤ} {room sign : ℚ} {at_ : ℕ}
    {x : Option Held × Array (Array Span)} (ok : e.held l none k room sign at_ = .ok x) :
    x = (r.map fun hold => ⟨hold, none, sign⟩, #[]) := by
  have refuse_ : ∀ {hold : ℚ} {f : Unit → Res (Option Held × Array (Array Span))} {s : String},
      ((if hold < 0 then (refuse .invalid s : Res Unit) else pure ()) >>= f) = .ok x → f () = .ok x := fun h => by
    split_ifs at h
    · cases h
    · exact h
  cases e with
  | free => cases h; exact (Except.ok.inj ok).symm
  | square hold =>
    cases h
    unfold End.held at ok
    exact (Except.ok.inj (refuse_ ok)).symm
  | leaning a hold =>
    simp only [End.rest?] at h
    split_ifs at h with a0
    cases h
    subst a0
    unfold End.held at ok
    have ok := refuse_ ok
    exact (Except.ok.inj ok).symm

/-- The steps that a loft through the outlines `l` comes from. -/
structure From (l : Array Outline) (matching : Matching) (t : Loft) (traced : Array Outline.Traced) (cuts : Array Outline.Cuts)
    (real : Array (Array Span)) : Prop where
  orderly : ∃ below above, Orderly l below above
  unit : unitOf l.toList = .ok t.scale
  count : t.spans.size = l.size
  low : t.tips.1 = l[0]!.point?.isSome
  high : t.tips.2 = l[l.size - 1]!.point?.isSome
  traces : ∀ i < l.size, l[i]!.traced t.scale = .ok traced[i]!
  sizes : traced.size = l.size
  cut : Outline.cutsOf (traced.extract (if t.tips.1 then 1 else 0) (if t.tips.2 then l.size - 1 else l.size)) matching = .ok cuts
  size : real.size = (if t.tips.2 then l.size - 1 else l.size) - (if t.tips.1 then 1 else 0)
  pieces : ∀ i < real.size, (traced[(if t.tips.1 then 1 else 0) + i]!).cut (cuts[i]!) = .ok real[i]!
  spans : t.spans = (if t.tips.1 then #[real[0]!.map fun _ => traced[0]!.spans[0]!] else #[]) ++ real ++
    (if t.tips.2 then #[real[0]!.map fun _ => traced[l.size - 1]!.spans[0]!] else #[])

theorem from_steps {l : List Outline} {skin : Skin} {matching : Matching} {below above : End} {low high : Option ℚ} {t : Loft}
    (flat : ∀ s ∈ l, s.tilt = none) (hb : below.rest? = some low) (ha : above.rest? = some high)
    (h : through l (skin := skin) (matching := matching) (below := below) (above := above) = .ok t) :
    Made t ∧ (skin = .straight → Straight t ∧ t.heights = l.toArray.map (·.height)) ∧
      (skin = .smooth → isSpline (l.toArray.map (·.height)) low high t.heights t.weights = true) ∧
        ∃ traced cuts real, From l.toArray matching t traced cuts real := by
  unfold through at h
  have h := during_ok h
  obtain ⟨k, hk, h⟩ := bind_ok h
  obtain ⟨_, hq, unit⟩ := bind_ok hk
  obtain ⟨ho, straight⟩ := orderly_ok hq
  clear hq
  dsimp only at h
  obtain ⟨planes, hp, h⟩ := bind_ok h
  obtain ⟨traced, ht, h⟩ := bind_ok h
  obtain ⟨real, hr, h⟩ := bind_ok h
  obtain ⟨low', hl, h⟩ := bind_ok h
  obtain ⟨high', hh, h⟩ := bind_ok h
  obtain ⟨w, hw, h⟩ := bind_ok h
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
  have free : skin = .straight → low = none ∧ high = none := fun e => by
    obtain ⟨rfl, rfl⟩ := straight e
    exact ⟨(Option.some.inj hb).symm, (Option.some.inj ha).symm⟩
  have two := ho.two
  rw [none_ 0 (by omega)] at hl
  rw [none_ _ (by rw [p1]; simp only [Array.size_map]; omega)] at hh
  obtain rfl := held_rest hb hl
  obtain rfl := held_rest ha hh
  clear hl hh
  dsimp only at h hw
  generalize hL : l.toArray = L at *
  have pt : ∀ i < L.size, (L.map (·.point?.isSome))[i]! = (L[i]!).point?.isSome := fun i hi => by simp [hi]
  have e0 := pt 0 (by omega)
  have e1 := pt (L.size - 1) (by omega)
  simp only [Array.size_map] at h hw hr hc c1 c2 c3
  rw [e0, e1] at h hw hr hc c1 c2 c3
  generalize ha' : (L[0]!).point?.isSome = a at *
  generalize hb' : (L[L.size - 1]!).point?.isSome = b at *
  have both : a = true → b = true → L.size ≠ 2 := fun a1 b1 two => by
    obtain ⟨i, hi, q⟩ := ho.one
    rcases (show i = 0 ∨ i = L.size - 1 by omega) with rfl | rfl
    · rw [ha', a1] at q; cases q
    · rw [hb', b1] at q; cases q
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
  have weights : (skin = .straight → w = weigh (L.map (·.height)) S.size skin none none) ∧
      (skin = .smooth → isSpline (L.map (·.height)) low high w.1 w.2 = true) := by
    unfold layered at hw
    dsimp only at hw
    obtain ⟨-, hw⟩ := guard_ok nofun hw
    cases skin with
    | straight =>
      obtain ⟨rfl, rfl⟩ := free rfl
      exact ⟨fun _ => (Except.ok.inj hw).symm, nofun⟩
    | smooth =>
      refine ⟨nofun, fun _ => ?_⟩
      have m1 : ∀ (r : Option ℚ) (x : ℚ), (r.map fun hold => (⟨hold, none, x⟩ : Held)).all (·.way.isNone) = true := by
        rintro (_ | _) _ <;> rfl
      have m2 : ∀ (r : Option ℚ) (x : ℚ), (r.map fun hold => (⟨hold, none, x⟩ : Held)).map (·.hold) = r := by
        rintro (_ | _) _ <;> rfl
      rw [m1, m1, ite_eq_left (by rfl), m2, m2] at hw
      obtain ⟨c, hw⟩ := unless_ok nofun hw
      exact Except.ok.inj hw ▸ c
  clear hw
  obtain ⟨w1, w2⟩ := w
  obtain ⟨line, nat⟩ := weights
  dsimp only at line nat h
  have line : skin = .straight →
      w1 = L.map (·.height) ∧ w2 = (Array.range (L.size - 1)).map fun k => (Array.range S.size).map fun i =>
      #[if i = k then 1 else 0, (if i = k + 1 then 1 else 0) - (if i = k then 1 else 0), 0, 0] := fun e => by
    have := line e
    subst e
    rw [weigh_straight, Array.size_map] at this
    exact Prod.mk.inj this
  have a2 : a = true → low = none := fun q => by rw [ho.low (ha'.trans q)] at hb; exact (Option.some.inj hb).symm
  have b2 : b = true → high = none := fun q => by rw [ho.high (hb'.trans q)] at ha; exact (Option.some.inj ha).symm
  -- What both kinds of weights have: `own k` is the outline with the weight one at the height `k`.
  have rows : L.size ≤ w1.size ∧ w2.size + 1 = w1.size ∧ (∀ k, k + 1 < w1.size → w1[k]! < w1[k + 1]!) ∧
      (∀ k < w2.size, (w2[k]!).size = L.size) ∧ ∃ own : ℕ → ℕ, own 0 = 0 ∧ (a = true → own 1 = 1) ∧ own w2.size = L.size - 1 ∧
        ∀ k < w2.size, ∀ i < L.size, ((w2[k]!)[i]!)[0]! = (if i = own k then 1 else 0) ∧
          ((w2[k]!)[i]!)[0]! + ((w2[k]!)[i]!)[1]! + ((w2[k]!)[i]!)[2]! + ((w2[k]!)[i]!)[3]! = if i = own
            (k + 1) then 1 else 0 := by
    cases skin with
    | straight =>
      obtain ⟨rfl, rfl⟩ := line rfl
      refine ⟨by simp, by simp; omega, fun k hk => ?_, fun k hk => ?_, id, rfl, fun _ => rfl, by simp, fun k hk i hi => ?_⟩
      · have hk : k + 1 < L.size := by simpa using hk
        have := ho.rise k hk
        rw [getElem!_pos L k (by omega), getElem!_pos L (k + 1) hk] at this
        rw [getElem!_pos _ k (by simp; omega), getElem!_pos _ (k + 1) (by simpa using hk)]
        simpa using this
      · rw [getElem!_pos _ k hk, Array.getElem_map, Array.getElem_range]
        simp [sS]
      · rw [getElem!_pos _ k hk, Array.getElem_map, Array.getElem_range]
        rw [getElem!_pos _ i (by simpa [sS] using hi), Array.getElem_map, Array.getElem_range]
        constructor <;> simp
    | smooth =>
      obtain ⟨p, q, x⟩ := isSpline_spec (by simpa using two) (nat rfl)
      have x1 := x.size; have x2 := x.layers; have x3 := x.rows; have x4 := x.below; have x5 := x.above
      simp only [Array.size_map] at x1 x2 x3 x4 x5
      refine ⟨by omega, x2, fun k hk => x.rise k (by omega), x3, fun k => min (k - p) (L.size - 1), by simp, fun e => ?_, ?_,
        fun k hk i hi => ⟨x4 k hk i hi, x5 k hk i hi⟩⟩
      · have := x.lowFree (a2 e)
        dsimp only; omega
      · dsimp only; omega
  have flat' : (planes ++ (#[] ++ #[] : Array (Array Span)).map fun _ => (none : Option Plane)).any (·.isSome) = false := by
    rw [Array.any_eq_false]
    intro i hi
    have hi' : i < planes.size := by simpa using hi
    have := none_ i hi'
    rw [getElem!_pos planes i hi'] at this
    simp [this]
  have ti : ∀ t : Loft, t.planes = planes ++ (#[] ++ #[] : Array (Array Span)).map (fun _ => (none : Option Plane)) →
      t.isTilted = false :=
    fun t e => by rw [isTilted, e]; exact flat'
  rw [ite_eq_right (by rw [ti _ rfl]; simp)] at h
  obtain ⟨rfl, fit, sh⟩ := finished_ok h
  simp only [fitting, Bool.and_eq_true, decide_eq_true_eq] at fit
  obtain ⟨r1, r2, r3, r4, own, o1, o2, o3, r5⟩ := rows
  refine ⟨⟨by dsimp only; omega, by dsimp only; omega, r3, fun i hi => ?_, r2, by rw [sS]; exact r4, fun i hi => ?_, fun q i hi => ?_,
    fun k hk i hi => ?_, fun k hk i hi => ?_, rfl, ti _ rfl, fit.2, fun p q => ?_, by dsimp only; omega, sh⟩,
      fun e => ⟨⟨?_, fun k hk => ?_⟩, ?_⟩,
    nat, traced, cuts, real, ⟨_, _,
      ho⟩, by rw [← hL]; exact unit, sS, ha'.symm, hb'.symm, t2, t1, hc, c2, fun i hi => ?_, hS.symm⟩
  · have := Array.all_eq_true.1 fit.1 i hi
    dsimp only at hi ⊢
    rw [getElem!_pos S i hi]
    simpa [around] using this
  · have := (r5 0 (by omega) i (sS ▸ hi)).1
    rwa [o1] at this
  · have := (r5 0 (by omega) i (sS ▸ hi)).2
    rwa [zero_add, o2 q] at this
  · have := (r5 k (by dsimp only at hk; omega) i (sS ▸ hi)).2
    dsimp only at hk ⊢
    rwa [hk, o3] at this
  · dsimp only at hk ⊢
    rw [(r5 k (by omega) i (sS ▸ hi)).2, (r5 (k + 1) hk i (sS ▸ hi)).1]
  · have := both p q
    dsimp only; omega
  · dsimp only; rw [(line e).1, sS]; simp
  · dsimp only at hk ⊢
    obtain ⟨e1, e2⟩ := line e
    subst e1 e2
    rw [getElem!_pos _ k hk]
    simp [sS]
  · exact (line e).1
  · rw [c2] at hi
    have := c3 i hi
    rwa [getElem!_pos _ i (by rw [ex]; exact hi), Array.getElem_extract,
      ← getElem!_pos traced _ (by rw [t1]; split_ifs at hi ⊢ <;> omega)] at this

/-- The same for a straight skin. -/
theorem from_through {l : List Outline} {matching : Matching} {t : Loft} (flat : ∀ s ∈ l, s.tilt = none)
    (h : through l (skin := .straight) (matching := matching) = .ok t) :
    Made t ∧ Straight t ∧ ∃ traced cuts real, From l.toArray matching t traced cuts real :=
  let ⟨m, s, _, f⟩ := from_steps flat rfl rfl h
  ⟨m, (s rfl).1, f⟩

end LeanKernel.Loft
