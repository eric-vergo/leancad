import Proofs.Swept

/-!
# Walking a branch of an intersection curve

This file proves that the legs into which `Along.walk` splits a branch of an intersection curve on a cylinder form one
chain from its start to its end. At each angle where the two roots coincide, the walk turns back along the other root,
in the opposite direction. Each leg goes to the first such angle, or to the end, in the order of the angles.

## Main definitions

* `LeanKernel.Chain goal pos high ccw legs`: the legs run from `pos` to `goal`, each continuing from the end of the
  last on the other root in the opposite direction.
* `LeanKernel.Turn.Fit t`: the two numbers of the unit vector `t` are well-formed.
* `LeanKernel.aheadKey d`: the key `Turn.ahead` gives to the angle `d`.

## Main statements

* `LeanKernel.walk_chain`: the legs `Along.walk` gives form one chain.
* `LeanKernel.firstBy_spec`, `LeanKernel.first_spec`: `firstBy` and `Turn.first` find the first element by its key.
* `LeanKernel.next_spec`: `Along.next` gives the first corner after an angle along a root.
* `LeanKernel.walk_next`: each leg of `Along.walk` goes to the first point that comes after its start.
* `LeanKernel.ahead_before`: the order of `Turn.ahead` is the order of the angles.

## Tags

intersection curve, branch, double root, angle order, walk
-/

namespace LeanKernel

/-- `Chain goal pos high ccw legs` holds when the legs run from `pos`, on the root `high` in the direction `ccw`, to
`goal`, each starting where the last ended, on the other root and in the opposite direction. -/
def Chain (goal : Turn) : Turn → Bool → Bool → List (Bool × Bool × Turn × Turn) → Prop
  | _, _, _, [] => False
  | pos, high, ccw, [(h, c, a, b)] => h = high ∧ c = ccw ∧ a = pos ∧ b = goal
  | pos, high, ccw, (h, c, a, b) :: rest => h = high ∧ c = ccw ∧ a = pos ∧ Chain goal b (!high) (!ccw) rest

/-- One step of `Along.walk`: either it reaches its end, or it goes on to an angle where the roots coincide and walks on
from there. -/
theorem walk_step {backs through : List Turn} {goal : Turn} {toAt : Option Bool} {fuel : ℕ} {pos : Turn} {high ccw : Bool}
    {legs : List (Bool × Bool × Turn × Turn)} (h : Along.walk backs through goal toAt (fuel + 1) pos high ccw = .ok legs) :
    legs = [(high, ccw, pos, goal)] ∨
      ∃ t rest, legs = (high, ccw, pos, t) :: rest ∧ Along.walk backs through goal toAt fuel t (!high) (!ccw) = .ok rest := by
  unfold Along.walk at h
  simp only at h
  repeat' split at h
  all_goals first
    | (left; exact (Except.ok.inj h).symm)
    | (simp [bind, Except.bind] at h; done)
    | (right
       simp only [bind, Except.bind, pure, Except.pure] at h
       split at h
       · cases h
       · rename_i v hv
         exact ⟨_, v, (Except.ok.inj h).symm, hv⟩)

/-- The legs `Along.walk` gives form one chain from its start to its end, each turning back where the last ended, and
there are at most as many legs as the fuel allows. -/
theorem walk_chain {backs through : List Turn} {goal : Turn} {toAt : Option Bool} :
    ∀ (fuel : ℕ) (pos : Turn) (high ccw : Bool) {legs : List (Bool × Bool × Turn × Turn)},
      Along.walk backs through goal toAt fuel pos high ccw = .ok legs → Chain goal pos high ccw legs ∧ legs.length ≤ fuel := by
  intro fuel
  induction fuel with
  | zero => intro pos high ccw legs h; simp [Along.walk] at h
  | succ fuel ih =>
    intro pos high ccw legs h
    rcases walk_step h with rfl | ⟨t, rest, rfl, hw⟩
    · exact ⟨⟨rfl, rfl, rfl, rfl⟩, by simp⟩
    · obtain ⟨c, l⟩ := ih t (!high) (!ccw) hw
      refine ⟨?_, by simp; omega⟩
      cases rest with
      | nil => exact absurd c (by simp [Chain])
      | cons x xs => exact ⟨rfl, rfl, rfl, c⟩

/-! ### Each leg goes to the first point after its start -/

theorem before_iff {a b : Bool × Surd} (ha : a.2.Fit) (hb : b.2.Fit) :
    Turn.before a b = true ↔ (a.1 = true ∧ b.1 = false) ∨ (a.1 = b.1 ∧ a.2.val < b.2.val) := by
  obtain ⟨x, p⟩ := a; obtain ⟨y, q⟩ := b
  unfold Turn.before
  cases x <;> cases y <;> simp [Surd.lt_spec ha hb]

/-- `Turn.Fit t` holds when both numbers of the unit vector `t` are well-formed. -/
def Turn.Fit (t : Turn) : Prop := t.1.Fit ∧ t.2.Fit

theorem ahead_fit {pos x : Turn} {ccw : Bool} {k : Bool × Surd} (hp : pos.Fit) (hx : x.Fit)
    (h : Turn.ahead pos ccw x = some k) : k.2.Fit := by
  have e : ∀ a b : Turn, a.Fit → b.Fit → (a.1 * b.1 + a.2 * b.2).Fit :=
    fun a b ha hb => ((show a.1.Eq a.1.val from ⟨ha.1, rfl⟩).mul ⟨hb.1, rfl⟩ |>.add
      ((show a.2.Eq a.2.val from ⟨ha.2, rfl⟩).mul ⟨hb.2, rfl⟩)).1
  unfold Turn.ahead turnFrom at h
  have e1 := e x pos hx hp
  have e2 := e pos x hp hx
  have n1 := (Surd.neg_fit e1).1
  have n2 := (Surd.neg_fit e2).1
  cases ccw <;> simp only [Bool.false_eq_true, ite_false, ite_true] at h <;> split_ifs at h <;> cases h <;>
    dsimp only <;> first | exact e1 | exact e2 | exact n1 | exact n2

/-- `firstBy` gives an element of the list with its key such that no element has a key before it, or `none` when no
element has a key. -/
theorem firstBy_spec {β : Type} (key : β → Option (Bool × Surd)) :
    ∀ (l : List β), (∀ t ∈ l, ∀ k, key t = some k → k.2.Fit) →
      match firstBy key l with
      | none => ∀ t ∈ l, key t = none
      | some (t, k) => t ∈ l ∧ key t = some k ∧
          ∀ t' ∈ l, ∀ k', key t' = some k' → Turn.before k' k = false := by
  intro l hl
  -- The invariant of the fold, over the elements seen so far.
  let Inv := fun (seen : List β) (b : Option (β × (Bool × Surd))) => match b with
    | none => ∀ t ∈ seen, key t = none
    | some (t, k) => t ∈ seen ∧ key t = some k ∧
        ∀ t' ∈ seen, ∀ k', key t' = some k' → Turn.before k' k = false
  have step : ∀ (r seen : List β) b, (∀ t ∈ seen ++ r, ∀ k, key t = some k → k.2.Fit) → Inv seen b →
      Inv (seen ++ r) (r.foldl (fun b t => match key t, b with
        | none, _ => b
        | some k, none => some (t, k)
        | some k, some (_, k') => if Turn.before k k' then some (t, k) else b) b) := by
    intro r
    induction r with
    | nil => intro seen b _ hb; simpa using hb
    | cons x r ih =>
      intro seen b hf hb
      rw [List.foldl_cons, show seen ++ x :: r = (seen ++ [x]) ++ r by simp]
      apply ih _ _ (by simpa using hf)
      have fk : ∀ t ∈ seen, ∀ k, key t = some k → k.2.Fit :=
        fun t m k h => hf t (by simp [m]) k h
      cases ha : key x with
      | none =>
        cases b with
        | none => intro t m; simp at m; rcases m with m | rfl; exact hb t m; exact ha
        | some p =>
          obtain ⟨t, k⟩ := p
          obtain ⟨m, e, low⟩ := hb
          refine ⟨by simp [m], e, fun t' m' k' e' => ?_⟩
          simp at m'; rcases m' with m' | rfl; exact low t' m' k' e'; rw [ha] at e'; cases e'
      | some kx =>
        have fkx := hf x (by simp) kx ha
        cases b with
        | none =>
          refine ⟨by simp, ha, fun t' m' k' e' => ?_⟩
          simp at m'; rcases m' with m' | rfl
          · rw [hb t' m'] at e'; cases e'
          · rw [ha] at e'; obtain rfl := Option.some.inj e'
            exact Bool.eq_false_iff.2 fun h => by rw [before_iff fkx fkx] at h; rcases h with ⟨h1, h2⟩ | ⟨_, h⟩ <;> simp_all
        | some p =>
          obtain ⟨t, k⟩ := p
          obtain ⟨m, e, low⟩ := hb
          have fkk := fk t m k e
          dsimp only
          by_cases bk : Turn.before kx k = true
          · rw [if_pos bk]
            refine ⟨by simp, ha, fun t' m' k' e' => ?_⟩
            simp at m'; rcases m' with m' | rfl
            · have l1 := low t' m' k' e'
              have fk' := fk t' m' k' e'
              refine Bool.eq_false_iff.2 fun h => ?_
              rw [before_iff fk' fkx] at h; rw [before_iff fkx fkk] at bk
              have : Turn.before k' k = true := by
                rw [before_iff fk' fkk]
                rcases h with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases bk with ⟨b1, b2⟩ | ⟨b1, b2⟩ <;> simp_all <;> linarith
              simp [this] at l1
            · rw [ha] at e'; obtain rfl := Option.some.inj e'
              exact Bool.eq_false_iff.2 fun h => by rw [before_iff fkx fkx] at h; rcases h with ⟨h1, h2⟩ | ⟨_, h⟩ <;> simp_all
          · rw [if_neg bk]
            refine ⟨by simp [m], e, fun t' m' k' e' => ?_⟩
            simp at m'; rcases m' with m' | rfl
            · exact low t' m' k' e'
            · rw [ha] at e'; obtain rfl := Option.some.inj e'; simpa using bk
  have := step l [] none (by simpa using hl) (by intro t m; simp at m)
  unfold firstBy
  exact this

/-- `Turn.first` finds an element of the list together with its key, and no element of the list comes before it. -/
theorem first_spec {pos : Turn} {ccw : Bool} (hp : pos.Fit) :
    ∀ (l : List Turn), (∀ t ∈ l, t.Fit) →
      match Turn.first pos ccw l with
      | none => ∀ t ∈ l, Turn.ahead pos ccw t = none
      | some (t, k) => t ∈ l ∧ Turn.ahead pos ccw t = some k ∧
          ∀ t' ∈ l, ∀ k', Turn.ahead pos ccw t' = some k' → Turn.before k' k = false :=
  fun l hl => by
    have S := firstBy_spec (Turn.ahead pos ccw) l fun t m _ h => ahead_fit hp (hl t m) h
    unfold Turn.first
    revert S
    rcases firstBy (Turn.ahead pos ccw) l with _ | ⟨t, k⟩ <;> exact id

/-- `Along.next` gives the first corner after an angle along a root. It is a corner on that root, or on both, and no
other corner on it comes before it in the order of `Turn.ahead`, which is the order of the angles (`ahead_before`). A
corner at the angle itself comes last. -/
theorem next_spec {corners : List (Turn × Option Bool)} {pos : Turn} {high : Bool} (hp : pos.Fit)
    (hc : ∀ c ∈ corners, c.1.Fit) {c : Turn × Option Bool} (h : Along.next corners pos high = some c) :
    c ∈ corners ∧ c.2.all (· == high) = true ∧
      let key := fun (x : Turn) => if ((x.1 - pos.1).isZero && (x.2 - pos.2).isZero) then some (false, (1 : Surd))
        else Turn.ahead pos high x
      ∃ k, key c.1 = some k ∧ ∀ c' ∈ corners, c'.2.all (· == high) = true → ∀ k', key c'.1 = some k' →
        Turn.before k' k = false := by
  have S := firstBy_spec (fun (x : Turn × Option Bool) =>
    if ((x.1.1 - pos.1).isZero && (x.1.2 - pos.2).isZero) then some (false, (1 : Surd)) else Turn.ahead pos high x.1)
    (corners.filter fun (_, h) => h.all (· == high)) (fun t m k e => by
      split at e
      · cases e; exact Surd.fit_ofRat 1
      · exact ahead_fit hp (hc t (List.mem_filter.1 m).1) e)
  unfold Along.next at h
  simp only [Option.map_eq_some_iff] at h
  obtain ⟨⟨t, k⟩, hf, rfl⟩ := h
  rw [hf] at S
  obtain ⟨m, e, low⟩ := S
  have m' := List.mem_filter.1 m
  exact ⟨m'.1, m'.2, k, e, fun c' mc hc' k' e' => low c' (List.mem_filter.2 ⟨mc, hc'⟩) k' e'⟩

theorem before_trans_not {a b c : Bool × Surd} (ha : a.2.Fit) (hb : b.2.Fit) (hc : c.2.Fit)
    (h1 : Turn.before a b = false) (h2 : Turn.before b c = false) : Turn.before a c = false := by
  rw [Bool.eq_false_iff] at *
  intro h
  rw [before_iff ha hc] at h; rw [Ne, before_iff ha hb] at h1; rw [Ne, before_iff hb hc] at h2
  obtain ⟨x, p⟩ := a; obtain ⟨y, q⟩ := b; obtain ⟨z, r⟩ := c
  cases x <;> cases y <;> cases z <;> simp_all <;> linarith

/-- Each leg of `Along.walk` goes to the first point after its start in its direction. It goes to the end when the end
is on its root and no angle where the roots coincide or cross comes before it. Otherwise it goes to the first angle
where the roots coincide, with no angle where they cross before it, and the walk continues from there. -/
theorem walk_next {backs through : List Turn} {goal : Turn} {toAt : Option Bool} {fuel : ℕ} {pos : Turn} {high ccw : Bool}
    {legs : List (Bool × Bool × Turn × Turn)} (hp : pos.Fit) (hg : goal.Fit) (fb : ∀ t ∈ backs, t.Fit)
    (ft : ∀ t ∈ through, t.Fit) (h : Along.walk backs through goal toAt (fuel + 1) pos high ccw = .ok legs) :
    (legs = [(high, ccw, pos, goal)] ∧ toAt.all (· == high) = true ∧ ∃ k, Turn.ahead pos ccw goal = some k ∧
      ∀ t ∈ backs ++ through, ∀ k', Turn.ahead pos ccw t = some k' → Turn.before k' k = false) ∨
    ∃ t k rest, t ∈ backs ∧ Turn.ahead pos ccw t = some k ∧
      (∀ t' ∈ backs ++ through, ∀ k', Turn.ahead pos ccw t' = some k' → Turn.before k' k = false) ∧
      legs = (high, ccw, pos, t) :: rest ∧ Along.walk backs through goal toAt fuel t (!high) (!ccw) = .ok rest := by
  have SB := first_spec (ccw := ccw) hp backs fb
  have ST := first_spec (ccw := ccw) hp through ft
  unfold Along.walk at h
  simp only at h
  generalize hB : Turn.first pos ccw backs = B at h SB
  generalize hT : Turn.first pos ccw through = T at h ST
  -- No element of either list comes before `k` when the first of each does not.
  have notB : ∀ k : Bool × Surd, k.2.Fit → (B.all fun x => !Turn.before x.2 k) = true →
      ∀ t ∈ backs, ∀ k', Turn.ahead pos ccw t = some k' → Turn.before k' k = false := by
    intro k fk nb t m k' e
    cases B with
    | none => rw [SB t m] at e; cases e
    | some p =>
      obtain ⟨tb, kb⟩ := p
      obtain ⟨mb, eb, low⟩ := SB
      simp only [Option.all_some, Bool.not_eq_true'] at nb
      exact before_trans_not (ahead_fit hp (fb t m) e) (ahead_fit hp (fb tb mb) eb) fk (low t m k' e) nb
  have notT : ∀ k : Bool × Surd, k.2.Fit → (T.all fun x => !Turn.before x.2 k) = true →
      ∀ t ∈ through, ∀ k', Turn.ahead pos ccw t = some k' → Turn.before k' k = false := by
    intro k fk nb t m k' e
    cases T with
    | none => rw [ST t m] at e; cases e
    | some p =>
      obtain ⟨tb, kb⟩ := p
      obtain ⟨mb, eb, low⟩ := ST
      simp only [Option.all_some, Bool.not_eq_true'] at nb
      exact before_trans_not (ahead_fit hp (ft t m) e) (ahead_fit hp (ft tb mb) eb) fk (low t m k' e) nb
  have both : ∀ k : Bool × Surd, k.2.Fit → (B.all fun x => !Turn.before x.2 k) = true →
      (T.all fun x => !Turn.before x.2 k) = true →
      ∀ t ∈ backs ++ through, ∀ k', Turn.ahead pos ccw t = some k' → Turn.before k' k = false := by
    intro k fk b t t' m
    rcases List.mem_append.1 m with m | m
    · exact notB k fk b t' m
    · exact notT k fk t t' m
  -- Otherwise the leg goes to the first angle where the roots coincide.
  have goesOn : (match B with
      | some (t, k) =>
        if (!Option.all (fun x => !Turn.before x.2 k) T) = true then do
          Except.error (Refusal.mk .unsupported "a crossing that goes on through where it touches is not measured" [] none none)
          let __do_lift ← Along.walk backs through goal toAt fuel t (!high) !ccw
          pure ((high, ccw, pos, t) :: __do_lift)
        else do
          let __do_lift ← Along.walk backs through goal toAt fuel t (!high) !ccw
          pure ((high, ccw, pos, t) :: __do_lift)
      | _ => Except.error (Refusal.mk .undecided "a crossing that does not come to its end" [] none none)) = Except.ok legs →
      ∃ t k rest, t ∈ backs ∧ Turn.ahead pos ccw t = some k ∧
        (∀ t' ∈ backs ++ through, ∀ k', Turn.ahead pos ccw t' = some k' → Turn.before k' k = false) ∧
        legs = (high, ccw, pos, t) :: rest ∧ Along.walk backs through goal toAt fuel t (!high) (!ccw) = .ok rest := by
    intro g
    cases B with
    | none => cases g
    | some p =>
      obtain ⟨t, k⟩ := p
      obtain ⟨mt, et, low⟩ := SB
      dsimp only at g
      by_cases c : (!Option.all (fun x => !Turn.before x.2 k) T) = true
      · rw [if_pos c] at g; simp [bind, Except.bind] at g
      · rw [if_neg c] at g
        simp only [Bool.not_eq_true', Bool.not_eq_false] at c
        simp only [bind, Except.bind, pure, Except.pure] at g
        split at g
        · cases g
        · rename_i v hv
          refine ⟨t, k, v, mt, et, fun t' m' k' e' => ?_, (Except.ok.inj g).symm, hv⟩
          rcases List.mem_append.1 m' with m' | m'
          · exact low t' m' k' e'
          · exact notT k (ahead_fit hp (fb t mt) et) c t' m' k' e'
  by_cases hA : toAt.all (· == high) = true
  · rw [if_pos hA] at h
    cases hk : Turn.ahead pos ccw goal with
    | none => rw [hk] at h; exact Or.inr (goesOn h)
    | some k =>
      rw [hk] at h
      dsimp only at h
      by_cases hc : (Option.all (fun x => !Turn.before x.2 k) B && Option.all (fun x => !Turn.before x.2 k) T) = true
      · rw [if_pos hc] at h
        simp only [Bool.and_eq_true] at hc
        exact Or.inl ⟨(Except.ok.inj h).symm, hA, k, rfl, both k (ahead_fit hp hg hk) hc.1 hc.2⟩
      · rw [if_neg hc] at h; exact Or.inr (goesOn h)
  · rw [if_neg hA] at h; exact Or.inr (goesOn h)

/-! ### The order of `Turn.ahead` is the order of the angles -/

open Real

/-- `aheadKey d` is the key `Turn.ahead` gives to the angle `d`: angles up to `π` come first, by decreasing cosine, and
the rest after them, by increasing cosine. -/
noncomputable def aheadKey (d : ℝ) : Prop × ℝ := (d ≤ π, if d ≤ π then -cos d else cos d)

/-- Of two angles in `(0, 2π)`, one comes before the other in the order of `Turn.ahead` exactly when it is smaller. -/
theorem key_order {d e : ℝ} (d0 : 0 < d) (d1 : d < 2 * π) (e0 : 0 < e) (e1 : e < 2 * π) :
    ((d ≤ π ∧ ¬ e ≤ π) ∨ ((d ≤ π ↔ e ≤ π) ∧ (aheadKey d).2 < (aheadKey e).2)) ↔ d < e := by
  -- The cosine decreases on `[0, π]`, and beyond `π` the cosine of `x` is that of `2π - x`.
  have fall : ∀ x y, 0 ≤ x → x ≤ π → 0 ≤ y → y ≤ π → (cos y < cos x ↔ x < y) := fun x y hx hx' hy hy' => by
    constructor
    · intro h; by_contra k; push Not at k
      rcases k.lt_or_eq with k | k
      · exact absurd (cos_lt_cos_of_nonneg_of_le_pi hy hx' k) (not_lt.2 h.le)
      · rw [k] at h; exact lt_irrefl _ h
    · exact cos_lt_cos_of_nonneg_of_le_pi hx hy'
  have back : ∀ x, cos x = cos (2 * π - x) := fun x => by rw [cos_sub, cos_two_pi, sin_two_pi]; ring
  unfold aheadKey
  by_cases hd : d ≤ π <;> by_cases he : e ≤ π
  · simp only [hd, he, if_true, true_and, not_true, and_false, false_or, iff_true, neg_lt_neg_iff]
    exact fall d e d0.le hd e0.le he
  · simp only [hd, he, if_true, if_false, true_and, not_false_eq_true, true_or, true_iff]
    push Not at he; linarith
  · simp only [hd, he, ite_true, ite_false, not_true_eq_false, false_and, and_false, false_or, false_iff, not_lt]
    push Not at hd; linarith
  · simp only [hd, he, if_false, false_and, false_or, iff_self, true_and, not_false_eq_true]
    push Not at hd he
    rw [back d, back e, fall (2 * π - e) (2 * π - d) (by linarith) (by linarith) (by linarith) (by linarith)]
    constructor <;> intro h <;> linarith

/-- The key `Turn.ahead` gives in terms of the angle `d` to a unit vector, in its direction: `none` when `d` is `2π`,
that is, at the starting vector itself, and otherwise the key of that angle. -/
theorem ahead_of {c s : Surd} {d : ℝ} (fc : c.Fit) (fs : s.Fit) (hc : c.val = cos d) (hs : s.val = sin d) (d0 : 0 < d)
    (d1 : d ≤ 2 * π) :
    (if (s.isZero && decide (c.sign > 0)) = true then none
      else if (decide (s.sign > 0) || s.isZero) = true then some (true, -c) else some (false, c)) =
      if d = 2 * π then none else some (decide (d ≤ π), if d ≤ π then -c else c) := by
  have es : s.Eq (sin d) := ⟨fs, hs⟩
  have ec : c.Eq (cos d) := ⟨fc, hc⟩
  have z := es.isZero
  have sp := es.pos_iff
  have cp := ec.pos_iff
  have p := pi_pos
  by_cases w : d = 2 * π
  · subst w
    rw [if_pos rfl, if_pos]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨z.2 sin_two_pi, cp.2 (by rw [cos_two_pi]; norm_num)⟩
  · rw [if_neg w]
    have dl : d < 2 * π := lt_of_le_of_ne d1 w
    by_cases h : d ≤ π
    · have s0 : 0 ≤ sin d := sin_nonneg_of_nonneg_of_le_pi d0.le h
      rw [if_neg, if_pos, decide_eq_true h, if_pos h]
      · simp only [Bool.or_eq_true, decide_eq_true_eq]
        rcases s0.lt_or_eq with k | k
        · exact Or.inl (sp.2 k)
        · exact Or.inr (z.2 k.symm)
      · simp only [Bool.and_eq_true, decide_eq_true_eq, not_and]
        intro k; rw [cp]
        have : sin d = 0 := z.1 k
        have : d = π := by
          rcases h.lt_or_eq with h | h
          · exact absurd this (sin_pos_of_pos_of_lt_pi d0 h).ne'
          · exact h
        rw [this, cos_pi]; norm_num
    · push Not at h
      have sn : sin d < 0 := by
        have := sin_pos_of_pos_of_lt_pi (x := d - π) (by linarith) (by linarith)
        rw [sin_sub_pi] at this; linarith
      rw [if_neg, if_neg, decide_eq_false (not_le.2 h), if_neg (not_le.2 h)]
      · simp only [Bool.or_eq_true, decide_eq_true_eq, not_or]
        exact ⟨fun k => by linarith [sp.1 k], fun k => by linarith [z.1 k]⟩
      · simp only [Bool.and_eq_true, not_and]
        intro k; linarith [z.1 k]

/-- The order of `Turn.ahead` is the order of the angles: of two unit vectors, neither the starting one, one comes
before the other exactly when the angle to it, in the given direction, is smaller. -/
theorem ahead_before {a x y : Turn} {ccw : Bool} (ha : a.Fit) (hx : x.Fit) (hy : y.Fit)
    (ua : a.1.val ^ 2 + a.2.val ^ 2 = 1) (ux : x.1.val ^ 2 + x.2.val ^ 2 = 1) (uy : y.1.val ^ 2 + y.2.val ^ 2 = 1)
    {kx ky : Bool × Surd} (ex : Turn.ahead a ccw x = some kx) (ey : Turn.ahead a ccw y = some ky) :
    Turn.before kx ky = true ↔
      (if ccw then Coedge.angle a x else Coedge.angle x a).val < (if ccw then Coedge.angle a y else Coedge.angle y a).val := by
  -- The key of each, in terms of the angle to it.
  have one : ∀ {t : Turn} {k : Bool × Surd}, t.Fit → t.1.val ^ 2 + t.2.val ^ 2 = 1 → Turn.ahead a ccw t = some k →
      let d := (if ccw then Coedge.angle a t else Coedge.angle t a).val
      0 < d ∧ d < 2 * π ∧ k.2.Fit ∧ k.1 = decide (d ≤ π) ∧ k.2.val = (aheadKey d).2 := by
    intro t k ht ut e
    have fk := ahead_fit ha ht e
    unfold Turn.ahead turnFrom at e
    cases ccw
    · obtain ⟨-, l, h, c, s⟩ := angle_spec ht.1 ht.2 ha.1 ha.2 ut ua
      have F := (show (t.1 * a.1 + t.2 * a.2).Eq _ from ((show t.1.Eq t.1.val from ⟨ht.1, rfl⟩).mul
        ⟨ha.1, rfl⟩).add ((show t.2.Eq t.2.val from ⟨ht.2, rfl⟩).mul ⟨ha.2, rfl⟩))
      have G := (show (t.1 * a.2 - t.2 * a.1).Eq _ from ((show t.1.Eq t.1.val from ⟨ht.1, rfl⟩).mul
        ⟨ha.2, rfl⟩).sub ((show t.2.Eq t.2.val from ⟨ht.2, rfl⟩).mul ⟨ha.1, rfl⟩))
      simp only [Bool.false_eq_true, if_false] at e ⊢
      rw [ahead_of F.1 G.1 (F.2.trans c.symm) (G.2.trans s.symm) l h] at e
      split_ifs at e with w hle <;> cases e <;> refine ⟨l, lt_of_le_of_ne h w, fk, rfl, ?_⟩ <;> unfold aheadKey <;>
        simp only [hle, ite_true, ite_false, Surd.val_neg, F.2, c]
    · obtain ⟨-, l, h, c, s⟩ := angle_spec ha.1 ha.2 ht.1 ht.2 ua ut
      have F := (show (a.1 * t.1 + a.2 * t.2).Eq _ from ((show a.1.Eq a.1.val from ⟨ha.1, rfl⟩).mul
        ⟨ht.1, rfl⟩).add ((show a.2.Eq a.2.val from ⟨ha.2, rfl⟩).mul ⟨ht.2, rfl⟩))
      have G := (show (a.1 * t.2 - a.2 * t.1).Eq _ from ((show a.1.Eq a.1.val from ⟨ha.1, rfl⟩).mul
        ⟨ht.2, rfl⟩).sub ((show a.2.Eq a.2.val from ⟨ha.2, rfl⟩).mul ⟨ht.1, rfl⟩))
      simp only [if_true] at e ⊢
      rw [ahead_of F.1 G.1 (F.2.trans c.symm) (G.2.trans s.symm) l h] at e
      split_ifs at e with w hle <;> cases e <;> refine ⟨l, lt_of_le_of_ne h w, fk, rfl, ?_⟩ <;> unfold aheadKey <;>
        simp only [hle, ite_true, ite_false, Surd.val_neg, F.2, c]
  obtain ⟨x0, x1, fx, kx1, kx2⟩ := one hx ux ex
  obtain ⟨y0, y1, fy, ky1, ky2⟩ := one hy uy ey
  rw [before_iff fx fy, kx1, ky1, kx2, ky2, ← key_order x0 x1 y0 y1]
  simp only [decide_eq_true_eq, decide_eq_false_iff_not, decide_eq_decide]

end LeanKernel
