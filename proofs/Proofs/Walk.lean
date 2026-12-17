/-
`Along.walk`: the legs a run of a crossing is measured by form one chain from where it sets out to its end, turning back at
each angle where the roots are one along the other root, the other way about.
-/
import Proofs.Swept

namespace LeanKernel

/-- Legs that go on from `pos`, on the root `high`, the way `ccw`, to `goal`: each from where the last came to, on the other
root and the other way about. -/
def Chain (goal : Turn) : Turn → Bool → Bool → List (Bool × Bool × Turn × Turn) → Prop
  | _, _, _, [] => False
  | pos, high, ccw, [(h, c, a, b)] => h = high ∧ c = ccw ∧ a = pos ∧ b = goal
  | pos, high, ccw, (h, c, a, b) :: rest => h = high ∧ c = ccw ∧ a = pos ∧ Chain goal b (!high) (!ccw) rest

/-- One step of the walk: it is at its end, or it goes on to an angle where the roots are one and walks on from there. -/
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

/-- **The legs `Along.walk` gives are one chain from where it sets out to its end**, each turning back where the last came to,
and there are no more of them than it was let go. -/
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

/-! ### Each leg goes to what comes first -/

theorem before_iff {a b : Bool × Surd} (ha : a.2.Fit) (hb : b.2.Fit) :
    Turn.before a b = true ↔ (a.1 = true ∧ b.1 = false) ∨ (a.1 = b.1 ∧ a.2.val < b.2.val) := by
  obtain ⟨x, p⟩ := a; obtain ⟨y, q⟩ := b
  unfold Turn.before
  cases x <;> cases y <;> simp [Surd.lt_spec ha hb]

/-- A turn's numbers, well made. -/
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

/-- What `Turn.first` finds is of the turns, that far on, and none of them comes before it. -/
theorem first_spec {pos : Turn} {ccw : Bool} (hp : pos.Fit) :
    ∀ (l : List Turn), (∀ t ∈ l, t.Fit) →
      match Turn.first pos ccw l with
      | none => ∀ t ∈ l, Turn.ahead pos ccw t = none
      | some (t, k) => t ∈ l ∧ Turn.ahead pos ccw t = some k ∧
          ∀ t' ∈ l, ∀ k', Turn.ahead pos ccw t' = some k' → Turn.before k' k = false := by
  intro l hl
  -- (As the fold goes on, of what it has seen.)
  let Inv := fun (seen : List Turn) (b : Option (Turn × (Bool × Surd))) => match b with
    | none => ∀ t ∈ seen, Turn.ahead pos ccw t = none
    | some (t, k) => t ∈ seen ∧ Turn.ahead pos ccw t = some k ∧
        ∀ t' ∈ seen, ∀ k', Turn.ahead pos ccw t' = some k' → Turn.before k' k = false
  have key : ∀ (r seen : List Turn) b, (∀ t ∈ seen ++ r, t.Fit) → Inv seen b →
      Inv (seen ++ r) (r.foldl (fun b t => match Turn.ahead pos ccw t, b with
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
      have fx : x.Fit := hf x (by simp)
      have fk : ∀ t ∈ seen, ∀ k, Turn.ahead pos ccw t = some k → k.2.Fit :=
        fun t m k h => ahead_fit hp (hf t (by simp [m])) h
      cases ha : Turn.ahead pos ccw x with
      | none =>
        cases b with
        | none => intro t m; simp at m; rcases m with m | rfl; exact hb t m; exact ha
        | some p =>
          obtain ⟨t, k⟩ := p
          obtain ⟨m, e, low⟩ := hb
          refine ⟨by simp [m], e, fun t' m' k' e' => ?_⟩
          simp at m'; rcases m' with m' | rfl; exact low t' m' k' e'; rw [ha] at e'; cases e'
      | some kx =>
        have fkx := ahead_fit hp fx ha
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
  have := key l [] none (by simpa using hl) (by intro t m; simp at m)
  unfold Turn.first
  exact this

theorem before_trans_not {a b c : Bool × Surd} (ha : a.2.Fit) (hb : b.2.Fit) (hc : c.2.Fit)
    (h1 : Turn.before a b = false) (h2 : Turn.before b c = false) : Turn.before a c = false := by
  rw [Bool.eq_false_iff] at *
  intro h
  rw [before_iff ha hc] at h; rw [Ne, before_iff ha hb] at h1; rw [Ne, before_iff hb hc] at h2
  obtain ⟨x, p⟩ := a; obtain ⟨y, q⟩ := b; obtain ⟨z, r⟩ := c
  cases x <;> cases y <;> cases z <;> simp_all <;> linarith

/-- **Each leg of `Along.walk` goes to what comes first on from where it is, the way it goes**: to its end, where that is on
the root it is on and no angle where the roots are one or cross comes before it; else to the first of the angles where the
roots are one, with none where they cross before it, and on from there. -/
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
  -- What is not before `k` of either, by the first of each.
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
  -- On to the first of the angles where the roots are one.
  have goesOn : (match B with
      | some (t, k) =>
        if (!Option.all (fun x => !Turn.before x.2 k) T) = true then do
          Except.error "a crossing that goes on through where it touches is not measured"
          let __do_lift ← Along.walk backs through goal toAt fuel t (!high) !ccw
          pure ((high, ccw, pos, t) :: __do_lift)
        else do
          let __do_lift ← Along.walk backs through goal toAt fuel t (!high) !ccw
          pure ((high, ccw, pos, t) :: __do_lift)
      | _ => Except.error "a crossing that does not come to its end") = Except.ok legs →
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

end LeanKernel
