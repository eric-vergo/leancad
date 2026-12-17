/-
`Along.meets`: what a surface comes to along a crossing, `A + B w` where `w² = D`, so that it is nothing on the crossing just
where `A² - B² D` is.
-/
import Proofs.Meets
import Proofs.Swing

namespace LeanKernel
open Polynomial

/-- A row of `Turned`s as a polynomial in `w`, and what it comes to at `t` and `w`. -/
def WAt (t w : ℝ) : List Turned → ℝ → Prop
  | [], x => x = 0
  | c :: l, x => ∃ y z, Turned.At t c y ∧ WAt t w l z ∧ x = y + w * z

/-- What a `Wed` comes to at `t` and `w`. -/
def Wed.At (t w : ℝ) (a : Wed) (x : ℝ) : Prop := WAt t w a.c x

theorem zero_at (t : ℝ) : Turned.At t Wed.zero 0 :=
  ⟨⟨fun _ m => by simp [Wed.zero] at m, fun _ m => by simp [Wed.zero] at m⟩, by simp [Wed.zero, Poly.real]⟩

/-- Two rows number by number, by a way of putting two together that goes through `w`. -/
theorem zip_at {t w : ℝ} {F : Turned → Turned → Turned} {g : ℝ → ℝ → ℝ}
    (hF : ∀ {a b x y}, Turned.At t a x → Turned.At t b y → Turned.At t (F a b) (g x y))
    (hg : ∀ a b c d, g (a + w * b) (c + w * d) = g a c + w * g b d) (h0 : g 0 0 = 0) :
    ∀ {l m : List Turned} {x y : ℝ}, WAt t w l x → WAt t w m y → WAt t w (Wed.zip F l m) (g x y)
  | [], m, x, y, hl, hm => by
    simp only [WAt] at hl; subst hl
    induction m generalizing y with
    | nil => simp only [WAt] at hm; subst hm; simp [Wed.zip, WAt, h0]
    | cons c m ih =>
      obtain ⟨y0, z, hc, hz, rfl⟩ := hm
      refine ⟨g 0 y0, g 0 z, hF (zero_at t) hc, ?_, by rw [← hg, mul_zero, add_zero]⟩
      have := ih z hz; simpa [Wed.zip] using this
  | c :: l, m, x, y, hl, hm => by
    obtain ⟨x0, z, hc, hz, rfl⟩ := hl
    cases m with
    | nil =>
      simp only [WAt] at hm; subst hm
      refine ⟨g x0 0, g z 0, hF hc (zero_at t), zip_at hF hg h0 hz (by simp [WAt]), ?_⟩
      rw [← hg, mul_zero, add_zero]
    | cons d m =>
      obtain ⟨y0, z', hd, hz', rfl⟩ := hm
      exact ⟨g x0 y0, g z z', hF hc hd, zip_at hF hg h0 hz hz', hg _ _ _ _⟩

theorem map_at {t w : ℝ} {c : Turned} {v : ℝ} (hc : Turned.At t c v) :
    ∀ {m : List Turned} {y : ℝ}, WAt t w m y → WAt t w (m.map (c * ·)) (v * y)
  | [], y, h => by simp only [WAt] at h; subst h; simp [WAt]
  | d :: m, y, h => by
    obtain ⟨y0, z, hd, hz, rfl⟩ := h
    exact ⟨v * y0, v * z, (turned_alike t).mul hc hd, map_at hc hz, by ring⟩

theorem wed_alike (t w : ℝ) : Alike (Wed.At t w) where
  add h k := zip_at (turned_alike t).add (fun _ _ _ _ => by ring) (by ring) h k
  sub h k := zip_at (turned_alike t).sub (fun _ _ _ _ => by ring) (by ring) h k
  mul {a b c d} h k := by
    obtain ⟨l⟩ := a
    change WAt t w l b at h
    change WAt t w (l.foldr _ []) (b * d)
    induction l generalizing b with
    | nil => simp only [WAt] at h; subst h; simp [WAt]
    | cons x l ih =>
      obtain ⟨v, z, hx, hz, rfl⟩ := h
      rw [List.foldr_cons]
      have := zip_at (turned_alike t).add (fun _ _ _ _ => by ring) (by ring) (map_at hx k)
        (show WAt t w (Wed.zero :: _) (0 + w * (z * d)) from ⟨0, z * d, zero_at t, ih hz, rfl⟩)
      convert this using 1; ring
  of hx := ⟨_, 0, (turned_alike t).of hx, rfl, by simp⟩

/-- **`Wed.split` is the polynomial in `w` where `w² = d`**: `A + B w`. -/
theorem split_spec {t w : ℝ} {D : Turned} {d : ℝ} (hD : Turned.At t D d) (hw : w ^ 2 = d) :
    ∀ {l : List Turned} {x : ℝ}, WAt t w l x →
      ∃ α β, Turned.At t (Wed.split ⟨l⟩ D).1 α ∧ Turned.At t (Wed.split ⟨l⟩ D).2 β ∧ x = α + β * w
  | [], x, h => by simp only [WAt] at h; subst h; exact ⟨0, 0, zero_at t, zero_at t, by ring⟩
  | c :: l, x, h => by
    obtain ⟨y, z, hc, hz, rfl⟩ := h
    obtain ⟨α, β, hA, hB, rfl⟩ := split_spec hD hw hz
    refine ⟨y + d * β, α, (turned_alike t).add hc ((turned_alike t).mul hD hB), hA, ?_⟩
    rw [← hw]; ring

/-- A crossing's numbers, well made. -/
def Along.Fit (a : Along) : Prop :=
  V3.Fit a.c ∧ V3.Fit a.k ∧ V3.Fit a.e ∧ V3.Fit a.f ∧
  a.mean.1.Fit ∧ a.mean.2.1.Fit ∧ a.mean.2.2.1.Fit ∧ a.mean.2.2.2.1.Fit ∧ a.mean.2.2.2.2.1.Fit ∧ a.mean.2.2.2.2.2.Fit ∧
  (∀ p q r, a.root = some (p, q, r) → p.Fit ∧ q.Fit ∧ r.Fit) ∧ (∀ h, a.flare = some h → h.Fit)

/-- Its mean at the turn `(X, Y)`. -/
noncomputable def Along.meanAt (a : Along) (X Y : ℝ) : ℝ :=
  a.mean.1.val + a.mean.2.1.val * X + a.mean.2.2.1.val * Y + a.mean.2.2.2.1.val * X * X + a.mean.2.2.2.2.1.val * Y * Y +
    a.mean.2.2.2.2.2.val * X * Y

/-- What is under its root at the turn `(X, Y)`. -/
noncomputable def Along.underAt (a : Along) (X : ℝ) : ℝ :=
  match a.root with
  | some (p, q, r) => p.val * X * X + q.val * X + r.val
  | none => 0

/-- Its point at the turn `(X, Y)`, `w` from its mean. -/
noncomputable def Along.pointAt (a : Along) (X Y w : ℝ) : V3 ℝ :=
  let z := a.meanAt X Y + w
  let one := fun (c e f k : Surd) => match a.flare with
    | none => c.val + e.val * X + f.val * Y + k.val * z
    | some h => c.val + z * (e.val * X + f.val * Y + h.val * k.val)
  ⟨one a.c.x a.e.x a.f.x a.k.x, one a.c.y a.e.y a.f.y a.k.y, one a.c.z a.e.z a.f.z a.k.z⟩

/-- The turn of the tangent `t` of half the angle, from `e` or, `far`, from `-e`. -/
noncomputable def turnAt (far : Bool) (t : ℝ) : ℝ × ℝ :=
  let k : ℝ := if far then -1 else 1
  (k * (1 - t ^ 2) / (1 + t ^ 2), k * (2 * t) / (1 + t ^ 2))

/-- **What a surface comes to along a crossing** (`Along.onTurn`, `Wed.split`): at the tangent `t` and `w` from the mean,
`w²` what is under the root there, it is `A + B w`, of the two polynomials in `t` it gives. -/
theorem onTurn_spec {a : Along} (ha : a.Fit) {s : Surf} (hs : s.Fit) (far : Bool) (t w : ℝ)
    (hw : w ^ 2 = a.underAt (turnAt far t).1) :
    Turned.At t (a.onTurn far).2 (a.underAt (turnAt far t).1) ∧
    ∃ α β, Turned.At t ((s.poly (α := Wed) (a.onTurn far).1).split (a.onTurn far).2).1 α ∧
      Turned.At t ((s.poly (α := Wed) (a.onTurn far).1).split (a.onTurn far).2).2 β ∧
      α + β * w = s.poly (a.pointAt (turnAt far t).1 (turnAt far t).2 w) := by
  obtain ⟨c, kk, e, f, ⟨n, mx, my, xx, yy, xy⟩, root, flare⟩ := a
  obtain ⟨hc, hk, he, hf, h1, h2, h3, h4, h5, h6, hr, hh⟩ := ha
  have T := turned_alike t
  have p0 : (1 + t ^ 2) ≠ 0 := by positivity
  have kf : (if far then (-1 : Surd) else 1).Fit := by split <;> first | exact (Surd.neg_fit Poly.fit_one).1 | exact Poly.fit_one
  have kv : (if far then (-1 : Surd) else 1).val = if far then -1 else 1 := by
    split <;> simp [Surd.val_neg, Surd.val_one]
  set k : Surd := if far then -1 else 1 with hkdef
  have hX : Turned.At t ⟨Poly.trim [k, 0, -k], 1⟩ (turnAt far t).1 := by
    have r := Poly.trim_spec (l := [k, 0, -k]) (fun x m => by
      simp at m; rcases m with rfl | rfl | rfl
      · exact kf
      · exact Poly.fit_zero
      · exact (Surd.neg_fit kf).1)
    refine ⟨r.1, ?_⟩
    change (Poly.trim _).real.eval t = _
    rw [r.2.1]; simp [Surd.val_neg, Poly.val_zero, turnAt, kv]; field_simp; split <;> ring
  have hY : Turned.At t ⟨Poly.trim [0, 2 * k], 1⟩ (turnAt far t).2 := by
    have two := (eqNat 2).mul ⟨kf, rfl⟩
    have r := Poly.trim_spec (l := [0, 2 * k]) (fun x m => by
      simp at m; rcases m with rfl | rfl
      · exact Poly.fit_zero
      · exact two.1)
    refine ⟨r.1, ?_⟩
    change (Poly.trim _).real.eval t = _
    rw [r.2.1]; simp [Poly.val_zero, turnAt, two.2, kv]; field_simp
  set xv := (turnAt far t).1
  set yv := (turnAt far t).2
  have of : ∀ {x : Surd}, x.Fit → Turned.At t (Arith.of x) x.val := fun h => T.of h
  have hM : Turned.At t (Arith.of n + Arith.of mx * ⟨Poly.trim [k, 0, -k], 1⟩ + Arith.of my * ⟨Poly.trim [0, 2 * k], 1⟩ +
      Arith.of xx * ⟨Poly.trim [k, 0, -k], 1⟩ * ⟨Poly.trim [k, 0, -k], 1⟩ + Arith.of yy * ⟨Poly.trim [0, 2 * k], 1⟩ *
      ⟨Poly.trim [0, 2 * k], 1⟩ + Arith.of xy * ⟨Poly.trim [k, 0, -k], 1⟩ * ⟨Poly.trim [0, 2 * k], 1⟩)
      (Along.meanAt ⟨c, kk, e, f, (n, mx, my, xx, yy, xy), root, flare⟩ xv yv) :=
    T.add (T.add (T.add (T.add (T.add (of h1) (T.mul (of h2) hX)) (T.mul (of h3) hY)) (T.mul (T.mul (of h4) hX) hX))
      (T.mul (T.mul (of h5) hY) hY)) (T.mul (T.mul (of h6) hX) hY)
  have hD : Turned.At t (Along.onTurn ⟨c, kk, e, f, (n, mx, my, xx, yy, xy), root, flare⟩ far).2
      (Along.underAt ⟨c, kk, e, f, (n, mx, my, xx, yy, xy), root, flare⟩ xv) := by
    rcases root with _ | ⟨p, q, r⟩
    · exact zero_at t
    · obtain ⟨fp, fq, fr⟩ := hr p q r rfl
      exact T.add (T.add (T.mul (T.mul (of fp) hX) hX) (T.mul (of fq) hX)) (of fr)
  refine ⟨hD, ?_⟩
  have W := wed_alike t w
  have one : ∀ {x : Turned} {v : ℝ}, Turned.At t x v → Wed.At t w ⟨[x]⟩ v := fun h => ⟨_, 0, h, rfl, by ring⟩
  have two : ∀ {x y : Turned} {v u : ℝ}, Turned.At t x v → Turned.At t y u → Wed.At t w ⟨[x, y]⟩ (v + w * u) :=
    fun h k => ⟨_, _, h, one k, rfl⟩
  set mv := Along.meanAt ⟨c, kk, e, f, (n, mx, my, xx, yy, xy), root, flare⟩ xv yv
  have sideN : ∀ {c' e' f' k' : Surd}, c'.Fit → e'.Fit → f'.Fit → k'.Fit →
      Wed.At t w ⟨[Arith.of c' + Arith.of e' * ⟨Poly.trim [k, 0, -k], 1⟩ + Arith.of f' * ⟨Poly.trim [0, 2 * k], 1⟩ +
        Arith.of k' * (Arith.of n + Arith.of mx * ⟨Poly.trim [k, 0, -k], 1⟩ + Arith.of my * ⟨Poly.trim [0, 2 * k], 1⟩ + Arith.of xx * ⟨Poly.trim [k, 0, -k], 1⟩ * ⟨Poly.trim [k, 0, -k], 1⟩ + Arith.of yy * ⟨Poly.trim [0, 2 * k], 1⟩ * ⟨Poly.trim [0, 2 * k], 1⟩ + Arith.of xy * ⟨Poly.trim [k, 0, -k], 1⟩ * ⟨Poly.trim [0, 2 * k], 1⟩ : Turned), Arith.of k']⟩
        (c'.val + e'.val * xv + f'.val * yv + k'.val * (mv + w)) := by
    intro c' e' f' k' fc fe ff fk
    have := two (T.add (T.add (T.add (of fc) (T.mul (of fe) hX)) (T.mul (of ff) hY)) (T.mul (of fk) hM)) (of fk)
    convert this using 1; ring
  have sideS : ∀ {h c' e' f' k' : Surd}, h.Fit → c'.Fit → e'.Fit → f'.Fit → k'.Fit →
      Wed.At t w ⟨[Arith.of c' + (Arith.of n + Arith.of mx * ⟨Poly.trim [k, 0, -k], 1⟩ + Arith.of my * ⟨Poly.trim [0, 2 * k], 1⟩ + Arith.of xx * ⟨Poly.trim [k, 0, -k], 1⟩ * ⟨Poly.trim [k, 0, -k], 1⟩ + Arith.of yy * ⟨Poly.trim [0, 2 * k], 1⟩ * ⟨Poly.trim [0, 2 * k], 1⟩ + Arith.of xy * ⟨Poly.trim [k, 0, -k], 1⟩ * ⟨Poly.trim [0, 2 * k], 1⟩ : Turned) * (Arith.of e' * ⟨Poly.trim [k, 0, -k], 1⟩ + Arith.of f' * ⟨Poly.trim [0, 2 * k], 1⟩ +
        Arith.of (h * k')), Arith.of e' * ⟨Poly.trim [k, 0, -k], 1⟩ + Arith.of f' * ⟨Poly.trim [0, 2 * k], 1⟩ + Arith.of (h * k')]⟩
        (c'.val + (mv + w) * (e'.val * xv + f'.val * yv + h.val * k'.val)) := by
    intro h c' e' f' k' fh fc fe ff fk
    have hk' := (show h.Eq h.val from ⟨fh, rfl⟩).mul (show k'.Eq k'.val from ⟨fk, rfl⟩)
    have hL := T.add (T.add (T.mul (of fe) hX) (T.mul (of ff) hY)) (of hk'.1)
    have := two (T.add (of fc) (T.mul hM hL)) hL
    convert this using 1
    simp only [hk'.2]; ring
  have P : (Along.onTurn ⟨c, kk, e, f, (n, mx, my, xx, yy, xy), root, flare⟩ far).1.Rel (Wed.At t w)
      (Along.pointAt ⟨c, kk, e, f, (n, mx, my, xx, yy, xy), root, flare⟩ xv yv w) := by
    rcases flare with _ | h
    · exact ⟨sideN hc.1 he.1 hf.1 hk.1, sideN hc.2.1 he.2.1 hf.2.1 hk.2.1, sideN hc.2.2 he.2.2 hf.2.2 hk.2.2⟩
    · have fh := hh h rfl
      exact ⟨sideS fh hc.1 he.1 hf.1 hk.1, sideS fh hc.2.1 he.2.1 hf.2.1 hk.2.1, sideS fh hc.2.2 he.2.2 hf.2.2 hk.2.2⟩
  obtain ⟨α, β, hA, hB, e⟩ := split_spec hD hw (W.poly hs P)
  exact ⟨α, β, hA, hB, e.symm⟩

theorem Turned.At.unique {t x y : ℝ} {a : Turned} (h : a.At t x) (k : a.At t y) : x = y := by
  have p0 : (1 + t ^ 2) ^ a.k ≠ 0 := by positivity
  exact mul_right_cancel₀ p0 (h.2.symm.trans k.2)

/-- **Where a surface meets a crossing** (`Along.meets`): at the tangent `t`, the crossing has a point in the surface just
where `A² - B² D` is nothing there and `D` is not below nothing, `w = ± √D` from its mean. -/
theorem meets_spec {a : Along} (ha : a.Fit) {s : Surf} (hs : s.Fit) (far : Bool) (t : ℝ) {r : ℝ}
    (hR : Turned.At t (((s.poly (α := Wed) (a.onTurn far).1).split (a.onTurn far).2).1 *
      ((s.poly (α := Wed) (a.onTurn far).1).split (a.onTurn far).2).1 -
      ((s.poly (α := Wed) (a.onTurn far).1).split (a.onTurn far).2).2 *
      ((s.poly (α := Wed) (a.onTurn far).1).split (a.onTurn far).2).2 * (a.onTurn far).2) r) :
    (∃ w, w ^ 2 = a.underAt (turnAt far t).1 ∧ s.poly (a.pointAt (turnAt far t).1 (turnAt far t).2 w) = 0) ↔
      r = 0 ∧ 0 ≤ a.underAt (turnAt far t).1 := by
  have T := turned_alike t
  -- At any `w` on it, what `R` comes to is `α² - β² d`.
  have val : ∀ w, w ^ 2 = a.underAt (turnAt far t).1 → ∃ α β, r = α ^ 2 - β ^ 2 * a.underAt (turnAt far t).1 ∧
      α + β * w = s.poly (a.pointAt (turnAt far t).1 (turnAt far t).2 w) ∧
      ∀ w', w' ^ 2 = a.underAt (turnAt far t).1 → α + β * w' = s.poly (a.pointAt (turnAt far t).1 (turnAt far t).2 w') := by
    intro w hw
    obtain ⟨hD, α, β, hA, hB, e⟩ := onTurn_spec ha hs far t w hw
    refine ⟨α, β, hR.unique (by have := T.sub (T.mul hA hA) (T.mul (T.mul hB hB) hD); convert this using 1; ring), e, ?_⟩
    intro w' hw'
    obtain ⟨-, α', β', hA', hB', e'⟩ := onTurn_spec ha hs far t w' hw'
    rw [hA.unique hA', hB.unique hB', e']
  constructor
  · rintro ⟨w, hw, z⟩
    obtain ⟨α, β, hr, e, -⟩ := val w hw
    refine ⟨?_, hw ▸ sq_nonneg w⟩
    rw [hr, ← hw]
    have : α = -(β * w) := by linarith
    rw [this]; ring
  · rintro ⟨r0, d0⟩
    set d := a.underAt (turnAt far t).1
    have hs0 : (Real.sqrt d) ^ 2 = d := Real.sq_sqrt d0
    obtain ⟨α, β, hr, -, all⟩ := val _ hs0
    by_cases hb : β = 0
    · refine ⟨Real.sqrt d, hs0, ?_⟩
      rw [← all _ hs0, hb]; rw [hb] at hr; nlinarith [sq_nonneg α]
    · refine ⟨-α / β, ?_, ?_⟩
      · field_simp; linarith
      · have h2 : (-α / β) ^ 2 = d := by field_simp; linarith
        rw [← all _ h2]; field_simp; ring

/-- **`Along.at` is the point `w` from the mean, `w = √D` on the higher root and `-√D` on the lower**, so that `meets_spec`
is about the kernel's own points. -/
theorem at_spec {a : Along} (ha : a.Fit) {x y : Surd} (hx : x.Fit) (hy : y.Fit) {high : Bool} {p : P3}
    (h : a.at x y high = some p) : ∃ w, w ^ 2 = a.underAt x.val ∧ (high = true → 0 ≤ w) ∧ (high = false → w ≤ 0) ∧
      p.real = a.pointAt x.val y.val w := by
  obtain ⟨c, kk, e, f, ⟨n, mx, my, xx, yy, xy⟩, root, flare⟩ := a
  obtain ⟨hc, hk, he, hf, h1, h2, h3, h4, h5, h6, hr, hh⟩ := ha
  have X : x.Eq x.val := ⟨hx, rfl⟩
  have Y : y.Eq y.val := ⟨hy, rfl⟩
  have M : (n + mx * x + my * y + xx * x * x + yy * y * y + xy * x * y).Eq
      (Along.meanAt ⟨c, kk, e, f, (n, mx, my, xx, yy, xy), root, flare⟩ x.val y.val) :=
    (((((show n.Eq _ from ⟨h1, rfl⟩).add ((show mx.Eq _ from ⟨h2, rfl⟩).mul X)).add ((show my.Eq _ from ⟨h3, rfl⟩).mul Y)).add
      (((show xx.Eq _ from ⟨h4, rfl⟩).mul X).mul X)).add (((show yy.Eq _ from ⟨h5, rfl⟩).mul Y).mul Y)).add
      (((show xy.Eq _ from ⟨h6, rfl⟩).mul X).mul Y)
  -- The root, and the height it is at.
  obtain ⟨w, ww, hw, hsq, wp, wn⟩ : ∃ (w : Surd) (wv : ℝ), w.Eq wv ∧ wv ^ 2 = Along.underAt ⟨c, kk, e, f, (n, mx, my, xx, yy, xy), root, flare⟩ x.val ∧
      0 ≤ wv ∧ (if root.isNone then some 0 else (Along.under ⟨c, kk, e, f, (n, mx, my, xx, yy, xy), root, flare⟩ x y).1.root?) = some w := by
    rcases root with _ | ⟨P, Q, R⟩
    · exact ⟨0, 0, ⟨Poly.fit_zero, Poly.val_zero⟩, by simp [Along.underAt], le_rfl, rfl⟩
    · obtain ⟨fp, fq, fr⟩ := hr P Q R rfl
      have U := ((((show P.Eq _ from ⟨fp, rfl⟩).mul X).mul X).add ((show Q.Eq _ from ⟨fq, rfl⟩).mul X)).add (show R.Eq _ from ⟨fr, rfl⟩)
      simp only [Along.at, Option.isNone_some, Bool.false_eq_true, if_false, Along.under] at h ⊢
      cases hq : (P * x * x + Q * x + R).root? with
      | none => rw [hq] at h; simp at h
      | some w =>
        obtain ⟨fw, vw, d0⟩ := Surd.root_spec U.1 hq
        refine ⟨w, w.val, ⟨fw, rfl⟩, ?_, by rw [vw]; exact Real.sqrt_nonneg _, rfl⟩
        rw [vw, Real.sq_sqrt d0, U.2]; simp [Along.underAt]
  refine ⟨if high then ww else -ww, by split <;> simp [hsq], fun hi => by simp [hi, wp], fun hi => by simp [hi, wp], ?_⟩
  have Z : ((Along.level ⟨c, kk, e, f, (n, mx, my, xx, yy, xy), root, flare⟩ x y).1 + (if high then w else -w)).Eq
      (Along.meanAt ⟨c, kk, e, f, (n, mx, my, xx, yy, xy), root, flare⟩ x.val y.val + if high then ww else -ww) := by
    refine M.add ?_; cases high
    · exact (Surd.Eq.neg hw)
    · exact hw
  unfold Along.at at h
  dsimp only at h
  split at h
  all_goals first | (rw [if_pos ‹_›] at wn; rw [wn] at h) | (rw [if_neg ‹_›] at wn; rw [wn] at h)
  all_goals simp only [Option.bind_eq_bind, Option.bind_some] at h
  all_goals
    rcases flare with _ | hf'
    · simp only [Option.some.injEq] at h; subst h
      apply V3.ext' <;> simp only [V3.real, Along.pointAt] <;>
        first
        | exact ((((show _ from ⟨hc.1, rfl⟩ : c.x.Eq _).add (X.mul ⟨he.1, rfl⟩)).add (Y.mul ⟨hf.1, rfl⟩)).add (Z.mul ⟨hk.1, rfl⟩)).2.trans (by ring)
        | exact ((((show _ from ⟨hc.2.1, rfl⟩ : c.y.Eq _).add (X.mul ⟨he.2.1, rfl⟩)).add (Y.mul ⟨hf.2.1, rfl⟩)).add (Z.mul ⟨hk.2.1, rfl⟩)).2.trans (by ring)
        | exact ((((show _ from ⟨hc.2.2, rfl⟩ : c.z.Eq _).add (X.mul ⟨he.2.2, rfl⟩)).add (Y.mul ⟨hf.2.2, rfl⟩)).add (Z.mul ⟨hk.2.2, rfl⟩)).2.trans (by ring)
    · simp only [Option.some.injEq] at h; subst h
      have H : hf'.Eq hf'.val := ⟨hh hf' rfl, rfl⟩
      apply V3.ext' <;> simp only [V3.real, Along.pointAt] <;>
        first
        | exact ((show _ from ⟨hc.1, rfl⟩ : c.x.Eq _).add (Z.mul (((X.mul ⟨he.1, rfl⟩).add (Y.mul ⟨hf.1, rfl⟩)).add (H.mul ⟨hk.1, rfl⟩)))).2.trans (by ring)
        | exact ((show _ from ⟨hc.2.1, rfl⟩ : c.y.Eq _).add (Z.mul (((X.mul ⟨he.2.1, rfl⟩).add (Y.mul ⟨hf.2.1, rfl⟩)).add (H.mul ⟨hk.2.1, rfl⟩)))).2.trans (by ring)
        | exact ((show _ from ⟨hc.2.2, rfl⟩ : c.z.Eq _).add (Z.mul (((X.mul ⟨he.2.2, rfl⟩).add (Y.mul ⟨hf.2.2, rfl⟩)).add (H.mul ⟨hk.2.2, rfl⟩)))).2.trans (by ring)

end LeanKernel
