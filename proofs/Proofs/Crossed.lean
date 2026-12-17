import Proofs.Meets
import Proofs.Swing
import Proofs.Slant

/-!
# Following an intersection curve on a cylinder or a cone

In this file we prove the facts the kernel relies on when it follows an intersection curve `Along` of a circular
cylinder or cone with a quadric. At the angle `θ` about the axis, the curve lies at the height `m ± √D` along the axis,
where the mean `m` and the radicand `D` are polynomials in `cos θ` and `sin θ`. A further surface evaluated along
the curve is `A + B w` with `w² = D`, so the curve meets that surface exactly where `A² - B² D` is zero and `D` is
nonnegative; this is how `Along.meets` finds the intersection points exactly. We also prove that `Along.at` evaluates
the curve, that `Along.backs` finds the angles where its two roots coincide, and that `Along.way` is its tangent.

## Main definitions

* `LeanKernel.WAt`, `LeanKernel.Wed.At`: the value of a polynomial in `w` whose coefficients are `Turned`s.
* `LeanKernel.Along.Fit`: the coefficients of the curve are well-formed.
* `LeanKernel.Along.meanAt`, `LeanKernel.Along.underAt`, `LeanKernel.Along.pointAt`: the mean, the radicand and the
  point of the curve at a given angle.
* `LeanKernel.turnAt`: the cosine and sine of an angle, in terms of the tangent of half the angle.

## Main statements

* `LeanKernel.split_spec`: `Wed.split` reduces a polynomial in `w` with `w² = d` to `A + B w`.
* `LeanKernel.onTurn_spec`: a surface evaluated along the curve is `A + B w`.
* `LeanKernel.meets_spec`: the curve meets a surface exactly where `A² - B² D = 0` and `D ≥ 0`.
* `LeanKernel.at_spec`: `Along.at` is the point at `w = √D` on the higher root and at `w = -√D` on the lower root.
* `LeanKernel.backs_sound`, `LeanKernel.backs_complete`: `Along.backs` finds the angles where the two roots coincide,
  and leaves none out.
* `LeanKernel.way_spec`, `LeanKernel.way_spec_cone`: `Along.way` is a multiple of the derivative of the curve with
  respect to the angle, pointing counter-clockwise along the higher root and back along the lower root.

## Tags

intersection curve, cylinder, cone, quadric, radicand, tangent half-angle substitution, derivative
-/

namespace LeanKernel
open Polynomial

/-- `WAt t w l x` holds when the list `l` of `Turned`s, read as the coefficients of a polynomial in `w`, has the value
`x` at the parameter `t` and at `w`. -/
def WAt (t w : ℝ) : List Turned → ℝ → Prop
  | [], x => x = 0
  | c :: l, x => ∃ y z, Turned.At t c y ∧ WAt t w l z ∧ x = y + w * z

/-- `a.At t w x` holds when the `Wed` `a` has the value `x` at the parameter `t` and at `w`. -/
def Wed.At (t w : ℝ) (a : Wed) (x : ℝ) : Prop := WAt t w a.c x

/-- `Wed.zero` has the value zero at every parameter. -/
theorem zero_at (t : ℝ) : Turned.At t Wed.zero 0 :=
  ⟨⟨fun _ m => by simp [Wed.zero] at m, fun _ m => by simp [Wed.zero] at m⟩, by simp [Wed.zero, Poly.real]⟩

/-- Combining two coefficient lists term by term, with an operation that is additive in `w`, combines their values. -/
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

/-- Multiplying every coefficient by `c` multiplies the value by the value of `c`. -/
theorem map_at {t w : ℝ} {c : Turned} {v : ℝ} (hc : Turned.At t c v) :
    ∀ {m : List Turned} {y : ℝ}, WAt t w m y → WAt t w (m.map (c * ·)) (v * y)
  | [], y, h => by simp only [WAt] at h; subst h; simp [WAt]
  | d :: m, y, h => by
    obtain ⟨y0, z, hd, hz, rfl⟩ := h
    exact ⟨v * y0, v * z, (turned_alike t).mul hc hd, map_at hc hz, by ring⟩

/-- The value of a `Wed` respects addition, subtraction, multiplication and constants. -/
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

/-- `Wed.split` reduces a polynomial in `w`, with `w² = d`, to the form `A + B w`. -/
theorem split_spec {t w : ℝ} {D : Turned} {d : ℝ} (hD : Turned.At t D d) (hw : w ^ 2 = d) :
    ∀ {l : List Turned} {x : ℝ}, WAt t w l x →
      ∃ α β, Turned.At t (Wed.split ⟨l⟩ D).1 α ∧ Turned.At t (Wed.split ⟨l⟩ D).2 β ∧ x = α + β * w
  | [], x, h => by simp only [WAt] at h; subst h; exact ⟨0, 0, zero_at t, zero_at t, by ring⟩
  | c :: l, x, h => by
    obtain ⟨y, z, hc, hz, rfl⟩ := h
    obtain ⟨α, β, hA, hB, rfl⟩ := split_spec hD hw hz
    refine ⟨y + d * β, α, (turned_alike t).add hc ((turned_alike t).mul hD hB), hA, ?_⟩
    rw [← hw]; ring

/-- The coefficients of the intersection curve `a` are well-formed. -/
def Along.Fit (a : Along) : Prop :=
  V3.Fit a.c ∧ V3.Fit a.k ∧ V3.Fit a.e ∧ V3.Fit a.f ∧
  a.mean.1.Fit ∧ a.mean.2.1.Fit ∧ a.mean.2.2.1.Fit ∧ a.mean.2.2.2.1.Fit ∧ a.mean.2.2.2.2.1.Fit ∧ a.mean.2.2.2.2.2.Fit ∧
  (∀ p q r, a.root = some (p, q, r) → p.Fit ∧ q.Fit ∧ r.Fit) ∧ (∀ h, a.flare = some h → h.Fit)

/-- The mean height `m` of the curve at the angle with cosine `X` and sine `Y`. -/
noncomputable def Along.meanAt (a : Along) (X Y : ℝ) : ℝ :=
  a.mean.1.val + a.mean.2.1.val * X + a.mean.2.2.1.val * Y + a.mean.2.2.2.1.val * X * X + a.mean.2.2.2.2.1.val * Y * Y +
    a.mean.2.2.2.2.2.val * X * Y

/-- The radicand `D` of the curve at an angle with cosine `X`. It is zero when the curve has a single root. -/
noncomputable def Along.underAt (a : Along) (X : ℝ) : ℝ :=
  match a.root with
  | some (p, q, r) => p.val * X * X + q.val * X + r.val
  | none => 0

/-- The point of the curve at the angle with cosine `X` and sine `Y`, at the height `w` above the mean. -/
noncomputable def Along.pointAt (a : Along) (X Y w : ℝ) : V3 ℝ :=
  let z := a.meanAt X Y + w
  let one := fun (c e f k : Surd) => match a.flare with
    | none => c.val + e.val * X + f.val * Y + k.val * z
    | some h => c.val + z * (e.val * X + f.val * Y + h.val * k.val)
  ⟨one a.c.x a.e.x a.f.x a.k.x, one a.c.y a.e.y a.f.y a.k.y, one a.c.z a.e.z a.f.z a.k.z⟩

/-- The cosine and sine of the angle whose half has tangent `t`, measured from `e`, or from `-e` when `far` holds. -/
noncomputable def turnAt (far : Bool) (t : ℝ) : ℝ × ℝ :=
  let k : ℝ := if far then -1 else 1
  (k * (1 - t ^ 2) / (1 + t ^ 2), k * (2 * t) / (1 + t ^ 2))

/-- A surface evaluated along the curve by `Along.onTurn` and `Wed.split` is `A + B w`, where `A` and `B` are the two
rational functions of the half-angle tangent `t` that they return, and `w` is the height above the mean, with
`w² = D`. -/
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

/-- A `Turned` has at most one value at a given parameter. -/
theorem Turned.At.unique {t x y : ℝ} {a : Turned} (h : a.At t x) (k : a.At t y) : x = y := by
  have p0 : (1 + t ^ 2) ^ a.k ≠ 0 := by positivity
  exact mul_right_cancel₀ p0 (h.2.symm.trans k.2)

/-- At the half-angle tangent `t`, the curve has a point on the surface exactly when `A² - B² D` is zero and `D` is
nonnegative there. The point is at the height `w = ±√D` above the mean. This is the test that `Along.meets` uses. -/
theorem meets_spec {a : Along} (ha : a.Fit) {s : Surf} (hs : s.Fit) (far : Bool) (t : ℝ) {r : ℝ}
    (hR : Turned.At t (((s.poly (α := Wed) (a.onTurn far).1).split (a.onTurn far).2).1 *
      ((s.poly (α := Wed) (a.onTurn far).1).split (a.onTurn far).2).1 -
      ((s.poly (α := Wed) (a.onTurn far).1).split (a.onTurn far).2).2 *
      ((s.poly (α := Wed) (a.onTurn far).1).split (a.onTurn far).2).2 * (a.onTurn far).2) r) :
    (∃ w, w ^ 2 = a.underAt (turnAt far t).1 ∧ s.poly (a.pointAt (turnAt far t).1 (turnAt far t).2 w) = 0) ↔
      r = 0 ∧ 0 ≤ a.underAt (turnAt far t).1 := by
  have T := turned_alike t
  -- At any `w` on the curve, the value of `R` is `α² - β² d`.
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

/-- `Along.at` is the point at the height `w` above the mean, with `w = √D` on the higher root and `w = -√D` on the
lower one. So `meets_spec` is about the points the kernel actually computes. -/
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
  -- The square root of the radicand, and the height it gives.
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

/-- Each angle that `backsAt` returns has the requested cosine and lies on the unit circle. -/
theorem backsAt_sound {p q c : Surd} {twice : Bool} (hc : c.Fit) {L : List (Turn × Bool)} (h : backsAt p q c twice = some L) :
    ∀ e ∈ L, e.1.1 = c ∧ e.1.2.Fit ∧ c.val ^ 2 + e.1.2.val ^ 2 = 1 := by
  have C : c.Eq c.val := ⟨hc, rfl⟩
  have U := Swing.one_eq.sub (C.mul C)
  unfold backsAt at h
  split at h
  · cases h; simp
  · cases hr : (1 - c * c).root? with
    | none => rw [hr] at h; cases h
    | some s =>
      obtain ⟨fs, vs, d0⟩ := Surd.root_spec U.1 hr
      rw [U.2] at vs d0
      have s2 : s.val ^ 2 = 1 - c.val * c.val := by rw [vs, Real.sq_sqrt d0]
      rw [hr] at h
      simp only [Option.bind_eq_bind, Option.bind] at h
      split at h
      · have both : ∀ e ∈ [((c, s), twice), ((c, -s), twice)], e.1.1 = c ∧ e.1.2.Fit ∧ c.val ^ 2 + e.1.2.val ^ 2 = 1 := by
          intro e m; simp at m
          rcases m with rfl | rfl
          · exact ⟨rfl, fs, by linarith⟩
          · exact ⟨rfl, (Surd.neg_fit fs).1, by rw [Surd.val_neg]; linarith⟩
        cases twice <;> simp only [Bool.false_eq_true, if_false, if_true] at h
        · cases h; exact both
        · split at h <;> cases h
          · exact both
          · simp
      · rename_i z
        have s0 : s.val = 0 := (Surd.isZero_spec fs).1 (by simpa using z)
        have zero : ∀ e, e = ((c, (0 : Surd)), true) → e.1.1 = c ∧ e.1.2.Fit ∧ c.val ^ 2 + e.1.2.val ^ 2 = 1 := by
          rintro e rfl; exact ⟨rfl, Poly.fit_zero, by rw [Poly.val_zero]; nlinarith⟩
        split at h <;> cases h <;> intro e m <;> split at m <;> simp at m <;> exact zero e m

/-- Each angle that `Along.backs` returns is a point where the curve's two roots coincide: it lies on the unit circle and
the radicand is zero at its cosine. -/
theorem backs_sound {a : Along} (ha : a.Fit) {l : List (Turn × Bool)} (h : a.backs = some l) :
    ∀ e ∈ l, e.1.1.Fit ∧ e.1.2.Fit ∧ e.1.1.val ^ 2 + e.1.2.val ^ 2 = 1 ∧ a.underAt e.1.1.val = 0 := by
  obtain ⟨c0, kk, e0, f0, mean, root, flare⟩ := a
  rcases root with _ | ⟨p, q, r⟩
  · unfold Along.backs at h; cases h; simp
  obtain ⟨fp, fq, fr⟩ := ha.2.2.2.2.2.2.2.2.2.2.1 p q r rfl
  have P : p.Eq p.val := ⟨fp, rfl⟩
  have Q : q.Eq q.val := ⟨fq, rfl⟩
  have R : r.Eq r.val := ⟨fr, rfl⟩
  have fine : ∀ {c : Surd} {tw : Bool} {L : List (Turn × Bool)}, c.Fit → p.val * c.val * c.val + q.val * c.val + r.val = 0 →
      backsAt p q c tw = some L → ∀ e ∈ L, e.1.1.Fit ∧ e.1.2.Fit ∧ e.1.1.val ^ 2 + e.1.2.val ^ 2 = 1 ∧
        Along.underAt ⟨c0, kk, e0, f0, mean, some (p, q, r), flare⟩ e.1.1.val = 0 := by
    intro c tw L hc z hb e m
    obtain ⟨e1, fe, u⟩ := backsAt_sound hc hb e m
    rw [e1]; exact ⟨hc, fe, u, by simpa [Along.underAt] using z⟩
  dsimp only [Along.backs] at h
  split at h
  · rename_i p0
    have p0' : p.val = 0 := (Surd.isZero_spec fp).1 (by simpa using p0)
    split at h
    · cases h; simp
    · rename_i q0
      have q0' : q.val ≠ 0 := fun e => q0 (by rw [(Surd.isZero_spec fq).2 e])
      have Cv := R.neg.div Q
      try dsimp only at h
      cases hb : backsAt p q (-r / q) false with
      | none => rw [hb] at h; cases h
      | some L =>
        rw [hb] at h; cases h
        exact fine Cv.1 (by rw [Cv.2, p0']; field_simp; ring) hb
  · rename_i p0
    have p0' : p.val ≠ 0 := fun e => p0 (by rw [(Surd.isZero_spec fp).2 e])
    have Dv := (Q.mul Q).sub (((eqNat 4).mul P).mul R)
    split at h
    · cases h; simp
    · split at h
      · rename_i d0
        have d0' : q.val * q.val - 4 * p.val * r.val = 0 := by rw [← Dv.2]; exact (Surd.isZero_spec Dv.1).1 (by simpa using d0)
        have Cv := Q.neg.div ((eqNat 2).mul P)
        try dsimp only at h
        cases hb : backsAt p q (-q / (2 * p)) true with
        | none => rw [hb] at h; cases h
        | some L =>
          rw [hb] at h; cases h
          refine fine Cv.1 ?_ hb
          rw [Cv.2]
          have : p.val * (-q.val / (2 * p.val)) * (-q.val / (2 * p.val)) + q.val * (-q.val / (2 * p.val)) + r.val =
            -(q.val * q.val - 4 * p.val * r.val) / (4 * p.val) := by field_simp; ring
          rw [this, d0']; simp
      · try dsimp only at h
        cases hrt : (q * q - 4 * p * r).root? with
        | none => rw [hrt] at h; cases h
        | some rt =>
          obtain ⟨frt, vrt, dd⟩ := Surd.root_spec Dv.1 hrt
          rw [Dv.2] at vrt dd
          have rt2 : rt.val ^ 2 = q.val * q.val - 4 * p.val * r.val := by rw [vrt, Real.sq_sqrt dd]
          rw [hrt] at h
          simp only [bind, Option.bind] at h
          have one : ∀ (sg : ℝ) (x : Surd), x.Eq ((-q.val + sg * rt.val) / (2 * p.val)) → sg ^ 2 = 1 →
              p.val * x.val * x.val + q.val * x.val + r.val = 0 := by
            intro sg x hx s1
            rw [hx.2]
            have : p.val * ((-q.val + sg * rt.val) / (2 * p.val)) * ((-q.val + sg * rt.val) / (2 * p.val)) +
              q.val * ((-q.val + sg * rt.val) / (2 * p.val)) + r.val =
                (sg ^ 2 * rt.val ^ 2 - (q.val * q.val - 4 * p.val * r.val)) / (4 * p.val) := by field_simp; ring
            rw [this, s1, rt2]; simp
          have RT : rt.Eq rt.val := ⟨frt, rfl⟩
          have X1 := (Q.neg.add RT).div ((eqNat 2).mul P)
          have X2 := (Q.neg.sub RT).div ((eqNat 2).mul P)
          cases h1 : backsAt p q ((-q + rt) / (2 * p)) false with
          | none => rw [h1] at h; cases h
          | some L1 =>
            cases h2 : backsAt p q ((-q - rt) / (2 * p)) false with
            | none => rw [h1, h2] at h; cases h
            | some L2 =>
              rw [h1, h2] at h; cases h
              intro e m
              rcases List.mem_append.1 m with m | m
              · exact fine X1.1 (one 1 _ (by convert X1 using 2; ring) (by norm_num)) h1 e m
              · exact fine X2.1 (one (-1) _ (by convert X2 using 2; ring) (by norm_num)) h2 e m

/-- A `Surd` that represents `v` also represents every real number equal to `v`. -/
theorem eqTo {x : Surd} {v w : ℝ} (h : x.Eq v) (e : v = w) : x.Eq w := ⟨h.1, h.2.trans e⟩

/-- For a cosine strictly between `-1` and `1`, `backsAt` returns both angles with that cosine, for a simple root, and
for a double root when `p > 0`. -/
theorem backsAt_complete {p q c : Surd} {tw : Bool} (hc : c.Fit) (hp : p.Fit) {L : List (Turn × Bool)}
    (h : backsAt p q c tw = some L) (c1 : c.val ^ 2 < 1) (ht : tw = true → 0 < p.val) {s : ℝ} (hs : c.val ^ 2 + s ^ 2 = 1) :
    ∃ e ∈ L, e.1.1 = c ∧ e.1.2.val = s := by
  have C : c.Eq c.val := ⟨hc, rfl⟩
  have U := Swing.one_eq.sub (C.mul C)
  have lo : -1 < c.val := by nlinarith
  have hi : c.val < 1 := by nlinarith
  unfold backsAt at h
  split at h
  · rename_i k
    exfalso
    simp only [Bool.or_eq_true, decide_eq_true_eq] at k
    rcases k with k | k
    · rw [Surd.Eq.pos_iff (C.sub Swing.one_eq)] at k; linarith
    · rw [Surd.Eq.neg_iff (C.add Swing.one_eq)] at k; linarith
  · cases hr : (1 - c * c).root? with
    | none => rw [hr] at h; cases h
    | some s0 =>
      obtain ⟨fs, vs, d0⟩ := Surd.root_spec U.1 hr
      rw [U.2] at vs d0
      have pos : 0 < s0.val := by rw [vs]; exact Real.sqrt_pos.2 (by nlinarith)
      have s2 : s0.val ^ 2 = 1 - c.val * c.val := by rw [vs, Real.sq_sqrt d0]
      have either : s = s0.val ∨ s = -s0.val := by
        have : (s - s0.val) * (s + s0.val) = 0 := by nlinarith
        rcases mul_eq_zero.1 this with e | e
        · left; linarith
        · right; linarith
      rw [hr] at h
      simp only [bind, Option.bind] at h
      have nz : (!s0.isZero) = true := by
        simp only [Bool.not_eq_eq_eq_not, Bool.not_true]
        exact Bool.eq_false_iff.2 fun z => by rw [(Surd.isZero_spec fs).1 z] at pos; exact lt_irrefl 0 pos
      rw [if_pos nz] at h
      have pick : ∀ tw' : Bool, ∃ e ∈ ([((c, s0), tw'), ((c, -s0), tw')] : List (Turn × Bool)), e.1.1 = c ∧ e.1.2.val = s := by
        intro tw'
        rcases either with e | e
        · exact ⟨((c, s0), tw'), by simp, rfl, e.symm⟩
        · exact ⟨((c, -s0), tw'), by simp, rfl, by rw [Surd.val_neg, e]⟩
      cases tw
      · simp only [Bool.false_eq_true, if_false] at h; cases h; exact pick false
      · have : p.sign > 0 := (show p.Eq p.val from ⟨hp, rfl⟩).pos_iff.2 (ht rfl)
        simp only [if_true, this, decide_true] at h; cases h; exact pick true

/-- `Along.backs` leaves out no angle with nonzero sine at which the two roots coincide and the curve continues. When the
radicand has a simple root in the cosine, or a double root around which it increases on both sides (`p > 0`),
both angles with that cosine are returned. -/
theorem backs_complete {a : Along} (ha : a.Fit) {l : List (Turn × Bool)} (h : a.backs = some l) {p q r : Surd}
    (hr : a.root = some (p, q, r)) {x s : ℝ} (hs : x ^ 2 + s ^ 2 = 1) (s0 : s ≠ 0) (z : a.underAt x = 0)
    (pq : p.val ≠ 0 ∨ q.val ≠ 0) (simple : 2 * p.val * x + q.val ≠ 0 ∨ 0 < p.val) :
    ∃ e ∈ l, e.1.1.val = x ∧ e.1.2.val = s := by
  obtain ⟨c0, kk, e0, f0, mean, root, flare⟩ := a
  cases hr
  obtain ⟨fp, fq, fr⟩ := ha.2.2.2.2.2.2.2.2.2.2.1 p q r rfl
  have P : p.Eq p.val := ⟨fp, rfl⟩
  have Q : q.Eq q.val := ⟨fq, rfl⟩
  have R : r.Eq r.val := ⟨fr, rfl⟩
  have zx : p.val * x * x + q.val * x + r.val = 0 := by simpa [Along.underAt] using z
  have x1 : x ^ 2 < 1 := by have := pow_pos (lt_of_le_of_ne (sq_nonneg s) (Ne.symm (pow_ne_zero 2 s0))) 1; nlinarith
  -- It suffices that one of the cosines passed to `backsAt` is `x`.
  have got : ∀ {c : Surd} {tw : Bool} {L : List (Turn × Bool)}, c.Eq x → (tw = true → 0 < p.val) → backsAt p q c tw = some L →
      ∃ e ∈ L, e.1.1.val = x ∧ e.1.2.val = s := by
    intro c tw L hc ht hb
    obtain ⟨e, m, e1, e2⟩ := backsAt_complete hc.1 fp hb (by rw [hc.2]; exact x1) ht (by rw [hc.2]; exact hs)
    exact ⟨e, m, by rw [e1, hc.2], e2⟩
  dsimp only [Along.backs] at h
  split at h
  · rename_i p0
    have p0' : p.val = 0 := (Surd.isZero_spec fp).1 (by simpa using p0)
    have q0' : q.val ≠ 0 := pq.resolve_left (by simpa using p0')
    have qz : q.isZero = false := Bool.eq_false_iff.2 fun e => q0' ((Surd.isZero_spec fq).1 e)
    rw [if_neg (by simp [qz])] at h
    cases hb : backsAt p q (-r / q) false with
    | none => rw [hb] at h; cases h
    | some L =>
      rw [hb] at h; cases h
      refine got (eqTo (R.neg.div Q) ?_) (by simp) hb
      rw [p0'] at zx; field_simp; linarith
  · rename_i p0
    have p0' : p.val ≠ 0 := fun e => p0 (by rw [(Surd.isZero_spec fp).2 e])
    have Dv := (Q.mul Q).sub (((eqNat 4).mul P).mul R)
    have dsq : q.val * q.val - 4 * p.val * r.val = (2 * p.val * x + q.val) ^ 2 := by linear_combination (-4 * p.val) * zx
    split at h
    · rename_i k; exfalso
      rw [Dv.neg_iff, dsq] at k; nlinarith [sq_nonneg (2 * p.val * x + q.val)]
    · split at h
      · rename_i d0
        have d0' : (2 * p.val * x + q.val) ^ 2 = 0 := by
          rw [← dsq, ← Dv.2]; exact (Surd.isZero_spec Dv.1).1 (by simpa using d0)
        have lin : 2 * p.val * x + q.val = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 d0'
        cases hb : backsAt p q (-q / (2 * p)) true with
        | none => rw [hb] at h; cases h
        | some L =>
          rw [hb] at h; cases h
          refine got (eqTo (Q.neg.div ((eqNat 2).mul P)) ?_) (fun _ => simple.resolve_left (by simp [lin])) hb
          field_simp; linarith
      · cases hrt : (q * q - 4 * p * r).root? with
        | none => rw [hrt] at h; cases h
        | some rt =>
          obtain ⟨frt, vrt, dd⟩ := Surd.root_spec Dv.1 hrt
          rw [Dv.2, dsq, Real.sqrt_sq_eq_abs] at vrt
          have RT : rt.Eq rt.val := ⟨frt, rfl⟩
          rw [hrt] at h
          simp only [bind, Option.bind] at h
          cases h1 : backsAt p q ((-q + rt) / (2 * p)) false with
          | none => rw [h1] at h; cases h
          | some L1 =>
            cases h2 : backsAt p q ((-q - rt) / (2 * p)) false with
            | none => rw [h1, h2] at h; cases h
            | some L2 =>
              rw [h1, h2] at h; cases h
              rcases abs_choice (2 * p.val * x + q.val) with e | e <;> rw [e] at vrt
              · obtain ⟨e, m, e1⟩ := got (eqTo ((Q.neg.add RT).div ((eqNat 2).mul P)) (by rw [vrt]; field_simp; ring)) (by simp) h1
                exact ⟨e, List.mem_append_left _ m, e1⟩
              · obtain ⟨e, m, e1⟩ := got (eqTo ((Q.neg.sub RT).div ((eqNat 2).mul P)) (by rw [vrt]; field_simp; ring)) (by simp) h2
                exact ⟨e, List.mem_append_right _ m, e1⟩

/-- One coordinate of the curve on a cylinder at the angle `φ`, on the root `m + σ √D`, where `σ` is `1` or `-1`. -/
noncomputable def Along.coordAt (a : Along) (c e f k : Surd) (σ φ : ℝ) : ℝ :=
  c.val + e.val * Real.cos φ + f.val * Real.sin φ + k.val * (a.meanAt (Real.cos φ) (Real.sin φ) + σ * √(a.underAt (Real.cos φ)))

/-- The derivative of the curve on a cylinder with respect to the angle. At an angle where the radicand `D` is
positive, each coordinate of the point on the root `m + σ √D` has the derivative given here, a numerator over
`2 √D`. `Along.way` is `σ` times this numerator, so it points counter-clockwise along the higher root and back along
the lower root. -/
theorem way_coord {a : Along} (ha : a.Fit) (hf : a.flare = none) {p q r : Surd} (hr : a.root = some (p, q, r)) {φ : ℝ}
    (D0 : 0 < a.underAt (Real.cos φ)) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {c e f k : Surd} (fc : c.Fit) (fe : e.Fit) (ff : f.Fit)
    (fk : k.Fit) :
    HasDerivAt (a.coordAt c e f k σ)
      ((2 * √(a.underAt (Real.cos φ)) * (-e.val * Real.sin φ + f.val * Real.cos φ) +
        k.val * (2 * √(a.underAt (Real.cos φ)) *
          (a.mean.2.2.1.val * Real.cos φ - a.mean.2.1.val * Real.sin φ +
            2 * (a.mean.2.2.2.2.1.val - a.mean.2.2.2.1.val) * Real.cos φ * Real.sin φ +
            a.mean.2.2.2.2.2.val * (Real.cos φ * Real.cos φ - Real.sin φ * Real.sin φ)) +
          σ * (-(2 * p.val * Real.cos φ + q.val) * Real.sin φ))) / (2 * √(a.underAt (Real.cos φ)))) φ := by
  obtain ⟨c0, kk, e0, f0, ⟨n, mx, my, xx, yy, xy⟩, root, flare⟩ := a
  cases hr
  have U : ∀ x, Along.underAt ⟨c0, kk, e0, f0, (n, mx, my, xx, yy, xy), some (p, q, r), flare⟩ x = p.val * x * x + q.val * x + r.val :=
    fun x => rfl
  rw [U] at D0
  simp only [U]
  have s0 := Real.sqrt_pos.2 D0
  have hc := Real.hasDerivAt_cos φ
  have hs := Real.hasDerivAt_sin φ
  have dD := HasDerivAt.add_const r.val (HasDerivAt.add (HasDerivAt.mul (HasDerivAt.const_mul p.val hc) hc)
    (HasDerivAt.const_mul q.val hc))
  have dR := HasDerivAt.sqrt dD (by simp only [Pi.add_apply, Pi.mul_apply]; exact D0.ne')
  have dM := HasDerivAt.add (HasDerivAt.add (HasDerivAt.add (HasDerivAt.add (HasDerivAt.const_add n.val
    (HasDerivAt.const_mul mx.val hc)) (HasDerivAt.const_mul my.val hs))
    (HasDerivAt.mul (HasDerivAt.const_mul xx.val hc) hc)) (HasDerivAt.mul (HasDerivAt.const_mul yy.val hs) hs))
    (HasDerivAt.mul (HasDerivAt.const_mul xy.val hc) hs)
  have all := HasDerivAt.add (HasDerivAt.add (HasDerivAt.const_add c.val (HasDerivAt.const_mul e.val hc))
    (HasDerivAt.const_mul f.val hs)) (HasDerivAt.const_mul k.val (HasDerivAt.add dM (HasDerivAt.const_mul σ dR)))
  have σσ : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  convert all using 1
  · funext x; simp only [Along.coordAt, Along.meanAt, U, Pi.add_apply, Pi.mul_apply]
  · simp only [Pi.add_apply, Pi.mul_apply]
    generalize √(p.val * Real.cos φ * Real.cos φ + q.val * Real.cos φ + r.val) = S at s0 ⊢
    field_simp
    ring

/-- On a cylinder, `Along.way` is `σ` times the numerator of the derivative in `way_coord`. So the point moves along
`σ` times this vector at the rate of its length over `2 √D`: counter-clockwise on the higher root and back on the lower
one. -/
theorem way_spec {a : Along} (ha : a.Fit) (hf : a.flare = none) {p q r : Surd} (hr : a.root = some (p, q, r)) {x y : Surd}
    (hx : x.Fit) (hy : y.Fit) {high : Bool} {v : P3} (h : a.way x y high = some v) :
    let D := a.underAt x.val
    let σ : ℝ := if high then 1 else -1
    let m' := a.mean.2.2.1.val * x.val - a.mean.2.1.val * y.val + 2 * (a.mean.2.2.2.2.1.val - a.mean.2.2.2.1.val) * x.val * y.val +
      a.mean.2.2.2.2.2.val * (x.val * x.val - y.val * y.val)
    let d' := -(2 * p.val * x.val + q.val) * y.val
    ∀ i : Fin 3, let pick := fun (u : P3) => match i with | 0 => u.x | 1 => u.y | 2 => u.z
      (pick v).val = σ * (2 * √D * (-(pick a.e).val * y.val + (pick a.f).val * x.val) + (pick a.k).val * (2 * √D * m' + σ * d')) := by
  obtain ⟨c0, kk, e0, f0, ⟨n, mx, my, xx, yy, xy⟩, root, flare⟩ := a
  cases hr; cases hf
  obtain ⟨hc, hk, he, hf', h1, h2, h3, h4, h5, h6, hr', hh⟩ := ha
  obtain ⟨fp, fq, fr⟩ := hr' p q r rfl
  have X : x.Eq x.val := ⟨hx, rfl⟩
  have Y : y.Eq y.val := ⟨hy, rfl⟩
  have U := ((((show p.Eq _ from ⟨fp, rfl⟩).mul X).mul X).add ((show q.Eq _ from ⟨fq, rfl⟩).mul X)).add (show r.Eq _ from ⟨fr, rfl⟩)
  unfold Along.way at h
  simp only [Along.under, Along.level, Option.isNone_some, Bool.false_eq_true, if_false] at h
  cases hw : (p * x * x + q * x + r).root? with
  | none => rw [hw] at h; cases h
  | some w =>
    obtain ⟨fw, vw, d0⟩ := Surd.root_spec U.1 hw
    rw [hw] at h
    simp only [Option.bind_eq_bind, Option.bind_some, Option.some.injEq] at h
    subst h
    intro D σ m' d' i
    have W : w.Eq (√D) := ⟨fw, by rw [vw, U.2]; rfl⟩
    have M' := (((((show my.Eq _ from ⟨h3, rfl⟩).mul X).sub ((show mx.Eq _ from ⟨h2, rfl⟩).mul Y)).add
      ((((eqNat 2).mul ((show yy.Eq _ from ⟨h5, rfl⟩).sub (show xx.Eq _ from ⟨h4, rfl⟩))).mul X).mul Y)).add
      ((show xy.Eq _ from ⟨h6, rfl⟩).mul ((X.mul X).sub (Y.mul Y))))
    have D' := ((((eqNat 2).mul ⟨fp, rfl⟩).mul X).add (show q.Eq _ from ⟨fq, rfl⟩)).neg.mul Y
    have comp : ∀ {e f k : Surd}, e.Fit → f.Fit → k.Fit → ∀ hi : Bool,
        (if hi then 2 * w * (-y * e + x * f) + (2 * w * (my * x - mx * y + 2 * (yy - xx) * x * y + xy * (x * x - y * y)) +
          (if hi then -(2 * p * x + q) * y else -(-(2 * p * x + q) * y))) * k
         else -(2 * w * (-y * e + x * f) + (2 * w * (my * x - mx * y + 2 * (yy - xx) * x * y + xy * (x * x - y * y)) +
          (if hi then -(2 * p * x + q) * y else -(-(2 * p * x + q) * y))) * k)).val =
        (if hi then (1 : ℝ) else -1) * (2 * √D * (-e.val * y.val + f.val * x.val) + k.val * (2 * √D * m' +
          (if hi then (1 : ℝ) else -1) * d')) := by
      intro e f k fe ff fk hi
      have T := ((eqNat 2).mul W).mul ((Y.neg.mul ⟨fe, rfl⟩).add (X.mul ⟨ff, rfl⟩))
      cases hi
      · have V := (T.add (((eqNat 2).mul W |>.mul M').add D'.neg |>.mul ⟨fk, rfl⟩)).neg
        simp only [Bool.false_eq_true, if_false] at V ⊢
        rw [V.2]; ring
      · have V := T.add (((eqNat 2).mul W |>.mul M').add D' |>.mul ⟨fk, rfl⟩)
        simp only [if_true] at V ⊢
        rw [V.2]; ring
    fin_cases i <;> cases high
    · exact comp he.1 hf'.1 hk.1 false
    · exact comp he.1 hf'.1 hk.1 true
    · exact comp he.2.1 hf'.2.1 hk.2.1 false
    · exact comp he.2.1 hf'.2.1 hk.2.1 true
    · exact comp he.2.2 hf'.2.2 hk.2.2 false
    · exact comp he.2.2 hf'.2.2 hk.2.2 true

/-- One coordinate of the curve on a cone with apex `c` and rulings `e cos φ + f sin φ + h k`, at the angle `φ` and on
the root `m + σ √D`. -/
noncomputable def Along.coordCone (a : Along) (c e f k h : Surd) (σ φ : ℝ) : ℝ :=
  c.val + (a.meanAt (Real.cos φ) (Real.sin φ) + σ * √(a.underAt (Real.cos φ))) *
    (e.val * Real.cos φ + f.val * Real.sin φ + h.val * k.val)

/-- The derivative of the curve on a cone, where `Along.way` has a `flare`. Each coordinate has the derivative
`(L (2 √D m' + σ D') + L' 2 √D (m + σ √D)) / (2 √D)`, where `L` is the ruling and `L'` its derivative with respect to
the angle. -/
theorem way_cone {a : Along} {p q r : Surd} (hr : a.root = some (p, q, r)) {φ : ℝ}
    (D0 : 0 < a.underAt (Real.cos φ)) {σ : ℝ} {c e f k h : Surd} :
    HasDerivAt (a.coordCone c e f k h σ)
      (((e.val * Real.cos φ + f.val * Real.sin φ + h.val * k.val) *
          (2 * √(a.underAt (Real.cos φ)) *
            (a.mean.2.2.1.val * Real.cos φ - a.mean.2.1.val * Real.sin φ +
              2 * (a.mean.2.2.2.2.1.val - a.mean.2.2.2.1.val) * Real.cos φ * Real.sin φ +
              a.mean.2.2.2.2.2.val * (Real.cos φ * Real.cos φ - Real.sin φ * Real.sin φ)) +
            σ * (-(2 * p.val * Real.cos φ + q.val) * Real.sin φ)) +
        (-e.val * Real.sin φ + f.val * Real.cos φ) *
          (2 * √(a.underAt (Real.cos φ)) * (a.meanAt (Real.cos φ) (Real.sin φ) + σ * √(a.underAt (Real.cos φ))))) /
        (2 * √(a.underAt (Real.cos φ)))) φ := by
  obtain ⟨c0, kk, e0, f0, ⟨n, mx, my, xx, yy, xy⟩, root, flare⟩ := a
  cases hr
  have U : ∀ x, Along.underAt ⟨c0, kk, e0, f0, (n, mx, my, xx, yy, xy), some (p, q, r), flare⟩ x = p.val * x * x + q.val * x + r.val :=
    fun x => rfl
  rw [U] at D0
  simp only [U]
  have s0 := Real.sqrt_pos.2 D0
  have hc := Real.hasDerivAt_cos φ
  have hs := Real.hasDerivAt_sin φ
  have dD := HasDerivAt.add_const r.val (HasDerivAt.add (HasDerivAt.mul (HasDerivAt.const_mul p.val hc) hc)
    (HasDerivAt.const_mul q.val hc))
  have dR := HasDerivAt.sqrt dD (by simp only [Pi.add_apply, Pi.mul_apply]; exact D0.ne')
  have dM := HasDerivAt.add (HasDerivAt.add (HasDerivAt.add (HasDerivAt.add (HasDerivAt.const_add n.val
    (HasDerivAt.const_mul mx.val hc)) (HasDerivAt.const_mul my.val hs))
    (HasDerivAt.mul (HasDerivAt.const_mul xx.val hc) hc)) (HasDerivAt.mul (HasDerivAt.const_mul yy.val hs) hs))
    (HasDerivAt.mul (HasDerivAt.const_mul xy.val hc) hs)
  have dL := HasDerivAt.add_const (h.val * k.val) (HasDerivAt.add (HasDerivAt.const_mul e.val hc) (HasDerivAt.const_mul f.val hs))
  have all := HasDerivAt.const_add c.val (HasDerivAt.mul (HasDerivAt.add dM (HasDerivAt.const_mul σ dR)) dL)
  convert all using 1
  · funext x; simp only [Along.coordCone, Along.meanAt, U, Pi.add_apply, Pi.mul_apply]
  · simp only [Pi.add_apply, Pi.mul_apply, Along.meanAt]
    generalize √(p.val * Real.cos φ * Real.cos φ + q.val * Real.cos φ + r.val) = S at s0 ⊢
    field_simp
    ring

/-- On a cone, `Along.way` is `σ` times the numerator of the derivative in `way_cone`. -/
theorem way_spec_cone {a : Along} (ha : a.Fit) {hv : Surd} (hf : a.flare = some hv) {p q r : Surd} (hr : a.root = some (p, q, r))
    {x y : Surd} (hx : x.Fit) (hy : y.Fit) {high : Bool} {v : P3} (h : a.way x y high = some v) :
    let D := a.underAt x.val
    let σ : ℝ := if high then 1 else -1
    let m' := a.mean.2.2.1.val * x.val - a.mean.2.1.val * y.val + 2 * (a.mean.2.2.2.2.1.val - a.mean.2.2.2.1.val) * x.val * y.val +
      a.mean.2.2.2.2.2.val * (x.val * x.val - y.val * y.val)
    let d' := -(2 * p.val * x.val + q.val) * y.val
    ∀ i : Fin 3, let pick := fun (u : P3) => match i with | 0 => u.x | 1 => u.y | 2 => u.z
      (pick v).val = σ * (((pick a.e).val * x.val + (pick a.f).val * y.val + hv.val * (pick a.k).val) * (2 * √D * m' + σ * d') +
        (-(pick a.e).val * y.val + (pick a.f).val * x.val) * (2 * √D * (a.meanAt x.val y.val + σ * √D))) := by
  obtain ⟨c0, kk, e0, f0, ⟨n, mx, my, xx, yy, xy⟩, root, flare⟩ := a
  cases hr; cases hf
  obtain ⟨hc, hk, he, hf', h1, h2, h3, h4, h5, h6, hr', hh⟩ := ha
  obtain ⟨fp, fq, fr⟩ := hr' p q r rfl
  have H : hv.Eq hv.val := ⟨hh hv rfl, rfl⟩
  have X : x.Eq x.val := ⟨hx, rfl⟩
  have Y : y.Eq y.val := ⟨hy, rfl⟩
  have U := ((((show p.Eq _ from ⟨fp, rfl⟩).mul X).mul X).add ((show q.Eq _ from ⟨fq, rfl⟩).mul X)).add (show r.Eq _ from ⟨fr, rfl⟩)
  unfold Along.way at h
  simp only [Along.under, Along.level, Option.isNone_some, Bool.false_eq_true, if_false] at h
  cases hw : (p * x * x + q * x + r).root? with
  | none => rw [hw] at h; cases h
  | some w =>
    obtain ⟨fw, vw, d0⟩ := Surd.root_spec U.1 hw
    rw [hw] at h
    simp only [Option.bind_eq_bind, Option.bind_some, Option.some.injEq] at h
    subst h
    intro D σ m' d' i
    have W : w.Eq (√D) := ⟨fw, by rw [vw, U.2]; rfl⟩
    have M' := (((((show my.Eq _ from ⟨h3, rfl⟩).mul X).sub ((show mx.Eq _ from ⟨h2, rfl⟩).mul Y)).add
      ((((eqNat 2).mul ((show yy.Eq _ from ⟨h5, rfl⟩).sub (show xx.Eq _ from ⟨h4, rfl⟩))).mul X).mul Y)).add
      ((show xy.Eq _ from ⟨h6, rfl⟩).mul ((X.mul X).sub (Y.mul Y))))
    have M := (((((show n.Eq _ from ⟨h1, rfl⟩).add ((show mx.Eq _ from ⟨h2, rfl⟩).mul X)).add ((show my.Eq _ from ⟨h3, rfl⟩).mul Y)).add
      (((show xx.Eq _ from ⟨h4, rfl⟩).mul X).mul X)).add (((show yy.Eq _ from ⟨h5, rfl⟩).mul Y).mul Y)).add
      (((show xy.Eq _ from ⟨h6, rfl⟩).mul X).mul Y)
    have D' := ((((eqNat 2).mul ⟨fp, rfl⟩).mul X).add (show q.Eq _ from ⟨fq, rfl⟩)).neg.mul Y
    have comp : ∀ {e f k : Surd}, e.Fit → f.Fit → k.Fit → ∀ hi : Bool,
        (if hi then (2 * w * (my * x - mx * y + 2 * (yy - xx) * x * y + xy * (x * x - y * y)) +
            (if hi then -(2 * p * x + q) * y else -(-(2 * p * x + q) * y))) * (x * e + y * f + hv * k) +
          2 * w * (n + mx * x + my * y + xx * x * x + yy * y * y + xy * x * y + (if hi then w else -w)) * (-y * e + x * f)
         else -((2 * w * (my * x - mx * y + 2 * (yy - xx) * x * y + xy * (x * x - y * y)) +
            (if hi then -(2 * p * x + q) * y else -(-(2 * p * x + q) * y))) * (x * e + y * f + hv * k) +
          2 * w * (n + mx * x + my * y + xx * x * x + yy * y * y + xy * x * y + (if hi then w else -w)) * (-y * e + x * f))).val =
        (if hi then (1 : ℝ) else -1) * ((e.val * x.val + f.val * y.val + hv.val * k.val) * (2 * √D * m' +
          (if hi then (1 : ℝ) else -1) * d') + (-e.val * y.val + f.val * x.val) *
          (2 * √D * (Along.meanAt ⟨c0, kk, e0, f0, (n, mx, my, xx, yy, xy), some (p, q, r), some hv⟩ x.val y.val +
            (if hi then (1 : ℝ) else -1) * √D))) := by
      intro e f k fe ff fk hi
      have L := ((X.mul ⟨fe, rfl⟩).add (Y.mul ⟨ff, rfl⟩)).add (H.mul ⟨fk, rfl⟩)
      have T := (Y.neg.mul ⟨fe, rfl⟩).add (X.mul ⟨ff, rfl⟩)
      cases hi
      · have V := ((((((eqNat 2).mul W).mul M').add D'.neg).mul L).add ((((eqNat 2).mul W).mul (M.add W.neg)).mul T)).neg
        simp only [Bool.false_eq_true, if_false] at V ⊢
        rw [V.2]; simp only [Along.meanAt]; ring
      · have V := (((((eqNat 2).mul W).mul M').add D').mul L).add ((((eqNat 2).mul W).mul (M.add W)).mul T)
        simp only [if_true] at V ⊢
        rw [V.2]; simp only [Along.meanAt]; ring
    fin_cases i <;> cases high
    · exact comp he.1 hf'.1 hk.1 false
    · exact comp he.1 hf'.1 hk.1 true
    · exact comp he.2.1 hf'.2.1 hk.2.1 false
    · exact comp he.2.1 hf'.2.1 hk.2.1 true
    · exact comp he.2.2 hf'.2.2 hk.2.2 false
    · exact comp he.2.2 hf'.2.2 hk.2.2 true

end LeanKernel
