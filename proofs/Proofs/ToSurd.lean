import Proofs.Placed
import Proofs.Space

/-!
# Real numbers and points that the kernel can write

The kernel computes with its own numbers (`Surd`), and a set of Mathlib is given by real numbers and
points of Euclidean space. In this file we define classes by which Lean's instance search reads the
numbers of the kernel off an expression: numerals, decimals, sums, differences, products, quotients,
powers and square roots, points given by three coordinates, and finite sets of points.

A side condition such as `0 < r` is found by instance search as well, for the expressions whose form
shows it (`IsLess`). It has a class of its own, and not global instances of `Fact`, so that no other
search is changed; a `Fact` is taken too. Where the form does not show the order, as for `√2 - 1`,
the exact comparison of the kernel decides it (`isLess_of_surd`, by `decide +kernel`).

## Main definitions

* `LeanKernel.Surd.realSqrt`: the square root of any number of the kernel.
* `LeanKernel.ToSurd x`: a fit number of the kernel that denotes `x`.
* `LeanKernel.ToCoords v`, `LeanKernel.ToPoint p`: a fit point of the kernel with the coordinates
  `v`, or that denotes `p`.
* `LeanKernel.ToPoints S`: a list of fit points of the kernel that denote the points of `S`.
* `LeanKernel.IsLess x y`, `LeanKernel.Apart p q`: `x < y` and `p ≠ q`, for instance search.

## Tags

surd, exact arithmetic, type class, side condition
-/

open Set

namespace LeanKernel

/-! ### Numbers -/

/-- The square root of a number of the kernel: the simpler form that `Surd.root?` finds, or a new
root. As in Mathlib, it is zero for a number below zero. -/
def Surd.realSqrt (x : Surd) : Surd :=
  match x.root? with
  | some y => y
  | none => if x.sign > 0 then .ext 0 1 x else 0

theorem Surd.realSqrt_spec {x : Surd} (h : x.Fit) : x.realSqrt.Fit ∧ x.realSqrt.val = √x.val := by
  unfold Surd.realSqrt
  split
  · rename_i y e
    exact ⟨(Surd.root_spec h e).1, (Surd.root_spec h e).2.1⟩
  · rw [Surd.sign_spec h]
    split_ifs with p
    · have p' : 0 < x.val := by
        by_contra n
        rcases (not_lt.1 n).lt_or_eq with l | l <;> simp [l] at p
      refine ⟨⟨Surd.fit_ofRat 0, Surd.fit_ofRat 1, h, p', fun g hg => ?_⟩, ?_⟩
      · exact absurd hg List.not_mem_nil
      · change (0 : Surd).val + (1 : Surd).val * √x.val = _
        rw [Surd.val_nil, Surd.val_one, zero_add, one_mul]
    · have p' : x.val ≤ 0 := by
        by_contra n
        exact p (by simp [_root_.sign_pos (not_le.1 n)])
      exact ⟨Surd.fit_ofRat 0, by rw [Surd.val_nil, Real.sqrt_eq_zero_of_nonpos p']⟩

/-- A fit number of the kernel that denotes the real number `x`. -/
class ToSurd (x : ℝ) where
  /-- The number of the kernel. -/
  surd : Surd
  /-- It is well formed. -/
  fit : surd.Fit
  /-- It denotes `x`. -/
  val_eq : surd.val = x

namespace ToSurd

variable (x y : ℝ)

instance : ToSurd 0 := ⟨0, Surd.fit_ofRat 0, Surd.val_nil⟩

instance : ToSurd 1 := ⟨1, Surd.fit_ofRat 1, Surd.val_one⟩

instance (n : ℕ) [n.AtLeastTwo] : ToSurd ofNat(n) :=
  ⟨.ofRat n, Surd.fit_ofRat _, by rw [Surd.val_ofRat, Rat.cast_natCast]; rfl⟩

instance (n : ℕ) : ToSurd (n : ℝ) :=
  ⟨.ofRat n, Surd.fit_ofRat _, by rw [Surd.val_ofRat]; simp⟩

instance (n : ℤ) : ToSurd (n : ℝ) :=
  ⟨.ofRat n, Surd.fit_ofRat _, by rw [Surd.val_ofRat]; simp⟩

instance (q : ℚ) : ToSurd (q : ℝ) := ⟨.ofRat q, Surd.fit_ofRat _, Surd.val_ofRat q⟩

instance (m : ℕ) (b : Bool) (e : ℕ) : ToSurd (OfScientific.ofScientific m b e : ℝ) :=
  ⟨.ofRat (OfScientific.ofScientific m b e), Surd.fit_ofRat _, by
    rw [Surd.val_ofRat, Rat.cast_ofScientific]⟩

instance [ToSurd x] : ToSurd (-x) :=
  ⟨-surd x, (Surd.neg_fit (fit (x := x))).1, by rw [Surd.val_neg, val_eq]⟩

instance [ToSurd x] [ToSurd y] : ToSurd (x + y) :=
  ⟨surd x + surd y, (Surd.add_fit (fit (x := x)) (fit (x := y))).1, by
    rw [Surd.val_add, val_eq, val_eq]⟩

instance [ToSurd x] [ToSurd y] : ToSurd (x - y) :=
  ⟨surd x - surd y, (Surd.sub_fit (fit (x := x)) (fit (x := y))).1, by
    rw [Surd.val_sub, val_eq, val_eq]⟩

instance [ToSurd x] [ToSurd y] : ToSurd (x * y) :=
  ⟨surd x * surd y, (Surd.mul_fit (fit (x := x)) (fit (x := y))).1, by
    rw [Surd.val_mul (fit (x := x)).real (fit (x := y)).real, val_eq, val_eq]⟩

instance [ToSurd x] [ToSurd y] : ToSurd (x / y) :=
  ⟨surd x / surd y, (Surd.div_spec (fit (x := x)) (fit (x := y))).1, by
    rw [(Surd.div_spec (fit (x := x)) (fit (x := y))).2, val_eq, val_eq]⟩

instance [ToSurd x] : ToSurd x⁻¹ :=
  have one : (1 : Surd).Fit := Surd.fit_ofRat 1
  ⟨1 / surd x, (Surd.div_spec one (fit (x := x))).1, by
    rw [(Surd.div_spec one (fit (x := x))).2, Surd.val_one, val_eq, one_div]⟩

instance [ToSurd x] : ToSurd √x :=
  ⟨(surd x).realSqrt, (Surd.realSqrt_spec (fit (x := x))).1, by
    rw [(Surd.realSqrt_spec (fit (x := x))).2, val_eq]⟩

/-- The power of a number of the kernel, by repeated multiplication. -/
def pow (a : Surd) : ℕ → Surd
  | 0 => 1
  | n + 1 => pow a n * a

theorem pow_spec {a : Surd} (h : a.Fit) (n : ℕ) : (pow a n).Fit ∧ (pow a n).val = a.val ^ n := by
  induction n with
  | zero => exact ⟨Surd.fit_ofRat 1, by rw [pow, Surd.val_one, pow_zero]⟩
  | succ n ih =>
    exact ⟨(Surd.mul_fit ih.1 h).1, by rw [pow, Surd.val_mul ih.1.real h.real, ih.2, pow_succ]⟩

instance (n : ℕ) [ToSurd x] : ToSurd (x ^ n) :=
  ⟨pow (surd x) n, (pow_spec (fit (x := x)) n).1, by rw [(pow_spec (fit (x := x)) n).2, val_eq]⟩

end ToSurd

/-! ### Points -/

/-- A fit point of the kernel with the coordinates `v`. -/
class ToCoords (v : Fin 3 → ℝ) where
  /-- The point of the kernel. -/
  point : P3
  /-- Its numbers are well formed. -/
  fit : point.Fit
  /-- It has the coordinates `v`. -/
  toSpace_eq : point.toSpace.ofLp = v

instance (x y z : ℝ) [ToSurd x] [ToSurd y] [ToSurd z] : ToCoords ![x, y, z] :=
  ⟨⟨ToSurd.surd x, ToSurd.surd y, ToSurd.surd z⟩, ⟨ToSurd.fit, ToSurd.fit, ToSurd.fit⟩, by
    simp only [V3.toSpace, ToSurd.val_eq]⟩

instance : ToCoords 0 :=
  ⟨vec 0 0 0, ⟨Surd.fit_ofRat 0, Surd.fit_ofRat 0, Surd.fit_ofRat 0⟩, by
    ext i
    fin_cases i <;> exact Surd.val_nil⟩

instance : ToCoords 1 :=
  ⟨vec 1 1 1, ⟨Surd.fit_ofRat 1, Surd.fit_ofRat 1, Surd.fit_ofRat 1⟩, by
    ext i
    fin_cases i <;> exact Surd.val_one⟩

/-- A fit point of the kernel that denotes the point `p` of space. -/
class ToPoint (p : Space) where
  /-- The point of the kernel. -/
  point : P3
  /-- Its numbers are well formed. -/
  fit : point.Fit
  /-- It denotes `p`. -/
  toSpace_eq : point.toSpace = p

namespace ToPoint

variable (p q : Space)

instance (v : Fin 3 → ℝ) [ToCoords v] : ToPoint (WithLp.toLp 2 v) :=
  ⟨ToCoords.point v, ToCoords.fit, congrArg (WithLp.toLp 2) (ToCoords.toSpace_eq (v := v))⟩

instance : ToPoint 0 := ⟨ToCoords.point 0, ToCoords.fit, by
  ext i
  exact congrFun ToCoords.toSpace_eq i⟩

instance (i : Fin 3) (x : ℝ) [ToSurd x] : ToPoint (EuclideanSpace.single i x) :=
  ⟨⟨if i = 0 then ToSurd.surd x else 0, if i = 1 then ToSurd.surd x else 0,
      if i = 2 then ToSurd.surd x else 0⟩, by
    have h : (ToSurd.surd x).Fit := ToSurd.fit
    refine ⟨?_, ?_, ?_⟩ <;> dsimp only <;> split_ifs <;> first | exact h | exact Surd.fit_ofRat 0,
    by
    ext j
    fin_cases i <;> fin_cases j <;> simp [V3.toSpace, ToSurd.val_eq, Surd.val_nil]⟩

instance [ToPoint p] : ToPoint (-p) := ⟨-point p, by
    have h : (point p).Fit := fit
    exact ⟨(Surd.neg_fit h.1).1, (Surd.neg_fit h.2.1).1, (Surd.neg_fit h.2.2).1⟩, by
    nth_rw 2 [← toSpace_eq (p := p)]
    ext i
    fin_cases i <;> exact Surd.val_neg _⟩

instance [ToPoint p] [ToPoint q] : ToPoint (p + q) := ⟨point p + point q, fit_add3 fit fit, by
    nth_rw 2 [← toSpace_eq (p := p), ← toSpace_eq (p := q)]
    ext i
    fin_cases i <;> exact Surd.val_add _ _⟩

instance [ToPoint p] [ToPoint q] : ToPoint (p - q) := ⟨point p - point q, by
    have h : (point p).Fit := fit
    have k : (point q).Fit := fit
    exact ⟨(Surd.sub_fit h.1 k.1).1, (Surd.sub_fit h.2.1 k.2.1).1, (Surd.sub_fit h.2.2 k.2.2).1⟩, by
    nth_rw 2 [← toSpace_eq (p := p), ← toSpace_eq (p := q)]
    ext i
    fin_cases i <;> exact Surd.val_sub _ _⟩

instance (x : ℝ) [ToSurd x] [ToPoint p] : ToPoint (x • p) :=
  ⟨(point p).smul (ToSurd.surd x), fit_smul ToSurd.fit fit, by
    have h : (point p).Fit := fit
    have k : (ToSurd.surd x).Fit := ToSurd.fit
    refine Eq.trans ?_ (congrArg₂ (· • ·) (ToSurd.val_eq (x := x)) (toSpace_eq (p := p)))
    ext i
    fin_cases i
    exacts [Surd.val_mul k.real h.1.real, Surd.val_mul k.real h.2.1.real,
      Surd.val_mul k.real h.2.2.real]⟩

end ToPoint

/-- A list of fit points of the kernel that denote the points of the set `S`. -/
class ToPoints (S : Set Space) where
  /-- The points of the kernel. -/
  points : List P3
  /-- Their numbers are well formed. -/
  fit : ∀ p ∈ points, p.Fit
  /-- They denote the points of `S`. -/
  image_eq : V3.toSpace '' {p | p ∈ points} = S

namespace ToPoints

variable (p : Space) (S T : Set Space)

instance : ToPoints ∅ := ⟨[], by simp, by simp⟩

instance [ToPoint p] : ToPoints {p} :=
  ⟨[ToPoint.point p], by simpa using ToPoint.fit, by simp [ToPoint.toSpace_eq]⟩

instance [ToPoint p] [ToPoints S] : ToPoints (insert p S) :=
  ⟨ToPoint.point p :: points S, List.forall_mem_cons.2 ⟨ToPoint.fit, fit⟩, by
    have : {q | q ∈ ToPoint.point p :: points S} = insert (ToPoint.point p) {q | q ∈ points S} :=
      Set.ext fun q => List.mem_cons
    rw [this, image_insert_eq, image_eq, ToPoint.toSpace_eq]⟩

instance [ToPoints S] [ToPoints T] : ToPoints (S ∪ T) :=
  ⟨points S ++ points T, List.forall_mem_append.2 ⟨fit, fit⟩, by
    simp only [List.mem_append, ofPred_or, image_union, image_eq]⟩

end ToPoints

/-! ### Side conditions -/

/-- `x < y`, for instance search. -/
class IsLess (x y : ℝ) : Prop where
  /-- The inequality. -/
  lt : x < y

/-- The exact comparison of the kernel decides `x < y`, by `decide +kernel`. -/
theorem isLess_of_surd {x y : ℝ} [ToSurd x] [ToSurd y]
    (h : (ToSurd.surd x).lt (ToSurd.surd y) = true) : IsLess x y :=
  ⟨by simpa only [ToSurd.val_eq] using
    (Surd.lt_spec (ToSurd.fit (x := x)) (ToSurd.fit (x := y))).1 h⟩

/-- The exact comparison of the kernel decides `x ≤ y`, by `decide +kernel`. -/
theorem le_of_surd {x y : ℝ} [ToSurd x] [ToSurd y]
    (h : (ToSurd.surd y).lt (ToSurd.surd x) = false) : x ≤ y := by
  refine not_lt.1 fun l => Bool.eq_false_iff.1 h ?_
  exact (Surd.lt_spec ToSurd.fit ToSurd.fit).2 (by rwa [ToSurd.val_eq, ToSurd.val_eq])

/-- `m < n` for two numerals, for instance search. -/
class IsLessNat (m n : ℕ) : Prop where
  /-- The inequality. -/
  lt : m < n

instance (m k : ℕ) : IsLessNat m (k + m + 1) := ⟨by omega⟩

namespace IsLess

variable (x y : ℝ)

instance [h : Fact (x < y)] : IsLess x y := ⟨h.out⟩

instance : IsLess 0 1 := ⟨one_pos⟩

instance (n : ℕ) [n.AtLeastTwo] : IsLess 0 ofNat(n) := ⟨Nat.ofNat_pos⟩

instance (n : ℕ) [n.AtLeastTwo] : IsLess 1 ofNat(n) := ⟨Nat.one_lt_ofNat⟩

instance (m n : ℕ) [m.AtLeastTwo] [n.AtLeastTwo] [h : IsLessNat m n] :
    IsLess ofNat(m) ofNat(n) := ⟨Nat.ofNat_lt.2 h.lt⟩

instance [IsLess 0 x] [IsLess 0 y] : IsLess 0 (x + y) := ⟨add_pos lt lt⟩

instance [IsLess 0 x] [IsLess 0 y] : IsLess 0 (x * y) := ⟨mul_pos lt lt⟩

instance [IsLess 0 x] [IsLess 0 y] : IsLess 0 (x / y) := ⟨div_pos lt lt⟩

instance [IsLess 0 x] : IsLess 0 x⁻¹ := ⟨inv_pos.2 lt⟩

instance (n : ℕ) [IsLess 0 x] : IsLess 0 (x ^ n) := ⟨pow_pos lt n⟩

instance [IsLess 0 x] : IsLess 0 √x := ⟨Real.sqrt_pos.2 lt⟩

instance [IsLess 0 x] : IsLess (-x) 0 := ⟨neg_lt_zero.2 lt⟩

instance [IsLess 0 x] [IsLess 0 y] : IsLess (-x) y := ⟨(neg_lt_zero.2 lt).trans lt⟩

instance [IsLess y x] : IsLess (-x) (-y) := ⟨neg_lt_neg lt⟩

end IsLess

/-- `x ≠ y` for two real numbers, for instance search. -/
class IsNe (x y : ℝ) : Prop where
  /-- The numbers differ. -/
  ne : x ≠ y

instance (x y : ℝ) [h : IsLess x y] : IsNe x y := ⟨h.lt.ne⟩

instance (x y : ℝ) [h : IsLess y x] : IsNe x y := ⟨h.lt.ne'⟩

/-- `p ≠ q` for two points of space, for instance search: some coordinate tells them apart. -/
class Apart (p q : Space) : Prop where
  /-- The points differ. -/
  ne : p ≠ q

/-- The kernel decides whether two points differ, by `decide +kernel`. -/
theorem apart_of_point {p q : Space} [ToPoint p] [ToPoint q]
    (h : ((ToPoint.point p).x == (ToPoint.point q).x && (ToPoint.point p).y == (ToPoint.point q).y
      && (ToPoint.point p).z == (ToPoint.point q).z) = false) : Apart p q := by
  have fp : (ToPoint.point p).Fit := ToPoint.fit
  have fq : (ToPoint.point q).Fit := ToPoint.fit
  refine ⟨fun e => (Bool.eq_false_iff.1 h) ?_⟩
  rw [← ToPoint.toSpace_eq (p := p), ← ToPoint.toSpace_eq (p := q), V3.toSpace_eq_iff] at e
  rw [Bool.and_eq_true, Bool.and_eq_true, Surd.beq_spec fp.1 fq.1, Surd.beq_spec fp.2.1 fq.2.1,
    Surd.beq_spec fp.2.2 fq.2.2]
  exact ⟨⟨e.1, e.2.1⟩, e.2.2⟩

/-- The kernel decides whether each coordinate of one point is below that of another, by
`decide +kernel`. -/
theorem forall_lt_of_coords {u v : Fin 3 → ℝ} [ToCoords u] [ToCoords v]
    (h : ((ToCoords.point u).x.lt (ToCoords.point v).x && (ToCoords.point u).y.lt
      (ToCoords.point v).y && (ToCoords.point u).z.lt (ToCoords.point v).z) = true) :
    ∀ i, u i < v i := by
  have fu : (ToCoords.point u).Fit := ToCoords.fit
  have fv : (ToCoords.point v).Fit := ToCoords.fit
  rw [Bool.and_eq_true, Bool.and_eq_true, Surd.lt_spec fu.1 fv.1, Surd.lt_spec fu.2.1 fv.2.1,
    Surd.lt_spec fu.2.2 fv.2.2] at h
  rw [← ToCoords.toSpace_eq (v := u), ← ToCoords.toSpace_eq (v := v)]
  intro i
  fin_cases i
  exacts [h.1.1, h.1.2, h.2]

namespace Apart

variable (x y z x' y' z' : ℝ)

instance (p q : Space) [h : Fact (p ≠ q)] : Apart p q := ⟨h.out⟩

instance [h : IsNe x x'] : Apart !₂[x, y, z] !₂[x', y', z'] :=
  ⟨fun e => h.ne (congrArg (· 0) e)⟩

instance [h : IsNe y y'] : Apart !₂[x, y, z] !₂[x', y', z'] :=
  ⟨fun e => h.ne (congrArg (· 1) e)⟩

instance [h : IsNe z z'] : Apart !₂[x, y, z] !₂[x', y', z'] :=
  ⟨fun e => h.ne (congrArg (· 2) e)⟩

instance [h : IsNe x 0] : Apart !₂[x, y, z] 0 := ⟨fun e => h.ne (congrArg (· 0) e)⟩

instance [h : IsNe y 0] : Apart !₂[x, y, z] 0 := ⟨fun e => h.ne (congrArg (· 1) e)⟩

instance [h : IsNe z 0] : Apart !₂[x, y, z] 0 := ⟨fun e => h.ne (congrArg (· 2) e)⟩

instance (i : Fin 3) [h : IsNe x 0] : Apart (EuclideanSpace.single i x) 0 :=
  ⟨fun e => h.ne (by simpa using congrArg (· i) e)⟩

instance (v : Fin 3 → ℝ) [h : Apart (WithLp.toLp 2 v) 0] : Apart 0 (WithLp.toLp 2 v) :=
  ⟨h.ne.symm⟩

instance (i : Fin 3) [h : Apart (EuclideanSpace.single i x) 0] :
    Apart 0 (EuclideanSpace.single i x) := ⟨h.ne.symm⟩

end Apart

end LeanKernel
