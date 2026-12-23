import Proofs.ArcSeries
import Proofs.LoftMade
import Proofs.LoftHeld

/-!
# The cross-sections of a loft with a straight skin

In this file we prove that no cross-section of a loft with a straight skin meets itself, for outlines of lines and arcs. The
kernel shows it with polynomials that are near the pieces of the outlines; that they are near is proved for an arc in
`Proofs.ArcSeries`.

## Main statements

* `LeanKernel.Loft.Fits.rows`: the kernel's polynomials are near the lines and arcs whose numbers a loft holds.
* `LeanKernel.Loft.Made.section_simple`: two places of a cross-section with the same point are the same place of the closed curve.
* `LeanKernel.Loft.section_simple_of_through`: the same for each loft that `Loft.through` makes of outlines that are not tilted.

## Tags

loft, arc, simple closed curve, enclosure
-/

namespace LeanKernel.Loft

open Tight

local notation "B" => Loft.Outline.bits

/-- How the point of a piece moves. -/
noncomputable def Piece.rate : Piece → ℝ → ℝ × ℝ
  | line p q, _ => q - p
  | arc _ r a e, s => ((e - a) * -(r * Real.sin (a + s * (e - a))), (e - a) * (r * Real.cos (a + s * (e - a))))

/-- The piece `j` of the outline `i`, and how its point moves, in the units of a loft of the scale `k`. -/
noncomputable def way (k : ℤ) (c : ℕ → ℕ → Piece) (i j : ℕ) (s : ℝ) : ℝ × ℝ := ((2 : ℝ) ^ k)⁻¹ • (c i j).at_ s
noncomputable def way' (k : ℤ) (c : ℕ → ℕ → Piece) (i j : ℕ) (s : ℝ) : ℝ × ℝ := ((2 : ℝ) ^ k)⁻¹ • (c i j).rate s

theorem Piece.hasDerivAt (p : Piece) (x : ℝ) :
    HasDerivAt (fun s => (p.at_ s).1) (p.rate x).1 x ∧ HasDerivAt (fun s => (p.at_ s).2) (p.rate x).2 x := by
  cases p with
  | line p q =>
    have d : ∀ a b : ℝ, HasDerivAt (fun x => (1 - x) * a + x * b) (b - a) x := fun a b =>
      ((((hasDerivAt_id' x).const_sub 1).mul_const a).add ((hasDerivAt_id' x).mul_const b)).congr_deriv (by ring)
    simp only [at_, rate, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Prod.fst_sub, Prod.snd_sub]
    exact ⟨d _ _, d _ _⟩
  | arc c r a e =>
    have d : HasDerivAt (fun s => a + s * (e - a)) (e - a) x := by simpa using ((hasDerivAt_id' x).mul_const (e - a)).const_add a
    simp only [at_, rate, Prod.fst_add, Prod.snd_add]
    exact ⟨((d.cos.const_mul r).const_add c.1).congr_deriv (by ring), ((d.sin.const_mul r).const_add c.2).congr_deriv (by ring)⟩

theorem Piece.continuous_rate (p : Piece) : Continuous p.rate := by
  cases p with
  | line => exact continuous_const
  | arc => unfold rate; fun_prop

/-- The kernel's polynomials are near the pieces whose numbers it holds. -/
theorem Piece.In.follows {k : ℤ} {p : Piece} {s : Span} (h : p.In k s) {n : ℕ} (hn : 0 < n) (m a : ℚ) :
    Span.Follows (s.lines B n m a) (n + 1) m a (fun x => ((2 : ℝ) ^ k)⁻¹ • p.at_ x) fun x => ((2 : ℝ) ^ k)⁻¹ • p.rate x := by
  have w : ∀ {x : ℝ} {I : Fix}, Piece.In.length k x I → I.Holds B (((2 : ℝ) ^ k)⁻¹ * x) := fun {x I} h => by
    rw [inv_mul_eq_div]; exact h
  cases p with
  | line p q =>
    cases s with
    | arc => exact h.elim
    | oval => exact h.elim
    | line p' q' =>
      obtain ⟨h1, h2, h3, h4⟩ := h
      have := Span.lines_line (a := ((2 : ℝ) ^ k)⁻¹ • p) (b := ((2 : ℝ) ^ k)⁻¹ • q) (w h1) (w h2) (w h3) (w h4) hn m a
      convert this using 2
      · simp only [at_]; module
      · simp only [rate]; module
  | arc c r x y =>
    cases s with
    | line => exact h.elim
    | oval => exact h.elim
    | arc c' r' x' y' =>
      obtain ⟨h1, h2, h3, h4, h5⟩ := h
      have := Span.lines_arc (C := ((2 : ℝ) ^ k)⁻¹ • c) (w h1) (w h2) (w h3) h4 h5 n m a
      convert this using 2
      · ext <;> simp only [at_, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul] <;> ring
      · ext <;> simp only [rate, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring

variable {t : Loft} {c : ℕ → ℕ → Piece}

/-- The kernel's polynomials are near the lines and arcs whose numbers a loft holds. -/
theorem Keeps.rows (fits : t.Keeps c) : Rows t (way t.scale c) (way' t.scale c) where
  near i hi j hj _ m h hn := (fits.holds i hi j hj).follows hn m h
  deriv i _ j _ x := by
    obtain ⟨d1, d2⟩ := (c i j).hasDerivAt x
    exact ⟨d1.const_mul _, d2.const_mul _⟩
  cont i _ j _ := show Continuous fun s => _ from (c i j).continuous_rate.const_smul (((2 : ℝ) ^ t.scale)⁻¹)
  closes i hi j hj := by simp only [way, fits.closes i hi j hj]

/-- Where each outline has its own height, `Fits` and `Keeps` say the same. -/
theorem Fits.keeps (fits : t.Fits c) (e : t.spans.size = t.heights.size) : t.Keeps c :=
  ⟨by rw [e]; exact fits.holds, by rw [e]; exact fits.closes, fits.low, by rw [e]; exact fits.high⟩

theorem Keeps.fits (h : t.Keeps c) (e : t.spans.size = t.heights.size) : t.Fits c :=
  ⟨by rw [← e]; exact h.holds, by rw [← e]; exact h.closes, h.low, by rw [← e]; exact h.high⟩

/-- The piece `j` of the cross-section at the share `u` of the layer `k`, and how its point moves. -/
noncomputable def sect (t : Loft) (c : ℕ → ℕ → Piece) (k : ℕ) (u : ℝ) : ℕ → ℝ → ℝ × ℝ :=
  fig t.weights[k]! (fun i j => (c i j).at_) u
noncomputable def sect' (t : Loft) (c : ℕ → ℕ → Piece) (k : ℕ) (u : ℝ) : ℕ → ℝ → ℝ × ℝ :=
  fig t.weights[k]! (fun i j => (c i j).rate) u

/-- No cross-section meets itself: two places with the same point are the same place of the closed curve. Next to an outline that
is a point this is said of the heights that are not its own. -/
theorem Made.section_simple (m : Made t) (fits : t.Keeps c) {k : ℕ} (hk : k + 1 < t.heights.size) {u : ℝ}
    (o : Open t.heights.size (t.tips.1 = true) (t.tips.2 = true) k u) {i j : ℕ} (hi : i < t.around) (hj : j < t.around) {x y : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) (e : sect t c k u i x = sect t c k u j y) :
      Same t.around i x j y := by
  have tip : ∀ i, (∃ p, ∀ j < t.around, c i j = .line p p) → ∃ p, ∀ j < t.around, ∀ x, way t.scale c i j x = p := by
    rintro i ⟨p, hp⟩
    refine ⟨((2 : ℝ) ^ t.scale)⁻¹ • p, fun j hj x => ?_⟩
    rw [way, hp j hj, Piece.at_, ← add_smul, sub_add_cancel, one_smul]
  refine m.same fits.rows (fun a => tip _ (fits.low a)) (fun a => tip _ (fits.high a)) hk o hi hj hx hy ?_
  have go : ∀ j x, fig t.weights[k]! (way t.scale c) u j x = ((2 : ℝ) ^ t.scale)⁻¹ • sect t c k u j x := fun j x => by
    simp only [sect, fig, way, Finset.smul_sum]
    exact Finset.sum_congr rfl fun a _ => smul_comm _ _ _
  rw [go, go, e]

/-- No cross-section of a loft with a straight skin that `Loft.through` makes of outlines that are not tilted meets itself, for
all closed outlines of lines and arcs that its enclosures hold. -/
theorem section_simple_of_through {l : List Outline} {matching : Matching} (flat : ∀ s ∈ l, s.tilt = none)
    (made : Loft.through l (skin := .straight) (matching := matching) = .ok t) (fits : t.Fits c) {k : ℕ}
      (hk : k + 1 < t.heights.size)
    {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) {i j : ℕ} (hi : i < t.around) (hj : j < t.around) {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hy : y ∈ Set.Icc (0 : ℝ) 1)
    (e : (1 - u) • (c k i).at_ x + u • (c (k + 1) i).at_ x = (1 - u) • (c k j).at_ y + u • (c (k + 1) j).at_ y) :
    Same t.around i x j y := by
  obtain ⟨m, s, -⟩ := from_through flat made
  refine m.section_simple (fits.keeps s.1) hk (open_of_mem hu) hi hj hx hy ?_
  simpa only [sect, s.fig m hk] using e

end LeanKernel.Loft
