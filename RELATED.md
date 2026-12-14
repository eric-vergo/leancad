# Related work

Lean libraries that may be of use here: where in them to look, and for what. Looked through on 2026-12-13.

**No B-rep or CAD kernel in Lean was found.** What follows is algebra the kernel could run, and mathematics its
proofs could use.

Searched: the `leanprover` organisation, Mathlib, `physlib`, and the [Palomar registry](https://palomar-registry.org).
The other repositories of `leanprover-community` were only read by name and description.

## To run in the kernel

The `hex` libraries: exact algebra, on Lean 4.36.0, without Mathlib, Apache 2.0. Each has a `-theory` package with its
proofs against Mathlib, for `proofs/`. Manual: <https://kim-em.github.io/hex-dev/>. Version looked at: v0.14.0.

The cost: leancad is core Lean only, and `hex-number-field` with `hex-real-roots` brings in over 20 packages,
`batteries` among them.

| Library | Where | For |
|---|---|---|
| [hex-number-field](https://github.com/leanprover/hex-number-field) | `HexNumberField/Radical.lean`: `sqrt`, `nthRoot`; `IntegerRoots.lean`: `ZPoly.algebraicRoots`; `RealSign.lean`: `QAdjoin.signApprox`; `CommonField.lean`: `common` | Roots within roots, where `rootOf` (`Curve.lean`) refuses. `boolean/golf-ball` wants √(1+φ²) |
| [hex-number-field-tower](https://github.com/leanprover/hex-number-field-tower) | `HexNumberFieldTower/Basic.lean`, `Arithmetic.lean` | One field for a whole solid, a root joined to it at a time. May suit many sums better than the above; not timed |
| [hex-real-roots](https://github.com/leanprover/hex-real-roots) | `HexRealRoots/Isolate.lean`: `ZPoly.isolateRealRoots?`; `Var.lean`: `sturmCount`, `rootCount`; `Refine.lean`: `refineTo` | How many real roots a fibre has, for certain, where `Trace.lean` takes two within `near` as twins. Wants whole coefficients and no repeated root |
| [hex-resultant](https://github.com/leanprover/hex-resultant) | `HexResultant/Subresultant.lean`: `resultant`; `Discriminant.lean`: `disc` | The `u` at which a traced curve turns back or crosses itself: the zeros of the discriminant in `v`, rather than a search |
| [hex-mv-poly](https://github.com/leanprover/hex-mv-poly) | `HexMvPoly` | Polynomials in several unknowns, to write two surfaces' crossing as one before taking a resultant |
| [hex-truncated-series](https://github.com/leanprover/hex-truncated-series) | `HexTruncatedSeries/Sqrt.lean`, `Inverse.lean`, `Comp.lean`, `Revert.lean` | A curve about one of its points as an exact power series: which way it leaves a place where surfaces touch, and cubics fitted to it. Not tried |

### Timed

One run each, compiled, on a busy machine: good for the order of size only.

| What | hex | leancad |
|---|---|---|
| √(1+φ²), exactly | 27 ms | refused |
| One over it | 6 ms | |
| Real roots, degree 4 | 0.29 ms | 0.09 ms, floats (`allRoots`) |
| Real roots, degree 8 | 0.87 ms | 0.13 ms |
| Real roots, degree 16 | 9.2 ms | 0.65 ms |

So: `Surd` for what it can hold, algebraic numbers only past it; floats to follow a curve, exact counts only where two
roots come near.

## To use in the proofs

### Mathlib (already in `proofs/`)

| Where, under `Mathlib/` | For |
|---|---|
| `MeasureTheory/Integral/DivergenceTheorem.lean` | Volume from the boundary, as `Measure.lean` does it. **For boxes only**: for a solid with curved faces it is still to be proved |
| `MeasureTheory/Function/Jacobian.lean`: `lintegral_image_eq_lintegral_abs_det_fderiv_mul` | Change of variables: volumes of bent or swept bodies |
| `MeasureTheory/Measure/Lebesgue/Basic.lean`: `volume_regionBetween_eq_lintegral` | Area between two graphs: the profiles `Slices.volume_round` asks for (cone, spheroid, torus) |
| `MeasureTheory/Measure/Lebesgue/VolumeOfBalls.lean` | Balls in any dimension |
| `MeasureTheory/Measure/Hausdorff.lean` | What a curved face's area is. Nothing of our areas is proved |
| `Analysis/InnerProductSpace/NormDet.lean`: `LinearMap.hausdorffMeasure_image`, `normDet_sq_eq_det_gram` | By how much a linear map scales area: √det of its Gram matrix. The step from which a curved face's area is to be proved; that itself is not there |
| `Analysis/Calculus/ImplicitFunction/Bivariate.lean` | A crossing is a smooth curve where the surfaces are not tangent |
| `Analysis/ConstantSpeed.lean`: `naturalParameterization`; `Analysis/BoundedVariation.lean` | The length of a curve, and a curve by its length |
| `Tactic/Inclusion/`: `by dyadic_interval` | Bounds by intervals, of several unknowns each in a range: that two patches are clear of one another. Tried: it proves `0 < (x - 3)² + y² - 1` for `x`, `y` in [0, 1]. As it comes it did not prove bounds on `√(1 + x²)`, `cos x` or `exp x` |
| `Algebra/Polynomial/Sturm/Sequence.lean` | Sturm sequences are defined here; the theorem that counts roots is in `hex-real-roots-theory` |
| `RingTheory/Polynomial/Resultant/Basic.lean`, `RingTheory/Polynomial/Bernstein.lean` | Resultants; the basis of Bézier curves. There are no Bézier curves, splines or quadrics |
| `Topology/MetricSpace/Thickening.lean` | Offsets: all within a distance of a set. Beside `Fillet.lean`'s `filled` and `rounded` |

### Others

| Library | Where | For |
|---|---|---|
| [hex-real-roots-theory](https://github.com/leanprover/hex-real-roots-theory) | `HexRealRootsTheory/SturmTheorem.lean`: `IsSturmChain.sturm_Ioc`; `Drivers.lean`: `isolateRealRoots?_isSome` | That no root, and so no arc, is missed |
| [hex-rcf](https://github.com/leanprover/hex-rcf) | `HexRCF/Tactic.lean`: `by rcf` | Decides any polynomial inequality in **one** real unknown |
| [sos](https://github.com/leanprover/sos) | `SOS`: `by sos` | Polynomial inequalities in **several**. On Lean 4.33.1, and needs a C solver |
| [lp](https://github.com/leanprover/lp) | `by lp` | Linear inequalities: cells between planes. On Lean 4.33.1 |
| [physlib](https://github.com/leanprover-community/physlib) | see below | Moving bodies, mass properties |

**physlib** is on the same Lean and Mathlib as `proofs/`, but is some 468,000 lines of physics with a `Space` type of
its own: copy the idea, do not depend on it. `PhyslibAlpha` is reviewed less and not promised to be kept working.

| Where | For |
|---|---|
| `Physlib/ClassicalMechanics/RigidBody/AngularVelocity.lean`: `velocity_eq_angularVelocity`, `angularVelocityTensor_transpose` | `v = V + ω × r` for any differentiable rigid motion. With it: a sweep touches its envelope where the normal is square to `v`, which `Sweep.lean` and `Carry.lean` rest on |
| `Physlib/SpaceAndTime/Time/MatrixDerivatives.lean`, `Physlib/Mathematics/Modules/CrossProductMatrix.lean` | What that proof needs: rates of matrices, and `ω ×` as a matrix |
| `Physlib/SpaceAndTime/Space/EuclideanGroup/` | Rigid motions as a group acting on points |
| `Physlib/ClassicalMechanics/RigidBody/Basic.lean`: `centerOfMass`, `inertiaTensor`, `inertiaTensorAbout_eq_centerOfMass_add_pointMass` | Should the kernel come to give centres of mass and inertia. (The solid sphere's tensor is stated there, not proved) |
| `PhyslibAlpha/Mathematics/Geometry/Sphere/Polar.lean`: `slice_measurePreserving`, `integral_ball_coord` | Volume by slices. **Used**: `proofs/Proofs/Slices.lean` has it anew, along any axis |
| `PhyslibAlpha/Mathematics/Geometry/Sphere/Profile.lean`: `sphereIntegral_dir` | Archimedes' hat box: areas on a ball by height |

## To read, not to run

| What | For |
|---|---|
| [Chazelle's triangulation in linear time](https://github.com/RBarish-UTokyo/LinearTimeTriangulation-ChazelleAlgorithm-Lean4) (PALOMAR-2026-10-05-000003) | A proved triangulation of simple polygons. Its program is for an ideal machine on real numbers. Of use if flat faces are meshed |
| [Pierce–Birkhoff in the plane](https://github.com/yooeonwoo/pierce-birkhoff-dim2-lean) (PALOMAR-2026-11-28-000066) | The plane cut into strips by sorted root curves, with resultants: the shape of a proof that `Trace.lean` finds every arc |
| [illuminate](https://github.com/leanprover/illuminate), `src/Illuminate/Geometry/` | Diagrams in the plane, in floats. For drawing, at most |
| [LeanSMILES](https://github.com/ATOMSLab/LeanSMILES), `LeanLearn/Regression/Certificates.lean` and its `Proofs/` twin: `checkResidual`, `checkResidual_sound` | A float answer read as the fraction it is and checked exactly, with a theorem that a pass bounds the error whatever found it. The pattern for traced curves: a polynomial of opposite signs either side of a point has a root between |
| The same, `tools/rdkit_invariance_cases.py` | Tests by what must hold of any input, so that no answer is wanted. Tried here as V(A) + V(B) = V(A ∪ B) + V(A ∩ B) on random pairs: it held wherever there were volumes, and found the cylinders that touch |

## Looked for and not found

- On Palomar, no result at all for: CAD, NURBS, Bézier, fillet, offset surface, rolling ball, swept volume, helix. Its
  results for "b-rep" have nothing to do with the subject.
- At [ATOMSLab](https://github.com/ATOMSLab) (2026-12-14), anything to depend on: it is chemistry, with no geometry. Its
  `LeanLJ`, `LeanBET` and `LeanSAFT` write a formula once for floats and ℝ, as `Arith` does here.
- In Mathlib: semialgebraic sets, the area formula for curved surfaces, regularised Booleans. The last are proved here,
  in `proofs/Proofs/BRep/Boolean.lean`.
