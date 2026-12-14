always make sure kernel features like fillets and chamfers etc.. are only implemented in a generic way that is never over fitted to specific geometry or cases, but should work in all cases.

use lean to prove features and maximize the reliability and flexibilty of features.

use the minimum amount of code needed to get the maximum flexibility, usefulness and performance.

always use the smarter way that is better in the long run than the easier way that is quicker to do. even if it takes more work.

if an exact mathematical answer exists, we should be able to match it exactly.

## Simplifying composed formulas: discover, then prove

The main nuance is separating discovering the cancellations from proving them. Lean is great at the second part, not the first.

- **Lean 4 (proving & preconditions)**: Lean is a theorem prover, not an optimizing simplifier. Tactics like `field_simp`, `ring`, and `grind` can prove that the simplified formula equals the composed original over ℝ and force you to see every side condition (denom ≠ 0, x ≥ 0, sign of b*d when clearing fractions). It won't automatically search for the cheapest formula.
- **Equality saturation / e-graphs (egg / egglog, in Rust)**: built specifically for finding those cancellations. Feed it the composed expression, algebraic rewrite rules, and an explicit cost model (e.g. div = 15, sqrt = 20, mul = 3, add = 1), and it explores all equivalent rearrangements simultaneously to extract the lowest-cost form.
- **CAS (SymPy / Symbolics.jl)**: often the fastest way to prototype. Symbolically compose 2–3 closed-form stages, run `cancel` / `simplify` / `cse` (common subexpression elimination), and inspect what drops out.

The strongest workflow combines them:

1. Discover the fused/cancelled form with egglog (cost-guided) or SymPy (`cancel` + `cse`).
2. Verify exact algebraic equivalence + domain preconditions in Lean 4 (or Z3).
3. Check IEEE-754 behavior (e.g. with Herbie or property tests/fuzzing) and benchmark.
