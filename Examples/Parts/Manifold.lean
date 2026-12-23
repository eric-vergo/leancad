import LeanKernel

/-!
# Manifold

A valve manifold of 90 by 50 by 40 mm with a main bore and three ports that meet it.
-/

open LeanKernel Solid

namespace Examples.Parts.Manifold

/-- The part. -/
def part : Res Solid :=
  let port := fun (x : Surd) => cylinder (vec x 25 20) (vec x 25 41) 5 ∪ cylinder (vec x 25 30) (vec x 25 41) 7
  .ok (cuts (block (vec 0 0 0) (vec 90 50 40)) ([cylinder (vec (-1) 25 20) (vec 75 25 20) 7] ++ [20, 45,
      70].map port ++
    [cylinder (vec 10 8 (-1)) (vec 10 8 41) 3.3, cylinder (vec 80 42 (-1)) (vec 80 42 41) 3.3]))

/-- With ports as wide as the main bore. -/
def widerPorts : Res Solid :=
  let port := fun (x : Surd) => cylinder (vec x 25 20) (vec x 25 41) 7
  .ok (cuts (block (vec 0 0 0) (vec 90 50 40)) (cylinder (vec (-1) 25 20) (vec 80 25 20) 7 :: [20, 45,
      70].map port))

/-- With a slanted port from one side. -/
def slantedPort : Res Solid := do return (← part) \ cylinder (vec 32 (-5) 5) (vec 32 25 20) 3

end Examples.Parts.Manifold
