import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.geometry.periodic_bspline_prism

/-- A prism on a periodic spline of the second degree, whose poles are a square's corners: four parabolas from side to side. -/
def solid (_ : Unit) : Res Solid :=
  let part := fun (x y : Surd) => block (vec (if x.sign < 0 then x else 0) (if y.sign < 0 then y else 0) 0) (vec (if x.sign < 0 then 0 else x) (if y.sign < 0 then 0 else y) 10) ∩
    parabolic (x, 0) (x, y) (0, y)
  .ok (unions [part 10 10, part (-10) 10, part (-10) (-10), part 10 (-10)])

def volume (_ : Unit) : Val := 10 * (400 - 4 * 50 / 3)

def area (_ : Unit) : Val := 2000 / 3 + 10 * 4 * 10 * (1 + Val.log (1 + √2) * (1 / √2))

end BrepBench.geometry.periodic_bspline_prism
