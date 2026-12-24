import LeanKernel

/-!
# Threaded

A bolt with a thread, the plate it is screwed into, a bent pipe and a body with a smooth outline. All of these are computed in
floating point and marked approximate. In `together` the pipe is a body of its own beside a block, which stays exact.
-/

open LeanKernel Solid Loft

namespace Examples.Features.Threaded

/-! A bolt and its nut thread -/

def head : Res Solid := feature do return block (vec (-8) (-8) (-6)) (vec 8 8 0)

/-- A right-handed M10 thread, a little thinner than the hole it goes into. -/
def bolt : Res Built := feature do return (← head) ∪ (← Approx.thread 10 (3 / 2) 20 (clearance := 1 / 20))

def plate : Res Solid := feature do return block (vec (-15) (-15) 0) (vec 15 15 8)

/-- The thread to cut away begins below the plate and ends above it. -/
def tapped : Res Built := feature do
  return (← plate) \ (← Approx.thread 10 (3 / 2) 10 (side := .inside) (plane := { Approx.flat with o := vec 0 0 (-1) }))

/-! Pipes -/

/-- A pipe through points, with a round bend at each corner. -/
def pipe : Res Built := feature do
  Approx.pipe (.bent [vec 0 0 0, vec 40 0 0, vec 40 30 0, vec 40 30 25] 8) 3 (wall := 1 / 2)

/-- A wire along the smooth curve through points. -/
def wire : Res Built := feature do Approx.pipe (.through [vec 0 0 0, vec 10 0 5, vec 20 10 0, vec 30 0 0]) 2

/-- The wire beside an exact block. -/
def together : Res Bodies := feature do (((← plate).bodies "plate").beside "wire" (← wire))

/-! Smooth outlines -/

def cam : Res Built := feature do Approx.extruded [(14, 0), (9, 9), (0, 10), (-9, 4), (-10, -4), (0, -9)] 0 6

def bowl : Res Built := feature do Approx.revolved [(10, 0), (13, 4), (10, 9), (6, 4)] 270

#eval bolt >>= fun b => return (← b.approximateVolume).told
#eval wire >>= fun b => return (← b.approximateVolume).told

end Examples.Features.Threaded
