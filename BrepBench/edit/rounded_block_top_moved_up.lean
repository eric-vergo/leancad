import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.edit.rounded_block_top_moved_up

-- Every face except the floor moves up with the top. The fillet moves with it, and the vertical faces slide along
-- themselves.
/-- A block's top moved up, carrying its fillet with it. -/
def solid (_ : Unit) : Res Solid := do
  (← (block o (vec 40 30 10)).filleted (fun p => p.y = 30 && p.z = 10) 3).edited fun (s : Surf) =>
    .ok (some (match s with
      | .plane n d => if ((Surf.plane zAxis 0).same s).isSome then s else .plane n (d + 6 * n.z)
      | .cyl c a r2 => .cyl (c + vec 0 0 6) a r2
      | _ => s))

def volume (_ : Unit) : Val := 40 * 30 * 16 - (1 - π / 4) * 3 ^ 2 * 40

def area (_ : Unit) : Val := 2 * (40 * 30 + 40 * 16 + 30 * 16) - 2 * 3 * 40 + π / 2 * 3 * 40 - 2 * (1 - π / 4) * 3 ^ 2

end BrepBench.edit.rounded_block_top_moved_up
