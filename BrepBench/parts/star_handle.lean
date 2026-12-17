import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.parts.star_handle

/-- The handle's dimensions: the tips are centred 33.1 out on the axes, and the fillets 15.9 out on the diagonals. -/
def a : Surd := 33.1
def c : Surd := 15.9
/-- The vector from a fillet's centre to the centre of the neighbouring tip, its length, and the length of the side
between the points where it touches the two. -/
def w : P2 := (a - c / √2, -(c / √2))
def D : Surd := √(w.1 * w.1 + w.2 * w.2)
def L : Surd := √(D * D - 49)
/-- The unit normal, pointing toward the tip, of the side between the tip on `+x` and the neighbouring fillet toward
`+y`. -/
def n : P2 := ((7 * w.1 + L * w.2) / (D * D), (7 * w.2 - L * w.1) / (D * D))

/-- A star handle: an outline of four tips and four fillets joined by straight sides, extruded 12 high with a draft of
2°. -/
def solid (_ : Unit) : Res Solid := do
  let tip : P2 := (a, 0)
  let d := n.1 * tip.1 + n.2 * tip.2 - 4
  -- The point where the arm's two sides meet beyond its tip, and where one meets the next arm's side on the diagonal.
  let far := d / n.1
  let near := d / (n.1 + n.2)
  let turn := fun (k : Nat) (p : P2) => (List.range k).foldl (fun (p : P2) _ => (-p.2, p.1)) p
  -- The star is a union of four kites from the centre, so that the edges where they meet, on the diagonals, stay
  -- edges when the sides are drafted.
  let star := unions ((List.range 4).map fun k => extrude ([(0, 0), (near, -near), (far, 0), (near, near)].map (turn k)) 0 12)
  -- Beyond the two points where its sides touch a tip, the region outside the tip.
  let touch := (tip.1 - 4 * n.1, -(4 * n.2))
  let past := fun (k : Nat) =>
    let (t, u, u') := (turn k tip, turn k (touch.1 - tip.1, touch.2), turn k (touch.1 - tip.1, -touch.2))
    let side := fun (x : P2) => let m := vec x.2 (-x.1) 0; (Surf.plane m (m.dot (vec t.1 t.2 0)), false)
    prim [side (-u.1, -u.2), side u'] (some ⟨(-40, -40, -1), (40, 40, 13)⟩) \ drill t.1 t.2 4 0 12
  -- Between the point where two sides cross and the fillet they touch: the quadrilateral from that vertex through the
  -- points of contact to the fillet's centre, minus the fillet.
  let mid : P2 := (c / √2, c / √2)
  let on : P2 := (mid.1 + 3 * n.1, mid.2 + 3 * n.2)
  let fill := fun (k : Nat) => let f := turn k mid
    extrude ([(near, near), on, mid, (on.2, on.1)].map (turn k)) 0 12 \ drill f.1 f.2 3 0 12
  let outline := (star \ unions ((List.range 4).map past)) ∪ unions ((List.range 4).map fill)
  -- The faces to draft are the star's planar sides and the cylindrical ones, not the planes through the fillets'
  -- centres.
  let sides := fun (s : Surf) => match s with
    | .plane m _ => m.z.isZero && (List.range 4).all fun k =>
      [tip, (c / √2, c / √2)].all fun x => let t := turn k x; !(s.side (vec t.1 t.2 0) == 0)
    | .cyl .. => true
    | _ => false
  let drafted ← lean sides 0 2 outline
  -- The outline is drawn in the plane `y = 0`, with its first coordinate along `x` and its second along `z`, and is
  -- extruded along `y`.
  drafted.placed o (vec 1 0 0) (vec 0 0 (-1)) (vec 0 1 0)

/-- The angle `θ` that the arc of a tip turns through from the axis to the point where a side touches it, with its
cosine and sine. -/
def θ : Val := acos (((c / √2 - a) * 7 + c / √2 * L) / (D * D))
def cosθ : Surd := ((c / √2 - a) * 7 + c / √2 * L) / (D * D)
def sinθ : Surd := (c / √2 * 7 - (c / √2 - a) * L) / (D * D)
def area0 : Val := 4 * (Val.ofSurd (4 * a * sinθ + (a * cosθ + 4) * L + 3 * c * (sinθ - cosθ) / √2) + 7 * θ + 9 * π / 4)
def length0 : Val := Val.ofSurd (8 * L) + 56 * θ - 6 * π

def volume (_ : Unit) : Val :=
  let t := tand 2
  12 * area0 - Val.ofSurd (t * 144 / 2) * length0 + π * (t * t * 1728 / 3)

def area (_ : Unit) : Val :=
  let t := tand 2
  area0 + (area0 - Val.ofSurd (t * 12) * length0 + π * (t * t * 144)) + Val.ofSurd (12 / cosd 2) * length0 - π * (t * 144 / cosd 2)

end BrepBench.parts.star_handle
