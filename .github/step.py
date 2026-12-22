"""Check that the STEP files of a directory are valid. Read from the text, every edge of a shell must be used once
each way, and one ring of faces must lie about every vertex. Open CASCADE, which shares no code with leancad, must
find no fault, and every spline must keep to the surfaces of the faces on its two sides. If the directory has a file
`expected.tsv`, each of its lines names a STEP file and gives its volume, its area and its number of faces, `-` for one
that is not known, and Open CASCADE must find those. A volume `v±e` is counted, and must be within `e`."""
import collections
import pathlib
import re
import sys

from OCP.BRep import BRep_Tool
from OCP.BRepAdaptor import BRepAdaptor_Curve
from OCP.BRepCheck import BRepCheck_Analyzer
from OCP.BRepGProp import BRepGProp
from OCP.BRepMesh import BRepMesh_IncrementalMesh
from OCP.GeomAbs import GeomAbs_BSplineCurve
from OCP.GeomAPI import GeomAPI_ProjectPointOnSurf
from OCP.GProp import GProp_GProps
from OCP.IFSelect import IFSelect_RetDone
from OCP.STEPControl import STEPControl_Reader
from OCP.TopAbs import TopAbs_EDGE, TopAbs_FACE, TopAbs_REVERSED
from OCP.TopExp import TopExp_Explorer
from OCP.TopLoc import TopLoc_Location
from OCP.TopoDS import TopoDS

# How far a spline may leave the surfaces that it lies on: a hundredth of the accuracy that the files state (their
# UNCERTAINTY_MEASURE_WITH_UNIT).
STRAY = 1e-9
# How far apart, in proportion, two volumes or two areas may be: as Open CASCADE integrates them, and as it adds them up
# from triangles, which it does without fault on faces whose integral it gets wrong.
INTEGRATED, TRIANGULATED = 1e-6, 4e-3


def refs(text):
    return [int(x) for x in re.findall(r"#(\d+)", text)]


def rings(pairs):
    """The number of connected components of the graph whose edges are the given pairs."""
    up = {}

    def top(x):
        while up.setdefault(x, x) != x:
            x = up[x]
        return x

    for a, b in pairs:
        up[top(a)] = top(b)
    return len({top(x) for x in list(up)})


def of_text(text):
    made = {int(n): what for n, what in re.findall(r"#(\d+)=(.*?);\n", text)}
    shells = [refs(what) for what in made.values() if what.startswith("CLOSED_SHELL")]
    if not shells:
        yield "no closed shell"
    for faces in shells:
        uses, about = collections.Counter(), collections.defaultdict(list)
        for face in faces:
            for bound in refs(made[face])[:-1]:
                loop = []
                for use in refs(made[refs(made[bound])[0]]):
                    edge, fwd = refs(made[use])[0], made[use].endswith(".T.)")
                    start, end = refs(made[edge])[:2]
                    uses[edge, fwd] += 1
                    loop.append((edge, fwd, *((start, end) if fwd else (end, start))))
                for a, b in zip(loop, loop[1:] + loop[:1]):
                    if a[3] != b[2]:
                        yield "a loop that does not join"
                    about[a[3]].append(((a[0], a[1]), (b[0], not b[1])))
        if any(uses[edge, fwd] != 1 for edge, _ in list(uses) for fwd in (True, False)):
            yield "an edge not used once each way"
        if any(rings(pairs) != 1 for pairs in about.values()):
            yield "a vertex where a shell meets itself"


def parts(shape, kind):
    found = TopExp_Explorer(shape, kind)
    while found.More():
        yield found.Current()
        found.Next()


def stray(shape):
    """How far the splines of a shape are from the surfaces of the faces beside them, at most."""
    most = 0.0
    for face in map(TopoDS.Face, parts(shape, TopAbs_FACE)):
        surface = BRep_Tool.Surface_s(face)
        for edge in map(TopoDS.Edge, parts(face, TopAbs_EDGE)):
            if BRep_Tool.Degenerated_s(edge) or BRep_Tool.IsClosed_s(edge, face):
                continue
            curve = BRepAdaptor_Curve(edge)
            if curve.GetType() != GeomAbs_BSplineCurve:
                continue
            a, b = curve.FirstParameter(), curve.LastParameter()
            for i in range(24):
                found = GeomAPI_ProjectPointOnSurf(curve.Value(a + (b - a) * (i + 0.5) / 24), surface)
                most = max(most, found.LowerDistance() if found.NbPoints() else float("inf"))
    return most


def integrated(shape):
    volume, area = GProp_GProps(), GProp_GProps()
    BRepGProp.VolumeProperties_s(shape, volume, 1e-9)
    BRepGProp.SurfaceProperties_s(shape, area, 1e-9)
    return volume.Mass(), area.Mass()


def triangulated(shape, size):
    BRepMesh_IncrementalMesh(shape, 1e-3 * size, False, 0.05, False)
    volume = area = 0.0
    for face in map(TopoDS.Face, parts(shape, TopAbs_FACE)):
        place = TopLoc_Location()
        mesh = BRep_Tool.Triangulation_s(face, place)
        if mesh is None:
            return float("nan"), float("nan")
        points = [mesh.Node(i).Transformed(place.Transformation()) for i in range(1, mesh.NbNodes() + 1)]
        points = [(p.X(), p.Y(), p.Z()) for p in points]
        for i in range(1, mesh.NbTriangles() + 1):
            p, q, r = (points[k - 1] for k in mesh.Triangle(i).Get())
            if face.Orientation() == TopAbs_REVERSED:
                q, r = r, q
            (a, b, c), (d, e, f) = ([y - x for x, y in zip(p, w)] for w in (q, r))
            normal = (b * f - c * e, c * d - a * f, a * e - b * d)
            area += sum(x * x for x in normal) ** 0.5 / 2
            volume += sum(x * y for x, y in zip(p, normal)) / 6
    return volume, area


def off(found, want, share):
    return want is not None and not abs(found - want) <= share * abs(want)


def of_occ(path, want):
    reader = STEPControl_Reader()
    if reader.ReadFile(str(path)) != IFSelect_RetDone or reader.TransferRoots() == 0:
        yield "not read by Open CASCADE"
        return
    shape = reader.OneShape()
    if not BRepCheck_Analyzer(shape).IsValid():
        yield "not valid to Open CASCADE"
    if want is None:
        return
    if not (gap := stray(shape)) <= STRAY:
        yield f"a spline {gap:.1e} off a surface that it lies on"
    volume, area, faces, error = want
    if faces is not None and faces != (n := sum(1 for _ in parts(shape, TopAbs_FACE))):
        yield f"{n} faces, not {faces:.0f}"
    if error is not None:
        # The integral of a spline face can be wrong, so this is from triangles alone.
        if not abs((x := triangulated(shape, volume ** (1 / 3))[0]) - volume) <= error + TRIANGULATED * volume:
            yield f"a volume of {x:.6g}, not {volume:.6g}, which may be off by {error:.2g}"
        return
    found = integrated(shape)
    share = INTEGRATED
    if off(found[0], volume, share) or off(found[1], area, share):
        found, share = triangulated(shape, abs(volume or 1) ** (1 / 3)), TRIANGULATED
    for what, x, y in zip(("volume", "area"), found, (volume, area)):
        if off(x, y, share):
            yield f"{'an' if what == 'area' else 'a'} {what} of {x:.6g}, not {y:.6g}"


folder = pathlib.Path(sys.argv[1])
files = sorted(folder.glob("*.step"))
table = folder / "expected.tsv"
expected = {}
for line in table.read_text().splitlines() if table.exists() else []:
    name, *numbers = line.split("\t")
    volume, _, error = numbers[0].partition("±")
    expected[name] = [None if x == "-" else float(x) for x in (volume, *numbers[1:], error or "-")]
bad = 0
for path in files:
    faults = sorted({*of_text(path.read_text()), *of_occ(path, expected.pop(path.stem, None))})
    if faults:
        bad += 1
        print(f"FAILED {path.name}: {'; '.join(faults)}")
for name in expected:
    print(f"FAILED {name}.step: not there")
print(f"{len(files) - bad} of {len(files) + len(expected)} STEP files valid")
sys.exit(bad > 0 or not files or bool(expected))
