"""Check that the STEP files of a directory are valid. Read from the text, every edge of a shell must be used once
each way, and one ring of faces must lie about every vertex. Open CASCADE, which shares no code with leancad, must
find no fault."""
import collections
import pathlib
import re
import sys

from OCP.BRepCheck import BRepCheck_Analyzer
from OCP.IFSelect import IFSelect_RetDone
from OCP.STEPControl import STEPControl_Reader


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


def of_occ(path):
    reader = STEPControl_Reader()
    if reader.ReadFile(str(path)) != IFSelect_RetDone or reader.TransferRoots() == 0:
        yield "not read by Open CASCADE"
    elif not BRepCheck_Analyzer(reader.OneShape()).IsValid():
        yield "not valid to Open CASCADE"


files = sorted(pathlib.Path(sys.argv[1]).glob("*.step"))
bad = 0
for path in files:
    faults = sorted({*of_text(path.read_text()), *of_occ(path)})
    if faults:
        bad += 1
        print(f"FAILED {path.name}: {'; '.join(faults)}")
print(f"{len(files) - bad} of {len(files)} STEP files valid")
sys.exit(bad > 0 or not files)
