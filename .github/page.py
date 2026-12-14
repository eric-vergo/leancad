"""page.py, in brep-bench's folder: its site (site/) of leancad's new results, beside every other
kernel's as brepbench.org has them now.

The bench's own harness/site.py makes the pages. Of the other kernels only the board is taken, its
board.json; what each made of a case is on brepbench.org, and linked to there."""
import importlib.util
import json
import urllib.request
from pathlib import Path

THEIRS = "https://brepbench.org"
OURS = "leancad"
# the lists of a kernel's results that are indices into a table of the board's
TABLES = {"why": "reasons", "workaround": "workarounds", "elegance": "elegance",
          "stepWhy": "stepReasons"}


def joined(ours, theirs):
    """The board `ours`, with the other kernels of `theirs`: their results put in the order of our
    cases (a case they do not have is missing), their indices made ones into our tables."""
    if ours["outcomes"] != theirs["outcomes"] or ours["stepVerdicts"] != theirs["stepVerdicts"]:
        raise ValueError("brepbench.org's board is of another form than this harness's")
    at = {case[0]: i for i, case in enumerate(theirs["cases"])}
    places = [at.get(case[0]) for case in ours["cases"]]
    index = {table: {text: i for i, text in enumerate(ours[table])} for table in TABLES.values()}

    def moved(field, values):
        if field == "across":
            return {case: v for case, v in values.items() if case in at}
        if isinstance(values, str):
            absent = ours["outcomes"]["missing"] if field == "codes" else "-"
            return "".join(absent if i is None else values[i] for i in places)
        if field not in TABLES:
            return [None if i is None else values[i] for i in places]
        texts, ix = theirs[TABLES[field]], index[TABLES[field]]
        return [-1 if i is None or values[i] < 0 else ix.setdefault(texts[values[i]], len(ix))
                for i in places]

    others = [k for k in theirs["kernels"] if k["name"] != OURS]
    results = {k["name"]: {field: moved(field, v) for field, v in theirs["results"][k["name"]].items()}
               for k in others if k["name"] in theirs["results"]}
    return {**ours, "kernels": ours["kernels"] + others, "results": {**ours["results"], **results},
            **{table: list(ix) for table, ix in index.items()}}


def put(path, old, new):
    """Every `old` in the file made `new`; it must be there."""
    text = path.read_text(encoding="utf-8")
    if old not in text:
        raise ValueError(f"{path}: no {old!r}")
    path.write_text(text.replace(old, new), encoding="utf-8")


def main():
    spec = importlib.util.spec_from_file_location("bench_site", "harness/site.py")
    bench = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(bench)
    # where the cases that were run are
    bench.REPO = "https://github.com/rvdende/brep-bench"
    made = bench.board

    def board(*args):
        ours = made(*args)
        try:
            with urllib.request.urlopen(f"{THEIRS}/board.json", timeout=60) as f:
                return joined(ours, json.load(f))
        except (OSError, ValueError, KeyError) as e:
            print(f"::warning title=brepbench.org::not read, so leancad is shown alone: {e!r}")
            return ours

    bench.board = board
    bench.main()
    site = Path("site")
    put(site / "board.js", "kernel) => `cases/${id}.html${",
        f"kernel) => `${{kernel && kernel !== '{OURS}' ? '{THEIRS}/' : ''}}cases/${{id}}.html${{")
    for page in (site / "cases").rglob("*.html"):
        case = page.relative_to(site).as_posix()
        put(page, "<h2 id=results>Results</h2>", "<h2 id=results>Results</h2><p class=muted>"
            f"leancad's. <a href='{THEIRS}/{case}'>Every other kernel's</a> are on brepbench.org.</p>")


if __name__ == "__main__":
    main()
