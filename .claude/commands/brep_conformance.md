we will run this current branch against brep conformance.

ensure https://github.com/rvdende/brep-conformance main is up to date with upstream (https://github.com/springcraft-ai/brep-conformance).

ensure https://github.com/netrondev/brep-conformance-leancad main is up to date.

clone them to ~/work/brep-conformance and ~/work/brep-conformance-leancad.

the adapter builds the leancad checked out beside it (`../leancad` in its lakefile.toml), and calls leancad's
`LeanKernel/Api.lean`, which is on leancad's branch wip/conformance until it is merged. point the adapter to this branch:
a leancad checkout of this branch beside a copy of the adapter, with Api.lean brought onto it if the branch lacks it.

ensure the adapter is up to date with the suite's protocol version (doc/api.md) and offers every function leancad has one
call for, so that it attempts all the cases it can. the adapter passes each request to one leancad call and adds nothing:
never a function built from several calls, never a way round a kernel bug (brep-conformance's CLAUDE.md).

build: `cargo build --release -p brep-conformance` in brep-conformance, `lake build` in the adapter, and
`python3 nist/fetch.py` for NIST's STEP files if they are not in nist/ yet.

run, then make the report and show me the local url to view it:

    target/release/brep-conformance --adapter <adapter>/.lake/build/bin/leancad-adapter --nist nist \
      --out leancad.json --html leancad.html

show the score per family and per contract clause beside the last run's, and each refusal, crash and timeout grouped by
what went wrong. say for each group whether it is the kernel, the adapter or the suite.

commit the adapter's changes to its main, and the suite fork's changes to our fork's main.
