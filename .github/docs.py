"""`python3 docs.py SITE` renders leancad's `docs/index.md` to `SITE/docs/index.html`.

The Markdown is rendered by GitHub's own API, as the README is on github.com, and KaTeX typesets the mathematics
in the browser. The API needs the token in `GITHUB_TOKEN`."""
import json
import os
import sys
import urllib.request
from pathlib import Path

KATEX = "https://cdn.jsdelivr.net/npm/katex@0.16.22/dist"
PAGE = """<!DOCTYPE html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>leancad</title>
<link rel="stylesheet" href="https://cdn.jsdelivr.net/npm/github-markdown-css@5.8.1/github-markdown-light.min.css">
<link rel="stylesheet" href="{katex}/katex.min.css">
<script defer src="{katex}/katex.min.js"></script>
<script defer src="{katex}/contrib/auto-render.min.js"
  onload="renderMathInElement(document.body, {{delimiters: [{{left: '$$', right: '$$', display: true}},
                                                           {{left: '$', right: '$', display: false}}]}})"></script>
<style>.markdown-body {{ max-width: 980px; margin: 0 auto; padding: 32px 16px; }}</style>
</head>
<body class="markdown-body">
{body}
</body>
</html>
"""


def main():
    leancad = Path(__file__).resolve().parent.parent
    request = urllib.request.Request(
        "https://api.github.com/markdown",
        data=json.dumps({"text": (leancad / "docs/index.md").read_text(encoding="utf-8"), "mode": "gfm",
                         "context": "netrondev/leancad"}).encode(),
        headers={"Authorization": f"Bearer {os.environ['GITHUB_TOKEN']}", "Accept": "application/vnd.github+json"})
    with urllib.request.urlopen(request, timeout=60) as f:
        body = f.read().decode()
    # GitHub prefixes heading ids with `user-content-` and fixes the links to them with JavaScript of its own.
    body = body.replace('id="user-content-', 'id="')
    out = Path(sys.argv[1]) / "docs"
    out.mkdir(parents=True, exist_ok=True)
    (out / "index.html").write_text(PAGE.format(katex=KATEX, body=body), encoding="utf-8")


main()
