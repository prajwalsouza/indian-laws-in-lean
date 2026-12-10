# Public Evidence Explorer

The explorer uses the merged Sonnet reader design. Its data comes only from this public repository's `sources.json` and the Lean files named there. It does not import the private explorer bundle, corpus, review notes, or progress totals.

Rebuild and check the self-contained page:

```sh
python3 scripts/build_explorer.py
python3 scripts/build_explorer.py --check
bash scripts/check.sh
```

Open `docs/index.html` in a browser. Source links and optional Google Fonts need internet access. This reader does not run Lean in the browser.

Font Awesome Free 6.5.2 icons are used under [CC BY 4.0](https://fontawesome.com/license/free).
