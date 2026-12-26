# Manuscripts

* [English preprint](paper-en.pdf) · [Typst source](en/paper.typ) · 23 December 2026. The reference text for the formal proofs.
* [日本語解説](paper-ja.pdf) · [Typst source](ja/guide.typ) · 26 December 2026. A six-page companion covering the results and a worked example from POKER Q’z.

To typeset from the repository root with Typst 0.15.x, run

```sh
typst compile --root paper paper/en/paper.typ english.pdf
typst compile --root paper paper/ja/guide.typ japanese.pdf
```

The Japanese text uses Hiragino Sans and Hiragino Mincho ProN. Adapt the font names to your installed Japanese fonts if needed. Typesetting uses the included figures and numerical entries. It does not rerun experiments. Fonts, dates and Typst versions may affect the resulting bytes. The published PDFs are identified by their SHA-256 checksums.
