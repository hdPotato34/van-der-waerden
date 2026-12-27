# Upper and lower bounds for van der Waerden numbers

**Dominic H** · 17 December 2026 · [Version 1.0.0](https://github.com/hdPotato34/van-der-waerden/tree/v1.0.0)

[Combined preprint](pdf/van-der-waerden-bounds.pdf) · [Theorems in Lean](lean/VanDerWaerden.lean) · [Proof guide](VERIFICATION.md) · [Audit transcript](verification/joint.txt)

For $r$ available colours, let $W(r,k)$ be the minimum length of an interval on which every colouring has a monochromatic arithmetic progression of length $k$ and positive step. All logarithms without a subscript are natural.

For $k\ge 3$ and $r\ge 2$,

$$
\log\log W(r,k)\le k^{128}\log^2(2r).
$$

> **New upper bound.** The 27 December 2026 preprint [Paired addition defects and van der Waerden numbers](https://github.com/hdPotato34/van-der-waerden-paired-defects) ([PDF](https://github.com/hdPotato34/van-der-waerden-paired-defects/blob/main/paired-defects.pdf)) improves this estimate to $\log\log W(r,k)\ll k^3\log(2k)\log r$. Lean verification of the new bound is pending.

For every $c<\sqrt{8/(27\log 2)}$, for all sufficiently large $k$ and every $r\ge 2$,

$$
c(\log k)^{3/2}<\log\log W(r,k).
$$

Thus even $W(2,k)$ eventually exceeds $\exp(k^A)$ for each fixed real $A$. The paper gives a stronger lower estimate when the number of colours varies. It also proves a density theorem, common approximation results, discrepancy bounds on prime cycles and the existence of one signing of the integers with uniform bounds over a growing range of steps.

## Read the papers

The combined manuscript is the primary edition. The two standalone versions share the mathematical sections and proofs with it.

For the exact sources cited in the manuscripts, use the Git tag `v1.0.0`. The [checksum manifest](SHA256SUMS) covers the proof sources, papers, PDFs, configuration and replay logs in this version.

| Edition | PDF | TeX entry point |
| --- | --- | --- |
| Upper and lower bounds for van der Waerden numbers | [Combined](pdf/van-der-waerden-bounds.pdf) | [papers/main.tex](papers/main.tex) |
| A double exponential bound for arithmetic progressions in dense sets | [Upper](pdf/van-der-waerden-upper.pdf) | [papers/upper/main.tex](papers/upper/main.tex) |
| Iterated convolution and lower bounds for van der Waerden numbers | [Lower](pdf/van-der-waerden-lower.pdf) | [papers/lower/main.tex](papers/lower/main.tex) |

Run `pdflatex main.tex` three times in the chosen entry point's directory, or use `tectonic main.tex`. No bibliography processor or shell escape is required. To produce the three self-contained source archives in `dist/`, run the following from this project directory.

```sh
python scripts/export.py
```

Each archive contains a single `main.tex`. The exporter checks the labels, citations and bibliography for the selected edition.

## Verify the proofs

Use Git, [elan](https://github.com/leanprover/elan), and Python 3.10 or newer. The scripts use the Python standard library. The toolchain and package manifest pin Lean 4.36.0 and Mathlib. From the project root, fetch the Mathlib cache and check the combined development.

```sh
lake exe cache get
python scripts/verify.py --fresh-imports
```

The second command compiles all 383 proof modules into a new temporary directory with warnings treated as errors. It replays the local declarations, checks the dependencies of all safe declarations and runs Lean's `leanchecker-paranoid --fresh` on the complete import graph. Allow time and disk space for Mathlib. The [guide](VERIFICATION.md) gives the exact versions, additional commands, trust assumptions and scope of each statement.

For an incremental build suitable for an editor, use `lake build`. To audit the objects from that build, use `python scripts/verify.py --audit-only .lake/build/lib/lean`. For a separate source check of one argument, pass `--paper upper` or `--paper lower` to the verification script.

## Contributions

OpenAI Codex contributed to the mathematical arguments, writing, Lean formalization and verification. The manuscripts identify the earlier work used in the proofs, including the separate Codex results in Cinna Davis's collection. The formal checks concern the mathematical statements described in the guide. They do not establish priority or replace independent peer review.
