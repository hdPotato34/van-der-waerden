# What Lean verifies

The main statements for the combined paper are collected in [VanDerWaerden.lean](lean/VanDerWaerden.lean). Only that file imports both mathematical developments. It uses the same interval $[N]=\{0,\ldots,N-1\}$ and palette of $r$ available colours throughout. The powers and logarithms below have their ordinary real meanings, with $\log$ the natural logarithm.

## Combined results

The following declarations are in `VanDerWaerden`. The numbering in this guide refers to the combined edition.

| Declaration | Statement and relevant quantifiers |
| --- | --- |
| `same_forcing` | For every $r,k,N$, the two forcing predicates are definitionally equal. See [UpperBudget](lean/UpperBudget.lean) and [LColours](lean/LColours.lean). |
| `least_interval` | For $r\ge2,k\ge3$, $W(r,k)$ is the least $N$ for which every map from `Fin N` to `Fin r` has $a,d$ with $d>0$ and one colour on all $k$ indices. Each index carries a proof of membership in the interval. |
| `largest_avoiding` | For $k\ge3$ and each $N$ there is an attained greatest cardinality of a progression-free subset of $[N]$. The same maximum satisfies the density estimate for all qualifying real $r$ and its inversion. |
| `bounds` | The uniform multicolour lower estimate and the upper estimate for the same $W$. For each $\epsilon>0$, one threshold $k_0$ works for every $k\ge k_0$ and every $r\ge2$. |
| `prime_sandwich` | For each such $k,r$, a single prime $k<p<W(r,k)$ satisfies the growth estimate and admits the avoiding cyclic colouring. The prime and colouring may depend on $k,r$. |
| `two_sided` | For each $c<\sqrt{8/(27\log 2)}$, eventually for all $k$ and all $r\ge2$, $c\sqrt{(\log k)^3}<\log\log W(r,k)\le k^{128}\log^2(2r)$. |
| `superexponential` | For each **real** $A$, eventually for all $k$ and all $r\ge2$, $\exp(k^A)<W(r,k)$. |

For the multicolour statement, put $L=\log_2(k\log r)$ and $s=\min(\sqrt{2L/3},\log_2 k)$. Lean divides by $\log 2$ to take the outer base-two logarithm. The strict and weak signs are

$$
(1-\epsilon)s(L-s^2/2)\ \le\ \log_2\log p\ <\ \log_2\log W(r,k).
$$

The binary estimate also has a direct formal proof using cyclic discrepancy strictly below $k$. It embeds one binary colouring into all larger palettes. The paper derives the same constant by setting $r=2$ in the multicolour bound.

## Part I · Upper bounds

The declarations in this table are in `Scales.Double`.

| Claim | Declaration | Scope |
| --- | --- | --- |
| Theorem 1.1 | [density_real](lean/DRealDensity.lean) | Every $k\ge3$, real $r\ge2$, and $N\ge\exp\exp(k^{128}\log^2(2r))$. A subset of $[N]$ with $N\le r\cdot\#S$ contains the whole progression with positive step. |
| Inversion after Theorem 1.1 | [avoiding_card](lean/DRealDensity.lean) | For $N>1$ with $\log\log N\ge k^{128}\log^2 4$, the cardinality of every avoiding set is strictly below $2N\exp(-\sqrt{\log\log N}/k^{64})$. |
| Theorem 1.1 | [least, interval, van_der_waerden, forcing_length](lean/DVerified.lean) | Existence, minimality and the upper bound for every $r\ge2$, $k\ge3$. The fallback value in the definition of $W$ is unreachable in this range. |
| Arithmetic statements | [arithmetic_progressions](lean/DStatement.lean) | A version with only finite subsets, colourings and numerical inequalities. The stronger integer reciprocal-density estimate with exponent 127 is [density](lean/DVerified.lean). |
| Theorem 1.2 | [common_approximation](lean/DPaper.lean) | Exponent 82. Arbitrary finite abelian auxiliary group and invariant letter maps. One partition works for all coordinates with mean **maximum** error at most $\epsilon$. |
| Corollary 15.1 | [uniformity_tests](lean/DPaper.lean) | Exponent 85. One partition for all complex tests, with mean absolute error at most $\epsilon$ for **each** test individually. |

[Approx.Ordinary](lean/DApprox.lean) gives a bijection from the disjoint union of all progression index sets to `Fin p`. The lower bound is on every part. The [box theorem](lean/DSpectral.lean) is the moving-table instance with a common alphabet. The proof of the arithmetic conclusions takes a shorter route through a [signed score estimate](lean/DOrderIterate.lean). The predictor uses exponential weights. The entropy estimates use a probability mass kernel and explicit absolute continuity conditions. Section 25 explains these differences. Appendix A checks numerical constants in the written argument separately.

## Part II · Lower bounds

The public statements are in [LResults.lean](lean/LResults.lean), namespace `Scales.Convolution`. A periodic function on the naturals represents a function on a prime cycle. Testing $0<d<p$ checks every nonzero residue. The Boolean value `true` encodes the sign $+1$.

| Combined / standalone | Declaration | Scope |
| --- | --- | --- |
| Theorem 16.1 / 1.1 | `colours` | A single threshold for every palette, with an avoiding prime cycle. [Num.all_colours and Num.after_cycle](lean/LColours.lean) give the same prime below every forcing length. |
| Theorem 16.2 / 1.2 | `discrepancy_primes` | For any fixed $c<c_*$ and $\epsilon>0$, for every sufficiently large $k$, there is a prime $p>k$ and a signing on it with $\log\log p\ge c(\log k)^{3/2}$ and discrepancy less than $\epsilon k$ for every start and nonzero step. |
| Theorem 16.3 / 1.3 | `integers` | **One** signing of all integers precedes all choices of $c<c_*$, $C>c_*^{-2/3}$ and positive error tolerance. The four conclusions cover growing step ranges, the inverted discrepancy bound, both signs for sufficiently large steps, and both signs eventually for each fixed positive step. |

Here $c_*=\sqrt{8/(27\log 2)}$. In the prime result the usual little-oh notation can be recovered by taking $c\uparrow c_*$ and $\epsilon\downarrow0$ along a sequence of increasing thresholds. There is no assertion that every prime works. The additional discrepancy rates in the last paragraph of Section 24 are proved in the text. The implementation of detection, lifting and rounding uses several specialized or weaker intermediate estimates, as specified in Section 25.3.

## Reproduction

| Dependency | Revision |
| --- | --- |
| Lean 4.36.0 | `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9` |
| Mathlib | `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` |
| Transitive packages | [Lake manifest](lake-manifest.json) |

The [source driver](scripts/verify.py) reads imports recursively from each specified root. The combined target also checks that every Lean proof file in `lean/` belongs to the import graph. Every source is compiled by Lean with `-j2 -DwarningAsError=true`. Both the source directory and the directory of generated objects are independent of the Mathlib source tree.

```sh
lake exe cache get
python scripts/verify.py --output .lake/verified --fresh-imports
```

`--output` keeps the new objects and requires a directory that does not yet exist. Omit this option to use an automatically cleaned temporary directory. If you already have a Mathlib checkout with built dependencies at the pinned revisions, supply its root with `--mathlib PATH`. The driver checks the Lean revision and the Mathlib HEAD when a Git checkout is present. It does not certify the integrity of a third-party binary cache.

To replay objects already built by the preceding command, run any of the following. This mode does not recompile the supplied sources. Use a fresh source build for a new checkout or after any modification.

```sh
python scripts/verify.py --paper upper --audit-only .lake/verified
python scripts/verify.py --paper lower --audit-only .lake/verified
python scripts/verify.py --audit-only .lake/verified
```

## What was checked

The source build and object audits were run separately. The transcripts below start at the audit step. All 383 modules were compiled from the distributed Lean sources with warnings treated as errors. The upper build was split across parallel workers. The joint file was then compiled against the new objects from both arguments. The objects used for the additional fresh-import check were matched to that build by SHA-256. The auditor was also tested on small separate examples. It rejected an extra axiom, a proof hole, a missing theorem and two declarations with the same name and type but different proof terms.

| Root | Modules | Named theorems | Distinct safe declarations | Generated helpers excluded |
| --- | ---: | ---: | ---: | ---: |
| [DPaper](verification/upper.txt) | 288 | 38 | 5,203 | 9 |
| [LResults](verification/lower.txt) | 94 | 36 | 1,157 | 5 |
| [VanDerWaerden](verification/joint.txt) | 383 | 81 | 6,378 | 14 |

The [auditor](audit/Check.lean) runs outside the proof library. It replays the distinct safe local declarations over the external imports using Lean's kernel. Some imported modules generate the same equation or congruence theorem on demand. A repeated name is accepted only for theorems with matching universe parameters, types and proof expressions. Each named conclusion must be a theorem absent from the external environment.

After replay, the auditor traverses the dependencies of the named conclusions and then those of every safe project declaration. It rejects new project axioms, `sorryAx`, unsafe or partial dependencies, and any axiom outside `propext`, `Classical.choice` and `Quot.sound`. The fourteen skipped declarations are generated partial `._unsafe_rec` helpers. None is a dependency of a safe proof.

The additional `--fresh-imports` option runs `leanchecker-paranoid --fresh -v VanDerWaerden` to replay imported declarations as well. This uses Lean's kernel. It is a second check using the same implementation. The checks do not verify every intermediate sentence in the manuscripts or any claim of historical priority.
