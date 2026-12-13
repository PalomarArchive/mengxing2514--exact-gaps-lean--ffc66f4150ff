# Prescribing gaps between sums of two squares

Wenxuan Chen · [ORCID 0009-0007-1108-7147](https://orcid.org/0009-0007-1108-7147) · [Paper on Hexagon](https://hexagonmath.org/2612.01536) · [Verification runs](https://github.com/mengxing2514/exact-gaps-lean/actions/workflows/verify.yml)

This repository contains a Lean 4 proof of the quantitative lower bound in Corollary 2 of the paper, a count of long gaps and a result for intervals at arbitrary locations. These statements concern the lower bound in [Erdős problem 222](https://www.erdosproblems.com/222).

## The verified statements

Write $b_1 < b_2 < \cdots$ for the distinct positive integers of the form $x^2+y^2$ with $x,y\in\mathbb Z$. Let $G(X)$ be the greatest difference between consecutive terms with both endpoints in $(X/2,X)$. Write $\log_j$ for the $j$th iterated natural logarithm and put

$$
F(X)=\frac{\log X\,\log_3 X}{\sqrt{\log_4 X}}.
$$

For all sufficiently large real $X$,

$$
G(X)>\frac{F(X)}{300\,000}.
$$

For each fixed $0<\varepsilon\leq 1$ and all sufficiently large $X$ (depending on $\varepsilon$), at least $X^{1-\varepsilon}$ **distinct pairs** of consecutive terms in $(X/2,X)$ have difference greater than $\varepsilon F(X)/300\,000$. The length threshold depends on $\varepsilon$. Different pairs can have the same difference.

There is also a uniform result for arbitrarily translated intervals. For every sufficiently large integer $Y$ and every nonnegative integer $y$, there exist integers $n,d$ with $y\leq n-d<n<y+Y$ and $d>F(Y)/299\,600$ such that the open interval $(n-d,n)$ contains no sum of two squares. This assertion leaves both boundary points unrestricted.

## Reading the proof

Start with [Erdos222.lean](Erdos222.lean). Names below are in the `ExactGaps` namespace.

| Declaration | Mathematical content |
| --- | --- |
| `erdos222_full_rate` | Explicit integer representations of both endpoints, the strict bounds on their location and the exclusion of every intervening value. The statement unfolds the iterated logarithms. |
| `maximum_full_rate` | The lower bound for $G(X)$. |
| `many_full_rate` | The count of distinct pairs above the stated threshold. |
| `uniform_windows` | Empty intervals at arbitrary locations. |
| `linear_cover_numeric` | A covering estimate with a parameter growing at the rate of the third iterated logarithm. |

[FixedCover.lean](FixedCover.lean) proves Proposition 4 and the qualitative limit $G(X)/\log X\to\infty$. [GapWitnesses.lean](GapWitnesses.lean) handles real cutoffs and integer representations. The quantitative proof uses [frequency recovery](Erdos222/Recovery.lean), [cancellation](Erdos222/Centers.lean), [distribution](Erdos222/Distribution.lean) and the [window and counting estimates](Erdos222/Windows.lean).

**Scope.** The formal argument proves the maximum gap bound independently of the paper's endpoint sieve. Theorem 1 prescribes every exact gap in a range and includes primitivity conditions. Those assertions and the full generality of Theorem 3 have paper proofs. The optimal order of the maximum gap is open.

The [original companion files](https://github.com/mengxing2514/exact-gaps-lean/tree/02a88cd3b0cd4c484ef0343fc79373d97f230c29) document the portion checked for [version 1](https://hexagonmath.org/2612.01536v1). In particular, `superlog_of_fixedCover` takes a hypothesis which `fixedCover` now proves. The conditional calculation `fork_final` is separate from the proof of `erdos222_full_rate`.

## Reproduce the verification

This release uses **Lean 4.36.0** and [Mathlib v4.36.0](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842). The files `lean-toolchain`, `lakefile.toml` and `lake-manifest.json` pin the compiler and dependencies. The [Lean 4.31.0 release](https://github.com/mengxing2514/exact-gaps-lean/releases/tag/quantitative-gaps-2026-12-14) preserves the earlier proof of the same bounds.

Install [Elan](https://leanprover-community.github.io/install/) and Git. From the root of a clean checkout, run

```sh
lake exe cache get
lake --wfail build ExactGaps
lake env lean -j1 -DwarningAsError=true CheckFixedCover.lean
lake env lean -j1 -DwarningAsError=true AuditFull.lean
```

The [GitHub Actions workflow](.github/workflows/verify.yml) limits the cache download to the Mathlib modules imported by the proofs and their dependencies. It builds all 28 project modules, then compares both axiom reports with the reference outputs.

| Audit | Coverage | Reference output |
| --- | --- | --- |
| [CheckFixedCover.lean](CheckFixedCover.lean) | 26 declarations for Proposition 4 and the qualitative bound | [Covering audit](CheckFixedCover.run.txt) |
| [AuditFull.lean](AuditFull.lean) | 21 declarations including the quantitative bound, translated intervals and pair count | [Quantitative audit](Lean-audit.txt) |

The two reports share `fixedCover` and `superlog`, giving **45 distinct declarations**. The reported axioms are `propext`, `Classical.choice` and `Quot.sound`. Both audits also check explicit theorem statements because hypotheses in a statement do not appear in an axiom list.

OpenAI Codex assisted in developing the mathematical arguments, writing and checking the Lean proofs, and preparing this documentation.
