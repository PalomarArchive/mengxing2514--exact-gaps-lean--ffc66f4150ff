# Prescribing gaps between sums of two squares

Wenxuan Chen · [ORCID 0009-0007-1108-7147](https://orcid.org/0009-0007-1108-7147) · [Hexagon record](https://hexagonmath.org/2612.01536) · [Verification runs](https://github.com/mengxing2514/exact-gaps-lean/actions/workflows/verify.yml)

The lower bound in Corollary 2 of [Hexagon v1](https://hexagonmath.org/2612.01536v1)
concerns [Erdős problem 222](https://www.erdosproblems.com/222). We prove it
with an explicit constant and formalize Proposition 4 for natural cutoffs.

The [Lean 4.36 proof](https://github.com/mengxing2514/exact-gaps-lean/blob/29110cb4838488837d1bdaa09e5d530bfe597ab5/Erdos222.lean)
also counts long gaps and constructs empty intervals in translated windows.
These additional results are described in Section 8 of the author's v2 manuscript
(14 December 2026). Theorem 8 there gives the count and explicit maximum bound.
That section cites the [earlier Lean 4.31 proof](https://github.com/mengxing2514/exact-gaps-lean/tree/b9a83b1db601e47357a94399151bf073b7e45744).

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

The [original companion files](https://github.com/mengxing2514/exact-gaps-lean/tree/02a88cd3b0cd4c484ef0343fc79373d97f230c29) included `superlog_of_fixedCover` with a hypothesis which `fixedCover` now proves. The conditional calculation `fork_final` is separate from the proof of `erdos222_full_rate`.

## Statements for Palomar

[Challenge.lean](Challenge.lean) states ten results using Mathlib alone. Read
`erdos222_full_rate` first for the complete statement in integer coordinates.
The deliberate `sorry` placeholders in this file mark the statements to compare.
[Erdos222.lean](Erdos222.lean) serves as the solution module and brings in all
26 proof modules, including itself. Its import graph excludes the challenge.
[comparator.json](comparator.json) selects the following results in the
`ExactGaps` namespace.

| Result | Declarations |
| --- | --- |
| Consecutive endpoints, the dyadic maximum and the pair count | `erdos222_full_rate`, `maximum_full_rate`, `many_full_rate` |
| Divergence of the maximum divided by log X and a count above any fixed multiple of log X | `superlog_real`, `many_superlog` |
| Empty intervals in every translate and a general implication from windows to pair counts | `uniform_windows`, `Fast.count_from_windows` |
| Proposition 4 for natural cutoffs, its translated version and a growing shift budget | `fixedCover`, `Fixed.translated`, `linear_cover_numeric` |

For the window implication, assume a uniform empty interval of length greater
than $cF(Y)$ in each sufficiently long window. For every $0 < \beta < c$ and
$0 < \varepsilon \le 1$, the resulting count is at least $X^{1-\varepsilon}$
above $\beta\varepsilon F(X)$. The unconditional proof uses $c=1/299600$ and
$\beta=1/300000$.

In the covering results the shift set $S$ consists of positive integers at
most $K\log X$ with $|S|\log_2 X\le K\log X$. Given odd $M\le X^{1/8}$,
one finds $n$ in $(2X/3,3X/4)$ with $4n\equiv1\pmod M$ such that each
$n-s$ has a prime factor congruent to 3 modulo 4 of valuation exactly one.
The translated results allow any nonnegative integer shift of the search
interval. The last result takes $K=(\log_3 X)/17000$.

[formalization.yaml](formalization.yaml) records the sources, use of automation,
scope and limitations. The [Palomar workflow](.github/workflows/palomar.yml)
runs the official full mechanical preflight on pushes to `palomar/**` and
supports manual dispatch. Read the mechanical report for the exact commit
tested. Submitting to the registry and registering a result are separate
actions outside this workflow.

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

## License

Copyright 2026 Wenxuan Chen. The repository is licensed under the
[Apache License, Version 2.0](LICENSE). The cited paper and external
dependencies have their own terms.
