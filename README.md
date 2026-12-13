# Prescribing gaps between sums of two squares

Wenxuan Chen · [ORCID 0009-0007-1108-7147](https://orcid.org/0009-0007-1108-7147)

This repository contains 90 public theorems in [ExactGaps.lean](ExactGaps.lean) for the manuscript of 13 December 2026. Section and equation numbers refer to its 13-page English version.

## Scope

**This is a partial formalization.** The manuscript gives written proofs of the covering theorem (Theorem 3) and the uniform estimate for prescribed gaps (Theorem 1). The Lean file isolates several steps and makes the remaining hypotheses explicit.

### Two conditional results

- [`superlog_of_fixedCover`](ExactGaps.lean#L2104), which derives $G(X)/\log X \to \infty$ for natural cutoffs assuming [`FixedCover`](ExactGaps.lean#L2022).
- [`fork_final`](ExactGaps.lean#L1536), which derives the final iteration estimate assuming [`ForkRecurrence`](ExactGaps.lean#L1461) and the stated initial bounds.

| Paper | Lean declarations in `ExactGaps` | Scope of the check |
|---|---|---|
| § 3.1, Lemma 6 | `two_frequency_recovery`, `early_slot_recovery` | Two short arcs recover the active primes and both indices, including a zero in either coordinate. The slot theorem uses at most 16b slots and the explicit separation inequality. |
| §§ 3.1 and 4.1, (7), (14) | `uniform_fourier_majorant`, `maximal_second_moment` | One absolute majorant works for every translation given the character expansion and geometric sum bounds. Taking the maximum costs no factor for the number of residue classes. The full averaged Fourier bound in Lemma 6 is a paper input. |
| § 4.1, (13) | `diff_slot_moment`, `diff_block_moment`, `differencing_block` | Complete second moment of a block, residue classes, ordered pairs, conjugation, signed shifts, interval overlap, and normalization. |
| § 4.1, sampling | `conditional_sampling`, `collisionMass_le`, `fork_joint_average`, `fork_pool_sizes` | Exact conditioning on the coincidence set, the law of uniform ordered distinct pairs obtained by splitting a pool, and the integer size bounds. |
| § 4.1, collision cost | `fork_collision_mean`, `weighted_residue_bound`, `fork_collision_cost` | The complete correlation mean and the bound by (4 J⁴)ᵈ times a common residue bound. |
| § 4.2, (11)–(16) | `fork_recurrence_bound`, `forkTail_exact`, `fork_floor_gain`, `fork_final` | Iteration from the initial bounds and recurrence, including the geometric tail and floors. `ForkRecurrence` is an explicit hypothesis. The argument assembling (12) from the averaged estimates remains on paper. |
| § 5, (17) | `ryser`, `assignments_ones`, `sparse_assignments` | Inclusion and exclusion, the factorial normalization, and at most one weighted assignment for fixed primes. |
| § 2.1 | `remaining_card`, `covered_small`, `interior_to_gap`, `superlog_of_fixedCover` | For natural cutoffs, Proposition 4 (`FixedCover`) implies divergence of the dyadic maximum divided by the logarithm. The proof includes the Chebyshev bound, small prime powers and both adjacent endpoints. |

The file does not verify the asymptotic choices of all parameters, the complete distribution statement (4), the endpoint sieves in §§ 6–7, or the final uniform count of exact gaps.

## Build the proofs

Install [Elan](https://leanprover-community.github.io/install/) and Git. From the repository root run

```sh
lake exe cache get
lake --wfail build ExactGaps
```

The project pins Lean 4.31.0 and [Mathlib v4.31.0](https://github.com/leanprover-community/mathlib4/tree/fabf563a7c95a166b8d7b6efca11c8b4dc9d911f). The committed Lake manifest pins the transitive dependencies.

## Inspect the hypotheses

After building, run `lake env lean Inspect.lean` to print the two assumptions, the conditional theorem statements and the axioms of selected results. The audit of the 90 public theorems found only `propext`, `Classical.choice` and `Quot.sound`. Hypotheses such as `FixedCover` occur in theorem statements and therefore do not appear in an axiom report.

OpenAI Codex assisted in preparing these formal proofs.
