# Extremal gaps in cyclotomic polynomials (arXiv:2611.22795)

A Lean 4 / Mathlib formalization of **all numbered results** of

> Qi-Yang Zheng, *The totient bound and extremal gaps in cyclotomic polynomials*,
> [arXiv:2611.22795](https://arxiv.org/abs/2611.22795) (v1, 17 November 2026).

A *gap* of an integer polynomial `F` is a pair `(a, b)` of consecutive exponents in its support;
`g(F)` is the maximum gap length and `N(F)` the number of maximal gaps. For a prime `p ∤ m`,
write `d = φ(m)` and `D = d(p-1) = deg Φ_{mp}`.

This repository is laid out for submission to the [Palomar](https://palomar-registry.org/)
registry ([submission form](https://submit.palomar-registry.org/)); nothing has been submitted
yet.

## Repository map

- [`Challenge.lean`](Challenge.lean): the statement surface (definitions and the 26 advertised
  theorems, with `sorry`, ~340 lines, English docstrings). Imports only Mathlib.
- [`Solution.lean`](Solution.lean): the same theorems, each proved by the corresponding library
  theorem.
- [`CyclotomicExtremalGaps/Basic.lean`](CyclotomicExtremalGaps/Basic.lean): the proof
  development (~2650 lines; the module header is in English, inline docstrings and comments are
  in Chinese, the working language of the project).
- [`comparator.json`](comparator.json): the declarations checked by `lake comparator`.
- [`formalization.yaml`](formalization.yaml): provenance, authorship, AI use, scope, divergences
  and review.
- `scripts/`: local checks copied from the
  [Palomar template](https://github.com/PalomarRegistry/PalomarTemplate) (Apache-2.0).

## What is formalized

Definitions (namespace `CyclotomicGap`): `IsGap f a b`, `maxGap f` (`g`), `numMaxGaps f` (`N`),
`maxGaps m p` (gaps of `Φ_{mp}` of length `φ(m)`), `rad`, `oddRad` (product of the odd primes
dividing `m`), and for §5 `cyc`, `blockU` (`U = (1 - x^m)/Φ_m`), `blk` (blocks
`G_i = U(x)P_i(x^p)` modulo `x^m - 1`), `psum` (partial sums `P_i`).

Advertised theorems (namespace `CyclotomicExtremalGaps`):

| Paper | Lean | Content |
| --- | --- | --- |
| Prop 2.1 | `gap_le_totient` | every gap of `Φ_{mp}` has length `≤ φ(m)` |
| Lemma 2.2 | `psum_prod_ne` | `P_i(η)P_i(η⁻¹) ∉ ℤ` for squarefree `m`, `1 ≤ i ≤ φ(m) - 2` |
| Thm 1.1 (i) | `theorem_1_1_i` | `m > 1` odd squarefree, `p < m`: `g(Φ_{mp}) < φ(m)` |
| Thm 1.1 (ii) | `theorem_1_1_ii`, `isGap_totient_iff`, `coeff_endpoints`, `ncard_maxGaps` | `p > m`: `g = φ(m)`, maximal gaps `(jm - d, jm)`, `(D - jm, D - jm + d)`, `1 ≤ j ≤ ⌊p/m⌋`, endpoint coefficients `(-1, 1)`, `(1, -1)`, `N = 2⌊p/m⌋` |
| Conj. 1.1 (Ambrosino–Hong–Lee) | `ambrosino_hong_lee` | `m` odd squarefree: `g(Φ_{mp}) = φ(m) ↔ p > m` |
| Conj. 1.2 (Zhang) | `zhang` | `p > m > 1`: `g = φ(m)`, `N = 2⌊p/m⌋` |
| Cor 1.2 | `cor_1_2`, `cor_1_2_iff`, `cor_1_2_coeff`, `cor_1_2_ncard` | `m > 1` odd, `s = rad m`: `g ≤ φ(m)`, `= φ(m)` iff `p > s`, positions, coefficients, `N = 2⌊p/s⌋` |
| Thm 4.1 | `theorem_4_1`, `theorem_4_1_iff`, `theorem_4_1_coeff`, `theorem_4_1_ncard`, `theorem_4_1_r_one` | `m` even, `r = oddRad m`, `h = m/(2r)`, `L = m/2`: `g(Φ_{mp}) = h·g(Φ_{rp}) ≤ φ(m)`, `= φ(m)` iff `p > r`; positions `(jL - d, jL)`, `(D - jL, D - jL + d)`, coefficients `±1`, count `2⌊p/r⌋`; all gaps when `r = 1` |
| (5.1) | `coeff_eq_blk` | `[x^t]Φ_{mp} = G_{⌊w/p⌋}[t]` for `t ≤ w ≤ t + d - 1` |
| Prop 5.1 | `prop_5_1` | `m` odd squarefree: zero runs of length `d - 1` only in `G_0`, `G_{d-1}`, at the stated residues; none of length `d` |
| Prop 5.2 | `prop_5_2` | `m > 2` even: zero runs of length `d - 1` exactly in `G_i`, `i < h` or `i ≥ d - h`, two per period |
| Ex 3.1, Ex 4.2, example after Thm 1.1 | `example_3_1`, `example_4_2_m30`, `example_4_2_m60`, `example_4_2_m30_p13`, `example_after_theorem_1_1` | the paper's numerical examples |

Not formalized: two unnumbered remarks (end of §4 on even squarefree `m`; one sentence on
`m = 2` at the end of §5). Known divergences from the paper (all minor) are listed in
`formalization.yaml` under `fidelity.divergences`; the main one is that Lemma 2.2 is stated as
"`P_i(η)P_i(η⁻¹)` is not an integer" instead of "`|P_i(η)|²` is not rational".

## Proof outline

The proofs follow the paper. `Φ_m(x)Φ_{mp}(x) = Φ_m(x^p)`; for a gap `(a, b)`, truncating at
`x^b` gives `Φ_m A − P_i(x^p) = c x^b` with `i = ⌊(b-1)/p⌋`, so `P_i(ζ^p) = −c ζ^b` at a primitive
`m`-th root `ζ`; a gap longer than `φ(m)` would force a nonzero polynomial of degree `< φ(m)` to
vanish at `ζ^p`. Lemma 2.2 (via palindromicity of `Φ_m` and `[x]Φ_m = ±1` for squarefree `m`)
leaves only `i = 0` or `i = φ(m) − 1`, which give the two families. Existence uses
`Φ_{mp} ≡ U·∑ x^{hm} (mod x^p)`. Corollary 1.2 reduces to `rad m` via `Φ_{mp}(x) = Φ_{sp}(x^h)`;
Theorem 4.1 uses `Φ_{2k}(x) = Φ_k(−x)` for odd `k > 1`. Section 5 rests on a window lemma: a block
with `≥ φ(m) − 1` cyclically consecutive zeros yields `Φ_m ∣ x^s A − c`. For the examples, `Φ_195`
is computed explicitly (checked with `ring` from `Φ_15(x^13) = Φ_195(x)Φ_15(x)`) and the gap facts
are checked with `decide +kernel` (no `native_decide`). A longer outline is in the header of
`CyclotomicExtremalGaps/Basic.lean`.

## Checks

```text
lake exe cache get
lake build
ruby scripts/validate-formalization.rb
./scripts/verify-comparator.sh
```

All four pass at the current commit (Lean `v4.37.0-rc1`, Mathlib `v4.37.0-rc1`).
`lake comparator` accepts `Solution` against `Challenge` with the Lean kernel, nanoda and
con-ron, using only `propext`, `Classical.choice`, `Quot.sound`. No `sorry` outside
`Challenge.lean`, no `native_decide`, no custom axioms.

## Authorship, AI use and review

- Maintainer: WSGMReallyAi.
- The definitions, statements, Lean proofs, this README and the metadata were written by an AI
  agent (Claude Code, model Claude Opus 5.5). The maintainer chose the paper and ran the agent;
  they did not write or review the Lean code line by line.
- A separate Claude instance read the definitions and statements, rebuilt the project and ran
  `#print axioms` (2026-12-01, in a separate session, as reported by the maintainer; no record of
  it is kept here). That check predates the addition of Examples 3.1 and 4.2. No human
  mathematical review has been done.
- The maintainer informed the paper's author by email (December 2026), and the author replied
  positively. This is not a claim that the author has reviewed or endorsed the Lean code.
- The development was first carried out in
  [WSGMReallyAi/lean-small-problems](https://github.com/WSGMReallyAi/lean-small-problems)
  (`LeanSmallProblems/CyclotomicGap.lean`, with numerical sanity checks in
  `scripts/cyclotomic_gap/`; archived on Zenodo, DOI
  [10.5281/zenodo.24717597](https://doi.org/10.5281/zenodo.24717597)); this repository is a
  standalone copy laid out for Palomar.
- We know of no earlier formalization of these results; no systematic search was done.

## Licence

Apache-2.0 (see [`LICENSE`](LICENSE)). The paper itself is not included and retains its own
licence.
