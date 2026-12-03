module

public import Mathlib

/-!
# Extremal gaps in cyclotomic polynomials (arXiv:2611.22795)

Write `Φ_n` for the `n`-th cyclotomic polynomial. A *gap* of an integer polynomial `F` is a pair
of consecutive exponents `(a, b)` in its support; its length is `b - a`. Let `g(F)` be the maximum
gap length and `N(F)` the number of gaps of maximal length.

This file is the statement surface checked by Comparator for a formalization of all numbered
results of

> Qi-Yang Zheng, *The totient bound and extremal gaps in cyclotomic polynomials*,
> arXiv:2611.22795 (v1, 17 November 2026).

Throughout, `p` is a prime with `p ∤ m`, `d = φ(m)` and `D = d(p-1) = deg Φ_{mp}`.

* Proposition 2.1: every gap of `Φ_{mp}` has length `≤ φ(m)`.
* Theorem 1.1 (`m > 1` odd, squarefree): `g(Φ_{mp}) < φ(m)` if `p < m`; if `p > m` then
  `g(Φ_{mp}) = φ(m)`, the maximal gaps are exactly `(jm - d, jm)` and `(D - jm, D - jm + d)` for
  `1 ≤ j ≤ ⌊p/m⌋`, with endpoint coefficients `(-1, 1)` and `(1, -1)`, and `N(Φ_{mp}) = 2⌊p/m⌋`.
  Corollaries: the conjecture of Ambrosino–Hong–Lee and the conjecture of Zhang.
* Corollary 1.2 (`m > 1` odd, `s = rad m`): `g(Φ_{mp}) ≤ φ(m)`, with equality iff `p > s`;
  positions, endpoint coefficients and number `2⌊p/s⌋` of the maximal gaps.
* Theorem 4.1 (`m` even, `r` = product of the odd primes dividing `m`, `h = m/(2r)`,
  `L = m/2`): `g(Φ_{mp}) = h·g(Φ_{rp}) ≤ φ(m)` with equality iff `p > r`; positions, endpoint
  coefficients and count of maximal gaps for `r > 1`; full description of all gaps for `r = 1`.
* Section 5: equation (5.1) and Propositions 5.1, 5.2 on runs of zeros in the periodic blocks
  `G_i = U(x) P_i(x^p)` of `ℤ[x]/(x^m - 1)`, `U = (1 - x^m)/Φ_m`.
* Lemma 2.2, Example 3.1, Example 4.2 and the unnumbered example after Theorem 1.1.

The definitions (`IsGap`, `maxGap`, `numMaxGaps`, …) were written for this project following the
paper's definitions; the paper has no accompanying Lean code. Not formalized: two unnumbered
remarks (the end of §4 on even squarefree `m`, and a sentence on `m = 2` at the end of §5).
Conventions: `maxGap F = 0` when `F` has no gap (`sSup ∅ = 0` in `ℕ`); natural-number
subtraction is truncated, but in every statement below the subtracted quantity is at most the
other one under the stated hypotheses.
-/

@[expose] public section

open Polynomial Finset

namespace CyclotomicGap

noncomputable section

/-- `(a, b)` is a *gap* of the integer polynomial `f`: `a < b` are consecutive exponents of the
support of `f` (both coefficients nonzero, all coefficients strictly between them zero).
Its length is `b - a`. -/
def IsGap (f : ℤ[X]) (a b : ℕ) : Prop :=
  a < b ∧ f.coeff a ≠ 0 ∧ f.coeff b ≠ 0 ∧ ∀ k, a < k → k < b → f.coeff k = 0

/-- The partial sum `P_i(T) = ∑_{j ≤ i} u_j T^j` of `f = ∑ u_j T^j`. -/
def psum (f : ℤ[X]) (i : ℕ) : ℤ[X] :=
  ∑ j ∈ range (i + 1), monomial j (f.coeff j)

/-- The set of gaps of `Φ_{mp}` of length exactly `φ(m)`. -/
def maxGaps (m p : ℕ) : Set (ℕ × ℕ) :=
  {x | IsGap (cyclotomic (m * p) ℤ) x.1 x.2 ∧ x.2 - x.1 = m.totient}

/-- The maximum gap `g(F)`: the supremum of all gap lengths of `F` (`0` if `F` has no gap;
the set of lengths is always finite). -/
def maxGap (f : ℤ[X]) : ℕ :=
  sSup {n | ∃ a b, IsGap f a b ∧ b - a = n}

/-- `N(F)`: the number of gaps of `F` of maximal length `g(F)`. -/
def numMaxGaps (f : ℤ[X]) : ℕ :=
  {x : ℕ × ℕ | IsGap f x.1 x.2 ∧ x.2 - x.1 = maxGap f}.ncard

/-- The radical `rad(m) = ∏_{q ∣ m, q prime} q`. -/
def rad (m : ℕ) : ℕ := ∏ q ∈ m.primeFactors, q

/-- The product of the distinct odd prime factors of `m` (the `r` of §4 of the paper). -/
def oddRad (m : ℕ) : ℕ := ∏ q ∈ m.primeFactors.erase 2, q

/-- The paper's `G[t]` for `G ∈ ℤ[x]/(x^m - 1)`: the coefficient of the reduced representative of
`f` modulo `x^m - 1` (degree `< m`) at the residue class `t mod m`. -/
def cyc (m : ℕ) (f : ℤ[X]) (t : ℕ) : ℤ := (f %ₘ (X ^ m - 1)).coeff (t % m)

/-- The paper's `U = (1 - x^m)/Φ_m` (exact division). -/
def blockU (m : ℕ) : ℤ[X] := (1 - X ^ m) /ₘ cyclotomic m ℤ

/-- The paper's block `G_i = U(x) P_i(x^p)` in `ℤ[x]/(x^m - 1)`, read at residue class `t`:
`blk m p i t = G_i[t]`, where `P_i` is the `i`-th partial sum of `Φ_m`. -/
def blk (m p i : ℕ) (t : ℕ) : ℤ :=
  cyc m (blockU m * expand ℤ p (psum (cyclotomic m ℤ) i)) t

end

end CyclotomicGap

open CyclotomicGap

namespace CyclotomicExtremalGaps

/-! ## Section 2: the totient bound and Lemma 2.2 -/

/-- **Proposition 2.1.** If `p` is a prime with `p ∤ m` (`m ≥ 1`), every gap of `Φ_{mp}` has
length at most `φ(m)`. -/
theorem gap_le_totient {m p : ℕ} (hp : p.Prime) (hpm : ¬ p ∣ m) (hm : 0 < m) {a b : ℕ}
    (h : IsGap (cyclotomic (m * p) ℤ) a b) : b - a ≤ m.totient := by
  sorry

/-- **Lemma 2.2.** For squarefree `m ≥ 2`, a primitive `m`-th root of unity `η` and
`1 ≤ i ≤ φ(m) - 2`, the number `P_i(η) P_i(η⁻¹)` (that is, `|P_i(η)|²`) is not an integer;
here `P_i` is the `i`-th partial sum of `Φ_m`. -/
theorem psum_prod_ne {m : ℕ} (hm : 1 < m) (hsq : Squarefree m) {η : ℂ} (hη : IsPrimitiveRoot η m)
    {i : ℕ} (hi1 : 1 ≤ i) (hi2 : i + 2 ≤ m.totient) (C : ℤ) :
    aeval η (psum (cyclotomic m ℤ) i) * aeval η⁻¹ (psum (cyclotomic m ℤ) i) ≠ C := by
  sorry

/-! ## Theorem 1.1 (odd squarefree `m > 1`) and the two conjectures -/

/-- **Theorem 1.1 (i).** `m > 1` odd and squarefree, `p ∤ m` prime, `p < m`:
`g(Φ_{mp}) < φ(m)`. -/
theorem theorem_1_1_i {m p : ℕ} (hp : p.Prime) (hpm : ¬ p ∣ m) (hm : 1 < m) (hodd : Odd m)
    (hsq : Squarefree m) (hlt : p < m) : maxGap (cyclotomic (m * p) ℤ) < m.totient := by
  sorry

/-- **Theorem 1.1 (ii).** `m > 1` odd and squarefree, `p ∤ m` prime, `p > m`:
`g(Φ_{mp}) = φ(m)` and `N(Φ_{mp}) = 2⌊p/m⌋`. -/
theorem theorem_1_1_ii {m p : ℕ} (hp : p.Prime) (hpm : ¬ p ∣ m) (hm : 1 < m) (hodd : Odd m)
    (hsq : Squarefree m) (hgt : m < p) :
    maxGap (cyclotomic (m * p) ℤ) = m.totient ∧
      numMaxGaps (cyclotomic (m * p) ℤ) = 2 * (p / m) := by
  sorry

/-- **Theorem 1.1, positions of the maximal gaps.** With `d = φ(m)` and `D = d(p-1) = deg Φ_{mp}`,
the gaps of length `d` are exactly `(jm - d, jm)` and `(D - jm, D - jm + d)`, `1 ≤ j ≤ ⌊p/m⌋`. -/
theorem isGap_totient_iff {m p : ℕ} (hp : p.Prime) (hpm : ¬ p ∣ m) (hm : 1 < m) (hodd : Odd m)
    (hsq : Squarefree m) (a b : ℕ) :
    (IsGap (cyclotomic (m * p) ℤ) a b ∧ b - a = m.totient) ↔
      ∃ j, 1 ≤ j ∧ j ≤ p / m ∧
        ((a = j * m - m.totient ∧ b = j * m) ∨
          (a = m.totient * (p - 1) - j * m ∧ b = m.totient * (p - 1) - j * m + m.totient)) := by
  sorry

/-- **Theorem 1.1, endpoint coefficients.** For `1 ≤ j ≤ ⌊p/m⌋` the coefficients of `Φ_{mp}` at
`jm - d, jm, D - jm, D - jm + d` are `-1, 1, 1, -1`. -/
theorem coeff_endpoints {m p : ℕ} (hp : p.Prime) (hpm : ¬ p ∣ m) (hm : 1 < m) (hodd : Odd m)
    {j : ℕ} (hj : 1 ≤ j) (hjp : j ≤ p / m) :
    (cyclotomic (m * p) ℤ).coeff (j * m - m.totient) = -1 ∧
      (cyclotomic (m * p) ℤ).coeff (j * m) = 1 ∧
      (cyclotomic (m * p) ℤ).coeff (m.totient * (p - 1) - j * m) = 1 ∧
      (cyclotomic (m * p) ℤ).coeff (m.totient * (p - 1) - j * m + m.totient) = -1 := by
  sorry

/-- **Theorem 1.1, count.** There are exactly `2⌊p/m⌋` gaps of length `φ(m)`. -/
theorem ncard_maxGaps {m p : ℕ} (hp : p.Prime) (hpm : ¬ p ∣ m) (hm : 1 < m) (hodd : Odd m)
    (hsq : Squarefree m) : (maxGaps m p).ncard = 2 * (p / m) := by
  sorry

/-- **Conjecture of Ambrosino–Hong–Lee** (Conjecture 1.1 of the paper). For `m ≥ 1` odd and
squarefree and a prime `p ∤ m`: `g(Φ_{mp}) = φ(m)` iff `p > m`. (Slightly more general than the
original conjecture, which takes `mp` a product of distinct odd primes with `p` the largest.) -/
theorem ambrosino_hong_lee {m p : ℕ} (hp : p.Prime) (hpm : ¬ p ∣ m) (hm : 0 < m) (hodd : Odd m)
    (hsq : Squarefree m) : maxGap (cyclotomic (m * p) ℤ) = m.totient ↔ m < p := by
  sorry

/-- **Conjecture of Zhang** (Conjecture 1.2 of the paper). For `m > 1` odd and squarefree and a
prime `p ∤ m` with `p > m`: `g(Φ_{mp}) = φ(m)` and `N(Φ_{mp}) = 2⌊p/m⌋`. -/
theorem zhang {m p : ℕ} (hp : p.Prime) (hpm : ¬ p ∣ m) (hm : 1 < m) (hodd : Odd m)
    (hsq : Squarefree m) (hgt : m < p) :
    maxGap (cyclotomic (m * p) ℤ) = m.totient ∧ numMaxGaps (cyclotomic (m * p) ℤ) = 2 * (p / m) := by
  sorry

/-! ## Corollary 1.2 (odd `m`, not necessarily squarefree; `s = rad m`) -/

/-- **Corollary 1.2.** `m > 1` odd, `p ∤ m` prime: `g(Φ_{mp}) ≤ φ(m)`, with equality iff
`p > rad m`, and then `N(Φ_{mp}) = 2⌊p/rad m⌋`. -/
theorem cor_1_2 {m p : ℕ} (hp : p.Prime) (hpm : ¬ p ∣ m) (hm : 1 < m) (hodd : Odd m) :
    maxGap (cyclotomic (m * p) ℤ) ≤ m.totient ∧
      (maxGap (cyclotomic (m * p) ℤ) = m.totient ↔ rad m < p) ∧
      (rad m < p → numMaxGaps (cyclotomic (m * p) ℤ) = 2 * (p / rad m)) := by
  sorry

/-- **Corollary 1.2, positions.** The gaps of length `d = φ(m)` are exactly `(jm - d, jm)` and
`(D - jm, D - jm + d)` for `1 ≤ j ≤ ⌊p/rad m⌋`. -/
theorem cor_1_2_iff {m p : ℕ} (hp : p.Prime) (hpm : ¬ p ∣ m) (hm : 1 < m) (hodd : Odd m)
    (a b : ℕ) :
    (IsGap (cyclotomic (m * p) ℤ) a b ∧ b - a = m.totient) ↔
      ∃ j, 1 ≤ j ∧ j ≤ p / rad m ∧
        ((a = j * m - m.totient ∧ b = j * m) ∨
          (a = m.totient * (p - 1) - j * m ∧ b = m.totient * (p - 1) - j * m + m.totient)) := by
  sorry

/-- **Corollary 1.2, endpoint coefficients:** `-1, 1` and `1, -1`. -/
theorem cor_1_2_coeff {m p : ℕ} (hp : p.Prime) (hpm : ¬ p ∣ m) (hm : 1 < m) (hodd : Odd m)
    {j : ℕ} (hj : 1 ≤ j) (hjp : j ≤ p / rad m) :
    (cyclotomic (m * p) ℤ).coeff (j * m - m.totient) = -1 ∧
      (cyclotomic (m * p) ℤ).coeff (j * m) = 1 ∧
      (cyclotomic (m * p) ℤ).coeff (m.totient * (p - 1) - j * m) = 1 ∧
      (cyclotomic (m * p) ℤ).coeff (m.totient * (p - 1) - j * m + m.totient) = -1 := by
  sorry

/-- **Corollary 1.2, count:** there are exactly `2⌊p/rad m⌋` gaps of length `φ(m)`. -/
theorem cor_1_2_ncard {m p : ℕ} (hp : p.Prime) (hpm : ¬ p ∣ m) (hm : 1 < m) (hodd : Odd m) :
    (maxGaps m p).ncard = 2 * (p / rad m) := by
  sorry

/-! ## Theorem 4.1 (even `m`; `r = oddRad m`, `h = m/(2r)`, `L = m/2`) -/

/-- **Theorem 4.1.** `m` even, `p ∤ m` prime: `g(Φ_{mp}) = h · g(Φ_{rp}) ≤ φ(m)` and
`g(Φ_{mp}) = φ(m)` iff `p > r`. -/
theorem theorem_4_1 {m p : ℕ} (hp : p.Prime) (hpm : ¬ p ∣ m) (hm : 0 < m) (heven : Even m) :
    maxGap (cyclotomic (m * p) ℤ) = m / (2 * oddRad m) * maxGap (cyclotomic (oddRad m * p) ℤ) ∧
      maxGap (cyclotomic (m * p) ℤ) ≤ m.totient ∧
      (maxGap (cyclotomic (m * p) ℤ) = m.totient ↔ oddRad m < p) := by
  sorry

/-- **Theorem 4.1, positions (`r > 1`).** The gaps of length `d = φ(m)` are exactly `(jL - d, jL)`
and `(D - jL, D - jL + d)`, `1 ≤ j ≤ ⌊p/r⌋`. -/
theorem theorem_4_1_iff {m p : ℕ} (hp : p.Prime) (hpm : ¬ p ∣ m) (hm : 0 < m) (heven : Even m)
    (hr : 1 < oddRad m) (a b : ℕ) :
    (IsGap (cyclotomic (m * p) ℤ) a b ∧ b - a = m.totient) ↔
      ∃ j, 1 ≤ j ∧ j ≤ p / oddRad m ∧
        ((a = j * (m / 2) - m.totient ∧ b = j * (m / 2)) ∨
          (a = m.totient * (p - 1) - j * (m / 2) ∧
            b = m.totient * (p - 1) - j * (m / 2) + m.totient)) := by
  sorry

/-- **Theorem 4.1, endpoint coefficients (`r > 1`):** `((-1)^{j+1}, (-1)^j)` for the first family
and `((-1)^j, (-1)^{j+1})` for the second. -/
theorem theorem_4_1_coeff {m p : ℕ} (hp : p.Prime) (hpm : ¬ p ∣ m) (hm : 0 < m) (heven : Even m)
    (hr : 1 < oddRad m) {j : ℕ} (hj : 1 ≤ j) (hjp : j ≤ p / oddRad m) :
    (cyclotomic (m * p) ℤ).coeff (j * (m / 2) - m.totient) = (-1) ^ (j + 1) ∧
      (cyclotomic (m * p) ℤ).coeff (j * (m / 2)) = (-1) ^ j ∧
      (cyclotomic (m * p) ℤ).coeff (m.totient * (p - 1) - j * (m / 2)) = (-1) ^ j ∧
      (cyclotomic (m * p) ℤ).coeff (m.totient * (p - 1) - j * (m / 2) + m.totient) =
        (-1) ^ (j + 1) := by
  sorry

/-- **Theorem 4.1, count (`r > 1`):** `2⌊p/r⌋` gaps of length `φ(m)`; for `p > r` this is
`N(Φ_{mp})`. -/
theorem theorem_4_1_ncard {m p : ℕ} (hp : p.Prime) (hpm : ¬ p ∣ m) (hm : 0 < m) (heven : Even m)
    (hr : 1 < oddRad m) :
    (maxGaps m p).ncard = 2 * (p / oddRad m) ∧
      (oddRad m < p → numMaxGaps (cyclotomic (m * p) ℤ) = 2 * (p / oddRad m)) := by
  sorry

/-- **Theorem 4.1, `r = 1` (`m` a power of `2`).** `φ(m) = m/2`; the gaps of `Φ_{mp}` are exactly
`(k·m/2, (k+1)·m/2)` for `0 ≤ k ≤ p - 2`; the coefficient at `k·m/2` is `(-1)^k` for `k < p`;
there are `p - 1` gaps. -/
theorem theorem_4_1_r_one {m p : ℕ} (hp : p.Prime) (hpm : ¬ p ∣ m) (hm : 0 < m) (heven : Even m)
    (hr : oddRad m = 1) :
    m.totient = m / 2 ∧
      (∀ a b, IsGap (cyclotomic (m * p) ℤ) a b ↔
        ∃ k, k + 2 ≤ p ∧ a = k * (m / 2) ∧ b = (k + 1) * (m / 2)) ∧
      (∀ k, k < p → (cyclotomic (m * p) ℤ).coeff (k * (m / 2)) = (-1) ^ k) ∧
      {x : ℕ × ℕ | IsGap (cyclotomic (m * p) ℤ) x.1 x.2}.ncard = p - 1 := by
  sorry

/-! ## Section 5: zero runs in the periodic blocks -/

/-- **Equation (5.1).** For `t ≤ w ≤ t + φ(m) - 1`: `[x^t] Φ_{mp} = G_{⌊w/p⌋}[t]`. -/
theorem coeff_eq_blk {m p : ℕ} (hp : p.Prime) (hpm : ¬ p ∣ m) (hm : 1 < m) {t w : ℕ}
    (htw : t ≤ w) (hwt : w ≤ t + (m.totient - 1)) :
    (cyclotomic (m * p) ℤ).coeff t = blk m p (w / p) t := by
  sorry

/-- **Proposition 5.1** (`m > 1` odd squarefree, `d = φ(m)`). (a) No block `G_i` (`i < d`) has
`d` cyclically consecutive zeros; (b) the blocks with `d - 1` cyclically consecutive zeros are
exactly `G_0` and `G_{d-1}`; (c) in each period, such a run in `G_0` starts exactly at residue
`m - d + 1` (ending at `-1`) and in `G_{d-1}` exactly at `m - d + 1 + dp` (ending at `dp - 1`). -/
theorem prop_5_1 {m p : ℕ} (hp : p.Prime) (hpm : ¬ p ∣ m) (hm : 1 < m) (hodd : Odd m)
    (hsq : Squarefree m) :
    (∀ i < m.totient, ∀ t, ¬ ∀ u < m.totient, blk m p i (t + u) = 0) ∧
      (∀ i < m.totient, (∃ t, ∀ u < m.totient - 1, blk m p i (t + u) = 0) ↔
        (i = 0 ∨ i = m.totient - 1)) ∧
      (∀ t, (∀ u < m.totient - 1, blk m p 0 (t + u) = 0) ↔ t ≡ m - m.totient + 1 [MOD m]) ∧
      (∀ t, (∀ u < m.totient - 1, blk m p (m.totient - 1) (t + u) = 0) ↔
        t ≡ m - m.totient + 1 + m.totient * p [MOD m]) := by
  sorry

/-- **Proposition 5.2** (`m > 2` even, `d = φ(m)`, `h = m/(2·oddRad m)`, `L = m/2`). (a) No block
has `d` cyclically consecutive zeros; (b) the blocks with `d - 1` of them are exactly `i < h` and
`i ≥ d - h`; (c), (d) the runs start at `m - d + 1`, `m - d + 1 + L` (first group) and at
`m - d + 1 + dp`, `m - d + 1 + dp + L` (second group). -/
theorem prop_5_2 {m p : ℕ} (hp : p.Prime) (hpm : ¬ p ∣ m) (hm : 2 < m) (heven : Even m) :
    (∀ i < m.totient, ∀ t, ¬ ∀ u < m.totient, blk m p i (t + u) = 0) ∧
      (∀ i < m.totient, (∃ t, ∀ u < m.totient - 1, blk m p i (t + u) = 0) ↔
        (i < m / (2 * oddRad m) ∨ m.totient - m / (2 * oddRad m) ≤ i)) ∧
      (∀ i < m / (2 * oddRad m), ∀ t, (∀ u < m.totient - 1, blk m p i (t + u) = 0) ↔
        (t ≡ m - m.totient + 1 [MOD m] ∨ t ≡ m - m.totient + 1 + m / 2 [MOD m])) ∧
      (∀ i, m.totient - m / (2 * oddRad m) ≤ i → i < m.totient → ∀ t,
        (∀ u < m.totient - 1, blk m p i (t + u) = 0) ↔
          (t ≡ m - m.totient + 1 + m.totient * p [MOD m] ∨
            t ≡ m - m.totient + 1 + m.totient * p + m / 2 [MOD m])) := by
  sorry

/-! ## Examples of the paper -/

/-- **Example 3.1.** `m = 105`, `p = 211`: `g = 48`, `N = 4`, maximal gaps
`(57,105), (162,210), (9870,9918), (9975,10023)`. -/
theorem example_3_1 :
    maxGap (cyclotomic (105 * 211) ℤ) = 48 ∧ numMaxGaps (cyclotomic (105 * 211) ℤ) = 4 ∧
      maxGaps 105 211 = {(57, 105), (162, 210), (9870, 9918), (9975, 10023)} := by
  sorry

/-- **Example 4.2, first sentence.** `m = 30`, `p = 17`: `g = 8`, maximal gaps `(7,15)`, `(113,121)`
with endpoint coefficients `(1,-1)` and `(-1,1)`. -/
theorem example_4_2_m30 :
    maxGap (cyclotomic (30 * 17) ℤ) = 8 ∧ maxGaps 30 17 = {(7, 15), (113, 121)} ∧
      (cyclotomic (30 * 17) ℤ).coeff 7 = 1 ∧ (cyclotomic (30 * 17) ℤ).coeff 15 = -1 ∧
      (cyclotomic (30 * 17) ℤ).coeff 113 = -1 ∧ (cyclotomic (30 * 17) ℤ).coeff 121 = 1 := by
  sorry

/-- **Example 4.2, second sentence.** `m = 60`, `p = 17`: `g = 16`, maximal gaps `(14,30)`,
`(226,242)`, endpoint coefficients as above. -/
theorem example_4_2_m60 :
    maxGap (cyclotomic (60 * 17) ℤ) = 16 ∧ maxGaps 60 17 = {(14, 30), (226, 242)} ∧
      (cyclotomic (60 * 17) ℤ).coeff 14 = 1 ∧ (cyclotomic (60 * 17) ℤ).coeff 30 = -1 ∧
      (cyclotomic (60 * 17) ℤ).coeff 226 = -1 ∧ (cyclotomic (60 * 17) ℤ).coeff 242 = 1 := by
  sorry

/-- **Example 4.2, third sentence.** `m = 30`, `p = 13`: `g(Φ_390) = 6 < φ(30) = 8`, with `4`
maximal gaps `(7,13), (22,28), (68,74), (83,89)`. -/
theorem example_4_2_m30_p13 :
    maxGap (cyclotomic (30 * 13) ℤ) = 6 ∧ numMaxGaps (cyclotomic (30 * 13) ℤ) = 4 ∧
      ∀ a b, (IsGap (cyclotomic (30 * 13) ℤ) a b ∧ b - a = 6 ↔
        (a, b) ∈ ({(7, 13), (22, 28), (68, 74), (83, 89)} : Finset (ℕ × ℕ))) := by
  sorry

/-- **Unnumbered example after Theorem 1.1.** `m = 15`: for `p = 13`, `g(Φ_195) = 6 < 8` with
`4` maximal gaps; for `p = 17`, the two gaps of length `8` of `Φ_255` are `-x^7 … +x^15` and
`+x^113 … -x^121`. -/
theorem example_after_theorem_1_1 :
    maxGap (cyclotomic (15 * 13) ℤ) = 6 ∧ numMaxGaps (cyclotomic (15 * 13) ℤ) = 4 ∧
      maxGaps 15 17 = {(7, 15), (113, 121)} ∧
      (cyclotomic (15 * 17) ℤ).coeff 7 = -1 ∧ (cyclotomic (15 * 17) ℤ).coeff 15 = 1 ∧
      (cyclotomic (15 * 17) ℤ).coeff 113 = 1 ∧ (cyclotomic (15 * 17) ℤ).coeff 121 = -1 := by
  sorry

end CyclotomicExtremalGaps
