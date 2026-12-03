module

public import Mathlib

/-!
# Proof development for arXiv:2611.22795 (extremal gaps in cyclotomic polynomials)

This module contains the full proofs behind `Challenge.lean`. The definitions `IsGap`, `psum`,
`maxGaps`, `maxGap`, `numMaxGaps`, `rad`, `oddRad`, `cyc`, `blockU`, `blk` are textually identical
to those in `Challenge.lean`. Inline comments and docstrings in this file are in Chinese (the
working language of the project); `README.md` gives an English account of the proof.

Proof outline (following the paper, with local rewrites):

* `Φ_m(x) Φ_{mp}(x) = Φ_m(x^p)` (Mathlib's `cyclotomic_expand_eq_cyclotomic_mul`). For a gap
  `(a, b)` let `A` be the part of `Φ_{mp}` of degree `≤ a`, `i = ⌊(b-1)/p⌋` and `P_i` the `i`-th
  partial sum of `Φ_m`. Truncating at `x^b` gives `Φ_m A - P_i(x^p) = c x^b`
  (`aeval_psum_of_isGap`), so `P_i(ζ^p) = -c ζ^b` at a primitive `m`-th root `ζ`. A gap longer than
  `φ(m)` forces `c = 0`, hence `P_i(ζ^p) = 0`, impossible since `0 ≠ P_i` has degree `< φ(m)`
  and `Φ_m` is the minimal polynomial of `ζ^p` (Proposition 2.1, `gap_le_totient`).
* Lemma 2.2 (`psum_prod_ne`): instead of `|P_i(η)|² ∉ ℚ` we show `P_i(η) P_i(η⁻¹)` is not an
  integer, avoiding complex conjugation. This uses palindromicity of `Φ_m` (`reflect_cyclotomic`,
  proved here) and `[x]Φ_m = ±1` for squarefree `m` (`coeff_one_cyclotomic_of_squarefree`).
  Hence a gap of length `φ(m)` has `i = 0` or `i = φ(m) - 1`, and "an integer root of unity of
  odd order is `1`" pins down the two families (`isGap_totient_imp`).
* Existence: with `U = (1 - x^m)/Φ_m`, `Φ_{mp} ≡ U · ∑_h x^{hm} (mod x^p)`
  (`coeff_cyclotomic_mul_eq_geom`) gives the first family (`isGap_first`); palindromicity gives
  the second (`isGap_second`).
* Corollary 1.2: with `s = rad m`, `h = m/s`, `Φ_{mp}(x) = Φ_{sp}(x^h)`
  (`expand_cyclotomic_of_prime_dvd`), and gaps scale by `h` (`isGap_expand_iff`).
* Theorem 4.1: `Φ_{2k}(x) = Φ_k(-x)` for odd `k > 1` (`cyclotomic_two_mul_of_odd`), so
  `Φ_{mp}(x) = Φ_{rp}(-x^h)`; `x ↦ -x` preserves the support and multiplies coefficients by
  `(-1)^a`.
* Section 5: the window lemma `window_dvd` — a block with `ℓ ≥ φ(m) - 1` cyclically consecutive
  zeros gives, after rotation, `Φ_m ∣ x^s A - c`.
* Examples: `Φ_195` is computed explicitly (`cyclotomic_195_eq`, from
  `Φ_15(x^13) = Φ_195(x) Φ_15(x)` checked by `ring`), and gaps are checked by `decide +kernel`
  on the explicit coefficients (no `native_decide`).
-/

@[expose] public section

open Polynomial Finset

namespace CyclotomicGap

noncomputable section

/-- `(a, b)` 是整系数多项式 `f` 的一个间隙：`a < b` 是 `f` 的支撑中相邻的两个指数。 -/
def IsGap (f : ℤ[X]) (a b : ℕ) : Prop :=
  a < b ∧ f.coeff a ≠ 0 ∧ f.coeff b ≠ 0 ∧ ∀ k, a < k → k < b → f.coeff k = 0

/-- 部分和 `P_i(T) = ∑_{j ≤ i} u_j T^j`，`u_j` 是 `f` 的系数。 -/
def psum (f : ℤ[X]) (i : ℕ) : ℤ[X] :=
  ∑ j ∈ range (i + 1), monomial j (f.coeff j)

theorem coeff_psum (f : ℤ[X]) (i k : ℕ) :
    (psum f i).coeff k = if k ≤ i then f.coeff k else 0 := by
  rw [psum, finsetSum_coeff]
  simp only [coeff_monomial_apply]
  rw [Finset.sum_ite_eq']
  simp

theorem natDegree_psum_le (f : ℤ[X]) (i : ℕ) : (psum f i).natDegree ≤ i := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro k hk
  rw [coeff_psum, ite_eq_right (by exact_mod_cast not_le.mpr hk)]

/-- 本原 `n` 次单位根是 `Φ_n`（整系数）的根。 -/
theorem aeval_cyclotomic_eq_zero {n : ℕ} (hn : 0 < n) {μ : ℂ} (hμ : IsPrimitiveRoot μ n) :
    aeval μ (cyclotomic n ℤ) = 0 := by
  rw [cyclotomic_eq_minpoly hμ hn]
  exact minpoly.aeval ℤ μ

/-- 次数小于 `φ(n)` 的非零整系数多项式不以本原 `n` 次单位根为根（`Φ_n` 是极小多项式）。 -/
theorem aeval_ne_zero_of_natDegree_lt {n : ℕ} (hn : 0 < n) {η : ℂ} (hη : IsPrimitiveRoot η n)
    {f : ℤ[X]} (hf : f ≠ 0) (hdeg : f.natDegree < n.totient) : aeval η f ≠ 0 := by
  intro h
  have hdvd : minpoly ℤ η ∣ f := minpoly.isIntegrallyClosed_dvd (hη.isIntegral hn) h
  rw [← cyclotomic_eq_minpoly hη hn] at hdvd
  have := natDegree_le_of_dvd hdvd hf
  rw [natDegree_cyclotomic] at this
  omega

/-- `x ≠ 0` 时 `reflect N f` 在 `x` 处的值为 `x^N f(1/x)`。 -/
theorem aeval_reflect {x : ℂ} (hx : x ≠ 0) (N : ℕ) (f : ℤ[X]) (hf : f.natDegree ≤ N) :
    aeval x (reflect N f) = x ^ N * aeval x⁻¹ f := by
  let _ : Invertible x⁻¹ := invertibleOfNonzero (inv_ne_zero hx)
  have h := eval₂_reflect_mul_pow (algebraMap ℤ ℂ) x⁻¹ N f hf
  rw [invOf_eq_inv, inv_inv] at h
  rw [aeval_def, aeval_def, ← h, inv_pow, mul_comm, mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hx),
    mul_one]

theorem coeff_zero_cyclotomic_ne_zero {n : ℕ} (hn : 0 < n) : (cyclotomic n ℤ).coeff 0 ≠ 0 := by
  rcases Nat.lt_or_ge 1 n with h | h
  · rw [cyclotomic_coeff_zero ℤ h]; norm_num
  · obtain rfl : n = 1 := by omega
    simp

/-- 分圆多项式是回文的：`n ≥ 2` 时 `reflect φ(n) Φ_n = Φ_n`。 -/
theorem reflect_cyclotomic {n : ℕ} (hn : 1 < n) :
    reflect n.totient (cyclotomic n ℤ) = cyclotomic n ℤ := by
  have hn0 : 0 < n := by omega
  obtain ⟨ζ, hζ⟩ : ∃ ζ : ℂ, IsPrimitiveRoot ζ n := ⟨_, Complex.isPrimitiveRoot_exp n hn0.ne'⟩
  have hζ0 : ζ ≠ 0 := hζ.ne_zero hn0.ne'
  have hdeg : (cyclotomic n ℤ).natDegree = n.totient := natDegree_cyclotomic n ℤ
  have hroot : aeval ζ (reflect n.totient (cyclotomic n ℤ)) = 0 := by
    rw [aeval_reflect hζ0 _ _ hdeg.le, aeval_cyclotomic_eq_zero hn0 hζ.inv, mul_zero]
  have hdvd : cyclotomic n ℤ ∣ reflect n.totient (cyclotomic n ℤ) := by
    have := minpoly.isIntegrallyClosed_dvd (hζ.isIntegral hn0) hroot
    rwa [← cyclotomic_eq_minpoly hζ hn0] at this
  obtain ⟨q, hq⟩ := hdvd
  have htop : (reflect n.totient (cyclotomic n ℤ)).coeff n.totient = 1 := by
    rw [coeff_reflect, revAt_le le_rfl, Nat.sub_self]
    exact cyclotomic_coeff_zero ℤ hn
  have hq0 : q ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hq
    rw [hq] at htop
    simp at htop
  have hdegR : (reflect n.totient (cyclotomic n ℤ)).natDegree ≤ n.totient := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro k hk
    have hk' : n.totient < k := by exact_mod_cast hk
    rw [coeff_reflect, revAt_eq_self_of_lt hk']
    exact coeff_eq_zero_of_natDegree_lt (by omega)
  have hqdeg : q.natDegree = 0 := by
    have := (cyclotomic.monic n ℤ).natDegree_mul' hq0
    rw [← hq, hdeg] at this
    omega
  rw [eq_C_of_natDegree_eq_zero hqdeg] at hq
  have hc : q.coeff 0 = 1 := by
    have := htop
    rw [hq, coeff_mul_C, ← hdeg, (cyclotomic.monic n ℤ).coeff_natDegree, one_mul] at this
    exact this
  rw [hq, hc, C_1, mul_one]

/-- 回文性的系数形式：`u_{φ(n) - k} = u_k`。 -/
theorem coeff_cyclotomic_symm {n : ℕ} (hn : 1 < n) {k : ℕ} (hk : k ≤ n.totient) :
    (cyclotomic n ℤ).coeff (n.totient - k) = (cyclotomic n ℤ).coeff k := by
  conv_rhs => rw [← reflect_cyclotomic hn]
  rw [coeff_reflect, revAt_le hk]

/-- `Φ_{nq}(0) u_1(Φ_n) + u_1(Φ_{nq}) Φ_n(0) = 0`（比较 `Φ_n(X^q) = Φ_{nq}Φ_n` 的一次项）。 -/
theorem coeff_one_cyclotomic_mul (n : ℕ) {q : ℕ} (hq : q.Prime) (hqn : ¬ q ∣ n) :
    (cyclotomic (n * q) ℤ).coeff 0 * (cyclotomic n ℤ).coeff 1 +
      (cyclotomic (n * q) ℤ).coeff 1 * (cyclotomic n ℤ).coeff 0 = 0 := by
  have h := congrArg (fun f => f.coeff 1) (cyclotomic_expand_eq_cyclotomic_mul hq hqn ℤ)
  simp only [coeff_expand hq.pos, Nat.dvd_one, hq.ne_one, ite_false, coeff_mul,
    Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero, sum_singleton] at h
  simp only [zero_add] at h
  linarith

/-- 无平方因子的 `m ≥ 2`：`Φ_m` 的一次项系数为 `±1`（即 `-μ(m)`）。 -/
theorem coeff_one_cyclotomic_of_squarefree {m : ℕ} (hm : Squarefree m) (h2 : 2 ≤ m) :
    (cyclotomic m ℤ).coeff 1 = 1 ∨ (cyclotomic m ℤ).coeff 1 = -1 := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  obtain ⟨q, hqdef⟩ : ∃ q, q = m.minFac := ⟨_, rfl⟩
  have hq : q.Prime := hqdef ▸ Nat.minFac_prime (by omega)
  obtain ⟨n, hn⟩ : q ∣ m := hqdef ▸ Nat.minFac_dvd m
  have hn0 : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · rw [h, mul_zero] at hn; omega
    · exact h
  have hqn : ¬ q ∣ n := by
    rintro ⟨r, hr⟩
    have hu := hm q ⟨r, by rw [hn, hr, mul_assoc]⟩
    exact hq.not_isUnit hu
  have key := coeff_one_cyclotomic_mul n hq hqn
  rw [show n * q = m by rw [hn, mul_comm], cyclotomic_coeff_zero ℤ (by omega : 1 < m)] at key
  rcases Nat.lt_or_ge n 2 with hn2 | hn2
  · obtain rfl : n = 1 := by omega
    simp [cyclotomic_one, coeff_one] at key
    left; linarith
  · have hlt : n < m := by
      rw [hn]
      have := hq.two_le
      nlinarith
    have hsq : Squarefree n := by
      rw [hn] at hm
      exact hm.of_mul_right
    rw [cyclotomic_coeff_zero ℤ (by omega : 1 < n)] at key
    rcases ih n hlt hsq hn2 with h | h
    · right; linarith
    · left; linarith


/-! ## 截断恒等式与 Prop 2.1 -/

/-- `p ∤ m` 时 `deg Φ_{mp} = φ(m)(p-1)`。 -/
theorem natDegree_cyclotomic_mul {m p : ℕ} (hp : p.Prime) (hpm : ¬ p ∣ m) :
    (cyclotomic (m * p) ℤ).natDegree = m.totient * (p - 1) := by
  rw [natDegree_cyclotomic, Nat.totient_mul ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpm).symm,
    Nat.totient_prime hp]

/-- 间隙右端点不超过 `φ(m)(p-1)`，于是 `b - 1 < φ(m) p`，即 `⌊(b-1)/p⌋ < φ(m)`。 -/
theorem div_lt_totient_of_coeff_ne_zero {m p : ℕ} (hp : p.Prime) (hpm : ¬ p ∣ m) (hm : 0 < m)
    {b : ℕ} (hb : (cyclotomic (m * p) ℤ).coeff b ≠ 0) : (b - 1) / p < m.totient := by
  have hb' := le_natDegree_of_ne_zero hb
  rw [natDegree_cyclotomic_mul hp hpm] at hb'
  have hd : 0 < m.totient := Nat.totient_pos.mpr hm
  rw [Nat.div_lt_iff_lt_mul hp.pos]
  have h1 : m.totient * (p - 1) < m.totient * p :=
    Nat.mul_lt_mul_of_pos_left (by have := hp.pos; omega) hd
  omega

/-- 截断恒等式（论文 (2.3) 及其后的论证）。设 `(a, b)` 是 `Φ_{mp}` 的间隙，长度至少 `φ(m)`，
`i = ⌊(b-1)/p⌋`。则对每个本原 `m` 次单位根 `ζ` 有 `P_i(ζ^p) = -c ζ^b`，
其中间隙长度恰为 `φ(m)` 时 `c = [x^a]Φ_{mp}`，长度更大时 `c = 0`。 -/
theorem aeval_psum_of_isGap {m p : ℕ} (hp : p.Prime) (hpm : ¬ p ∣ m) (hm : 0 < m) {a b : ℕ}
    (hgap : IsGap (cyclotomic (m * p) ℤ) a b) (hd : m.totient ≤ b - a)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m) :
    aeval (ζ ^ p) (psum (cyclotomic m ℤ) ((b - 1) / p)) =
      -(((if b - a = m.totient then (cyclotomic (m * p) ℤ).coeff a else 0 : ℤ)) : ℂ) * ζ ^ b := by
  obtain ⟨hab, -, -, hmid⟩ := hgap
  have hΦdeg : (cyclotomic m ℤ).natDegree = m.totient := natDegree_cyclotomic m ℤ
  have hAdeg : (psum (cyclotomic (m * p) ℤ) a).natDegree ≤ a := natDegree_psum_le _ a
  have hexp : expand ℤ p (cyclotomic m ℤ) = cyclotomic m ℤ * cyclotomic (m * p) ℤ := by
    rw [cyclotomic_expand_eq_cyclotomic_mul hp hpm, mul_comm]
  -- `G = Φ_m · A - P_i(X^p)`，其中 `A` 是 `Φ_{mp}` 次数不超过 `a` 的部分
  obtain ⟨G, hG⟩ : ∃ G : ℤ[X], G = cyclotomic m ℤ * psum (cyclotomic (m * p) ℤ) a -
      expand ℤ p (psum (cyclotomic m ℤ) ((b - 1) / p)) := ⟨_, rfl⟩
  -- `P_i(X^p)` 在 `k ≥ b` 处的系数为零
  have hP_high : ∀ k, b ≤ k → (expand ℤ p (psum (cyclotomic m ℤ) ((b - 1) / p))).coeff k = 0 := by
    intro k hk
    rw [coeff_expand hp.pos, coeff_psum]
    split_ifs with h1 h2
    · exfalso
      obtain ⟨t, rfl⟩ := h1
      rw [Nat.mul_div_cancel_left t hp.pos] at h2
      have h3 : p * t ≤ p * ((b - 1) / p) := Nat.mul_le_mul_left p h2
      have h4 : p * ((b - 1) / p) ≤ b - 1 := Nat.mul_div_le (b - 1) p
      omega
    · rfl
    · rfl
  -- `Φ_m · A` 在 `k > a + φ(m)` 处的系数为零
  have hA_high : ∀ k, a + m.totient < k →
      (cyclotomic m ℤ * psum (cyclotomic (m * p) ℤ) a).coeff k = 0 := by
    intro k hk
    apply coeff_eq_zero_of_natDegree_lt
    have := natDegree_mul_le (p := cyclotomic m ℤ) (q := psum (cyclotomic (m * p) ℤ) a)
    omega
  -- 低次系数：`k < b` 时 `G` 的系数为零
  have hlow : ∀ k, k < b → G.coeff k = 0 := by
    intro k hk
    have h1 : X ^ b ∣ cyclotomic (m * p) ℤ - psum (cyclotomic (m * p) ℤ) a := by
      rw [X_pow_dvd_iff]
      intro t ht
      rw [coeff_sub, coeff_psum]
      split_ifs with h
      · ring
      · rw [hmid t (by omega) ht, sub_zero]
    obtain ⟨R, hR⟩ := h1
    have h2 : (cyclotomic m ℤ * psum (cyclotomic (m * p) ℤ) a).coeff k =
        (cyclotomic m ℤ * cyclotomic (m * p) ℤ).coeff k := by
      have h3 : (cyclotomic m ℤ * cyclotomic (m * p) ℤ -
          cyclotomic m ℤ * psum (cyclotomic (m * p) ℤ) a).coeff k = 0 := by
        rw [← mul_sub, hR, mul_left_comm, coeff_X_pow_mul', ite_eq_right (by omega)]
      rw [coeff_sub, sub_eq_zero] at h3
      exact h3.symm
    have h4 : (expand ℤ p (cyclotomic m ℤ)).coeff k =
        (expand ℤ p (psum (cyclotomic m ℤ) ((b - 1) / p))).coeff k := by
      rw [coeff_expand hp.pos, coeff_expand hp.pos, coeff_psum]
      split_ifs with h5 h6
      · rfl
      · exfalso; exact h6 (Nat.div_le_div_right (by omega))
      · rfl
    rw [hG, coeff_sub, h2, ← hexp, h4, sub_self]
  -- `G` 在 `b` 处的系数
  have hGb : G.coeff b = if b - a = m.totient then (cyclotomic (m * p) ℤ).coeff a else 0 := by
    rw [hG, coeff_sub, hP_high b le_rfl, sub_zero]
    split_ifs with h
    · have hb : b = m.totient + a := by omega
      rw [hb, coeff_mul_add_eq_of_natDegree_le hΦdeg.le hAdeg, ← hΦdeg,
        (cyclotomic.monic m ℤ).coeff_natDegree, one_mul, coeff_psum, ite_eq_left le_rfl]
    · exact hA_high b (by omega)
  -- 于是 `G` 是单项式
  have hGmono : G = monomial b (G.coeff b) := by
    ext k
    rw [coeff_monomial_apply]
    split_ifs with h
    · rw [h]
    · rcases Nat.lt_or_gt_of_ne h with h' | h'
      · rw [hG, coeff_sub, hA_high k (by omega), hP_high k h'.le, sub_zero]
      · exact hlow k h'
  have hval : aeval ζ G = ((G.coeff b : ℤ) : ℂ) * ζ ^ b := by
    conv_lhs => rw [hGmono]
    rw [aeval_monomial, algebraMap_int_eq, eq_intCast]
  have hval2 : aeval ζ G = -aeval (ζ ^ p) (psum (cyclotomic m ℤ) ((b - 1) / p)) := by
    rw [hG, map_sub, map_mul, aeval_cyclotomic_eq_zero hm hζ, zero_mul, zero_sub, expand_aeval]
  rw [← hGb]
  linear_combination hval2 - hval

/-- **论文 Prop 2.1**：`p` 为素数、`p ∤ m` 时，`Φ_{mp}` 的每个间隙长度都不超过 `φ(m)`。 -/
theorem gap_le_totient {m p : ℕ} (hp : p.Prime) (hpm : ¬ p ∣ m) (hm : 0 < m) {a b : ℕ}
    (h : IsGap (cyclotomic (m * p) ℤ) a b) : b - a ≤ m.totient := by
  by_contra hlt
  push Not at hlt
  obtain ⟨ζ, hζ⟩ : ∃ ζ : ℂ, IsPrimitiveRoot ζ m := ⟨_, Complex.isPrimitiveRoot_exp m hm.ne'⟩
  have hrel := aeval_psum_of_isGap hp hpm hm h hlt.le hζ
  rw [ite_eq_right hlt.ne', Int.cast_zero, neg_zero, zero_mul] at hrel
  have hη : IsPrimitiveRoot (ζ ^ p) m :=
    hζ.pow_of_coprime p ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpm)
  refine aeval_ne_zero_of_natDegree_lt hm hη ?_ ?_ hrel
  · intro h0
    have := congrArg (fun f => f.coeff 0) h0
    simp only [coeff_psum, zero_le, ite_true, coeff_zero] at this
    exact coeff_zero_cyclotomic_ne_zero hm this
  · exact (natDegree_psum_le _ _).trans_lt (div_lt_totient_of_coeff_ne_zero hp hpm hm h.2.2.1)

/-! ## Lemma 2.2：部分和在本原根处的"模平方"不是整数 -/

/-- `i + k + 1 = φ(m)` 时 `P_i + reflect_{φ(m)} P_k = Φ_m`（用到回文性）。 -/
theorem psum_add_reflect_psum {m : ℕ} (hm : 1 < m) {i k : ℕ} (hik : i + k + 1 = m.totient) :
    psum (cyclotomic m ℤ) i + reflect m.totient (psum (cyclotomic m ℤ) k) = cyclotomic m ℤ := by
  ext n
  rw [coeff_add, coeff_psum, coeff_reflect, coeff_psum]
  rcases Nat.lt_or_ge m.totient n with hn | hn
  · rw [revAt_eq_self_of_lt hn, ite_eq_right (by omega), ite_eq_right (by omega), add_zero,
      coeff_eq_zero_of_natDegree_lt (by rwa [natDegree_cyclotomic])]
  · rw [revAt_le hn]
    by_cases h : n ≤ i
    · rw [ite_eq_left h, ite_eq_right (by omega), add_zero]
    · rw [ite_eq_right h, ite_eq_left (by omega), zero_add, coeff_cyclotomic_symm hm hn]

/-- 在本原 `m` 次单位根 `x` 处：`P_i(x) = -x^{φ(m)} P_k(1/x)`（`i + k + 1 = φ(m)`）。 -/
theorem aeval_psum_eq {m : ℕ} (hm : 1 < m) {i k : ℕ} (hik : i + k + 1 = m.totient) {x : ℂ}
    (hx : IsPrimitiveRoot x m) :
    aeval x (psum (cyclotomic m ℤ) i) =
      -(x ^ m.totient * aeval x⁻¹ (psum (cyclotomic m ℤ) k)) := by
  have h0 := aeval_cyclotomic_eq_zero (by omega) hx
  rw [← psum_add_reflect_psum hm hik, map_add,
    aeval_reflect (hx.ne_zero (by omega)) _ _ ((natDegree_psum_le _ _).trans (by omega))] at h0
  linear_combination h0

/-- `P_i(η) P_i(1/η) = P_k(η) P_k(1/η)`（`i + k + 1 = φ(m)`），即论文中的 `|P_i(η)| = |P_k(η)|`。 -/
theorem psum_prod_symm {m : ℕ} (hm : 1 < m) {i k : ℕ} (hik : i + k + 1 = m.totient) {η : ℂ}
    (hη : IsPrimitiveRoot η m) :
    aeval η (psum (cyclotomic m ℤ) i) * aeval η⁻¹ (psum (cyclotomic m ℤ) i) =
      aeval η (psum (cyclotomic m ℤ) k) * aeval η⁻¹ (psum (cyclotomic m ℤ) k) := by
  have hη0 : η ≠ 0 := hη.ne_zero (by omega)
  rw [aeval_psum_eq hm hik hη, aeval_psum_eq hm hik hη.inv, inv_inv, inv_pow]
  field_simp

/-- **论文 Lemma 2.2**（把 `|P_i(η)|²` 写成 `P_i(η)P_i(1/η)`，避免复共轭）：`m ≥ 2` 无平方因子，
`η` 是本原 `m` 次单位根，`1 ≤ i ≤ φ(m) - 2`，则 `P_i(η)P_i(1/η)` 不是整数。 -/
theorem psum_prod_ne {m : ℕ} (hm : 1 < m) (hsq : Squarefree m) {η : ℂ} (hη : IsPrimitiveRoot η m)
    {i : ℕ} (hi1 : 1 ≤ i) (hi2 : i + 2 ≤ m.totient) (C : ℤ) :
    aeval η (psum (cyclotomic m ℤ) i) * aeval η⁻¹ (psum (cyclotomic m ℤ) i) ≠ C := by
  have hm0 : 0 < m := by omega
  have hη0 : η ≠ 0 := hη.ne_zero hm0.ne'
  -- 化归到 `j = min(i, φ(m) - 1 - i)`，此时 `2j < φ(m)`
  obtain ⟨j, hj1, hj2, hjeq⟩ : ∃ j, 1 ≤ j ∧ 2 * j + 1 ≤ m.totient ∧
      aeval η (psum (cyclotomic m ℤ) j) * aeval η⁻¹ (psum (cyclotomic m ℤ) j) =
        aeval η (psum (cyclotomic m ℤ) i) * aeval η⁻¹ (psum (cyclotomic m ℤ) i) := by
    rcases Nat.le_total (2 * i + 1) m.totient with h | h
    · exact ⟨i, hi1, h, rfl⟩
    · refine ⟨m.totient - 1 - i, by omega, by omega, ?_⟩
      exact (psum_prod_symm hm (by omega : i + (m.totient - 1 - i) + 1 = m.totient) hη).symm
  rw [← hjeq]
  intro hC
  obtain ⟨B, hB⟩ : ∃ B, B = psum (cyclotomic m ℤ) j := ⟨_, rfl⟩
  rw [← hB] at hC
  -- `B` 的一次项系数 `u_1 = ±1 ≠ 0`，所以 `e = deg B ≥ 1`
  have hB1 : B.coeff 1 ≠ 0 := by
    rw [hB, coeff_psum, ite_eq_left hj1]
    rcases coeff_one_cyclotomic_of_squarefree hsq hm with h | h <;> rw [h] <;> norm_num
  have hB0 : B ≠ 0 := fun h => hB1 (by rw [h, coeff_zero])
  have he1 : 1 ≤ B.natDegree := le_natDegree_of_ne_zero hB1
  have hej : B.natDegree ≤ j := hB ▸ natDegree_psum_le _ j
  -- `H(T) = T^e (B(T)B(1/T) - C)`
  obtain ⟨H, hH⟩ : ∃ H : ℤ[X], H = B * reverse B - Polynomial.C C * X ^ B.natDegree := ⟨_, rfl⟩
  have hH0 : H.coeff 0 ≠ 0 := by
    rw [hH, coeff_sub, mul_coeff_zero, coeff_zero_reverse, coeff_C_mul, coeff_X_pow,
      ite_eq_right (by omega), mul_zero, sub_zero]
    have h0 : B.coeff 0 = 1 := by
      rw [hB, coeff_psum, ite_eq_left (Nat.zero_le _), cyclotomic_coeff_zero ℤ hm]
    rw [h0, one_mul]
    exact leadingCoeff_ne_zero.mpr hB0
  have hHdeg : H.natDegree < m.totient := by
    have h1 : (B * reverse B).natDegree ≤ B.natDegree + B.natDegree :=
      natDegree_mul_le.trans (add_le_add le_rfl (reverse_natDegree_le B))
    have h2 : (Polynomial.C C * X ^ B.natDegree).natDegree ≤ B.natDegree + B.natDegree :=
      (natDegree_C_mul_X_pow_le C _).trans (by omega)
    have h3 := (natDegree_sub_le (B * reverse B) (Polynomial.C C * X ^ B.natDegree)).trans
      (max_le h1 h2)
    rw [← hH] at h3
    omega
  have hval : aeval η H = η ^ B.natDegree * (aeval η B * aeval η⁻¹ B - C) := by
    rw [hH, map_sub, map_mul, reverse, aeval_reflect hη0 _ _ le_rfl, map_mul, aeval_C,
      aeval_X_pow, algebraMap_int_eq, eq_intCast]
    ring
  have hzero : aeval η H = 0 := by rw [hval, hC, sub_self, mul_zero]
  exact aeval_ne_zero_of_natDegree_lt hm0 hη (fun h => hH0 (by rw [h, coeff_zero])) hHdeg hzero

/-! ## Theorem 1.1：长度为 `φ(m)` 的间隙只能是 (1.1) 中的两族 -/

theorem int_eq_one_of_pow_eq_one {c : ℤ} {m : ℕ} (hm : Odd m) (h : c ^ m = 1) : c = 1 := by
  have h1 : |c| ^ m = 1 := by rw [← abs_pow, h, abs_one]
  have hm0 : m ≠ 0 := by rintro rfl; simp at hm
  have h2 : |c| = 1 := (pow_eq_one_iff_of_nonneg (abs_nonneg c) hm0).mp h1
  rcases (abs_eq zero_le_one).mp h2 with h3 | h3
  · exact h3
  · rw [h3, hm.neg_one_pow] at h
    norm_num at h

/-- `m` 为奇数时，等于某个本原 `m` 次单位根的幂的整数只能是 `1`。 -/
theorem eq_one_of_intCast_eq_pow {m : ℕ} (hm : Odd m) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m) {c : ℤ}
    {t : ℕ} (h : (c : ℂ) = ζ ^ t) : c = 1 ∧ m ∣ t := by
  have hcm : c ^ m = 1 := by
    have : ((c ^ m : ℤ) : ℂ) = 1 := by
      rw [Int.cast_pow, h, ← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
    exact_mod_cast this
  have hc := int_eq_one_of_pow_eq_one hm hcm
  refine ⟨hc, hζ.dvd_of_pow_eq_one t ?_⟩
  rw [← h, hc, Int.cast_one]

theorem two_le_totient_of_odd {m : ℕ} (hm : 1 < m) (hodd : Odd m) : 2 ≤ m.totient := by
  have h3 : 2 < m := by
    rcases hodd with ⟨r, rfl⟩
    omega
  have he := Nat.totient_even h3
  have hp := Nat.totient_pos.mpr (by omega : 0 < m)
  rcases he with ⟨r, hr⟩
  omega

/-- **Theorem 1.1 的核心**：`m > 1` 为奇的无平方因子数，`p ∤ m` 为素数，`d = φ(m)`，
`D = d(p-1)`。若 `(a, b)` 是 `Φ_{mp}` 长度为 `d` 的间隙，则存在 `1 ≤ j ≤ p/m` 使得
`(a, b) = (jm - d, jm)` 且 `[x^a]Φ_{mp} = -1`，
或 `(a, b) = (D - jm, D - jm + d)` 且 `[x^a]Φ_{mp} = 1`。 -/
theorem isGap_totient_imp {m p : ℕ} (hp : p.Prime) (hpm : ¬ p ∣ m) (hm : 1 < m) (hodd : Odd m)
    (hsq : Squarefree m) {a b : ℕ} (hgap : IsGap (cyclotomic (m * p) ℤ) a b)
    (hlen : b - a = m.totient) :
    ∃ j, 1 ≤ j ∧ j * m ≤ p ∧
      ((a = j * m - m.totient ∧ b = j * m ∧ (cyclotomic (m * p) ℤ).coeff a = -1) ∨
        (a = m.totient * (p - 1) - j * m ∧ b = m.totient * (p - 1) - j * m + m.totient ∧
          (cyclotomic (m * p) ℤ).coeff a = 1)) := by
  have hm0 : 0 < m := by omega
  obtain ⟨ζ, hζ⟩ : ∃ ζ : ℂ, IsPrimitiveRoot ζ m := ⟨_, Complex.isPrimitiveRoot_exp m hm0.ne'⟩
  have hζ0 : ζ ≠ 0 := hζ.ne_zero hm0.ne'
  have hη : IsPrimitiveRoot (ζ ^ p) m :=
    hζ.pow_of_coprime p ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpm)
  obtain ⟨c, hc⟩ : ∃ c, c = (cyclotomic (m * p) ℤ).coeff a := ⟨_, rfl⟩
  obtain ⟨i, hi⟩ : ∃ i, i = (b - 1) / p := ⟨_, rfl⟩
  have hrel := aeval_psum_of_isGap hp hpm hm0 hgap hlen.ge hζ
  rw [ite_eq_left hlen, ← hc, ← hi] at hrel
  have hrel' := aeval_psum_of_isGap hp hpm hm0 hgap hlen.ge hζ.inv
  rw [ite_eq_left hlen, ← hc, ← hi] at hrel'
  -- `P_i(η) P_i(1/η) = c²`
  have hprod : aeval (ζ ^ p) (psum (cyclotomic m ℤ) i) * aeval (ζ ^ p)⁻¹ (psum (cyclotomic m ℤ) i) =
      ((c ^ 2 : ℤ) : ℂ) := by
    rw [← inv_pow, hrel, hrel', inv_pow]
    field_simp
    push_cast
    ring
  have hb_le : b ≤ m.totient * (p - 1) := by
    have := le_natDegree_of_ne_zero hgap.2.2.1
    rwa [natDegree_cyclotomic_mul hp hpm] at this
  have hi_lt : i < m.totient := hi ▸ div_lt_totient_of_coeff_ne_zero hp hpm hm0 hgap.2.2.1
  have hd2 := two_le_totient_of_odd hm hodd
  have hcases : i = 0 ∨ i + 1 = m.totient := by
    by_contra hcon
    push Not at hcon
    exact psum_prod_ne hm hsq hη (by omega) (by omega) (c ^ 2) hprod
  have hab := hgap.1
  have hpd : m.totient * (p - 1) + m.totient = p * m.totient := by
    rw [mul_comm p, ← Nat.mul_succ]
    congr 1
    have := hp.pos
    omega
  rcases hcases with h0 | h1
  · -- `i = 0`：`1 = -c ζ^b`
    have hP0 : aeval (ζ ^ p) (psum (cyclotomic m ℤ) 0) = 1 := by
      simp [psum, cyclotomic_coeff_zero ℤ hm]
    rw [h0, hP0] at hrel
    have hx : ((-c : ℤ) : ℂ) = ζ⁻¹ ^ b := by
      rw [inv_pow]
      apply eq_inv_of_mul_eq_one_left
      push_cast
      linear_combination -hrel
    obtain ⟨hc1, j, hj⟩ := eq_one_of_intCast_eq_pow hodd hζ.inv hx
    have hjm : m * j = j * m := mul_comm m j
    have hp0 := hp.pos
    have hbp : b ≤ p := by
      have : (b - 1) / p = 0 := hi ▸ h0
      rw [Nat.div_eq_zero_iff] at this
      omega
    refine ⟨j, ?_, ?_, Or.inl ⟨?_, ?_, ?_⟩⟩
    · rcases Nat.eq_zero_or_pos j with h | h
      · rw [h, mul_zero] at hj; omega
      · exact h
    · omega
    · omega
    · omega
    · rw [← hc]; omega
  · -- `i = φ(m) - 1`：`P_i(η) = -η^d`
    have hPd : aeval (ζ ^ p) (psum (cyclotomic m ℤ) i) = -((ζ ^ p) ^ m.totient) := by
      rw [aeval_psum_eq (i := i) (k := 0) hm (by omega) hη]
      simp [psum, cyclotomic_coeff_zero ℤ hm]
    rw [hPd] at hrel
    have hbpd : b ≤ p * m.totient := by omega
    have hx : (c : ℂ) = ζ ^ (p * m.totient - b) := by
      have h3 : (ζ ^ p) ^ m.totient = ζ ^ (p * m.totient - b) * ζ ^ b := by
        rw [← pow_mul, ← pow_add, Nat.sub_add_cancel hbpd]
      apply mul_right_cancel₀ (pow_ne_zero b hζ0)
      rw [← h3]
      linear_combination hrel
    obtain ⟨hc1, j, hj⟩ := eq_one_of_intCast_eq_pow hodd hζ hx
    have hjm : m * j = j * m := mul_comm m j
    have hp0 := hp.pos
    -- `(d-1)p ≤ b - 1`
    have hlow : p * (m.totient - 1) ≤ b - 1 := by
      have : m.totient - 1 ≤ (b - 1) / p := by omega
      calc p * (m.totient - 1) ≤ p * ((b - 1) / p) := Nat.mul_le_mul_left p this
        _ ≤ b - 1 := Nat.mul_div_le (b - 1) p
    have hpd' : p * (m.totient - 1) + p = p * m.totient := by
      rw [← Nat.mul_succ]
      congr 1
      omega
    refine ⟨j, ?_, ?_, Or.inr ⟨?_, ?_, ?_⟩⟩
    · rcases Nat.eq_zero_or_pos j with h | h
      · rw [h, mul_zero] at hj; omega
      · exact h
    · omega
    · omega
    · omega
    · rw [← hc]; exact hc1

/-! ## 两族间隙的存在性（论文 Theorem 1.1 (ii) 的构造部分） -/

/-- `U = (1 - X^m)/Φ_m`：次数 `m - φ(m)`，常数项 `1`，首项系数 `-1`。 -/
theorem exists_U {m : ℕ} (hm : 1 < m) :
    ∃ U : ℤ[X], cyclotomic m ℤ * U = 1 - X ^ m ∧ U.natDegree = m - m.totient ∧
      U.coeff 0 = 1 ∧ U.coeff (m - m.totient) = -1 := by
  obtain ⟨V, hV⟩ := cyclotomic.dvd_X_pow_sub_one m ℤ
  have hU : cyclotomic m ℤ * -V = 1 - X ^ m := by rw [mul_neg, ← hV]; ring
  have hdm : m.totient ≤ m := Nat.totient_le m
  have hc1 : ∀ k, (1 - X ^ m : ℤ[X]).coeff k =
      (if k = 0 then 1 else 0) - (if k = m then 1 else 0) := by
    intro k
    rw [coeff_sub, coeff_one, coeff_X_pow]
  have hU0 : -V ≠ 0 := by
    intro h
    rw [h, mul_zero] at hU
    have := congrArg (fun f => f.coeff 0) hU
    simp only [coeff_zero, hc1, ite_eq_right (by omega : (0 : ℕ) ≠ m)] at this
    norm_num at this
  have hdeg1 : (1 - X ^ m : ℤ[X]).natDegree = m := by
    rw [show (1 - X ^ m : ℤ[X]) = -(X ^ m - C 1) by rw [C_1]; ring, natDegree_neg,
      natDegree_X_pow_sub_C]
  have hdeg : (-V).natDegree = m - m.totient := by
    have := (cyclotomic.monic m ℤ).natDegree_mul' hU0
    rw [hU, hdeg1, natDegree_cyclotomic] at this
    omega
  refine ⟨-V, hU, hdeg, ?_, ?_⟩
  · have := congrArg (fun f => f.coeff 0) hU
    simp only [mul_coeff_zero, cyclotomic_coeff_zero ℤ hm, one_mul, hc1,
      ite_eq_right (by omega : (0 : ℕ) ≠ m)] at this
    rw [this]; norm_num
  · have hlc : (cyclotomic m ℤ).coeff m.totient = 1 := by
      rw [← natDegree_cyclotomic m ℤ]
      exact (cyclotomic.monic m ℤ).coeff_natDegree
    have h2 := coeff_mul_add_eq_of_natDegree_le (natDegree_cyclotomic m ℤ).le hdeg.le
    rw [show m.totient + (m - m.totient) = m by omega, hU, hc1, ite_eq_right (by omega),
      ite_eq_left rfl,
      hlc, one_mul] at h2
    rw [← h2]; norm_num

/-- `p` 为素数、`p ∤ m`、`Φ_m U = 1 - X^m`：`Φ_{mp}` 与 `U · ∑_{h<p} X^{hm}` 在次数 `< p`
的部分一致（即论文中 `F ≡ 1/Φ_m (mod x^p)`）。 -/
theorem coeff_cyclotomic_mul_eq_geom {m p : ℕ} (hp : p.Prime) (hpm : ¬ p ∣ m) (hm : 1 < m)
    {U : ℤ[X]} (hU : cyclotomic m ℤ * U = 1 - X ^ m) {k : ℕ} (hk : k < p) :
    (cyclotomic (m * p) ℤ).coeff k = (U * ∑ h ∈ range p, (X ^ m) ^ h).coeff k := by
  have hmain :
      X ^ p ∣ cyclotomic m ℤ * (cyclotomic (m * p) ℤ - U * ∑ h ∈ range p, (X ^ m) ^ h) := by
    have heq : cyclotomic m ℤ * (cyclotomic (m * p) ℤ - U * ∑ h ∈ range p, (X ^ m) ^ h) =
        (expand ℤ p (cyclotomic m ℤ) - 1) + (X ^ m) ^ p := by
      rw [mul_sub, ← mul_assoc, hU, mul_neg_geom_sum, cyclotomic_expand_eq_cyclotomic_mul hp hpm]
      ring
    rw [heq]
    apply dvd_add
    · rw [X_pow_dvd_iff]
      intro t ht
      rw [coeff_sub, coeff_expand hp.pos, coeff_one]
      rcases Nat.eq_zero_or_pos t with rfl | htpos
      · simp [cyclotomic_coeff_zero ℤ hm]
      · rw [ite_eq_right (Nat.not_dvd_of_pos_of_lt htpos ht), ite_eq_right htpos.ne', sub_zero]
    · rw [← pow_mul]
      exact pow_dvd_pow X (Nat.le_mul_of_pos_left p (by omega))
  have hX : ¬ X ∣ cyclotomic m ℤ := by
    rw [X_dvd_iff]
    exact coeff_zero_cyclotomic_ne_zero (by omega)
  have h := prime_X.pow_dvd_of_dvd_mul_left p hX hmain
  rw [X_pow_dvd_iff] at h
  have := h k hk
  rwa [coeff_sub, sub_eq_zero] at this

/-- `U · ∑_{h<N} X^{hm}` 的系数：若 `h₀ m ≤ k < (h₀+1) m`（`h₀ < N`，`deg U < m`），
则只有第 `h₀` 个平移有贡献。 -/
theorem coeff_mul_geom {U : ℤ[X]} {m N : ℕ} (hdeg : U.natDegree < m) {h₀ k : ℕ} (hh₀ : h₀ < N)
    (hk₁ : h₀ * m ≤ k) (hk₂ : k < (h₀ + 1) * m) :
    (U * ∑ h ∈ range N, (X ^ m) ^ h).coeff k = U.coeff (k - h₀ * m) := by
  rw [mul_sum, finsetSum_coeff, sum_eq_single h₀]
  · rw [← pow_mul, coeff_mul_X_pow', ite_eq_left (by rw [mul_comm]; exact hk₁), mul_comm]
  · intro h _ hne
    rw [← pow_mul, coeff_mul_X_pow']
    split_ifs with hle
    · apply coeff_eq_zero_of_natDegree_lt
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · have : m * (h + 1) ≤ h₀ * m := by rw [mul_comm]; exact Nat.mul_le_mul_right m hlt
        have : m * (h + 1) = m * h + m := by ring
        omega
      · exfalso
        have : (h₀ + 1) * m ≤ m * h := by rw [mul_comm m]; exact Nat.mul_le_mul_right m hgt
        omega
    · rfl
  · intro h; exact absurd (mem_range.mpr hh₀) h

/-- 第一族：`1 ≤ j`、`jm < p` 时 `(jm - φ(m), jm)` 是 `Φ_{mp}` 的间隙，端点系数为 `-1, 1`。 -/
theorem isGap_first {m p : ℕ} (hp : p.Prime) (hpm : ¬ p ∣ m) (hm : 1 < m) {j : ℕ} (hj : 1 ≤ j)
    (hjp : j * m < p) :
    IsGap (cyclotomic (m * p) ℤ) (j * m - m.totient) (j * m) ∧
      (cyclotomic (m * p) ℤ).coeff (j * m - m.totient) = -1 ∧
      (cyclotomic (m * p) ℤ).coeff (j * m) = 1 := by
  obtain ⟨U, hU, hUdeg, hU0, hUtop⟩ := exists_U hm
  have hdlt : m.totient < m := Nat.totient_lt m hm
  have hdpos : 0 < m.totient := Nat.totient_pos.mpr (by omega)
  have hUdeg' : U.natDegree < m := by omega
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  have hsucc : (j' + 1) * m = j' * m + m := by ring
  have hsucc2 : (j' + 1 + 1) * m = j' * m + m + m := by ring
  have hj'p : j' + 1 < p := by
    have : j' + 1 ≤ (j' + 1) * m := Nat.le_mul_of_pos_right _ (by omega)
    omega
  -- 左端点
  have hleft : (cyclotomic (m * p) ℤ).coeff ((j' + 1) * m - m.totient) = -1 := by
    rw [coeff_cyclotomic_mul_eq_geom hp hpm hm hU (by omega),
      coeff_mul_geom hUdeg' (h₀ := j') (by omega) (by omega) (by omega)]
    rw [show (j' + 1) * m - m.totient - j' * m = m - m.totient by omega, hUtop]
  -- 右端点
  have hright : (cyclotomic (m * p) ℤ).coeff ((j' + 1) * m) = 1 := by
    rw [coeff_cyclotomic_mul_eq_geom hp hpm hm hU hjp,
      coeff_mul_geom hUdeg' (h₀ := j' + 1) hj'p le_rfl (by omega), Nat.sub_self, hU0]
  refine ⟨⟨by omega, by rw [hleft]; norm_num, by rw [hright]; norm_num, ?_⟩, hleft, hright⟩
  intro k hk1 hk2
  rw [coeff_cyclotomic_mul_eq_geom hp hpm hm hU (by omega),
    coeff_mul_geom hUdeg' (h₀ := j') (by omega) (by omega) (by omega)]
  exact coeff_eq_zero_of_natDegree_lt (by omega)

/-- 间隙关于 `φ(n)` 对称（回文性）：`(a, b)` 是 `Φ_n` 的间隙，则 `(φ(n) - b, φ(n) - a)` 也是。 -/
theorem isGap_reflect {n : ℕ} (hn : 1 < n) {a b : ℕ} (h : IsGap (cyclotomic n ℤ) a b) :
    IsGap (cyclotomic n ℤ) (n.totient - b) (n.totient - a) := by
  obtain ⟨hab, ha, hb, hmid⟩ := h
  have hbD : b ≤ n.totient := by
    have := le_natDegree_of_ne_zero hb
    rwa [natDegree_cyclotomic] at this
  refine ⟨by omega, by rwa [coeff_cyclotomic_symm hn hbD], by
    rwa [coeff_cyclotomic_symm hn (by omega)], ?_⟩
  intro k hk1 hk2
  have hkD : k ≤ n.totient := by omega
  rw [← coeff_cyclotomic_symm hn hkD]
  exact hmid _ (by omega) (by omega)

theorem totient_mul_prime {m p : ℕ} (hp : p.Prime) (hpm : ¬ p ∣ m) :
    (m * p).totient = m.totient * (p - 1) := by
  rw [Nat.totient_mul ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpm).symm, Nat.totient_prime hp]

/-- 第二族：`1 ≤ j`、`jm < p` 时 `(D - jm, D - jm + φ(m))` 是 `Φ_{mp}` 的间隙，
端点系数为 `1, -1`，其中 `D = φ(m)(p-1)`。 -/
theorem isGap_second {m p : ℕ} (hp : p.Prime) (hpm : ¬ p ∣ m) (hm : 1 < m) (hodd : Odd m)
    {j : ℕ} (hj : 1 ≤ j) (hjp : j * m < p) :
    IsGap (cyclotomic (m * p) ℤ) (m.totient * (p - 1) - j * m)
        (m.totient * (p - 1) - j * m + m.totient) ∧
      (cyclotomic (m * p) ℤ).coeff (m.totient * (p - 1) - j * m) = 1 ∧
      (cyclotomic (m * p) ℤ).coeff (m.totient * (p - 1) - j * m + m.totient) = -1 := by
  obtain ⟨hgap, hleft, hright⟩ := isGap_first hp hpm hm hj hjp
  have hmp : 1 < m * p := by have := hp.two_le; nlinarith
  have hD := totient_mul_prime hp hpm
  have hd2 := two_le_totient_of_odd hm hodd
  -- `jm < p ≤ D`
  have hpD : p ≤ m.totient * (p - 1) := by
    have h1 : 2 * (p - 1) ≤ m.totient * (p - 1) := Nat.mul_le_mul_right _ hd2
    have := hp.two_le
    omega
  have hdm : m.totient ≤ j * m := by
    have := Nat.totient_le m
    have : m ≤ j * m := Nat.le_mul_of_pos_left m hj
    omega
  have hrefl := isGap_reflect hmp hgap
  rw [hD] at hrefl
  have he : m.totient * (p - 1) - (j * m - m.totient) =
      m.totient * (p - 1) - j * m + m.totient := by
    omega
  rw [he] at hrefl
  refine ⟨hrefl, ?_, ?_⟩
  · rw [← hD, coeff_cyclotomic_symm hmp (by rw [hD]; omega), hright]
  · rw [← he, ← hD, coeff_cyclotomic_symm hmp (by rw [hD]; omega), hleft]

/-! ## 主定理 -/

/-- **Theorem 1.1（分类）**：`m > 1` 为奇的无平方因子数，`p ∤ m` 为素数，`d = φ(m)`，
`D = d(p-1)`。`(a, b)` 是 `Φ_{mp}` 长度为 `d` 的间隙，当且仅当存在 `1 ≤ j ≤ p/m`，使
`(a, b) = (jm - d, jm)` 或 `(a, b) = (D - jm, D - jm + d)`。 -/
theorem isGap_totient_iff {m p : ℕ} (hp : p.Prime) (hpm : ¬ p ∣ m) (hm : 1 < m) (hodd : Odd m)
    (hsq : Squarefree m) (a b : ℕ) :
    (IsGap (cyclotomic (m * p) ℤ) a b ∧ b - a = m.totient) ↔
      ∃ j, 1 ≤ j ∧ j ≤ p / m ∧
        ((a = j * m - m.totient ∧ b = j * m) ∨
          (a = m.totient * (p - 1) - j * m ∧ b = m.totient * (p - 1) - j * m + m.totient)) := by
  have hm0 : 0 < m := by omega
  constructor
  · rintro ⟨hgap, hlen⟩
    obtain ⟨j, hj1, hjp, h⟩ := isGap_totient_imp hp hpm hm hodd hsq hgap hlen
    refine ⟨j, hj1, (Nat.le_div_iff_mul_le hm0).mpr hjp, ?_⟩
    rcases h with ⟨ha, hb, -⟩ | ⟨ha, hb, -⟩
    · exact Or.inl ⟨ha, hb⟩
    · exact Or.inr ⟨ha, hb⟩
  · rintro ⟨j, hj1, hjp, h⟩
    have hjp' : j * m < p := by
      have hle : j * m ≤ p := (Nat.le_div_iff_mul_le hm0).mp hjp
      rcases hle.lt_or_eq with hlt | heq
      · exact hlt
      · exfalso
        apply hpm
        have hmp : m ∣ p := ⟨j, by rw [← heq, mul_comm]⟩
        rcases (Nat.dvd_prime hp).mp hmp with h1 | h1
        · omega
        · rw [h1]
    have hdm : m.totient ≤ j * m := by
      have := Nat.totient_le m
      have : m ≤ j * m := Nat.le_mul_of_pos_left m hj1
      omega
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨(isGap_first hp hpm hm hj1 hjp').1, by omega⟩
    · exact ⟨(isGap_second hp hpm hm hodd hj1 hjp').1, by omega⟩

/-- 端点系数（Theorem 1.1 (ii) 的最后部分）：第一族左右端点系数为 `-1, 1`，第二族为 `1, -1`。 -/
theorem coeff_endpoints {m p : ℕ} (hp : p.Prime) (hpm : ¬ p ∣ m) (hm : 1 < m) (hodd : Odd m)
    {j : ℕ} (hj : 1 ≤ j) (hjp : j ≤ p / m) :
    (cyclotomic (m * p) ℤ).coeff (j * m - m.totient) = -1 ∧
      (cyclotomic (m * p) ℤ).coeff (j * m) = 1 ∧
      (cyclotomic (m * p) ℤ).coeff (m.totient * (p - 1) - j * m) = 1 ∧
      (cyclotomic (m * p) ℤ).coeff (m.totient * (p - 1) - j * m + m.totient) = -1 := by
  have hm0 : 0 < m := by omega
  have hjp' : j * m < p := by
    have hle : j * m ≤ p := (Nat.le_div_iff_mul_le hm0).mp hjp
    rcases hle.lt_or_eq with hlt | heq
    · exact hlt
    · exfalso
      apply hpm
      have hmp : m ∣ p := ⟨j, by rw [← heq, mul_comm]⟩
      rcases (Nat.dvd_prime hp).mp hmp with h1 | h1
      · omega
      · rw [h1]
  obtain ⟨-, h1, h2⟩ := isGap_first hp hpm hm hj hjp'
  obtain ⟨-, h3, h4⟩ := isGap_second hp hpm hm hodd hj hjp'
  exact ⟨h1, h2, h3, h4⟩

/-- 长度为 `φ(m)` 的间隙组成的集合。 -/
def maxGaps (m p : ℕ) : Set (ℕ × ℕ) :=
  {x | IsGap (cyclotomic (m * p) ℤ) x.1 x.2 ∧ x.2 - x.1 = m.totient}

/-- **Theorem 1.1（计数）**：长度为 `φ(m)` 的间隙恰有 `2⌊p/m⌋` 个。 -/
theorem ncard_maxGaps {m p : ℕ} (hp : p.Prime) (hpm : ¬ p ∣ m) (hm : 1 < m) (hodd : Odd m)
    (hsq : Squarefree m) : (maxGaps m p).ncard = 2 * (p / m) := by
  have hm0 : 0 < m := by omega
  set d := m.totient with hd
  set D := m.totient * (p - 1) with hD
  let f₁ : ℕ → ℕ × ℕ := fun j => (j * m - d, j * m)
  let f₂ : ℕ → ℕ × ℕ := fun j => (D - j * m, D - j * m + d)
  set S := Finset.Icc 1 (p / m) with hS
  have hset : maxGaps m p = ↑(S.image f₁ ∪ S.image f₂) := by
    ext ⟨a, b⟩
    simp only [maxGaps, Set.mem_ofPred_eq, coe_union, coe_image, Set.mem_union, Set.mem_image,
      mem_coe, hS, Finset.mem_Icc, f₁, f₂, Prod.mk.injEq]
    rw [isGap_totient_iff hp hpm hm hodd hsq]
    constructor
    · rintro ⟨j, hj1, hj2, ⟨ha, hb⟩ | ⟨ha, hb⟩⟩
      · exact Or.inl ⟨j, ⟨hj1, hj2⟩, ha.symm, hb.symm⟩
      · exact Or.inr ⟨j, ⟨hj1, hj2⟩, ha.symm, hb.symm⟩
    · rintro (⟨j, ⟨hj1, hj2⟩, ha, hb⟩ | ⟨j, ⟨hj1, hj2⟩, ha, hb⟩)
      · exact ⟨j, hj1, hj2, Or.inl ⟨ha.symm, hb.symm⟩⟩
      · exact ⟨j, hj1, hj2, Or.inr ⟨ha.symm, hb.symm⟩⟩
  -- 对 `j ∈ S`：`jm ≤ p ≤ D`
  have hd2 := two_le_totient_of_odd hm hodd
  have hjD : ∀ j ∈ S, j * m ≤ D := by
    intro j hj
    rw [hS, Finset.mem_Icc] at hj
    have h1 : j * m ≤ p := (Nat.le_div_iff_mul_le hm0).mp hj.2
    have h2 : 2 * (p - 1) ≤ m.totient * (p - 1) := Nat.mul_le_mul_right _ hd2
    have := hp.two_le
    omega
  have hinj₁ : Set.InjOn f₁ S := by
    intro j₁ _ j₂ _ h
    simp only [f₁, Prod.mk.injEq] at h
    exact Nat.eq_of_mul_eq_mul_right hm0 h.2
  have hinj₂ : Set.InjOn f₂ S := by
    intro j₁ hj₁ j₂ hj₂ h
    simp only [f₂, Prod.mk.injEq] at h
    have h1 := hjD j₁ hj₁
    have h2 := hjD j₂ hj₂
    exact Nat.eq_of_mul_eq_mul_right hm0 (by omega)
  have hdisj : Disjoint (S.image f₁) (S.image f₂) := by
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    obtain ⟨j₁, hj₁, rfl⟩ := Finset.mem_image.mp hx₁
    obtain ⟨j₂, hj₂, h⟩ := Finset.mem_image.mp hx₂
    simp only [f₁, f₂, Prod.mk.injEq] at h
    have h2 := hjD j₂ hj₂
    -- `j₁ m + j₂ m = D + d = p d`，于是 `m ∣ d`，与 `0 < d < m` 矛盾
    have hpd : D + d = p * d := by
      rw [hD, hd, mul_comm p, ← Nat.mul_succ]
      congr 1
      have := hp.pos
      omega
    have hsum : (j₁ + j₂) * m = p * d := by rw [add_mul]; omega
    have hdvd : m ∣ p * d := ⟨j₁ + j₂, by rw [← hsum, mul_comm]⟩
    have hcop : m.Coprime p := ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpm).symm
    have hmd : m ∣ d := hcop.dvd_of_dvd_mul_left hdvd
    have hdpos : 0 < d := Nat.totient_pos.mpr hm0
    have := Nat.le_of_dvd hdpos hmd
    have := Nat.totient_lt m hm
    omega
  rw [hset, Set.ncard_coe_finset, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injOn hinj₁, Finset.card_image_of_injOn hinj₂, hS, Nat.card_Icc]
  omega

/-- **Theorem 1.1 (i)**：`p < m` 时 `Φ_{mp}` 的每个间隙都严格短于 `φ(m)`。 -/
theorem gap_lt_totient {m p : ℕ} (hp : p.Prime) (hpm : ¬ p ∣ m) (hm : 1 < m) (hodd : Odd m)
    (hsq : Squarefree m) (hpm' : p < m) {a b : ℕ} (h : IsGap (cyclotomic (m * p) ℤ) a b) :
    b - a < m.totient := by
  rcases (gap_le_totient hp hpm (by omega) h).lt_or_eq with hlt | heq
  · exact hlt
  · exfalso
    obtain ⟨j, hj1, hj2, -⟩ := (isGap_totient_iff hp hpm hm hodd hsq a b).mp ⟨h, heq⟩
    rw [Nat.div_eq_of_lt hpm'] at hj2
    omega

/-- **Theorem 1.1 (ii)**：`p > m` 时 `Φ_{mp}` 的最大间隙长度恰为 `φ(m)`（所有间隙 `≤ φ(m)`，
且有间隙取到），长度为 `φ(m)` 的间隙恰有 `2⌊p/m⌋` 个。 -/
theorem maxGap_eq_totient {m p : ℕ} (hp : p.Prime) (hpm : ¬ p ∣ m) (hm : 1 < m) (hodd : Odd m)
    (hsq : Squarefree m) (hmp : m < p) :
    (∀ a b, IsGap (cyclotomic (m * p) ℤ) a b → b - a ≤ m.totient) ∧
      (∃ a b, IsGap (cyclotomic (m * p) ℤ) a b ∧ b - a = m.totient) ∧
      (maxGaps m p).ncard = 2 * (p / m) := by
  refine ⟨fun a b h => gap_le_totient hp hpm (by omega) h, ?_, ncard_maxGaps hp hpm hm hodd hsq⟩
  have hj : 1 ≤ p / m := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  exact ⟨_, _, (isGap_totient_iff hp hpm hm hodd hsq _ _).mpr ⟨1, le_rfl, hj, Or.inl ⟨rfl, rfl⟩⟩⟩

/-! ## 用 `g(F)`、`N(F)` 的记号陈述：论文 Theorem 1.1 与两个猜想 -/

/-- 最大间隙长度 `g(F)`：所有间隙长度的上确界（没有间隙时为 `0`）。 -/
def maxGap (f : ℤ[X]) : ℕ :=
  sSup {n | ∃ a b, IsGap f a b ∧ b - a = n}

/-- 最大间隙的个数 `N(F)`。 -/
def numMaxGaps (f : ℤ[X]) : ℕ :=
  {x : ℕ × ℕ | IsGap f x.1 x.2 ∧ x.2 - x.1 = maxGap f}.ncard

/-- 若所有间隙长度 `≤ d` 且有间隙取到 `d`，则 `g(F) = d`。 -/
theorem maxGap_eq_of {f : ℤ[X]} {d : ℕ} (hle : ∀ a b, IsGap f a b → b - a ≤ d)
    (hex : ∃ a b, IsGap f a b ∧ b - a = d) : maxGap f = d := by
  apply IsGreatest.csSup_eq
  refine ⟨hex, ?_⟩
  rintro n ⟨a, b, h, rfl⟩
  exact hle a b h

/-- 若所有间隙长度 `< d`（`d > 0`），则 `g(F) < d`。 -/
theorem maxGap_lt_of {f : ℤ[X]} {d : ℕ} (hd : 0 < d) (hlt : ∀ a b, IsGap f a b → b - a < d) :
    maxGap f < d := by
  unfold maxGap
  rcases Set.eq_empty_or_nonempty {n | ∃ a b, IsGap f a b ∧ b - a = n} with h | h
  · rw [h, csSup_empty, bot_eq_zero]; exact hd
  · have hbdd : BddAbove {n | ∃ a b, IsGap f a b ∧ b - a = n} := by
      refine ⟨d, ?_⟩
      rintro n ⟨a, b, hg, rfl⟩
      exact (hlt a b hg).le
    obtain ⟨a, b, hg, hn⟩ := Nat.sSup_mem h hbdd
    rw [← hn]
    exact hlt a b hg

/-- **Theorem 1.1 (i)**（`g` 的记号）：`p < m` 时 `g(Φ_{mp}) < φ(m)`。 -/
theorem theorem_1_1_i {m p : ℕ} (hp : p.Prime) (hpm : ¬ p ∣ m) (hm : 1 < m) (hodd : Odd m)
    (hsq : Squarefree m) (hlt : p < m) : maxGap (cyclotomic (m * p) ℤ) < m.totient :=
  maxGap_lt_of (Nat.totient_pos.mpr (by omega))
    (fun _ _ h => gap_lt_totient hp hpm hm hodd hsq hlt h)

/-- **Theorem 1.1 (ii)**（`g`、`N` 的记号）：`p > m` 时 `g(Φ_{mp}) = φ(m)`，`N(Φ_{mp}) = 2⌊p/m⌋`。
各最大间隙的位置和端点系数见 `isGap_totient_iff` 与 `coeff_endpoints`。 -/
theorem theorem_1_1_ii {m p : ℕ} (hp : p.Prime) (hpm : ¬ p ∣ m) (hm : 1 < m) (hodd : Odd m)
    (hsq : Squarefree m) (hgt : m < p) :
    maxGap (cyclotomic (m * p) ℤ) = m.totient ∧
      numMaxGaps (cyclotomic (m * p) ℤ) = 2 * (p / m) := by
  obtain ⟨hle, hex, hcard⟩ := maxGap_eq_totient hp hpm hm hodd hsq hgt
  have hg := maxGap_eq_of hle hex
  refine ⟨hg, ?_⟩
  unfold numMaxGaps
  rw [hg]
  exact hcard

/-- `m = 1`：`Φ_p = 1 + x + ⋯ + x^{p-1}` 有长度为 `1 = φ(1)` 的间隙 `(0, 1)`。 -/
theorem isGap_cyclotomic_prime_zero_one {p : ℕ} (hp : p.Prime) :
    IsGap (cyclotomic (1 * p) ℤ) 0 1 := by
  have _ := Fact.mk hp
  have hc : ∀ k, (cyclotomic (1 * p) ℤ).coeff k = if k < p then 1 else 0 := by
    intro k
    rw [one_mul, cyclotomic_prime, finsetSum_coeff]
    simp [coeff_X_pow]
  refine ⟨zero_lt_one, ?_, ?_, fun k hk1 hk2 => by omega⟩
  · rw [hc, ite_eq_left hp.pos]; norm_num
  · rw [hc, ite_eq_left hp.one_lt]; norm_num

/-- **Ambrosino–Hong–Lee 猜想**（论文 Conjecture 1.1）：`m` 为奇的无平方因子数（可以为 `1`），
`p ∤ m` 为素数，则 `g(Φ_{mp}) = φ(m)` 当且仅当 `p > m`。
（原猜想中 `n = mp` 是互异奇素数之积、`p` 是其最大素因子；这里不需要 `p` 最大，也不需要 `p` 为奇数。） -/
theorem ambrosino_hong_lee {m p : ℕ} (hp : p.Prime) (hpm : ¬ p ∣ m) (hm : 0 < m) (hodd : Odd m)
    (hsq : Squarefree m) : maxGap (cyclotomic (m * p) ℤ) = m.totient ↔ m < p := by
  rcases Nat.lt_or_ge 1 m with hm1 | hm1
  · constructor
    · intro h
      by_contra hcon
      have hlt : p < m := by
        rcases (not_lt.mp hcon).lt_or_eq with h' | h'
        · exact h'
        · exact absurd (h' ▸ dvd_refl p) hpm
      have := theorem_1_1_i hp hpm hm1 hodd hsq hlt
      omega
    · intro h
      exact (theorem_1_1_ii hp hpm hm1 hodd hsq h).1
  · obtain rfl : m = 1 := by omega
    simp only [Nat.totient_one, hp.one_lt, iff_true]
    exact maxGap_eq_of (fun a b h => by simpa using gap_le_totient hp hpm hm h)
      ⟨0, 1, isGap_cyclotomic_prime_zero_one hp, rfl⟩

/-- **Zhang 猜想**（论文 Conjecture 1.2）：`m > 1` 为奇的无平方因子数，`p ∤ m` 为素数，`p > m`，
则 `g(Φ_{mp}) = φ(m)` 且 `N(Φ_{mp}) = 2⌊p/m⌋`。 -/
theorem zhang {m p : ℕ} (hp : p.Prime) (hpm : ¬ p ∣ m) (hm : 1 < m) (hodd : Odd m)
    (hsq : Squarefree m) (hgt : m < p) :
    maxGap (cyclotomic (m * p) ℤ) = m.totient ∧ numMaxGaps (cyclotomic (m * p) ℤ) = 2 * (p / m) :=
  theorem_1_1_ii hp hpm hm hodd hsq hgt


/-! ## Corollary 1.2：`m` 为奇数（不必无平方因子） -/

/-- `m` 的根基 `rad(m) = ∏_{q ∣ m} q`（`q` 跑遍 `m` 的素因子）。 -/
def rad (m : ℕ) : ℕ := ∏ q ∈ m.primeFactors, q

theorem rad_dvd (m : ℕ) : rad m ∣ m := Nat.prod_primeFactors_dvd m

theorem squarefree_rad (m : ℕ) : Squarefree (rad m) := Nat.squarefree_prod_primeFactors m

theorem prime_dvd_rad {m q : ℕ} (hq : q.Prime) (hqm : q ∣ m) (hm : m ≠ 0) : q ∣ rad m :=
  Finset.dvd_prod_of_mem _ (Nat.mem_primeFactors.mpr ⟨hq, hqm, hm⟩)

theorem one_lt_rad {m : ℕ} (hm : 1 < m) : 1 < rad m := by
  have hq : m.minFac.Prime := Nat.minFac_prime (by omega)
  have hdvd : m.minFac ∣ rad m := prime_dvd_rad hq (Nat.minFac_dvd m) (by omega)
  have hpos : 0 < rad m :=
    Finset.prod_pos fun q hq => (Nat.prime_of_mem_primeFactors hq).pos
  have := Nat.le_of_dvd hpos hdvd
  have := hq.two_le
  omega

/-- `h` 的素因子都整除 `n` 时，`Φ_n(x^h) = Φ_{nh}(x)`（反复用 `cyclotomic_expand_eq_cyclotomic`）。 -/
theorem expand_cyclotomic_of_prime_dvd {n : ℕ} :
    ∀ h : ℕ, 0 < h → (∀ q, q.Prime → q ∣ h → q ∣ n) →
      expand ℤ h (cyclotomic n ℤ) = cyclotomic (n * h) ℤ := by
  intro h
  induction h using Nat.strong_induction_on with
  | _ h ih =>
  intro hh hq
  rcases Nat.lt_or_ge 1 h with h1 | h1
  · obtain ⟨q, hqdef⟩ : ∃ q, q = h.minFac := ⟨_, rfl⟩
    have hqp : q.Prime := hqdef ▸ Nat.minFac_prime (by omega)
    obtain ⟨h', hh'⟩ : q ∣ h := hqdef ▸ Nat.minFac_dvd h
    have h'pos : 0 < h' := Nat.pos_of_ne_zero (by rintro rfl; rw [mul_zero] at hh'; omega)
    have hlt : h' < h := by
      have := hqp.two_le
      rw [hh']
      nlinarith
    have hq' : ∀ r, r.Prime → r ∣ h' → r ∣ n := fun r hr hrd =>
      hq r hr (hh' ▸ Dvd.dvd.mul_left hrd q)
    rw [hh', expand_mul, ih h' hlt h'pos hq',
      cyclotomic_expand_eq_cyclotomic hqp (dvd_mul_of_dvd_left (hq q hqp ⟨h', hh'⟩) h')]
    congr 1
    ring
  · obtain rfl : h = 1 := by omega
    rw [expand_one, mul_one]

theorem coeff_expand_mul {G : ℤ[X]} {h : ℕ} (hh : 0 < h) (k : ℕ) :
    (expand ℤ h G).coeff (h * k) = G.coeff k := by
  rw [coeff_expand hh, ite_eq_left (dvd_mul_right h k), Nat.mul_div_cancel_left k hh]

/-- 间隙在 `x ↦ x^h` 下的对应：`(ha, hb)` 是 `G(x^h)` 的间隙当且仅当 `(a, b)` 是 `G` 的间隙。 -/
theorem isGap_expand_iff {G : ℤ[X]} {h : ℕ} (hh : 0 < h) {a b : ℕ} :
    IsGap (expand ℤ h G) (h * a) (h * b) ↔ IsGap G a b := by
  constructor
  · rintro ⟨hab, ha, hb, hmid⟩
    refine ⟨Nat.lt_of_mul_lt_mul_left hab, by rwa [← coeff_expand_mul hh],
      by rwa [← coeff_expand_mul hh], fun k hk1 hk2 => ?_⟩
    rw [← coeff_expand_mul hh]
    exact hmid _ (Nat.mul_lt_mul_of_pos_left hk1 hh) (Nat.mul_lt_mul_of_pos_left hk2 hh)
  · rintro ⟨hab, ha, hb, hmid⟩
    refine ⟨Nat.mul_lt_mul_of_pos_left hab hh, by rwa [coeff_expand_mul hh],
      by rwa [coeff_expand_mul hh], fun k hk1 hk2 => ?_⟩
    rw [coeff_expand hh]
    split_ifs with hd
    · obtain ⟨k', rfl⟩ := hd
      rw [Nat.mul_div_cancel_left k' hh]
      exact hmid k' (Nat.lt_of_mul_lt_mul_left hk1) (Nat.lt_of_mul_lt_mul_left hk2)
    · rfl

/-- `G(x^h)` 的间隙端点都是 `h` 的倍数。 -/
theorem dvd_of_isGap_expand {G : ℤ[X]} {h : ℕ} (hh : 0 < h) {a b : ℕ}
    (hg : IsGap (expand ℤ h G) a b) : h ∣ a ∧ h ∣ b := by
  obtain ⟨-, ha, hb, -⟩ := hg
  rw [coeff_expand hh] at ha hb
  constructor
  · by_contra hd
    exact ha (ite_eq_right hd)
  · by_contra hd
    exact hb (ite_eq_right hd)

/-- 记 `s = rad(m)`：存在 `h > 0`（即 `m / s`）使 `m = s h`，`Φ_{mp}(x) = Φ_{sp}(x^h)`，
`φ(m) = φ(s) h`。 -/
theorem rad_setup {m p : ℕ} (hpm : ¬ p ∣ m) (hm : 1 < m) :
    ∃ h, 0 < h ∧ m = rad m * h ∧ ¬ p ∣ rad m ∧
      cyclotomic (m * p) ℤ = expand ℤ h (cyclotomic (rad m * p) ℤ) ∧
      m.totient = (rad m).totient * h := by
  have hs1 := one_lt_rad hm
  have hmh : m = rad m * (m / rad m) := (Nat.mul_div_cancel' (rad_dvd m)).symm
  have hh : 0 < m / rad m := Nat.div_pos (Nat.le_of_dvd (by omega) (rad_dvd m)) (by omega)
  have hprim : ∀ q, q.Prime → q ∣ m / rad m → q ∣ rad m := fun q hq hqh =>
    prime_dvd_rad hq ((hqh.mul_left (rad m)).trans hmh.symm.dvd) (by omega)
  have hΦ : expand ℤ (m / rad m) (cyclotomic (rad m) ℤ) = cyclotomic m ℤ := by
    rw [expand_cyclotomic_of_prime_dvd _ hh hprim, ← hmh]
  refine ⟨m / rad m, hh, hmh, fun hd => hpm (hd.trans (rad_dvd m)), ?_, ?_⟩
  · rw [expand_cyclotomic_of_prime_dvd _ hh
      (fun q hq hqh => dvd_mul_of_dvd_left (hprim q hq hqh) p)]
    congr 1
    conv_lhs => rw [hmh]
    ring
  · have := congrArg natDegree hΦ
    rw [natDegree_expand, natDegree_cyclotomic, natDegree_cyclotomic] at this
    exact this.symm

/-- 若 `m = s h`、`Φ_{mp}(x) = Φ_{sp}(x^h)`、`φ(m) = φ(s) h`，则 `Φ_{mp}` 长度为 `φ(m)` 的间隙
与 `Φ_{sp}` 长度为 `φ(s)` 的间隙一一对应（乘以 `h`）。 -/
theorem isGap_totient_iff_scale {m p s h : ℕ} (hh : 0 < h)
    (hF : cyclotomic (m * p) ℤ = expand ℤ h (cyclotomic (s * p) ℤ))
    (htot : m.totient = s.totient * h) (a b : ℕ) :
    (IsGap (cyclotomic (m * p) ℤ) a b ∧ b - a = m.totient) ↔
      ∃ a' b', a = h * a' ∧ b = h * b' ∧
        IsGap (cyclotomic (s * p) ℤ) a' b' ∧ b' - a' = s.totient := by
  rw [hF, htot]
  constructor
  · rintro ⟨hg, hlen⟩
    obtain ⟨⟨a', rfl⟩, ⟨b', rfl⟩⟩ := dvd_of_isGap_expand hh hg
    refine ⟨a', b', rfl, rfl, (isGap_expand_iff hh).mp hg, ?_⟩
    rw [← Nat.mul_sub, mul_comm] at hlen
    exact Nat.eq_of_mul_eq_mul_right hh hlen
  · rintro ⟨a', b', rfl, rfl, hg, hlen⟩
    refine ⟨(isGap_expand_iff hh).mpr hg, ?_⟩
    rw [← Nat.mul_sub, hlen, mul_comm]

/-- **Corollary 1.2（分类）**：`m > 1` 为奇数，`p ∤ m` 为素数，`s = rad(m)`，`d = φ(m)`，
`D = d(p-1)`。`(a, b)` 是 `Φ_{mp}` 长度为 `d` 的间隙，当且仅当存在 `1 ≤ j ≤ ⌊p/s⌋`，
使 `(a, b) = (jm - d, jm)` 或 `(a, b) = (D - jm, D - jm + d)`。 -/
theorem cor_1_2_iff {m p : ℕ} (hp : p.Prime) (hpm : ¬ p ∣ m) (hm : 1 < m) (hodd : Odd m)
    (a b : ℕ) :
    (IsGap (cyclotomic (m * p) ℤ) a b ∧ b - a = m.totient) ↔
      ∃ j, 1 ≤ j ∧ j ≤ p / rad m ∧
        ((a = j * m - m.totient ∧ b = j * m) ∨
          (a = m.totient * (p - 1) - j * m ∧ b = m.totient * (p - 1) - j * m + m.totient)) := by
  obtain ⟨h, hh, hmh, hps, hF, htot⟩ := rad_setup hpm hm
  have hs1 := one_lt_rad hm
  have hsodd : Odd (rad m) := hodd.of_dvd_nat (rad_dvd m)
  have hssq := squarefree_rad m
  obtain ⟨s, hs⟩ : ∃ s, s = rad m := ⟨_, rfl⟩
  rw [← hs] at hmh hps hF htot hs1 hsodd hssq ⊢
  rw [isGap_totient_iff_scale hh hF htot]
  have e1 : ∀ j, h * (j * s) = j * m := fun j => by rw [hmh]; ring
  have e2 : h * s.totient = m.totient := by rw [htot]; ring
  have e3 : h * (s.totient * (p - 1)) = m.totient * (p - 1) := by rw [htot]; ring
  constructor
  · rintro ⟨a', b', rfl, rfl, hg, hlen⟩
    obtain ⟨j, hj1, hj2, h'⟩ := (isGap_totient_iff hp hps hs1 hsodd hssq a' b').mp ⟨hg, hlen⟩
    refine ⟨j, hj1, hj2, ?_⟩
    rcases h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · left
      exact ⟨by rw [Nat.mul_sub h, e1, e2], e1 j⟩
    · right
      exact ⟨by rw [Nat.mul_sub h, e1, e3], by rw [mul_add, Nat.mul_sub h, e1, e3, e2]⟩
  · rintro ⟨j, hj1, hj2, h'⟩
    rcases h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨j * s - s.totient, j * s, by rw [Nat.mul_sub h, e1, e2], (e1 j).symm, ?_⟩
      exact (isGap_totient_iff hp hps hs1 hsodd hssq _ _).mpr ⟨j, hj1, hj2, Or.inl ⟨rfl, rfl⟩⟩
    · refine ⟨s.totient * (p - 1) - j * s, s.totient * (p - 1) - j * s + s.totient,
        by rw [Nat.mul_sub h, e1, e3], by rw [mul_add, Nat.mul_sub h, e1, e3, e2], ?_⟩
      exact (isGap_totient_iff hp hps hs1 hsodd hssq _ _).mpr ⟨j, hj1, hj2, Or.inr ⟨rfl, rfl⟩⟩

/-- **Corollary 1.2（端点系数）**：同上两族的端点系数分别为 `(-1, 1)` 与 `(1, -1)`。 -/
theorem cor_1_2_coeff {m p : ℕ} (hp : p.Prime) (hpm : ¬ p ∣ m) (hm : 1 < m) (hodd : Odd m)
    {j : ℕ} (hj : 1 ≤ j) (hjp : j ≤ p / rad m) :
    (cyclotomic (m * p) ℤ).coeff (j * m - m.totient) = -1 ∧
      (cyclotomic (m * p) ℤ).coeff (j * m) = 1 ∧
      (cyclotomic (m * p) ℤ).coeff (m.totient * (p - 1) - j * m) = 1 ∧
      (cyclotomic (m * p) ℤ).coeff (m.totient * (p - 1) - j * m + m.totient) = -1 := by
  obtain ⟨h, hh, hmh, hps, hF, htot⟩ := rad_setup hpm hm
  have hs1 := one_lt_rad hm
  have hsodd : Odd (rad m) := hodd.of_dvd_nat (rad_dvd m)
  obtain ⟨c1, c2, c3, c4⟩ := coeff_endpoints hp hps hs1 hsodd hj hjp
  obtain ⟨s, hs⟩ : ∃ s, s = rad m := ⟨_, rfl⟩
  rw [← hs] at hmh hF htot c1 c2 c3 c4
  rw [hF]
  have e1 : h * (j * s) = j * m := by rw [hmh]; ring
  have e2 : h * s.totient = m.totient := by rw [htot]; ring
  have e3 : h * (s.totient * (p - 1)) = m.totient * (p - 1) := by rw [htot]; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← e1, ← e2, ← Nat.mul_sub, coeff_expand_mul hh, c1]
  · rw [← e1, coeff_expand_mul hh, c2]
  · rw [← e1, ← e3, ← Nat.mul_sub, coeff_expand_mul hh, c3]
  · rw [← e1, ← e3, ← e2, ← Nat.mul_sub, ← mul_add, coeff_expand_mul hh, c4]

/-- **Corollary 1.2（计数）**：长度为 `φ(m)` 的间隙恰有 `2⌊p/s⌋` 个，`s = rad(m)`。 -/
theorem cor_1_2_ncard {m p : ℕ} (hp : p.Prime) (hpm : ¬ p ∣ m) (hm : 1 < m) (hodd : Odd m) :
    (maxGaps m p).ncard = 2 * (p / rad m) := by
  obtain ⟨h, hh, -, hps, hF, htot⟩ := rad_setup hpm hm
  have hs1 := one_lt_rad hm
  have hsodd : Odd (rad m) := hodd.of_dvd_nat (rad_dvd m)
  have hset : maxGaps m p =
      (fun x : ℕ × ℕ => (h * x.1, h * x.2)) '' maxGaps (rad m) p := by
    ext ⟨a, b⟩
    simp only [maxGaps, Set.mem_ofPred_eq, Set.mem_image, Prod.mk.injEq, Prod.exists]
    rw [isGap_totient_iff_scale hh hF htot]
    constructor
    · rintro ⟨a', b', ha, hb, hg⟩
      exact ⟨a', b', hg, ha.symm, hb.symm⟩
    · rintro ⟨a', b', hg, ha, hb⟩
      exact ⟨a', b', ha.symm, hb.symm, hg⟩
  have hinj : Function.Injective (fun x : ℕ × ℕ => (h * x.1, h * x.2)) := by
    rintro ⟨a, b⟩ ⟨a', b'⟩ hab
    simp only [Prod.mk.injEq] at hab ⊢
    exact ⟨Nat.eq_of_mul_eq_mul_left hh hab.1, Nat.eq_of_mul_eq_mul_left hh hab.2⟩
  rw [hset, Set.ncard_image_of_injective _ hinj,
    ncard_maxGaps hp hps hs1 hsodd (squarefree_rad m)]

/-- **Corollary 1.2（最大间隙）**：`m > 1` 为奇数，`p ∤ m` 为素数，`s = rad(m)`。
则 `g(Φ_{mp}) ≤ φ(m)`，且 `g(Φ_{mp}) = φ(m)` 当且仅当 `p > s`；`p > s` 时 `N(Φ_{mp}) = 2⌊p/s⌋`。 -/
theorem cor_1_2 {m p : ℕ} (hp : p.Prime) (hpm : ¬ p ∣ m) (hm : 1 < m) (hodd : Odd m) :
    maxGap (cyclotomic (m * p) ℤ) ≤ m.totient ∧
      (maxGap (cyclotomic (m * p) ℤ) = m.totient ↔ rad m < p) ∧
      (rad m < p → numMaxGaps (cyclotomic (m * p) ℤ) = 2 * (p / rad m)) := by
  have hm0 : 0 < m := by omega
  have hs1 := one_lt_rad hm
  have hps : ¬ p ∣ rad m := fun hd => hpm (hd.trans (rad_dvd m))
  have hle : ∀ a b, IsGap (cyclotomic (m * p) ℤ) a b → b - a ≤ m.totient :=
    fun a b h => gap_le_totient hp hpm hm0 h
  have hdpos : 0 < m.totient := Nat.totient_pos.mpr hm0
  -- 存在长度为 `φ(m)` 的间隙当且仅当 `p > s`
  have hex : (∃ a b, IsGap (cyclotomic (m * p) ℤ) a b ∧ b - a = m.totient) ↔ rad m < p := by
    constructor
    · rintro ⟨a, b, hab⟩
      obtain ⟨j, hj1, hj2, -⟩ := (cor_1_2_iff hp hpm hm hodd a b).mp hab
      by_contra hcon
      have hlt : p < rad m := by
        rcases (not_lt.mp hcon).lt_or_eq with h | h
        · exact h
        · exact absurd (h ▸ dvd_refl p) hps
      rw [Nat.div_eq_of_lt hlt] at hj2
      omega
    · intro hlt
      have hj : 1 ≤ p / rad m := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
      exact ⟨_, _, (cor_1_2_iff hp hpm hm hodd _ _).mpr ⟨1, le_rfl, hj, Or.inl ⟨rfl, rfl⟩⟩⟩
  have hgle : maxGap (cyclotomic (m * p) ℤ) ≤ m.totient := by
    by_cases h : ∃ a b, IsGap (cyclotomic (m * p) ℤ) a b ∧ b - a = m.totient
    · exact (maxGap_eq_of hle h).le
    · push Not at h
      exact (maxGap_lt_of hdpos fun a b hg => lt_of_le_of_ne (hle a b hg) (h a b hg)).le
  refine ⟨hgle, ⟨fun hg => ?_, fun hlt => maxGap_eq_of hle (hex.mpr hlt)⟩, fun hlt => ?_⟩
  · apply hex.mp
    by_contra h
    push Not at h
    have := maxGap_lt_of hdpos fun a b hg => lt_of_le_of_ne (hle a b hg) (h a b hg)
    omega
  · have hg := maxGap_eq_of hle (hex.mpr hlt)
    unfold numMaxGaps
    rw [hg]
    exact cor_1_2_ncard hp hpm hm hodd

/-! ## §4：`m` 为偶数（论文 Theorem 4.1） -/

/-- `f(-x)` 的系数：`[x^n] f(-x) = (-1)^n [x^n] f`。 -/
theorem coeff_comp_neg_X (f : ℤ[X]) (n : ℕ) : (f.comp (-X)).coeff n = (-1) ^ n * f.coeff n := by
  rw [show (-X : ℤ[X]) = C (-1) * X by simp, comp_C_mul_X_coeff, mul_comm]

/-- `k` 为奇数时，`ζ` 是本原 `k` 次单位根蕴含 `-ζ` 是本原 `2k` 次单位根。 -/
theorem isPrimitiveRoot_neg {k : ℕ} (hodd : Odd k) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ k) :
    IsPrimitiveRoot (-ζ) (2 * k) := by
  have h1 : IsPrimitiveRoot (-1 : ℂ) 2 := IsPrimitiveRoot.neg_one 0 (by norm_num)
  rw [IsPrimitiveRoot.iff_orderOf] at h1 hζ ⊢
  rw [neg_eq_neg_one_mul, (Commute.all _ _).orderOf_mul_eq_mul_orderOf_of_coprime, h1, hζ]
  rw [h1, hζ]
  exact Nat.coprime_two_left.mpr hodd

/-- `k > 1` 为奇数时 `Φ_{2k}(x) = Φ_k(-x)`（Mathlib 中没有）。 -/
theorem cyclotomic_two_mul_of_odd {k : ℕ} (hk : 1 < k) (hodd : Odd k) :
    cyclotomic (2 * k) ℤ = (cyclotomic k ℤ).comp (-X) := by
  have hk0 : 0 < k := by omega
  have hev : Even k.totient := Nat.totient_even (by obtain ⟨r, rfl⟩ := hodd; omega)
  obtain ⟨ζ, hζ⟩ : ∃ ζ : ℂ, IsPrimitiveRoot ζ k := ⟨_, Complex.isPrimitiveRoot_exp k hk0.ne'⟩
  have hμ := isPrimitiveRoot_neg hodd hζ
  have hdegX : (-X : ℤ[X]).natDegree = 1 := by rw [natDegree_neg, natDegree_X]
  have hmonic : ((cyclotomic k ℤ).comp (-X)).Monic := by
    rw [Monic, leadingCoeff_comp (by rw [hdegX]; norm_num), (cyclotomic.monic k ℤ).leadingCoeff,
      leadingCoeff_neg, leadingCoeff_X, natDegree_cyclotomic, hev.neg_one_pow, one_mul]
  have hroot : aeval (-ζ) ((cyclotomic k ℤ).comp (-X)) = 0 := by
    rw [aeval_comp, map_neg, aeval_X, neg_neg, aeval_cyclotomic_eq_zero hk0 hζ]
  have hdvd : cyclotomic (2 * k) ℤ ∣ (cyclotomic k ℤ).comp (-X) := by
    have := minpoly.isIntegrallyClosed_dvd (hμ.isIntegral (by omega)) hroot
    rwa [← cyclotomic_eq_minpoly hμ (by omega)] at this
  refine (eq_of_monic_of_dvd_of_natDegree_le (cyclotomic.monic _ ℤ) hmonic hdvd ?_).symm
  rw [natDegree_comp, hdegX, mul_one, natDegree_cyclotomic, natDegree_cyclotomic,
    Nat.totient_mul (Nat.coprime_two_left.mpr hodd), Nat.totient_two, one_mul]

/-- `x ↦ -x` 不改变支撑，因而不改变间隙。 -/
theorem isGap_comp_neg_X_iff {f : ℤ[X]} {a b : ℕ} : IsGap (f.comp (-X)) a b ↔ IsGap f a b := by
  have hc : ∀ n, (f.comp (-X)).coeff n = 0 ↔ f.coeff n = 0 := fun n => by
    rw [coeff_comp_neg_X, mul_eq_zero, or_iff_right (pow_ne_zero n (by norm_num))]
  simp only [IsGap, ne_eq, hc]

theorem maxGap_comp_neg_X (f : ℤ[X]) : maxGap (f.comp (-X)) = maxGap f := by
  simp only [maxGap, isGap_comp_neg_X_iff]

theorem gapLen_bddAbove (f : ℤ[X]) : BddAbove {n | ∃ a b, IsGap f a b ∧ b - a = n} := by
  refine ⟨f.natDegree, ?_⟩
  rintro n ⟨a, b, hg, rfl⟩
  have := le_natDegree_of_ne_zero hg.2.2.1
  omega

/-- 所有间隙长度 `≤ d` 时 `g(F) ≤ d`。 -/
theorem maxGap_le_of {f : ℤ[X]} {d : ℕ} (hle : ∀ a b, IsGap f a b → b - a ≤ d) :
    maxGap f ≤ d := by
  unfold maxGap
  rcases Set.eq_empty_or_nonempty {n | ∃ a b, IsGap f a b ∧ b - a = n} with he | hne
  · rw [he, csSup_empty, bot_eq_zero]; exact Nat.zero_le d
  · apply csSup_le hne
    rintro n ⟨a, b, hg, rfl⟩
    exact hle a b hg

/-- `x ↦ x^h` 下间隙的对应（不限长度）。 -/
theorem isGap_expand_iff' {G : ℤ[X]} {h : ℕ} (hh : 0 < h) (a b : ℕ) :
    IsGap (expand ℤ h G) a b ↔ ∃ a' b', a = h * a' ∧ b = h * b' ∧ IsGap G a' b' := by
  constructor
  · intro hg
    obtain ⟨⟨a', rfl⟩, ⟨b', rfl⟩⟩ := dvd_of_isGap_expand hh hg
    exact ⟨a', b', rfl, rfl, (isGap_expand_iff hh).mp hg⟩
  · rintro ⟨a', b', rfl, rfl, hg⟩
    exact (isGap_expand_iff hh).mpr hg

/-- `x ↦ x^h` 下间隙的对应（长度乘以 `h`）。 -/
theorem isGap_expand_len_iff {G : ℤ[X]} {h : ℕ} (hh : 0 < h) (ℓ a b : ℕ) :
    (IsGap (expand ℤ h G) a b ∧ b - a = ℓ * h) ↔
      ∃ a' b', a = h * a' ∧ b = h * b' ∧ IsGap G a' b' ∧ b' - a' = ℓ := by
  rw [isGap_expand_iff' hh]
  constructor
  · rintro ⟨⟨a', b', rfl, rfl, hg⟩, hlen⟩
    refine ⟨a', b', rfl, rfl, hg, ?_⟩
    rw [← Nat.mul_sub, mul_comm] at hlen
    exact Nat.eq_of_mul_eq_mul_right hh hlen
  · rintro ⟨a', b', rfl, rfl, hg, hlen⟩
    exact ⟨⟨a', b', rfl, rfl, hg⟩, by rw [← Nat.mul_sub, hlen, mul_comm]⟩

/-- `g(F(x^h)) = h · g(F)`。 -/
theorem maxGap_expand (f : ℤ[X]) {h : ℕ} (hh : 0 < h) :
    maxGap (expand ℤ h f) = h * maxGap f := by
  have hS : {n | ∃ a b, IsGap (expand ℤ h f) a b ∧ b - a = n} =
      (h * ·) '' {n | ∃ a b, IsGap f a b ∧ b - a = n} := by
    ext n
    simp only [Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · rintro ⟨a, b, hg, rfl⟩
      obtain ⟨a', b', rfl, rfl, hg'⟩ := (isGap_expand_iff' hh a b).mp hg
      exact ⟨b' - a', ⟨a', b', hg', rfl⟩, Nat.mul_sub h b' a'⟩
    · rintro ⟨_, ⟨a, b, hg, rfl⟩, rfl⟩
      exact ⟨h * a, h * b, (isGap_expand_iff hh).mpr hg, (Nat.mul_sub h b a).symm⟩
  unfold maxGap
  rw [hS]
  rcases Set.eq_empty_or_nonempty {n | ∃ a b, IsGap f a b ∧ b - a = n} with he | hne
  · rw [he, Set.image_empty, csSup_empty, bot_eq_zero, mul_zero]
  · apply IsGreatest.csSup_eq
    refine ⟨⟨_, Nat.sSup_mem hne (gapLen_bddAbove f), rfl⟩, ?_⟩
    rintro _ ⟨n, hn, rfl⟩
    exact Nat.mul_le_mul_left h (le_csSup (gapLen_bddAbove f) hn)

/-- `m` 的不同奇素因子之积（论文 §4 的 `r`）。 -/
def oddRad (m : ℕ) : ℕ := ∏ q ∈ m.primeFactors.erase 2, q

theorem rad_eq_two_mul_oddRad {m : ℕ} (hm : m ≠ 0) (heven : Even m) : rad m = 2 * oddRad m :=
  (Finset.mul_prod_erase _ (fun q => q)
    (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, heven.two_dvd, hm⟩)).symm

/-- §4 的记号：`m` 为偶数，`p ∤ m` 为素数，`r = oddRad m`，`h = m / (2r)`。则 `h > 0`，`m = 2rh`，
`r` 奇且无平方因子，`p ∤ r`，`p` 为奇数，`Φ_{mp}(x) = Φ_{rp}(-x^h)`，`φ(m) = φ(r) h`。 -/
theorem even_setup {m p : ℕ} (hp : p.Prime) (hpm : ¬ p ∣ m) (hm : 0 < m) (heven : Even m) :
    0 < m / (2 * oddRad m) ∧ m = 2 * oddRad m * (m / (2 * oddRad m)) ∧ Odd (oddRad m) ∧
      Squarefree (oddRad m) ∧ ¬ p ∣ oddRad m ∧ Odd p ∧
      cyclotomic (m * p) ℤ =
        expand ℤ (m / (2 * oddRad m)) ((cyclotomic (oddRad m * p) ℤ).comp (-X)) ∧
      m.totient = (oddRad m).totient * (m / (2 * oddRad m)) := by
  have hm1 : 1 < m := by obtain ⟨t, rfl⟩ := heven; omega
  obtain ⟨h, hh, hmh, hps, hF, htot⟩ := rad_setup hpm hm1
  have hrad := rad_eq_two_mul_oddRad hm.ne' heven
  have hsq := squarefree_rad m
  rw [hrad] at hmh hps hF htot hsq
  obtain ⟨r, hr⟩ : ∃ r, r = oddRad m := ⟨_, rfl⟩
  rw [← hr] at hmh hps hF htot hsq ⊢
  have hr0 : r ≠ 0 := by rintro rfl; rw [mul_zero, zero_mul] at hmh; omega
  have hh' : m / (2 * r) = h := Nat.div_eq_of_eq_mul_left (by omega) (hmh.trans (by ring))
  rw [hh']
  have hrodd : Odd r := by
    rw [Nat.odd_iff]
    by_contra hcon
    obtain ⟨t, ht⟩ : 2 ∣ r := by omega
    have := hsq 2 ⟨t, by rw [ht]; ring⟩
    exact absurd (Nat.isUnit_iff.mp this) (by norm_num)
  have hrsq : Squarefree r := hsq.of_mul_right
  have hpr : ¬ p ∣ r := fun hd => hps (dvd_mul_of_dvd_right hd 2)
  have hpodd : Odd p := hp.odd_of_ne_two (by rintro rfl; exact hpm heven.two_dvd)
  have hrp : 1 < r * p := by
    have := hp.two_le
    have : 1 ≤ r := Nat.pos_of_ne_zero hr0
    nlinarith
  rw [show 2 * r * p = 2 * (r * p) by ring, cyclotomic_two_mul_of_odd hrp (hrodd.mul hpodd)] at hF
  rw [Nat.totient_mul (Nat.coprime_two_left.mpr hrodd), Nat.totient_two, one_mul] at htot
  exact ⟨hh, hmh, hrodd, hrsq, hpr, hpodd, hF, htot⟩

theorem neg_one_pow_congr {x y : ℕ} (h : x % 2 = y % 2) : (-1 : ℤ) ^ x = (-1) ^ y := by
  rw [neg_one_pow_eq_pow_mod_two, h, ← neg_one_pow_eq_pow_mod_two]

/-- **Theorem 4.1（最大间隙）**：`m` 为偶数，`p ∤ m` 为素数，`r = oddRad m`，`h = m/(2r)`。则
`g(Φ_{mp}) = h · g(Φ_{rp}) ≤ φ(m)`，且 `g(Φ_{mp}) = φ(m)` 当且仅当 `p > r`。 -/
theorem theorem_4_1 {m p : ℕ} (hp : p.Prime) (hpm : ¬ p ∣ m) (hm : 0 < m) (heven : Even m) :
    maxGap (cyclotomic (m * p) ℤ) = m / (2 * oddRad m) * maxGap (cyclotomic (oddRad m * p) ℤ) ∧
      maxGap (cyclotomic (m * p) ℤ) ≤ m.totient ∧
      (maxGap (cyclotomic (m * p) ℤ) = m.totient ↔ oddRad m < p) := by
  obtain ⟨hh, -, hrodd, hrsq, hpr, -, hF, htot⟩ := even_setup hp hpm hm heven
  have hg : maxGap (cyclotomic (m * p) ℤ) =
      m / (2 * oddRad m) * maxGap (cyclotomic (oddRad m * p) ℤ) := by
    rw [hF, maxGap_expand _ hh, maxGap_comp_neg_X]
  refine ⟨hg, maxGap_le_of fun a b h => gap_le_totient hp hpm hm h, ?_⟩
  rw [← ambrosino_hong_lee hp hpr hrodd.pos hrodd hrsq, hg, htot, mul_comm]
  exact ⟨fun h => Nat.eq_of_mul_eq_mul_right hh h, fun h => by rw [h]⟩

/-- `(a, b)` 是 `Φ_{mp}` 长度为 `φ(m)` 的间隙，当且仅当 `(a, b) = (h a', h b')`，
`(a', b')` 是 `Φ_{rp}` 长度为 `φ(r)` 的间隙（`m` 为偶数）。 -/
theorem isGap_totient_iff_even {m p : ℕ} (hp : p.Prime) (hpm : ¬ p ∣ m) (hm : 0 < m)
    (heven : Even m) (a b : ℕ) :
    (IsGap (cyclotomic (m * p) ℤ) a b ∧ b - a = m.totient) ↔
      ∃ a' b', a = m / (2 * oddRad m) * a' ∧ b = m / (2 * oddRad m) * b' ∧
        IsGap (cyclotomic (oddRad m * p) ℤ) a' b' ∧ b' - a' = (oddRad m).totient := by
  obtain ⟨hh, -, -, -, -, -, hF, htot⟩ := even_setup hp hpm hm heven
  rw [hF, htot, isGap_expand_len_iff hh]
  simp only [isGap_comp_neg_X_iff]

/-- **Theorem 4.1（`r > 1` 时的最大间隙位置）**：记 `L = m/2`，`d = φ(m)`，`D = d(p-1)`。
长度为 `d` 的间隙恰为 `(jL - d, jL)` 与 `(D - jL, D - jL + d)`，`1 ≤ j ≤ ⌊p/r⌋`。 -/
theorem theorem_4_1_iff {m p : ℕ} (hp : p.Prime) (hpm : ¬ p ∣ m) (hm : 0 < m) (heven : Even m)
    (hr : 1 < oddRad m) (a b : ℕ) :
    (IsGap (cyclotomic (m * p) ℤ) a b ∧ b - a = m.totient) ↔
      ∃ j, 1 ≤ j ∧ j ≤ p / oddRad m ∧
        ((a = j * (m / 2) - m.totient ∧ b = j * (m / 2)) ∨
          (a = m.totient * (p - 1) - j * (m / 2) ∧
            b = m.totient * (p - 1) - j * (m / 2) + m.totient)) := by
  obtain ⟨hh, hmh, hrodd, hrsq, hpr, -, -, htot⟩ := even_setup hp hpm hm heven
  rw [isGap_totient_iff_even hp hpm hm heven]
  obtain ⟨h, hhdef⟩ : ∃ h, h = m / (2 * oddRad m) := ⟨_, rfl⟩
  obtain ⟨r, hrdef⟩ : ∃ r, r = oddRad m := ⟨_, rfl⟩
  rw [← hhdef] at hh hmh htot ⊢
  rw [← hrdef] at hmh htot hrodd hrsq hpr hr hhdef ⊢
  have hL : m / 2 = r * h := by rw [hmh, mul_assoc, Nat.mul_div_cancel_left _ (by norm_num)]
  rw [hL]
  have e1 : ∀ j, h * (j * r) = j * (r * h) := fun j => by ring
  have e2 : h * r.totient = m.totient := by rw [htot]; ring
  have e3 : h * (r.totient * (p - 1)) = m.totient * (p - 1) := by rw [htot]; ring
  constructor
  · rintro ⟨a', b', rfl, rfl, hg, hlen⟩
    obtain ⟨j, hj1, hj2, h'⟩ := (isGap_totient_iff hp hpr hr hrodd hrsq a' b').mp ⟨hg, hlen⟩
    refine ⟨j, hj1, hj2, ?_⟩
    rcases h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨by rw [Nat.mul_sub h, e1, e2], e1 j⟩
    · exact Or.inr ⟨by rw [Nat.mul_sub h, e1, e3], by rw [mul_add, Nat.mul_sub h, e1, e3, e2]⟩
  · rintro ⟨j, hj1, hj2, h'⟩
    rcases h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨j * r - r.totient, j * r, by rw [Nat.mul_sub h, e1, e2], (e1 j).symm, ?_⟩
      exact (isGap_totient_iff hp hpr hr hrodd hrsq _ _).mpr ⟨j, hj1, hj2, Or.inl ⟨rfl, rfl⟩⟩
    · refine ⟨r.totient * (p - 1) - j * r, r.totient * (p - 1) - j * r + r.totient,
        by rw [Nat.mul_sub h, e1, e3], by rw [mul_add, Nat.mul_sub h, e1, e3, e2], ?_⟩
      exact (isGap_totient_iff hp hpr hr hrodd hrsq _ _).mpr ⟨j, hj1, hj2, Or.inr ⟨rfl, rfl⟩⟩

/-- **Theorem 4.1（`r > 1` 时的端点系数）**：第一族端点系数为 `((-1)^{j+1}, (-1)^j)`，
第二族为 `((-1)^j, (-1)^{j+1})`。 -/
theorem theorem_4_1_coeff {m p : ℕ} (hp : p.Prime) (hpm : ¬ p ∣ m) (hm : 0 < m) (heven : Even m)
    (hr : 1 < oddRad m) {j : ℕ} (hj : 1 ≤ j) (hjp : j ≤ p / oddRad m) :
    (cyclotomic (m * p) ℤ).coeff (j * (m / 2) - m.totient) = (-1) ^ (j + 1) ∧
      (cyclotomic (m * p) ℤ).coeff (j * (m / 2)) = (-1) ^ j ∧
      (cyclotomic (m * p) ℤ).coeff (m.totient * (p - 1) - j * (m / 2)) = (-1) ^ j ∧
      (cyclotomic (m * p) ℤ).coeff (m.totient * (p - 1) - j * (m / 2) + m.totient) =
        (-1) ^ (j + 1) := by
  obtain ⟨hh, hmh, hrodd, -, hpr, -, hF, htot⟩ := even_setup hp hpm hm heven
  obtain ⟨c1, c2, c3, c4⟩ := coeff_endpoints hp hpr hr hrodd hj hjp
  have hd2 := two_le_totient_of_odd hr hrodd
  have hjp' : j * oddRad m ≤ p := (Nat.le_div_iff_mul_le (by omega)).mp hjp
  have hdm : (oddRad m).totient ≤ j * oddRad m := by
    have := Nat.totient_le (oddRad m)
    have : oddRad m ≤ j * oddRad m := Nat.le_mul_of_pos_left _ hj
    omega
  have hpD : j * oddRad m ≤ (oddRad m).totient * (p - 1) := by
    have h1 : 2 * (p - 1) ≤ (oddRad m).totient * (p - 1) := Nat.mul_le_mul_right _ hd2
    have := hp.two_le
    omega
  rw [hF]
  obtain ⟨h, hhdef⟩ : ∃ h, h = m / (2 * oddRad m) := ⟨_, rfl⟩
  obtain ⟨r, hrdef⟩ : ∃ r, r = oddRad m := ⟨_, rfl⟩
  rw [← hhdef] at hh hmh htot ⊢
  rw [← hrdef] at hmh htot hrodd hpr hr hhdef c1 c2 c3 c4 hd2 hjp' hdm hpD ⊢
  have hL : m / 2 = r * h := by rw [hmh, mul_assoc, Nat.mul_div_cancel_left _ (by norm_num)]
  rw [hL]
  have e1 : h * (j * r) = j * (r * h) := by ring
  have e2 : h * r.totient = m.totient := by rw [htot]; ring
  have e3 : h * (r.totient * (p - 1)) = m.totient * (p - 1) := by rw [htot]; ring
  -- 奇偶性：`r` 奇，`φ(r)` 与 `φ(r)(p-1)` 偶
  have hjr : (j * r) % 2 = j % 2 := by
    rw [Nat.mul_mod, Nat.odd_iff.mp hrodd, mul_one, Nat.mod_mod]
  have hφ : r.totient % 2 = 0 := Nat.even_iff.mp (Nat.totient_even (by
    obtain ⟨t, rfl⟩ := hrodd; omega))
  have hD : (r.totient * (p - 1)) % 2 = 0 := by rw [Nat.mul_mod, hφ, zero_mul, Nat.zero_mod]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← e1, ← e2, ← Nat.mul_sub, coeff_expand_mul hh, coeff_comp_neg_X, c1,
      neg_one_pow_congr (y := j) (by omega), pow_succ]
  · rw [← e1, coeff_expand_mul hh, coeff_comp_neg_X, c2, mul_one,
      neg_one_pow_congr (y := j) (by omega)]
  · rw [← e1, ← e3, ← Nat.mul_sub, coeff_expand_mul hh, coeff_comp_neg_X, c3, mul_one,
      neg_one_pow_congr (y := j) (by omega)]
  · rw [← e1, ← e3, ← e2, ← Nat.mul_sub, ← mul_add, coeff_expand_mul hh, coeff_comp_neg_X, c4,
      neg_one_pow_congr (y := j) (by omega), pow_succ]

/-- **Theorem 4.1（`r > 1` 时的个数）**：长度为 `φ(m)` 的间隙恰有 `2⌊p/r⌋` 个；
`p > r` 时即 `N(Φ_{mp}) = 2⌊p/r⌋`。 -/
theorem theorem_4_1_ncard {m p : ℕ} (hp : p.Prime) (hpm : ¬ p ∣ m) (hm : 0 < m) (heven : Even m)
    (hr : 1 < oddRad m) :
    (maxGaps m p).ncard = 2 * (p / oddRad m) ∧
      (oddRad m < p → numMaxGaps (cyclotomic (m * p) ℤ) = 2 * (p / oddRad m)) := by
  obtain ⟨hh, -, hrodd, hrsq, hpr, -, -, -⟩ := even_setup hp hpm hm heven
  have hset : maxGaps m p = (fun x : ℕ × ℕ => (m / (2 * oddRad m) * x.1,
      m / (2 * oddRad m) * x.2)) '' maxGaps (oddRad m) p := by
    ext ⟨a, b⟩
    simp only [maxGaps, Set.mem_ofPred_eq, Set.mem_image, Prod.mk.injEq, Prod.exists]
    rw [isGap_totient_iff_even hp hpm hm heven]
    constructor
    · rintro ⟨a', b', ha, hb, hg⟩
      exact ⟨a', b', hg, ha.symm, hb.symm⟩
    · rintro ⟨a', b', hg, ha, hb⟩
      exact ⟨a', b', ha.symm, hb.symm, hg⟩
  have hinj : Function.Injective (fun x : ℕ × ℕ => (m / (2 * oddRad m) * x.1,
      m / (2 * oddRad m) * x.2)) := by
    rintro ⟨a, b⟩ ⟨a', b'⟩ hab
    simp only [Prod.mk.injEq] at hab ⊢
    exact ⟨Nat.eq_of_mul_eq_mul_left hh hab.1, Nat.eq_of_mul_eq_mul_left hh hab.2⟩
  have hcard : (maxGaps m p).ncard = 2 * (p / oddRad m) := by
    rw [hset, Set.ncard_image_of_injective _ hinj, ncard_maxGaps hp hpr hr hrodd hrsq]
  refine ⟨hcard, fun hlt => ?_⟩
  have hg := ((theorem_4_1 hp hpm hm heven).2.2).mpr hlt
  unfold numMaxGaps
  rw [hg]
  exact hcard

theorem coeff_cyclotomic_prime {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (cyclotomic p ℤ).coeff k = if k < p then 1 else 0 := by
  have _ := Fact.mk hp
  rw [cyclotomic_prime, finsetSum_coeff]
  simp [coeff_X_pow]

/-- `Φ_p` 的间隙恰为 `(k, k+1)`，`k + 1 < p`。 -/
theorem isGap_cyclotomic_prime_iff {p : ℕ} (hp : p.Prime) (a b : ℕ) :
    IsGap (cyclotomic p ℤ) a b ↔ b = a + 1 ∧ b < p := by
  simp only [IsGap, coeff_cyclotomic_prime hp]
  constructor
  · rintro ⟨hab, -, hb, hmid⟩
    have hbp : b < p := by by_contra h; exact hb (ite_eq_right h)
    refine ⟨?_, hbp⟩
    by_contra hne
    have := hmid (a + 1) (by omega) (by omega)
    rw [ite_eq_left (by omega)] at this
    exact one_ne_zero this
  · rintro ⟨rfl, hbp⟩
    refine ⟨by omega, by rw [ite_eq_left (by omega)]; norm_num,
      by rw [ite_eq_left hbp]; norm_num, fun k hk1 hk2 => by omega⟩

/-- **Theorem 4.1（`r = 1`，即 `m` 是 2 的幂）**：`φ(m) = m/2 = h`；`Φ_{mp}` 的间隙恰为
`(kh, (k+1)h)`，`0 ≤ k ≤ p - 2`，共 `p - 1` 个，长度都是 `h`；`[x^{kh}]Φ_{mp} = (-1)^k`（`k < p`）。 -/
theorem theorem_4_1_r_one {m p : ℕ} (hp : p.Prime) (hpm : ¬ p ∣ m) (hm : 0 < m) (heven : Even m)
    (hr : oddRad m = 1) :
    m.totient = m / 2 ∧
      (∀ a b, IsGap (cyclotomic (m * p) ℤ) a b ↔
        ∃ k, k + 2 ≤ p ∧ a = k * (m / 2) ∧ b = (k + 1) * (m / 2)) ∧
      (∀ k, k < p → (cyclotomic (m * p) ℤ).coeff (k * (m / 2)) = (-1) ^ k) ∧
      {x : ℕ × ℕ | IsGap (cyclotomic (m * p) ℤ) x.1 x.2}.ncard = p - 1 := by
  obtain ⟨hh, hmh, -, -, -, -, hF, htot⟩ := even_setup hp hpm hm heven
  rw [hr, one_mul] at hF
  rw [hr, Nat.totient_one, one_mul] at htot
  rw [hr, mul_one] at hh hmh
  obtain ⟨h, hhdef⟩ : ∃ h, h = m / 2 := ⟨_, rfl⟩
  rw [← hhdef] at hh hmh hF htot ⊢
  have hgap : ∀ a b, IsGap (cyclotomic (m * p) ℤ) a b ↔
      ∃ k, k + 2 ≤ p ∧ a = k * h ∧ b = (k + 1) * h := by
    intro a b
    rw [hF, isGap_expand_iff' hh]
    simp only [isGap_comp_neg_X_iff, isGap_cyclotomic_prime_iff hp]
    constructor
    · rintro ⟨a', b', rfl, rfl, rfl, hb⟩
      exact ⟨a', by omega, mul_comm _ _, mul_comm _ _⟩
    · rintro ⟨k, hk, rfl, rfl⟩
      exact ⟨k, k + 1, mul_comm _ _, mul_comm _ _, rfl, by omega⟩
  refine ⟨htot, hgap, fun k hk => ?_, ?_⟩
  · rw [hF, mul_comm, coeff_expand_mul hh, coeff_comp_neg_X, coeff_cyclotomic_prime hp,
      ite_eq_left hk, mul_one]
  · have hset : {x : ℕ × ℕ | IsGap (cyclotomic (m * p) ℤ) x.1 x.2} =
        ((Finset.range (p - 1)).image fun k => (k * h, (k + 1) * h) : Set (ℕ × ℕ)) := by
      ext ⟨a, b⟩
      simp only [Set.mem_ofPred_eq, coe_image, coe_range, Set.mem_image, Set.mem_Iio,
        Prod.mk.injEq, hgap]
      constructor
      · rintro ⟨k, hk, rfl, rfl⟩
        exact ⟨k, by omega, rfl, rfl⟩
      · rintro ⟨k, hk, rfl, rfl⟩
        exact ⟨k, by omega, rfl, rfl⟩
    rw [hset, Set.ncard_coe_finset, Finset.card_image_of_injective, Finset.card_range]
    intro k k' hkk
    simp only [Prod.mk.injEq] at hkk
    exact Nat.eq_of_mul_eq_mul_right hh hkk.1

/-! ## §5：周期块中的零段

在 `R = ℤ[x]/(x^m - 1)` 中工作。`cyc m f t` 是 `f` 模 `x^m - 1` 的代表元（次数 `< m`）
在剩余类 `t mod m` 处的系数，即论文中的 `G[t]`。乘以 `x` 是循环移位（`cyc_X_pow_mul`）。 -/

theorem monic_X_pow_sub_one {m : ℕ} (hm : 0 < m) : (X ^ m - 1 : ℤ[X]).Monic := by
  simpa using monic_X_pow_sub_C (1 : ℤ) hm.ne'

theorem natDegree_X_pow_sub_one {m : ℕ} : (X ^ m - 1 : ℤ[X]).natDegree = m := by
  rw [show (X ^ m - 1 : ℤ[X]) = X ^ m - C 1 by simp, natDegree_X_pow_sub_C]

/-- 论文中的 `G[t]`：`f` 模 `x^m - 1` 的代表元在剩余类 `t mod m` 处的系数。 -/
def cyc (m : ℕ) (f : ℤ[X]) (t : ℕ) : ℤ := (f %ₘ (X ^ m - 1)).coeff (t % m)

theorem cyc_mod (m : ℕ) (f : ℤ[X]) (t : ℕ) : cyc m f (t % m) = cyc m f t := by
  simp [cyc]

theorem cyc_congr {m : ℕ} (f : ℤ[X]) {t t' : ℕ} (h : t % m = t' % m) : cyc m f t = cyc m f t' := by
  simp [cyc, h]

theorem cyc_add (m : ℕ) (f g : ℤ[X]) (t : ℕ) : cyc m (f + g) t = cyc m f t + cyc m g t := by
  simp [cyc, add_modByMonic]

theorem cyc_neg (m : ℕ) (f : ℤ[X]) (t : ℕ) : cyc m (-f) t = -cyc m f t := by
  simp [cyc, neg_modByMonic]

theorem cyc_sub (m : ℕ) (f g : ℤ[X]) (t : ℕ) : cyc m (f - g) t = cyc m f t - cyc m g t := by
  simp [cyc, sub_modByMonic]

theorem cyc_finset_sum (m : ℕ) {ι : Type*} (s : Finset ι) (f : ι → ℤ[X]) (t : ℕ) :
    cyc m (∑ i ∈ s, f i) t = ∑ i ∈ s, cyc m (f i) t := by
  have : (∑ i ∈ s, f i) %ₘ (X ^ m - 1) = ∑ i ∈ s, (f i %ₘ (X ^ m - 1)) :=
    map_sum (modByMonicHom (X ^ m - 1)) f s
  simp [cyc, this]

/-- `x^m - 1` 的倍数在 `R` 中为零。 -/
theorem cyc_of_dvd {m : ℕ} (hm : 0 < m) {f : ℤ[X]} (h : X ^ m - 1 ∣ f) (t : ℕ) : cyc m f t = 0 := by
  simp [cyc, (modByMonic_eq_zero_iff_dvd (monic_X_pow_sub_one hm)).mpr h]

/-- 次数 `< m` 的多项式就是自己的代表元。 -/
theorem cyc_of_natDegree_lt {m : ℕ} (hm : 0 < m) {f : ℤ[X]} (hf : f.natDegree < m) {t : ℕ}
    (ht : t < m) : cyc m f t = f.coeff t := by
  have : f %ₘ (X ^ m - 1) = f := by
    rw [modByMonic_eq_self_iff (monic_X_pow_sub_one hm)]
    rw [degree_eq_natDegree (monic_X_pow_sub_one hm).ne_zero, natDegree_X_pow_sub_one]
    exact (degree_le_natDegree).trans_lt (by exact_mod_cast hf)
  simp [cyc, this, Nat.mod_eq_of_lt ht]

/-- 单项式：`cyc m (a x^k) t = a`（`k ≡ t mod m`）或 `0`。 -/
theorem cyc_C_mul_X_pow {m : ℕ} (hm : 0 < m) (a : ℤ) (k t : ℕ) :
    cyc m (C a * X ^ k) t = if k % m = t % m then a else 0 := by
  have hdvd : X ^ m - 1 ∣ C a * X ^ k - C a * X ^ (k % m) := by
    have hk : (X : ℤ[X]) ^ k = X ^ (k % m) * (X ^ m) ^ (k / m) := by
      rw [← pow_mul, ← pow_add, Nat.mod_add_div]
    have : C a * X ^ k - C a * X ^ (k % m) =
        C a * X ^ (k % m) * ((X ^ m) ^ (k / m) - 1 ^ (k / m)) := by
      rw [hk, one_pow]; ring
    rw [this]
    exact Dvd.dvd.mul_left (sub_dvd_pow_sub_pow _ _ _) _
  have hmod : (C a * X ^ k) %ₘ (X ^ m - 1) = C a * X ^ (k % m) := by
    rw [modByMonic_eq_of_dvd_sub (monic_X_pow_sub_one hm) hdvd,
      modByMonic_eq_self_iff (monic_X_pow_sub_one hm),
      degree_eq_natDegree (monic_X_pow_sub_one hm).ne_zero, natDegree_X_pow_sub_one]
    exact (degree_C_mul_X_pow_le _ _).trans_lt (by exact_mod_cast Nat.mod_lt k hm)
  simp only [cyc, hmod, coeff_C_mul_X_pow]
  by_cases h : k % m = t % m
  · rw [ite_eq_left h.symm, ite_eq_left h]
  · rw [ite_eq_right (Ne.symm h), ite_eq_right h]

/-- 乘以 `x^s` 是循环移位：`G'[t + s] = G[t]`。 -/
theorem cyc_X_pow_mul {m : ℕ} (hm : 0 < m) (s : ℕ) (f : ℤ[X]) (t : ℕ) :
    cyc m (X ^ s * f) (t + s) = cyc m f t := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => rw [mul_add, cyc_add, cyc_add, hf, hg]
  | monomial k a =>
    rw [← C_mul_X_pow_eq_monomial, show X ^ s * (C a * X ^ k) = C a * X ^ (k + s) by ring,
      cyc_C_mul_X_pow hm, cyc_C_mul_X_pow hm]
    have : (k + s) % m = (t + s) % m ↔ k % m = t % m :=
      ⟨fun h => Nat.ModEq.add_right_cancel' s h, fun h => Nat.ModEq.add_right s h⟩
    by_cases h : k % m = t % m
    · rw [ite_eq_left h, ite_eq_left (this.mpr h)]
    · rw [ite_eq_right h, ite_eq_right (mt this.mp h)]

/-- 论文中的 `U = (1 - x^m)/Φ_m`。 -/
def blockU (m : ℕ) : ℤ[X] := (1 - X ^ m) /ₘ cyclotomic m ℤ

theorem cyclotomic_mul_blockU (m : ℕ) : cyclotomic m ℤ * blockU m = 1 - X ^ m := by
  have h := modByMonic_add_div (1 - X ^ m : ℤ[X]) (q := cyclotomic m ℤ)
  have hdvd : cyclotomic m ℤ ∣ 1 - X ^ m := by
    rw [← neg_sub]; exact (cyclotomic.dvd_X_pow_sub_one m ℤ).neg_right
  rw [(modByMonic_eq_zero_iff_dvd (cyclotomic.monic m ℤ)).mpr hdvd, zero_add] at h
  exact h

theorem blockU_props {m : ℕ} (hm : 1 < m) :
    blockU m ≠ 0 ∧ (blockU m).natDegree = m - m.totient ∧ (blockU m).coeff 0 = 1 := by
  obtain ⟨U, hU, hdeg, h0, -⟩ := exists_U hm
  have hUeq : blockU m = U :=
    mul_left_cancel₀ (cyclotomic.monic m ℤ).ne_zero ((cyclotomic_mul_blockU m).trans hU.symm)
  rw [hUeq]
  refine ⟨fun h => by rw [h, coeff_zero] at h0; exact zero_ne_one h0, hdeg, h0⟩

/-- `U ∣ x^m - 1`。 -/
theorem blockU_dvd (m : ℕ) : blockU m ∣ X ^ m - 1 :=
  ⟨-cyclotomic m ℤ, by rw [mul_neg, mul_comm, cyclotomic_mul_blockU]; ring⟩

/-- 论文中的块 `G_i = U(x) P_i(x^p)`（在 `R` 中），`blk m p i t = G_i[t]`。 -/
def blk (m p i : ℕ) (t : ℕ) : ℤ :=
  cyc m (blockU m * expand ℤ p (psum (cyclotomic m ℤ) i)) t

/-- (5.2) 的一个方向：`U·A ≡ U·B (mod x^m - 1)` 推出 `Φ_m ∣ A - B`。 -/
theorem cyclotomic_dvd_of_blockU_mul {m : ℕ} (hm : 1 < m) {A B : ℤ[X]}
    (h : X ^ m - 1 ∣ blockU m * A - blockU m * B) : cyclotomic m ℤ ∣ A - B := by
  obtain ⟨q, hq⟩ := h
  have hU0 := (blockU_props hm).1
  have : blockU m * (A - B) = blockU m * (-cyclotomic m ℤ * q) := by
    rw [mul_sub, hq, ← mul_assoc, mul_neg, mul_comm (blockU m), cyclotomic_mul_blockU]; ring
  rw [mul_left_cancel₀ hU0 this]
  exact ⟨-q, by ring⟩

theorem aeval_eq_zero_of_cyclotomic_dvd {m : ℕ} (hm : 0 < m) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m)
    {f : ℤ[X]} (h : cyclotomic m ℤ ∣ f) : aeval ζ f = 0 := by
  obtain ⟨g, rfl⟩ := h
  rw [map_mul, aeval_cyclotomic_eq_zero hm hζ, zero_mul]

/-- **窗口引理**：若 `G = U·A` 在剩余类 `t, t+1, …, t+ℓ-1` 处为零（`φ(m) - 1 ≤ ℓ ≤ m`），
则存在 `s`（使 `t + s ≡ m - ℓ`）和整数 `c`，使 `Φ_m ∣ x^s A - c`；`ℓ ≥ φ(m)` 时 `c = 0`。
证明：把零段旋转到最高的 `ℓ` 个位置，代表元被 `U` 整除、次数 `< m - ℓ ≤ deg U + 1`。 -/
theorem window_dvd {m : ℕ} (hm : 1 < m) (A : ℤ[X]) {t ℓ : ℕ} (hℓ : m.totient - 1 ≤ ℓ)
    (hℓ1 : 1 ≤ ℓ) (hℓm : ℓ ≤ m) (hz : ∀ u < ℓ, cyc m (blockU m * A) (t + u) = 0) :
    ∃ s c, (t + s) % m = m - ℓ ∧ cyclotomic m ℤ ∣ X ^ s * A - C c ∧ (m.totient ≤ ℓ → c = 0) := by
  have hm0 : 0 < m := by omega
  obtain ⟨hU0, hUdeg, -⟩ := blockU_props hm
  have hd : m.totient < m := Nat.totient_lt m hm
  have hdpos : 0 < m.totient := Nat.totient_pos.mpr hm0
  -- 选 `s` 使 `t + s ≡ m - ℓ`
  obtain ⟨s, hs⟩ : ∃ s, (t + s) % m = m - ℓ := by
    have h1 : t + 1 ≤ m * (t + 1) := Nat.le_mul_of_pos_left _ hm0
    refine ⟨(m - ℓ) + m * (t + 1) - t, ?_⟩
    have : t + ((m - ℓ) + m * (t + 1) - t) = (m - ℓ) + m * (t + 1) := by omega
    rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  have hmod : t + s ≡ m - ℓ [MOD m] := by
    unfold Nat.ModEq; rw [hs, Nat.mod_eq_of_lt (by omega)]
  set R := (X ^ s * (blockU m * A)) %ₘ (X ^ m - 1) with hR
  -- `R` 的高位系数为零
  have hRhigh : ∀ k, m - ℓ ≤ k → R.coeff k = 0 := by
    intro k hk
    rcases Nat.lt_or_ge k m with hkm | hkm
    · obtain ⟨u, rfl⟩ : ∃ u, k = m - ℓ + u := ⟨k - (m - ℓ), by omega⟩
      have hu : u < ℓ := by omega
      have h1 : cyc m (X ^ s * (blockU m * A)) (t + u + s) = 0 := by
        rw [cyc_X_pow_mul hm0, hz u hu]
      have h2 : (t + u + s) % m = (m - ℓ + u) % m := by
        rw [show t + u + s = t + s + u by ring]
        exact Nat.ModEq.add_right u hmod
      rw [cyc_congr _ h2] at h1
      rw [hR]
      simpa [cyc, Nat.mod_eq_of_lt hkm] using h1
    · rw [hR]
      apply coeff_eq_zero_of_natDegree_lt
      have := natDegree_modByMonic_lt (X ^ s * (blockU m * A)) (monic_X_pow_sub_one hm0)
        (by
          intro h
          have := congrArg natDegree h
          rw [natDegree_X_pow_sub_one, natDegree_one] at this
          omega)
      rw [natDegree_X_pow_sub_one] at this
      omega
  -- `U ∣ R`
  have hUR : blockU m ∣ R := by
    rw [hR, modByMonic_eq_sub_mul_div _ _]
    exact dvd_sub (Dvd.dvd.mul_left (dvd_mul_right _ _) _) (Dvd.dvd.mul_right (blockU_dvd m) _)
  obtain ⟨q, hq⟩ := hUR
  -- `q` 是常数 `c`；`ℓ ≥ d` 时 `q = 0`
  have hqc : q = C (q.coeff 0) ∧ (m.totient ≤ ℓ → q = 0) := by
    by_cases hq0 : q = 0
    · rw [hq0]; simp
    · have hRdeg : R.natDegree = (m - m.totient) + q.natDegree := by
        rw [hq, natDegree_mul hU0 hq0, hUdeg]
      have hR0 : R ≠ 0 := by rw [hq]; exact mul_ne_zero hU0 hq0
      have hlead : R.coeff R.natDegree ≠ 0 := leadingCoeff_ne_zero.mpr hR0
      have hlt : R.natDegree < m - ℓ := by
        by_contra hcon
        exact hlead (hRhigh _ (by omega))
      refine ⟨eq_C_of_natDegree_eq_zero (by omega), fun h => absurd hlt (by omega)⟩
  refine ⟨s, q.coeff 0, hs, ?_, fun h => by rw [hqc.2 h, coeff_zero]⟩
  apply cyclotomic_dvd_of_blockU_mul hm
  have h1 := modByMonic_add_div (X ^ s * (blockU m * A)) (q := X ^ m - 1)
  rw [← hR, hq, hqc.1] at h1
  refine ⟨(X ^ s * (blockU m * A)) /ₘ (X ^ m - 1), ?_⟩
  linear_combination -h1

/-- `P_0 = 1`（`m > 1`）。 -/
theorem psum_zero_eq_one {m : ℕ} (hm : 1 < m) : psum (cyclotomic m ℤ) 0 = 1 := by
  simp [psum, cyclotomic_coeff_zero ℤ hm]

/-- `P_{d-1} = Φ_m - x^d`。 -/
theorem psum_totient_sub_one {m : ℕ} (hm : 0 < m) :
    psum (cyclotomic m ℤ) (m.totient - 1) = cyclotomic m ℤ - X ^ m.totient := by
  have hd : 0 < m.totient := Nat.totient_pos.mpr hm
  ext k
  rw [coeff_psum, coeff_sub, coeff_X_pow]
  by_cases hk : k ≤ m.totient - 1
  · rw [ite_eq_left hk, ite_eq_right (by omega), sub_zero]
  · rw [ite_eq_right hk]
    by_cases hkd : k = m.totient
    · rw [ite_eq_left hkd, hkd, ← natDegree_cyclotomic m ℤ, (cyclotomic.monic m ℤ).coeff_natDegree,
        sub_self]
    · rw [ite_eq_right hkd, sub_zero, coeff_eq_zero_of_natDegree_lt]
      rw [natDegree_cyclotomic]; omega

/-- **Prop 5.1 / 5.2 的共同部分**（任意 `m > 1`、`p ∤ m`）：没有块含 `φ(m)` 个循环连续的零。 -/
theorem blk_no_long_window {m p : ℕ} (hp : p.Prime) (hpm : ¬ p ∣ m) (hm : 1 < m) {i : ℕ}
    (hi : i < m.totient) (t : ℕ) : ¬ ∀ u < m.totient, blk m p i (t + u) = 0 := by
  intro hz
  have hm0 : 0 < m := by omega
  obtain ⟨s, c, -, hdvd, hc⟩ :=
    window_dvd hm (expand ℤ p (psum (cyclotomic m ℤ) i)) (by omega)
      (Nat.totient_pos.mpr hm0) (Nat.totient_le m) hz
  rw [hc le_rfl, C_0, sub_zero] at hdvd
  obtain ⟨ζ, hζ⟩ : ∃ ζ : ℂ, IsPrimitiveRoot ζ m := ⟨_, Complex.isPrimitiveRoot_exp m hm0.ne'⟩
  have h := aeval_eq_zero_of_cyclotomic_dvd hm0 hζ hdvd
  rw [map_mul, map_pow, aeval_X, expand_aeval] at h
  have hη : IsPrimitiveRoot (ζ ^ p) m :=
    hζ.pow_of_coprime p ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpm)
  refine aeval_ne_zero_of_natDegree_lt hm0 hη ?_ ((natDegree_psum_le _ _).trans_lt hi)
    ((mul_eq_zero.mp h).resolve_left (pow_ne_zero _ (hζ.ne_zero hm0.ne')))
  intro h0
  have := congrArg (fun f => f.coeff 0) h0
  simp only [coeff_psum, zero_le, ite_true, coeff_zero] at this
  exact coeff_zero_cyclotomic_ne_zero hm0 this

/-- 块 `G_0 = U`。 -/
theorem blk_zero {m p : ℕ} (hm : 1 < m) (t : ℕ) : blk m p 0 t = cyc m (blockU m) t := by
  simp [blk, psum_zero_eq_one hm]

/-- 块 `G_{d-1} ≡ -x^{dp} U`。 -/
theorem blk_last {m p : ℕ} (hp : p.Prime) (hpm : ¬ p ∣ m) (hm : 1 < m) (t : ℕ) :
    blk m p (m.totient - 1) (t + m.totient * p) = -cyc m (blockU m) t := by
  have hm0 : 0 < m := by omega
  unfold blk
  rw [psum_totient_sub_one hm0, map_sub, cyclotomic_expand_eq_cyclotomic_mul hp hpm, mul_sub,
    cyc_sub, cyc_of_dvd hm0, zero_sub, map_pow, expand_X, ← pow_mul, mul_comm (blockU m),
    mul_comm p, cyc_X_pow_mul hm0]
  refine ⟨-cyclotomic (m * p) ℤ, ?_⟩
  rw [show blockU m * (cyclotomic (m * p) ℤ * cyclotomic m ℤ) =
    cyclotomic (m * p) ℤ * (cyclotomic m ℤ * blockU m) by ring, cyclotomic_mul_blockU]
  ring

/-- `U` 在剩余类 `m - d + 1, …, m - 1` 处为零（`deg U = m - d`）。 -/
theorem blockU_window {m : ℕ} (hm : 1 < m) {u : ℕ} (hu : u < m.totient - 1) :
    cyc m (blockU m) (m - m.totient + 1 + u) = 0 := by
  obtain ⟨-, hdeg, -⟩ := blockU_props hm
  have hd : m.totient < m := Nat.totient_lt m hm
  rw [cyc_of_natDegree_lt (by omega) (by omega) (by omega)]
  exact coeff_eq_zero_of_natDegree_lt (by omega)

theorem cyc_C_mul (m : ℕ) (a : ℤ) (f : ℤ[X]) (t : ℕ) : cyc m (C a * f) t = a * cyc m f t := by
  have : (C a * f) %ₘ (X ^ m - 1) = C a * (f %ₘ (X ^ m - 1)) := by
    rw [← smul_eq_C_mul, ← smul_eq_C_mul, smul_modByMonic]
  unfold cyc
  rw [this, coeff_C_mul]

/-- 由窗口得到的整除关系在本原根处的形式：`ζ^s A(ζ) = c`。 -/
theorem aeval_of_window {m : ℕ} (hm : 0 < m) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m) {A : ℤ[X]}
    {s : ℕ} {c : ℤ} (h : cyclotomic m ℤ ∣ X ^ s * A - C c) : ζ ^ s * aeval ζ A = c := by
  have := aeval_eq_zero_of_cyclotomic_dvd hm hζ h
  rw [map_sub, map_mul, map_pow, aeval_X, aeval_C, algebraMap_int_eq, eq_intCast] at this
  linear_combination this

/-! ### 式 (5.1)：`Φ_{mp}` 的系数由块读出 -/

/-- `deg W < t + m` 时，`[x^t](W · ∑_{h ≤ t} x^{hm}) = W` 在剩余类 `t` 处的循环系数。 -/
theorem coeff_mul_geom_eq_cyc {m : ℕ} (hm : 0 < m) {W : ℤ[X]} {t : ℕ}
    (hW : W.natDegree < t + m) :
    (W * ∑ h ∈ range (t + 1), (X ^ m) ^ h).coeff t = cyc m W t := by
  conv_lhs => rw [as_sum_range_C_mul_X_pow' W hW]
  conv_rhs => rw [as_sum_range_C_mul_X_pow' W hW]
  rw [cyc_finset_sum, Finset.sum_mul, finsetSum_coeff]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mem_range] at hk
  rw [cyc_C_mul_X_pow hm, mul_assoc, coeff_C_mul, Finset.mul_sum, finsetSum_coeff]
  simp only [← pow_mul, ← pow_add, coeff_X_pow]
  by_cases hkt : k % m = t % m
  · rw [ite_eq_left hkt]
    have hkle : k ≤ t := by
      by_contra hcon
      have h1 : (k - t) % m = 0 := Nat.sub_mod_eq_zero_of_mod_eq hkt
      have h2 : 0 < k - t := by omega
      have h3 : k - t < m := by omega
      rw [Nat.mod_eq_of_lt h3] at h1
      omega
    obtain ⟨h₀, hh₀⟩ : m ∣ t - k := Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq hkt.symm)
    have hh₀N : h₀ < t + 1 := by
      have : h₀ ≤ m * h₀ := Nat.le_mul_of_pos_left _ hm
      omega
    rw [Finset.sum_eq_single h₀]
    · rw [ite_eq_left (by omega), mul_one]
    · intro h _ hne
      rw [ite_eq_right]
      intro heq
      apply hne
      apply Nat.eq_of_mul_eq_mul_left hm
      omega
    · intro h; exact absurd (Finset.mem_range.mpr hh₀N) h
  · rw [ite_eq_right hkt]
    apply mul_eq_zero_of_right
    apply Finset.sum_eq_zero
    intro h _
    rw [ite_eq_right]
    intro heq
    apply hkt
    rw [heq, Nat.add_mul_mod_self_left]

/-- **(5.1) 的 `w = t` 情形**：`[x^t]Φ_{mp} = G_{⌊t/p⌋}[t]`。 -/
theorem coeff_eq_blk_self {m p : ℕ} (hp : p.Prime) (hpm : ¬ p ∣ m) (hm : 1 < m) (t : ℕ) :
    (cyclotomic (m * p) ℤ).coeff t = blk m p (t / p) t := by
  have hm0 : 0 < m := by omega
  obtain ⟨hU0, hUdeg, -⟩ := blockU_props hm
  have hd : 0 < m.totient := Nat.totient_pos.mpr hm0
  set W := blockU m * expand ℤ p (psum (cyclotomic m ℤ) (t / p)) with hW
  have hWdeg : W.natDegree < t + m := by
    rw [hW]
    have h1 := natDegree_mul_le (p := blockU m) (q := expand ℤ p (psum (cyclotomic m ℤ) (t / p)))
    rw [natDegree_expand] at h1
    have h2 : (psum (cyclotomic m ℤ) (t / p)).natDegree * p ≤ t / p * p :=
      Nat.mul_le_mul_right p (natDegree_psum_le _ _)
    have h3 : t / p * p ≤ t := Nat.div_mul_le_self t p
    omega
  unfold blk
  rw [← hW, ← coeff_mul_geom_eq_cyc hm0 hWdeg]
  -- `x^{t+1} ∣ Φ_{mp} - W · ∑ x^{hm}`
  have hmain : X ^ (t + 1) ∣ cyclotomic m ℤ *
      (cyclotomic (m * p) ℤ - W * ∑ h ∈ range (t + 1), (X ^ m) ^ h) := by
    have heq : cyclotomic m ℤ * (cyclotomic (m * p) ℤ - W * ∑ h ∈ range (t + 1), (X ^ m) ^ h) =
        expand ℤ p (cyclotomic m ℤ - psum (cyclotomic m ℤ) (t / p)) +
          (X ^ m) ^ (t + 1) * expand ℤ p (psum (cyclotomic m ℤ) (t / p)) := by
      rw [hW, map_sub, cyclotomic_expand_eq_cyclotomic_mul hp hpm]
      have := cyclotomic_mul_blockU m
      have hg := mul_neg_geom_sum (X ^ m : ℤ[X]) (t + 1)
      linear_combination (-(expand ℤ p) (psum (cyclotomic m ℤ) (t / p)) *
        ∑ h ∈ range (t + 1), (X ^ m) ^ h) * this -
        (expand ℤ p) (psum (cyclotomic m ℤ) (t / p)) * hg
    rw [heq]
    apply dvd_add
    · rw [X_pow_dvd_iff]
      intro k hk
      rw [coeff_expand hp.pos, coeff_sub, coeff_psum]
      split_ifs with h1 h2
      · ring
      · exfalso; exact h2 (Nat.div_le_div_right (by omega))
      · rfl
    · rw [← pow_mul]
      exact Dvd.dvd.mul_right (pow_dvd_pow X (by nlinarith)) _
  have hX : ¬ X ∣ cyclotomic m ℤ := by
    rw [X_dvd_iff]; exact coeff_zero_cyclotomic_ne_zero hm0
  have h := prime_X.pow_dvd_of_dvd_mul_left (t + 1) hX hmain
  rw [X_pow_dvd_iff] at h
  have := h t (by omega)
  rwa [coeff_sub, sub_eq_zero] at this

/-- **式 (5.1)**：`t ≤ w ≤ t + d - 1` 时 `[x^t]Φ_{mp} = G_{⌊w/p⌋}[t]`。 -/
theorem coeff_eq_blk {m p : ℕ} (hp : p.Prime) (hpm : ¬ p ∣ m) (hm : 1 < m) {t w : ℕ}
    (htw : t ≤ w) (hwt : w ≤ t + (m.totient - 1)) :
    (cyclotomic (m * p) ℤ).coeff t = blk m p (w / p) t := by
  have hm0 : 0 < m := by omega
  obtain ⟨-, hUdeg, -⟩ := blockU_props hm
  have hdm : m.totient < m := Nat.totient_lt m hm
  rw [coeff_eq_blk_self hp hpm hm]
  have hle : t / p + 1 ≤ w / p + 1 := by have := Nat.div_le_div_right (c := p) htw; omega
  -- `P_{⌊w/p⌋} = P_{⌊t/p⌋} + ∑_{⌊t/p⌋ < j ≤ ⌊w/p⌋} u_j x^j`
  have hsplit : psum (cyclotomic m ℤ) (w / p) = psum (cyclotomic m ℤ) (t / p) +
      ∑ j ∈ Finset.Ico (t / p + 1) (w / p + 1), monomial j ((cyclotomic m ℤ).coeff j) := by
    unfold psum
    rw [Finset.sum_range_add_sum_Ico _ hle]
  unfold blk
  rw [hsplit, map_add, mul_add, cyc_add, map_sum, Finset.mul_sum, cyc_finset_sum]
  have hzero : ∀ j ∈ Finset.Ico (t / p + 1) (w / p + 1),
      cyc m (blockU m * expand ℤ p (monomial j ((cyclotomic m ℤ).coeff j))) t = 0 := by
    intro j hj
    rw [Finset.mem_Ico] at hj
    have hjp1 : t < j * p := by
      have := Nat.lt_div_mul_add (a := t) hp.pos
      have : (t / p + 1) * p ≤ j * p := Nat.mul_le_mul_right p (by omega)
      nlinarith
    have hjp2 : j * p ≤ w := by
      have : j ≤ w / p := by omega
      exact (Nat.mul_le_mul_right p this).trans (Nat.div_mul_le_self w p)
    rw [expand_monomial, ← C_mul_X_pow_eq_monomial, mul_left_comm, cyc_C_mul, mul_comm (blockU m)]
    have hrot : cyc m (X ^ (j * p) * blockU m) t = cyc m (X ^ (j * p) * blockU m)
        ((t + m - j * p) + j * p) := cyc_congr _ (by
          rw [show t + m - j * p + j * p = t + m by omega, Nat.add_mod_right])
    rw [hrot, cyc_X_pow_mul hm0, cyc_of_natDegree_lt hm0 (by omega) (by omega),
      coeff_eq_zero_of_natDegree_lt (p := blockU m) (by omega), mul_zero]
  rw [Finset.sum_eq_zero hzero, add_zero]

/-! ### Prop 5.1：`m` 奇且无平方因子 -/

/-- `G_0` 中长为 `d - 1` 的零段恰好起于剩余类 `m - d + 1`（即止于 `-1`）。 -/
theorem blk_zero_window_iff {m p : ℕ} (hm : 1 < m) (hodd : Odd m) (t : ℕ) :
    (∀ u < m.totient - 1, blk m p 0 (t + u) = 0) ↔ t ≡ m - m.totient + 1 [MOD m] := by
  have hm0 : 0 < m := by omega
  have hd2 := two_le_totient_of_odd hm hodd
  have hdm : m.totient < m := Nat.totient_lt m hm
  constructor
  · intro hz
    have hz' : ∀ u < m.totient - 1, cyc m (blockU m * expand ℤ p (psum (cyclotomic m ℤ) 0))
        (t + u) = 0 := hz
    obtain ⟨s, c, hs, hdvd, -⟩ := window_dvd hm _ le_rfl (by omega) (by omega) hz'
    obtain ⟨ζ, hζ⟩ : ∃ ζ : ℂ, IsPrimitiveRoot ζ m := ⟨_, Complex.isPrimitiveRoot_exp m hm0.ne'⟩
    have h := aeval_of_window hm0 hζ hdvd
    rw [psum_zero_eq_one hm, map_one, map_one, mul_one] at h
    obtain ⟨-, k, hk⟩ := eq_one_of_intCast_eq_pow hodd hζ h.symm
    unfold Nat.ModEq
    rw [hk, Nat.add_mul_mod_self_left] at hs
    rw [hs, Nat.mod_eq_of_lt (by omega : m - m.totient + 1 < m)]
    omega
  · intro ht u hu
    rw [blk_zero hm, cyc_congr _ (Nat.ModEq.add_right u ht), blockU_window hm hu]

/-- `G_{d-1}` 中长为 `d - 1` 的零段恰好起于剩余类 `m - d + 1 + dp`（即止于 `dp - 1`）。 -/
theorem blk_last_window_iff {m p : ℕ} (hp : p.Prime) (hpm : ¬ p ∣ m) (hm : 1 < m) (hodd : Odd m)
    (t : ℕ) :
    (∀ u < m.totient - 1, blk m p (m.totient - 1) (t + u) = 0) ↔
      t ≡ m - m.totient + 1 + m.totient * p [MOD m] := by
  have hm0 : 0 < m := by omega
  have hd2 := two_le_totient_of_odd hm hodd
  have hdm : m.totient < m := Nat.totient_lt m hm
  constructor
  · intro hz
    have hz' : ∀ u < m.totient - 1, cyc m (blockU m * expand ℤ p
        (psum (cyclotomic m ℤ) (m.totient - 1))) (t + u) = 0 := hz
    obtain ⟨s, c, hs, hdvd, -⟩ := window_dvd hm _ le_rfl (by omega) (by omega) hz'
    obtain ⟨ζ, hζ⟩ : ∃ ζ : ℂ, IsPrimitiveRoot ζ m := ⟨_, Complex.isPrimitiveRoot_exp m hm0.ne'⟩
    have hη : IsPrimitiveRoot (ζ ^ p) m :=
      hζ.pow_of_coprime p ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpm)
    have h := aeval_of_window hm0 hζ hdvd
    rw [expand_aeval, aeval_psum_eq (i := m.totient - 1) (k := 0) hm (by omega) hη,
      psum_zero_eq_one hm, map_one, mul_one] at h
    have h' : ((-c : ℤ) : ℂ) = ζ ^ (s + m.totient * p) := by
      push_cast
      rw [pow_add, mul_comm m.totient p, pow_mul]
      linear_combination h
    obtain ⟨-, k, hk⟩ := eq_one_of_intCast_eq_pow hodd hζ h'
    -- `t + s ≡ m - d + 1`，`s + dp ≡ 0`
    unfold Nat.ModEq
    have e1 : (t + (s + m.totient * p)) % m = t % m := by rw [hk, Nat.add_mul_mod_self_left]
    have e2 : (t + (s + m.totient * p)) % m = (m - (m.totient - 1) + m.totient * p) % m := by
      rw [← add_assoc, Nat.add_mod, hs, ← Nat.mod_eq_of_lt (by omega : m - (m.totient - 1) < m),
        ← Nat.add_mod]
      congr 1
      rw [Nat.mod_eq_of_lt (by omega : m - (m.totient - 1) < m)]
    rw [← e1, e2]
    congr 1; omega
  · intro ht u hu
    have h1 : t + u ≡ m - m.totient + 1 + u + m.totient * p [MOD m] := by
      have := Nat.ModEq.add_right u ht
      rwa [show m - m.totient + 1 + m.totient * p + u = m - m.totient + 1 + u + m.totient * p by
        ring] at this
    unfold blk at *
    rw [cyc_congr _ h1]
    have := blk_last hp hpm hm (m - m.totient + 1 + u)
    unfold blk at this
    rw [this, blockU_window hm hu, neg_zero]

/-- **Prop 5.1**：`m > 1` 为奇的无平方因子数，`p ∤ m` 为素数，`d = φ(m)`，`G_i = U(x)P_i(x^p)`
（在 `ℤ[x]/(x^m - 1)` 中）。
(a) 没有 `G_i`（`i < d`）含 `d` 个循环连续的零；
(b) 含 `d - 1` 个循环连续零的 `G_i` 恰为 `i = 0` 与 `i = d - 1`；
(c) 每个周期中这样的零段在 `G_0` 中恰有一段，起于 `m - d + 1`（止于 `-1`），
在 `G_{d-1}` 中恰有一段，起于 `m - d + 1 + dp`（止于 `dp - 1`）。 -/
theorem prop_5_1 {m p : ℕ} (hp : p.Prime) (hpm : ¬ p ∣ m) (hm : 1 < m) (hodd : Odd m)
    (hsq : Squarefree m) :
    (∀ i < m.totient, ∀ t, ¬ ∀ u < m.totient, blk m p i (t + u) = 0) ∧
      (∀ i < m.totient, (∃ t, ∀ u < m.totient - 1, blk m p i (t + u) = 0) ↔
        (i = 0 ∨ i = m.totient - 1)) ∧
      (∀ t, (∀ u < m.totient - 1, blk m p 0 (t + u) = 0) ↔ t ≡ m - m.totient + 1 [MOD m]) ∧
      (∀ t, (∀ u < m.totient - 1, blk m p (m.totient - 1) (t + u) = 0) ↔
        t ≡ m - m.totient + 1 + m.totient * p [MOD m]) := by
  have hm0 : 0 < m := by omega
  have hd2 := two_le_totient_of_odd hm hodd
  refine ⟨fun i hi t => blk_no_long_window hp hpm hm hi t, fun i hi => ⟨?_, ?_⟩,
    blk_zero_window_iff hm hodd, blk_last_window_iff hp hpm hm hodd⟩
  · rintro ⟨t, hz⟩
    by_contra hcon
    push Not at hcon
    obtain ⟨s, c, -, hdvd, -⟩ := window_dvd hm _ le_rfl (by omega) (by
      have := Nat.totient_le m; omega) hz
    obtain ⟨ζ, hζ⟩ : ∃ ζ : ℂ, IsPrimitiveRoot ζ m := ⟨_, Complex.isPrimitiveRoot_exp m hm0.ne'⟩
    have hζ0 : ζ ≠ 0 := hζ.ne_zero hm0.ne'
    have hη : IsPrimitiveRoot (ζ ^ p) m :=
      hζ.pow_of_coprime p ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpm)
    have h1 := aeval_of_window hm0 hζ hdvd
    have h2 := aeval_of_window hm0 hζ.inv hdvd
    rw [expand_aeval] at h1 h2
    have hprod : aeval (ζ ^ p) (psum (cyclotomic m ℤ) i) *
        aeval (ζ ^ p)⁻¹ (psum (cyclotomic m ℤ) i) = ((c ^ 2 : ℤ) : ℂ) := by
      rw [← inv_pow]
      have i1 : (ζ ^ s)⁻¹ * ζ ^ s = 1 := inv_mul_cancel₀ (pow_ne_zero _ hζ0)
      have i2 : ζ⁻¹ ^ s * ζ ^ s = 1 := by rw [← mul_pow, inv_mul_cancel₀ hζ0, one_pow]
      have e1 : aeval (ζ ^ p) (psum (cyclotomic m ℤ) i) = c * (ζ ^ s)⁻¹ := by
        linear_combination (ζ ^ s)⁻¹ * h1 - aeval (ζ ^ p) (psum (cyclotomic m ℤ) i) * i1
      have e2 : aeval (ζ⁻¹ ^ p) (psum (cyclotomic m ℤ) i) = c * ζ ^ s := by
        linear_combination ζ ^ s * h2 - aeval (ζ⁻¹ ^ p) (psum (cyclotomic m ℤ) i) * i2
      rw [e1, e2, mul_mul_mul_comm, i1]
      push_cast
      ring
    exact psum_prod_ne hm hsq hη (by omega) (by omega) (c ^ 2) hprod
  · rintro (rfl | rfl)
    · exact ⟨m - m.totient + 1, (blk_zero_window_iff hm hodd _).mpr (Nat.ModEq.refl _)⟩
    · exact ⟨_, (blk_last_window_iff hp hpm hm hodd _).mpr (Nat.ModEq.refl _)⟩

/-! ### Prop 5.2：`m > 2` 为偶数 -/

theorem psum_expand (G : ℤ[X]) {h : ℕ} (hh : 0 < h) (i : ℕ) :
    psum (expand ℤ h G) i = expand ℤ h (psum G (i / h)) := by
  ext k
  rw [coeff_psum, coeff_expand hh, coeff_expand hh, coeff_psum]
  by_cases hk : h ∣ k
  · obtain ⟨q, rfl⟩ := hk
    rw [ite_eq_left (dvd_mul_right h q), ite_eq_left (dvd_mul_right h q),
      Nat.mul_div_cancel_left q hh]
    have : h * q ≤ i ↔ q ≤ i / h := by rw [mul_comm, Nat.le_div_iff_mul_le hh]
    by_cases hq : q ≤ i / h
    · rw [ite_eq_left (this.mpr hq), ite_eq_left hq]
    · rw [ite_eq_right (mt this.mp hq), ite_eq_right hq]
  · simp [hk]

theorem psum_comp_neg_X (G : ℤ[X]) (j : ℕ) :
    psum (G.comp (-X)) j = (psum G j).comp (-X) := by
  ext k
  rw [coeff_psum, coeff_comp_neg_X, coeff_comp_neg_X, coeff_psum]
  split_ifs <;> simp

theorem cyclotomic_eq_expand_rad {m : ℕ} (hm : 1 < m) :
    cyclotomic m ℤ = expand ℤ (m / rad m) (cyclotomic (rad m) ℤ) := by
  have hs1 := one_lt_rad hm
  have hmh : m = rad m * (m / rad m) := (Nat.mul_div_cancel' (rad_dvd m)).symm
  have hh : 0 < m / rad m := Nat.div_pos (Nat.le_of_dvd (by omega) (rad_dvd m)) (by omega)
  have hprim : ∀ q, q.Prime → q ∣ m / rad m → q ∣ rad m := fun q hq hqh =>
    prime_dvd_rad hq ((hqh.mul_left (rad m)).trans hmh.symm.dvd) (by omega)
  rw [expand_cyclotomic_of_prime_dvd _ hh hprim, ← hmh]

/-- `η` 是本原 `2r` 次单位根（`r` 奇）时，`-η` 是本原 `r` 次单位根。 -/
theorem isPrimitiveRoot_neg_of_two_mul {r : ℕ} (hodd : Odd r) {η : ℂ}
    (hη : IsPrimitiveRoot η (2 * r)) : IsPrimitiveRoot (-η) r := by
  have hr0 : 0 < r := hodd.pos
  have h1 : IsPrimitiveRoot (η ^ r) 2 := hη.pow (by omega) (by ring)
  have h2 : η ^ r = -1 := h1.eq_neg_one_of_two_right
  have h3 : IsPrimitiveRoot (η ^ 2) r := hη.pow (by omega) rfl
  obtain ⟨k, hk⟩ := hodd
  have hneg : -η = (η ^ 2) ^ (k + 1) := by
    rw [← pow_mul, show 2 * (k + 1) = r + 1 by omega, pow_succ, h2]; ring
  rw [hneg]
  apply h3.pow_of_coprime
  rw [hk, Nat.Coprime]
  rw [show 2 * k + 1 = k + (k + 1) by ring, Nat.gcd_add_self_right, Nat.gcd_comm,
    show k + 1 = 1 + k by ring, Nat.gcd_add_self_right, Nat.gcd_one_right]

/-- `m` 为偶数时 `Φ_m ∣ x^{m/2} + 1`。 -/
theorem cyclotomic_dvd_X_pow_half_add_one {m : ℕ} (hm : 0 < m) (heven : Even m) :
    cyclotomic m ℤ ∣ X ^ (m / 2) + 1 := by
  obtain ⟨ζ, hζ⟩ : ∃ ζ : ℂ, IsPrimitiveRoot ζ m := ⟨_, Complex.isPrimitiveRoot_exp m hm.ne'⟩
  have h1 : IsPrimitiveRoot (ζ ^ (m / 2)) 2 :=
    hζ.pow hm (by obtain ⟨k, hk⟩ := heven; omega)
  have h2 := h1.eq_neg_one_of_two_right
  have hroot : aeval ζ (X ^ (m / 2) + 1 : ℤ[X]) = 0 := by simp [h2]
  have := minpoly.isIntegrallyClosed_dvd (hζ.isIntegral hm) hroot
  rwa [← cyclotomic_eq_minpoly hζ hm] at this

/-- `x^{m/2} U ≡ -U`，即 `U[k + m/2] = -U[k]`。 -/
theorem cyc_blockU_add_half {m : ℕ} (hm : 1 < m) (heven : Even m) (k : ℕ) :
    cyc m (blockU m) (k + m / 2) = -cyc m (blockU m) k := by
  have hm0 : 0 < m := by omega
  obtain ⟨g, hg⟩ := cyclotomic_dvd_X_pow_half_add_one hm0 heven
  have hdvd : X ^ m - 1 ∣ X ^ (m / 2) * blockU m + blockU m := by
    refine ⟨-g, ?_⟩
    have := cyclotomic_mul_blockU m
    calc X ^ (m / 2) * blockU m + blockU m = (X ^ (m / 2) + 1) * blockU m := by ring
      _ = (cyclotomic m ℤ * blockU m) * g := by rw [hg]; ring
      _ = (X ^ m - 1) * -g := by rw [this]; ring
  have h1 := cyc_of_dvd hm0 hdvd (k + m / 2)
  rw [cyc_add, cyc_X_pow_mul hm0] at h1
  linarith

/-- 若整数 `c = ζ^s`（`ζ` 为本原 `m` 次根），则 `m ∣ 2s`。 -/
theorem dvd_two_mul_of_intCast_eq_pow {m : ℕ} (hm : 0 < m) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m)
    {c : ℤ} {s : ℕ} (h : (c : ℂ) = ζ ^ s) : m ∣ 2 * s := by
  have hcm : c ^ m = 1 := by
    have : ((c ^ m : ℤ) : ℂ) = 1 := by
      rw [Int.cast_pow, h, ← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
    exact_mod_cast this
  have hc2 : c ^ 2 = 1 := by
    have h1 : |c| ^ m = 1 := by rw [← abs_pow, hcm, abs_one]
    have h2 : |c| = 1 := (pow_eq_one_iff_of_nonneg (abs_nonneg c) hm.ne').mp h1
    rw [← sq_abs, h2, one_pow]
  apply hζ.dvd_of_pow_eq_one
  rw [mul_comm, pow_mul, ← h]
  exact_mod_cast hc2

theorem modEq_of_window {m t s a s' : ℕ} (h1 : (t + s) % m = a % m) (h2 : (s + s') % m = 0) :
    t ≡ a + s' [MOD m] := by
  have e1 : t + s + s' ≡ a + s' [MOD m] := Nat.ModEq.add_right s' h1
  have e2 : t + (s + s') ≡ t + 0 [MOD m] :=
    Nat.ModEq.add_left t (by unfold Nat.ModEq; rw [Nat.zero_mod]; exact h2)
  rw [add_zero, ← add_assoc] at e2
  exact e2.symm.trans e1

/-- `m` 为偶数、`t + s ≡ a`、`m ∣ 2s`：`t ≡ a` 或 `t ≡ a + m/2`。 -/
theorem residues_of_dvd {m t s a : ℕ} (heven : Even m) (hs : (t + s) % m = a % m)
    (hdvd : m ∣ 2 * s) : t ≡ a [MOD m] ∨ t ≡ a + m / 2 [MOD m] := by
  obtain ⟨L, hL⟩ := heven
  have hL2 : m / 2 = L := by omega
  rw [hL2]
  have hLs : L ∣ s := by
    rw [hL, show L + L = 2 * L by ring] at hdvd
    exact Nat.dvd_of_mul_dvd_mul_left (by norm_num) hdvd
  obtain ⟨k, hk⟩ := hLs
  rcases Nat.even_or_odd k with ⟨q, hq⟩ | ⟨q, hq⟩
  · left
    have := modEq_of_window (s' := 0) hs (by
      rw [add_zero, hk, hq, show L * (q + q) = (L + L) * q by ring, ← hL, Nat.mul_mod_right])
    rwa [add_zero] at this
  · right
    exact modEq_of_window hs (by
      rw [hk, hq, show L * (2 * q + 1) + L = (L + L) * (q + 1) by ring, ← hL, Nat.mul_mod_right])

/-- `Φ_m` 的系数只在 `h = m / rad(m)` 的倍数处非零。 -/
theorem coeff_cyclotomic_eq_zero_of_not_dvd {m : ℕ} (hm : 1 < m) {j : ℕ} (hj : ¬ m / rad m ∣ j) :
    (cyclotomic m ℤ).coeff j = 0 := by
  have hs1 := one_lt_rad hm
  have hh : 0 < m / rad m := Nat.div_pos (Nat.le_of_dvd (by omega) (rad_dvd m)) (by omega)
  rw [cyclotomic_eq_expand_rad hm, coeff_expand hh, ite_eq_right hj]

/-- `i < h` 时 `P_i = 1`。 -/
theorem psum_eq_one_of_lt {m : ℕ} (hm : 1 < m) {i : ℕ} (hi : i < m / rad m) :
    psum (cyclotomic m ℤ) i = 1 := by
  ext k
  rw [coeff_psum, coeff_one]
  by_cases hk0 : k = 0
  · subst hk0; simp [cyclotomic_coeff_zero ℤ hm]
  · rw [ite_eq_right hk0]
    split_ifs with hk
    · exact coeff_cyclotomic_eq_zero_of_not_dvd hm (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
    · rfl

/-- `d - h ≤ i < d` 时 `P_i = Φ_m - x^d`。 -/
theorem psum_eq_last {m : ℕ} (hm : 1 < m) (hdh : m / rad m ∣ m.totient) {i : ℕ}
    (hi1 : m.totient - m / rad m ≤ i) (hi2 : i < m.totient) :
    psum (cyclotomic m ℤ) i = cyclotomic m ℤ - X ^ m.totient := by
  have hm0 : 0 < m := by omega
  rw [← psum_totient_sub_one hm0]
  ext k
  rw [coeff_psum, coeff_psum]
  by_cases hk : k ≤ i
  · rw [ite_eq_left hk, ite_eq_left (by omega)]
  · rw [ite_eq_right hk]
    split_ifs with hk'
    · symm
      apply coeff_cyclotomic_eq_zero_of_not_dvd hm
      rintro ⟨a, rfl⟩
      obtain ⟨b, hb⟩ := hdh
      have hh : 0 < m / rad m := Nat.pos_of_ne_zero (by rintro h0; rw [h0, zero_mul] at hb; omega)
      have h1 : m / rad m * a < m / rad m * b := by omega
      have h2 : m / rad m * (b - 1) < m / rad m * a := by
        rw [Nat.mul_sub, mul_one]; omega
      have := Nat.lt_of_mul_lt_mul_left h1
      have := Nat.lt_of_mul_lt_mul_left h2
      omega
    · rfl

/-- 偶数 `m` 的 `Φ_m = Φ_r(-x^h)`（`r > 1`）。 -/
theorem cyclotomic_even_eq {m : ℕ} (hm : 0 < m) (heven : Even m) (hr : 1 < oddRad m)
    (hrodd : Odd (oddRad m)) :
    cyclotomic m ℤ = expand ℤ (m / (2 * oddRad m)) ((cyclotomic (oddRad m) ℤ).comp (-X)) := by
  have hm1 : 1 < m := by obtain ⟨t, rfl⟩ := heven; omega
  rw [cyclotomic_eq_expand_rad hm1, rad_eq_two_mul_oddRad hm.ne' heven,
    cyclotomic_two_mul_of_odd hr hrodd]

/-- **Prop 5.2**：`m > 2` 为偶数，`p ∤ m` 为素数，`d = φ(m)`，`r = oddRad m`，`h = m/(2r)`，`L = m/2`。
(a) 没有 `G_i`（`i < d`）含 `d` 个循环连续的零；
(b) 含 `d - 1` 个循环连续零的 `G_i` 恰为 `0 ≤ i < h` 与 `d - h ≤ i < d`；
(c) 前一组中，这样的零段每个周期恰有两段，起于 `m - d + 1` 与 `m - d + 1 + L`（止于 `-1`、`L - 1`）；
(d) 后一组中起于 `m - d + 1 + dp` 与 `m - d + 1 + dp + L`（止于 `dp - 1`、`dp + L - 1`）。
`m` 是 2 的幂（`r = 1`）时 `h = d`，两组都是全部 `i`。 -/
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
  have hm1 : 1 < m := by omega
  have hm0 : 0 < m := by omega
  obtain ⟨hh, hmh, hrodd, hrsq, hpr, -, -, htot⟩ := even_setup hp hpm hm0 heven
  have hrad := rad_eq_two_mul_oddRad hm0.ne' heven
  have hd2 : 2 ≤ m.totient := by
    have := Nat.totient_even hm
    have := Nat.totient_pos.mpr hm0
    obtain ⟨k, hk⟩ := Nat.totient_even hm
    omega
  have hdm : m.totient < m := Nat.totient_lt m hm1
  have hhrad : m / rad m = m / (2 * oddRad m) := by rw [hrad]
  have hdh : m / rad m ∣ m.totient := by rw [hhrad, htot]; exact dvd_mul_left _ _
  obtain ⟨ζ, hζ⟩ : ∃ ζ : ℂ, IsPrimitiveRoot ζ m := ⟨_, Complex.isPrimitiveRoot_exp m hm0.ne'⟩
  have hζ0 : ζ ≠ 0 := hζ.ne_zero hm0.ne'
  have hη : IsPrimitiveRoot (ζ ^ p) m :=
    hζ.pow_of_coprime p ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpm)
  -- 块的值只依赖 `P_i`
  have hblk : ∀ i i', psum (cyclotomic m ℤ) i = psum (cyclotomic m ℤ) i' →
      ∀ t, blk m p i t = blk m p i' t := fun i i' h t => by unfold blk; rw [h]
  have hlow : ∀ i < m / (2 * oddRad m), ∀ t, blk m p i t = cyc m (blockU m) t := by
    intro i hi t
    rw [hblk i 0 (by rw [psum_eq_one_of_lt hm1 (by rw [hhrad]; exact hi),
      psum_zero_eq_one hm1]), blk_zero hm1]
  have hhigh : ∀ i, m.totient - m / (2 * oddRad m) ≤ i → i < m.totient → ∀ t,
      blk m p i t = blk m p (m.totient - 1) t := by
    intro i hi1 hi2 t
    exact hblk i _ (by rw [psum_eq_last hm1 hdh (by rw [hhrad]; exact hi1) hi2,
      psum_totient_sub_one hm0]) t
  -- (c)
  have hc : ∀ i < m / (2 * oddRad m), ∀ t, (∀ u < m.totient - 1, blk m p i (t + u) = 0) ↔
      (t ≡ m - m.totient + 1 [MOD m] ∨ t ≡ m - m.totient + 1 + m / 2 [MOD m]) := by
    intro i hi t
    simp only [hlow i hi]
    constructor
    · intro hz
      have hz' : ∀ u < m.totient - 1, cyc m (blockU m * 1) (t + u) = 0 := by
        simpa using hz
      obtain ⟨s, c, hs, hdvd, -⟩ := window_dvd hm1 1 le_rfl (by omega) (by omega) hz'
      have h := aeval_of_window hm0 hζ hdvd
      rw [map_one, mul_one] at h
      have := residues_of_dvd heven (a := m - (m.totient - 1))
        (by rw [hs, Nat.mod_eq_of_lt (by omega)]) (dvd_two_mul_of_intCast_eq_pow hm0 hζ h.symm)
      rwa [show m - (m.totient - 1) = m - m.totient + 1 by omega] at this
    · rintro (ht | ht) u hu
      · rw [cyc_congr _ (Nat.ModEq.add_right u ht), blockU_window hm1 hu]
      · have e : t + u ≡ m - m.totient + 1 + u + m / 2 [MOD m] := by
          have := Nat.ModEq.add_right u ht
          rwa [show m - m.totient + 1 + m / 2 + u = m - m.totient + 1 + u + m / 2 by ring] at this
        rw [cyc_congr _ e, cyc_blockU_add_half hm1 heven, blockU_window hm1 hu, neg_zero]
  -- (d)
  have hdd : ∀ i, m.totient - m / (2 * oddRad m) ≤ i → i < m.totient → ∀ t,
      (∀ u < m.totient - 1, blk m p i (t + u) = 0) ↔
        (t ≡ m - m.totient + 1 + m.totient * p [MOD m] ∨
          t ≡ m - m.totient + 1 + m.totient * p + m / 2 [MOD m]) := by
    intro i hi1 hi2 t
    simp only [hhigh i hi1 hi2]
    constructor
    · intro hz
      have hz' : ∀ u < m.totient - 1, cyc m (blockU m * expand ℤ p
          (psum (cyclotomic m ℤ) (m.totient - 1))) (t + u) = 0 := hz
      obtain ⟨s, c, hs, hdvd, -⟩ := window_dvd hm1 _ le_rfl (by omega) (by omega) hz'
      have h := aeval_of_window hm0 hζ hdvd
      rw [expand_aeval, aeval_psum_eq (i := m.totient - 1) (k := 0) hm1 (by omega) hη,
        psum_zero_eq_one hm1, map_one, mul_one] at h
      have h' : ((-c : ℤ) : ℂ) = ζ ^ (s + m.totient * p) := by
        push_cast
        rw [pow_add, mul_comm m.totient p, pow_mul]
        linear_combination h
      have hmod : t + s ≡ m - (m.totient - 1) [MOD m] := by
        unfold Nat.ModEq; rw [hs, Nat.mod_eq_of_lt (by omega)]
      have hs' : (t + (s + m.totient * p)) % m = (m - (m.totient - 1) + m.totient * p) % m := by
        rw [← add_assoc]; exact Nat.ModEq.add_right _ hmod
      have := residues_of_dvd heven hs' (dvd_two_mul_of_intCast_eq_pow hm0 hζ h')
      rwa [show m - (m.totient - 1) = m - m.totient + 1 by omega] at this
    · have key : ∀ k, blk m p (m.totient - 1) (k + m.totient * p) = -cyc m (blockU m) k :=
        blk_last hp hpm hm1
      rintro (ht | ht) u hu
      · have e : t + u ≡ m - m.totient + 1 + u + m.totient * p [MOD m] := by
          have := Nat.ModEq.add_right u ht
          rwa [show m - m.totient + 1 + m.totient * p + u =
            m - m.totient + 1 + u + m.totient * p by ring] at this
        unfold blk at key ⊢
        rw [cyc_congr _ e, key, blockU_window hm1 hu, neg_zero]
      · have e : t + u ≡ m - m.totient + 1 + u + m / 2 + m.totient * p [MOD m] := by
          have := Nat.ModEq.add_right u ht
          rwa [show m - m.totient + 1 + m.totient * p + m / 2 + u =
            m - m.totient + 1 + u + m / 2 + m.totient * p by ring] at this
        unfold blk at key ⊢
        rw [cyc_congr _ e, key, cyc_blockU_add_half hm1 heven, blockU_window hm1 hu, neg_zero,
          neg_zero]
  refine ⟨fun i hi t => blk_no_long_window hp hpm hm1 hi t, fun i hi => ⟨?_, ?_⟩, hc, hdd⟩
  · rintro ⟨t, hz⟩
    by_contra hcon
    push Not at hcon
    obtain ⟨hcon1, hcon2⟩ := hcon
    -- 此时 `r > 1`
    have hr1 : 1 < oddRad m := by
      by_contra hr
      have hr' : oddRad m = 1 := by have := hrodd.pos; omega
      rw [hr', Nat.totient_one, one_mul] at htot
      rw [hr'] at hcon1 hcon2
      omega
    obtain ⟨s, c, -, hdvd, -⟩ := window_dvd hm1 _ le_rfl (by omega) (by omega) hz
    have h1 := aeval_of_window hm0 hζ hdvd
    have h2 := aeval_of_window hm0 hζ.inv hdvd
    rw [expand_aeval] at h1 h2
    -- `P_i(y) = Q(-y^h)`，`Q` 是 `Φ_r` 的前 `⌊i/h⌋ + 1` 项
    have hP : ∀ y : ℂ, aeval y (psum (cyclotomic m ℤ) i) =
        aeval (-(y ^ (m / (2 * oddRad m)))) (psum (cyclotomic (oddRad m) ℤ)
          (i / (m / (2 * oddRad m)))) := by
      intro y
      rw [cyclotomic_even_eq hm0 heven hr1 hrodd, psum_expand _ hh, psum_comp_neg_X, expand_aeval,
        aeval_comp, map_neg, aeval_X]
    rw [hP] at h1 h2
    have hηr : IsPrimitiveRoot (-((ζ ^ p) ^ (m / (2 * oddRad m)))) (oddRad m) := by
      apply isPrimitiveRoot_neg_of_two_mul hrodd
      exact hη.pow hm0 (by rw [mul_comm]; exact hmh)
    have i1 : (ζ ^ s)⁻¹ * ζ ^ s = 1 := inv_mul_cancel₀ (pow_ne_zero _ hζ0)
    have i2 : ζ⁻¹ ^ s * ζ ^ s = 1 := by rw [← mul_pow, inv_mul_cancel₀ hζ0, one_pow]
    set Q := psum (cyclotomic (oddRad m) ℤ) (i / (m / (2 * oddRad m))) with hQ
    have e1 : aeval (-((ζ ^ p) ^ (m / (2 * oddRad m)))) Q = c * (ζ ^ s)⁻¹ := by
      linear_combination (ζ ^ s)⁻¹ * h1 - aeval (-((ζ ^ p) ^ (m / (2 * oddRad m)))) Q * i1
    have e2 : aeval (-(ζ⁻¹ ^ p) ^ (m / (2 * oddRad m))) Q = c * ζ ^ s := by
      linear_combination ζ ^ s * h2 - aeval (-(ζ⁻¹ ^ p) ^ (m / (2 * oddRad m))) Q * i2
    have hinv : (-(ζ⁻¹ ^ p) ^ (m / (2 * oddRad m))) =
        (-((ζ ^ p) ^ (m / (2 * oddRad m))))⁻¹ := by
      rw [inv_pow, inv_pow, neg_inv]
    rw [hinv] at e2
    have hprod : aeval (-((ζ ^ p) ^ (m / (2 * oddRad m)))) Q *
        aeval (-((ζ ^ p) ^ (m / (2 * oddRad m))))⁻¹ Q = ((c ^ 2 : ℤ) : ℂ) := by
      rw [e1, e2, mul_mul_mul_comm, i1]
      push_cast
      ring
    have hj1 : 1 ≤ i / (m / (2 * oddRad m)) := (Nat.le_div_iff_mul_le hh).mpr (by omega)
    have hj2 : i / (m / (2 * oddRad m)) + 2 ≤ (oddRad m).totient := by
      have : i / (m / (2 * oddRad m)) < (oddRad m).totient - 1 := by
        rw [Nat.div_lt_iff_lt_mul hh, Nat.sub_mul, one_mul, ← htot]
        omega
      omega
    exact psum_prod_ne hr1 hrsq hηr hj1 hj2 (c ^ 2) hprod
  · rintro (hi' | hi')
    · exact ⟨_, (hc i hi' _).mpr (Or.inl (Nat.ModEq.refl _))⟩
    · exact ⟨_, (hdd i hi' hi _).mpr (Or.inl (Nat.ModEq.refl _))⟩

/-! ## 论文中的例子（Example 3.1、Example 4.2，以及 Theorem 1.1 之后的例子） -/

theorem squarefree_105 : Squarefree 105 := by
  rw [show (105 : ℕ) = 3 * 5 * 7 by norm_num, Nat.squarefree_mul_iff, Nat.squarefree_mul_iff]
  exact ⟨by norm_num, ⟨by norm_num, (by norm_num : Nat.Prime 3).squarefree,
    (by norm_num : Nat.Prime 5).squarefree⟩, (by norm_num : Nat.Prime 7).squarefree⟩

theorem squarefree_15 : Squarefree 15 := by
  rw [show (15 : ℕ) = 3 * 5 by norm_num, Nat.squarefree_mul_iff]
  exact ⟨by norm_num, (by norm_num : Nat.Prime 3).squarefree,
    (by norm_num : Nat.Prime 5).squarefree⟩

theorem oddRad_30 : oddRad 30 = 15 := by
  unfold oddRad
  rw [show (30 : ℕ) = 2 * 3 * 5 by norm_num, Nat.primeFactors_mul (by norm_num) (by norm_num),
    Nat.primeFactors_mul (by norm_num) (by norm_num), (by norm_num : Nat.Prime 2).primeFactors,
    (by norm_num : Nat.Prime 3).primeFactors, (by norm_num : Nat.Prime 5).primeFactors]
  decide

theorem oddRad_60 : oddRad 60 = 15 := by
  unfold oddRad
  rw [show (60 : ℕ) = 2 ^ 2 * 3 * 5 by norm_num, Nat.primeFactors_mul (by norm_num) (by norm_num),
    Nat.primeFactors_mul (by norm_num) (by norm_num), Nat.primeFactors_pow _ (by norm_num),
    (by norm_num : Nat.Prime 2).primeFactors, (by norm_num : Nat.Prime 3).primeFactors,
    (by norm_num : Nat.Prime 5).primeFactors]
  decide

/-- **Example 3.1**：`m = 105 = 3·5·7`，`p = 211`。`d = 48`，`D = 10080`，`Q = 2`，四个最大间隙按顺序为
`(57, 105)`、`(162, 210)`、`(9870, 9918)`、`(9975, 10023)`。 -/
theorem example_3_1 :
    maxGap (cyclotomic (105 * 211) ℤ) = 48 ∧ numMaxGaps (cyclotomic (105 * 211) ℤ) = 4 ∧
      maxGaps 105 211 = {(57, 105), (162, 210), (9870, 9918), (9975, 10023)} := by
  have hp : Nat.Prime 211 := by norm_num
  have hpm : ¬ 211 ∣ 105 := by norm_num
  have hodd : Odd 105 := by decide
  have htot : Nat.totient 105 = 48 := by decide
  obtain ⟨h1, h2⟩ := theorem_1_1_ii hp hpm (by norm_num) hodd squarefree_105 (by norm_num)
  refine ⟨by rw [h1, htot], by rw [h2], ?_⟩
  ext ⟨a, b⟩
  simp only [maxGaps, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
    Prod.mk.injEq]
  rw [isGap_totient_iff hp hpm (by norm_num) hodd squarefree_105, htot]
  constructor
  · rintro ⟨j, hj1, hj2, h⟩
    have hj2' : j ≤ 2 := by omega
    interval_cases j <;> omega
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨1, by omega⟩
    · exact ⟨2, by omega⟩
    · exact ⟨2, by omega⟩
    · exact ⟨1, by omega⟩

/-- **Example 4.2（第一句）**：`m = 30`，`p = 17`：`r = 15`，`d = 8`，`D = 128`；最大间隙为
`(7, 15)` 与 `(113, 121)`，端点系数分别为 `(1, -1)` 与 `(-1, 1)`。 -/
theorem example_4_2_m30 :
    maxGap (cyclotomic (30 * 17) ℤ) = 8 ∧ maxGaps 30 17 = {(7, 15), (113, 121)} ∧
      (cyclotomic (30 * 17) ℤ).coeff 7 = 1 ∧ (cyclotomic (30 * 17) ℤ).coeff 15 = -1 ∧
      (cyclotomic (30 * 17) ℤ).coeff 113 = -1 ∧ (cyclotomic (30 * 17) ℤ).coeff 121 = 1 := by
  have hp : Nat.Prime 17 := by norm_num
  have hpm : ¬ 17 ∣ 30 := by norm_num
  have hev : Even 30 := by decide
  have htot : Nat.totient 30 = 8 := by decide
  have hr : 1 < oddRad 30 := by rw [oddRad_30]; norm_num
  obtain ⟨-, -, hg⟩ := theorem_4_1 hp hpm (by norm_num) hev
  obtain ⟨c1, c2, c3, c4⟩ := theorem_4_1_coeff hp hpm (by norm_num) hev hr (j := 1) le_rfl
    (by rw [oddRad_30])
  rw [htot] at c1 c3 c4
  norm_num at c1 c2 c3 c4
  refine ⟨by rw [hg.mpr (by rw [oddRad_30]; norm_num), htot], ?_, c1, c2, c3, c4⟩
  ext ⟨a, b⟩
  simp only [maxGaps, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
    Prod.mk.injEq]
  rw [theorem_4_1_iff hp hpm (by norm_num) hev hr, oddRad_30, htot]
  constructor
  · rintro ⟨j, hj1, hj2, h⟩
    have : j = 1 := by omega
    subst this; omega
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨1, by omega⟩
    · exact ⟨1, by omega⟩

/-- **Example 4.2（第二句）**：`m = 60`，`p = 17`：`r = 15`，`h = 2`；最大间隙为
`(14, 30)` 与 `(226, 242)`，端点系数同上。 -/
theorem example_4_2_m60 :
    maxGap (cyclotomic (60 * 17) ℤ) = 16 ∧ maxGaps 60 17 = {(14, 30), (226, 242)} ∧
      (cyclotomic (60 * 17) ℤ).coeff 14 = 1 ∧ (cyclotomic (60 * 17) ℤ).coeff 30 = -1 ∧
      (cyclotomic (60 * 17) ℤ).coeff 226 = -1 ∧ (cyclotomic (60 * 17) ℤ).coeff 242 = 1 := by
  have hp : Nat.Prime 17 := by norm_num
  have hpm : ¬ 17 ∣ 60 := by norm_num
  have hev : Even 60 := by decide
  have htot : Nat.totient 60 = 16 := by decide
  have hr : 1 < oddRad 60 := by rw [oddRad_60]; norm_num
  obtain ⟨-, -, hg⟩ := theorem_4_1 hp hpm (by norm_num) hev
  obtain ⟨c1, c2, c3, c4⟩ := theorem_4_1_coeff hp hpm (by norm_num) hev hr (j := 1) le_rfl
    (by rw [oddRad_60])
  rw [htot] at c1 c3 c4
  norm_num at c1 c2 c3 c4
  refine ⟨by rw [hg.mpr (by rw [oddRad_60]; norm_num), htot], ?_, c1, c2, c3, c4⟩
  ext ⟨a, b⟩
  simp only [maxGaps, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
    Prod.mk.injEq]
  rw [theorem_4_1_iff hp hpm (by norm_num) hev hr, oddRad_60, htot]
  constructor
  · rintro ⟨j, hj1, hj2, h⟩
    have : j = 1 := by omega
    subst this; omega
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨1, by omega⟩
    · exact ⟨1, by omega⟩

/-! ### 显式计算 `Φ_195`（Example 4.2 第三句与 Theorem 1.1 之后的例子需要） -/

theorem cyclotomic_three_eq : cyclotomic 3 ℤ = X ^ 2 + X + 1 := by
  rw [cyclotomic_prime ℤ 3]; simp [Finset.sum_range_succ]; ring

theorem cyclotomic_fifteen_eq :
    cyclotomic 15 ℤ = X ^ 8 - X ^ 7 + X ^ 5 - X ^ 4 + X ^ 3 - X + 1 := by
  have h := cyclotomic_expand_eq_cyclotomic_mul (p := 5) (n := 3) (by norm_num) (by norm_num) ℤ
  rw [cyclotomic_three_eq, show 3 * 5 = 15 by norm_num] at h
  simp only [map_add, map_pow, expand_X, map_one] at h
  have hne : (X ^ 2 + X + 1 : ℤ[X]) ≠ 0 := by
    intro h0; have := congrArg (eval 0) h0; simp at this
  apply mul_right_cancel₀ hne
  rw [← h]; ring

/-- `Φ_195` 系数为 `1` 的指数。 -/
def S195p : Finset ℕ :=
  {0, 1, 2, 16, 17, 18, 19, 31, 32, 33, 34, 39, 40, 41, 47, 48, 49, 55, 56, 57, 62, 63, 64, 65,
    77, 78, 79, 80, 94, 95, 96}
/-- `Φ_195` 系数为 `-1` 的指数。 -/
def S195m : Finset ℕ :=
  {5, 6, 7, 13, 14, 21, 22, 28, 29, 36, 37, 43, 45, 51, 53, 59, 60, 67, 68, 74, 75, 82, 83, 89,
    90, 91}
/-- `Φ_195` 系数为 `-2` 的指数。 -/
def S195t : Finset ℕ := {44, 52}

/-- `Φ_195` 的显式形式。 -/
def phi195 : ℤ[X] :=
  ∑ k ∈ S195p, X ^ k - ∑ k ∈ S195m, X ^ k - C 2 * ∑ k ∈ S195t, X ^ k

/-- `Φ_195`（`= Φ_15(x^13)/Φ_15(x)`）的显式计算。 -/
theorem cyclotomic_195_eq : cyclotomic 195 ℤ = phi195 := by
  have h := cyclotomic_expand_eq_cyclotomic_mul (p := 13) (n := 15) (by norm_num) (by norm_num) ℤ
  rw [cyclotomic_fifteen_eq, show 15 * 13 = 195 by norm_num] at h
  simp only [map_add, map_sub, map_pow, expand_X, map_one] at h
  have hne : (X ^ 8 - X ^ 7 + X ^ 5 - X ^ 4 + X ^ 3 - X + 1 : ℤ[X]) ≠ 0 := by
    intro h0; have := congrArg (eval 0) h0; simp at this
  apply mul_right_cancel₀ hne
  rw [← h]
  simp (config := { decide := true }) only [phi195, S195p, S195m, S195t, Finset.sum_insert,
    Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton]
  have h2 : (C 2 : ℤ[X]) = 2 := by simp
  rw [h2]
  ring

/-- `Φ_195` 的系数函数（可判定）。 -/
def c195 (k : ℕ) : ℤ :=
  (if k ∈ S195p then 1 else 0) - (if k ∈ S195m then 1 else 0) - 2 * (if k ∈ S195t then 1 else 0)

theorem coeff_phi195 (k : ℕ) : phi195.coeff k = c195 k := by
  simp only [phi195, c195, coeff_sub, coeff_C_mul, finsetSum_coeff, coeff_X_pow,
    Finset.sum_ite_eq]

theorem c195_support {k : ℕ} (hk : c195 k ≠ 0) : k ≤ 96 := by
  have hp : ∀ x ∈ S195p, x ≤ 96 := by decide +kernel
  have hm : ∀ x ∈ S195m, x ≤ 96 := by decide +kernel
  have ht : ∀ x ∈ S195t, x ≤ 96 := by decide +kernel
  by_contra hlt
  apply hk
  simp only [c195]
  rw [ite_eq_right (fun h => by have := hp k h; omega),
    ite_eq_right (fun h => by have := hm k h; omega),
    ite_eq_right (fun h => by have := ht k h; omega)]
  norm_num

/-- `Φ_195` 的间隙：长度都 `≤ 6`；长度为 `6` 的恰为 `(7,13)`、`(22,28)`、`(68,74)`、`(83,89)`。 -/
theorem gaps_cyclotomic_195 :
    (∀ a b, IsGap (cyclotomic 195 ℤ) a b → b - a ≤ 6) ∧
      ∀ a b, (IsGap (cyclotomic 195 ℤ) a b ∧ b - a = 6 ↔
        (a, b) ∈ ({(7, 13), (22, 28), (68, 74), (83, 89)} : Finset (ℕ × ℕ))) := by
  have hiff : ∀ a b, IsGap (cyclotomic 195 ℤ) a b ↔
      (a < b ∧ c195 a ≠ 0 ∧ c195 b ≠ 0 ∧ ∀ k, a < k → k < b → c195 k = 0) := by
    intro a b
    simp only [IsGap, cyclotomic_195_eq, coeff_phi195]
  have hG1 : ∀ a < 91, c195 a ≠ 0 → ∃ i < 6, c195 (a + 1 + i) ≠ 0 := by decide +kernel
  have hG2 : ∀ a < 91, (c195 a ≠ 0 ∧ c195 (a + 6) ≠ 0 ∧ ∀ i < 5, c195 (a + 1 + i) = 0) →
      a = 7 ∨ a = 22 ∨ a = 68 ∨ a = 83 := by decide +kernel
  refine ⟨fun a b h => ?_, fun a b => ?_⟩
  · rw [hiff] at h
    obtain ⟨hab, ha, hb, hmid⟩ := h
    have hb96 := c195_support hb
    by_contra hcon
    obtain ⟨i, hi, hci⟩ := hG1 a (by omega) ha
    exact hci (hmid _ (by omega) (by omega))
  · rw [hiff]
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨hab, ha, hb, hmid⟩, hlen⟩
      have hb96 := c195_support hb
      obtain rfl : b = a + 6 := by omega
      rcases hG2 a (by omega) ⟨ha, hb, fun i hi => hmid _ (by omega) (by omega)⟩ with
        rfl | rfl | rfl | rfl <;> simp
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
        refine ⟨⟨by norm_num, by decide +kernel, by decide +kernel, fun k hk1 hk2 => ?_⟩,
          by norm_num⟩ <;>
        interval_cases k <;> decide +kernel

/-- `Φ_195` 的最大间隙为 `6`，共 `4` 个（论文引自 Zhang [5, Theorem 0.1]）。 -/
theorem maxGap_cyclotomic_195 :
    maxGap (cyclotomic 195 ℤ) = 6 ∧ numMaxGaps (cyclotomic 195 ℤ) = 4 := by
  obtain ⟨h1, h2⟩ := gaps_cyclotomic_195
  have hg : maxGap (cyclotomic 195 ℤ) = 6 :=
    maxGap_eq_of h1 ⟨7, 13, ((h2 7 13).mpr (by decide)).1, rfl⟩
  refine ⟨hg, ?_⟩
  unfold numMaxGaps
  rw [hg]
  have : {x : ℕ × ℕ | IsGap (cyclotomic 195 ℤ) x.1 x.2 ∧ x.2 - x.1 = 6} =
      ↑({(7, 13), (22, 28), (68, 74), (83, 89)} : Finset (ℕ × ℕ)) := by
    ext ⟨a, b⟩
    simp only [Set.mem_ofPred_eq, Finset.mem_coe]
    exact h2 a b
  rw [this, Set.ncard_coe_finset]
  rfl

/-- **Example 4.2（第三句）**：`m = 30`，`p = 13`：`Φ_390(x) = Φ_195(-x)`，最大间隙长度为 `6`（`< d = 8`），
共 `4` 个，即 `(7,13)`、`(22,28)`、`(68,74)`、`(83,89)`。 -/
theorem example_4_2_m30_p13 :
    maxGap (cyclotomic (30 * 13) ℤ) = 6 ∧ numMaxGaps (cyclotomic (30 * 13) ℤ) = 4 ∧
      ∀ a b, (IsGap (cyclotomic (30 * 13) ℤ) a b ∧ b - a = 6 ↔
        (a, b) ∈ ({(7, 13), (22, 28), (68, 74), (83, 89)} : Finset (ℕ × ℕ))) := by
  obtain ⟨-, -, -, -, -, -, hF, -⟩ :=
    even_setup (m := 30) (p := 13) (by norm_num) (by norm_num) (by norm_num) (by decide)
  rw [oddRad_30, show 30 / (2 * 15) = 1 by norm_num, expand_one,
    show 15 * 13 = 195 by norm_num] at hF
  have hiff : ∀ a b, IsGap (cyclotomic (30 * 13) ℤ) a b ↔ IsGap (cyclotomic 195 ℤ) a b := by
    intro a b; rw [hF, isGap_comp_neg_X_iff]
  have hmax : maxGap (cyclotomic (30 * 13) ℤ) = maxGap (cyclotomic 195 ℤ) := by
    simp only [maxGap, hiff]
  refine ⟨by rw [hmax, maxGap_cyclotomic_195.1], ?_, fun a b => by
    rw [hiff]; exact gaps_cyclotomic_195.2 a b⟩
  have := maxGap_cyclotomic_195.2
  simp only [numMaxGaps, hmax, hiff] at this ⊢
  exact this

/-- **Theorem 1.1 之后的例子**（论文未编号）：`m = 15`，`d = 8`。`p = 13 < 15` 时 `Φ_195` 的最大间隙为
`6 < 8`，出现 `4` 次；`p = 17 > 15` 时 `Φ_255` 的两个长度为 `8` 的间隙是从 `-x^7` 到 `+x^15`、
从 `+x^113` 到 `-x^121`。 -/
theorem example_after_theorem_1_1 :
    maxGap (cyclotomic (15 * 13) ℤ) = 6 ∧ numMaxGaps (cyclotomic (15 * 13) ℤ) = 4 ∧
      maxGaps 15 17 = {(7, 15), (113, 121)} ∧
      (cyclotomic (15 * 17) ℤ).coeff 7 = -1 ∧ (cyclotomic (15 * 17) ℤ).coeff 15 = 1 ∧
      (cyclotomic (15 * 17) ℤ).coeff 113 = 1 ∧ (cyclotomic (15 * 17) ℤ).coeff 121 = -1 := by
  have hp : Nat.Prime 17 := by norm_num
  have hpm : ¬ 17 ∣ 15 := by norm_num
  have hodd : Odd 15 := by decide
  have htot : Nat.totient 15 = 8 := by decide
  obtain ⟨c1, c2, c3, c4⟩ := coeff_endpoints hp hpm (by norm_num) hodd (j := 1) le_rfl (by norm_num)
  rw [htot] at c1 c3 c4
  norm_num at c1 c2 c3 c4
  refine ⟨maxGap_cyclotomic_195.1, maxGap_cyclotomic_195.2, ?_, c1, c2, c3, c4⟩
  ext ⟨a, b⟩
  simp only [maxGaps, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
    Prod.mk.injEq]
  rw [isGap_totient_iff hp hpm (by norm_num) hodd squarefree_15, htot]
  constructor
  · rintro ⟨j, hj1, hj2, h⟩
    have : j = 1 := by omega
    subst this; omega
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨1, by omega⟩
    · exact ⟨1, by omega⟩

end

end CyclotomicGap
