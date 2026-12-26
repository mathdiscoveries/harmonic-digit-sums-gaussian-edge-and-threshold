/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import HarmonicDigitSumsGaussianEdgeAndThreshold.CompletionF
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Completion, part G: the weight of the blocks `N_p` (3a)

The claim `w(G) ≥ H_n / 2` of (3a) needs `w(⋃ N_p) ≤ log n / 2 − 5/2`. The written proof
uses the exact value `I(l/2) = (log 2 − 1/2) l`; here a cruder bound suffices: split the
primes `√n < p ≤ n` at `n^{3/4}`, bound `log(n/p)` by `l/2` and `l/4` on the two ranges, and
bound `∑ 1/p` on each range by (3.3) (`RecipProp`). The total is `l/3 + O(1)`.
-/

@[expose] public section

namespace HarmonicDigitSumsGaussianEdgeAndThreshold

open Finset

/-- `(n^{1/k})^k = n`. -/
theorem rpow_one_div_pow (n k : ℕ) (hk : k ≠ 0) : ((n : ℝ) ^ ((1 : ℝ) / k)) ^ k = n := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]
  have : (1 : ℝ) / k * k = 1 := by field_simp
  rw [this, Real.rpow_one]

theorem log_rpow_one_div {n k : ℕ} (hn : 1 ≤ n) :
    Real.log ((n : ℝ) ^ ((1 : ℝ) / k)) = Real.log n / k := by
  rw [Real.log_rpow (by exact_mod_cast (show 0 < n by omega))]; ring

/-- The arithmetic behind (3a): with `l/2 − 1 ≤ A ≤ l/2` (`A = log √n`) and
`3l/4 − 1 ≤ B ≤ 3l/4` (`B = log n^{3/4}`), the two ranges contribute at most `l/2 − 5/2`. -/
theorem nall_arith {l A B K : ℝ} (hK : 0 ≤ K) (hl : 24 * K + 70 ≤ l)
    (hA1 : l / 2 - 1 ≤ A) (hA2 : A ≤ l / 2) (hB1 : 3 * l / 4 - 1 ≤ B) (hB2 : B ≤ 3 * l / 4) :
    (1 + l - A) * (B - A + K) / A + (1 + l - B) * (l - B + K) / B ≤ l / 2 - 5 / 2 := by
  have hA : 0 < A := by linarith
  have hB : 0 < B := by linarith
  have t1 : (1 + l - A) * (B - A + K) / A ≤ l / 4 + K + 5 := by
    rw [div_le_iff₀ hA]
    have h1 : (1 + l - A) * (B - A + K) ≤ (l / 2 + 2) * (l / 4 + 1 + K) :=
      mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
    have h2 : (l / 2 + 2) * (l / 4 + 1 + K) ≤ (l / 4 + K + 5) * (l / 2 - 1) := by nlinarith
    have h3 : (l / 4 + K + 5) * (l / 2 - 1) ≤ (l / 4 + K + 5) * A :=
      mul_le_mul_of_nonneg_left hA1 (by linarith)
    linarith
  have t2 : (1 + l - B) * (l - B + K) / B ≤ l / 12 + K / 3 + 3 := by
    rw [div_le_iff₀ hB]
    have h1 : (1 + l - B) * (l - B + K) ≤ (l / 4 + 2) * (l / 4 + 1 + K) :=
      mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
    have h2 : (l / 4 + 2) * (l / 4 + 1 + K) ≤ (l / 12 + K / 3 + 3) * (3 * l / 4 - 1) := by
      nlinarith
    have h3 : (l / 12 + K / 3 + 3) * (3 * l / 4 - 1) ≤ (l / 12 + K / 3 + 3) * B :=
      mul_le_mul_of_nonneg_left hB1 (by linarith)
    linarith
  linarith

/-- The primes `√n < p ≤ n` are the primes in `(⌊√n⌋, n]`. -/
theorem largePrimes_eq (n : ℕ) : largePrimes n = primesIoc (Nat.sqrt n) n := by
  ext p
  rw [mem_largePrimes]
  simp only [primesIoc, mem_filter, mem_Ioc]
  constructor
  · rintro ⟨hp, hpn, h2⟩; exact ⟨⟨Nat.sqrt_lt'.2 h2, hpn⟩, hp⟩
  · rintro ⟨⟨h1, hpn⟩, hp⟩; exact ⟨hp, hpn, Nat.sqrt_lt'.1 h1⟩

/-- A prime sum over `(y, N]` with numerator `1 + l − log p ≤ 1 + l − log y`. -/
theorem sum_range_le {Cr : ℝ} (hrec : ∀ y N : ℕ, 2 ≤ y → y ≤ N →
      ∑ p ∈ primesIoc y N, (1 : ℝ) / p ≤ (Real.log N - Real.log y + Cr) / Real.log y)
    {y N n : ℕ} (hy : 2 ≤ y) (hyN : y ≤ N) (hl : Real.log y ≤ Real.log n) :
    ∑ p ∈ primesIoc y N, (1 + Real.log n - Real.log p) / p ≤
      (1 + Real.log n - Real.log y) * ((Real.log N - Real.log y + Cr) / Real.log y) := by
  have hterm : ∀ p ∈ primesIoc y N, (1 + Real.log n - Real.log p) / p ≤
      (1 + Real.log n - Real.log y) * (1 / p) := by
    intro p hp
    simp only [primesIoc, mem_filter, mem_Ioc] at hp
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.2.pos
    have : Real.log y ≤ Real.log p :=
      Real.log_le_log (by exact_mod_cast (show 0 < y by omega)) (by exact_mod_cast hp.1.1.le)
    rw [mul_one_div]
    exact div_le_div_of_nonneg_right (by linarith) hp0.le
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left (hrec y N hy hyN) ?_
  have : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  linarith [Real.log_le_log (by norm_num) (by exact_mod_cast hy : (2 : ℝ) ≤ y)]

/-- (3a): `∑_{√n < p ≤ n} (1 + log n − log p) / p ≤ log n / 2 − 5/2` for large `n`. -/
theorem sum_large_le {Cr : ℝ} (hCr : 0 ≤ Cr) (hrec : ∀ y N : ℕ, 2 ≤ y → y ≤ N →
      ∑ p ∈ primesIoc y N, (1 : ℝ) / p ≤ (Real.log N - Real.log y + Cr) / Real.log y)
    {n : ℕ} (hn : 16 ≤ n) (hl : 24 * Cr + 70 ≤ Real.log n) :
    ∑ p ∈ largePrimes n, (1 + Real.log n - Real.log p) / p ≤ Real.log n / 2 - 5 / 2 := by
  set s := Nat.sqrt n with hs
  set q := (n : ℝ) ^ ((1 : ℝ) / (4 : ℕ)) with hq
  set t := ⌊q ^ 3⌋₊ with ht
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hq4 : q ^ 4 = n := rpow_one_div_pow n 4 (by norm_num)
  have hq0 : 0 ≤ q := by positivity
  have hq2 : 2 ≤ q := by
    by_contra h; push Not at h
    have : q ^ 4 < 2 ^ 4 := pow_lt_pow_left₀ h hq0 (by norm_num)
    have : (16 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith
  have hlogq : Real.log q = Real.log n / 4 := by
    rw [hq, log_rpow_one_div (by omega)]; norm_num
  have hsqrt : Real.sqrt n = q ^ 2 := by
    rw [← hq4, show q ^ 4 = (q ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have hlog2 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; norm_num at this; linarith
  -- `s = ⌊√n⌋`
  have hs2 : 2 ≤ s := Nat.le_sqrt'.2 (by omega)
  have hs1 : (s : ℝ) ≤ q ^ 2 := by rw [← hsqrt]; exact Real.nat_sqrt_le_real_sqrt
  have hs3 : q ^ 2 < s + 1 := by rw [← hsqrt]; exact Real.real_sqrt_lt_nat_sqrt_succ
  have hsR : (2 : ℝ) ≤ s := by exact_mod_cast hs2
  have hlogs1 : Real.log s ≤ Real.log n / 2 := by
    have := Real.log_le_log (by linarith) hs1
    rw [Real.log_pow, hlogq] at this; push_cast at this; linarith
  have hlogs2 : Real.log n / 2 - 1 ≤ Real.log s := by
    have h1 : q ^ 2 / 2 ≤ s := by linarith
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_div (by positivity) (by norm_num), Real.log_pow, hlogq] at h2
    push_cast at h2; linarith
  -- `t = ⌊n^{3/4}⌋`
  have ht1 : (t : ℝ) ≤ q ^ 3 := Nat.floor_le (by positivity)
  have ht2 : q ^ 3 < t + 1 := Nat.lt_floor_add_one _
  have hq3 : 8 ≤ q ^ 3 := by nlinarith
  have htR : q ^ 3 / 2 ≤ t := by linarith
  have ht0 : (0 : ℝ) < t := by linarith
  have hlogt1 : Real.log t ≤ 3 * Real.log n / 4 := by
    have := Real.log_le_log ht0 ht1
    rw [Real.log_pow, hlogq] at this; push_cast at this; linarith
  have hlogt2 : 3 * Real.log n / 4 - 1 ≤ Real.log t := by
    have h2 := Real.log_le_log (by positivity) htR
    rw [Real.log_div (by positivity) (by norm_num), Real.log_pow, hlogq] at h2
    push_cast at h2; linarith
  have hst : s ≤ t := by
    have : (s : ℝ) < t := by nlinarith
    exact_mod_cast this.le
  have htn : t ≤ n := by
    refine Nat.floor_le_of_le ?_
    rw [← hq4]; nlinarith
  -- split the primes at `t`
  rw [largePrimes_eq, ← hs]
  have hsplit : ∑ p ∈ primesIoc s n, (1 + Real.log n - Real.log p) / p =
      ∑ p ∈ primesIoc s t, (1 + Real.log n - Real.log p) / p +
      ∑ p ∈ primesIoc t n, (1 + Real.log n - Real.log p) / p := by
    rw [← Finset.sum_filter_add_sum_filter_not (primesIoc s n) (· ≤ t)]
    congr 1
    · congr 1; ext p; simp only [primesIoc, mem_filter, mem_Ioc]; constructor
      · rintro ⟨⟨⟨h1, -⟩, hp⟩, h2⟩; exact ⟨⟨h1, h2⟩, hp⟩
      · rintro ⟨⟨h1, h2⟩, hp⟩; exact ⟨⟨⟨h1, by omega⟩, hp⟩, h2⟩
    · congr 1; ext p; simp only [primesIoc, mem_filter, mem_Ioc]; constructor
      · rintro ⟨⟨⟨-, h1⟩, hp⟩, h2⟩; exact ⟨⟨by omega, h1⟩, hp⟩
      · rintro ⟨⟨h1, h2⟩, hp⟩; exact ⟨⟨⟨by omega, h2⟩, hp⟩, by omega⟩
  rw [hsplit]
  have h1 := sum_range_le hrec hs2 hst (n := n) (by linarith)
  have h2 := sum_range_le hrec (le_trans hs2 hst) htn (n := n) (by linarith)
  have h3 := nall_arith hCr hl hlogs2 hlogs1 hlogt2 hlogt1
  have e1 : (1 + Real.log n - Real.log s) * ((Real.log t - Real.log s + Cr) / Real.log s) =
      (1 + Real.log n - Real.log s) * (Real.log t - Real.log s + Cr) / Real.log s := by ring
  have e2 : (1 + Real.log n - Real.log t) * ((Real.log n - Real.log t + Cr) / Real.log t) =
      (1 + Real.log n - Real.log t) * (Real.log n - Real.log t + Cr) / Real.log t := by ring
  linarith

/-- (3a), `w(G) ≥ H_n / 2`, from the bounds on `w(⋃ N_p)`, `w(pools)`, `w(R_2)`. -/
theorem w_Gset_half {Cr : ℝ} (hCr : 0 ≤ Cr) (hrec : ∀ y N : ℕ, 2 ≤ y → y ≤ N →
      ∑ p ∈ primesIoc y N, (1 : ℝ) / p ≤ (Real.log N - Real.log y + Cr) / Real.log y)
    {n F : ℕ} (hn : 16 ≤ n) (hF : 1 ≤ F) (hl : 24 * Cr + 70 ≤ Real.log n)
    (hpools : Real.sqrt n * (2 * Real.log n) * F * (2 * F / n) ≤ 1 / 2) :
    (harmonic n : ℝ) / 2 ≤ ∑ k ∈ Gset n F, (1 : ℝ) / k := by
  have h1 := w_Gset_ge n F (by omega)
  have h2 := (w_Nall_le n).trans (sum_large_le hCr hrec hn hl)
  have h3 := (w_pools_le (n := n) hF (by omega)).trans hpools
  have h4 := w_R2_le n
  have h5 : Real.log n ≤ harmonic n := by
    have := log_add_one_le_harmonic n
    have : Real.log n ≤ Real.log ((n + 1 : ℕ) : ℝ) :=
      Real.log_le_log (by exact_mod_cast (show 0 < n by omega)) (by push_cast; linarith)
    linarith
  linarith

end HarmonicDigitSumsGaussianEdgeAndThreshold
