/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import HarmonicDigitSumsGaussianEdgeAndThreshold.BoundsMain

/-!
# The cut-off `y = ⌊n / Z⌋` and its logarithm

Steps 4 and 6 cut the primes `√n < p ≤ n` at `y = ⌊n / Z⌋` for a height `Z` of size
`l u (log u)^{O(1)}` (`Z = F` in Step 4, `Z = ⌊l u / (log u)²⌋` in Step 6). This module
shows, for any integer `Z ≥ 1` with `4Z² ≤ n`, that `2 ≤ y`, `n ≤ y²`,
`n / (2Z) ≤ y ≤ n / Z`, and that `L = log n − log y` lies in `[log Z, log Z + log 2]`.
-/

@[expose] public section

namespace HarmonicDigitSumsGaussianEdgeAndThreshold

open Finset Filter Topology

/-- The integer cut-off `y = ⌊n / Z⌋` for `1 ≤ Z`, `2Z ≤ n` and `4Z² ≤ n`. -/
theorem cutoff_facts {n Z : ℕ} (hZ : 1 ≤ Z) (h2 : 2 * Z ≤ n) (h4 : 4 * Z ^ 2 ≤ n) :
    2 ≤ n / Z ∧ n / Z ≤ n ∧ n ≤ (n / Z) ^ 2 ∧ (n : ℝ) / (2 * Z) ≤ (n / Z : ℕ) ∧
      ((n / Z : ℕ) : ℝ) ≤ n / Z := by
  set q := n / Z with hq
  have hdiv := Nat.div_add_mod n Z
  have hmod := Nat.mod_lt n (show 0 < Z by omega)
  have hq2 : 2 ≤ q := (Nat.le_div_iff_mul_le (by omega)).2 (by linarith)
  have hlt : n < 2 * q * Z := by nlinarith
  have hqn : q ≤ n := Nat.div_le_self _ _
  have hsq : n ≤ q ^ 2 := by
    by_contra hc
    push Not at hc
    have : n * n < 4 * q ^ 2 * Z ^ 2 := by nlinarith
    have : 4 * Z ^ 2 * n < 4 * Z ^ 2 * q ^ 2 := by nlinarith
    have := Nat.lt_of_mul_lt_mul_left this
    omega
  have hZ' : (0 : ℝ) < Z := by exact_mod_cast hZ
  refine ⟨hq2, hqn, hsq, ?_, ?_⟩
  · rw [div_le_iff₀ (by positivity)]
    have : (n : ℝ) < 2 * q * Z := by exact_mod_cast hlt
    linarith
  · rw [le_div_iff₀ hZ']
    have : q * Z ≤ n := Nat.div_mul_le_self n Z
    exact_mod_cast this

/-- `L = log n − log ⌊n/Z⌋` lies in `[log Z, log Z + log 2]`. -/
theorem cutoff_log {n Z : ℕ} (hZ : 1 ≤ Z) (h2 : 2 * Z ≤ n) (h4 : 4 * Z ^ 2 ≤ n) :
    Real.log Z ≤ l n - Real.log (n / Z : ℕ) ∧
      l n - Real.log (n / Z : ℕ) ≤ Real.log Z + Real.log 2 := by
  obtain ⟨hq2, -, -, hlo, hhi⟩ := cutoff_facts hZ h2 h4
  have hZ' : (0 : ℝ) < Z := by exact_mod_cast hZ
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hq' : (0 : ℝ) < (n / Z : ℕ) := by exact_mod_cast (show 0 < n / Z by omega)
  have e1 : Real.log ((n : ℝ) / Z) = l n - Real.log Z := by
    rw [Real.log_div hn'.ne' hZ'.ne', l]
  have e2 : Real.log ((n : ℝ) / (2 * Z)) = l n - Real.log 2 - Real.log Z := by
    rw [Real.log_div hn'.ne' (by positivity), Real.log_mul (by norm_num) hZ'.ne', l]; ring
  have i1 := Real.log_le_log hq' hhi
  have i2 := Real.log_le_log (by positivity) hlo
  constructor <;> linarith

/-- `log (l · u · v^12) = u + v + 12 w`. -/
theorem log_Fbase {n : ℕ} (hl : 0 < l n) (hu : 0 < u n) (hv : 0 < lv n) :
    Real.log (Fbase n) = u n + lv n + 12 * lw n := by
  have hv12 : lv n ^ 12 ≠ 0 := pow_ne_zero _ hv.ne'
  rw [Fbase]
  change Real.log (l n * u n * lv n ^ 12) = _
  rw [Real.log_mul (mul_ne_zero hl.ne' hu.ne') hv12, Real.log_mul hl.ne' hu.ne', Real.log_pow]
  change u n + lv n + ((12 : ℕ) : ℝ) * lw n = _
  push_cast; ring

end HarmonicDigitSumsGaussianEdgeAndThreshold
