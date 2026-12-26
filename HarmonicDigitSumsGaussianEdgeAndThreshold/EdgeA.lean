/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import HarmonicDigitSumsGaussianEdgeAndThreshold.EdgeSigma

/-!
# Assertion (a)

`μ = (r/2) E + O(u log log u / l)` and `W = r E + O(u log log u / l)` from Steps 4 and 6
(`upper_asymp`, `lower_asymp`); `σ = n^(-1/2) u^(3/2 + ε_n)` with `ε_n → 0` from the two
bounds `c u³ / (n (log u)²) ≤ σ² ≤ K u³ (log u)^12 / n`.
-/

@[expose] public section

namespace HarmonicDigitSumsGaussianEdgeAndThreshold

open Finset Filter Topology Asymptotics
open scoped Classical

/-- `errU ≥ 0` for large `n`. -/
theorem errU_nonneg_ev : ∀ᶠ n : ℕ in atTop, 0 ≤ errU n := by
  filter_upwards [eventually_scales] with n hsc
  obtain ⟨hw1, -, -, -, hu1, -, hl1, -⟩ := hsc
  rw [errU]; exact div_nonneg (by nlinarith) (by linarith)

/-- A two-sided bound `|f| ≤ K · errU` gives `f = O(u log log u / l)`. -/
theorem isBigO_of_errU {f : ℕ → ℝ} {K : ℝ}
    (h : ∀ᶠ n : ℕ in atTop, -(K * errU n) ≤ f n ∧ f n ≤ K * errU n) :
    f =O[atTop] (fun n : ℕ => u n * Real.log (Real.log (u n)) / l n) := by
  refine IsBigO.of_bound K ?_
  filter_upwards [h, errU_nonneg_ev] with n hn h0
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  change |f n| ≤ K * |errU n|
  rw [abs_of_nonneg h0, abs_le]; exact ⟨hn.1, hn.2⟩

/-- Assertion (a), the mean: Step 4 (upper) and Step 6 (lower). -/
theorem mu_asymp_of (hcov : CoverProp) (r : ℕ) (hr : 1 ≤ r) :
    (fun n : ℕ => mu r n - (r / 2 : ℝ) * E n) =O[atTop]
      (fun n : ℕ => u n * Real.log (Real.log (u n)) / l n) := by
  obtain ⟨K₁, hK₁, hup⟩ := upper_asymp hcov r hr
  obtain ⟨K₂, hK₂, hlow⟩ := lower_asymp r hr
  refine isBigO_of_errU (K := K₁ + K₂) ?_
  filter_upwards [hup, hlow, errU_nonneg_ev] with n hu hl h0
  have := mul_nonneg hK₁ h0; have := mul_nonneg hK₂ h0
  constructor <;> nlinarith [hu.2.1, hl.2]

/-- Assertion (a), the maximum: Step 4 (upper) and Step 6 (lower). -/
theorem W_asymp_of (hcov : CoverProp) (r : ℕ) (hr : 1 ≤ r) :
    (fun n : ℕ => W r n - (r : ℝ) * E n) =O[atTop]
      (fun n : ℕ => u n * Real.log (Real.log (u n)) / l n) := by
  obtain ⟨K₁, hK₁, hup⟩ := upper_asymp hcov r hr
  obtain ⟨K₂, hK₂, hlow⟩ := lower_asymp r hr
  refine isBigO_of_errU (K := K₁ + K₂) ?_
  filter_upwards [hup, hlow, errU_nonneg_ev] with n hu hl h0
  have := mul_nonneg hK₁ h0; have := mul_nonneg hK₂ h0
  constructor <;> nlinarith [hu.1, hl.1]

/-- The exponent `ε_n = log (σ √n) / log u − 3/2`. -/
noncomputable def epsSigma (r n : ℕ) : ℝ :=
  Real.log (sigma r n * Real.sqrt n) / Real.log (u n) - 3 / 2

/-- `σ = n^(-1/2) u^(3/2 + ε_n)` whenever `σ > 0`, `u > 1` and `n > 0`. -/
theorem sigma_eq_rpow {r n : ℕ} (hσ : 0 < sigma r n) (hu : 1 < u n) (hn : 0 < n) :
    sigma r n = (n : ℝ) ^ (-(1 / 2 : ℝ)) * u n ^ ((3 / 2 : ℝ) + epsSigma r n) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hsq : 0 < Real.sqrt n := Real.sqrt_pos.2 hn0
  have hlu : 0 < Real.log (u n) := Real.log_pos hu
  rw [Real.rpow_def_of_pos (by linarith : 0 < u n), epsSigma]
  have : Real.log (u n) * (3 / 2 + (Real.log (sigma r n * Real.sqrt n) / Real.log (u n) - 3 / 2))
      = Real.log (sigma r n * Real.sqrt n) := by field_simp; ring
  rw [this, Real.exp_log (mul_pos hσ hsq), Real.rpow_neg hn0.le, ← Real.sqrt_eq_rpow]
  field_simp

/-- `ε_n` lies between `(log c − 2 log log u) / (2 log u)` and
`(log K + 12 log log u) / (2 log u)` when `c u³/(n (log u)²) ≤ σ² ≤ K u³ (log u)^12 / n`. -/
theorem epsSigma_bounds {r n : ℕ} {c K : ℝ} (hc : 0 < c) (hK : 0 < K) (hn : 0 < n)
    (hu : 0 < u n) (hv : 0 < lv n)
    (hlo : c * u n ^ 3 / (n * lv n ^ 2) ≤ sigma r n ^ 2)
    (hhi : sigma r n ^ 2 ≤ K * (u n ^ 3 * lv n ^ 12 / n)) (hσ : 0 < sigma r n) :
    (Real.log c - 2 * lw n) / (2 * lv n) ≤ epsSigma r n ∧
      epsSigma r n ≤ (Real.log K + 12 * lw n) / (2 * lv n) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hsq : 0 < Real.sqrt n := Real.sqrt_pos.2 hn0
  have hsn : Real.sqrt n ^ 2 = n := Real.sq_sqrt hn0.le
  have hpos : 0 < sigma r n * Real.sqrt n := mul_pos hσ hsq
  have hlog2 : Real.log (sigma r n * Real.sqrt n) = Real.log ((sigma r n * Real.sqrt n) ^ 2) / 2 := by
    rw [Real.log_pow]; push_cast; ring
  have hsq2 : (sigma r n * Real.sqrt n) ^ 2 = sigma r n ^ 2 * n := by rw [mul_pow, hsn]
  have hlv : Real.log (u n) = lv n := rfl
  have hlw : Real.log (lv n) = lw n := rfl
  -- the two bounds on `σ² n`
  have hA : c * u n ^ 3 / lv n ^ 2 ≤ sigma r n ^ 2 * n := by
    have := mul_le_mul_of_nonneg_right hlo hn0.le
    have e : c * u n ^ 3 / (n * lv n ^ 2) * n = c * u n ^ 3 / lv n ^ 2 := by field_simp
    linarith
  have hB : sigma r n ^ 2 * n ≤ K * u n ^ 3 * lv n ^ 12 := by
    have := mul_le_mul_of_nonneg_right hhi hn0.le
    have e : K * (u n ^ 3 * lv n ^ 12 / n) * n = K * u n ^ 3 * lv n ^ 12 := by field_simp
    linarith
  have hlogA : Real.log (c * u n ^ 3 / lv n ^ 2) = Real.log c + 3 * lv n - 2 * lw n := by
    rw [Real.log_div (by positivity) (by positivity), Real.log_mul hc.ne' (by positivity),
      Real.log_pow, Real.log_pow, hlv, hlw]; push_cast; ring
  have hlogB : Real.log (K * u n ^ 3 * lv n ^ 12) = Real.log K + 3 * lv n + 12 * lw n := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul hK.ne' (by positivity),
      Real.log_pow, Real.log_pow, hlv, hlw]; push_cast; ring
  have h1 := Real.log_le_log (by positivity) hA
  have h2 := Real.log_le_log (by rw [← hsq2]; positivity) hB
  rw [hlogA] at h1; rw [hlogB] at h2
  rw [epsSigma, hlog2, hsq2, hlv]
  constructor
  · rw [div_le_iff₀ (by positivity)]
    have : (Real.log (sigma r n ^ 2 * n) / 2 / lv n - 3 / 2) * (2 * lv n) =
        Real.log (sigma r n ^ 2 * n) - 3 * lv n := by field_simp
    rw [this]; linarith
  · rw [le_div_iff₀ (by positivity)]
    have : (Real.log (sigma r n ^ 2 * n) / 2 / lv n - 3 / 2) * (2 * lv n) =
        Real.log (sigma r n ^ 2 * n) - 3 * lv n := by field_simp
    rw [this]; linarith

/-- `(a + b · log log u) / (2 log u) → 0`. -/
theorem tendsto_lw_ratio (a b : ℝ) :
    Tendsto (fun n : ℕ => (a + b * lw n) / (2 * lv n)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ => (lv n)⁻¹) atTop (𝓝 0) := tendsto_lv.inv_tendsto_atTop
  have h2 : Tendsto (fun n : ℕ => lw n / lv n) atTop (𝓝 0) := by
    simpa using tendsto_pow_lw_div_lv 1
  have := ((h1.const_mul a).add (h2.const_mul b)).div_const 2
  simp only [mul_zero, add_zero, zero_div] at this
  refine this.congr' ?_
  filter_upwards [tendsto_lv.eventually_gt_atTop 0] with n hn
  field_simp

/-- Assertion (a), the spread: `σ = n^(-1/2) u^(3/2 + ε_n)` with `ε_n → 0`. -/
theorem sigma_asymp_of (hcov : CoverProp) (r : ℕ) (hr : 1 ≤ r) (hcomp : CompletionProp r) :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, sigma r n = (n : ℝ) ^ (-(1 / 2 : ℝ)) * u n ^ ((3 / 2 : ℝ) + ε n) := by
  obtain ⟨c, hc, hlo⟩ := sigma_sq_lower hcov r hr hcomp
  obtain ⟨K, hK, hup⟩ := upper_asymp hcov r hr
  have hev : ∀ᶠ n : ℕ in atTop, 0 < sigma r n ∧ 1 < u n ∧ 0 < n ∧
      (Real.log c - 2 * lw n) / (2 * lv n) ≤ epsSigma r n ∧
      epsSigma r n ≤ (Real.log (K + 1) + 12 * lw n) / (2 * lv n) := by
    filter_upwards [hlo, hup, eventually_scales, tendsto_u.eventually_gt_atTop 1] with
      n hl hu hsc hu1
    obtain ⟨-, -, -, hv1, -, -, -, hn2⟩ := hsc
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hu0 : 0 < u n := by linarith
    have hv0 : 0 < lv n := by linarith
    have hlo' : 0 < c * u n ^ 3 / (n * lv n ^ 2) := by positivity
    have hσ2 : 0 < sigma r n ^ 2 := lt_of_lt_of_le hlo' hl
    have hσ : 0 < sigma r n := by
      have h0 : 0 ≤ sigma r n := Real.sqrt_nonneg _
      exact h0.lt_of_ne (fun h => by rw [← h] at hσ2; norm_num at hσ2)
    have hhi : sigma r n ^ 2 ≤ (K + 1) * (u n ^ 3 * lv n ^ 12 / n) := by
      have : 0 ≤ u n ^ 3 * lv n ^ 12 / n := by positivity
      nlinarith [hu.2.2.1]
    exact ⟨hσ, hu1, by omega, epsSigma_bounds hc (by linarith) (by omega) hu0 hv0 hl hhi hσ⟩
  refine ⟨epsSigma r, ?_, ?_⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_lw_ratio (Real.log c) (-2))
      (tendsto_lw_ratio (Real.log (K + 1)) 12) ?_ ?_
    · filter_upwards [hev] with n h
      have := h.2.2.2.1
      rwa [show Real.log c + -2 * lw n = Real.log c - 2 * lw n by ring]
    · filter_upwards [hev] with n h
      exact h.2.2.2.2
  · filter_upwards [hev] with n h
    exact sigma_eq_rpow h.1 h.2.1 h.2.2.1

end HarmonicDigitSumsGaussianEdgeAndThreshold
