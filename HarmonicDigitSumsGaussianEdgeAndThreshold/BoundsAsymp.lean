/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import HarmonicDigitSumsGaussianEdgeAndThreshold.Statements
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The scales `l`, `u`, `log u`, `log log u`

Steps 4–6 of the written proof compare quantities of sizes `l = log n`, `u = log l`,
`log u` and `log log u`. This module proves the comparisons used there: each of these
tends to infinity, `u^k / l → 0`, `l^k / √n → 0`, `(log x)² ≤ 4x` for `x ≥ 1`, and the expansion of
`L²` for `L = u + log u + O(log log u)` that gives the error term `O(u log log u / l)`.
-/

@[expose] public section

namespace HarmonicDigitSumsGaussianEdgeAndThreshold

open Filter Topology

/-- `log u`. -/
noncomputable def lv (n : ℕ) : ℝ := Real.log (u n)

/-- `log log u`. -/
noncomputable def lw (n : ℕ) : ℝ := Real.log (lv n)

theorem tendsto_l : Tendsto l atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

theorem tendsto_u : Tendsto u atTop atTop := Real.tendsto_log_atTop.comp tendsto_l

theorem tendsto_lv : Tendsto lv atTop atTop := Real.tendsto_log_atTop.comp tendsto_u

theorem tendsto_lw : Tendsto lw atTop atTop := Real.tendsto_log_atTop.comp tendsto_lv

theorem l_eq_exp_u {n : ℕ} (h : 0 < l n) : l n = Real.exp (u n) := by
  rw [u, ← l, Real.exp_log h]

theorem u_eq_exp_lv {n : ℕ} (h : 0 < u n) : u n = Real.exp (lv n) := by
  rw [lv, Real.exp_log h]

theorem sqrt_eq_exp_l {n : ℕ} (h : 0 < n) : Real.sqrt n = Real.exp (l n / 2) := by
  rw [l, ← Real.log_sqrt (Nat.cast_nonneg n), Real.exp_log (Real.sqrt_pos.2 (by exact_mod_cast h))]

/-- `u^k / l → 0`, as `l = e^u`. -/
theorem tendsto_pow_u_div_l (k : ℕ) : Tendsto (fun n => u n ^ k / l n) atTop (𝓝 0) := by
  have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp tendsto_u
  refine h.congr' ?_
  filter_upwards [tendsto_l.eventually_gt_atTop 0] with n hn
  simp only [Function.comp]
  rw [l_eq_exp_u hn, Real.exp_neg, div_eq_mul_inv]

/-- `v^k / u → 0` for `v = log u`, as `u = e^v`. -/
theorem tendsto_pow_lv_div_u (k : ℕ) : Tendsto (fun n => lv n ^ k / u n) atTop (𝓝 0) := by
  have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp tendsto_lv
  refine h.congr' ?_
  filter_upwards [tendsto_u.eventually_gt_atTop 0] with n hn
  simp only [Function.comp]
  rw [u_eq_exp_lv hn, Real.exp_neg, div_eq_mul_inv]

/-- `w^k / v → 0` for `w = log v`. -/
theorem tendsto_pow_lw_div_lv (k : ℕ) : Tendsto (fun n => lw n ^ k / lv n) atTop (𝓝 0) := by
  have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp tendsto_lw
  refine h.congr' ?_
  filter_upwards [tendsto_lv.eventually_gt_atTop 0] with n hn
  simp only [Function.comp]
  rw [lw, Real.exp_neg, Real.exp_log hn, div_eq_mul_inv]

/-- `l^k / √n → 0`, as `√n = e^{l/2}`. -/
theorem tendsto_pow_l_div_sqrt (k : ℕ) :
    Tendsto (fun n : ℕ => l n ^ k / Real.sqrt n) atTop (𝓝 0) := by
  have hl2 : Tendsto (fun n => l n / 2) atTop atTop :=
    tendsto_l.atTop_div_const (by norm_num)
  have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp hl2).const_mul ((2 : ℝ) ^ k)
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [Function.comp]
  rw [sqrt_eq_exp_l hn, Real.exp_neg, div_pow, div_eq_mul_inv]
  field_simp

/-- `(log x)² ≤ 4x` for `x ≥ 1`. -/
theorem log_sq_le {x : ℝ} (hx : 1 ≤ x) : Real.log x ^ 2 ≤ 4 * x := by
  have h1 := Real.log_le_rpow_div (by linarith : (0 : ℝ) ≤ x) (by norm_num : (0 : ℝ) < 1 / 2)
  have h2 : x ^ (1 / 2 : ℝ) / (1 / 2) = 2 * Real.sqrt x := by
    rw [Real.sqrt_eq_rpow]; ring
  rw [h2] at h1
  have h0 := Real.log_nonneg hx
  calc Real.log x ^ 2 ≤ (2 * Real.sqrt x) ^ 2 := pow_le_pow_left₀ h0 h1 2
    _ = 4 * x := by rw [mul_pow, Real.sq_sqrt (by linarith)]; norm_num

/-- The expansion behind Steps 4c and 6a: if `|L − u − v| ≤ A w` with `v = log u`,
`1 ≤ w ≤ u`, `1 ≤ u` and `0 ≤ v ≤ u`, then `|L² − (u² + 2uv)| ≤ (4 + 4A + A²) u w`. -/
theorem sq_expand {L uu v w A : ℝ} (hu : 1 ≤ uu) (hv : v = Real.log uu) (hv0 : 0 ≤ v)
    (hvu : v ≤ uu) (hw : 1 ≤ w) (hwu : w ≤ uu) (hA : 0 ≤ A) (hL : |L - uu - v| ≤ A * w) :
    |L ^ 2 - (uu ^ 2 + 2 * uu * v)| ≤ (4 + 4 * A + A ^ 2) * (uu * w) := by
  set δ := L - uu - v with hδ
  have hLd : L = uu + v + δ := by rw [hδ]; ring
  have hv2 : v ^ 2 ≤ 4 * uu := by rw [hv]; exact log_sq_le hu
  have hexp : L ^ 2 - (uu ^ 2 + 2 * uu * v) = v ^ 2 + 2 * (uu + v) * δ + δ ^ 2 := by
    rw [hLd]; ring
  rw [hexp]
  have hd2 : δ ^ 2 ≤ A ^ 2 * (uu * w) := by
    have : δ ^ 2 ≤ (A * w) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hL 2
    calc δ ^ 2 ≤ (A * w) ^ 2 := this
      _ = A ^ 2 * (w * w) := by ring
      _ ≤ A ^ 2 * (uu * w) := by gcongr
  have hmid : |2 * (uu + v) * δ| ≤ 4 * A * (uu * w) := by
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * (uu + v))]
    calc 2 * (uu + v) * |δ| ≤ (4 * uu) * (A * w) := by
          apply mul_le_mul (by linarith) hL (abs_nonneg _) (by positivity)
      _ = 4 * A * (uu * w) := by ring
  have hv2' : v ^ 2 ≤ 4 * (uu * w) := by nlinarith
  calc |v ^ 2 + 2 * (uu + v) * δ + δ ^ 2|
      ≤ |v ^ 2| + |2 * (uu + v) * δ| + |δ ^ 2| := abs_add_three _ _ _
    _ ≤ 4 * (uu * w) + 4 * A * (uu * w) + A ^ 2 * (uu * w) := by
        rw [abs_of_nonneg (sq_nonneg v), abs_of_nonneg (sq_nonneg δ)]
        linarith
    _ = (4 + 4 * A + A ^ 2) * (uu * w) := by ring

/-- Eventually `1 ≤ w`, `w ≤ v`, `v ≤ u`, `1 ≤ u`, `u ≤ l`, `1 ≤ l`: the standing
inequalities between the scales for large `n`. -/
theorem eventually_scales : ∀ᶠ n : ℕ in atTop,
    1 ≤ lw n ∧ lw n ≤ lv n ∧ lv n ≤ u n ∧ 1 ≤ lv n ∧ 1 ≤ u n ∧ u n ≤ l n ∧ 1 ≤ l n ∧
      (2 : ℕ) ≤ n := by
  have hle : ∀ x : ℝ, 0 < x → Real.log x ≤ x := fun x hx => by
    have := Real.log_le_sub_one_of_pos hx; linarith
  filter_upwards [tendsto_lw.eventually_ge_atTop 1, tendsto_lv.eventually_ge_atTop 1,
    tendsto_u.eventually_ge_atTop 1, tendsto_l.eventually_ge_atTop 1,
    eventually_ge_atTop 2] with n h1 h2 h3 h4 h5
  refine ⟨h1, hle _ (by linarith), hle _ (by linarith), h2, h3, hle _ (by rw [l] at h4; linarith), h4, h5⟩

end HarmonicDigitSumsGaussianEdgeAndThreshold
