/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import HarmonicDigitSumsGaussianEdgeAndThreshold.BoundsUpper
public import HarmonicDigitSumsGaussianEdgeAndThreshold.BoundsHeight

/-!
# Step 4 and the upper half of (6b), asymptotically

With the short covers of Corollary 2.7 at the integer height `F = ⌈C · l u (log u)^12⌉`,
the bounds of `BoundsUpper` at fixed `n` and the sum (3.5) give, for all large `n`:

* (4.10): `W ≤ r E + K u log log u / l` and `μ ≤ (r/2) E + K u log log u / l`;
* (4.15): `σ² ≤ K u³ (log u)^12 / n`;
* (4.11): every summand `d_p(s) / p` is at most `K l u² (log u)^12 / n`.
-/

@[expose] public section

namespace HarmonicDigitSumsGaussianEdgeAndThreshold

open Finset Filter Topology
open scoped Classical

/-- The integer cover height `F = ⌈C · l u (log u)^12⌉`. -/
noncomputable def FnC (C : ℝ) (n : ℕ) : ℕ := ⌈C * Fbase n⌉₊

/-- `l u (log u)^12 ≤ l^14` once the scales are ordered. -/
theorem Fbase_le_pow {n : ℕ} (hsc : 1 ≤ lw n ∧ lw n ≤ lv n ∧ lv n ≤ u n ∧ 1 ≤ lv n ∧ 1 ≤ u n ∧
    u n ≤ l n ∧ 1 ≤ l n ∧ (2 : ℕ) ≤ n) : 1 ≤ Fbase n ∧ Fbase n ≤ l n ^ 14 := by
  obtain ⟨-, -, hvu, hv1, hu1, hul, hl1, -⟩ := hsc
  have hv12 : lv n ^ 12 ≤ l n ^ 12 := pow_le_pow_left₀ (by linarith) (hvu.trans hul) 12
  have h1 : 1 ≤ lv n ^ 12 := one_le_pow₀ hv1
  constructor
  · rw [Fbase]; change 1 ≤ l n * u n * lv n ^ 12
    have : 1 ≤ l n * u n := one_le_mul_of_one_le_of_one_le hl1 hu1
    nlinarith
  · rw [Fbase]; change l n * u n * lv n ^ 12 ≤ l n ^ 14
    calc l n * u n * lv n ^ 12 ≤ l n * l n * l n ^ 12 := by gcongr
      _ = l n ^ 14 := by ring

/-- The height `F` of Step 4: for large `n`, `1 ≤ F`, `4F² ≤ n` and
`C · Fbase ≤ F ≤ 2C · Fbase`. -/
theorem eventually_FnC {C : ℝ} (hC : 1 ≤ C) : ∀ᶠ n : ℕ in atTop,
    1 ≤ FnC C n ∧ 2 * FnC C n ≤ n ∧ 4 * FnC C n ^ 2 ≤ n ∧
      C * Fbase n ≤ FnC C n ∧ (FnC C n : ℝ) ≤ 2 * C * Fbase n := by
  have hlim := (tendsto_pow_l_div_sqrt 28).eventually (gt_mem_nhds (show (0 : ℝ) < 1 / (16 * C ^ 2)
    by positivity))
  filter_upwards [eventually_scales, hlim, eventually_ge_atTop 1] with n hsc hl hn1
  obtain ⟨hF1, hFl⟩ := Fbase_le_pow hsc
  have hCF : 1 ≤ C * Fbase n := one_le_mul_of_one_le_of_one_le hC hF1
  have hceil1 : C * Fbase n ≤ FnC C n := Nat.le_ceil _
  have hceil2 : (FnC C n : ℝ) ≤ 2 * C * Fbase n := by
    have := Nat.ceil_lt_add_one (show 0 ≤ C * Fbase n by linarith)
    rw [FnC]; linarith
  have hF1' : 1 ≤ FnC C n := by
    have : (0 : ℝ) < FnC C n := by linarith
    exact_mod_cast this
  have hsqrt : Real.sqrt n ≤ n := by
    have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ n by linarith), Real.sqrt_nonneg (n : ℝ),
      Real.one_le_sqrt.2 h1]
  have hsq0 : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn1)
  have hl28 : 16 * C ^ 2 * l n ^ 28 ≤ n := by
    rw [div_lt_div_iff₀ hsq0 (by positivity)] at hl
    nlinarith
  have h4 : (4 * FnC C n ^ 2 : ℝ) ≤ n := by
    have hF0 : (0 : ℝ) ≤ FnC C n := Nat.cast_nonneg _
    have : (FnC C n : ℝ) ≤ 2 * C * l n ^ 14 := hceil2.trans (by gcongr)
    have : (FnC C n : ℝ) ^ 2 ≤ (2 * C * l n ^ 14) ^ 2 := pow_le_pow_left₀ hF0 this 2
    nlinarith
  have h4' : 4 * FnC C n ^ 2 ≤ n := by exact_mod_cast h4
  refine ⟨hF1', ?_, h4', hceil1, hceil2⟩
  nlinarith

/-- Given the prime-count bound with `C_π ≥ 0`, `1 ≤ F`, `2F ≤ n` and `4F² ≤ n`, the count
term of (4b) satisfies `π(y) · 4F / n ≤ 8 C_π / l` for `y = ⌊n/F⌋`. -/
theorem pi_term_le {n F : ℕ} {Cπ : ℝ} (hCπ : 0 ≤ Cπ)
    (hπ : ∀ x : ℕ, 2 ≤ x → ((primesIoc 0 x).card : ℝ) ≤ Cπ * x / Real.log x)
    (hF : 1 ≤ F) (h2 : 2 * F ≤ n) (h4 : 4 * F ^ 2 ≤ n) :
    ((primesIoc 0 (n / F)).card : ℝ) * (4 * F / n) ≤ 8 * Cπ / l n := by
  obtain ⟨hq2, -, hsq, -, hqF⟩ := cutoff_facts hF h2 h4
  have hq' : (2 : ℝ) ≤ (n / F : ℕ) := by exact_mod_cast hq2
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hF' : (0 : ℝ) < F := by exact_mod_cast hF
  have hlogq : l n ≤ 2 * Real.log (n / F : ℕ) := by
    have : (n : ℝ) ≤ ((n / F : ℕ) : ℝ) ^ 2 := by exact_mod_cast hsq
    have := Real.log_le_log hn' this
    rw [Real.log_pow] at this; rw [l]; push_cast at this; linarith
  have hl0 : 0 < l n := by rw [l]; exact Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hlq : 0 < Real.log (n / F : ℕ) := by linarith
  calc ((primesIoc 0 (n / F)).card : ℝ) * (4 * F / n)
      ≤ (Cπ * (n / F : ℕ) / Real.log (n / F : ℕ)) * (4 * F / n) := by
        gcongr; exact hπ _ hq2
    _ ≤ (Cπ * (n / F) / (l n / 2)) * (4 * F / n) := by
        gcongr <;> first | linarith | exact hqF
    _ = 8 * Cπ / l n := by field_simp; ring

/-- `log F` for the height `F` of Step 4: `log C + u + v + 12w ≤ log F ≤ log 2C + u + v + 12w`. -/
theorem log_FnC_bounds {n : ℕ} {C : ℝ} (hC : 1 ≤ C)
    (hsc : 1 ≤ lw n ∧ lw n ≤ lv n ∧ lv n ≤ u n ∧ 1 ≤ lv n ∧ 1 ≤ u n ∧ u n ≤ l n ∧ 1 ≤ l n ∧
      (2 : ℕ) ≤ n)
    (h1 : C * Fbase n ≤ FnC C n) (h2 : (FnC C n : ℝ) ≤ 2 * C * Fbase n) :
    Real.log C + (u n + lv n + 12 * lw n) ≤ Real.log (FnC C n) ∧
      Real.log (FnC C n) ≤ Real.log 2 + Real.log C + (u n + lv n + 12 * lw n) := by
  obtain ⟨hF1, -⟩ := Fbase_le_pow hsc
  obtain ⟨-, -, -, hv1, hu1, -, hl1, -⟩ := hsc
  have hlogF := log_Fbase (n := n) (by linarith) (by linarith) (by linarith)
  have hC0 : 0 < C := by linarith
  have hFb : 0 < Fbase n := by linarith
  constructor
  · have := Real.log_le_log (by positivity) h1
    rw [Real.log_mul hC0.ne' hFb.ne', hlogF] at this; exact this
  · have hpos : (0 : ℝ) < FnC C n := by have h := mul_pos hC0 hFb; linarith
    have := Real.log_le_log hpos h2
    rw [Real.log_mul (by positivity) hFb.ne', Real.log_mul (by norm_num) hC0.ne', hlogF] at this
    exact this

/-- The constant `A` with `|L − u − v| ≤ A w` at the height `F` of Step 4. -/
noncomputable def Ac (C : ℝ) : ℝ := 12 + Real.log C + 2 * Real.log 2

/-- The constant of `MS_near_E` at the height `F` of Step 4. -/
noncomputable def KMc (C Cms : ℝ) : ℝ :=
  (4 + 4 * Ac C + Ac C ^ 2) / 2 + Cms * ((2 + Ac C) ^ 3 + 3 + Ac C)

theorem Ac_nonneg {C : ℝ} (hC : 1 ≤ C) : 0 ≤ Ac C := by
  have := Real.log_nonneg hC; have := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
  rw [Ac]; positivity

theorem KMc_nonneg {C Cms : ℝ} (hC : 1 ≤ C) (hCms : 0 ≤ Cms) : 0 ≤ KMc C Cms := by
  have := Ac_nonneg hC; rw [KMc]; positivity

/-- Step 4c at one `n`: `|∑_{y<p≤n} H_{⌊n/p⌋}/p − E| ≤ KM · u log log u / l` for
`y = ⌊n/F⌋`. -/
theorem MS_at {n F : ℕ} {C Cms : ℝ} (hC1 : 1 ≤ C) (hCms0 : 0 ≤ Cms)
    (hsc : 1 ≤ lw n ∧ lw n ≤ lv n ∧ lv n ≤ u n ∧ 1 ≤ lv n ∧ 1 ≤ u n ∧ u n ≤ l n ∧ 1 ≤ l n ∧
      (2 : ℕ) ≤ n) (hu2 : u n ^ 2 ≤ l n)
    (hF1 : 1 ≤ F) (hF2 : 2 * F ≤ n) (hF4 : 4 * F ^ 2 ≤ n)
    (hlF1 : Real.log C + (u n + lv n + 12 * lw n) ≤ Real.log F)
    (hlF2 : Real.log F ≤ Real.log 2 + Real.log C + (u n + lv n + 12 * lw n))
    (h35 : |MS (n / F) n - (l n - Real.log (n / F : ℕ)) ^ 2 / (2 * l n)| ≤
      Cms * ((l n - Real.log (n / F : ℕ)) ^ 3 / l n ^ 2 +
        (l n - Real.log (n / F : ℕ) + 1) / l n)) :
    |MS (n / F) n - E n| ≤ KMc C Cms * errU n := by
  have hw1 := hsc.1
  obtain ⟨hL1, hL2⟩ := cutoff_log hF1 hF2 hF4
  have hlogC := Real.log_nonneg hC1
  have hlog2 := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
  have hLA : |(l n - Real.log (n / F : ℕ)) - u n - lv n| ≤ Ac C * lw n := by
    have hm : Real.log C + 2 * Real.log 2 ≤ (Real.log C + 2 * Real.log 2) * lw n :=
      le_mul_of_one_le_right (by positivity) hw1
    have e : Ac C * lw n = 12 * lw n + (Real.log C + 2 * Real.log 2) * lw n := by rw [Ac]; ring
    rw [abs_le, e]; constructor <;> linarith
  have hL0 : 0 ≤ l n - Real.log (n / F : ℕ) := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ F by exact_mod_cast hF1); linarith
  exact MS_near_E (Ac_nonneg hC1) hCms0 h35 hsc hu2 hLA hL0

/-- (4.10) for `W` at one `n`. -/
theorem W_at {r n F : ℕ} (hr : 1 ≤ r) (hF1 : 1 ≤ F) (hcov : CoverAt n F)
    (hqsq : n ≤ (n / F) ^ 2) {a b : ℝ}
    (hpi : ((primesIoc 0 (n / F)).card : ℝ) * (4 * F / n) ≤ a)
    (hMS : MS (n / F) n ≤ E n + b) : W r n ≤ r * E n + (a + r * b) := by
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  refine W_le fun t ht => (X_le_split hr hF1 hcov hqsq ht).trans ?_
  have hrMS : ∑ p ∈ primesIoc (n / F) n, r * (harmonic (n / p) : ℝ) / p = r * MS (n / F) n := by
    rw [MS, Finset.mul_sum]; exact Finset.sum_congr rfl fun p _ => by ring
  rw [hrMS]
  have h := mul_le_mul_of_nonneg_left hMS hr0
  have e : (r : ℝ) * (E n + b) = r * E n + r * b := by ring
  rw [e] at h
  linarith

/-- (4.10) for `μ` at one `n`. -/
theorem mu_at {r n F : ℕ} (hr : 1 ≤ r) (hF1 : 1 ≤ F) (hcov : CoverAt n F)
    (hqsq : n ≤ (n / F) ^ 2) {a b : ℝ} (hb : 0 ≤ b)
    (hpi : ((primesIoc 0 (n / F)).card : ℝ) * (4 * F / n) ≤ a)
    (hMS : MS (n / F) n ≤ E n + b) : mu r n ≤ (r / 2 : ℝ) * E n + (a + r * b) := by
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  refine (mu_le_split hr hF1 hcov hqsq).trans ?_
  have hrMS2 : ∑ p ∈ primesIoc (n / F) n, r * (harmonic (n / p) : ℝ) / 2 / p =
      (r / 2 : ℝ) * MS (n / F) n := by
    rw [MS, Finset.mul_sum]; exact Finset.sum_congr rfl fun p _ => by ring
  rw [hrMS2]
  have h := mul_le_mul_of_nonneg_left hMS (show (0 : ℝ) ≤ r / 2 by positivity)
  have e : (r / 2 : ℝ) * (E n + b) = (r / 2 : ℝ) * E n + r * b / 2 := by ring
  rw [e] at h
  have : 0 ≤ r * b := mul_nonneg hr0 hb
  linarith

/-- `1 + log F ≤ (15 + log 2C) u` at the height `F` of Step 4. -/
theorem one_add_log_F_le {n F : ℕ} {C : ℝ} (hC1 : 1 ≤ C)
    (hsc : 1 ≤ lw n ∧ lw n ≤ lv n ∧ lv n ≤ u n ∧ 1 ≤ lv n ∧ 1 ≤ u n ∧ u n ≤ l n ∧ 1 ≤ l n ∧
      (2 : ℕ) ≤ n) (hlu : Real.log (2 * C) ≤ u n)
    (hlF2 : Real.log F ≤ Real.log 2 + Real.log C + (u n + lv n + 12 * lw n)) :
    1 + Real.log F ≤ (15 + Real.log (2 * C)) * u n := by
  obtain ⟨hw1, hwv, hvu, hv1, hu1, -, -, -⟩ := hsc
  have e2 : Real.log 2 + Real.log C = Real.log (2 * C) :=
    (Real.log_mul (by norm_num) (by linarith)).symm
  have h2C : 0 ≤ Real.log (2 * C) := Real.log_nonneg (by linarith)
  have hm : Real.log (2 * C) ≤ Real.log (2 * C) * u n := le_mul_of_one_le_right h2C hu1
  have e : (15 + Real.log (2 * C)) * u n = 15 * u n + Real.log (2 * C) * u n := by ring
  rw [e]; linarith

/-- (4.15) at one `n`. -/
theorem sigma_at {r n F : ℕ} {C Cπ Csq B : ℝ} (hr : 1 ≤ r) (hC1 : 1 ≤ C) (hCπ0 : 0 ≤ Cπ)
    (hCsq0 : 0 ≤ Csq) (hB0 : 0 ≤ B) (hcov : CoverAt n F)
    (hsc : 1 ≤ lw n ∧ lw n ≤ lv n ∧ lv n ≤ u n ∧ 1 ≤ lv n ∧ 1 ≤ u n ∧ u n ≤ l n ∧ 1 ≤ l n ∧
      (2 : ℕ) ≤ n)
    (hF1 : 1 ≤ F) (hF2 : 2 * F ≤ n) (hF4 : 4 * F ^ 2 ≤ n)
    (hFb : (F : ℝ) ≤ 2 * C * (l n * u n * lv n ^ 12)) (hlogFu : 1 + Real.log F ≤ B * u n)
    (hπ : ∀ x : ℕ, 2 ≤ x → ((primesIoc 0 x).card : ℝ) ≤ Cπ * x / Real.log x)
    (hsqs : ∑ p ∈ primesIoc (n / F) n, (1 : ℝ) / (p : ℝ) ^ 2 ≤
      Csq / ((n / F : ℕ) * Real.log (n / F : ℕ))) :
    sigma r n ^ 2 ≤ (64 * Cπ * C + (r * B) ^ 2 * (8 * Csq * C)) * (u n ^ 3 * lv n ^ 12 / n) := by
  obtain ⟨hq2, hqn, hqsq, hqlo, hqhi⟩ := cutoff_facts hF1 hF2 hF4
  obtain ⟨hw1, hwv, hvu, hv1, hu1, hul', hl1, hn2⟩ := hsc
  have hl0 : 0 < l n := by linarith
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  refine (sigma_sq_le_split hr hF1 hcov hqsq).trans ?_
  have hpi := pi_term_le hCπ0 hπ hF1 hF2 hF4
  have hlq : l n / 2 ≤ Real.log (n / F : ℕ) := by
    have : (n : ℝ) ≤ ((n / F : ℕ) : ℝ) ^ 2 := by exact_mod_cast hqsq
    have := Real.log_le_log hn' this
    rw [Real.log_pow] at this; rw [l]; push_cast at this; linarith
  have hq0 : (0 : ℝ) < (n / F : ℕ) := by exact_mod_cast (show 0 < n / F by omega)
  have hF' : (0 : ℝ) < F := by exact_mod_cast hF1
  have hlogF0 : 0 ≤ Real.log F := Real.log_nonneg (by exact_mod_cast hF1)
  have hsq' : ∑ p ∈ primesIoc (n / F) n, (1 : ℝ) / (p : ℝ) ^ 2 ≤ 4 * Csq * F / (n * l n) := by
    refine hsqs.trans ?_
    have hlq0 : 0 < Real.log (n / F : ℕ) := by linarith
    rw [div_le_div_iff₀ (mul_pos hq0 hlq0) (by positivity)]
    have h1 : (n : ℝ) / (2 * F) * (l n / 2) ≤ (n / F : ℕ) * Real.log (n / F : ℕ) := by
      gcongr
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 4 * Csq * F)
    have e : 4 * Csq * F * ((n : ℝ) / (2 * F) * (l n / 2)) = Csq * (n * l n) := by
      field_simp; ring
    rw [e] at h2
    linarith
  have hterm1 : ((primesIoc 0 (n / F)).card : ℝ) * (4 * F / n) ^ 2 ≤
      64 * Cπ * C * (u n ^ 3 * lv n ^ 12 / n) := by
    have e : ((primesIoc 0 (n / F)).card : ℝ) * (4 * F / n) ^ 2 =
        (((primesIoc 0 (n / F)).card : ℝ) * (4 * F / n)) * (4 * F / n) := by ring
    rw [e]
    have hu3 : u n ≤ u n ^ 3 := by
      have h1 : 1 ≤ u n ^ 2 := one_le_pow₀ hu1
      have : u n * 1 ≤ u n * u n ^ 2 := mul_le_mul_of_nonneg_left h1 (by linarith)
      nlinarith
    calc _ ≤ (8 * Cπ / l n) * (4 * (2 * C * (l n * u n * lv n ^ 12)) / n) :=
          mul_le_mul hpi (by gcongr) (by positivity) (by positivity)
      _ = 64 * Cπ * C * (u n * lv n ^ 12 / n) := by field_simp; ring
      _ ≤ 64 * Cπ * C * (u n ^ 3 * lv n ^ 12 / n) := by
          have : (0 : ℝ) ≤ C := by linarith
          gcongr
  have hterm2 : (r * (1 + Real.log F)) ^ 2 * ∑ p ∈ primesIoc (n / F) n, (1 : ℝ) / (p : ℝ) ^ 2 ≤
      (r * B) ^ 2 * (8 * Csq * C) * (u n ^ 3 * lv n ^ 12 / n) := by
    calc _ ≤ (r * (B * u n)) ^ 2 * (4 * Csq * F / (n * l n)) := by gcongr
      _ ≤ (r * (B * u n)) ^ 2 * (4 * Csq * (2 * C * (l n * u n * lv n ^ 12)) / (n * l n)) := by
          gcongr
      _ = (r * B) ^ 2 * (8 * Csq * C) * (u n ^ 3 * lv n ^ 12 / n) := by field_simp; ring
  have e : (64 * Cπ * C + (r * B) ^ 2 * (8 * Csq * C)) * (u n ^ 3 * lv n ^ 12 / n) =
      64 * Cπ * C * (u n ^ 3 * lv n ^ 12 / n) +
        (r * B) ^ 2 * (8 * Csq * C) * (u n ^ 3 * lv n ^ 12 / n) := by ring
  rw [e]
  linarith

/-- (4.11) at one `n`. -/
theorem max_at {r n F : ℕ} {C B : ℝ} (hr : 1 ≤ r) (hB0 : 0 ≤ B) (hcov : CoverAt n F)
    (hsc : 1 ≤ lw n ∧ lw n ≤ lv n ∧ lv n ≤ u n ∧ 1 ≤ lv n ∧ 1 ≤ u n ∧ u n ≤ l n ∧ 1 ≤ l n ∧
      (2 : ℕ) ≤ n)
    (hF1 : 1 ≤ F) (hFb : (F : ℝ) ≤ 2 * C * (l n * u n * lv n ^ 12))
    (hlogFu : 1 + Real.log F ≤ B * u n) {p : ℕ} (hp : p ∈ largePrimes n) {s : ZMod p}
    (hs : s ∈ S r n p) :
    d r n p s / p ≤ (4 + r * B) * (2 * C) * (l n * u n ^ 2 * lv n ^ 12 / n) := by
  have hu1 := hsc.2.2.2.2.1
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hlogF0 : 0 ≤ Real.log F := Real.log_nonneg (by exact_mod_cast hF1)
  refine (d_div_le_max hr hF1 hcov hp hs).trans ?_
  have hF0 : (0 : ℝ) ≤ F := Nat.cast_nonneg F
  have h4 : 4 + r * (1 + Real.log F) ≤ (4 + r * B) * u n := by
    have := mul_le_mul_of_nonneg_left hlogFu hr0
    nlinarith
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hpos : 0 ≤ (4 + r * B) * u n := by
    have : 0 ≤ 4 + r * B := by positivity
    exact mul_nonneg this (by linarith)
  calc (4 + r * (1 + Real.log F)) * F / n
      ≤ ((4 + r * B) * u n) * (2 * C * (l n * u n * lv n ^ 12)) / n :=
        div_le_div_of_nonneg_right (mul_le_mul h4 hFb hF0 hpos) hn0
    _ = (4 + r * B) * (2 * C) * (l n * u n ^ 2 * lv n ^ 12 / n) := by ring

/-- (4.10), (4.15) and (4.11) for all large `n`. -/
theorem upper_asymp (hcov : CoverProp) (r : ℕ) (hr : 1 ≤ r) : ∃ K : ℝ, 0 ≤ K ∧
    ∀ᶠ n : ℕ in atTop,
      W r n ≤ r * E n + K * errU n ∧ mu r n ≤ (r / 2 : ℝ) * E n + K * errU n ∧
      sigma r n ^ 2 ≤ K * (u n ^ 3 * lv n ^ 12 / n) ∧
      ∀ p ∈ largePrimes n, ∀ s ∈ S r n p, d r n p s / p ≤ K * (l n * u n ^ 2 * lv n ^ 12 / n) := by
  obtain ⟨C, hC1, hcovev⟩ := hcov
  obtain ⟨Cms, hCms0, hms⟩ := mainSum_prop
  obtain ⟨Cπ, hCπ0, hπ⟩ := piUpper_prop
  obtain ⟨Csq, hCsq0, hsq⟩ := sqRecip_prop
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  obtain ⟨B, hB⟩ : ∃ B, B = 15 + Real.log (2 * C) := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := by
    have : 0 ≤ Real.log (2 * C) := Real.log_nonneg (by linarith)
    rw [hB]; linarith
  have hKM := KMc_nonneg hC1 hCms0
  obtain ⟨K1, hK1⟩ : ∃ K1, K1 = 8 * Cπ + r * KMc C Cms := ⟨_, rfl⟩
  obtain ⟨K2, hK2⟩ : ∃ K2, K2 = 64 * Cπ * C + (r * B) ^ 2 * (8 * Csq * C) := ⟨_, rfl⟩
  obtain ⟨K3, hK3⟩ : ∃ K3, K3 = (4 + r * B) * (2 * C) := ⟨_, rfl⟩
  have hC0' : (0 : ℝ) ≤ C := by linarith
  have hK10 : 0 ≤ K1 := by rw [hK1]; positivity
  have hK20 : 0 ≤ K2 := by rw [hK2]; positivity
  have hK30 : 0 ≤ K3 := by rw [hK3]; positivity
  refine ⟨K1 + K2 + K3, by positivity, ?_⟩
  have hul := (tendsto_pow_u_div_l 2).eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))
  have hlu := tendsto_u.eventually_ge_atTop (Real.log (2 * C))
  filter_upwards [hcovev, eventually_scales, eventually_FnC hC1, hul, hlu] with n hcn hsc hF hul hlu
  obtain ⟨hF1, hF2, hF4, hCF1, hCF2⟩ := hF
  have hl0 : 0 < l n := by linarith [hsc.2.2.2.2.2.2.1]
  have hu2 : u n ^ 2 ≤ l n := by rw [div_lt_one hl0] at hul; linarith
  obtain ⟨hlF1, hlF2⟩ := log_FnC_bounds hC1 hsc hCF1 hCF2
  have hcov : CoverAt n (FnC C n) := by
    intro p hp hpn h
    obtain ⟨B, hB, hres, hsum⟩ := hcn p hp hpn h
    exact ⟨B, fun b hb => ⟨(hB b hb).1, by
      have := (hB b hb).2.2; exact_mod_cast this.trans hCF1⟩, hres, hsum⟩
  obtain ⟨hq2, hqn, hqsq, -, -⟩ := cutoff_facts hF1 hF2 hF4
  have hMS := MS_at hC1 hCms0 hsc hu2 hF1 hF2 hF4 hlF1 hlF2 (hms _ _ hq2 hqn hqsq)
  have hMSu : MS (n / FnC C n) n ≤ E n + KMc C Cms * errU n := by
    have := (abs_le.1 hMS).2; linarith
  have herr0 : 0 ≤ errU n := by
    have := hsc.2.2.2.2.1; have := hsc.1; rw [errU]; positivity
  have herr : 1 / l n ≤ errU n := by
    have h1 := hsc.2.2.2.2.1; have h2 := hsc.1
    rw [errU, div_le_div_iff_of_pos_right hl0]; nlinarith
  have hpi : ((primesIoc 0 (n / FnC C n)).card : ℝ) * (4 * FnC C n / n) ≤ 8 * Cπ * errU n := by
    calc _ ≤ 8 * Cπ / l n := pi_term_le hCπ0 hπ hF1 hF2 hF4
      _ = 8 * Cπ * (1 / l n) := by ring
      _ ≤ 8 * Cπ * errU n := by gcongr
  have hlogFu : 1 + Real.log (FnC C n) ≤ B * u n := by
    rw [hB]; exact one_add_log_F_le hC1 hsc hlu hlF2
  have hFb : (FnC C n : ℝ) ≤ 2 * C * (l n * u n * lv n ^ 12) := hCF2
  have e1 : 8 * Cπ * errU n + r * (KMc C Cms * errU n) = K1 * errU n := by rw [hK1]; ring
  have h2e := mul_nonneg hK20 herr0
  have h3e := mul_nonneg hK30 herr0
  have eK : (K1 + K2 + K3) * errU n = K1 * errU n + K2 * errU n + K3 * errU n := by ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := W_at hr hF1 hcov hqsq hpi hMSu
    rw [e1] at this; rw [eK]; linarith
  · have := mu_at hr hF1 hcov hqsq (mul_nonneg hKM herr0) hpi hMSu
    rw [e1] at this; rw [eK]; linarith
  · have := sigma_at hr hC1 hCπ0 hCsq0 hB0 hcov hsc hF1 hF2 hF4 hFb hlogFu hπ (hsq _ n hq2)
    rw [← hK2] at this
    have hpos : 0 ≤ u n ^ 3 * lv n ^ 12 / n := by
      have := hsc.2.2.2.2.1; have := hsc.2.2.2.1; positivity
    have e : (K1 + K2 + K3) * (u n ^ 3 * lv n ^ 12 / n) = K1 * (u n ^ 3 * lv n ^ 12 / n) +
        K2 * (u n ^ 3 * lv n ^ 12 / n) + K3 * (u n ^ 3 * lv n ^ 12 / n) := by ring
    rw [e]
    have := mul_nonneg hK10 hpos; have := mul_nonneg hK30 hpos
    linarith
  · intro p hp s hs
    have := max_at hr hB0 hcov hsc hF1 hFb hlogFu hp hs
    rw [← hK3] at this
    have hpos : 0 ≤ l n * u n ^ 2 * lv n ^ 12 / n := by
      have := hsc.2.2.2.2.1; have := hsc.2.2.2.1; have := hsc.2.2.2.2.2.2.1; positivity
    have e : (K1 + K2 + K3) * (l n * u n ^ 2 * lv n ^ 12 / n) = K1 * (l n * u n ^ 2 * lv n ^ 12 / n)
        + K2 * (l n * u n ^ 2 * lv n ^ 12 / n) + K3 * (l n * u n ^ 2 * lv n ^ 12 / n) := by ring
    rw [e]
    have := mul_nonneg hK10 hpos; have := mul_nonneg hK20 hpos
    linarith

end HarmonicDigitSumsGaussianEdgeAndThreshold
