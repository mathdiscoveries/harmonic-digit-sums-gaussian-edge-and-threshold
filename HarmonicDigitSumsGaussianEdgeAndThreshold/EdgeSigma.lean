/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import HarmonicDigitSumsGaussianEdgeAndThreshold.BoundsVar
public import Mathlib.NumberTheory.Harmonic.Bounds
public import HarmonicDigitSumsGaussianEdgeAndThreshold.PrimeSumsA

/-!
# The spread `σ` (Step 6) and assertion (a)

* `VarV_lower`: Lemma 5.1 for all large heights, `𝒱_r(m) ≥ H_m² / 96`.
* `sigma_sq_lower`: `σ² ≥ c · u³ / (n (log u)²)`, from the injective primes in
  `(n/Z, 4n/Z]`, whose heights `m_p = ⌊n/p⌋ ≥ Z/4 − 1` tend to infinity.
* `EdgeA` completes assertion (a) with `mu_asymp_of`, `W_asymp_of` and `sigma_asymp_of`.
-/

@[expose] public section

namespace HarmonicDigitSumsGaussianEdgeAndThreshold

open Finset Filter Topology Asymptotics
open scoped Classical

/-! ## Small quantities -/

/-- `E` tends to zero. For large `n` we have `0 ≤ log u ≤ u` and `E ≤ (3/2) u² / l`. -/
theorem tendsto_E : Tendsto E atTop (𝓝 0) := by
  refine squeeze_zero' ?_ ?_ (by simpa using (tendsto_pow_u_div_l 2).const_mul (3 / 2 : ℝ))
  · filter_upwards [eventually_scales] with n hsc
    obtain ⟨-, -, hvu, hv1, hu1, -, hl1, -⟩ := hsc
    rw [E]; exact div_nonneg (by change 0 ≤ u n ^ 2 / 2 + u n * lv n; positivity) (by linarith)
  · filter_upwards [eventually_scales] with n hsc
    obtain ⟨-, -, hvu, hv1, hu1, -, hl1, -⟩ := hsc
    rw [E]; change (u n ^ 2 / 2 + u n * lv n) / l n ≤ 3 / 2 * (u n ^ 2 / l n)
    rw [mul_div_assoc', div_le_div_iff_of_pos_right (by linarith)]
    nlinarith

/-- For all sufficiently large `n`, `0 ≤ errU ≤ u² / l`, so `errU = u · log log u / l` tends to
zero. -/
theorem tendsto_errU : Tendsto errU atTop (𝓝 0) := by
  refine squeeze_zero' ?_ ?_ (tendsto_pow_u_div_l 2)
  · filter_upwards [eventually_scales] with n hsc
    obtain ⟨hw1, -, -, -, hu1, -, hl1, -⟩ := hsc
    rw [errU]; exact div_nonneg (by nlinarith) (by linarith)
  · filter_upwards [eventually_scales] with n hsc
    obtain ⟨hw1, hwv, hvu, -, hu1, -, hl1, -⟩ := hsc
    rw [errU, div_le_div_iff_of_pos_right (by linarith)]
    nlinarith

/-- For `C ≥ 0` and all sufficiently large `n` the completion slack `η = C · u · (log u)^12 / √n` is
at most `C · l^13 / √n`, hence tends to zero. -/
theorem tendsto_eta (C : ℝ) (hC : 0 ≤ C) :
    Tendsto (fun n : ℕ => C * u n * Real.log (u n) ^ 12 / Real.sqrt n) atTop (𝓝 0) := by
  refine squeeze_zero' ?_ ?_ (by simpa using (tendsto_pow_l_div_sqrt 13).const_mul C)
  · filter_upwards [eventually_scales] with n hsc
    obtain ⟨-, -, -, -, hu1, -, -, -⟩ := hsc
    have : 0 ≤ u n := by linarith
    positivity
  · filter_upwards [eventually_scales] with n hsc
    obtain ⟨-, -, hvu, hv1, hu1, hul, hl1, hn2⟩ := hsc
    change C * u n * lv n ^ 12 / Real.sqrt n ≤ C * (l n ^ 13 / Real.sqrt n)
    rw [mul_div_assoc', div_le_div_iff_of_pos_right (Real.sqrt_pos.2 (by
      exact_mod_cast (show 0 < n by omega)))]
    have h1 : lv n ^ 12 ≤ l n ^ 12 := pow_le_pow_left₀ (by linarith) (by linarith) 12
    have h2 : u n * lv n ^ 12 ≤ l n * l n ^ 12 :=
      mul_le_mul hul h1 (by positivity) (by linarith)
    have : l n ^ 13 = l n * l n ^ 12 := by ring
    rw [mul_assoc, this]
    exact mul_le_mul_of_nonneg_left h2 hC

/-- `R / L → 0` (`delta_le`). -/
theorem tendsto_delta : Tendsto (fun n : ℕ => (primorial n : ℝ) / (Nat.lcmUpto n : ℝ)) atTop
    (𝓝 0) := by
  have h4 : Tendsto (fun n : ℕ => (4 : ℝ) / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine squeeze_zero' (Eventually.of_forall fun n => div_nonneg (Nat.cast_nonneg _)
    (Nat.cast_nonneg _)) ?_ h4
  filter_upwards [eventually_ge_atTop 1] with n hn using delta_le n hn

/-- `1 ≤ H_m` for `m ≥ 2`, as `log 3 > 1`. -/
theorem one_le_harmonic {m : ℕ} (hm : 2 ≤ m) : (1 : ℝ) ≤ harmonic m := by
  have h := log_add_one_le_harmonic m
  have h3 : (3 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 3 ≤ m + 1)
  have he : Real.exp 1 < 3 := by have := Real.exp_one_lt_d9; linarith
  have : (1 : ℝ) < Real.log ((m + 1 : ℕ) : ℝ) := by
    rw [Real.lt_log_iff_exp_lt (by linarith)]; linarith
  linarith

/-! ## Lemma 5.1 for all large heights -/

/-- Lemma 5.1: `𝒱_r(m) ≥ H_m² / 96` for all large `m`. The hypotheses of `VarV_ge_at` hold
eventually: `W_m ≤ r E + K errU → 0`, `η_m → 0`, `δ_m → 0`, while `r H_m / 2 ≥ 1/2`. -/
theorem VarV_lower (hcov : CoverProp) (r : ℕ) (hr : 1 ≤ r) (hcomp : CompletionProp r) :
    ∃ M0 : ℕ, ∀ m ≥ M0, (harmonic m : ℝ) ^ 2 / 96 ≤ VarV r m := by
  obtain ⟨C, hC, hcev⟩ := hcomp
  obtain ⟨K, hK, hup⟩ := upper_asymp hcov r hr
  have hsum : Tendsto (fun m : ℕ => r * E m + K * errU m +
      C * u m * Real.log (u m) ^ 12 / Real.sqrt m +
      (primorial m : ℝ) / (Nat.lcmUpto m : ℝ)) atTop (𝓝 0) := by
    have := ((tendsto_E.const_mul (r : ℝ)).add (tendsto_errU.const_mul K)).add
      (tendsto_eta C hC.le) |>.add tendsto_delta
    simpa using this
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  obtain ⟨M0, hM0⟩ := eventually_atTop.1 ((hsum.eventually (gt_mem_nhds
    (show (0 : ℝ) < 1 / 8 by norm_num))).and (hcev.and (hup.and (eventually_scales.and
      (eventually_ge_atTop 2)))))
  refine ⟨M0, fun m hm => ?_⟩
  obtain ⟨hs, hc, ⟨hW, -⟩, ⟨-, -, -, -, hu1, -, -, -⟩, hm2⟩ := hM0 m hm
  have hH := one_le_harmonic hm2
  have hA : (1 : ℝ) / 2 ≤ (r : ℝ) * (harmonic m : ℝ) / 2 := by nlinarith
  have hη : 0 ≤ C * u m * Real.log (u m) ^ 12 / Real.sqrt m := by
    have : 0 ≤ u m := by linarith
    positivity
  have key := VarV_ge_at hη hc (by linarith) (by linarith)
  have : (harmonic m : ℝ) ^ 2 / 96 ≤ ((r : ℝ) * (harmonic m : ℝ) / 2) ^ 2 / 24 := by
    have : (harmonic m : ℝ) ≤ r * harmonic m := le_mul_of_one_le_left (by linarith) hr1
    nlinarith
  linarith

/-! ## The lower bound for `σ` (Step 6) -/

/-- Step 6: `σ² = ∑_p Var(d_p(U_p)/p)` is at least the sum over any set of large primes,
as each variance is nonnegative. -/
theorem sum_varP_le_sigma_sq {r n : ℕ} {G : Finset ℕ} (hG : G ⊆ largePrimes n) :
    ∑ p ∈ G, varP r n p ≤ sigma r n ^ 2 := by
  rw [sigma_sq_eq_sum]
  exact Finset.sum_le_sum_of_subset_of_nonneg hG fun p _ _ => varP_nonneg r n p

/-- Step 6: a prime `p ∈ (x, 4x]` with `x = ⌊n/Z⌋`, `4 ≤ Z`, `n ≤ x²` is a large prime,
with `m_p = ⌊n/p⌋ < p` and `m_p + 1 > Z/4`. -/
theorem prime_window_facts {n Z p : ℕ} (hZ4 : 4 ≤ Z) (hyn : n ≤ (n / Z) ^ 2)
    (hp : p ∈ primesIoc (n / Z) (4 * (n / Z))) :
    p ∈ largePrimes n ∧ mp n p = n / p ∧ mp n p < p ∧ (Z : ℝ) / 4 < (n / p : ℕ) + 1 := by
  simp only [primesIoc, Finset.mem_filter, Finset.mem_Ioc] at hp
  obtain ⟨⟨hxp, hp4⟩, hpr⟩ := hp
  have hxZ : n / Z * Z ≤ n := Nat.div_mul_le_self n Z
  have hpn : p ≤ n := by
    have : 4 * (n / Z) ≤ Z * (n / Z) := Nat.mul_le_mul_right _ hZ4
    linarith [Nat.mul_comm Z (n / Z)]
  have hn2 : n < p ^ 2 := lt_of_le_of_lt hyn (Nat.pow_lt_pow_left hxp (by norm_num))
  have hmp := mp_eq_div hpr hpn hn2
  have hlt : n / p < p := by
    rw [Nat.div_lt_iff_lt_mul hpr.pos]; nlinarith
  have hnp : n < p * (n / p + 1) := by
    have := Nat.div_add_mod n p
    have := Nat.mod_lt n hpr.pos
    nlinarith
  have hkey : Z < 4 * (n / p + 1) := by
    have h1 : Z * (n / Z) < 4 * (n / p + 1) * (n / Z) := by
      calc Z * (n / Z) ≤ n := by linarith [Nat.mul_comm Z (n / Z)]
        _ < p * (n / p + 1) := hnp
        _ ≤ 4 * (n / Z) * (n / p + 1) := Nat.mul_le_mul_right _ hp4
        _ = 4 * (n / p + 1) * (n / Z) := by ring
    exact Nat.lt_of_mul_lt_mul_right h1
  refine ⟨mem_largePrimes.2 ⟨hpr, hpn, hn2⟩, hmp, hmp ▸ hlt, ?_⟩
  have : (Z : ℝ) < 4 * ((n / p : ℕ) + 1) := by exact_mod_cast hkey
  linarith

/-- Step 6, one injective prime of `(x, 4x]`: by (5b) and Lemma 5.1,
`Var(d_p(U_p)/p) = 𝒱_r(m_p)/p² ≥ (log (Z/4))² / (96 (4x)²)`. -/
theorem varP_window_ge {r n Z p M0 : ℕ} (hV : ∀ m ≥ M0, (harmonic m : ℝ) ^ 2 / 96 ≤ VarV r m)
    (hZ4 : 4 ≤ Z) (hM : (M0 : ℝ) + 1 ≤ (Z : ℝ) / 4) (hyn : n ≤ (n / Z) ^ 2)
    (hp : p ∈ primesIoc (n / Z) (4 * (n / Z))) (hinj : InjectiveP r n p) :
    Real.log ((Z : ℝ) / 4) ^ 2 / 96 / (4 * ((n / Z : ℕ) : ℝ)) ^ 2 ≤ varP r n p := by
  obtain ⟨hlp, hmp, hlt, hZm⟩ := prime_window_facts hZ4 hyn hp
  have hpr := (mem_largePrimes.1 hlp).1
  have hp4 : p ≤ 4 * (n / Z) := (Finset.mem_Ioc.1 (Finset.mem_filter.1 hp).1).2
  rw [varP_inj hpr hlt hinj, hmp]
  have hm0 : M0 ≤ n / p := by
    have : (M0 : ℝ) < (n / p : ℕ) := by linarith
    exact_mod_cast this.le
  have hVm := hV _ hm0
  have hZ1 : (1 : ℝ) ≤ (Z : ℝ) / 4 := by
    have : (4 : ℝ) ≤ Z := by exact_mod_cast hZ4
    linarith
  have hlog0 : 0 ≤ Real.log ((Z : ℝ) / 4) := Real.log_nonneg hZ1
  have hlogH : Real.log ((Z : ℝ) / 4) ≤ harmonic (n / p) := by
    have h1 := log_add_one_le_harmonic (n / p)
    have h2 : Real.log ((Z : ℝ) / 4) ≤ Real.log (((n / p + 1 : ℕ) : ℝ)) := by
      apply Real.log_le_log (by linarith); push_cast; linarith
    linarith
  have hsq : Real.log ((Z : ℝ) / 4) ^ 2 ≤ (harmonic (n / p) : ℝ) ^ 2 :=
    pow_le_pow_left₀ hlog0 hlogH 2
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hpr.pos
  have hpx : (p : ℝ) ≤ 4 * ((n / Z : ℕ) : ℝ) := by exact_mod_cast hp4
  calc Real.log ((Z : ℝ) / 4) ^ 2 / 96 / (4 * ((n / Z : ℕ) : ℝ)) ^ 2
      ≤ Real.log ((Z : ℝ) / 4) ^ 2 / 96 / (p : ℝ) ^ 2 := by
        gcongr
    _ ≤ VarV r (n / p) / (p : ℝ) ^ 2 := by
        gcongr; linarith

/-- Step 6, the count of injective primes in `(x, 4x]`: all but at most `√n` of them are
injective (`few_noninjective`, which counts the primes `p > n/Z`). -/
theorem card_window_inj_ge {r n Z : ℕ}
    (hcount : (((largePrimes n).filter (fun p => n < Z * p ∧ ¬ InjectiveP r n p)).card : ℝ) ≤
      Real.sqrt n) (hZ4 : 4 ≤ Z) (hyn : n ≤ (n / Z) ^ 2) :
    ((primesIoc (n / Z) (4 * (n / Z))).card : ℝ) - Real.sqrt n ≤
      (((primesIoc (n / Z) (4 * (n / Z))).filter (fun p => InjectiveP r n p)).card : ℝ) := by
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := primesIoc (n / Z) (4 * (n / Z))) (fun p => InjectiveP r n p)
  have hsub : (primesIoc (n / Z) (4 * (n / Z))).filter (fun p => ¬ InjectiveP r n p) ⊆
      (largePrimes n).filter (fun p => n < Z * p ∧ ¬ InjectiveP r n p) := by
    intro p hp
    rw [Finset.mem_filter] at hp ⊢
    refine ⟨(prime_window_facts hZ4 hyn hp.1).1, ?_, hp.2⟩
    have hxp := (Finset.mem_Ioc.1 (Finset.mem_filter.1 hp.1).1).1
    have := Nat.lt_mul_div_succ n (show 0 < Z by omega)
    calc n < Z * (n / Z + 1) := this
      _ ≤ Z * p := Nat.mul_le_mul_left _ hxp
  have h1 := Finset.card_le_card hsub
  have h2 : ((primesIoc (n / Z) (4 * (n / Z))).card : ℝ) =
      (((primesIoc (n / Z) (4 * (n / Z))).filter (fun p => InjectiveP r n p)).card : ℝ) +
      (((primesIoc (n / Z) (4 * (n / Z))).filter (fun p => ¬ InjectiveP r n p)).card : ℝ) := by
    exact_mod_cast hsplit.symm
  have h3 : (((primesIoc (n / Z) (4 * (n / Z))).filter (fun p => ¬ InjectiveP r n p)).card : ℝ)
      ≤ (((largePrimes n).filter (fun p => n < Z * p ∧ ¬ InjectiveP r n p)).card : ℝ) := by
    exact_mod_cast h1
  linarith

/-- Step 6, the arithmetic: `#G ≥ c₁x/(2l)` primes of variance `≥ Λ²/(96 (4x)²)`, with
`x ≤ n/Z`, `Λ = log (Z/4) ≥ u/2` and `Z ≥ l u / (2 (log u)²)`, give
`σ² ≥ (c₁/24576) u³ / (n (log u)²)`. -/
theorem sigma_arith {σ2 G x Lg l n u v Z c₁ : ℝ} (hc₁ : 0 < c₁) (hx : 0 < x) (hl : 0 < l)
    (hn : 0 < n) (hu : 0 < u) (hv : 0 < v) (hZ0 : 0 < Z)
    (hσ : G * (Lg ^ 2 / 96 / (4 * x) ^ 2) ≤ σ2) (hG : c₁ * x / (2 * l) ≤ G)
    (hxn : x * Z ≤ n) (hLg : u / 2 ≤ Lg) (hZ : l * u / (2 * v ^ 2) ≤ Z) :
    c₁ / 24576 * u ^ 3 / (n * v ^ 2) ≤ σ2 := by
  have hLg0 : 0 ≤ Lg := by linarith
  have e1 : c₁ * x / (2 * l) * (Lg ^ 2 / 96 / (4 * x) ^ 2) = c₁ * Lg ^ 2 / (3072 * l) * (1 / x) := by
    field_simp; ring
  have s1 : c₁ * x / (2 * l) * (Lg ^ 2 / 96 / (4 * x) ^ 2) ≤ σ2 :=
    le_trans (mul_le_mul_of_nonneg_right hG (by positivity)) hσ
  have s2 : Z / n ≤ 1 / x := by rw [div_le_div_iff₀ hn hx]; linarith
  have s3 : c₁ * Lg ^ 2 / (3072 * l) * (Z / n) ≤ σ2 := by
    rw [e1] at s1
    exact le_trans (mul_le_mul_of_nonneg_left s2 (by positivity)) s1
  have s4 : c₁ * (u / 2) ^ 2 / (3072 * l) * (l * u / (2 * v ^ 2) / n) ≤
      c₁ * Lg ^ 2 / (3072 * l) * (Z / n) := by
    gcongr
  have e2 : c₁ * (u / 2) ^ 2 / (3072 * l) * (l * u / (2 * v ^ 2) / n) =
      c₁ / 24576 * u ^ 3 / (n * v ^ 2) := by
    field_simp; ring
  linarith

set_option maxHeartbeats 1000000 in
/-- Step 6: `σ² ≥ c · u³ / (n (log u)²)` for all large `n`, with `c > 0`. -/
theorem sigma_sq_lower (hcov : CoverProp) (r : ℕ) (hr : 1 ≤ r) (hcomp : CompletionProp r) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, c * u n ^ 3 / (n * lv n ^ 2) ≤ sigma r n ^ 2 := by
  obtain ⟨M0, hV⟩ := VarV_lower hcov r hr hcomp
  obtain ⟨c₁, hc₁, hpc⟩ := primeCount_prop
  obtain ⟨X0, hX0⟩ := eventually_atTop.1 hpc
  have hfew := few_noninjective recip_prop piUpper_prop r hr
  refine ⟨c₁ / 24576, by positivity, ?_⟩
  have hv2 := (tendsto_pow_lv_div_u 2).eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))
  have hl2 := (tendsto_pow_l_div_sqrt 2).eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))
  have hl3 := (tendsto_pow_l_div_sqrt 3).eventually
    (gt_mem_nhds (show (0 : ℝ) < c₁ / 4 by positivity))
  have hw := (tendsto_pow_lw_div_lv 1).eventually
    (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))
  have hu8 := tendsto_u.eventually_ge_atTop (4 * Real.log 8)
  have hlbig := tendsto_l.eventually_ge_atTop (16 * ((M0 : ℝ) + 2))
  filter_upwards [eventually_Zc, eventually_scales, hv2, hl2, hl3, hw, hu8, hlbig, hfew,
    eventually_ge_atTop (4 * X0 ^ 2 + 1)] with n hZc hsc hv2 hl2 hl3 hw hu8 hlbig hfew hnX
  obtain ⟨hZ1, hZ2, hZ4', hZl, hlogZ, -⟩ := hZc
  obtain ⟨hw1, hwv, hvu, hv1, hu1, hul, hl1, hn2⟩ := hsc
  obtain ⟨Z, hZdef⟩ : ∃ Z, Z = Zc n := ⟨_, rfl⟩
  rw [← hZdef] at hZ1 hZ2 hZ4' hZl hlogZ hfew
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hsq0 : 0 < Real.sqrt n := Real.sqrt_pos.2 hn0
  have hl0 : 0 < l n := by linarith
  have hu0 : 0 < u n := by linarith
  have hv0 : 0 < lv n := by linarith
  -- the size of `Z`
  have hZlow : l n * u n / (2 * lv n ^ 2) ≤ Z := by
    have hlt := Nat.lt_floor_add_one (l n * u n / Real.log (u n) ^ 2)
    rw [← Zc, ← hZdef] at hlt
    change l n * u n / lv n ^ 2 < (Z : ℝ) + 1 at hlt
    have hvu2 : lv n ^ 2 ≤ u n := by
      have := hv2; rw [div_lt_one hu0] at this; linarith
    have hge : l n ≤ l n * u n / lv n ^ 2 := by
      rw [le_div_iff₀ (by positivity)]; exact mul_le_mul_of_nonneg_left hvu2 hl0.le
    have : l n * u n / (2 * lv n ^ 2) = (l n * u n / lv n ^ 2) / 2 := by field_simp
    rw [this]; linarith
  have hZbig : 8 * ((M0 : ℝ) + 2) ≤ Z := by
    have hge : l n / 2 ≤ l n * u n / (2 * lv n ^ 2) := by
      have hvu2 : lv n ^ 2 ≤ u n := by
        have := hv2; rw [div_lt_one hu0] at this; linarith
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      nlinarith
    linarith
  have hZ4 : 4 ≤ Z := by
    have : (4 : ℝ) ≤ Z := by have : (0 : ℝ) ≤ M0 := Nat.cast_nonneg _; linarith
    exact_mod_cast this
  have hM : (M0 : ℝ) + 1 ≤ (Z : ℝ) / 4 := by linarith
  obtain ⟨hq2, hqn, hyn, hxlo, hxhi⟩ := cutoff_facts hZ1 hZ2 hZ4'
  obtain ⟨x, hxdef⟩ : ∃ x, x = n / Z := ⟨_, rfl⟩
  rw [← hxdef] at hq2 hqn hyn hxlo hxhi
  have hZ0 : (0 : ℝ) < Z := by exact_mod_cast (show 0 < Z by omega)
  have hx0 : (0 : ℝ) < x := by exact_mod_cast (show 0 < x by omega)
  -- `x ≥ X0`
  have hxX : X0 ≤ x := by
    have h1 : l n ^ 2 < Real.sqrt n := by rw [div_lt_one hsq0] at hl2; exact hl2
    have h2 : (2 * X0 : ℝ) ≤ Real.sqrt n := by
      rw [Real.le_sqrt (by positivity) hn0.le]
      have : ((4 * X0 ^ 2 + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hnX
      push_cast at this; nlinarith
    have h3 : (n : ℝ) / (2 * Z) ≥ Real.sqrt n / 2 := by
      have hsn : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt hn0.le
      rw [ge_iff_le, div_le_div_iff₀ (by norm_num) (by positivity)]
      have : (Z : ℝ) * Real.sqrt n ≤ n := by
        calc (Z : ℝ) * Real.sqrt n ≤ l n ^ 2 * Real.sqrt n :=
              mul_le_mul_of_nonneg_right hZl hsq0.le
          _ ≤ Real.sqrt n * Real.sqrt n := mul_le_mul_of_nonneg_right h1.le hsq0.le
          _ = n := hsn
      nlinarith
    have : (X0 : ℝ) ≤ x := by linarith
    exact_mod_cast this
  have hcnt := hX0 x hxX
  -- `log x ≤ l`
  have hlogx0 : 0 < Real.log x := Real.log_pos (by exact_mod_cast (show 1 < x by omega))
  have hlogx : Real.log x ≤ l n := Real.log_le_log hx0 (by exact_mod_cast hqn)
  have hcntl : c₁ * x / l n ≤ ((primesIoc x (4 * x)).card : ℝ) := by
    refine le_trans ?_ hcnt
    exact div_le_div_of_nonneg_left (by positivity) hlogx0 hlogx
  have hinj := card_window_inj_ge (r := r) hfew hZ4 (by rw [← hxdef]; exact hyn)
  rw [← hxdef] at hinj
  -- `√n ≤ c₁ x / (2 l)`
  have hsqrt : Real.sqrt n ≤ c₁ * x / (2 * l n) := by
    have h3 : l n ^ 3 ≤ c₁ / 4 * Real.sqrt n := by
      rw [div_lt_iff₀ hsq0] at hl3; linarith
    have hsn : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt hn0.le
    have hxl : (n : ℝ) / (2 * l n ^ 2) ≤ x := by
      refine le_trans ?_ hxlo
      exact div_le_div_of_nonneg_left hn0.le (by positivity) (by linarith)
    rw [le_div_iff₀ (by positivity)]
    have : (n : ℝ) ≤ 2 * l n ^ 2 * x := by
      rw [div_le_iff₀ (by positivity)] at hxl; linarith
    have hnx : (n : ℝ) ≤ 2 * l n ^ 2 * x := this
    have hB : Real.sqrt n * (2 * l n) * (2 * l n ^ 2) ≤ c₁ * x * (2 * l n ^ 2) := by
      calc Real.sqrt n * (2 * l n) * (2 * l n ^ 2) = 4 * (l n ^ 3 * Real.sqrt n) := by ring
        _ ≤ 4 * (c₁ / 4 * Real.sqrt n * Real.sqrt n) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h3 hsq0.le) (by norm_num)
        _ = c₁ * n := by rw [mul_assoc (c₁ / 4), hsn]; ring
        _ ≤ c₁ * (2 * l n ^ 2 * x) := mul_le_mul_of_nonneg_left hnx hc₁.le
        _ = c₁ * x * (2 * l n ^ 2) := by ring
    exact le_of_mul_le_mul_right hB (by positivity)
  have hG : c₁ * x / (2 * l n) ≤
      (((primesIoc x (4 * x)).filter (fun p => InjectiveP r n p)).card : ℝ) := by
    have : c₁ * x / l n = 2 * (c₁ * x / (2 * l n)) := by field_simp
    linarith
  -- the sum of variances
  have hsum : (((primesIoc x (4 * x)).filter (fun p => InjectiveP r n p)).card : ℝ) *
      (Real.log ((Z : ℝ) / 4) ^ 2 / 96 / (4 * (x : ℝ)) ^ 2) ≤ sigma r n ^ 2 := by
    have hsub : (primesIoc x (4 * x)).filter (fun p => InjectiveP r n p) ⊆ largePrimes n :=
      fun p hp => (prime_window_facts hZ4 (by rw [← hxdef]; exact hyn)
        (by rw [← hxdef]; exact (Finset.mem_filter.1 hp).1)).1
    refine le_trans ?_ (sum_varP_le_sigma_sq hsub)
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun p hp => ?_
    have := varP_window_ge (r := r) hV hZ4 hM (by rw [← hxdef]; exact hyn)
      (by rw [← hxdef]; exact (Finset.mem_filter.1 hp).1) (Finset.mem_filter.1 hp).2
    rw [← hxdef] at this; exact this
  -- `log (Z/4) ≥ u/2`
  have hLg : u n / 2 ≤ Real.log ((Z : ℝ) / 4) := by
    rw [Real.log_div hZ0.ne' (by norm_num)]
    have hw' : lw n < lv n / 2 := by
      rw [pow_one, div_lt_iff₀ hv0] at hw; linarith
    have h48 : Real.log 4 ≤ Real.log 8 := Real.log_le_log (by norm_num) (by norm_num)
    have h2 : Real.log 2 ≤ Real.log 8 := Real.log_le_log (by norm_num) (by norm_num)
    have h8 : 0 ≤ Real.log 8 := Real.log_nonneg (by norm_num)
    linarith
  have hxZ : (x : ℝ) * Z ≤ n := by
    have := hxhi; rw [le_div_iff₀ hZ0] at this; exact this
  exact sigma_arith hc₁ hx0 hl0 hn0 hu0 hv0 hZ0 hsum hG hxZ hLg hZlow

end HarmonicDigitSumsGaussianEdgeAndThreshold
