/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import HarmonicDigitSumsGaussianEdgeAndThreshold.BoundsW
public import HarmonicDigitSumsGaussianEdgeAndThreshold.CountingC

/-!
# Step 6a: lower bounds for `W` and `μ`

Only the injective primes `p ∈ (n/Z, n]`, `Z = ⌊l u / (log u)²⌋`, are used. For them
`max d_p = r H_{m_p}` and `E d_p(U_p) = r H_{m_p} / 2` (5b); all other terms are `≥ 0`.
There are at most `√n` non-injective primes there (4.13), each contributing at most
`(1 + log Z) Z / n`; and (3.5) with `log Z = u + log u − 2 log log u + O(1)` gives
`∑_{n/Z<p≤n} H_{m_p}/p = E + O(u log log u / l)`. This is (4.14).
-/

@[expose] public section

namespace HarmonicDigitSumsGaussianEdgeAndThreshold

open Finset Filter Topology
open scoped Classical

/-- `log (l u / v²) = u + v − 2w`. -/
theorem log_Zreal {n : ℕ} (hl : 0 < l n) (hu : 0 < u n) (hv : 0 < lv n) :
    Real.log (l n * u n / lv n ^ 2) = u n + lv n - 2 * lw n := by
  rw [Real.log_div (by positivity) (by positivity), Real.log_mul hl.ne' hu.ne', Real.log_pow]
  change u n + lv n - ((2 : ℕ) : ℝ) * lw n = _
  push_cast; ring

/-- The cut-off `Z` of Step 5 for large `n`: `1 ≤ Z`, `4Z² ≤ n`, `Z ≤ l²`, and
`u + v − 2w − log 2 ≤ log Z ≤ u + v − 2w`. -/
theorem eventually_Zc : ∀ᶠ n : ℕ in atTop,
    1 ≤ Zc n ∧ 2 * Zc n ≤ n ∧ 4 * Zc n ^ 2 ≤ n ∧ (Zc n : ℝ) ≤ l n ^ 2 ∧
      u n + lv n - 2 * lw n - Real.log 2 ≤ Real.log (Zc n) ∧
      Real.log (Zc n) ≤ u n + lv n - 2 * lw n := by
  have hlim := (tendsto_pow_l_div_sqrt 4).eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 4
    by norm_num))
  have hlim2 := (tendsto_pow_lv_div_u 2).eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2
    by norm_num))
  filter_upwards [eventually_scales, hlim, hlim2, eventually_ge_atTop 1] with n hsc hl4 hv2 hn1
  obtain ⟨hw1, hwv, hvu, hv1, hu1, hul, hl1, hn2⟩ := hsc
  have hl0 : 0 < l n := by linarith
  have hu0 : 0 < u n := by linarith
  have hv0 : 0 < lv n := by linarith
  set x := l n * u n / lv n ^ 2 with hx
  -- `v² ≤ u/2`, so `x ≥ 2 l ≥ 2`
  have hv2' : lv n ^ 2 ≤ u n / 2 := by
    rw [div_lt_div_iff₀ hu0 (by norm_num)] at hv2; linarith
  have hx2 : 2 ≤ x := by
    rw [hx, le_div_iff₀ (by positivity)]
    have : u n ≤ l n * u n := le_mul_of_one_le_left hu0.le hl1
    linarith
  have hxl : x ≤ l n ^ 2 := by
    rw [hx, div_le_iff₀ (by positivity)]
    have h1 : 1 ≤ lv n ^ 2 := one_le_pow₀ hv1
    have h2 : l n * u n ≤ l n * l n := mul_le_mul_of_nonneg_left hul hl0.le
    have h3 : l n ^ 2 ≤ l n ^ 2 * lv n ^ 2 := le_mul_of_one_le_right (by positivity) h1
    have e : l n * l n = l n ^ 2 := by ring
    linarith
  have hZ1 : (x - 1 : ℝ) < Zc n := Nat.sub_one_lt_floor x
  have hZ2 : (Zc n : ℝ) ≤ x := Nat.floor_le (show (0 : ℝ) ≤ x by linarith)
  have hZ1' : 1 ≤ Zc n := by
    have : (1 : ℝ) < Zc n := by linarith
    exact_mod_cast this.le
  have hsqrt : Real.sqrt n ≤ n := by
    have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ n by linarith), Real.sqrt_nonneg (n : ℝ),
      Real.one_le_sqrt.2 h1]
  have hsq0 : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn1)
  have hl4' : 4 * l n ^ 4 ≤ n := by
    rw [div_lt_div_iff₀ hsq0 (by norm_num)] at hl4; nlinarith
  have h4 : (4 * Zc n ^ 2 : ℝ) ≤ n := by
    have : (Zc n : ℝ) ^ 2 ≤ (l n ^ 2) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) (hZ2.trans hxl) 2
    nlinarith
  have h4' : 4 * Zc n ^ 2 ≤ n := by exact_mod_cast h4
  have hlogx := log_Zreal hl0 hu0 hv0
  rw [← hx] at hlogx
  have hZpos : (0 : ℝ) < Zc n := by exact_mod_cast hZ1'
  refine ⟨hZ1', by nlinarith, h4', hZ2.trans hxl, ?_, ?_⟩
  · have hx2' : x / 2 ≤ Zc n := by linarith
    have := Real.log_le_log (by positivity) hx2'
    rw [Real.log_div (by positivity) (by norm_num), hlogx] at this
    linarith
  · have := Real.log_le_log hZpos hZ2
    rw [hlogx] at this; exact this

/-- The terms of the non-injective primes in `(n/Z, n]`: at most `√n (1 + log Z) Z / n`. -/
theorem noninj_sum_le {r n Z : ℕ} (hZ : 1 ≤ Z)
    (hcount : (((largePrimes n).filter (fun p => n < Z * p ∧ ¬ InjectiveP r n p)).card : ℝ) ≤
      Real.sqrt n) (hyn : n ≤ (n / Z) ^ 2) :
    ∑ p ∈ (primesIoc (n / Z) n).filter (fun p => ¬ InjectiveP r n p),
        (harmonic (n / p) : ℝ) / p ≤ Real.sqrt n * ((1 + Real.log Z) * Z / n) := by
  have hsub : (primesIoc (n / Z) n).filter (fun p => ¬ InjectiveP r n p) ⊆
      (largePrimes n).filter (fun p => n < Z * p ∧ ¬ InjectiveP r n p) := by
    intro p hp
    rw [Finset.mem_filter] at hp ⊢
    have hp' : p ∈ largePrimes n := by
      rw [← largePrimes_filter_gt hyn] at hp; exact (Finset.mem_filter.1 hp.1).1
    have hpy : n / Z < p := by
      simp only [primesIoc, Finset.mem_filter, Finset.mem_Ioc] at hp; exact hp.1.1.1
    refine ⟨hp', ?_, hp.2⟩
    have := (Nat.div_lt_iff_lt_mul (show 0 < Z by omega)).1 hpy
    linarith [mul_comm p Z]
  have hterm : ∀ p ∈ (primesIoc (n / Z) n).filter (fun p => ¬ InjectiveP r n p),
      (harmonic (n / p) : ℝ) / p ≤ (1 + Real.log Z) * Z / n := by
    intro p hp
    rw [Finset.mem_filter] at hp
    have hpy : n / Z < p := by
      simp only [primesIoc, Finset.mem_filter, Finset.mem_Ioc] at hp; exact hp.1.1.1
    have hpp : p.Prime := by
      simp only [primesIoc, Finset.mem_filter] at hp; exact hp.1.2
    have hH := harmonic_div_le (n := n) hZ hpy
    have hnZ : (n : ℝ) < Z * p := by
      have := (Nat.div_lt_iff_lt_mul (show 0 < Z by omega)).1 hpy
      exact_mod_cast (by linarith [mul_comm p Z] : n < Z * p)
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hpp.pos
    have hpn : p ≤ n := by
      simp only [primesIoc, Finset.mem_filter, Finset.mem_Ioc] at hp; exact hp.1.1.2
    have hn0 : (0 : ℝ) < n := by
      exact_mod_cast (show 0 < n by have := hpp.pos; omega)
    have hlog0 : 0 ≤ 1 + Real.log Z := by
      have := Real.log_nonneg (show (1 : ℝ) ≤ Z by exact_mod_cast hZ); linarith
    rw [div_le_div_iff₀ hp0 hn0]
    calc (harmonic (n / p) : ℝ) * n ≤ (1 + Real.log Z) * n := by gcongr
      _ ≤ (1 + Real.log Z) * (Z * p) := by gcongr
      _ = (1 + Real.log Z) * Z * p := by ring
  have hnn : 0 ≤ (1 + Real.log Z) * Z / n := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ Z by exact_mod_cast hZ); positivity
  calc _ ≤ ∑ _p ∈ (primesIoc (n / Z) n).filter (fun p => ¬ InjectiveP r n p),
        (1 + Real.log Z) * Z / n := Finset.sum_le_sum hterm
    _ = (((primesIoc (n / Z) n).filter (fun p => ¬ InjectiveP r n p)).card : ℝ) *
        ((1 + Real.log Z) * Z / n) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ Real.sqrt n * ((1 + Real.log Z) * Z / n) := by
        gcongr
        exact (by exact_mod_cast Finset.card_le_card hsub : (_ : ℝ) ≤ _).trans hcount

/-- (6a) at one `n`: `W ≥ r (MS − Σ')` and `μ ≥ (r/2)(MS − Σ')`, where `MS` is the sum over
`(n/Z, n]` and `Σ'` its part over the non-injective primes. -/
theorem lower_at {r n Z : ℕ} (hyn : n ≤ (n / Z) ^ 2) :
    (r : ℝ) * (MS (n / Z) n - ∑ p ∈ (primesIoc (n / Z) n).filter (fun p => ¬ InjectiveP r n p),
        (harmonic (n / p) : ℝ) / p) ≤ W r n ∧
    (r / 2 : ℝ) * (MS (n / Z) n - ∑ p ∈ (primesIoc (n / Z) n).filter
        (fun p => ¬ InjectiveP r n p), (harmonic (n / p) : ℝ) / p) ≤ mu r n := by
  set P := primesIoc (n / Z) n
  have hsplit : MS (n / Z) n - ∑ p ∈ P.filter (fun p => ¬ InjectiveP r n p),
      (harmonic (n / p) : ℝ) / p =
      ∑ p ∈ P.filter (fun p => InjectiveP r n p), (harmonic (n / p) : ℝ) / p := by
    rw [MS, ← Finset.sum_filter_add_sum_filter_not P (fun p => InjectiveP r n p)]; ring
  rw [hsplit]
  have hPsub : P.filter (fun p => InjectiveP r n p) ⊆ largePrimes n := by
    intro p hp
    have hp1 : p ∈ primesIoc (n / Z) n := (Finset.mem_filter.1 hp).1
    rw [← largePrimes_filter_gt hyn] at hp1
    exact (Finset.mem_filter.1 hp1).1
  have hm : ∀ p ∈ P.filter (fun p => InjectiveP r n p), mp n p = n / p := fun p hp => by
    have h := (mem_largePrimes.1 (hPsub hp))
    exact mp_eq_div h.1 h.2.1 h.2.2
  constructor
  · -- the tuple `σ_p` at every large prime, `0` at the other primes
    let t : (p : ℕ) → ZMod p := fun p => if p ∈ largePrimes n then sigmaP r n p else 0
    have ht : t ∈ TF r n := by
      rw [TF, mem_boxF]; intro p
      refine ⟨fun hp => ?_, fun hp => ?_⟩
      · simp only [t, hp, ite_true]; exact sigmaP_mem_SF r n p
      · simp only [t, hp, ite_false]
    refine le_trans ?_ (X_le_W ht)
    rw [X, Finset.mul_sum]
    calc ∑ p ∈ P.filter (fun p => InjectiveP r n p), (r : ℝ) * ((harmonic (n / p) : ℝ) / p)
        = ∑ p ∈ P.filter (fun p => InjectiveP r n p), d r n p (t p) / p := by
          refine Finset.sum_congr rfl fun p hp => ?_
          have hinj := (Finset.mem_filter.1 hp).2
          simp only [t, hPsub hp, ite_true]
          rw [d_sigmaP_inj hinj, hm p hp]; ring
      _ ≤ ∑ p ∈ largePrimes n, d r n p (t p) / p := by
          refine Finset.sum_le_sum_of_subset_of_nonneg hPsub fun p hp _ => ?_
          have : t p ∈ SF r n p := by simp only [t, hp, ite_true]; exact sigmaP_mem_SF r n p
          exact div_nonneg (d_nonneg_SF this) (Nat.cast_nonneg _)
  · rw [mu_eq_sum, Finset.mul_sum]
    calc ∑ p ∈ P.filter (fun p => InjectiveP r n p), (r / 2 : ℝ) * ((harmonic (n / p) : ℝ) / p)
        = ∑ p ∈ P.filter (fun p => InjectiveP r n p), meanP r n p := by
          refine Finset.sum_congr rfl fun p hp => ?_
          rw [meanP_inj (Finset.mem_filter.1 hp).2, hm p hp]; ring
      _ ≤ ∑ p ∈ largePrimes n, meanP r n p :=
          Finset.sum_le_sum_of_subset_of_nonneg hPsub fun p _ _ => meanP_nonneg r n p

/-- (4.14): `W ≥ r E − K u log log u / l` and `μ ≥ (r/2) E − K u log log u / l` for all
large `n`. -/
theorem lower_asymp (r : ℕ) (hr : 1 ≤ r) : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
    r * E n - K * errU n ≤ W r n ∧ (r / 2 : ℝ) * E n - K * errU n ≤ mu r n := by
  obtain ⟨Cms, hCms0, hms⟩ := mainSum_prop
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  set KM := (4 + 4 * 3 + (3 : ℝ) ^ 2) / 2 + Cms * ((2 + 3) ^ 3 + 3 + 3) with hKM
  have hKM0 : 0 ≤ KM := by positivity
  refine ⟨r * (KM + 1), by positivity, ?_⟩
  have hul := (tendsto_pow_u_div_l 2).eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))
  have hl5 := (tendsto_pow_l_div_sqrt 5).eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 3
    by norm_num))
  filter_upwards [eventually_scales, eventually_Zc, few_noninjective recip_prop piUpper_prop r hr,
    hul, hl5] with n hsc hZ hfew hul hl5
  obtain ⟨hZ1, hZ2, hZ4, hZl, hlZ1, hlZ2⟩ := hZ
  have hsc' := hsc
  obtain ⟨hw1, hwv, hvu, hv1, hu1, hul', hl1, hn2⟩ := hsc'
  have hl0 : 0 < l n := by linarith
  have hu2 : u n ^ 2 ≤ l n := by rw [div_lt_one hl0] at hul; linarith
  obtain ⟨hq2, hqn, hqsq, -, -⟩ := cutoff_facts hZ1 hZ2 hZ4
  obtain ⟨hL1, hL2⟩ := cutoff_log hZ1 hZ2 hZ4
  have hlog2 : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9; linarith
  have hlog2' : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hLA : |(l n - Real.log (n / Zc n : ℕ)) - u n - lv n| ≤ 3 * lw n := by
    rw [abs_le]; constructor <;> linarith
  have hL0 : 0 ≤ l n - Real.log (n / Zc n : ℕ) := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ Zc n by exact_mod_cast hZ1); linarith
  have hMS := MS_near_E (by norm_num) hCms0 (hms _ _ hq2 hqn hqsq) hsc hu2 hLA hL0
  rw [← hKM] at hMS
  have hMSl : E n - KM * errU n ≤ MS (n / Zc n) n := by
    have := (abs_le.1 hMS).1; linarith
  have hnon := noninj_sum_le hZ1 (by simpa using hfew) hqsq
  -- the non-injective part is at most `errU`
  have herr : 1 / l n ≤ errU n := by
    rw [errU, div_le_div_iff_of_pos_right hl0]; nlinarith
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hsq0 : 0 < Real.sqrt n := Real.sqrt_pos.2 hn0
  have hsmall : Real.sqrt n * ((1 + Real.log (Zc n)) * Zc n / n) ≤ errU n := by
    refine le_trans ?_ herr
    have hlogZ : 1 + Real.log (Zc n) ≤ 3 * l n := by linarith
    have hZ0 : (0 : ℝ) ≤ Zc n := Nat.cast_nonneg _
    have hsn : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt hn0.le
    rw [div_lt_div_iff₀ hsq0 (by norm_num)] at hl5
    rw [le_div_iff₀ hl0]
    calc Real.sqrt n * ((1 + Real.log (Zc n)) * Zc n / n) * l n
        ≤ Real.sqrt n * ((3 * l n) * l n ^ 2 / n) * l n := by gcongr
      _ = 3 * l n ^ 4 / Real.sqrt n := by
          rw [eq_div_iff hsq0.ne']
          rw [show Real.sqrt n * ((3 * l n) * l n ^ 2 / n) * l n * Real.sqrt n =
            (Real.sqrt n * Real.sqrt n) * (3 * l n ^ 4) / n by ring, hsn]
          field_simp
      _ ≤ 1 := by
          rw [div_le_one hsq0]
          have : l n ^ 4 ≤ l n ^ 5 := pow_le_pow_right₀ hl1 (by norm_num)
          linarith
  have hS := lower_at (r := r) hqsq
  have herr0 : 0 ≤ errU n := by rw [errU]; positivity
  constructor
  · have h1 := hS.1
    have : (r : ℝ) * (E n - KM * errU n - errU n) ≤
        r * (MS (n / Zc n) n - ∑ p ∈ (primesIoc (n / Zc n) n).filter
          (fun p => ¬ InjectiveP r n p), (harmonic (n / p) : ℝ) / p) := by
      gcongr; linarith
    have e : (r : ℝ) * (E n - KM * errU n - errU n) = r * E n - r * (KM + 1) * errU n := by ring
    linarith
  · have h1 := hS.2
    have : (r / 2 : ℝ) * (E n - KM * errU n - errU n) ≤
        (r / 2 : ℝ) * (MS (n / Zc n) n - ∑ p ∈ (primesIoc (n / Zc n) n).filter
          (fun p => ¬ InjectiveP r n p), (harmonic (n / p) : ℝ) / p) := by
      gcongr; linarith
    have e : (r / 2 : ℝ) * (E n - KM * errU n - errU n) =
        (r / 2 : ℝ) * E n - r * (KM + 1) * errU n / 2 := by ring
    have : 0 ≤ r * (KM + 1) * errU n := by positivity
    linarith

end HarmonicDigitSumsGaussianEdgeAndThreshold
