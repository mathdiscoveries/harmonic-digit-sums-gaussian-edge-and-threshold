/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import HarmonicDigitSumsGaussianEdgeAndThreshold.BoundsLocal
public import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Step 4 at a fixed `n`: upper bounds for `X`, `μ`, `σ²` and the largest summand

Fix `n` and an integer height `F_n ≥ 1` such that every residue modulo every prime `p ≤ n`
has a short cover of height `F_n` (`CoverAt`). Put `y = ⌊n / F_n⌋` and assume `n ≤ y²`,
so that every prime `p > y` is a prime `p > √n`. Then:

* (4.9): `d_p(s) / p ≤ 4 F_n / n` for `√n < p ≤ y`;
* (4.10) at fixed `n`: `X(t) ≤ π(y) · 4F_n/n + r ∑_{y<p≤n} H_{⌊n/p⌋}/p`, and the same with
  `r/2` for `μ` (by (4.8));
* the bounds of (6b) for `σ²` and of (4.11) for the largest summand.

The asymptotic form is `upper_asymp` in `BoundsW`.
-/

@[expose] public section

namespace HarmonicDigitSumsGaussianEdgeAndThreshold

open Finset
open scoped Classical

/-- Every residue modulo every prime `p ≤ n` is covered by a set of integers in `[1, F]`
with real reciprocal sum at most `1` (Corollary 2.7 at the height `F`). -/
def CoverAt (n F : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ≤ n → ∀ h : ZMod p, ∃ B : Finset ℕ, (∀ b ∈ B, 1 ≤ b ∧ b ≤ F) ∧
    ∑ b ∈ B, ((b : ℕ) : ZMod p)⁻¹ = h ∧ ∑ b ∈ B, (1 : ℝ) / b ≤ 1

variable {r n : ℕ}

/-- (4.9), Step 4b: for a prime `√n < p ≤ n / F` and every residue `s`,
`d_p(s) / p ≤ 4F / n`. -/
theorem d_div_le_dilate (hr : 1 ≤ r) {F : ℕ} (hF : 1 ≤ F) (hcov : CoverAt n F) {p : ℕ}
    (hp : p ∈ largePrimes n) (hpy : p ≤ n / F) (s : ZMod p) :
    d r n p s / p ≤ 4 * F / n := by
  obtain ⟨hpp, hpn, hn2⟩ := mem_largePrimes.1 hp
  have hm : mp n p = n / p := mp_eq_div hpp hpn hn2
  have hpF : p * F ≤ n := (Nat.le_div_iff_mul_le (by omega)).1 hpy
  have hFm : F ≤ mp n p := by
    rw [hm]; exact (Nat.le_div_iff_mul_le hpp.pos).2 (by rw [mul_comm]; exact hpF)
  set T := mp n p / F with hT
  have hT1 : 1 ≤ T := (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
  have hmp : mp n p < p := by
    rw [hm]; exact (Nat.div_lt_iff_lt_mul hpp.pos).2 (by nlinarith)
  have hTp : T < p := lt_of_le_of_lt (Nat.div_le_self _ _) hmp
  obtain ⟨B, hB, hres, hsum⟩ := hcov p hpp hpn ((T : ZMod p) * s)
  have hB' : ∀ b ∈ B, 1 ≤ b ∧ T * b ≤ mp n p := fun b hb =>
    ⟨(hB b hb).1, (Nat.mul_le_mul_left T (hB b hb).2).trans (Nat.div_mul_le_self _ _)⟩
  have h1 := d_le_of_cover hr hpp hT1 hTp hB' s hres
  have hTpos : (0 : ℝ) < T := by exact_mod_cast hT1
  have h2 : d r n p s ≤ 1 / T := h1.trans (div_le_div_of_nonneg_right hsum hTpos.le)
  -- `m < 2 T F` and `n < 2 m p`
  have hmT : mp n p < 2 * T * F := by
    have := Nat.div_add_mod (mp n p) F
    have hmod := Nat.mod_lt (mp n p) (show 0 < F by omega)
    nlinarith
  have hnm : n < 2 * mp n p * p := by
    rw [hm]
    have := Nat.div_add_mod n p
    have hmod := Nat.mod_lt n hpp.pos
    have : 1 ≤ n / p := (Nat.le_div_iff_mul_le hpp.pos).2 (by omega)
    nlinarith
  have hkey : (n : ℝ) ≤ 4 * F * (T * p) := by
    have : n ≤ 4 * F * (T * p) := by nlinarith
    exact_mod_cast this
  have hp' : (0 : ℝ) < p := by exact_mod_cast hpp.pos
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  calc d r n p s / p ≤ 1 / T / p := div_le_div_of_nonneg_right h2 hp'.le
    _ = 1 / (T * p) := by rw [div_div]
    _ ≤ 4 * F / n := by
        rw [div_le_div_iff₀ (by positivity) hn']
        linarith

/-- For `p > y = ⌊n/F⌋` one has `⌊n/p⌋ < F`, so `H_{⌊n/p⌋} ≤ 1 + log F`. -/
theorem harmonic_div_le {F p : ℕ} (hF : 1 ≤ F) (hp : n / F < p) :
    (harmonic (n / p) : ℝ) ≤ 1 + Real.log F := by
  have hlt : n / p < F := by
    rcases Nat.eq_zero_or_pos p with h | h
    · subst h; exact absurd hp (Nat.not_lt_zero _)
    have : n < F * p := by
      have := (Nat.div_lt_iff_lt_mul (show 0 < F by omega)).1 hp; linarith [mul_comm p F]
    exact (Nat.div_lt_iff_lt_mul h).2 this
  refine (harmonic_le_one_add_log _).trans ?_
  rcases Nat.eq_zero_or_pos (n / p) with h0 | h0
  · rw [h0]; simp only [Nat.cast_zero, Real.log_zero, add_zero]
    have := Real.log_nonneg (show (1 : ℝ) ≤ F by exact_mod_cast hF); linarith
  · have h1 : (0 : ℝ) < ((n / p : ℕ) : ℝ) := by exact_mod_cast h0
    have h2 : ((n / p : ℕ) : ℝ) ≤ (F : ℝ) := by exact_mod_cast hlt.le
    linarith [Real.log_le_log h1 h2]

/-- With `n ≤ y²`, the primes `p > y` that are at most `n` are exactly the primes
`√n < p ≤ n` above `y`. -/
theorem largePrimes_filter_gt {y : ℕ} (hyn : n ≤ y ^ 2) :
    (largePrimes n).filter (fun p => ¬ p ≤ y) = primesIoc y n := by
  ext p
  simp only [Finset.mem_filter, mem_largePrimes, primesIoc, Finset.mem_Ioc, not_le]
  constructor
  · rintro ⟨⟨hp, hpn, -⟩, hy⟩; exact ⟨⟨hy, hpn⟩, hp⟩
  · rintro ⟨⟨hy, hpn⟩, hp⟩
    refine ⟨⟨hp, hpn, ?_⟩, hy⟩
    have : y ^ 2 < p ^ 2 := Nat.pow_lt_pow_left hy (by norm_num)
    omega

theorem largePrimes_filter_le_subset (y : ℕ) :
    (largePrimes n).filter (fun p => p ≤ y) ⊆ primesIoc 0 y := by
  intro p hp
  simp only [Finset.mem_filter, mem_largePrimes] at hp
  simp only [primesIoc, Finset.mem_filter, Finset.mem_Ioc]
  exact ⟨⟨hp.1.1.pos, hp.2⟩, hp.1.1⟩

/-- A sum over `√n < p ≤ n`, split at `y`: the primes up to `y` are bounded termwise by
`B₁`, the primes above `y` by `g p`. -/
theorem sum_largePrimes_split_le {y : ℕ} (hyn : n ≤ y ^ 2) (f g : ℕ → ℝ) {B₁ : ℝ}
    (hB₁ : 0 ≤ B₁) (h1 : ∀ p ∈ largePrimes n, p ≤ y → f p ≤ B₁)
    (h2 : ∀ p ∈ primesIoc y n, f p ≤ g p) :
    ∑ p ∈ largePrimes n, f p ≤ ((primesIoc 0 y).card : ℝ) * B₁ + ∑ p ∈ primesIoc y n, g p := by
  rw [← Finset.sum_filter_add_sum_filter_not (largePrimes n) (fun p => p ≤ y),
    largePrimes_filter_gt hyn]
  gcongr ?_ + ?_
  · calc ∑ p ∈ (largePrimes n).filter (fun p => p ≤ y), f p
        ≤ ∑ _p ∈ (largePrimes n).filter (fun p => p ≤ y), B₁ := Finset.sum_le_sum fun p hp => by
          rw [Finset.mem_filter] at hp; exact h1 p hp.1 hp.2
      _ = ((largePrimes n).filter (fun p => p ≤ y)).card * B₁ := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((primesIoc 0 y).card : ℝ) * B₁ := by
          gcongr; exact largePrimes_filter_le_subset y
  · exact Finset.sum_le_sum h2

theorem mp_eq_of_mem {n p : ℕ} (hp : p ∈ primesIoc 0 n ∨ p ∈ largePrimes n) (h2 : n < p ^ 2) :
    mp n p = n / p := by
  rcases hp with hp | hp
  · simp only [primesIoc, Finset.mem_filter, Finset.mem_Ioc] at hp
    exact mp_eq_div hp.2 hp.1.2 h2
  · exact mp_eq_div (mem_largePrimes.1 hp).1 (mem_largePrimes.1 hp).2.1 h2

/-- (4.10) at fixed `n`, for `W`: every `X(t)` is at most
`π(y) · 4F/n + r ∑_{y<p≤n} H_{⌊n/p⌋} / p`. -/
theorem X_le_split (hr : 1 ≤ r) {F : ℕ} (hF : 1 ≤ F) (hcov : CoverAt n F)
    (hyn : n ≤ (n / F) ^ 2) {t : (p : ℕ) → ZMod p} (ht : t ∈ TF r n) :
    X r n t ≤ ((primesIoc 0 (n / F)).card : ℝ) * (4 * F / n) +
      ∑ p ∈ primesIoc (n / F) n, r * (harmonic (n / p) : ℝ) / p := by
  rw [X]
  refine sum_largePrimes_split_le hyn _ _ (by positivity) (fun p hp hpy => ?_) (fun p hp => ?_)
  · exact d_div_le_dilate hr hF hcov hp hpy _
  · have hp' : p ∈ largePrimes n := by
      rw [← largePrimes_filter_gt hyn] at hp; exact (Finset.mem_filter.1 hp).1
    have hts : t p ∈ S r n p := mem_SF.1 ((mem_boxF.1 ht p).1 hp')
    rw [← mp_eq_of_mem (Or.inr hp') (mem_largePrimes.1 hp').2.2]
    exact div_le_div_of_nonneg_right (d_le_rH hts) (Nat.cast_nonneg _)

/-- (4.10) at fixed `n`, for `μ`, using (4.8) above `y`. -/
theorem mu_le_split (hr : 1 ≤ r) {F : ℕ} (hF : 1 ≤ F) (hcov : CoverAt n F)
    (hyn : n ≤ (n / F) ^ 2) :
    mu r n ≤ ((primesIoc 0 (n / F)).card : ℝ) * (4 * F / n) +
      ∑ p ∈ primesIoc (n / F) n, r * (harmonic (n / p) : ℝ) / 2 / p := by
  rw [mu_eq_sum]
  refine sum_largePrimes_split_le hyn _ _ (by positivity) (fun p hp hpy => ?_) (fun p hp => ?_)
  · exact meanP_le_of_le fun s _ => d_div_le_dilate hr hF hcov hp hpy s
  · have hp' : p ∈ largePrimes n := by
      rw [← largePrimes_filter_gt hyn] at hp; exact (Finset.mem_filter.1 hp).1
    rw [← mp_eq_of_mem (Or.inr hp') (mem_largePrimes.1 hp').2.2]
    exact meanP_le r n p

/-- (4.11): the largest summand `d_p(s)/p` is at most `(4 + r(1 + log F)) F / n`. -/
theorem d_div_le_max (hr : 1 ≤ r) {F : ℕ} (hF : 1 ≤ F) (hcov : CoverAt n F) {p : ℕ}
    (hp : p ∈ largePrimes n) {s : ZMod p} (hs : s ∈ S r n p) :
    d r n p s / p ≤ (4 + r * (1 + Real.log F)) * F / n := by
  obtain ⟨hpp, hpn, hn2⟩ := mem_largePrimes.1 hp
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by have := hpp.two_le; omega)
  have hlogF : 0 ≤ Real.log F := Real.log_nonneg (by exact_mod_cast hF)
  by_cases hpy : p ≤ n / F
  · refine (d_div_le_dilate hr hF hcov hp hpy s).trans ?_
    rw [div_le_div_iff_of_pos_right hn']
    have : (0 : ℝ) ≤ r * (1 + Real.log F) * F := by positivity
    nlinarith
  · push Not at hpy
    have hH := harmonic_div_le (n := n) hF hpy
    have hd := d_le_rH hs
    rw [mp_eq_div hpp hpn hn2] at hd
    have hpF : (n : ℝ) < F * p := by
      have := (Nat.div_lt_iff_lt_mul (show 0 < F by omega)).1 hpy
      exact_mod_cast (by linarith [mul_comm p F] : n < F * p)
    have hp' : (0 : ℝ) < p := by exact_mod_cast hpp.pos
    have hdF : d r n p s ≤ r * (1 + Real.log F) := hd.trans (by gcongr)
    have hd0 := d_nonneg hs
    rw [div_le_div_iff₀ hp' hn']
    have : (4 : ℝ) * F * p ≥ 0 := by positivity
    nlinarith

/-- (6b) at fixed `n`, the upper bound for `σ²`. -/
theorem sigma_sq_le_split (hr : 1 ≤ r) {F : ℕ} (hF : 1 ≤ F) (hcov : CoverAt n F)
    (hyn : n ≤ (n / F) ^ 2) :
    sigma r n ^ 2 ≤ ((primesIoc 0 (n / F)).card : ℝ) * (4 * F / n) ^ 2 +
      (r * (1 + Real.log F)) ^ 2 * ∑ p ∈ primesIoc (n / F) n, (1 : ℝ) / (p : ℝ) ^ 2 := by
  rw [sigma_sq_eq_sum, Finset.mul_sum]
  refine sum_largePrimes_split_le hyn _ _ (by positivity) (fun p hp hpy => ?_) (fun p hp => ?_)
  · exact varP_le fun s _ => d_div_le_dilate hr hF hcov hp hpy s
  · have hp' : p ∈ largePrimes n := by
      rw [← largePrimes_filter_gt hyn] at hp; exact (Finset.mem_filter.1 hp).1
    obtain ⟨hpp, hpn, hn2⟩ := mem_largePrimes.1 hp'
    have hpy : n / F < p := by
      simp only [primesIoc, Finset.mem_filter, Finset.mem_Ioc] at hp; exact hp.1.1
    have hH := harmonic_div_le (n := n) hF hpy
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hpp.pos
    calc varP r n p ≤ (r * (1 + Real.log F) / p) ^ 2 := varP_le fun s hs => by
          have hd := d_le_rH (mem_SF.1 hs)
          rw [mp_eq_div hpp hpn hn2] at hd
          exact div_le_div_of_nonneg_right (hd.trans (by gcongr)) hp0.le
      _ = (r * (1 + Real.log F)) ^ 2 * (1 / (p : ℝ) ^ 2) := by rw [div_pow, mul_one_div]

end HarmonicDigitSumsGaussianEdgeAndThreshold
