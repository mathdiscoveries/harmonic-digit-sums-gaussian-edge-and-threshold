/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import HarmonicDigitSumsGaussianEdgeAndThreshold.BoundsLower
public import HarmonicDigitSumsGaussianEdgeAndThreshold.ClassesC

/-!
# Assertion (d): the count `|V_r(n)| / K = r H_n − 2μ + O(u^(5/4) / √n)`

Step 7 of the written proof. Every point `x = b / L_n` of `V_r(n)` is locally admissible with
`X(t) ≤ x ≤ r H_n − X(t̃)`, where `t` is the large-prime tuple of the class of `x` and
`t̃ = σ − t` is the reflected tuple (Step 1b applied to `x` and to `r H_n − x`). Conversely,
by Proposition 4.1 and the reflection, every admissible point with
`X(t) + η ≤ x ≤ r H_n − X(t̃) − η` lies in `V_r(n)`. Counting class by class with (4.5),
dividing by `K = ∏_{p ≤ √n} |S_p| · |𝒯| · L_n / rad(L_n)`, and using that `t ↦ t̃` permutes
`𝒯` (so the average of `X(t̃)` is `μ`) gives
`r H_n − 2μ − 2η − δ ≤ |V_r(n)| / K ≤ r H_n − 2μ + δ`, with `η = C u (log u)^12 / √n` and
`δ = rad(L_n) / L_n ≤ 4 / n`. `count_at` states this as an absolute error of at most `2η + δ`.
-/

@[expose] public section

namespace HarmonicDigitSumsGaussianEdgeAndThreshold

open Finset Filter Topology Asymptotics
open scoped Classical

/-- The reflected tuple `t̃ = σ − t` on the large primes (Step 1c, (4.2)), `0` elsewhere. -/
noncomputable def reflT (r n : ℕ) (t : (p : ℕ) → ZMod p) : (p : ℕ) → ZMod p :=
  fun p => if p ∈ largePrimes n then sigmaP r n p - t p else 0

/-- (4.2): the reflected tuple of a tuple of `𝒯` lies in `𝒯`. -/
theorem reflT_mem {r n : ℕ} {t : (p : ℕ) → ZMod p} (ht : t ∈ TF r n) : reflT r n t ∈ TF r n := by
  unfold TF at ht ⊢
  rw [mem_boxF] at ht ⊢
  intro p
  refine ⟨fun hp => ?_, fun hp => by simp [reflT, hp]⟩
  simp only [reflT, hp, ite_true]
  exact mem_SF.2 (sigmaP_sub_mem (mem_SF.1 ((ht p).1 hp)))

/-- The reflection of tuples is an involution on `𝒯`. -/
theorem reflT_reflT {r n : ℕ} {t : (p : ℕ) → ZMod p} (ht : t ∈ TF r n) :
    reflT r n (reflT r n t) = t := by
  unfold TF at ht; rw [mem_boxF] at ht
  funext p
  by_cases hp : p ∈ largePrimes n
  · simp [reflT, hp]
  · simp [reflT, hp, (ht p).2 hp]

/-- The reflection permutes `𝒯`, so `X(t̃)` has the same sum (and average `μ`) as `X(t)`. -/
theorem sum_X_reflT (r n : ℕ) :
    ∑ t ∈ TF r n, X r n (reflT r n t) = ∑ t ∈ TF r n, X r n t :=
  Finset.sum_nbij' (reflT r n) (reflT r n) (fun _ ht => reflT_mem ht) (fun _ ht => reflT_mem ht)
    (fun _ ht => reflT_reflT ht) (fun _ ht => reflT_reflT ht) (fun _ _ => rfl)

/-- The numerator `B₀` of `r H_n = B₀ / L_n`. -/
theorem rH_eq_numer (r n : ℕ) :
    (r : ℝ) * (harmonic n : ℝ) = (numerN n (fun _ => r) : ℝ) / (Nat.lcmUpto n : ℝ) := by
  rw [rH_eq, digitSum_eq_numerN]

/-- Step 1c: the class of `r H_n − x` has the reflected large-prime tuple. -/
theorem largeTuple_reflect (r n : ℕ) (b : ℤ) :
    largeTuple n (numerN n (fun _ => r) - b) = reflT r n (largeTuple n b) := by
  funext p
  by_cases hp : p ∈ largePrimes n
  · simp [largeTuple, reflT, hp, sres_sub, sres_numerN_const (mem_largePrimes.1 hp).1]
  · simp [largeTuple, reflT, hp]

/-- The block `p · [1, m_p]` carries `r H_{m_p} / p` of `r H_n` (Step 1b, with all digits `r`). -/
theorem block_const {r n p : ℕ} (hp : p ∈ largePrimes n) :
    (r : ℝ) * (harmonic (mp n p) : ℝ) / p = ∑ k ∈ blockN n p, ((r : ℕ) : ℝ) / k := by
  have hp' := mem_largePrimes.1 hp
  rw [mp_eq_div hp'.1 hp'.2.1 hp'.2.2, blockN,
    Finset.sum_image (fun i _ j _ h => Nat.eq_of_mul_eq_mul_left hp'.1.pos h),
    harmonic_eq_sum_Icc, Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj0 : (j : ℝ) ≠ 0 := by simp at hj; exact_mod_cast (show j ≠ 0 by omega)
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp'.1.ne_zero
  push_cast
  field_simp

/-- The blocks of the large primes are disjoint parts of `[1, n]`, so
`∑_{√n < p ≤ n} r H_{m_p} / p ≤ r H_n`. -/
theorem sum_rH_mp_le (r n : ℕ) :
    ∑ p ∈ largePrimes n, (r : ℝ) * (harmonic (mp n p) : ℝ) / p ≤ (r : ℝ) * (harmonic n : ℝ) := by
  calc ∑ p ∈ largePrimes n, (r : ℝ) * (harmonic (mp n p) : ℝ) / p
      = ∑ p ∈ largePrimes n, ∑ k ∈ blockN n p, ((r : ℕ) : ℝ) / k :=
        Finset.sum_congr rfl fun p hp => block_const hp
    _ = ∑ k ∈ (largePrimes n).biUnion (blockN n), ((r : ℕ) : ℝ) / k := by
        rw [Finset.sum_biUnion]
        intro p hp q hq hpq
        exact blockN_disjoint hp hq hpq
    _ ≤ digitSum n (fun _ => r) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
        intro k hk
        obtain ⟨p, hp, hk⟩ := Finset.mem_biUnion.1 hk
        exact blockN_subset (mem_largePrimes.1 hp).1.pos hk
    _ = _ := (rH_eq r n).symm

/-- (4.3) summed over the large primes: `X(t) + X(t̃) ≤ r H_n` for `t ∈ 𝒯`. -/
theorem X_add_X_reflT_le {r n : ℕ} {t : (p : ℕ) → ZMod p} (ht : t ∈ TF r n) :
    X r n t + X r n (reflT r n t) ≤ (r : ℝ) * (harmonic n : ℝ) := by
  have ht' := mem_boxF.1 ht
  refine le_trans ?_ (sum_rH_mp_le r n)
  rw [X, X, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun p hp => ?_
  have hs := mem_SF.1 ((ht' p).1 hp)
  simp only [reflT, hp, ite_true]
  rw [← add_div]
  exact div_le_div_of_nonneg_right (d_add_d_reflect_le hs) (Nat.cast_nonneg p)

/-- Step 1b for `x` and for `r H_n − x`: a point of `V_r(n)` is admissible and lies between
`X(t)` and `r H_n − X(t̃)` for the tuple `t` of its class. -/
theorem mem_V_bounds {r n : ℕ} {x : ℝ} (hx : x ∈ V r n) :
    ∃ b : ℤ, x = b / (Nat.lcmUpto n : ℝ) ∧ AdmNum r n b ∧
      X r n (largeTuple n b) ≤ x ∧ x ≤ (r : ℝ) * (harmonic n : ℝ) -
        X r n (reflT r n (largeTuple n b)) := by
  obtain ⟨b, hbx, -⟩ := locallyAdmissible_of_mem_V hx
  have hb : AdmNum r n b := by
    have := locallyAdmissible_of_mem_V hx
    rw [hbx] at this; exact locallyAdmissible_div_iff.1 this
  refine ⟨b, hbx, hb, ?_, ?_⟩
  · rw [X_largeTuple]; exact Dnum_le_of_mem_V hx hbx
  · have h2 := mem_V_reflect hx
    have heq : (r : ℝ) * (harmonic n : ℝ) - x =
        ((numerN n (fun _ => r) - b : ℤ) : ℝ) / (Nat.lcmUpto n : ℝ) := by
      rw [rH_eq_numer, hbx]; push_cast; ring
    have h3 := Dnum_le_of_mem_V h2 heq
    rw [← X_largeTuple, largeTuple_reflect] at h3
    linarith

/-- Step 7, lower inclusion: Proposition 4.1 (at the height `n`, with slack `η`) and the
reflection put every admissible point of `[X(t) + η, r H_n − X(t̃) − η]` into `V_r(n)`. -/
theorem mem_V_of_bounds {r n : ℕ} {η : ℝ}
    (hcomp : ∀ b : ℤ, AdmNum r n b →
      Dnum r n b + η ≤ (b : ℝ) / (Nat.lcmUpto n : ℝ) →
      (b : ℝ) / (Nat.lcmUpto n : ℝ) ≤ (r : ℝ) * (harmonic n : ℝ) / 2 →
      (b : ℝ) / (Nat.lcmUpto n : ℝ) ∈ V r n)
    (b : ℤ) (hb : AdmNum r n b)
    (h1 : X r n (largeTuple n b) + η ≤ (b : ℝ) / (Nat.lcmUpto n : ℝ))
    (h2 : (b : ℝ) / (Nat.lcmUpto n : ℝ) ≤
      (r : ℝ) * (harmonic n : ℝ) - X r n (reflT r n (largeTuple n b)) - η) :
    (b : ℝ) / (Nat.lcmUpto n : ℝ) ∈ V r n := by
  by_cases h : (b : ℝ) / (Nat.lcmUpto n : ℝ) ≤ (r : ℝ) * (harmonic n : ℝ) / 2
  · rw [X_largeTuple] at h1; exact hcomp b hb h1 h
  · push Not at h
    have heq : (r : ℝ) * (harmonic n : ℝ) - (b : ℝ) / (Nat.lcmUpto n : ℝ) =
        ((numerN n (fun _ => r) - b : ℤ) : ℝ) / (Nat.lcmUpto n : ℝ) := by
      rw [rH_eq_numer]; push_cast; ring
    have hb' : AdmNum r n (numerN n (fun _ => r) - b) := by
      have := locallyAdmissible_reflect (locallyAdmissible_div_iff.2 hb)
      rw [heq] at this; exact locallyAdmissible_div_iff.1 this
    have hX : Dnum r n (numerN n (fun _ => r) - b) = X r n (reflT r n (largeTuple n b)) := by
      rw [← X_largeTuple, largeTuple_reflect]
    have hin := hcomp _ hb' (by rw [hX, ← heq]; linarith) (by rw [← heq]; linarith)
    rw [← heq] at hin
    exact mem_V_reflect_iff.1 hin

/-- The sum over `𝒯` of `(G(t) − 2a) · D − 1` for `G(t) = r H_n − X(t) − X(t̃)`. -/
theorem sum_reflect_form (r n : ℕ) (a D : ℝ) :
    ∑ t ∈ TF r n, (((r : ℝ) * (harmonic n : ℝ) - X r n (reflT r n t) - a - (X r n t + a)) * D - 1) =
      (TF r n).card * (((r : ℝ) * (harmonic n : ℝ) - 2 * a - 2 * mu r n) * D - 1) := by
  have hT : (0 : ℝ) < (TF r n).card := by exact_mod_cast card_TF_pos r n
  have hmu : ∑ t ∈ TF r n, X r n t = (TF r n).card * mu r n := by
    rw [mu_eq]; field_simp
  have : ∀ t, (((r : ℝ) * (harmonic n : ℝ) - X r n (reflT r n t) - a - (X r n t + a)) * D - 1) =
      (((r : ℝ) * (harmonic n : ℝ) - 2 * a) * D - 1) - X r n (reflT r n t) * D - X r n t * D := by
    intro t; ring
  simp_rw [this]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
    sum_X_reflT, hmu, Finset.sum_const, nsmul_eq_mul]
  ring

/-- Step 7 at one height, given Proposition 4.1 at that height with slack `η ≥ 0`:
`|V_r(n)| / K` differs from `r H_n − 2μ` by at most `2η + δ`. The proof obtains the sharper
upper error `δ` before it takes absolute values. -/
theorem count_at {r n : ℕ} {η : ℝ} (hη : 0 ≤ η)
    (hcomp : ∀ b : ℤ, AdmNum r n b →
      Dnum r n b + η ≤ (b : ℝ) / (Nat.lcmUpto n : ℝ) →
      (b : ℝ) / (Nat.lcmUpto n : ℝ) ≤ (r : ℝ) * (harmonic n : ℝ) / 2 →
      (b : ℝ) / (Nat.lcmUpto n : ℝ) ∈ V r n) :
    |((V r n).ncard : ℝ) / (K r n : ℝ) - ((r : ℝ) * (harmonic n : ℝ) - 2 * mu r n)| ≤
      2 * η + (primorial n : ℝ) / (Nat.lcmUpto n : ℝ) := by
  have hcs := count_sum r n (V r n) (X r n)
    (fun t => (r : ℝ) * (harmonic n : ℝ) - X r n (reflT r n t))
    (fun t => X r n t + η) (fun t => (r : ℝ) * (harmonic n : ℝ) - X r n (reflT r n t) - η)
    (fun x hx => mem_V_bounds hx) (fun b hb h1 h2 => mem_V_of_bounds hcomp b hb h1 h2)
    (fun t ht => by have := X_add_X_reflT_le ht; linarith)
  obtain ⟨-, hlo, hhi⟩ := hcs
  have hL0 := lcm_pos_real n
  have hR0 : (0 : ℝ) < (primorial n : ℝ) := by exact_mod_cast primorial_pos n
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = (Nat.lcmUpto n : ℝ) / (primorial n : ℝ) := ⟨_, rfl⟩
  have hD0 : 0 < D := by rw [hD]; positivity
  have hRL : (primorial n : ℝ) / (Nat.lcmUpto n : ℝ) = 1 / D := by rw [hD]; field_simp
  have hlo2 : ∑ t ∈ TF r n, (((r : ℝ) * (harmonic n : ℝ) - X r n (reflT r n t) - η -
      (X r n t + η)) * (Nat.lcmUpto n : ℝ) / (primorial n : ℝ) - 1) =
      (TF r n).card * (((r : ℝ) * (harmonic n : ℝ) - 2 * η - 2 * mu r n) * D - 1) := by
    rw [← sum_reflect_form r n η D]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [hD]; ring
  have hhi2 : ∑ t ∈ TF r n, (((r : ℝ) * (harmonic n : ℝ) - X r n (reflT r n t) -
      X r n t) * (Nat.lcmUpto n : ℝ) / (primorial n : ℝ) + 1) =
      (TF r n).card * (((r : ℝ) * (harmonic n : ℝ) - 2 * 0 - 2 * mu r n) * D - 1) +
        2 * (TF r n).card := by
    have : ∑ t ∈ TF r n, (((r : ℝ) * (harmonic n : ℝ) - X r n (reflT r n t) -
        X r n t) * (Nat.lcmUpto n : ℝ) / (primorial n : ℝ) + 1) =
        ∑ t ∈ TF r n, ((((r : ℝ) * (harmonic n : ℝ) - X r n (reflT r n t) - 0 -
          (X r n t + 0)) * D - 1) + 2) := by
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [hD]; ring
    rw [this, Finset.sum_add_distrib, sum_reflect_form, Finset.sum_const, nsmul_eq_mul]
    ring
  rw [hlo2] at hlo
  rw [hhi2] at hhi
  have hK : (K r n : ℝ) = (Nsmall r n : ℝ) * (TF r n).card * D := by rw [K_eq, hD]
  have hN : (0 : ℝ) < Nsmall r n := by exact_mod_cast Nsmall_pos r n
  have hT : (0 : ℝ) < (TF r n).card := by exact_mod_cast card_TF_pos r n
  have hKpos : 0 < (Nsmall r n : ℝ) * (TF r n).card * D := by positivity
  rw [hK, hRL, abs_le]
  obtain ⟨Vc, hVc⟩ : ∃ Vc : ℝ, Vc = ((V r n).ncard : ℝ) := ⟨_, rfl⟩
  rw [← hVc] at hlo hhi ⊢
  obtain ⟨G, hG⟩ : ∃ G : ℝ, G = (r : ℝ) * (harmonic n : ℝ) - 2 * mu r n := ⟨_, rfl⟩
  have hlo3 : (Nsmall r n : ℝ) * (TF r n).card * D * (G - 2 * η - 1 / D) ≤ Vc := by
    refine le_trans (le_of_eq ?_) hlo
    rw [hG]; field_simp; ring
  have hhi3 : Vc ≤ (Nsmall r n : ℝ) * (TF r n).card * D * (G + 1 / D) := by
    refine hhi.trans (le_of_eq ?_)
    rw [hG]; field_simp; ring
  rw [← hG]
  constructor
  · have := (le_div_iff₀' hKpos).2 hlo3
    linarith
  · have := (div_le_iff₀' hKpos).2 hhi3
    linarith

/-- `(log u)^12 ≤ u^(1/4)` once `(log u)^48 ≤ u`. -/
theorem lv12_le {n : ℕ} (hlv : 0 ≤ lv n) (h : lv n ^ 48 ≤ u n) :
    lv n ^ 12 ≤ u n ^ (1 / 4 : ℝ) := by
  have e : lv n ^ 12 = (lv n ^ 48) ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hlv]; norm_num
  rw [e]
  exact Real.rpow_le_rpow (by positivity) h (by norm_num)

/-- The error `2η + δ` of Step 7 is `O(u^(5/4) / √n)`. -/
theorem err_le {n : ℕ} {C : ℝ} (hC : 0 < C) (hn : 1 ≤ n) (hu : 1 ≤ u n) (hlv : 0 ≤ lv n)
    (h48 : lv n ^ 48 ≤ u n) :
    2 * (C * u n * Real.log (u n) ^ 12 / Real.sqrt n) + 4 / n ≤
      (2 * C + 4) * (u n ^ (5 / 4 : ℝ) / Real.sqrt n) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hs1 : 1 ≤ Real.sqrt n := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hn'
  have hsn : Real.sqrt n ≤ n := by
    have := Real.mul_self_sqrt (show (0 : ℝ) ≤ n by linarith)
    nlinarith
  have hs0 : 0 < Real.sqrt n := by linarith
  have h54 : u n ^ (5 / 4 : ℝ) = u n * u n ^ (1 / 4 : ℝ) := by
    rw [show (5 / 4 : ℝ) = 1 + 1 / 4 by norm_num, Real.rpow_add (by linarith), Real.rpow_one]
  have hu54 : 1 ≤ u n ^ (5 / 4 : ℝ) := Real.one_le_rpow hu (by norm_num)
  have h1 : C * u n * Real.log (u n) ^ 12 / Real.sqrt n ≤ C * (u n ^ (5 / 4 : ℝ) / Real.sqrt n) := by
    rw [mul_div_assoc', div_le_div_iff_of_pos_right hs0, h54, mul_assoc]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by linarith)) hC.le
    exact lv12_le hlv h48
  have h2 : 4 / (n : ℝ) ≤ 4 * (u n ^ (5 / 4 : ℝ) / Real.sqrt n) := by
    rw [mul_div_assoc', div_le_div_iff₀ (by linarith) hs0]
    nlinarith
  linarith

/-- **Assertion (d).** `|V_r(n)| / K = r H_n − 2μ + O(u^(5/4) / √n)`, from Proposition 4.1. -/
theorem count_of (r : ℕ) (hr : 1 ≤ r) (hcomp : CompletionProp r) :
    (fun n : ℕ => ((V r n).ncard : ℝ) / (K r n : ℝ) - ((r : ℝ) * (harmonic n : ℝ) - 2 * mu r n))
      =O[atTop] (fun n : ℕ => u n ^ (5 / 4 : ℝ) / Real.sqrt n) := by
  obtain ⟨C, hC, hev⟩ := hcomp
  have h48 := (tendsto_pow_lv_div_u 48).eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))
  refine IsBigO.of_bound (2 * C + 4) ?_
  filter_upwards [hev, h48, eventually_scales, eventually_ge_atTop 1] with n hn h48n hsc hn1
  obtain ⟨-, -, -, hlv1, hu1, -, -, -⟩ := hsc
  have hu0 : 0 < u n := by linarith
  have h48' : lv n ^ 48 ≤ u n := by
    rw [div_lt_one hu0] at h48n; exact h48n.le
  have hη : 0 ≤ C * u n * Real.log (u n) ^ 12 / Real.sqrt n :=
    div_nonneg (mul_nonneg (mul_nonneg hC.le hu0.le)
      (pow_nonneg (show (0 : ℝ) ≤ Real.log (u n) by unfold lv at hlv1; linarith) _))
      (Real.sqrt_nonneg _)
  have hcnt := count_at hη hn
  have hδ := delta_le n hn1
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg (Real.rpow_nonneg hu0.le _) (Real.sqrt_nonneg _))]
  have := err_le hC hn1 hu1 (by linarith) h48'
  linarith

end HarmonicDigitSumsGaussianEdgeAndThreshold
