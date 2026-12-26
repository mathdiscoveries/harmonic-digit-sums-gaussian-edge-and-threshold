/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Algebra.Order.Field.GeomSum

/-!
# Mertens' first estimate from Chebyshev's bound

`A(N) = ∑_{p ≤ N} (log p) / p = log N + O(1)`. The written proof derives this, (P3), from
the prime number theorem with a remainder; here it is proved from Chebyshev's bound
`ψ(x) ≤ (log 4 + 4) x` (Mathlib's `Chebyshev.psi_le_const_mul_self`) through
`log N! = ∑_{d ≤ N} Λ(d) ⌊N / d⌋`.
-/

@[expose] public section

namespace HarmonicDigitSumsGaussianEdgeAndThreshold

open Finset Real ArithmeticFunction
open scoped Nat

/-- `∑_{d ≤ N} Λ(d) / d`. -/
noncomputable def AL (N : ℕ) : ℝ := ∑ d ∈ Ioc 0 N, Λ d / d

/-- `A(N) = ∑_{p ≤ N} (log p) / p`. -/
noncomputable def AP (N : ℕ) : ℝ := ∑ p ∈ (Ioc 0 N).filter Nat.Prime, Real.log p / p

theorem log_factorial_eq_sum_log (N : ℕ) :
    Real.log (N ! : ℝ) = ∑ m ∈ Ioc 0 N, Real.log m := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity) (by positivity), ih,
      Finset.sum_Ioc_succ_top (Nat.zero_le _)]
    ring

/-- `log N! = ∑_{d ≤ N} Λ(d) ⌊N / d⌋`. -/
theorem log_factorial_eq (N : ℕ) :
    Real.log (N ! : ℝ) = ∑ d ∈ Ioc 0 N, Λ d * ((N / d : ℕ) : ℝ) := by
  rw [log_factorial_eq_sum_log]
  have h1 : ∀ m ∈ Ioc 0 N, Real.log m = ∑ d ∈ m.divisors, Λ d := fun m _ =>
    vonMangoldt_sum.symm
  rw [Finset.sum_congr rfl h1]
  rw [Finset.sum_comm' (t' := Ioc 0 N) (s' := fun d => (Ioc 0 N).filter (d ∣ ·))]
  · refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.sum_const, nsmul_eq_mul, Nat.Ioc_filter_dvd_card_eq_div, mul_comm]
  · intro m d
    simp only [Finset.mem_Ioc, Nat.mem_divisors, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hm0, hmN⟩, hdm, -⟩
      have := Nat.le_of_dvd hm0 hdm
      exact ⟨⟨⟨hm0, hmN⟩, hdm⟩, Nat.pos_of_dvd_of_pos hdm hm0, this.trans hmN⟩
    · rintro ⟨⟨⟨hm0, hmN⟩, hdm⟩, -, -⟩
      exact ⟨⟨hm0, hmN⟩, hdm, by omega⟩

theorem log_factorial_le (N : ℕ) : Real.log (N ! : ℝ) ≤ N * Real.log N := by
  rw [log_factorial_eq_sum_log]
  calc ∑ m ∈ Ioc 0 N, Real.log m ≤ ∑ _m ∈ Ioc 0 N, Real.log N :=
        Finset.sum_le_sum fun m hm => by
          simp only [Finset.mem_Ioc] at hm
          exact Real.log_le_log (by exact_mod_cast hm.1) (by exact_mod_cast hm.2)
    _ = N * Real.log N := by simp

theorem log_factorial_ge (N : ℕ) : N * Real.log N - N ≤ Real.log (N ! : ℝ) := by
  have h := Real.pow_div_factorial_le_exp (N : ℝ) (Nat.cast_nonneg N) N
  have hf : (0 : ℝ) < N ! := by exact_mod_cast Nat.factorial_pos N
  rcases Nat.eq_zero_or_pos N with h0 | hN
  · subst h0; simp
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have h2 := Real.log_le_log (by positivity) h
  rw [Real.log_exp, Real.log_div (by positivity) hf.ne', Real.log_pow] at h2
  linarith

theorem psi_nat_eq (N : ℕ) : Chebyshev.psi N = ∑ d ∈ Ioc 0 N, Λ d := by
  rw [Chebyshev.psi, Nat.floor_natCast]

/-- `log N − 1 ≤ ∑_{d ≤ N} Λ(d) / d` for `N ≥ 1`. -/
theorem AL_ge {N : ℕ} (hN : 1 ≤ N) : Real.log N - 1 ≤ AL N := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have h1 : Real.log (N ! : ℝ) ≤ N * AL N := by
    rw [log_factorial_eq, AL, Finset.mul_sum]
    refine Finset.sum_le_sum fun d hd => ?_
    have hd0 : (0 : ℝ) < d := by simp at hd; exact_mod_cast hd.1
    have : ((N / d : ℕ) : ℝ) ≤ N / d := Nat.cast_div_le
    calc Λ d * ((N / d : ℕ) : ℝ) ≤ Λ d * (N / d) :=
          mul_le_mul_of_nonneg_left this vonMangoldt_nonneg
      _ = N * (Λ d / d) := by ring
  have h2 := log_factorial_ge N
  have : N * (Real.log N - 1) ≤ N * AL N := by nlinarith
  exact le_of_mul_le_mul_left this hNr

/-- `∑_{d ≤ N} Λ(d) / d ≤ log N + log 4 + 4` for `N ≥ 1`. -/
theorem AL_le {N : ℕ} (hN : 1 ≤ N) : AL N ≤ Real.log N + (Real.log 4 + 4) := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have h1 : N * AL N - Chebyshev.psi N ≤ Real.log (N ! : ℝ) := by
    rw [log_factorial_eq, AL, Finset.mul_sum, psi_nat_eq, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun d hd => ?_
    have hd0 : (0 : ℝ) < d := by simp at hd; exact_mod_cast hd.1
    have hfl : (N : ℝ) / d - 1 ≤ ((N / d : ℕ) : ℝ) := by
      have := Nat.lt_div_mul_add (a := N) (b := d) (by simp at hd; omega)
      have h3 : (N : ℝ) < ((N / d : ℕ) : ℝ) * d + d := by exact_mod_cast this
      rw [div_sub_one hd0.ne', div_le_iff₀ hd0]; linarith
    have := mul_le_mul_of_nonneg_left hfl (vonMangoldt_nonneg (n := d))
    calc N * (Λ d / d) - Λ d = Λ d * (N / d - 1) := by field_simp
      _ ≤ _ := this
  have h2 := log_factorial_le N
  have h3 := Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg N)
  have : N * AL N ≤ N * (Real.log N + (Real.log 4 + 4)) := by nlinarith
  exact le_of_mul_le_mul_left this hNr

/-! ## From prime powers to primes -/

/-- `log m / m² ≤ 4 (1/√(m−1) − 1/√m)` for `m ≥ 2`; it bounds the prime-power part. -/
theorem log_div_sq_le {m : ℕ} (hm : 2 ≤ m) :
    Real.log m / (m : ℝ) ^ 2 ≤ 4 * (1 / Real.sqrt (m - 1 : ℕ) - 1 / Real.sqrt m) := by
  have hm1 : (1 : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ m - 1 by omega)
  have hmr : ((m - 1 : ℕ) : ℝ) + 1 = m := by
    rw [Nat.cast_sub (by omega)]; ring
  set a := Real.sqrt ((m - 1 : ℕ) : ℝ) with ha
  set b := Real.sqrt (m : ℝ) with hb
  have ha1 : 1 ≤ a := by rw [ha]; exact Real.one_le_sqrt.2 hm1
  have hab2 : a ^ 2 + 1 = b ^ 2 := by
    rw [ha, hb, Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]; exact hmr
  have hab : a ≤ b := Real.sqrt_le_sqrt (by exact_mod_cast Nat.sub_le m 1)
  have hb0 : 0 < b := by linarith
  have hlog : Real.log m ≤ 2 * b := by
    have := Real.log_le_rpow_div (x := m) (Nat.cast_nonneg m) (ε := 1 / 2) (by norm_num)
    rw [← Real.sqrt_eq_rpow] at this; rw [hb]; linarith
  have hm2 : (m : ℝ) ^ 2 = b ^ 4 := by
    rw [hb, show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (Nat.cast_nonneg _)]
  rw [hm2]
  calc Real.log m / b ^ 4 ≤ 2 * b / b ^ 4 := by gcongr
    _ = 2 / b ^ 3 := by field_simp
    _ ≤ 4 * (1 / a - 1 / b) := by
      rw [div_sub_div _ _ (by positivity) hb0.ne', one_mul, mul_one]
      rw [div_le_iff₀ (by positivity)]
      have hba : b - a = 1 / (a + b) := by
        field_simp; nlinarith
      rw [hba]
      field_simp
      nlinarith [mul_pos (by linarith : (0:ℝ) < a) hb0]

theorem sum_log_div_sq_le (N : ℕ) :
    ∑ m ∈ Ioc 1 N, Real.log m / (m : ℝ) ^ 2 ≤ 4 := by
  rcases Nat.eq_zero_or_pos N with h0 | hN
  · subst h0; simp
  have h : ∀ M : ℕ, 1 ≤ M → ∑ m ∈ Ioc 1 M, Real.log m / (m : ℝ) ^ 2 ≤
      4 * (1 - 1 / Real.sqrt M) := by
    intro M hM
    induction M, hM using Nat.le_induction with
    | base => simp
    | succ M hM ih =>
      rw [Finset.sum_Ioc_succ_top (by omega)]
      have := log_div_sq_le (m := M + 1) (by omega)
      simp only [Nat.add_sub_cancel] at this
      push_cast at this ⊢
      linarith
  refine (h N hN).trans ?_
  have : 0 ≤ 1 / Real.sqrt N := by positivity
  linarith

/-- The sum of `Λ(d) / d` over prime powers `d ≤ N` that are not primes is at most `16`. -/
theorem AL_sub_AP_le (N : ℕ) : AL N - AP N ≤ 16 := by
  classical
  have hsplit : AL N - AP N = ∑ d ∈ (Ioc 0 N).filter (fun d => ¬ d.Prime), Λ d / d := by
    rw [AL, AP, ← Finset.sum_filter_add_sum_filter_not (Ioc 0 N) Nat.Prime]
    have : ∑ p ∈ (Ioc 0 N).filter Nat.Prime, Λ p / p =
        ∑ p ∈ (Ioc 0 N).filter Nat.Prime, Real.log p / p :=
      Finset.sum_congr rfl fun p hp => by
        rw [vonMangoldt_apply_prime (Finset.mem_filter.1 hp).2]
    rw [this]; ring
  rw [hsplit]
  -- restrict to prime powers, then inject `d = p^k ↦ (p, k)`.
  set D := ((Ioc 0 N).filter (fun d => ¬ d.Prime)).filter IsPrimePow with hD
  have h1 : ∑ d ∈ (Ioc 0 N).filter (fun d => ¬ d.Prime), Λ d / d = ∑ d ∈ D, Λ d / d := by
    rw [hD]
    refine (Finset.sum_filter_of_ne fun d _ hd => ?_).symm
    by_contra h
    exact hd (by rw [vonMangoldt_eq_zero_iff.2 h, zero_div])
  rw [h1]
  let enc : ℕ → ℕ × ℕ := fun d => (d.minFac, d.factorization d.minFac)
  have henc : ∀ d ∈ D, d.minFac ^ (d.factorization d.minFac) = d := by
    intro d hd
    simp only [hD, Finset.mem_filter] at hd
    obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff _).1 hd.2
    rw [hp.pow_minFac hk.ne', hp.factorization_pow, Finsupp.single_eq_same]
  have hinj : Set.InjOn enc D := by
    intro d hd e he h
    simp only [enc, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    calc d = d.minFac ^ d.factorization d.minFac := (henc d hd).symm
      _ = e.minFac ^ e.factorization e.minFac := by rw [h2, h1]
      _ = e := henc e he
  have h2 : ∑ d ∈ D, Λ d / d = ∑ x ∈ D.image enc, Real.log x.1 / (x.1 : ℝ) ^ x.2 := by
    rw [Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun d hd => ?_
    have := henc d hd
    simp only [hD, Finset.mem_filter] at hd
    simp only [enc]
    conv_lhs => rw [← this]
    rw [vonMangoldt_apply_pow (by
      intro h0; rw [h0, pow_zero] at this; rw [← this] at hd; exact not_isPrimePow_one hd.2)]
    rw [vonMangoldt_apply_prime (Nat.minFac_prime (by
      intro h; rw [h] at hd; exact absurd hd.2 not_isPrimePow_one))]
    push_cast; rfl
  rw [h2]
  have hsub : D.image enc ⊆ ((Ioc 1 N).filter Nat.Prime) ×ˢ Icc 2 N := by
    intro x hx
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hx
    have hpow := henc d hd
    simp only [hD, Finset.mem_filter, Finset.mem_Ioc] at hd
    have hd1 : d ≠ 1 := fun h => by rw [h] at hd; exact not_isPrimePow_one hd.2
    have hp := Nat.minFac_prime hd1
    simp only [enc, Finset.mem_product, Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Icc]
    have hk1 : 1 ≤ d.factorization d.minFac :=
      (hp.dvd_iff_one_le_factorization (by omega)).1 (Nat.minFac_dvd d)
    have hk2 : d.factorization d.minFac ≠ 1 := by
      intro h; rw [h, pow_one] at hpow; rw [hpow] at hp; exact hd.1.2 hp
    have hle : d.minFac ≤ d := Nat.minFac_le (by omega)
    have hk : d.factorization d.minFac ≤ d := by
      have := Nat.lt_pow_self (n := d.factorization d.minFac) hp.one_lt
      rw [hpow] at this; omega
    exact ⟨⟨⟨hp.one_lt, hle.trans hd.1.1.2⟩, hp⟩, by omega, hk.trans hd.1.1.2⟩
  have hnn : ∀ x ∈ ((Ioc 1 N).filter Nat.Prime) ×ˢ Icc 2 N, x ∉ D.image enc →
      0 ≤ Real.log x.1 / (x.1 : ℝ) ^ x.2 := by
    intro x hx _
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_Ioc] at hx
    have : (1 : ℝ) ≤ x.1 := by exact_mod_cast hx.1.1.1.le
    exact div_nonneg (Real.log_nonneg this) (by positivity)
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub hnn).trans ?_
  rw [Finset.sum_product]
  -- geometric series in `k`, then the bound on `∑ log m / m²`.
  have hgeo : ∀ p ∈ (Ioc 1 N).filter Nat.Prime,
      ∑ k ∈ Icc 2 N, Real.log p / (p : ℝ) ^ k ≤ 2 * (Real.log p / (p : ℝ) ^ 2) := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.1.1
    have hlog : 0 ≤ Real.log p := Real.log_nonneg (by linarith)
    have hx : (1 : ℝ) / p ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    have hx0 : (0 : ℝ) ≤ 1 / p := by positivity
    have hsum : ∑ k ∈ Icc 2 N, (1 / (p : ℝ)) ^ k ≤ 2 * (1 / (p : ℝ)) ^ 2 := by
      rw [show Icc 2 N = Ico 2 (N + 1) by ext; simp]
      refine (geom_sum_Ico_le_of_lt_one hx0 (by linarith)).trans ?_
      rw [div_le_iff₀ (by linarith)]
      have : (0 : ℝ) ≤ (1 / p) ^ 2 := by positivity
      nlinarith
    calc ∑ k ∈ Icc 2 N, Real.log p / (p : ℝ) ^ k
        = Real.log p * ∑ k ∈ Icc 2 N, (1 / (p : ℝ)) ^ k := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by
            rw [one_div_pow, mul_one_div]
      _ ≤ Real.log p * (2 * (1 / (p : ℝ)) ^ 2) := mul_le_mul_of_nonneg_left hsum hlog
      _ = 2 * (Real.log p / (p : ℝ) ^ 2) := by ring
  refine (Finset.sum_le_sum hgeo).trans ?_
  rw [← Finset.mul_sum]
  have : ∑ p ∈ (Ioc 1 N).filter Nat.Prime, Real.log p / (p : ℝ) ^ 2 ≤
      ∑ m ∈ Ioc 1 N, Real.log m / (m : ℝ) ^ 2 := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun m hm _ => ?_
    simp only [Finset.mem_Ioc] at hm
    exact div_nonneg (Real.log_nonneg (by exact_mod_cast hm.1.le)) (by positivity)
  have := sum_log_div_sq_le N
  linarith

theorem AP_le_AL (N : ℕ) : AP N ≤ AL N := by
  classical
  rw [AL, AP, ← Finset.sum_filter_add_sum_filter_not (Ioc 0 N) Nat.Prime]
  have h1 : ∑ p ∈ (Ioc 0 N).filter Nat.Prime, Λ p / p =
      ∑ p ∈ (Ioc 0 N).filter Nat.Prime, Real.log p / p :=
    Finset.sum_congr rfl fun p hp => by rw [vonMangoldt_apply_prime (Finset.mem_filter.1 hp).2]
  rw [h1]
  have : 0 ≤ ∑ d ∈ (Ioc 0 N).filter (fun d => ¬ d.Prime), Λ d / d :=
    Finset.sum_nonneg fun d _ => div_nonneg vonMangoldt_nonneg (Nat.cast_nonneg _)
  linarith

/-- **Mertens' first estimate.** `|A(N) − log N| ≤ 21` for every `N ≥ 1`. -/
theorem AP_sub_log_abs_le {N : ℕ} (hN : 1 ≤ N) : |AP N - Real.log N| ≤ 21 := by
  have h1 := AL_ge hN
  have h2 := AL_le hN
  have h3 := AL_sub_AP_le N
  have h4 := AP_le_AL N
  have h5 : Real.log 4 < 2 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num)
    have h := Real.add_one_lt_exp (show (2 : ℝ) ≠ 0 by norm_num)
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have : (4 : ℝ) < Real.exp 2 := by
      have h1 := Real.add_one_lt_exp (show (1 : ℝ) ≠ 0 by norm_num)
      have h2 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
      rw [h2]; nlinarith
    exact this
  rw [abs_le]; constructor <;> linarith

end HarmonicDigitSumsGaussianEdgeAndThreshold
