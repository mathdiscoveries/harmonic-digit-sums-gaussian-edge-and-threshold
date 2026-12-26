/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import HarmonicDigitSumsGaussianEdgeAndThreshold.CompletionE

/-!
# Completion, part F: the finite bound on the cost of the levels (3c)

At a fixed cut-off `n` and cover height `F`:

* an ordinary level costs at most `2F / n`, an exceptional one at most `r (1 + log F) / Q_p`
  (`levelCost_le`);
* the number of levels is `∑_p e_p ≤ 2 · #smallOdd + 2 log n · #{p : p³ ≤ n}`
  (`sum_log_le`), and `#{p : p³ ≤ n} ≤ n^{1/3}` (`card_cubic_le`);
* the exceptional primes with `Q_p = p²` satisfy `p > ⌊√⌊n/F⌋⌋`; those with `p³ ≤ n` have
  `1/Q_p < F/n` (`sum_exc_le`).
-/

@[expose] public section

namespace HarmonicDigitSumsGaussianEdgeAndThreshold

open Finset

/-- The exceptional primes `p ≤ √n` (Step 2a): `Q_p F_p > n`. -/
def excSet (n F : ℕ) : Finset ℕ := (smallOdd n).filter (fun p => n < Qp n p * Fp F p)

/-- The odd primes `p ≤ √n` with `p³ ≤ n`, which have at least three levels. -/
def cubicSet (n : ℕ) : Finset ℕ := (smallOdd n).filter (fun p => p ^ 3 ≤ n)

/-- (3c): the cost of one level. -/
theorem levelCost_le {r n F p a : ℕ} (hF : 1 ≤ F) (hp : p ∈ smallOdd n)
    (ha : a ∈ Icc 1 (Nat.log p n)) :
    levelCost r n F p a ≤ 2 * F / n +
      (if a = Nat.log p n ∧ n < Qp n p * Fp F p then
        (r : ℝ) * (1 + Real.log F) / (Qp n p : ℝ) else 0) := by
  have hpp := (mem_smallOdd.1 hp).1
  have hp3 := three_le_of_mem_smallOdd hp
  have hpn : p ≤ n := by have := (mem_smallOdd.1 hp).2.2; nlinarith
  have hn : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hFpF : Fp F p ≤ F := min_le_left _ _
  unfold levelCost
  split_ifs with h
  · have h1 : (harmonic (mp n p) : ℝ) ≤ 1 + Real.log F := by
      have hm1 := one_le_mp (n := n) hpp hpn
      have hmF : mp n p ≤ F := by
        have : mp n p < Fp F p := by
          rw [mp, Nat.div_lt_iff_lt_mul (Qp_pos hpp), mul_comm]; exact h.2
        omega
      have := harmonic_le_one_add_log (mp n p)
      have : Real.log (mp n p) ≤ Real.log F :=
        Real.log_le_log (by exact_mod_cast (show 0 < mp n p by omega)) (by exact_mod_cast hmF)
      linarith
    have h2 : (r : ℝ) * (harmonic (mp n p) : ℝ) / (Qp n p : ℝ) ≤
        (r : ℝ) * (1 + Real.log F) / (Qp n p : ℝ) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _))
        (Nat.cast_nonneg _)
    have : (0 : ℝ) ≤ 2 * F / n := by positivity
    linarith
  · have hle := ord_le hp ha h
    have hpos : 0 < p ^ a * Fp F p := Nat.mul_pos (pow_pos hpp.pos _) (Fp_pos hF hp3)
    have h2 := (Tq_bounds hle hpos).2
    have h3 : n < 2 * F * (p ^ a * Tq n F p a) := by
      have : 2 * Tq n F p a * (p ^ a * Fp F p) ≤ 2 * F * (p ^ a * Tq n F p a) := by
        have := Nat.mul_le_mul_left (2 * Tq n F p a * p ^ a) hFpF
        nlinarith
      omega
    have hq0 : (0 : ℝ) < ((p ^ a * Tq n F p a : ℕ) : ℝ) := by
      have : 0 < p ^ a * Tq n F p a :=
        Nat.mul_pos (pow_pos hpp.pos _) (by unfold Tq; positivity)
      exact_mod_cast this
    rw [add_zero, div_le_div_iff₀ hq0 hn]
    have : (n : ℝ) < 2 * F * ((p ^ a * Tq n F p a : ℕ) : ℝ) := by exact_mod_cast h3
    linarith

/-- (3c): the cost of all levels of one prime. -/
theorem costLE_le {r n F p : ℕ} (hF : 1 ≤ F) (hp : p ∈ smallOdd n) :
    costLE r n F p (Nat.log p n) ≤ Nat.log p n * (2 * F / n) +
      (if n < Qp n p * Fp F p then (r : ℝ) * (1 + Real.log F) / (Qp n p : ℝ) else 0) := by
  unfold costLE
  refine (Finset.sum_le_sum fun a ha => levelCost_le (r := r) hF hp ha).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul,
    Nat.add_sub_cancel]
  refine add_le_add le_rfl (le_of_eq ?_)
  have he : Nat.log p n ∈ Icc 1 (Nat.log p n) :=
    mem_Icc.2 ⟨one_le_log_of_smallOdd hp, le_rfl⟩
  rw [Finset.sum_eq_single (Nat.log p n)]
  · simp
  · intro a _ hne; simp [hne]
  · intro h; exact absurd he h

theorem filter_le_self (n : ℕ) : (smallOdd n).filter (· ≤ n) = smallOdd n := by
  refine Finset.filter_true_of_mem fun p hp => ?_
  have := (mem_smallOdd.1 hp).2.2
  nlinarith [(mem_smallOdd.1 hp).1.one_lt]

/-- (3c): the total cost of the levels. -/
theorem costUpTo_le {r n F : ℕ} (hF : 1 ≤ F) :
    costUpTo r n F n ≤ (∑ p ∈ smallOdd n, (Nat.log p n : ℝ)) * (2 * F / n) +
      (r : ℝ) * (1 + Real.log F) * ∑ p ∈ excSet n F, 1 / (Qp n p : ℝ) := by
  unfold costUpTo
  rw [filter_le_self]
  refine (Finset.sum_le_sum fun p hp => costLE_le (r := r) hF hp).trans (le_of_eq ?_)
  rw [Finset.sum_add_distrib, Finset.sum_mul, excSet, Finset.sum_filter, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  split_ifs <;> ring

/-- (3c): counting the levels, `∑_p e_p ≤ 2 · #smallOdd + 2 log n · #{p : p³ ≤ n}`. -/
theorem sum_log_le (n : ℕ) :
    (∑ p ∈ smallOdd n, (Nat.log p n : ℝ)) ≤
      2 * (smallOdd n).card + 2 * Real.log n * (cubicSet n).card := by
  have hterm : ∀ p ∈ smallOdd n, (Nat.log p n : ℝ) ≤
      2 + (if p ^ 3 ≤ n then 2 * Real.log n else 0) := by
    intro p hp
    have hpp := (mem_smallOdd.1 hp).1
    split_ifs with h
    · have h1 : Nat.log p n ≤ Nat.log 2 n := Nat.log_anti_left (by norm_num) hpp.two_le
      have := nat_log_two_le n
      have : (Nat.log p n : ℝ) ≤ Nat.log 2 n := by exact_mod_cast h1
      linarith
    · push Not at h
      have hn0 : n ≠ 0 := by have := (mem_smallOdd.1 hp).2.2; nlinarith [hpp.one_lt]
      have : Nat.log p n < 3 := Nat.log_lt_of_lt_pow hn0 h
      have : (Nat.log p n : ℝ) ≤ 2 := by exact_mod_cast (show Nat.log p n ≤ 2 by omega)
      linarith
  refine (Finset.sum_le_sum hterm).trans (le_of_eq ?_)
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.sum_ite, Finset.sum_const,
    Finset.sum_const_zero, add_zero, nsmul_eq_mul, cubicSet]
  ring

/-- `#{p ≤ √n : p³ ≤ n} ≤ n^{1/3}`. -/
theorem card_cubic_le (n : ℕ) : ((cubicSet n).card : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 3) := by
  have hsub : cubicSet n ⊆ Icc 1 ⌊(n : ℝ) ^ ((1 : ℝ) / 3)⌋₊ := by
    intro p hp
    simp only [cubicSet, mem_filter] at hp
    have hpp := (mem_smallOdd.1 hp.1).1
    refine mem_Icc.2 ⟨hpp.one_lt.le, Nat.le_floor ?_⟩
    have h1 : ((p : ℝ) ^ 3) ^ ((3 : ℕ)⁻¹ : ℝ) = p :=
      Real.pow_rpow_inv_natCast (Nat.cast_nonneg _) (by norm_num)
    have h2 : ((p : ℝ) ^ 3) ≤ n := by exact_mod_cast hp.2
    have h3 := Real.rpow_le_rpow (by positivity) h2 (show (0 : ℝ) ≤ ((3 : ℕ)⁻¹ : ℝ) by positivity)
    rw [h1] at h3
    have : ((3 : ℕ)⁻¹ : ℝ) = (1 : ℝ) / 3 := by norm_num
    rwa [this] at h3
  calc ((cubicSet n).card : ℝ) ≤ ((Icc 1 ⌊(n : ℝ) ^ ((1 : ℝ) / 3)⌋₊).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
    _ = (⌊(n : ℝ) ^ ((1 : ℝ) / 3)⌋₊ : ℝ) := by simp
    _ ≤ _ := Nat.floor_le (by positivity)

/-- (3c), exceptional levels: `∑_{exceptional} 1/Q_p ≤ ∑_{p > ⌊√⌊n/F⌋⌋} 1/p² + n^{1/3} F / n`. -/
theorem sum_exc_le {n F : ℕ} (hF : 1 ≤ F) (hn : 1 ≤ n) :
    ∑ p ∈ excSet n F, 1 / (Qp n p : ℝ) ≤
      ∑ p ∈ primesIoc (Nat.sqrt (n / F)) n, 1 / (p : ℝ) ^ 2 + (cubicSet n).card * (F / n) := by
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  rw [← Finset.sum_filter_add_sum_filter_not (excSet n F) (fun p => p ^ 3 ≤ n)]
  refine (add_comm _ _).le.trans (add_le_add ?_ ?_)
  · -- `p³ > n`: then `Q_p = p²` and `p² > n / F`
    have hsub : (excSet n F).filter (fun p => ¬ p ^ 3 ≤ n) ⊆ primesIoc (Nat.sqrt (n / F)) n := by
      intro p hp
      simp only [excSet, mem_filter] at hp
      obtain ⟨⟨hp, hexc⟩, h3⟩ := hp
      obtain ⟨hpp, -, hp2⟩ := mem_smallOdd.1 hp
      push Not at h3
      have hn0 : n ≠ 0 := by omega
      have he : Nat.log p n = 2 := by
        have h1 : Nat.log p n < 3 := Nat.log_lt_of_lt_pow hn0 h3
        have h2 : 2 ≤ Nat.log p n := Nat.le_log_of_pow_le hpp.one_lt hp2
        omega
      have hQ : Qp n p = p ^ 2 := by rw [Qp, he]
      have hlt : n / F < p ^ 2 := by
        rw [Nat.div_lt_iff_lt_mul (by omega)]
        have : Qp n p * Fp F p ≤ p ^ 2 * F := by rw [hQ]; exact Nat.mul_le_mul_left _ (min_le_left _ _)
        omega
      simp only [primesIoc, mem_filter, mem_Ioc]
      exact ⟨⟨Nat.sqrt_lt'.2 hlt, by nlinarith [hpp.one_lt]⟩, hpp⟩
    calc ∑ p ∈ (excSet n F).filter (fun p => ¬ p ^ 3 ≤ n), 1 / (Qp n p : ℝ)
        = ∑ p ∈ (excSet n F).filter (fun p => ¬ p ^ 3 ≤ n), 1 / (p : ℝ) ^ 2 := by
          refine Finset.sum_congr rfl fun p hp => ?_
          simp only [excSet, mem_filter] at hp
          obtain ⟨⟨hp, -⟩, h3⟩ := hp
          obtain ⟨hpp, -, hp2⟩ := mem_smallOdd.1 hp
          push Not at h3
          have he : Nat.log p n = 2 := by
            have h1 : Nat.log p n < 3 := Nat.log_lt_of_lt_pow (by omega) h3
            have h2 : 2 ≤ Nat.log p n := Nat.le_log_of_pow_le hpp.one_lt hp2
            omega
          rw [Qp, he]; push_cast; rfl
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
  · -- `p³ ≤ n`: `1/Q_p < F/n`
    have hterm : ∀ p ∈ (excSet n F).filter (fun p => p ^ 3 ≤ n), 1 / (Qp n p : ℝ) ≤ F / n := by
      intro p hp
      simp only [excSet, mem_filter] at hp
      obtain ⟨⟨hp, hexc⟩, -⟩ := hp
      have hpp := (mem_smallOdd.1 hp).1
      have hQ : (0 : ℝ) < Qp n p := by exact_mod_cast Qp_pos hpp
      rw [div_le_div_iff₀ hQ hnr]
      have : Qp n p * Fp F p ≤ Qp n p * F := Nat.mul_le_mul_left _ (min_le_left _ _)
      have : (n : ℝ) < Qp n p * F := by exact_mod_cast (show n < Qp n p * F by omega)
      linarith
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have : (excSet n F).filter (fun p => p ^ 3 ≤ n) ⊆ cubicSet n := by
      intro p hp
      simp only [excSet, cubicSet, mem_filter] at hp ⊢
      exact ⟨hp.1.1, hp.2⟩
    exact_mod_cast Finset.card_le_card this

end HarmonicDigitSumsGaussianEdgeAndThreshold
