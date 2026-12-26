/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import HarmonicDigitSumsGaussianEdgeAndThreshold.CompletionD
public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Completion, part E: the finite estimates behind (3a)

Bounds at a fixed cut-off `n` and cover height `F`, before any asymptotics:

* (3a): `w(G) ≥ H_n − w(⋃ N_p) − w(pools) − w(R_2)`, with `w(R_2) ≤ 2`,
  `w(⋃ N_p) ≤ ∑_{√n < p ≤ n} (1 + log n − log p) / p` and
  `w(pools) ≤ √n · 2 log n · F · 2F / n` (every pool element exceeds `n / (2F)`).

The estimates for (3c) are in `CompletionF`.
-/

@[expose] public section

namespace HarmonicDigitSumsGaussianEdgeAndThreshold

open Finset

/-! ## Sizes of the pools -/

theorem card_pool_le {n F p a : ℕ} (hp : p ∈ smallOdd n) : (pool n F p a).card ≤ F := by
  have hpp := (mem_smallOdd.1 hp).1
  unfold pool
  split_ifs with h
  · refine (Finset.card_image_le).trans ?_
    rw [Nat.card_Icc]
    have : mp n p < Fp F p := by
      rw [mp, Nat.div_lt_iff_lt_mul (Qp_pos hpp), mul_comm]; exact h.2
    have : Fp F p ≤ F := min_le_left _ _
    omega
  · refine (Finset.card_image_le).trans ?_
    rw [Nat.card_Icc]
    have : Fp F p ≤ F := min_le_left _ _
    omega

/-- Every pool element `k` satisfies `n < 2 F k` (Step 3a: `qT > n / (2 F_p)` at an
ordinary level, `Q_p > n / F_p` at an exceptional one). -/
theorem pool_elem_large {n F p a k : ℕ} (hF : 1 ≤ F) (hp : p ∈ smallOdd n)
    (ha : a ∈ Icc 1 (Nat.log p n)) (hk : k ∈ pool n F p a) : n < 2 * F * k := by
  have hpp := (mem_smallOdd.1 hp).1
  have hp3 := three_le_of_mem_smallOdd hp
  have hFpF : Fp F p ≤ F := min_le_left _ _
  have hk' := hk
  unfold pool at hk
  split_ifs at hk with h
  · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hk
    simp only [mem_Icc] at hj
    calc n < Qp n p * Fp F p := h.2
      _ ≤ Qp n p * F := Nat.mul_le_mul_left _ hFpF
      _ ≤ Qp n p * F * j := Nat.le_mul_of_pos_right _ (by omega)
      _ ≤ 2 * (Qp n p * F * j) := Nat.le_mul_of_pos_left _ (by norm_num)
      _ = 2 * F * (Qp n p * j) := by ring
  · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hk
    simp only [mem_Icc] at hb
    have hle := ord_le hp ha h
    have hpos : 0 < p ^ a * Fp F p :=
      Nat.mul_pos (pow_pos hpp.pos _) (Fp_pos hF hp3)
    have h2 := (Tq_bounds hle hpos).2
    have : 2 * Tq n F p a * (p ^ a * Fp F p) ≤ 2 * F * (p ^ a * Tq n F p a * b) := by
      have := Nat.mul_le_mul hFpF hb.1
      nlinarith
    omega

/-- `log₂ n ≤ 2 log n`, as a bound on the number of levels of one prime. -/
theorem nat_log_two_le (n : ℕ) : (Nat.log 2 n : ℝ) ≤ 2 * Real.log n := by
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h; simp
  have h1 : ((2 ^ Nat.log 2 n : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.pow_log_le_self 2 h.ne'
  have h2 : (Nat.log 2 n : ℝ) * Real.log 2 ≤ Real.log n := by
    rw [← Real.log_pow]; push_cast at h1
    exact Real.log_le_log (by positivity) h1
  have h3 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have := Real.log_two_gt_d9; norm_num at this; linarith
  have h4 : (0 : ℝ) ≤ Nat.log 2 n := Nat.cast_nonneg _
  nlinarith

theorem card_smallOdd_le (n : ℕ) : (smallOdd n).card ≤ Nat.sqrt n := by
  calc (smallOdd n).card ≤ (Icc 1 (Nat.sqrt n)).card := by
        refine Finset.card_le_card fun p hp => ?_
        obtain ⟨hpp, -, h⟩ := mem_smallOdd.1 hp
        exact mem_Icc.2 ⟨hpp.one_lt.le, Nat.le_sqrt'.2 h⟩
    _ = Nat.sqrt n := by simp

/-- (3a): the total weight of the pools, `w(pools) ≤ √n · 2 log n · F · 2F / n`. -/
theorem w_pools_le {n F : ℕ} (hF : 1 ≤ F) (hn : 1 ≤ n) :
    ∑ k ∈ poolsUpTo n F n, (1 : ℝ) / k ≤
      Real.sqrt n * (2 * Real.log n) * F * (2 * F / n) := by
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hterm : ∀ k ∈ poolsUpTo n F n, (1 : ℝ) / k ≤ 2 * F / n := by
    intro k hk
    obtain ⟨p, hp, -, a, ha, hk⟩ := mem_poolsUpTo.1 hk
    have h := pool_elem_large hF hp ha hk
    have hk0 : 0 < k := by have := (mem_Icc.1 (pool_subset hp ha hk)).1; omega
    rw [div_le_div_iff₀ (by exact_mod_cast hk0) hnr]
    have : (n : ℝ) < 2 * F * k := by exact_mod_cast h
    linarith
  have hcard : ((poolsUpTo n F n).card : ℝ) ≤ Real.sqrt n * (2 * Real.log n) * F := by
    have h1 : (poolsUpTo n F n).card ≤ ∑ p ∈ (smallOdd n).filter (· ≤ n), Nat.log 2 n * F := by
      refine (Finset.card_biUnion_le).trans (Finset.sum_le_sum fun p hp => ?_)
      have hp' := (mem_filter.1 hp).1
      refine (Finset.card_biUnion_le).trans ?_
      calc ∑ a ∈ Icc 1 (Nat.log p n), (pool n F p a).card
          ≤ ∑ _a ∈ Icc 1 (Nat.log p n), F := Finset.sum_le_sum fun a _ => card_pool_le hp'
        _ = Nat.log p n * F := by simp
        _ ≤ Nat.log 2 n * F := by
            refine Nat.mul_le_mul_right _ ?_
            exact Nat.log_anti_left (by norm_num) (mem_smallOdd.1 hp').1.two_le
    have h2 : ((smallOdd n).filter (· ≤ n)).card ≤ Nat.sqrt n :=
      (Finset.card_filter_le _ _).trans (card_smallOdd_le n)
    rw [Finset.sum_const, smul_eq_mul] at h1
    have h3 : ((poolsUpTo n F n).card : ℝ) ≤ (Nat.sqrt n : ℝ) * (Nat.log 2 n * F) := by
      have := Nat.mul_le_mul_right (Nat.log 2 n * F) h2
      exact_mod_cast h1.trans this
    have h4 : (Nat.sqrt n : ℝ) ≤ Real.sqrt n := Real.nat_sqrt_le_real_sqrt
    have h5 := nat_log_two_le n
    calc ((poolsUpTo n F n).card : ℝ) ≤ (Nat.sqrt n : ℝ) * (Nat.log 2 n * F) := h3
      _ ≤ Real.sqrt n * (2 * Real.log n * F) := by
          apply mul_le_mul h4 (mul_le_mul_of_nonneg_right h5 (Nat.cast_nonneg _))
            (by positivity) (Real.sqrt_nonneg _)
      _ = _ := by ring
  calc ∑ k ∈ poolsUpTo n F n, (1 : ℝ) / k ≤ ∑ _k ∈ poolsUpTo n F n, 2 * (F : ℝ) / n :=
        Finset.sum_le_sum hterm
    _ = (poolsUpTo n F n).card * (2 * F / n) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hcard (by positivity)

/-- (3a): `w(R_2) ≤ 2`. -/
theorem w_R2_le (n : ℕ) : ∑ k ∈ R2 n, (1 : ℝ) / k ≤ 2 := by
  rw [R2, Finset.sum_image (fun i _ j _ h => Nat.pow_right_injective (le_refl 2) h)]
  have : ∀ i ∈ range (Nat.log 2 n + 1), (1 : ℝ) / ((2 ^ i : ℕ) : ℝ) = (1 / 2) ^ i := by
    intro i _; push_cast; rw [one_div_pow]
  rw [Finset.sum_congr rfl this, geom_sum_eq (by norm_num)]
  have : (0 : ℝ) < (1 / 2) ^ (Nat.log 2 n + 1) := by positivity
  rw [div_le_iff_of_neg (by norm_num)]
  linarith

/-- (3a): `w(⋃ N_p) = ∑_{√n < p ≤ n} H_{⌊n/p⌋} / p ≤ ∑_{√n < p ≤ n} (1 + log n − log p) / p`. -/
theorem w_Nall_le (n : ℕ) : ∑ k ∈ Nall n, (1 : ℝ) / k ≤
    ∑ p ∈ largePrimes n, (1 + Real.log n - Real.log p) / p := by
  rw [Nall, Finset.sum_biUnion (fun p hp q hq hpq => blockN_disjoint hp hq hpq)]
  refine Finset.sum_le_sum fun p hp => ?_
  obtain ⟨hpp, hpn, -⟩ := mem_largePrimes.1 hp
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hpp.pos
  rw [blockN, Finset.sum_image (fun i _ j _ h => Nat.eq_of_mul_eq_mul_left hpp.pos h)]
  have h1 : ∑ j ∈ Icc 1 (n / p), (1 : ℝ) / ((p * j : ℕ) : ℝ) = (harmonic (n / p) : ℝ) / p := by
    rw [harmonic_eq_sum_Icc, Finset.sum_div]
    refine Finset.sum_congr rfl fun j hj => ?_
    push_cast; field_simp
  rw [h1]
  refine div_le_div_of_nonneg_right ?_ hp0.le
  have h2 := harmonic_le_one_add_log (n / p)
  have hm : 1 ≤ n / p := (Nat.one_le_div_iff hpp.pos).2 hpn
  have h3 : Real.log ((n / p : ℕ) : ℝ) ≤ Real.log n - Real.log p := by
    have := hpp.two_le
    rw [← Real.log_div (by exact_mod_cast (show n ≠ 0 by omega)) hp0.ne']
    have hm0 : 0 < n / p := hm
    exact Real.log_le_log (Nat.cast_pos.2 hm0) (Nat.cast_div_le)
  linarith

/-- (3a): `w(G) ≥ H_n − w(⋃ N_p) − w(pools) − w(R_2)`. -/
theorem w_Gset_ge (n F : ℕ) (hn : 1 ≤ n) :
    (harmonic n : ℝ) - (∑ k ∈ Nall n, (1 : ℝ) / k + ∑ k ∈ poolsUpTo n F n, (1 : ℝ) / k +
      ∑ k ∈ R2 n, (1 : ℝ) / k) ≤ ∑ k ∈ Gset n F, (1 : ℝ) / k := by
  have hX : Nall n ∪ poolsUpTo n F n ∪ R2 n ⊆ Icc 1 n := by
    intro k hk
    simp only [mem_union] at hk
    rcases hk with (hk | hk) | hk
    · exact Nall_subset n hk
    · exact poolsUpTo_subset n F n hk
    · exact R2_subset n hn hk
  have hnn : ∀ k : ℕ, (0 : ℝ) ≤ 1 / k := fun k => by positivity
  have hunion : ∀ A B : Finset ℕ, ∑ k ∈ A ∪ B, (1 : ℝ) / k ≤
      ∑ k ∈ A, (1 : ℝ) / k + ∑ k ∈ B, (1 : ℝ) / k := by
    intro A B
    rw [← Finset.sum_union_inter]
    have : 0 ≤ ∑ k ∈ A ∩ B, (1 : ℝ) / k := Finset.sum_nonneg fun k _ => hnn k
    linarith
  have h1 : ∑ k ∈ Icc 1 n \ (Nall n ∪ poolsUpTo n F n ∪ R2 n), (1 : ℝ) / k +
      ∑ k ∈ Nall n ∪ poolsUpTo n F n ∪ R2 n, (1 : ℝ) / k = ∑ k ∈ Icc 1 n, (1 : ℝ) / k :=
    Finset.sum_sdiff hX
  rw [← harmonic_eq_sum_Icc] at h1
  have h2 := hunion (Nall n ∪ poolsUpTo n F n) (R2 n)
  have h3 := hunion (Nall n) (poolsUpTo n F n)
  unfold Gset
  linarith

end HarmonicDigitSumsGaussianEdgeAndThreshold
