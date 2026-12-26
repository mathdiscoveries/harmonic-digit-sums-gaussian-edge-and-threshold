/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import HarmonicDigitSumsGaussianEdgeAndThreshold.CountingA
public import Mathlib.Algebra.Field.ZMod

/-!
# Few primes are not injective: the arithmetic of (4.13)

Step 5a of the written proof. Let `p` be a prime with `√n < p ≤ n` and `n < Z p`, so that
`m_p = ⌊n / p⌋ < Z`. If `p` is not injective there are two digit vectors on `[1, m_p]` with
the same residue modulo `p` and different real sums. Their numerators `N = L_Z · v` and
`N' = L_Z · v'` (padded by zeros to height `Z`) lie in `numSet r Z`, differ, and are
congruent modulo `p`. So every non-injective prime divides `|N − N'|` for some pair of
distinct elements of `numSet r Z`, and each such difference, being at most `r Z L_Z`, has at
most `log (r Z L_Z) / log 2` prime factors. This gives `card_noninj_le`:

`#{p non-injective, n < Z p} ≤ |numSet r Z|² · log (r Z L_Z) / log 2`.
-/

@[expose] public section

namespace HarmonicDigitSumsGaussianEdgeAndThreshold

open Finset
open scoped Classical

/-- The numerator `∑_{j ≤ m} a_j · (L_Z / j)` of a digit vector on `[1, m]`, at height `Z`. -/
def numZ (Z m : ℕ) (a : ℕ → ℕ) : ℕ := ∑ j ∈ Icc 1 m, a j * (Nat.lcmUpto Z / j)

/-- Padding by zeros: the numerator of a digit vector on `[1, m]`, `m ≤ Z`, is an element of
`numSet r Z` (the inclusion `V_r(m) ⊆ V_r(Z)` of Step 5a). -/
theorem numZ_mem_numSet {r Z m : ℕ} (hmZ : m ≤ Z) {a : ℕ → ℕ} (ha : ∀ j, a j ≤ r) :
    numZ Z m a ∈ numSet r Z := by
  refine Finset.mem_image.2 ⟨fun i => ⟨if (i : ℕ) + 1 ≤ m then a ((i : ℕ) + 1) else 0, by
    split_ifs
    · exact Nat.lt_succ_of_le (ha _)
    · exact Nat.succ_pos _⟩, Finset.mem_univ _, ?_⟩
  simp only
  rw [sum_fin_eq_sum_Icc (fun k => (if k ≤ m then a k else 0) * (Nat.lcmUpto Z / k)) Z]
  rw [numZ, ← Finset.sum_subset (Finset.Icc_subset_Icc le_rfl hmZ)]
  · exact Finset.sum_congr rfl fun k hk => by
      simp only [Finset.mem_Icc] at hk; simp [hk.2]
  · intro k hk hk'
    simp only [Finset.mem_Icc] at hk hk'
    simp [show ¬ k ≤ m by omega]

/-- The real digit sum is the numerator divided by `L_Z`. -/
theorem digitSum_eq_numZ {Z m : ℕ} (hmZ : m ≤ Z) (a : ℕ → ℕ) :
    digitSum m a = (numZ Z m a : ℝ) / (Nat.lcmUpto Z : ℝ) := by
  have hL : (Nat.lcmUpto Z : ℝ) ≠ 0 := by exact_mod_cast Nat.lcmUpto_ne_zero Z
  rw [digitSum, numZ, Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun j hj => ?_
  simp only [Finset.mem_Icc] at hj
  have hjL : j ∣ Nat.lcmUpto Z := Finset.dvd_lcm (s := Icc 1 Z) (f := id)
    (Finset.mem_Icc.2 ⟨hj.1, hj.2.trans hmZ⟩)
  have hj0 : (j : ℝ) ≠ 0 := by exact_mod_cast (show j ≠ 0 by omega)
  rw [Nat.cast_mul, Nat.cast_div hjL hj0]
  field_simp

/-- The residue formula at height `Z`: modulo a prime `p > m`, the numerator is
`L_Z · ∑_{j ≤ m} a_j j⁻¹`. -/
theorem numZ_zmod {Z m p : ℕ} (hp : p.Prime) (hmZ : m ≤ Z) (hmp : m < p) (a : ℕ → ℕ) :
    ((numZ Z m a : ℕ) : ZMod p) = (Nat.lcmUpto Z : ZMod p) * digitResidue p m a := by
  have : Fact p.Prime := ⟨hp⟩
  rw [numZ, Nat.cast_sum, digitResidue, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  simp only [Finset.mem_Icc] at hj
  have hjL : j ∣ Nat.lcmUpto Z := Finset.dvd_lcm (s := Icc 1 Z) (f := id)
    (Finset.mem_Icc.2 ⟨hj.1, hj.2.trans hmZ⟩)
  have hj0 : (j : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro h; have := Nat.le_of_dvd (by omega) h; omega
  rw [Nat.cast_mul, Nat.cast_div hjL hj0, div_eq_mul_inv]
  ring

/-- Step 5a: a non-injective prime `p ∈ (n/Z, n]` divides `|N − N'|` for two distinct
numerators `N, N' ∈ numSet r Z`. -/
theorem exists_pair_of_not_injective {r n Z p : ℕ} (hp : p ∈ largePrimes n) (hZ : n < Z * p)
    (hinj : ¬ InjectiveP r n p) :
    ∃ x ∈ numSet r Z, ∃ y ∈ numSet r Z, x ≠ y ∧ p ∣ Int.natAbs ((x : ℤ) - y) := by
  obtain ⟨hpp, hpn, hn2⟩ := mem_largePrimes.1 hp
  have hm : mp n p = n / p := mp_eq_div hpp hpn hn2
  have hmZ : mp n p ≤ Z := by
    rw [hm]; exact (Nat.div_lt_iff_lt_mul hpp.pos).2 hZ |>.le
  have hmp : mp n p < p := mp_lt hpp
  simp only [InjectiveP, not_forall] at hinj
  obtain ⟨a, a', ha, ha', hres, hne⟩ := hinj
  refine ⟨numZ Z (mp n p) a, numZ_mem_numSet hmZ ha, numZ Z (mp n p) a',
    numZ_mem_numSet hmZ ha', ?_, ?_⟩
  · intro h; apply hne
    rw [digitSum_eq_numZ hmZ, digitSum_eq_numZ hmZ, h]
  · have h1 : ((numZ Z (mp n p) a : ℕ) : ZMod p) = ((numZ Z (mp n p) a' : ℕ) : ZMod p) := by
      rw [numZ_zmod hpp hmZ hmp, numZ_zmod hpp hmZ hmp, hres]
    have h2 : (((numZ Z (mp n p) a : ℤ)) : ZMod p) = (((numZ Z (mp n p) a' : ℤ)) : ZMod p) := by
      simpa only [Int.cast_natCast] using h1
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at h2
    have h3 : (p : ℤ) ∣ ((numZ Z (mp n p) a : ℤ) - numZ Z (mp n p) a') := by
      have := dvd_neg.2 h2; rwa [neg_sub] at this
    exact Int.natCast_dvd.1 h3

/-- (4.13), arithmetic form: the number of non-injective primes `p ∈ (n/Z, n]` is at most
`|numSet r Z|² · log (r Z L_Z) / log 2`. -/
theorem card_noninj_le (r n Z : ℕ) (hr : 1 ≤ r) (hZ : 1 ≤ Z) :
    (((largePrimes n).filter (fun p => n < Z * p ∧ ¬ InjectiveP r n p)).card : ℝ) ≤
      ((numSet r Z).card : ℝ) ^ 2 *
        (Real.log ((r * Z * Nat.lcmUpto Z : ℕ) : ℝ) / Real.log 2) := by
  set T := numSet r Z
  set Pairs := (T ×ˢ T).filter (fun q : ℕ × ℕ => q.1 ≠ q.2)
  set B : ℕ × ℕ → Finset ℕ := fun q =>
    (largePrimes n).filter (fun p => p ∣ Int.natAbs ((q.1 : ℤ) - q.2))
  have hsub : (largePrimes n).filter (fun p => n < Z * p ∧ ¬ InjectiveP r n p) ⊆
      Pairs.biUnion B := by
    intro p hp
    simp only [Finset.mem_filter] at hp
    obtain ⟨x, hx, y, hy, hxy, hdvd⟩ := exists_pair_of_not_injective hp.1 hp.2.1 hp.2.2
    simp only [Finset.mem_biUnion, Pairs, B, Finset.mem_filter, Finset.mem_product]
    exact ⟨(x, y), ⟨⟨hx, hy⟩, hxy⟩, hp.1, hdvd⟩
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hM : 0 < r * Z * Nat.lcmUpto Z := Nat.mul_pos (Nat.mul_pos hr hZ) (Nat.lcmUpto_pos Z)
  have hB : ∀ q ∈ Pairs, ((B q).card : ℝ) ≤
      Real.log ((r * Z * Nat.lcmUpto Z : ℕ) : ℝ) / Real.log 2 := by
    intro q hq
    simp only [Pairs, Finset.mem_filter, Finset.mem_product] at hq
    obtain ⟨⟨hx, hy⟩, hxy⟩ := hq
    have hD0 : Int.natAbs ((q.1 : ℤ) - q.2) ≠ 0 := by
      intro h; apply hxy; have := Int.natAbs_eq_zero.1 h; omega
    have hDle : Int.natAbs ((q.1 : ℤ) - q.2) ≤ r * Z * Nat.lcmUpto Z := by
      have h1 := le_of_mem_numSet hx; have h2 := le_of_mem_numSet hy; omega
    have hc := card_mul_log_two_le (S := B q) hD0 fun p hp => by
      simp only [B, Finset.mem_filter] at hp
      exact ⟨(mem_largePrimes.1 hp.1).1, hp.2⟩
    rw [le_div_iff₀ hlog2]
    refine hc.trans (Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hD0) ?_)
    exact_mod_cast hDle
  have hPairs : (Pairs.card : ℝ) ≤ (T.card : ℝ) ^ 2 := by
    have : Pairs.card ≤ T.card ^ 2 := by
      rw [sq, ← Finset.card_product]; exact Finset.card_filter_le _ _
    exact_mod_cast this
  have hnn : 0 ≤ Real.log ((r * Z * Nat.lcmUpto Z : ℕ) : ℝ) / Real.log 2 :=
    div_nonneg (Real.log_nonneg (by exact_mod_cast hM)) hlog2.le
  calc (((largePrimes n).filter (fun p => n < Z * p ∧ ¬ InjectiveP r n p)).card : ℝ)
      ≤ ((Pairs.biUnion B).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
    _ ≤ ∑ q ∈ Pairs, ((B q).card : ℝ) := by exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ _q ∈ Pairs, Real.log ((r * Z * Nat.lcmUpto Z : ℕ) : ℝ) / Real.log 2 :=
        Finset.sum_le_sum hB
    _ = Pairs.card * (Real.log ((r * Z * Nat.lcmUpto Z : ℕ) : ℝ) / Real.log 2) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hPairs hnn

end HarmonicDigitSumsGaussianEdgeAndThreshold
