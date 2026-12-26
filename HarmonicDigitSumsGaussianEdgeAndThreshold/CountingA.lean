/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import HarmonicDigitSumsGaussianEdgeAndThreshold.Statements
public import Mathlib.Algebra.BigOperators.Associated
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The counting lemma (Lemma 3.1), combinatorial part

Lemma 3.1 bounds the number of digit sums `|V_r(z)|`. We work with the integer numerators
`L_z · v` of the digit sums `v ∈ V_r(z)` (the set `numSet r z`), so that the residue
classes modulo a prime are plain congruences of natural numbers.

For a positive integer `Y ≤ z`, an index `1 ≤ k ≤ z` is *bad* when `k ∤ K_Y = lcm(1, …, Y)`,
that is, when `k` has a prime-power divisor `> Y` (the set `𝒟_z` of the written proof). The part of a
numerator carried by the good indices is `(L_z / K_Y) · j` with `0 ≤ j ≤ r z K_Y`.
The bad digits are free, giving (3.1) in the form
`|numSet r z| ≤ (r z K_Y + 1) (r + 1)^{|bad|}` (`card_numSet_le`). The bad indices are
covered by the multiples of the prime powers `p^{⌊log_p Y⌋ + 1} > Y`
(`card_badSet_le`).

Finally `card_mul_log_two_le` gives the count of prime factors used in (4.13). A positive
integer `D` has at most `log D / log 2` distinct prime factors.
-/

@[expose] public section

namespace HarmonicDigitSumsGaussianEdgeAndThreshold

open Finset

/-- The integer numerators `L_z · v` of the digit sums `v ∈ V_r(z)`: the numbers
`∑_{k ≤ z} a_k · (L_z / k)` with digits `0 ≤ a_k ≤ r`, indexed by `i = k − 1 ∈ Fin z`. -/
noncomputable def numSet (r z : ℕ) : Finset ℕ :=
  (univ : Finset (Fin z → Fin (r + 1))).image
    (fun f => ∑ i : Fin z, ((f i : ℕ)) * (Nat.lcmUpto z / ((i : ℕ) + 1)))

/-- The bad indices `k ≤ z`, those not dividing `K_Y` (the set `𝒟_z` of Lemma 3.1). -/
def badSet (z Y : ℕ) : Finset ℕ := (Icc 1 z).filter (fun k => ¬ k ∣ Nat.lcmUpto Y)

/-- Re-indexing `Fin z` by `k = i + 1 ∈ [1, z]`; used to pass between the two indexings of
the digit vectors. -/
theorem sum_fin_eq_sum_Icc {M : Type*} [AddCommMonoid M] (g : ℕ → M) (z : ℕ) :
    ∑ i : Fin z, g ((i : ℕ) + 1) = ∑ k ∈ Icc 1 z, g k := by
  rw [Fin.sum_univ_eq_sum_range (fun i => g (i + 1)) z]
  induction z with
  | zero => simp
  | succ z ih => rw [Finset.sum_range_succ, ih, Finset.sum_Icc_succ_top (by omega)]

/-- Counting a filter of `Fin z` through `k = i + 1`. -/
theorem card_fin_filter (z : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    ((univ : Finset (Fin z)).filter (fun i : Fin z => P ((i : ℕ) + 1))).card =
      ((Icc 1 z).filter P).card := by
  refine Finset.card_bij (fun i _ => (i : ℕ) + 1) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    simp only [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨by omega, by have := i.2; omega⟩, hi⟩
  · intro i _ j _ h
    exact Fin.ext (by omega)
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_Icc] at hk
    refine ⟨⟨k - 1, by omega⟩, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [show k - 1 + 1 = k by omega]; exact hk.2
    · simp only; omega

/-- `K_Y ∣ L_z` for `Y ≤ z`. -/
theorem lcmUpto_dvd_lcmUpto {Y z : ℕ} (h : Y ≤ z) : Nat.lcmUpto Y ∣ Nat.lcmUpto z :=
  Finset.lcm_mono (Finset.Icc_subset_Icc le_rfl h)

/-- The splitting `L_z / k = (L_z / K_Y) · (K_Y / k)` for a good index `k ∣ K_Y`. -/
theorem div_eq_mul_div {k K L : ℕ} (hk : 0 < k) (hkK : k ∣ K) (hKL : K ∣ L) :
    L / k = (L / K) * (K / k) := by
  obtain ⟨c, rfl⟩ := hkK
  obtain ⟨e, rfl⟩ := hKL
  rcases Nat.eq_zero_or_pos c with hc | hc
  · subst hc; simp
  rw [Nat.mul_div_cancel_left _ hk, Nat.mul_div_cancel_left _ (Nat.mul_pos hk hc),
    mul_assoc, Nat.mul_div_cancel_left _ hk, mul_comm]

/-- Every numerator is at most `r z L_z`. -/
theorem le_of_mem_numSet {r z x : ℕ} (hx : x ∈ numSet r z) : x ≤ r * z * Nat.lcmUpto z := by
  obtain ⟨f, -, rfl⟩ := Finset.mem_image.1 hx
  calc ∑ i : Fin z, ((f i : ℕ)) * (Nat.lcmUpto z / ((i : ℕ) + 1))
      ≤ ∑ _i : Fin z, r * Nat.lcmUpto z := Finset.sum_le_sum fun i _ =>
        Nat.mul_le_mul (Nat.lt_succ_iff.1 (f i).2) (Nat.div_le_self _ _)
    _ = r * z * Nat.lcmUpto z := by simp; ring

/-- (3.1): `|numSet r z| ≤ (r z K_Y + 1) · (r + 1)^{|bad|}`. The good part of a numerator is
`(L_z / K_Y) · j` with `j ≤ r z K_Y`; the bad digits are arbitrary. -/
theorem card_numSet_le (r z Y : ℕ) (hY : Y ≤ z) :
    (numSet r z).card ≤ (r * z * Nat.lcmUpto Y + 1) * (r + 1) ^ (badSet z Y).card := by
  classical
  set K := Nat.lcmUpto Y
  set L := Nat.lcmUpto z
  set D : Finset (Fin z) := (univ : Finset (Fin z)).filter (fun i : Fin z => ¬ ((i : ℕ) + 1) ∣ K)
  have hD : D.card = (badSet z Y).card := card_fin_filter z (fun k => ¬ k ∣ K)
  let g : ℕ × ({i // i ∈ D} → Fin (r + 1)) → ℕ := fun q =>
    (L / K) * q.1 + ∑ i : {i // i ∈ D}, ((q.2 i : ℕ)) * (L / ((i.1 : ℕ) + 1))
  have hsub : numSet r z ⊆ (range (r * z * K + 1) ×ˢ (univ : Finset ({i // i ∈ D} → Fin (r + 1)))).image g := by
    intro x hx
    obtain ⟨f, -, rfl⟩ := Finset.mem_image.1 hx
    refine Finset.mem_image.2 ⟨(∑ i ∈ (univ : Finset (Fin z)).filter (fun i : Fin z => ((i : ℕ) + 1) ∣ K),
      ((f i : ℕ)) * (K / ((i : ℕ) + 1)), fun i => f i.1), ?_, ?_⟩
    · simp only [Finset.mem_product, Finset.mem_range, Finset.mem_univ, and_true]
      refine Nat.lt_succ_iff.2 ?_
      calc ∑ i ∈ (univ : Finset (Fin z)).filter (fun i : Fin z => ((i : ℕ) + 1) ∣ K),
            ((f i : ℕ)) * (K / ((i : ℕ) + 1))
          ≤ ∑ _i : Fin z, r * K := by
            refine (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)).trans ?_
            exact Finset.sum_le_sum fun i _ =>
              Nat.mul_le_mul (Nat.lt_succ_iff.1 (f i).2) (Nat.div_le_self _ _)
        _ = r * z * K := by simp; ring
    · simp only [g]
      rw [← Finset.sum_filter_add_sum_filter_not (univ : Finset (Fin z))
        (fun i : Fin z => ((i : ℕ) + 1) ∣ K), Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun i hi => ?_
        simp only [Finset.mem_filter] at hi
        rw [div_eq_mul_div (Nat.succ_pos _) hi.2 (lcmUpto_dvd_lcmUpto hY)]
        ring
      · exact Finset.sum_coe_sort D (fun i => ((f i : ℕ)) * (L / ((i : ℕ) + 1)))
  refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans ?_)
  rw [Finset.card_product, Finset.card_range, Finset.card_univ, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_coe, hD]

/-- The bad indices are covered by the multiples of the prime powers `p^{⌊log_p Y⌋ + 1}`,
`p ≤ z`: if `k ∤ K_Y` some prime `p` divides `k` more often than `K_Y`. -/
theorem card_badSet_le (z Y : ℕ) :
    (badSet z Y).card ≤ ∑ p ∈ primesIoc 0 z, z / p ^ (Nat.log p Y + 1) := by
  classical
  have hsub : badSet z Y ⊆ (primesIoc 0 z).biUnion
      (fun p => (Ioc 0 z).filter (fun k => p ^ (Nat.log p Y + 1) ∣ k)) := by
    intro k hk
    simp only [badSet, Finset.mem_filter, Finset.mem_Icc] at hk
    obtain ⟨⟨hk1, hkz⟩, hnd⟩ := hk
    have hk0 : k ≠ 0 := by omega
    rw [← Nat.factorization_le_iff_dvd hk0 (Nat.lcmUpto_ne_zero Y)] at hnd
    rw [Finsupp.le_def] at hnd
    simp only [not_forall, not_le] at hnd
    obtain ⟨p, hp⟩ := hnd
    have hpos : k.factorization p ≠ 0 := by omega
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors (Finsupp.mem_support_iff.2 hpos)
    rw [Nat.factorization_lcmUpto Y hpp] at hp
    have hdvd : p ^ (Nat.log p Y + 1) ∣ k := (hpp.pow_dvd_iff_le_factorization hk0).2 hp
    have hpk : p ≤ k := Nat.le_of_dvd (by omega)
      ((dvd_pow_self p (Nat.succ_ne_zero _)).trans hdvd)
    simp only [Finset.mem_biUnion, primesIoc, Finset.mem_filter, Finset.mem_Ioc]
    exact ⟨p, ⟨⟨hpp.pos, hpk.trans hkz⟩, hpp⟩, ⟨by omega, hkz⟩, hdvd⟩
  refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
  exact (Finset.sum_congr rfl fun p _ => Nat.Ioc_filter_dvd_card_eq_div z _).le

/-- A nonzero natural number `D` has at most `log D / log 2` distinct prime factors: their
product divides `D` and is at least `2^{#}` (used in (4.13)). -/
theorem card_mul_log_two_le {S : Finset ℕ} {D : ℕ} (hD : D ≠ 0)
    (hS : ∀ p ∈ S, p.Prime ∧ p ∣ D) : (S.card : ℝ) * Real.log 2 ≤ Real.log D := by
  have hprod : ∏ p ∈ S, p ∣ D :=
    Finset.prod_primes_dvd D (fun p hp => (hS p hp).1.prime) (fun p hp => (hS p hp).2)
  have h1 : 2 ^ S.card ≤ ∏ p ∈ S, p := Finset.pow_card_le_prod _ _ _ fun p hp => (hS p hp).1.two_le
  have h2 : 2 ^ S.card ≤ D := h1.trans (Nat.le_of_dvd (Nat.pos_of_ne_zero hD) hprod)
  have h3 : ((2 : ℝ)) ^ S.card ≤ D := by exact_mod_cast h2
  rw [← Real.log_pow]
  exact Real.log_le_log (by positivity) h3

end HarmonicDigitSumsGaussianEdgeAndThreshold
