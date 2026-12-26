/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import HarmonicDigitSumsGaussianEdgeAndThreshold.Statements
public import Mathlib.Algebra.IsPrimePow
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Algebra.BigOperators.Intervals

/-!
# Part I, first tools: the lcm `K_m`, mixed radix and the grid point

Section 2.4 of the written proof works with `K_m = lcm(1, …, m)` (Mathlib's
`Nat.lcmUpto m`). This module proves the two facts about `K_m` used there
(`K_m = s · K_{m-1}` when `m = s^a` is a prime power, `K_m = K_{m-1}` otherwise),
Lemma 2.2 (mixed radix), Lemma 2.3 (the grid point), and the trivial cover by `∅`
or a singleton used for small primes. Rationals `ρ` with `K_m ρ ∈ ℤ` are kept as
integer numerators over `K_m`, so no `p`-adic valuation is needed.
-/

@[expose] public section

namespace HarmonicDigitSumsGaussianEdgeAndThreshold

open Finset

/-- `log_p (m + 1) = log_p m` when `m + 1` is not a positive power of `p`; this is why
`K_m` only changes at prime powers. -/
theorem log_succ_eq_of_ne_pow {p m : ℕ} (hp : 1 < p) (h : ∀ k, 0 < k → p ^ k ≠ m + 1) :
    Nat.log p (m + 1) = Nat.log p m := by
  apply le_antisymm _ (Nat.log_mono_right (show m ≤ m + 1 by omega))
  rcases Nat.eq_zero_or_pos (Nat.log p (m + 1)) with h0 | hpos
  · rw [h0]; exact Nat.zero_le _
  · apply Nat.le_log_of_pow_le hp
    have h1 := Nat.pow_log_le_self p (show m + 1 ≠ 0 by omega)
    have h2 := h _ hpos
    omega

/-- `K_{m+1} = K_m` when `m + 1` is not a prime power (Lemma 2.2, proof). -/
theorem lcmUpto_succ_of_not_isPrimePow {m : ℕ} (h : ¬ IsPrimePow (m + 1)) :
    Nat.lcmUpto (m + 1) = Nat.lcmUpto m := by
  apply Nat.eq_of_factorization_eq (Nat.lcmUpto_ne_zero _) (Nat.lcmUpto_ne_zero _)
  intro p
  by_cases hp : p.Prime
  · rw [Nat.factorization_lcmUpto _ hp, Nat.factorization_lcmUpto _ hp]
    exact log_succ_eq_of_ne_pow hp.one_lt fun k hk he =>
      h ((isPrimePow_nat_iff _).2 ⟨p, k, hp, hk, he⟩)
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

/-- `log_s (s^a - 1) = a - 1`, the exponent of `s` in `K_{q-1}` for `q = s^a`. -/
theorem log_pred_pow {s a m : ℕ} (hs : s.Prime) (ha : 0 < a) (he : s ^ a = m + 1) :
    Nat.log s m = a - 1 := by
  have hm : m ≠ 0 := by
    intro h0; subst h0
    have : 2 ≤ s ^ a := (hs.two_le.trans (Nat.le_self_pow ha.ne' s))
    omega
  rw [Nat.log_eq_iff (Or.inr ⟨hs.one_lt, hm⟩)]
  constructor
  · have : s ^ (a - 1) < s ^ a := Nat.pow_lt_pow_right hs.one_lt (by omega)
    omega
  · rw [Nat.sub_add_cancel ha]; omega

/-- `K_q = s · K_{q-1}` for a prime power `q = s^a` (Lemma 2.2, proof). -/
theorem lcmUpto_succ_of_eq_pow {m s a : ℕ} (hs : s.Prime) (ha : 0 < a) (he : s ^ a = m + 1) :
    Nat.lcmUpto (m + 1) = s * Nat.lcmUpto m := by
  apply Nat.eq_of_factorization_eq (Nat.lcmUpto_ne_zero _)
    (mul_ne_zero hs.ne_zero (Nat.lcmUpto_ne_zero _))
  intro p
  rw [Nat.factorization_mul hs.ne_zero (Nat.lcmUpto_ne_zero _), Finsupp.add_apply]
  by_cases hp : p.Prime
  · rw [Nat.factorization_lcmUpto _ hp, Nat.factorization_lcmUpto _ hp, hs.factorization]
    by_cases hps : p = s
    · subst hps
      rw [Finsupp.single_eq_same, ← he, Nat.log_pow hs.one_lt, log_pred_pow hs ha he]
      omega
    · simp only [Finsupp.single_apply, Ne.symm hps, ↓reduceIte, zero_add]
      refine log_succ_eq_of_ne_pow hp.one_lt fun k hk hpk => hps ?_
      have : p ∣ s ^ a := by rw [he, ← hpk]; exact dvd_pow_self p hk.ne'
      exact (Nat.prime_dvd_prime_iff_eq hp hs).1 (hp.dvd_of_dvd_pow this)
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

/-- Every `k ∈ [1, m]` divides `K_m`. -/
theorem dvd_lcmUpto_of_le {k m : ℕ} (h1 : 1 ≤ k) (h2 : k ≤ m) : k ∣ Nat.lcmUpto m :=
  Finset.dvd_lcm (s := Icc 1 m) (f := id) (by simp [h1, h2])

/-- `K_m ∣ K_{m'}` for `m ≤ m'`. -/
theorem lcmUpto_dvd_lcmUptoG {m m' : ℕ} (h : m ≤ m') : Nat.lcmUpto m ∣ Nat.lcmUpto m' :=
  Finset.lcm_mono (Icc_subset_Icc le_rfl h)

/-- For `q = s^a`, `q ∤ K_{q-1}`: the denominators chosen at level `q` in Lemma 2.4 do not
divide `K_{q-1}`, which keeps them apart from all later ones. -/
theorem not_pow_dvd_lcmUpto_pred {m s a : ℕ} (hs : s.Prime) (ha : 0 < a) (he : s ^ a = m + 1) :
    ¬ s ^ a ∣ Nat.lcmUpto m := by
  rw [hs.pow_dvd_iff_le_factorization (Nat.lcmUpto_ne_zero _), Nat.factorization_lcmUpto _ hs,
    log_pred_pow hs ha he]
  omega

/-- For `q = s^a`, the cofactor `K_q / q` is prime to `s` (the multiplier `c` of the
congruence in the step of Lemma 2.4). -/
theorem not_dvd_lcmUpto_div_pow {m s a : ℕ} (hs : s.Prime) (he : s ^ a = m + 1) :
    ¬ s ∣ Nat.lcmUpto (m + 1) / s ^ a := by
  intro h
  have hq : s ^ a ∣ Nat.lcmUpto (m + 1) := dvd_lcmUpto_of_le (by omega) (by omega)
  have h2 : s ^ (a + 1) ∣ Nat.lcmUpto (m + 1) := by
    rw [pow_succ, mul_comm]
    obtain ⟨c, hc⟩ := h
    refine ⟨c, ?_⟩
    rw [← Nat.mul_div_cancel' hq, hc]; ring
  rw [hs.pow_dvd_iff_le_factorization (Nat.lcmUpto_ne_zero _), Nat.factorization_lcmUpto _ hs,
    ← he, Nat.log_pow hs.one_lt] at h2
  omega

/-- **Lemma 2.2 (mixed radix).** Every `N / K_m` with `0 ≤ N < K_m` is a sum of distinct unit
fractions whose denominators divide `K_m`. At a prime power `m = s^a` the induction writes
`N = s N' + u`. Only for `u > 0` does it add `1/(K_m / u)`, whose denominator does
not divide `K_{m-1}`. -/
theorem mixed_radix (m : ℕ) : ∀ N : ℕ, N < Nat.lcmUpto m →
    ∃ D : Finset ℕ, (∀ d ∈ D, d ∣ Nat.lcmUpto m) ∧
      ∑ d ∈ D, (1 : ℝ) / d = N / Nat.lcmUpto m := by
  induction m with
  | zero =>
    intro N hN
    have : Nat.lcmUpto 0 = 1 := by simp [Nat.lcmUpto]
    rw [this] at hN ⊢
    refine ⟨∅, by simp, ?_⟩
    have : N = 0 := by omega
    simp [this]
  | succ m ih =>
    intro N hN
    by_cases hpp : IsPrimePow (m + 1)
    · obtain ⟨s, a, hs, ha, he⟩ := (isPrimePow_nat_iff _).1 hpp
      have hK := lcmUpto_succ_of_eq_pow hs ha he
      have hKm := Nat.lcmUpto_pos m
      rw [hK] at hN ⊢
      have hN' : N / s < Nat.lcmUpto m := by
        rw [Nat.div_lt_iff_lt_mul hs.pos]; linarith
      obtain ⟨D', hD'd, hD's⟩ := ih (N / s) hN'
      have hdecomp : (N : ℝ) = s * (N / s : ℕ) + (N % s : ℕ) := by
        exact_mod_cast (Nat.div_add_mod N s).symm
      have hs0 : (s : ℝ) ≠ 0 := by exact_mod_cast hs.ne_zero
      have hK0 : (Nat.lcmUpto m : ℝ) ≠ 0 := by exact_mod_cast hKm.ne'
      by_cases hu : N % s = 0
      · refine ⟨D', fun d hd => (hD'd d hd).trans (dvd_mul_left _ _), ?_⟩
        rw [hD's, hdecomp, hu]
        push_cast
        rw [add_zero, mul_div_mul_left _ _ hs0]
      · set u := N % s with hu_def
        have hus : u < s := Nat.mod_lt _ hs.pos
        have hu1 : 1 ≤ u := Nat.one_le_iff_ne_zero.2 hu
        have hum : u ≤ m := by
          have : s ≤ s ^ a := Nat.le_self_pow ha.ne' s
          omega
        have hudvd : u ∣ Nat.lcmUpto m := dvd_lcmUpto_of_le hu1 hum
        set dn := s * (Nat.lcmUpto m / u) with hdn
        have hdn_not : ¬ dn ∣ Nat.lcmUpto m := by
          intro h
          have h' : s * (Nat.lcmUpto m / u) ∣ u * (Nat.lcmUpto m / u) := by
            rw [Nat.mul_div_cancel' hudvd]; exact h
          have hpos : 0 < Nat.lcmUpto m / u := Nat.div_pos (Nat.le_of_dvd hKm hudvd) (by omega)
          have := Nat.le_of_dvd (by omega) (Nat.dvd_of_mul_dvd_mul_right hpos h')
          omega
        have hnotin : dn ∉ D' := fun h => hdn_not (hD'd dn h)
        refine ⟨insert dn D', ?_, ?_⟩
        · intro d hd
          rcases Finset.mem_insert.1 hd with rfl | hd
          · exact Nat.mul_dvd_mul_left s (Nat.div_dvd_of_dvd hudvd)
          · exact (hD'd d hd).trans (dvd_mul_left _ _)
        · rw [Finset.sum_insert hnotin, hD's, hdecomp]
          have hcast : ((Nat.lcmUpto m / u : ℕ) : ℝ) = Nat.lcmUpto m / u :=
            Nat.cast_div hudvd (by exact_mod_cast (show u ≠ 0 by omega))
          have hu0 : (u : ℝ) ≠ 0 := by exact_mod_cast (show u ≠ 0 by omega)
          rw [hdn]; push_cast; rw [hcast]
          field_simp
          ring
    · rw [lcmUpto_succ_of_not_isPrimePow hpp] at hN ⊢
      exact ih N hN

/-- The trivial cover: every residue modulo a prime `s` is `∑_{b ∈ B} b⁻¹` for `B = ∅` or a
singleton `{b}` with `1 ≤ b < s` (Section 2.1, `Ψ(t) = t`; used for small primes). -/
theorem trivial_coverG {s : ℕ} (hs : s.Prime) (h : ZMod s) :
    ∃ B : Finset ℕ, (∀ b ∈ B, 1 ≤ b ∧ b < s) ∧ ∑ b ∈ B, ((b : ℕ) : ZMod s)⁻¹ = h ∧
      ∑ b ∈ B, (1 : ℝ) / b ≤ 1 := by
  have : Fact s.Prime := ⟨hs⟩
  by_cases h0 : h = 0
  · exact ⟨∅, by simp, by simp [h0], by simp⟩
  · refine ⟨{(h⁻¹).val}, ?_, ?_, ?_⟩
    · intro b hb
      rw [Finset.mem_singleton] at hb
      subst hb
      refine ⟨Nat.one_le_iff_ne_zero.2 ?_, ZMod.val_lt _⟩
      rw [Ne, ZMod.val_eq_zero]; exact inv_ne_zero h0
    · rw [Finset.sum_singleton, ZMod.natCast_zmod_val, inv_inv]
    · rw [Finset.sum_singleton]
      have : (1 : ℝ) ≤ (h⁻¹).val := by
        have : (h⁻¹).val ≠ 0 := by rw [Ne, ZMod.val_eq_zero]; exact inv_ne_zero h0
        exact_mod_cast Nat.one_le_iff_ne_zero.2 this
      rw [div_le_one (by linarith)]; exact this

/-- **Lemma 2.3 (the grid point).** For a prime `p` with `4p < K_y`, every residue `h` has a
numerator `N ≡ h K_y (mod p)` with `K_y / 4 ≤ N ≤ K_y / 2`. If also `y < p`, then
`ρ = N / K_y ∈ [1/4, 1/2]` satisfies `ρ ≡ h (mod p)`. -/
theorem grid_point {p y : ℕ} (hp : p.Prime) (hK : 4 * p < Nat.lcmUpto y) (h : ZMod p) :
    ∃ N : ℕ, (Nat.lcmUpto y : ℝ) / 4 ≤ N ∧ (N : ℝ) ≤ Nat.lcmUpto y / 2 ∧
      (N : ZMod p) = h * Nat.lcmUpto y := by
  have : Fact p.Prime := ⟨hp⟩
  set K := Nat.lcmUpto y with hKdef
  set a := (K + 3) / 4 with ha
  refine ⟨a + (h * K - a : ZMod p).val, ?_, ?_, ?_⟩
  · have : K ≤ 4 * a := by omega
    have : (K : ℝ) ≤ 4 * a := by exact_mod_cast this
    push_cast; have := Nat.zero_le (h * K - a : ZMod p).val
    have : (0 : ℝ) ≤ (h * K - a : ZMod p).val := by positivity
    linarith
  · have hv : (h * K - a : ZMod p).val < p := ZMod.val_lt _
    have h4 : 4 * (a + (h * K - a : ZMod p).val) ≤ 2 * K := by omega
    have : (4 : ℝ) * (a + (h * K - a : ZMod p).val : ℕ) ≤ 2 * K := by exact_mod_cast h4
    push_cast at this ⊢
    linarith
  · push_cast; rw [ZMod.natCast_zmod_val]; ring

end HarmonicDigitSumsGaussianEdgeAndThreshold
