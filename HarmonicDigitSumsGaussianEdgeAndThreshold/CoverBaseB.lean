/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import HarmonicDigitSumsGaussianEdgeAndThreshold.CoverBaseA
public import Mathlib.Algebra.BigOperators.Associated
public import Mathlib.Data.Int.GCD

/-!
# Lemma 2.1: every residue is a subset sum

Two steps of the proof of Lemma 2.1.

* `exists_subset_sum_of_prod_le`: if every product `∏_{b ∈ P} (1 + ψ(t w_b))` with `t ≠ 0` has
  norm at most `2^{#P} / s`, then every residue `a` is `∑_{b ∈ B} w_b` for some `B ⊆ P`
  (inequality (2.1)).
* For prime `s`, `t ≠ 0`, `L > 0` and `4M ≤ L⁴ J`, `card_bad_le` considers primes
  `b ∈ [M, 4M]` below `s`.
  If `t b⁻¹` lies within `s / L⁴` of `0`, then `b V = t + j s` with `|V| ≤ s / L⁴` and `|j| ≤ J`.
  Those with the same `j` are distinct primes `≥ M` dividing the nonzero integer `t + j s`,
  so there are at most `c` of them when `M^{c+1} > (J + 1) s`.
-/

@[expose] public section

namespace HarmonicDigitSumsGaussianEdgeAndThreshold

open Finset

/-- Inequality (2.1) of Lemma 2.1: when every product with `t ≠ 0` is at most `2^{#P}/s` in
norm, the subset count of every residue is positive. -/
theorem exists_subset_sum_of_prod_le {s : ℕ} [NeZero s] (hs : 2 ≤ s) {ι : Type*}
    (P : Finset ι) (w : ι → ZMod s)
    (h : ∀ t : ZMod s, t ≠ 0 → ‖∏ b ∈ P, (1 + ZMod.stdAddChar (t * w b))‖ ≤ 2 ^ #P / s)
    (a : ZMod s) : ∃ B ⊆ P, ∑ b ∈ B, w b = a := by
  classical
  by_contra hne
  push Not at hne
  have hsr : (0 : ℝ) < s := by exact_mod_cast (show 0 < s by omega)
  have hL := subset_count_fourier s P w a
  have h0 : ∑ B ∈ P.powerset, (if ∑ b ∈ B, w b = a then (s : ℂ) else 0) = 0 :=
    Finset.sum_eq_zero fun B hB => ite_eq_right_iff.2 fun h => absurd h (hne B (Finset.mem_powerset.1 hB))
  rw [h0] at hL
  set f : ZMod s → ℂ := fun t =>
    ZMod.stdAddChar (-(t * a)) * ∏ b ∈ P, (1 + ZMod.stdAddChar (t * w b))
  have hf0 : f 0 = 2 ^ #P := by
    simp only [f, zero_mul, neg_zero, AddChar.map_zero_eq_one, one_mul]
    rw [Finset.prod_congr rfl (fun _ _ => by norm_num : ∀ b ∈ P, (1 : ℂ) + 1 = 2),
      Finset.prod_const]
  have hsplit := Finset.add_sum_erase (Finset.univ : Finset (ZMod s)) f (Finset.mem_univ 0)
  rw [← hL, hf0] at hsplit
  have hrest : ∑ t ∈ Finset.univ.erase 0, f t = -(2 ^ #P) := by
    linear_combination hsplit
  have hnorm : ‖∑ t ∈ Finset.univ.erase 0, f t‖ = 2 ^ #P := by
    rw [hrest, norm_neg]; simp
  have hle : ‖∑ t ∈ Finset.univ.erase 0, f t‖ ≤ (s - 1) * (2 ^ #P / s) := by
    refine (norm_sum_le _ _).trans ?_
    have hcard : #(Finset.univ.erase (0 : ZMod s)) = s - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
    calc ∑ t ∈ Finset.univ.erase 0, ‖f t‖ ≤ ∑ _t ∈ Finset.univ.erase (0 : ZMod s), 2 ^ #P / (s : ℝ) :=
          Finset.sum_le_sum fun t ht => by
            simp only [f, norm_mul, norm_stdAddChar, one_mul]
            exact h t (Finset.ne_of_mem_erase ht)
      _ = (s - 1) * (2 ^ #P / s) := by
          rw [Finset.sum_const, hcard, nsmul_eq_mul, Nat.cast_sub (by omega)]; simp
  rw [hnorm] at hle
  have h2 : (0 : ℝ) < 2 ^ #P := by positivity
  have : (s - 1 : ℝ) * (2 ^ #P / s) < 2 ^ #P := by
    rw [mul_div_assoc', div_lt_iff₀ hsr]; nlinarith
  linarith

/-- In the count of bad `b` (Lemma 2.1): distinct primes `≥ M` dividing a nonzero integer `N`
number at most `c` when `M^{c+1} > |N|`. -/
theorem card_prime_dvd_le {Q : Finset ℕ} {M c : ℕ} {N : ℤ} (hN : N ≠ 0)
    (hQ : ∀ b ∈ Q, b.Prime ∧ M ≤ b ∧ (b : ℤ) ∣ N) (hc : N.natAbs < M ^ (c + 1)) :
    #Q ≤ c := by
  by_contra hlt
  push Not at hlt
  have hdvd : ∏ b ∈ Q, b ∣ N.natAbs :=
    Finset.prod_primes_dvd _ (fun b hb => (hQ b hb).1.prime)
      (fun b hb => Int.natCast_dvd.1 (hQ b hb).2.2)
  have hle := Nat.le_of_dvd (Int.natAbs_pos.2 hN) hdvd
  have hpow : M ^ #Q ≤ ∏ b ∈ Q, b := Finset.pow_card_le_prod _ _ _ fun b hb => (hQ b hb).2.1
  have hM : 1 ≤ M := by
    rcases Nat.eq_zero_or_pos M with h | h
    · subst h; simp at hc
    · exact h
  have : M ^ (c + 1) ≤ M ^ #Q := Nat.pow_le_pow_right hM hlt
  omega

/-- The count of bad `b` in Lemma 2.1. For a prime `s`, a residue `t ≠ 0` and a set `P` of
primes in `[M, 4M]` below `s`, at most `(2J + 1) c` elements `b ∈ P` have `t b⁻¹` within
`s / L⁴` of `0`, provided `4M ≤ L⁴ J` and `(J + 1) s < M^{c+1}`. -/
theorem card_bad_le {s : ℕ} (hs : s.Prime) (t : ZMod s) (ht : t ≠ 0) (P : Finset ℕ)
    {M L J c : ℕ} (hP : ∀ b ∈ P, b.Prime ∧ M ≤ b ∧ b ≤ 4 * M ∧ b < s) (hL : 0 < L)
    (hJ : 4 * M ≤ L ^ 4 * J) (hc : (J + 1) * s < M ^ (c + 1)) :
    #(P.filter fun b : ℕ => L ^ 4 * min (t * (b : ZMod s)⁻¹).val (s - (t * (b : ZMod s)⁻¹).val) ≤ s)
      ≤ (2 * J + 1) * c := by
  classical
  have : Fact s.Prime := ⟨hs⟩
  set t' : ℕ := t.val with ht'
  have ht'pos : 0 < t' := by
    rw [ht']; exact Nat.pos_of_ne_zero (fun h => ht ((ZMod.val_eq_zero t).1 h))
  have ht'lt : t' < s := ZMod.val_lt t
  set D : ℤ → Finset ℕ := fun j => P.filter fun b => (b : ℤ) ∣ (t' : ℤ) + j * s
  have hsub : (P.filter fun b : ℕ => L ^ 4 * min (t * (b : ZMod s)⁻¹).val
      (s - (t * (b : ZMod s)⁻¹).val) ≤ s) ⊆ (Icc (-(J : ℤ)) J).biUnion D := by
    intro b hb
    rw [Finset.mem_filter] at hb
    obtain ⟨hbP, hbad⟩ := hb
    obtain ⟨hbp, hMb, hb4, hbs⟩ := hP b hbP
    set x : ZMod s := t * (b : ZMod s)⁻¹ with hx
    set v : ℕ := x.val with hv
    have hvs : v < s := ZMod.val_lt x
    have hb0 : (b : ZMod s) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact fun h => absurd (Nat.le_of_dvd hbp.pos h) (by omega)
    -- the centred representative `V` of `x`
    obtain ⟨V, hVx, hVabs⟩ : ∃ V : ℤ, (V : ZMod s) = x ∧ V.natAbs = min v (s - v) := by
      rcases le_total v (s - v) with h | h
      · refine ⟨v, ?_, ?_⟩
        · rw [Int.cast_natCast, hv, ZMod.natCast_zmod_val]
        · rw [min_eq_left h]; simp
      · refine ⟨(v : ℤ) - s, ?_, ?_⟩
        · rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, ZMod.natCast_self, sub_zero, hv,
            ZMod.natCast_zmod_val]
        · rw [min_eq_right h]; omega
    have hbV : (((b : ℤ) * V : ℤ) : ZMod s) = t := by
      rw [Int.cast_mul, hVx, Int.cast_natCast, hx, mul_comm t, ← mul_assoc,
        mul_inv_cancel₀ hb0, one_mul]
    have hdiv : (s : ℤ) ∣ (b : ℤ) * V - t' := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, hbV, Int.cast_natCast, ht',
        ZMod.natCast_zmod_val, sub_self]
    obtain ⟨j, hj⟩ := hdiv
    have hsz : (0 : ℤ) < s := by exact_mod_cast hs.pos
    -- `|j| ≤ J`
    have hVb : L ^ 4 * V.natAbs ≤ s := by rw [hVabs]; exact hbad
    have hjJ : j.natAbs ≤ J := by
      have h1 : (j.natAbs : ℤ) * s = ((b : ℤ) * V - t').natAbs := by
        rw [hj, Int.natAbs_mul]; push_cast; rw [abs_of_pos hsz]; ring
      have h2 : ((b : ℤ) * V - t').natAbs ≤ b * V.natAbs + t' := by
        have := Int.natAbs_sub_le ((b : ℤ) * V) (t' : ℤ)
        rw [Int.natAbs_mul] at this; simpa using this
      have h1' : j.natAbs * s ≤ b * V.natAbs + t' := by
        have : (j.natAbs * s : ℤ) = (((b : ℤ) * V - t').natAbs : ℤ) := by exact_mod_cast h1
        have h1n : j.natAbs * s = ((b : ℤ) * V - t').natAbs := by exact_mod_cast this
        omega
      have h3 : L ^ 4 * (j.natAbs * s) ≤ 4 * M * s + L ^ 4 * t' := by
        calc L ^ 4 * (j.natAbs * s) ≤ L ^ 4 * (b * V.natAbs + t') := Nat.mul_le_mul_left _ h1'
          _ = b * (L ^ 4 * V.natAbs) + L ^ 4 * t' := by ring
          _ ≤ 4 * M * s + L ^ 4 * t' := by
              exact Nat.add_le_add_right (Nat.mul_le_mul hb4 hVb) _
      have hL4 : 0 < L ^ 4 := by positivity
      by_contra hcon
      push Not at hcon
      have : L ^ 4 * ((J + 1) * s) ≤ L ^ 4 * (j.natAbs * s) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hcon)
      have h4 : L ^ 4 * ((J + 1) * s) = (L ^ 4 * J) * s + L ^ 4 * s := by ring
      have h5 : 4 * M * s ≤ (L ^ 4 * J) * s := Nat.mul_le_mul_right _ hJ
      have h6 : L ^ 4 * t' < L ^ 4 * s := Nat.mul_lt_mul_of_pos_left ht'lt hL4
      omega
    rw [Finset.mem_biUnion]
    refine ⟨j, ?_, ?_⟩
    · rw [Finset.mem_Icc]; omega
    · rw [Finset.mem_filter]
      refine ⟨hbP, ⟨V, ?_⟩⟩
      linear_combination -hj
  refine (Finset.card_le_card hsub).trans ((Finset.card_biUnion_le).trans ?_)
  calc ∑ j ∈ Icc (-(J : ℤ)) J, #(D j) ≤ ∑ _j ∈ Icc (-(J : ℤ)) J, c := by
        refine Finset.sum_le_sum fun j hj => ?_
        rw [Finset.mem_Icc] at hj
        have hN : (t' : ℤ) + j * s ≠ 0 := by
          intro h0
          have : (s : ℤ) ∣ t' := ⟨-j, by linear_combination h0⟩
          have := Int.le_of_dvd (by exact_mod_cast ht'pos) this
          omega
        refine card_prime_dvd_le (M := M) hN (fun b hb => ?_) ?_
        · rw [Finset.mem_filter] at hb
          exact ⟨(hP b hb.1).1, (hP b hb.1).2.1, hb.2⟩
        · refine lt_of_le_of_lt ?_ hc
          have h1 := Int.natAbs_add_le (t' : ℤ) (j * s)
          rw [Int.natAbs_mul] at h1
          simp only [Int.natAbs_natCast] at h1
          have : j.natAbs ≤ J := by omega
          nlinarith
    _ = (2 * J + 1) * c := by
        rw [Finset.sum_const, Int.card_Icc, smul_eq_mul]
        congr 1; omega

end HarmonicDigitSumsGaussianEdgeAndThreshold
