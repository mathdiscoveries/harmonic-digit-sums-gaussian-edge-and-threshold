/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import HarmonicDigitSumsGaussianEdgeAndThreshold.CompletionG

/-!
# Completion, part H: the total cost of Step 3b (3c)

`cost_le` bounds the total cost of the levels by `(16 C_π C + 3) W / √n` under its hypotheses:
the prime estimates with constants `C_π, C_s ≥ 0`, `n ≥ 16`, `log n ≥ 4`, `C > 0`, `1 ≤ F ≤ C · log n · W`,
`1 + log F ≤ 3U` with `0 ≤ U ≤ W ≤ log n`, and two growth conditions on `n`. The proof writes
`a = n^{1/6}` (so `√n = a³`, `n^{1/3} = a²`). `CompletionI` applies it with `W = u (log u)^{12}`
and checks these hypotheses for all large `n`. The written proof uses (P5) exactly; here (P5)
is used up to a constant (`SqRecipProp`). The level count uses the upper bound in (P2)
(`PiUpperProp`) and the bound `n^{1/3}` on the number of odd primes with at least three levels.
-/

@[expose] public section

namespace HarmonicDigitSumsGaussianEdgeAndThreshold

open Finset

/-- The primes `p ≤ √n` lie in `(0, ⌊√n⌋]`. -/
theorem smallOdd_subset_primesIoc (n : ℕ) : smallOdd n ⊆ primesIoc 0 (Nat.sqrt n) := by
  intro p hp
  obtain ⟨hpp, -, h2⟩ := mem_smallOdd.1 hp
  simp only [primesIoc, mem_filter, mem_Ioc]
  exact ⟨⟨hpp.pos, Nat.le_sqrt'.2 h2⟩, hpp⟩

/-- (3c), the cutoff `y = ⌊√(n/F)⌋` of the exceptional primes: `y ≥ 3` and `n < 4 F y²`. -/
theorem ycut_bounds {n F : ℕ} (hF : 1 ≤ F) (h9 : 9 * F ≤ n) :
    3 ≤ Nat.sqrt (n / F) ∧ (n : ℝ) < 4 * F * (Nat.sqrt (n / F) : ℝ) ^ 2 := by
  set y := Nat.sqrt (n / F)
  have h9' : 9 ≤ n / F := (Nat.le_div_iff_mul_le (by omega)).2 (by linarith)
  have hy3 : 3 ≤ y := Nat.le_sqrt'.2 (by omega)
  refine ⟨hy3, ?_⟩
  have h1 : n < F * (n / F + 1) := Nat.lt_mul_div_succ n (by omega)
  have h2 : n / F < (y + 1) ^ 2 := Nat.lt_succ_sqrt' _
  have h3 : n < 4 * F * y ^ 2 := by
    have : (y + 1) ^ 2 ≤ 4 * y ^ 2 := by nlinarith
    calc n < F * (n / F + 1) := h1
      _ ≤ F * (y + 1) ^ 2 := Nat.mul_le_mul_left _ h2
      _ ≤ F * (4 * y ^ 2) := Nat.mul_le_mul_left _ this
      _ = 4 * F * y ^ 2 := by ring
  exact_mod_cast h3

theorem ord_identity {Cπ l a F : ℝ} (hl : 0 < l) (ha : 0 < a) :
    (8 * Cπ * a ^ 3 / l + 2 * l * a ^ 2) * (2 * F / a ^ 6) =
      (16 * Cπ * (F / l) + 4 * l * F / a) / a ^ 3 := by
  field_simp; ring

theorem exc_identity {r U a F : ℝ} (ha : 0 < a) :
    r * (3 * U) * (a ^ 2 * (F / a ^ 6)) = 3 * r * U * F / a / a ^ 3 := by
  field_simp

theorem t3_identity {r U Cs l y : ℝ} (hl : 0 < l) (hy : 0 < y) :
    r * (3 * U) * (Cs / (y * (l / 3))) = 9 * r * Cs * U / (l * y) := by
  field_simp; ring

/-- (3c): the total cost of all levels is at most `(16 C_π C + 3) W / √n`. -/
theorem cost_le {r n F : ℕ} {C Cπ Cs W U : ℝ} (hC : 0 < C) (hCπ : 0 ≤ Cπ) (hCs : 0 ≤ Cs)
    (hpi : ∀ x : ℕ, 2 ≤ x → ((primesIoc 0 x).card : ℝ) ≤ Cπ * x / Real.log x)
    (hsq : ∀ y N : ℕ, 2 ≤ y →
      ∑ p ∈ primesIoc y N, (1 : ℝ) / (p : ℝ) ^ 2 ≤ Cs / (y * Real.log y))
    (hn : 16 ≤ n) (hF : 1 ≤ F) (hl : 4 ≤ Real.log n)
    (hU : 0 ≤ U) (hUW : U ≤ W) (hWl : W ≤ Real.log n)
    (hFW : (F : ℝ) ≤ C * Real.log n * W) (hlogF : 1 + Real.log F ≤ 3 * U)
    (h3 : 324 * (r : ℝ) ^ 2 * Cs ^ 2 * C * W ≤ Real.log n)
    (hA : (13 * C + 3 * r * C) * Real.log n ^ 2 ≤ (n : ℝ) ^ ((1 : ℝ) / (6 : ℕ)))
    (ha1 : 1 ≤ (n : ℝ) ^ ((1 : ℝ) / (6 : ℕ))) :
    costUpTo r n F n ≤ (16 * Cπ * C + 3) * W / Real.sqrt n := by
  set l := Real.log n with hl_def
  set a := (n : ℝ) ^ ((1 : ℝ) / (6 : ℕ)) with ha_def
  have ha6 : a ^ 6 = n := rpow_one_div_pow n 6 (by norm_num)
  have ha0 : 0 < a := by linarith
  have hsqrt : Real.sqrt n = a ^ 3 := by
    rw [← ha6, show a ^ 6 = (a ^ 3) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have hcb : (n : ℝ) ^ ((1 : ℝ) / 3) = a ^ 2 := by
    rw [ha_def, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]; norm_num
  have hloga : Real.log a = l / 6 := by
    rw [ha_def, log_rpow_one_div (by omega), hl_def]; norm_num
  have hl0 : 0 < l := by linarith
  have hW0 : 0 ≤ W := hU.trans hUW
  have hF1 : (1 : ℝ) ≤ F := by exact_mod_cast hF
  have hFl : (F : ℝ) ≤ C * l ^ 2 := by
    have : C * l * W ≤ C * l * l := mul_le_mul_of_nonneg_left hWl (by positivity)
    nlinarith
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hCl : 13 * C * l ^ 2 ≤ a := le_trans (by nlinarith [sq_nonneg l]) hA
  have hrCl : 3 * r * C * l ^ 2 ≤ a := le_trans (by nlinarith [sq_nonneg l]) hA
  have ha2 : a ≤ a ^ 2 := by nlinarith
  have ha3 : a ≤ a ^ 6 := by nlinarith [pow_le_pow_right₀ ha1 (show 2 ≤ 6 by norm_num)]
  -- the count of the primes `p ≤ √n`
  set s := Nat.sqrt n with hs
  have hs4 : 4 ≤ s := Nat.le_sqrt'.2 (by omega)
  have hsa : (s : ℝ) ≤ a ^ 3 := hsqrt ▸ Real.nat_sqrt_le_real_sqrt
  have hns : (n : ℝ) < 4 * (s : ℝ) ^ 2 := by
    have h := Nat.lt_succ_sqrt' n
    have : n < 4 * s ^ 2 := by
      calc n < (s + 1) ^ 2 := h
        _ ≤ 4 * s ^ 2 := by nlinarith
    exact_mod_cast this
  have hs0 : (0 : ℝ) < s := by exact_mod_cast (show 0 < s by omega)
  have hlog2 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; norm_num at this; linarith
  have hlogs : l / 4 ≤ Real.log s := by
    have h := Real.log_lt_log hn0 hns
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow,
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow] at h
    push_cast at h; linarith
  have hcard : ((smallOdd n).card : ℝ) ≤ 4 * Cπ * a ^ 3 / l := by
    have h1 : ((smallOdd n).card : ℝ) ≤ ((primesIoc 0 s).card : ℝ) := by
      exact_mod_cast Finset.card_le_card (smallOdd_subset_primesIoc n)
    have h2 := hpi s (by omega)
    have h3 : Cπ * s / Real.log s ≤ Cπ * a ^ 3 / (l / 4) := by
      calc Cπ * s / Real.log s ≤ Cπ * a ^ 3 / Real.log s :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsa hCπ) (by linarith)
        _ ≤ Cπ * a ^ 3 / (l / 4) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hlogs
    have h4 : Cπ * a ^ 3 / (l / 4) = 4 * Cπ * a ^ 3 / l := by field_simp
    linarith
  have hcub := card_cubic_le n
  rw [hcb] at hcub
  have hcub0 : (0 : ℝ) ≤ (cubicSet n).card := Nat.cast_nonneg _
  -- the ordinary levels
  have hord : (∑ p ∈ smallOdd n, (Nat.log p n : ℝ)) * (2 * F / n) ≤
      (16 * Cπ * C * W + W) / a ^ 3 := by
    have h1 := sum_log_le n
    have h2 : (∑ p ∈ smallOdd n, (Nat.log p n : ℝ)) ≤ 8 * Cπ * a ^ 3 / l + 2 * l * a ^ 2 := by
      have : 2 * l * ((cubicSet n).card : ℝ) ≤ 2 * l * a ^ 2 :=
        mul_le_mul_of_nonneg_left hcub (by positivity)
      have e : 8 * Cπ * a ^ 3 / l = 2 * (4 * Cπ * a ^ 3 / l) := by ring
      linarith
    have h0 : (0 : ℝ) ≤ 2 * F / n := by positivity
    refine (mul_le_mul_of_nonneg_right h2 h0).trans ?_
    rw [← ha6, ord_identity hl0 ha0]
    · refine div_le_div_of_nonneg_right ?_ (by positivity)
      have t1 : 16 * Cπ * (F / l) ≤ 16 * Cπ * C * W := by
        have : (F : ℝ) / l ≤ C * W := by
          rw [div_le_iff₀ hl0]
          calc (F : ℝ) ≤ C * l * W := hFW
            _ = C * W * l := by ring
        calc 16 * Cπ * (F / l) ≤ 16 * Cπ * (C * W) :=
              mul_le_mul_of_nonneg_left this (by positivity)
          _ = 16 * Cπ * C * W := by ring
      have t2 : 4 * l * F / a ≤ W := by
        rw [div_le_iff₀ ha0]
        have h1 : 4 * l * F ≤ 4 * l * (C * l * W) := mul_le_mul_of_nonneg_left hFW (by positivity)
        have h2 : 4 * C * l ^ 2 ≤ a := by
          have : 0 ≤ C * l ^ 2 := by positivity
          linarith
        have h3 : 4 * C * l ^ 2 * W ≤ a * W := mul_le_mul_of_nonneg_right h2 hW0
        have e : 4 * l * (C * l * W) = 4 * C * l ^ 2 * W := by ring
        have e2 : a * W = W * a := by ring
        linarith
      linarith
  -- the exceptional primes
  have h9 : 9 * F ≤ n := by
    have : (9 : ℝ) * F ≤ n := by
      have : 0 ≤ C * l ^ 2 := by positivity
      linarith
    exact_mod_cast this
  obtain ⟨hy3, hyF⟩ := ycut_bounds hF h9
  set y := Nat.sqrt (n / F) with hy
  have hy0 : (0 : ℝ) < y := by exact_mod_cast (show 0 < y by omega)
  have hya : a ^ 2 ≤ (y : ℝ) := by
    by_contra h; push Not at h
    have h1 : (y : ℝ) ^ 2 < (a ^ 2) ^ 2 := pow_lt_pow_left₀ h (Nat.cast_nonneg _) (by norm_num)
    have h4F : 4 * (F : ℝ) ≤ a ^ 2 := by
      have : 0 ≤ C * l ^ 2 := by positivity
      linarith
    have h2 : 4 * (F : ℝ) * (y : ℝ) ^ 2 ≤ a ^ 2 * (y : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_right h4F (by positivity)
    have h3 : a ^ 2 * (y : ℝ) ^ 2 < a ^ 2 * (a ^ 2) ^ 2 := mul_lt_mul_of_pos_left h1 (by positivity)
    have e : a ^ 2 * (a ^ 2) ^ 2 = a ^ 6 := by ring
    linarith
  have hlogy : l / 3 ≤ Real.log y := by
    have := Real.log_le_log (by positivity) hya
    rw [Real.log_pow, hloga] at this; push_cast at this; linarith
  have hexc := sum_exc_le (n := n) hF (by omega)
  have hsqy := hsq y n (by omega)
  rw [← hy] at hexc
  have hlogF0 : 0 ≤ (r : ℝ) * (1 + Real.log F) :=
    mul_nonneg (Nat.cast_nonneg r) (by linarith [Real.log_nonneg hF1])
  have hX0 : 0 ≤ Cs / (y * Real.log y) + a ^ 2 * (F / n) := by
    have : 0 ≤ Real.log y := by linarith
    positivity
  have hexc2 : (r : ℝ) * (1 + Real.log F) * ∑ p ∈ excSet n F, 1 / (Qp n p : ℝ) ≤
      (r : ℝ) * (3 * U) * (Cs / (y * Real.log y) + a ^ 2 * (F / n)) := by
    have e1 : ∑ p ∈ excSet n F, 1 / (Qp n p : ℝ) ≤ Cs / (y * Real.log y) + a ^ 2 * (F / n) := by
      have : ((cubicSet n).card : ℝ) * (F / n) ≤ a ^ 2 * (F / n) :=
        mul_le_mul_of_nonneg_right hcub (by positivity)
      linarith
    calc (r : ℝ) * (1 + Real.log F) * ∑ p ∈ excSet n F, 1 / (Qp n p : ℝ)
        ≤ (r : ℝ) * (1 + Real.log F) * (Cs / (y * Real.log y) + a ^ 2 * (F / n)) :=
          mul_le_mul_of_nonneg_left e1 hlogF0
      _ ≤ (r : ℝ) * (3 * U) * (Cs / (y * Real.log y) + a ^ 2 * (F / n)) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hlogF (Nat.cast_nonneg r)) hX0
  have hT3 : (r : ℝ) * (3 * U) * (Cs / (y * Real.log y)) ≤ W / a ^ 3 := by
    have hk : 9 * r * Cs * a ^ 3 ≤ l * y := by
      by_contra h; push Not at h
      have hsq' : (l * y) * (l * y) < (9 * r * Cs * a ^ 3) * (9 * r * Cs * a ^ 3) :=
        mul_self_lt_mul_self (by positivity) h
      have e : (9 * r * Cs * a ^ 3) * (9 * r * Cs * a ^ 3) = 81 * r ^ 2 * Cs ^ 2 * n := by
        rw [← ha6]; ring
      have hF324 : 324 * (r : ℝ) ^ 2 * Cs ^ 2 * F ≤ l * l := by
        have : 324 * (r : ℝ) ^ 2 * Cs ^ 2 * F ≤ 324 * (r : ℝ) ^ 2 * Cs ^ 2 * (C * l * W) :=
          mul_le_mul_of_nonneg_left hFW (by positivity)
        have h' := mul_le_mul_of_nonneg_left h3 hl0.le
        have e' : 324 * (r : ℝ) ^ 2 * Cs ^ 2 * (C * l * W) = l * (324 * r ^ 2 * Cs ^ 2 * C * W) := by
          ring
        linarith
      have h4 : 81 * (r : ℝ) ^ 2 * Cs ^ 2 * n ≤ 81 * (r : ℝ) ^ 2 * Cs ^ 2 * (4 * F * y ^ 2) :=
        mul_le_mul_of_nonneg_left hyF.le (by positivity)
      have h5 : 324 * (r : ℝ) ^ 2 * Cs ^ 2 * F * (y : ℝ) ^ 2 ≤ l * l * (y : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right hF324 (sq_nonneg _)
      have e2 : 81 * (r : ℝ) ^ 2 * Cs ^ 2 * (4 * F * y ^ 2) =
          324 * (r : ℝ) ^ 2 * Cs ^ 2 * F * (y : ℝ) ^ 2 := by ring
      have e3 : (l * y) * (l * y) = l * l * (y : ℝ) ^ 2 := by ring
      linarith
    have hly : Cs / (y * Real.log y) ≤ Cs / (y * (l / 3)) :=
      div_le_div_of_nonneg_left hCs (by positivity) (mul_le_mul_of_nonneg_left hlogy hy0.le)
    calc (r : ℝ) * (3 * U) * (Cs / (y * Real.log y)) ≤ (r : ℝ) * (3 * U) * (Cs / (y * (l / 3))) :=
          mul_le_mul_of_nonneg_left hly (by positivity)
      _ = 9 * r * Cs * U / (l * y) := t3_identity hl0 hy0
      _ ≤ W / a ^ 3 := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have : U * (9 * r * Cs * a ^ 3) ≤ U * (l * y) := mul_le_mul_of_nonneg_left hk hU
          have : U * (l * y) ≤ W * (l * y) := mul_le_mul_of_nonneg_right hUW (by positivity)
          have e : 9 * r * Cs * U * a ^ 3 = U * (9 * r * Cs * a ^ 3) := by ring
          linarith
  have hT4 : (r : ℝ) * (3 * U) * (a ^ 2 * (F / n)) ≤ W / a ^ 3 := by
    rw [← ha6, exc_identity ha0]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    rw [div_le_iff₀ ha0]
    have hUl : U ≤ l := hUW.trans hWl
    have h1 : 3 * r * U * F ≤ 3 * r * U * (C * l * W) :=
      mul_le_mul_of_nonneg_left hFW (by positivity)
    have h2 : 3 * (r : ℝ) * U * (C * l * W) ≤ 3 * r * l * (C * l * W) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hUl (by positivity)) (by positivity)
    have h3 : 3 * (r : ℝ) * l * (C * l * W) = (3 * r * C * l ^ 2) * W := by ring
    have h4 : (3 * r * C * l ^ 2) * W ≤ a * W := mul_le_mul_of_nonneg_right hrCl hW0
    linarith
  -- total
  have htot := costUpTo_le (r := r) hF (n := n)
  rw [hsqrt]
  have e : (16 * Cπ * C + 3) * W / a ^ 3 =
      (16 * Cπ * C * W + W) / a ^ 3 + W / a ^ 3 + W / a ^ 3 := by ring
  rw [e]
  have : (r : ℝ) * (3 * U) * (Cs / (y * Real.log y) + a ^ 2 * (F / n)) =
      (r : ℝ) * (3 * U) * (Cs / (y * Real.log y)) + (r : ℝ) * (3 * U) * (a ^ 2 * (F / n)) := by
    ring
  linarith

end HarmonicDigitSumsGaussianEdgeAndThreshold
