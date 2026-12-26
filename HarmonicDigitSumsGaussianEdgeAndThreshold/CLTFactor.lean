/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr

/-!
# One factor of the characteristic function (Step 7a)

The written proof cites the Lindeberg–Feller theorem for the sum of the independent
summands `Y_p = (d_p(U_p) − E d_p(U_p)) / p`. Here only the bounded case is needed: every
summand is bounded by `M_n` and `M_n / σ → 0`. This file holds the estimates for one
summand. For a centred variable `Y` that is uniform on a finite set and bounded by `M`, and
a real `c` with `|c| M ≤ 1`, its characteristic function `φ(c) = E exp(i c Y)` satisfies
`|φ(c) − exp(−c² v / 2)| ≤ |c|³ M v + (c² v / 2)²`, where `v = E Y²`. It also holds the
elementary bound `|∏ a_i − ∏ b_i| ≤ ∑ |a_i − b_i|` for complex numbers of norm at most `1`.
-/

@[expose] public section

namespace HarmonicDigitSumsGaussianEdgeAndThreshold

open Finset Complex

/-- Telescoping bound for products, used to compare the characteristic function of the sum
with the Gaussian one factor by factor (Step 7a). -/
theorem norm_prod_sub_prod_le {ι : Type*} (s : Finset ι) (a b : ι → ℂ)
    (ha : ∀ i ∈ s, ‖a i‖ ≤ 1) (hb : ∀ i ∈ s, ‖b i‖ ≤ 1) :
    ‖∏ i ∈ s, a i - ∏ i ∈ s, b i‖ ≤ ∑ i ∈ s, ‖a i - b i‖ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [prod_insert hj, prod_insert hj, sum_insert hj]
    have ha' : ∀ i ∈ s, ‖a i‖ ≤ 1 := fun i hi => ha i (mem_insert_of_mem hi)
    have hb' : ∀ i ∈ s, ‖b i‖ ≤ 1 := fun i hi => hb i (mem_insert_of_mem hi)
    have hPa : ‖∏ i ∈ s, a i‖ ≤ 1 := by
      rw [norm_prod]; exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) ha'
    have hbj : ‖b j‖ ≤ 1 := hb j (mem_insert_self _ _)
    have e : a j * ∏ i ∈ s, a i - b j * ∏ i ∈ s, b i =
        (a j - b j) * ∏ i ∈ s, a i + b j * (∏ i ∈ s, a i - ∏ i ∈ s, b i) := by ring
    rw [e]
    calc ‖(a j - b j) * ∏ i ∈ s, a i + b j * (∏ i ∈ s, a i - ∏ i ∈ s, b i)‖
        ≤ ‖a j - b j‖ * ‖∏ i ∈ s, a i‖ + ‖b j‖ * ‖∏ i ∈ s, a i - ∏ i ∈ s, b i‖ := by
          refine (norm_add_le _ _).trans ?_; rw [norm_mul, norm_mul]
      _ ≤ ‖a j - b j‖ * 1 + 1 * ∑ i ∈ s, ‖a i - b i‖ := by
          gcongr
          exact ih ha' hb'
      _ = _ := by ring

/-- Second-order Taylor bound for `exp(iy)`, with a cubic remainder (Step 7a). -/
theorem norm_exp_mul_I_sub_le {y : ℝ} (hy : |y| ≤ 1) :
    ‖Complex.exp (y * I) - (1 + y * I - (y ^ 2 : ℝ) / 2)‖ ≤ |y| ^ 3 := by
  have hx : ‖(y : ℂ) * I‖ ≤ 1 := by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]; exact hy
  have h := Complex.exp_bound hx (n := 3) (by norm_num)
  have hnorm : ‖(y : ℂ) * I‖ = |y| := by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have hsum : ∑ m ∈ range 3, ((y : ℂ) * I) ^ m / (m.factorial : ℂ) =
      1 + y * I - ((y ^ 2 : ℝ) : ℂ) / 2 := by
    simp only [sum_range_succ, range_zero, sum_empty, pow_zero, pow_one, Nat.factorial,
      Nat.cast_one, div_one, zero_add, Nat.succ_eq_add_one, mul_pow, I_sq]
    push_cast; ring
  rw [hsum, hnorm] at h
  refine h.trans ?_
  have : ((Nat.succ 3 : ℕ) : ℝ) * ((Nat.factorial 3 : ℕ) * (3 : ℕ) : ℝ)⁻¹ ≤ 1 := by
    norm_num [Nat.factorial]
  calc |y| ^ 3 * (((Nat.succ 3 : ℕ) : ℝ) * ((Nat.factorial 3 : ℕ) * (3 : ℕ) : ℝ)⁻¹)
      ≤ |y| ^ 3 * 1 := by gcongr
    _ = |y| ^ 3 := mul_one _

/-- `|exp(−x) − (1 − x)| ≤ x²` for `|x| ≤ 1` (Step 7a). -/
theorem norm_cexp_neg_sub_le {x : ℝ} (hx : |x| ≤ 1) :
    ‖Complex.exp (-(x : ℂ)) - (1 - (x : ℂ))‖ ≤ x ^ 2 := by
  have h := Real.norm_exp_sub_one_sub_id_le (x := -x) (by rw [Real.norm_eq_abs, abs_neg]; exact hx)
  have e : Complex.exp (-(x : ℂ)) - (1 - (x : ℂ)) = ((Real.exp (-x) - 1 - -x : ℝ) : ℂ) := by
    push_cast; ring
  rw [e, Complex.norm_real]
  simpa using h

/-- The characteristic function of a centred variable `Y`, uniform on a finite set `A` and
bounded by `M`, at a point `c` with `|c| M ≤ 1`: one factor of Step 7a. -/
theorem norm_charSum_sub_exp_le {α : Type*} (A : Finset α) (hA : A.Nonempty) (Y : α → ℝ)
    (M c : ℝ) (hmean : ∑ x ∈ A, Y x = 0) (hM : ∀ x ∈ A, |Y x| ≤ M) (hcM : |c| * M ≤ 1) :
    ‖(∑ x ∈ A, Complex.exp ((c * Y x : ℝ) * I)) / (A.card : ℂ) -
        Complex.exp (-(((c ^ 2 * ((∑ x ∈ A, Y x ^ 2) / A.card)) / 2 : ℝ) : ℂ))‖ ≤
      |c| ^ 3 * M * ((∑ x ∈ A, Y x ^ 2) / A.card) +
        ((c ^ 2 * ((∑ x ∈ A, Y x ^ 2) / A.card)) / 2) ^ 2 := by
  set v : ℝ := (∑ x ∈ A, Y x ^ 2) / A.card with hv
  have hcard : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  have hcardC : (A.card : ℂ) ≠ 0 := by exact_mod_cast hcard.ne'
  have hM0 : 0 ≤ M := by
    obtain ⟨x, hx⟩ := hA; exact (abs_nonneg _).trans (hM x hx)
  have hvM : v ≤ M ^ 2 := by
    rw [hv, div_le_iff₀ hcard]
    calc ∑ x ∈ A, Y x ^ 2 ≤ ∑ _x ∈ A, M ^ 2 := sum_le_sum fun x hx => by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hM x hx) 2
      _ = M ^ 2 * A.card := by rw [sum_const, nsmul_eq_mul, mul_comm]
  have hv0 : 0 ≤ v := by rw [hv]; positivity
  -- the Taylor step, summed over `A`
  have hterm : ∀ x ∈ A, ‖Complex.exp ((c * Y x : ℝ) * I) -
      (1 + (c * Y x : ℝ) * I - (((c * Y x) ^ 2 : ℝ) : ℂ) / 2)‖ ≤ |c| ^ 3 * M * Y x ^ 2 := by
    intro x hx
    have hcY : |c * Y x| ≤ 1 := by
      rw [abs_mul]; exact (mul_le_mul_of_nonneg_left (hM x hx) (abs_nonneg c)).trans hcM
    refine (norm_exp_mul_I_sub_le hcY).trans ?_
    rw [abs_mul, mul_pow]
    have : |Y x| ^ 3 ≤ M * Y x ^ 2 := by
      rw [pow_succ, ← sq_abs (Y x), mul_comm]
      exact mul_le_mul_of_nonneg_right (hM x hx) (by positivity)
    calc |c| ^ 3 * |Y x| ^ 3 ≤ |c| ^ 3 * (M * Y x ^ 2) := by gcongr
      _ = |c| ^ 3 * M * Y x ^ 2 := by ring
  have hsumY : ∑ x ∈ A, ((c * Y x : ℝ) : ℂ) * I = 0 := by
    rw [← sum_mul, ← Complex.ofReal_sum, ← mul_sum, hmean]; simp
  have hsumY2 : ∑ x ∈ A, (((c * Y x) ^ 2 : ℝ) : ℂ) / 2 =
      (A.card : ℂ) * (((c ^ 2 * v) / 2 : ℝ) : ℂ) := by
    rw [← Finset.sum_div, ← Complex.ofReal_sum]
    have : ∑ x ∈ A, (c * Y x) ^ 2 = c ^ 2 * (A.card * v) := by
      rw [hv, mul_div_cancel₀ _ hcard.ne', mul_sum]; exact sum_congr rfl fun _ _ => by ring
    rw [this]; push_cast; ring
  have hstep1 : ‖(∑ x ∈ A, Complex.exp ((c * Y x : ℝ) * I)) / (A.card : ℂ) -
      (1 - (((c ^ 2 * v) / 2 : ℝ) : ℂ))‖ ≤ |c| ^ 3 * M * v := by
    have e : (∑ x ∈ A, Complex.exp ((c * Y x : ℝ) * I)) / (A.card : ℂ) -
        (1 - (((c ^ 2 * v) / 2 : ℝ) : ℂ)) =
        (∑ x ∈ A, (Complex.exp ((c * Y x : ℝ) * I) -
          (1 + (c * Y x : ℝ) * I - (((c * Y x) ^ 2 : ℝ) : ℂ) / 2))) / (A.card : ℂ) := by
      rw [sum_sub_distrib, sum_sub_distrib, sum_add_distrib, hsumY, hsumY2, sum_const,
        nsmul_eq_mul, mul_one, eq_div_iff hcardC, sub_mul, div_mul_cancel₀ _ hcardC]
      ring
    rw [e, norm_div, Complex.norm_natCast, div_le_iff₀ hcard]
    refine (norm_sum_le _ _).trans ?_
    refine (sum_le_sum hterm).trans (le_of_eq ?_)
    rw [← mul_sum, hv]; field_simp
  have hx1 : |(c ^ 2 * v) / 2| ≤ 1 := by
    rw [abs_of_nonneg (by positivity)]
    have : c ^ 2 * v ≤ (|c| * M) ^ 2 := by
      rw [mul_pow, sq_abs]; exact mul_le_mul_of_nonneg_left hvM (sq_nonneg c)
    have : (|c| * M) ^ 2 ≤ 1 := by
      have h0 : 0 ≤ |c| * M := mul_nonneg (abs_nonneg _) hM0
      nlinarith
    linarith
  have hstep2 := norm_cexp_neg_sub_le hx1
  calc _ ≤ ‖(∑ x ∈ A, Complex.exp ((c * Y x : ℝ) * I)) / (A.card : ℂ) -
          (1 - (((c ^ 2 * v) / 2 : ℝ) : ℂ))‖ +
        ‖Complex.exp (-(((c ^ 2 * v) / 2 : ℝ) : ℂ)) - (1 - (((c ^ 2 * v) / 2 : ℝ) : ℂ))‖ := by
          refine (norm_sub_le_norm_sub_add_norm_sub _ (1 - (((c ^ 2 * v) / 2 : ℝ) : ℂ)) _).trans
            (le_of_eq ?_)
          rw [norm_sub_rev (1 - _)]
    _ ≤ _ := add_le_add hstep1 hstep2

/-- The average of `exp(i c Y)` over a finite set has norm at most `1`. -/
theorem norm_charSum_le_one {α : Type*} (A : Finset α) (hA : A.Nonempty) (Y : α → ℝ) (c : ℝ) :
    ‖(∑ x ∈ A, Complex.exp ((c * Y x : ℝ) * I)) / (A.card : ℂ)‖ ≤ 1 := by
  have hcard : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  rw [norm_div, Complex.norm_natCast, div_le_one hcard]
  refine (norm_sum_le _ _).trans (le_of_eq ?_)
  simp only [Complex.norm_exp_ofReal_mul_I, sum_const, nsmul_eq_mul, mul_one]

end HarmonicDigitSumsGaussianEdgeAndThreshold
