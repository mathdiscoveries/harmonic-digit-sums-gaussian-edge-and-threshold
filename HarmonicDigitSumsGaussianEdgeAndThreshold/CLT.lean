/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import HarmonicDigitSumsGaussianEdgeAndThreshold.Statements
public import HarmonicDigitSumsGaussianEdgeAndThreshold.CLTFactor
public import Mathlib.MeasureTheory.Measure.LevyConvergence
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# A central limit theorem for bounded summands on a finite box (Step 7a)

The written proof applies the Lindeberg–Feller theorem (Section 1.2) and its consequence for
moving thresholds `t_n → t` to the summands `Y_p = (d_p(U_p) − E d_p(U_p)) / p`. These are
uniformly bounded by `M_n` with `M_n / σ → 0`, so the Lindeberg sums vanish for large `n`.
This file proves that bounded case directly, for independent uniform coordinates on a box
`∏_{p ∈ P} A_p` (`boxF`):

* the characteristic function of the empirical law of `S / s − τ + t` factorises over the
  coordinates (`charFun_box`);
* each factor is `exp(−c² v_p / 2)` up to `|c|³ M v_p + (c² v_p / 2)²` (`CLTFactor`), so the
  product tends to `exp(−θ² / 2)`;
* Lévy's continuity theorem (`ProbabilityMeasure.tendsto_iff_tendsto_charFun`) gives weak
  convergence to the standard Gaussian, and the portmanteau theorem for `Iic t` (whose
  frontier `{t}` is Gaussian-null) gives `clt_box`.

The shift by `t − τ_n` inside the empirical law takes care of the moving threshold, so no
separate monotonicity argument is needed.
-/

@[expose] public section

namespace HarmonicDigitSumsGaussianEdgeAndThreshold

open Finset Complex MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical ENNReal NNReal

/-! ## Empirical laws -/

/-- The empirical law of `g x` for `x` uniform on nonempty `B`, counting repeated values with
multiplicity. -/
noncomputable def empLaw {β : Type*} (B : Finset β) (g : β → ℝ) : Measure ℝ :=
  ((B.card : ℝ≥0∞)⁻¹) • ∑ x ∈ B, Measure.dirac (g x)

theorem empLaw_isProb {β : Type*} {B : Finset β} (hB : B.Nonempty) (g : β → ℝ) :
    IsProbabilityMeasure (empLaw B g) := by
  constructor
  have hc : (B.card : ℝ≥0∞) ≠ 0 := by exact_mod_cast hB.card_pos.ne'
  rw [empLaw, Measure.smul_apply, Measure.coe_finsetSum, Finset.sum_apply]
  simp only [measure_univ, sum_const, nsmul_eq_mul, mul_one, smul_eq_mul]
  exact ENNReal.inv_mul_cancel hc (ENNReal.natCast_ne_top _)

/-- The characteristic function of an empirical law is the average of `exp(iθ g)`. -/
theorem charFun_empLaw {β : Type*} (B : Finset β) (g : β → ℝ) (θ : ℝ) :
    charFun (empLaw B g) θ = (∑ x ∈ B, Complex.exp ((θ * g x : ℝ) * I)) / (B.card : ℂ) := by
  rw [charFun_apply_real, empLaw, integral_smul_measure, integral_finsetSum_measure]
  · simp only [integral_dirac, ENNReal.toReal_inv, ENNReal.toReal_natCast, Complex.real_smul]
    push_cast
    rw [div_eq_inv_mul]
  · intro x _
    exact integrable_dirac (by simp)

/-- The mass of `Iic t` under an empirical law. -/
theorem empLaw_Iic {β : Type*} (B : Finset β) (g : β → ℝ) (t : ℝ) :
    (empLaw B g (Set.Iic t)).toReal =
      ((B.filter (fun x => g x ≤ t)).card : ℝ) / B.card := by
  rw [empLaw, Measure.smul_apply, Measure.coe_finsetSum, Finset.sum_apply]
  have : ∑ x ∈ B, Measure.dirac (g x) (Set.Iic t) = ((B.filter (fun x => g x ≤ t)).card : ℝ≥0∞) := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Measure.dirac_apply' _ measurableSet_Iic]
    by_cases h : g x ≤ t <;> simp [h]
  rw [this, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_inv]
  simp [div_eq_inv_mul]

/-! ## The Gaussian limit -/

/-- `Phi` is the distribution function of the standard Gaussian law. -/
theorem Phi_eq_gaussianReal (t : ℝ) : Phi t = (gaussianReal 0 1 (Set.Iic t)).toReal := by
  rw [gaussianReal_apply_eq_integral _ one_ne_zero, ENNReal.toReal_ofReal
    (setIntegral_nonneg measurableSet_Iic fun x _ => gaussianPDFReal_nonneg _ _ _), Phi]
  refine setIntegral_congr_fun measurableSet_Iic fun x _ => ?_
  simp [gaussianPDFReal]

/-- The box of a family of nonempty sets is nonempty. -/
theorem boxF_nonempty {P : Finset ℕ} {A : (p : ℕ) → Finset (ZMod p)} (hA : ∀ p, (A p).Nonempty) :
    (boxF P A).Nonempty := by
  rw [← Finset.card_pos, card_boxF]
  exact Finset.prod_pos fun p _ => (hA p).card_pos

/-- The characteristic function of the shifted, rescaled sum factorises over the coordinates
of the box: the independence of the `U_p` (Step 1d), used in Step 7a. -/
theorem charFun_box (P : Finset ℕ) (A : (p : ℕ) → Finset (ZMod p)) (Y : (p : ℕ) → ZMod p → ℝ)
    (s τ t θ : ℝ) :
    charFun (empLaw (boxF P A) (fun x => (∑ p ∈ P, Y p (x p)) / s - τ + t)) θ =
      Complex.exp ((θ * (t - τ) : ℝ) * I) *
        ∏ p ∈ P, (∑ a ∈ A p, Complex.exp (((θ / s) * Y p a : ℝ) * I)) / ((A p).card : ℂ) := by
  rw [charFun_empLaw, Finset.prod_div_distrib, card_boxF, Nat.cast_prod, ← sum_prod_boxF,
    ← mul_div_assoc, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Complex.exp_sum, ← Complex.exp_add]
  congr 1
  rw [← Finset.sum_mul, ← Complex.ofReal_sum, ← Finset.mul_sum, ← add_mul, ← Complex.ofReal_add]
  congr 2
  ring

/-- `E Y² ≤ M²` for a variable bounded by `M`. -/
theorem var_le_sq {α : Type*} (A : Finset α) (Y : α → ℝ) (M : ℝ) (hM : ∀ x ∈ A, |Y x| ≤ M) :
    (∑ x ∈ A, Y x ^ 2) / A.card ≤ M ^ 2 := by
  rcases A.eq_empty_or_nonempty with h | h
  · subst h; simp only [Finset.sum_empty, zero_div]; exact sq_nonneg M
  have hcard : (0 : ℝ) < A.card := by exact_mod_cast h.card_pos
  rw [div_le_iff₀ hcard]
  calc ∑ x ∈ A, Y x ^ 2 ≤ ∑ _x ∈ A, M ^ 2 := sum_le_sum fun x hx => by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hM x hx) 2
    _ = M ^ 2 * A.card := by rw [sum_const, nsmul_eq_mul, mul_comm]

/-- Step 7a: the product of the characteristic functions of the summands tends to the
Gaussian `exp(−θ² / 2)` when the summands are bounded by `M_n = o(s_n)`. -/
theorem tendsto_prod_charSum (P : ℕ → Finset ℕ) (A : ℕ → (p : ℕ) → Finset (ZMod p))
    (Y : ℕ → (p : ℕ) → ZMod p → ℝ) (hA : ∀ n p, (A n p).Nonempty)
    (hmean : ∀ n, ∀ p ∈ P n, ∑ x ∈ A n p, Y n p x = 0)
    (s : ℕ → ℝ) (hs : ∀ n, s n ^ 2 = ∑ p ∈ P n, (∑ x ∈ A n p, Y n p x ^ 2) / (A n p).card)
    (hspos : ∀ᶠ n in atTop, 0 < s n)
    (M : ℕ → ℝ) (hM : ∀ n, ∀ p ∈ P n, ∀ x ∈ A n p, |Y n p x| ≤ M n)
    (hMs : Tendsto (fun n => M n / s n) atTop (𝓝 0)) (θ : ℝ) :
    Tendsto (fun n => ∏ p ∈ P n,
        (∑ a ∈ A n p, Complex.exp (((θ / s n) * Y n p a : ℝ) * I)) / ((A n p).card : ℂ))
      atTop (𝓝 (Complex.exp (-((θ ^ 2 / 2 : ℝ) : ℂ)))) := by
  set v : ℕ → (p : ℕ) → ℝ := fun n p => (∑ x ∈ A n p, Y n p x ^ 2) / (A n p).card with hv
  have hbound : Tendsto (fun n => |θ| ^ 3 * (M n / s n) + θ ^ 4 * (M n / s n) ^ 2 / 4)
      atTop (𝓝 0) := by
    have := ((hMs.const_mul (|θ| ^ 3)).add ((hMs.pow 2).const_mul (θ ^ 4) |>.div_const 4))
    simpa using this
  have hsmall : ∀ᶠ n in atTop, |θ| * (M n / s n) ≤ 1 := by
    have := hMs.const_mul |θ|
    rw [mul_zero] at this
    exact (this.eventually (gt_mem_nhds one_pos)).mono fun n hn => hn.le
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hbound
  filter_upwards [hspos, hsmall] with n hsn hsm
  set c : ℝ := θ / s n with hc
  have hcM : |c| * M n ≤ 1 := by
    rw [hc, abs_div, abs_of_pos hsn, div_mul_eq_mul_div, mul_div_assoc]; exact hsm
  have hgauss : Complex.exp (-((θ ^ 2 / 2 : ℝ) : ℂ)) =
      ∏ p ∈ P n, Complex.exp (-(((c ^ 2 * v n p) / 2 : ℝ) : ℂ)) := by
    rw [← Complex.exp_sum, Finset.sum_neg_distrib, ← Complex.ofReal_sum]
    congr 3
    rw [← Finset.sum_div, ← Finset.mul_sum]
    have : ∑ p ∈ P n, v n p = s n ^ 2 := by rw [hs n]
    rw [this, hc, div_pow, div_mul_cancel₀ _ (pow_pos hsn 2).ne']
  rw [hgauss]
  refine (norm_prod_sub_prod_le _ _ _ (fun p _ => norm_charSum_le_one _ (hA n p) _ _)
    (fun p _ => by
      rw [Complex.norm_exp]; simp only [Complex.neg_re, Complex.ofReal_re]
      rw [Real.exp_le_one_iff, neg_nonpos]
      exact div_nonneg (mul_nonneg (sq_nonneg _) (div_nonneg (sum_nonneg fun _ _ =>
        sq_nonneg _) (Nat.cast_nonneg _))) zero_le_two)).trans ?_
  have hM0 : ∀ p ∈ P n, 0 ≤ M n := fun p hp => by
    obtain ⟨x, hx⟩ := hA n p; exact (abs_nonneg _).trans (hM n p hp x hx)
  calc ∑ p ∈ P n, ‖(∑ a ∈ A n p, Complex.exp ((c * Y n p a : ℝ) * I)) / ((A n p).card : ℂ) -
        Complex.exp (-(((c ^ 2 * v n p) / 2 : ℝ) : ℂ))‖
      ≤ ∑ p ∈ P n, (|c| ^ 3 * M n * v n p + ((c ^ 2 * v n p) / 2) ^ 2) :=
        sum_le_sum fun p hp => norm_charSum_sub_exp_le _ (hA n p) _ _ _ (hmean n p hp)
          (hM n p hp) hcM
    _ ≤ ∑ p ∈ P n, (|c| ^ 3 * M n * v n p + (c ^ 2 * M n ^ 2 / 2) * ((c ^ 2 * v n p) / 2)) := by
        refine sum_le_sum fun p hp => ?_
        have hv0 : 0 ≤ v n p := div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)
        have hvM : v n p ≤ M n ^ 2 := var_le_sq _ _ _ (hM n p hp)
        have h1 : (c ^ 2 * v n p) / 2 ≤ c ^ 2 * M n ^ 2 / 2 := by
          have := mul_le_mul_of_nonneg_left hvM (sq_nonneg c); linarith
        have h2 : 0 ≤ (c ^ 2 * v n p) / 2 := by positivity
        rw [sq ((c ^ 2 * v n p) / 2)]
        gcongr
    _ = |c| ^ 3 * M n * s n ^ 2 + (c ^ 2 * M n ^ 2 / 2) * (c ^ 2 * s n ^ 2 / 2) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_div,
          ← Finset.mul_sum, hs n]
    _ = |θ| ^ 3 * (M n / s n) + θ ^ 4 * (M n / s n) ^ 2 / 4 := by
        rw [hc, abs_div, abs_of_pos hsn]
        field_simp
        ring

/-- **The bounded central limit theorem on a box** (replaces the Lindeberg–Feller theorem of
Section 1.2 and its consequence, in the case used in Step 7a): for independent uniform
coordinates on `∏_{p ∈ P_n} A_{n,p}` with every `A_{n,p}` nonempty, centred summands `Y_{n,p}`
bounded by `M_n` with `M_n / s_n → 0`, `s_n² = ∑_p Var Y_{n,p}`, `s_n > 0` eventually and `τ_n → t`,
`P(∑_p Y_{n,p} ≤ τ_n s_n) → Φ(t)`. -/
theorem clt_box (P : ℕ → Finset ℕ) (A : ℕ → (p : ℕ) → Finset (ZMod p))
    (Y : ℕ → (p : ℕ) → ZMod p → ℝ) (hA : ∀ n p, (A n p).Nonempty)
    (hmean : ∀ n, ∀ p ∈ P n, ∑ x ∈ A n p, Y n p x = 0)
    (s : ℕ → ℝ) (hs : ∀ n, s n ^ 2 = ∑ p ∈ P n, (∑ x ∈ A n p, Y n p x ^ 2) / (A n p).card)
    (hspos : ∀ᶠ n in atTop, 0 < s n)
    (M : ℕ → ℝ) (hM : ∀ n, ∀ p ∈ P n, ∀ x ∈ A n p, |Y n p x| ≤ M n)
    (hMs : Tendsto (fun n => M n / s n) atTop (𝓝 0))
    (τ : ℕ → ℝ) (t : ℝ) (hτ : Tendsto τ atTop (𝓝 t)) :
    Tendsto (fun n => ((((boxF (P n) (A n)).filter
        (fun x => ∑ p ∈ P n, Y n p (x p) ≤ τ n * s n)).card : ℝ) /
        (boxF (P n) (A n)).card)) atTop (𝓝 (Phi t)) := by
  set g : ℕ → ((p : ℕ) → ZMod p) → ℝ := fun n x => (∑ p ∈ P n, Y n p (x p)) / s n - τ n + t
    with hg
  let μs : ℕ → ProbabilityMeasure ℝ := fun n =>
    ⟨empLaw (boxF (P n) (A n)) (g n), empLaw_isProb (boxF_nonempty (hA n)) _⟩
  let μ₀ : ProbabilityMeasure ℝ := ⟨gaussianReal 0 1, inferInstance⟩
  have hlim : Tendsto μs atTop (𝓝 μ₀) := by
    rw [ProbabilityMeasure.tendsto_iff_tendsto_charFun]
    intro θ
    change Tendsto (fun n => charFun (empLaw (boxF (P n) (A n)) (g n)) θ) atTop
      (𝓝 (charFun (gaussianReal 0 1) θ))
    simp only [hg, charFun_box]
    have h1 : Tendsto (fun n => Complex.exp ((θ * (t - τ n) : ℝ) * I)) atTop (𝓝 1) := by
      have : Tendsto (fun n => θ * (t - τ n)) atTop (𝓝 0) := by
        have := (tendsto_const_nhds (x := t)).sub hτ
        simpa using this.const_mul θ
      have hc : Continuous fun y : ℝ => Complex.exp ((y : ℂ) * I) := by fun_prop
      have h := (hc.tendsto 0).comp this
      simp only [Function.comp_def, Complex.ofReal_zero, zero_mul, Complex.exp_zero] at h
      exact h
    have h2 := tendsto_prod_charSum P A Y hA hmean s hs hspos M hM hMs θ
    have := h1.mul h2
    rw [one_mul] at this
    convert this using 2
    rw [charFun_gaussianReal]
    push_cast
    ring_nf
  have hnull : (μ₀ : Measure ℝ) (frontier (Set.Iic t)) = 0 := by
    have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
    show (gaussianReal 0 1) (frontier (Set.Iic t)) = 0
    exact measure_mono_null (frontier_Iic_subset t) (measure_singleton t)
  have hconv := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hlim hnull
  have hreal := (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp hconv
  rw [Phi_eq_gaussianReal]
  refine hreal.congr' ?_
  filter_upwards [hspos] with n hsn
  change (empLaw (boxF (P n) (A n)) (g n) (Set.Iic t)).toReal = _
  rw [empLaw_Iic]
  congr 3
  refine Finset.filter_congr fun x _ => ?_
  simp only [hg, add_le_iff_nonpos_left, sub_nonpos]
  rw [div_le_iff₀ hsn]

end HarmonicDigitSumsGaussianEdgeAndThreshold
