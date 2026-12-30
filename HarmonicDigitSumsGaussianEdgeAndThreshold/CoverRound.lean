/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import HarmonicDigitSumsGaussianEdgeAndThreshold.CoverStep
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Part I: Lemma 2.4 (adaptive grid) and Lemma 2.5 (one round)

The descent of `CoverStep` is run from `y` down to `J = ⌊log y / 8⌋`. The written proof takes
`J = ⌊log y / 2⌋` and uses `ψ(J) ≤ 2J` from the prime number theorem; with Chebyshev's
bound `ψ(x) ≤ (log 4 + 4) x` (Mathlib) the choice `J = ⌊log y / 8⌋` gives `K_J ≤ y` in the
same way. The total subtracted is at most `2/√J + #{prime powers ≤ y}/y`, which is `≤ 1/4`
for large `y`; the count of primes uses `PiUpperProp`.

Lemma 2.5 uses `y_t = ⌈4 log t⌉` instead of `⌈2 log t⌉`, because the lower bound
`2^y ≤ (y + 1) K_y` (Mathlib) replaces `ψ(y) ≥ 0.9 y` in the proof that `K_y > 4p`.
-/

@[expose] public section

namespace HarmonicDigitSumsGaussianEdgeAndThreshold

open Finset Filter Topology Asymptotics

/-! ## The total subtracted in Lemma 2.4 -/

/-- One level costs at most `1/(q t_q) ≤ 1/(qτ_q) = 1/min(q^{3/2}, y) ≤ q^{-3/2} + 1/y`
(Lemma 2.4, "Total subtracted"). -/
theorem level_cost_le {y k : ℕ} (hk : 1 ≤ k) (hy : 1 ≤ y) :
    (1 : ℝ) / ((k : ℝ) * tmul y k) ≤ 1 / ((k : ℝ) * Real.sqrt k) + 1 / y := by
  have hτ := tauq_pos (y := y) hk hy
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have hypos : (0 : ℝ) < y := by exact_mod_cast hy
  have hsq : 0 < Real.sqrt k := Real.sqrt_pos.2 hkpos
  have h1 : (1 : ℝ) / ((k : ℝ) * tmul y k) ≤ 1 / ((k : ℝ) * tauq y k) :=
    one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left (le_tmul y k) hkpos.le)
  refine h1.trans ?_
  unfold tauq
  rcases min_choice (Real.sqrt k) ((y : ℝ) / k) with h | h <;> rw [h]
  · have : (0 : ℝ) ≤ 1 / y := by positivity
    linarith
  · rw [mul_div_cancel₀ _ hkpos.ne']
    have : (0 : ℝ) ≤ 1 / ((k : ℝ) * Real.sqrt k) := by positivity
    linarith

/-- `k^{-3/2} ≤ 2/√(k-1) − 2/√k`, the telescoping step behind `∑_{k > J} k^{-3/2} ≤ 2/√J`. -/
theorem inv_pow_three_halves_le {k : ℕ} (hk : 2 ≤ k) :
    (1 : ℝ) / ((k : ℝ) * Real.sqrt k) ≤ 2 / Real.sqrt ((k - 1 : ℕ) : ℝ) - 2 / Real.sqrt k := by
  have hk1 : (1 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ k - 1 by omega)
  set a := Real.sqrt ((k - 1 : ℕ) : ℝ) with ha
  set b := Real.sqrt (k : ℝ) with hb
  have ha0 : 0 < a := Real.sqrt_pos.2 (by linarith)
  have hb0 : 0 < b := Real.sqrt_pos.2 (by positivity)
  have ha2 : a ^ 2 = ((k - 1 : ℕ) : ℝ) := Real.sq_sqrt (by linarith)
  have hb2 : b ^ 2 = (k : ℝ) := Real.sq_sqrt (by positivity)
  have hkk : ((k - 1 : ℕ) : ℝ) = k - 1 := by
    rw [Nat.cast_sub (by omega)]; simp
  have hab2 : b ^ 2 = a ^ 2 + 1 := by rw [ha2, hb2, hkk]; ring
  have hab : a ≤ b := by nlinarith
  have hkb : (k : ℝ) * b = b ^ 3 := by rw [← hb2]; ring
  rw [hkb, show 2 / a - 2 / b = 2 * (b - a) / (a * b) by field_simp]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hprod : (b - a) * (b + a) = 1 := by nlinarith
  have h1 : a * (a + b) ≤ 2 * b ^ 2 := by nlinarith
  have h2 : (b - a) * (a * (a + b)) ≤ (b - a) * (2 * b ^ 2) :=
    mul_le_mul_of_nonneg_left h1 (by linarith)
  have h3 : (b - a) * (a * (a + b)) = a := by linear_combination a * hprod
  nlinarith [h2, h3, hb0]

/-- `∑_{J < k ≤ J + i} k^{-3/2} ≤ 2/√J − 2/√(J+i)`. -/
theorem sum_inv_pow_three_halves_le {J : ℕ} (hJ : 1 ≤ J) (i : ℕ) :
    ∑ k ∈ Ioc J (J + i), (1 : ℝ) / ((k : ℝ) * Real.sqrt k) ≤
      2 / Real.sqrt J - 2 / Real.sqrt ((J + i : ℕ) : ℝ) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [show J + (i + 1) = J + i + 1 by ring, Finset.sum_Ioc_succ_top (by omega)]
    have := inv_pow_three_halves_le (k := J + i + 1) (by omega)
    simp only [Nat.add_sub_cancel] at this
    linarith

/-- The prime powers in `(0, y]` are the primes and at most `√y · log₂ y` higher powers
(`(P6)(i)`). -/
theorem card_primePow_le (y : ℕ) :
    ((Ioc 0 y).filter IsPrimePow).card ≤ (primesIoc 0 y).card + Nat.sqrt y * Nat.log 2 y := by
  have hsub : (Ioc 0 y).filter IsPrimePow ⊆ primesIoc 0 y ∪
      ((Icc 1 (Nat.sqrt y)) ×ˢ (Icc 1 (Nat.log 2 y))).image (fun x => x.1 ^ (x.2 + 1)) := by
    intro k hk
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hk
    obtain ⟨p, a, hp, ha, rfl⟩ := (isPrimePow_nat_iff _).1 hk.2
    rcases Nat.lt_or_ge a 2 with h | h
    · have : a = 1 := by omega
      subst this
      apply Finset.mem_union_left
      simp only [primesIoc, Finset.mem_filter, Finset.mem_Ioc, pow_one] at hk ⊢
      exact ⟨hk.1, hp⟩
    · apply Finset.mem_union_right
      refine Finset.mem_image.2 ⟨(p, a - 1), ?_, by simp [Nat.sub_add_cancel ha]⟩
      simp only [Finset.mem_product, Finset.mem_Icc]
      have hp2 : p ^ 2 ≤ p ^ a := Nat.pow_le_pow_right hp.pos h
      refine ⟨⟨hp.one_lt.le, Nat.le_sqrt'.2 (hp2.trans hk.1.2)⟩, by omega, ?_⟩
      have h2a : 2 ^ a ≤ y := (Nat.pow_le_pow_left hp.two_le a).trans hk.1.2
      have := Nat.le_log_of_pow_le (by norm_num) h2a
      omega
  refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
  gcongr
  refine Finset.card_image_le.trans ?_
  simp

/-- The total subtracted in Lemma 2.4: `budget y J y ≤ 2/√J + #{prime powers ≤ y} / y`. -/
theorem budget_le {y J : ℕ} (hJ : 1 ≤ J) (hJy : J ≤ y) :
    budget y J y ≤ 2 / Real.sqrt J + (((Ioc 0 y).filter IsPrimePow).card : ℝ) / y := by
  have hy : 1 ≤ y := hJ.trans hJy
  unfold budget
  calc ∑ k ∈ (Ioc J y).filter IsPrimePow, (1 : ℝ) / ((k : ℝ) * tmul y k)
      ≤ ∑ k ∈ (Ioc J y).filter IsPrimePow, ((1 : ℝ) / ((k : ℝ) * Real.sqrt k) + 1 / y) :=
        Finset.sum_le_sum fun k hk => level_cost_le
          (by simp only [Finset.mem_filter, Finset.mem_Ioc] at hk; omega) hy
    _ = ∑ k ∈ (Ioc J y).filter IsPrimePow, (1 : ℝ) / ((k : ℝ) * Real.sqrt k) +
          ((Ioc J y).filter IsPrimePow).card * (1 / y) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ k ∈ Ioc J y, (1 : ℝ) / ((k : ℝ) * Real.sqrt k) +
          ((Ioc 0 y).filter IsPrimePow).card * (1 / y) := by
        refine add_le_add (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun _ _ _ => by positivity) (mul_le_mul_of_nonneg_right ?_ (by positivity))
        exact_mod_cast Finset.card_le_card
          (Finset.filter_subset_filter _ (Finset.Ioc_subset_Ioc_left (Nat.zero_le _)))
    _ ≤ 2 / Real.sqrt J + (((Ioc 0 y).filter IsPrimePow).card : ℝ) / y := by
        obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hJy
        have h1 := sum_inv_pow_three_halves_le hJ i
        have h2 : 0 ≤ 2 / Real.sqrt ((J + i : ℕ) : ℝ) := by positivity
        rw [mul_one_div]
        linarith

/-! ## Eventual bounds -/

/-- `log x ≤ ε x^r` for large `x` (Mathlib: `log = o(x^r)`). -/
theorem eventually_log_le_rpow {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, Real.log x ≤ ε * x ^ r := by
  filter_upwards [(isLittleO_log_rpow_atTop hr).bound hε, eventually_gt_atTop 0] with x hx hx0
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hx0 r)] at hx
  exact (le_abs_self _).trans hx

/-- `log y → ∞` along the naturals. -/
theorem tendsto_log_nat : Tendsto (fun y : ℕ => Real.log y) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

/-- `(log₂ y) · log 2 ≤ log y`. -/
theorem natLog_two_mul_le (y : ℕ) (hy : 1 ≤ y) : (Nat.log 2 y : ℝ) * Real.log 2 ≤ Real.log y := by
  have h := Nat.pow_log_le_self 2 (show y ≠ 0 by omega)
  have h' : ((2 ^ Nat.log 2 y : ℕ) : ℝ) ≤ y := by exact_mod_cast h
  have := Real.log_le_log (by positivity) h'
  rwa [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat] at this

/-- `#{prime powers ≤ y} / y ≤ 1/8` for large `y` (Lemma 2.4, condition (B)). -/
theorem eventually_card_primePow_div (hpi : PiUpperProp) :
    ∀ᶠ y : ℕ in atTop, (((Ioc 0 y).filter IsPrimePow).card : ℝ) / y ≤ 1 / 8 := by
  obtain ⟨C, hC0, hC⟩ := hpi
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  filter_upwards [tendsto_log_nat.eventually_ge_atTop (16 * C + 1),
    tendsto_natCast_atTop_atTop.eventually (eventually_log_le_rpow (r := 1 / 2)
      (ε := 1 / 64) (by norm_num) (by norm_num)),
    eventually_ge_atTop 2] with y hy1 hy2 hy3
  have hypos : (0 : ℝ) < y := by positivity
  have hlogpos : 0 < Real.log y := by linarith
  have hsqrt : Real.sqrt y = (y : ℝ) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow _
  have hsq0 : 0 < Real.sqrt y := Real.sqrt_pos.2 hypos
  have hsqy : Real.sqrt y * Real.sqrt y = y := Real.mul_self_sqrt hypos.le
  have hcard := card_primePow_le y
  have hpr := hC y hy3
  have hnl := natLog_two_mul_le y (by omega)
  have hns : (Nat.sqrt y : ℝ) ≤ Real.sqrt y := Real.nat_sqrt_le_real_sqrt
  have hcard' : (((Ioc 0 y).filter IsPrimePow).card : ℝ) ≤
      C * y / Real.log y + Real.sqrt y * (2 * Real.log y) := by
    have h1 : (((Ioc 0 y).filter IsPrimePow).card : ℝ) ≤
        (primesIoc 0 y).card + (Nat.sqrt y : ℝ) * Nat.log 2 y := by exact_mod_cast hcard
    have h2 : (Nat.log 2 y : ℝ) ≤ 2 * Real.log y := by nlinarith
    have h3 : (Nat.sqrt y : ℝ) * Nat.log 2 y ≤ Real.sqrt y * (2 * Real.log y) :=
      mul_le_mul hns h2 (Nat.cast_nonneg _) hsq0.le
    linarith
  rw [div_le_iff₀ hypos]
  have h4 : C * y / Real.log y ≤ y / 16 := by
    rw [div_le_iff₀ hlogpos]; nlinarith
  have h5 : Real.sqrt y * (2 * Real.log y) ≤ y / 32 := by
    rw [← hsqrt] at hy2
    nlinarith
  linarith

/-! ## Lemma 2.4 -/

/-- **Lemma 2.4 (adaptive grid).** For a cover function `Ψ` with (2.2) there is `y₁` such
that for `y ≥ y₁` every `ρ₀ = N / K_y ∈ [1/4, 1/2]` is `∑_{d ∈ D} 1/d` for a set `D` of
denominators dividing `K_y` and at most `3 y Ψ(y)`. -/
theorem grid_cover {Ψ : ℝ → ℝ} (hΨ : IsCoverFn Ψ) {J₁ : ℝ}
    (h22 : ∀ q : ℝ, J₁ < q → Ψ q * (Real.sqrt q + 2) < q) (hpi : PiUpperProp) :
    ∃ y₁ : ℕ, ∀ y : ℕ, y₁ ≤ y → ∀ N : ℕ, (Nat.lcmUpto y : ℝ) / 4 ≤ N →
      (N : ℝ) ≤ Nat.lcmUpto y / 2 →
      ∃ D : Finset ℕ, (∀ d ∈ D, d ∣ Nat.lcmUpto y ∧ (d : ℝ) ≤ 3 * y * Ψ y) ∧
        ∑ d ∈ D, (1 : ℝ) / d = N / Nat.lcmUpto y := by
  obtain ⟨M, hM⟩ := exists_nat_ge (max J₁ 256)
  have hev : ∀ᶠ y : ℕ in atTop, (M : ℝ) ≤ Real.log y / 8 ∧
      (((Ioc 0 y).filter IsPrimePow).card : ℝ) / y ≤ 1 / 8 ∧ 2 ≤ y := by
    filter_upwards [tendsto_log_nat.eventually_ge_atTop (8 * M),
      eventually_card_primePow_div hpi, eventually_ge_atTop 2] with y h1 h2 h3
    exact ⟨by linarith, h2, h3⟩
  obtain ⟨y₁, hy₁⟩ := Filter.eventually_atTop.1 hev
  refine ⟨y₁, fun y hy N hN1 hN2 => ?_⟩
  obtain ⟨hMy, hpp, hy2⟩ := hy₁ y hy
  set J := ⌊Real.log y / 8⌋₊ with hJ
  have hlogy : 0 ≤ Real.log y := Real.log_nonneg (by exact_mod_cast (show 1 ≤ y by omega))
  have hJM : M ≤ J := Nat.le_floor hMy
  have hJr : (J : ℝ) ≤ Real.log y / 8 := Nat.floor_le (by positivity)
  have hM256 : (256 : ℝ) ≤ M := (le_max_right _ _).trans hM
  have hJ256 : (256 : ℝ) ≤ J := hM256.trans (by exact_mod_cast hJM)
  have hJ1 : 1 ≤ J := by exact_mod_cast (show (1 : ℝ) ≤ J by linarith)
  have hJ₁ : J₁ ≤ J := ((le_max_left _ _).trans hM).trans (by exact_mod_cast hJM)
  have hJy : J ≤ y := by
    have : Real.log y ≤ y := (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
    exact_mod_cast (show (J : ℝ) ≤ y by linarith)
  have hKJ : (Nat.lcmUpto J : ℝ) ≤ y := by
    have hpsi := Chebyshev.psi_le_const_mul_self (x := (J : ℝ)) (Nat.cast_nonneg _)
    rw [Chebyshev.psi_eq_log_lcmUpto] at hpsi
    have hl4 : Real.log 4 ≤ 3 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
    have : Real.log (Nat.lcmUpto J) ≤ Real.log y := by nlinarith
    have hK0 : (0 : ℝ) < Nat.lcmUpto J := by exact_mod_cast Nat.lcmUpto_pos J
    exact (Real.log_le_log_iff hK0 (by positivity)).1 this
  have hbud := budget_le hJ1 hJy
  have hsqJ : 16 ≤ Real.sqrt J := by
    rw [show (16 : ℝ) = Real.sqrt 256 by
      rw [show (256 : ℝ) = 16 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hJ256
  have h2J : 2 / Real.sqrt J ≤ 1 / 8 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  have hK0 : (0 : ℝ) < Nat.lcmUpto y := by exact_mod_cast Nat.lcmUpto_pos y
  have hb : budget y J y ≤ ((N : ℤ) : ℝ) / Nat.lcmUpto y := by
    rw [Int.cast_natCast, le_div_iff₀ hK0]
    nlinarith
  have hlt : ((N : ℤ) : ℝ) / Nat.lcmUpto y < 1 := by
    rw [Int.cast_natCast, div_lt_one hK0]; linarith
  obtain ⟨D, hD, hDs⟩ := grid_descent hΨ h22 hJ₁ hKJ y hJy le_rfl N hb hlt
  exact ⟨D, hD, by rw [hDs, Int.cast_natCast]⟩

/-! ## Lemma 2.5 -/

/-- `y_t = ⌈4 log t⌉`, the top height of the grid used at the prime `t` (Lemma 2.5). -/
noncomputable def ylog (t : ℝ) : ℕ := ⌈4 * Real.log t⌉₊

/-- A prime `p > y` does not divide `K_y`. -/
theorem not_dvd_lcmUpto_of_lt {p y : ℕ} (hp : p.Prime) (h : y < p) : ¬ p ∣ Nat.lcmUpto y := by
  rw [hp.dvd_iff_one_le_factorization (Nat.lcmUpto_ne_zero _), Nat.factorization_lcmUpto _ hp,
    Nat.log_of_lt h]
  omega

/-- Reducing a real identity `∑_{d ∈ D} 1/d = N / K` modulo `p ∤ K` (Lemma 2.5: "reducing
modulo `p` gives `w(𝒟) ≡ h`"). -/
theorem zmod_sum_of_real_sum {p K N : ℕ} (hp : p.Prime) (hK : ¬ p ∣ K) {h : ZMod p}
    {D : Finset ℕ} (hD : ∀ d ∈ D, d ∣ K) (hsum : ∑ d ∈ D, (1 : ℝ) / d = N / K)
    (hN : (N : ZMod p) = h * K) : ∑ d ∈ D, ((d : ℕ) : ZMod p)⁻¹ = h := by
  have : Fact p.Prime := ⟨hp⟩
  have hK0 : K ≠ 0 := by rintro rfl; exact hK (dvd_zero p)
  have hKr : (K : ℝ) ≠ 0 := by exact_mod_cast hK0
  have hnat : ∑ d ∈ D, K / d = N := by
    have : ∑ d ∈ D, ((K / d : ℕ) : ℝ) = N := by
      rw [Finset.sum_congr rfl fun d hd => Nat.cast_div (hD d hd)
        (by have := Nat.pos_of_dvd_of_pos (hD d hd) (Nat.pos_of_ne_zero hK0)
            exact_mod_cast (show d ≠ 0 by rintro rfl; exact hK0 (Nat.eq_zero_of_zero_dvd (hD 0 hd))))]
      rw [show ∑ d ∈ D, (K : ℝ) / d = K * ∑ d ∈ D, (1 : ℝ) / d by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun d _ => by ring, hsum]
      field_simp
    exact_mod_cast this
  have hKz : (K : ZMod p) ≠ 0 := by rw [Ne, ZMod.natCast_eq_zero_iff]; exact hK
  have key : ∀ d ∈ D, ((K / d : ℕ) : ZMod p) = (K : ZMod p) * ((d : ℕ) : ZMod p)⁻¹ := by
    intro d hd
    have hd0 : ((d : ℕ) : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]; exact fun h => hK (h.trans (hD d hd))
    have h1 : ((K / d : ℕ) : ZMod p) * d = K := by
      rw [← Nat.cast_mul, Nat.div_mul_cancel (hD d hd)]
    rw [← h1]; field_simp
  have h2 := congrArg (fun x : ℕ => (x : ZMod p)) hnat
  simp only [Nat.cast_sum] at h2
  rw [Finset.sum_congr rfl key, ← Finset.mul_sum, hN, mul_comm h] at h2
  exact mul_left_cancel₀ hKz h2

/-- The eventual conditions on the prime `p` in Lemma 2.5: `y_p ≥ y₁`, `y_p < p` and
`K_{y_p} > 4p`. -/
theorem eventually_round_conditions (y₁ : ℕ) :
    ∀ᶠ p : ℕ in atTop, y₁ ≤ ylog p ∧ ylog p < p ∧ 4 * p < Nat.lcmUpto (ylog p) := by
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  filter_upwards [tendsto_log_nat.eventually_ge_atTop (y₁ / 4 : ℝ),
    tendsto_natCast_atTop_atTop.eventually ((Real.isLittleO_log_id_atTop.bound
      (show (0 : ℝ) < 1 / 64 by norm_num))),
    eventually_ge_atTop 64] with p h1 h2 h3
  have hp : (64 : ℝ) ≤ p := by exact_mod_cast h3
  have hp0 : (0 : ℝ) < p := by linarith
  have hlog0 : 0 ≤ Real.log p := Real.log_nonneg (by linarith)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hlog0, id, abs_of_pos hp0] at h2
  set y := ylog p with hy
  have hyle : (y : ℝ) < 4 * Real.log p + 1 := Nat.ceil_lt_add_one (by positivity)
  have hyge : 4 * Real.log p ≤ y := Nat.le_ceil _
  refine ⟨?_, ?_, ?_⟩
  · exact_mod_cast (show (y₁ : ℝ) ≤ y by linarith)
  · exact_mod_cast (show (y : ℝ) < p by linarith)
  · have h2y : (p : ℝ) ^ 2 ≤ 2 ^ y := by
      have e1 : (2 : ℝ) ^ y = Real.exp (y * Real.log 2) := by
        rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
      have e2 : (p : ℝ) ^ 2 = Real.exp (2 * Real.log p) := by
        rw [show (2 : ℝ) * Real.log p = ((2 : ℕ) : ℝ) * Real.log p by norm_num,
          Real.exp_nat_mul, Real.exp_log hp0]
      rw [e1, e2, Real.exp_le_exp]
      nlinarith
    have hlcm := Chebyshev.two_pow_le_mul_lcmUpto y
    have hlcm' : (2 : ℝ) ^ y ≤ (y + 1) * Nat.lcmUpto y := by exact_mod_cast hlcm
    have hy1 : (0 : ℝ) < y + 1 := by positivity
    have : (4 : ℝ) * p * (y + 1) < (y + 1) * Nat.lcmUpto y := by nlinarith
    have : (4 : ℝ) * p < Nat.lcmUpto y := by nlinarith
    exact_mod_cast this

/-- **Lemma 2.5 (one round).** Let `Ψ` be a cover function with (2.2). There is `p₁ ≥ 1`
such that `Ψ⁺(t) = p₁ + 3 y_t Ψ(y_t)` is a cover function; moreover for every prime
`p ≥ p₁` and every residue `h` the set `B` can be taken with all elements `≤ 3 y_p Ψ(y_p)`,
prime to `p`, and real sum `≤ 1/2`. -/
theorem round_cover {Ψ : ℝ → ℝ} (hΨ : IsCoverFn Ψ) {J₁ : ℝ}
    (h22 : ∀ q : ℝ, J₁ < q → Ψ q * (Real.sqrt q + 2) < q) (hpi : PiUpperProp) :
    ∃ p₁ : ℕ, 1 ≤ p₁ ∧ IsCoverFn (fun t => (p₁ : ℝ) + 3 * ylog t * Ψ (ylog t)) ∧
      ∀ p : ℕ, p.Prime → p₁ ≤ p → ∀ h : ZMod p, ∃ B : Finset ℕ,
        (∀ b ∈ B, 1 ≤ b ∧ (b : ℝ) ≤ 3 * ylog p * Ψ (ylog p) ∧ ¬ p ∣ b) ∧
        ∑ b ∈ B, ((b : ℕ) : ZMod p)⁻¹ = h ∧ ∑ b ∈ B, (1 : ℝ) / b ≤ 1 / 2 := by
  obtain ⟨y₁, hy₁⟩ := grid_cover hΨ h22 hpi
  obtain ⟨hmono, hge1, -⟩ := hΨ
  obtain ⟨p₀, hp₀⟩ := Filter.eventually_atTop.1 (eventually_round_conditions y₁)
  set p₁ := max p₀ 1 with hp₁
  have strong : ∀ p : ℕ, p.Prime → p₁ ≤ p → ∀ h : ZMod p, ∃ B : Finset ℕ,
      (∀ b ∈ B, 1 ≤ b ∧ (b : ℝ) ≤ 3 * ylog p * Ψ (ylog p) ∧ ¬ p ∣ b) ∧
      ∑ b ∈ B, ((b : ℕ) : ZMod p)⁻¹ = h ∧ ∑ b ∈ B, (1 : ℝ) / b ≤ 1 / 2 := by
    intro p hp hpp h
    obtain ⟨c1, c2, c3⟩ := hp₀ p (le_of_max_le_left hpp)
    obtain ⟨N, hN1, hN2, hN3⟩ := grid_point hp c3 h
    obtain ⟨D, hD, hDs⟩ := hy₁ _ c1 N hN1 hN2
    have hpK := not_dvd_lcmUpto_of_lt hp c2
    refine ⟨D, fun d hd => ⟨?_, (hD d hd).2, fun h' => hpK (h'.trans (hD d hd).1)⟩,
      zmod_sum_of_real_sum hp hpK (fun d hd => (hD d hd).1) hDs hN3, ?_⟩
    · exact Nat.pos_of_dvd_of_pos (hD d hd).1 (Nat.lcmUpto_pos _)
    · rw [hDs]
      have hK0 : (0 : ℝ) < Nat.lcmUpto (ylog p) := by exact_mod_cast Nat.lcmUpto_pos _
      rw [div_le_iff₀ hK0]; linarith
  refine ⟨p₁, le_max_right _ _, ⟨?_, ?_, ?_⟩, strong⟩
  · intro x x' hx hxx'
    have hlx : Real.log x ≤ Real.log x' := Real.log_le_log (by linarith) hxx'
    have hy : ylog x ≤ ylog x' := Nat.ceil_mono (by linarith)
    have hy2 : (2 : ℝ) ≤ ylog x := by
      have hl2 : (1 / 2 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
      have : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx
      have h1 : 1 < ylog x := Nat.lt_ceil.2 (by push_cast; linarith)
      exact_mod_cast h1
    have hyr : (ylog x : ℝ) ≤ ylog x' := by exact_mod_cast hy
    have hΨ' := hmono _ _ hy2 hyr
    have := hge1 (ylog x)
    have : 3 * (ylog x : ℝ) * Ψ (ylog x) ≤ 3 * ylog x' * Ψ (ylog x') :=
      mul_le_mul (by linarith) hΨ' (by linarith) (by positivity)
    linarith
  · intro x
    have := hge1 (ylog x)
    have : (1 : ℝ) ≤ p₁ := by exact_mod_cast le_max_right p₀ 1
    have : 0 ≤ 3 * (ylog x : ℝ) * Ψ (ylog x) := by positivity
    linarith
  · intro s hs h
    by_cases hsp : p₁ ≤ s
    · obtain ⟨B, hB, hBs, hBr⟩ := strong s hs hsp h
      refine ⟨B, fun b hb => ⟨(hB b hb).1, ?_, (hB b hb).2.2⟩, hBs, by linarith⟩
      have : (0 : ℝ) ≤ p₁ := Nat.cast_nonneg _
      linarith [(hB b hb).2.1]
    · obtain ⟨B, hB, hBs, hBr⟩ := trivial_coverG hs h
      refine ⟨B, fun b hb => ⟨(hB b hb).1, ?_, Nat.not_dvd_of_pos_of_lt (hB b hb).1 (hB b hb).2⟩,
        hBs, hBr⟩
      have h1 : (b : ℝ) ≤ p₁ := by exact_mod_cast (show b ≤ p₁ by have := (hB b hb).2; omega)
      have := hge1 (ylog s)
      have : 0 ≤ 3 * (ylog s : ℝ) * Ψ (ylog s) := by positivity
      linarith


/-- **Lemma 2.5 (one round), as Lean states it.** Here `y_t = ⌈4 log t⌉` (`ylog`), where the
written lemma has `⌈2 log t⌉`. The conclusion keeps the size bound, the primality to `p`,
the residue and the two mass bounds of the written lemma; the divisibility `b ∣ K_{y_p}` is
used inside the proof (Lemma 2.3 gives `ρ₀ = N / K_y ∈ [1/4, 1/2]` and Lemma 2.4 writes
`ρ₀ = ∑_{d ∈ 𝒟} 1/d` exactly) but is not part of the conclusion. -/
theorem round_cover_ge {Ψ : ℝ → ℝ} (hΨ : IsCoverFn Ψ) {J₁ : ℝ}
    (h22 : ∀ q : ℝ, J₁ < q → Ψ q * (Real.sqrt q + 2) < q) (hpi : PiUpperProp) :
    ∃ p₁ : ℕ, 1 ≤ p₁ ∧ IsCoverFn (fun t => (p₁ : ℝ) + 3 * ylog t * Ψ (ylog t)) ∧
      ∀ p : ℕ, p.Prime → p₁ ≤ p → ∀ h : ZMod p, ∃ B : Finset ℕ,
        (∀ b ∈ B, 1 ≤ b ∧ (b : ℝ) ≤ 3 * ylog p * Ψ (ylog p) ∧ ¬ p ∣ b) ∧
        ∑ b ∈ B, ((b : ℕ) : ZMod p)⁻¹ = h ∧ 1 / 4 ≤ ∑ b ∈ B, (1 : ℝ) / b ∧
        ∑ b ∈ B, (1 : ℝ) / b ≤ 1 / 2 := by
  obtain ⟨y₁, hy₁⟩ := grid_cover hΨ h22 hpi
  obtain ⟨hmono, hge1, -⟩ := hΨ
  obtain ⟨p₀, hp₀⟩ := Filter.eventually_atTop.1 (eventually_round_conditions y₁)
  set p₁ := max p₀ 1 with hp₁
  have strong : ∀ p : ℕ, p.Prime → p₁ ≤ p → ∀ h : ZMod p, ∃ B : Finset ℕ,
      (∀ b ∈ B, 1 ≤ b ∧ (b : ℝ) ≤ 3 * ylog p * Ψ (ylog p) ∧ ¬ p ∣ b) ∧
      ∑ b ∈ B, ((b : ℕ) : ZMod p)⁻¹ = h ∧ 1 / 4 ≤ ∑ b ∈ B, (1 : ℝ) / b ∧
        ∑ b ∈ B, (1 : ℝ) / b ≤ 1 / 2 := by
    intro p hp hpp h
    obtain ⟨c1, c2, c3⟩ := hp₀ p (le_of_max_le_left hpp)
    obtain ⟨N, hN1, hN2, hN3⟩ := grid_point hp c3 h
    obtain ⟨D, hD, hDs⟩ := hy₁ _ c1 N hN1 hN2
    have hpK := not_dvd_lcmUpto_of_lt hp c2
    refine ⟨D, fun d hd => ⟨?_, (hD d hd).2, fun h' => hpK (h'.trans (hD d hd).1)⟩,
      zmod_sum_of_real_sum hp hpK (fun d hd => (hD d hd).1) hDs hN3, ?_, ?_⟩
    · exact Nat.pos_of_dvd_of_pos (hD d hd).1 (Nat.lcmUpto_pos _)
    · rw [hDs]
      have hK0 : (0 : ℝ) < Nat.lcmUpto (ylog p) := by exact_mod_cast Nat.lcmUpto_pos _
      rw [le_div_iff₀ hK0]; linarith
    · rw [hDs]
      have hK0 : (0 : ℝ) < Nat.lcmUpto (ylog p) := by exact_mod_cast Nat.lcmUpto_pos _
      rw [div_le_iff₀ hK0]; linarith
  refine ⟨p₁, le_max_right _ _, ⟨?_, ?_, ?_⟩, strong⟩
  · intro x x' hx hxx'
    have hlx : Real.log x ≤ Real.log x' := Real.log_le_log (by linarith) hxx'
    have hy : ylog x ≤ ylog x' := Nat.ceil_mono (by linarith)
    have hy2 : (2 : ℝ) ≤ ylog x := by
      have hl2 : (1 / 2 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
      have : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx
      have h1 : 1 < ylog x := Nat.lt_ceil.2 (by push_cast; linarith)
      exact_mod_cast h1
    have hyr : (ylog x : ℝ) ≤ ylog x' := by exact_mod_cast hy
    have hΨ' := hmono _ _ hy2 hyr
    have := hge1 (ylog x)
    have : 3 * (ylog x : ℝ) * Ψ (ylog x) ≤ 3 * ylog x' * Ψ (ylog x') :=
      mul_le_mul (by linarith) hΨ' (by linarith) (by positivity)
    linarith
  · intro x
    have := hge1 (ylog x)
    have : (1 : ℝ) ≤ p₁ := by exact_mod_cast le_max_right p₀ 1
    have : 0 ≤ 3 * (ylog x : ℝ) * Ψ (ylog x) := by positivity
    linarith
  · intro s hs h
    by_cases hsp : p₁ ≤ s
    · obtain ⟨B, hB, hBs, -, hBr⟩ := strong s hs hsp h
      refine ⟨B, fun b hb => ⟨(hB b hb).1, ?_, (hB b hb).2.2⟩, hBs, by linarith⟩
      have : (0 : ℝ) ≤ p₁ := Nat.cast_nonneg _
      linarith [(hB b hb).2.1]
    · obtain ⟨B, hB, hBs, hBr⟩ := trivial_coverG hs h
      refine ⟨B, fun b hb => ⟨(hB b hb).1, ?_, Nat.not_dvd_of_pos_of_lt (hB b hb).1 (hB b hb).2⟩,
        hBs, hBr⟩
      have h1 : (b : ℝ) ≤ p₁ := by exact_mod_cast (show b ≤ p₁ by have := (hB b hb).2; omega)
      have := hge1 (ylog s)
      have : 0 ≤ 3 * (ylog s : ℝ) * Ψ (ylog s) := by positivity
      linarith

end HarmonicDigitSumsGaussianEdgeAndThreshold
