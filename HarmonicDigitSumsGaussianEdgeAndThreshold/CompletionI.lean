/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import HarmonicDigitSumsGaussianEdgeAndThreshold.CompletionH

/-!
# Completion, part I: Proposition 4.1

The deterministic completion (`completion_det`) is applied with the cover height
`F = ⌊C Fbase(n)⌋` of `CoverProp` and the margin `η = (16 C_π C + 3) u (log u)^{12} / √n`.
Its numerical hypotheses (`F² ≤ n`, `η ≤ 2/3`, the cost bound of (3c) and `w(G) ≥ H_n/2`
of (3a)) hold once `n` is so large that `log u ≥ 1`, `u^{13} ≪ l` and `l^5 ≪ n^{1/6}`.
-/

@[expose] public section

namespace HarmonicDigitSumsGaussianEdgeAndThreshold

open Finset Filter

/-- `√n = (n^{1/6})³`. -/
theorem sqrt_eq_cube (n : ℕ) : Real.sqrt n = ((n : ℝ) ^ ((1 : ℝ) / (6 : ℕ))) ^ 3 := by
  set a := (n : ℝ) ^ ((1 : ℝ) / (6 : ℕ)) with ha
  have h6 : (n : ℝ) = (a ^ 3) ^ 2 := by
    rw [← pow_mul]; exact (rpow_one_div_pow n 6 (by norm_num)).symm
  rw [h6, Real.sqrt_sq (by positivity)]

/-- The cover height `F = ⌊C Fbase(n)⌋` and its bounds, for large `n`. -/
theorem F_bounds {n : ℕ} {C : ℝ} (hC1 : 1 ≤ C) (hl : 1 ≤ l n) (hv : 1 ≤ Real.log (u n))
    (hU : 1 + Real.log C ≤ u n) (hU1 : 1 ≤ u n) (hWl : u n * Real.log (u n) ^ 12 ≤ l n) :
    1 ≤ ⌊C * Fbase n⌋₊ ∧ (⌊C * Fbase n⌋₊ : ℝ) ≤ C * l n * (u n * Real.log (u n) ^ 12) ∧
      (⌊C * Fbase n⌋₊ : ℝ) ≤ C * l n ^ 2 ∧ 1 + Real.log ⌊C * Fbase n⌋₊ ≤ 3 * u n := by
  set W := u n * Real.log (u n) ^ 12 with hW
  have hW1 : 1 ≤ W := by
    have : 1 ≤ Real.log (u n) ^ 12 := one_le_pow₀ hv
    nlinarith
  have hFb : C * Fbase n = C * l n * W := by unfold Fbase; rw [hW]; ring
  have hCLW : 1 ≤ C * l n * W := by
    have h1 : 1 ≤ l n * W := one_le_mul_of_one_le_of_one_le hl hW1
    have : 1 ≤ C * (l n * W) := one_le_mul_of_one_le_of_one_le hC1 h1
    linarith [mul_assoc C (l n) W]
  have hFW : (⌊C * Fbase n⌋₊ : ℝ) ≤ C * l n * W := by
    rw [hFb]; exact Nat.floor_le (by linarith)
  have hF1 : 1 ≤ ⌊C * Fbase n⌋₊ := Nat.le_floor (by rw [hFb]; exact_mod_cast hCLW)
  have hFl : (⌊C * Fbase n⌋₊ : ℝ) ≤ C * l n ^ 2 := by
    have : C * l n * W ≤ C * l n * l n := mul_le_mul_of_nonneg_left hWl (by positivity)
    nlinarith
  refine ⟨hF1, hFW, hFl, ?_⟩
  have hF0 : (0 : ℝ) < ⌊C * Fbase n⌋₊ := by exact_mod_cast hF1
  have h1 := Real.log_le_log hF0 hFl
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at h1
  have hlu : Real.log (l n) = u n := rfl
  rw [hlu] at h1
  push_cast at h1
  linarith

theorem pools_identity {s l F : ℝ} (hs : 0 < s) :
    s * (2 * l) * F * (2 * F / (s * s)) = 4 * l * F ^ 2 / s := by
  field_simp; ring

/-- Proposition 4.1 at one large `n`. -/
theorem completion_at {r n : ℕ} {C Cr Cs Cπ : ℝ} (hr : 1 ≤ r) (hC1 : 1 ≤ C) (hCr : 0 ≤ Cr)
    (hCs : 0 ≤ Cs) (hCπ : 0 ≤ Cπ)
    (hrec : ∀ y N : ℕ, 2 ≤ y → y ≤ N →
      ∑ p ∈ primesIoc y N, (1 : ℝ) / p ≤ (Real.log N - Real.log y + Cr) / Real.log y)
    (hsq : ∀ y N : ℕ, 2 ≤ y →
      ∑ p ∈ primesIoc y N, (1 : ℝ) / (p : ℝ) ^ 2 ≤ Cs / (y * Real.log y))
    (hpi : ∀ x : ℕ, 2 ≤ x → ((primesIoc 0 x).card : ℝ) ≤ Cπ * x / Real.log x)
    (hn : 16 ≤ n) (hl : 24 * Cr + 70 ≤ l n) (hv : 1 ≤ Real.log (u n))
    (hU : 1 + Real.log C ≤ u n) (hU1 : 1 ≤ u n)
    (h13 : (324 * (r : ℝ) ^ 2 * Cs ^ 2 * C + 1) * u n ^ 13 ≤ l n)
    (h5 : (8 * C ^ 2 + 13 * C + 3 * r * C + 2 * (16 * Cπ * C + 3) + 1) * l n ^ 5 ≤
      (n : ℝ) ^ ((1 : ℝ) / (6 : ℕ)))
    (hcovN : ∀ p : ℕ, p.Prime → p ≤ n → ∀ h : ZMod p,
      ∃ B : Finset ℕ, (∀ b ∈ B, 1 ≤ b ∧ b < p ∧ (b : ℝ) ≤ C * Fbase n) ∧
        ∑ b ∈ B, ((b : ℕ) : ZMod p)⁻¹ = h ∧ ∑ b ∈ B, (1 : ℝ) / b ≤ 1)
    (b : ℤ) (hb : AdmNum r n b)
    (h1 : Dnum r n b + (16 * Cπ * C + 3) * u n * Real.log (u n) ^ 12 / Real.sqrt n ≤
      (b : ℝ) / (Nat.lcmUpto n : ℝ))
    (h2 : (b : ℝ) / (Nat.lcmUpto n : ℝ) ≤ (r : ℝ) * (harmonic n : ℝ) / 2) :
    (b : ℝ) / (Nat.lcmUpto n : ℝ) ∈ V r n := by
  set U := u n with hU_def
  set v := Real.log U with hv_def
  set W := U * v ^ 12 with hW_def
  set L := l n with hL_def
  set a := (n : ℝ) ^ ((1 : ℝ) / (6 : ℕ)) with ha_def
  set Cst := 16 * Cπ * C + 3 with hCst
  set F := ⌊C * Fbase n⌋₊ with hF_def
  have hL1 : 1 ≤ L := by linarith
  have hv0 : 0 ≤ v := by linarith
  have hvU : v ≤ U := by
    have := Real.log_le_sub_one_of_pos (show 0 < U by linarith); linarith
  have hUW : U ≤ W := by
    have : 1 ≤ v ^ 12 := one_le_pow₀ hv
    calc U = U * 1 := (mul_one U).symm
      _ ≤ U * v ^ 12 := mul_le_mul_of_nonneg_left this (by linarith)
  have hW13 : W ≤ U ^ 13 := by
    have : v ^ 12 ≤ U ^ 12 := pow_le_pow_left₀ hv0 hvU 12
    calc W = U * v ^ 12 := rfl
      _ ≤ U * U ^ 12 := mul_le_mul_of_nonneg_left this (by linarith)
      _ = U ^ 13 := by ring
  have hU13 : 0 ≤ U ^ 13 := by positivity
  have hK3 : 0 ≤ 324 * (r : ℝ) ^ 2 * Cs ^ 2 * C := by positivity
  have hK3U : 0 ≤ 324 * (r : ℝ) ^ 2 * Cs ^ 2 * C * U ^ 13 := mul_nonneg hK3 hU13
  have hK3e : (324 * (r : ℝ) ^ 2 * Cs ^ 2 * C + 1) * U ^ 13 =
      324 * (r : ℝ) ^ 2 * Cs ^ 2 * C * U ^ 13 + U ^ 13 := by ring
  have hWl : W ≤ L := by linarith
  obtain ⟨hF1, hFW, hFl, hlogF⟩ := F_bounds hC1 hL1 hv hU hU1 hWl
  have hL5 : L ^ 2 ≤ L ^ 5 := pow_le_pow_right₀ hL1 (by norm_num)
  have hL45 : L ^ 4 ≤ L ^ 5 := pow_le_pow_right₀ hL1 (by norm_num)
  have hL15 : 1 ≤ L ^ 5 := one_le_pow₀ hL1
  have hC0 : 0 < C := by linarith
  have hCst : 0 ≤ Cst := by positivity
  have ha1 : 1 ≤ a := by
    have : 1 ≤ (8 * C ^ 2 + 13 * C + 3 * r * C + 2 * Cst + 1) := by
      have : 0 ≤ 8 * C ^ 2 + 13 * C + 3 * r * C + 2 * Cst := by positivity
      linarith
    exact le_trans (one_le_mul_of_one_le_of_one_le this hL15) h5
  have ha3 : a ≤ a ^ 3 := by
    calc a = a ^ 1 := (pow_one a).symm
      _ ≤ a ^ 3 := pow_le_pow_right₀ ha1 (by norm_num)
  have ha6 : a ^ 6 = n := rpow_one_div_pow n 6 (by norm_num)
  have ha36 : a ^ 3 ≤ a ^ 6 := pow_le_pow_right₀ ha1 (by norm_num)
  have hsqrt : Real.sqrt n = a ^ 3 := sqrt_eq_cube n
  have hpos : 0 ≤ 8 * C ^ 2 * L ^ 5 ∧ 0 ≤ 13 * C * L ^ 5 ∧ 0 ≤ 3 * r * C * L ^ 5 ∧
      0 ≤ 2 * Cst * L ^ 5 ∧ 0 ≤ L ^ 5 := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> positivity
  have h5' : 8 * C ^ 2 * L ^ 5 + 13 * C * L ^ 5 + 3 * r * C * L ^ 5 + 2 * Cst * L ^ 5 + L ^ 5
      ≤ a := by
    have e : (8 * C ^ 2 + 13 * C + 3 * r * C + 2 * Cst + 1) * L ^ 5 =
        8 * C ^ 2 * L ^ 5 + 13 * C * L ^ 5 + 3 * r * C * L ^ 5 + 2 * Cst * L ^ 5 + L ^ 5 := by
      ring
    linarith
  -- the cost of the levels (3c)
  have hA : (13 * C + 3 * r * C) * Real.log n ^ 2 ≤ a := by
    have e1 : 13 * C * L ^ 2 ≤ 13 * C * L ^ 5 := mul_le_mul_of_nonneg_left hL5 (by positivity)
    have e2 : 3 * r * C * L ^ 2 ≤ 3 * r * C * L ^ 5 :=
      mul_le_mul_of_nonneg_left hL5 (by positivity)
    have e : (13 * C + 3 * r * C) * Real.log n ^ 2 = 13 * C * L ^ 2 + 3 * r * C * L ^ 2 := by
      rw [hL_def]; unfold l; ring
    linarith
  have h3 : 324 * (r : ℝ) ^ 2 * Cs ^ 2 * C * W ≤ Real.log n := by
    have : 324 * (r : ℝ) ^ 2 * Cs ^ 2 * C * W ≤ 324 * (r : ℝ) ^ 2 * Cs ^ 2 * C * U ^ 13 :=
      mul_le_mul_of_nonneg_left hW13 hK3
    show _ ≤ L
    linarith
  have hcost := cost_le (r := r) (n := n) (F := F) hC0 hCπ hCs hpi hsq hn hF1 (by
      show 4 ≤ L; linarith) (by linarith) hUW hWl hFW hlogF h3 hA ha1
  -- `η ≤ 2/3`
  have hη : Cst * U * v ^ 12 / Real.sqrt n ≤ 2 / 3 := by
    rw [hsqrt, div_le_iff₀ (by positivity)]
    have e : Cst * U * v ^ 12 = Cst * W := by rw [hW_def]; ring
    have : Cst * W ≤ Cst * L := mul_le_mul_of_nonneg_left hWl hCst
    have hLL : L ≤ L ^ 5 := by
      calc L = L ^ 1 := (pow_one L).symm
        _ ≤ L ^ 5 := pow_le_pow_right₀ hL1 (by norm_num)
    have : 2 * Cst * L ≤ 2 * Cst * L ^ 5 :=
      mul_le_mul_of_nonneg_left hLL (show 0 ≤ 2 * Cst by positivity)
    linarith
  -- `F² ≤ n`
  have hF2 : F ^ 2 ≤ n := by
    have hF0 : (0 : ℝ) ≤ F := Nat.cast_nonneg F
    have : (F : ℝ) ^ 2 ≤ (C * L ^ 2) ^ 2 := pow_le_pow_left₀ hF0 hFl 2
    have e : (C * L ^ 2) ^ 2 = C ^ 2 * L ^ 4 := by ring
    have : C ^ 2 * L ^ 4 ≤ 8 * C ^ 2 * L ^ 5 := by
      have h1 : C ^ 2 * L ^ 4 ≤ C ^ 2 * L ^ 5 := mul_le_mul_of_nonneg_left hL45 (sq_nonneg C)
      have h2 : 0 ≤ C ^ 2 * L ^ 5 := by positivity
      linarith
    have : (F : ℝ) ^ 2 ≤ n := by linarith
    exact_mod_cast this
  -- `w(G) ≥ H_n / 2` (3a)
  have hpools : Real.sqrt n * (2 * Real.log n) * F * (2 * F / n) ≤ 1 / 2 := by
    have hs0 : 0 < Real.sqrt n := by rw [hsqrt]; positivity
    have hnn : (n : ℝ) = Real.sqrt n * Real.sqrt n := (Real.mul_self_sqrt (Nat.cast_nonneg n)).symm
    have e := pools_identity (l := Real.log n) (F := (F : ℝ)) hs0
    rw [← hnn] at e
    rw [e, div_le_iff₀ hs0, hsqrt, show Real.log n = L from rfl]
    have hF0 : (0 : ℝ) ≤ F := Nat.cast_nonneg F
    have : (F : ℝ) ^ 2 ≤ (C * L ^ 2) ^ 2 := pow_le_pow_left₀ hF0 hFl 2
    have : 4 * L * (F : ℝ) ^ 2 ≤ 4 * L * (C * L ^ 2) ^ 2 :=
      mul_le_mul_of_nonneg_left this (by positivity)
    have e2 : 4 * L * (C * L ^ 2) ^ 2 = 4 * C ^ 2 * L ^ 5 := by ring
    linarith
  have hG := w_Gset_half hCr hrec hn hF1 hl hpools
  -- Fact: every small prime has a cover of height `F`
  have hcov : ∀ p ∈ smallOdd n, CoverAtB F p := by
    intro p hp h
    obtain ⟨hpp, -, hp2⟩ := mem_smallOdd.1 hp
    have hpn : p ≤ n := le_trans (Nat.le_self_pow (by norm_num) p) hp2
    obtain ⟨B, hB, hs, hs1⟩ := hcovN p hpp hpn h
    exact ⟨B, fun b hb => ⟨(hB b hb).1, (hB b hb).2.1, Nat.le_floor (hB b hb).2.2⟩, hs, hs1⟩
  refine completion_det hr (by omega) hF1 hF2 hcov (η := Cst * U * v ^ 12 / Real.sqrt n)
    ?_ hη hG b hb h1 h2
  refine hcost.trans_eq ?_
  rw [hW_def]; ring

/-- `l → ∞`. -/
theorem tendsto_lC : Tendsto (fun n : ℕ => l n) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

/-- `u → ∞`. -/
theorem tendsto_uC : Tendsto (fun n : ℕ => u n) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_lC

/-- `log u → ∞`. -/
theorem tendsto_logu : Tendsto (fun n : ℕ => Real.log (u n)) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_uC

/-- Eventually `K u^{13} ≤ l`, since `(log x)^{13} = o(x)`. -/
theorem eventually_u13 {K : ℝ} (hK : 0 < K) : ∀ᶠ n : ℕ in atTop, K * u n ^ 13 ≤ l n := by
  have h := (Real.isLittleO_pow_log_id_atTop (n := 13)).def (c := 1 / K) (by positivity)
  filter_upwards [tendsto_lC.eventually h, tendsto_lC.eventually_ge_atTop 0] with n h h0
  rw [Real.norm_eq_abs, Real.norm_eq_abs, id, abs_of_nonneg h0] at h
  have hu : Real.log (l n) = u n := rfl
  rw [hu] at h
  have := le_abs_self (u n ^ 13)
  calc K * u n ^ 13 ≤ K * (1 / K * l n) := mul_le_mul_of_nonneg_left (by linarith) hK.le
    _ = l n := by field_simp

/-- Eventually `K l^5 ≤ n^{1/6}`, since `(log x)^5 = o(x^{1/6})`. -/
theorem eventually_l5 {K : ℝ} (hK : 0 < K) :
    ∀ᶠ n : ℕ in atTop, K * l n ^ 5 ≤ (n : ℝ) ^ ((1 : ℝ) / (6 : ℕ)) := by
  have h := (isLittleO_log_rpow_rpow_atTop ((5 : ℕ) : ℝ) (s := (1 : ℝ) / (6 : ℕ))
    (by norm_num)).def (c := 1 / K) (by positivity)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h] with n h
  rw [Real.rpow_natCast, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)] at h
  have := le_abs_self (Real.log (n : ℝ) ^ 5)
  calc K * l n ^ 5 ≤ K * (1 / K * (n : ℝ) ^ ((1 : ℝ) / (6 : ℕ))) :=
        mul_le_mul_of_nonneg_left (by unfold l; linarith) hK.le
    _ = (n : ℝ) ^ ((1 : ℝ) / (6 : ℕ)) := by field_simp

/-- **Proposition 4.1** (completion): for some `C > 0` and all large `n`, every admissible
`b / L` with `D(b) + C u (log u)^12 / √n ≤ b / L ≤ r H_n / 2` is attained. -/
theorem completion_prop (hcov : CoverProp) (hrec : RecipProp) (hsq : SqRecipProp)
    (hpi : PiUpperProp) (r : ℕ) (hr : 1 ≤ r) : CompletionProp r := by
  obtain ⟨C, hC1, hcovE⟩ := hcov
  obtain ⟨Cr, hCr, hrec⟩ := hrec
  obtain ⟨Cs, hCs, hsq⟩ := hsq
  obtain ⟨Cπ, hCπ, hpi⟩ := hpi
  have hC0 : 0 < C := by linarith
  refine ⟨16 * Cπ * C + 3, by positivity, ?_⟩
  filter_upwards [hcovE, eventually_ge_atTop 16, tendsto_lC.eventually_ge_atTop (24 * Cr + 70),
    tendsto_logu.eventually_ge_atTop 1, tendsto_uC.eventually_ge_atTop (1 + Real.log C),
    tendsto_uC.eventually_ge_atTop 1,
    eventually_u13 (K := 324 * (r : ℝ) ^ 2 * Cs ^ 2 * C + 1) (by positivity),
    eventually_l5 (K := 8 * C ^ 2 + 13 * C + 3 * r * C + 2 * (16 * Cπ * C + 3) + 1)
      (by positivity)] with n hcovN hn hl hv hU hU1 h13 h5
  intro b hb h1 h2
  exact completion_at hr hC1 hCr hCs hCπ hrec hsq hpi hn hl hv hU hU1 h13 h5 hcovN b hb h1 h2

end HarmonicDigitSumsGaussianEdgeAndThreshold
