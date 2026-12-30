/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import HarmonicDigitSumsGaussianEdgeAndThreshold.BoundsW
public import HarmonicDigitSumsGaussianEdgeAndThreshold.ClassesC
public import HarmonicDigitSumsGaussianEdgeAndThreshold.CLT

/-!
# Assertion (b): the Gaussian edge

Fix `r ≥ 1` and a window `I_n` of length `h_n` centred at `μ + zσ`, with `h_n / σ → 0` and
`h_n L_n / rad(L_n) → ∞`. Write `lo, hi = μ + zσ ∓ h_n / 2`, `δ = rad(L_n) / L_n` and
`η = C u (log u)^12 / √n` (the slack of Proposition 4.1).

* (Step 7b) An admissible point `x = b / L_n` of `I_n` in `V_r(n)` has `X(t_b) = D(x) ≤ x ≤ hi`
  (`Dnum_le_of_mem_V`). Conversely, an admissible point of `I_n` with `X(t_b) + η ≤ lo` lies in
  `V_r(n)` by Proposition 4.1, because `hi ≤ r H_n / 2` for large `n`.
* (Step 7b) By (4.5) (`count_window`) each class contributes `h_n / δ ± 1` points, so the
  proportion lies between `P(X ≤ lo − η) (ρ − 1)/(ρ + 1)` and `P(X ≤ hi) (ρ + 1)/(ρ − 1)`,
  with `ρ = h_n / δ → ∞`.
* (Step 7a) The central limit theorem for the centred independent summands
  `d_p(U_p)/p − E[d_p(U_p)/p]`
  (`clt_box`, with the largest summand `o(σ)` by Step 4 and the lower bound for `σ`) gives
  `P(X ≤ μ + τ_n σ) → Φ(z)` for `τ_n → z`; here `τ_n = z + h/(2σ)` and
  `τ_n = z − h/(2σ) − η/σ`, both tending to `z`.

Window lengths exist: `h_n = σ / log n` has `h_n / σ = 1 / log n → 0` and
`h_n / δ ≥ σ n / (4 log n) → ∞` by the lower bound for `σ` and `δ ≤ 4 / n`.
-/

@[expose] public section

namespace HarmonicDigitSumsGaussianEdgeAndThreshold

open Finset Filter Topology
open scoped Classical

namespace Gauss

/-! ## Limits through squares -/

/-- A nonnegative sequence whose square is eventually below a null sequence is null
(used for `M / σ`, `η / σ` and `σ`). -/
theorem tendsto_zero_of_sq_le {f g : ℕ → ℝ} (hf : ∀ᶠ n in atTop, 0 ≤ f n)
    (hfg : ∀ᶠ n in atTop, f n ^ 2 ≤ g n) (hg : Tendsto g atTop (𝓝 0)) :
    Tendsto f atTop (𝓝 0) := by
  have hs : Tendsto (fun n => Real.sqrt (g n)) atTop (𝓝 0) := by
    have := (Real.continuous_sqrt.tendsto 0).comp hg
    rw [Real.sqrt_zero] at this
    exact this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hs hf ?_
  filter_upwards [hfg] with n h1
  exact (le_abs_self _).trans (Real.abs_le_sqrt h1)

/-- A nonnegative sequence whose square eventually dominates a sequence tending to `∞`
tends to `∞` (used for `h_n / δ`). -/
theorem tendsto_atTop_of_sq_ge {f g : ℕ → ℝ} (hf : ∀ᶠ n in atTop, 0 ≤ f n)
    (hfg : ∀ᶠ n in atTop, g n ≤ f n ^ 2) (hg : Tendsto g atTop atTop) :
    Tendsto f atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ (Real.tendsto_sqrt_atTop.comp hg)
  filter_upwards [hf, hfg] with n h0 h1
  show Real.sqrt (g n) ≤ f n
  calc Real.sqrt (g n) ≤ Real.sqrt (f n ^ 2) := Real.sqrt_le_sqrt h1
    _ = f n := Real.sqrt_sq h0

/-- `(a / s)² ≤ a² / lo` when `0 < lo ≤ s²`: the lower bound for `σ²` turns into an upper
bound for ratios `a / σ`. -/
theorem sq_div_le_of_le {a s lo : ℝ} (hlo : 0 < lo) (hs : lo ≤ s ^ 2) :
    (a / s) ^ 2 ≤ a ^ 2 / lo := by
  rw [div_pow]; exact div_le_div_of_nonneg_left (sq_nonneg a) hlo hs

/-- `a / n ≤ a / √n` for `a ≥ 0` and `n ≥ 1`. -/
theorem div_n_le_div_sqrt {a : ℝ} (ha : 0 ≤ a) {n : ℕ} (hn : 1 ≤ n) :
    a / n ≤ a / Real.sqrt n := by
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  refine div_le_div_of_nonneg_left ha (Real.sqrt_pos.2 (by linarith)) ?_
  calc Real.sqrt n ≤ Real.sqrt ((n : ℝ) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
    _ = n := Real.sqrt_sq (by linarith)

/-- `n / (log n)² → ∞`. -/
theorem tendsto_n_div_l_sq : Tendsto (fun n : ℕ => (n : ℝ) / l n ^ 2) atTop atTop := by
  have h1 := (tendsto_pow_l_div_sqrt 2).eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))
  refine tendsto_atTop_mono' atTop ?_ (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [h1, eventually_scales] with n h1 hsc
  obtain ⟨-, -, -, -, -, -, hl1, hn2⟩ := hsc
  show Real.sqrt (n : ℝ) ≤ n / l n ^ 2
  have hn : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hsq : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 hn
  rw [div_lt_one hsq] at h1
  rw [le_div_iff₀ (by positivity)]
  calc Real.sqrt n * l n ^ 2 ≤ Real.sqrt n * Real.sqrt n :=
        mul_le_mul_of_nonneg_left h1.le hsq.le
    _ = n := Real.mul_self_sqrt (Nat.cast_nonneg _)

/-- `(ρ − 1)/(ρ + 1) → 1` and `(ρ + 1)/(ρ − 1) → 1` as `ρ → ∞` (Step 7b). -/
theorem tendsto_ratios {ρ : ℕ → ℝ} (hρ : Tendsto ρ atTop atTop) :
    Tendsto (fun n => (ρ n - 1) / (ρ n + 1)) atTop (𝓝 1) ∧
      Tendsto (fun n => (ρ n + 1) / (ρ n - 1)) atTop (𝓝 1) := by
  have hp : Tendsto (fun n => ρ n + 1) atTop atTop := tendsto_atTop_add_const_right _ 1 hρ
  have hm : Tendsto (fun n => ρ n - 1) atTop atTop := by
    simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right _ (-1) hρ
  have h1 : Tendsto (fun n => 1 - 2 / (ρ n + 1)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_const_nhds.div_atTop hp)
  have h2 : Tendsto (fun n => 1 + 2 / (ρ n - 1)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_const_nhds.div_atTop hm)
  refine ⟨h1.congr' ?_, h2.congr' ?_⟩
  · filter_upwards [hρ.eventually_gt_atTop 1] with n hn
    have : ρ n + 1 ≠ 0 := by linarith
    field_simp; ring
  · filter_upwards [hρ.eventually_gt_atTop 1] with n hn
    have : ρ n - 1 ≠ 0 := by linarith
    field_simp; ring

/-! ## The ratio bound of Step 7b -/

/-- The proportion `num / den` between the two class-count bounds (Step 7b). -/
theorem ratio_bounds {num den a b T N ρ : ℝ} (hN : 0 < N) (hT : 0 < T) (hρ : 1 < ρ)
    (ha : 0 ≤ a) (h1 : N * a * (ρ - 1) ≤ num) (h2 : num ≤ N * b * (ρ + 1))
    (h3 : N * T * (ρ - 1) ≤ den) (h4 : den ≤ N * T * (ρ + 1)) :
    a / T * ((ρ - 1) / (ρ + 1)) ≤ num / den ∧ num / den ≤ b / T * ((ρ + 1) / (ρ - 1)) := by
  have hρ1 : 0 < ρ - 1 := by linarith
  have hρ2 : 0 < ρ + 1 := by linarith
  have hD1 : 0 < N * T * (ρ - 1) := by positivity
  have hD2 : 0 < N * T * (ρ + 1) := by positivity
  have hden : 0 < den := lt_of_lt_of_le hD1 h3
  have hnum : 0 ≤ num := le_trans (by positivity) h1
  constructor
  · calc a / T * ((ρ - 1) / (ρ + 1)) = N * a * (ρ - 1) / (N * T * (ρ + 1)) := by
          field_simp
      _ ≤ num / (N * T * (ρ + 1)) := div_le_div_of_nonneg_right h1 hD2.le
      _ ≤ num / den := div_le_div_of_nonneg_left hnum hden h4
  · calc num / den ≤ num / (N * T * (ρ - 1)) := div_le_div_of_nonneg_left hnum hD1 h3
      _ ≤ N * b * (ρ + 1) / (N * T * (ρ - 1)) := div_le_div_of_nonneg_right h2 hD1.le
      _ = b / T * ((ρ + 1) / (ρ - 1)) := by field_simp

/-! ## Step 7b: the inclusions -/

/-- The admissible points of `I` are the window set with no condition on the tuple. -/
theorem den_eq (r n : ℕ) (I : Set ℝ) :
    {x | x ∈ I ∧ LocallyAdmissible r n x} = windowSet r n (fun _ => True) I := by
  ext x
  constructor
  · rintro ⟨hxI, hLA⟩
    obtain ⟨b, hb, -⟩ := id hLA
    refine ⟨hxI, b, hb, ?_, trivial⟩
    rw [hb] at hLA; exact locallyAdmissible_div_iff.1 hLA
  · rintro ⟨hxI, b, rfl, hb, -⟩
    exact ⟨hxI, locallyAdmissible_div_iff.2 hb⟩

/-- Step 7b, upper inclusion: a point of `V_r(n)` has `X(t_b) = D(x) ≤ x`, so the attained
admissible points of `I ⊆ (−∞, hi]` lie in the window set of `X ≤ hi`. -/
theorem num_subset_upper (r n : ℕ) (I : Set ℝ) (hi : ℝ) (hI : ∀ x ∈ I, x ≤ hi) :
    {x | x ∈ I ∧ LocallyAdmissible r n x ∧ x ∈ V r n} ⊆
      windowSet r n (fun t => X r n t ≤ hi) I := by
  rintro x ⟨hxI, hLA, hV⟩
  obtain ⟨b, hb, -⟩ := id hLA
  refine ⟨hxI, b, hb, ?_, ?_⟩
  · rw [hb] at hLA; exact locallyAdmissible_div_iff.1 hLA
  · show X r n (largeTuple n b) ≤ hi
    rw [X_largeTuple]; exact (Dnum_le_of_mem_V hV hb).trans (hI x hxI)

/-- Step 7b, lower inclusion: by Proposition 4.1 (with slack `η`), every admissible point of
`I ⊆ [lo, hi]` with `X(t_b) ≤ lo − η` is attained, once `hi ≤ r H_n / 2`. -/
theorem lower_subset (r n : ℕ) (I : Set ℝ) (lo hi η : ℝ) (hIlo : ∀ x ∈ I, lo ≤ x)
    (hIhi : ∀ x ∈ I, x ≤ hi) (hhi : hi ≤ (r : ℝ) * (harmonic n : ℝ) / 2)
    (hcompn : ∀ b : ℤ, AdmNum r n b → Dnum r n b + η ≤ (b : ℝ) / (Nat.lcmUpto n : ℝ) →
      (b : ℝ) / (Nat.lcmUpto n : ℝ) ≤ (r : ℝ) * (harmonic n : ℝ) / 2 →
      (b : ℝ) / (Nat.lcmUpto n : ℝ) ∈ V r n) :
    windowSet r n (fun t => X r n t ≤ lo - η) I ⊆
      {x | x ∈ I ∧ LocallyAdmissible r n x ∧ x ∈ V r n} := by
  rintro x ⟨hxI, b, rfl, hb, hQ⟩
  have hQ' : X r n (largeTuple n b) ≤ lo - η := hQ
  rw [X_largeTuple] at hQ'
  refine ⟨hxI, locallyAdmissible_div_iff.2 hb, hcompn b hb ?_ ?_⟩
  · linarith [hIlo _ hxI]
  · linarith [hIhi _ hxI]

/-! ## Step 7b: the counts -/

/-- (4.5) for the tuple condition `X ≤ θ`, with the filter written with the default
decidability instance. -/
theorem count_window_X (r n : ℕ) (θ α β : ℝ) (hαβ : α ≤ β) (I : Set ℝ)
    (h1 : Set.Ioo α β ⊆ I) (h2 : I ⊆ Set.Icc α β) :
    (windowSet r n (fun t => X r n t ≤ θ) I).Finite ∧
    (Nsmall r n : ℝ) * (((TF r n).filter (fun t => X r n t ≤ θ)).card : ℝ) *
        ((β - α) * (Nat.lcmUpto n : ℝ) / (primorial n : ℝ) - 1) ≤
      (windowSet r n (fun t => X r n t ≤ θ) I).ncard ∧
    ((windowSet r n (fun t => X r n t ≤ θ) I).ncard : ℝ) ≤
      (Nsmall r n : ℝ) * (((TF r n).filter (fun t => X r n t ≤ θ)).card : ℝ) *
        ((β - α) * (Nat.lcmUpto n : ℝ) / (primorial n : ℝ) + 1) := by
  obtain ⟨h0, h1', h2'⟩ := count_window r n (fun t => X r n t ≤ θ) α β hαβ I h1 h2
  rw [Finset.filter_congr_decidable] at h1' h2'
  push_cast at h1' h2'
  exact ⟨h0, h1', h2'⟩

/-- (4.5) with no tuple condition: the admissible points of the window. -/
theorem count_window_true (r n : ℕ) (α β : ℝ) (hαβ : α ≤ β) (I : Set ℝ)
    (h1 : Set.Ioo α β ⊆ I) (h2 : I ⊆ Set.Icc α β) :
    (Nsmall r n : ℝ) * ((TF r n).card : ℝ) *
        ((β - α) * (Nat.lcmUpto n : ℝ) / (primorial n : ℝ) - 1) ≤
      (windowSet r n (fun _ => True) I).ncard ∧
    ((windowSet r n (fun _ => True) I).ncard : ℝ) ≤
      (Nsmall r n : ℝ) * ((TF r n).card : ℝ) *
        ((β - α) * (Nat.lcmUpto n : ℝ) / (primorial n : ℝ) + 1) := by
  obtain ⟨-, h1', h2'⟩ := count_window r n (fun _ => True) α β hαβ I h1 h2
  rw [Finset.filter_true] at h1' h2'
  push_cast at h1' h2'
  exact ⟨h1', h2'⟩

/-- Step 7b at one `n`, for a window between `(lo, hi)` and `[lo, hi]` with `hi ≤ r H_n / 2`,
completion at `n` with slack `η`, and `ρ = (hi − lo) L_n / rad(L_n) > 1`: the proportion lies
between `P(X ≤ lo − η)(ρ − 1)/(ρ + 1)` and `P(X ≤ hi)(ρ + 1)/(ρ − 1)`. -/
theorem proportion_bounds_at {r n : ℕ} {I : Set ℝ} {lo hi η : ℝ}
    (h1 : Set.Ioo lo hi ⊆ I) (h2 : I ⊆ Set.Icc lo hi)
    (hρ : 1 < (hi - lo) * (Nat.lcmUpto n : ℝ) / (primorial n : ℝ))
    (hhi : hi ≤ (r : ℝ) * (harmonic n : ℝ) / 2)
    (hcompn : ∀ b : ℤ, AdmNum r n b → Dnum r n b + η ≤ (b : ℝ) / (Nat.lcmUpto n : ℝ) →
      (b : ℝ) / (Nat.lcmUpto n : ℝ) ≤ (r : ℝ) * (harmonic n : ℝ) / 2 →
      (b : ℝ) / (Nat.lcmUpto n : ℝ) ∈ V r n) :
    (((TF r n).filter (fun t => X r n t ≤ lo - η)).card : ℝ) / (TF r n).card *
        (((hi - lo) * (Nat.lcmUpto n : ℝ) / (primorial n : ℝ) - 1) /
          ((hi - lo) * (Nat.lcmUpto n : ℝ) / (primorial n : ℝ) + 1)) ≤ proportion r n I ∧
    proportion r n I ≤ (((TF r n).filter (fun t => X r n t ≤ hi)).card : ℝ) / (TF r n).card *
        (((hi - lo) * (Nat.lcmUpto n : ℝ) / (primorial n : ℝ) + 1) /
          ((hi - lo) * (Nat.lcmUpto n : ℝ) / (primorial n : ℝ) - 1)) := by
  have hL := lcm_pos_real n
  have hR : (0 : ℝ) < (primorial n : ℝ) := by exact_mod_cast primorial_pos n
  have hlohi : lo ≤ hi := by
    by_contra hlt
    push Not at hlt
    have : (hi - lo) * (Nat.lcmUpto n : ℝ) / (primorial n : ℝ) < 0 :=
      div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith) hL) hR
    linarith
  have hIlo : ∀ x ∈ I, lo ≤ x := fun x hx => (h2 hx).1
  have hIhi : ∀ x ∈ I, x ≤ hi := fun x hx => (h2 hx).2
  obtain ⟨hfinP, -, hupP⟩ := count_window_X r n hi lo hi hlohi I h1 h2
  obtain ⟨-, hlowM, -⟩ := count_window_X r n (lo - η) lo hi hlohi I h1 h2
  obtain ⟨hden₁, hden₂⟩ := count_window_true r n lo hi hlohi I h1 h2
  have hsubP := num_subset_upper r n I hi hIhi
  have hsubM := lower_subset r n I lo hi η hIlo hIhi hhi hcompn
  have hnum_fin := hfinP.subset hsubP
  have hNP : (({x | x ∈ I ∧ LocallyAdmissible r n x ∧ x ∈ V r n} : Set ℝ).ncard : ℝ) ≤
      (windowSet r n (fun t => X r n t ≤ hi) I).ncard := by
    exact_mod_cast Set.ncard_le_ncard hsubP hfinP
  have hNM : ((windowSet r n (fun t => X r n t ≤ lo - η) I).ncard : ℝ) ≤
      (({x | x ∈ I ∧ LocallyAdmissible r n x ∧ x ∈ V r n} : Set ℝ).ncard : ℝ) := by
    exact_mod_cast Set.ncard_le_ncard hsubM hnum_fin
  have hNs : (0 : ℝ) < Nsmall r n := by exact_mod_cast Nsmall_pos r n
  have hT : (0 : ℝ) < (TF r n).card := by exact_mod_cast card_TF_pos r n
  rw [proportion, den_eq]
  exact ratio_bounds hNs hT hρ (Nat.cast_nonneg _) (hlowM.trans hNM) (hNP.trans hupP)
    hden₁ hden₂

/-! ## Scale estimates -/

/-- The lower bound for `σ²` is eventually positive. -/
theorem eventually_low_pos {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, 0 < c * u n ^ 3 / (n * lv n ^ 2) := by
  filter_upwards [eventually_scales] with n hsc
  obtain ⟨-, -, -, h4, h5, -, -, h8⟩ := hsc
  have hn : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hu : 0 < u n := by linarith
  have hv : 0 < lv n := by linarith
  positivity

/-- `σ > 0` for large `n`, from the lower bound for `σ²`. -/
theorem eventually_sigma_pos {r : ℕ} {c : ℝ} (hc : 0 < c)
    (hσ : ∀ᶠ n : ℕ in atTop, c * u n ^ 3 / (n * lv n ^ 2) ≤ sigma r n ^ 2) :
    ∀ᶠ n : ℕ in atTop, 0 < sigma r n := by
  filter_upwards [eventually_low_pos hc, hσ] with n h1 h2
  refine lt_of_le_of_ne (sigma_nonneg r n) fun h => ?_
  rw [← h] at h2; norm_num at h2; linarith

/-- If `1 ≤ log u ≤ u ≤ l`, then `u³ (log u)^12 ≤ l^15`. -/
theorem pow15_le {n : ℕ} (hlvu : lv n ≤ u n) (hlv1 : 1 ≤ lv n) (hul : u n ≤ l n) :
    u n ^ 3 * lv n ^ 12 ≤ l n ^ 15 := by
  calc u n ^ 3 * lv n ^ 12 ≤ l n ^ 3 * l n ^ 12 :=
        mul_le_mul (pow_le_pow_left₀ (by linarith) hul 3)
          (pow_le_pow_left₀ (by linarith) (by linarith) 12) (pow_nonneg (by linarith) _)
          (pow_nonneg (by linarith) _)
    _ = l n ^ 15 := by ring

/-- `σ → 0`, from the upper bound `σ² ≤ K u³ (log u)^12 / n` of Step 4. -/
theorem sigma_tendsto_zero (hcov : CoverProp) (r : ℕ) (hr : 1 ≤ r) :
    Tendsto (fun n => sigma r n) atTop (𝓝 0) := by
  obtain ⟨K, hK0, hev⟩ := upper_asymp hcov r hr
  refine tendsto_zero_of_sq_le (Eventually.of_forall fun n => sigma_nonneg r n) ?_
    (by simpa using (tendsto_pow_l_div_sqrt 15).const_mul K)
  filter_upwards [hev, eventually_scales] with n hn hsc
  obtain ⟨-, -, hlvu, hlv1, hu1, hul, hl1, hn2⟩ := hsc
  refine hn.2.2.1.trans (mul_le_mul_of_nonneg_left ?_ hK0)
  calc u n ^ 3 * lv n ^ 12 / n ≤ l n ^ 15 / n :=
        div_le_div_of_nonneg_right (pow15_le hlvu hlv1 hul) (Nat.cast_nonneg _)
    _ ≤ l n ^ 15 / Real.sqrt n := div_n_le_div_sqrt (pow_nonneg (by linarith) _) (by omega)

/-- `(K l u² (log u)^12 / n)² / (c u³ / (n (log u)²)) ≤ (K²/c) l^29 / √n`: the largest
summand is `o(σ)` (Step 7a). -/
theorem max_ratio_sq_le {n : ℕ} {c K : ℝ} (hc : 0 < c)
    (hsc : 1 ≤ lw n ∧ lw n ≤ lv n ∧ lv n ≤ u n ∧ 1 ≤ lv n ∧ 1 ≤ u n ∧ u n ≤ l n ∧ 1 ≤ l n ∧
      (2 : ℕ) ≤ n) :
    (K * (l n * u n ^ 2 * lv n ^ 12 / n)) ^ 2 / (c * u n ^ 3 / (n * lv n ^ 2)) ≤
      K ^ 2 / c * (l n ^ 29 / Real.sqrt n) := by
  obtain ⟨-, -, hlvu, hlv1, hu1, hul, hl1, hn2⟩ := hsc
  have hn : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hu : 0 < u n := by linarith
  have hv : 0 < lv n := by linarith
  have hl : 0 < l n := by linarith
  have heq : (K * (l n * u n ^ 2 * lv n ^ 12 / n)) ^ 2 / (c * u n ^ 3 / (n * lv n ^ 2)) =
      K ^ 2 / c * (l n ^ 2 * u n * lv n ^ 26 / n) := by
    field_simp
  rw [heq]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hpow : l n ^ 2 * u n * lv n ^ 26 ≤ l n ^ 29 := by
    calc l n ^ 2 * u n * lv n ^ 26 ≤ l n ^ 2 * l n * l n ^ 26 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hul (by positivity))
            (pow_le_pow_left₀ hv.le (by linarith) 26) (by positivity) (by positivity)
      _ = l n ^ 29 := by ring
  calc l n ^ 2 * u n * lv n ^ 26 / n ≤ l n ^ 29 / n :=
        div_le_div_of_nonneg_right hpow hn.le
    _ ≤ l n ^ 29 / Real.sqrt n := div_n_le_div_sqrt (by positivity) (by omega)

/-- `η² / (c u³ / (n (log u)²)) = (C²/c) (log u)^26 / u` for `η = C u (log u)^12 / √n`. -/
theorem eta_ratio_sq_eq {n : ℕ} {c C : ℝ} (hc : 0 < c) (hn : 0 < n) (hu : 0 < u n)
    (hv : 0 < lv n) :
    (C * u n * lv n ^ 12 / Real.sqrt n) ^ 2 / (c * u n ^ 3 / (n * lv n ^ 2)) =
      C ^ 2 / c * (lv n ^ 26 / u n) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [div_pow, Real.sq_sqrt hn'.le]
  field_simp

/-- `η / σ → 0` (Step 7b): the slack of Proposition 4.1 is `o(σ)`. -/
theorem eta_div_sigma {r : ℕ} {c C : ℝ} (hc : 0 < c) (hC : 0 < C)
    (hσ : ∀ᶠ n : ℕ in atTop, c * u n ^ 3 / (n * lv n ^ 2) ≤ sigma r n ^ 2) :
    Tendsto (fun n => C * u n * Real.log (u n) ^ 12 / Real.sqrt n / sigma r n) atTop (𝓝 0) := by
  refine tendsto_zero_of_sq_le ?_ ?_
    (by simpa using (tendsto_pow_lv_div_u 26).const_mul (C ^ 2 / c))
  · filter_upwards [eventually_scales] with n hsc
    obtain ⟨-, -, -, h4, h5, -, -, h8⟩ := hsc
    have hu : 0 ≤ u n := by linarith
    exact div_nonneg (div_nonneg (by positivity) (Real.sqrt_nonneg _)) (sigma_nonneg r n)
  · filter_upwards [eventually_scales, eventually_low_pos hc, hσ] with n hsc hlo hs
    obtain ⟨-, -, -, h4, h5, -, -, h8⟩ := hsc
    refine (sq_div_le_of_le hlo hs).trans (le_of_eq ?_)
    exact eta_ratio_sq_eq hc (by omega) (by linarith) (by linarith)

/-! ## Step 7a: the central limit theorem for `X` -/

/-- Step 7a: for `θ_n` with `(θ_n − μ)/σ → t`, the proportion of tuples with `X ≤ θ_n`
tends to `Φ(t)`. This is `clt_box` for the summands `d_p(U_p)/p − E[d_p(U_p)/p]`, bounded by
`M_n = K l u² (log u)^12 / n = o(σ)` (Step 4 and the lower bound for `σ`). -/
theorem clt_TF (hcov : CoverProp) (r : ℕ) (hr : 1 ≤ r) {c : ℝ} (hc : 0 < c)
    (hσ : ∀ᶠ n : ℕ in atTop, c * u n ^ 3 / (n * lv n ^ 2) ≤ sigma r n ^ 2)
    (θ : ℕ → ℝ) (t : ℝ) (hθ : Tendsto (fun n => (θ n - mu r n) / sigma r n) atTop (𝓝 t)) :
    Tendsto (fun n => (((TF r n).filter (fun x => X r n x ≤ θ n)).card : ℝ) / (TF r n).card)
      atTop (𝓝 (Phi t)) := by
  obtain ⟨K, hK0, hev⟩ := upper_asymp hcov r hr
  obtain ⟨Y, hY⟩ : ∃ Y : ℕ → (p : ℕ) → ZMod p → ℝ,
      Y = fun n p x => d r n p x / p - meanP r n p := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℕ → ℝ, B = fun n => K * (l n * u n ^ 2 * lv n ^ 12 / n) := ⟨_, rfl⟩
  obtain ⟨M, hMdef⟩ : ∃ M : ℕ → ℝ, M = fun n =>
      if (∀ p ∈ largePrimes n, ∀ x ∈ SF r n p, |Y n p x| ≤ B n) then B n
      else ∑ p ∈ largePrimes n, ∑ x ∈ SF r n p, |Y n p x| := ⟨_, rfl⟩
  have hsumY : ∀ n (x : (p : ℕ) → ZMod p),
      ∑ p ∈ largePrimes n, Y n p (x p) = X r n x - mu r n := by
    intro n x
    rw [hY, Finset.sum_sub_distrib, mu_eq_sum]; rfl
  have hmean : ∀ n, ∀ p ∈ largePrimes n, ∑ x ∈ SF r n p, Y n p x = 0 := by
    intro n p _
    have hc := card_SF_pos r n p
    rw [hY, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, meanP]
    field_simp
    ring
  have hs : ∀ n, sigma r n ^ 2 =
      ∑ p ∈ largePrimes n, (∑ x ∈ SF r n p, Y n p x ^ 2) / (SF r n p).card := by
    intro n; rw [sigma_sq_eq_sum, hY]; rfl
  have hM : ∀ n, ∀ p ∈ largePrimes n, ∀ x ∈ SF r n p, |Y n p x| ≤ M n := by
    intro n p hp x hx
    rw [hMdef]
    dsimp only
    split_ifs with hcase
    · exact hcase p hp x hx
    · exact (Finset.single_le_sum (f := fun y => |Y n p y|) (fun _ _ => abs_nonneg _) hx).trans
        (Finset.single_le_sum (f := fun q => ∑ y ∈ SF r n q, |Y n q y|)
          (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) hp)
  have hMB : ∀ᶠ n in atTop, M n = B n := by
    filter_upwards [hev] with n hn
    have hd := hn.2.2.2
    have hcase : ∀ p ∈ largePrimes n, ∀ x ∈ SF r n p, |Y n p x| ≤ B n := by
      intro p hp x hx
      have h1 : d r n p x / p ≤ B n := by rw [hB]; exact hd p hp x (mem_SF.1 hx)
      have h2 : meanP r n p ≤ B n :=
        meanP_le_of_le fun s hs => by rw [hB]; exact hd p hp s (mem_SF.1 hs)
      have h3 : 0 ≤ d r n p x / p := div_nonneg (d_nonneg_SF hx) (Nat.cast_nonneg _)
      have h4 := meanP_nonneg r n p
      rw [hY]
      exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
    rw [hMdef]
    exact ite_eq_left_of_eq_true _ _ (eq_true hcase)
  have hBs : Tendsto (fun n => B n / sigma r n) atTop (𝓝 0) := by
    refine tendsto_zero_of_sq_le ?_ ?_
      (by simpa using (tendsto_pow_l_div_sqrt 29).const_mul (K ^ 2 / c))
    · filter_upwards [eventually_scales] with n hsc
      obtain ⟨-, -, -, h4, h5, -, h7, h8⟩ := hsc
      rw [hB]
      exact div_nonneg (mul_nonneg hK0 (div_nonneg (mul_nonneg (mul_nonneg (by linarith)
        (sq_nonneg _)) (pow_nonneg (by linarith) _)) (Nat.cast_nonneg _))) (sigma_nonneg r n)
    · filter_upwards [eventually_scales, eventually_low_pos hc, hσ] with n hsc hlo hs
      refine (sq_div_le_of_le hlo hs).trans ?_
      rw [hB]
      exact max_ratio_sq_le hc hsc
  have hMs : Tendsto (fun n => M n / sigma r n) atTop (𝓝 0) := by
    refine hBs.congr' ?_
    filter_upwards [hMB] with n hn
    rw [hn]
  have hclt := clt_box largePrimes (SF r) Y (fun n p => SF_nonempty r n p) hmean (sigma r) hs
    (eventually_sigma_pos hc hσ) M hM hMs (fun n => (θ n - mu r n) / sigma r n) t hθ
  refine hclt.congr' ?_
  filter_upwards [eventually_sigma_pos hc hσ] with n hn
  have hfil : ∀ x ∈ boxF (largePrimes n) (SF r n),
      (∑ p ∈ largePrimes n, Y n p (x p) ≤ (θ n - mu r n) / sigma r n * sigma r n ↔
        X r n x ≤ θ n) := by
    intro x _
    rw [div_mul_cancel₀ _ hn.ne', hsumY]
    constructor <;> intro h <;> linarith
  rw [Finset.filter_congr hfil]
  rfl

/-! ## Step 7b: `hi ≤ r H_n / 2` for large `n` -/

/-- `1 ≤ H_n` for `n ≥ 1`. -/
theorem one_le_harmonic_real {n : ℕ} (hn : 1 ≤ n) : (1 : ℝ) ≤ (harmonic n : ℝ) := by
  have : (1 : ℚ) ≤ harmonic n := by
    rw [_root_.harmonic_eq_sum_Icc]
    calc (1 : ℚ) = ((1 : ℕ) : ℚ)⁻¹ := by simp
      _ ≤ ∑ i ∈ Icc 1 n, ((i : ℕ) : ℚ)⁻¹ :=
          Finset.single_le_sum (f := fun i : ℕ => ((i : ℕ) : ℚ)⁻¹) (fun i _ => by positivity)
            (Finset.mem_Icc.2 ⟨le_rfl, hn⟩)
  exact_mod_cast this

/-- `(r/2) E + K u log log u / l ≤ (3r/4 + K) u² / l`, which tends to `0`. -/
theorem E_errU_le {n : ℕ} {r K : ℝ} (hr : 0 ≤ r) (hK : 0 ≤ K)
    (hsc : 1 ≤ lw n ∧ lw n ≤ lv n ∧ lv n ≤ u n ∧ 1 ≤ lv n ∧ 1 ≤ u n ∧ u n ≤ l n ∧ 1 ≤ l n ∧
      (2 : ℕ) ≤ n) :
    r / 2 * E n + K * errU n ≤ (r * 3 / 4 + K) * (u n ^ 2 / l n) := by
  obtain ⟨-, hwv, hlvu, hlv1, hu1, hul, hl1, hn2⟩ := hsc
  have hl : 0 < l n := by linarith
  have hE : E n ≤ 3 / 2 * (u n ^ 2 / l n) := by
    rw [E]
    have : u n * Real.log (u n) ≤ u n ^ 2 := by
      rw [sq]; exact mul_le_mul_of_nonneg_left hlvu (by linarith)
    calc (u n ^ 2 / 2 + u n * Real.log (u n)) / l n ≤ (3 / 2 * u n ^ 2) / l n :=
          div_le_div_of_nonneg_right (by linarith) hl.le
      _ = 3 / 2 * (u n ^ 2 / l n) := by ring
  have hU : errU n ≤ u n ^ 2 / l n := by
    rw [errU]
    refine div_le_div_of_nonneg_right ?_ hl.le
    rw [sq]; exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have h1 := mul_le_mul_of_nonneg_left hE (show 0 ≤ r / 2 by linarith)
  have h2 := mul_le_mul_of_nonneg_left hU hK
  nlinarith

/-- Step 7b: `μ + zσ + h_n/2 ≤ r H_n / 2` for large `n`, since `μ, σ, h_n → 0` (Step 4) while
`r H_n / 2 ≥ 1/2`. -/
theorem eventually_hi_le (hcov : CoverProp) (r : ℕ) (hr : 1 ≤ r) {c : ℝ} (hc : 0 < c)
    (hσ : ∀ᶠ n : ℕ in atTop, c * u n ^ 3 / (n * lv n ^ 2) ≤ sigma r n ^ 2) (z : ℝ)
    (h : ℕ → ℝ) (hh1 : Tendsto (fun n => h n / sigma r n) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, mu r n + z * sigma r n + h n / 2 ≤ (r : ℝ) * (harmonic n : ℝ) / 2 := by
  obtain ⟨K, hK0, hev⟩ := upper_asymp hcov r hr
  have hσ0 := sigma_tendsto_zero hcov r hr
  have hh0 : Tendsto h atTop (𝓝 0) := by
    have := hh1.mul hσ0
    rw [mul_zero] at this
    refine this.congr' ?_
    filter_upwards [eventually_sigma_pos hc hσ] with n hn
    exact div_mul_cancel₀ _ hn.ne'
  have hz : Tendsto (fun n => z * sigma r n) atTop (𝓝 0) := by
    simpa using hσ0.const_mul z
  have hE : Tendsto (fun n => ((r : ℝ) * 3 / 4 + K) * (u n ^ 2 / l n)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_u_div_l 2).const_mul ((r : ℝ) * 3 / 4 + K)
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  filter_upwards [hev, hz.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 6 by norm_num)),
    hh0.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 3 by norm_num)),
    hE.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 6 by norm_num)), eventually_scales]
    with n hn h1 h2 h3 hsc
  have hmu := hn.2.1
  have hb := E_errU_le (Nat.cast_nonneg r) hK0 hsc
  have hH := one_le_harmonic_real (n := n) (by omega)
  have : (1 : ℝ) ≤ (r : ℝ) * (harmonic n : ℝ) := by nlinarith
  linarith

/-! ## Existence of window lengths -/

/-- `δ = rad(L_n)/L_n ≤ 4/n` gives `L_n / rad(L_n) ≥ n / 4`. -/
theorem n_div_four_le (n : ℕ) (hn : 1 ≤ n) :
    (n : ℝ) / 4 ≤ (Nat.lcmUpto n : ℝ) / (primorial n : ℝ) := by
  have hL := lcm_pos_real n
  have hR : (0 : ℝ) < (primorial n : ℝ) := by exact_mod_cast primorial_pos n
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h := delta_le n hn
  rw [div_le_div_iff₀ hL hn'] at h
  rw [div_le_div_iff₀ (by norm_num) hR]
  linarith

/-- Window lengths exist: `h_n = σ / log n` has `h_n / σ → 0` and `h_n L_n / rad(L_n) → ∞`. -/
theorem exists_window {r : ℕ} {c : ℝ} (hc : 0 < c)
    (hσ : ∀ᶠ n : ℕ in atTop, c * u n ^ 3 / (n * lv n ^ 2) ≤ sigma r n ^ 2) :
    ∃ h : ℕ → ℝ, Tendsto (fun n => h n / sigma r n) atTop (𝓝 0) ∧
      Tendsto (fun n => h n * (Nat.lcmUpto n : ℝ) / (primorial n : ℝ)) atTop atTop := by
  refine ⟨fun n => sigma r n / l n, ?_, ?_⟩
  · have : Tendsto (fun n => (l n)⁻¹) atTop (𝓝 0) := tendsto_l.inv_tendsto_atTop
    refine this.congr' ?_
    filter_upwards [eventually_sigma_pos hc hσ] with n hn
    rw [div_right_comm, div_self hn.ne', one_div]
  · have hg : Tendsto (fun n : ℕ => c / 16 * ((n : ℝ) / l n ^ 2)) atTop atTop :=
      tendsto_n_div_l_sq.const_mul_atTop (by positivity)
    have hf : Tendsto (fun n : ℕ => sigma r n * n / (4 * l n)) atTop atTop := by
      refine tendsto_atTop_of_sq_ge ?_ ?_ hg
      · filter_upwards [eventually_scales] with n hsc
        obtain ⟨-, -, -, -, -, -, hl1, -⟩ := hsc
        exact div_nonneg (mul_nonneg (sigma_nonneg r n) (Nat.cast_nonneg _)) (by linarith)
      · filter_upwards [eventually_scales, hσ] with n hsc hs
        obtain ⟨-, -, hlvu, hlv1, hu1, hul, hl1, hn2⟩ := hsc
        have hn : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
        have hu : 0 < u n := by linarith
        have hv : 0 < lv n := by linarith
        have hl : 0 < l n := by linarith
        have hsq : (sigma r n * n / (4 * l n)) ^ 2 = sigma r n ^ 2 * ((n : ℝ) ^ 2 / (16 * l n ^ 2)) := by
          ring
        rw [hsq]
        refine le_trans ?_ (mul_le_mul_of_nonneg_right hs (by positivity))
        have heq : c * u n ^ 3 / (n * lv n ^ 2) * ((n : ℝ) ^ 2 / (16 * l n ^ 2)) =
            c / 16 * ((n : ℝ) / l n ^ 2) * (u n ^ 3 / lv n ^ 2) := by
          field_simp
        rw [heq]
        refine le_mul_of_one_le_right (by positivity) ?_
        rw [one_le_div (by positivity)]
        calc lv n ^ 2 ≤ u n ^ 2 := pow_le_pow_left₀ hv.le hlvu 2
          _ ≤ u n ^ 3 := pow_le_pow_right₀ hu1 (by norm_num)
    refine tendsto_atTop_mono' atTop ?_ hf
    filter_upwards [eventually_scales] with n hsc
    obtain ⟨-, -, -, -, -, -, hl1, hn2⟩ := hsc
    have hl : 0 < l n := by linarith
    have h4 := n_div_four_le n (by omega)
    calc sigma r n * n / (4 * l n) = sigma r n / l n * ((n : ℝ) / 4) := by
          field_simp
      _ ≤ sigma r n / l n * ((Nat.lcmUpto n : ℝ) / (primorial n : ℝ)) :=
          mul_le_mul_of_nonneg_left h4 (div_nonneg (sigma_nonneg r n) hl.le)
      _ = sigma r n / l n * (Nat.lcmUpto n : ℝ) / (primorial n : ℝ) := by ring

/-! ## The Gaussian edge -/

/-- Steps 7a–7b: for every admissible window sequence, the proportion tends to `Φ(z)`. -/
theorem window_tendsto (hcov : CoverProp) (r : ℕ) (hr : 1 ≤ r) (hcomp : CompletionProp r)
    {c : ℝ} (hc : 0 < c)
    (hσ : ∀ᶠ n : ℕ in atTop, c * u n ^ 3 / (n * lv n ^ 2) ≤ sigma r n ^ 2)
    (z : ℝ) (h : ℕ → ℝ) (I : ℕ → Set ℝ)
    (hh1 : Tendsto (fun n => h n / sigma r n) atTop (𝓝 0))
    (hh2 : Tendsto (fun n => h n * (Nat.lcmUpto n : ℝ) / (primorial n : ℝ)) atTop atTop)
    (hI : ∀ n, Set.Ioo (mu r n + z * sigma r n - h n / 2) (mu r n + z * sigma r n + h n / 2) ⊆ I n ∧
        I n ⊆ Set.Icc (mu r n + z * sigma r n - h n / 2) (mu r n + z * sigma r n + h n / 2)) :
    Tendsto (fun n => proportion r n (I n)) atTop (𝓝 (Phi z)) := by
  obtain ⟨C, hC, hcompev⟩ := hcomp
  have hρ : Tendsto (fun n => ((mu r n + z * sigma r n + h n / 2) -
      (mu r n + z * sigma r n - h n / 2)) * (Nat.lcmUpto n : ℝ) / (primorial n : ℝ))
      atTop atTop := hh2.congr fun n => by ring
  obtain ⟨hqM, hqP⟩ := tendsto_ratios hρ
  have hσpos := eventually_sigma_pos hc hσ
  have hη := eta_div_sigma (r := r) hc hC hσ
  have hb := clt_TF hcov r hr hc hσ (fun n => mu r n + z * sigma r n + h n / 2) z (by
    have : Tendsto (fun n => z + h n / sigma r n / 2) atTop (𝓝 z) := by
      simpa using (tendsto_const_nhds (x := z)).add (hh1.div_const 2)
    refine this.congr' ?_
    filter_upwards [hσpos] with n hn
    field_simp
    ring)
  have ha := clt_TF hcov r hr hc hσ
    (fun n => mu r n + z * sigma r n - h n / 2 - C * u n * Real.log (u n) ^ 12 / Real.sqrt n)
    z (by
    have : Tendsto (fun n => z - h n / sigma r n / 2 -
        C * u n * Real.log (u n) ^ 12 / Real.sqrt n / sigma r n) atTop (𝓝 z) := by
      simpa using ((tendsto_const_nhds (x := z)).sub (hh1.div_const 2)).sub hη
    refine this.congr' ?_
    filter_upwards [hσpos] with n hn
    field_simp
    ring)
  have hlow := ha.mul hqM
  have hupp := hb.mul hqP
  rw [mul_one] at hlow hupp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hupp ?_ ?_
  · filter_upwards [hρ.eventually_gt_atTop 1,
      eventually_hi_le hcov r hr hc hσ z h hh1, hcompev] with n h1 h2 h3
    exact (proportion_bounds_at (hI n).1 (hI n).2 h1 h2 h3).1
  · filter_upwards [hρ.eventually_gt_atTop 1,
      eventually_hi_le hcov r hr hc hσ z h hh1, hcompev] with n h1 h2 h3
    exact (proportion_bounds_at (hI n).1 (hI n).2 h1 h2 h3).2

end Gauss

/-- **Assertion (b), from Corollary 2.7, Proposition 4.1 and the lower bound for `σ`.** Window
lengths with `h_n / σ → 0` and `h_n L_n / rad(L_n) → ∞` exist, and for every such sequence and every
window `I_n` of length `h_n` centred at `μ + zσ`, the proportion of admissible points of
`I_n` in `V_r(n)` tends to `Φ(z)`. -/
theorem gaussian_edge_of (hcov : CoverProp) (r : ℕ) (hr : 1 ≤ r) (hcomp : CompletionProp r)
    (hσ : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, c * u n ^ 3 / (n * lv n ^ 2) ≤ sigma r n ^ 2) :
    (∃ h : ℕ → ℝ, Tendsto (fun n => h n / sigma r n) atTop (𝓝 0) ∧
        Tendsto (fun n => h n * (Nat.lcmUpto n : ℝ) / (primorial n : ℝ)) atTop atTop) ∧
    ∀ (z : ℝ) (h : ℕ → ℝ) (I : ℕ → Set ℝ),
      Tendsto (fun n => h n / sigma r n) atTop (𝓝 0) →
      Tendsto (fun n => h n * (Nat.lcmUpto n : ℝ) / (primorial n : ℝ)) atTop atTop →
      (∀ n, Set.Ioo (mu r n + z * sigma r n - h n / 2) (mu r n + z * sigma r n + h n / 2) ⊆ I n ∧
        I n ⊆ Set.Icc (mu r n + z * sigma r n - h n / 2) (mu r n + z * sigma r n + h n / 2)) →
      Tendsto (fun n => proportion r n (I n)) atTop (𝓝 (Phi z)) := by
  obtain ⟨c, hc, hσev⟩ := hσ
  exact ⟨Gauss.exists_window hc hσev, fun z h I hh1 hh2 hI =>
    Gauss.window_tendsto hcov r hr hcomp hc hσev z h I hh1 hh2 hI⟩

end HarmonicDigitSumsGaussianEdgeAndThreshold
