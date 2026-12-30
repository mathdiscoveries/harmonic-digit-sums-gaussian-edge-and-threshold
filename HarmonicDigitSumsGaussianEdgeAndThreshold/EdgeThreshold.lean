/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import HarmonicDigitSumsGaussianEdgeAndThreshold.BoundsLower
public import HarmonicDigitSumsGaussianEdgeAndThreshold.ClassesC
public import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Assertion (c): the sharp threshold `c > r/2`

Steps 7c and 7d of the written proof, for fixed `r ≥ 1` and real `c > 0`.

* If `c > r/2`: by Step 4, `W ≤ r E + O(u log log u / l) = (r/2) u²/l + o(u²/l)`, so for
  large `n`, `W + η ≤ c u²/l` with the slack `η = C u (log u)^12 / √n` of Proposition 4.1.
  Every admissible `x ∈ [c u²/l, r H_n / 2]` then has `D(x) ≤ W ≤ x − η` and lies in
  `V_r(n)`; the upper half follows by the reflection `x ↦ r H_n − x`.
* If `c ≤ r/2`: take a tuple `t*` of `𝒯` with `X(t*) = W`. Its class meets every interval
  of length `3δ` (by (4.5)), so there is an admissible `x` with `W − 3δ < x < W` and
  `D(x) = W > x`; then `x ∉ V_r(n)` by Step 1b. By Step 6, `W ≥ r E − O(u log log u / l)`,
  which exceeds `c u²/l + 3δ` for large `n`, and `W ≤ r H_n − c u²/l`, so `x` lies in the
  interval.
-/

@[expose] public section

namespace HarmonicDigitSumsGaussianEdgeAndThreshold

open Finset Filter Topology
open scoped Classical

/-- Proposition 4.1 with `D(x) ≤ W`: an admissible `x = b / L_n` with
`W + η ≤ x ≤ r H_n / 2` lies in `V_r(n)`. -/
theorem mem_V_of_W {r n : ℕ} {η : ℝ}
    (hcomp : ∀ b : ℤ, AdmNum r n b →
      Dnum r n b + η ≤ (b : ℝ) / (Nat.lcmUpto n : ℝ) →
      (b : ℝ) / (Nat.lcmUpto n : ℝ) ≤ (r : ℝ) * (harmonic n : ℝ) / 2 →
      (b : ℝ) / (Nat.lcmUpto n : ℝ) ∈ V r n)
    {b : ℤ} (hb : AdmNum r n b) (h1 : W r n + η ≤ (b : ℝ) / (Nat.lcmUpto n : ℝ))
    (h2 : (b : ℝ) / (Nat.lcmUpto n : ℝ) ≤ (r : ℝ) * (harmonic n : ℝ) / 2) :
    (b : ℝ) / (Nat.lcmUpto n : ℝ) ∈ V r n := by
  have hX := X_le_W (largeTuple_mem_TF hb)
  rw [X_largeTuple] at hX
  exact hcomp b hb (by linarith) h2

/-- Step 7c (`c > r/2`) at one height, assuming completion at `n` with slack `η`: if
`W + η ≤ c₀`, every admissible point of `[c₀, r H_n − c₀]` lies in `V_r(n)` (the upper half
by the reflection, Step 1c). -/
theorem mem_V_of_window {r n : ℕ} {η c₀ : ℝ}
    (hcomp : ∀ b : ℤ, AdmNum r n b →
      Dnum r n b + η ≤ (b : ℝ) / (Nat.lcmUpto n : ℝ) →
      (b : ℝ) / (Nat.lcmUpto n : ℝ) ≤ (r : ℝ) * (harmonic n : ℝ) / 2 →
      (b : ℝ) / (Nat.lcmUpto n : ℝ) ∈ V r n)
    (hW : W r n + η ≤ c₀) {x : ℝ} (hx : LocallyAdmissible r n x) (h1 : c₀ ≤ x)
    (h2 : x ≤ (r : ℝ) * (harmonic n : ℝ) - c₀) : x ∈ V r n := by
  by_cases h : x ≤ (r : ℝ) * (harmonic n : ℝ) / 2
  · obtain ⟨b, rfl, hb⟩ := hx
    have hb : AdmNum r n b := hb
    exact mem_V_of_W hcomp hb (by linarith) h
  · push Not at h
    obtain ⟨b, hbx, -⟩ := locallyAdmissible_reflect hx
    have hb : AdmNum r n b := by
      have := locallyAdmissible_reflect hx
      rw [hbx] at this; exact locallyAdmissible_div_iff.1 this
    have hin := mem_V_of_W hcomp hb (by rw [← hbx]; linarith) (by rw [← hbx]; linarith)
    rw [← hbx] at hin
    exact mem_V_reflect_iff.1 hin

/-- The scale comparison for `c > r/2`: `r E + K u w / l + C u v^12 / √n ≤ c u² / l` once
`v / u`, `l / √n` are small and `w ≤ v`, `v^12 ≤ u` (`v = log u`, `w = log v`). -/
theorem ineq_up {uu ll v w sq r K C c δ₀ δ₁ : ℝ} (hu : 0 < uu) (hl : 0 < ll) (hsq : 0 < sq)
    (hw : w ≤ v) (hv12 : v ^ 12 ≤ uu) (hδ₀ : v / uu ≤ δ₀) (hδ₁ : ll / sq ≤ δ₁)
    (hr : 0 ≤ r) (hK : 0 ≤ K) (hC : 0 ≤ C) (hsum : (r + K) * δ₀ + C * δ₁ ≤ c - r / 2) :
    r * ((uu ^ 2 / 2 + uu * v) / ll) + K * (uu * w / ll) + C * uu * v ^ 12 / sq ≤
      c * uu ^ 2 / ll := by
  obtain ⟨a, ha⟩ : ∃ a, a = uu ^ 2 / ll := ⟨_, rfl⟩
  have ha0 : 0 ≤ a := by rw [ha]; positivity
  have e1 : r * ((uu ^ 2 / 2 + uu * v) / ll) = r / 2 * a + r * (v / uu) * a := by
    rw [ha]; field_simp
  have e2 : K * (uu * w / ll) ≤ K * (v / uu) * a := by
    have : K * (v / uu) * a = K * (uu * v / ll) := by rw [ha]; field_simp
    rw [this]
    refine mul_le_mul_of_nonneg_left ?_ hK
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hw hu.le) hl.le
  have e3 : C * uu * v ^ 12 / sq ≤ C * (ll / sq) * a := by
    have : C * (ll / sq) * a = C * uu * uu / sq := by rw [ha]; field_simp
    rw [this]
    refine div_le_div_of_nonneg_right ?_ hsq.le
    exact mul_le_mul_of_nonneg_left hv12 (mul_nonneg hC hu.le)
  have e4 : r * (v / uu) * a ≤ r * δ₀ * a :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hδ₀ hr) ha0
  have e5 : K * (v / uu) * a ≤ K * δ₀ * a :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hδ₀ hK) ha0
  have e6 : C * (ll / sq) * a ≤ C * δ₁ * a :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hδ₁ hC) ha0
  have e7 : ((r + K) * δ₀ + C * δ₁) * a ≤ (c - r / 2) * a := mul_le_mul_of_nonneg_right hsum ha0
  have e8 : c * uu ^ 2 / ll = c * a := by rw [ha]; ring
  rw [e1, e8]
  nlinarith

/-- The scale comparison for `c ≤ r/2` (lower end): `c u²/l ≤ r E − K u w / l − 3δ` once
`K w ≤ v / 2`, `24 l ≤ n` and `δ ≤ 4 / n`. -/
theorem ineq_low {uu ll v w nn r K c δ : ℝ} (hu : 1 ≤ uu) (hv : 1 ≤ v) (hl : 0 < ll)
    (hr : 1 ≤ r) (hc : c ≤ r / 2) (hK : K * w ≤ v / 2) (hn : 24 * ll ≤ nn) (hn0 : 0 < nn)
    (hδ : δ ≤ 4 / nn) :
    c * uu ^ 2 / ll ≤ r * ((uu ^ 2 / 2 + uu * v) / ll) - K * (uu * w / ll) - 3 * δ := by
  have e1 : r * ((uu ^ 2 / 2 + uu * v) / ll) = r / 2 * (uu ^ 2 / ll) + r * (uu * v / ll) := by
    field_simp
  have e2 : c * uu ^ 2 / ll ≤ r / 2 * (uu ^ 2 / ll) := by
    rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_right hc (by positivity)
  have huv : 1 ≤ uu * v := by nlinarith
  have e3 : uu * v / ll ≤ r * (uu * v / ll) := le_mul_of_one_le_left (by positivity) hr
  have e4 : K * (uu * w / ll) ≤ uu * v / ll / 2 := by
    have : K * (uu * w / ll) = uu * (K * w) / ll := by ring
    rw [this, div_div, mul_comm ll 2, ← div_div]
    refine div_le_div_of_nonneg_right ?_ hl.le
    calc uu * (K * w) ≤ uu * (v / 2) := mul_le_mul_of_nonneg_left hK (by linarith)
      _ = uu * v / 2 := by ring
  have e5 : 3 * δ ≤ uu * v / ll / 2 := by
    have h1 : 3 * δ ≤ 12 / nn := by have := mul_le_mul_of_nonneg_left hδ (by norm_num : (0:ℝ) ≤ 3); linarith [show 3 * (4 / nn) = 12 / nn by ring]
    have h2 : 12 / nn ≤ 1 / ll / 2 := by
      rw [div_div, div_le_div_iff₀ hn0 (by positivity)]; linarith
    have h3 : 1 / ll ≤ uu * v / ll := div_le_div_of_nonneg_right huv hl.le
    linarith
  linarith

/-- The scale comparison for `c ≤ r/2` (upper end): `r E + K u w / l ≤ r H_n − c u² / l`
once `(3r/2 + K + c) u² / l ≤ 1 ≤ r H_n` and `v, w ≤ u`. -/
theorem ineq_hi {uu ll v w r K c H : ℝ} (hu : 0 ≤ uu) (hl : 0 < ll) (hv : v ≤ uu) (hw : w ≤ uu)
    (hK : 0 ≤ K) (hr : 0 ≤ r) (hsum : (3 / 2 * r + K + c) * (uu ^ 2 / ll) ≤ 1) (hH : 1 ≤ r * H) :
    r * ((uu ^ 2 / 2 + uu * v) / ll) + K * (uu * w / ll) ≤ r * H - c * uu ^ 2 / ll := by
  have e1 : r * ((uu ^ 2 / 2 + uu * v) / ll) ≤ 3 / 2 * r * (uu ^ 2 / ll) := by
    have : uu * v ≤ uu ^ 2 := by nlinarith
    have : (uu ^ 2 / 2 + uu * v) / ll ≤ 3 / 2 * (uu ^ 2 / ll) := by
      rw [show 3 / 2 * (uu ^ 2 / ll) = (3 / 2 * uu ^ 2) / ll by ring]
      exact div_le_div_of_nonneg_right (by linarith) hl.le
    nlinarith
  have e2 : K * (uu * w / ll) ≤ K * (uu ^ 2 / ll) := by
    refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ hl.le) hK
    nlinarith
  have e3 : c * uu ^ 2 / ll = c * (uu ^ 2 / ll) := by ring
  rw [e3]
  nlinarith

/-- (4.5) for one class: if `t ∈ 𝒯` has the property `Q` and the window `(α, β)` has length
at least `2δ`, the window holds an admissible point whose class has the property `Q`. -/
theorem exists_window (r n : ℕ) (Q : ((p : ℕ) → ZMod p) → Prop) {t : (p : ℕ) → ZMod p}
    (ht : t ∈ TF r n) (hq : Q t) (α β : ℝ) (hαβ : α ≤ β)
    (hlen : 2 ≤ (β - α) * (Nat.lcmUpto n : ℝ) / (primorial n : ℝ)) :
    ∃ b : ℤ, α < (b : ℝ) / (Nat.lcmUpto n : ℝ) ∧ (b : ℝ) / (Nat.lcmUpto n : ℝ) < β ∧
      AdmNum r n b ∧ Q (largeTuple n b) := by
  obtain ⟨hfin, hlo, -⟩ := count_window r n Q α β hαβ (Set.Ioo α β) subset_rfl
    Set.Ioo_subset_Icc_self
  have hcard : 1 ≤ ((TF r n).filter Q).card := Finset.card_pos.2 ⟨t, Finset.mem_filter.2 ⟨ht, hq⟩⟩
  have hN : 1 ≤ Nsmall r n := Nsmall_pos r n
  have hNc : (1 : ℝ) ≤ ((Nsmall r n * ((TF r n).filter Q).card : ℕ) : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
  have hpos : (1 : ℝ) ≤ (windowSet r n Q (Set.Ioo α β)).ncard := by
    refine le_trans ?_ hlo
    nlinarith
  have hne : (windowSet r n Q (Set.Ioo α β)).Nonempty :=
    Set.nonempty_of_ncard_ne_zero (by intro h; rw [h] at hpos; norm_num at hpos)
  obtain ⟨x, hxI, b, rfl, hb, hqb⟩ := hne
  exact ⟨b, hxI.1, hxI.2, hb, hqb⟩

/-- `W` is attained: some `t* ∈ 𝒯` has `X(t*) = W`. -/
theorem exists_X_eq_W (r n : ℕ) : ∃ t ∈ TF r n, X r n t = W r n := by
  have hne : (X r n '' Tuples r n).Nonempty := by
    obtain ⟨t, ht⟩ := Finset.card_pos.1 (card_TF_pos r n)
    refine ⟨X r n t, t, ?_, rfl⟩
    rw [← coe_TF]; exact ht
  obtain ⟨t, ht, hX⟩ := hne.csSup_mem ((Tuples_finite r n).image _)
  refine ⟨t, ?_, ?_⟩
  · rw [← Finset.mem_coe, coe_TF]; exact ht
  · rw [hX]; rfl

/-- Step 7d (`c ≤ r/2`) at one height: there is an admissible `x` with `W − 3δ < x < W`
outside `V_r(n)`. -/
theorem exists_gap (r n : ℕ) : ∃ x : ℝ,
    W r n - 3 * ((primorial n : ℝ) / (Nat.lcmUpto n : ℝ)) < x ∧ x < W r n ∧
      LocallyAdmissible r n x ∧ x ∉ V r n := by
  obtain ⟨t, ht, hXt⟩ := exists_X_eq_W r n
  have hL0 := lcm_pos_real n
  have hR0 : (0 : ℝ) < (primorial n : ℝ) := by exact_mod_cast primorial_pos n
  have hδ0 : 0 < (primorial n : ℝ) / (Nat.lcmUpto n : ℝ) := div_pos hR0 hL0
  obtain ⟨b, h1, h2, hb, hq⟩ := exists_window r n (fun t => X r n t = W r n) ht hXt
    (W r n - 3 * ((primorial n : ℝ) / (Nat.lcmUpto n : ℝ))) (W r n) (by linarith)
    (by rw [show (W r n - (W r n - 3 * ((primorial n : ℝ) / (Nat.lcmUpto n : ℝ)))) *
        (Nat.lcmUpto n : ℝ) / (primorial n : ℝ) = 3 by field_simp; ring]; norm_num)
  refine ⟨b / (Nat.lcmUpto n : ℝ), h1, h2, locallyAdmissible_div_iff.2 hb, fun hV => ?_⟩
  have hD := Dnum_le_of_mem_V hV rfl
  rw [← X_largeTuple, hq] at hD
  linarith

/-- Step 7c, `c > r/2`: for large `n`, `W + η ≤ c u² / l`. -/
theorem eventually_W_add_eta (hcov : CoverProp) (r : ℕ) (hr : 1 ≤ r) {C c : ℝ} (hC : 0 < C)
    (hc : (r : ℝ) / 2 < c) :
    ∀ᶠ n : ℕ in atTop, W r n + C * u n * Real.log (u n) ^ 12 / Real.sqrt n ≤ c * u n ^ 2 / l n := by
  obtain ⟨K, hK0, hup⟩ := upper_asymp hcov r hr
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  obtain ⟨δ₀, hδ₀⟩ : ∃ δ₀ : ℝ, δ₀ = (c - r / 2) / (2 * (r + K + 1)) := ⟨_, rfl⟩
  obtain ⟨δ₁, hδ₁⟩ : ∃ δ₁ : ℝ, δ₁ = (c - r / 2) / (2 * (C + 1)) := ⟨_, rfl⟩
  have hδ₀0 : 0 < δ₀ := by rw [hδ₀]; apply div_pos <;> linarith
  have hδ₁0 : 0 < δ₁ := by rw [hδ₁]; apply div_pos <;> linarith
  have hsum : (r + K) * δ₀ + C * δ₁ ≤ c - r / 2 := by
    have h1 : (r + K) * δ₀ ≤ (c - r / 2) / 2 := by
      rw [hδ₀, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    have h2 : C * δ₁ ≤ (c - r / 2) / 2 := by
      rw [hδ₁, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    linarith
  have hv1 := (tendsto_pow_lv_div_u 1).eventually (gt_mem_nhds hδ₀0)
  have hv12 := (tendsto_pow_lv_div_u 12).eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))
  have hl1 := (tendsto_pow_l_div_sqrt 1).eventually (gt_mem_nhds hδ₁0)
  filter_upwards [hup, hv1, hv12, hl1, eventually_scales] with n hupn hv1n hv12n hl1n hsc
  obtain ⟨-, hwv, -, hlv1, hu1, -, hl1', hn2⟩ := hsc
  have hu0 : 0 < u n := by linarith
  have hsq : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast (show 0 < n by omega))
  rw [pow_one] at hv1n hl1n
  have h12 : lv n ^ 12 ≤ u n := by rw [div_lt_one hu0] at hv12n; exact hv12n.le
  have key := ineq_up hu0 (by linarith) hsq hwv h12 hv1n.le hl1n.le hr0 hK0 hC.le hsum
  have hW := hupn.1
  rw [E, errU] at hW
  change W r n + C * u n * lv n ^ 12 / Real.sqrt n ≤ c * u n ^ 2 / l n
  change W r n ≤ r * ((u n ^ 2 / 2 + u n * lv n) / l n) + K * (u n * lw n / l n) at hW
  linarith

/-- Step 7d, `0 < c ≤ r/2`: for large `n` there is an admissible point of
`[c u²/l, r H_n − c u²/l]` outside `V_r(n)`. -/
theorem eventually_gap (hcov : CoverProp) (r : ℕ) (hr : 1 ≤ r) {c : ℝ} (hc0 : 0 < c)
    (hc : c ≤ (r : ℝ) / 2) :
    ∀ᶠ n : ℕ in atTop, ∃ x ∈ Set.Icc (c * u n ^ 2 / l n)
        ((r : ℝ) * (harmonic n : ℝ) - c * u n ^ 2 / l n),
      LocallyAdmissible r n x ∧ x ∉ V r n := by
  obtain ⟨K₁, hK₁, hup⟩ := upper_asymp hcov r hr
  obtain ⟨K₂, hK₂, hlow⟩ := lower_asymp r hr
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hw := (tendsto_pow_lw_div_lv 1).eventually
    (gt_mem_nhds (show (0 : ℝ) < 1 / (2 * (K₂ + 1)) by positivity))
  have hls := (tendsto_pow_l_div_sqrt 1).eventually
    (gt_mem_nhds (show (0 : ℝ) < 1 / 24 by norm_num))
  have hul := (tendsto_pow_u_div_l 2).eventually
    (gt_mem_nhds (show (0 : ℝ) < 1 / (3 / 2 * r + K₁ + c) by positivity))
  filter_upwards [hup, hlow, hw, hls, hul, eventually_scales] with n hupn hlown hwn hlsn huln hsc
  obtain ⟨hw1, hwv, hvu, hlv1, hu1, -, hl1, hn2⟩ := hsc
  have hn1 : 1 ≤ n := by omega
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hl0 : 0 < l n := by linarith
  rw [pow_one] at hwn hlsn
  -- `K₂ w ≤ v / 2`
  have hKw : K₂ * lw n ≤ lv n / 2 := by
    have hv0 : 0 < lv n := by linarith
    rw [div_lt_iff₀ hv0] at hwn
    have : (2 * (K₂ + 1)) * (1 / (2 * (K₂ + 1)) * lv n) = lv n := by field_simp
    nlinarith
  -- `24 l ≤ n`
  have h24 : 24 * l n ≤ n := by
    have hs0 : 0 < Real.sqrt n := Real.sqrt_pos.2 hn0
    rw [div_lt_iff₀ hs0] at hlsn
    have hs1 : 1 ≤ Real.sqrt n := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hn1)
    have := Real.mul_self_sqrt hn0.le
    nlinarith
  have hsum : (3 / 2 * r + K₁ + c) * (u n ^ 2 / l n) ≤ 1 := by
    have hpos : 0 < 3 / 2 * (r : ℝ) + K₁ + c := by positivity
    have := huln.le
    rw [lt_div_iff₀ hpos] at huln
    linarith [mul_comm (u n ^ 2 / l n) (3 / 2 * (r : ℝ) + K₁ + c)]
  have hH : 1 ≤ (r : ℝ) * (harmonic n : ℝ) := by
    have h1 := log_add_one_le_harmonic n
    have h2 : Real.log n ≤ Real.log ↑(n + 1) :=
      Real.log_le_log hn0 (by push_cast; linarith)
    have h3 : (1 : ℝ) ≤ harmonic n := by rw [l] at hl1; linarith
    nlinarith
  obtain ⟨x, hx1, hx2, hxLA, hxV⟩ := exists_gap r n
  refine ⟨x, ⟨?_, ?_⟩, hxLA, hxV⟩
  · have hδ := delta_le n hn1
    have key := ineq_low hu1 hlv1 hl0 hr1 hc hKw h24 hn0 hδ
    have hW := hlown.1
    rw [E, errU] at hW
    change (r : ℝ) * ((u n ^ 2 / 2 + u n * lv n) / l n) - K₂ * (u n * lw n / l n) ≤ W r n at hW
    linarith
  · have key := ineq_hi (w := lw n) (by linarith) hl0 hvu (by linarith) hK₁ (by linarith) hsum hH
    have hW := hupn.1
    rw [E, errU] at hW
    change W r n ≤ r * ((u n ^ 2 / 2 + u n * lv n) / l n) + K₁ * (u n * lw n / l n) at hW
    linarith

/-- **Assertion (c).** For `c > 0`: every admissible point of `[c u²/l, r H_n − c u²/l]` lies
in `V_r(n)` for all large `n` if and only if `c > r/2`. -/
theorem threshold_of (hcov : CoverProp) (r : ℕ) (hr : 1 ≤ r) (hcomp : CompletionProp r) (c : ℝ)
    (hc : 0 < c) :
    (∀ᶠ n in atTop, ∀ x ∈ Set.Icc (c * u n ^ 2 / l n) ((r : ℝ) * (harmonic n : ℝ) - c * u n ^ 2 / l n),
        LocallyAdmissible r n x → x ∈ V r n) ↔ (r : ℝ) / 2 < c := by
  constructor
  · intro hP
    by_contra hlt
    push Not at hlt
    obtain ⟨n, hPn, x, hx, hxLA, hxV⟩ := (hP.and (eventually_gap hcov r hr hc hlt)).exists
    exact hxV (hPn x hx hxLA)
  · intro hlt
    obtain ⟨C, hC, hev⟩ := hcomp
    filter_upwards [hev, eventually_W_add_eta hcov r hr hC hlt] with n hn hWn
    intro x hx hxLA
    exact mem_V_of_window hn hWn hxLA hx.1 hx.2

end HarmonicDigitSumsGaussianEdgeAndThreshold
