/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import HarmonicDigitSumsGaussianEdgeAndThreshold.BoundsAsymp
public import HarmonicDigitSumsGaussianEdgeAndThreshold.PrimeSumsB

/-!
# The main term `(log Z)² / (2l) = E + O(u log log u / l)`

Steps 4c and 6a apply (3.5) with `Z = F` and with `Z = ⌊l u / (log u)²⌋`; in both cases
`L = log n − log ⌊n/Z⌋` is `u + log u + O(log log u)`. This module turns (3.5) into
`∑_{y<p≤n} H_{⌊n/p⌋} / p = E + O(u log log u / l)` for any such `L`. The
count term `π(y) · 4F / n` of (4b) is bounded in `BoundsW`.
-/

@[expose] public section

namespace HarmonicDigitSumsGaussianEdgeAndThreshold

open Finset Filter Topology

/-- The error unit `u · log log u / l` of assertion (a). -/
noncomputable def errU (n : ℕ) : ℝ := u n * lw n / l n

/-- The prime sum `∑_{y<p≤n} H_{⌊n/p⌋} / p` of (3.5). -/
noncomputable def MS (y n : ℕ) : ℝ := ∑ p ∈ primesIoc y n, (harmonic (n / p) : ℝ) / p

/-- (3.5) gives `|MS − E| ≤ K · u log log u / l` once `|L − u − log u| ≤ A log log u`,
with `K` depending only on `A` and the constant of (3.5). -/
theorem MS_near_E {n y : ℕ} {A Cms : ℝ} (hA : 0 ≤ A) (hCms : 0 ≤ Cms)
    (h35 : |MS y n - (l n - Real.log y) ^ 2 / (2 * l n)| ≤
      Cms * ((l n - Real.log y) ^ 3 / l n ^ 2 + (l n - Real.log y + 1) / l n))
    (hsc : 1 ≤ lw n ∧ lw n ≤ lv n ∧ lv n ≤ u n ∧ 1 ≤ lv n ∧ 1 ≤ u n ∧ u n ≤ l n ∧ 1 ≤ l n ∧
      (2 : ℕ) ≤ n) (hul : u n ^ 2 ≤ l n)
    (hL : |(l n - Real.log y) - u n - lv n| ≤ A * lw n) (hL0 : 0 ≤ l n - Real.log y) :
    |MS y n - E n| ≤ ((4 + 4 * A + A ^ 2) / 2 + Cms * ((2 + A) ^ 3 + 3 + A)) * errU n := by
  obtain ⟨hw1, hwv, hvu, hv1, hu1, hul', hl1, hn2⟩ := hsc
  set L := l n - Real.log y with hLdef
  have hl0 : 0 < l n := by linarith
  have hE : E n = (u n ^ 2 + 2 * u n * lv n) / (2 * l n) := by
    rw [E, lv]; field_simp
  have hsq := sq_expand (L := L) (uu := u n) (v := lv n) (w := lw n) (A := A) hu1 rfl
    (by linarith) hvu hw1 (by linarith) hA hL
  set K := 4 + 4 * A + A ^ 2
  have hLle : L ≤ (2 + A) * u n := by
    have := (abs_le.1 hL).2; nlinarith
  have hmain : |L ^ 2 / (2 * l n) - E n| ≤ K / 2 * errU n := by
    rw [hE, ← sub_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * l n), errU]
    rw [div_le_iff₀ (by positivity)]
    calc |L ^ 2 - (u n ^ 2 + 2 * u n * lv n)| ≤ K * (u n * lw n) := hsq
      _ = K / 2 * (u n * lw n / l n) * (2 * l n) := by field_simp
  have hcube : L ^ 3 / l n ^ 2 ≤ (2 + A) ^ 3 * errU n := by
    rw [errU, div_le_iff₀ (by positivity)]
    have h1 : L ^ 3 ≤ ((2 + A) * u n) ^ 3 := pow_le_pow_left₀ hL0 hLle 3
    have h2 : u n ^ 3 ≤ u n * lw n * l n := by
      have e1 : u n ^ 3 = u n * u n ^ 2 := by ring
      have e2 : u n * u n ^ 2 ≤ u n * l n := mul_le_mul_of_nonneg_left hul (by linarith)
      have e3 : 0 ≤ (lw n - 1) * (u n * l n) := mul_nonneg (by linarith) (by positivity)
      nlinarith
    calc L ^ 3 ≤ ((2 + A) * u n) ^ 3 := h1
      _ = (2 + A) ^ 3 * u n ^ 3 := by ring
      _ ≤ (2 + A) ^ 3 * (u n * lw n * l n) := by gcongr
      _ = (2 + A) ^ 3 * (u n * lw n / l n) * l n ^ 2 := by field_simp
  have hlin : (L + 1) / l n ≤ (3 + A) * errU n := by
    rw [errU, mul_div_assoc', div_le_div_iff_of_pos_right hl0]
    nlinarith
  calc |MS y n - E n| ≤ |MS y n - L ^ 2 / (2 * l n)| + |L ^ 2 / (2 * l n) - E n| :=
        abs_sub_le _ _ _
    _ ≤ Cms * ((2 + A) ^ 3 * errU n + (3 + A) * errU n) + K / 2 * errU n := by
        gcongr
        exact h35.trans (by gcongr)
    _ = (K / 2 + Cms * ((2 + A) ^ 3 + 3 + A)) * errU n := by ring

end HarmonicDigitSumsGaussianEdgeAndThreshold
