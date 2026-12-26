/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import HarmonicDigitSumsGaussianEdgeAndThreshold.BoundsLower
public import HarmonicDigitSumsGaussianEdgeAndThreshold.ClassesC

/-!
# Lemma 5.1: the variance of the uniform distribution on `V_r(m)`

Work at height `m` and put `A = r H_m / 2`. Every element of `V_r(m)` is an admissible
point of `[0, 2A]`, so by (4.5) `|V_r(m)| ≤ T (2A/δ_m + 1)` where `T` is `|𝒯_m|`
times the number of small residue choices. Every admissible point of `[W_m + η_m, A/2]` lies in `V_r(m)` by
Proposition 4.1, so `|V_r(m) ∩ [0, A/2]| ≥ T ((A/2 − W_m − η_m)/δ_m − 1)`; the same holds
for `[3A/2, 2A]` by the reflection `v ↦ 2A − v`. When `W_m + η_m + δ_m ≤ A/4` this gives a
proportion at least `1/6` at distance `≥ A/2` from `A`, and `𝒱_r(m) ≥ A²/24 = r² H_m²/96`.
-/

@[expose] public section

namespace HarmonicDigitSumsGaussianEdgeAndThreshold

open Finset Filter Topology
open scoped Classical

/-- Lemma 5.1 at height `m`, assuming completion there with slack `η ≥ 0`,
`A = r H_m / 2 > 0` and `W_m + η + δ_m ≤ A/4`, where `δ_m = R/L`. -/
theorem VarV_ge_at {r m : ℕ} {η : ℝ} (hη : 0 ≤ η)
    (hcomp : ∀ b : ℤ, AdmNum r m b →
      Dnum r m b + η ≤ (b : ℝ) / (Nat.lcmUpto m : ℝ) →
      (b : ℝ) / (Nat.lcmUpto m : ℝ) ≤ (r : ℝ) * (harmonic m : ℝ) / 2 →
      (b : ℝ) / (Nat.lcmUpto m : ℝ) ∈ V r m)
    (hA : 0 < (r : ℝ) * (harmonic m : ℝ) / 2)
    (hW : W r m + η + (primorial m : ℝ) / (Nat.lcmUpto m : ℝ) ≤ (r : ℝ) * (harmonic m : ℝ) / 2 / 4) :
    ((r : ℝ) * (harmonic m : ℝ) / 2) ^ 2 / 24 ≤ VarV r m := by
  set A := (r : ℝ) * (harmonic m : ℝ) / 2 with hAdef
  set L := (Nat.lcmUpto m : ℝ) with hL
  set R := (primorial m : ℝ) with hR
  have hL0 : 0 < L := lcm_pos_real m
  have hR0 : 0 < R := by rw [hR]; exact_mod_cast primorial_pos m
  set δ := R / L with hδ
  have hδ0 : 0 < δ := div_pos hR0 hL0
  have hW0 : 0 ≤ W r m := by
    obtain ⟨t, ht⟩ := Finset.card_pos.1 (card_TF_pos r m)
    refine le_trans ?_ (X_le_W ht)
    rw [X]; refine Finset.sum_nonneg fun p hp => div_nonneg ?_ (Nat.cast_nonneg _)
    exact d_nonneg_SF ((mem_boxF.1 ht p).1 hp)
  set Vf := (V_finite r m).toFinset with hVf
  have hcw1 := count_window r m (fun _ => True) (W r m + η) (A / 2) (by linarith)
    (Set.Icc (W r m + η) (A / 2)) Set.Ioo_subset_Icc_self le_rfl
  have hcw2 := count_window r m (fun _ => True) 0 (2 * A) (by linarith)
    (Set.Icc 0 (2 * A)) Set.Ioo_subset_Icc_self le_rfl
  have hfin2 := hcw2.1
  obtain ⟨T, hT0, hlow, hup⟩ : ∃ T : ℝ, 0 < T ∧
      T * ((A / 2 - (W r m + η)) * L / R - 1) ≤
        (windowSet r m (fun _ => True) (Set.Icc (W r m + η) (A / 2))).ncard ∧
      ((windowSet r m (fun _ => True) (Set.Icc 0 (2 * A))).ncard : ℝ) ≤
        T * ((2 * A - 0) * L / R + 1) := by
    refine ⟨_, ?_, hcw1.2.1, hcw2.2.2⟩
    obtain ⟨t, ht⟩ := Finset.card_pos.1 (card_TF_pos r m)
    refine Nat.cast_pos.2 (Nat.mul_pos (Nsmall_pos r m) (Finset.card_pos.2 ⟨t, ?_⟩))
    simpa using ht
  set Vlow := Vf.filter (fun v => v ≤ A / 2)
  have hsub1 : windowSet r m (fun _ => True) (Set.Icc (W r m + η) (A / 2)) ⊆ (Vlow : Set ℝ) := by
    rintro x ⟨hxI, b, rfl, hb, -⟩
    simp only [Vlow, Finset.coe_filter, Set.mem_ofPred_eq, hVf, Set.Finite.mem_toFinset]
    refine ⟨hcomp b hb ?_ ?_, hxI.2⟩
    · have := X_le_W (largeTuple_mem_TF hb)
      rw [X_largeTuple] at this; linarith [hxI.1]
    · have := hxI.2; linarith
  have hlow' : T * ((A / 2 - (W r m + η)) * L / R - 1) ≤ Vlow.card := by
    refine hlow.trans ?_
    rw [← Set.ncard_coe_finset]
    exact_mod_cast Set.ncard_le_ncard hsub1 (Finset.finite_toSet _)
  -- the upper window
  have hsub2 : (Vf : Set ℝ) ⊆ windowSet r m (fun _ => True) (Set.Icc 0 (2 * A)) := by
    intro x hx
    rw [Finset.mem_coe, hVf, Set.Finite.mem_toFinset] at hx
    obtain ⟨b, hbx, -⟩ := locallyAdmissible_of_mem_V hx
    have hb : AdmNum r m b := by
      have := locallyAdmissible_of_mem_V hx
      rw [hbx] at this; exact locallyAdmissible_div_iff.1 this
    have hI := V_subset_Icc hx
    refine ⟨⟨hI.1, by rw [hAdef]; linarith [hI.2]⟩, b, hbx, hb, trivial⟩
  have hup' : (Vf.card : ℝ) ≤ T * ((2 * A - 0) * L / R + 1) := by
    refine le_trans ?_ hup
    rw [← Set.ncard_coe_finset]
    exact_mod_cast Set.ncard_le_ncard hsub2 hfin2
  -- the reflected window
  set Vhigh := Vf.filter (fun v => 3 * A / 2 ≤ v)
  have hrefl : Vhigh.card = Vlow.card := by
    refine Finset.card_nbij' (fun v => 2 * A - v) (fun v => 2 * A - v) ?_ ?_ ?_ ?_
    · intro v hv
      simp only [Vhigh, Vlow, Finset.coe_filter, Set.mem_ofPred_eq, hVf,
        Set.Finite.mem_toFinset] at hv ⊢
      refine ⟨?_, by linarith [hv.2]⟩
      have := mem_V_reflect hv.1
      rw [hAdef] at *; convert this using 1; ring
    · intro v hv
      simp only [Vhigh, Vlow, Finset.coe_filter, Set.mem_ofPred_eq, hVf,
        Set.Finite.mem_toFinset] at hv ⊢
      refine ⟨?_, by linarith [hv.2]⟩
      have := mem_V_reflect hv.1
      rw [hAdef] at *; convert this using 1; ring
    · intro v _; simp
    · intro v _; simp
  have hdisj : Disjoint Vlow Vhigh := by
    exact Finset.disjoint_filter.2 fun v _ h1 h2 => by linarith
  -- the sum of squares
  have hsq : 2 * (Vlow.card : ℝ) * (A / 2) ^ 2 ≤ ∑ v ∈ Vf, (v - A) ^ 2 := by
    have hU : Vlow ∪ Vhigh ⊆ Vf := Finset.union_subset (Finset.filter_subset _ _)
      (Finset.filter_subset _ _)
    calc 2 * (Vlow.card : ℝ) * (A / 2) ^ 2
        = ∑ _v ∈ Vlow, (A / 2) ^ 2 + ∑ _v ∈ Vhigh, (A / 2) ^ 2 := by
          rw [Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, hrefl]; ring
      _ ≤ ∑ v ∈ Vlow, (v - A) ^ 2 + ∑ v ∈ Vhigh, (v - A) ^ 2 := by
          refine add_le_add (Finset.sum_le_sum fun v hv => ?_) (Finset.sum_le_sum fun v hv => ?_)
          · have := (Finset.mem_filter.1 hv).2
            rw [show (v - A) ^ 2 = (A - v) ^ 2 by ring]
            exact pow_le_pow_left₀ (by linarith) (by linarith) 2
          · have := (Finset.mem_filter.1 hv).2
            exact pow_le_pow_left₀ (by linarith) (by linarith) 2
      _ = ∑ v ∈ Vlow ∪ Vhigh, (v - A) ^ 2 := (Finset.sum_union hdisj).symm
      _ ≤ ∑ v ∈ Vf, (v - A) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hU fun _ _ _ => sq_nonneg _
  -- `12 |V_low| ≥ |V|`
  have hratio : (Vf.card : ℝ) ≤ 12 * Vlow.card := by
    have e1 : T * ((A / 2 - (W r m + η)) * L / R - 1) = T * (A / 2 - W r m - η - δ) / δ := by
      rw [hδ]; field_simp; ring
    have e2 : T * ((2 * A - 0) * L / R + 1) = T * (2 * A + δ) / δ := by
      rw [hδ]; field_simp; ring
    rw [e1] at hlow'; rw [e2] at hup'
    have h1 : T * (A / 4) / δ ≤ T * (A / 2 - W r m - η - δ) / δ := by
      gcongr; linarith
    have h2 : T * (2 * A + δ) / δ ≤ T * (3 * A) / δ := by
      gcongr; linarith [hδ0, hW0, hη]
    have : T * (3 * A) / δ = 12 * (T * (A / 4) / δ) := by ring
    linarith
  have hVpos : (0 : ℝ) < Vf.card := by
    have : (0 : ℝ) ∈ Vf := by
      rw [hVf, Set.Finite.mem_toFinset, V_eq_VA]; exact zero_mem_VA r _
    exact_mod_cast Finset.card_pos.2 ⟨0, this⟩
  rw [VarV, ← hAdef, Set.ncard_eq_toFinset_card _ (V_finite r m), ← hVf,
    le_div_iff₀ hVpos]
  nlinarith

end HarmonicDigitSumsGaussianEdgeAndThreshold
