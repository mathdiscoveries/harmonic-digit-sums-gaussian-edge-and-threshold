/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import HarmonicDigitSumsGaussianEdgeAndThreshold.Necessity

/-!
# Part (e): signed harmonic sums

With `ε_k = a_k − 1`, the signed sums `∑_{k ≤ n} ε_k / k` with `ε_k ∈ {−1, 0, 1}` are exactly the
digit sums `∑_{k ≤ n} a_k / k` with `a_k ∈ {0, 1, 2}`, shifted by `−H_n`. The translation
`y ↦ y + H_n` is a bijection of the reals that carries the signed sumset onto `V_2(n)`, the
signed-admissible points onto the admissible points for `r = 2`, and windows centred at
`μ + zσ − H_n` onto windows centred at `μ + zσ`. So assertions (b), (c), (d) for `r = 2`
transfer to the signed sums.
-/

@[expose] public section

namespace HarmonicDigitSumsGaussianEdgeAndThreshold

open Finset Filter Asymptotics Topology
open scoped Classical

/-- Part (e), the identity of sets: `{∑ ε_k / k : ε_k ∈ {−1, 0, 1}} = V_2(n) − H_n`, through the
digits `a_k = ε_k + 1`. -/
theorem signedSumset_eq_of (n : ℕ) :
    signedSumset n = (fun x => x - (harmonic n : ℝ)) '' V 2 n := by
  ext y
  constructor
  · rintro ⟨ε, hε, rfl⟩
    refine ⟨digitSum n (fun k => (ε k + 1).toNat), ⟨fun k => (ε k + 1).toNat, fun k => ?_, rfl⟩, ?_⟩
    · have := (hε k).2; show (ε k + 1).toNat ≤ 2; omega
    · simp only [digitSum]
      rw [harmonic_eq_sum_Icc, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      have h1 : (((ε k + 1).toNat : ℕ) : ℝ) = (ε k : ℝ) + 1 := by
        have h0 : 0 ≤ ε k + 1 := by have := (hε k).1; omega
        have : (((ε k + 1).toNat : ℕ) : ℤ) = ε k + 1 := Int.toNat_of_nonneg h0
        exact_mod_cast this
      rw [h1]; ring
  · rintro ⟨x, ⟨a, ha, rfl⟩, rfl⟩
    refine ⟨fun k => (a k : ℤ) - 1, fun k => ⟨by show -1 ≤ (a k : ℤ) - 1; omega, by
      show (a k : ℤ) - 1 ≤ 1; have := ha k; omega⟩, ?_⟩
    simp only [digitSum]
    rw [harmonic_eq_sum_Icc, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    push_cast; ring

/-- Part (e): `y` is a signed sum exactly when `y + H_n ∈ V_2(n)`. -/
theorem mem_signedSumset_iff {n : ℕ} {y : ℝ} :
    y ∈ signedSumset n ↔ y + (harmonic n : ℝ) ∈ V 2 n := by
  rw [signedSumset_eq_of]
  constructor
  · rintro ⟨x, hx, rfl⟩; simpa using hx
  · intro h; exact ⟨_, h, by ring⟩

/-- Part (e): the translation `y ↦ y + H_n` carries the signed proportion of `I` to the
proportion, for `r = 2`, of the translated set. -/
theorem signedProportion_eq (n : ℕ) (I : Set ℝ) :
    signedProportion n I = proportion 2 n ((fun y => y + (harmonic n : ℝ)) '' I) := by
  have hinj : Function.Injective (fun y : ℝ => y + (harmonic n : ℝ)) := add_left_injective _
  have e1 : {x | x ∈ (fun y => y + (harmonic n : ℝ)) '' I ∧ LocallyAdmissible 2 n x ∧ x ∈ V 2 n} =
      (fun y => y + (harmonic n : ℝ)) ''
        {y | y ∈ I ∧ SignedLocallyAdmissible n y ∧ y ∈ signedSumset n} := by
    ext x
    simp only [Set.mem_image, Set.mem_ofPred_eq, SignedLocallyAdmissible, mem_signedSumset_iff]
    constructor
    · rintro ⟨⟨y, hy, rfl⟩, h1, h2⟩; exact ⟨y, ⟨hy, h1, h2⟩, rfl⟩
    · rintro ⟨y, ⟨hy, h1, h2⟩, rfl⟩; exact ⟨⟨y, hy, rfl⟩, h1, h2⟩
  have e2 : {x | x ∈ (fun y => y + (harmonic n : ℝ)) '' I ∧ LocallyAdmissible 2 n x} =
      (fun y => y + (harmonic n : ℝ)) '' {y | y ∈ I ∧ SignedLocallyAdmissible n y} := by
    ext x
    simp only [Set.mem_image, Set.mem_ofPred_eq, SignedLocallyAdmissible]
    constructor
    · rintro ⟨⟨y, hy, rfl⟩, h1⟩; exact ⟨y, ⟨hy, h1⟩, rfl⟩
    · rintro ⟨y, ⟨hy, h1⟩, rfl⟩; exact ⟨⟨y, hy, rfl⟩, h1⟩
  rw [signedProportion, proportion, e1, e2, Set.ncard_image_of_injective _ hinj,
    Set.ncard_image_of_injective _ hinj]

/-- Part (e), (ii) at one `n`: the edge statement for the signed sums on
`[a − H_n, H_n − a]` is the edge statement for `r = 2` on `[a, 2 H_n − a]`. -/
theorem signed_edge_iff (n : ℕ) (a : ℝ) :
    (∀ y ∈ Set.Icc (a - (harmonic n : ℝ)) ((harmonic n : ℝ) - a),
        SignedLocallyAdmissible n y → y ∈ signedSumset n) ↔
      (∀ x ∈ Set.Icc a (((2 : ℕ) : ℝ) * (harmonic n : ℝ) - a),
        LocallyAdmissible 2 n x → x ∈ V 2 n) := by
  push_cast
  constructor
  · intro h x hx hla
    have hy : x - (harmonic n : ℝ) ∈ Set.Icc (a - (harmonic n : ℝ)) ((harmonic n : ℝ) - a) :=
      ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have := h _ hy (by simpa [SignedLocallyAdmissible] using hla)
    simpa using mem_signedSumset_iff.1 this
  · intro h y hy hla
    rw [mem_signedSumset_iff]
    exact h _ ⟨by linarith [hy.1], by linarith [hy.2]⟩ hla

/-- Part (e): the signed sumset has as many points as `V_2(n)`. -/
theorem ncard_signedSumset (n : ℕ) : (signedSumset n).ncard = (V 2 n).ncard := by
  rw [signedSumset_eq_of]
  exact Set.ncard_image_of_injective _ (sub_left_injective)

/-- Part (e): the window limit of (b), and (c) and (d), for `r = 2`, translated by `−H_n`. The
hypotheses are, at `r = 2`, the limit in the second part of `gaussian_edge` (without its
statement that the windows hold admissible points), `threshold` and `count`. `signed_transfer`
in `Main` adds that the translated windows hold admissible points. -/
theorem signed_transfer_of
    (hG : ∀ (z : ℝ) (h : ℕ → ℝ) (I : ℕ → Set ℝ),
      Tendsto (fun n => h n / sigma 2 n) atTop (𝓝 0) →
      Tendsto (fun n => h n * (Nat.lcmUpto n : ℝ) / (primorial n : ℝ)) atTop atTop →
      (∀ n, Set.Ioo (mu 2 n + z * sigma 2 n - h n / 2) (mu 2 n + z * sigma 2 n + h n / 2) ⊆ I n ∧
        I n ⊆ Set.Icc (mu 2 n + z * sigma 2 n - h n / 2) (mu 2 n + z * sigma 2 n + h n / 2)) →
      Tendsto (fun n => proportion 2 n (I n)) atTop (𝓝 (Phi z)))
    (hT : ∀ c : ℝ, 0 < c →
      ((∀ᶠ n in atTop, ∀ x ∈ Set.Icc (c * u n ^ 2 / l n)
            (((2 : ℕ) : ℝ) * (harmonic n : ℝ) - c * u n ^ 2 / l n),
          LocallyAdmissible 2 n x → x ∈ V 2 n) ↔ ((2 : ℕ) : ℝ) / 2 < c))
    (hC : (fun n : ℕ => ((V 2 n).ncard : ℝ) / (K 2 n : ℝ) -
        (((2 : ℕ) : ℝ) * (harmonic n : ℝ) - 2 * mu 2 n))
      =O[atTop] (fun n : ℕ => u n ^ (5 / 4 : ℝ) / Real.sqrt n)) :
    (∀ (z : ℝ) (h : ℕ → ℝ) (I : ℕ → Set ℝ),
      Tendsto (fun n => h n / sigma 2 n) atTop (𝓝 0) →
      Tendsto (fun n => h n * (Nat.lcmUpto n : ℝ) / (primorial n : ℝ)) atTop atTop →
      (∀ n, Set.Ioo (mu 2 n + z * sigma 2 n - (harmonic n : ℝ) - h n / 2)
            (mu 2 n + z * sigma 2 n - (harmonic n : ℝ) + h n / 2) ⊆ I n ∧
        I n ⊆ Set.Icc (mu 2 n + z * sigma 2 n - (harmonic n : ℝ) - h n / 2)
            (mu 2 n + z * sigma 2 n - (harmonic n : ℝ) + h n / 2)) →
      Tendsto (fun n => signedProportion n (I n)) atTop (𝓝 (Phi z))) ∧
    (∀ c : ℝ, 0 < c →
      ((∀ᶠ n in atTop, ∀ y ∈ Set.Icc (c * u n ^ 2 / l n - (harmonic n : ℝ))
            ((harmonic n : ℝ) - c * u n ^ 2 / l n),
          SignedLocallyAdmissible n y → y ∈ signedSumset n) ↔ 1 < c)) ∧
    (fun n : ℕ => ((signedSumset n).ncard : ℝ) / (K 2 n : ℝ) - (2 * (harmonic n : ℝ) - 2 * mu 2 n))
      =O[atTop] (fun n : ℕ => u n ^ (5 / 4 : ℝ) / Real.sqrt n) := by
  refine ⟨?_, ?_, ?_⟩
  · intro z h I h1 h2 hI
    have := hG z h (fun n => (fun y => y + (harmonic n : ℝ)) '' I n) h1 h2 fun n => by
      refine ⟨fun x hx => ⟨x - (harmonic n : ℝ), (hI n).1 ⟨by linarith [hx.1], by linarith [hx.2]⟩,
        by ring⟩, ?_⟩
      rintro x ⟨y, hy, rfl⟩
      have := (hI n).2 hy
      exact ⟨by linarith [this.1], by linarith [this.2]⟩
    simpa only [signedProportion_eq] using this
  · intro c hc
    have h2 : ((2 : ℕ) : ℝ) / 2 < c ↔ 1 < c := by norm_num
    exact (eventually_congr (Eventually.of_forall fun n => signed_edge_iff n _)).trans
      ((hT c hc).trans h2)
  · refine hC.congr_left fun n => ?_
    rw [ncard_signedSumset]; push_cast; ring

end HarmonicDigitSumsGaussianEdgeAndThreshold
