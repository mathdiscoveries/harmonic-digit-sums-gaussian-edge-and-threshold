/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import HarmonicDigitSumsGaussianEdgeAndThreshold.BoundsUpper

/-!
# Step 4b: every residue is a digit residue at the primes `√n < p ≤ n/F`

The dilated cover of Step 4b gives, for every residue `s`, a digit vector with residue `s`;
so `S_p = ℤ/p` for these primes.
-/

@[expose] public section

namespace HarmonicDigitSumsGaussianEdgeAndThreshold

open Finset

/-- Step 4b: a set `B` with `∑_{b ∈ B} b⁻¹ ≡ T s (mod p)` and `T b ≤ m_p` gives the digit
vector with digit `1` at the indices `T b`, of residue `s`; so `s ∈ S_p`. -/
theorem mem_S_of_cover {r n p : ℕ} (hr : 1 ≤ r) (hp : p.Prime) {T : ℕ} (hT1 : 1 ≤ T)
    (hTp : T < p) {B : Finset ℕ} (hB : ∀ b ∈ B, 1 ≤ b ∧ T * b ≤ mp n p) (s : ZMod p)
    (hres : ∑ b ∈ B, ((b : ℕ) : ZMod p)⁻¹ = (T : ZMod p) * s) : s ∈ S r n p := by
  haveI := Fact.mk hp
  set A := B.image (fun b => T * b) with hA
  have hinj : Set.InjOn (fun b => T * b) B := fun x _ y _ h =>
    Nat.eq_of_mul_eq_mul_left (by omega) h
  have hAsub : A ⊆ Icc 1 (mp n p) := by
    intro j hj
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hj
    have := hB b hb
    simp only [Finset.mem_Icc]
    exact ⟨Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega)), this.2⟩
  let a : ℕ → ℕ := fun j => if j ∈ A then 1 else 0
  have ha : ∀ j, a j ≤ r := fun j => by simp only [a]; split_ifs <;> omega
  have hT0 : (T : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun h => by have := Nat.le_of_dvd (by omega) h; omega
  refine ⟨a, ha, ?_⟩
  rw [digitResidue, ← Finset.sum_subset hAsub (fun j _ hj => by simp [a, hj])]
  rw [Finset.sum_congr rfl (fun j hj => by simp [a, hj] :
    ∀ j ∈ A, ((a j : ℕ) : ZMod p) * (j : ZMod p)⁻¹ = (j : ZMod p)⁻¹)]
  rw [hA, Finset.sum_image hinj]
  calc ∑ b ∈ B, (((T * b : ℕ) : ℕ) : ZMod p)⁻¹
      = (T : ZMod p)⁻¹ * ∑ b ∈ B, ((b : ℕ) : ZMod p)⁻¹ := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun b _ => by push_cast; rw [mul_inv]
    _ = s := by rw [hres, ← mul_assoc, inv_mul_cancel₀ hT0, one_mul]

/-- Step 4b: `S_p = ℤ/p` for every prime `√n < p ≤ n/F`, given covers of height `F`. -/
theorem S_eq_univ_of_dilate {r n : ℕ} (hr : 1 ≤ r) {F : ℕ} (hF : 1 ≤ F) (hcov : CoverAt n F)
    {p : ℕ} (hp : p ∈ largePrimes n) (hpy : p ≤ n / F) : S r n p = Set.univ := by
  obtain ⟨hpp, hpn, hn2⟩ := mem_largePrimes.1 hp
  have hm : mp n p = n / p := mp_eq_div hpp hpn hn2
  have hpF : p * F ≤ n := (Nat.le_div_iff_mul_le (by omega)).1 hpy
  have hFm : F ≤ mp n p := by
    rw [hm]; exact (Nat.le_div_iff_mul_le hpp.pos).2 (by rw [mul_comm]; exact hpF)
  have hT1 : 1 ≤ mp n p / F := (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
  have hmp : mp n p < p := by
    rw [hm]; exact (Nat.div_lt_iff_lt_mul hpp.pos).2 (by nlinarith)
  have hTp : mp n p / F < p := lt_of_le_of_lt (Nat.div_le_self _ _) hmp
  refine Set.eq_univ_of_forall fun s => ?_
  obtain ⟨B, hB, hres, -⟩ := hcov p hpp hpn (((mp n p / F : ℕ) : ZMod p) * s)
  have hB' : ∀ b ∈ B, 1 ≤ b ∧ (mp n p / F) * b ≤ mp n p := fun b hb =>
    ⟨(hB b hb).1, (Nat.mul_le_mul_left _ (hB b hb).2).trans (Nat.div_mul_le_self _ _)⟩
  exact mem_S_of_cover hr hpp hT1 hTp hB' s hres

end HarmonicDigitSumsGaussianEdgeAndThreshold
