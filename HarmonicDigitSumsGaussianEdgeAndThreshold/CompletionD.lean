/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import HarmonicDigitSumsGaussianEdgeAndThreshold.CompletionC

/-!
# Completion, part D: Proposition 4.1 at a fixed cut-off

`completion_det` is Proposition 4.1 for one cut-off `n` and one cover height `F`, with the
two asymptotic inputs of the written proof made hypotheses: the total cost of the levels
is at most `η ≤ 2/3` (3c), and `w(G) ≥ H_n / 2` (3a). Lean assigns digits on disjoint sets,
starting with the blocks `N_p` and the reservoir `G`, then processing odd primes in decreasing
order and their levels in decreasing order within each prime, before the binary finish.
-/

@[expose] public section

namespace HarmonicDigitSumsGaussianEdgeAndThreshold

open Finset

/-- `s_p` is additive, so it commutes with finite sums. -/
theorem sres_sum {n p : ℕ} {ι : Type*} (s : Finset ι) (f : ι → ℤ) :
    sres n p (∑ i ∈ s, f i) = ∑ i ∈ s, sres n p (f i) := by
  unfold sres; rw [Int.cast_sum, Finset.sum_mul]

/-- Step 1e: for `√n < p ≤ n` the block `N_p` is `Q_p · [1, m_p]`. -/
theorem blockN_eq {n p : ℕ} (hp : p ∈ largePrimes n) :
    blockN n p = (Icc 1 (mp n p)).image (fun j => Qp n p * j) := by
  obtain ⟨hpp, hpn, hp2⟩ := mem_largePrimes.1 hp
  rw [blockN, mp_eq_div hpp hpn hp2, Qp_eq_self hpp hpn hp2]

/-- Proposition 4.1 at a fixed cut-off: if covers of height `F` exist at every odd prime
`p ≤ √n`, `1 ≤ r`, `4 ≤ n`, `1 ≤ F`, `F² ≤ n`, the level costs total at most `η ≤ 2/3`, and
`w(G) ≥ H_n / 2`, then every admissible `x = b / L_n` with
`D(x) + η ≤ x ≤ r H_n / 2` lies in `V_r(n)`. -/
theorem completion_det {r n F : ℕ} (hr : 1 ≤ r) (hn : 4 ≤ n) (hF : 1 ≤ F) (hF2 : F ^ 2 ≤ n)
    (hcov : ∀ p ∈ smallOdd n, CoverAtB F p) {η : ℝ} (hcost : costUpTo r n F n ≤ η)
    (hη : η ≤ 2 / 3) (hG : (harmonic n : ℝ) / 2 ≤ ∑ k ∈ Gset n F, (1 : ℝ) / k)
    (b : ℤ) (hb : AdmNum r n b)
    (h1 : Dnum r n b + η ≤ (b : ℝ) / (Nat.lcmUpto n : ℝ))
    (h2 : (b : ℝ) / (Nat.lcmUpto n : ℝ) ≤ (r : ℝ) * (harmonic n : ℝ) / 2) :
    (b : ℝ) / (Nat.lcmUpto n : ℝ) ∈ V r n := by
  classical
  set L := (Nat.lcmUpto n : ℝ) with hLdef
  have hL : L ≠ 0 := by rw [hLdef]; exact_mod_cast Nat.lcmUpto_ne_zero n
  /- Step 1e: the local vector has residue `s_p(x)` and sum `d_p(s_p(x))`.
  Its contribution on `N_p` is `d_p(s_p(x))/p`. -/
  have hex : ∀ p, ∃ α : ℕ → ℕ, p ∈ largePrimes n → (∀ j, α j ≤ r) ∧
      digitResidue p (mp n p) α = sres n p b ∧ digitSum (mp n p) α = d r n p (sres n p b) := by
    intro p
    by_cases hp : p ∈ largePrimes n
    · obtain ⟨hpp, hpn, -⟩ := mem_largePrimes.1 hp
      obtain ⟨α, hα, hres, hsum⟩ := d_mem (hb p hpp hpn)
      exact ⟨α, fun _ => ⟨hα, hres, hsum⟩⟩
    · exact ⟨fun _ => 0, fun h => absurd h hp⟩
  choose α hα using hex
  set a' : ℕ → ℕ → ℕ := fun p => blockDigits (Qp n p) (mp n p) (α p) with ha'
  set N : ℕ → ℤ := fun p => numerN n (a' p) with hN
  set ND : ℤ := ∑ p ∈ largePrimes n, N p with hND
  have hQpos : ∀ p ∈ largePrimes n, 0 < Qp n p := fun p hp =>
    Qp_pos (mem_largePrimes.1 hp).1
  have hQm : ∀ p, Qp n p * mp n p ≤ n := fun p => Nat.mul_div_le n _
  have hyp : ∀ p ∈ largePrimes n, digitSum n (a' p) = d r n p (sres n p b) / p := by
    intro p hp
    obtain ⟨hpp, hpn, hp2⟩ := mem_largePrimes.1 hp
    rw [ha', digitSum_blockDigits (hQpos p hp) (hQm p), (hα p hp).2.2, Qp_eq_self hpp hpn hp2]
  have hD : Dnum r n b = (ND : ℝ) / L := by
    rw [Dnum, hND, Int.cast_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [← hyp p hp, digitSum_eq_numerN]
  have hDVA : Dnum r n b ∈ VA r (Nall n) := by
    rw [Dnum]
    refine VA_sum _ _ (fun p hp q hq hpq => blockN_disjoint hp hq hpq) _ fun p hp => ?_
    rw [← hyp p hp]
    refine ⟨a' p, blockDigits_le (hα p hp).1, ?_⟩
    rw [digitSum, ← Finset.sum_subset (blockN_subset (mem_largePrimes.1 hp).1.pos)]
    intro k _ hk
    rw [blockN_eq hp] at hk
    simp only [ha']; rw [blockDigits_support (hQpos p hp) _ k hk]; simp
  -- residues of `N_D`
  have hNres_large : ∀ p ∈ largePrimes n, sres n p ND = sres n p b := by
    intro p hp
    obtain ⟨hpp, hpn, hp2⟩ := mem_largePrimes.1 hp
    rw [hND, sres_sum, Finset.sum_eq_single p]
    · rw [hN, sres_numerN hpp, ← (hα p hp).2.1]
      unfold digitResidue
      exact Finset.sum_congr rfl fun j hj => by
        simp only [ha']; rw [blockDigits_mul (hQpos p hp) _ hj]
    · intro q hq hqp
      obtain ⟨hqq, hqn, hq2⟩ := mem_largePrimes.1 hq
      refine sres_numerN_eq_zero hpp (A := blockN n q) (fun k hk => ?_) (fun k hk => ?_)
      · rw [blockN_eq hq] at hk; simp only [ha']; rw [blockDigits_support (hQpos q hq) _ k hk]
      · rw [Qp_eq_self hpp hpn hp2]
        intro hdk
        simp only [blockN, mem_image, mem_Icc] at hk
        obtain ⟨j, ⟨hj1, hj⟩, rfl⟩ := hk
        have hpj : p ∣ j := by
          rcases (Nat.Prime.dvd_mul hpp).1 hdk with h | h
          · exact absurd ((Nat.prime_dvd_prime_iff_eq hpp hqq).1 h) (Ne.symm hqp)
          · exact h
        have h1 := Nat.le_of_dvd (by omega) hpj
        have h2 := (Nat.le_div_iff_mul_le hqq.pos).1 hj
        have h3 : p * q ≤ n := le_trans (Nat.mul_le_mul_right q h1) h2
        have h4 := Nat.mul_lt_mul'' hp2 hq2
        have h5 : (p * q) ^ 2 ≤ n * n := by rw [sq]; exact Nat.mul_le_mul h3 h3
        nlinarith
    · intro h; exact absurd hp h
  have hNres_exc : ∀ p ∈ smallOdd n, n < Qp n p * Fp F p → sres n p ND = 0 := by
    intro p hp hexc
    rw [hND, sres_sum]
    refine Finset.sum_eq_zero fun q hq => ?_
    refine sres_numerN_eq_zero (mem_smallOdd.1 hp).1 (A := blockN n q) (fun k hk => ?_)
      (fun k hk => Nall_not_Qdvd hF2 (Finset.mem_biUnion.2 ⟨q, hq, hk⟩) hp hexc)
    rw [blockN_eq hq] at hk; simp only [ha']; rw [blockDigits_support (hQpos q hq) _ k hk]
  set c₁ : ℤ := b - ND with hc₁
  have hx1 : (c₁ : ℝ) / L = (b : ℝ) / L - Dnum r n b := by
    rw [hD, hc₁]; push_cast; ring
  have hD0 : 0 ≤ Dnum r n b := VA_nonneg hDVA
  /- (3a): the greedy step on `G`. -/
  have hGstep : ∃ yG ∈ VA r (Gset n F), η ≤ (c₁ : ℝ) / L - yG ∧ (c₁ : ℝ) / L - yG ≤ 1 := by
    by_cases hle : (c₁ : ℝ) / L ≤ 1
    · exact ⟨0, zero_mem_VA r _, by rw [sub_zero, hx1]; linarith, by linarith⟩
    · push Not at hle
      have hw : (c₁ : ℝ) / L ≤ r * ∑ k ∈ Gset n F, (1 : ℝ) / k + 1 := by
        have : (r : ℝ) * (harmonic n / 2) ≤ r * ∑ k ∈ Gset n F, (1 : ℝ) / k :=
          mul_le_mul_of_nonneg_left hG (Nat.cast_nonneg r)
        rw [hx1]; nlinarith
      obtain ⟨y, hy, hy1, hy2⟩ := VA_greedy r (Gset n F) (fun k hk => three_le_of_mem_Gset hk)
        _ hle hw
      exact ⟨y, hy, by linarith, hy2⟩
  obtain ⟨yG, hyG, hyG1, hyG2⟩ := hGstep
  obtain ⟨β, hβ, hβs, hyGβ⟩ := VA_num (Gset_subset n F) hyG
  set c₂ : ℤ := c₁ - numerN n β with hc₂
  have hx2 : (c₂ : ℝ) / L = (c₁ : ℝ) / L - yG := by rw [hyGβ, hc₂]; push_cast; ring
  /- (3b), (3d): the levels and the binary finish. -/
  have hlev := levels_claim (r := r) hr hF hF2 hcov n c₂ ?_ ?_ ?_ ?_
  rotate_left
  · intro p' hp' hp'2 hp'n hp'm
    have hlarge : p' ∈ largePrimes n := by
      rcases hp'm with h | h
      · omega
      · exact mem_largePrimes.2 ⟨hp', hp'n, h⟩
    rw [Qp_eq_self hp' hp'n (mem_largePrimes.1 hlarge).2.2]
    have h1 : (p' : ℤ) ∣ c₁ := by
      rw [← sres_eq_zero_iff (n := n) hp', hc₁, sres_sub, hNres_large p' hlarge, sub_self]
    have h2 : (Qp n p' : ℤ) ∣ numerN n β :=
      Qp_dvd_numerN hp' hβs (fun k hk => Gset_not_large hk hlarge)
    rw [Qp_eq_self hp' hp'n (mem_largePrimes.1 hlarge).2.2] at h2
    exact dvd_sub h1 h2
  · intro p hp _ hexc
    have hpp := (mem_smallOdd.1 hp).1
    rw [hc₂, sres_sub, sres_numerN_eq_zero hpp hβs (fun k hk => Gset_not_Qdvd hk hp hexc),
      sub_zero, hc₁, sres_sub, hNres_exc p hp hexc, sub_zero]
    exact hb p hpp (by have := (mem_smallOdd.1 hp).2.2; nlinarith [hpp.one_lt])
  · rw [hx2]; linarith
  · rw [hx2]; exact hyG2
  /- assembly on disjoint index sets -/
  have hxeq : (b : ℝ) / L = Dnum r n b + (yG + (c₂ : ℝ) / L) := by
    rw [hx2]; linarith [hx1]
  rw [hxeq, V_eq_VA]
  have hdisjG : Disjoint (Gset n F) (poolsUpTo n F n ∪ R2 n) := by
    rw [Finset.disjoint_left]
    intro k hk hk'
    simp only [Gset, mem_sdiff, mem_union, not_or] at hk
    rcases Finset.mem_union.1 hk' with h | h
    · exact hk.2.1.2 h
    · exact hk.2.2 h
  have hdisjN : Disjoint (Nall n) (Gset n F ∪ (poolsUpTo n F n ∪ R2 n)) := by
    rw [Finset.disjoint_union_right, Finset.disjoint_union_right]
    refine ⟨?_, Nall_disjoint_pools, Nall_disjoint_R2 hn⟩
    rw [Finset.disjoint_left]
    intro k hk hk'
    simp only [Gset, mem_sdiff, mem_union, not_or] at hk'
    exact hk'.2.1.1 hk
  have hsub : Nall n ∪ (Gset n F ∪ (poolsUpTo n F n ∪ R2 n)) ⊆ Icc 1 n := by
    intro k hk
    simp only [mem_union] at hk
    rcases hk with hk | hk | hk | hk
    · exact Nall_subset n hk
    · exact Gset_subset n F hk
    · exact poolsUpTo_subset n F n hk
    · exact R2_subset n (by omega) hk
  exact VA_union_subset hdisjN hsub hDVA (VA_add hdisjG hyG hlev)

end HarmonicDigitSumsGaussianEdgeAndThreshold
