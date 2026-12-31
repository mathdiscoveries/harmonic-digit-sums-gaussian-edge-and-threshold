/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import HarmonicDigitSumsGaussianEdgeAndThreshold.CompletionI
public import HarmonicDigitSumsGaussianEdgeAndThreshold.PrimeSumsA
public import HarmonicDigitSumsGaussianEdgeAndThreshold.BoundsLocal

/-!
# Side claims of the written proof

No compared theorem uses these results; they formalize the side claims of Step 1d, Section 0.3,
and Remark 5.2 of the written proof (see lean-proof.md for which steps are proved verbatim and
which are replaced).

* Step 1d and Section 0.3: the locally admissible set is invariant under `x ↦ x + 1`
  (`locallyAdmissible_add_one_iff`, and under every integer shift), so `K` is the number of
  locally admissible points of every half-open interval `[a, a + 1)`
  (`ncard_admissible_Ico`).
* Remark 5.2: (i) the blocks `Q_p · [1, m_p]` of distinct primes `p ≤ n` are disjoint
  (`blockQ_disjoint`); (ii) every `x = b / L_n ∈ V_r(n)` satisfies `x ≥ D(x) + E₀(x)`, with
  `E₀(x) = ∑_{p ≤ √n} d_p(s_p(x)) / Q_p` (`Dnum_add_E0_le_of_mem_V`); (iii) `0 ≤ E₀(x)` and
  `E₀(x) ≤ C u (log u)^12 / √n` for all large `n`, uniformly in `x` (`E0_le`).
-/

@[expose] public section

namespace HarmonicDigitSumsGaussianEdgeAndThreshold

namespace Remarks

open Finset Filter
open scoped Classical

/-! ## Step 1d: invariance under integer shifts -/

/-- For a prime `p ≤ n`, `p ∣ Q_p` (the exponent `⌊log_p n⌋` is at least `1`). -/
theorem p_dvd_Qp {n p : ℕ} (hp : p.Prime) (hpn : p ≤ n) : p ∣ Qp n p := by
  have : 1 ≤ Nat.log p n := Nat.le_log_of_pow_le hp.one_lt (by simpa using hpn)
  exact dvd_pow_self p (by omega)

/-- Step 1d: `s_p(k) = k L_n c_p⁻¹ = k Q_p ≡ 0 (mod p)` for an integer `k`, i.e. the integer
points are in the kernel of `s_p`. -/
theorem sres_int_mul_lcm {n p : ℕ} (hp : p.Prime) (hpn : p ≤ n) (k : ℤ) :
    sres n p (k * (Nat.lcmUpto n : ℤ)) = 0 := by
  unfold sres
  have hL : ((Nat.lcmUpto n : ℕ) : ZMod p) = 0 := by
    rw [ZMod.natCast_eq_zero_iff]
    exact (p_dvd_Qp hp hpn).trans (Qp_dvd_lcmUpto hp)
  push_cast
  simp [hL]

/-- Step 1d: the locally admissible set is invariant under every integer shift. -/
theorem locallyAdmissible_add_int {r n : ℕ} {x : ℝ} (k : ℤ) (hx : LocallyAdmissible r n x) :
    LocallyAdmissible r n (x + k) := by
  obtain ⟨b, rfl, hb⟩ := hx
  have hL : (Nat.lcmUpto n : ℝ) ≠ 0 := by exact_mod_cast Nat.lcmUpto_ne_zero n
  refine ⟨b + k * (Nat.lcmUpto n : ℤ), ?_, fun p hp hpn => ?_⟩
  · push_cast; field_simp
  · have := hb p hp hpn
    change sres n p _ ∈ _
    rw [sres_add, sres_int_mul_lcm hp hpn, add_zero]
    exact this

/-- Section 0.3 and Step 1d: `x` is locally admissible if and only if `x + 1` is. -/
theorem locallyAdmissible_add_one_iff {r n : ℕ} {x : ℝ} :
    LocallyAdmissible r n (x + 1) ↔ LocallyAdmissible r n x := by
  constructor
  · intro h
    have := locallyAdmissible_add_int (-1) h
    simpa using this
  · intro h
    have := locallyAdmissible_add_int 1 h
    simpa using this

/-- Section 0.3 and Step 1d: `K` is the number of locally admissible points of every
half-open interval `[a, a + 1)` of length `1`. The fractional part maps these points
bijectively onto the locally admissible points of `[0, 1)`. -/
theorem ncard_admissible_Ico (r n : ℕ) (a : ℝ) :
    Set.ncard {x : ℝ | LocallyAdmissible r n x ∧ a ≤ x ∧ x < a + 1} = K r n := by
  rw [K]
  have hinj : Set.InjOn Int.fract {x : ℝ | LocallyAdmissible r n x ∧ a ≤ x ∧ x < a + 1} := by
    intro x hx y hy hxy
    obtain ⟨z, hz⟩ := Int.fract_eq_fract.1 hxy
    have h1 : (z : ℝ) < 1 := by rw [← hz]; linarith [hx.2.2, hy.2.1]
    have h2 : (-1 : ℝ) < z := by rw [← hz]; linarith [hx.2.1, hy.2.2]
    have h1' : z < 1 := by exact_mod_cast h1
    have h2' : -1 < z := by exact_mod_cast h2
    have hz0 : z = 0 := by omega
    rw [hz0, Int.cast_zero, sub_eq_zero] at hz
    exact hz
  have himg : Int.fract '' {x : ℝ | LocallyAdmissible r n x ∧ a ≤ x ∧ x < a + 1} =
      {x : ℝ | LocallyAdmissible r n x ∧ 0 ≤ x ∧ x < 1} := by
    ext y
    constructor
    · rintro ⟨x, ⟨hx, -, -⟩, rfl⟩
      refine ⟨?_, Int.fract_nonneg x, Int.fract_lt_one x⟩
      have := locallyAdmissible_add_int (-⌊x⌋) hx
      rw [Int.cast_neg, ← sub_eq_add_neg] at this
      exact this
    · rintro ⟨hy, h0, h1⟩
      refine ⟨y + ⌈a - y⌉, ⟨locallyAdmissible_add_int _ hy, ?_, ?_⟩, ?_⟩
      · linarith [Int.le_ceil (a - y)]
      · linarith [Int.ceil_lt_add_one (a - y)]
      · rw [Int.fract_add_intCast, Int.fract_eq_self.2 ⟨h0, h1⟩]
  rw [← himg, hinj.ncard_image]

/-! ## Remark 5.2 (i): the blocks `Q_p · [1, m_p]` -/

/-- The multiples of `Q_p` in `[1, n]`: `Q_p · [1, m_p]`. -/
def blockQ (n p : ℕ) : Finset ℕ := (Icc 1 (mp n p)).image (fun j => Qp n p * j)

/-- `p ≤ Q_p` for a prime `p ≤ n`. -/
theorem le_Qp {n p : ℕ} (hp : p.Prime) (hpn : p ≤ n) : p ≤ Qp n p :=
  Nat.le_of_dvd (Qp_pos hp) (p_dvd_Qp hp hpn)

/-- Remark 5.2 (i): for distinct primes `p, p′ ≤ n` the blocks `Q_p · [1, m_p]` and
`Q_{p′} · [1, m_{p′}]` are disjoint. If `Q_p j = Q_{p′} j′`, then `Q_{p′} ∣ j` and
`Q_p ∣ j′`, so `p′ ≤ j < p` and `p ≤ j′ < p′`. -/
theorem blockQ_disjoint {n p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpn : p ≤ n) (hqn : q ≤ n)
    (hpq : p ≠ q) : Disjoint (blockQ n p) (blockQ n q) := by
  rw [Finset.disjoint_left]
  intro k hk hk'
  simp only [blockQ, Finset.mem_image, Finset.mem_Icc] at hk hk'
  obtain ⟨j, ⟨hj1, hj⟩, rfl⟩ := hk
  obtain ⟨j', ⟨hj1', hj'⟩, he⟩ := hk'
  have hjp : j < p := lt_of_le_of_lt hj (mp_lt hp)
  have hjq : j' < q := lt_of_le_of_lt hj' (mp_lt hq)
  have hcop : Nat.Coprime (Qp n p) (Qp n q) := by
    unfold Qp; exact Nat.Coprime.pow _ _ ((Nat.coprime_primes hp hq).2 hpq)
  have h1 : Qp n q ∣ Qp n p * j := ⟨j', he.symm⟩
  have h2 : Qp n p ∣ Qp n q * j' := ⟨j, he⟩
  have h1' : Qp n q ∣ j := Nat.Coprime.dvd_of_dvd_mul_left hcop.symm h1
  have h2' : Qp n p ∣ j' := Nat.Coprime.dvd_of_dvd_mul_left hcop h2
  have := Nat.le_of_dvd (by omega) h1'
  have := Nat.le_of_dvd (by omega) h2'
  have := le_Qp hp hpn
  have := le_Qp hq hqn
  omega

/-- The block `Q_p · [1, m_p]` lies in `[1, n]`. -/
theorem blockQ_subset {n p : ℕ} (hp : p.Prime) : blockQ n p ⊆ Icc 1 n := by
  intro k hk
  simp only [blockQ, Finset.mem_image, Finset.mem_Icc] at hk ⊢
  obtain ⟨j, ⟨hj1, hj⟩, rfl⟩ := hk
  have hQ := Qp_pos (n := n) hp
  refine ⟨Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero hQ.ne' (by omega)), ?_⟩
  calc Qp n p * j ≤ Qp n p * mp n p := Nat.mul_le_mul_left _ hj
    _ ≤ n := by rw [mp, mul_comm]; exact Nat.div_mul_le_self n _

/-! ## Remark 5.2 (ii): `x ≥ D(x) + E₀(x)` -/

/-- The primes `p ≤ √n`. -/
def lowPrimes (n : ℕ) : Finset ℕ := (Icc 1 n).filter (fun p => p.Prime ∧ p ^ 2 ≤ n)

/-- `E₀(b / L_n) = ∑_{p ≤ √n} d_p(s_p) / Q_p`, as a function of the numerator `b`
(Remark 5.2). -/
noncomputable def E0 (r n : ℕ) (b : ℤ) : ℝ :=
  ∑ p ∈ lowPrimes n, d r n p (sres n p b) / Qp n p

/-- Remark 5.2 (ii), one block: the digits on `Q_p · [1, m_p]` of an element of `V_r(n)`
contribute at least `d_p(s_p(x)) / Q_p`, by the residue formula (4.1). -/
theorem blockQ_ge {r n p : ℕ} (hp : p.Prime) {a : ℕ → ℕ} (ha : ∀ k, a k ≤ r) :
    d r n p (sres n p (numerN n a)) / Qp n p ≤ ∑ k ∈ blockQ n p, (a k : ℝ) / k := by
  have hQ := Qp_pos (n := n) hp
  rw [sres_numerN hp, blockQ,
    Finset.sum_image (fun i _ j _ h => Nat.eq_of_mul_eq_mul_left hQ h)]
  have h1 := d_le (r := r) (n := n) (p := p) (a := fun j => a (Qp n p * j)) (fun j => ha _)
  have hpos : (0 : ℝ) < Qp n p := by exact_mod_cast hQ
  rw [div_le_iff₀ hpos]
  calc d r n p (digitResidue p (mp n p) fun j => a (Qp n p * j))
      ≤ digitSum (mp n p) (fun j => a (Qp n p * j)) := h1
    _ = (∑ j ∈ Icc 1 (mp n p), (a (Qp n p * j) : ℝ) / ((Qp n p * j : ℕ) : ℝ)) * Qp n p := by
      rw [digitSum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj0 : (j : ℝ) ≠ 0 := by simp at hj; exact_mod_cast (show j ≠ 0 by omega)
      push_cast
      field_simp

/-- Remark 5.2: `D + E₀` is the sum of `d_p(s_p) / Q_p` over all primes `p ≤ n` (for
`p > √n`, `Q_p = p`). -/
theorem Dnum_add_E0_eq (r n : ℕ) (b : ℤ) :
    Dnum r n b + E0 r n b = ∑ p ∈ (Icc 1 n).filter Nat.Prime, d r n p (sres n p b) / Qp n p := by
  have hdisj : Disjoint (largePrimes n) (lowPrimes n) := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    simp only [largePrimes, lowPrimes, Finset.mem_filter] at h1 h2
    exact absurd h2.2.2 (not_le.2 h1.2.2)
  have hU : largePrimes n ∪ lowPrimes n = (Icc 1 n).filter Nat.Prime := by
    ext p
    simp only [largePrimes, lowPrimes, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨h, hp, -⟩ | ⟨h, hp, -⟩) <;> exact ⟨h, hp⟩
    · rintro ⟨h, hp⟩
      rcases lt_or_ge n (p ^ 2) with h2 | h2
      · exact Or.inl ⟨h, hp, h2⟩
      · exact Or.inr ⟨h, hp, h2⟩
  have hD : Dnum r n b = ∑ p ∈ largePrimes n, d r n p (sres n p b) / Qp n p := by
    unfold Dnum
    refine Finset.sum_congr rfl fun p hp => ?_
    obtain ⟨hpp, hpn, hn2⟩ := mem_largePrimes.1 hp
    rw [Qp_eq_self hpp hpn hn2]
  rw [hD, E0, ← Finset.sum_union hdisj, hU]

/-- Remark 5.2 (ii): every `x = b / L_n ∈ V_r(n)` satisfies `x ≥ D(x) + E₀(x)`, as the
blocks `Q_p · [1, m_p]` of all primes `p ≤ n` are disjoint. -/
theorem Dnum_add_E0_le_of_mem_V {r n : ℕ} {x : ℝ} (hx : x ∈ V r n) {b : ℤ}
    (hb : x = (b : ℝ) / (Nat.lcmUpto n : ℝ)) : Dnum r n b + E0 r n b ≤ x := by
  obtain ⟨a, ha, rfl⟩ := hx
  have := numer_unique (hb.symm.trans (digitSum_eq_numerN n a))
  subst this
  rw [Dnum_add_E0_eq]
  calc ∑ p ∈ (Icc 1 n).filter Nat.Prime, d r n p (sres n p (numerN n a)) / Qp n p
      ≤ ∑ p ∈ (Icc 1 n).filter Nat.Prime, ∑ k ∈ blockQ n p, (a k : ℝ) / k :=
        Finset.sum_le_sum fun p hp => blockQ_ge (Finset.mem_filter.1 hp).2 ha
    _ = ∑ k ∈ ((Icc 1 n).filter Nat.Prime).biUnion (blockQ n), (a k : ℝ) / k := by
        rw [Finset.sum_biUnion]
        intro p hp q hq hpq
        have hp' := Finset.mem_filter.1 (Finset.mem_coe.1 hp)
        have hq' := Finset.mem_filter.1 (Finset.mem_coe.1 hq)
        exact blockQ_disjoint hp'.2 hq'.2 (Finset.mem_Icc.1 hp'.1).2 (Finset.mem_Icc.1 hq'.1).2 hpq
    _ ≤ digitSum n a := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
        intro k hk
        obtain ⟨p, hp, hk⟩ := Finset.mem_biUnion.1 hk
        exact blockQ_subset (Finset.mem_filter.1 hp).2 hk

/-! ## Remark 5.2 (iii): `0 ≤ E₀ ≤ C u (log u)^12 / √n` -/

/-- `d_p(s) ≥ 0` for every residue `s` (an infimum of nonnegative sums, or `0`). -/
theorem d_nonneg' (r n p : ℕ) (s : ZMod p) : 0 ≤ d r n p s := by
  rw [d_eq_sInf]
  exact Real.sInf_nonneg fun w hw => VA_nonneg (dSet_subset r n p s hw)

/-- `H_m ≥ 0`. -/
theorem harmonic_nonneg' (m : ℕ) : (0 : ℝ) ≤ harmonic m := by
  have h := log_add_one_le_harmonic m
  have : 0 ≤ Real.log ((m + 1 : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ m + 1))
  linarith

/-- `d_p(s) ≤ r H_{m_p}` for every residue `s` (Step 4a; for `s ∉ S_p` the set is empty). -/
theorem d_le_rH' (r n p : ℕ) (s : ZMod p) : d r n p s ≤ r * (harmonic (mp n p) : ℝ) := by
  by_cases hs : s ∈ S r n p
  · exact d_le_rH hs
  · have he : dSet r n p s = ∅ := by
      ext w
      simp only [dSet, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨a, ha, hres, -⟩
      exact hs ⟨a, ha, hres⟩
    rw [d_eq_sInf, he, Real.sInf_empty]
    exact mul_nonneg (Nat.cast_nonneg r) (harmonic_nonneg' _)

/-- Remark 5.2 (iii): `E₀ ≥ 0`. -/
theorem E0_nonneg (r n : ℕ) (b : ℤ) : 0 ≤ E0 r n b :=
  Finset.sum_nonneg fun p _ => div_nonneg (d_nonneg' r n p _) (Nat.cast_nonneg _)

/-- The level costs of (3c) are nonnegative. -/
theorem levelCost_nonneg (r n F p a : ℕ) : 0 ≤ levelCost r n F p a := by
  unfold levelCost
  split_ifs
  · exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (harmonic_nonneg' _)) (Nat.cast_nonneg _)
  · positivity

/-- The cost of the top level `Q_p` is at most the cost of all levels of `p`. -/
theorem levelCost_top_le {r n F p : ℕ} (hp : p ∈ smallOdd n) :
    levelCost r n F p (Nat.log p n) ≤ costLE r n F p (Nat.log p n) := by
  unfold costLE
  exact Finset.single_le_sum (fun a _ => levelCost_nonneg r n F p a)
    (Finset.mem_Icc.2 ⟨one_le_log_of_smallOdd hp, le_rfl⟩)

/-- Remark 5.2 (iii), an odd prime `p ≤ √n`: `d_p(s) / Q_p ≤ 4 · cost(p)`, with the level
costs of (3c). If `p` is exceptional (`Q_p F_p > n`), `d_p(s) ≤ r H_{m_p}` and the top level
costs `r H_{m_p} / Q_p`. Otherwise the dilation argument of (4b) with `Q_p` in place of `p`
gives `d_p(s) / Q_p ≤ 1 / (T Q_p) ≤ 4 F_p / n`, and the top level costs `1 / (Q_p T_q) ≥ F_p / n`. -/
theorem d_div_Qp_le_cost {r n F p : ℕ} (hr : 1 ≤ r) (hF : 1 ≤ F) (hp : p ∈ smallOdd n)
    (hcov : CoverAtB F p) (s : ZMod p) :
    d r n p s / Qp n p ≤ 4 * costLE r n F p (Nat.log p n) := by
  have htop := levelCost_top_le (r := r) (F := F) hp
  have hnn := levelCost_nonneg r n F p (Nat.log p n)
  refine le_trans ?_ (by linarith : 4 * levelCost r n F p (Nat.log p n) ≤
    4 * costLE r n F p (Nat.log p n))
  have hpp := (mem_smallOdd.1 hp).1
  have hp3 := three_le_of_mem_smallOdd hp
  have hpn : p ≤ n := by have := (mem_smallOdd.1 hp).2.2; nlinarith
  have hQ0 := Qp_pos (n := n) hpp
  have hQ : (0 : ℝ) < Qp n p := by exact_mod_cast hQ0
  by_cases hexc : n < Qp n p * Fp F p
  · have hlc : levelCost r n F p (Nat.log p n) = r * (harmonic (mp n p) : ℝ) / Qp n p := by
      unfold levelCost; rw [ite_eq_left_iff.mpr (fun h => absurd ⟨rfl, hexc⟩ h)]
    rw [hlc]
    have h1 := div_le_div_of_nonneg_right (d_le_rH' r n p s) hQ.le
    have h0 : 0 ≤ (r : ℝ) * (harmonic (mp n p) : ℝ) / Qp n p :=
      div_nonneg (mul_nonneg (Nat.cast_nonneg _) (harmonic_nonneg' _)) hQ.le
    linarith
  · have hlc : levelCost r n F p (Nat.log p n) =
        1 / ((p ^ Nat.log p n * Tq n F p (Nat.log p n) : ℕ) : ℝ) := by
      unfold levelCost; simp [hexc]
    rw [hlc]
    push Not at hexc
    have hFp1 : 1 ≤ Fp F p := Fp_pos hF hp3
    have hpos : 0 < p ^ Nat.log p n * Fp F p := Nat.mul_pos (pow_pos hpp.pos _) hFp1
    obtain ⟨hT', -⟩ := Tq_bounds (n := n) (F := F) (p := p) (a := Nat.log p n) hexc hpos
    obtain ⟨m, hm⟩ : ∃ m, m = mp n p := ⟨_, rfl⟩
    have hmQ : m = n / Qp n p := by rw [hm]; rfl
    have hFm : Fp F p ≤ m := by
      rw [hmQ]; exact (Nat.le_div_iff_mul_le hQ0).2 (by rw [mul_comm]; exact hexc)
    obtain ⟨T, hT⟩ : ∃ T, T = m / Fp F p := ⟨_, rfl⟩
    have hT1 : 1 ≤ T := by rw [hT]; exact (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
    have hmp : m < p := hm ▸ mp_lt hpp
    have hTp : T < p := lt_of_le_of_lt (hT ▸ Nat.div_le_self _ _) hmp
    obtain ⟨B, hB, hres, hsum⟩ := hcov ((T : ZMod p) * s)
    have hB' : ∀ b ∈ B, 1 ≤ b ∧ T * b ≤ mp n p := by
      intro b hb
      have hbF : b ≤ Fp F p := le_min (hB b hb).2.2 (by have := (hB b hb).2.1; omega)
      refine ⟨(hB b hb).1, ?_⟩
      rw [← hm]
      calc T * b ≤ T * Fp F p := Nat.mul_le_mul_left T hbF
        _ ≤ m := by rw [hT]; exact Nat.div_mul_le_self _ _
    have h1 := d_le_of_cover hr hpp hT1 hTp hB' s hres
    have hTpos : (0 : ℝ) < T := by exact_mod_cast hT1
    have h2 : d r n p s ≤ 1 / T := h1.trans (div_le_div_of_nonneg_right hsum hTpos.le)
    have hmT : m < 2 * T * Fp F p := by
      have := Nat.div_add_mod m (Fp F p)
      have hmod := Nat.mod_lt m (show 0 < Fp F p by omega)
      rw [← hT] at this
      nlinarith
    have hm1 : 1 ≤ m := hm ▸ one_le_mp hpp hpn
    have hnm : n < 2 * m * Qp n p := by
      have := Nat.div_add_mod n (Qp n p)
      have hmod := Nat.mod_lt n hQ0
      rw [← hmQ] at this
      nlinarith
    have h3 : 2 * m * Qp n p < 4 * T * Fp F p * Qp n p := by nlinarith
    have hQe : Qp n p = p ^ Nat.log p n := rfl
    have hTT : Tq n F p (Nat.log p n) < 4 * T := by
      have : Tq n F p (Nat.log p n) * (Qp n p * Fp F p) < 4 * T * (Qp n p * Fp F p) := by
        calc Tq n F p (Nat.log p n) * (Qp n p * Fp F p) ≤ n := by rw [hQe]; exact hT'
          _ < 2 * m * Qp n p := hnm
          _ < 4 * T * Fp F p * Qp n p := h3
          _ = 4 * T * (Qp n p * Fp F p) := by ring
      exact Nat.lt_of_mul_lt_mul_right this
    have hTT' : (Tq n F p (Nat.log p n) : ℝ) ≤ 4 * T := by exact_mod_cast hTT.le
    have hTq0 : 0 < Tq n F p (Nat.log p n) := by unfold Tq; positivity
    have hTq0' : (0 : ℝ) < Tq n F p (Nat.log p n) := by exact_mod_cast hTq0
    rw [← hQe]
    push_cast
    calc d r n p s / Qp n p ≤ 1 / T / Qp n p := div_le_div_of_nonneg_right h2 hQ.le
      _ = 1 / (T * Qp n p) := by rw [div_div]
      _ ≤ 4 * (1 / ((Qp n p : ℝ) * Tq n F p (Nat.log p n))) := by
          rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
          have : (Qp n p : ℝ) * Tq n F p (Nat.log p n) ≤ (Qp n p : ℝ) * (4 * T) :=
            mul_le_mul_of_nonneg_left hTT' hQ.le
          linarith

/-- Remark 5.2(iii), the prime `2`: `d_2(s) / Q_2 ≤ r / Q_2 ≤ 2r / n`, as `m_2 = 1`. -/
theorem d_div_Q2_le {r n : ℕ} (hn : 1 ≤ n) (s : ZMod 2) :
    d r n 2 s / Qp n 2 ≤ 2 * r / n := by
  have hQ0 := Qp_pos (n := n) Nat.prime_two
  have hQ : (0 : ℝ) < Qp n 2 := by exact_mod_cast hQ0
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hm : mp n 2 ≤ 1 := by have := mp_lt (n := n) Nat.prime_two; omega
  have hH : (harmonic (mp n 2) : ℝ) ≤ 1 := by
    have h := harmonic_le_one_add_log (mp n 2)
    have : Real.log (mp n 2 : ℝ) ≤ 0 :=
      Real.log_nonpos (Nat.cast_nonneg _) (by exact_mod_cast hm)
    linarith
  have hd : d r n 2 s ≤ r := by
    have := d_le_rH' r n 2 s
    have : (r : ℝ) * (harmonic (mp n 2) : ℝ) ≤ r :=
      mul_le_of_le_one_right (Nat.cast_nonneg r) hH
    linarith
  have hlt : (n : ℝ) < 2 * Qp n 2 := by exact_mod_cast lt_mul_Qp (n := n) Nat.prime_two
  calc d r n 2 s / Qp n 2 ≤ r / Qp n 2 := div_le_div_of_nonneg_right hd hQ.le
    _ ≤ 2 * r / n := by
        rw [div_le_div_iff₀ hQ hn']
        have : (r : ℝ) * n ≤ r * (2 * Qp n 2) :=
          mul_le_mul_of_nonneg_left hlt.le (Nat.cast_nonneg r)
        linarith

/-- Remark 5.2 (iii) at one `n`: `E₀ ≤ 2r/n + 4 · (total cost of the levels)`. -/
theorem E0_le_cost {r n F : ℕ} (hr : 1 ≤ r) (hF : 1 ≤ F) (hn : 1 ≤ n)
    (hcov : ∀ p ∈ smallOdd n, CoverAtB F p) (b : ℤ) :
    E0 r n b ≤ 2 * r / n + 4 * costUpTo r n F n := by
  have hsub : lowPrimes n ⊆ insert 2 (smallOdd n) := by
    intro p hp
    simp only [lowPrimes, Finset.mem_filter] at hp
    rcases eq_or_ne p 2 with h | h
    · exact h ▸ Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (mem_smallOdd.2 ⟨hp.2.1, h, hp.2.2⟩)
  have h2 : (2 : ℕ) ∉ smallOdd n := fun h => (mem_smallOdd.1 h).2.1 rfl
  unfold E0
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun p _ _ => div_nonneg (d_nonneg' r n p _) (Nat.cast_nonneg _))).trans ?_
  rw [Finset.sum_insert h2, costUpTo, filter_le_self, Finset.mul_sum]
  refine add_le_add (d_div_Q2_le hn _) (Finset.sum_le_sum fun p hp => ?_)
  exact d_div_Qp_le_cost hr hF hp (hcov p hp) _

/-- Remark 5.2 (iii) at one large `n`, with the growth conditions of Proposition 4.1
(`completion_at`) as hypotheses: `E₀ ≤ (4 (16 C_π C + 3) + 2r) u (log u)^12 / √n`. -/
theorem E0_le_at {r n : ℕ} {C Cs Cπ : ℝ} (hr : 1 ≤ r) (hC1 : 1 ≤ C) (hCs : 0 ≤ Cs)
    (hCπ : 0 ≤ Cπ)
    (hsq : ∀ y N : ℕ, 2 ≤ y →
      ∑ p ∈ primesIoc y N, (1 : ℝ) / (p : ℝ) ^ 2 ≤ Cs / (y * Real.log y))
    (hpi : ∀ x : ℕ, 2 ≤ x → ((primesIoc 0 x).card : ℝ) ≤ Cπ * x / Real.log x)
    (hn : 16 ≤ n) (hl : 4 ≤ l n) (hv : 1 ≤ Real.log (u n))
    (hU : 1 + Real.log C ≤ u n) (hU1 : 1 ≤ u n)
    (h13 : (324 * (r : ℝ) ^ 2 * Cs ^ 2 * C + 1) * u n ^ 13 ≤ l n)
    (h5 : (13 * C + 3 * r * C + 1) * l n ^ 5 ≤ (n : ℝ) ^ ((1 : ℝ) / (6 : ℕ)))
    (hcovN : ∀ p : ℕ, p.Prime → p ≤ n → ∀ h : ZMod p,
      ∃ B : Finset ℕ, (∀ b ∈ B, 1 ≤ b ∧ b < p ∧ (b : ℝ) ≤ C * Fbase n) ∧
        ∑ b ∈ B, ((b : ℕ) : ZMod p)⁻¹ = h ∧ ∑ b ∈ B, (1 : ℝ) / b ≤ 1)
    (b : ℤ) :
    E0 r n b ≤ (4 * (16 * Cπ * C + 3) + 2 * r) * u n * Real.log (u n) ^ 12 / Real.sqrt n := by
  obtain ⟨U, hU_def⟩ : ∃ U, U = u n := ⟨_, rfl⟩
  obtain ⟨v, hv_def⟩ : ∃ v, v = Real.log U := ⟨_, rfl⟩
  obtain ⟨W, hW_def⟩ : ∃ W, W = U * v ^ 12 := ⟨_, rfl⟩
  obtain ⟨L, hL_def⟩ : ∃ L, L = l n := ⟨_, rfl⟩
  obtain ⟨F, hF_def⟩ : ∃ F, F = ⌊C * Fbase n⌋₊ := ⟨_, rfl⟩
  rw [← hU_def] at hv hU hU1 h13 ⊢
  rw [← hv_def] at hv ⊢
  rw [← hL_def] at hl h13 h5
  have hL1 : 1 ≤ L := by linarith
  have hv0 : 0 ≤ v := by linarith
  have hvU : v ≤ U := by
    have := Real.log_le_sub_one_of_pos (show 0 < U by linarith); rw [hv_def]; linarith
  have hUW : U ≤ W := by
    have : 1 ≤ v ^ 12 := one_le_pow₀ hv
    rw [hW_def]
    calc U = U * 1 := (mul_one U).symm
      _ ≤ U * v ^ 12 := mul_le_mul_of_nonneg_left this (by linarith)
  have hW13 : W ≤ U ^ 13 := by
    have : v ^ 12 ≤ U ^ 12 := pow_le_pow_left₀ hv0 hvU 12
    rw [hW_def]
    calc U * v ^ 12 ≤ U * U ^ 12 := mul_le_mul_of_nonneg_left this (by linarith)
      _ = U ^ 13 := by ring
  have hK3 : 0 ≤ 324 * (r : ℝ) ^ 2 * Cs ^ 2 * C := by positivity
  have hK3U : 0 ≤ 324 * (r : ℝ) ^ 2 * Cs ^ 2 * C * U ^ 13 := mul_nonneg hK3 (by positivity)
  have hK3e : (324 * (r : ℝ) ^ 2 * Cs ^ 2 * C + 1) * U ^ 13 =
      324 * (r : ℝ) ^ 2 * Cs ^ 2 * C * U ^ 13 + U ^ 13 := by ring
  have hWl : W ≤ L := by linarith
  have hWl' : U * Real.log U ^ 12 ≤ l n := by rw [← hv_def, ← hW_def, ← hL_def]; exact hWl
  obtain ⟨hF1, hFW, -, hlogF⟩ := F_bounds hC1 (by rw [← hL_def]; exact hL1)
    (by rw [← hU_def, ← hv_def]; exact hv) (by rw [← hU_def]; exact hU)
    (by rw [← hU_def]; exact hU1) (by rw [← hU_def]; exact hWl')
  rw [← hF_def] at hF1 hFW hlogF
  rw [← hU_def, ← hv_def, ← hW_def, ← hL_def] at hFW
  rw [← hU_def] at hlogF
  have hL15 : 1 ≤ L ^ 5 := one_le_pow₀ hL1
  have hL25 : L ^ 2 ≤ L ^ 5 := pow_le_pow_right₀ hL1 (by norm_num)
  have hC0 : 0 < C := by linarith
  obtain ⟨a, ha_def⟩ : ∃ a, a = (n : ℝ) ^ ((1 : ℝ) / (6 : ℕ)) := ⟨_, rfl⟩
  rw [← ha_def] at h5
  have ha1 : 1 ≤ a := by
    have : 1 ≤ 13 * C + 3 * r * C + 1 := by
      have : 0 ≤ 13 * C + 3 * r * C := by positivity
      linarith
    exact le_trans (one_le_mul_of_one_le_of_one_le this hL15) h5
  have hA : (13 * C + 3 * r * C) * Real.log n ^ 2 ≤ a := by
    have e : (13 * C + 3 * r * C) * Real.log n ^ 2 = (13 * C + 3 * r * C) * L ^ 2 := by
      rw [hL_def]; rfl
    have : (13 * C + 3 * r * C) * L ^ 2 ≤ (13 * C + 3 * r * C) * L ^ 5 :=
      mul_le_mul_of_nonneg_left hL25 (by positivity)
    have : 0 ≤ L ^ 5 := by positivity
    nlinarith
  have h3 : 324 * (r : ℝ) ^ 2 * Cs ^ 2 * C * W ≤ Real.log n := by
    have : 324 * (r : ℝ) ^ 2 * Cs ^ 2 * C * W ≤ 324 * (r : ℝ) ^ 2 * Cs ^ 2 * C * U ^ 13 :=
      mul_le_mul_of_nonneg_left hW13 hK3
    show _ ≤ l n
    rw [← hL_def]; linarith
  have hcost := cost_le (r := r) (n := n) (F := F) (W := W) (U := U) hC0 hCπ hCs hpi hsq hn hF1
    (by show 4 ≤ l n; rw [← hL_def]; exact hl) (by linarith) hUW
    (by show W ≤ l n; rw [← hL_def]; exact hWl)
    (by show (F : ℝ) ≤ C * l n * W; rw [← hL_def]; exact hFW) hlogF h3
    (by rw [← ha_def]; exact hA) (by rw [← ha_def]; exact ha1)
  have hcov : ∀ p ∈ smallOdd n, CoverAtB F p := by
    intro p hp h
    obtain ⟨hpp, -, hp2⟩ := mem_smallOdd.1 hp
    have hpn : p ≤ n := le_trans (Nat.le_self_pow (by norm_num) p) hp2
    obtain ⟨B, hB, hs, hs1⟩ := hcovN p hpp hpn h
    exact ⟨B, fun b hb => ⟨(hB b hb).1, (hB b hb).2.1, by
      rw [hF_def]; exact Nat.le_floor (hB b hb).2.2⟩, hs, hs1⟩
  have hE := E0_le_cost (b := b) hr hF1 (by omega) hcov
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hsq0 : 0 < Real.sqrt n := Real.sqrt_pos.2 hn0
  have hsqn : Real.sqrt n ≤ n := by
    have h1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    nlinarith [Real.sq_sqrt hn0.le, Real.one_le_sqrt.2 h1]
  have h2r : 2 * (r : ℝ) / n ≤ 2 * r * W / Real.sqrt n := by
    rw [div_le_div_iff₀ hn0 hsq0]
    have hW1 : 1 ≤ W := by linarith
    have : 2 * (r : ℝ) * Real.sqrt n ≤ 2 * r * n := mul_le_mul_of_nonneg_left hsqn (by positivity)
    have : 2 * (r : ℝ) * n ≤ 2 * r * W * n :=
      by nlinarith [show (0 : ℝ) ≤ 2 * r * n by positivity]
    linarith
  have e : (4 * (16 * Cπ * C + 3) + 2 * r) * U * v ^ 12 / Real.sqrt n =
      2 * r * W / Real.sqrt n + 4 * ((16 * Cπ * C + 3) * W / Real.sqrt n) := by
    rw [hW_def]; ring
  rw [e]
  linarith

/-- Remark 5.2 (iii): there is `C > 0` such that for all large `n` and every numerator `b`,
`0 ≤ E₀(b / L_n) ≤ C u (log u)^12 / √n`. -/
theorem E0_le (hcov : CoverProp) (r : ℕ) (hr : 1 ≤ r) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ᶠ n : ℕ in atTop, ∀ b : ℤ,
      0 ≤ E0 r n b ∧ E0 r n b ≤ C' * u n * Real.log (u n) ^ 12 / Real.sqrt n := by
  obtain ⟨C, hC1, hcovE⟩ := hcov
  obtain ⟨Cs, hCs, hsq⟩ := sqRecip_prop
  obtain ⟨Cπ, hCπ, hpi⟩ := piUpper_prop
  have hC0 : 0 < C := by linarith
  refine ⟨4 * (16 * Cπ * C + 3) + 2 * r, by positivity, ?_⟩
  filter_upwards [hcovE, eventually_ge_atTop 16, tendsto_lC.eventually_ge_atTop 4,
    tendsto_logu.eventually_ge_atTop 1, tendsto_uC.eventually_ge_atTop (1 + Real.log C),
    tendsto_uC.eventually_ge_atTop 1,
    eventually_u13 (K := 324 * (r : ℝ) ^ 2 * Cs ^ 2 * C + 1) (by positivity),
    eventually_l5 (K := 13 * C + 3 * r * C + 1) (by positivity)] with
    n hcovN hn hl hv hU hU1 h13 h5
  intro b
  exact ⟨E0_nonneg r n b, E0_le_at hr hC1 hCs hCπ hsq hpi hn hl hv hU hU1 h13 h5 hcovN b⟩

end Remarks

end HarmonicDigitSumsGaussianEdgeAndThreshold
