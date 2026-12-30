/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import HarmonicDigitSumsGaussianEdgeAndThreshold.CLT
public import HarmonicDigitSumsGaussianEdgeAndThreshold.Remarks
public import HarmonicDigitSumsGaussianEdgeAndThreshold.BoundsUpper

/-!
# Sections 0.2, 0.3, 5.2 and Steps 4b, 7b: the windows, the examples and two remarks

The statement defines the proportion of locally admissible points of an interval `I` that
belong to `V_r(n)` only when `I` contains at least one and only finitely many locally
admissible points, and says that in (b) this holds for `I_n` for all large `n`.

* `admissible_finite_of_subset_Icc`: a bounded set contains only finitely many locally
  admissible points, since they lie in `L_n⁻¹ ℤ`.
* `admissible_infinite_of_not_bddAbove`, `admissible_infinite_of_not_bddBelow`: an unbounded
  interval contains infinitely many, since every integer is locally admissible.
* `admissible_two_iff`, `no_admissible_Icc_eighth_quarter`: for `n = 2` and `r ≥ 1` the
  locally admissible points are the integers and half-integers, so `[1/8, 1/4]` contains none.
* `sixth_not_mem_V`, `neg_five_thirds_not_mem_signedSumset`,
  `neg_five_thirds_signedAdmissible`: the example of Section 0.2 at `n = 3`, a point outside the
  signed sumset that is locally admissible for it.
* `d_div_le_dilate_two`: the remark after (4.9) in Step 4b, `d_p(s)/p ≤ 2F/n` for `r, F ≥ 1`,
  a cover at height `F` (`CoverAt n F`), a prime `√n < p ≤ ⌊n/F⌋` and every residue `s`.
* `d_zero`, `E0_zero`: Remark 5.2, `E₀(0) = 0` for every `n`.
* `Phi_pos` and `eventually_finite_nonempty_of_tendsto`: in (b) the windows contain at least
  one and only finitely many locally admissible points for all large `n`. Lean derives this
  from the limit itself: a proportion near `Φ(z) > 0` is positive, so its denominator
  `Set.ncard` is not `0`, and `Set.ncard` is `0` for an empty and for an infinite set.
-/

@[expose] public section

namespace HarmonicDigitSumsGaussianEdgeAndThreshold

open Filter Topology MeasureTheory ProbabilityTheory

/-! ## Bounded and unbounded intervals -/

/-- Section 0.3: a bounded set contains only finitely many locally admissible points. -/
theorem admissible_finite_of_subset_Icc (r n : ℕ) {I : Set ℝ} {a c : ℝ}
    (hI : I ⊆ Set.Icc a c) : {x | x ∈ I ∧ LocallyAdmissible r n x}.Finite := by
  have hL : (0 : ℝ) < (Nat.lcmUpto n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (Nat.lcmUpto_ne_zero n)
  refine ((Set.finite_Icc ⌈a * (Nat.lcmUpto n : ℝ)⌉ ⌊c * (Nat.lcmUpto n : ℝ)⌋).image
    (fun b : ℤ => (b : ℝ) / (Nat.lcmUpto n : ℝ))).subset ?_
  rintro x ⟨hxI, b, rfl, -⟩
  obtain ⟨h1, h2⟩ := hI hxI
  refine ⟨b, ⟨Int.ceil_le.2 ?_, Int.le_floor.2 ?_⟩, rfl⟩
  · rwa [le_div_iff₀ hL] at h1
  · rwa [div_le_iff₀ hL] at h2

/-- Every integer is locally admissible (used for unbounded intervals in Section 0.3). -/
theorem admissible_intCast (r n : ℕ) (k : ℤ) : LocallyAdmissible r n (k : ℝ) := by
  have h0 : LocallyAdmissible r n 0 :=
    ⟨0, by simp, fun p _ _ => by
      rw [Int.cast_zero, zero_mul]
      exact ⟨fun _ => 0, fun _ => Nat.zero_le _, by simp [digitResidue]⟩⟩
  simpa using Remarks.locallyAdmissible_add_int k h0

/-- Section 0.3: an interval that is not bounded above contains infinitely many locally
admissible points. -/
theorem admissible_infinite_of_not_bddAbove (r n : ℕ) {I : Set ℝ} (hI : I.OrdConnected)
    (hne : I.Nonempty) (hub : ¬ BddAbove I) :
    {x | x ∈ I ∧ LocallyAdmissible r n x}.Infinite := by
  obtain ⟨x₀, hx₀⟩ := hne
  refine Set.infinite_of_injective_forall_mem (f := fun m : ℕ => ((⌈x₀⌉ + m : ℤ) : ℝ))
    (fun m m' h => by simpa using h) fun m => ⟨?_, admissible_intCast r n _⟩
  obtain ⟨y, hy, hyb⟩ := not_bddAbove_iff.1 hub ((⌈x₀⌉ + m : ℤ) : ℝ)
  refine hI.out hx₀ hy ⟨?_, hyb.le⟩
  push_cast
  linarith [Int.le_ceil x₀, (Nat.cast_nonneg m : (0 : ℝ) ≤ m)]

/-- Section 0.3: an interval that is not bounded below contains infinitely many locally
admissible points. -/
theorem admissible_infinite_of_not_bddBelow (r n : ℕ) {I : Set ℝ} (hI : I.OrdConnected)
    (hne : I.Nonempty) (hlb : ¬ BddBelow I) :
    {x | x ∈ I ∧ LocallyAdmissible r n x}.Infinite := by
  obtain ⟨x₀, hx₀⟩ := hne
  refine Set.infinite_of_injective_forall_mem (f := fun m : ℕ => ((⌊x₀⌋ - m : ℤ) : ℝ))
    (fun m m' h => by simpa using h) fun m => ⟨?_, admissible_intCast r n _⟩
  obtain ⟨y, hy, hyb⟩ := not_bddBelow_iff.1 hlb ((⌊x₀⌋ - m : ℤ) : ℝ)
  refine hI.out hy hx₀ ⟨hyb.le, ?_⟩
  push_cast
  linarith [Int.floor_le x₀, (Nat.cast_nonneg m : (0 : ℝ) ≤ m)]

/-! ## The examples at `n = 2` and `n = 3` -/

/-- When `m_p = 1` and `p ≤ r + 1`, every residue modulo `p` lies in `S_p` (used for the
examples at `n = 2` and `n = 3`). -/
theorem mem_S_of_mp_eq_one {r n p : ℕ} [NeZero p] (hm : mp n p = 1) (hp : p ≤ r + 1)
    (s : ZMod p) : s ∈ S r n p := by
  have hs := ZMod.val_lt s
  rw [← ZMod.natCast_zmod_val s]
  exact ⟨fun _ => s.val, fun _ => show s.val ≤ r by omega, by rw [hm]; simp [digitResidue]⟩

/-- Section 0.3: for `n = 2` and `r ≥ 1` the locally admissible points are the integers and
the half-integers, the points `b / 2`. -/
theorem admissible_two_iff {r : ℕ} (hr : 1 ≤ r) (x : ℝ) :
    LocallyAdmissible r 2 x ↔ ∃ b : ℤ, x = (b : ℝ) / 2 := by
  have hL : Nat.lcmUpto 2 = 2 := by decide
  constructor
  · rintro ⟨b, hb, -⟩
    exact ⟨b, by simpa [hL] using hb⟩
  · rintro ⟨b, rfl⟩
    refine ⟨b, by simp [hL], fun p hp hp2 => ?_⟩
    obtain rfl := le_antisymm hp2 hp.two_le
    exact mem_S_of_mp_eq_one (by decide) (by omega) _

/-- Section 0.3: for `n = 2` the interval `[1/8, 1/4]` contains no locally admissible point. -/
theorem no_admissible_Icc_eighth_quarter (r : ℕ) :
    ¬ ∃ x ∈ Set.Icc (1 / 8 : ℝ) (1 / 4), LocallyAdmissible r 2 x := by
  rintro ⟨x, ⟨h1, h2⟩, b, rfl, -⟩
  rw [(by decide : Nat.lcmUpto 2 = 2)] at h1 h2
  push_cast at h1 h2
  have h3 : (0 : ℝ) < b := by linarith
  have h4 : (b : ℝ) < 1 := by linarith
  have h5 : (0 : ℤ) < b := by exact_mod_cast h3
  have h6 : b < (1 : ℤ) := by exact_mod_cast h4
  omega

/-- Section 0.2: `1/6 ∉ V_2(3)`. -/
theorem sixth_not_mem_V : (1 / 6 : ℝ) ∉ V 2 3 := by
  rintro ⟨a, -, h⟩
  simp only [digitSum, Finset.sum_Icc_succ_top (by norm_num : 1 ≤ 3),
    Finset.sum_Icc_succ_top (by norm_num : 1 ≤ 2), Finset.Icc_self, Finset.sum_singleton] at h
  have h' : ((6 * a 1 + 3 * a 2 + 2 * a 3 : ℕ) : ℝ) = 1 := by push_cast; linarith
  have h'' : 6 * a 1 + 3 * a 2 + 2 * a 3 = 1 := by exact_mod_cast h'
  omega

/-- Section 0.2: `−5/3` is not in the signed sumset at `n = 3`. -/
theorem neg_five_thirds_not_mem_signedSumset : (-5 / 3 : ℝ) ∉ signedSumset 3 := by
  rintro ⟨ε, hε, h⟩
  simp only [Finset.sum_Icc_succ_top (by norm_num : 1 ≤ 3),
    Finset.sum_Icc_succ_top (by norm_num : 1 ≤ 2), Finset.Icc_self, Finset.sum_singleton] at h
  have h' : ((6 * ε 1 + 3 * ε 2 + 2 * ε 3 : ℤ) : ℝ) = -10 := by push_cast; linarith
  have h'' : 6 * ε 1 + 3 * ε 2 + 2 * ε 3 = -10 := by exact_mod_cast h'
  have := hε 1; have := hε 2; have := hε 3
  omega

/-- Section 0.2: `−5/3` is locally admissible for the signed sumset at `n = 3`, as
`−5/3 + H_3 = 1/6 = 1/L_3` is locally admissible for `r = 2`. -/
theorem neg_five_thirds_signedAdmissible : SignedLocallyAdmissible 3 (-5 / 3) := by
  have hH : (harmonic 3 : ℝ) = 11 / 6 := by rw [harmonic]; norm_num [Finset.sum_range_succ]
  rw [SignedLocallyAdmissible, hH]
  refine ⟨1, by rw [(by decide : Nat.lcmUpto 3 = 6)]; norm_num, fun p hp hp3 => ?_⟩
  have h2 := hp.two_le
  interval_cases p
  · exact mem_S_of_mp_eq_one (by decide) (by omega) _
  · exact mem_S_of_mp_eq_one (by decide) (by omega) _

/-! ## Remark 5.2: `E₀` vanishes at `0` -/

/-- Remark 5.2: `d_p(0) = 0`, from the zero digit vector. -/
theorem d_zero (r n p : ℕ) : d r n p 0 = 0 := by
  have h := d_le (r := r) (n := n) (p := p) (a := fun _ => 0) (fun _ => Nat.zero_le _)
  simp only [digitResidue, digitSum, Nat.cast_zero, zero_mul, zero_div,
    Finset.sum_const_zero] at h
  exact le_antisymm h (Remarks.d_nonneg' r n p 0)

/-- Remark 5.2: `E₀(0) = 0` for every `n`, since `s_p(0) = 0` and `d_p(0) = 0`. -/
theorem E0_zero (r n : ℕ) : Remarks.E0 r n 0 = 0 := by
  simp [Remarks.E0, sres, d_zero]

/-! ## Step 4b: the sharper form of (4.9) -/

/-- Step 4b, the remark after (4.9): the bound `2F/n`, with no divisibility condition. The
later steps use only the bound `4F/n` of `d_div_le_dilate`. -/
theorem d_div_le_dilate_two {r n : ℕ} (hr : 1 ≤ r) {F : ℕ} (hF : 1 ≤ F) (hcov : CoverAt n F)
    {p : ℕ} (hp : p ∈ largePrimes n) (hpy : p ≤ n / F) (s : ZMod p) :
    d r n p s / p ≤ 2 * F / n := by
  obtain ⟨hpp, hpn, hn2⟩ := mem_largePrimes.1 hp
  have hm : mp n p = n / p := mp_eq_div hpp hpn hn2
  have hpF : p * F ≤ n := (Nat.le_div_iff_mul_le (by omega)).1 hpy
  set T := mp n p / F with hT
  have hTeq : T = n / (p * F) := by rw [hT, hm, Nat.div_div_eq_div_mul]
  have hT1 : 1 ≤ T := by
    rw [hTeq]; exact (Nat.le_div_iff_mul_le (Nat.mul_pos hpp.pos (by omega))).2 (by omega)
  have hmp : mp n p < p := by
    rw [hm]; exact (Nat.div_lt_iff_lt_mul hpp.pos).2 (by nlinarith)
  have hTp : T < p := lt_of_le_of_lt (Nat.div_le_self _ _) hmp
  obtain ⟨B, hB, hres, hsum⟩ := hcov p hpp hpn ((T : ZMod p) * s)
  have hB' : ∀ b ∈ B, 1 ≤ b ∧ T * b ≤ mp n p := fun b hb =>
    ⟨(hB b hb).1, (Nat.mul_le_mul_left T (hB b hb).2).trans (Nat.div_mul_le_self _ _)⟩
  have h1 := d_le_of_cover hr hpp hT1 hTp hB' s hres
  have hTpos : (0 : ℝ) < T := by exact_mod_cast hT1
  have h2 : d r n p s ≤ 1 / T := h1.trans (div_le_div_of_nonneg_right hsum hTpos.le)
  -- `n < (T + 1) p F ≤ 2 T p F`
  have hkey : n < 2 * F * (T * p) := by
    have hdm := Nat.div_add_mod n (p * F)
    have hmod := Nat.mod_lt n (Nat.mul_pos hpp.pos (show 0 < F by omega))
    rw [← hTeq] at hdm
    have : p * F ≤ p * F * T := Nat.le_mul_of_pos_right _ hT1
    nlinarith
  have hkey' : (n : ℝ) ≤ 2 * F * (T * p) := by exact_mod_cast hkey.le
  have hp' : (0 : ℝ) < p := by exact_mod_cast hpp.pos
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  calc d r n p s / p ≤ 1 / T / p := div_le_div_of_nonneg_right h2 hp'.le
    _ = 1 / (T * p) := by rw [div_div]
    _ ≤ 2 * F / n := by
        rw [div_le_div_iff₀ (by positivity) hn']
        linarith

/-! ## The windows of (b) -/

/-- `Φ(z) > 0` for every real `z`: the standard Gaussian law charges every half-line. -/
theorem Phi_pos (z : ℝ) : 0 < Phi z := by
  rw [Phi_eq_gaussianReal]
  refine ENNReal.toReal_pos ?_ (measure_ne_top _ _)
  intro h0
  have := gaussianReal_absolutelyContinuous' (0 : ℝ) one_ne_zero h0
  rw [Real.volume_Iic] at this
  exact ENNReal.top_ne_zero this

/-- Step 7b, "0 < 𝒩 < ∞ for all large n": a quotient of counts that tends to `Φ(z)` has, for
all large `n`, a denominator that counts a finite nonempty set. -/
theorem eventually_finite_nonempty_of_tendsto {A B : ℕ → Set ℝ} {z : ℝ}
    (hlim : Tendsto (fun n => ((A n).ncard : ℝ) / ((B n).ncard : ℝ)) atTop (𝓝 (Phi z))) :
    ∀ᶠ n in atTop, (B n).Finite ∧ (B n).Nonempty := by
  filter_upwards [hlim.eventually (eventually_gt_nhds (Phi_pos z))] with n hn
  have hB : (B n).ncard ≠ 0 := by
    intro h0
    rw [h0, Nat.cast_zero, div_zero] at hn
    exact lt_irrefl _ hn
  exact ⟨Set.finite_of_ncard_ne_zero hB, Set.nonempty_of_ncard_ne_zero hB⟩

end HarmonicDigitSumsGaussianEdgeAndThreshold
