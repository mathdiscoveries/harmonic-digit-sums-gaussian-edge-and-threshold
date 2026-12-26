/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import HarmonicDigitSumsGaussianEdgeAndThreshold.Main
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Sanity tests and hypothesis witnesses

Named theorems only, with no `sorry` and no `native_decide`.

1. A witness for the binders and hypotheses of each claim of `Challenge.lean` that has
   binders (`signed_transfer` has none).
2. For every definition of `Challenge.lean`, one test that holds and one test whose
   conclusion is a negation of a statement about that definition.
-/

@[expose] public section

namespace HarmonicDigitSumsGaussianEdgeAndThresholdSanity

open HarmonicDigitSumsGaussianEdgeAndThreshold Finset

/-! ## 1. Hypothesis witnesses -/

/-- Binder witness for `mu_asymptotic`. -/
theorem mu_asymptotic_nonvacuous : ∃ (r : ℕ) (_ : 1 ≤ r), True := ⟨1, le_rfl, trivial⟩

/-- Binder witness for `W_asymptotic`. -/
theorem W_asymptotic_nonvacuous : ∃ (r : ℕ) (_ : 1 ≤ r), True := ⟨1, le_rfl, trivial⟩

/-- Binder witness for `sigma_asymptotic`. -/
theorem sigma_asymptotic_nonvacuous : ∃ (r : ℕ) (_ : 1 ≤ r), True := ⟨1, le_rfl, trivial⟩

/-- Binder witness for `gaussian_edge`. -/
theorem gaussian_edge_nonvacuous : ∃ (r : ℕ) (_ : 1 ≤ r), True := ⟨1, le_rfl, trivial⟩

/-- Binder witness for `threshold`. -/
theorem threshold_nonvacuous : ∃ (r : ℕ) (_ : 1 ≤ r) (c : ℝ) (_ : 0 < c), True :=
  ⟨1, le_rfl, 1, one_pos, trivial⟩

/-- Binder witness for `count`. -/
theorem count_nonvacuous : ∃ (r : ℕ) (_ : 1 ≤ r), True := ⟨1, le_rfl, trivial⟩

/-- Binder witness for `signedSumset_eq`. -/
theorem signedSumset_eq_nonvacuous : ∃ (_n : ℕ), True := ⟨2, trivial⟩

/-- Binder witness for `harmonic_digit_sums_edge`. -/
theorem harmonic_digit_sums_edge_nonvacuous : ∃ (r : ℕ) (_ : 1 ≤ r), True :=
  ⟨1, le_rfl, trivial⟩

/-! ## 2. Definition tests -/

/-! ### `l`, `u`, `E` -/

theorem l_one : l 1 = 0 := by simp [l]

theorem l_one_ne : l 1 ≠ 1 := by simp [l]

theorem l_two : l 2 = Real.log 2 := by simp [l]

theorem u_one : u 1 = 0 := by simp [u]

theorem u_one_ne : u 1 ≠ 1 := by simp [u]

theorem E_one : E 1 = 0 := by simp [E, u, l]

theorem E_one_ne : E 1 ≠ 1 := by simp [E, u, l]

/-! ### `digitSum`, `digitResidue`, `V` -/

theorem digitSum_two_ones : digitSum 2 (fun _ => 1) = 3 / 2 := by
  simp [digitSum, Finset.sum_Icc_succ_top]
  norm_num

theorem digitSum_two_ones_ne : digitSum 2 (fun _ => 1) ≠ 2 := by
  rw [digitSum_two_ones]; norm_num

theorem digitResidue_three_one : digitResidue 3 1 (fun _ => 1) = 1 := by
  simp [digitResidue]

theorem digitResidue_three_one_ne : digitResidue 3 1 (fun _ => 1) ≠ 2 := by
  rw [digitResidue_three_one]; decide

theorem V_three_halves : (3 / 2 : ℝ) ∈ V 1 2 :=
  ⟨fun _ => 1, fun _ => le_rfl, digitSum_two_ones⟩

/-- Helper for `two_not_mem_V`. -/
theorem V_one_two_le {x : ℝ} (hx : x ∈ V 1 2) : x ≤ 3 / 2 := by
  obtain ⟨a, ha, rfl⟩ := hx
  have h1 : (a 1 : ℝ) ≤ 1 := by exact_mod_cast ha 1
  have h2 : (a 2 : ℝ) ≤ 1 := by exact_mod_cast ha 2
  simp [digitSum, Finset.sum_Icc_succ_top]
  linarith

theorem two_not_mem_V : (2 : ℝ) ∉ V 1 2 := fun h => by
  have := V_one_two_le h; norm_num at this

/-! ### `Qp`, `mp`, `cp` -/

theorem Qp_six_two : Qp 6 2 = 4 := by decide

theorem Qp_six_two_ne : Qp 6 2 ≠ 8 := by decide

theorem mp_six_two : mp 6 2 = 1 := by decide

theorem mp_six_two_ne : mp 6 2 ≠ 3 := by decide

theorem cp_six_two : cp 6 2 = 15 := by decide

theorem cp_six_two_ne : cp 6 2 ≠ 30 := by decide

/-! ### `S`, `d` -/

theorem mp_three_three : mp 3 3 = 1 := by decide

/-- Helper for the tests of `S 1 3 3` and `d 1 3 3`. -/
theorem digitResidue_three_one_eq (a : ℕ → ℕ) : digitResidue 3 1 a = (a 1 : ZMod 3) := by
  simp [digitResidue]

theorem one_mem_S : (1 : ZMod 3) ∈ S 1 3 3 :=
  ⟨fun _ => 1, fun _ => le_rfl, by rw [mp_three_three, digitResidue_three_one]⟩

theorem two_not_mem_S : (2 : ZMod 3) ∉ S 1 3 3 := by
  rintro ⟨a, ha, h⟩
  rw [mp_three_three, digitResidue_three_one_eq] at h
  have h1 := ha 1
  interval_cases hv : a 1 <;> simp_all <;> revert h <;> decide

/-- Helper for `d_three_one`: the set whose infimum defines `d 1 3 3 1`. -/
theorem d_set_eq :
    {w : ℝ | ∃ a : ℕ → ℕ, (∀ j, a j ≤ 1) ∧ digitResidue 3 (mp 3 3) a = 1 ∧
      digitSum (mp 3 3) a = w} = {1} := by
  ext w
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, mp_three_three, digitResidue_three_one_eq]
  constructor
  · rintro ⟨a, ha, h, rfl⟩
    have h1 := ha 1
    interval_cases hv : a 1
    · simp at h
    · simp [digitSum, hv]
  · rintro rfl
    exact ⟨fun _ => 1, fun _ => le_rfl, by simp, by simp [digitSum]⟩

theorem d_three_one : d 1 3 3 1 = 1 := by
  rw [d, d_set_eq, csInf_singleton]

theorem d_three_one_ne : d 1 3 3 1 ≠ 0 := by
  rw [d_three_one]; norm_num

/-! ### `LocallyAdmissible` -/

theorem cp_two_two : cp 2 2 = 1 := by decide

theorem mp_two_two : mp 2 2 = 1 := by decide

theorem one_mem_S_two (r : ℕ) (hr : 1 ≤ r) : (1 : ZMod 2) ∈ S r 2 2 :=
  ⟨fun _ => 1, fun _ => hr, by rw [mp_two_two]; simp [digitResidue]⟩

theorem half_admissible : LocallyAdmissible 1 2 (1 / 2) := by
  refine ⟨1, by rw [(by decide : Nat.lcmUpto 2 = 2)]; norm_num, fun p hp hp2 => ?_⟩
  obtain rfl := le_antisymm hp2 hp.two_le
  rw [cp_two_two]
  simpa using one_mem_S_two 1 le_rfl

theorem third_not_admissible : ¬ LocallyAdmissible 1 2 (1 / 3) := by
  rintro ⟨b, hb, -⟩
  rw [(by decide : Nat.lcmUpto 2 = 2)] at hb
  have h : (3 : ℝ) * b = 2 := by push_cast at hb; linarith [hb]
  have h' : (3 : ℤ) * b = 2 := by exact_mod_cast h
  omega

/-! ### `largePrimes`, `Tuples`, `X` -/

theorem five_mem_largePrimes : 5 ∈ largePrimes 10 := by decide

theorem three_not_mem_largePrimes : 3 ∉ largePrimes 10 := by decide

theorem largePrimes_one : largePrimes 1 = ∅ := by decide

theorem zero_mem_S (r n p : ℕ) : (0 : ZMod p) ∈ S r n p :=
  ⟨fun _ => 0, fun _ => Nat.zero_le _, by simp [digitResidue]⟩

theorem zero_mem_Tuples : (fun _ => 0) ∈ Tuples 1 3 := fun p =>
  ⟨fun _ => zero_mem_S 1 3 p, fun _ => rfl⟩

theorem one_not_mem_Tuples : (fun _ => 1) ∉ Tuples 1 1 := fun h => by
  have := (h 0).2 (by decide)
  exact one_ne_zero this

theorem largePrimes_two : largePrimes 2 = {2} := by decide

/-- Helper for `d_two_set_eq`. -/
theorem digitResidue_one (p : ℕ) (a : ℕ → ℕ) : digitResidue p 1 a = (a 1 : ZMod p) := by
  simp [digitResidue]

/-- Helper for `d_two`: the set whose infimum defines `d 1 2 2 s`. -/
theorem d_two_set_eq (s : ZMod 2) :
    {w : ℝ | ∃ a : ℕ → ℕ, (∀ j, a j ≤ 1) ∧ digitResidue 2 (mp 2 2) a = s ∧
      digitSum (mp 2 2) a = w} = {(s.val : ℝ)} := by
  ext w
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, mp_two_two]
  constructor
  · rintro ⟨a, ha, h, rfl⟩
    have h1 := ha 1
    rw [digitResidue_one] at h
    subst h
    simp only [digitSum, Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, div_one]
    interval_cases hv : a 1
    · simp
    · rfl
  · rintro rfl
    refine ⟨fun _ => s.val, fun _ => ?_, ?_, ?_⟩
    · show s.val ≤ 1
      have := ZMod.val_lt s; omega
    · simp [digitResidue]
    · simp [digitSum]

theorem d_two (s : ZMod 2) : d 1 2 2 s = s.val := by
  rw [d, d_two_set_eq, csInf_singleton]

theorem X_two_one : X 1 2 (fun _ => 1) = 1 / 2 := by
  rw [X, largePrimes_two, Finset.sum_singleton, d_two]
  norm_num [ZMod.val_one]

theorem X_two_zero_ne : X 1 2 (fun _ => 0) ≠ 1 / 2 := by
  rw [X, largePrimes_two, Finset.sum_singleton, d_two]
  norm_num

/-! ### `mu`, `sigma`, `W` at `n = 1`, where there is no prime `p ≤ n` -/

theorem Tuples_one (r : ℕ) : Tuples r 1 = {fun _ => 0} := by
  ext t
  simp only [Tuples, largePrimes_one, Finset.notMem_empty, false_imp_iff, true_and,
    not_false_eq_true, forall_const, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  exact ⟨fun h => funext h, fun h p => by rw [h]⟩

theorem X_one (r : ℕ) (t : (p : ℕ) → ZMod p) : X r 1 t = 0 := by
  simp [X, largePrimes_one]

theorem mu_one (r : ℕ) : mu r 1 = 0 := by
  simp [mu, Tuples_one, X_one]

theorem mu_one_ne (r : ℕ) : mu r 1 ≠ 1 := by
  rw [mu_one]; norm_num

theorem sigma_one (r : ℕ) : sigma r 1 = 0 := by
  simp [sigma, Tuples_one, X_one, mu_one]

theorem sigma_one_ne (r : ℕ) : sigma r 1 ≠ 1 := by
  rw [sigma_one]; norm_num

theorem W_one (r : ℕ) : W r 1 = 0 := by
  simp [W, Tuples_one, X_one]

theorem W_one_ne (r : ℕ) : W r 1 ≠ 1 := by
  rw [W_one]; norm_num

/-! ### `K`, `proportion` -/

/-- Helper for the tests of `K` and `proportion` at `n = 1`. -/
theorem admissible_one_iff (r : ℕ) (x : ℝ) :
    LocallyAdmissible r 1 x ↔ ∃ b : ℤ, x = b := by
  constructor
  · rintro ⟨b, hb, -⟩
    exact ⟨b, by simpa [(by decide : Nat.lcmUpto 1 = 1)] using hb⟩
  · rintro ⟨b, rfl⟩
    refine ⟨b, by simp [(by decide : Nat.lcmUpto 1 = 1)], fun p hp hp1 => absurd hp1 (by have := hp.two_le; omega)⟩

theorem K_one (r : ℕ) : K r 1 = 1 := by
  have : {x : ℝ | LocallyAdmissible r 1 x ∧ 0 ≤ x ∧ x < 1} = {0} := by
    ext x
    simp only [admissible_one_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨b, rfl⟩, h0, h1⟩
      have h0' : (0 : ℤ) ≤ b := by exact_mod_cast h0
      have h1' : b < 1 := by exact_mod_cast h1
      have : b = 0 := by omega
      simp [this]
    · rintro rfl
      exact ⟨⟨0, by simp⟩, le_rfl, one_pos⟩
  rw [K, this, Set.ncard_singleton]

theorem K_one_ne (r : ℕ) : K r 1 ≠ 0 := by
  rw [K_one]; norm_num

/-- Helper for `proportion_one`. -/
theorem V_one_one : V 1 1 = {0, 1} := by
  ext x
  simp only [V, digitSum, Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, div_one,
    Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨a, ha, rfl⟩
    have := ha 1
    interval_cases a 1 <;> simp
  · rintro (rfl | rfl)
    · exact ⟨fun _ => 0, fun _ => Nat.zero_le _, by simp⟩
    · exact ⟨fun _ => 1, fun _ => le_rfl, by simp⟩

/-- Helper for `proportion_one`. -/
theorem admissible_Icc_one :
    {x : ℝ | x ∈ Set.Icc (0 : ℝ) 2 ∧ LocallyAdmissible 1 1 x} = {0, 1, 2} := by
  ext x
  simp only [admissible_one_iff, Set.mem_ofPred_eq, Set.mem_Icc, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨h0, h2⟩, b, rfl⟩
    have h0' : (0 : ℤ) ≤ b := by exact_mod_cast h0
    have h2' : b ≤ 2 := by exact_mod_cast h2
    interval_cases b <;> simp
  · rintro (rfl | rfl | rfl)
    · exact ⟨⟨le_rfl, by norm_num⟩, 0, by simp⟩
    · exact ⟨⟨by norm_num, by norm_num⟩, 1, by simp⟩
    · exact ⟨⟨by norm_num, le_rfl⟩, 2, by simp⟩

theorem proportion_one :
    proportion 1 1 (Set.Icc 0 2) = 2 / 3 := by
  have hV : {x : ℝ | x ∈ Set.Icc (0 : ℝ) 2 ∧ LocallyAdmissible 1 1 x ∧ x ∈ V 1 1} =
      {0, 1} := by
    ext x
    constructor
    · rintro ⟨-, -, hx⟩
      rwa [V_one_one] at hx
    · intro hx
      rw [V_one_one] at ⊢
      rcases hx with rfl | rfl
      · exact ⟨⟨le_rfl, by norm_num⟩, (admissible_one_iff 1 0).2 ⟨0, by simp⟩, by simp⟩
      · exact ⟨⟨by norm_num, by norm_num⟩, (admissible_one_iff 1 1).2 ⟨1, by simp⟩, by simp⟩
  rw [proportion, hV, admissible_Icc_one, Set.ncard_pair (by norm_num),
    Set.ncard_insert_of_notMem (by norm_num), Set.ncard_pair (by norm_num)]
  norm_num

theorem proportion_one_ne :
    proportion 1 1 (Set.Icc 0 2) ≠ 1 := by
  rw [proportion_one]; norm_num

/-! ### `Phi` -/

theorem Phi_zero : Phi 0 = 1 / 2 := by
  have hI : ∫ t in Set.Iic (0 : ℝ), Real.exp (-(t ^ 2) / 2) =
      Real.sqrt (Real.pi / (1 / 2)) / 2 := by
    have h := integral_comp_neg_Iic (0 : ℝ) (fun t : ℝ => Real.exp (-(1 / 2) * t ^ 2))
    simp only [neg_zero, neg_sq] at h
    rw [integral_gaussian_Ioi] at h
    rw [← h]
    congr 1
    ext t
    ring_nf
  rw [Phi, MeasureTheory.integral_const_mul, hI]
  have h2 : Real.pi / (1 / 2) = 2 * Real.pi := by ring
  rw [h2]
  have hpos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.2 (by positivity)
  field_simp

theorem Phi_zero_ne : Phi 0 ≠ 1 := by
  rw [Phi_zero]; norm_num

/-! ### `signedSumset`, `SignedLocallyAdmissible`, `signedProportion` -/

theorem half_mem_signedSumset : (1 / 2 : ℝ) ∈ signedSumset 2 := by
  refine ⟨fun k => if k = 2 then 1 else 0, fun k => ?_, ?_⟩
  · by_cases hk : k = 2 <;> simp [hk]
  · simp [Finset.sum_Icc_succ_top]

theorem two_not_mem_signedSumset : (2 : ℝ) ∉ signedSumset 2 := by
  rintro ⟨ε, hε, h⟩
  have h1 : (ε 1 : ℝ) ≤ 1 := by exact_mod_cast (hε 1).2
  have h2 : (ε 2 : ℝ) ≤ 1 := by exact_mod_cast (hε 2).2
  simp [Finset.sum_Icc_succ_top] at h
  linarith

theorem signed_zero_admissible : SignedLocallyAdmissible 2 0 := by
  rw [SignedLocallyAdmissible, zero_add,
    (by rw [harmonic]; norm_num [Finset.sum_range_succ] : (harmonic 2 : ℝ) = 3 / 2)]
  refine ⟨3, by rw [(by decide : Nat.lcmUpto 2 = 2)]; norm_num, fun p hp hp2 => ?_⟩
  obtain rfl := le_antisymm hp2 hp.two_le
  rw [cp_two_two]
  have : ((3 : ℤ) : ZMod 2) = 1 := by decide
  rw [this]
  simpa using one_mem_S_two 2 (by norm_num)

theorem signed_half_not_admissible : ¬ SignedLocallyAdmissible 1 (1 / 2) := by
  rw [SignedLocallyAdmissible, admissible_one_iff]
  rintro ⟨b, hb⟩
  have h1 : (harmonic 1 : ℝ) = 1 := by simp
  rw [h1] at hb
  have h : (2 : ℝ) * b = 3 := by linarith
  have h' : (2 : ℤ) * b = 3 := by exact_mod_cast h
  omega

/-- Helper for `signedProportion_one`. -/
theorem signedSumset_one : signedSumset 1 = {-1, 0, 1} := by
  ext y
  simp only [signedSumset, Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, div_one,
    Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨ε, hε, rfl⟩
    have := hε 1
    have : ε 1 = -1 ∨ ε 1 = 0 ∨ ε 1 = 1 := by omega
    rcases this with h | h | h <;> simp [h]
  · rintro (rfl | rfl | rfl)
    · exact ⟨fun _ => -1, fun _ => by norm_num, by simp⟩
    · exact ⟨fun _ => 0, fun _ => by norm_num, by simp⟩
    · exact ⟨fun _ => 1, fun _ => by norm_num, by simp⟩

/-- Helper for `signedProportion_one`. -/
theorem signed_admissible_one_iff (y : ℝ) :
    SignedLocallyAdmissible 1 y ↔ ∃ b : ℤ, y = b := by
  rw [SignedLocallyAdmissible, admissible_one_iff]
  have h1 : (harmonic 1 : ℝ) = 1 := by simp
  rw [h1]
  constructor
  · rintro ⟨b, hb⟩; exact ⟨b - 1, by push_cast; linarith⟩
  · rintro ⟨b, rfl⟩; exact ⟨b + 1, by push_cast; ring⟩

theorem signedProportion_one :
    signedProportion 1 (Set.Icc (-2) 0) = 2 / 3 := by
  have hA : {y : ℝ | y ∈ Set.Icc (-2 : ℝ) 0 ∧ SignedLocallyAdmissible 1 y} = {-2, -1, 0} := by
    ext y
    simp only [signed_admissible_one_iff, Set.mem_ofPred_eq, Set.mem_Icc, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨h0, h2⟩, b, rfl⟩
      have h0' : (-2 : ℤ) ≤ b := by exact_mod_cast h0
      have h2' : b ≤ 0 := by exact_mod_cast h2
      interval_cases b <;> simp
    · rintro (rfl | rfl | rfl)
      · exact ⟨⟨le_rfl, by norm_num⟩, -2, by simp⟩
      · exact ⟨⟨by norm_num, by norm_num⟩, -1, by simp⟩
      · exact ⟨⟨by norm_num, le_rfl⟩, 0, by simp⟩
  have hB : {y : ℝ | y ∈ Set.Icc (-2 : ℝ) 0 ∧ SignedLocallyAdmissible 1 y ∧
      y ∈ signedSumset 1} = {-1, 0} := by
    ext y
    rw [signedSumset_one]
    simp only [signed_admissible_one_iff, Set.mem_ofPred_eq, Set.mem_Icc, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨h0, h2⟩, -, h | h | h⟩
      · exact Or.inl h
      · exact Or.inr h
      · subst h; norm_num at h2
    · rintro (rfl | rfl)
      · exact ⟨⟨by norm_num, by norm_num⟩, ⟨-1, by simp⟩, Or.inl rfl⟩
      · exact ⟨⟨by norm_num, le_rfl⟩, ⟨0, by simp⟩, Or.inr (Or.inl rfl)⟩
  rw [signedProportion, hA, hB, Set.ncard_pair (by norm_num),
    Set.ncard_insert_of_notMem (by norm_num), Set.ncard_pair (by norm_num)]
  norm_num

theorem signedProportion_one_ne :
    signedProportion 1 (Set.Icc (-2) 0) ≠ 1 := by
  rw [signedProportion_one]; norm_num

end HarmonicDigitSumsGaussianEdgeAndThresholdSanity
