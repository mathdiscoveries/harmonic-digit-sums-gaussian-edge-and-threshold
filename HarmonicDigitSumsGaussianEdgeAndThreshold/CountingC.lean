/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import HarmonicDigitSumsGaussianEdgeAndThreshold.CountingB

/-!
# Lemma 3.1 and (4.13): at most `√n` primes of `(n/Z, n]` are not injective

The bounds of `CountingA` and `CountingB` are made explicit with Chebyshev's bound
`ψ(x) ≤ (log 4 + 4) x` (Mathlib's `Chebyshev.psi_le_const_mul_self`, in place of (P1)), the
prime count `π(x) ≤ C x / log x` (`PiUpperProp`) and the reciprocal sum (3.3)
(`RecipProp`), at the heights `Z = ⌊l u / (log u)²⌋` and `Y = ⌊l / u⌋`:

* `|bad| ≤ Z (C + log Z − log Y) / log Y ≤ 6 l / log u` (the bound on `|𝒟_z|`);
* `log |V_r(Z)| ≤ log (2rZ) + (log 4 + 4) Y + |bad| log (r + 1) = o(l)` (Lemma 3.1);
* `#{p non-injective} ≤ |V_r(Z)|² log (r Z L_Z) / log 2 ≤ √n` ((4.13)).

The written proof takes `Y = z / log z`. Here `Y = ⌊l / u⌋` is asymptotically smaller at
`z = Z`, and the bound it gives is still `log |V_r(Z)| = o(l)`, which is all that is needed.
-/

@[expose] public section

namespace HarmonicDigitSumsGaussianEdgeAndThreshold

open Finset Filter
open scoped Classical

/-- (P1), upper half: `log L_N = ψ(N) ≤ (log 4 + 4) N` (Chebyshev). -/
theorem log_lcmUpto_le (N : ℕ) : Real.log (Nat.lcmUpto N) ≤ (Real.log 4 + 4) * N := by
  rw [← Chebyshev.psi_eq_log_lcmUpto]; exact Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg N)

/-- The bound on `|𝒟_z|` in Lemma 3.1: `|bad| ≤ Z (C_π + C_R + log Z − log Y) / log Y`, from
the primes `p ≤ Y` (each contributing `Z / p^{a} < Z / Y`) and the primes `Y < p ≤ Z`
(contributing `Z / p`). -/
theorem card_badSet_real_le {Cπ CR : ℝ}
    (hπ : ∀ x : ℕ, 2 ≤ x → ((primesIoc 0 x).card : ℝ) ≤ Cπ * x / Real.log x)
    (hR : ∀ y N : ℕ, 2 ≤ y → y ≤ N →
      ∑ p ∈ primesIoc y N, (1 : ℝ) / p ≤ (Real.log N - Real.log y + CR) / Real.log y)
    {Y Z : ℕ} (hY : 2 ≤ Y) (hYZ : Y ≤ Z) :
    ((badSet Z Y).card : ℝ) ≤ Z * (Cπ + CR + Real.log Z - Real.log Y) / Real.log Y := by
  have hY0 : (0 : ℝ) < Y := by exact_mod_cast (show 0 < Y by omega)
  have hlogY : 0 < Real.log Y := Real.log_pos (by exact_mod_cast (show 1 < Y by omega))
  have h1 : ((badSet Z Y).card : ℝ) ≤
      ∑ p ∈ primesIoc 0 Z, ((Z / p ^ (Nat.log p Y + 1) : ℕ) : ℝ) := by
    exact_mod_cast card_badSet_le Z Y
  rw [← Finset.sum_filter_add_sum_filter_not (primesIoc 0 Z) (fun p => p ≤ Y)] at h1
  have hsub : (primesIoc 0 Z).filter (fun p => p ≤ Y) ⊆ primesIoc 0 Y := by
    intro p hp
    simp only [primesIoc, Finset.mem_filter, Finset.mem_Ioc] at hp ⊢
    exact ⟨⟨hp.1.1.1, hp.2⟩, hp.1.2⟩
  have h2 : ∑ p ∈ (primesIoc 0 Z).filter (fun p => p ≤ Y),
      ((Z / p ^ (Nat.log p Y + 1) : ℕ) : ℝ) ≤ ((primesIoc 0 Y).card : ℝ) * (Z / Y) := by
    calc _ ≤ ∑ _p ∈ (primesIoc 0 Z).filter (fun p => p ≤ Y), (Z : ℝ) / Y := by
          refine Finset.sum_le_sum fun p hp => ?_
          simp only [primesIoc, Finset.mem_filter] at hp
          have hq : Y < p ^ (Nat.log p Y + 1) := Nat.lt_pow_succ_log_self hp.1.2.one_lt Y
          refine (Nat.cast_div_le).trans ?_
          exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hY0 (by exact_mod_cast hq.le)
      _ ≤ ∑ _p ∈ primesIoc 0 Y, (Z : ℝ) / Y :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have hfilt : (primesIoc 0 Z).filter (fun p => ¬ p ≤ Y) = primesIoc Y Z := by
    ext p
    simp only [primesIoc, Finset.mem_filter, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨⟨-, h2⟩, h3⟩, h4⟩; exact ⟨⟨by omega, h2⟩, h3⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨⟨by omega, h2⟩, h3⟩, by omega⟩
  have h3 : ∑ p ∈ (primesIoc 0 Z).filter (fun p => ¬ p ≤ Y),
      ((Z / p ^ (Nat.log p Y + 1) : ℕ) : ℝ) ≤ Z * ∑ p ∈ primesIoc Y Z, (1 : ℝ) / p := by
    rw [hfilt, Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp => ?_
    simp only [primesIoc, Finset.mem_filter, Finset.mem_Ioc] at hp
    rw [Nat.log_of_lt hp.1.1, zero_add, pow_one]
    refine (Nat.cast_div_le).trans (le_of_eq ?_)
    ring
  have h4 := hπ Y hY
  have h5 := hR Y Z hY hYZ
  have hZ0 : (0 : ℝ) ≤ Z := Nat.cast_nonneg _
  calc ((badSet Z Y).card : ℝ)
      ≤ ((primesIoc 0 Y).card : ℝ) * (Z / Y) + Z * ∑ p ∈ primesIoc Y Z, (1 : ℝ) / p := by
        linarith
    _ ≤ (Cπ * Y / Real.log Y) * (Z / Y) +
          Z * ((Real.log Z - Real.log Y + CR) / Real.log Y) := by
        gcongr
    _ = Z * (Cπ + CR + Real.log Z - Real.log Y) / Real.log Y := by
        field_simp; ring

/-- Lemma 3.1 at height `Z`: `log |V_r(Z)| ≤ log (2 r Z) + (log 4 + 4) Y + |bad| log (r + 1)`,
from (3.1) and `log K_Y = ψ(Y)`. -/
theorem log_card_numSet_le {r Z Y : ℕ} (hr : 1 ≤ r) (hZ : 1 ≤ Z) (hYZ : Y ≤ Z) :
    Real.log (numSet r Z).card ≤ Real.log (2 * r * Z) + (Real.log 4 + 4) * Y +
      (badSet Z Y).card * Real.log (r + 1) := by
  have hne : (numSet r Z).Nonempty := Finset.image_nonempty.2 Finset.univ_nonempty
  have hT : (0 : ℝ) < (numSet r Z).card := by exact_mod_cast hne.card_pos
  have hK : (1 : ℝ) ≤ Nat.lcmUpto Y := by exact_mod_cast Nat.lcmUpto_pos Y
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hZ' : (1 : ℝ) ≤ Z := by exact_mod_cast hZ
  have h1 : ((numSet r Z).card : ℝ) ≤
      (2 * r * Z) * Nat.lcmUpto Y * ((r : ℝ) + 1) ^ (badSet Z Y).card := by
    have := card_numSet_le r Z Y hYZ
    have h' : ((numSet r Z).card : ℝ) ≤
        ((r : ℝ) * Z * Nat.lcmUpto Y + 1) * ((r : ℝ) + 1) ^ (badSet Z Y).card := by
      exact_mod_cast this
    refine h'.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    nlinarith [mul_le_mul hr' hZ' zero_le_one (by linarith : (0 : ℝ) ≤ r)]
  have h2 := Real.log_le_log hT h1
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow] at h2
  have h3 := log_lcmUpto_le Y
  linarith

/-- `√n = exp (log n / 2)`, in the form used to compare with `log √n = l / 2`. -/
theorem log_sqrt_nat {n : ℕ} : Real.log (Real.sqrt n) = l n / 2 :=
  Real.log_sqrt (Nat.cast_nonneg n)

set_option maxHeartbeats 1000000 in
/-- (4.13): for all large `n`, at most `√n` primes `p ∈ (n/Z, n]` with `Z = ⌊l u / (log u)²⌋`
are not injective. -/
theorem few_noninjective (hrec : RecipProp) (hpi : PiUpperProp) (r : ℕ) (hr : 1 ≤ r) :
    ∀ᶠ n : ℕ in atTop, (((largePrimes n).filter
      (fun p => n < Zc n * p ∧ ¬ InjectiveP r n p)).card : ℝ) ≤ Real.sqrt n := by
  obtain ⟨CR, hCR0, hR⟩ := hrec
  obtain ⟨Cπ, hCπ0, hπ⟩ := hpi
  obtain ⟨Cψ, hCψ⟩ : ∃ C : ℝ, C = Real.log 4 + 4 := ⟨_, rfl⟩
  have hCψ0 : 0 ≤ Cψ := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ 4 by norm_num); rw [hCψ]; linarith
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hA : (0 : ℝ) < 2 * ((r : ℝ) + 2 + Cψ) := by linarith
  obtain ⟨c0, hc0⟩ : ∃ c : ℝ, c = 2 * Real.log (2 * r) + Real.log (2 * ((r : ℝ) + 2 + Cψ)) :=
    ⟨_, rfl⟩
  have hl : Tendsto l atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hu : Tendsto u atTop atTop := Real.tendsto_log_atTop.comp hl
  have hw : Tendsto (fun n => Real.log (u n)) atTop atTop := Real.tendsto_log_atTop.comp hu
  have hF2 := hl.eventually (Real.isLittleO_log_id_atTop.bound (show (0 : ℝ) < 1 / 48 by norm_num))
  have hF3 := hu.eventually (Real.isLittleO_log_id_atTop.bound (show (0 : ℝ) < 1 / 4 by norm_num))
  filter_upwards [hF2, hF3, hl.eventually_ge_atTop (max 1 (8 * c0)),
    hu.eventually_ge_atTop (max (max 1 (16 * Cψ)) (4 * Real.log 2)),
    hw.eventually_ge_atTop (max (max 1 (Cπ + CR + Real.log 2)) (96 * Real.log (r + 1))),
    eventually_ge_atTop 1] with n h2 h3 h4 h5 h6 hn1
  obtain ⟨L, hL⟩ : ∃ L, L = l n := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U, U = u n := ⟨_, rfl⟩
  obtain ⟨w, hw'⟩ : ∃ w, w = Real.log (u n) := ⟨_, rfl⟩
  have hUL' : Real.log L = U := by rw [hL, hU]; rfl
  have hwU' : Real.log U = w := by rw [hU, hw']
  rw [← hL] at h2 h4
  rw [← hU] at h3 h5
  rw [← hw'] at h6
  rw [← hU] at hw'
  have hL1 : 1 ≤ L := le_trans (le_max_left _ _) h4
  have hLc : 8 * c0 ≤ L := le_trans (le_max_right _ _) h4
  have hU1 : 1 ≤ U := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) h5
  have hUψ : 16 * Cψ ≤ U := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) h5
  have hUl2 : 4 * Real.log 2 ≤ U := le_trans (le_max_right _ _) h5
  have hw1 : 1 ≤ w := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) h6
  have hwC : Cπ + CR + Real.log 2 ≤ w :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) h6
  have hwr : 96 * Real.log (r + 1) ≤ w := le_trans (le_max_right _ _) h6
  have hL0 : 0 < L := by linarith
  have hU0 : 0 < U := by linarith
  have hw0 : 0 < w := by linarith
  have hUL : U ≤ L / 48 := by
    simp only [Real.norm_eq_abs, id, abs_of_nonneg hL0.le, hUL'] at h2
    linarith [le_abs_self U]
  have hwU : w ≤ U / 4 := by
    simp only [Real.norm_eq_abs, id, abs_of_nonneg hU0.le, hwU'] at h3
    linarith [le_abs_self w]
  have hlogr : 0 ≤ Real.log ((r : ℝ) + 1) := Real.log_nonneg (by linarith)
  -- the heights Y and Z
  obtain ⟨Y, hYdef⟩ : ∃ Y : ℕ, Y = ⌊L / U⌋₊ := ⟨_, rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ Z : ℕ, Z = Zc n := ⟨_, rfl⟩
  have hZdef : Z = ⌊L * U / w ^ 2⌋₊ := by rw [hZ, hw', hL, hU]; rfl
  rw [← hZ]
  have hLU : 48 ≤ L / U := by rw [le_div_iff₀ hU0]; linarith
  have hY2 : 2 ≤ Y := by rw [hYdef]; exact Nat.le_floor (by push_cast; linarith)
  have hYle : (Y : ℝ) ≤ L / U := by rw [hYdef]; exact Nat.floor_le (by positivity)
  have hYge : L / (2 * U) ≤ Y := by
    have := Nat.lt_floor_add_one (L / U)
    rw [← hYdef] at this
    rw [show L / (2 * U) = (L / U) / 2 by field_simp]
    linarith
  have hw2 : w ^ 2 ≤ U ^ 2 := pow_le_pow_left₀ hw0.le (by linarith) 2
  have hw21 : 1 ≤ w ^ 2 := one_le_pow₀ hw1
  have hZY : Y ≤ Z := by
    rw [hZdef, hYdef]
    refine Nat.floor_mono ?_
    rw [div_le_div_iff₀ hU0 (by positivity)]
    calc L * w ^ 2 ≤ L * U ^ 2 := mul_le_mul_of_nonneg_left hw2 hL0.le
      _ = L * U * U := by ring
  have hZle : (Z : ℝ) ≤ L * U / w ^ 2 := by rw [hZdef]; exact Nat.floor_le (by positivity)
  have hZle' : (Z : ℝ) ≤ L * U := hZle.trans (div_le_self (by positivity) hw21)
  have hZ2 : 2 ≤ Z := hY2.trans hZY
  have hZ1 : 1 ≤ Z := by omega
  have hZ0 : (0 : ℝ) < Z := by exact_mod_cast (show 0 < Z by omega)
  have hY0 : (0 : ℝ) < Y := by exact_mod_cast (show 0 < Y by omega)
  have hlogZ : Real.log Z ≤ U + w := by
    have := Real.log_le_log hZ0 hZle'
    rwa [Real.log_mul hL0.ne' hU0.ne', hUL', hwU'] at this
  have hlogY : U - w - Real.log 2 ≤ Real.log Y := by
    have := Real.log_le_log (by positivity) hYge
    rw [Real.log_div hL0.ne' (by positivity), Real.log_mul (by norm_num) hU0.ne', hUL',
      hwU'] at this
    linarith
  have hlogY2 : U / 2 ≤ Real.log Y := by linarith
  have hlogYZ : Real.log Y ≤ Real.log Z := Real.log_le_log hY0 (by exact_mod_cast hZY)
  -- the bad indices
  have hb := card_badSet_real_le hπ hR hY2 hZY
  have hbad : ((badSet Z Y).card : ℝ) ≤ 6 * L / w := by
    refine hb.trans ?_
    calc (Z : ℝ) * (Cπ + CR + Real.log Z - Real.log Y) / Real.log Y
        ≤ (L * U / w ^ 2) * (3 * w) / (U / 2) := by
          refine div_le_div₀ (by positivity) ?_ (by positivity) hlogY2
          exact mul_le_mul hZle (by linarith) (by linarith) (by positivity)
      _ = 6 * L / w := by field_simp; ring
  -- Lemma 3.1 at height Z
  have hT := log_card_numSet_le hr hZ1 hZY
  have hlog2r : Real.log (2 * r * Z) = Real.log (2 * r) + Real.log Z :=
    Real.log_mul (by positivity) hZ0.ne'
  have hTb : Real.log (numSet r Z).card ≤
      Real.log (2 * r) + (U + w) + Cψ * (L / U) + (6 * L / w) * Real.log (r + 1) := by
    have e1 : Cψ * (Y : ℝ) ≤ Cψ * (L / U) := mul_le_mul_of_nonneg_left hYle hCψ0
    have e2 : ((badSet Z Y).card : ℝ) * Real.log (r + 1) ≤ (6 * L / w) * Real.log (r + 1) :=
      mul_le_mul_of_nonneg_right hbad hlogr
    rw [← hCψ] at hT
    linarith
  -- the factor log (r Z L_Z) / log 2
  have hLZ : (2 : ℝ) ≤ Nat.lcmUpto Z := by
    have : Z ∣ Nat.lcmUpto Z :=
      Finset.dvd_lcm (s := Icc 1 Z) (f := id) (Finset.mem_Icc.2 ⟨hZ1, le_rfl⟩)
    exact_mod_cast hZ2.trans (Nat.le_of_dvd (Nat.lcmUpto_pos Z) this)
  have hZ2' : (2 : ℝ) ≤ Z := by exact_mod_cast hZ2
  have hMeq : ((r * Z * Nat.lcmUpto Z : ℕ) : ℝ) = (r : ℝ) * Z * Nat.lcmUpto Z := by push_cast; ring
  have hM4 : (4 : ℝ) ≤ (r : ℝ) * Z * Nat.lcmUpto Z := by
    calc (4 : ℝ) = 1 * 2 * 2 := by norm_num
      _ ≤ _ := by gcongr
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
  have hlogM0 : 0 < Real.log ((r : ℝ) * Z * Nat.lcmUpto Z) := Real.log_pos (by linarith)
  have hL2 : L ≤ L ^ 2 := by nlinarith
  have hlogM : Real.log ((r : ℝ) * Z * Nat.lcmUpto Z) ≤ (r + 2 + Cψ) * L ^ 2 := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) hZ0.ne']
    have e1 := log_lcmUpto_le Z
    rw [← hCψ] at e1
    have e2 : Real.log (r : ℝ) ≤ (r : ℝ) := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < r by linarith); linarith
    have e3 : (r : ℝ) ≤ r * L ^ 2 :=
      le_mul_of_one_le_right (by linarith) (by nlinarith)
    have e5 : (Z : ℝ) ≤ L ^ 2 := hZle'.trans (by nlinarith)
    have e6 : Cψ * (Z : ℝ) ≤ Cψ * L ^ 2 := mul_le_mul_of_nonneg_left e5 hCψ0
    have e7 : (r + 2 + Cψ) * L ^ 2 = r * L ^ 2 + 2 * L ^ 2 + Cψ * L ^ 2 := by ring
    linarith
  obtain ⟨Kf, hKf⟩ : ∃ K : ℝ, K = Real.log ((r * Z * Nat.lcmUpto Z : ℕ) : ℝ) / Real.log 2 :=
    ⟨_, rfl⟩
  rw [hMeq] at hKf
  have hKf0 : 0 < Kf := by rw [hKf]; exact div_pos hlogM0 (by linarith)
  have hKfle : Kf ≤ 2 * (r + 2 + Cψ) * L ^ 2 := by
    rw [hKf]
    calc Real.log ((r : ℝ) * Z * Nat.lcmUpto Z) / Real.log 2
        ≤ Real.log ((r : ℝ) * Z * Nat.lcmUpto Z) / (1 / 2) :=
          div_le_div_of_nonneg_left hlogM0.le (by norm_num) hlog2
      _ ≤ 2 * (r + 2 + Cψ) * L ^ 2 := by linarith
  have hlogKf : Real.log Kf ≤ Real.log (2 * (r + 2 + Cψ)) + 2 * U := by
    have := Real.log_le_log hKf0 hKfle
    rw [Real.log_mul hA.ne' (by positivity), Real.log_pow, hUL'] at this
    push_cast at this
    linarith
  -- the assembly
  have hcount := card_noninj_le r n Z hr hZ1
  rw [hMeq, ← hKf] at hcount
  have hTpos : (0 : ℝ) < (numSet r Z).card := by
    exact_mod_cast (Finset.image_nonempty.2 Finset.univ_nonempty).card_pos
  have hfinal : Real.log (((numSet r Z).card : ℝ) ^ 2 * Kf) ≤ Real.log (Real.sqrt n) := by
    rw [Real.log_mul (by positivity) hKf0.ne', Real.log_pow, log_sqrt_nat, ← hL]
    have e1 : Cψ * (L / U) ≤ L / 16 := by
      rw [mul_div_assoc', div_le_div_iff₀ hU0 (by norm_num)]
      have := mul_le_mul_of_nonneg_left hUψ hL0.le
      linarith
    have e2 : (6 * L / w) * Real.log (r + 1) ≤ L / 16 := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ hw0 (by norm_num)]
      have := mul_le_mul_of_nonneg_left hwr hL0.le
      linarith
    have e3 : 2 * Real.log (2 * r) + Real.log (2 * (r + 2 + Cψ)) ≤ L / 8 := by
      rw [hc0] at hLc; linarith
    push_cast
    linarith
  have hsq : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn1)
  have := (Real.log_le_log_iff (by positivity) hsq).1 hfinal
  exact hcount.trans this

end HarmonicDigitSumsGaussianEdgeAndThreshold
