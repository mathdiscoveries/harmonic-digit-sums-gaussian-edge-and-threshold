/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import HarmonicDigitSumsGaussianEdgeAndThreshold.ClassesA
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.Interval.Set.Infinite
public import Mathlib.Algebra.Order.Floor.Ring

/-!
# Counting points of one residue class (Step 1d, (4.5))

A class `C_t` of Step 1d is the set of `b / L_n` with `b` in one residue class modulo
`rad(L_n)`. This module counts integers of one residue class modulo `R > 0` in a real
interval: at most `λ / R + 1` in a closed interval of length `λ ≥ 0`, at least `λ / R − 1` in
the open one, and exactly `N / R` in `[0, N)` when `N ≥ 0` and `R ∣ N`. It also splits the
count of a finite set of integers along the residue classes modulo `R`.
-/

@[expose] public section

namespace HarmonicDigitSumsGaussianEdgeAndThreshold

open Finset
open scoped Classical

/-- (4.5), upper half: integers `b ≡ ρ (mod R)` with `a ≤ b ≤ c` number at most
`(c − a) / R + 1`. -/
theorem class_count_le (R : ℤ) (hR : 0 < R) (ρ : ℤ) (a c : ℝ) (hac : a ≤ c) :
    {b : ℤ | b % R = ρ ∧ a ≤ b ∧ (b : ℝ) ≤ c}.Finite ∧
      (({b : ℤ | b % R = ρ ∧ a ≤ b ∧ (b : ℝ) ≤ c}.ncard : ℕ) : ℝ) ≤ (c - a) / R + 1 := by
  have hRr : (0 : ℝ) < R := by exact_mod_cast hR
  set s := {b : ℤ | b % R = ρ ∧ a ≤ b ∧ (b : ℝ) ≤ c}
  have hfin : s.Finite := by
    refine (Set.finite_Icc ⌈a⌉ ⌊c⌋).subset fun b hb => ?_
    exact ⟨Int.ceil_le.2 hb.2.1, Int.le_floor.2 hb.2.2⟩
  refine ⟨hfin, ?_⟩
  -- `b ↦ b / R` injects the class into the integers `k` with `(a − ρ)/R ≤ k ≤ (c − ρ)/R`.
  set T : Finset ℤ := Finset.Icc ⌈(a - ρ) / R⌉ ⌊(c - ρ) / R⌋
  have hmaps : ∀ b ∈ s, b / R ∈ (T : Set ℤ) := by
    intro b hb
    have hb' : (b : ℝ) = ρ + R * ((b / R : ℤ) : ℝ) := by
      have := Int.emod_add_mul_ediv b R
      rw [hb.1] at this
      exact_mod_cast this.symm
    simp only [T, Finset.coe_Icc, Set.mem_Icc, Int.ceil_le, Int.le_floor]
    constructor
    · rw [div_le_iff₀ hRr]; linarith [hb.2.1]
    · rw [le_div_iff₀ hRr]; linarith [hb.2.2]
  have hinj : Set.InjOn (fun b => b / R) s := by
    intro b hb b' hb' h
    simp only at h
    have h1 := Int.emod_add_mul_ediv b R
    have h2 := Int.emod_add_mul_ediv b' R
    rw [hb.1] at h1; rw [hb'.1, ← h] at h2
    omega
  have hle := Set.ncard_le_ncard_of_injOn _ hmaps hinj (Finset.finite_toSet T)
  rw [Set.ncard_coe_finset, Int.card_Icc] at hle
  have hle' : ((s.ncard : ℕ) : ℝ) ≤ (((⌊(c - ρ) / R⌋ + 1 - ⌈(a - ρ) / R⌉).toNat : ℕ) : ℝ) := by
    exact_mod_cast hle
  refine hle'.trans ?_
  have hfl := Int.floor_le ((c - ρ) / R)
  have hce := Int.le_ceil ((a - ρ) / R)
  have hdiff : (c - ρ) / R - (a - ρ) / R = (c - a) / R := by ring
  have hpos : 0 ≤ (c - a) / R := div_nonneg (by linarith) hRr.le
  rcases le_or_gt 0 (⌊(c - ρ) / R⌋ + 1 - ⌈(a - ρ) / R⌉) with h | h
  · rw [show (((⌊(c - ρ) / R⌋ + 1 - ⌈(a - ρ) / R⌉).toNat : ℕ) : ℝ) =
        (((⌊(c - ρ) / R⌋ + 1 - ⌈(a - ρ) / R⌉ : ℤ)) : ℝ) by
        rw [← Int.cast_natCast, Int.toNat_of_nonneg h]]
    push_cast
    linarith
  · rw [Int.toNat_of_nonpos h.le]; push_cast; linarith

/-- (4.5), lower half: integers `b ≡ ρ (mod R)` with `a < b < c`, `0 ≤ ρ < R`, number at
least `(c − a) / R − 1`. -/
theorem le_class_count (R : ℤ) (hR : 0 < R) (ρ : ℤ) (hρ0 : 0 ≤ ρ) (hρR : ρ < R) (a c : ℝ) :
    {b : ℤ | b % R = ρ ∧ a < b ∧ (b : ℝ) < c}.Finite ∧
      (c - a) / R - 1 ≤ (({b : ℤ | b % R = ρ ∧ a < b ∧ (b : ℝ) < c}.ncard : ℕ) : ℝ) := by
  have hRr : (0 : ℝ) < R := by exact_mod_cast hR
  set s := {b : ℤ | b % R = ρ ∧ a < b ∧ (b : ℝ) < c}
  have hfin : s.Finite := by
    refine (Set.finite_Icc ⌈a⌉ ⌊c⌋).subset fun b hb => ?_
    exact ⟨Int.ceil_le.2 hb.2.1.le, Int.le_floor.2 hb.2.2.le⟩
  refine ⟨hfin, ?_⟩
  -- `k ↦ ρ + R k` injects the integers `(a − ρ)/R < k < (c − ρ)/R` into the class.
  set T : Finset ℤ := Finset.Ioo ⌊(a - ρ) / R⌋ ⌈(c - ρ) / R⌉
  have hmaps : ∀ k ∈ (T : Set ℤ), ρ + R * k ∈ s := by
    intro k hk
    simp only [T, Finset.coe_Ioo, Set.mem_Ioo] at hk
    have h1 : (a - ρ) / R < k := by
      have := Int.lt_floor_add_one ((a - ρ) / R)
      have h' : (⌊(a - ρ) / R⌋ : ℝ) + 1 ≤ k := by exact_mod_cast hk.1
      linarith
    have h2 : (k : ℝ) < (c - ρ) / R := Int.lt_ceil.1 hk.2
    rw [div_lt_iff₀ hRr] at h1
    rw [lt_div_iff₀ hRr] at h2
    refine ⟨?_, ?_, ?_⟩
    · rw [Int.add_mul_emod_self_left]; exact Int.emod_eq_of_lt hρ0 hρR
    · push_cast; linarith
    · push_cast; linarith
  have hinj : Set.InjOn (fun k => ρ + R * k) (T : Set ℤ) := by
    intro k _ k' _ h
    simp only at h
    have : R * k = R * k' := by linarith
    exact (mul_right_inj' hR.ne').1 this
  have hle := Set.ncard_le_ncard_of_injOn _ hmaps hinj hfin
  rw [Set.ncard_coe_finset, Int.card_Ioo] at hle
  have hle' : ((((⌈(c - ρ) / R⌉ - ⌊(a - ρ) / R⌋ - 1).toNat : ℕ)) : ℝ) ≤ ((s.ncard : ℕ) : ℝ) := by
    exact_mod_cast hle
  refine le_trans ?_ hle'
  have hfl := Int.floor_le ((a - ρ) / R)
  have hce := Int.le_ceil ((c - ρ) / R)
  have hdiff : (c - ρ) / R - (a - ρ) / R = (c - a) / R := by ring
  have hz := Int.self_le_toNat (⌈(c - ρ) / R⌉ - ⌊(a - ρ) / R⌋ - 1)
  have hz' : (((⌈(c - ρ) / R⌉ - ⌊(a - ρ) / R⌋ - 1 : ℤ)) : ℝ) ≤
      ((((⌈(c - ρ) / R⌉ - ⌊(a - ρ) / R⌋ - 1).toNat : ℕ) : ℤ) : ℝ) := by exact_mod_cast hz
  rw [Int.cast_natCast] at hz'
  push_cast at hz'
  linarith

/-- Step 1d: a class has exactly `N / R` points `b` with `0 ≤ b < N` when `R ∣ N`, `N ≥ 0`
and `0 ≤ ρ < R`. -/
theorem class_count_exact (R N : ℤ) (hR : 0 < R) (hRN : R ∣ N) (hN : 0 ≤ N) (ρ : ℤ)
    (hρ0 : 0 ≤ ρ) (hρR : ρ < R) :
    {b : ℤ | b % R = ρ ∧ 0 ≤ b ∧ b < N}.ncard = (N / R).toNat := by
  obtain ⟨m, rfl⟩ := hRN
  have hm : 0 ≤ m := by
    by_contra h; push Not at h; nlinarith
  have hset : {b : ℤ | b % R = ρ ∧ 0 ≤ b ∧ b < R * m} =
      (fun k => ρ + R * k) '' (Finset.Ico 0 m : Set ℤ) := by
    ext b
    simp only [Set.mem_ofPred_eq, Set.mem_image, Finset.coe_Ico, Set.mem_Ico]
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨b / R, ⟨Int.ediv_nonneg h2 hR.le, ?_⟩, ?_⟩
      · exact (Int.ediv_lt_iff_lt_mul hR).2 (by linarith [mul_comm R m])
      · have := Int.emod_add_mul_ediv b R; rw [h1] at this; exact this
    · rintro ⟨k, ⟨hk0, hkm⟩, rfl⟩
      refine ⟨?_, by positivity, ?_⟩
      · rw [Int.add_mul_emod_self_left]; exact Int.emod_eq_of_lt hρ0 hρR
      · nlinarith
  have hinj : Function.Injective (fun k : ℤ => ρ + R * k) := fun k k' h =>
    (mul_right_inj' hR.ne').1 (by have := h; simp only [add_right_inj] at this; exact this)
  rw [hset, Set.ncard_image_of_injective _ hinj, Set.ncard_coe_finset, Int.card_Ico,
    sub_zero, Int.mul_ediv_cancel_left _ hR.ne']

/-- The count of a finite set of integers is the sum of its counts in the residue classes
`ρ ∈ [0, R)` modulo `R` (Step 1d: the admissible set is the disjoint union of its classes). -/
theorem ncard_eq_sum_classes (R : ℤ) (hR : 0 < R) (B : Set ℤ) (hB : B.Finite) :
    B.ncard = ∑ ρ ∈ Finset.Ico (0 : ℤ) R, {b : ℤ | b ∈ B ∧ b % R = ρ}.ncard := by
  rw [Set.ncard_eq_toFinset_card B hB,
    Finset.card_eq_sum_card_fiberwise (f := fun b => b % R) (t := Finset.Ico (0 : ℤ) R)
      (fun b _ => Finset.mem_Ico.2 ⟨Int.emod_nonneg _ hR.ne', Int.emod_lt_of_pos _ hR⟩)]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  rw [← Set.ncard_coe_finset, Finset.coe_filter]
  congr 1
  ext b
  simp

end HarmonicDigitSumsGaussianEdgeAndThreshold
