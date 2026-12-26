/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import HarmonicDigitSumsGaussianEdgeAndThreshold.Statements
public import Mathlib.Algebra.BigOperators.Associated
public import Mathlib.NumberTheory.PrimeCounting

/-!
# Residue classes: the Chinese remainder theorem (Step 1d)

Step 1d of the written proof uses that the map `b ↦ (s_p(b))_{p ≤ n}` from the numerators
`b ∈ ℤ` of `Λ = L_n⁻¹ ℤ` to `∏_{p ≤ n} ℤ/p` is onto with kernel `rad(L_n) ℤ`. Here
`rad(L_n) = primorial n`, the residues of `b` depend only on `b mod rad(L_n)`, and the map is
a bijection from `[0, rad(L_n))` onto the product (Chinese remainder theorem, proved by
counting: the map is injective and both sides have `∏_{p ≤ n} p` elements).

The main result, `sum_good`, sums a function of the residues at the primes `√n < p ≤ n`
over the admissible residues modulo `rad(L_n)`: the residues at the primes `p ≤ √n` run
independently over `∏_{p ≤ √n} S_p`, which gives the factor `Nsmall r n`.
-/

@[expose] public section

namespace HarmonicDigitSumsGaussianEdgeAndThreshold

open Finset
open scoped Classical

/-- The primes `p ≤ √n`, i.e. the primes `p ≤ n` with `p² ≤ n`. -/
def smallPrimes (n : ℕ) : Finset ℕ := (Icc 1 n).filter (fun p => p.Prime ∧ p ^ 2 ≤ n)

theorem mem_smallPrimes {n p : ℕ} : p ∈ smallPrimes n ↔ p.Prime ∧ p ≤ n ∧ p ^ 2 ≤ n := by
  simp only [smallPrimes, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨-, h⟩, hp, h2⟩; exact ⟨hp, h, h2⟩
  · rintro ⟨hp, h, h2⟩; exact ⟨⟨hp.one_lt.le, h⟩, hp, h2⟩

/-- Every prime `p ≤ n` is small (`p² ≤ n`) or large (`n < p²`). -/
theorem mem_primesLE_iff {n p : ℕ} :
    p ∈ Nat.primesLE n ↔ p ∈ smallPrimes n ∨ p ∈ largePrimes n := by
  rw [Nat.mem_primesLE, mem_smallPrimes, mem_largePrimes]
  constructor
  · rintro ⟨h, hp⟩
    rcases le_or_gt (p ^ 2) n with h2 | h2
    · exact Or.inl ⟨hp, h, h2⟩
    · exact Or.inr ⟨hp, h, h2⟩
  · rintro (⟨hp, h, -⟩ | ⟨hp, h, -⟩) <;> exact ⟨h, hp⟩

theorem not_mem_small_of_large {n p : ℕ} (hp : p ∈ largePrimes n) : p ∉ smallPrimes n := by
  rw [mem_largePrimes] at hp; rw [mem_smallPrimes]; omega

theorem Nsmall_eq_card (r n : ℕ) : Nsmall r n = (boxF (smallPrimes n) (SF r n)).card := by
  rw [card_boxF]; rfl

theorem Nsmall_pos (r n : ℕ) : 0 < Nsmall r n :=
  Finset.prod_pos fun p _ => Finset.card_pos.2 (SF_nonempty r n p)

/-- `rad(L_n)` as the product of the primes `p ≤ n`. -/
theorem primorial_eq_prod (n : ℕ) : primorial n = ∏ p ∈ Nat.primesLE n, p := rfl

theorem prime_dvd_primorial {n p : ℕ} (hp : p ∈ Nat.primesLE n) : p ∣ primorial n := by
  rw [primorial_eq_prod]; exact Finset.dvd_prod_of_mem _ hp

/-- The residues `s_p(b)` depend only on `b mod rad(L_n)` (Step 1d: `δℤ` is the kernel). -/
theorem sres_emod {n p : ℕ} (hp : p ∈ Nat.primesLE n) (b : ℤ) :
    sres n p (b % (primorial n : ℤ)) = sres n p b := by
  have hdvd : (p : ℤ) ∣ (primorial n : ℤ) := Int.natCast_dvd_natCast.2 (prime_dvd_primorial hp)
  unfold sres
  rw [← ZMod.intCast_mod (b % _) p, Int.emod_emod_of_dvd _ hdvd, ZMod.intCast_mod]

theorem admNum_emod (r n : ℕ) (b : ℤ) : AdmNum r n (b % (primorial n : ℤ)) ↔ AdmNum r n b := by
  unfold AdmNum
  refine forall_congr' fun p => imp_congr_right fun hp => imp_congr_right fun hpn => ?_
  rw [sres_emod (Nat.mem_primesLE.2 ⟨hpn, hp⟩)]

theorem largeTuple_emod (n : ℕ) (b : ℤ) :
    largeTuple n (b % (primorial n : ℤ)) = largeTuple n b := by
  funext p
  unfold largeTuple
  split_ifs with h
  · have h' := mem_largePrimes.1 h
    exact sres_emod (Nat.mem_primesLE.2 ⟨h'.2.1, h'.1⟩) b
  · rfl

/-- The vector of residues `s_p(b)` at all primes `p ≤ n`, the other coordinates `0`. -/
noncomputable def fullTuple (n : ℕ) (b : ℤ) : (p : ℕ) → ZMod p :=
  fun p => if p ∈ Nat.primesLE n then sres n p b else 0

/-- Restriction of a vector to the indices in `P`, the other coordinates `0`. -/
def restr (P : Finset ℕ) (f : (p : ℕ) → ZMod p) : (p : ℕ) → ZMod p :=
  fun p => if p ∈ P then f p else 0

theorem largeTuple_eq_restr (n : ℕ) (b : ℤ) :
    largeTuple n b = restr (largePrimes n) (fullTuple n b) := by
  funext p
  unfold largeTuple restr fullTuple
  split_ifs with h1 h2
  · rfl
  · exact absurd (mem_primesLE_iff.2 (Or.inr h1)) h2
  · rfl

theorem admNum_iff_fullTuple (r n : ℕ) (b : ℤ) :
    AdmNum r n b ↔ fullTuple n b ∈ boxF (Nat.primesLE n) (SF r n) := by
  rw [mem_boxF]
  constructor
  · intro h p
    refine ⟨fun hp => ?_, fun hp => by simp [fullTuple, hp]⟩
    have hp' := Nat.mem_primesLE.1 hp
    simp only [fullTuple, hp, ↓reduceIte]
    exact mem_SF.2 (h p hp'.2 hp'.1)
  · intro h p hp hpn
    have hm : p ∈ Nat.primesLE n := Nat.mem_primesLE.2 ⟨hpn, hp⟩
    have := (h p).1 hm
    simp only [fullTuple, hm, ↓reduceIte] at this
    exact mem_SF.1 this

/-- The residues at the primes `p ≤ n` determine `b` in `[0, rad(L_n))`: the injectivity half
of the Chinese remainder theorem. -/
theorem fullTuple_injOn (n : ℕ) :
    Set.InjOn (fullTuple n) (Finset.Ico (0 : ℤ) (primorial n) : Set ℤ) := by
  intro b hb b' hb' h
  have hdiv : ∀ p ∈ Nat.primesLE n, p ∣ (b - b').natAbs := by
    intro p hp
    have hp' := (Nat.mem_primesLE.1 hp).2
    have : Fact p.Prime := ⟨hp'⟩
    have := congrFun h p
    simp only [fullTuple, hp, ↓reduceIte, sres] at this
    have h2 := mul_right_cancel₀ (inv_ne_zero (cp_ne_zero_zmod (n := n) hp')) this
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at h2
    have h3 : (p : ℤ) ∣ b - b' := by
      have := h2.neg_right; rwa [neg_sub] at this
    exact Int.natCast_dvd.1 h3
  have hR : primorial n ∣ (b - b').natAbs := by
    rw [primorial_eq_prod]
    exact Finset.prod_primes_dvd _ (fun a ha => (Nat.mem_primesLE.1 ha).2.prime) hdiv
  simp only [Finset.coe_Ico, Set.mem_Ico] at hb hb'
  have hlt : (b - b').natAbs < primorial n := by omega
  have := Nat.eq_zero_of_dvd_of_lt hR hlt
  omega

/-- All residues modulo `p`, as a finite set. -/
noncomputable def fullF (p : ℕ) : Finset (ZMod p) := (range p).image (fun k : ℕ => (k : ZMod p))

theorem mem_fullF {p : ℕ} (hp : p.Prime) (x : ZMod p) : x ∈ fullF p := by
  have : NeZero p := ⟨hp.ne_zero⟩
  exact Finset.mem_image.2 ⟨x.val, Finset.mem_range.2 (ZMod.val_lt x), ZMod.natCast_zmod_val x⟩

theorem card_fullF (p : ℕ) : (fullF p).card = p := by
  rw [fullF, Finset.card_image_of_injOn, Finset.card_range]
  intro a ha b hb hab
  simp only [Finset.coe_range, Set.mem_Iio] at ha hb
  have := congrArg ZMod.val hab
  simp only at this
  rwa [ZMod.val_cast_of_lt ha, ZMod.val_cast_of_lt hb] at this

/-- The surjectivity half of the Chinese remainder theorem, by counting: the residue map sends
`[0, rad(L_n))` onto all residue vectors at the primes `p ≤ n`. -/
theorem image_fullTuple (n : ℕ) :
    (Finset.Ico (0 : ℤ) (primorial n)).image (fullTuple n) = boxF (Nat.primesLE n) fullF := by
  apply Finset.eq_of_subset_of_card_le
  · intro f hf
    obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 hf
    rw [mem_boxF]
    intro p
    refine ⟨fun hp => mem_fullF (Nat.mem_primesLE.1 hp).2 _, fun hp => by simp [fullTuple, hp]⟩
  · rw [card_boxF, Finset.card_image_of_injOn (fullTuple_injOn n), Int.card_Ico, sub_zero,
      Int.toNat_natCast, primorial_eq_prod]
    exact le_of_eq (Finset.prod_congr rfl fun p _ => card_fullF p)

/-- Step 1d, the classes: summing a function of the large-prime residues over the admissible
residues modulo `rad(L_n)` gives `∏_{p ≤ √n} |S_p|` times its sum over `𝒯`. -/
theorem sum_good (r n : ℕ) (φ : ((p : ℕ) → ZMod p) → ℝ) :
    ∑ b ∈ (Finset.Ico (0 : ℤ) (primorial n)).filter (AdmNum r n), φ (largeTuple n b) =
      (Nsmall r n : ℝ) * ∑ t ∈ TF r n, φ t := by
  -- Step 1: transport to residue vectors at all primes `p ≤ n`.
  have h1 : ∑ b ∈ (Finset.Ico (0 : ℤ) (primorial n)).filter (AdmNum r n), φ (largeTuple n b) =
      ∑ f ∈ boxF (Nat.primesLE n) (SF r n), φ (restr (largePrimes n) f) := by
    refine Finset.sum_nbij (fullTuple n) (fun b hb => ?_) ?_ (fun f hf => ?_) (fun b _ => ?_)
    · exact (admNum_iff_fullTuple r n b).1 (Finset.mem_filter.1 hb).2
    · exact (fullTuple_injOn n).mono (by
        intro b hb; exact (Finset.mem_filter.1 hb).1)
    · have hf0 := Finset.mem_coe.1 hf
      have hf' : f ∈ boxF (Nat.primesLE n) fullF := by
        rw [mem_boxF] at hf0 ⊢
        intro p
        exact ⟨fun hp => mem_fullF (Nat.mem_primesLE.1 hp).2 _, (hf0 p).2⟩
      rw [← image_fullTuple] at hf'
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hf'
      refine ⟨b, ?_, rfl⟩
      exact Finset.mem_filter.2 ⟨hb, (admNum_iff_fullTuple r n b).2 hf0⟩
    · rw [largeTuple_eq_restr]
  rw [h1]
  -- Step 2: split the primes `p ≤ n` into `p ≤ √n` and `p > √n`.
  have h2 : ∑ f ∈ boxF (Nat.primesLE n) (SF r n), φ (restr (largePrimes n) f) =
      ∑ x ∈ boxF (smallPrimes n) (SF r n) ×ˢ TF r n, φ x.2 := by
    refine Finset.sum_nbij' (fun f => (restr (smallPrimes n) f, restr (largePrimes n) f))
      (fun x p => if p ∈ smallPrimes n then x.1 p else x.2 p) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
    · intro f hf
      rw [mem_boxF] at hf
      simp only [Finset.mem_product, TF, mem_boxF, restr]
      refine ⟨fun p => ⟨fun hp => ?_, fun hp => by simp [hp]⟩,
        fun p => ⟨fun hp => ?_, fun hp => by simp [hp]⟩⟩
      · simp only [hp, ↓reduceIte]; exact (hf p).1 (mem_primesLE_iff.2 (Or.inl hp))
      · simp only [hp, ↓reduceIte]; exact (hf p).1 (mem_primesLE_iff.2 (Or.inr hp))
    · intro x hx
      simp only [Finset.mem_product, TF, mem_boxF] at hx
      rw [mem_boxF]
      intro p
      refine ⟨fun hp => ?_, fun hp => ?_⟩
      · rcases mem_primesLE_iff.1 hp with h | h
        · simp only [h, ↓reduceIte]; exact (hx.1 p).1 h
        · simp only [not_mem_small_of_large h, ↓reduceIte]; exact (hx.2 p).1 h
      · have hs : p ∉ smallPrimes n := fun h => hp (mem_primesLE_iff.2 (Or.inl h))
        have hl : p ∉ largePrimes n := fun h => hp (mem_primesLE_iff.2 (Or.inr h))
        simp only [hs, ↓reduceIte]; exact (hx.2 p).2 hl
    · intro f hf
      rw [mem_boxF] at hf
      funext p
      simp only [restr]
      split_ifs with h1 h2
      · rfl
      · rfl
      · exact ((hf p).2 fun h => (mem_primesLE_iff.1 h).elim h1 h2).symm
    · intro x hx
      simp only [Finset.mem_product, TF, mem_boxF] at hx
      ext p
      · simp only [restr]
        split_ifs with h
        · rfl
        · exact ((hx.1 p).2 h).symm
      · simp only [restr]
        split_ifs with h1 h2
        · exact absurd h2 (not_mem_small_of_large h1)
        · rfl
        · exact ((hx.2 p).2 h1).symm
  rw [h2, Finset.sum_product]
  simp only []
  rw [Finset.sum_const, nsmul_eq_mul, Nsmall_eq_card]

end HarmonicDigitSumsGaussianEdgeAndThreshold
