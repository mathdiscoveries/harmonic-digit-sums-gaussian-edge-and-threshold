/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import HarmonicDigitSumsGaussianEdgeAndThreshold.Necessity

/-!
# Residue tuples as a finite product

The set `Tuples r n` is the product, over the primes `√n < p ≤ n`, of the sets `S_p`
(the other coordinates being `0`). Sums of products over it factor, which is the
independence of the coordinates `U_p` used in Step 1d of the written proof. The module gives the
mean and variance of `X` coordinate by coordinate.
-/

@[expose] public section

namespace HarmonicDigitSumsGaussianEdgeAndThreshold

open Finset
open scoped Classical

/-! ## Boxes of dependent functions -/

/-- Extension by `0` of a function defined on a finite set of indices. -/
def extZ (P : Finset ℕ) (f : (p : ℕ) → p ∈ P → ZMod p) : (p : ℕ) → ZMod p :=
  fun p => if h : p ∈ P then f p h else 0

/-- The box `∏_{p ∈ P} A_p`, with the other coordinates `0`. -/
noncomputable def boxF (P : Finset ℕ) (A : (p : ℕ) → Finset (ZMod p)) : Finset ((p : ℕ) → ZMod p) :=
  (P.pi A).image (extZ P)

theorem extZ_injective (P : Finset ℕ) : Function.Injective (extZ P) := by
  intro f g h
  funext p hp
  have := congrFun h p
  simpa [extZ, hp] using this

theorem mem_boxF {P : Finset ℕ} {A : (p : ℕ) → Finset (ZMod p)} {u : (p : ℕ) → ZMod p} :
    u ∈ boxF P A ↔ ∀ p, (p ∈ P → u p ∈ A p) ∧ (p ∉ P → u p = 0) := by
  constructor
  · rintro hu p
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 hu
    rw [Finset.mem_pi] at hf
    refine ⟨fun hp => ?_, fun hp => ?_⟩
    · simp only [extZ, hp, dite_true]; exact hf p hp
    · simp [extZ, hp]
  · intro hu
    refine Finset.mem_image.2 ⟨fun p _ => u p, Finset.mem_pi.2 fun p hp => (hu p).1 hp, ?_⟩
    funext p
    by_cases hp : p ∈ P
    · simp [extZ, hp]
    · simp [extZ, hp, (hu p).2 hp]

/-- Sums of products over a box factor. -/
theorem sum_prod_boxF {R : Type*} [CommSemiring R] (P : Finset ℕ)
    (A : (p : ℕ) → Finset (ZMod p)) (g : (p : ℕ) → ZMod p → R) :
    ∑ u ∈ boxF P A, ∏ p ∈ P, g p (u p) = ∏ p ∈ P, ∑ a ∈ A p, g p a := by
  rw [Finset.prod_sum, boxF, Finset.sum_image (fun f _ g _ h => extZ_injective P h)]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [← Finset.prod_attach P]
  refine Finset.prod_congr rfl fun p _ => ?_
  simp [extZ, p.2]

theorem card_boxF (P : Finset ℕ) (A : (p : ℕ) → Finset (ZMod p)) :
    (boxF P A).card = ∏ p ∈ P, (A p).card := by
  have := sum_prod_boxF (R := ℕ) P A (fun _ _ => 1)
  simpa using this

/-- Marginal sums: a function of one coordinate `q ∈ P`. -/
theorem sum_boxF_coord {R : Type*} [CommSemiring R] {P : Finset ℕ} {q : ℕ} (hq : q ∈ P)
    (A : (p : ℕ) → Finset (ZMod p)) (g : ZMod q → R) :
    ∑ u ∈ boxF P A, g (u q) = (∑ a ∈ A q, g a) * ∏ p ∈ P.erase q, ((A p).card : R) := by
  classical
  let G : (p : ℕ) → ZMod p → R := fun p a => if h : p = q then g (h ▸ a) else 1
  have hG : ∀ u : (p : ℕ) → ZMod p, ∏ p ∈ P, G p (u p) = g (u q) := by
    intro u
    rw [← Finset.mul_prod_erase P _ hq]
    simp only [G, dite_true]
    rw [Finset.prod_eq_one, mul_one]
    intro p hp
    simp [G, Finset.ne_of_mem_erase hp]
  have h := sum_prod_boxF P A G
  simp only [hG] at h
  rw [h, ← Finset.mul_prod_erase P _ hq]
  congr 1
  · simp [G]
  · refine Finset.prod_congr rfl fun p hp => ?_
    simp [G, Finset.ne_of_mem_erase hp]

/-- Sums over a box of a product of functions of two distinct coordinates. -/
theorem sum_boxF_coord₂ {R : Type*} [CommSemiring R] {P : Finset ℕ} {q q' : ℕ} (hq : q ∈ P)
    (hq' : q' ∈ P) (hqq : q ≠ q') (A : (p : ℕ) → Finset (ZMod p)) (g : ZMod q → R)
    (g' : ZMod q' → R) :
    ∑ u ∈ boxF P A, g (u q) * g' (u q') =
      (∑ a ∈ A q, g a) * (∑ a ∈ A q', g' a) *
        ∏ p ∈ (P.erase q).erase q', ((A p).card : R) := by
  classical
  let G : (p : ℕ) → ZMod p → R := fun p a =>
    if h : p = q then g (h ▸ a) else if h' : p = q' then g' (h' ▸ a) else 1
  have hq'e : q' ∈ P.erase q := Finset.mem_erase.2 ⟨Ne.symm hqq, hq'⟩
  have hsplit : ∀ F : (p : ℕ) → R, ∏ p ∈ P, F p = F q * (F q' * ∏ p ∈ (P.erase q).erase q', F p) := by
    intro F
    rw [← Finset.mul_prod_erase P _ hq, ← Finset.mul_prod_erase (P.erase q) _ hq'e]
  have hG : ∀ u : (p : ℕ) → ZMod p, ∏ p ∈ P, G p (u p) = g (u q) * g' (u q') := by
    intro u
    rw [hsplit]
    simp only [G, dite_true, hqq.symm, dite_false]
    rw [Finset.prod_eq_one, mul_one]
    intro p hp
    have h1 := Finset.ne_of_mem_erase hp
    have h2 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hp)
    simp [G, h1, h2]
  have h := sum_prod_boxF P A G
  simp only [hG] at h
  rw [h, hsplit]
  simp only [G, dite_true, hqq.symm, dite_false]
  rw [← mul_assoc]
  congr 1
  refine Finset.prod_congr rfl fun p hp => ?_
  have h1 := Finset.ne_of_mem_erase hp
  have h2 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hp)
  simp [G, h1, h2]

/-! ## The sets `S_p` as finite sets and `Tuples` as a box -/

/-- `S_p` as a `Finset`. -/
def SF (r n p : ℕ) : Finset (ZMod p) :=
  (Finset.pi (Icc 1 (mp n p)) (fun _ => range (r + 1))).image
    (fun f => ∑ j ∈ (Icc 1 (mp n p)).attach, (f j.1 j.2 : ZMod p) * (j.1 : ZMod p)⁻¹)

theorem coe_SF (r n p : ℕ) : (SF r n p : Set (ZMod p)) = S r n p := by
  classical
  ext s
  simp only [SF, Finset.coe_image, Set.mem_image, Finset.mem_coe]
  constructor
  · rintro ⟨f, hf, rfl⟩
    · rw [Finset.mem_pi] at hf
      refine ⟨fun j => if h : j ∈ Icc 1 (mp n p) then f j h else 0, fun j => ?_, ?_⟩
      · dsimp only
        split_ifs with h
        · exact Nat.lt_succ_iff.1 (Finset.mem_range.1 (hf j h))
        · exact Nat.zero_le _
      · rw [digitResidue, ← Finset.sum_attach (Icc 1 (mp n p))]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp [j.2]
  · rintro ⟨a, ha, rfl⟩
    refine ⟨fun j _ => a j, Finset.mem_pi.2 fun j _ =>
      Finset.mem_range.2 (Nat.lt_succ_of_le (ha j)), ?_⟩
    rw [digitResidue, ← Finset.sum_attach (Icc 1 (mp n p))]

theorem mem_SF {r n p : ℕ} {s : ZMod p} : s ∈ SF r n p ↔ s ∈ S r n p := by
  rw [← Finset.mem_coe, coe_SF]

theorem zero_mem_SF (r n p : ℕ) : (0 : ZMod p) ∈ SF r n p :=
  mem_SF.2 ⟨fun _ => 0, fun _ => Nat.zero_le _, by simp [digitResidue]⟩

/-- `Tuples` is the box of the `S_p` over the primes `√n < p ≤ n`. -/
noncomputable def TF (r n : ℕ) : Finset ((p : ℕ) → ZMod p) := boxF (largePrimes n) (SF r n)

theorem coe_TF (r n : ℕ) : (TF r n : Set _) = Tuples r n := by
  ext u
  simp only [Finset.mem_coe, TF, mem_boxF, mem_SF, Tuples, Set.mem_ofPred_eq]

theorem Tuples_finite (r n : ℕ) : (Tuples r n).Finite := by
  rw [← coe_TF]; exact Finset.finite_toSet _

theorem card_TF (r n : ℕ) : (TF r n).card = ∏ p ∈ largePrimes n, (SF r n p).card :=
  card_boxF _ _

theorem ncard_Tuples (r n : ℕ) : (Tuples r n).ncard = (TF r n).card := by
  rw [← coe_TF, Set.ncard_coe_finset]

theorem SF_nonempty (r n p : ℕ) : (SF r n p).Nonempty := ⟨0, zero_mem_SF r n p⟩

theorem card_TF_pos (r n : ℕ) : 0 < (TF r n).card := by
  rw [card_TF]
  exact Finset.prod_pos fun p _ => Finset.card_pos.2 (SF_nonempty r n p)

theorem finsum_Tuples (r n : ℕ) (F : ((p : ℕ) → ZMod p) → ℝ) :
    ∑ᶠ t ∈ Tuples r n, F t = ∑ t ∈ TF r n, F t := by
  rw [← coe_TF, finsum_mem_coe_finset]

theorem mu_eq (r n : ℕ) : mu r n = (∑ t ∈ TF r n, X r n t) / (TF r n).card := by
  rw [mu, finsum_Tuples, ncard_Tuples]

theorem sigma_sq_eq (r n : ℕ) :
    sigma r n ^ 2 = (∑ t ∈ TF r n, (X r n t - mu r n) ^ 2) / (TF r n).card := by
  rw [sigma, finsum_Tuples, ncard_Tuples, Real.sq_sqrt]
  exact div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)

theorem sigma_nonneg (r n : ℕ) : 0 ≤ sigma r n := Real.sqrt_nonneg _

/-! ## Mean and variance coordinate by coordinate -/

/-- The average of `d_p / p` over `S_p`. -/
noncomputable def meanP (r n p : ℕ) : ℝ :=
  (∑ s ∈ SF r n p, d r n p s / p) / (SF r n p).card

/-- The variance of `d_p(U_p) / p` for `U_p` uniform on `S_p`. -/
noncomputable def varP (r n p : ℕ) : ℝ :=
  (∑ s ∈ SF r n p, (d r n p s / p - meanP r n p) ^ 2) / (SF r n p).card

theorem card_SF_pos (r n p : ℕ) : (0 : ℝ) < (SF r n p).card := by
  exact_mod_cast Finset.card_pos.2 (SF_nonempty r n p)

/-- Step 1d: `μ = ∑_p E[d_p(U_p)] / p`. -/
theorem mu_eq_sum (r n : ℕ) : mu r n = ∑ p ∈ largePrimes n, meanP r n p := by
  rw [mu_eq]
  have hT : (0 : ℝ) < (TF r n).card := by exact_mod_cast card_TF_pos r n
  rw [div_eq_iff hT.ne']
  simp only [X]
  rw [Finset.sum_comm, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [TF, sum_boxF_coord hp (SF r n) (fun s => d r n p s / p), card_boxF,
    ← Finset.mul_prod_erase _ _ hp, meanP]
  push_cast
  field_simp [(card_SF_pos r n p).ne']

/-- The variance of a sum of centred independent coordinates is the sum of variances. -/
theorem sum_boxF_sq {P : Finset ℕ} (A : (p : ℕ) → Finset (ZMod p)) (Y : (p : ℕ) → ZMod p → ℝ)
    (hY : ∀ p ∈ P, ∑ s ∈ A p, Y p s = 0) :
    ∑ u ∈ boxF P A, (∑ p ∈ P, Y p (u p)) ^ 2 =
      ∑ p ∈ P, (∑ s ∈ A p, Y p s ^ 2) * ∏ q ∈ P.erase p, ((A q).card : ℝ) := by
  have h1 : ∀ u : (p : ℕ) → ZMod p, (∑ p ∈ P, Y p (u p)) ^ 2 =
      ∑ p ∈ P, ∑ q ∈ P, Y p (u p) * Y q (u q) := by
    intro u; rw [sq, Finset.sum_mul_sum]
  simp only [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [Finset.sum_comm, ← Finset.add_sum_erase _ _ hp]
  have hoff : ∑ q ∈ P.erase p, ∑ u ∈ boxF P A, Y p (u p) * Y q (u q) = 0 := by
    refine Finset.sum_eq_zero fun q hq => ?_
    have hqp := Finset.ne_of_mem_erase hq
    rw [sum_boxF_coord₂ hp (Finset.mem_of_mem_erase hq) (Ne.symm hqp), hY p hp]
    simp
  rw [hoff, add_zero, sum_boxF_coord hp A (fun s => Y p s * Y p s)]
  simp only [sq]

/-- Step 1d: `σ² = ∑_p Var(d_p(U_p) / p)`. -/
theorem sigma_sq_eq_sum (r n : ℕ) : sigma r n ^ 2 = ∑ p ∈ largePrimes n, varP r n p := by
  rw [sigma_sq_eq]
  have hT : (0 : ℝ) < (TF r n).card := by exact_mod_cast card_TF_pos r n
  rw [div_eq_iff hT.ne']
  have hXY : ∀ t, X r n t - mu r n =
      ∑ p ∈ largePrimes n, (fun p (s : ZMod p) => d r n p s / p - meanP r n p) p (t p) := by
    intro t
    rw [X, mu_eq_sum, ← Finset.sum_sub_distrib]
  have hmean : ∀ p ∈ largePrimes n,
      ∑ s ∈ SF r n p, (fun p (s : ZMod p) => d r n p s / p - meanP r n p) p s = 0 := by
    intro p _
    have hc := (card_SF_pos r n p).ne'
    simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, meanP]
    field_simp
    ring
  rw [Finset.sum_congr rfl (fun t _ => by rw [hXY t])]
  have := sum_boxF_sq (SF r n) _ hmean
  rw [TF, this, ← TF, card_TF, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [Nat.cast_prod, ← Finset.mul_prod_erase _ _ hp, varP, ← mul_assoc,
    div_mul_cancel₀ _ (card_SF_pos r n p).ne']

end HarmonicDigitSumsGaussianEdgeAndThreshold
