/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import HarmonicDigitSumsGaussianEdgeAndThreshold.Statements
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Lemma 2.1, the Fourier side

For a prime `s`, a finite set `P` of indices and residues `w_b` modulo `s`, the number of
subsets `B ⊆ P` with `∑_{b ∈ B} w_b = a` is expressed through the additive characters of
`ZMod s` (the identity behind (2.1) of the written proof):

  `s · #{B ⊆ P : ∑_{b ∈ B} w_b = a} = ∑_t ψ(−t a) ∏_{b ∈ P} (1 + ψ(t w_b))`,

with `ψ = ZMod.stdAddChar`, `ψ(x) = exp(2πi x/s)`. The factors satisfy
`‖1 + ψ(x)‖² = 4 − 4 sin²(π x/s)`, and a factor whose residue is far from `0` is at most
`2(1 − 2/L⁸)` (Jordan's inequality `sin y ≥ 2y/π` in place of `cos y ≤ exp(−y²/2)`).
-/

@[expose] public section

namespace HarmonicDigitSumsGaussianEdgeAndThreshold

open Finset Complex

/-- An additive character turns a finite sum into a product; used to expand
`ψ(t (∑_{b ∈ B} w_b − a))` in Lemma 2.1. -/
theorem addChar_map_sum {A M : Type*} [AddCommMonoid A] [CommMonoid M] (ψ : AddChar A M)
    {ι : Type*} (B : Finset ι) (f : ι → A) : ψ (∑ i ∈ B, f i) = ∏ i ∈ B, ψ (f i) := by
  classical
  induction B using Finset.induction_on with
  | empty => simp
  | insert i B hi ih => rw [sum_insert hi, prod_insert hi, AddChar.map_add_eq_mul, ih]

/-- Lemma 2.1, the orthogonality identity: `s` times the number of subsets of `P` whose
residues sum to `a` equals `∑_t ψ(−t a) ∏_{b ∈ P} (1 + ψ(t w_b))`. -/
theorem subset_count_fourier (s : ℕ) [NeZero s] {ι : Type*} (P : Finset ι) (w : ι → ZMod s)
    (a : ZMod s) :
    ∑ B ∈ P.powerset, (if ∑ b ∈ B, w b = a then (s : ℂ) else 0) =
      ∑ t : ZMod s, ZMod.stdAddChar (-(t * a)) * ∏ b ∈ P, (1 + ZMod.stdAddChar (t * w b)) := by
  classical
  have hψ := ZMod.isPrimitive_stdAddChar s
  have h1 : ∀ B ∈ P.powerset, (if ∑ b ∈ B, w b = a then (s : ℂ) else 0) =
      ∑ t : ZMod s, ZMod.stdAddChar (-(t * a)) * ∏ b ∈ B, ZMod.stdAddChar (t * w b) := by
    intro B _
    have := AddChar.sum_mulShift (∑ b ∈ B, w b - a) hψ
    simp only [sub_eq_zero, ZMod.card] at this
    rw [Nat.cast_ite, Nat.cast_zero] at this
    rw [← this]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [mul_sub, sub_eq_add_neg, AddChar.map_add_eq_mul, mul_comm, Finset.mul_sum,
      addChar_map_sum]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [← Finset.mul_sum]
  congr 1
  have := Finset.prod_add (fun b => ZMod.stdAddChar (t * w b)) (fun _ => (1 : ℂ)) P
  simp only [prod_const_one, mul_one] at this
  rw [← this]
  exact Finset.prod_congr rfl fun b _ => add_comm _ _

/-- The values of `ψ` have norm `1`; used to drop the factor `ψ(−t a)` in Lemma 2.1. -/
theorem norm_stdAddChar (s : ℕ) [NeZero s] (x : ZMod s) : ‖ZMod.stdAddChar x‖ = 1 := by
  rw [ZMod.stdAddChar_apply]; exact Circle.norm_coe _

/-- `‖1 + ψ(x)‖² = 4 − 4 sin²(π x/s)`, the identity `|(1 + e(y))/2| = |cos π y|` of
Lemma 2.1, written with `sin`. -/
theorem sq_norm_one_add_stdAddChar (s : ℕ) [NeZero s] (x : ZMod s) :
    ‖1 + ZMod.stdAddChar x‖ ^ 2 = 4 - 4 * Real.sin (Real.pi * x.val / s) ^ 2 := by
  set y : ℝ := Real.pi * x.val / s with hy
  have hexp : ZMod.stdAddChar x = Complex.exp (((2 * y : ℝ) : ℂ) * I) := by
    rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply, hy]
    congr 1; push_cast; ring
  rw [hexp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.sq_norm,
    Complex.normSq_apply]
  simp only [Complex.add_re, Complex.one_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
    Complex.ofReal_im, Complex.I_im, Complex.add_im, Complex.one_im, Complex.mul_im]
  rw [Real.cos_two_mul, Real.sin_two_mul]
  have := Real.sin_sq_add_cos_sq y
  nlinarith [this]

/-- Jordan's inequality on both halves: `sin(π v/s) ≥ 2 min(v, s − v)/s` for `v < s`. Used to
bound the factors of the good indices in Lemma 2.1. -/
theorem two_mul_min_le_sin {s v : ℕ} (hs : 0 < s) (hv : v < s) :
    2 * (min v (s - v) : ℕ) / (s : ℝ) ≤ Real.sin (Real.pi * v / s) := by
  have hsr : (0 : ℝ) < s := by exact_mod_cast hs
  rcases le_total v (s - v) with h | h
  · rw [min_eq_left h]
    have h2 : (2 * v : ℝ) ≤ s := by
      have : 2 * v ≤ s := by omega
      exact_mod_cast this
    have hx0 : 0 ≤ Real.pi * v / s := by positivity
    have hx1 : Real.pi * v / s ≤ Real.pi / 2 := by
      rw [div_le_div_iff₀ hsr (by norm_num)]; nlinarith [Real.pi_pos]
    have := Real.mul_le_sin hx0 hx1
    calc 2 * ((v : ℕ) : ℝ) / s = 2 / Real.pi * (Real.pi * v / s) := by
          field_simp
      _ ≤ _ := this
  · rw [min_eq_right h]
    have hcast : ((s - v : ℕ) : ℝ) = s - v := by rw [Nat.cast_sub hv.le]
    have h2 : (2 * (s - v) : ℝ) ≤ s := by
      have : 2 * (s - v) ≤ s := by omega
      rw [← hcast]; exact_mod_cast this
    have hx0 : 0 ≤ Real.pi * (s - v : ℕ) / s := by positivity
    have hx1 : Real.pi * (s - v : ℕ) / s ≤ Real.pi / 2 := by
      rw [div_le_div_iff₀ hsr (by norm_num), hcast]; nlinarith [Real.pi_pos]
    have := Real.mul_le_sin hx0 hx1
    have hsin : Real.sin (Real.pi * v / s) = Real.sin (Real.pi * (s - v : ℕ) / s) := by
      rw [hcast, ← Real.sin_pi_sub]; congr 1; field_simp
    rw [hsin]
    calc 2 * ((s - v : ℕ) : ℝ) / s = 2 / Real.pi * (Real.pi * (s - v : ℕ) / s) := by
          field_simp
      _ ≤ _ := this

/-- Lemma 2.1, the product: a factor `1 + ψ(x)` whose residue `x` is at distance more than
`s / L⁴` from `0` has norm at most `2 (1 − 2/L⁸)`. -/
theorem norm_one_add_le_of_far {s : ℕ} [NeZero s] (x : ZMod s) {L : ℝ} (hL : 2 ≤ L ^ 8)
    (hfar : (s : ℝ) < L ^ 4 * (min x.val (s - x.val) : ℕ)) :
    ‖1 + ZMod.stdAddChar x‖ ≤ 2 * (1 - 2 / L ^ 8) := by
  have hs : 0 < s := Nat.pos_of_neZero s
  have hsr : (0 : ℝ) < s := by exact_mod_cast hs
  have hL4 : 0 < L ^ 4 := by
    by_contra h; push Not at h
    have : L ^ 4 * (min x.val (s - x.val) : ℕ) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg h (Nat.cast_nonneg _)
    linarith
  have hL8 : L ^ 8 = (L ^ 4) ^ 2 := by ring
  have hsin := two_mul_min_le_sin hs (ZMod.val_lt x)
  set d : ℝ := ((min x.val (s - x.val) : ℕ) : ℝ)
  have hd : 1 / L ^ 4 < d / s := by
    rw [div_lt_div_iff₀ hL4 hsr]; linarith
  have hsin2 : 2 / L ^ 4 < Real.sin (Real.pi * x.val / s) := by
    have : 2 / L ^ 4 < 2 * d / s := by
      rw [mul_div_assoc, show (2:ℝ) / L ^ 4 = 2 * (1 / L ^ 4) by ring]; linarith
    linarith
  have hpos : 0 < 2 / L ^ 4 := by positivity
  have hsq : 4 / L ^ 8 < Real.sin (Real.pi * x.val / s) ^ 2 := by
    have := pow_lt_pow_left₀ hsin2 hpos.le (two_ne_zero)
    have e : (2 / L ^ 4) ^ 2 = 4 / L ^ 8 := by rw [hL8]; ring
    linarith
  have hnorm := sq_norm_one_add_stdAddChar s x
  have hX : 0 ≤ 2 * (1 - 2 / L ^ 8) := by
    have : 2 / L ^ 8 ≤ 1 := by
      rw [div_le_one (by linarith)]; exact hL
    linarith
  have hX2 : ‖1 + ZMod.stdAddChar x‖ ^ 2 ≤ (2 * (1 - 2 / L ^ 8)) ^ 2 := by
    have : 0 ≤ (2 / L ^ 8) ^ 2 := sq_nonneg _
    have e : (2 * (1 - 2 / L ^ 8)) ^ 2 = 4 - 4 * (4 / L ^ 8) + 4 * (2 / L ^ 8) ^ 2 := by ring
    linarith
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) hX two_ne_zero).1 hX2

/-- Every factor `1 + ψ(x)` has norm at most `2`; used for the bad indices of Lemma 2.1. -/
theorem norm_one_add_le_two {s : ℕ} [NeZero s] (x : ZMod s) : ‖1 + ZMod.stdAddChar x‖ ≤ 2 := by
  calc ‖1 + ZMod.stdAddChar x‖ ≤ ‖(1 : ℂ)‖ + ‖ZMod.stdAddChar x‖ := norm_add_le _ _
    _ = 2 := by rw [norm_stdAddChar, norm_one]; norm_num

/-- Lemma 2.1, the product bound: if at least `g` indices of `P` are far from `0` (at
distance more than `s / L⁴`), the product has norm at most `2^{#P} (1 − 2/L⁸)^g`. -/
theorem norm_prod_le {s : ℕ} [NeZero s] {ι : Type*} (P : Finset ι) (x : ι → ZMod s) {L : ℝ}
    (hL : 2 ≤ L ^ 8) (g : ℕ)
    (hg : g ≤ #(P.filter fun b => (s : ℝ) < L ^ 4 * (min (x b).val (s - (x b).val) : ℕ))) :
    ‖∏ b ∈ P, (1 + ZMod.stdAddChar (x b))‖ ≤ 2 ^ #P * (1 - 2 / L ^ 8) ^ g := by
  classical
  set G := P.filter fun b => (s : ℝ) < L ^ 4 * (min (x b).val (s - (x b).val) : ℕ)
  have hq0 : 0 ≤ 1 - 2 / L ^ 8 := by
    have : 2 / L ^ 8 ≤ 1 := by rw [div_le_one (by linarith)]; exact hL
    linarith
  have hq1 : 1 - 2 / L ^ 8 ≤ 1 := by
    have : 0 ≤ 2 / L ^ 8 := by apply div_nonneg <;> linarith
    linarith
  rw [norm_prod]
  calc ∏ b ∈ P, ‖1 + ZMod.stdAddChar (x b)‖
      ≤ ∏ b ∈ P, (2 * (if b ∈ G then (1 - 2 / L ^ 8) else 1)) := by
        refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun b hb => ?_
        split_ifs with h
        · exact norm_one_add_le_of_far _ hL (Finset.mem_filter.1 h).2
        · rw [mul_one]; exact norm_one_add_le_two _
    _ = 2 ^ #P * (1 - 2 / L ^ 8) ^ #G := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_ite_mem,
          Finset.inter_eq_right.2 (Finset.filter_subset _ _), Finset.prod_const]
    _ ≤ 2 ^ #P * (1 - 2 / L ^ 8) ^ g := by
        exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hq0 hq1 hg) (by positivity)

end HarmonicDigitSumsGaussianEdgeAndThreshold
