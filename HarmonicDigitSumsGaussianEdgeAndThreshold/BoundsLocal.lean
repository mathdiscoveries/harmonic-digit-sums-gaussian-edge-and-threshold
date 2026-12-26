/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import HarmonicDigitSumsGaussianEdgeAndThreshold.Statements
public import Mathlib.Data.Nat.Prime.Factorial

/-!
# One prime at a time: the facts of Steps 4 and 5 about a single block

For a prime `√n < p ≤ n` this module proves the bounds on `d_p` and on the mean and the
variance of `d_p(U_p) / p` that Steps 4–6 of the written proof sum over `p`:

* the dilation step of (4.9) (`d_le_of_cover`): for `r ≥ 1` and `1 ≤ T < p`, a set `B` of positive
  integers with `T b ≤ m_p` for `b ∈ B` and `∑_{b ∈ B} b⁻¹ ≡ T s (mod p)` gives
  `d_p(s) ≤ (∑_{b ∈ B} 1/b) / T`; `BoundsUpper` takes `T = ⌊m_p / F⌋` for `1 ≤ F ≤ m_p`;
* the averaged reflection (4.8): `E d_p(U_p) ≤ r H_{m_p} / 2`;
* `W` as a supremum, and the bound `Var ≤ (max)²`;
* the injective blocks (5b): for an injective prime the mean is `r H_{m_p} / 2`, the
  maximum is `r H_{m_p}`, and `d_p` is a bijection from `S_p` onto `V_r(m_p)`.
-/

@[expose] public section

namespace HarmonicDigitSumsGaussianEdgeAndThreshold

open Finset
open scoped Classical

/-! ## `W` is the largest value of `X` -/

theorem X_le_W {r n : ℕ} {t : (p : ℕ) → ZMod p} (ht : t ∈ TF r n) : X r n t ≤ W r n := by
  rw [W]
  refine le_csSup ((Tuples_finite r n).image _).bddAbove ⟨t, ?_, rfl⟩
  rw [← coe_TF]; exact ht

theorem W_le {r n : ℕ} {B : ℝ} (h : ∀ t ∈ TF r n, X r n t ≤ B) : W r n ≤ B := by
  rw [W]
  refine csSup_le ?_ ?_
  · obtain ⟨t0, ht0⟩ := Finset.card_pos.1 (card_TF_pos r n)
    exact ⟨_, t0, by rw [← coe_TF]; exact ht0, rfl⟩
  · rintro _ ⟨t, ht, rfl⟩
    rw [← coe_TF] at ht; exact h t ht

/-! ## The dilation bound (4.9) -/

/-- Step 4b: a set `B` with `∑_{b ∈ B} b⁻¹ ≡ T s (mod p)` and `T b ≤ m_p` gives the digit
vector with digit `1` at the indices `T b`; it has residue `s` and real sum
`(∑_{b ∈ B} 1/b) / T`, so `d_p(s)` is at most that. -/
theorem d_le_of_cover {r n p : ℕ} (hr : 1 ≤ r) (hp : p.Prime) {T : ℕ} (hT1 : 1 ≤ T)
    (hTp : T < p) {B : Finset ℕ} (hB : ∀ b ∈ B, 1 ≤ b ∧ T * b ≤ mp n p) (s : ZMod p)
    (hres : ∑ b ∈ B, ((b : ℕ) : ZMod p)⁻¹ = (T : ZMod p) * s) :
    d r n p s ≤ (∑ b ∈ B, (1 : ℝ) / b) / T := by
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
  have key := d_le (r := r) (n := n) (p := p) ha
  have hT0 : (T : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun h => by have := Nat.le_of_dvd (by omega) h; omega
  have hres' : digitResidue p (mp n p) a = s := by
    rw [digitResidue, ← Finset.sum_subset hAsub (fun j _ hj => by simp [a, hj])]
    rw [Finset.sum_congr rfl (fun j hj => by simp [a, hj] :
      ∀ j ∈ A, ((a j : ℕ) : ZMod p) * (j : ZMod p)⁻¹ = (j : ZMod p)⁻¹)]
    rw [hA, Finset.sum_image hinj]
    calc ∑ b ∈ B, (((T * b : ℕ) : ℕ) : ZMod p)⁻¹
        = (T : ZMod p)⁻¹ * ∑ b ∈ B, ((b : ℕ) : ZMod p)⁻¹ := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun b _ => by push_cast; rw [mul_inv]
      _ = s := by rw [hres, ← mul_assoc, inv_mul_cancel₀ hT0, one_mul]
  have hsum : digitSum (mp n p) a = (∑ b ∈ B, (1 : ℝ) / b) / T := by
    rw [digitSum, ← Finset.sum_subset hAsub (fun j _ hj => by simp [a, hj])]
    rw [Finset.sum_congr rfl (fun j hj => by simp [a, hj] :
      ∀ j ∈ A, ((a j : ℕ) : ℝ) / j = 1 / j)]
    rw [hA, Finset.sum_image hinj, Finset.sum_div]
    exact Finset.sum_congr rfl fun b _ => by push_cast; rw [div_div, mul_comm]
  rw [← hres']; rw [hsum] at key; exact key

/-! ## Mean and variance of one block -/

theorem d_nonneg_SF {r n p : ℕ} {s : ZMod p} (hs : s ∈ SF r n p) : 0 ≤ d r n p s :=
  d_nonneg (mem_SF.1 hs)

/-- The reflection `s ↦ σ_p − s` permutes `S_p` (4.2), so sums over `S_p` are unchanged. -/
theorem sum_SF_reflect (r n p : ℕ) (f : ZMod p → ℝ) :
    ∑ s ∈ SF r n p, f (sigmaP r n p - s) = ∑ s ∈ SF r n p, f s := by
  refine Finset.sum_nbij' (fun s => sigmaP r n p - s) (fun s => sigmaP r n p - s) ?_ ?_ ?_ ?_ ?_
  · intro s hs; exact mem_SF.2 (sigmaP_sub_mem (mem_SF.1 hs))
  · intro s hs; exact mem_SF.2 (sigmaP_sub_mem (mem_SF.1 hs))
  · intro s _; simp
  · intro s _; simp
  · intro s _; rfl

/-- (4.8): `E d_p(U_p) ≤ r H_{m_p} / 2`, averaging (4.3) over `S_p`. -/
theorem meanP_le (r n p : ℕ) : meanP r n p ≤ r * (harmonic (mp n p) : ℝ) / 2 / p := by
  have hc := card_SF_pos r n p
  rw [meanP, div_le_iff₀ hc]
  have h2 : 2 * ∑ s ∈ SF r n p, d r n p s ≤ (SF r n p).card * (r * (harmonic (mp n p) : ℝ)) := by
    calc 2 * ∑ s ∈ SF r n p, d r n p s
        = ∑ s ∈ SF r n p, (d r n p s + d r n p (sigmaP r n p - s)) := by
          rw [Finset.sum_add_distrib, sum_SF_reflect r n p (d r n p)]; ring
      _ ≤ ∑ _s ∈ SF r n p, (r * (harmonic (mp n p) : ℝ)) :=
          Finset.sum_le_sum fun s hs => d_add_d_reflect_le (mem_SF.1 hs)
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  rw [← Finset.sum_div]
  rcases Nat.eq_zero_or_pos p with hp | hp
  · subst hp; simp
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  rw [div_le_iff₀ hp']
  have : r * (harmonic (mp n p) : ℝ) / 2 / p * (SF r n p).card * p =
      (SF r n p).card * (r * (harmonic (mp n p) : ℝ)) / 2 := by field_simp
  rw [this]; linarith

theorem meanP_nonneg (r n p : ℕ) : 0 ≤ meanP r n p := by
  rw [meanP]
  exact div_nonneg (Finset.sum_nonneg fun s hs => div_nonneg (d_nonneg_SF hs) (Nat.cast_nonneg _))
    (Nat.cast_nonneg _)

theorem meanP_le_of_le {r n p : ℕ} {B : ℝ} (h : ∀ s ∈ SF r n p, d r n p s / p ≤ B) :
    meanP r n p ≤ B := by
  have hc := card_SF_pos r n p
  rw [meanP, div_le_iff₀ hc]
  calc ∑ s ∈ SF r n p, d r n p s / p ≤ ∑ _s ∈ SF r n p, B := Finset.sum_le_sum h
    _ = B * (SF r n p).card := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- The variance of a variable with values in `[0, B]` is at most `B²`. -/
theorem varP_le {r n p : ℕ} {B : ℝ} (h : ∀ s ∈ SF r n p, d r n p s / p ≤ B) :
    varP r n p ≤ B ^ 2 := by
  have hc := card_SF_pos r n p
  have hm0 := meanP_nonneg r n p
  have hmB := meanP_le_of_le h
  rw [varP, div_le_iff₀ hc]
  calc ∑ s ∈ SF r n p, (d r n p s / p - meanP r n p) ^ 2 ≤ ∑ _s ∈ SF r n p, B ^ 2 := by
        refine Finset.sum_le_sum fun s hs => ?_
        have h0 : 0 ≤ d r n p s / p := div_nonneg (d_nonneg_SF hs) (Nat.cast_nonneg _)
        have h1 := h s hs
        exact sq_le_sq' (by linarith) (by linarith)
    _ = B ^ 2 * (SF r n p).card := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

theorem varP_nonneg (r n p : ℕ) : 0 ≤ varP r n p := by
  rw [varP]
  exact div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)

/-! ## Injective blocks (5b) -/

/-- The residue of a digit vector is that of the rational `∑_{j ≤ M} a_j / j` when `M < p`:
equal real sums give equal residues. With injectivity this makes `d_p` a bijection from
`S_p` onto `V_r(m_p)` (Step 5b). -/
theorem digitResidue_eq_of_digitSum_eq {p M : ℕ} (hp : p.Prime) (hM : M < p) {a a' : ℕ → ℕ}
    (h : digitSum M a = digitSum M a') : digitResidue p M a = digitResidue p M a' := by
  haveI := Fact.mk hp
  set F := M.factorial
  have hjF : ∀ j ∈ Icc 1 M, j ∣ F := fun j hj => by
    simp only [Finset.mem_Icc] at hj; exact Nat.dvd_factorial (by omega) hj.2
  have hR : ∀ b : ℕ → ℕ, (F : ℝ) * digitSum M b = ((∑ j ∈ Icc 1 M, b j * (F / j) : ℕ) : ℝ) := by
    intro b
    rw [digitSum, Finset.mul_sum]; push_cast
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj0 : (j : ℝ) ≠ 0 := by simp only [Finset.mem_Icc] at hj; exact_mod_cast (by omega : j ≠ 0)
    rw [Nat.cast_div (hjF j hj) hj0]; field_simp
  have hZ : ∀ b : ℕ → ℕ, (F : ZMod p) * digitResidue p M b =
      ((∑ j ∈ Icc 1 M, b j * (F / j) : ℕ) : ZMod p) := by
    intro b
    rw [digitResidue, Finset.mul_sum]; push_cast
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj0 : (j : ZMod p) ≠ 0 := by
      simp only [Finset.mem_Icc] at hj
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact fun h => by have := Nat.le_of_dvd (by omega) h; omega
    have hF : (F : ZMod p) = (j : ZMod p) * ((F / j : ℕ) : ZMod p) := by
      rw [← Nat.cast_mul, Nat.mul_div_cancel' (hjF j hj)]
    rw [hF]; field_simp
  have hF0 : (F : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff, hp.dvd_factorial]; omega
  have hnat : (∑ j ∈ Icc 1 M, a j * (F / j) : ℕ) = ∑ j ∈ Icc 1 M, a' j * (F / j) := by
    have := hR a; rw [h, hR a'] at this; exact_mod_cast this.symm
  have := hZ a; rw [hnat, ← hZ a'] at this
  exact mul_left_cancel₀ hF0 this

variable {r n p : ℕ}

/-- (5b): for an injective prime, `d_p` of the residue of a vector is its real sum. -/
theorem d_eq_of_inj (hinj : InjectiveP r n p) {a : ℕ → ℕ} (ha : ∀ j, a j ≤ r) :
    d r n p (digitResidue p (mp n p) a) = digitSum (mp n p) a := by
  obtain ⟨a', ha', hres, hsum⟩ := d_mem (⟨a, ha, rfl⟩ : digitResidue p (mp n p) a ∈ S r n p)
  rw [← hsum]; exact hinj a' a ha' ha hres

/-- (5b): for an injective prime, `d_p(σ_p − s) = r H_{m_p} − d_p(s)`. -/
theorem d_reflect_inj (hinj : InjectiveP r n p) {s : ZMod p} (hs : s ∈ S r n p) :
    d r n p (sigmaP r n p - s) = r * (harmonic (mp n p) : ℝ) - d r n p s := by
  obtain ⟨a, ha, hres, hsum⟩ := d_mem hs
  have h1 := d_eq_of_inj hinj (a := fun j => r - a j) (fun j => Nat.sub_le _ _)
  rw [digitResidue_sub ha, digitSum_sub ha, hres, hsum] at h1
  exact h1

/-- (5b): for an injective prime the largest value of `d_p` is `r H_{m_p}`, at `σ_p`. -/
theorem d_sigmaP_inj (hinj : InjectiveP r n p) :
    d r n p (sigmaP r n p) = r * (harmonic (mp n p) : ℝ) := by
  have := d_eq_of_inj hinj (a := fun _ => r) (fun _ => le_rfl)
  rw [sigmaP, this, digitSum, harmonic_eq_sum_Icc, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem sigmaP_mem_SF (r n p : ℕ) : sigmaP r n p ∈ SF r n p :=
  mem_SF.2 ⟨fun _ => r, fun _ => le_rfl, rfl⟩

/-- (5b): for an injective prime `E d_p(U_p) = r H_{m_p} / 2`. -/
theorem meanP_inj (hinj : InjectiveP r n p) :
    meanP r n p = r * (harmonic (mp n p) : ℝ) / 2 / p := by
  have hc := card_SF_pos r n p
  rw [meanP, div_eq_iff hc.ne']
  have h2 : 2 * ∑ s ∈ SF r n p, d r n p s = (SF r n p).card * (r * (harmonic (mp n p) : ℝ)) := by
    calc 2 * ∑ s ∈ SF r n p, d r n p s
        = ∑ s ∈ SF r n p, (d r n p s + d r n p (sigmaP r n p - s)) := by
          rw [Finset.sum_add_distrib, sum_SF_reflect r n p (d r n p)]; ring
      _ = ∑ _s ∈ SF r n p, (r * (harmonic (mp n p) : ℝ)) :=
          Finset.sum_congr rfl fun s hs => by rw [d_reflect_inj hinj (mem_SF.1 hs)]; ring
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  rw [← Finset.sum_div]
  rcases Nat.eq_zero_or_pos p with hp | hp
  · subst hp; simp
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  field_simp
  linarith

/-- The variance of the uniform distribution on `V_r(m)` about `r H_m / 2` (Step 5b). -/
noncomputable def VarV (r m : ℕ) : ℝ :=
  (∑ v ∈ (V_finite r m).toFinset, (v - r * (harmonic m : ℝ) / 2) ^ 2) / (V r m).ncard

/-- (5b): for an injective prime, `d_p(U_p)` is uniform on `V_r(m_p)`, so
`Var(d_p(U_p) / p) = 𝒱_r(m_p) / p²`. -/
theorem varP_inj (hp : p.Prime) (hmp : mp n p < p) (hinj : InjectiveP r n p) :
    varP r n p = VarV r (mp n p) / (p : ℝ) ^ 2 := by
  set Vf := (V_finite r (mp n p)).toFinset
  have hmaps : ∀ s ∈ SF r n p, d r n p s ∈ Vf := by
    intro s hs
    obtain ⟨a, ha, -, hsum⟩ := d_mem (mem_SF.1 hs)
    rw [Set.Finite.mem_toFinset]; exact ⟨a, ha, hsum⟩
  have hinjOn : Set.InjOn (d r n p) (SF r n p) := by
    intro s hs s' hs' h
    obtain ⟨a, ha, hres, hsum⟩ := d_mem (mem_SF.1 hs)
    obtain ⟨a', ha', hres', hsum'⟩ := d_mem (mem_SF.1 hs')
    rw [← hres, ← hres']
    exact digitResidue_eq_of_digitSum_eq hp hmp (by rw [hsum, hsum', h])
  have hsurj : Set.SurjOn (d r n p) (SF r n p) Vf := by
    intro v hv
    rw [Finset.mem_coe, Set.Finite.mem_toFinset] at hv
    obtain ⟨a, ha, rfl⟩ := hv
    exact ⟨digitResidue p (mp n p) a, mem_SF.2 ⟨a, ha, rfl⟩, d_eq_of_inj hinj ha⟩
  have hsum : ∀ g : ℝ → ℝ, ∑ s ∈ SF r n p, g (d r n p s) = ∑ v ∈ Vf, g v := fun g =>
    Finset.sum_nbij (d r n p) hmaps hinjOn hsurj (fun _ _ => rfl)
  have hcard : (SF r n p).card = Vf.card := Finset.card_nbij (d r n p) hmaps hinjOn hsurj
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp.pos
  rw [varP, VarV, meanP_inj hinj, Set.ncard_eq_toFinset_card _ (V_finite r (mp n p)), ← hcard]
  rw [hsum (fun v => (v / p - r * (harmonic (mp n p) : ℝ) / 2 / p) ^ 2)]
  have hv : ∀ v : ℝ, (v / p - r * (harmonic (mp n p) : ℝ) / 2 / p) ^ 2 =
      (v - r * (harmonic (mp n p) : ℝ) / 2) ^ 2 / (p : ℝ) ^ 2 := by
    intro v; field_simp
  simp_rw [hv]
  rw [← Finset.sum_div, div_right_comm]

end HarmonicDigitSumsGaussianEdgeAndThreshold
