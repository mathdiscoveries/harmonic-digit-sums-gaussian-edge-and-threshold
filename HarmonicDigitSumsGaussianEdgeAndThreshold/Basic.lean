/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import HarmonicDigitSumsGaussianEdgeAndThreshold.Defs
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.IntervalCases

/-!
# Step 1 of the proof: prime powers, residues and necessity

Facts about `Q_p`, `m_p`, `c_p` for a prime `p ≤ n`; digit sums over a finite index
set; and the residue formula (4.1) of the written proof, Step 1a. `Necessity` uses the
formula to prove that every element of `V_r(n)` is locally admissible.
-/

@[expose] public section

namespace HarmonicDigitSumsGaussianEdgeAndThreshold

open Finset

/-! ## `Q_p`, `m_p`, `c_p` -/

section PrimePowers

variable {n p : ℕ}

theorem Qp_pos (hp : p.Prime) : 0 < Qp n p := pow_pos hp.pos _

theorem Qp_le (hn : n ≠ 0) : Qp n p ≤ n := Nat.pow_log_le_self p hn

theorem lt_mul_Qp (hp : p.Prime) : n < p * Qp n p := by
  have := Nat.lt_pow_succ_log_self hp.one_lt n
  rw [pow_succ] at this; rw [Qp]; linarith

theorem mp_lt (hp : p.Prime) : mp n p < p := by
  rw [mp, Nat.div_lt_iff_lt_mul (Qp_pos hp)]; exact lt_mul_Qp hp

theorem one_le_mp (hp : p.Prime) (hpn : p ≤ n) : 1 ≤ mp n p := by
  rw [mp, Nat.one_le_div_iff (Qp_pos hp)]; exact Qp_le (by have := hp.pos; omega)

theorem factorization_lcmUpto' (hp : p.Prime) :
    (Nat.lcmUpto n).factorization p = Nat.log p n := Nat.factorization_lcmUpto n hp

theorem Qp_dvd_lcmUpto (hp : p.Prime) : Qp n p ∣ Nat.lcmUpto n := by
  have := Nat.ordProj_dvd (Nat.lcmUpto n) p
  rwa [factorization_lcmUpto' hp] at this

theorem cp_mul_Qp (hp : p.Prime) : cp n p * Qp n p = Nat.lcmUpto n :=
  Nat.div_mul_cancel (Qp_dvd_lcmUpto hp)

theorem cp_pos (hp : p.Prime) : 0 < cp n p := by
  have h1 := cp_mul_Qp (n := n) hp
  have h2 := Nat.lcmUpto_pos n
  rcases Nat.eq_zero_or_pos (cp n p) with h | h
  · rw [h, zero_mul] at h1; omega
  · exact h

theorem not_dvd_cp (hp : p.Prime) : ¬ p ∣ cp n p := by
  intro h
  have h1 := cp_mul_Qp (n := n) hp
  have : p ^ (Nat.log p n + 1) ∣ Nat.lcmUpto n := by
    rw [← h1, Qp, pow_succ, mul_comm (p ^ _) p]; exact mul_dvd_mul_right h _
  have h3 := (Nat.Prime.pow_dvd_iff_le_factorization hp (Nat.lcmUpto_ne_zero n)).1 this
  rw [factorization_lcmUpto' hp] at h3; omega

theorem coprime_cp (hp : p.Prime) : Nat.Coprime p (cp n p) :=
  (Nat.Prime.coprime_iff_not_dvd hp).2 (not_dvd_cp hp)

theorem cp_ne_zero_zmod (hp : p.Prime) : ((cp n p : ℕ) : ZMod p) ≠ 0 := by
  haveI hfact : Fact p.Prime := ⟨hp⟩
  rw [Ne, ZMod.natCast_eq_zero_iff]; exact not_dvd_cp hp

/-- For a prime `p` with `n < p²`, `Q_p = p` when `p ≤ n`. -/
theorem Qp_eq_self (hp : p.Prime) (hpn : p ≤ n) (hn : n < p ^ 2) : Qp n p = p := by
  rw [Qp]
  have : Nat.log p n = 1 := by
    rw [Nat.log_eq_iff (Or.inl one_ne_zero)]
    exact ⟨by simpa using hpn, by simpa using hn⟩
  rw [this, pow_one]

theorem mp_eq_div (hp : p.Prime) (hpn : p ≤ n) (hn : n < p ^ 2) : mp n p = n / p := by
  rw [mp, Qp_eq_self hp hpn hn]

/-- A positive integer `k ≤ n` divides `L_n`. -/
theorem dvd_lcmUpto {k : ℕ} (hk : k ∈ Icc 1 n) : k ∣ Nat.lcmUpto n :=
  Finset.dvd_lcm (s := Icc 1 n) (f := id) hk

/-- For `1 ≤ k ≤ n` and `p` prime, if `p^a` divides `k` then `a ≤ Nat.log p n`; used for the
residue formula. -/
theorem factorization_le_log {k : ℕ} (hp : p.Prime) (hk : k ∈ Icc 1 n) :
    k.factorization p ≤ Nat.log p n := by
  rw [← factorization_lcmUpto' hp]
  exact (Nat.factorization_le_iff_dvd (by simp at hk; omega) (Nat.lcmUpto_ne_zero n)).2
    (dvd_lcmUpto hk) p

/-- Step 1a: an index `k ≤ n` not divisible by `Q_p` has `p ∣ L_n / k`. -/
theorem prime_dvd_lcm_div {k : ℕ} (hp : p.Prime) (hk : k ∈ Icc 1 n) (hQ : ¬ Qp n p ∣ k) :
    p ∣ Nat.lcmUpto n / k := by
  have hk0 : k ≠ 0 := by simp at hk; omega
  have hkL := dvd_lcmUpto hk
  have hv : k.factorization p < Nat.log p n := by
    rcases lt_or_eq_of_le (factorization_le_log hp hk) with h | h
    · exact h
    · exact absurd (by rw [Qp, ← h]; exact Nat.ordProj_dvd k p) hQ
  have hdiv : Nat.lcmUpto n / k ≠ 0 := by
    have := Nat.div_pos (Nat.le_of_dvd (Nat.lcmUpto_pos n) hkL) (Nat.pos_of_ne_zero hk0)
    omega
  rw [hp.dvd_iff_one_le_factorization hdiv, Nat.factorization_div hkL]
  simp only [Finsupp.coe_tsub, Pi.sub_apply, factorization_lcmUpto' hp]
  omega

/-- Step 1a. For `p` prime, `1 ≤ j ≤ m_p` and `k = Q_p · j` we have `j ∣ c_p` (this lemma) and
`L_n / k = c_p / j` (`lcm_div_Qp_mul`). -/
theorem dvd_cp {j : ℕ} (hp : p.Prime) (hj : j ∈ Icc 1 (mp n p)) : j ∣ cp n p := by
  have hjn : Qp n p * j ∈ Icc 1 n := by
    simp only [mem_Icc] at hj ⊢
    refine ⟨Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (Qp_pos hp).ne' (by omega)), ?_⟩
    have := (Nat.le_div_iff_mul_le (Qp_pos hp)).1 (show j ≤ n / Qp n p from hj.2)
    linarith [mul_comm j (Qp n p)]
  have h := dvd_lcmUpto hjn
  rw [← cp_mul_Qp (n := n) hp, mul_comm (Qp n p) j] at h
  exact Nat.dvd_of_mul_dvd_mul_right (Qp_pos hp) h

theorem lcm_div_Qp_mul {j : ℕ} (hp : p.Prime) (hj : j ∈ Icc 1 (mp n p)) :
    Nat.lcmUpto n / (Qp n p * j) = cp n p / j := by
  rw [← cp_mul_Qp (n := n) hp, mul_comm (Qp n p) j, Nat.mul_div_mul_right _ _ (Qp_pos hp)]

end PrimePowers

/-- `H_n = ∑_{1 ≤ k ≤ n} 1/k` in `ℝ`. -/
theorem harmonic_eq_sum_Icc (n : ℕ) : (harmonic n : ℝ) = ∑ k ∈ Icc 1 n, (1 : ℝ) / k := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [harmonic_succ, Finset.sum_Icc_succ_top (by omega), ← ih]
    push_cast; ring

/-! ## Digit sums over a finite index set -/

/-- Values `∑_{k ∈ A} a_k / k` with digits `0 ≤ a_k ≤ r`. -/
def VA (r : ℕ) (A : Finset ℕ) : Set ℝ :=
  {x | ∃ a : ℕ → ℕ, (∀ k, a k ≤ r) ∧ ∑ k ∈ A, (a k : ℝ) / k = x}

theorem V_eq_VA (r n : ℕ) : V r n = VA r (Icc 1 n) := rfl

theorem zero_mem_VA (r : ℕ) (A : Finset ℕ) : (0 : ℝ) ∈ VA r A :=
  ⟨fun _ => 0, fun _ => Nat.zero_le _, by simp⟩

theorem VA_mono {r : ℕ} {A B : Finset ℕ} (h : A ⊆ B) : VA r A ⊆ VA r B := by
  classical
  rintro x ⟨a, ha, rfl⟩
  refine ⟨fun k => if k ∈ A then a k else 0, fun k => ?_, ?_⟩
  · dsimp only
    split_ifs
    · exact ha k
    · exact Nat.zero_le _
  · rw [← Finset.sum_subset h (f := fun k => ((if k ∈ A then a k else 0 : ℕ) : ℝ) / k)]
    · exact Finset.sum_congr rfl fun k hk => by simp [hk]
    · intro k _ hk; simp [hk]

theorem VA_add {r : ℕ} {A B : Finset ℕ} (h : Disjoint A B) {x y : ℝ} (hx : x ∈ VA r A)
    (hy : y ∈ VA r B) : x + y ∈ VA r (A ∪ B) := by
  classical
  obtain ⟨a, ha, rfl⟩ := hx
  obtain ⟨b, hb, rfl⟩ := hy
  refine ⟨fun k => if k ∈ A then a k else b k, fun k => ?_, ?_⟩
  · dsimp only
    split_ifs
    · exact ha k
    · exact hb k
  · rw [Finset.sum_union h]
    congr 1
    · exact Finset.sum_congr rfl fun k hk => by simp [hk]
    · exact Finset.sum_congr rfl fun k hk => by
        simp [Finset.disjoint_right.1 h hk]

theorem VA_union_subset {r : ℕ} {A B C : Finset ℕ} (h : Disjoint A B) (hC : A ∪ B ⊆ C)
    {x y : ℝ} (hx : x ∈ VA r A) (hy : y ∈ VA r B) : x + y ∈ VA r C :=
  VA_mono hC (VA_add h hx hy)

theorem VA_nonneg {r : ℕ} {A : Finset ℕ} {x : ℝ} (hx : x ∈ VA r A) : 0 ≤ x := by
  obtain ⟨a, -, rfl⟩ := hx
  exact Finset.sum_nonneg fun k _ => by positivity

theorem VA_le {r : ℕ} {A : Finset ℕ} {x : ℝ} (hx : x ∈ VA r A) :
    x ≤ r * ∑ k ∈ A, (1 : ℝ) / k := by
  obtain ⟨a, ha, rfl⟩ := hx
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [mul_one_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast ha k) (Nat.cast_nonneg k)

/-- For positive `c`, a digit sum over `A` divided by `c` is a digit sum over `c · A`.
Used for the ordinary pools. -/
theorem VA_image_mul {r c : ℕ} (hc : 0 < c) {A : Finset ℕ} {x : ℝ} (hx : x ∈ VA r A) :
    x / c ∈ VA r (A.image (fun j => c * j)) := by
  classical
  obtain ⟨a, ha, rfl⟩ := hx
  refine ⟨fun k => a (k / c), fun k => ha _, ?_⟩
  rw [Finset.sum_image (fun i _ j _ h => Nat.eq_of_mul_eq_mul_left hc h), Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Nat.mul_div_cancel_left _ hc]
  push_cast
  rw [div_div, mul_comm (c : ℝ)]

/-! ## The numerator of a digit sum -/

/-- The integer `b` with `∑_{k ≤ n} a_k / k = b / L_n`. -/
def numer (n : ℕ) (a : ℕ → ℤ) : ℤ :=
  ∑ k ∈ Icc 1 n, a k * ((Nat.lcmUpto n / k : ℕ) : ℤ)

theorem sum_eq_numer_div (n : ℕ) (a : ℕ → ℤ) :
    ∑ k ∈ Icc 1 n, (a k : ℝ) / k = (numer n a : ℝ) / (Nat.lcmUpto n : ℝ) := by
  have hL : (Nat.lcmUpto n : ℝ) ≠ 0 := by exact_mod_cast Nat.lcmUpto_ne_zero n
  rw [numer, eq_div_iff hL, Finset.sum_mul, Int.cast_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk0 : (k : ℝ) ≠ 0 := by simp at hk; exact_mod_cast (show k ≠ 0 by omega)
  rw [Int.cast_mul, Int.cast_natCast, Nat.cast_div (dvd_lcmUpto hk) hk0]
  field_simp

/-- The residue `s_p(b / L_n) = b · c_p⁻¹ mod p`. -/
def sres (n p : ℕ) (b : ℤ) : ZMod p := (b : ZMod p) * ((cp n p : ℕ) : ZMod p)⁻¹

theorem LocallyAdmissible_iff {r n : ℕ} {x : ℝ} :
    LocallyAdmissible r n x ↔ ∃ b : ℤ, x = (b : ℝ) / (Nat.lcmUpto n : ℝ) ∧
      ∀ p : ℕ, p.Prime → p ≤ n → sres n p b ∈ S r n p := Iff.rfl

/-- The residue formula (4.1) of the written proof: the residue of a digit sum at `p` is
the residue of its block of multiples of `Q_p`. -/
theorem sres_numer {n p : ℕ} (hp : p.Prime) (a : ℕ → ℤ) :
    sres n p (numer n a) =
      ∑ j ∈ Icc 1 (mp n p), (a (Qp n p * j) : ZMod p) * (j : ZMod p)⁻¹ := by
  haveI hfact : Fact p.Prime := ⟨hp⟩
  classical
  have hcp := cp_ne_zero_zmod (n := n) hp
  rw [sres, numer, Int.cast_sum, Finset.sum_mul]
  simp only [Int.cast_mul, Int.cast_natCast]
  -- split the index set into multiples of `Q_p` and the rest
  rw [← Finset.sum_filter_add_sum_filter_not (Icc 1 n) (fun k => Qp n p ∣ k)]
  have h0 : ∑ k ∈ (Icc 1 n).filter (fun k => ¬ Qp n p ∣ k),
      (a k : ZMod p) * ((Nat.lcmUpto n / k : ℕ) : ZMod p) * ((cp n p : ℕ) : ZMod p)⁻¹ = 0 := by
    refine Finset.sum_eq_zero fun k hk => ?_
    simp only [Finset.mem_filter] at hk
    rw [(ZMod.natCast_eq_zero_iff _ _).2 (prime_dvd_lcm_div hp hk.1 hk.2)]
    simp
  rw [h0, add_zero]
  have himg : (Icc 1 n).filter (fun k => Qp n p ∣ k) =
      (Icc 1 (mp n p)).image (fun j => Qp n p * j) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro ⟨⟨hk1, hkn⟩, j, rfl⟩
      refine ⟨j, ⟨?_, ?_⟩, rfl⟩
      · rcases Nat.eq_zero_or_pos j with h | h
        · simp [h] at hk1
        · exact h
      · rw [mp]; exact (Nat.le_div_iff_mul_le (Qp_pos hp)).2 (by linarith [mul_comm j (Qp n p)])
    · rintro ⟨j, ⟨hj1, hjm⟩, rfl⟩
      refine ⟨⟨Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (Qp_pos hp).ne' (by omega)), ?_⟩,
        dvd_mul_right _ _⟩
      have := (Nat.le_div_iff_mul_le (Qp_pos hp)).1 (show j ≤ n / Qp n p from hjm)
      linarith [mul_comm j (Qp n p)]
  rw [himg, Finset.sum_image (fun i _ j _ h => Nat.eq_of_mul_eq_mul_left (Qp_pos hp) h)]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [lcm_div_Qp_mul hp hj]
  have hjc := dvd_cp (n := n) hp hj
  have hj0 : (j : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro h
    have := Nat.le_of_dvd (by simp at hj; omega) h
    have := mp_lt (n := n) hp
    simp at hj; omega
  have hc := Nat.cast_div (K := ZMod p) hjc hj0
  rw [hc]
  field_simp

end HarmonicDigitSumsGaussianEdgeAndThreshold
