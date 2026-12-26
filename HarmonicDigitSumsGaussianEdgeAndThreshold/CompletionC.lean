/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import HarmonicDigitSumsGaussianEdgeAndThreshold.CompletionB

/-!
# Completion, part C: the levels in decreasing order (Step 3b)

The residual is `ρ = c / L_n` with `c ∈ ℤ`. The written proof keeps the invariant that
every odd prime power dividing the denominator of `ρ` is a level `≤ q_i`; here the odd
primes `p ≤ √n` are treated one at a time, from the largest down, and the levels of each
`p` from `Q_p` down to `p`. In terms of the numerator `c` the invariant becomes:

* before the level `p^a` of `p`: `p^{e − a} ∣ c`, where `Q_p = p^e` (`level_step`);
* before the prime `p`: `Q_{p'} ∣ c` for every odd prime `p' > p` and every `p' > √n`
  (`levels_claim`).

The step at an ordinary level uses a short cover (Case 1); the step at an exceptional
level uses the local condition `s_p(ρ) ∈ S_p` (Case 2), which holds because no index used
before is a multiple of `Q_p` (Fact (E)). When all odd primes are done, `ρ` has a power of
two as denominator and the binary finish (3d) completes it. The cost of each level is
bounded by `levelCost` (3c).
-/

@[expose] public section

namespace HarmonicDigitSumsGaussianEdgeAndThreshold

open Finset

/-- The cost bound of the level `p^a` (3c): `1 / (p^a T_q)` at an ordinary level,
`r H_{m_p} / Q_p` at an exceptional one. -/
noncomputable def levelCost (r n F p a : ℕ) : ℝ :=
  if a = Nat.log p n ∧ n < Qp n p * Fp F p then (r : ℝ) * (harmonic (mp n p) : ℝ) / (Qp n p : ℝ)
  else 1 / ((p ^ a * Tq n F p a : ℕ) : ℝ)

/-- The total cost bound of the levels `p, …, p^a`. -/
noncomputable def costLE (r n F p a : ℕ) : ℝ := ∑ a' ∈ Icc 1 a, levelCost r n F p a'

/-- The total cost bound of the levels of the odd primes `p ≤ m`, `p² ≤ n`. -/
noncomputable def costUpTo (r n F m : ℕ) : ℝ :=
  ∑ p ∈ (smallOdd n).filter (· ≤ m), costLE r n F p (Nat.log p n)

/-- A cover of every residue modulo `p` by a set of integers in `[1, min(F, p − 1)]` with
real sum at most `1` (Corollary 2.7 at the prime `p`). -/
def CoverAtB (F p : ℕ) : Prop :=
  ∀ h : ZMod p, ∃ B : Finset ℕ, (∀ b ∈ B, 1 ≤ b ∧ b < p ∧ b ≤ F) ∧
    ∑ b ∈ B, ((b : ℕ) : ZMod p)⁻¹ = h ∧ ∑ b ∈ B, (1 : ℝ) / b ≤ 1

/-- Step 3b, Case 1: the step at an ordinary level `q = p^a`. If `p^{e−a} ∣ c`, a cover of
`T h` with `h = (c / p^{e−a}) c_p⁻¹` gives digits `1` on `q T b`, `b ∈ B`, and the new
numerator is divisible by `p^{e−a+1}`. The cost is at most `1 / (q T)`. -/
theorem ord_step {r n F p a : ℕ} (hr : 1 ≤ r) (hF : 1 ≤ F) (hp : p ∈ smallOdd n)
    (ha : a ∈ Icc 1 (Nat.log p n)) (hord : ¬ (a = Nat.log p n ∧ n < Qp n p * Fp F p))
    (hcov : CoverAtB F p) (c : ℤ) (hc : (p : ℤ) ^ (Nat.log p n - a) ∣ c) :
    ∃ c' : ℤ, ∃ y ∈ VA r (pool n F p a),
      (c : ℝ) / (Nat.lcmUpto n : ℝ) = y + (c' : ℝ) / (Nat.lcmUpto n : ℝ) ∧
      y ≤ levelCost r n F p a ∧ (p : ℤ) ^ (Nat.log p n - a + 1) ∣ c' := by
  obtain ⟨hpp, hp2, -⟩ := mem_smallOdd.1 hp
  haveI : Fact p.Prime := ⟨hpp⟩
  have hp3 := three_le_of_mem_smallOdd hp
  set e := Nat.log p n with he
  set T := Tq n F p a with hT
  set D := Fp F p with hD
  have hle := ord_le hp ha hord
  have hD1 : 1 ≤ D := Fp_pos hF hp3
  have hpos : 0 < p ^ a * D := Nat.mul_pos (pow_pos hpp.pos _) (by omega)
  have hTb := (Tq_bounds hle hpos).1
  have hT1 : 1 ≤ T := by rw [hT]; unfold Tq; exact Nat.one_le_two_pow
  have hae : a ≤ e := (mem_Icc.1 ha).2
  obtain ⟨c₁, rfl⟩ := hc
  set h : ZMod p := (c₁ : ZMod p) * ((cp n p : ℕ) : ZMod p)⁻¹ with hh
  obtain ⟨B, hB, hBsum, hBw⟩ := hcov ((T : ZMod p) * h)
  have hBD : ∀ b ∈ B, b ∈ Icc 1 D := fun b hb => by
    obtain ⟨h1, h2, h3⟩ := hB b hb
    simp only [mem_Icc, hD, Fp]; omega
  have hBsub : B ⊆ Icc 1 D := fun b hb => hBD b hb
  -- the index `q T b` lies in `[1, n]` and divides `L_n`
  have hqTb : ∀ b ∈ B, p ^ a * T * b ∈ Icc 1 n := fun b hb => by
    have hb := mem_Icc.1 (hBD b hb)
    refine mem_Icc.2 ⟨Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (Nat.mul_ne_zero
      (pow_pos hpp.pos _).ne' (by omega)) (by omega)), ?_⟩
    calc p ^ a * T * b ≤ p ^ a * T * D := Nat.mul_le_mul_left _ hb.2
      _ = T * (p ^ a * D) := by ring
      _ ≤ n := hTb
  -- the value of the step
  set w : ℝ := ∑ b ∈ B, (1 : ℝ) / b with hw
  have hwVA : w ∈ VA 1 (Icc 1 D) := by
    refine ⟨fun k => if k ∈ B then 1 else 0, fun k => by dsimp only; split_ifs <;> omega, ?_⟩
    rw [hw, ← Finset.sum_subset hBsub
      (f := fun k => ((if k ∈ B then 1 else 0 : ℕ) : ℝ) / k)]
    · exact Finset.sum_congr rfl fun k hk => by simp [hk]
    · intro k _ hk; simp [hk]
  have hqT : 0 < p ^ a * T := Nat.mul_pos (pow_pos hpp.pos _) (by omega)
  have hyVA : w / ((p ^ a * T : ℕ) : ℝ) ∈ VA r (pool n F p a) := by
    have := VA_image_mul hqT hwVA
    unfold pool; rw [if_neg hord]
    exact VA_one_subset hr _ this
  -- divisibility of each term
  have hcopTb : ∀ b ∈ B, Nat.Coprime (T * b) (Qp n p) := fun b hb => by
    have hb := hB b hb
    have hnd := not_dvd_Tb hpp hp2 (Tq_pow n F p a) hb.1 hb.2.1
    exact (Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hpp).2 hnd)).symm
  have hTbcp : ∀ b ∈ B, T * b ∣ cp n p := fun b hb => by
    have h1 : T * b ∣ Nat.lcmUpto n := by
      have := dvd_lcmUpto (hqTb b hb)
      exact (Dvd.intro_left (p ^ a) (by ring)).trans this
    rw [← cp_mul_Qp (n := n) hpp] at h1
    exact (hcopTb b hb).dvd_of_dvd_mul_right h1
  have hLdiv : ∀ b ∈ B, Nat.lcmUpto n / (p ^ a * T * b) = p ^ (e - a) * (cp n p / (T * b)) :=
    fun b hb => by
      have hb' := hB b hb
      refine Nat.div_eq_of_eq_mul_left (by have := mem_Icc.1 (hqTb b hb); omega) ?_
      obtain ⟨m, hm⟩ := hTbcp b hb
      have hTb0 : 0 < T * b := Nat.mul_pos (by omega) (by omega)
      have hcpm : cp n p / (T * b) = m := by rw [hm, Nat.mul_div_cancel_left _ hTb0]
      rw [hcpm]
      calc Nat.lcmUpto n = cp n p * Qp n p := (cp_mul_Qp hpp).symm
        _ = T * b * m * (p ^ (e - a) * p ^ a) := by
          rw [hm, Qp, ← he, ← pow_add, Nat.sub_add_cancel hae]
        _ = _ := by ring
  refine ⟨(p : ℤ) ^ (e - a) * c₁ - ∑ b ∈ B, ((Nat.lcmUpto n / (p ^ a * T * b) : ℕ) : ℤ),
    w / ((p ^ a * T : ℕ) : ℝ), hyVA, ?_, ?_, ?_⟩
  · -- `c / L = y + c' / L`
    have hL : (Nat.lcmUpto n : ℝ) ≠ 0 := by exact_mod_cast Nat.lcmUpto_ne_zero n
    have hy : w / ((p ^ a * T : ℕ) : ℝ) =
        (∑ b ∈ B, ((Nat.lcmUpto n / (p ^ a * T * b) : ℕ) : ℝ)) / (Nat.lcmUpto n : ℝ) := by
      rw [hw, Finset.sum_div, Finset.sum_div]
      refine Finset.sum_congr rfl fun b hb => ?_
      have hk := hqTb b hb
      have hk0 : ((p ^ a * T * b : ℕ) : ℝ) ≠ 0 := by
        have := (mem_Icc.1 hk).1; exact_mod_cast (show p ^ a * T * b ≠ 0 by omega)
      rw [Nat.cast_div (dvd_lcmUpto hk) hk0]
      have hb0 : (b : ℝ) ≠ 0 := by have := (hB b hb).1; exact_mod_cast (show b ≠ 0 by omega)
      push_cast at hk0 ⊢
      field_simp
    rw [hy, Int.cast_sub, Int.cast_sum]; simp only [Int.cast_natCast]; ring
  · unfold levelCost; rw [if_neg hord]
    exact div_le_div_of_nonneg_right hBw (Nat.cast_nonneg _)
  · -- divisibility by `p^{e−a+1}`
    have hsum : ∑ b ∈ B, ((Nat.lcmUpto n / (p ^ a * T * b) : ℕ) : ℤ) =
        (p : ℤ) ^ (e - a) * ∑ b ∈ B, ((cp n p / (T * b) : ℕ) : ℤ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b hb => ?_
      rw [hLdiv b hb, Nat.cast_mul, Nat.cast_pow]
    rw [hsum, ← mul_sub, pow_succ]
    refine mul_dvd_mul_left _ ?_
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_sum]
    simp only [Int.cast_natCast]
    have hcp0 := cp_ne_zero_zmod (n := n) hpp
    have hT0 : (T : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      intro hd
      exact not_dvd_Tb hpp hp2 (Tq_pow n F p a) (le_refl 1) (by omega) (by simpa using hd)
    have hterm : ∀ b ∈ B, (((cp n p / (T * b) : ℕ) : ℕ) : ZMod p) =
        ((cp n p : ℕ) : ZMod p) * (T : ZMod p)⁻¹ * ((b : ℕ) : ZMod p)⁻¹ := fun b hb => by
      have hb' := hB b hb
      have hTb0 : ((T * b : ℕ) : ZMod p) ≠ 0 := by
        rw [Ne, ZMod.natCast_eq_zero_iff]
        exact not_dvd_Tb hpp hp2 (Tq_pow n F p a) hb'.1 hb'.2.1
      rw [Nat.cast_div (hTbcp b hb) hTb0, Nat.cast_mul, div_eq_mul_inv, mul_inv]; ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, hBsum, hh]
    field_simp
    ring

/-- Step 3b, Case 2: the step at an exceptional level `q = Q_p`. Since `s_p(ρ) ∈ S_p`,
there are digits on `Q_p · [1, m_p]` with residue `s_p(ρ)`; the new numerator is
divisible by `p`, and the cost is at most `r H_{m_p} / Q_p`. -/
theorem exc_step {r n F p : ℕ} (hp : p ∈ smallOdd n) (hexc : n < Qp n p * Fp F p) (c : ℤ)
    (hS : sres n p c ∈ S r n p) :
    ∃ c' : ℤ, ∃ y ∈ VA r (pool n F p (Nat.log p n)),
      (c : ℝ) / (Nat.lcmUpto n : ℝ) = y + (c' : ℝ) / (Nat.lcmUpto n : ℝ) ∧
      y ≤ levelCost r n F p (Nat.log p n) ∧
      (p : ℤ) ^ (Nat.log p n - Nat.log p n + 1) ∣ c' := by
  have hpp := (mem_smallOdd.1 hp).1
  obtain ⟨α, hα, hres⟩ := hS
  have hQ := Qp_pos (n := n) hpp
  have hQm : Qp n p * mp n p ≤ n := Nat.mul_div_le n _
  set a' := blockDigits (Qp n p) (mp n p) α with ha'
  have hpool : pool n F p (Nat.log p n) = poolExc n p := by
    unfold pool; rw [if_pos ⟨rfl, hexc⟩]
  have hsub : pool n F p (Nat.log p n) ⊆ Icc 1 n :=
    pool_subset hp (mem_Icc.2 ⟨one_le_log_of_smallOdd hp, le_rfl⟩)
  refine ⟨c - numerN n a', digitSum n a', ?_, ?_, ?_, ?_⟩
  · refine ⟨a', blockDigits_le hα, ?_⟩
    rw [digitSum, ← Finset.sum_subset hsub]
    intro k _ hk
    rw [hpool] at hk
    rw [ha', blockDigits_support hQ α k hk]; simp
  · rw [digitSum_eq_numerN]; push_cast; ring
  · unfold levelCost; rw [if_pos ⟨rfl, hexc⟩, ha', digitSum_blockDigits hQ hQm]
    exact div_le_div_of_nonneg_right (digitSum_le r _ hα) (Nat.cast_nonneg _)
  · rw [Nat.sub_self, zero_add, pow_one, ← sres_eq_zero_iff (n := n) hpp, sres_sub,
      sres_numerN hpp]
    have : digitResidue p (mp n p) (fun j => a' (Qp n p * j)) = digitResidue p (mp n p) α := by
      unfold digitResidue
      exact Finset.sum_congr rfl fun j hj => by dsimp only; rw [ha', blockDigits_mul hQ α hj]
    rw [this, hres, sub_self]

/-- One level step (Step 3b): Case 1 or Case 2. -/
theorem level_step {r n F p a : ℕ} (hr : 1 ≤ r) (hF : 1 ≤ F) (hp : p ∈ smallOdd n)
    (ha : a ∈ Icc 1 (Nat.log p n)) (hcov : CoverAtB F p) (c : ℤ)
    (hc : (p : ℤ) ^ (Nat.log p n - a) ∣ c)
    (hS : a = Nat.log p n ∧ n < Qp n p * Fp F p → sres n p c ∈ S r n p) :
    ∃ c' : ℤ, ∃ y ∈ VA r (pool n F p a),
      (c : ℝ) / (Nat.lcmUpto n : ℝ) = y + (c' : ℝ) / (Nat.lcmUpto n : ℝ) ∧
      y ≤ levelCost r n F p a ∧ (p : ℤ) ^ (Nat.log p n - a + 1) ∣ c' := by
  by_cases h : a = Nat.log p n ∧ n < Qp n p * Fp F p
  · obtain ⟨rfl, hexc⟩ := h
    exact exc_step hp hexc c (hS ⟨rfl, hexc⟩)
  · exact ord_step hr hF hp ha h hcov c hc

/-- Step 3b for one prime `p`: the levels `p^a, …, p` in decreasing order remove `p` from
the denominator, at a cost at most `costLE`. -/
theorem prime_step {r n F p : ℕ} (hr : 1 ≤ r) (hF : 1 ≤ F) (hp : p ∈ smallOdd n)
    (hcov : CoverAtB F p) : ∀ a, a ≤ Nat.log p n → ∀ c : ℤ,
      (p : ℤ) ^ (Nat.log p n - a) ∣ c →
      (a = Nat.log p n ∧ n < Qp n p * Fp F p → sres n p c ∈ S r n p) →
      ∃ c' : ℤ, ∃ y ∈ VA r (poolsLE n F p a),
        (c : ℝ) / (Nat.lcmUpto n : ℝ) = y + (c' : ℝ) / (Nat.lcmUpto n : ℝ) ∧
        y ≤ costLE r n F p a ∧ (Qp n p : ℤ) ∣ c' := by
  intro a
  induction a with
  | zero =>
    intro _ c hc _
    refine ⟨c, 0, zero_mem_VA r _, by ring, by simp [costLE], ?_⟩
    rw [Qp]; push_cast; simpa using hc
  | succ a ih =>
    intro hle c hc hS
    obtain ⟨c₁, y₁, hy₁, he₁, hc₁, hd₁⟩ :=
      level_step hr hF hp (mem_Icc.2 ⟨by omega, hle⟩) hcov c hc hS
    have hd₁' : (p : ℤ) ^ (Nat.log p n - a) ∣ c₁ := by
      have : Nat.log p n - (a + 1) + 1 = Nat.log p n - a := by omega
      rwa [this] at hd₁
    obtain ⟨c', y', hy', he', hc', hd'⟩ := ih (by omega) c₁ hd₁' (fun h => by omega)
    refine ⟨c', y₁ + y', ?_, by rw [he₁, he']; ring, ?_, hd'⟩
    · refine VA_union_subset (pool_disjoint_poolsLE hp hle) ?_ hy₁ hy'
      intro k hk
      rcases Finset.mem_union.1 hk with hk | hk
      · exact mem_poolsLE.2 ⟨a + 1, by simp, hk⟩
      · obtain ⟨a', ha', hk⟩ := mem_poolsLE.1 hk
        exact mem_poolsLE.2 ⟨a', by simp at ha' ⊢; omega, hk⟩
    · rw [costLE, Finset.sum_Icc_succ_top (by omega), ← costLE]; linarith

/-- `L_n = 2^{log₂ n} · ∏_{p ≤ n odd} Q_p`. -/
theorem lcmUpto_eq_two_mul_odd (n : ℕ) :
    Nat.lcmUpto n = 2 ^ Nat.log 2 n *
      ∏ p ∈ (Nat.primesLE n).filter (· ≠ 2), p ^ Nat.log p n := by
  rw [Nat.lcmUpto_eq_prod_pow_log,
    ← Finset.prod_filter_mul_prod_filter_not (Nat.primesLE n) (· = 2)]
  congr 1
  rw [Finset.filter_eq']
  split_ifs with h
  · simp
  · have : n < 2 := by
      by_contra hh; push Not at hh
      exact h (by simp [Nat.primesLE, Nat.primesBelow, Nat.prime_two]; omega)
    simp [Nat.log_of_lt this]

/-- The binary finish (3d) from the numerator: if `Q_p ∣ c` for every odd prime `p ≤ n` and
`0 ≤ c / L_n ≤ 1`, then `c / L_n` is a digit sum on the powers of two. -/
theorem binary_finish {r n : ℕ} (hr : 1 ≤ r) (c : ℤ)
    (hc : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≤ n → (Qp n p : ℤ) ∣ c)
    (h0 : 0 ≤ (c : ℝ) / (Nat.lcmUpto n : ℝ)) (h1 : (c : ℝ) / (Nat.lcmUpto n : ℝ) ≤ 1) :
    (c : ℝ) / (Nat.lcmUpto n : ℝ) ∈ VA r (R2 n) := by
  set Lo := ∏ p ∈ (Nat.primesLE n).filter (· ≠ 2), p ^ Nat.log p n with hLo
  have hdvd : (Lo : ℤ) ∣ c := by
    rw [hLo, Nat.cast_prod]
    refine Finset.prod_dvd_of_coprime ?_ ?_
    · intro p hp q hq hpq
      simp only [Finset.coe_filter, Set.mem_ofPred_eq, Nat.primesLE, Nat.primesBelow,
        Finset.mem_filter] at hp hq
      simp only [Function.onFun]
      rw [Nat.cast_pow, Nat.cast_pow]
      exact IsCoprime.pow (Nat.isCoprime_iff_coprime.2
        ((Nat.coprime_primes hp.1.2 hq.1.2).2 hpq))
    · intro p hp
      simp only [Finset.mem_filter, Nat.primesLE, Nat.primesBelow, Finset.mem_range] at hp
      have := hc p hp.1.2 hp.2 (by omega)
      rw [Qp] at this; exact_mod_cast this
  obtain ⟨c', rfl⟩ := hdvd
  have hL := lcmUpto_eq_two_mul_odd n
  rw [← hLo] at hL
  have hLo0 : (Lo : ℝ) ≠ 0 := by
    have : Lo ≠ 0 := by
      intro h; have := Nat.lcmUpto_ne_zero n; rw [hL, h, mul_zero] at this; exact this rfl
    exact_mod_cast this
  have heq : ((Lo * c' : ℤ) : ℝ) / (Nat.lcmUpto n : ℝ) = (c' : ℝ) / 2 ^ Nat.log 2 n := by
    rw [hL]; push_cast; field_simp
  rw [heq] at h0 h1 ⊢
  have h2 : (0 : ℝ) < 2 ^ Nat.log 2 n := by positivity
  have hc0 : 0 ≤ c' := by
    have := (div_nonneg_iff.1 h0)
    rcases this with ⟨h, -⟩ | ⟨-, h⟩
    · exact_mod_cast h
    · linarith
  have hc1 : (c' : ℝ) ≤ 2 ^ Nat.log 2 n := by rwa [div_le_one h2] at h1
  lift c' to ℕ using hc0
  have hc1' : c' ≤ 2 ^ Nat.log 2 n := by exact_mod_cast hc1
  have := VA_one_subset hr _ (VA_binary (Nat.log 2 n) c' hc1')
  simpa [R2] using this

/-- Step 3b and (3d) together: if the numerator `c` of `ρ = c / L_n` is divisible by `Q_{p'}`
for every odd prime `p' > m` and every `p' > √n`, if `s_p(c) ∈ S_p` at the exceptional
primes `p ≤ m`, and if `costUpTo m ≤ ρ ≤ 1`, then `ρ` is a digit sum on the pools of the
primes `p ≤ m` and the powers of two. -/
theorem levels_claim {r n F : ℕ} (hr : 1 ≤ r) (hF : 1 ≤ F) (hF2 : F ^ 2 ≤ n)
    (hcov : ∀ p ∈ smallOdd n, CoverAtB F p) : ∀ m : ℕ, ∀ c : ℤ,
      (∀ p' : ℕ, p'.Prime → p' ≠ 2 → p' ≤ n → (m < p' ∨ n < p' ^ 2) → (Qp n p' : ℤ) ∣ c) →
      (∀ p ∈ smallOdd n, p ≤ m → n < Qp n p * Fp F p → sres n p c ∈ S r n p) →
      costUpTo r n F m ≤ (c : ℝ) / (Nat.lcmUpto n : ℝ) →
      (c : ℝ) / (Nat.lcmUpto n : ℝ) ≤ 1 →
      (c : ℝ) / (Nat.lcmUpto n : ℝ) ∈ VA r (poolsUpTo n F m ∪ R2 n) := by
  intro m
  induction m with
  | zero =>
    intro c hQ _ hcost h1
    have hc0 : costUpTo r n F 0 = 0 := by
      unfold costUpTo
      rw [Finset.sum_eq_zero]
      intro p hp
      have := three_le_of_mem_smallOdd (mem_filter.1 hp).1
      have := (mem_filter.1 hp).2
      omega
    rw [hc0] at hcost
    refine VA_mono Finset.subset_union_right (binary_finish hr c ?_ hcost h1)
    intro p hp hp2 hpn
    exact hQ p hp hp2 hpn (Or.inl hp.pos)
  | succ m ih =>
    intro c hQ hS hcost h1
    by_cases hpm : m + 1 ∈ smallOdd n
    · set p := m + 1 with hpdef
      have hpp := (mem_smallOdd.1 hpm).1
      obtain ⟨c', y, hy, he, hyc, hd⟩ := prime_step hr hF hpm (hcov p hpm) (Nat.log p n) le_rfl c
        (by simp) (fun h => hS p hpm le_rfl h.2)
      have hsubp : poolsLE n F p (Nat.log p n) ⊆ Icc 1 n := poolsLE_subset hpm le_rfl
      obtain ⟨α, hα, hαs, hyα⟩ := VA_num hsubp hy
      have hceq : c = numerN n α + c' := numer_unique (by rw [he, hyα]; push_cast; ring)
      have hy0 : 0 ≤ y := VA_nonneg hy
      have hfilter : (smallOdd n).filter (· ≤ m + 1) = insert p ((smallOdd n).filter (· ≤ m)) := by
        ext q; simp only [mem_filter, mem_insert]
        constructor
        · rintro ⟨hq, hqm⟩
          rcases Nat.lt_or_ge m q with h | h
          · left; omega
          · right; exact ⟨hq, h⟩
        · rintro (rfl | ⟨hq, hqm⟩)
          · exact ⟨hpm, le_rfl⟩
          · exact ⟨hq, by omega⟩
      have hpnot : p ∉ (smallOdd n).filter (· ≤ m) := by simp [hpdef]
      have hcostsplit : costUpTo r n F (m + 1) = costLE r n F p (Nat.log p n) + costUpTo r n F m := by
        unfold costUpTo; rw [hfilter, Finset.sum_insert hpnot]
      have hrec := ih c' ?_ ?_ ?_ ?_
      · have hdisj : Disjoint (poolsLE n F p (Nat.log p n)) (poolsUpTo n F m ∪ R2 n) := by
          rw [Finset.disjoint_union_right]
          refine ⟨poolsOf_disjoint_poolsUpTo hpm (by omega), ?_⟩
          rw [Finset.disjoint_left]
          intro k hk hk'
          obtain ⟨a, ha, hk⟩ := mem_poolsLE.1 hk
          exact pool_not_R2 hpm ha hk hk'
        have hsub : poolsLE n F p (Nat.log p n) ∪ (poolsUpTo n F m ∪ R2 n) ⊆
            poolsUpTo n F (m + 1) ∪ R2 n := by
          intro k hk
          simp only [mem_union] at hk ⊢
          rcases hk with hk | hk | hk
          · obtain ⟨a, ha, hk⟩ := mem_poolsLE.1 hk
            exact Or.inl (mem_poolsUpTo.2 ⟨p, hpm, le_rfl, a, ha, hk⟩)
          · obtain ⟨q, hq, hqm, a, ha, hk⟩ := mem_poolsUpTo.1 hk
            exact Or.inl (mem_poolsUpTo.2 ⟨q, hq, by omega, a, ha, hk⟩)
          · exact Or.inr hk
        rw [he]; exact VA_union_subset hdisj hsub hy hrec
      · intro p' hp' hp'2 hp'n hp'm
        by_cases hpp' : p' = p
        · rw [hpp']; exact hd
        · have hlt : p < p' := by
            rcases hp'm with h | h
            · omega
            · have := (mem_smallOdd.1 hpm).2.2
              by_contra hh; push Not at hh
              have : p' ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left hh 2
              omega
          have h1 := hQ p' hp' hp'2 hp'n (by
            rcases hp'm with h | h
            · left; omega
            · right; exact h)
          have h2 : (Qp n p' : ℤ) ∣ numerN n α := Qp_dvd_numerN hp' hαs (by
            intro k hk hdk
            obtain ⟨a, ha, hk⟩ := mem_poolsLE.1 hk
            have := pool_prime_le hpm ha hk hp' hdk
            omega)
          have : c' = c - numerN n α := by rw [hceq]; ring
          rw [this]; exact dvd_sub h1 h2
      · intro q hq hqm hexc
        have hq' := mem_smallOdd.1 hq
        have h0 : sres n q (numerN n α) = 0 := sres_numerN_eq_zero hq'.1 hαs (by
          intro k hk
          obtain ⟨a, ha, hk⟩ := mem_poolsLE.1 hk
          exact pool_not_Qdvd hpm ha hk hq'.1 hq'.2.1 (by omega) (F_lt_Qp hF2 hexc))
        have : c' = c - numerN n α := by rw [hceq]; ring
        rw [this, sres_sub, h0, sub_zero]
        exact hS q hq (by omega) hexc
      · rw [hcostsplit] at hcost; rw [he] at hcost; linarith
      · rw [he] at h1; linarith
    · have hfilter : (smallOdd n).filter (· ≤ m + 1) = (smallOdd n).filter (· ≤ m) := by
        ext q; simp only [mem_filter]
        constructor
        · rintro ⟨hq, hqm⟩
          refine ⟨hq, ?_⟩
          by_contra hh
          have : q = m + 1 := by omega
          exact hpm (this ▸ hq)
        · rintro ⟨hq, hqm⟩; exact ⟨hq, by omega⟩
      have hpu : poolsUpTo n F (m + 1) = poolsUpTo n F m := by
        unfold poolsUpTo; rw [hfilter]
      have hcu : costUpTo r n F (m + 1) = costUpTo r n F m := by
        unfold costUpTo; rw [hfilter]
      rw [hpu]
      refine ih c ?_ (fun q hq hqm hexc => hS q hq (by omega) hexc) (by rwa [hcu] at hcost) h1
      intro p' hp' hp'2 hp'n hp'm
      refine hQ p' hp' hp'2 hp'n ?_
      rcases hp'm with h | h
      · by_cases he : p' = m + 1
        · right
          by_contra hh; push Not at hh
          exact hpm (he ▸ mem_smallOdd.2 ⟨hp', hp'2, hh⟩)
        · left; omega
      · right; exact h

end HarmonicDigitSumsGaussianEdgeAndThreshold
