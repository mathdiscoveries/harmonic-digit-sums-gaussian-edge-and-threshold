/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import HarmonicDigitSumsGaussianEdgeAndThreshold.CompletionA

/-!
# Completion, part B: levels, pools and the reservoir (Step 2)

Step 2 of the written proof, for a cut-off `n` and a cover height `F` (a natural number;
Corollary 2.7 supplies covers by integers `b ≤ F`, `b < p`).

* `smallOdd n`: the odd primes `p ≤ √n`; their levels are `q = p^a`, `1 ≤ a ≤ log_p n`.
* `Fp F p = min(F, p − 1)`, the height of the cover used at `p`.
* A level `p^a` is exceptional when `a = log_p n` (so `q = Q_p`) and `Q_p · F_p > n`
  (Step 2a); otherwise it is ordinary and `p^a · F_p ≤ n` (`ord_le`).
* `Tq n F p a`, which at an ordinary level with `F_p ≥ 1` is the largest power of two `T` with
  `T · p^a · F_p ≤ n`, and the pools `pool n F p a` (Step 2b): `{p^a T b : 1 ≤ b ≤ F_p}` at
  an ordinary level, all multiples `Q_p j`, `1 ≤ j ≤ m_p`, at an exceptional one.
* `poolsLE`, `poolsOf`, `poolsUpTo`: unions of pools; `R2 n`, the powers of two in
  `[1, n]` for `n ≥ 1` (and `R2 0 = {1}`); `Nall n`, the union of the blocks `N_p` for `√n < p ≤ n`; and the reservoir
  `Gset n F` (Step 2d), the rest of `[1, n]`.

The properties (2c) of the pools are `pool_shape` and its consequences, and Fact (E) is
`mem_pool_of_dvd`.
-/

@[expose] public section

namespace HarmonicDigitSumsGaussianEdgeAndThreshold

open Finset

/-- The odd primes `p` with `p² ≤ n` (the primes of the levels, Step 2a). -/
def smallOdd (n : ℕ) : Finset ℕ := (Icc 1 n).filter (fun p => p.Prime ∧ p ≠ 2 ∧ p ^ 2 ≤ n)

theorem mem_smallOdd {n p : ℕ} : p ∈ smallOdd n ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ≤ n := by
  simp only [smallOdd, mem_filter, mem_Icc]
  constructor
  · rintro ⟨-, h⟩; exact h
  · rintro ⟨hp, h2, hn⟩
    refine ⟨⟨hp.one_lt.le, ?_⟩, hp, h2, hn⟩
    nlinarith [hp.one_lt]

theorem three_le_of_mem_smallOdd {n p : ℕ} (hp : p ∈ smallOdd n) : 3 ≤ p := by
  obtain ⟨hp, h2, -⟩ := mem_smallOdd.1 hp
  have := hp.two_le; omega

/-- The height `F_p = min(F, p − 1)` of the cover at `p` (Corollary 2.7). -/
def Fp (F p : ℕ) : ℕ := min F (p - 1)

/-- At an ordinary level with `F_p ≥ 1`, the largest power of two `T` with
`T · p^a · F_p ≤ n` (Step 2b). -/
def Tq (n F p a : ℕ) : ℕ := 2 ^ Nat.log 2 (n / (p ^ a * Fp F p))

/-- The pool of an ordinary level `p^a`: `{p^a T b : 1 ≤ b ≤ F_p}`. -/
def poolOrd (n F p a : ℕ) : Finset ℕ := (Icc 1 (Fp F p)).image (fun b => p ^ a * Tq n F p a * b)

/-- The pool of an exceptional level `Q_p`: all multiples `Q_p j`, `1 ≤ j ≤ m_p`. -/
def poolExc (n p : ℕ) : Finset ℕ := (Icc 1 (mp n p)).image (fun j => Qp n p * j)

/-- The pool of the level `p^a` (Step 2b). The level is exceptional when `a = log_p n` and
`Q_p · F_p > n`. -/
def pool (n F p a : ℕ) : Finset ℕ :=
  if a = Nat.log p n ∧ n < Qp n p * Fp F p then poolExc n p else poolOrd n F p a

/-- The pools of the levels `p, …, p^a`. -/
def poolsLE (n F p a : ℕ) : Finset ℕ := (Icc 1 a).biUnion (pool n F p)

/-- The pools of all levels of `p`. -/
def poolsOf (n F p : ℕ) : Finset ℕ := poolsLE n F p (Nat.log p n)

/-- The pools of all levels of the odd primes `p ≤ m`, `p² ≤ n`. -/
def poolsUpTo (n F m : ℕ) : Finset ℕ := ((smallOdd n).filter (· ≤ m)).biUnion (poolsOf n F)

/-- The powers of two `2^0, …, 2^{log₂ n}` (the set `R_2` of Step 2d): for `n ≥ 1` the powers
of two in `[1, n]`, and `{1}` for `n = 0`. -/
def R2 (n : ℕ) : Finset ℕ := (range (Nat.log 2 n + 1)).image (fun i => 2 ^ i)

/-- The union of the blocks `N_p`, `√n < p ≤ n`. -/
def Nall (n : ℕ) : Finset ℕ := (largePrimes n).biUnion (blockN n)

/-- The reservoir `G` of Step 2d: the indices of `[1, n]` in no block `N_p`, no pool and
not a power of two. -/
def Gset (n F : ℕ) : Finset ℕ := Icc 1 n \ (Nall n ∪ poolsUpTo n F n ∪ R2 n)

/-! ## Ordinary levels and the powers of two `T_q` -/

/-- At an ordinary level, `p^a · F_p ≤ n` (Step 2a: a level below `Q_p` is ordinary). -/
theorem ord_le {n F p a : ℕ} (hp : p ∈ smallOdd n) (ha : a ∈ Icc 1 (Nat.log p n))
    (hord : ¬ (a = Nat.log p n ∧ n < Qp n p * Fp F p)) : p ^ a * Fp F p ≤ n := by
  have hp3 := three_le_of_mem_smallOdd hp
  have hpp := (mem_smallOdd.1 hp).1
  simp only [mem_Icc] at ha
  by_cases hae : a = Nat.log p n
  · have := hord; push Not at this
    have h := this hae
    rw [Qp, ← hae] at h; exact h
  · have hlt : a + 1 ≤ Nat.log p n := by omega
    have hn : n ≠ 0 := by have := (mem_smallOdd.1 hp).2.2; nlinarith
    have h1 : p ^ (a + 1) ≤ n :=
      le_trans (Nat.pow_le_pow_right hpp.pos hlt) (Nat.pow_log_le_self p hn)
    have h2 : Fp F p ≤ p - 1 := min_le_right _ _
    calc p ^ a * Fp F p ≤ p ^ a * (p - 1) := Nat.mul_le_mul_left _ h2
      _ ≤ p ^ a * p := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      _ = p ^ (a + 1) := by rw [pow_succ]
      _ ≤ n := h1

theorem Fp_pos {F p : ℕ} (hF : 1 ≤ F) (hp : 3 ≤ p) : 1 ≤ Fp F p := by
  unfold Fp; omega

/-- `T_q · p^a · F_p ≤ n < 2 T_q · p^a · F_p` at an ordinary level (Step 2b). -/
theorem Tq_bounds {n F p a : ℕ} (hle : p ^ a * Fp F p ≤ n) (hpos : 0 < p ^ a * Fp F p) :
    Tq n F p a * (p ^ a * Fp F p) ≤ n ∧ n < 2 * Tq n F p a * (p ^ a * Fp F p) := by
  set D := p ^ a * Fp F p with hD
  have hM : 1 ≤ n / D := (Nat.one_le_div_iff hpos).2 hle
  have h1 : Tq n F p a ≤ n / D := by
    unfold Tq; rw [← hD]; exact Nat.pow_log_le_self 2 (by omega)
  have h2 : n / D < 2 * Tq n F p a := by
    have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (n / D)
    rw [pow_succ] at this; unfold Tq; rw [← hD]; linarith
  constructor
  · calc Tq n F p a * D ≤ n / D * D := Nat.mul_le_mul_right _ h1
      _ ≤ n := Nat.div_mul_le_self n D
  · have h3 : n < (n / D + 1) * D := by
      have := Nat.div_add_mod n D
      have := Nat.mod_lt n hpos
      nlinarith
    calc n < (n / D + 1) * D := h3
      _ ≤ 2 * Tq n F p a * D := Nat.mul_le_mul_right _ (by omega)

theorem Tq_pow (n F p a : ℕ) : ∃ i, Tq n F p a = 2 ^ i := ⟨_, rfl⟩

/-! ## The shape of the pool elements (2c) -/

/-- (2c): every element of the pool of a level `p^a` is `p^a · T · b` with `T` a power of
two and `1 ≤ b ≤ F`, `b < p`, and lies in `[1, n]`. -/
theorem pool_shape {n F p a k : ℕ} (hp : p ∈ smallOdd n) (ha : a ∈ Icc 1 (Nat.log p n))
    (hk : k ∈ pool n F p a) :
    ∃ T b : ℕ, k = p ^ a * T * b ∧ (∃ i, T = 2 ^ i) ∧ 1 ≤ b ∧ b < p ∧ b ≤ F ∧ 1 ≤ k ∧
      k ≤ n := by
  have hpp := (mem_smallOdd.1 hp).1
  unfold pool at hk
  split_ifs at hk with h
  · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hk
    simp only [mem_Icc] at hj
    have hQ : Qp n p = p ^ a := by rw [Qp, h.1]
    refine ⟨1, j, by rw [hQ, mul_one], ⟨0, rfl⟩, hj.1, lt_of_le_of_lt hj.2 (mp_lt hpp), ?_,
      Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (Qp_pos hpp).ne' (by omega)), ?_⟩
    · have : mp n p < Fp F p := by
        rw [mp, Nat.div_lt_iff_lt_mul (Qp_pos hpp), mul_comm]; exact h.2
      have : Fp F p ≤ F := min_le_left _ _
      omega
    · calc Qp n p * j ≤ Qp n p * mp n p := Nat.mul_le_mul_left _ hj.2
        _ ≤ n := Nat.mul_div_le n _
  · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hk
    simp only [mem_Icc] at hb
    have hle := ord_le hp ha h
    have hFp1 : Fp F p ≤ p - 1 := min_le_right _ _
    have hFpF : Fp F p ≤ F := min_le_left _ _
    have hp3 := three_le_of_mem_smallOdd hp
    have hpos : 0 < p ^ a * Fp F p := Nat.mul_pos (pow_pos hpp.pos _) (by omega)
    have hT := (Tq_bounds hle hpos).1
    refine ⟨Tq n F p a, b, rfl, Tq_pow n F p a, hb.1, by omega, by omega, ?_, ?_⟩
    · exact Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (Nat.mul_ne_zero
        (pow_pos hpp.pos _).ne' (by unfold Tq; positivity)) (by omega))
    · calc p ^ a * Tq n F p a * b ≤ p ^ a * Tq n F p a * Fp F p := Nat.mul_le_mul_left _ hb.2
        _ = Tq n F p a * (p ^ a * Fp F p) := by ring
        _ ≤ n := hT

/-- For `p` an odd prime and `T` a power of two, `1 ≤ b < p`: `p ∤ T b`. -/
theorem not_dvd_Tb {p T b : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hT : ∃ i, T = 2 ^ i)
    (hb1 : 1 ≤ b) (hbp : b < p) : ¬ p ∣ T * b := by
  obtain ⟨i, rfl⟩ := hT
  intro h
  rcases (Nat.Prime.dvd_mul hp).1 h with h | h
  · exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 (hp.dvd_of_dvd_pow h))
  · exact absurd (Nat.le_of_dvd (by omega) h) (by omega)

/-- (2c)(ii): the exact power of `p` in an element of the pool of `p^a` is `p^a`. -/
theorem pool_dvd {n F p a k : ℕ} (hp : p ∈ smallOdd n) (ha : a ∈ Icc 1 (Nat.log p n))
    (hk : k ∈ pool n F p a) : p ^ a ∣ k ∧ ¬ p ^ (a + 1) ∣ k := by
  obtain ⟨T, b, rfl, hT, hb1, hbp, -, -, -⟩ := pool_shape hp ha hk
  obtain ⟨hpp, hp2, -⟩ := mem_smallOdd.1 hp
  refine ⟨by rw [mul_assoc]; exact dvd_mul_right _ _, ?_⟩
  rw [pow_succ, mul_assoc]
  intro h
  exact not_dvd_Tb hpp hp2 hT hb1 hbp
    (Nat.dvd_of_mul_dvd_mul_left (pow_pos hpp.pos _) h)

/-- (2c)(ii, iv): every prime factor of an element of the pool of `p^a` is at most `p`. -/
theorem pool_prime_le {n F p a k : ℕ} (hp : p ∈ smallOdd n) (ha : a ∈ Icc 1 (Nat.log p n))
    (hk : k ∈ pool n F p a) {p' : ℕ} (hp' : p'.Prime) (hdvd : p' ∣ k) : p' ≤ p := by
  obtain ⟨T, b, rfl, ⟨i, rfl⟩, hb1, hbp, -, -, -⟩ := pool_shape hp ha hk
  have hpp := (mem_smallOdd.1 hp).1
  have hp3 := three_le_of_mem_smallOdd hp
  rcases (Nat.Prime.dvd_mul hp').1 hdvd with h | h
  · rcases (Nat.Prime.dvd_mul hp').1 h with h | h
    · exact le_of_eq ((Nat.prime_dvd_prime_iff_eq hp' hpp).1 (hp'.dvd_of_dvd_pow h))
    · have := (Nat.prime_dvd_prime_iff_eq hp' Nat.prime_two).1 (hp'.dvd_of_dvd_pow h)
      omega
  · have := Nat.le_of_dvd (by omega) h; omega

/-- (2c): for an odd prime `p'' ≠ p` with `Q_{p''} > F`, no element of the pool of `p^a` is
a multiple of `Q_{p''}`. Used for Fact (E): a pool of `p` contains no multiple of the
exceptional `Q_{p''}`. -/
theorem pool_not_Qdvd {n F p a k : ℕ} (hp : p ∈ smallOdd n) (ha : a ∈ Icc 1 (Nat.log p n))
    (hk : k ∈ pool n F p a) {p'' : ℕ} (hp'' : p''.Prime) (h2 : p'' ≠ 2) (hne : p'' ≠ p)
    (hQ : F < Qp n p'') : ¬ Qp n p'' ∣ k := by
  obtain ⟨T, b, rfl, ⟨i, rfl⟩, hb1, -, hbF, -, -⟩ := pool_shape hp ha hk
  have hpp := (mem_smallOdd.1 hp).1
  intro h
  have hcop : Nat.Coprime (Qp n p'') (p ^ a * 2 ^ i) := by
    unfold Qp
    refine Nat.Coprime.pow_left _ (Nat.Coprime.mul_right ?_ ?_)
    · exact Nat.Coprime.pow_right _ ((Nat.coprime_primes hp'' hpp).2 hne)
    · exact Nat.Coprime.pow_right _ ((Nat.coprime_primes hp'' Nat.prime_two).2 h2)
  have := Nat.le_of_dvd (by omega) (hcop.dvd_of_dvd_mul_left h)
  omega

/-- (2c)(iii): a pool element is not a power of two. -/
theorem pool_not_R2 {n F p a k : ℕ} (hp : p ∈ smallOdd n) (ha : a ∈ Icc 1 (Nat.log p n))
    (hk : k ∈ pool n F p a) : k ∉ R2 n := by
  intro h
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 h
  obtain ⟨hpp, hp2, -⟩ := mem_smallOdd.1 hp
  have h1 := (pool_dvd hp ha hk).1
  simp only [mem_Icc] at ha
  have : p ∣ 2 ^ i := (dvd_pow_self p (by omega)).trans h1
  exact hp2 ((Nat.prime_dvd_prime_iff_eq hpp Nat.prime_two).1 (hpp.dvd_of_dvd_pow this))

theorem pool_subset {n F p a : ℕ} (hp : p ∈ smallOdd n) (ha : a ∈ Icc 1 (Nat.log p n)) :
    pool n F p a ⊆ Icc 1 n := by
  intro k hk
  obtain ⟨-, -, -, -, -, -, -, h1, h2⟩ := pool_shape hp ha hk
  exact mem_Icc.2 ⟨h1, h2⟩

/-! ## Membership in the unions of pools -/

theorem mem_poolsLE {n F p a k : ℕ} :
    k ∈ poolsLE n F p a ↔ ∃ a' ∈ Icc 1 a, k ∈ pool n F p a' := by
  simp [poolsLE]

theorem mem_poolsUpTo {n F m k : ℕ} :
    k ∈ poolsUpTo n F m ↔ ∃ p ∈ smallOdd n, p ≤ m ∧ ∃ a ∈ Icc 1 (Nat.log p n),
      k ∈ pool n F p a := by
  simp only [poolsUpTo, poolsOf, mem_biUnion, mem_filter, mem_poolsLE]
  constructor
  · rintro ⟨p, ⟨hp, hpm⟩, a, ha, hk⟩; exact ⟨p, hp, hpm, a, ha, hk⟩
  · rintro ⟨p, hp, hpm, a, ha, hk⟩; exact ⟨p, ⟨hp, hpm⟩, a, ha, hk⟩

theorem poolsLE_subset {n F p a : ℕ} (hp : p ∈ smallOdd n) (ha : a ≤ Nat.log p n) :
    poolsLE n F p a ⊆ Icc 1 n := by
  intro k hk
  obtain ⟨a', ha', hk⟩ := mem_poolsLE.1 hk
  exact pool_subset hp (by simp at ha' ⊢; omega) hk

theorem poolsUpTo_subset (n F m : ℕ) : poolsUpTo n F m ⊆ Icc 1 n := by
  intro k hk
  obtain ⟨p, hp, -, a, ha, hk⟩ := mem_poolsUpTo.1 hk
  exact pool_subset hp ha hk

/-- The pool of `p^{a+1}` is disjoint from the pools of `p, …, p^a` (exact powers of `p`
differ, (2c)). -/
theorem pool_disjoint_poolsLE {n F p a : ℕ} (hp : p ∈ smallOdd n) (ha : a + 1 ≤ Nat.log p n) :
    Disjoint (pool n F p (a + 1)) (poolsLE n F p a) := by
  rw [Finset.disjoint_left]
  intro k hk hk'
  obtain ⟨a', ha', hk'⟩ := mem_poolsLE.1 hk'
  have h1 := (pool_dvd hp (by simp; omega) hk).1
  have h2 := (pool_dvd hp (by simp at ha' ⊢; omega) hk').2
  simp only [mem_Icc] at ha'
  exact h2 ((Nat.pow_dvd_pow p (by omega)).trans h1)

/-- The pools of `p` are disjoint from those of the smaller primes (an element of the
latter has all its prime factors `< p`). -/
theorem poolsOf_disjoint_poolsUpTo {n F p m : ℕ} (hp : p ∈ smallOdd n) (hm : m < p) :
    Disjoint (poolsOf n F p) (poolsUpTo n F m) := by
  rw [Finset.disjoint_left]
  intro k hk hk'
  obtain ⟨a, ha, hk⟩ := mem_poolsLE.1 hk
  obtain ⟨p', hp', hp'm, a', ha', hk'⟩ := mem_poolsUpTo.1 hk'
  have h1 := (pool_dvd hp ha hk).1
  simp only [mem_Icc] at ha
  have hpk : p ∣ k := (dvd_pow_self p (by omega)).trans h1
  have := pool_prime_le hp' ha' hk' (mem_smallOdd.1 hp).1 hpk
  omega

/-! ## The blocks `N_p`, the powers of two and the reservoir -/

theorem mem_Nall {n k : ℕ} : k ∈ Nall n ↔ ∃ p ∈ largePrimes n, ∃ j ∈ Icc 1 (n / p), k = p * j := by
  simp only [Nall, blockN, mem_biUnion, mem_image]
  constructor
  · rintro ⟨p, hp, j, hj, rfl⟩; exact ⟨p, hp, j, hj, rfl⟩
  · rintro ⟨p, hp, j, hj, rfl⟩; exact ⟨p, hp, j, hj, rfl⟩

theorem Nall_subset (n : ℕ) : Nall n ⊆ Icc 1 n := by
  intro k hk
  obtain ⟨p, hp, hk⟩ := Finset.mem_biUnion.1 hk
  exact blockN_subset (mem_largePrimes.1 hp).1.pos hk

/-- Step 2d: every multiple in `[1, n]` of a prime `√n < p ≤ n` lies in `N_p`. -/
theorem mem_Nall_of_dvd {n p k : ℕ} (hp : p ∈ largePrimes n) (hk : k ∈ Icc 1 n) (hpk : p ∣ k) :
    k ∈ Nall n := by
  obtain ⟨j, rfl⟩ := hpk
  have hp0 := (mem_largePrimes.1 hp).1.pos
  simp only [mem_Icc] at hk
  refine mem_Nall.2 ⟨p, hp, j, mem_Icc.2 ⟨?_, ?_⟩, rfl⟩
  · rcases Nat.eq_zero_or_pos j with h | h
    · simp [h] at hk
    · exact h
  · exact (Nat.le_div_iff_mul_le hp0).2 (by linarith [mul_comm p j])

/-- A large prime `p > √n` does not divide a pool element, whose prime factors are `≤ √n`
((2c)(iv)). -/
theorem pool_not_large {n F p a k p' : ℕ} (hp : p ∈ smallOdd n) (ha : a ∈ Icc 1 (Nat.log p n))
    (hk : k ∈ pool n F p a) (hp' : p' ∈ largePrimes n) : ¬ p' ∣ k := by
  intro h
  have h1 := pool_prime_le hp ha hk (mem_largePrimes.1 hp').1 h
  have h2 := (mem_largePrimes.1 hp').2.2
  have h3 := (mem_smallOdd.1 hp).2.2
  nlinarith

theorem two_lt_of_large {n p : ℕ} (hn : 4 ≤ n) (hp : p ∈ largePrimes n) : 2 < p := by
  have := mem_largePrimes.1 hp
  by_contra h
  have : p ^ 2 ≤ 4 := by nlinarith
  omega

/-- Step 2d: no block `N_p` meets a pool. With `Nall_disjoint_R2` (for `n ≥ 4`) and
`pools_disjoint_R2`, the blocks, the pools and `R_2` are pairwise disjoint for `n ≥ 4`. -/
theorem Nall_disjoint_pools {n F : ℕ} : Disjoint (Nall n) (poolsUpTo n F n) := by
  rw [Finset.disjoint_left]
  intro k hk hk'
  obtain ⟨p, hp, j, -, rfl⟩ := mem_Nall.1 hk
  obtain ⟨q, hq, -, a, ha, hk'⟩ := mem_poolsUpTo.1 hk'
  exact pool_not_large hq ha hk' hp (dvd_mul_right _ _)

theorem Nall_disjoint_R2 {n : ℕ} (hn : 4 ≤ n) : Disjoint (Nall n) (R2 n) := by
  rw [Finset.disjoint_left]
  intro k hk hk'
  obtain ⟨p, hp, j, -, rfl⟩ := mem_Nall.1 hk
  obtain ⟨i, -, hi⟩ := Finset.mem_image.1 hk'
  have hpp := (mem_largePrimes.1 hp).1
  have h2 := two_lt_of_large hn hp
  have : p ∣ 2 ^ i := ⟨j, hi⟩
  have := (Nat.prime_dvd_prime_iff_eq hpp Nat.prime_two).1 (hpp.dvd_of_dvd_pow this)
  omega

theorem pools_disjoint_R2 {n F : ℕ} : Disjoint (poolsUpTo n F n) (R2 n) := by
  rw [Finset.disjoint_left]
  intro k hk hk'
  obtain ⟨p, hp, -, a, ha, hk⟩ := mem_poolsUpTo.1 hk
  exact pool_not_R2 hp ha hk hk'

theorem R2_subset (n : ℕ) (hn : 1 ≤ n) : R2 n ⊆ Icc 1 n := by
  intro k hk
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hk
  simp only [mem_range] at hi
  refine mem_Icc.2 ⟨Nat.one_le_two_pow, ?_⟩
  exact le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) (Nat.pow_log_le_self 2 (by omega))

theorem Gset_subset (n F : ℕ) : Gset n F ⊆ Icc 1 n := Finset.sdiff_subset

/-- Every element of the reservoir is at least `3`: each of `1, 2` that lies in `[1, n]` is in
`R_2`. -/
theorem three_le_of_mem_Gset {n F k : ℕ} (hk : k ∈ Gset n F) : 3 ≤ k := by
  simp only [Gset, mem_sdiff, mem_Icc, mem_union, not_or] at hk
  obtain ⟨⟨h1, hkn⟩, -, hR⟩ := hk
  by_contra h
  have hk2 : k = 1 ∨ k = 2 := by omega
  apply hR
  have hlog : 1 ≤ Nat.log 2 n ∨ k = 1 := by
    rcases hk2 with h | h
    · exact Or.inr h
    · exact Or.inl (Nat.le_log_of_pow_le (by norm_num) (by omega))
  rcases hk2 with rfl | rfl
  · exact Finset.mem_image.2 ⟨0, by simp, rfl⟩
  · exact Finset.mem_image.2 ⟨1, by simp; omega, rfl⟩

/-- No element of the reservoir is divisible by a prime `√n < p ≤ n`. -/
theorem Gset_not_large {n F k p : ℕ} (hk : k ∈ Gset n F) (hp : p ∈ largePrimes n) :
    ¬ p ∣ k := by
  intro h
  simp only [Gset, mem_sdiff, mem_union, not_or] at hk
  exact hk.2.1.1 (mem_Nall_of_dvd hp hk.1 h)

/-- Fact (E): at an exceptional prime `p`, every multiple of `Q_p` in `[1, n]` lies in the
pool of the level `Q_p`. -/
theorem mem_pool_of_dvd {n F p k : ℕ} (hp : p ∈ smallOdd n) (hexc : n < Qp n p * Fp F p)
    (hk : k ∈ Icc 1 n) (hQ : Qp n p ∣ k) : k ∈ pool n F p (Nat.log p n) := by
  have hpp := (mem_smallOdd.1 hp).1
  unfold pool
  rw [if_pos ⟨rfl, hexc⟩]
  obtain ⟨j, rfl⟩ := hQ
  simp only [mem_Icc] at hk
  refine Finset.mem_image.2 ⟨j, mem_Icc.2 ⟨?_, ?_⟩, rfl⟩
  · rcases Nat.eq_zero_or_pos j with h | h
    · simp [h] at hk
    · exact h
  · exact (Nat.le_div_iff_mul_le (Qp_pos hpp)).2 (by linarith [mul_comm (Qp n p) j])

theorem one_le_log_of_smallOdd {n p : ℕ} (hp : p ∈ smallOdd n) : 1 ≤ Nat.log p n := by
  obtain ⟨hpp, -, h⟩ := mem_smallOdd.1 hp
  exact Nat.le_log_of_pow_le hpp.one_lt (le_trans (by nlinarith [hpp.one_lt]) h)

/-- Fact (E) for the reservoir: no element of `G` is a multiple of `Q_p` at an exceptional
prime `p`. -/
theorem Gset_not_Qdvd {n F k p : ℕ} (hk : k ∈ Gset n F) (hp : p ∈ smallOdd n)
    (hexc : n < Qp n p * Fp F p) : ¬ Qp n p ∣ k := by
  intro h
  simp only [Gset, mem_sdiff, mem_union, not_or] at hk
  apply hk.2.1.2
  refine mem_poolsUpTo.2 ⟨p, hp, ?_, Nat.log p n, ?_, mem_pool_of_dvd hp hexc hk.1 h⟩
  · have := (mem_smallOdd.1 hp).2.2; nlinarith [(mem_smallOdd.1 hp).1.one_lt]
  · simp only [mem_Icc]; exact ⟨one_le_log_of_smallOdd hp, le_rfl⟩

/-- At an exceptional prime `p`, `Q_p > F` when `F² ≤ n` (from `Q_p F_p > n`). -/
theorem F_lt_Qp {n F p : ℕ} (hF2 : F ^ 2 ≤ n) (hexc : n < Qp n p * Fp F p) : F < Qp n p := by
  have : Fp F p ≤ F := min_le_left _ _
  by_contra h
  push Not at h
  have : Qp n p * Fp F p ≤ F * F := Nat.mul_le_mul h this
  nlinarith

/-- No element of a block `N_{p'}` (`√n < p' ≤ n`) is a multiple of `Q_p` at an exceptional
prime `p`, when `F² ≤ n` (used for Fact (E)). -/
theorem Nall_not_Qdvd {n F k p : ℕ} (hF2 : F ^ 2 ≤ n) (hk : k ∈ Nall n) (hp : p ∈ smallOdd n)
    (hexc : n < Qp n p * Fp F p) : ¬ Qp n p ∣ k := by
  obtain ⟨p', hp', j, hj, rfl⟩ := mem_Nall.1 hk
  obtain ⟨hpp, -, hpn⟩ := mem_smallOdd.1 hp
  obtain ⟨hp'p, hp'n, hp'2⟩ := mem_largePrimes.1 hp'
  simp only [mem_Icc] at hj
  intro h
  have hne : p ≠ p' := by intro he; subst he; nlinarith
  have hcop : Nat.Coprime (Qp n p) p' :=
    Nat.Coprime.pow_left _ ((Nat.coprime_primes hpp hp'p).2 hne)
  have hQj := Nat.le_of_dvd (by omega) (hcop.dvd_of_dvd_mul_left h)
  have hFQ := F_lt_Qp hF2 hexc
  have hjp : p' * j ≤ n := by
    have := (Nat.le_div_iff_mul_le hp'p.pos).1 hj.2; linarith [mul_comm j p']
  -- `Q_p ≤ j` gives `Q_p p' ≤ n < Q_p F`, so `p' < F`, against `p'² > n ≥ F²`
  have h1 : Qp n p * p' ≤ n := le_trans (Nat.mul_le_mul_right _ hQj) (by linarith [mul_comm p' j])
  have h2 : Qp n p * Fp F p ≤ Qp n p * F := Nat.mul_le_mul_left _ (min_le_left _ _)
  have h3 : p' < F := by
    by_contra hh; push Not at hh
    have := Nat.mul_le_mul_left (Qp n p) hh
    omega
  nlinarith

end HarmonicDigitSumsGaussianEdgeAndThreshold
