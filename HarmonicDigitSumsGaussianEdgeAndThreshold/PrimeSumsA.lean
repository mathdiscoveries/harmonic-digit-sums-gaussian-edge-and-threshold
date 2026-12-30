/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import HarmonicDigitSumsGaussianEdgeAndThreshold.Statements
public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.GCongr
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Prime sums from Chebyshev's bounds and Mertens' first estimate

The written proof derives its prime sums (Section 1.3) from the prime number theorem with
a remainder. Only the following forms are used later, and each follows from Chebyshev's
bounds in Mathlib and Mertens' first estimate `|A(N) − log N| ≤ 21` (`AP_sub_log_abs_le`):

* `recip_bound`: `∑_{y < p ≤ N} 1/p ≤ (log N − log y + 42) / log y` for integers `2 ≤ y ≤ N`, the
  form of (3.3); `recip_prop` states it with an unspecified constant;
* `piUpper_prop`: `π(x) ≤ (2 log 4 + 2) x / log x`, the upper half of (P2);
* `primeCount_prop`: `(x, 4x]` holds at least `x / (2 log x)` primes for large natural `x`,
  which replaces the lower half of (P2) (for `(x, 2x]` the Chebyshev estimates used in
  `theta_sub_ge` cancel at leading order);
* `sqRecip_prop`: `∑_{y < p ≤ N} 1/p² ≤ 3 C / (y log y)` for natural `y ≥ 2` and all natural `N`,
  with the constant `C` of `piUpper_prop`, which replaces (P5): the
  constant factor `1 + o(1)` of (P5) becomes an absolute constant, which is all that the
  later steps use.

Summation by parts is done with finite sums (`abel_Ioc`), not with Stieltjes integrals.
-/

@[expose] public section

namespace HarmonicDigitSumsGaussianEdgeAndThreshold

open Finset Real

/-- Splitting a sum over the primes `p ≤ N` at `y`; used to write `A(N) − A(y)` and
`θ(4x) − θ(x)` as sums over `y < p ≤ N`. -/
theorem sum_filter_prime_sub {y N : ℕ} (h : y ≤ N) (f : ℕ → ℝ) :
    ∑ p ∈ (Ioc 0 N).filter Nat.Prime, f p - ∑ p ∈ (Ioc 0 y).filter Nat.Prime, f p =
      ∑ p ∈ primesIoc y N, f p := by
  rw [← Finset.Ioc_union_Ioc_eq_Ioc (Nat.zero_le y) h, Finset.filter_union,
    Finset.sum_union (Finset.disjoint_filter_filter (Finset.Ioc_disjoint_Ioc_of_le le_rfl)),
    primesIoc]
  ring

/-- `A(N) − A(y) = ∑_{y < p ≤ N} log p / p`. -/
theorem AP_sub_eq {y N : ℕ} (h : y ≤ N) :
    AP N - AP y = ∑ p ∈ primesIoc y N, Real.log p / p :=
  sum_filter_prime_sub h _

/-- Mertens' first estimate on an interval: `A(N) − A(y) = log N − log y + θ · 42`. -/
theorem abs_AP_sub_sub_le {y N : ℕ} (hy : 1 ≤ y) (hN : 1 ≤ N) :
    |(AP N - AP y) - (Real.log N - Real.log y)| ≤ 42 := by
  have h1 := AP_sub_log_abs_le hN
  have h2 := AP_sub_log_abs_le hy
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith

/-- (3.3): `∑_{y < p ≤ N} 1/p ≤ (A(N) − A(y)) / log y ≤ (log N − log y + 42) / log y`. -/
theorem recip_bound {y N : ℕ} (hy : 2 ≤ y) (hyN : y ≤ N) :
    ∑ p ∈ primesIoc y N, (1 : ℝ) / p ≤ (Real.log N - Real.log y + 42) / Real.log y := by
  have hy1 : (1 : ℝ) < y := by exact_mod_cast hy
  have hly : 0 < Real.log y := Real.log_pos hy1
  have key : ∑ p ∈ primesIoc y N, (1 : ℝ) / p ≤
      (∑ p ∈ primesIoc y N, Real.log p / p) / Real.log y := by
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun p hp => ?_
    simp only [primesIoc, mem_filter, mem_Ioc] at hp
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.2.pos
    have hyp : Real.log y ≤ Real.log p :=
      Real.log_le_log (by linarith) (by exact_mod_cast hp.1.1.le)
    rw [le_div_iff₀ hly, div_mul_eq_mul_div, one_mul]
    gcongr
  refine key.trans ?_
  rw [← AP_sub_eq hyN]
  have := abs_AP_sub_sub_le (by omega : 1 ≤ y) (by omega : 1 ≤ N)
  rw [abs_le] at this
  gcongr
  linarith

/-- (3.3) in the form `RecipProp`, with the constant `42`. -/
theorem recip_prop : RecipProp := ⟨42, by norm_num, fun _ _ hy hyN => recip_bound hy hyN⟩

/-- `primesIoc 0 x` is Mathlib's `primesLE x`, whose size is `π(x)`. -/
theorem primesIoc_zero (x : ℕ) : primesIoc 0 x = Nat.primesLE x := by
  ext p
  simp only [primesIoc, mem_filter, mem_Ioc, Nat.mem_primesLE]
  constructor
  · rintro ⟨⟨-, h⟩, hp⟩; exact ⟨h, hp⟩
  · rintro ⟨h, hp⟩; exact ⟨⟨hp.pos, h⟩, hp⟩

/-- The upper half of (P2): `π(x) ≤ (2 log 4 + 2) x / log x` for `x ≥ 2`, from Mathlib's
explicit Chebyshev bound `π(x) ≤ log 4 · x / log √x + √x`. -/
theorem piUpper_prop : PiUpperProp := by
  refine ⟨2 * Real.log 4 + 2, by positivity, fun x hx => ?_⟩
  have hx1 : (1 : ℝ) < x := by exact_mod_cast hx
  have h := Chebyshev.pi_le_log4_mul_div hx1
  rw [Nat.floor_natCast] at h
  rw [primesIoc_zero, Nat.primesLE_card_eq_primeCounting]
  have hx0 : (0 : ℝ) ≤ x := by linarith
  have hlog : 0 < Real.log x := Real.log_pos hx1
  have hsq : Real.log (√x) = Real.log x / 2 := by rw [Real.log_sqrt hx0]
  have hs0 : 0 < √x := Real.sqrt_pos.2 (by linarith)
  have hss : √x * √x = x := Real.mul_self_sqrt hx0
  have hls : Real.log (√x) ≤ √x - 1 := Real.log_le_sub_one_of_pos hs0
  have hs : √x ≤ 2 * x / Real.log x := by
    rw [le_div_iff₀ hlog]
    nlinarith
  rw [hsq] at h
  calc ((Nat.primeCounting x : ℕ) : ℝ) ≤ Real.log 4 * x / (Real.log x / 2) + √x := h
    _ ≤ Real.log 4 * x / (Real.log x / 2) + 2 * x / Real.log x := by linarith
    _ = (2 * Real.log 4 + 2) * x / Real.log x := by
      field_simp

/-- `θ(4x) − θ(x) = ∑_{x < p ≤ 4x} log p`. -/
theorem theta_sub_eq (x : ℕ) :
    Chebyshev.theta ((4 * x : ℕ) : ℝ) - Chebyshev.theta (x : ℝ) =
      ∑ p ∈ primesIoc x (4 * x), Real.log p := by
  rw [Chebyshev.theta, Chebyshev.theta, Nat.floor_natCast, Nat.floor_natCast]
  exact sum_filter_prime_sub (by omega) _

/-- The lower half of (P2), in the weaker form used here: for `x ≥ 60⁴`,
`θ(4x) − θ(x) ≥ x`, from Chebyshev's bounds `θ(n) ≥ n log 2 − log(n+1) − 2√n log n`
and `θ(x) ≤ x log 4`. -/
theorem theta_sub_ge {x : ℕ} (hx : 60 ^ 4 ≤ x) :
    (x : ℝ) ≤ Chebyshev.theta ((4 * x : ℕ) : ℝ) - Chebyshev.theta (x : ℝ) := by
  have hxr : (60 : ℝ) ^ 4 ≤ x := by exact_mod_cast hx
  have hx0 : (0 : ℝ) < x := by linarith
  have h1 := Chebyshev.theta_ge (4 * x)
  have h2 := Chebyshev.theta_le_log4_mul_x hx0.le
  push_cast at h1 ⊢
  set w := √(√(x : ℝ)) with hw
  have hsx : √(x : ℝ) = w ^ 2 := by rw [hw, Real.sq_sqrt (Real.sqrt_nonneg _)]
  have hxw : (x : ℝ) = w ^ 4 := by
    rw [show w ^ 4 = (w ^ 2) ^ 2 by ring, ← hsx, Real.sq_sqrt hx0.le]
  have hw0 : 0 < w := Real.sqrt_pos.2 (Real.sqrt_pos.2 hx0)
  have hw60 : 60 ≤ w := by
    rw [hw, Real.le_sqrt (by norm_num) (Real.sqrt_nonneg _),
      Real.le_sqrt (by norm_num) hx0.le]
    linarith
  have hlogx : Real.log x = 4 * Real.log w := by rw [hxw, Real.log_pow]; norm_num
  have hlw : Real.log w ≤ w - 1 := Real.log_le_sub_one_of_pos hw0
  have hl5 : Real.log 5 ≤ 4 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 5 by norm_num); linarith
  have hl5x : Real.log (5 * x) ≤ 4 * w := by
    rw [Real.log_mul (by norm_num) hx0.ne', hlogx]; linarith
  have hl41 : Real.log (4 * x + 1) ≤ 4 * w :=
    (Real.log_le_log (by positivity) (by linarith)).trans hl5x
  have hl4 : Real.log (4 * x) ≤ 4 * w :=
    (Real.log_le_log (by positivity) (by linarith)).trans hl5x
  have hl4nn : 0 ≤ Real.log (4 * x) := Real.log_nonneg (by linarith)
  have hs4 : √(4 * (x : ℝ)) = 2 * w ^ 2 := by
    rw [Real.sqrt_mul (by norm_num), hsx, show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have hl2 := Real.log_two_gt_d9
  rw [hs4] at h1
  have h3 : 2 * (2 * w ^ 2) * Real.log (4 * x) ≤ 16 * w ^ 3 := by
    have : 2 * (2 * w ^ 2) * Real.log (4 * x) ≤ 2 * (2 * w ^ 2) * (4 * w) := by
      gcongr
    nlinarith
  rw [hlog4] at h2
  have h4 : 0.38 * w ^ 4 ≥ 16 * w ^ 3 + 4 * w := by
    have : w ^ 4 ≥ 60 * w ^ 3 := by nlinarith [pow_pos hw0 3]
    have : w ^ 3 ≥ w := by nlinarith
    nlinarith
  have h5 : 4 * (x : ℝ) * Real.log 2 - 2 * Real.log 2 * x ≥ 1.38 * x := by nlinarith
  linarith

/-- The lower count of primes (replacing the lower half of (P2)): `(x, 4x]` contains at
least `x / (2 log x)` primes for `x ≥ 60⁴`. -/
theorem primeCount_prop : PrimeCountProp := by
  refine ⟨1 / 2, by norm_num, Filter.eventually_atTop.2 ⟨60 ^ 4, fun x hx => ?_⟩⟩
  have hxr : (60 : ℝ) ^ 4 ≤ x := by exact_mod_cast hx
  have hx0 : (0 : ℝ) < x := by linarith
  have hlog : 0 < Real.log x := Real.log_pos (by linarith)
  have h := theta_sub_ge hx
  rw [theta_sub_eq] at h
  have hsum : ∑ p ∈ primesIoc x (4 * x), Real.log p ≤
      (primesIoc x (4 * x)).card * Real.log (4 * x) := by
    rw [← nsmul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ _ fun p hp => ?_
    simp only [primesIoc, mem_filter, mem_Ioc] at hp
    exact Real.log_le_log (by exact_mod_cast hp.2.pos) (by exact_mod_cast hp.1.2)
  have h4 : Real.log (4 * x) ≤ 2 * Real.log x := by
    rw [Real.log_mul (by norm_num) hx0.ne']
    have : Real.log 4 ≤ Real.log x := Real.log_le_log (by norm_num) (by linarith)
    linarith
  have hc : (0 : ℝ) ≤ (primesIoc x (4 * x)).card := Nat.cast_nonneg _
  rw [div_le_iff₀ hlog]
  nlinarith

/-- Summation by parts on `(y, N]`, the finite form of the Stieltjes integrations by parts
in (P4), (P5) and Lemma 3.2. -/
theorem abel_Ioc (a g : ℕ → ℝ) {y N : ℕ} (h : y ≤ N) :
    ∑ p ∈ Ioc y N, a p * g p =
      ∑ k ∈ Ioc y N, (∑ p ∈ Ioc y k, a p) * (g k - g (k + 1)) +
        (∑ p ∈ Ioc y N, a p) * g (N + 1) := by
  induction N, h using Nat.le_induction with
  | base => simp
  | succ N hN ih =>
    simp only [Finset.sum_Ioc_succ_top hN]
    rw [ih]
    ring

/-- `∑_{y < k ≤ N} 1/k² ≤ 1/y`, by comparison with `1/(k−1) − 1/k`; used for (P5). -/
theorem sum_inv_sq_le {y : ℕ} (hy : 1 ≤ y) (N : ℕ) :
    ∑ k ∈ Ioc y N, (1 : ℝ) / (k : ℝ) ^ 2 ≤ 1 / y := by
  have hy0 : (0 : ℝ) < y := by exact_mod_cast hy
  rcases Nat.lt_or_ge N y with h | h
  · rw [Finset.Ioc_eq_empty (by omega)]; simp
  have key : ∀ M, y ≤ M → ∑ k ∈ Ioc y M, (1 : ℝ) / (k : ℝ) ^ 2 ≤ 1 / y - 1 / M := by
    intro M hM
    induction M, hM using Nat.le_induction with
    | base => simp
    | succ M hM ih =>
      rw [Finset.sum_Ioc_succ_top hM]
      have hM0 : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
      have : (1 : ℝ) / ((M + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / M - 1 / ((M + 1 : ℕ) : ℝ) := by
        push_cast
        rw [div_sub_div _ _ hM0.ne' (by positivity), div_le_div_iff₀ (by positivity)
          (by positivity)]
        nlinarith
      linarith
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have := key N h
  have : (0 : ℝ) ≤ 1 / N := by positivity
  linarith

/-- (P5), with an absolute constant in place of `1 + o(1)`:
`∑_{y < p ≤ N} 1/p² ≤ 3 C_π / (y log y)`, by summation by parts against
`π(k) ≤ C_π k / log k`. -/
theorem sqRecip_prop : SqRecipProp := by
  classical
  obtain ⟨C, hC, hpi⟩ := piUpper_prop
  refine ⟨3 * C, by positivity, fun y N hy => ?_⟩
  have hy0 : (0 : ℝ) < y := by exact_mod_cast (show 0 < y by omega)
  have hly : 0 < Real.log y := Real.log_pos (by exact_mod_cast hy)
  rcases Nat.lt_or_ge N y with hNy | hNy
  · rw [primesIoc, Finset.Ioc_eq_empty (by omega)]; simp; positivity
  -- the counting function of the primes in `(y, k]`
  have hcount : ∀ k, y ≤ k →
      ∑ p ∈ Ioc y k, (if p.Prime then (1 : ℝ) else 0) ≤ C * k / Real.log y := by
    intro k hk
    rw [Finset.sum_boole]
    have hsub : ((Ioc y k).filter Nat.Prime).card ≤ (primesIoc 0 k).card :=
      Finset.card_le_card (Finset.filter_subset_filter _ (Finset.Ioc_subset_Ioc_left
        (Nat.zero_le _)))
    have hk2 : 2 ≤ k := by omega
    have hlk : Real.log y ≤ Real.log k :=
      Real.log_le_log hy0 (by exact_mod_cast hk)
    calc (((Ioc y k).filter Nat.Prime).card : ℝ) ≤ (primesIoc 0 k).card := by
          exact_mod_cast hsub
      _ ≤ C * k / Real.log k := hpi k hk2
      _ ≤ C * k / Real.log y := by
          apply div_le_div_of_nonneg_left (by positivity) hly hlk
  have hrw : ∑ p ∈ primesIoc y N, (1 : ℝ) / (p : ℝ) ^ 2 =
      ∑ p ∈ Ioc y N, (if p.Prime then (1 : ℝ) else 0) * (1 / (p : ℝ) ^ 2) := by
    rw [primesIoc, Finset.sum_filter]
    exact Finset.sum_congr rfl fun p _ => by split_ifs <;> simp
  rw [hrw, abel_Ioc _ _ hNy]
  have hterm : ∀ k ∈ Ioc y N,
      (∑ p ∈ Ioc y k, (if p.Prime then (1 : ℝ) else 0)) *
          (1 / (k : ℝ) ^ 2 - 1 / ((k + 1 : ℕ) : ℝ) ^ 2) ≤
        (2 * C / Real.log y) * (1 / (k : ℝ) ^ 2) := by
    intro k hk
    simp only [mem_Ioc] at hk
    have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
    have hd0 : 0 ≤ 1 / (k : ℝ) ^ 2 - 1 / ((k + 1 : ℕ) : ℝ) ^ 2 := by
      push_cast
      rw [sub_nonneg]
      gcongr
      linarith
    have hd : (k : ℝ) * (1 / (k : ℝ) ^ 2 - 1 / ((k + 1 : ℕ) : ℝ) ^ 2) ≤
        2 * (1 / (k : ℝ) ^ 2) := by
      push_cast
      rw [div_sub_div _ _ (by positivity) (by positivity), mul_div_assoc', div_le_iff₀
        (by positivity)]
      field_simp
      nlinarith
    calc (∑ p ∈ Ioc y k, (if p.Prime then (1 : ℝ) else 0)) *
          (1 / (k : ℝ) ^ 2 - 1 / ((k + 1 : ℕ) : ℝ) ^ 2)
        ≤ (C * k / Real.log y) * (1 / (k : ℝ) ^ 2 - 1 / ((k + 1 : ℕ) : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right (hcount k hk.1.le) hd0
      _ = (C / Real.log y) * ((k : ℝ) * (1 / (k : ℝ) ^ 2 - 1 / ((k + 1 : ℕ) : ℝ) ^ 2)) := by
          ring
      _ ≤ (C / Real.log y) * (2 * (1 / (k : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_left hd (by positivity)
      _ = (2 * C / Real.log y) * (1 / (k : ℝ) ^ 2) := by ring
  have hsum := Finset.sum_le_sum hterm
  rw [← Finset.mul_sum] at hsum
  have hinv := sum_inv_sq_le (by omega : 1 ≤ y) N
  have hlast : (∑ p ∈ Ioc y N, (if p.Prime then (1 : ℝ) else 0)) * (1 / ((N + 1 : ℕ) : ℝ) ^ 2)
      ≤ C / (y * Real.log y) := by
    have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have hc := hcount N hNy
    have hNr : (y : ℝ) ≤ N := by exact_mod_cast hNy
    calc (∑ p ∈ Ioc y N, (if p.Prime then (1 : ℝ) else 0)) * (1 / ((N + 1 : ℕ) : ℝ) ^ 2)
        ≤ (C * N / Real.log y) * (1 / ((N + 1 : ℕ) : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right hc (by positivity)
      _ ≤ (C * N / Real.log y) * (1 / ((N : ℝ) * N)) := by
          gcongr
          push_cast
          nlinarith
      _ = C / (N * Real.log y) := by field_simp
      _ ≤ C / (y * Real.log y) := by gcongr
  have h2 : (2 * C / Real.log y) * (1 / y) = 2 * C / (y * Real.log y) := by
    field_simp
  have h3 : 3 * C / (y * Real.log y) = 2 * C / (y * Real.log y) + C / (y * Real.log y) := by
    ring
  have h4 : (2 * C / Real.log y) * ∑ k ∈ Ioc y N, 1 / (k : ℝ) ^ 2 ≤ (2 * C / Real.log y) * (1 / y) :=
    mul_le_mul_of_nonneg_left hinv (by positivity)
  push_cast at hsum hlast ⊢
  linarith

end HarmonicDigitSumsGaussianEdgeAndThreshold
