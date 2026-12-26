/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import HarmonicDigitSumsGaussianEdgeAndThreshold.PrimeSumsA

/-!
# The weighted prime sum of Lemma 3.2

For integers `2 ≤ y ≤ N ≤ y²`, with `l = log N` and `L = log N − log y`,

  `∑_{y < p ≤ N} H_{⌊N/p⌋} / p = L² / (2l) + θ · 168 (L³ / l² + (L + 1) / l)`.

This is (3.5), proved as in the written proof from (3.2), (3.3) and (3.4), with the
Stieltjes integrals replaced by finite summation by parts (`abel_Ioc`):

* (3.4): with `g(k) = (log N − log k) / log k`, summation by parts against
  `A(k) − A(y) = log k − log y + θ · 42` reduces `∑ log(N/p)/p` to
  `M = ∑_{y < j ≤ N} D_j g(j)`, `D_j = log j − log (j − 1)`, with an error
  `≤ 42 (g(y+1) − g(N+1)) + 42 |g(N+1)|`;
* the main sum `M` lies between `Q / l` and `Q / log y`, where
  `Q = ∑ D_j (log N − log j) = L²/2 − ½ ∑ D_j²` by telescoping (the finite form of
  `∫_0^L v dv = L²/2`), and `0 ≤ ∑ D_j² ≤ L / y`;
* (3.2) `0 ≤ H_{⌊N/p⌋} − log(N/p) ≤ 1` and (3.3) bound the passage from `log(N/p)` to
  `H_{⌊N/p⌋}`.
-/

@[expose] public section

namespace HarmonicDigitSumsGaussianEdgeAndThreshold

open Finset Real

/-- Telescoping on `(y, N]`. -/
theorem sum_Ioc_telescope (F : ℕ → ℝ) {y N : ℕ} (h : y ≤ N) :
    ∑ j ∈ Ioc y N, (F j - F (j - 1)) = F N - F y := by
  induction N, h using Nat.le_induction with
  | base => simp
  | succ N hN ih => rw [Finset.sum_Ioc_succ_top hN, ih, Nat.add_sub_cancel]; ring

/-- The weight `g(k) = log(N/k) / log k` of (3.4), with `log(N/k)` written `log N − log k`. -/
noncomputable def gW (N k : ℕ) : ℝ := (Real.log N - Real.log k) / Real.log k

/-- `g` is nonincreasing on `k ≥ 2`, so the increments `g(k) − g(k+1)` in the summation by
parts of (3.4) are nonnegative. -/
theorem gW_succ_le {N k : ℕ} (hN : 1 ≤ N) (hk : 2 ≤ k) : gW N (k + 1) ≤ gW N k := by
  have hk1 : (1 : ℝ) < k := by exact_mod_cast hk
  have hlk : 0 < Real.log k := Real.log_pos hk1
  have hlk1 : Real.log k ≤ Real.log ((k + 1 : ℕ) : ℝ) :=
    Real.log_le_log (by linarith) (by push_cast; linarith)
  have hlN : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN)
  have e : ∀ m : ℕ, 0 < Real.log m → gW N m = Real.log N / Real.log m - 1 := fun m hm => by
    rw [gW, sub_div, div_self hm.ne']
  rw [e k hlk, e (k + 1) (hlk.trans_le hlk1)]
  have := div_le_div_of_nonneg_left hlN hlk hlk1
  linarith

/-- (3.2): `0 ≤ H_{⌊N/p⌋} − log(N/p) ≤ 1` for `0 < p ≤ N`. -/
theorem harmonic_div_sub_log {N p : ℕ} (hp : 0 < p) (hpN : p ≤ N) :
    0 ≤ (harmonic (N / p) : ℝ) - (Real.log N - Real.log p) ∧
      (harmonic (N / p) : ℝ) - (Real.log N - Real.log p) ≤ 1 := by
  set m := N / p with hm
  have hm1 : 1 ≤ m := (Nat.one_le_div_iff hp).2 hpN
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
  have h1 := log_add_one_le_harmonic m
  have h2 := harmonic_le_one_add_log m
  have hlt : N < (m + 1) * p := by
    have := Nat.lt_div_mul_add (a := N) hp
    rw [add_mul, one_mul]; exact this
  have hle : m * p ≤ N := Nat.div_mul_le_self N p
  constructor
  · have : Real.log N ≤ Real.log ((m + 1 : ℕ) : ℝ) + Real.log p := by
      rw [← Real.log_mul (by positivity) hp0.ne']
      exact Real.log_le_log (by exact_mod_cast (show 0 < N by omega))
        (by exact_mod_cast hlt.le)
    linarith
  · have : Real.log (m : ℝ) + Real.log p ≤ Real.log N := by
      rw [← Real.log_mul hm0.ne' hp0.ne']
      exact Real.log_le_log (by positivity) (by exact_mod_cast hle)
    linarith

set_option maxHeartbeats 1000000 in
/-- (3.4) and (3.5) of Lemma 3.2, in the form `MainSumProp`, with the constant `168`. -/
theorem mainSum_prop : MainSumProp := by
  classical
  refine ⟨168, by norm_num, fun y N hy hyN hNy2 => ?_⟩
  -- notation and basic sizes
  have hy2 : (2 : ℝ) ≤ y := by exact_mod_cast hy
  have hyNr : (y : ℝ) ≤ N := by exact_mod_cast hyN
  have hN1 : 1 ≤ N := by omega
  set l := Real.log N with hl_def
  set Ly := Real.log y with hLy_def
  set L := l - Ly with hL_def
  have hLy : 0 < Ly := Real.log_pos (by linarith)
  have hl : 0 < l := Real.log_pos (by linarith)
  have hL0 : 0 ≤ L := by
    have : Ly ≤ l := Real.log_le_log (by linarith) hyNr
    linarith
  have hlLy : l ≤ 2 * Ly := by
    have : l ≤ Real.log ((y : ℝ) ^ 2) :=
      Real.log_le_log (by linarith) (by exact_mod_cast hNy2)
    rw [Real.log_pow] at this
    push_cast at this
    linarith
  set P := primesIoc y N with hP
  -- the weights `a`, `D` and their partial sums
  set a : ℕ → ℝ := fun k => if k.Prime then Real.log k / k else 0 with ha
  set D : ℕ → ℝ := fun j => Real.log j - Real.log ((j - 1 : ℕ) : ℝ) with hD
  set g : ℕ → ℝ := gW N with hg
  have hA : ∀ k, y ≤ k → ∑ p ∈ Ioc y k, a p = AP k - AP y := by
    intro k hk
    rw [AP_sub_eq hk, primesIoc, Finset.sum_filter]
  have hB : ∀ k, y ≤ k → ∑ j ∈ Ioc y k, D j = Real.log k - Real.log y :=
    fun k hk => sum_Ioc_telescope (fun j => Real.log (j : ℝ)) hk
  have hAB : ∀ k, y ≤ k → |∑ p ∈ Ioc y k, a p - ∑ j ∈ Ioc y k, D j| ≤ 42 := by
    intro k hk
    rw [hA k hk, hB k hk]
    exact abs_AP_sub_sub_le (by omega) (by omega)
  -- `T = ∑_{y < p ≤ N} log(N/p)/p` and `M = ∑ D_j g(j)`
  set T := ∑ p ∈ P, (l - Real.log p) / p with hT
  set M := ∑ j ∈ Ioc y N, D j * g j with hM
  have hTa : T = ∑ p ∈ Ioc y N, a p * g p := by
    rw [hT, hP, primesIoc, Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [ha, hg, gW]
    split_ifs with hk
    · have hlk : Real.log k ≠ 0 := (Real.log_pos (by exact_mod_cast hk.one_lt)).ne'
      rw [div_mul_div_comm, mul_comm (Real.log k), mul_div_mul_right _ _ hlk]
    · simp
  have hgd : ∀ k ∈ Ioc y N, 0 ≤ g k - g (k + 1) := by
    intro k hk
    simp only [mem_Ioc] at hk
    exact sub_nonneg.2 (gW_succ_le hN1 (by omega))
  -- (3.4): `|T − M| ≤ 42 (g(y+1) − g(N+1)) + 42 |g(N+1)|`
  have hTM : |T - M| ≤ 42 * (g (y + 1) - g (N + 1)) + 42 * |g (N + 1)| := by
    rw [hTa, hM, abel_Ioc a g hyN, abel_Ioc D g hyN]
    have e : (∑ k ∈ Ioc y N, (∑ p ∈ Ioc y k, a p) * (g k - g (k + 1)) +
          (∑ p ∈ Ioc y N, a p) * g (N + 1)) -
        (∑ k ∈ Ioc y N, (∑ j ∈ Ioc y k, D j) * (g k - g (k + 1)) +
          (∑ j ∈ Ioc y N, D j) * g (N + 1)) =
        ∑ k ∈ Ioc y N, (∑ p ∈ Ioc y k, a p - ∑ j ∈ Ioc y k, D j) * (g k - g (k + 1)) +
          (∑ p ∈ Ioc y N, a p - ∑ j ∈ Ioc y N, D j) * g (N + 1) := by
      simp only [sub_mul, Finset.sum_sub_distrib]
      ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    have h1 : |∑ k ∈ Ioc y N, (∑ p ∈ Ioc y k, a p - ∑ j ∈ Ioc y k, D j) * (g k - g (k + 1))|
        ≤ 42 * (g (y + 1) - g (N + 1)) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have : 42 * (g (y + 1) - g (N + 1)) = ∑ k ∈ Ioc y N, 42 * (g k - g (k + 1)) := by
        rw [← Finset.mul_sum]
        have := sum_Ioc_telescope (fun j => - g (j + 1)) hyN
        rw [show ∑ k ∈ Ioc y N, (g k - g (k + 1)) =
            ∑ j ∈ Ioc y N, (-g (j + 1) - -g (j - 1 + 1)) from
          Finset.sum_congr rfl fun j hj => by
            simp only [mem_Ioc] at hj
            rw [Nat.sub_add_cancel (by omega)]; ring, this]
        ring
      rw [this]
      refine Finset.sum_le_sum fun k hk => ?_
      rw [abs_mul, abs_of_nonneg (hgd k hk)]
      simp only [mem_Ioc] at hk
      exact mul_le_mul_of_nonneg_right (hAB k hk.1.le) (hgd k (by simp [hk]))
    have h2 : |(∑ p ∈ Ioc y N, a p - ∑ j ∈ Ioc y N, D j) * g (N + 1)| ≤ 42 * |g (N + 1)| := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (hAB N hyN) (abs_nonneg _)
    linarith
  -- the two boundary values of `g`
  have hgy : g (y + 1) ≤ 2 * L / l := by
    have hly1 : Ly ≤ Real.log ((y + 1 : ℕ) : ℝ) :=
      Real.log_le_log (by linarith) (by push_cast; linarith)
    simp only [hg, gW]
    rcases le_or_gt (l - Real.log ((y + 1 : ℕ) : ℝ)) 0 with h | h
    · refine (div_nonpos_of_nonpos_of_nonneg h (by linarith)).trans ?_
      positivity
    · calc (l - Real.log ((y + 1 : ℕ) : ℝ)) / Real.log ((y + 1 : ℕ) : ℝ)
          ≤ L / Ly := by
            apply div_le_div₀ hL0 (by linarith) hLy hly1
        _ ≤ L / (l / 2) := by
            apply div_le_div_of_nonneg_left hL0 (by positivity) (by linarith)
        _ = 2 * L / l := by field_simp
  have hgN : g (N + 1) ≤ 0 ∧ -g (N + 1) ≤ 1 / l := by
    have hN0 : (0 : ℝ) < N := by linarith
    have hlN1 : l ≤ Real.log ((N + 1 : ℕ) : ℝ) :=
      Real.log_le_log hN0 (by push_cast; linarith)
    have hlN1p : 0 < Real.log ((N + 1 : ℕ) : ℝ) := hl.trans_le hlN1
    have hdiff : Real.log ((N + 1 : ℕ) : ℝ) - l ≤ 1 := by
      have : Real.log ((N + 1 : ℕ) : ℝ) - l = Real.log (((N + 1 : ℕ) : ℝ) / N) := by
        rw [Real.log_div (by positivity) hN0.ne']
      rw [this]
      have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < ((N + 1 : ℕ) : ℝ) / N by positivity)
      have : ((N + 1 : ℕ) : ℝ) / N - 1 ≤ 1 := by
        rw [div_sub_one hN0.ne', div_le_one hN0]; push_cast; linarith
      linarith
    simp only [hg, gW]
    constructor
    · exact div_nonpos_of_nonpos_of_nonneg (by linarith) hlN1p.le
    · rw [← neg_div, neg_sub]
      calc (Real.log ((N + 1 : ℕ) : ℝ) - l) / Real.log ((N + 1 : ℕ) : ℝ)
          ≤ 1 / Real.log ((N + 1 : ℕ) : ℝ) := by gcongr
        _ ≤ 1 / l := by gcongr
  have hTM' : |T - M| ≤ 84 * (L / l) + 84 * (1 / l) := by
    rw [abs_of_nonpos hgN.1] at hTM
    have : 2 * L / l = 2 * (L / l) := by ring
    linarith [hgN.2]
  -- the main sum `M`, through `Q = ∑ D_j (log N − log j)`
  have hDj : ∀ j ∈ Ioc y N, 0 ≤ D j ∧ D j ≤ 1 / y := by
    intro j hj
    simp only [mem_Ioc] at hj
    have hj1 : (((j - 1 : ℕ) : ℝ)) = (j : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    have hyj : (y : ℝ) ≤ (j : ℝ) - 1 := by
      have : ((y : ℕ) : ℝ) ≤ ((j - 1 : ℕ) : ℝ) := by exact_mod_cast (show y ≤ j - 1 by omega)
      linarith
    simp only [hD, hj1]
    have hj0 : (0 : ℝ) < (j : ℝ) - 1 := by linarith
    constructor
    · have := Real.log_le_log hj0 (show (j : ℝ) - 1 ≤ j by linarith)
      linarith
    · rw [← Real.log_div (by linarith) hj0.ne']
      have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (j : ℝ) / ((j : ℝ) - 1) by
        apply div_pos (by linarith) hj0)
      have : (j : ℝ) / ((j : ℝ) - 1) - 1 = 1 / ((j : ℝ) - 1) := by
        field_simp; ring
      rw [this] at h
      exact h.trans (by gcongr)
  set Q := ∑ j ∈ Ioc y N, D j * (l - Real.log j) with hQ
  have hQid : 2 * Q + ∑ j ∈ Ioc y N, D j ^ 2 = L ^ 2 := by
    have h := sum_Ioc_telescope (fun j => -(l - Real.log (j : ℝ)) ^ 2) hyN
    have e : ∀ j ∈ Ioc y N, (-(l - Real.log (j : ℝ)) ^ 2 - -(l - Real.log ((j - 1 : ℕ) : ℝ)) ^ 2)
        = 2 * (D j * (l - Real.log j)) + D j ^ 2 := by
      intro j _; simp only [hD]; ring
    rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, ← Finset.mul_sum] at h
    rw [h, hl_def]
    simp only [sub_self]
    ring
  have hD2 : ∑ j ∈ Ioc y N, D j ^ 2 ≤ L / y := by
    have : ∑ j ∈ Ioc y N, D j ^ 2 ≤ ∑ j ∈ Ioc y N, D j * (1 / y) := by
      refine Finset.sum_le_sum fun j hj => ?_
      rw [sq]
      exact mul_le_mul_of_nonneg_left (hDj j hj).2 (hDj j hj).1
    rw [← Finset.sum_mul, hB N hyN] at this
    rw [div_eq_mul_one_div]
    exact this
  have hD2nn : 0 ≤ ∑ j ∈ Ioc y N, D j ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hlogj : ∀ j ∈ Ioc y N, Ly ≤ Real.log j ∧ Real.log j ≤ l := by
    intro j hj
    simp only [mem_Ioc] at hj
    exact ⟨Real.log_le_log (by linarith) (by exact_mod_cast hj.1.le),
      Real.log_le_log (by exact_mod_cast (show 0 < j by omega)) (by exact_mod_cast hj.2)⟩
  have hMlo : Q / l ≤ M := by
    rw [hQ, Finset.sum_div, hM]
    refine Finset.sum_le_sum fun j hj => ?_
    have hjl := hlogj j hj
    have hlj : 0 < Real.log j := hLy.trans_le hjl.1
    simp only [hg, gW]
    rw [mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (hDj j hj).1
    exact div_le_div_of_nonneg_left (by linarith) hlj hjl.2
  have hMhi : M ≤ Q / Ly := by
    rw [hQ, Finset.sum_div, hM]
    refine Finset.sum_le_sum fun j hj => ?_
    have hjl := hlogj j hj
    simp only [hg, gW]
    rw [mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (hDj j hj).1
    exact div_le_div_of_nonneg_left (by linarith) hLy hjl.1
  have hM1 : M - L ^ 2 / (2 * l) ≤ L ^ 3 / l ^ 2 := by
    have hQle : Q ≤ L ^ 2 / 2 := by linarith
    have : Q / Ly ≤ L ^ 2 / 2 / Ly := by gcongr
    have e : L ^ 2 / 2 / Ly - L ^ 2 / (2 * l) = L ^ 3 / (2 * l * Ly) := by
      rw [hL_def]; field_simp
    have : L ^ 3 / (2 * l * Ly) ≤ L ^ 3 / l ^ 2 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
    linarith
  have hM2 : L ^ 2 / (2 * l) - M ≤ L / l := by
    have : L ^ 2 / (2 * l) - Q / l = (∑ j ∈ Ioc y N, D j ^ 2) / (2 * l) := by
      have hQ' : Q = (L ^ 2 - ∑ j ∈ Ioc y N, D j ^ 2) / 2 := by linarith
      rw [hQ']; field_simp; ring
    have h1 : (∑ j ∈ Ioc y N, D j ^ 2) / (2 * l) ≤ L / l := by
      rw [div_le_div_iff₀ (by positivity) hl]
      have : L / y ≤ L := div_le_self hL0 (by linarith)
      nlinarith
    linarith
  -- (3.2) and (3.3): from `log(N/p)` to `H_{⌊N/p⌋}`
  set R := ∑ p ∈ P, ((harmonic (N / p) : ℝ) - (l - Real.log p)) / p with hR
  have hsplit : ∑ p ∈ P, (harmonic (N / p) : ℝ) / p = T + R := by
    rw [hT, hR, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ => by ring
  have hRb : 0 ≤ R ∧ R ≤ ∑ p ∈ P, (1 : ℝ) / p := by
    constructor
    · refine Finset.sum_nonneg fun p hp => ?_
      simp only [hP, primesIoc, mem_filter, mem_Ioc] at hp
      exact div_nonneg (harmonic_div_sub_log hp.2.pos hp.1.2).1 (by positivity)
    · refine Finset.sum_le_sum fun p hp => ?_
      simp only [hP, primesIoc, mem_filter, mem_Ioc] at hp
      have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.2.pos
      exact div_le_div_of_nonneg_right (harmonic_div_sub_log hp.2.pos hp.1.2).2 hp0.le
  have hrec := recip_bound hy hyN
  have hrec' : ∑ p ∈ P, (1 : ℝ) / p ≤ 2 * (L / l) + 84 * (1 / l) := by
    refine hrec.trans ?_
    have : (l - Ly + 42) / Ly ≤ (L + 42) / (l / 2) :=
      div_le_div_of_nonneg_left (by linarith) (by positivity) (by linarith)
    have e : (L + 42) / (l / 2) = 2 * (L / l) + 84 * (1 / l) := by field_simp; ring
    linarith
  -- assembly
  have hX1 : 0 ≤ L ^ 3 / l ^ 2 := by positivity
  have hX2 : 0 ≤ L / l := by positivity
  have hX3 : 0 ≤ 1 / l := by positivity
  have e1 : (l - Ly + 1) / l = L / l + 1 / l := by rw [add_div]
  rw [hsplit, e1, abs_le]
  rw [abs_le] at hTM'
  constructor <;> nlinarith [hRb.1, hRb.2]

end HarmonicDigitSumsGaussianEdgeAndThreshold
