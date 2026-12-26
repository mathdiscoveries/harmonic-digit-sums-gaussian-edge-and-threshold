/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import HarmonicDigitSumsGaussianEdgeAndThreshold.CoverBaseB
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Lemma 2.1 with its parameters, and Lemma 2.1′

For a prime `s` put `L = ⌊log s⌋ + 1`, so `L − 1 ≤ log s < L`, and take `M = L¹²`,
`k = L¹⁰` auxiliary primes in `(M, 4M]` (Chebyshev's bounds give enough of them, in place
of the prime number theorem and the interval `[M, 2M]` of the written proof), the window
`s / L⁴` for the bad indices, `J = 4 L⁸` and `c = L` in `card_bad_le`. For `L` large:

* at most `(8L⁸ + 1) L ≤ k/2` auxiliary primes are bad for a given `t ≠ 0`;
* each product has norm at most `2^k (1 − 2/L⁸)^{k/2} ≤ 2^k e^{−L²} ≤ 2^k / s`;

so every residue is a subset sum of the inverses (Lemma 2.1). The resulting sets have
elements in `(M, 4M]`, at most `4 L¹² ≤ 4 (1 + log s)¹²`, and real sum at most `k / M ≤ 1`.
Primes with `L` below the threshold use `B = ∅` or `B = {b}` with `b ≡ h⁻¹`, `1 ≤ b < s`.
This gives the cover function `C (1 + |log t|)¹²` of Lemma 2.1′.
-/

@[expose] public section

namespace HarmonicDigitSumsGaussianEdgeAndThreshold

open Finset Filter Topology

/-- The case of small primes in Lemma 2.1′: `B = ∅` for `h = 0`, otherwise `B = {b}` with
`1 ≤ b < s` and `b ≡ h⁻¹`. -/
theorem trivial_cover {s : ℕ} (hs : s.Prime) (h : ZMod s) :
    ∃ B : Finset ℕ, (∀ b ∈ B, 1 ≤ b ∧ b < s ∧ ¬ s ∣ b) ∧
      ∑ b ∈ B, ((b : ℕ) : ZMod s)⁻¹ = h ∧ ∑ b ∈ B, (1 : ℝ) / b ≤ 1 := by
  have : Fact s.Prime := ⟨hs⟩
  by_cases h0 : h = 0
  · exact ⟨∅, by simp, by simp [h0], by simp⟩
  · have hinv : h⁻¹ ≠ 0 := inv_ne_zero h0
    have hpos : 0 < (h⁻¹).val := Nat.pos_of_ne_zero (fun e => hinv ((ZMod.val_eq_zero _).1 e))
    have hlt : (h⁻¹).val < s := ZMod.val_lt _
    refine ⟨{(h⁻¹).val}, ?_, ?_, ?_⟩
    · intro b hb
      rw [Finset.mem_singleton] at hb
      subst hb
      exact ⟨hpos, hlt, fun hd => absurd (Nat.le_of_dvd hpos hd) (by omega)⟩
    · rw [Finset.sum_singleton, ZMod.natCast_zmod_val, inv_inv]
    · rw [Finset.sum_singleton]
      have : (1 : ℝ) ≤ ((h⁻¹).val : ℝ) := by exact_mod_cast hpos
      rw [div_le_one (by linarith)]; exact this

/-- The parameter inequalities of Lemma 2.1 and of the count of auxiliary primes, for all
large `L`. -/
theorem eventually_params {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hpc : ∀ᶠ x : ℕ in atTop, c₀ * x / Real.log x ≤ ((primesIoc x (4 * x)).card : ℝ)) :
    ∀ᶠ L : ℕ in atTop, 18 ≤ L ∧ 12 ≤ c₀ * L ∧ (8 : ℝ) * (L : ℝ) ^ 12 < 2 ^ L ∧
      c₀ * ((L ^ 12 : ℕ) : ℝ) / Real.log ((L ^ 12 : ℕ) : ℝ) ≤
        ((primesIoc (L ^ 12) (4 * L ^ 12)).card : ℝ) := by
  have h1 : ∀ᶠ L : ℕ in atTop, 18 ≤ L := eventually_ge_atTop 18
  have h2 : ∀ᶠ L : ℕ in atTop, 12 ≤ c₀ * L := by
    have := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (12 / c₀)
    filter_upwards [this] with L hL
    rwa [div_le_iff₀ hc₀, mul_comm] at hL
  have h3 : ∀ᶠ L : ℕ in atTop, (8 : ℝ) * (L : ℝ) ^ 12 < 2 ^ L := by
    have := (tendsto_pow_const_div_const_pow_of_one_lt 12 (by norm_num : (1 : ℝ) < 2)).eventually
      (gt_mem_nhds (show (0 : ℝ) < 1 / 8 by norm_num))
    filter_upwards [this] with L hL
    have hp : (0 : ℝ) < 2 ^ L := by positivity
    rw [div_lt_iff₀ hp] at hL; linarith
  have h4 := (tendsto_pow_atTop (show (12 : ℕ) ≠ 0 by norm_num)).eventually hpc
  filter_upwards [h1, h2, h3, h4] with L a b c d
  exact ⟨a, b, c, d⟩

/-- Lemma 2.1 with the parameters above: for a prime `s` with `L = ⌊log s⌋ + 1` and the
parameter inequalities, there is a set `P` of `L¹⁰` primes in `(L¹², 4L¹²]` below `s` whose
inverses have every residue modulo `s` as a subset sum. -/
theorem lemma_2_1 {s : ℕ} (hs : s.Prime) {c₀ : ℝ} {L : ℕ}
    (hLdef : L = ⌊Real.log s⌋₊ + 1) (hL18 : 18 ≤ L) (hc₀L : 12 ≤ c₀ * L)
    (h2L : (8 : ℝ) * (L : ℝ) ^ 12 < 2 ^ L)
    (hcount : c₀ * ((L ^ 12 : ℕ) : ℝ) / Real.log ((L ^ 12 : ℕ) : ℝ) ≤
        ((primesIoc (L ^ 12) (4 * L ^ 12)).card : ℝ)) :
    ∃ P : Finset ℕ, #P = L ^ 10 ∧ (∀ b ∈ P, b.Prime ∧ L ^ 12 < b ∧ b ≤ 4 * L ^ 12 ∧ b < s) ∧
      ∀ a : ZMod s, ∃ B ⊆ P, ∑ b ∈ B, ((b : ℕ) : ZMod s)⁻¹ = a := by
  have : Fact s.Prime := ⟨hs⟩
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs.one_lt.le
  have hspos : (0 : ℝ) < s := by linarith
  have hlog0 : 0 ≤ Real.log s := Real.log_nonneg hs1
  have hLr : (L : ℝ) = ⌊Real.log s⌋₊ + 1 := by rw [hLdef]; push_cast; ring
  have hlogL : Real.log s < L := by rw [hLr]; exact Nat.lt_floor_add_one _
  have hLlog : (L : ℝ) - 1 ≤ Real.log s := by rw [hLr]; simp [Nat.floor_le hlog0]
  have hL18r : (18 : ℝ) ≤ L := by exact_mod_cast hL18
  -- `s < exp L < 3^L` and `s ≥ exp (L - 1) ≥ 2^(L-1)`
  have hsexp : (s : ℝ) < Real.exp L := by
    rw [← Real.exp_log hspos]; exact Real.exp_lt_exp.2 hlogL
  have hs3 : (s : ℝ) < 3 ^ L := by
    refine hsexp.trans_le ?_
    rw [← Real.exp_one_pow]
    exact pow_le_pow_left₀ (Real.exp_pos 1).le
      ((Real.exp_one_lt_d9).le.trans (by norm_num)) L
  have hs2 : (2 : ℝ) ^ L ≤ 2 * s := by
    have h1 : Real.exp ((L : ℝ) - 1) ≤ s := by
      rw [← Real.exp_log hspos]; exact Real.exp_le_exp.2 hLlog
    have h2 : (2 : ℝ) ^ (L - 1) ≤ Real.exp ((L : ℝ) - 1) := by
      have : ((L - 1 : ℕ) : ℝ) = (L : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
      rw [← this, ← Real.exp_one_pow]
      refine pow_le_pow_left₀ (by norm_num) ?_ _
      have := Real.add_one_le_exp 1; linarith
    have : (2 : ℝ) ^ L = 2 * 2 ^ (L - 1) := by
      rw [← pow_succ']; congr 1; omega
    linarith
  -- `4 M < s`
  have h4M : 4 * L ^ 12 < s := by
    have : (4 : ℝ) * ((L ^ 12 : ℕ) : ℝ) < s := by push_cast; linarith
    exact_mod_cast this
  -- the auxiliary primes
  have hkcount : L ^ 10 ≤ (primesIoc (L ^ 12) (4 * L ^ 12)).card := by
    have hlogM : Real.log ((L ^ 12 : ℕ) : ℝ) = 12 * Real.log L := by
      push_cast; rw [Real.log_pow]; push_cast; ring
    have hlogLpos : 0 < Real.log L := Real.log_pos (by linarith)
    have hlogLle : Real.log L ≤ L := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < L by linarith); linarith
    have : ((L ^ 10 : ℕ) : ℝ) ≤ c₀ * ((L ^ 12 : ℕ) : ℝ) / Real.log ((L ^ 12 : ℕ) : ℝ) := by
      rw [hlogM, le_div_iff₀ (by positivity)]
      push_cast
      have hL10 : (0 : ℝ) < (L : ℝ) ^ 10 := by positivity
      have : (L : ℝ) ^ 10 * (12 * Real.log L) ≤ (L : ℝ) ^ 10 * (c₀ * L * L) := by
        refine mul_le_mul_of_nonneg_left ?_ hL10.le
        nlinarith
      calc (L : ℝ) ^ 10 * (12 * Real.log L) ≤ (L : ℝ) ^ 10 * (c₀ * L * L) := this
        _ = c₀ * (L : ℝ) ^ 12 := by ring
    exact_mod_cast this.trans hcount
  obtain ⟨P, hPsub, hPcard⟩ := Finset.exists_subset_card_eq hkcount
  have hP : ∀ b ∈ P, b.Prime ∧ L ^ 12 < b ∧ b ≤ 4 * L ^ 12 ∧ b < s := by
    intro b hb
    have := hPsub hb
    simp only [primesIoc, Finset.mem_filter, Finset.mem_Ioc] at this
    exact ⟨this.2, this.1.1, this.1.2, by omega⟩
  refine ⟨P, hPcard, hP, fun a => ?_⟩
  refine exists_subset_sum_of_prod_le hs.two_le P _ (fun t ht => ?_) a
  -- the bad count
  have hbad := card_bad_le hs t ht P (M := L ^ 12) (L := L) (J := 4 * L ^ 8) (c := L)
    (fun b hb => ⟨(hP b hb).1, (hP b hb).2.1.le, (hP b hb).2.2.1, (hP b hb).2.2.2⟩)
    (by omega) (by ring_nf; omega) (by
      have hs3n : s < 3 ^ L := by exact_mod_cast hs3
      have hL2 : 2 ≤ L := by omega
      have h3L : 3 ^ L ≤ (L ^ 12) ^ L := by
        rw [← pow_mul]
        calc 3 ^ L ≤ L ^ L := Nat.pow_le_pow_left (by omega) L
          _ ≤ L ^ (12 * L) := Nat.pow_le_pow_right (by omega) (by omega)
      have hJ : 4 * L ^ 8 + 1 ≤ L ^ 12 := by
        have : L ^ 12 = L ^ 4 * L ^ 8 := by ring
        have h16 : 16 ≤ L ^ 4 := by
          calc 16 = 2 ^ 4 := by norm_num
            _ ≤ L ^ 4 := Nat.pow_le_pow_left hL2 4
        have : 0 < L ^ 8 := by positivity
        nlinarith
      calc (4 * L ^ 8 + 1) * s < (4 * L ^ 8 + 1) * 3 ^ L :=
            Nat.mul_lt_mul_of_pos_left hs3n (by omega)
        _ ≤ L ^ 12 * (L ^ 12) ^ L := Nat.mul_le_mul hJ h3L
        _ = (L ^ 12) ^ (L + 1) := by ring)
  set Gd := P.filter fun b : ℕ => (s : ℝ) < (L : ℝ) ^ 4 *
    (min (t * ((b : ℕ) : ZMod s)⁻¹).val (s - (t * ((b : ℕ) : ZMod s)⁻¹).val) : ℕ)
  set Bd := P.filter fun b : ℕ => L ^ 4 * min (t * (b : ZMod s)⁻¹).val
    (s - (t * (b : ZMod s)⁻¹).val) ≤ s
  have hfilt : Bd = P.filter fun b : ℕ => ¬ ((s : ℝ) < (L : ℝ) ^ 4 *
      (min (t * ((b : ℕ) : ZMod s)⁻¹).val (s - (t * ((b : ℕ) : ZMod s)⁻¹).val) : ℕ)) :=
    Finset.filter_congr fun b _ => by
      rw [not_lt]; constructor <;> intro h <;> exact_mod_cast h
  have hGB : #Gd + #Bd = #P := by
    rw [hfilt]; exact Finset.card_filter_add_card_filter_not _
  set g := L ^ 10 - (2 * (4 * L ^ 8) + 1) * L with hgdef
  have hg : g ≤ #Gd := by
    have hB : #Bd ≤ (2 * (4 * L ^ 8) + 1) * L := hbad
    rw [hPcard] at hGB
    rw [hgdef]
    generalize (2 * (4 * L ^ 8) + 1) * L = X at *
    generalize L ^ 10 = Y at *
    omega
  have hL8 : (2 : ℝ) ≤ (L : ℝ) ^ 8 := by
    have : (2 : ℝ) ≤ L := by linarith
    calc (2 : ℝ) ≤ L := this
      _ ≤ (L : ℝ) ^ 8 := le_self_pow₀ (by linarith) (by norm_num)
  have hprod := norm_prod_le P (fun b => t * ((b : ℕ) : ZMod s)⁻¹) hL8 g hg
  refine hprod.trans ?_
  rw [hPcard]
  -- `(1 − 2/L⁸)^g ≤ exp(−2g/L⁸) ≤ exp(−L²) ≤ 1/s`
  have hq0 : 0 ≤ 1 - 2 / (L : ℝ) ^ 8 := by
    have : 2 / (L : ℝ) ^ 8 ≤ 1 := by rw [div_le_one (by linarith)]; exact hL8
    linarith
  have hexp : (1 - 2 / (L : ℝ) ^ 8) ^ g ≤ Real.exp (-(2 / (L : ℝ) ^ 8) * g) := by
    calc (1 - 2 / (L : ℝ) ^ 8) ^ g ≤ (Real.exp (-(2 / (L : ℝ) ^ 8))) ^ g :=
          pow_le_pow_left₀ hq0 (by linarith [Real.add_one_le_exp (-(2 / (L : ℝ) ^ 8))]) g
      _ = Real.exp (-(2 / (L : ℝ) ^ 8) * g) := by
          rw [← Real.exp_nat_mul]; congr 1; ring
  have hg2 : (L : ℝ) ^ 10 ≤ 2 * (g : ℝ) := by
    have hle : (2 * (4 * L ^ 8) + 1) * L ≤ L ^ 10 := by
      have : (2 * (4 * L ^ 8) + 1) * L ≤ 9 * L ^ 9 := by
        have : 1 ≤ L ^ 8 := Nat.one_le_pow _ _ (by omega)
        nlinarith
      have : 9 * L ^ 9 ≤ L ^ 10 := by
        have : L ^ 10 = L * L ^ 9 := by ring
        rw [this]; exact Nat.mul_le_mul_right _ (by omega)
      omega
    have h2g : L ^ 10 ≤ 2 * g := by
      have : 2 * ((2 * (4 * L ^ 8) + 1) * L) ≤ L ^ 10 := by
        have : 2 * ((2 * (4 * L ^ 8) + 1) * L) ≤ 18 * L ^ 9 := by
          have : 1 ≤ L ^ 8 := Nat.one_le_pow _ _ (by omega)
          nlinarith
        have : 18 * L ^ 9 ≤ L ^ 10 := by
          have : L ^ 10 = L * L ^ 9 := by ring
          rw [this]; exact Nat.mul_le_mul_right _ (by omega)
        omega
      omega
    exact_mod_cast h2g
  have hexp2 : Real.exp (-(2 / (L : ℝ) ^ 8) * g) ≤ Real.exp (-(L : ℝ)) := by
    apply Real.exp_le_exp.2
    have hL8pos : (0 : ℝ) < (L : ℝ) ^ 8 := by positivity
    have : (L : ℝ) ≤ 2 * (g : ℝ) / (L : ℝ) ^ 8 := by
      rw [le_div_iff₀ hL8pos]
      calc (L : ℝ) * (L : ℝ) ^ 8 ≤ (L : ℝ) ^ 10 := by
            have : (L : ℝ) * (L : ℝ) ^ 8 = (L : ℝ) ^ 9 := by ring
            rw [this]
            exact pow_le_pow_right₀ (by linarith) (by norm_num)
        _ ≤ 2 * (g : ℝ) := hg2
    have e : -(2 / (L : ℝ) ^ 8) * (g : ℝ) = -(2 * (g : ℝ) / (L : ℝ) ^ 8) := by ring
    rw [e]; linarith
  have hexp3 : Real.exp (-(L : ℝ)) ≤ 1 / s := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le hspos hsexp.le
  have h2pos : (0 : ℝ) ≤ 2 ^ (L ^ 10) := by positivity
  calc (2 : ℝ) ^ (L ^ 10) * (1 - 2 / (L : ℝ) ^ 8) ^ g ≤ 2 ^ (L ^ 10) * (1 / s) :=
        mul_le_mul_of_nonneg_left (hexp.trans (hexp2.trans hexp3)) h2pos
    _ = 2 ^ (L ^ 10) / s := by ring

/-- **Lemma 2.1′.** `t ↦ C (1 + |log t|)¹²` is a cover function for a suitable constant
`C ≥ 1`. Auxiliary primes in `(M, 4M]` are counted with `PrimeCountProp` (Chebyshev). -/
theorem baseCover_prop (hpc : PrimeCountProp) : BaseCoverProp := by
  obtain ⟨c₀, hc₀, hev⟩ := hpc
  obtain ⟨L₀, hL₀⟩ := Filter.eventually_atTop.1 (eventually_params hc₀ hev)
  refine ⟨4 + Real.exp L₀, by linarith [Real.exp_pos (L₀ : ℝ)], ?_, ?_, ?_⟩
  · intro x y hx hxy
    dsimp only
    have hlx : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
    have hly : Real.log x ≤ Real.log y := Real.log_le_log (by linarith) hxy
    rw [abs_of_nonneg hlx, abs_of_nonneg (hlx.trans hly)]
    have : (0 : ℝ) ≤ 4 + Real.exp L₀ := by positivity
    gcongr
  · intro x
    have : (1 : ℝ) ≤ (1 + |Real.log x|) ^ 12 := one_le_pow₀ (by linarith [abs_nonneg (Real.log x)])
    have h1 : (1 : ℝ) ≤ 4 + Real.exp L₀ := by linarith [Real.exp_pos (L₀ : ℝ)]
    nlinarith
  · intro s hs h
    have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs.one_lt.le
    have hspos : (0 : ℝ) < s := by linarith
    have hlog0 : 0 ≤ Real.log s := Real.log_nonneg hs1
    have hX1 : (1 : ℝ) ≤ (1 + |Real.log s|) ^ 12 :=
      one_le_pow₀ (by linarith [abs_nonneg (Real.log s)])
    obtain ⟨L, hL⟩ : ∃ L, L = ⌊Real.log s⌋₊ + 1 := ⟨_, rfl⟩
    by_cases hbig : L₀ ≤ L
    · obtain ⟨hL18, hc₀L, h2L, hcount⟩ := hL₀ L hbig
      obtain ⟨P, hPcard, hP, hcov⟩ := lemma_2_1 hs hL hL18 hc₀L h2L hcount
      obtain ⟨B, hBP, hBsum⟩ := hcov h
      have hLr : (L : ℝ) ≤ 1 + |Real.log s| := by
        rw [hL, abs_of_nonneg hlog0]; push_cast
        linarith [Nat.floor_le hlog0]
      have hL1 : (1 : ℝ) ≤ L := by
        have : 1 ≤ L := by omega
        exact_mod_cast this
      refine ⟨B, fun b hb => ?_, hBsum, ?_⟩
      · obtain ⟨hbp, hMb, hb4, hbs⟩ := hP b (hBP hb)
        refine ⟨hbp.one_lt.le, ?_, fun hd => absurd (Nat.le_of_dvd hbp.pos hd) (by omega)⟩
        have hb4r : (b : ℝ) ≤ 4 * (L : ℝ) ^ 12 := by exact_mod_cast hb4
        have : (L : ℝ) ^ 12 ≤ (1 + |Real.log s|) ^ 12 :=
          pow_le_pow_left₀ (by linarith) hLr 12
        calc (b : ℝ) ≤ 4 * (L : ℝ) ^ 12 := hb4r
          _ ≤ 4 * (1 + |Real.log s|) ^ 12 := by linarith
          _ ≤ (4 + Real.exp L₀) * (1 + |Real.log s|) ^ 12 :=
              mul_le_mul_of_nonneg_right (by linarith [Real.exp_pos (L₀ : ℝ)]) (by linarith)
      · have hM : (0 : ℝ) < (L : ℝ) ^ 12 := by positivity
        calc ∑ b ∈ B, (1 : ℝ) / b ≤ ∑ _b ∈ B, 1 / (L : ℝ) ^ 12 := by
              refine Finset.sum_le_sum fun b hb => ?_
              have := (hP b (hBP hb)).2.1
              have hbr : (L : ℝ) ^ 12 ≤ b := by exact_mod_cast this.le
              exact one_div_le_one_div_of_le hM hbr
          _ = #B / (L : ℝ) ^ 12 := by rw [Finset.sum_const, nsmul_eq_mul]; ring
          _ ≤ (L : ℝ) ^ 10 / (L : ℝ) ^ 12 := by
              have : (#B : ℝ) ≤ (L : ℝ) ^ 10 := by
                have := Finset.card_le_card hBP
                rw [hPcard] at this; exact_mod_cast this
              exact div_le_div_of_nonneg_right this hM.le
          _ ≤ 1 := by
              rw [div_le_one hM]
              exact pow_le_pow_right₀ hL1 (by norm_num)
    · obtain ⟨B, hB, hBsum, hBle⟩ := trivial_cover hs h
      refine ⟨B, fun b hb => ⟨(hB b hb).1, ?_, (hB b hb).2.2⟩, hBsum, hBle⟩
      have hsL : Real.log s < L₀ := by
        have := Nat.lt_floor_add_one (Real.log s)
        have h2 : (L : ℝ) ≤ (L₀ : ℝ) := by exact_mod_cast (by omega : L ≤ L₀)
        rw [hL] at h2; push_cast at h2; linarith
      have hsE : (s : ℝ) < Real.exp L₀ := by
        rw [← Real.exp_log hspos]; exact Real.exp_lt_exp.2 hsL
      have hbs : (b : ℝ) < s := by exact_mod_cast (hB b hb).2.1
      calc (b : ℝ) ≤ 4 + Real.exp L₀ := by linarith
        _ = (4 + Real.exp L₀) * 1 := by ring
        _ ≤ (4 + Real.exp L₀) * (1 + |Real.log s|) ^ 12 :=
            mul_le_mul_of_nonneg_left hX1 (by linarith [Real.exp_pos (L₀ : ℝ)])

end HarmonicDigitSumsGaussianEdgeAndThreshold
