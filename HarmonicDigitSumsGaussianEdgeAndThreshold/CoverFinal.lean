/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import HarmonicDigitSumsGaussianEdgeAndThreshold.CoverRound

/-!
# Part I: Theorem 2.6 (short cover) and Corollary 2.7

Two rounds of Lemma 2.5, starting from the cover function of Lemma 2.1′
(`BaseCoverProp`, height `C (1 + |log t|)^12`). Each round needs condition (2.2),
`Ψ(q)(√q + 2) < q` for large `q`, which holds for every height bounded by a power of
`1 + log q` (`h22_of_polylog`). After the first iteration the height is
`Φ₁(t) = p₁ + 3 y_t Ψ₀(y_t) ≤ A (1 + log t)^13`. The second iteration gives, for every prime `p ≥ p₂`,
sets `B` with elements at most `3 y_p Φ₁(y_p)`. For primes `p ≥ P`, with a sufficiently large
threshold `P ≥ p₂` satisfying `log log log P ≥ 1`, this bound is at most
`C₀ log p · log log p · (log log log p)^12` (`round_two_height_le`). Corollary 2.7 then holds for all primes `p ≤ n` with the height
`C · l · u · (log u)^12 = C · Fbase n`, the small primes being covered by `∅` or a
singleton.
-/

@[expose] public section

namespace HarmonicDigitSumsGaussianEdgeAndThreshold

open Finset Filter Topology Asymptotics

/-- Condition (2.2) for every height bounded by `A (1 + log t)^k` on `[2, ∞)`: since
`(log q)^k = o(q^{1/4})`, `Ψ(q)(√q + 2) ≤ q^{3/4}/2 < q` for large `q`. -/
theorem h22_of_polylog {Ψ : ℝ → ℝ} (A : ℝ) (k : ℕ)
    (hΨ : ∀ t : ℝ, 2 ≤ t → Ψ t ≤ A * (1 + Real.log t) ^ k) :
    ∃ J₁ : ℝ, ∀ q : ℝ, J₁ < q → Ψ q * (Real.sqrt q + 2) < q := by
  set A' := |A| + 1 with hA'
  have hA'pos : 0 < A' := by positivity
  set δ := 1 / (6 * A' * 2 ^ k) with hδ
  have hδpos : 0 < δ := by positivity
  have hev := (isLittleO_log_rpow_rpow_atTop (k : ℝ) (show (0 : ℝ) < 1 / 4 by norm_num)).bound
    hδpos
  obtain ⟨a, ha⟩ := Filter.eventually_atTop.1
    (hev.and ((Real.tendsto_log_atTop.eventually_ge_atTop 1).and (eventually_ge_atTop 2)))
  refine ⟨a, fun q hq => ?_⟩
  obtain ⟨h1, hlog1, hq2⟩ := ha q hq.le
  have hq0 : 0 < q := by linarith
  have hlog0 : 0 ≤ Real.log q := by linarith
  rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.rpow_natCast, abs_of_nonneg (by positivity),
    abs_of_pos (Real.rpow_pos_of_pos hq0 _)] at h1
  have hsq : 0 < Real.sqrt q := Real.sqrt_pos.2 hq0
  have hsq1 : 1 ≤ Real.sqrt q := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by linarith)
  have hΨq := hΨ q hq2
  -- `Ψ q ≤ q^{1/4} / 6`
  have hb1 : Ψ q ≤ q ^ (1 / 4 : ℝ) / 6 := by
    have e1 : A * (1 + Real.log q) ^ k ≤ A' * (1 + Real.log q) ^ k :=
      mul_le_mul_of_nonneg_right (by rw [hA']; linarith [le_abs_self A]) (by positivity)
    have e2 : (1 + Real.log q) ^ k ≤ (2 * Real.log q) ^ k :=
      pow_le_pow_left₀ (by linarith) (by linarith) k
    have e3 : (2 * Real.log q) ^ k = 2 ^ k * Real.log q ^ k := mul_pow _ _ _
    have e4 : A' * (2 ^ k * Real.log q ^ k) ≤ A' * (2 ^ k * (δ * q ^ (1 / 4 : ℝ))) := by
      gcongr
    have e5 : A' * (2 ^ k * (δ * q ^ (1 / 4 : ℝ))) = q ^ (1 / 4 : ℝ) / 6 := by
      rw [hδ]; field_simp
    calc Ψ q ≤ A * (1 + Real.log q) ^ k := hΨq
      _ ≤ A' * (1 + Real.log q) ^ k := e1
      _ ≤ A' * (2 ^ k * Real.log q ^ k) := by
          rw [← e3]; exact mul_le_mul_of_nonneg_left e2 hA'pos.le
      _ ≤ _ := e4
      _ = _ := e5
  have h34 : q ^ (1 / 4 : ℝ) * Real.sqrt q ≤ q := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hq0]
    calc q ^ (1 / 4 + 1 / 2 : ℝ) ≤ q ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ = q := Real.rpow_one q
  have hpos : 0 < q ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hq0 _
  rcases le_or_gt (Ψ q) 0 with hneg | hposΨ
  · have : Ψ q * (Real.sqrt q + 2) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hneg (by positivity)
    linarith
  · calc Ψ q * (Real.sqrt q + 2) ≤ (q ^ (1 / 4 : ℝ) / 6) * (3 * Real.sqrt q) :=
          mul_le_mul hb1 (by linarith) (by positivity) (by positivity)
      _ = (q ^ (1 / 4 : ℝ) * Real.sqrt q) / 2 := by ring
      _ ≤ q / 2 := by linarith
      _ < q := by linarith

/-- The base height `Ψ₀(t) = C (1 + |log t|)^12` of Lemma 2.1′. -/
noncomputable def Psi0 (C : ℝ) (t : ℝ) : ℝ := C * (1 + |Real.log t|) ^ 12

/-- The height after the first iteration: `Φ₁(t) = p₁ + 3 y_t Ψ₀(y_t)`. -/
noncomputable def Phi1 (C : ℝ) (p₁ : ℕ) (t : ℝ) : ℝ := (p₁ : ℝ) + 3 * ylog t * Psi0 C (ylog t)

/-- `y_t ≤ 4 log t + 1` and `1 ≤ y_t` for `t ≥ 2`. -/
theorem ylog_bounds {t : ℝ} (ht : 2 ≤ t) : (1 : ℝ) ≤ ylog t ∧ (ylog t : ℝ) ≤ 4 * Real.log t + 1 := by
  have hlog : 0 < Real.log t := Real.log_pos (by linarith)
  refine ⟨?_, (Nat.ceil_lt_add_one (by positivity)).le⟩
  have : 0 < ylog t := Nat.ceil_pos.2 (by positivity)
  exact_mod_cast this

/-- The first iteration gives a height `Φ₁(t) ≤ (p₁ + 12·4^12 C) (1 + log t)^13` (Theorem 2.6, (2.4),
in the cruder form needed for (2.2) in the second iteration). -/
theorem Phi1_le_polylog {C : ℝ} (hC : 1 ≤ C) (p₁ : ℕ) {t : ℝ} (ht : 2 ≤ t) :
    Phi1 C p₁ t ≤ ((p₁ : ℝ) + 12 * 4 ^ 12 * C) * (1 + Real.log t) ^ 13 := by
  obtain ⟨hy1, hy2⟩ := ylog_bounds ht
  set y := (ylog t : ℝ) with hy
  set L := Real.log t with hL
  have hL0 : 0 ≤ L := Real.log_nonneg (by linarith)
  have hlogy : |Real.log y| ≤ y := by
    rw [abs_of_nonneg (Real.log_nonneg hy1)]
    linarith [Real.log_le_sub_one_of_pos (show 0 < y by linarith)]
  have hy4 : 1 + y ≤ 4 * (1 + L) := by linarith
  have hP : Psi0 C y ≤ C * (4 * (1 + L)) ^ 12 := by
    unfold Psi0
    gcongr
    linarith
  have h1 : 1 ≤ (1 + L) ^ 13 := one_le_pow₀ (by linarith)
  have h2 : 3 * y * Psi0 C y ≤ 12 * 4 ^ 12 * C * (1 + L) ^ 13 := by
    have hP0 : 0 ≤ Psi0 C y := by unfold Psi0; positivity
    calc 3 * y * Psi0 C y ≤ 3 * (4 * (1 + L)) * (C * (4 * (1 + L)) ^ 12) :=
          mul_le_mul (by linarith) hP hP0 (by positivity)
      _ = 12 * 4 ^ 12 * C * (1 + L) ^ 13 := by ring
  unfold Phi1
  rw [← hy]
  have : (p₁ : ℝ) ≤ p₁ * (1 + L) ^ 13 := le_mul_of_one_le_right (Nat.cast_nonneg _) h1
  nlinarith

/-- `log 5 < 2` and `log 13 < 3` (from `e > 2.718`), used in the bound of the second iteration. -/
theorem log_five_lt_two : Real.log 5 < 2 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have := Real.exp_one_gt_d9
  have h : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
  rw [h]; nlinarith

theorem log_thirteen_lt_three : Real.log 13 < 3 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have := Real.exp_one_gt_d9
  have h : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
  have h2 : (2.7182818283 : ℝ) ^ 3 < Real.exp 1 ^ 3 := by gcongr
  rw [h]; linarith [show (13 : ℝ) < 2.7182818283 ^ 3 by norm_num]

/-- The bound on the elements of `B` in the second iteration, the estimate just before (2.5) in
the proof of Theorem 2.6: for `C ≥ 1`, `t ≥ 3` and `L₁ = log t`, `L₂ = log L₁`, `L₃ = log L₂`
all at least `1`, `3 y_t Φ₁(y_t) ≤ 15 (p₁ + 39·5^12 C) · L₁ L₂ L₃^12`. -/
theorem round_two_height_le {C : ℝ} (hC : 1 ≤ C) (p₁ : ℕ) {t : ℝ} (ht : 3 ≤ t)
    (hL1 : 1 ≤ Real.log t) (hL2 : 1 ≤ Real.log (Real.log t))
    (hL3 : 1 ≤ Real.log (Real.log (Real.log t))) :
    3 * (ylog t : ℝ) * Phi1 C p₁ (ylog t) ≤
      15 * ((p₁ : ℝ) + 39 * 5 ^ 12 * C) *
        (Real.log t * Real.log (Real.log t) * Real.log (Real.log (Real.log t)) ^ 12) := by
  set L1 := Real.log t with hL1d
  set L2 := Real.log L1 with hL2d
  set L3 := Real.log L2 with hL3d
  obtain ⟨hy1, hy2⟩ := ylog_bounds (show 2 ≤ t by linarith)
  have hy4 : 4 * L1 ≤ (ylog t : ℝ) := Nat.le_ceil _
  set y := (ylog t : ℝ) with hy
  have hy5 : y ≤ 5 * L1 := by linarith
  obtain ⟨hy'1, hy'2⟩ := ylog_bounds (show 2 ≤ y by linarith)
  set y' := (ylog y : ℝ) with hy'
  have hlogy : Real.log y < 2 + L2 := by
    have h1 : Real.log y ≤ Real.log (5 * L1) := Real.log_le_log (by linarith) hy5
    rw [Real.log_mul (by norm_num) (by linarith)] at h1
    linarith [log_five_lt_two]
  have hy'13 : y' ≤ 13 * L2 := by linarith
  have hlogy' : Real.log y' < 3 + L3 := by
    have h1 : Real.log y' ≤ Real.log (13 * L2) := Real.log_le_log (by linarith) hy'13
    rw [Real.log_mul (by norm_num) (by linarith)] at h1
    linarith [log_thirteen_lt_three]
  have hlogy'0 : 0 ≤ Real.log y' := Real.log_nonneg hy'1
  have hP : Psi0 C y' ≤ C * 5 ^ 12 * L3 ^ 12 := by
    unfold Psi0
    rw [abs_of_nonneg hlogy'0, show C * 5 ^ 12 * L3 ^ 12 = C * (5 * L3) ^ 12 by ring]
    gcongr
    linarith
  have hP0 : 0 ≤ Psi0 C y' := by unfold Psi0; positivity
  have hL23 : 1 ≤ L2 * L3 ^ 12 := one_le_mul_of_one_le_of_one_le hL2 (one_le_pow₀ hL3)
  have hΦ : Phi1 C p₁ y ≤ ((p₁ : ℝ) + 39 * 5 ^ 12 * C) * (L2 * L3 ^ 12) := by
    unfold Phi1
    rw [← hy']
    have h1 : 3 * y' * Psi0 C y' ≤ 3 * (13 * L2) * (C * 5 ^ 12 * L3 ^ 12) :=
      mul_le_mul (by linarith) hP hP0 (by positivity)
    have h2 : (p₁ : ℝ) ≤ p₁ * (L2 * L3 ^ 12) := le_mul_of_one_le_right (Nat.cast_nonneg _) hL23
    nlinarith
  have hΦ0 : 0 ≤ Phi1 C p₁ y := by unfold Phi1; positivity
  calc 3 * y * Phi1 C p₁ y ≤ 3 * (5 * L1) * (((p₁ : ℝ) + 39 * 5 ^ 12 * C) * (L2 * L3 ^ 12)) :=
        mul_le_mul (by linarith) hΦ hΦ0 (by positivity)
    _ = _ := by ring

/-- `G(t) = log t · log log t · (log log log t)^12`, the height of Theorem 2.6 (2.5). -/
noncomputable def Gh (t : ℝ) : ℝ :=
  Real.log t * Real.log (Real.log t) * Real.log (Real.log (Real.log t)) ^ 12

theorem Fbase_eq_Gh (n : ℕ) : Fbase n = Gh n := rfl

/-- `G` is nondecreasing beyond the point where `log log log t ≥ 1` (Corollary 2.7: the
height at `p ≤ n` is at most the height at `n`). -/
theorem Gh_mono {s t : ℝ} (hs : 3 ≤ s) (hst : s ≤ t) (hL2 : 1 ≤ Real.log (Real.log s))
    (hL3 : 1 ≤ Real.log (Real.log (Real.log s))) : Gh s ≤ Gh t := by
  have hl3 : 1 < Real.log 3 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]; have := Real.exp_one_lt_d9; linarith
  have hL1s : 1 ≤ Real.log s := by
    have := Real.log_le_log (by norm_num) hs; linarith
  have h1 : Real.log s ≤ Real.log t := Real.log_le_log (by linarith) hst
  have h2 : Real.log (Real.log s) ≤ Real.log (Real.log t) := Real.log_le_log (by linarith) h1
  have h3 : Real.log (Real.log (Real.log s)) ≤ Real.log (Real.log (Real.log t)) :=
    Real.log_le_log (by linarith) h2
  unfold Gh
  exact mul_le_mul (mul_le_mul h1 h2 (by linarith) (by linarith))
    (pow_le_pow_left₀ (by linarith) h3 12) (by positivity)
    (mul_nonneg (by linarith) (by linarith))

/-- `log log t → ∞` and `log log log t → ∞` along the naturals. -/
theorem tendsto_log_log_nat : Tendsto (fun n : ℕ => Real.log (Real.log n)) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_log_nat

theorem tendsto_log_log_log_nat :
    Tendsto (fun n : ℕ => Real.log (Real.log (Real.log n))) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_log_log_nat

/-- **Theorem 2.6 (short cover).** From the cover function of Lemma 2.1′, two rounds of
Lemma 2.5 give a constant `C₀ > 0` and a threshold `P` such that for every prime `p ≥ P`
and every residue `h` modulo `p` there is a set `B` of integers `1 ≤ b < p` with
`b ≤ C₀ · log p · log log p · (log log log p)^12`, `∑_{b ∈ B} b⁻¹ ≡ h (mod p)` and real sum
`≤ 1/2`. Beyond `P` also `3 ≤ t`, `log log t ≥ 1` and `log log log t ≥ 1`. -/
theorem short_cover (hb : BaseCoverProp) (hpi : PiUpperProp) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∃ P : ℕ,
      (∀ t : ℕ, P ≤ t → (3 : ℝ) ≤ t ∧ 1 ≤ Real.log (Real.log t) ∧
        1 ≤ Real.log (Real.log (Real.log t))) ∧
      ∀ p : ℕ, p.Prime → P ≤ p → ∀ h : ZMod p, ∃ B : Finset ℕ,
        (∀ b ∈ B, 1 ≤ b ∧ b < p ∧ (b : ℝ) ≤ C₀ * Gh p) ∧
        ∑ b ∈ B, ((b : ℕ) : ZMod p)⁻¹ = h ∧ ∑ b ∈ B, (1 : ℝ) / b ≤ 1 / 2 := by
  obtain ⟨C, hC1, hΨ0⟩ := hb
  have hΨ0' : IsCoverFn (Psi0 C) := hΨ0
  have h22₀ := h22_of_polylog (Ψ := Psi0 C) C 12 fun t ht => by
    unfold Psi0; rw [abs_of_nonneg (Real.log_nonneg (by linarith))]
  obtain ⟨p₁, -, hΦ1, -⟩ := round_cover hΨ0' h22₀.choose_spec hpi
  have hΦ1' : IsCoverFn (Phi1 C p₁) := hΦ1
  have h22₁ := h22_of_polylog (Ψ := Phi1 C p₁) _ 13 fun t ht => Phi1_le_polylog hC1 p₁ ht
  obtain ⟨p₂, -, -, strong⟩ := round_cover hΦ1' h22₁.choose_spec hpi
  set C₀ : ℝ := 15 * ((p₁ : ℝ) + 39 * 5 ^ 12 * C) with hC₀
  have hC₀pos : 0 < C₀ := by positivity
  have hev : ∀ᶠ t : ℕ in atTop, p₂ ≤ t ∧ (3 : ℝ) ≤ t ∧ 1 ≤ Real.log t ∧
      1 ≤ Real.log (Real.log t) ∧ 1 ≤ Real.log (Real.log (Real.log t)) ∧
      C₀ * Gh t < t := by
    filter_upwards [eventually_ge_atTop (max p₂ 3), tendsto_log_nat.eventually_ge_atTop 1,
      tendsto_log_log_nat.eventually_ge_atTop 1, tendsto_log_log_log_nat.eventually_ge_atTop 1,
      tendsto_natCast_atTop_atTop.eventually
        ((Real.isLittleO_pow_log_id_atTop (n := 14)).bound
          (show (0 : ℝ) < 1 / (2 * C₀) by positivity))] with t ht h1 h2 h3 h4
    have ht3 : (3 : ℝ) ≤ t := by exact_mod_cast (le_of_max_le_right ht)
    refine ⟨le_of_max_le_left ht, ht3, h1, h2, h3, ?_⟩
    have ht0 : (0 : ℝ) < t := by linarith
    rw [Real.norm_eq_abs, Real.norm_eq_abs, id, abs_of_pos ht0,
      abs_of_nonneg (by positivity)] at h4
    have hL2 : Real.log (Real.log t) ≤ Real.log t :=
      (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
    have hL3 : Real.log (Real.log (Real.log t)) ≤ Real.log t :=
      ((Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)).trans hL2
    have hG : Gh t ≤ Real.log t ^ 14 := by
      unfold Gh
      calc Real.log t * Real.log (Real.log t) * Real.log (Real.log (Real.log t)) ^ 12
          ≤ Real.log t * Real.log t * Real.log t ^ 12 :=
            mul_le_mul (mul_le_mul_of_nonneg_left hL2 (by linarith))
              (pow_le_pow_left₀ (by linarith) hL3 12) (by positivity) (by positivity)
        _ = Real.log t ^ 14 := by ring
    have : C₀ * Gh t ≤ C₀ * (1 / (2 * C₀) * t) := mul_le_mul_of_nonneg_left (hG.trans h4)
      hC₀pos.le
    rw [show C₀ * (1 / (2 * C₀) * (t : ℝ)) = t / 2 by field_simp] at this
    linarith
  obtain ⟨P, hP⟩ := Filter.eventually_atTop.1 hev
  refine ⟨C₀, hC₀pos, P, fun t ht => ⟨(hP t ht).2.1, (hP t ht).2.2.2.1, (hP t ht).2.2.2.2.1⟩,
    fun p hp hpP h => ?_⟩
  obtain ⟨hp₂, hp3, hL1, hL2, hL3, hGp⟩ := hP p hpP
  obtain ⟨B, hB, hBs, hBr⟩ := strong p hp hp₂ h
  refine ⟨B, fun b hb => ?_, hBs, hBr⟩
  have hbC : (b : ℝ) ≤ C₀ * Gh p :=
    (hB b hb).2.1.trans (round_two_height_le hC1 p₁ hp3 hL1 hL2 hL3)
  refine ⟨(hB b hb).1, ?_, hbC⟩
  exact_mod_cast (show (b : ℝ) < p by linarith)

/-- **Theorem 2.6 (short cover).** From the cover function of Lemma 2.1′, two rounds of
Lemma 2.5 give a constant `C₀ > 0` and a threshold `P` such that for every prime `p ≥ P`
and every residue `h` modulo `p` there is a set `B` of integers `1 ≤ b < p` with
`b ≤ C₀ · log p · log log p · (log log log p)^12`, `∑_{b ∈ B} b⁻¹ ≡ h (mod p)` and real sum
in `[1/4, 1/2]`, none divisible by `p`: Theorem 2.6 (1)–(3) in full. Beyond `P` also
`3 ≤ t`, `log log t ≥ 1` and `log log log t ≥ 1`. -/
theorem short_cover_full (hb : BaseCoverProp) (hpi : PiUpperProp) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∃ P : ℕ,
      (∀ t : ℕ, P ≤ t → (3 : ℝ) ≤ t ∧ 1 ≤ Real.log (Real.log t) ∧
        1 ≤ Real.log (Real.log (Real.log t))) ∧
      ∀ p : ℕ, p.Prime → P ≤ p → ∀ h : ZMod p, ∃ B : Finset ℕ,
        (∀ b ∈ B, 1 ≤ b ∧ b < p ∧ (b : ℝ) ≤ C₀ * Gh p ∧ ¬ p ∣ b) ∧
        ∑ b ∈ B, ((b : ℕ) : ZMod p)⁻¹ = h ∧ 1 / 4 ≤ ∑ b ∈ B, (1 : ℝ) / b ∧
        ∑ b ∈ B, (1 : ℝ) / b ≤ 1 / 2 := by
  obtain ⟨C, hC1, hΨ0⟩ := hb
  have hΨ0' : IsCoverFn (Psi0 C) := hΨ0
  have h22₀ := h22_of_polylog (Ψ := Psi0 C) C 12 fun t ht => by
    unfold Psi0; rw [abs_of_nonneg (Real.log_nonneg (by linarith))]
  obtain ⟨p₁, -, hΦ1, -⟩ := round_cover hΨ0' h22₀.choose_spec hpi
  have hΦ1' : IsCoverFn (Phi1 C p₁) := hΦ1
  have h22₁ := h22_of_polylog (Ψ := Phi1 C p₁) _ 13 fun t ht => Phi1_le_polylog hC1 p₁ ht
  obtain ⟨p₂, -, -, strong⟩ := round_cover_ge hΦ1' h22₁.choose_spec hpi
  set C₀ : ℝ := 15 * ((p₁ : ℝ) + 39 * 5 ^ 12 * C) with hC₀
  have hC₀pos : 0 < C₀ := by positivity
  have hev : ∀ᶠ t : ℕ in atTop, p₂ ≤ t ∧ (3 : ℝ) ≤ t ∧ 1 ≤ Real.log t ∧
      1 ≤ Real.log (Real.log t) ∧ 1 ≤ Real.log (Real.log (Real.log t)) ∧
      C₀ * Gh t < t := by
    filter_upwards [eventually_ge_atTop (max p₂ 3), tendsto_log_nat.eventually_ge_atTop 1,
      tendsto_log_log_nat.eventually_ge_atTop 1, tendsto_log_log_log_nat.eventually_ge_atTop 1,
      tendsto_natCast_atTop_atTop.eventually
        ((Real.isLittleO_pow_log_id_atTop (n := 14)).bound
          (show (0 : ℝ) < 1 / (2 * C₀) by positivity))] with t ht h1 h2 h3 h4
    have ht3 : (3 : ℝ) ≤ t := by exact_mod_cast (le_of_max_le_right ht)
    refine ⟨le_of_max_le_left ht, ht3, h1, h2, h3, ?_⟩
    have ht0 : (0 : ℝ) < t := by linarith
    rw [Real.norm_eq_abs, Real.norm_eq_abs, id, abs_of_pos ht0,
      abs_of_nonneg (by positivity)] at h4
    have hL2 : Real.log (Real.log t) ≤ Real.log t :=
      (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
    have hL3 : Real.log (Real.log (Real.log t)) ≤ Real.log t :=
      ((Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)).trans hL2
    have hG : Gh t ≤ Real.log t ^ 14 := by
      unfold Gh
      calc Real.log t * Real.log (Real.log t) * Real.log (Real.log (Real.log t)) ^ 12
          ≤ Real.log t * Real.log t * Real.log t ^ 12 :=
            mul_le_mul (mul_le_mul_of_nonneg_left hL2 (by linarith))
              (pow_le_pow_left₀ (by linarith) hL3 12) (by positivity) (by positivity)
        _ = Real.log t ^ 14 := by ring
    have : C₀ * Gh t ≤ C₀ * (1 / (2 * C₀) * t) := mul_le_mul_of_nonneg_left (hG.trans h4)
      hC₀pos.le
    rw [show C₀ * (1 / (2 * C₀) * (t : ℝ)) = t / 2 by field_simp] at this
    linarith
  obtain ⟨P, hP⟩ := Filter.eventually_atTop.1 hev
  refine ⟨C₀, hC₀pos, P, fun t ht => ⟨(hP t ht).2.1, (hP t ht).2.2.2.1, (hP t ht).2.2.2.2.1⟩,
    fun p hp hpP h => ?_⟩
  obtain ⟨hp₂, hp3, hL1, hL2, hL3, hGp⟩ := hP p hpP
  obtain ⟨B, hB, hBs, hBl, hBr⟩ := strong p hp hp₂ h
  refine ⟨B, fun b hb => ?_, hBs, hBl, hBr⟩
  have hbC : (b : ℝ) ≤ C₀ * Gh p :=
    (hB b hb).2.1.trans (round_two_height_le hC1 p₁ hp3 hL1 hL2 hL3)
  refine ⟨(hB b hb).1, ?_, hbC, (hB b hb).2.2⟩
  exact_mod_cast (show (b : ℝ) < p by linarith)

/-- **Corollary 2.7**, in the form `CoverProp`: for all large `n`, every residue modulo every
prime `p ≤ n` is `∑_{b ∈ B} b⁻¹` for a set `B ⊆ [1, p)` of integers at most
`C · l · u · (log u)^12` with real sum at most `1`. Primes below the threshold of
Theorem 2.6 are covered by `∅` or a singleton. -/
theorem cover_prop_of_base (hb : BaseCoverProp) (hpi : PiUpperProp) : CoverProp := by
  obtain ⟨C₀, hC₀, P, hPt, hP⟩ := short_cover hb hpi
  refine ⟨C₀ + 1, by linarith, ?_⟩
  filter_upwards [eventually_ge_atTop P, tendsto_log_nat.eventually_ge_atTop (P : ℝ)] with
    n hn hlogn p hp hpn h
  obtain ⟨hn3, hn2, hn3'⟩ := hPt n hn
  have hGn : Real.log n ≤ Gh n := by
    unfold Gh
    have h1 : 1 ≤ Real.log (Real.log n) * Real.log (Real.log (Real.log n)) ^ 12 :=
      one_le_mul_of_one_le_of_one_le hn2 (one_le_pow₀ hn3')
    have : 0 ≤ Real.log n := Real.log_nonneg (by linarith)
    nlinarith
  have hG0 : 0 ≤ Gh n := (Real.log_nonneg (by linarith)).trans hGn
  rw [Fbase_eq_Gh]
  by_cases hpP : P ≤ p
  · obtain ⟨B, hB, hBs, hBr⟩ := hP p hp hpP h
    refine ⟨B, fun b hb => ⟨(hB b hb).1, (hB b hb).2.1, ?_⟩, hBs, by linarith⟩
    obtain ⟨hp3, hp2, hp3'⟩ := hPt p hpP
    have hmono := Gh_mono hp3 (Nat.cast_le.2 hpn) hp2 hp3'
    have := (hB b hb).2.2
    nlinarith
  · obtain ⟨B, hB, hBs, hBr⟩ := trivial_coverG hp h
    refine ⟨B, fun b hb => ⟨(hB b hb).1, (hB b hb).2, ?_⟩, hBs, hBr⟩
    have : (b : ℝ) ≤ P := by exact_mod_cast (show b ≤ P by have := (hB b hb).2; omega)
    nlinarith

end HarmonicDigitSumsGaussianEdgeAndThreshold
