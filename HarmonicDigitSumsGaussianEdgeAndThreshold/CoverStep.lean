/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import HarmonicDigitSumsGaussianEdgeAndThreshold.CoverGrid

/-!
# Part I: the adaptive grid (Lemma 2.4), the descent through the levels

For a top height `y` and a bottom `J`, the prime powers `q = s^a ∈ (J, y]` are treated in
decreasing order. The residual is `N / K_q` with an integer numerator `N`. At `q` a cover
`B` modulo `s` of the residue `t_q · (qρ)` is subtracted as `∑_{b ∈ B} 1/(q t_q b)`; the new
numerator is divisible by `s`, so the residual becomes a numerator over `K_{q-1} = K_q / s`.
The descent `grid_descent` is an induction on `m` from `J` up to `y`. It assumes a cover
function `Ψ` with `Ψ(q)(√q + 2) < q` for every real `q > J₁`, where `J₁ ≤ J`, and
`K_J ≤ y`. Under these assumptions, for `J ≤ m ≤ y`, every residual `N / K_m` in
`[budget y J m, 1)` is a sum of distinct unit fractions with denominators dividing `K_m`
and at most `3 y Ψ(y)`. Here `budget y J m` is the largest total that the levels in
`(J, m]` can subtract.
-/

@[expose] public section

namespace HarmonicDigitSumsGaussianEdgeAndThreshold

open Finset

/-- `τ_q = min(√q, y/q)` (Lemma 2.4, the step at `q`). -/
noncomputable def tauq (y q : ℕ) : ℝ := min (Real.sqrt q) ((y : ℝ) / q)

/-- The multiplier `t_q`: the smaller of `⌈τ_q⌉, ⌈τ_q⌉ + 1` not divisible by the prime `s`
of `q = s^a` (here `s` is `q.minFac`). -/
noncomputable def tmul (y q : ℕ) : ℕ :=
  if q.minFac ∣ ⌈tauq y q⌉₊ then ⌈tauq y q⌉₊ + 1 else ⌈tauq y q⌉₊

/-- The most that the levels `q ∈ (J, m]` can subtract: `∑ 1/(q t_q)` over prime powers. -/
noncomputable def budget (y J m : ℕ) : ℝ :=
  ∑ k ∈ (Ioc J m).filter IsPrimePow, (1 : ℝ) / ((k : ℝ) * tmul y k)

theorem tauq_pos {y q : ℕ} (hq : 1 ≤ q) (hy : 1 ≤ y) : 0 < tauq y q :=
  lt_min (Real.sqrt_pos.2 (by exact_mod_cast hq)) (by positivity)

/-- `τ_q ≤ t_q`. -/
theorem le_tmul (y q : ℕ) : tauq y q ≤ tmul y q := by
  unfold tmul
  split_ifs
  · push_cast; linarith [Nat.le_ceil (tauq y q)]
  · exact Nat.le_ceil _

/-- `t_q < τ_q + 2`. -/
theorem tmul_lt (y q : ℕ) (hτ : 0 ≤ tauq y q) : (tmul y q : ℝ) < tauq y q + 2 := by
  have := Nat.ceil_lt_add_one hτ
  unfold tmul
  split_ifs
  · push_cast; linarith
  · linarith

/-- `s ∤ t_q` for the least prime factor `s` of `q ≥ 2`. -/
theorem not_dvd_tmul (y : ℕ) {q : ℕ} (hq : 2 ≤ q) : ¬ q.minFac ∣ tmul y q := by
  have hs := Nat.minFac_prime (show q ≠ 1 by omega)
  unfold tmul
  split_ifs with h
  · intro h'
    have := (Nat.dvd_add_right h).1 h'
    exact hs.one_lt.ne' (Nat.dvd_one.1 this)
  · exact h

/-- **Lemma 2.4, the descent.** Let `Ψ` be a cover function with `Ψ(q)(√q + 2) < q` for
`q > J₁` (condition (2.2)), and `J₁ ≤ J`, `K_J ≤ y`. For `J ≤ m ≤ y`, every `N / K_m` with
`budget y J m ≤ N / K_m < 1` is `∑_{d ∈ D} 1/d` over a set `D` of denominators that divide
`K_m` and are at most `3 y Ψ(y)`. The base `m = J` is Lemma 2.2; the step at a prime power
`m + 1 = s^a` is the step at `q` of the written proof. -/
theorem grid_descent {Ψ : ℝ → ℝ} (hΨ : IsCoverFn Ψ) {J₁ : ℝ}
    (h22 : ∀ q : ℝ, J₁ < q → Ψ q * (Real.sqrt q + 2) < q) {y J : ℕ} (hJ₁ : J₁ ≤ J)
    (hKJ : (Nat.lcmUpto J : ℝ) ≤ y) :
    ∀ m, J ≤ m → m ≤ y → ∀ N : ℤ, budget y J m ≤ N / Nat.lcmUpto m →
      (N : ℝ) / Nat.lcmUpto m < 1 →
      ∃ D : Finset ℕ, (∀ d ∈ D, d ∣ Nat.lcmUpto m ∧ (d : ℝ) ≤ 3 * y * Ψ y) ∧
        ∑ d ∈ D, (1 : ℝ) / d = N / Nat.lcmUpto m := by
  obtain ⟨hmono, hge1, hcov⟩ := hΨ
  intro m hm
  induction m, hm using Nat.le_induction with
  | base =>
    intro _ N hb hlt
    have hb0 : budget y J J = 0 := by simp [budget]
    have hK := Nat.lcmUpto_pos J
    have hKr : (0 : ℝ) < Nat.lcmUpto J := by exact_mod_cast hK
    rw [hb0, le_div_iff₀ hKr, zero_mul] at hb
    rw [div_lt_one hKr] at hlt
    have hN0 : 0 ≤ N := by exact_mod_cast hb
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hN0
    have hlt' : n < Nat.lcmUpto J := by
      have : ((n : ℤ) : ℝ) = (n : ℝ) := by push_cast; rfl
      rw [this] at hlt; exact_mod_cast hlt
    obtain ⟨D, hDd, hDs⟩ := mixed_radix J n hlt'
    refine ⟨D, fun d hd => ⟨hDd d hd, ?_⟩, by rw [hDs]; push_cast; rfl⟩
    have h1 : (d : ℝ) ≤ Nat.lcmUpto J := by exact_mod_cast Nat.le_of_dvd hK (hDd d hd)
    have h2 := hge1 y
    have h3 : (0 : ℝ) ≤ y := Nat.cast_nonneg _
    nlinarith
  | succ m hm ih =>
    intro hmy N hb hlt
    have ih' := ih (by omega)
    have hbud : budget y J (m + 1) = budget y J m +
        if IsPrimePow (m + 1) then (1 : ℝ) / (((m + 1 : ℕ) : ℝ) * tmul y (m + 1)) else 0 := by
      unfold budget
      rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_Ioc_succ_top hm]
    by_cases hpp : IsPrimePow (m + 1)
    · simp only [hpp, ↓reduceIte] at hbud
      obtain ⟨s, a, hs, ha, he⟩ := (isPrimePow_nat_iff _).1 hpp
      have hK := lcmUpto_succ_of_eq_pow hs ha he
      have hKm := Nat.lcmUpto_pos m
      have hsq : s ≤ m + 1 := he ▸ Nat.le_self_pow ha.ne' s
      have hq2 : 2 ≤ m + 1 := hs.two_le.trans hsq
      have hminFac : (m + 1).minFac = s := by rw [← he]; exact hs.pow_minFac ha.ne'
      have hy1 : 1 ≤ y := by omega
      have hτpos := tauq_pos (q := m + 1) (by omega) hy1
      have ht1 := le_tmul y (m + 1)
      have ht2 := tmul_lt y (m + 1) hτpos.le
      have hst : ¬ s ∣ tmul y (m + 1) := hminFac ▸ not_dvd_tmul y hq2
      have htpos : 1 ≤ tmul y (m + 1) := by
        have : (0 : ℝ) < tmul y (m + 1) := lt_of_lt_of_le hτpos ht1
        exact_mod_cast this
      set q := m + 1 with hq
      set t := tmul y q with ht
      set c := Nat.lcmUpto q / q with hc
      have hqK : q ∣ Nat.lcmUpto q := dvd_lcmUpto_of_le (by omega) le_rfl
      have hsc : ¬ s ∣ c := by
        have h0 := not_dvd_lcmUpto_div_pow hs he
        rw [he] at h0; exact h0
      have : Fact s.Prime := ⟨hs⟩
      have hc0 : (c : ZMod s) ≠ 0 := by rw [Ne, ZMod.natCast_eq_zero_iff]; exact hsc
      have ht0 : (t : ZMod s) ≠ 0 := by rw [Ne, ZMod.natCast_eq_zero_iff]; exact hst
      obtain ⟨B, hB, hBs, hBr⟩ :=
        hcov s hs ((t : ZMod s) * (N : ZMod s) * (c : ZMod s)⁻¹)
      have hs2 : (2 : ℝ) ≤ s := by exact_mod_cast hs.two_le
      have hΨsq : Ψ s ≤ Ψ q := hmono s q hs2 (by exact_mod_cast hsq)
      have hΨsy : Ψ s ≤ Ψ y := hmono s y hs2 (by exact_mod_cast hsq.trans hmy)
      have hJq : J₁ < (q : ℝ) := by
        have : (J : ℝ) < q := by exact_mod_cast (show J < q by omega)
        linarith
      have hτsq : tauq y q ≤ Real.sqrt q := min_le_left _ _
      have hτyq : tauq y q ≤ (y : ℝ) / q := min_le_right _ _
      have htb : ∀ b ∈ B, t * b < q := by
        intro b hb
        have hb' := hB b hb
        have h1 := h22 q hJq
        have hΨq := hge1 q
        have : (t : ℝ) * b < q := calc
          (t : ℝ) * b ≤ t * Ψ q :=
              mul_le_mul_of_nonneg_left (hb'.2.1.trans hΨsq) (Nat.cast_nonneg _)
          _ < (Real.sqrt q + 2) * Ψ q := mul_lt_mul_of_pos_right (by linarith) (by linarith)
          _ = Ψ q * (Real.sqrt q + 2) := by ring
          _ < q := h1
        exact_mod_cast this
      have hdvd : ∀ b ∈ B, q * t * b ∣ Nat.lcmUpto q := by
        intro b hb
        have hcop : Nat.Coprime q (t * b) := by
          rw [← he]
          apply Nat.Coprime.pow_left
          rw [hs.coprime_iff_not_dvd]
          intro h
          rcases (Nat.Prime.dvd_mul hs).1 h with h | h
          · exact hst h
          · exact (hB b hb).2.2 h
        rw [mul_assoc]
        exact hcop.mul_dvd_of_dvd_of_dvd hqK
          (dvd_lcmUpto_of_le (Nat.one_le_iff_ne_zero.2
            (mul_ne_zero (by omega) (by have := (hB b hb).1; omega))) (htb b hb).le)
      set N₁ : ℤ := N - ∑ b ∈ B, ((Nat.lcmUpto q / (q * t * b) : ℕ) : ℤ) with hN₁def
      have hN₁ : (s : ℤ) ∣ N₁ := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        simp only [hN₁def, Int.cast_sub, Int.cast_sum, Int.cast_natCast]
        have key : ∀ b ∈ B, ((Nat.lcmUpto q / (q * t * b) : ℕ) : ZMod s) =
            (c : ZMod s) * (t : ZMod s)⁻¹ * ((b : ℕ) : ZMod s)⁻¹ := by
          intro b hb
          have hb0 : ((b : ℕ) : ZMod s) ≠ 0 := by
            rw [Ne, ZMod.natCast_eq_zero_iff]; exact (hB b hb).2.2
          have heq : (Nat.lcmUpto q / (q * t * b)) * (t * b) = c := by
            obtain ⟨e, he'⟩ := hdvd b hb
            have hqtb : 0 < q * t * b := by
              have := (hB b hb).1; positivity
            rw [hc, he', Nat.mul_div_cancel_left _ hqtb,
              show q * t * b * e = q * (t * b * e) by ring,
              Nat.mul_div_cancel_left _ (by omega : 0 < q)]
            ring
          have h2 := congrArg (fun x : ℕ => (x : ZMod s)) heq
          simp only [Nat.cast_mul] at h2
          rw [← h2]
          field_simp
        rw [Finset.sum_congr rfl key, ← Finset.mul_sum, hBs]
        rw [show (c : ZMod s) * (t : ZMod s)⁻¹ * ((t : ZMod s) * (N : ZMod s) * (c : ZMod s)⁻¹)
          = N by field_simp, sub_self]
      obtain ⟨N₂, hN₂⟩ := hN₁
      -- the real residual after level `q`
      set S : ℝ := ∑ b ∈ B, (1 : ℝ) / ((q * t * b : ℕ) : ℝ) with hSdef
      have hS_le : S ≤ 1 / ((q : ℝ) * t) := by
        have : S = (1 / ((q : ℝ) * t)) * ∑ b ∈ B, (1 : ℝ) / b := by
          rw [hSdef, Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => ?_
          push_cast; field_simp
        rw [this]
        have : (0 : ℝ) ≤ 1 / ((q : ℝ) * t) := by positivity
        nlinarith
      have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun b _ => by positivity
      have hKq0 : (0 : ℝ) < Nat.lcmUpto q := by exact_mod_cast Nat.lcmUpto_pos q
      have hKm0 : (0 : ℝ) < Nat.lcmUpto m := by exact_mod_cast hKm
      have hreal : (N₂ : ℝ) / Nat.lcmUpto m = N / Nat.lcmUpto q - S := by
        have hcast : ∀ b ∈ B, (((Nat.lcmUpto q / (q * t * b) : ℕ) : ℤ) : ℝ) =
            Nat.lcmUpto q * (1 / ((q * t * b : ℕ) : ℝ)) := by
          intro b hb
          have hne : ((q * t * b : ℕ) : ℝ) ≠ 0 := by
            have := (hB b hb).1
            exact_mod_cast (show q * t * b ≠ 0 by positivity)
          rw [Int.cast_natCast, Nat.cast_div (hdvd b hb) hne]
          ring
        have h1 : (N₁ : ℝ) = N - Nat.lcmUpto q * S := by
          rw [hN₁def, Int.cast_sub, Int.cast_sum, Finset.sum_congr rfl hcast, ← Finset.mul_sum]
        have h2 : (N₁ : ℝ) = s * N₂ := by rw [hN₂]; push_cast; ring
        have hKqs : (Nat.lcmUpto q : ℝ) = s * Nat.lcmUpto m := by rw [hq, hK]; push_cast; ring
        have hs0 : (s : ℝ) ≠ 0 := by positivity
        rw [eq_sub_iff_add_eq, div_add' _ _ _ hKm0.ne', div_eq_div_iff hKm0.ne' hKq0.ne']
        rw [hKqs] at h1 ⊢
        have : (s : ℝ) * N₂ = N - s * Nat.lcmUpto m * S := by rw [← h2, h1]
        linear_combination (Nat.lcmUpto m : ℝ) * this
      rw [hbud] at hb
      obtain ⟨D', hD'd, hD's⟩ := ih' N₂ (by rw [hreal]; linarith)
        (by rw [hreal]; linarith)
      have hdisj : Disjoint D' (B.image fun b => q * t * b) := by
        rw [Finset.disjoint_left]
        intro x hx hx'
        obtain ⟨b, -, hbx⟩ := Finset.mem_image.1 hx'
        have h := (hD'd x hx).1
        rw [← hbx] at h
        apply not_pow_dvd_lcmUpto_pred hs ha he
        rw [he]
        exact (Dvd.intro _ (by ring : q * (t * b) = q * t * b)).trans h
      have hinj : Set.InjOn (fun b => q * t * b) B := by
        intro b _ b' _ h
        exact Nat.eq_of_mul_eq_mul_left (by positivity) h
      refine ⟨D' ∪ B.image fun b => q * t * b, ?_, ?_⟩
      · intro d hd
        rcases Finset.mem_union.1 hd with hd | hd
        · exact ⟨(hD'd d hd).1.trans (lcmUpto_dvd_lcmUptoG (by omega)), (hD'd d hd).2⟩
        · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hd
          refine ⟨hdvd b hb, ?_⟩
          have hqt : (q : ℝ) * t ≤ 3 * y := by
            have hqpos : (0 : ℝ) < q := by positivity
            have h1 : (q : ℝ) * t < q * (y / q + 2) :=
              mul_lt_mul_of_pos_left (by linarith) hqpos
            rw [mul_add, mul_div_cancel₀ _ hqpos.ne'] at h1
            have : (q : ℝ) ≤ y := by exact_mod_cast hmy
            linarith
          have hbΨ : (b : ℝ) ≤ Ψ y := (hB b hb).2.1.trans hΨsy
          push_cast
          calc (q : ℝ) * t * b ≤ (q * t) * Ψ y :=
                mul_le_mul_of_nonneg_left hbΨ (by positivity)
            _ ≤ 3 * y * Ψ y := mul_le_mul_of_nonneg_right hqt (by linarith [hge1 y])
      · rw [Finset.sum_union hdisj, Finset.sum_image hinj, hD's, hreal]
        simp only [hSdef]
        ring
    · simp only [hpp, ↓reduceIte, add_zero] at hbud
      rw [lcmUpto_succ_of_not_isPrimePow hpp] at hlt hb ⊢
      rw [hbud] at hb
      exact ih' N hb hlt

end HarmonicDigitSumsGaussianEdgeAndThreshold
