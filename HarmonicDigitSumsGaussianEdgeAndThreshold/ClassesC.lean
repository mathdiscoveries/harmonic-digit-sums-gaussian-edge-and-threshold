/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import HarmonicDigitSumsGaussianEdgeAndThreshold.ClassesB

/-!
# Counting locally admissible points class by class (Step 1d)

With `L = L_n`, `R = rad(L_n)` and `δ = R / L`:

* `X_largeTuple`, `largeTuple_mem_TF`: `D` is constant on each class, `D(x) = X(t)` for the
  tuple `t ∈ 𝒯` of the class;
* `locallyAdmissible_div_iff`: `b / L` is locally admissible iff its numerator is admissible;
* `delta_le` gives `δ ≤ 4 / n` for `n ≥ 1`;
* `K_eq`: `K = ∏_{p ≤ √n} |S_p| · |𝒯| / δ`;
* `count_window`: the admissible points of a window of length `λ` whose tuple satisfies a
  property `Q` number between `(λ/δ − 1)` and `(λ/δ + 1)` times `∏_{p ≤ √n} |S_p|` times the
  number of tuples with `Q`;
* `count_sum`: the same with class-dependent windows, as used in Step 7e.
-/

@[expose] public section

namespace HarmonicDigitSumsGaussianEdgeAndThreshold

open Finset
open scoped Classical

/-- Step 1d: `D` is constant on each class; `D(x) = X(t)` for the large-prime tuple `t` of
the class of `x`. -/
theorem X_largeTuple (r n : ℕ) (b : ℤ) : X r n (largeTuple n b) = Dnum r n b := by
  unfold X Dnum
  refine Finset.sum_congr rfl fun p hp => ?_
  simp [largeTuple, hp]

/-- Step 1d: the large-prime tuple of an admissible numerator lies in `𝒯`. -/
theorem largeTuple_mem_TF {r n : ℕ} {b : ℤ} (hb : AdmNum r n b) : largeTuple n b ∈ TF r n := by
  rw [largeTuple_eq_restr]
  unfold TF
  rw [mem_boxF]
  intro p
  refine ⟨fun hp => ?_, fun hp => by simp [restr, hp]⟩
  have := (mem_boxF.1 ((admNum_iff_fullTuple r n b).1 hb) p).1 (mem_primesLE_iff.2 (Or.inr hp))
  simpa [restr, hp] using this

/-- `b / L_n` is locally admissible iff `s_p(b) ∈ S_p` for every prime `p ≤ n` (the numerator
of a point of `Λ` is unique). -/
theorem locallyAdmissible_div_iff {r n : ℕ} {b : ℤ} :
    LocallyAdmissible r n ((b : ℝ) / (Nat.lcmUpto n : ℝ)) ↔ AdmNum r n b := by
  constructor
  · rintro ⟨b', hb', h⟩
    rw [numer_unique hb']
    exact h
  · intro h
    exact ⟨b, rfl, h⟩

/-- Step 1d: `δ = rad(L_n) / L_n ≤ 4 / n`. For `n ≥ 2`, `L_n / rad(L_n)` is divisible by
`Q_2 / 2 = 2^(⌊log₂ n⌋ − 1)` and `2^(⌊log₂ n⌋ + 1) > n`; for `n = 1`, `δ = 1`. -/
theorem delta_le (n : ℕ) (hn : 1 ≤ n) :
    (primorial n : ℝ) / (Nat.lcmUpto n : ℝ) ≤ 4 / n := by
  set Q := ∏ p ∈ Nat.primesLE n, p ^ (Nat.log p n - 1)
  have hL : Nat.lcmUpto n = primorial n * Q := by
    rw [Nat.lcmUpto_eq_prod_pow_log, primorial_eq_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have h := Nat.mem_primesLE.1 hp
    have h1 : 1 ≤ Nat.log p n := by
      rw [Nat.one_le_iff_ne_zero, Ne, Nat.log_eq_zero_iff]
      have := h.2.two_le
      omega
    rw [← pow_succ', Nat.sub_add_cancel h1]
  have hQpos : 0 < Q := Finset.prod_pos fun p hp =>
    pow_pos (Nat.mem_primesLE.1 hp).2.pos _
  have hnQ : n ≤ 4 * Q := by
    rcases Nat.lt_or_ge n 2 with h2 | h2
    · omega
    · have h2m : 2 ∈ Nat.primesLE n := Nat.mem_primesLE.2 ⟨h2, Nat.prime_two⟩
      have hle : 2 ^ (Nat.log 2 n - 1) ≤ Q :=
        Finset.single_le_prod (f := fun p => p ^ (Nat.log p n - 1))
          (fun p hp => Nat.one_le_pow _ _ (Nat.mem_primesLE.1 hp).2.pos) h2m
      have hlt := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) n
      have hlog : 1 ≤ Nat.log 2 n := by
        rw [Nat.one_le_iff_ne_zero, Ne, Nat.log_eq_zero_iff]; omega
      have : 2 ^ (Nat.log 2 n + 1) = 4 * 2 ^ (Nat.log 2 n - 1) := by
        rw [show Nat.log 2 n + 1 = (Nat.log 2 n - 1) + 2 by omega, pow_add]; ring
      omega
  have hR : (0 : ℝ) < primorial n := by exact_mod_cast primorial_pos n
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [hL, Nat.cast_mul, div_le_div_iff₀ (by positivity) hn']
  have : (n : ℝ) ≤ 4 * Q := by exact_mod_cast hnQ
  nlinarith

/-- In a class `b ≡ ρ (mod rad(L_n))`, admissibility and the large-prime tuple are those of `ρ`. -/
theorem admNum_of_emod {r n : ℕ} {b ρ : ℤ} (h : b % (primorial n : ℤ) = ρ) :
    (AdmNum r n b ↔ AdmNum r n ρ) ∧ largeTuple n b = largeTuple n ρ := by
  rw [← h, admNum_emod, largeTuple_emod]; exact ⟨Iff.rfl, rfl⟩

/-- The sum over the residues `ρ ∈ [0, rad(L_n))` of a function of the class, zero on the
classes that are not admissible, is `∏_{p ≤ √n} |S_p|` times the sum over `𝒯`. -/
theorem sum_ite_adm (r n : ℕ) (φ : ((p : ℕ) → ZMod p) → ℝ) :
    ∑ ρ ∈ Finset.Ico (0 : ℤ) (primorial n), (if AdmNum r n ρ then φ (largeTuple n ρ) else 0) =
      (Nsmall r n : ℝ) * ∑ t ∈ TF r n, φ t := by
  rw [← Finset.sum_filter, sum_good]

theorem lcm_pos_real (n : ℕ) : (0 : ℝ) < (Nat.lcmUpto n : ℝ) := by
  exact_mod_cast Nat.lcmUpto_pos n

/-- Step 1d: each class has exactly `1/δ = L / R` points in `[0, 1)`, so
`K = ∏_{p ≤ √n} |S_p| · |𝒯| · L / R`. -/
theorem K_eq (r n : ℕ) :
    (K r n : ℝ) = Nsmall r n * (TF r n).card * ((Nat.lcmUpto n : ℝ) / (primorial n : ℝ)) := by
  have hLpos := lcm_pos_real n
  have hRz : (0 : ℤ) < (primorial n : ℤ) := by exact_mod_cast primorial_pos n
  set B : Set ℤ := {b : ℤ | AdmNum r n b ∧ 0 ≤ b ∧ b < (Nat.lcmUpto n : ℤ)}
  have hset : {x : ℝ | LocallyAdmissible r n x ∧ 0 ≤ x ∧ x < 1} =
      (fun b : ℤ => (b : ℝ) / (Nat.lcmUpto n : ℝ)) '' B := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_image, B]
    constructor
    · rintro ⟨hx, h0, h1⟩
      obtain ⟨b, rfl, hb⟩ := hx
      refine ⟨b, ⟨hb, ?_, ?_⟩, rfl⟩
      · have := (div_nonneg_iff.1 h0)
        rcases this with ⟨h, -⟩ | ⟨-, h⟩
        · exact_mod_cast h
        · linarith
      · rw [div_lt_one hLpos] at h1; exact_mod_cast h1
    · rintro ⟨b, ⟨hb, h0, h1⟩, rfl⟩
      refine ⟨(locallyAdmissible_div_iff).2 hb, div_nonneg (by exact_mod_cast h0) hLpos.le, ?_⟩
      rw [div_lt_one hLpos]; exact_mod_cast h1
  have hinj : Function.Injective (fun b : ℤ => (b : ℝ) / (Nat.lcmUpto n : ℝ)) :=
    fun b b' h => numer_unique h
  have hBfin : B.Finite :=
    (Set.finite_Ico (0 : ℤ) (Nat.lcmUpto n)).subset fun b hb => ⟨hb.2.1, hb.2.2⟩
  have hdvd : (primorial n : ℤ) ∣ (Nat.lcmUpto n : ℤ) :=
    Int.natCast_dvd_natCast.2 (Nat.primorial_dvd_lcmUpto n)
  have hfib : ∀ ρ ∈ Finset.Ico (0 : ℤ) (primorial n),
      ({b : ℤ | b ∈ B ∧ b % (primorial n : ℤ) = ρ}.ncard : ℝ) =
        if AdmNum r n ρ then ((Nat.lcmUpto n / primorial n : ℕ) : ℝ) else 0 := by
    intro ρ hρ
    obtain ⟨hρ0, hρR⟩ := Finset.mem_Ico.1 hρ
    split_ifs with hadm
    · have : {b : ℤ | b ∈ B ∧ b % (primorial n : ℤ) = ρ} =
          {b : ℤ | b % (primorial n : ℤ) = ρ ∧ 0 ≤ b ∧ b < (Nat.lcmUpto n : ℤ)} := by
        ext b
        simp only [Set.mem_ofPred_eq, B]
        constructor
        · rintro ⟨⟨-, h0, h1⟩, h⟩; exact ⟨h, h0, h1⟩
        · rintro ⟨h, h0, h1⟩; exact ⟨⟨(admNum_of_emod h).1.2 hadm, h0, h1⟩, h⟩
      rw [this, class_count_exact _ _ hRz hdvd (by positivity) ρ hρ0 hρR]
      congr 1
    · have : {b : ℤ | b ∈ B ∧ b % (primorial n : ℤ) = ρ} = ∅ := by
        ext b
        simp only [Set.mem_ofPred_eq, B, Set.mem_empty_iff_false, iff_false]
        rintro ⟨⟨hb, -⟩, h⟩
        exact hadm ((admNum_of_emod h).1.1 hb)
      rw [this, Set.ncard_empty, Nat.cast_zero]
  rw [K, hset, Set.ncard_image_of_injective _ hinj, ncard_eq_sum_classes _ hRz B hBfin,
    Nat.cast_sum, Finset.sum_congr rfl hfib]
  have hs := sum_ite_adm r n (fun _ => ((Nat.lcmUpto n / primorial n : ℕ) : ℝ))
  rw [hs, Finset.sum_const, nsmul_eq_mul,
    Nat.cast_div (Nat.primorial_dvd_lcmUpto n) (by exact_mod_cast (primorial_pos n).ne')]
  ring

/-- The admissible points of `I` whose large-prime tuple has the property `Q`. -/
def windowSet (r n : ℕ) (Q : ((p : ℕ) → ZMod p) → Prop) (I : Set ℝ) : Set ℝ :=
  {x | x ∈ I ∧ ∃ b : ℤ, x = b / (Nat.lcmUpto n : ℝ) ∧ AdmNum r n b ∧ Q (largeTuple n b)}

/-- (4.5) summed over the classes, for a window between the open and the closed interval
`(α, β)`: the admissible points with tuple property `Q` number between `λ/δ − 1` and
`λ/δ + 1` times `∏_{p ≤ √n} |S_p| · #{t ∈ 𝒯 : Q t}`, where `λ = β − α` and `δ = R / L`. -/
theorem count_window (r n : ℕ) (Q : ((p : ℕ) → ZMod p) → Prop) (α β : ℝ) (hαβ : α ≤ β)
    (I : Set ℝ) (h1 : Set.Ioo α β ⊆ I) (h2 : I ⊆ Set.Icc α β) :
    (windowSet r n Q I).Finite ∧
    ((Nsmall r n * ((TF r n).filter Q).card : ℕ) : ℝ) *
        ((β - α) * (Nat.lcmUpto n : ℝ) / (primorial n : ℝ) - 1) ≤ (windowSet r n Q I).ncard ∧
    ((windowSet r n Q I).ncard : ℝ) ≤
      ((Nsmall r n * ((TF r n).filter Q).card : ℕ) : ℝ) *
        ((β - α) * (Nat.lcmUpto n : ℝ) / (primorial n : ℝ) + 1) := by
  have hLpos := lcm_pos_real n
  set L := (Nat.lcmUpto n : ℝ)
  have hRz : (0 : ℤ) < (primorial n : ℤ) := by exact_mod_cast primorial_pos n
  set Rz := (primorial n : ℤ)
  have hRr : ((Rz : ℤ) : ℝ) = (primorial n : ℝ) := by simp [Rz]
  set B : Set ℤ := {b : ℤ | (b : ℝ) / L ∈ I ∧ AdmNum r n b ∧ Q (largeTuple n b)}
  have hset : windowSet r n Q I = (fun b : ℤ => (b : ℝ) / L) '' B := by
    ext x
    simp only [windowSet, Set.mem_ofPred_eq, Set.mem_image, B]
    constructor
    · rintro ⟨hx, b, rfl, hb, hq⟩; exact ⟨b, ⟨hx, hb, hq⟩, rfl⟩
    · rintro ⟨b, ⟨hx, hb, hq⟩, rfl⟩; exact ⟨hx, b, rfl, hb, hq⟩
  have hinj : Function.Injective (fun b : ℤ => (b : ℝ) / L) := fun b b' h => numer_unique h
  have hmem : ∀ b : ℤ, (b : ℝ) / L ∈ I → α * L ≤ b ∧ (b : ℝ) ≤ β * L := by
    intro b hb
    have := h2 hb
    exact ⟨(le_div_iff₀ hLpos).1 this.1, (div_le_iff₀ hLpos).1 this.2⟩
  have hBfin : B.Finite := by
    refine (Set.finite_Icc ⌈α * L⌉ ⌊β * L⌋).subset fun b hb => ?_
    have := hmem b hb.1
    exact ⟨Int.ceil_le.2 this.1, Int.le_floor.2 this.2⟩
  have hfin : (windowSet r n Q I).Finite := by rw [hset]; exact hBfin.image _
  refine ⟨hfin, ?_⟩
  -- the fibre of the class `ρ`
  set good : ℤ → Prop := fun ρ => AdmNum r n ρ ∧ Q (largeTuple n ρ)
  have hfib : ∀ ρ : ℤ, {b : ℤ | b ∈ B ∧ b % Rz = ρ} =
      if good ρ then {b : ℤ | b % Rz = ρ ∧ (b : ℝ) / L ∈ I} else ∅ := by
    intro ρ
    ext b
    split_ifs with hg
    · simp only [Set.mem_ofPred_eq, B]
      constructor
      · rintro ⟨⟨hx, -, -⟩, h⟩; exact ⟨h, hx⟩
      · rintro ⟨h, hx⟩
        obtain ⟨ha, ht⟩ := admNum_of_emod (r := r) h
        exact ⟨⟨hx, ha.2 hg.1, ht ▸ hg.2⟩, h⟩
    · simp only [Set.mem_ofPred_eq, B, Set.mem_empty_iff_false, iff_false]
      rintro ⟨⟨-, hb, hq⟩, h⟩
      obtain ⟨ha, ht⟩ := admNum_of_emod (r := r) h
      exact hg ⟨ha.1 hb, ht ▸ hq⟩
  set U := (β - α) * L / (primorial n : ℝ) + 1
  set Lo := (β - α) * L / (primorial n : ℝ) - 1
  have hup : ∀ ρ ∈ Finset.Ico (0 : ℤ) (primorial n),
      ({b : ℤ | b ∈ B ∧ b % Rz = ρ}.ncard : ℝ) ≤ if good ρ then U else 0 := by
    intro ρ _
    rw [hfib ρ]
    split_ifs with hg
    · have hc := class_count_le Rz hRz ρ (α * L) (β * L) (by nlinarith)
      have hsub : {b : ℤ | b % Rz = ρ ∧ (b : ℝ) / L ∈ I} ⊆
          {b : ℤ | b % Rz = ρ ∧ α * L ≤ b ∧ (b : ℝ) ≤ β * L} := fun b hb => ⟨hb.1, hmem b hb.2⟩
      refine le_trans (Nat.cast_le.2 (Set.ncard_le_ncard hsub hc.1))
        (hc.2.trans (le_of_eq ?_))
      rw [hRr]; simp only [U]; ring
    · simp
  have hlow : ∀ ρ ∈ Finset.Ico (0 : ℤ) (primorial n),
      (if good ρ then Lo else 0) ≤ ({b : ℤ | b ∈ B ∧ b % Rz = ρ}.ncard : ℝ) := by
    intro ρ hρ
    obtain ⟨hρ0, hρR⟩ := Finset.mem_Ico.1 hρ
    have hfinρ : {b : ℤ | b ∈ B ∧ b % Rz = ρ}.Finite := hBfin.subset fun b hb => hb.1
    rw [hfib ρ] at hfinρ ⊢
    split_ifs with hg
    · simp only [hg, ↓reduceIte] at hfinρ
      have hc := le_class_count Rz hRz ρ hρ0 hρR (α * L) (β * L)
      refine le_trans (le_of_eq ?_) (hc.2.trans (Nat.cast_le.2 (Set.ncard_le_ncard ?_ hfinρ)))
      · rw [hRr]; simp only [Lo]; ring
      · intro b hb
        refine ⟨hb.1, h1 ⟨?_, ?_⟩⟩
        · rw [lt_div_iff₀ hLpos]; exact hb.2.1
        · rw [div_lt_iff₀ hLpos]; exact hb.2.2
    · simp
  have hsum : ∀ c : ℝ, ∑ ρ ∈ Finset.Ico (0 : ℤ) (primorial n), (if good ρ then c else 0) =
      ((Nsmall r n * ((TF r n).filter Q).card : ℕ) : ℝ) * c := by
    intro c
    have : ∀ ρ, (if good ρ then c else 0) =
        if AdmNum r n ρ then (if Q (largeTuple n ρ) then c else 0) else 0 := by
      intro ρ; simp only [good]; split_ifs <;> tauto
    rw [Finset.sum_congr rfl fun ρ _ => this ρ,
      sum_ite_adm r n (fun t => if Q t then c else 0), ← Finset.sum_filter,
      Finset.sum_const, nsmul_eq_mul]
    push_cast; ring
  have hcard : ((windowSet r n Q I).ncard : ℝ) =
      ∑ ρ ∈ Finset.Ico (0 : ℤ) (primorial n), ({b : ℤ | b ∈ B ∧ b % Rz = ρ}.ncard : ℝ) := by
    rw [hset, Set.ncard_image_of_injective _ hinj, ncard_eq_sum_classes _ hRz B hBfin,
      Nat.cast_sum]
  rw [hcard]
  exact ⟨(hsum Lo).symm.le.trans (Finset.sum_le_sum hlow),
    (Finset.sum_le_sum hup).trans (hsum U).le⟩

/-- (4.5) summed over classes (Step 7e). Assume `f(t) ≤ g(t)` for all `t ∈ 𝒯`. Every
point of `A` must be admissible and in its class window `[f(t), g(t)]`, and every admissible
point in its class window `[f'(t), g'(t)]` must belong to `A`. Then `|A|` lies between the
sums of `(g' − f')/δ − 1` and `(g − f)/δ + 1` over `𝒯`, times `∏_{p ≤ √n} |S_p|`. -/
theorem count_sum (r n : ℕ) (A : Set ℝ) (f g f' g' : ((p : ℕ) → ZMod p) → ℝ)
    (hA : ∀ x ∈ A, ∃ b : ℤ, x = b / (Nat.lcmUpto n : ℝ) ∧ AdmNum r n b ∧
      f (largeTuple n b) ≤ x ∧ x ≤ g (largeTuple n b))
    (hA' : ∀ b : ℤ, AdmNum r n b → f' (largeTuple n b) ≤ b / (Nat.lcmUpto n : ℝ) →
      (b : ℝ) / (Nat.lcmUpto n : ℝ) ≤ g' (largeTuple n b) → (b : ℝ) / (Nat.lcmUpto n : ℝ) ∈ A)
    (hfg : ∀ t ∈ TF r n, f t ≤ g t) :
    A.Finite ∧
    (Nsmall r n : ℝ) * ∑ t ∈ TF r n,
        ((g' t - f' t) * (Nat.lcmUpto n : ℝ) / (primorial n : ℝ) - 1) ≤ A.ncard ∧
    (A.ncard : ℝ) ≤ (Nsmall r n : ℝ) * ∑ t ∈ TF r n,
        ((g t - f t) * (Nat.lcmUpto n : ℝ) / (primorial n : ℝ) + 1) := by
  have hLpos := lcm_pos_real n
  set L := (Nat.lcmUpto n : ℝ)
  have hRz : (0 : ℤ) < (primorial n : ℤ) := by exact_mod_cast primorial_pos n
  set Rz := (primorial n : ℤ)
  have hRr : ((Rz : ℤ) : ℝ) = (primorial n : ℝ) := by simp [Rz]
  set B : Set ℤ := {b : ℤ | (b : ℝ) / L ∈ A}
  have hinj : Function.Injective (fun b : ℤ => (b : ℝ) / L) := fun b b' h => numer_unique h
  have hset : A = (fun b : ℤ => (b : ℝ) / L) '' B := by
    ext x
    constructor
    · intro hx
      obtain ⟨b, rfl, -⟩ := hA x hx
      exact ⟨b, hx, rfl⟩
    · rintro ⟨b, hb, rfl⟩; exact hb
  -- a point of `B` in the class `ρ`: `ρ` is admissible and the point is in the window of `ρ`
  have hB : ∀ b ∈ B, ∀ ρ : ℤ, b % Rz = ρ → AdmNum r n ρ ∧
      f (largeTuple n ρ) * L ≤ b ∧ (b : ℝ) ≤ g (largeTuple n ρ) * L := by
    intro b hb ρ h
    obtain ⟨b', hb', ha, hf, hg⟩ := hA _ hb
    have hbb := numer_unique hb'
    subst hbb
    obtain ⟨hρ, ht⟩ := admNum_of_emod (r := r) h
    rw [ht] at hf hg
    exact ⟨hρ.1 ha, (le_div_iff₀ hLpos).1 hf, (div_le_iff₀ hLpos).1 hg⟩
  have hBfin : B.Finite := by
    have hsub : B ⊆ ⋃ ρ ∈ ((Finset.Ico (0 : ℤ) (primorial n)).filter (AdmNum r n) : Set ℤ),
        {b : ℤ | b % Rz = ρ ∧ f (largeTuple n ρ) * L ≤ b ∧ (b : ℝ) ≤ g (largeTuple n ρ) * L} := by
      intro b hb
      have h := hB b hb (b % Rz) rfl
      have hx' : b % Rz ∈ ((Finset.Ico (0 : ℤ) (primorial n)).filter (AdmNum r n) : Set ℤ) := by
        simp only [Finset.coe_filter, Finset.mem_Ico, Set.mem_ofPred_eq]
        exact ⟨⟨Int.emod_nonneg _ hRz.ne', Int.emod_lt_of_pos _ hRz⟩, h.1⟩
      simp only [Set.mem_iUnion]
      exact ⟨b % Rz, hx', rfl, h.2⟩
    refine Set.Finite.subset (Set.Finite.biUnion (Finset.finite_toSet _) fun ρ hρ => ?_) hsub
    have hρ' := (Finset.mem_filter.1 hρ).2
    exact (class_count_le Rz hRz ρ _ _ (by
      have := hfg _ (largeTuple_mem_TF hρ'); nlinarith)).1
  refine ⟨by rw [hset]; exact hBfin.image _, ?_⟩
  have hup : ∀ ρ ∈ Finset.Ico (0 : ℤ) (primorial n),
      ({b : ℤ | b ∈ B ∧ b % Rz = ρ}.ncard : ℝ) ≤ if AdmNum r n ρ then
        (g (largeTuple n ρ) - f (largeTuple n ρ)) * L / (primorial n : ℝ) + 1 else 0 := by
    intro ρ _
    split_ifs with hadm
    · have hc := class_count_le Rz hRz ρ (f (largeTuple n ρ) * L) (g (largeTuple n ρ) * L)
        (by have := hfg _ (largeTuple_mem_TF hadm); nlinarith)
      have hsub : {b : ℤ | b ∈ B ∧ b % Rz = ρ} ⊆ {b : ℤ | b % Rz = ρ ∧
          f (largeTuple n ρ) * L ≤ b ∧ (b : ℝ) ≤ g (largeTuple n ρ) * L} :=
        fun b hb => ⟨hb.2, (hB b hb.1 ρ hb.2).2⟩
      refine le_trans (Nat.cast_le.2 (Set.ncard_le_ncard hsub hc.1)) (hc.2.trans (le_of_eq ?_))
      rw [hRr]; ring
    · have : {b : ℤ | b ∈ B ∧ b % Rz = ρ} = ∅ := by
        ext b
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨hb, h⟩
        exact hadm (hB b hb ρ h).1
      rw [this, Set.ncard_empty, Nat.cast_zero]
  have hlow : ∀ ρ ∈ Finset.Ico (0 : ℤ) (primorial n),
      (if AdmNum r n ρ then
        (g' (largeTuple n ρ) - f' (largeTuple n ρ)) * L / (primorial n : ℝ) - 1 else 0) ≤
        ({b : ℤ | b ∈ B ∧ b % Rz = ρ}.ncard : ℝ) := by
    intro ρ hρ
    obtain ⟨hρ0, hρR⟩ := Finset.mem_Ico.1 hρ
    split_ifs with hadm
    · have hfinρ : {b : ℤ | b ∈ B ∧ b % Rz = ρ}.Finite := hBfin.subset fun b hb => hb.1
      have hc := le_class_count Rz hRz ρ hρ0 hρR (f' (largeTuple n ρ) * L)
        (g' (largeTuple n ρ) * L)
      refine le_trans (le_of_eq ?_) (hc.2.trans (Nat.cast_le.2 (Set.ncard_le_ncard ?_ hfinρ)))
      · rw [hRr]; ring
      · intro b hb
        obtain ⟨ha, ht⟩ := admNum_of_emod (r := r) hb.1
        refine ⟨hA' b (ha.2 hadm) ?_ ?_, hb.1⟩
        · rw [ht, le_div_iff₀ hLpos]; exact hb.2.1.le
        · rw [ht, div_le_iff₀ hLpos]; exact hb.2.2.le
    · exact Nat.cast_nonneg _
  have hcard : (A.ncard : ℝ) =
      ∑ ρ ∈ Finset.Ico (0 : ℤ) (primorial n), ({b : ℤ | b ∈ B ∧ b % Rz = ρ}.ncard : ℝ) := by
    rw [hset, Set.ncard_image_of_injective _ hinj, ncard_eq_sum_classes _ hRz B hBfin,
      Nat.cast_sum]
  rw [hcard]
  refine ⟨?_, (Finset.sum_le_sum hup).trans (le_of_eq ?_)⟩
  · refine le_trans (le_of_eq ?_) (Finset.sum_le_sum hlow)
    exact (sum_ite_adm r n (fun t => (g' t - f' t) * L / (primorial n : ℝ) - 1)).symm
  · exact sum_ite_adm r n (fun t => (g t - f t) * L / (primorial n : ℝ) + 1)

end HarmonicDigitSumsGaussianEdgeAndThreshold
