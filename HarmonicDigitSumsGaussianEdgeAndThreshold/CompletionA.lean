/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import HarmonicDigitSumsGaussianEdgeAndThreshold.Statements

/-!
# Completion, part A: digit sums on index sets and their numerators

Tools for the completion of Step 3 of the written proof (Proposition 4.1). Digits are
assigned to disjoint finite index sets `A ⊆ [1, n]`, and the value `∑_{k ∈ A} a_k / k`
is tracked through its numerator over `L_n`:

* `VA_num`: a digit sum on `A ⊆ [1, n]` is `N / L_n` for the numerator `N` of a digit
  vector supported on `A`;
* `Qp_dvd_numerN`: if no index of `A` is divisible by `p`, then `Q_p ∣ N` (the
  denominator of the digit sum has no factor `p`);
* `sres_numerN_eq_zero`: if no index of `A` is a multiple of `Q_p`, then `s_p(N) = 0`;
  this is the residue formula (4.1), used for Fact (E);
* `digitSum_blockDigits`: the digit sum on the block `Q · [1, M]`; for `Q = Q_p` and `M = m_p` its
  residue follows from `sres_numerN` (in `Necessity`) and `blockDigits_mul`;
* `VA_sum`: digit sums on pairwise disjoint index sets add up;
* `VA_binary`: the binary finish (3d);
* `VA_greedy`: the greedy step on the reservoir `G` (3a).
-/

@[expose] public section

namespace HarmonicDigitSumsGaussianEdgeAndThreshold

open Finset

/-- Digits `0, 1` are digits `0, …, r` for `r ≥ 1`; used for the ordinary levels and the
binary finish, which only use digits `0` and `1`. -/
theorem VA_one_subset {r : ℕ} (hr : 1 ≤ r) (A : Finset ℕ) : VA 1 A ⊆ VA r A := by
  rintro x ⟨a, ha, rfl⟩
  exact ⟨a, fun k => (ha k).trans hr, rfl⟩

/-- Every digit sum on `A ⊆ [1, n]` is `N / L_n`, where `N` is the numerator of a digit
vector supported on `A`. -/
theorem VA_num {r n : ℕ} {A : Finset ℕ} (hA : A ⊆ Icc 1 n) {y : ℝ} (hy : y ∈ VA r A) :
    ∃ a : ℕ → ℕ, (∀ k, a k ≤ r) ∧ (∀ k, k ∉ A → a k = 0) ∧
      y = (numerN n a : ℝ) / (Nat.lcmUpto n : ℝ) := by
  classical
  obtain ⟨a₀, ha₀, rfl⟩ := hy
  refine ⟨fun k => if k ∈ A then a₀ k else 0, fun k => ?_, fun k hk => by simp [hk], ?_⟩
  · dsimp only; split_ifs
    · exact ha₀ k
    · exact Nat.zero_le _
  · rw [← digitSum_eq_numerN, digitSum]
    rw [← Finset.sum_subset hA (f := fun k => ((if k ∈ A then a₀ k else 0 : ℕ) : ℝ) / k)]
    · exact Finset.sum_congr rfl fun k hk => by simp [hk]
    · intro k _ hk; simp [hk]

/-- If no index in the support of `a` is divisible by the prime `p`, then `Q_p` divides
the numerator: the digit sum is `p`-integral at full depth. Used to keep the primes
already treated out of the denominator (Steps 1e, 3a, 3b). -/
theorem Qp_dvd_numerN {n p : ℕ} (hp : p.Prime) {A : Finset ℕ} {a : ℕ → ℕ}
    (hA : ∀ k, k ∉ A → a k = 0) (hnd : ∀ k ∈ A, ¬ p ∣ k) :
    (Qp n p : ℤ) ∣ numerN n a := by
  rw [numerN, numer]
  refine Finset.dvd_sum fun k hk => ?_
  by_cases hkA : k ∈ A
  · refine Dvd.dvd.mul_left ?_ _
    have hkL := dvd_lcmUpto hk
    have hcop : Nat.Coprime (Qp n p) k :=
      Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hp).2 (hnd k hkA))
    have h1 : Qp n p ∣ (Nat.lcmUpto n / k) * k := by
      rw [Nat.div_mul_cancel hkL]; exact Qp_dvd_lcmUpto hp
    exact_mod_cast hcop.dvd_of_dvd_mul_right h1
  · simp [hA k hkA]

/-- The residue formula (4.1): if no index of the support of `a` is a multiple of `Q_p`,
then `s_p` of the numerator vanishes. Used for Fact (E) at the exceptional levels. -/
theorem sres_numerN_eq_zero {n p : ℕ} (hp : p.Prime) {A : Finset ℕ} {a : ℕ → ℕ}
    (hA : ∀ k, k ∉ A → a k = 0) (hnd : ∀ k ∈ A, ¬ Qp n p ∣ k) :
    sres n p (numerN n a) = 0 := by
  rw [sres_numerN hp, digitResidue]
  refine Finset.sum_eq_zero fun j _ => ?_
  have : a (Qp n p * j) = 0 := hA _ (fun h => hnd _ h (dvd_mul_right _ _))
  simp [this]

/-- `s_p(b) = 0` exactly when `p ∣ b`. -/
theorem sres_eq_zero_iff {n p : ℕ} (hp : p.Prime) {b : ℤ} : sres n p b = 0 ↔ (p : ℤ) ∣ b := by
  haveI : Fact p.Prime := ⟨hp⟩
  rw [sres, mul_eq_zero, inv_eq_zero, or_iff_left (cp_ne_zero_zmod hp),
    ZMod.intCast_zmod_eq_zero_iff_dvd]

/-- The digit vector supported on the block `Q · [1, M]` that carries the digits `α`; used
for the blocks `N_p` (Step 1e) and the exceptional pools (Step 3b, Case 2). -/
def blockDigits (Q M : ℕ) (α : ℕ → ℕ) (k : ℕ) : ℕ :=
  if Q ∣ k ∧ k / Q ∈ Icc 1 M then α (k / Q) else 0

theorem blockDigits_le {Q M r : ℕ} {α : ℕ → ℕ} (hα : ∀ j, α j ≤ r) (k : ℕ) :
    blockDigits Q M α k ≤ r := by
  unfold blockDigits; split_ifs
  · exact hα _
  · exact Nat.zero_le _

theorem blockDigits_mul {Q M : ℕ} (hQ : 0 < Q) (α : ℕ → ℕ) {j : ℕ} (hj : j ∈ Icc 1 M) :
    blockDigits Q M α (Q * j) = α j := by
  unfold blockDigits
  rw [Nat.mul_div_cancel_left _ hQ, if_pos ⟨dvd_mul_right _ _, hj⟩]

theorem blockDigits_support {Q M : ℕ} (hQ : 0 < Q) (α : ℕ → ℕ) (k : ℕ)
    (hk : k ∉ (Icc 1 M).image (fun j => Q * j)) : blockDigits Q M α k = 0 := by
  unfold blockDigits
  rw [if_neg]
  rintro ⟨⟨c, rfl⟩, hc⟩
  rw [Nat.mul_div_cancel_left _ hQ] at hc
  exact hk (Finset.mem_image.2 ⟨c, hc, rfl⟩)

/-- The digit sum of `blockDigits` is `(∑_{j ≤ M} α_j / j) / Q`. -/
theorem digitSum_blockDigits {n Q M : ℕ} (hQ : 0 < Q) (hM : Q * M ≤ n) (α : ℕ → ℕ) :
    digitSum n (blockDigits Q M α) = digitSum M α / Q := by
  classical
  have hsub : (Icc 1 M).image (fun j => Q * j) ⊆ Icc 1 n := by
    intro k hk
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hk
    simp only [mem_Icc] at hj ⊢
    constructor
    · exact Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero hQ.ne' (by omega))
    · exact le_trans (Nat.mul_le_mul_left _ hj.2) hM
  rw [digitSum, ← Finset.sum_subset hsub (fun k _ hk => by
    rw [blockDigits_support hQ α k hk]; simp)]
  rw [Finset.sum_image (fun i _ j _ h => Nat.eq_of_mul_eq_mul_left hQ h), digitSum,
    Finset.sum_div]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [blockDigits_mul hQ α hj]
  push_cast
  rw [div_div, mul_comm (Q : ℝ)]

/-- Digit sums on pairwise disjoint index sets add up. -/
theorem VA_sum {ι : Type*} [DecidableEq ι] {r : ℕ} (P : Finset ι) (A : ι → Finset ℕ)
    (hdisj : ∀ i ∈ P, ∀ j ∈ P, i ≠ j → Disjoint (A i) (A j)) (y : ι → ℝ)
    (hy : ∀ i ∈ P, y i ∈ VA r (A i)) : ∑ i ∈ P, y i ∈ VA r (P.biUnion A) := by
  induction P using Finset.induction_on with
  | empty => simpa using zero_mem_VA r ∅
  | insert i P hi ih =>
    rw [Finset.sum_insert hi, Finset.biUnion_insert]
    refine VA_add ?_ (hy i (mem_insert_self _ _))
      (ih (fun a ha b hb hab => hdisj a (mem_insert_of_mem ha) b (mem_insert_of_mem hb) hab)
        (fun a ha => hy a (mem_insert_of_mem ha)))
    rw [Finset.disjoint_biUnion_right]
    intro j hj
    exact hdisj i (mem_insert_self _ _) j (mem_insert_of_mem hj) (fun h => hi (h ▸ hj))

/-- Binary expansion: `c / 2^e` with `0 ≤ c < 2^e` is a sum of distinct `1/2^i`,
`1 ≤ i ≤ e`. The induction behind (3d). -/
theorem VA_binary_lt (e : ℕ) : ∀ c : ℕ, c < 2 ^ e →
    (c : ℝ) / 2 ^ e ∈ VA 1 ((Icc 1 e).image (fun i => 2 ^ i)) := by
  induction e with
  | zero =>
    intro c hc
    have : c = 0 := by simpa using hc
    subst this; simpa using zero_mem_VA 1 _
  | succ e ih =>
    intro c hc
    have hc2 : c / 2 < 2 ^ e := by rw [pow_succ] at hc; omega
    have h1 := ih (c / 2) hc2
    have hbit : ((c % 2 : ℕ) : ℝ) / ((2 ^ (e + 1) : ℕ) : ℝ) ∈ VA 1 {2 ^ (e + 1)} :=
      ⟨fun _ => c % 2, fun _ => Nat.le_of_lt_succ (Nat.mod_lt _ (by norm_num)), by simp⟩
    have hdisj : Disjoint ({2 ^ (e + 1)} : Finset ℕ) ((Icc 1 e).image (fun i => 2 ^ i)) := by
      rw [Finset.disjoint_singleton_left, Finset.mem_image]
      rintro ⟨i, hi, h⟩
      have := Nat.pow_right_injective (le_refl 2) h
      simp at hi; omega
    have hsub : {2 ^ (e + 1)} ∪ (Icc 1 e).image (fun i => 2 ^ i) ⊆
        (Icc 1 (e + 1)).image (fun i => 2 ^ i) := by
      intro k hk
      rcases Finset.mem_union.1 hk with hk | hk
      · rw [Finset.mem_singleton] at hk
        exact Finset.mem_image.2 ⟨e + 1, by simp, hk.symm⟩
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hk
        exact Finset.mem_image.2 ⟨i, by simp at hi ⊢; omega, rfl⟩
    have := VA_union_subset hdisj hsub hbit h1
    convert this using 1
    have hc' : (c : ℝ) = 2 * ((c / 2 : ℕ) : ℝ) + ((c % 2 : ℕ) : ℝ) := by
      exact_mod_cast (Nat.div_add_mod c 2).symm
    rw [hc']; push_cast; rw [pow_succ]; field_simp; ring

/-- The binary finish (3d): `c / 2^e` with `0 ≤ c ≤ 2^e` is a digit sum on the powers of
two `2^0, …, 2^e`, with digits `0, 1`. -/
theorem VA_binary (e c : ℕ) (hc : c ≤ 2 ^ e) :
    (c : ℝ) / 2 ^ e ∈ VA 1 ((range (e + 1)).image (fun i => 2 ^ i)) := by
  rcases lt_or_eq_of_le hc with h | h
  · refine VA_mono ?_ (VA_binary_lt e c h)
    intro k hk
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hk
    exact Finset.mem_image.2 ⟨i, by simp at hi ⊢; omega, rfl⟩
  · subst h
    have : (1 : ℝ) ∈ VA 1 ((range (e + 1)).image (fun i => 2 ^ i)) :=
      ⟨fun k => if k = 1 then 1 else 0, fun k => by dsimp only; split_ifs <;> omega, by
        rw [Finset.sum_eq_single 1]
        · simp
        · intro k _ hk; simp [hk]
        · intro h; exact absurd (Finset.mem_image.2 ⟨0, by simp, by simp⟩) h⟩
    simpa using this

/-- The greedy step (3a): if `G` consists of integers `≥ 3` and `1 < x ≤ r · w(G) + 1`,
then some digit sum `y` on `G` leaves a residual `x − y ∈ (2/3, 1]`. -/
theorem VA_greedy (r : ℕ) (G : Finset ℕ) (hG : ∀ k ∈ G, 3 ≤ k) :
    ∀ x : ℝ, 1 < x → x ≤ r * ∑ k ∈ G, (1 : ℝ) / k + 1 →
      ∃ y ∈ VA r G, 2 / 3 < x - y ∧ x - y ≤ 1 := by
  classical
  induction G using Finset.induction_on with
  | empty => intro x hx1 hx2; simp at hx2; linarith
  | insert k G hk ih =>
    intro x hx1 hx2
    have hG' : ∀ j ∈ G, 3 ≤ j := fun j hj => hG j (mem_insert_of_mem hj)
    have hk3 : 3 ≤ k := hG k (mem_insert_self _ _)
    have hkpos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
    set w := ∑ j ∈ G, (1 : ℝ) / j with hw
    rw [Finset.sum_insert hk] at hx2
    have hsub : G ⊆ insert k G := Finset.subset_insert _ _
    have hdisj : Disjoint ({k} : Finset ℕ) G := Finset.disjoint_singleton_left.2 hk
    have hsub' : {k} ∪ G ⊆ insert k G := by
      intro j hj; rcases Finset.mem_union.1 hj with h | h
      · rw [Finset.mem_singleton] at h; rw [h]; exact mem_insert_self _ _
      · exact mem_insert_of_mem h
    -- the least digit `i ≤ r` at `k` with `x − i/k ≤ r w + 1`
    have hex : ∃ i : ℕ, x - i / k ≤ r * w + 1 := ⟨r, by
      have : (r : ℝ) * (1 / k + w) = r / k + r * w := by ring
      linarith⟩
    let i := Nat.find hex
    have hi : x - i / k ≤ r * w + 1 := Nat.find_spec hex
    have hir : i ≤ r := Nat.find_min' hex (by
      have : (r : ℝ) * (1 / k + w) = r / k + r * w := by ring
      linarith)
    have hyk : (i : ℝ) / k ∈ VA r {k} := ⟨fun _ => i, fun _ => hir, by simp⟩
    by_cases hcase : x - i / k ≤ 1
    · refine ⟨i / k, VA_mono (Finset.singleton_subset_iff.2 (mem_insert_self _ _)) hyk,
        ?_, hcase⟩
      rcases Nat.eq_zero_or_pos i with h0 | hpos
      · rw [h0] at hcase; simp at hcase; linarith
      · have hlt : x - ((i - 1 : ℕ) : ℝ) / k > r * w + 1 := by
          have := Nat.find_min hex (show i - 1 < i by omega)
          push Not at this; exact this
        have hw0 : 0 ≤ w := Finset.sum_nonneg fun j _ => by positivity
        have hcast : ((i - 1 : ℕ) : ℝ) = i - 1 := by
          rw [Nat.cast_sub (by omega)]; simp
        rw [hcast, sub_div] at hlt
        have hk1 : (1 : ℝ) / k ≤ 1 / 3 := by
          rw [div_le_div_iff₀ hkpos (by norm_num)]
          have : (3 : ℝ) ≤ k := by exact_mod_cast hk3
          linarith
        have : (0 : ℝ) ≤ r * w := by positivity
        linarith
    · push Not at hcase
      obtain ⟨y, hy, h1, h2⟩ := ih hG' (x - i / k) hcase hi
      refine ⟨i / k + y, VA_union_subset hdisj hsub' hyk hy, ?_, ?_⟩ <;> linarith

end HarmonicDigitSumsGaussianEdgeAndThreshold
