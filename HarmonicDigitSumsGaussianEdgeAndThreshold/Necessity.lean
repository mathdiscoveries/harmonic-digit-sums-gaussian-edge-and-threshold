/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import HarmonicDigitSumsGaussianEdgeAndThreshold.Basic

/-!
# Step 1 of the proof: necessity, the lower bound `D`, reflection

Steps 1a–1c of the written proof: every element of `V_r(n)` is locally admissible; an
element `x` of `V_r(n)` satisfies `D(x) ≤ x`, where `D` sums `d_p(s_p(x))/p` over the
primes `√n < p ≤ n`; and the reflection `x ↦ r·H_n − x`.
-/

@[expose] public section

namespace HarmonicDigitSumsGaussianEdgeAndThreshold

open Finset

/-! ## Finiteness and the minimum `d_p` -/

/-- The set whose infimum is `d r n p s`. -/
def dSet (r n p : ℕ) (s : ZMod p) : Set ℝ :=
  {w : ℝ | ∃ a : ℕ → ℕ, (∀ j, a j ≤ r) ∧ digitResidue p (mp n p) a = s ∧
    digitSum (mp n p) a = w}

theorem d_eq_sInf (r n p : ℕ) (s : ZMod p) : d r n p s = sInf (dSet r n p s) := rfl

/-- The digit sums over a finite index set take finitely many values. -/
theorem VA_finite (r : ℕ) (A : Finset ℕ) : (VA r A).Finite := by
  classical
  have : VA r A ⊆ (fun f : (k : ℕ) → k ∈ A → ℕ => ∑ k ∈ A.attach, (f k.1 k.2 : ℝ) / k) ''
      (A.pi (fun _ => range (r + 1)) : Set _) := by
    rintro x ⟨a, ha, rfl⟩
    refine ⟨fun k _ => a k, ?_, ?_⟩
    · rw [Finset.mem_coe, Finset.mem_pi]
      exact fun k _ => Finset.mem_range.2 (Nat.lt_succ_of_le (ha k))
    · simp only
      exact Finset.sum_attach A (fun k => (a k : ℝ) / k)
  exact Set.Finite.subset (Set.Finite.image _ (Finset.finite_toSet _)) this

theorem digitSum_mem_VA {r : ℕ} {a : ℕ → ℕ} (ha : ∀ j, a j ≤ r) (M : ℕ) :
    digitSum M a ∈ VA r (Icc 1 M) := ⟨a, ha, rfl⟩

theorem dSet_subset (r n p : ℕ) (s : ZMod p) : dSet r n p s ⊆ VA r (Icc 1 (mp n p)) := by
  rintro w ⟨a, ha, -, rfl⟩; exact ⟨a, ha, rfl⟩

theorem dSet_finite (r n p : ℕ) (s : ZMod p) : (dSet r n p s).Finite :=
  (VA_finite r _).subset (dSet_subset r n p s)

theorem dSet_nonempty {r n p : ℕ} {s : ZMod p} (hs : s ∈ S r n p) : (dSet r n p s).Nonempty := by
  obtain ⟨a, ha, h⟩ := hs; exact ⟨_, a, ha, h, rfl⟩

theorem d_mem {r n p : ℕ} {s : ZMod p} (hs : s ∈ S r n p) : d r n p s ∈ dSet r n p s :=
  Set.Nonempty.csInf_mem (dSet_nonempty hs) (dSet_finite r n p s)

theorem d_le {r n p : ℕ} {a : ℕ → ℕ} (ha : ∀ j, a j ≤ r) :
    d r n p (digitResidue p (mp n p) a) ≤ digitSum (mp n p) a :=
  csInf_le ⟨0, fun _ hw => VA_nonneg (dSet_subset r n p _ hw)⟩ ⟨a, ha, rfl, rfl⟩

theorem d_nonneg {r n p : ℕ} {s : ZMod p} (hs : s ∈ S r n p) : 0 ≤ d r n p s :=
  VA_nonneg (dSet_subset r n p s (d_mem hs))

theorem digitSum_le (r M : ℕ) {a : ℕ → ℕ} (ha : ∀ j, a j ≤ r) :
    digitSum M a ≤ r * (harmonic M : ℝ) := by
  have := VA_le (digitSum_mem_VA ha M)
  rw [harmonic_eq_sum_Icc]
  exact this

theorem d_le_rH {r n p : ℕ} {s : ZMod p} (hs : s ∈ S r n p) :
    d r n p s ≤ r * (harmonic (mp n p) : ℝ) := by
  obtain ⟨a, ha, -, h⟩ := d_mem hs
  rw [← h]; exact digitSum_le r _ ha

/-! ## Necessity: elements of `V_r(n)` are locally admissible -/

/-- The integer numerator of a digit sum with natural digits. -/
def numerN (n : ℕ) (a : ℕ → ℕ) : ℤ := numer n (fun k => (a k : ℤ))

theorem digitSum_eq_numerN (n : ℕ) (a : ℕ → ℕ) :
    digitSum n a = (numerN n a : ℝ) / (Nat.lcmUpto n : ℝ) := by
  rw [numerN, ← sum_eq_numer_div, digitSum]; simp

theorem sres_numerN {n p : ℕ} (hp : p.Prime) (a : ℕ → ℕ) :
    sres n p (numerN n a) = digitResidue p (mp n p) (fun j => a (Qp n p * j)) := by
  rw [numerN, sres_numer hp, digitResidue]; simp

theorem mem_V_iff {r n : ℕ} {x : ℝ} :
    x ∈ V r n ↔ ∃ a : ℕ → ℕ, (∀ k, a k ≤ r) ∧ digitSum n a = x := Iff.rfl

/-- Step 1a: every element of `V_r(n)` is locally admissible. -/
theorem locallyAdmissible_of_mem_V {r n : ℕ} {x : ℝ} (hx : x ∈ V r n) :
    LocallyAdmissible r n x := by
  obtain ⟨a, ha, rfl⟩ := hx
  refine ⟨numerN n a, digitSum_eq_numerN n a, fun p hp _ => ?_⟩
  show sres n p _ ∈ _
  rw [sres_numerN hp]
  exact ⟨_, fun j => ha _, rfl⟩

/-- The numerator `b` of `x = b / L_n` is unique. -/
theorem numer_unique {n : ℕ} {b b' : ℤ}
    (h : (b : ℝ) / (Nat.lcmUpto n : ℝ) = (b' : ℝ) / (Nat.lcmUpto n : ℝ)) : b = b' := by
  have hL : (Nat.lcmUpto n : ℝ) ≠ 0 := by exact_mod_cast Nat.lcmUpto_ne_zero n
  rw [div_left_inj' hL] at h; exact_mod_cast h

/-! ## The lower bound `D` -/

/-- `D(b / L_n) = ∑_{√n < p ≤ n} d_p(s_p) / p`, as a function of the numerator `b`. -/
noncomputable def Dnum (r n : ℕ) (b : ℤ) : ℝ :=
  ∑ p ∈ largePrimes n, d r n p (sres n p b) / p

theorem mem_largePrimes {n p : ℕ} : p ∈ largePrimes n ↔ p.Prime ∧ p ≤ n ∧ n < p ^ 2 := by
  simp only [largePrimes, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨-, h⟩, hp, h2⟩; exact ⟨hp, h, h2⟩
  · rintro ⟨hp, h, h2⟩; exact ⟨⟨hp.one_lt.le, h⟩, hp, h2⟩

/-- The multiples of a prime `√n < p ≤ n` in `[1, n]`, `N_p = p · [1, m_p]`. -/
def blockN (n p : ℕ) : Finset ℕ := (Icc 1 (n / p)).image (fun j => p * j)

theorem blockN_subset {n p : ℕ} (hp : 0 < p) : blockN n p ⊆ Icc 1 n := by
  intro k hk
  simp only [blockN, Finset.mem_image, Finset.mem_Icc] at hk ⊢
  obtain ⟨j, ⟨hj1, hj⟩, rfl⟩ := hk
  refine ⟨Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero hp.ne' (by omega)), ?_⟩
  have := (Nat.le_div_iff_mul_le hp).1 hj; linarith [mul_comm j p]

/-- Step 1b: the blocks `N_p` of distinct primes `√n < p ≤ n` are disjoint. -/
theorem blockN_disjoint {n p q : ℕ} (hp : p ∈ largePrimes n) (hq : q ∈ largePrimes n)
    (hpq : p ≠ q) : Disjoint (blockN n p) (blockN n q) := by
  rw [mem_largePrimes] at hp hq
  rw [Finset.disjoint_left]
  intro k hk hk'
  simp only [blockN, Finset.mem_image, Finset.mem_Icc] at hk hk'
  obtain ⟨j, ⟨hj1, hj⟩, rfl⟩ := hk
  obtain ⟨j', ⟨hj1', hj'⟩, he⟩ := hk'
  -- `q ∣ p * j`, so `q ∣ j`, so `q ≤ j ≤ n / p < p`; symmetrically `p < q`.
  have hjp : j < p := by
    have : n / p < p := (Nat.div_lt_iff_lt_mul hp.1.pos).2 (by nlinarith [hp.2.2])
    omega
  have hjq : j' < q := by
    have : n / q < q := (Nat.div_lt_iff_lt_mul hq.1.pos).2 (by nlinarith [hq.2.2])
    omega
  have h1 : q ∣ p * j := ⟨j', he.symm⟩
  have h2 : p ∣ q * j' := ⟨j, he⟩
  have hqj : q ∣ j := by
    rcases (Nat.Prime.dvd_mul hq.1).1 h1 with h | h
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hq.1 hp.1).1 h) (Ne.symm hpq)
    · exact h
  have hpj : p ∣ j' := by
    rcases (Nat.Prime.dvd_mul hp.1).1 h2 with h | h
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hp.1 hq.1).1 h) hpq
    · exact h
  have := Nat.le_of_dvd (by omega) hqj
  have := Nat.le_of_dvd (by omega) hpj
  omega

/-- Step 1b: the block of `p` contributes at least `d_p(s_p(x)) / p` to an element of
`V_r(n)`. -/
theorem block_ge {r n p : ℕ} (hp : p ∈ largePrimes n) {a : ℕ → ℕ} (ha : ∀ k, a k ≤ r) :
    d r n p (sres n p (numerN n a)) / p ≤ ∑ k ∈ blockN n p, (a k : ℝ) / k := by
  have hp' := mem_largePrimes.1 hp
  have hQ := Qp_eq_self hp'.1 hp'.2.1 hp'.2.2
  have hm := mp_eq_div hp'.1 hp'.2.1 hp'.2.2
  rw [sres_numerN hp'.1, blockN,
    Finset.sum_image (fun i _ j _ h => Nat.eq_of_mul_eq_mul_left hp'.1.pos h)]
  have h1 := d_le (r := r) (n := n) (p := p) (a := fun j => a (Qp n p * j)) (fun j => ha _)
  have hpos : (0 : ℝ) < p := by exact_mod_cast hp'.1.pos
  rw [div_le_iff₀ hpos]
  calc d r n p (digitResidue p (mp n p) fun j => a (Qp n p * j))
      ≤ digitSum (mp n p) (fun j => a (Qp n p * j)) := h1
    _ = (∑ j ∈ Icc 1 (n / p), (a (p * j) : ℝ) / ((p * j : ℕ) : ℝ)) * p := by
      rw [digitSum, hm, hQ, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj0 : (j : ℝ) ≠ 0 := by simp at hj; exact_mod_cast (show j ≠ 0 by omega)
      push_cast
      field_simp

/-- Step 1b of the written proof: `x ∈ V_r(n)` implies `D(x) ≤ x`. -/
theorem Dnum_le {r n : ℕ} {a : ℕ → ℕ} (ha : ∀ k, a k ≤ r) :
    Dnum r n (numerN n a) ≤ digitSum n a := by
  classical
  calc Dnum r n (numerN n a)
      ≤ ∑ p ∈ largePrimes n, ∑ k ∈ blockN n p, (a k : ℝ) / k :=
        Finset.sum_le_sum fun p hp => block_ge hp ha
    _ = ∑ k ∈ (largePrimes n).biUnion (blockN n), (a k : ℝ) / k := by
        rw [Finset.sum_biUnion]
        intro p hp q hq hpq
        exact blockN_disjoint hp hq hpq
    _ ≤ digitSum n a := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
        intro k hk
        obtain ⟨p, hp, hk⟩ := Finset.mem_biUnion.1 hk
        exact blockN_subset (mem_largePrimes.1 hp).1.pos hk

theorem Dnum_le_of_mem_V {r n : ℕ} {x : ℝ} (hx : x ∈ V r n) {b : ℤ}
    (hb : x = (b : ℝ) / (Nat.lcmUpto n : ℝ)) : Dnum r n b ≤ x := by
  obtain ⟨a, ha, rfl⟩ := hx
  have := numer_unique (hb.symm.trans (digitSum_eq_numerN n a))
  rw [this]; exact Dnum_le ha

/-! ## Reflection -/

/-- `σ_p = r · ∑_{j ≤ m_p} 1/j mod p`. -/
def sigmaP (r n p : ℕ) : ZMod p := digitResidue p (mp n p) (fun _ => r)

theorem digitResidue_sub {p M r : ℕ} {a : ℕ → ℕ} (ha : ∀ j, a j ≤ r) :
    digitResidue p M (fun j => r - a j) = digitResidue p M (fun _ => r) - digitResidue p M a := by
  rw [digitResidue, digitResidue, digitResidue, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Nat.cast_sub (ha j)]; ring

theorem digitSum_sub {M r : ℕ} {a : ℕ → ℕ} (ha : ∀ j, a j ≤ r) :
    digitSum M (fun j => r - a j) = r * (harmonic M : ℝ) - digitSum M a := by
  rw [digitSum, digitSum, harmonic_eq_sum_Icc]
  push_cast
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Nat.cast_sub (ha j)]; ring

/-- (4.2): if `s ∈ S_p` then `σ_p − s ∈ S_p`. This involution gives `S_p = σ_p − S_p`. -/
theorem sigmaP_sub_mem {r n p : ℕ} {s : ZMod p} (hs : s ∈ S r n p) :
    sigmaP r n p - s ∈ S r n p := by
  obtain ⟨a, ha, rfl⟩ := hs
  exact ⟨fun j => r - a j, fun j => Nat.sub_le _ _, digitResidue_sub ha⟩

/-- (4.3): `d_p(s) + d_p(σ_p − s) ≤ r H_{m_p}`. -/
theorem d_add_d_reflect_le {r n p : ℕ} {s : ZMod p} (hs : s ∈ S r n p) :
    d r n p s + d r n p (sigmaP r n p - s) ≤ r * (harmonic (mp n p) : ℝ) := by
  obtain ⟨a, ha, hres, hsum⟩ := d_mem hs
  have h := d_le (r := r) (n := n) (p := p) (a := fun j => r - a j) (fun j => Nat.sub_le _ _)
  rw [digitResidue_sub ha, digitSum_sub ha] at h
  rw [hres, hsum] at h
  unfold sigmaP; linarith

/-- The real digit sum with every digit equal to `r` is `r · H_n`. -/
theorem rH_eq (r n : ℕ) : (r : ℝ) * (harmonic n : ℝ) = digitSum n (fun _ => r) := by
  rw [digitSum, harmonic_eq_sum_Icc]; push_cast; rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem sres_sub (n p : ℕ) (b c : ℤ) : sres n p (b - c) = sres n p b - sres n p c := by
  rw [sres, sres, sres]; push_cast; ring

theorem sres_add (n p : ℕ) (b c : ℤ) : sres n p (b + c) = sres n p b + sres n p c := by
  rw [sres, sres, sres]; push_cast; ring

theorem sres_numerN_const {r n p : ℕ} (hp : p.Prime) :
    sres n p (numerN n (fun _ => r)) = sigmaP r n p := by
  rw [sres_numerN hp]; rfl

/-- Step 1c: if `x` is locally admissible, then `r H_n − x` is locally admissible. -/
theorem locallyAdmissible_reflect {r n : ℕ} {x : ℝ} (hx : LocallyAdmissible r n x) :
    LocallyAdmissible r n ((r : ℝ) * (harmonic n : ℝ) - x) := by
  obtain ⟨b, rfl, hb⟩ := hx
  refine ⟨numerN n (fun _ => r) - b, ?_, fun p hp hpn => ?_⟩
  · rw [rH_eq, digitSum_eq_numerN]; push_cast; ring
  · show sres n p _ ∈ _
    rw [sres_sub, sres_numerN_const hp]; exact sigmaP_sub_mem (hb p hp hpn)

/-- Step 1c: if `x` belongs to `V_r(n)`, then `r H_n − x` belongs to `V_r(n)`. -/
theorem mem_V_reflect {r n : ℕ} {x : ℝ} (hx : x ∈ V r n) :
    (r : ℝ) * (harmonic n : ℝ) - x ∈ V r n := by
  obtain ⟨a, ha, rfl⟩ := hx
  refine ⟨fun k => r - a k, fun k => Nat.sub_le _ _, ?_⟩
  rw [digitSum_sub ha]

theorem mem_V_reflect_iff {r n : ℕ} {x : ℝ} :
    (r : ℝ) * (harmonic n : ℝ) - x ∈ V r n ↔ x ∈ V r n := by
  constructor
  · intro h; have := mem_V_reflect h; simpa using this
  · exact mem_V_reflect

theorem locallyAdmissible_reflect_iff {r n : ℕ} {x : ℝ} :
    LocallyAdmissible r n ((r : ℝ) * (harmonic n : ℝ) - x) ↔ LocallyAdmissible r n x := by
  constructor
  · intro h; have := locallyAdmissible_reflect h; simpa using this
  · exact locallyAdmissible_reflect

theorem V_subset_Icc {r n : ℕ} {x : ℝ} (hx : x ∈ V r n) :
    0 ≤ x ∧ x ≤ (r : ℝ) * (harmonic n : ℝ) := by
  obtain ⟨a, ha, rfl⟩ := hx
  exact ⟨VA_nonneg (digitSum_mem_VA ha n), digitSum_le r n ha⟩

theorem V_finite (r n : ℕ) : (V r n).Finite := VA_finite r _

end HarmonicDigitSumsGaussianEdgeAndThreshold
