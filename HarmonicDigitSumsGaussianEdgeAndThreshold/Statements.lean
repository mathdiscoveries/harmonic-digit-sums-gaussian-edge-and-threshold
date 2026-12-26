/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import HarmonicDigitSumsGaussianEdgeAndThreshold.Product
public import HarmonicDigitSumsGaussianEdgeAndThreshold.Mertens

/-!
# Statements shared between the modules of the proof

The proof is split into modules that are proved separately: the short cover of Part I,
the prime sums of Section 1 and Lemma 3.2, the completion of Step 3, the bounds of
Steps 4–6. This file names, as propositions, the results that one module proves and
another one uses. Each of them is proved in this library (see `Main`), so none of them
is an assumption of the final theorems.

* `IsCoverFn` is a cover function (Section 2.1) and `BaseCoverProp` is Lemma 2.1′.
* `CoverProp` is Corollary 2.7 (with Theorem 2.6): short covers of every residue
  modulo every prime `p ≤ n`, of height `C · l · u · (log u)^12`.
* `RecipProp`, `SqRecipProp`, `PrimeCountProp`, `PiUpperProp`, `MainSumProp` are the
  prime sums (3.3), (P5), (P2) and (3.5) in the form used here.
* `CompletionProp r` is Proposition 4.1.
-/

@[expose] public section

namespace HarmonicDigitSumsGaussianEdgeAndThreshold

open Finset Filter Topology

/-- The height `l · u · (log u)^12` of the short covers at cut-off `n` (Corollary 2.7). -/
noncomputable def Fbase (n : ℕ) : ℝ := l n * u n * Real.log (u n) ^ 12

/-- A cover function (Section 2.1): `Ψ` is nondecreasing on `[2, ∞)`, at least `1`, and every
residue `h` modulo every prime `s` is `∑_{b ∈ B} b⁻¹ mod s` for a set `B` of positive integers
`b ≤ Ψ(s)`, none divisible by `s`, with real sum `∑_{b ∈ B} 1/b ≤ 1`. -/
def IsCoverFn (Ψ : ℝ → ℝ) : Prop :=
  (∀ x y : ℝ, 2 ≤ x → x ≤ y → Ψ x ≤ Ψ y) ∧ (∀ x : ℝ, 1 ≤ Ψ x) ∧
    ∀ s : ℕ, s.Prime → ∀ h : ZMod s, ∃ B : Finset ℕ,
      (∀ b ∈ B, 1 ≤ b ∧ (b : ℝ) ≤ Ψ s ∧ ¬ s ∣ b) ∧
      ∑ b ∈ B, ((b : ℕ) : ZMod s)⁻¹ = h ∧ ∑ b ∈ B, (1 : ℝ) / b ≤ 1

/-- Lemma 2.1′: a cover function of height `C · (1 + |log t|)^12`. -/
def BaseCoverProp : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ IsCoverFn (fun t => C * (1 + |Real.log t|) ^ 12)

/-- Corollary 2.7: there is a constant `C ≥ 1` such that, for all large `n`, every residue
`h` modulo every prime `p ≤ n` is `∑_{b ∈ B} b⁻¹ mod p` for a set `B` of integers in
`[1, p)` that are at most `C · l · u · (log u)^12`, with real sum `∑_{b ∈ B} 1/b ≤ 1`. -/
def CoverProp : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ n : ℕ in atTop, ∀ p : ℕ, p.Prime → p ≤ n → ∀ h : ZMod p,
    ∃ B : Finset ℕ, (∀ b ∈ B, 1 ≤ b ∧ b < p ∧ (b : ℝ) ≤ C * Fbase n) ∧
      ∑ b ∈ B, ((b : ℕ) : ZMod p)⁻¹ = h ∧ ∑ b ∈ B, (1 : ℝ) / b ≤ 1

/-- The primes `p` with `y < p ≤ N`. -/
def primesIoc (y N : ℕ) : Finset ℕ := (Ioc y N).filter Nat.Prime

/-- (3.3), from Mertens' first estimate: `∑_{y < p ≤ N} 1/p ≤ (log N − log y + C) / log y`. -/
def RecipProp : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ y N : ℕ, 2 ≤ y → y ≤ N →
    ∑ p ∈ primesIoc y N, (1 : ℝ) / p ≤ (Real.log N - Real.log y + C) / Real.log y

/-- (P5), up to a constant factor: `∑_{y < p ≤ N} 1/p² ≤ C / (y log y)`. -/
def SqRecipProp : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ y N : ℕ, 2 ≤ y →
    ∑ p ∈ primesIoc y N, (1 : ℝ) / (p : ℝ) ^ 2 ≤ C / (y * Real.log y)

/-- (P2), lower count from Chebyshev's bounds: `(x, 4x]` holds at least `c x / log x`
primes for large `x`. -/
def PrimeCountProp : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ x : ℕ in atTop, c * x / Real.log x ≤ ((primesIoc x (4 * x)).card : ℝ)

/-- (P2), upper count from Chebyshev's bounds: `π(x) ≤ C x / log x` for `x ≥ 2`. -/
def PiUpperProp : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℕ, 2 ≤ x → ((primesIoc 0 x).card : ℝ) ≤ C * x / Real.log x

/-- (3.5) of Lemma 3.2: for integers `2 ≤ y ≤ N ≤ y²`, with `L = log N − log y`,
`∑_{y < p ≤ N} H_{⌊N/p⌋} / p = L² / (2 log N) + O(L³ / log² N + (L + 1) / log N)`. -/
def MainSumProp : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ y N : ℕ, 2 ≤ y → y ≤ N → N ≤ y ^ 2 →
    |∑ p ∈ primesIoc y N, (harmonic (N / p) : ℝ) / p -
        (Real.log N - Real.log y) ^ 2 / (2 * Real.log N)| ≤
      C * ((Real.log N - Real.log y) ^ 3 / Real.log N ^ 2 +
        (Real.log N - Real.log y + 1) / Real.log N)

/-- The numerator `b` of `b / L_n` is admissible: `s_p(b) ∈ S_p` for every prime `p ≤ n`. -/
def AdmNum (r n : ℕ) (b : ℤ) : Prop :=
  ∀ p : ℕ, p.Prime → p ≤ n → sres n p b ∈ S r n p

/-- Proposition 4.1: there is `C > 0` such that, for all large `n`, every locally
admissible `x = b / L_n` with `D(x) + C · u · (log u)^12 / √n ≤ x ≤ r H_n / 2` lies in
`V_r(n)`. -/
def CompletionProp (r : ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ b : ℤ, AdmNum r n b →
    Dnum r n b + C * u n * Real.log (u n) ^ 12 / Real.sqrt n ≤ (b : ℝ) / (Nat.lcmUpto n : ℝ) →
    (b : ℝ) / (Nat.lcmUpto n : ℝ) ≤ (r : ℝ) * (harmonic n : ℝ) / 2 →
    (b : ℝ) / (Nat.lcmUpto n : ℝ) ∈ V r n

/-- `Z = ⌊l u / (log u)²⌋`, the cut-off of the injective blocks (Step 5). -/
noncomputable def Zc (n : ℕ) : ℕ := ⌊l n * u n / Real.log (u n) ^ 2⌋₊

/-- A prime `p` is injective (Step 5a) when digit vectors on `[1, m_p]` with the same
residue modulo `p` have the same real sum. -/
def InjectiveP (r n p : ℕ) : Prop :=
  ∀ a a' : ℕ → ℕ, (∀ j, a j ≤ r) → (∀ j, a' j ≤ r) →
    digitResidue p (mp n p) a = digitResidue p (mp n p) a' →
    digitSum (mp n p) a = digitSum (mp n p) a'

/-- The residues `s_p(b)` at the primes `√n < p ≤ n`, the other coordinates `0`. -/
noncomputable def largeTuple (n : ℕ) (b : ℤ) : (p : ℕ) → ZMod p :=
  fun p => if p ∈ largePrimes n then sres n p b else 0

/-- `∏_{p ≤ √n} |S_p|`, the number of admissible residue choices at the small primes. -/
noncomputable def Nsmall (r n : ℕ) : ℕ :=
  ∏ p ∈ (Icc 1 n).filter (fun p => p.Prime ∧ p ^ 2 ≤ n), (SF r n p).card

end HarmonicDigitSumsGaussianEdgeAndThreshold
