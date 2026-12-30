/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Data.ZMod.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Harmonic.Defs
public import Mathlib.NumberTheory.Primorial

/-!
# Harmonic sums with digits `0, …, r`: the statement

The definitions below are word for word those of `HarmonicDigitSumsGaussianEdgeAndThreshold.Defs`;
the theorems state every main claim. The proofs here are placeholders; the proved
theorems are in the library `HarmonicDigitSumsGaussianEdgeAndThreshold`. All logarithms are natural (`Real.log`). Throughout, `n` is the
cut-off of the harmonic sums and `r` the largest digit.

* `l n = log n`, `u n = log (log n)`, `E n = (u² / 2 + u log u) / l`.
* `H_n` is Mathlib's `harmonic n = ∑_{k ≤ n} 1/k` (a rational, cast to `ℝ`);
  `L_n = lcm(1, …, n)` is Mathlib's `Nat.lcmUpto n`; `rad(L_n) = ∏_{p ≤ n} p`
  is Mathlib's `primorial n`.
* `V r n` is the set `{∑_{k ≤ n} a_k / k : a_k ∈ {0, …, r}}`.
* For a prime `p ≤ n`: `Qp n p = p ^ ⌊log_p n⌋` (the largest power of `p` that
  is at most `n`), `mp n p = ⌊n / Q_p⌋`, `cp n p = L_n / Q_p`, and `S r n p` is
  the set of residues `∑_{j ≤ m_p} a_j / j mod p` with digits `0 ≤ a_j ≤ r`.
* `LocallyAdmissible r n x`: `x = b / L_n` with `b ∈ ℤ` and `b / c_p mod p ∈ S_p`
  for every prime `p ≤ n`.
* `d r n p s`: for `s ∈ S_p`, the least real value `∑_{j ≤ m_p} a_j / j` over digit
  vectors of residue `s`; for `s ∉ S_p` no vector has residue `s`, and the value is `0`.
* `X`, `mu`, `sigma`, `W`: the forced cost `X = ∑_{√n < p ≤ n} d_p(U_p) / p` of
  independent uniform residues `U_p ∈ S_p`, its mean, its standard deviation and
  its largest value.
* `K r n`: the number of locally admissible points of `[0, 1)`.
* `proportion r n I`: the number of locally admissible points of `I` that lie in
  `V r n`, divided by the number of locally admissible points of `I`.
* `Phi`: the standard normal distribution function.
* `signedSumset n`, `SignedLocallyAdmissible n y`, `signedProportion n I`: the
  signed harmonic sums with coefficients `-1, 0, 1` and their admissible points.
-/

@[expose] public section

namespace HarmonicDigitSumsGaussianEdgeAndThreshold

open Finset

/-- `l n = log n` (natural logarithm). -/
noncomputable def l (n : ℕ) : ℝ := Real.log n

/-- `u n = log (log n)`. -/
noncomputable def u (n : ℕ) : ℝ := Real.log (Real.log n)

/-- `E n = (u² / 2 + u · log u) / l`. -/
noncomputable def E (n : ℕ) : ℝ := (u n ^ 2 / 2 + u n * Real.log (u n)) / l n

/-- The real sum `∑_{1 ≤ j ≤ M} a_j / j` of a digit vector `a`. -/
noncomputable def digitSum (M : ℕ) (a : ℕ → ℕ) : ℝ :=
  ∑ j ∈ Icc 1 M, (a j : ℝ) / j

/-- The sum `∑_{1 ≤ j ≤ M} a_j · j⁻¹` in `ZMod p`, with Mathlib's `ZMod` inverse `j⁻¹`
(defined for all natural `p` and `M`). The local tests use it for a prime `p` and
`M = m_p < p`, where every such `j` is invertible modulo `p` and `j⁻¹` is its inverse. -/
def digitResidue (p M : ℕ) (a : ℕ → ℕ) : ZMod p :=
  ∑ j ∈ Icc 1 M, (a j : ZMod p) * (j : ZMod p)⁻¹

/-- `V_r(n) = {∑_{k ≤ n} a_k / k : a_k ∈ {0, …, r}}`, as a set of reals. The
digits `a k` for `k > n` play no role. -/
def V (r n : ℕ) : Set ℝ :=
  {x | ∃ a : ℕ → ℕ, (∀ k, a k ≤ r) ∧ digitSum n a = x}

/-- `Q_p = p ^ ⌊log_p n⌋`, the largest power of `p` that is at most `n` (for a
prime `p ≤ n`); `Nat.log p n` is the largest `k` with `p ^ k ≤ n`. -/
def Qp (n p : ℕ) : ℕ := p ^ Nat.log p n

/-- `m_p = ⌊n / Q_p⌋` (natural-number division). -/
def mp (n p : ℕ) : ℕ := n / Qp n p

/-- `c_p = L_n / Q_p`, with `L_n = lcm(1, …, n)`; for a prime `p ≤ n` it is an
integer prime to `p`. -/
def cp (n p : ℕ) : ℕ := Nat.lcmUpto n / Qp n p

/-- `S_p = {∑_{j ≤ m_p} a_j / j mod p : 0 ≤ a_j ≤ r}` in `ZMod p`. -/
def S (r n p : ℕ) : Set (ZMod p) :=
  {s | ∃ a : ℕ → ℕ, (∀ j, a j ≤ r) ∧ digitResidue p (mp n p) a = s}

/-- A real `x` is locally admissible when `x = b / L_n` for an integer `b` and,
for every prime `p ≤ n`, the residue `s_p(x) = b · c_p⁻¹ mod p` lies in `S_p`. -/
def LocallyAdmissible (r n : ℕ) (x : ℝ) : Prop :=
  ∃ b : ℤ, x = (b : ℝ) / (Nat.lcmUpto n : ℝ) ∧
    ∀ p : ℕ, p.Prime → p ≤ n → (b : ZMod p) * ((cp n p : ℕ) : ZMod p)⁻¹ ∈ S r n p

/-- `d_p(s)`: the least real value of `∑_{j ≤ m_p} a_j / j` over integer vectors
with `0 ≤ a_j ≤ r` and `∑_{j ≤ m_p} a_j / j ≡ s (mod p)`. For `s ∈ S_p` the set is
finite and nonempty, so the infimum is a minimum. -/
noncomputable def d (r n p : ℕ) (s : ZMod p) : ℝ :=
  sInf {w : ℝ | ∃ a : ℕ → ℕ, (∀ j, a j ≤ r) ∧ digitResidue p (mp n p) a = s ∧
    digitSum (mp n p) a = w}

/-- The primes `p` with `√n < p ≤ n`. For natural `p`, `√n < p` is `n < p²`. -/
def largePrimes (n : ℕ) : Finset ℕ :=
  (Icc 1 n).filter (fun p => p.Prime ∧ n < p ^ 2)

/-- The residue tuples `t = (t_p)` with `t_p ∈ S_p` for each prime `√n < p ≤ n`;
the other coordinates are fixed at `0`. The uniform probability on this finite set
is the joint law of independent random variables `U_p`, each uniform on `S_p`. -/
def Tuples (r n : ℕ) : Set ((p : ℕ) → ZMod p) :=
  {t | ∀ p : ℕ, (p ∈ largePrimes n → t p ∈ S r n p) ∧ (p ∉ largePrimes n → t p = 0)}

/-- The forced prime cost `X(t) = ∑_{√n < p ≤ n} d_p(t_p) / p`. -/
noncomputable def X (r n : ℕ) (t : (p : ℕ) → ZMod p) : ℝ :=
  ∑ p ∈ largePrimes n, d r n p (t p) / p

/-- `μ = E[X]` for independent uniform `U_p ∈ S_p`: the average of `X` over the
finite set `Tuples r n` with the uniform probability. -/
noncomputable def mu (r n : ℕ) : ℝ :=
  (∑ᶠ t ∈ Tuples r n, X r n t) / (Tuples r n).ncard

/-- `σ = √Var(X) ≥ 0` for independent uniform `U_p ∈ S_p`: the root of the average
of `(X − μ)²` over `Tuples r n`. -/
noncomputable def sigma (r n : ℕ) : ℝ :=
  Real.sqrt ((∑ᶠ t ∈ Tuples r n, (X r n t - mu r n) ^ 2) / (Tuples r n).ncard)

/-- `W = max X`, the largest value of `X` on `Tuples r n` (a finite nonempty set). -/
noncomputable def W (r n : ℕ) : ℝ :=
  sSup (X r n '' Tuples r n)

/-- `K`, the number of locally admissible fractional parts: the number of locally
admissible points of `[0, 1)`. -/
noncomputable def K (r n : ℕ) : ℕ :=
  Set.ncard {x : ℝ | LocallyAdmissible r n x ∧ 0 ≤ x ∧ x < 1}

/-- The proportion of locally admissible points of `I` that belong to `V_r(n)`:
their number divided by the number of locally admissible points of `I`. It is meant
for a set `I` with at least one and only finitely many locally admissible points;
when `I` has none or infinitely many, the count `Set.ncard` in the denominator is
`0` and the value is `0`. -/
noncomputable def proportion (r n : ℕ) (I : Set ℝ) : ℝ :=
  (Set.ncard {x | x ∈ I ∧ LocallyAdmissible r n x ∧ x ∈ V r n} : ℝ) /
    (Set.ncard {x | x ∈ I ∧ LocallyAdmissible r n x} : ℝ)

/-- The standard normal distribution function
`Φ(z) = (2π)^(-1/2) ∫_{-∞}^z exp(-t² / 2) dt`. -/
noncomputable def Phi (z : ℝ) : ℝ :=
  ∫ t in Set.Iic z, (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(t ^ 2) / 2)

/-- The signed harmonic sumset `{∑_{k ≤ n} ε_k / k : ε_k ∈ {-1, 0, 1}}`. -/
def signedSumset (n : ℕ) : Set ℝ :=
  {y | ∃ ε : ℕ → ℤ, (∀ k, -1 ≤ ε k ∧ ε k ≤ 1) ∧ ∑ k ∈ Icc 1 n, (ε k : ℝ) / k = y}

/-- A real `y`, whether or not it lies in the signed sumset, is locally admissible
for the signed sums when `y + H_n` is locally admissible for `r = 2`. Such a `y` is
rational, since `y + H_n = b / L_n` and `H_n` is rational. -/
def SignedLocallyAdmissible (n : ℕ) (y : ℝ) : Prop :=
  LocallyAdmissible 2 n (y + harmonic n)

/-- The proportion of signed-admissible points of `I` that belong to the signed
sumset: their number divided by the number of signed-admissible points of `I`
(`0` when that count `Set.ncard` is `0`, which it is when `I` has none or
infinitely many). -/
noncomputable def signedProportion (n : ℕ) (I : Set ℝ) : ℝ :=
  (Set.ncard {y | y ∈ I ∧ SignedLocallyAdmissible n y ∧ y ∈ signedSumset n} : ℝ) /
    (Set.ncard {y | y ∈ I ∧ SignedLocallyAdmissible n y} : ℝ)

open Filter Asymptotics Topology

/-! ## The claims -/

/-- **(a), the mean.** For every integer `r ≥ 1`, as `n → ∞`,
`μ = (r/2)·E + O(u · log log u / l)`, where `log log u = log (log u)`. The implied
constant may depend on `r`, which is fixed. -/
theorem mu_asymptotic (r : ℕ) (hr : 1 ≤ r) :
    (fun n : ℕ => mu r n - (r / 2 : ℝ) * E n) =O[atTop]
      (fun n : ℕ => u n * Real.log (Real.log (u n)) / l n) :=
  sorry

/-- **(a), the maximum.** For every integer `r ≥ 1`, as `n → ∞`,
`W = r·E + O(u · log log u / l)`. -/
theorem W_asymptotic (r : ℕ) (hr : 1 ≤ r) :
    (fun n : ℕ => W r n - (r : ℝ) * E n) =O[atTop]
      (fun n : ℕ => u n * Real.log (Real.log (u n)) / l n) :=
  sorry

/-- **(a), the spread.** For every integer `r ≥ 1`, `σ = n^(-1/2) · u^(3/2 + ε_n)`
for all large `n`, with a real sequence `ε_n → 0`. -/
theorem sigma_asymptotic (r : ℕ) (hr : 1 ≤ r) :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, sigma r n = (n : ℝ) ^ (-(1 / 2 : ℝ)) * u n ^ ((3 / 2 : ℝ) + ε n) :=
  sorry

/-- **(b), the Gaussian edge.** Fix an integer `r ≥ 1`. Window lengths `h_n` with
`h_n / σ → 0` and `h_n · L_n / rad(L_n) → ∞` exist. For every real `z`, every such
sequence `h_n`, and every sequence of intervals `I_n` of length `h_n` centred at
`μ + zσ` (open, closed or half-open: any set between the open and the closed
interval with these end points), `I_n` contains at least one and only finitely
many locally admissible points for all large `n`, and the proportion of locally
admissible points of `I_n` that belong to `V_r(n)` tends to `Φ(z)`. -/
theorem gaussian_edge (r : ℕ) (hr : 1 ≤ r) :
    (∃ h : ℕ → ℝ, Tendsto (fun n => h n / sigma r n) atTop (𝓝 0) ∧
        Tendsto (fun n => h n * (Nat.lcmUpto n : ℝ) / (primorial n : ℝ)) atTop atTop) ∧
    ∀ (z : ℝ) (h : ℕ → ℝ) (I : ℕ → Set ℝ),
      Tendsto (fun n => h n / sigma r n) atTop (𝓝 0) →
      Tendsto (fun n => h n * (Nat.lcmUpto n : ℝ) / (primorial n : ℝ)) atTop atTop →
      (∀ n, Set.Ioo (mu r n + z * sigma r n - h n / 2) (mu r n + z * sigma r n + h n / 2) ⊆ I n ∧
        I n ⊆ Set.Icc (mu r n + z * sigma r n - h n / 2) (mu r n + z * sigma r n + h n / 2)) →
      (∀ᶠ n in atTop, {x | x ∈ I n ∧ LocallyAdmissible r n x}.Finite ∧
          {x | x ∈ I n ∧ LocallyAdmissible r n x}.Nonempty) ∧
        Tendsto (fun n => proportion r n (I n)) atTop (𝓝 (Phi z)) :=
  sorry

/-- **(c), the sharp threshold.** Fix an integer `r ≥ 1` and a real `c > 0`. For all
sufficiently large `n`, every locally admissible point of
`[c·u²/l, r·H_n − c·u²/l]` lies in `V_r(n)`, if and only if `c > r/2`. -/
theorem threshold (r : ℕ) (hr : 1 ≤ r) (c : ℝ) (hc : 0 < c) :
    (∀ᶠ n in atTop, ∀ x ∈ Set.Icc (c * u n ^ 2 / l n) ((r : ℝ) * (harmonic n : ℝ) - c * u n ^ 2 / l n),
        LocallyAdmissible r n x → x ∈ V r n) ↔ (r : ℝ) / 2 < c :=
  sorry

/-- **(d), the count.** For every integer `r ≥ 1`, with `K` the number of locally
admissible points of `[0, 1)`, `|V_r(n)| / K = r·H_n − 2μ + O(u^(5/4) / √n)`. -/
theorem count (r : ℕ) (hr : 1 ≤ r) :
    (fun n : ℕ => ((V r n).ncard : ℝ) / (K r n : ℝ) - ((r : ℝ) * (harmonic n : ℝ) - 2 * mu r n))
      =O[atTop] (fun n : ℕ => u n ^ (5 / 4 : ℝ) / Real.sqrt n) :=
  sorry

/-- **(e), the signed sumset.** For every `n`, the signed harmonic sumset
`{∑_{k ≤ n} ε_k / k : ε_k ∈ {-1, 0, 1}}` is `V_2(n) − H_n`. -/
theorem signedSumset_eq (n : ℕ) :
    signedSumset n = (fun x => x - (harmonic n : ℝ)) '' V 2 n :=
  sorry

/-- **(e), the assertions for signed sums.** Assertions (b), (c) and (d) for `r = 2`,
translated by `−H_n`, with `μ = mu 2 n`, `σ = sigma 2 n` and `K = K 2 n`, and with a
point `y` called locally admissible when `y + H_n` is locally admissible for
`r = 2`, whether or not `y` is a signed sum. (i) For every real `z`, every sequence
`h_n` with `h_n / σ → 0` and `h_n · L_n / rad(L_n) → ∞`, and every sequence of
intervals `I_n` of length `h_n` centred at `μ + zσ − H_n` (any set between the open
and the closed interval), `I_n` contains at least one and only finitely many
admissible points for all large `n`, and the proportion of admissible points of
`I_n` in the signed sumset tends to `Φ(z)`.
(ii) For every real `c > 0`: for all large `n` every admissible point of
`[c·u²/l − H_n, H_n − c·u²/l]` is a signed sum, if and only if `c > 1` (`= r/2`).
(iii) `|signed sumset| / K = 2·H_n − 2μ + O(u^(5/4) / √n)`. -/
theorem signed_transfer :
    (∀ (z : ℝ) (h : ℕ → ℝ) (I : ℕ → Set ℝ),
      Tendsto (fun n => h n / sigma 2 n) atTop (𝓝 0) →
      Tendsto (fun n => h n * (Nat.lcmUpto n : ℝ) / (primorial n : ℝ)) atTop atTop →
      (∀ n, Set.Ioo (mu 2 n + z * sigma 2 n - (harmonic n : ℝ) - h n / 2)
            (mu 2 n + z * sigma 2 n - (harmonic n : ℝ) + h n / 2) ⊆ I n ∧
        I n ⊆ Set.Icc (mu 2 n + z * sigma 2 n - (harmonic n : ℝ) - h n / 2)
            (mu 2 n + z * sigma 2 n - (harmonic n : ℝ) + h n / 2)) →
      (∀ᶠ n in atTop, {y | y ∈ I n ∧ SignedLocallyAdmissible n y}.Finite ∧
          {y | y ∈ I n ∧ SignedLocallyAdmissible n y}.Nonempty) ∧
        Tendsto (fun n => signedProportion n (I n)) atTop (𝓝 (Phi z))) ∧
    (∀ c : ℝ, 0 < c →
      ((∀ᶠ n in atTop, ∀ y ∈ Set.Icc (c * u n ^ 2 / l n - (harmonic n : ℝ))
            ((harmonic n : ℝ) - c * u n ^ 2 / l n),
          SignedLocallyAdmissible n y → y ∈ signedSumset n) ↔ 1 < c)) ∧
    (fun n : ℕ => ((signedSumset n).ncard : ℝ) / (K 2 n : ℝ) - (2 * (harmonic n : ℝ) - 2 * mu 2 n))
      =O[atTop] (fun n : ℕ => u n ^ (5 / 4 : ℝ) / Real.sqrt n) :=
  sorry

/-- **The whole statement for fixed `r ≥ 1`.** (a) `μ − (r/2)·E` and `W − r·E` are
`O(u · log log u / l)`, and `σ = n^(-1/2) · u^(3/2 + ε_n)` for large `n` with
`ε_n → 0`; (b) for every real `z`, every sequence `h_n` with `h_n / σ → 0` and
`h_n · L_n / rad(L_n) → ∞`, and every sequence of intervals `I_n` of length `h_n`
centred at `μ + zσ` (any set between the open and the closed interval), `I_n`
contains at least one and only finitely many locally admissible points for all
large `n`, and the proportion of locally admissible points of `I_n` in `V_r(n)`
tends to `Φ(z)`;
(c) for every real `c > 0`, every locally admissible point of
`[c·u²/l, r·H_n − c·u²/l]` lies in `V_r(n)` for all large `n` if and only if
`c > r/2`; (d) `|V_r(n)| / K − (r·H_n − 2μ) = O(u^(5/4) / √n)`. -/
theorem harmonic_digit_sums_edge (r : ℕ) (hr : 1 ≤ r) :
    ((fun n : ℕ => mu r n - (r / 2 : ℝ) * E n) =O[atTop]
      (fun n : ℕ => u n * Real.log (Real.log (u n)) / l n)) ∧
    ((fun n : ℕ => W r n - (r : ℝ) * E n) =O[atTop]
      (fun n : ℕ => u n * Real.log (Real.log (u n)) / l n)) ∧
    (∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, sigma r n = (n : ℝ) ^ (-(1 / 2 : ℝ)) * u n ^ ((3 / 2 : ℝ) + ε n)) ∧
    (∀ (z : ℝ) (h : ℕ → ℝ) (I : ℕ → Set ℝ),
      Tendsto (fun n => h n / sigma r n) atTop (𝓝 0) →
      Tendsto (fun n => h n * (Nat.lcmUpto n : ℝ) / (primorial n : ℝ)) atTop atTop →
      (∀ n, Set.Ioo (mu r n + z * sigma r n - h n / 2) (mu r n + z * sigma r n + h n / 2) ⊆ I n ∧
        I n ⊆ Set.Icc (mu r n + z * sigma r n - h n / 2) (mu r n + z * sigma r n + h n / 2)) →
      (∀ᶠ n in atTop, {x | x ∈ I n ∧ LocallyAdmissible r n x}.Finite ∧
          {x | x ∈ I n ∧ LocallyAdmissible r n x}.Nonempty) ∧
        Tendsto (fun n => proportion r n (I n)) atTop (𝓝 (Phi z))) ∧
    (∀ c : ℝ, 0 < c →
      ((∀ᶠ n in atTop, ∀ x ∈ Set.Icc (c * u n ^ 2 / l n)
            ((r : ℝ) * (harmonic n : ℝ) - c * u n ^ 2 / l n),
          LocallyAdmissible r n x → x ∈ V r n) ↔ (r : ℝ) / 2 < c)) ∧
    ((fun n : ℕ => ((V r n).ncard : ℝ) / (K r n : ℝ) - ((r : ℝ) * (harmonic n : ℝ) - 2 * mu r n))
      =O[atTop] (fun n : ℕ => u n ^ (5 / 4 : ℝ) / Real.sqrt n)) :=
  sorry

end HarmonicDigitSumsGaussianEdgeAndThreshold
