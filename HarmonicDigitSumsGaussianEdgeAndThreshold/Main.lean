/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import HarmonicDigitSumsGaussianEdgeAndThreshold.EdgeA
public import HarmonicDigitSumsGaussianEdgeAndThreshold.EdgeGauss
public import HarmonicDigitSumsGaussianEdgeAndThreshold.EdgeThreshold
public import HarmonicDigitSumsGaussianEdgeAndThreshold.EdgeCount
public import HarmonicDigitSumsGaussianEdgeAndThreshold.EdgeSigned
public import HarmonicDigitSumsGaussianEdgeAndThreshold.CompletionI
public import HarmonicDigitSumsGaussianEdgeAndThreshold.CoverFinal
public import HarmonicDigitSumsGaussianEdgeAndThreshold.CoverBaseC
public import HarmonicDigitSumsGaussianEdgeAndThreshold.PrimeSumsA
public import HarmonicDigitSumsGaussianEdgeAndThreshold.StepFour
public import HarmonicDigitSumsGaussianEdgeAndThreshold.Remarks
public import HarmonicDigitSumsGaussianEdgeAndThreshold.EdgeWindow

/-!
# The main theorems

The statements of `Challenge.lean`, proved from the modules of the library. The interfaces
of `Statements.lean` are discharged here: Corollary 2.7 (`cover_prop`) from Lemma 2.1′
and Theorem 2.6, and Proposition 4.1 (`completion`) from Corollary 2.7 and the prime sums.
No compared theorem assumes any of these interfaces.
-/

@[expose] public section

namespace HarmonicDigitSumsGaussianEdgeAndThreshold

open Finset

/-- Corollary 2.7 follows from Lemma 2.1′ and Theorem 2.6, using the lower and upper
prime-count estimates corresponding to (P2). -/
theorem cover_prop : CoverProp :=
  cover_prop_of_base (baseCover_prop primeCount_prop) piUpper_prop

/-- Proposition 4.1, unconditionally. -/
theorem completion (r : ℕ) (hr : 1 ≤ r) : CompletionProp r :=
  completion_prop cover_prop recip_prop sqRecip_prop piUpper_prop r hr

open Filter Asymptotics Topology

/-! ## The claims -/

/-- **(a), the mean.** For every integer `r ≥ 1`, as `n → ∞`,
`μ = (r/2)·E + O(u · log log u / l)`, where `log log u = log (log u)`. The implied
constant may depend on `r`, which is fixed. -/
theorem mu_asymptotic (r : ℕ) (hr : 1 ≤ r) :
    (fun n : ℕ => mu r n - (r / 2 : ℝ) * E n) =O[atTop]
      (fun n : ℕ => u n * Real.log (Real.log (u n)) / l n) :=
  mu_asymp_of cover_prop r hr

/-- **(a), the maximum.** For every integer `r ≥ 1`, as `n → ∞`,
`W = r·E + O(u · log log u / l)`. -/
theorem W_asymptotic (r : ℕ) (hr : 1 ≤ r) :
    (fun n : ℕ => W r n - (r : ℝ) * E n) =O[atTop]
      (fun n : ℕ => u n * Real.log (Real.log (u n)) / l n) :=
  W_asymp_of cover_prop r hr

/-- **(a), the spread.** For every integer `r ≥ 1`, `σ = n^(-1/2) · u^(3/2 + ε_n)`
for all large `n`, with a real sequence `ε_n → 0`. -/
theorem sigma_asymptotic (r : ℕ) (hr : 1 ≤ r) :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, sigma r n = (n : ℝ) ^ (-(1 / 2 : ℝ)) * u n ^ ((3 / 2 : ℝ) + ε n) :=
  sigma_asymp_of cover_prop r hr (completion r hr)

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
  have hG := gaussian_edge_of cover_prop r hr (completion r hr)
    (sigma_sq_lower cover_prop r hr (completion r hr))
  ⟨hG.1, fun z h I h1 h2 hI =>
    ⟨eventually_finite_nonempty_of_tendsto
      (A := fun n => {x | x ∈ I n ∧ LocallyAdmissible r n x ∧ x ∈ V r n})
      (B := fun n => {x | x ∈ I n ∧ LocallyAdmissible r n x}) (hG.2 z h I h1 h2 hI),
      hG.2 z h I h1 h2 hI⟩⟩

/-- **(c), the sharp threshold.** Fix an integer `r ≥ 1` and a real `c > 0`. For all
sufficiently large `n`, every locally admissible point of
`[c·u²/l, r·H_n − c·u²/l]` lies in `V_r(n)`, if and only if `c > r/2`. -/
theorem threshold (r : ℕ) (hr : 1 ≤ r) (c : ℝ) (hc : 0 < c) :
    (∀ᶠ n in atTop, ∀ x ∈ Set.Icc (c * u n ^ 2 / l n) ((r : ℝ) * (harmonic n : ℝ) - c * u n ^ 2 / l n),
        LocallyAdmissible r n x → x ∈ V r n) ↔ (r : ℝ) / 2 < c :=
  threshold_of cover_prop r hr (completion r hr) c hc

/-- **(d), the count.** For every integer `r ≥ 1`, with `K` the number of locally
admissible points of `[0, 1)`, `|V_r(n)| / K = r·H_n − 2μ + O(u^(5/4) / √n)`. -/
theorem count (r : ℕ) (hr : 1 ≤ r) :
    (fun n : ℕ => ((V r n).ncard : ℝ) / (K r n : ℝ) - ((r : ℝ) * (harmonic n : ℝ) - 2 * mu r n))
      =O[atTop] (fun n : ℕ => u n ^ (5 / 4 : ℝ) / Real.sqrt n) :=
  count_of r hr (completion r hr)

/-- **(e), the signed sumset.** For every `n`, the signed harmonic sumset
`{∑_{k ≤ n} ε_k / k : ε_k ∈ {-1, 0, 1}}` is `V_2(n) − H_n`. -/
theorem signedSumset_eq (n : ℕ) :
    signedSumset n = (fun x => x - (harmonic n : ℝ)) '' V 2 n :=
  signedSumset_eq_of n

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
  have hS := signed_transfer_of
    (fun z h I h1 h2 hI => ((gaussian_edge 2 (by norm_num)).2 z h I h1 h2 hI).2)
    (fun c hc => threshold 2 (by norm_num) c hc) (count 2 (by norm_num))
  ⟨fun z h I h1 h2 hI =>
    ⟨eventually_finite_nonempty_of_tendsto
      (A := fun n => {y | y ∈ I n ∧ SignedLocallyAdmissible n y ∧ y ∈ signedSumset n})
      (B := fun n => {y | y ∈ I n ∧ SignedLocallyAdmissible n y}) (hS.1 z h I h1 h2 hI),
      hS.1 z h I h1 h2 hI⟩, hS.2⟩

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
  ⟨mu_asymptotic r hr, W_asymptotic r hr, sigma_asymptotic r hr,
    (gaussian_edge r hr).2, fun c hc => threshold r hr c hc, count r hr⟩

end HarmonicDigitSumsGaussianEdgeAndThreshold
