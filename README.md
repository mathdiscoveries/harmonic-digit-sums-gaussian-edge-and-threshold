# Harmonic digit sums: Gaussian edge and threshold (Lean 4)

> **Disclosure:** Generated and checked by AI systems. No human mathematician has yet refereed the proof.

Fix an integer `r ≥ 1`. The set `V_r(n)` holds the sums `a_1/1 + a_2/2 + … + a_n/n` with digits
`a_k ∈ {0, …, r}`. Every such sum is `b / L_n` with `L_n = lcm(1, …, n)`, and it passes a test
modulo every prime `p ≤ n`. A point that passes all these tests is *locally admissible*. The
question is which admissible points are attained, especially near the ends of the range
`[0, r H_n]`.

The tests at the primes `√n < p ≤ n` force a cost: an attained point `x` is at least
`X = ∑_{√n < p ≤ n} d_p(s_p(x))/p`. Here `s_p(x)` is the residue of `x` tested at `p`, `S_p` is the set
of residues modulo `p` of the sums `∑_{1 ≤ j ≤ ⌊n/p⌋} a_j/j` with digits `a_j ∈ {0, …, r}`, and `d_p(s)` is
the least real value of such a sum with residue `s`. With independent residues, the one at `p` uniform
on `S_p`, `X` has mean `μ`, standard deviation `σ` and largest value `W`. Write `l = log n`, `u = log l` and `E = (u²/2 + u log u)/l`.

## Scope and Verified Claims

The package proves **9 of 9** compared theorems. They are stated in `Challenge.lean`, exported by
`Solution.lean` and listed in `comparator.json`. There is no `sorry` outside `Challenge.lean` and no
`native_decide`. The only axioms are `propext`, `Classical.choice` and `Quot.sound`. No theorem has an
external hypothesis. The prime number theorem and the Lindeberg–Feller theorem, which the written proof
cites, are not assumed: they are replaced by proved results (see below).

1. `mu_asymptotic`. `μ = (r/2)E + O_r(u log log u / l)`.
2. `W_asymptotic`. `W = rE + O_r(u log log u / l)`.
3. `sigma_asymptotic`. `σ = n^(-1/2) u^(3/2 + ε_n)` for all large `n`, with `ε_n → 0`.
4. `gaussian_edge`. Window lengths `h_n` with `h_n/σ → 0` and `h_n L_n / rad(L_n) → ∞` exist. For every
   real `z`, every such `h_n` and every interval `I_n` of length `h_n` centred at `μ + zσ` (open, closed or
   half-open), `I_n` contains at least one and only finitely many admissible points for all large `n`, and
   the proportion of admissible points of `I_n` that lie in `V_r(n)` tends to `Φ(z)`.
5. `threshold`. For every `c > 0`: every admissible point of `[cu²/l, rH_n − cu²/l]` lies in `V_r(n)`
   for all large `n` if and only if `c > r/2`.
6. `count`. `|V_r(n)|/K = rH_n − 2μ + O_r(u^(5/4)/√n)`, where `K` counts the admissible points of `[0, 1)`.
7. `signedSumset_eq`. The signed sums `∑ ε_k/k` with `ε_k ∈ {−1, 0, 1}` form `V_2(n) − H_n`.
8. `signed_transfer`. For `r = 2`, the conclusion of 4 for every sequence of windows and assertions 5 and 6
   transfer to the signed sums by translation by `−H_n`. A real `y`, a signed sum or not, is admissible for
   the signed sums when `y + H_n` is admissible for `r = 2`. Window existence follows separately from 4.
9. `harmonic_digit_sums_edge`. Assertions 1–3, the conclusion of 4 for every sequence of windows, and
   assertions 5–6 in one statement.

## How the proof goes

- *Part I, short covers.* Theorem 2.6 follows Pengcheng Chen’s method for Theorem 1.3 of
  [his rational grid paper](https://hexagonmath.org/pdf/2611.01225v1). For every sufficiently
  large prime `p`, every residue modulo `p` is a sum of inverses of distinct integers
  `1 ≤ b < p` with `b ≤ C log p · log log p · (log log log p)^12`. Their real reciprocals
  sum to a number in `[1/4, 1/2]`. The proof uses random subset sums of inverses of auxiliary
  primes, projection to a rational grid and two iterations of denominator elimination.
- *Necessity and classes.* An attained point `x` satisfies `X(x) ≤ x`. The admissible points split
  into classes, one for each tuple of residues passing the local tests at all primes `p ≤ n`, and each class is a coset of `rad(L_n)/L_n · ℤ`.
- *Completion (Proposition 4.1).* There is a constant `C > 0` such that for all sufficiently large `n`
  every admissible `x` with `X(x) + η ≤ x ≤ rH_n/2`, where `η = C u (log u)^12/√n`, lies in `V_r(n)`.
  The proof removes the large primes, fills greedily from the unused denominators, treats the powers
  of the odd primes `p ≤ √n` level by level with the short covers or, at the
  exceptional levels, the local conditions, and finishes with a binary expansion.
- *The size of μ, W and σ.* Upper bounds dilate the short covers. Lower bounds use the primes in
  `(n/Z, n]` with `Z = ⌊l u/(log u)²⌋`, on which the residue determines the digit sum except at few
  primes.
- *The Gaussian edge.* A central limit theorem for `X` and the class counts give the proportion. The
  threshold and the count follow from the same sandwich and reflection `x ↦ rH_n − x`.

## Departures from the written proof

- The prime number theorem is not used. Chebyshev's bounds from Mathlib give the prime counts, and a
  Mertens estimate `|∑_{p ≤ N} log p / p − log N| ≤ 21` for integers `N ≥ 1` is proved from them.
- The Lindeberg–Feller theorem is not used. The package proves the central limit theorem for bounded,
  uniformly small, centred summands on a finite product, through characteristic functions and Lévy's
  continuity theorem from Mathlib.
- Several steps take other constants or other ranges. `lean-proof.md` lists every lemma and step of the
  written proof with the Lean theorem that proves or replaces it.

## Building

Use Lean `v4.35.0` from `lean-toolchain`. The Mathlib tag `v4.35.0` in `lakefile.toml`
resolves in `lake-manifest.json` to `56a005855ea17e0b0958f73ec801ae140b0a1679`.

The declaration names in the list above have the namespace `HarmonicDigitSumsGaussianEdgeAndThreshold`.
For example, the first entry in `comparator.json` is `HarmonicDigitSumsGaussianEdgeAndThreshold.mu_asymptotic`.
To locate its statement, proof and axiom report, follow the same path for all nine entries.

| File | What to look for |
|---|---|
| [Challenge.lean](Challenge.lean) | The definitions and nine theorem statements with placeholder proofs. |
| [Solution.lean](Solution.lean) | A public import of [HarmonicDigitSumsGaussianEdgeAndThreshold.lean](HarmonicDigitSumsGaussianEdgeAndThreshold.lean), which in turn publicly imports `HarmonicDigitSumsGaussianEdgeAndThreshold.Main`. |
| [Main.lean](HarmonicDigitSumsGaussianEdgeAndThreshold/Main.lean) | Proofs under the same names, using the definitions in [Defs.lean](HarmonicDigitSumsGaussianEdgeAndThreshold/Defs.lean). |
| [Verify.lean](HarmonicDigitSumsGaussianEdgeAndThreshold/Verify.lean) | The first nine axiom queries follow the order in `comparator.json` and use the proved library. |
| [axioms.out](HarmonicDigitSumsGaussianEdgeAndThreshold/axioms.out) | The recorded answers. The field `axioms_stdout_sha256` in [receipt.json](HarmonicDigitSumsGaussianEdgeAndThreshold/receipt.json) identifies this file. |

```sh
lake exe cache get
lake build
lake env lean HarmonicDigitSumsGaussianEdgeAndThreshold/Verify.lean
```

`HarmonicDigitSumsGaussianEdgeAndThreshold/Sanity.lean` gives examples for the outer parameters, including
`r ≥ 1` and, for `threshold`, `c > 0`. The first part of `gaussian_edge` proves that
suitable window lengths exist. The limit applies to every sequence of intervals satisfying
the stated conditions, including after translation in `signed_transfer`.

The positive and negative tests of definitions in `Sanity.lean` are local checks.
The comparator lists nine theorems and no separate definitions.

## Prior Work and Antecedents

The companion [paper and archive](https://mathdiscoveries.org/results/harmonic-digit-sums-gaussian-edge-and-threshold)
correspond to the first source in `formalization.yaml`. The package includes the
[statement](sources/target.md) and [written proof](sources/proof.md).
The program [verify.py](verify.py) reproduces the finite checks of Section 6.3
of that proof. It requires Python 3.9 or later, NumPy, SymPy and a C++17 compiler.

- **M. N. Bleicher and P. Erdős (1975)**, [The number of distinct subsums of $\sum_{i=1}^N 1/i$](https://doi.org/10.1090/S0025-5718-1975-0366795-4). Abstract. Lower bounds for distinct binary sums.
- **S. D. Kominers and J. Neu (2026)**, [Distinct reciprocal subset sums](https://github.com/joachimneu/distinct-reciprocal-subset-sums). See Proposition 3.1, `LargePrimeDecomposition.lean` and `CollisionLower.lean` (entry C11 in [the search log](sources/litsearch.md)). Binary decomposition and congruence collisions.
- **E. S. Croot III (1999)**, [On some questions of Erdős and Graham about Egyptian fractions](https://doi.org/10.1112/S0025579300007828). Main Theorem. Initial run of attainable integers.
- **P. Chen (2026)**, [Local capacity and thresholds for simultaneous Egyptian fraction packings](https://hexagonmath.org/pdf/2611.01130v1). Theorem 1. Simultaneous rational targets.
- **P. Chen (2026)**, [Rényi entropies of reciprocal subset sums](https://hexagonmath.org/pdf/2611.01227v1). Theorem 1.3 and Section 6. Exceptional primes for injectivity.
- **P. Chen (2026)**, [Recursive entropy and optimal modular coverage of harmonic subset sums](https://hexagonmath.org/pdf/2611.01291v1). Theorem 1.6. Cost for prescribed residues. For r = 1, Theorem 1.6 estimates the cost of the full-block residue `H_(m_p)` mod p at the primes p > √N, which gives a lower bound on W. `lower_at` in `BoundsLower.lean` (Step 6a of the written proof) takes this construction at every r ≥ 1, the tuple σ_p = r·`H_(m_p)` mod p at every large prime, bounds its cost from below on the injective primes and applies `X_le_W`; this gives the lower half of `W_asymptotic`.
- **P. Chen (2026)**, [Prime-power capacity, optimal approximation and critical height obstructions for Egyptian fractions](https://hexagonmath.org/pdf/2611.01293v1). Theorem 1.1. Prime-square correction for integer extrema.
- **Pengcheng Chen and Meihong Ai (2026)**, [Robust multivariate local limit theorems for reciprocal subset sums](https://hexagonmath.org/pdf/2611.01295v1). Theorem 1.1. Independent labels with a protected reservoir. The note on entry C7 at the end of [the search log](sources/litsearch.md) credits both authors.
- **P. Chen (2026)**, [Arithmetic concentration and random matrix structure of reciprocal subset sums](https://hexagonmath.org/pdf/2611.01300v2). Theorem 4.1. Gaussian projections conditional on modular labels.
- **Pengcheng Chen (2026)**, [Sharp two-term capacity asymptotics for Egyptian fractions via rational grid representations](https://hexagonmath.org/abs/2611.01225v1). Entry C3 in [the search log](sources/litsearch.md) links to the [PDF of this version](https://hexagonmath.org/pdf/2611.01225v1). The proof of Theorem 2.6 follows Chen’s method to reprove the short modular cover of Theorem 1.3. Theorem 1.1 and Proposition 6.2 concern integer targets and serve only as background.
- **Ark Deliev and AI systems**, *"A local-to-global criterion for reciprocal subset sums, with exact Erdős 311 minima through 200"* (`https://isitsolved.com/journal/2612.00596/a-local-to-global-criterion-for-reciprocal-subset-sums-with`) — For binary digits its Theorem 3 gives the prime tests of local admissibility and the class count K. Step 1 of the written proof proves these again by its own argument for digits 0..r, and Necessity.lean and ClassesC.lean (locallyAdmissible_of_mem_V, K_eq) prove them in Lean. For r = 1, local admissibility decides membership away from the ends, with an unspecified constant at distance of order u²/l. `threshold` contains this case and determines the constant for every r ≥ 1: for fixed c > 0, all admissible points at distance at least cu²/l from the ends are attained for all large n exactly when c > r/2.
- **Ark Deliev and AI systems**, *"A density-one lower bound for signed sums of reciprocals in Erdős problem 317"* (`https://isitsolved.com/journal/2612.00600`) — Signed sums near the centre of the range; the present results concern the ends.
- **S. Bettin, L. Grenié, G. Molteni and C. Sanna**, [Counting Egyptian fractions](https://arxiv.org/abs/1906.11986). Theorem 1.2 gives an upper bound for the number of distinct binary sums.
- **S. Bettin, L. Grenié, G. Molteni and C. Sanna**, [A lower bound for the number of Egyptian fractions](https://arxiv.org/abs/2509.10030). Theorem 1 gives lower bounds for the number of distinct binary sums.
- **Quan-Hui Yang**, [On the denominators of signed harmonic sums](https://arxiv.org/abs/2610.26622). Theorem 1.1.

Note: `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from the audited source file to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, and `source_sha256` is the digest of the source file before reader-copy edits. A Lean file whose comments changed after an earlier audit, with its Lean code unchanged, also carries its digest at that audit. `per_file_sha256` in `receipt.json` lists only Lean files, as shipped; for the other files named in `READER_CHECKSUMS.json`, that list is the source.
