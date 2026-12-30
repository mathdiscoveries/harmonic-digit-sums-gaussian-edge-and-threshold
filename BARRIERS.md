# Formalization Status (`HarmonicDigitSumsGaussianEdgeAndThreshold`)

**Remaining barriers: 0. No compared theorem has an external hypothesis.**

All 9 compared theorems are proved in Lean 4 without `sorry` and without `native_decide`. They use only
the axioms `propext`, `Classical.choice` and `Quot.sound`.

| # | Compared theorem | Status | Modules |
|---|---|---|---|
| 1 | `mu_asymptotic` | proved | `BoundsW`, `BoundsLower`, `EdgeA`, `Main` |
| 2 | `W_asymptotic` | proved | `BoundsW`, `BoundsLower`, `EdgeA`, `Main` |
| 3 | `sigma_asymptotic` | proved | `BoundsW`, `BoundsVar`, `EdgeSigma`, `EdgeA`, `Main` |
| 4 | `gaussian_edge` | proved | `CLT`, `ClassesC`, `EdgeGauss`, `EdgeWindow`, `Main` |
| 5 | `threshold` | proved | `ClassesC`, `EdgeThreshold`, `Main` |
| 6 | `count` | proved | `ClassesC`, `EdgeCount`, `Main` |
| 7 | `signedSumset_eq` | proved | `EdgeSigned`, `Main` |
| 8 | `signed_transfer` | proved | `EdgeSigned`, `EdgeWindow`, `Main` |
| 9 | `harmonic_digit_sums_edge` | proved | `Main` |

The library proves the short cover (`Cover*`), completion (`Completion*`), prime sums (`Mertens`,
`PrimeSums*`), counting lemma (`Counting*`) and central limit theorem (`CLTFactor`, `CLT`). The Gaussian
edge uses the central limit theorem. The signed sumset identity follows directly by translating digits.

## Cited results that are not assumed

- The prime number theorem with a remainder term (Section 1.1 of the written proof) is replaced by
  Chebyshev's bounds (Mathlib) and a proved Mertens estimate.
- The Lindeberg–Feller theorem (Section 1.2) is replaced by a proved central limit theorem for bounded
  summands on a finite product.

## Outside the compared statements

- The finite computations of Section 6.3 of the written proof are illustrations and are
  not part of the proof; they are not formalized.

## Prior work

Pengcheng Chen’s short modular cover (2611.01225v1, Theorem 1.3) supplies the height and real mass interval used in the article. The library proves the cover. The binary interior result of Ark Deliev and AI systems (2612.00596v2) and Chen’s packing theorem (2611.01130v1) are antecedents. Neither is a hypothesis of the compared results.
