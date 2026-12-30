# Target statement

## Statement (verbatim)

Fix an integer r≥1. With the notation below, as n tends to infinity, put l=log n, u=log l and E=(u²/2+u log u)/l. Then μ=(r/2)E+O_r(u log log u/l), W=rE+O_r(u log log u/l), and σ=n^(-1/2)u^(3/2+o(1)). For every real z and every sequence of intervals I_n centered at μ+zσ with lengths h_n satisfying h_n/σ→0 and h_n L_n/rad(L_n)→∞, the proportion of locally admissible points in I_n belonging to V_r(n) tends to Φ(z), the standard normal distribution function. Moreover, for every fixed c>0, all locally admissible points in [cu²/l,rH_n−cu²/l] belong to V_r(n) for all sufficiently large n if and only if c>r/2. Finally, if K is the number of locally admissible fractional parts, then |V_r(n)|/K=rH_n−2μ+O_r(u^(5/4)/√n). All assertions include the signed harmonic sumset by taking r=2 and translating by −H_n.

## Definitions and conventions (for this statement only)

All logarithms are natural. Throughout, n ≥ 2 is an integer tending to
infinity, p and p′ denote primes, and r ≥ 1 is a fixed integer.

- H_n = ∑_{k≤n} 1/k, L_n = lcm(1,…,n), rad(L_n) = ∏_{p≤n} p.
- V_r(n) = {∑_{k≤n} a_k/k : a_k ∈ {0,…,r}}.
- For each prime p ≤ n: Q_p = p^⌊log n/log p⌋ (the largest power of p not
  exceeding n), m_p = ⌊n/Q_p⌋ (so 1 ≤ m_p < p), c_p = L_n/Q_p (an integer
  prime to p), and
  S_p = {∑_{j≤m_p} a_j/j mod p : 0 ≤ a_j ≤ r integers},
  where 1/j is the inverse of j modulo p.
- A rational x is *locally admissible* if x = b/L_n for an integer b and
  s_p(x) := b/c_p mod p (division modulo p) belongs to S_p for every prime
  p ≤ n. The set of locally admissible points is invariant under x → x+1.
  A *locally admissible fractional part* is a locally admissible point of
  [0,1); K is their number. (One has K = (L_n/rad(L_n))∏_{p≤n}|S_p|.)
- For √n < p ≤ n (so Q_p = p and m_p = ⌊n/p⌋) and s ∈ S_p, d_p(s) is the
  minimum of the real number ∑_{j≤m_p} a_j/j over integer vectors
  (a_j)_{j≤m_p} with 0 ≤ a_j ≤ r and ∑_{j≤m_p} a_j/j ≡ s (mod p).
- (U_p)_{√n<p≤n} are independent random variables, U_p uniform on S_p, and
  X = ∑_{√n<p≤n} d_p(U_p)/p. μ = E[X], σ² = Var(X) with σ ≥ 0, and
  W = max X (the largest value X takes). These are explicit finite numbers
  for each n.
- Φ(z) = (2π)^(−1/2) ∫_{−∞}^z exp(−t²/2) dt.
- Asymptotic notation refers to n → ∞ with r, z, c fixed: O_r(f) is a
  quantity bounded in absolute value by a constant depending only on r
  times f; o(1) tends to 0; u^(3/2+o(1)) means u^(3/2+ε_n) with ε_n → 0.
- For an interval I that contains at least one and only finitely many
  locally admissible points, "the proportion of locally admissible points in
  I belonging to V_r(n)" is the number of locally admissible points of I that
  lie in V_r(n) divided by the number of locally admissible points of I. In
  (b) this holds for I_n for all large n, and the limit refers to these n.
- The signed harmonic sumset is {∑_{k≤n} ε_k/k : ε_k ∈ {−1,0,1}}, which
  equals V_2(n) − H_n; a rational y, whether or not it lies in the signed
  harmonic sumset, is called locally admissible when y + H_n is locally
  admissible for r = 2.

## Quantifiers, spelled out

For every fixed integer r ≥ 1:

(a) μ − (r/2)E = O_r(u·log log u/l), W − rE = O_r(u·log log u/l), and
    log(σ√n)/log u → 3/2.

(b) For every real z and every sequence of intervals I_n with centre
    μ + zσ and length h_n such that h_n/σ → 0 and h_n·L_n/rad(L_n) → ∞,
    the proportion of locally admissible points of I_n that belong to
    V_r(n) tends to Φ(z).

(c) For every fixed c > 0: [there is n_1 such that for all n ≥ n_1 every
    locally admissible point of [cu²/l, rH_n − cu²/l] lies in V_r(n)] holds
    if and only if c > r/2.

(d) |V_r(n)|/K = rH_n − 2μ + O_r(u^(5/4)/√n).

(e) Statements (a) to (d) for r = 2, translated by −H_n, are the
    corresponding statements for the signed harmonic sumset.
