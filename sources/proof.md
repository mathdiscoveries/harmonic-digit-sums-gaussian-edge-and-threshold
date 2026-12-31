# Harmonic sums with digits 0..r: a Gaussian edge, a sharp threshold, and a count

This document proves the statement of Section 0.1 in full. Two classical
results are cited without proof: the prime number theorem with a remainder
term, and the Lindeberg–Feller central limit theorem (Section 1). Every
other lemma is stated and proved here.

The companion program `verify.py` recomputes finite identities and finite
cases that illustrate the steps below (Section 6.3). The proof does not
rely on any computation.

Contents

    0  Statement, reading, conventions
    1  Cited results and their consequences (P1)-(P6)
    2  Part I: short covers of residues modulo a prime
    3  A counting lemma and a weighted prime sum
    4  Part II: the theorem
         Step 1  local conditions, the lower bound D, reflection, classes
         Step 2  levels, pools, the reservoir G
         Step 3  completion (Proposition 4.1) and the sandwich
         Step 4  upper bounds for W and mu
         Step 5  injective blocks and their variance
         Step 6  lower bounds for W and mu; the size of sigma
         Step 7  the Gaussian law, the threshold, the count, signed sums
    5  Remarks: uniformity, the small primes, the case c = r/2
    6  Dependencies of thresholds; points checked line by line; finite checks


## 0. Statement, reading, conventions

### 0.1 Statement

Fix an integer r≥1. With the notation below, as n tends to infinity, put l=log n, u=log l and E=(u²/2+u log u)/l. Then μ=(r/2)E+O_r(u log log u/l), W=rE+O_r(u log log u/l), and σ=n^(-1/2)u^(3/2+o(1)). For every real z and every sequence of intervals I_n centered at μ+zσ with lengths h_n satisfying h_n/σ→0 and h_n L_n/rad(L_n)→∞, the proportion of locally admissible points in I_n belonging to V_r(n) tends to Φ(z), the standard normal distribution function. Moreover, for every fixed c>0, all locally admissible points in [cu²/l,rH_n−cu²/l] belong to V_r(n) for all sufficiently large n if and only if c>r/2. Finally, if K is the number of locally admissible fractional parts, then |V_r(n)|/K=rH_n−2μ+O_r(u^(5/4)/√n). All assertions include the signed harmonic sumset by taking r=2 and translating by −H_n.

### 0.2 Notation of the statement

All logarithms are natural. H_n = ∑_{k≤n} 1/k, L_n = lcm(1,…,n),
rad(L_n) = ∏_{p≤n} p, V_r(n) = {∑_{k≤n} a_k/k : a_k ∈ {0,…,r}}. For each
prime p ≤ n: Q_p = p^⌊log n/log p⌋ is the largest power of p not exceeding
n, m_p = ⌊n/Q_p⌋, c_p = L_n/Q_p, and
S_p = {∑_{j≤m_p} a_j/j mod p : 0 ≤ a_j ≤ r}, with inverses modulo p. Since
Q_p ≤ n < p·Q_p, we have 1 ≤ m_p ≤ p−1, and c_p is an integer prime to p.
A rational x is locally admissible if x = b/L_n with b ∈ Z and
s_p(x) := b/c_p mod p lies in S_p for every prime p ≤ n. For a prime p with
√n < p ≤ n one has p² > n ≥ p, so Q_p = p and m_p = ⌊n/p⌋ (Q_p, m_p and S_p
are defined only for p ≤ n); for s ∈ S_p, d_p(s) is the least real
value of ∑_{j≤m_p} a_j/j over vectors (a_j) ∈ {0,…,r}^{m_p} whose residue
∑ a_j/j mod p equals s. With (U_p)_{√n<p≤n} independent, U_p uniform on
S_p, X = ∑_{√n<p≤n} d_p(U_p)/p, μ = E X, σ² = Var X (σ ≥ 0), W = max X.
Φ is the standard normal distribution function. The signed harmonic sumset
is {∑_{k≤n} ε_k/k : ε_k ∈ {−1,0,1}}. Every rational y, whether or not it
lies in the signed sumset, is called locally admissible (for the signed
sumset) when y + H_n is locally admissible for r = 2; the test is the same
translated test for points inside and outside the sumset. (For example, at
n = 3 the point y = −5/3 is not in the signed sumset, since y + H_3 = 1/6
is not in V_2(3), whose least nonzero elements are 1/3 and 1/2; but 1/6 is
locally admissible for r = 2: here L_3 = 6, b = 1, s_2(1/6) = 1/3 ≡ 1 and
S_2 = {0, 1}, s_3(1/6) = 1/2 ≡ 2 and S_3 = {0, 1, 2}. So y is locally
admissible.)

### 0.3 How the statement is read

Asymptotic statements are for n → ∞ with r, z, c fixed. There are five
assertions:

    (a) the sizes of μ, W and σ;
    (b) the Gaussian law for the proportion of admissible points of I_n
        that lie in V_r(n);
    (c) the threshold c = r/2;
    (d) the count |V_r(n)|/K;
    (e) the transfer to the signed sumset.

"σ = n^(−1/2)u^(3/2+o(1))" means log(σ√n)/log u → 3/2. In (c), "for all
sufficiently large n" means: there is n_1 (depending on r and c) such that
for every n ≥ n_1 every locally admissible point of [cu²/l, rH_n − cu²/l]
lies in V_r(n). "Locally admissible fractional parts" are the locally
admissible points of [0,1); the admissible set is invariant under x → x+1
(Step 1d), so K is the number of admissible points in any half-open
interval of length 1.

"The proportion of locally admissible points in I belonging to V_r(n)" is
defined for an interval I that contains at least one and only finitely many
locally admissible points; it is the quotient of the two counts. A bounded
interval contains only finitely many admissible points (they lie in the
discrete set L_n^(−1)Z), and it may contain none: for n = 2 the admissible
points are the half-integers and integers, and I = [1/8, 1/4] contains
none. An unbounded interval contains infinitely many (the admissible set is
invariant under x → x+1). In (b), I_n has finite length h_n, and Step 7b
shows that for all large n it contains at least one admissible point; the
limit in (b) is the limit of the proportions at these n, which are defined
for all large n.

No detail of the statement needed to be changed.

### 0.4 Conventions

- p, p′, p″ denote primes; q denotes a prime power p^a with a ≥ 1. Inside
  Part I (Section 2) the letter s denotes a prime as well; from Section 4
  on, s denotes a residue, as in the statement.
- v_p is the p-adic valuation on Q. A rational y is p-integral if
  v_p(y) ≥ 0, and then "y mod p" is its image in Z/p. den(y) is the
  denominator of y in lowest terms.
- For an integer d ≥ 2, P*(d) is the largest prime power dividing d (the
  largest p^{v_p(d)}); P*(1) = 1.
- K_y = lcm(1,…,⌊y⌋) for real y ≥ 1. (Subscripted K is this lcm; the bare
  letter K is the count of the statement.) An integer d divides K_y if and
  only if every prime power dividing d is ≤ y.
- For a finite set B of positive integers, w(B) = ∑_{b∈B} 1/b; it is a real
  number, and is also read modulo a prime dividing no element of B.
- [N] = {1,…,N}. θ denotes a real number with |θ| ≤ 1, not the same at
  each occurrence. "Absolute" means: depending on nothing.
- l = log n, u = log l.
- An empty sum is 0.


## 1. Cited results and their consequences

### 1.1 Cited: the prime number theorem with a remainder

Let θ(t) = ∑_{p≤t} log p.

**(PNT)** There is an absolute constant C_P such that
|θ(t) − t| ≤ C_P·t/(log t)² for all t ≥ 2.

(This is implied by the de la Vallée Poussin error term
θ(t) = t + O(t·exp(−c√log t)).)

### 1.2 Cited: the Lindeberg–Feller theorem

**(LF)** For each n let Y_{n,1},…,Y_{n,k_n} be independent real random
variables with mean 0 and finite variances, and s_n² = ∑_i Var Y_{n,i} > 0.
If for every ε > 0

    s_n^(−2) ∑_i E[ Y_{n,i}² ; |Y_{n,i}| > ε s_n ] → 0,

then P(∑_i Y_{n,i} ≤ t·s_n) → Φ(t) for every real t.

**Consequence.** If t_n → t then P(∑_i Y_{n,i} ≤ t_n s_n) → Φ(t). Indeed,
for ε > 0 and n large, t − ε ≤ t_n ≤ t + ε, so the probability lies between
P(∑ ≤ (t−ε)s_n) and P(∑ ≤ (t+ε)s_n), whose limits are Φ(t∓ε); let ε → 0
and use the continuity of Φ.

### 1.3 Consequences of (PNT)

**(P1) ψ and the lcm.** Let ψ(t) = ∑_{p^a≤t, a≥1} log p. The exponent of p
in K_t is the number of a ≥ 1 with p^a ≤ t, so log K_t = ψ(t). Also
ψ(t) − θ(t) = ∑_{a≥2} θ(t^(1/a)); only a ≤ log t/log 2 contribute, and each
term is at most θ(√t) ≤ √t·log t. So 0 ≤ ψ(t) − θ(t) ≤ 2√t(log t)², and
ψ(t)/t → 1 by (PNT). Fix an absolute t_ψ ≥ 2 with

    0.9t ≤ ψ(t) ≤ 2t   for t ≥ t_ψ.

**(P2) Counting primes.** By partial summation,
π(t) = θ(t)/log t + ∫_2^t θ(s)/(s(log s)²) ds. Since θ(s) ≤ (1+C_P)s and
∫_2^t ds/(log s)² = O(t/(log t)²), (PNT) gives
π(t) = t/log t + O(t/(log t)²). Hence π(t) log t/t → 1 and
(π(2t) − π(t))·log t/t → 1. Fix an absolute t_π ≥ 2 with
π(t) ≤ 2t/log t and π(2t) − π(t) ≥ t/(2 log t) for t ≥ t_π.

**(P3) Mertens' first estimate.** Let A(t) = ∑_{p≤t} (log p)/p. There is an
absolute C_M ≥ 1 with A(t) = log t + R(t), |R(t)| ≤ C_M for all t ≥ 1.
Proof: for t ≥ 2, A(t) = θ(t)/t + ∫_2^t θ(s)s^(−2) ds. Write
θ(s) = s + e(s), |e(s)| ≤ C_P s/(log s)². Then
A(t) = 1 + e(t)/t + log t − log 2 + ∫_2^t e(s)s^(−2) ds, and
|∫_2^t e(s)s^(−2) ds| ≤ C_P∫_2^∞ ds/(s(log s)²) = C_P/log 2. For
1 ≤ t < 2, A(t) = 0 and 0 ≤ log t < 1.

**(P4) Mertens' second estimate.** There is an absolute B_1 with
∑_{p≤t} 1/p = log log t + B_1 + R_2(t), |R_2(t)| ≤ 2C_M/log t (t ≥ 2).
Proof: partial summation from (P3) gives
∑_{p≤t} 1/p = A(t)/log t + ∫_2^t A(s)/(s(log s)²) ds
= 1 + R(t)/log t + log log t − log log 2 + ∫_2^t R(s)/(s(log s)²) ds.
The last integral converges as t → ∞, with tail beyond t at most
C_M/log t. Put B_1 = 1 − log log 2 + ∫_2^∞ R(s)/(s(log s)²) ds.

**(P5) Squares of primes.** There is ε_5(y) → 0 (y → ∞) with
∑_{p>y} p^(−2) ≤ (1 + ε_5(y))/(y log y) for y ≥ 2.
Proof: write π(s) = (1 + ε(s))s/log s, and ε*(y) = sup_{s≥y}|ε(s)|, which
tends to 0 by (P2). By partial summation,
∑_{p>y} p^(−2) = −π(y)/y² + 2∫_y^∞ π(s)s^(−3) ds
≤ −(1 − ε*(y))/(y log y) + 2(1 + ε*(y))∫_y^∞ ds/(s² log s),
and ∫_y^∞ ds/(s² log s) ≤ (1/log y)∫_y^∞ s^(−2) ds = 1/(y log y). So
ε_5 = 3ε* works.

**(P6) Higher prime powers (elementary).** (i) For real t ≥ 1, the number of
prime powers p^a ≤ t with a ≥ 2 is at most √t + t^(1/3) log t/log 2 (for
a = 2 at most √t choices of p; for a ≥ 3, p ≤ t^(1/3) and a ≤ log t/log 2;
for t ≥ 1 the bound is ≥ 0, as log t ≥ 0). (For 0 < t < 1 the count is 0
but the expression can be negative, e.g. 1/2 − 2(1/4)^(1/3) < 0 at
t = 1/4; this range is never used: (i) is applied only at t = y ≥ 1 in
Lemma 2.4.) (ii) For real
Y ≥ 1, the sum of 1/p^a over prime powers p^a > Y with a ≥ 2 is at most
6/√Y. Proof of (ii): for a prime p let a_0 ≥ 2 be least with p^(a_0) > Y;
then ∑_{a≥a_0} p^(−a) ≤ 2p^(−a_0). If p ≤ √Y, then p^(−a_0) < 1/Y and there
are at most √Y such p: total ≤ 2/√Y. If p > √Y then a_0 = 2, and
∑_{p>√Y} 2p^(−2) ≤ 2∑_{k>√Y} k^(−2) ≤ 2/⌊√Y⌋ ≤ 4/√Y.


## 2. Part I: short covers of residues modulo a prime

**Theorem 2.6 (short cover).** There are absolute constants C_0 ≥ 1 and p_0
such that for every prime p ≥ p_0 and every residue h modulo p there is a
set B of distinct positive integers with

    (1) every b ∈ B satisfies b ≤ C_0·log p·log log p·(log log log p)^12,
        and p ∤ b;
    (2) ∑_{b∈B} b^(−1) ≡ h (mod p);
    (3) 1/4 ≤ ∑_{b∈B} 1/b ≤ 1/2 (real sum).

The method (random subset sums of inverses of auxiliary primes, a
projection to a rational grid, and an adaptive elimination of the grid
denominators) follows P. Chen, *Sharp two-term capacity asymptotics for
Egyptian fractions via rational grid representations*, hexagonmath
2611.01225v1, where a cover of this height is used for the digit set {0,1}.
Theorem 1.3, equation (3), gives the same height and mass interval.
Compare Lemma 2.1 for auxiliary primes, Lemma 3.1 for mixed radix and
Lemmas 4.1 and 4.2 for projection and the adaptive bound. We only need
the upper bound in that theorem. All proofs are given below.
We choose constants to simplify the estimates.

### 2.1 Cover functions

A *cover function* is a nondecreasing Ψ: [2,∞) → [1,∞) such that for every
prime s and every residue h mod s there is a set B of distinct positive
integers, each ≤ Ψ(s) and none divisible by s, with w(B) ≡ h (mod s) and
real w(B) ≤ 1.

Ψ(t) = t is a cover function: take B = ∅ for h = 0 and otherwise B = {b}
with b ∈ [s−1], b ≡ h^(−1) (mod s).

### 2.2 Lemma 2.1 (auxiliary primes)

**Lemma 2.1.** Let x be real with λ = log x ≥ 40, M = ⌈λ^12⌉, k = ⌈λ^10⌉.
Let s ≤ x be a prime and P a set of k distinct primes in [M, 2M], none equal
to s. Then every residue modulo s equals ∑_{b∈B} b^(−1) (mod s) for some
B ⊆ P.

*Proof.* For b ∈ P let b̄ be the inverse of b mod s. Let (ξ_b)_{b∈P} be
independent, uniform on {0,1}, and Y = ∑_b ξ_b b̄ (mod s). With
e(y) = exp(2πiy), orthogonality of the characters of Z/s gives, for every
residue a,

    P(Y = a) = s^(−1) ∑_{t mod s} e(−ta/s) ∏_{b∈P} (1 + e(t b̄/s))/2.

The term t = 0 is 1, and |(1 + e(y))/2| = |cos πy|. Hence

    P(Y = a) ≥ s^(−1)(1 − ∑_{t=1}^{s−1} ∏_{b∈P} |cos(π t b̄/s)|).       (2.1)

It suffices to show that each product in (2.1) is < 1/s; then the sum over
the s − 1 values of t is < 1 and P(Y = a) > 0 for every a.

Fix t ∈ {1,…,s−1}. For b ∈ P let v_b be the integer in (−s/2, s/2] with
v_b ≡ t b̄ (mod s); then |cos(π t b̄/s)| = cos(π|v_b|/s) with
π|v_b|/s ∈ [0, π/2]. Put η = λ^(−4) and call b *bad* if |v_b| ≤ ηs.

*Count of bad b.* If b is bad, then b v_b ≡ t (mod s), so b v_b = t + js
for an integer j; and |js| ≤ b|v_b| + t < 2M·ηs + s, so |j| ≤ 2Mη + 1.
The integer N_j = t + js is non-zero (0 < t < s), satisfies
|N_j| ≤ (2Mη + 2)s ≤ (2Mη + 2)x, and is divisible by b. All bad b with the
same j are distinct primes ≥ M dividing N_j, and a non-zero integer N has
at most log|N|/log M distinct prime factors ≥ M. There are at most
2(2Mη + 1) + 1 = 4Mη + 3 values of j. Hence

    #bad ≤ (4Mη + 3)·log((2Mη + 2)x)/log M.

Now M ≤ λ^12 + 1 gives Mη ≤ λ^8 + λ^(−4), so 4Mη + 3 ≤ 4.5λ^8 for λ ≥ 40;
log((2Mη + 2)x) ≤ log(2λ^8 + 4) + λ ≤ 2λ for λ ≥ 40 (the function
λ − log(2λ^8 + 4) is increasing for λ ≥ 8 and positive at λ = 40); and
log M ≥ 12 log λ ≥ 1. So #bad ≤ 9λ^9 ≤ λ^10/2 ≤ k/2 (as λ ≥ 18).

*The product.* For 0 ≤ y ≤ π/2, cos y ≤ exp(−y²/2): at y = π/2 the left
side is 0; for 0 ≤ y < π/2 the function f(y) = log cos y + y²/2 has f(0) = 0
and f′(y) = y − tan y ≤ 0. At least k/2 elements b ∈ P are not bad, and for
them π|v_b|/s > πη and cos(π|v_b|/s) ≤ cos(πη) ≤ exp(−π²η²/2). All other
factors are ≤ 1. Hence

    ∏_{b∈P} |cos(π t b̄/s)| ≤ exp(−(π²η²/2)(k/2)) ≤ exp(−(π²/4)λ^(−8)λ^10)
                            = exp(−(π²/4)λ²) < exp(−λ) = 1/x ≤ 1/s.   ∎

### 2.3 A first cover function

By (P2), for M ≥ t_π the interval [M, 2M] contains at least M/(2 log M)
primes, and M/(2 log M) ≥ λ^12/(2 log(2λ^12)) ≥ λ^10 + 2 ≥ k + 1 for
λ ≥ 40 (the middle inequality holds at λ = 40 and the ratio of the two
sides increases with λ). Fix an absolute s_0 ≥ e^40 such that for every
x ≥ s_0, with M, k as in Lemma 2.1, the interval [M, 2M] contains at least
k + 1 primes and 2M < x.

**Lemma 2.1′.** Φ_0(t) = s_0 + 2 + 2(log t)^12 is a cover function.

*Proof.* Φ_0 is nondecreasing and ≥ 1. Let s be prime and h a residue.
If s ≥ s_0: apply Lemma 2.1 with x = s, and P any k of the primes in
[M, 2M] (none equals s, since 2M < s). The resulting B ⊆ P consists of
distinct primes ≠ s, each ≤ 2M ≤ 2λ^12 + 2 ≤ Φ_0(s), and
w(B) ≤ k/M ≤ (λ^10 + 1)/λ^12 ≤ 1. If s < s_0: B = ∅ (h = 0) or B = {b} with
b ∈ [s−1], b ≡ h^(−1); then b < s_0 ≤ Φ_0(s), s ∤ b and w(B) ≤ 1.   ∎

### 2.4 Lemma 2.2 (mixed radix), Lemma 2.3 (projection), Lemma 2.4 (adaptive grid)

**Lemma 2.2.** Let J ≥ 1 be an integer and ρ rational with 0 ≤ ρ < 1 and
K_J ρ ∈ Z. Then ρ = ∑_{d∈𝒟} 1/d for a set 𝒟 of distinct positive integers
each dividing K_J.

*Proof.* For J = 1, K_J = 1 and ρ = 0: take 𝒟 = ∅. Let J ≥ 2 and let
q_1 < … < q_N be the prime powers in [2, J], q_i = s_i^(a_i). Since K_q =
s·K_{q−1} when q is a power of the prime s and K_m = K_{m−1} when m is not a
prime power, K_{q_i} = s_1⋯s_i and K_J = K_{q_N}.

Digits: t = K_J ρ is an integer in [0, s_1⋯s_N). Put t_N = t and, for
i = N, N−1, …, 1, divide: t_i = s_i t_{i−1} + u_i with 0 ≤ u_i ≤ s_i − 1.
Then 0 ≤ t_i < s_1⋯s_i, so t_0 = 0, and unwinding,

    ρ = t/(s_1⋯s_N) = ∑_{i=1}^N u_i/(s_1⋯s_i) = ∑_{i=1}^N u_i/K_{q_i}.

Unit fractions: for u_i ≥ 1 put d_i = K_{q_i}/u_i. This is an integer,
because 1 ≤ u_i ≤ q_i − 1 so u_i | K_{q_i−1} | K_{q_i}. So
ρ = ∑_{u_i≥1} 1/d_i, and d_i | K_J.

Distinctness: v_{s_i}(K_{q_i}) = a_i and s_i ∤ u_i, so the exact power of
s_i in d_i is q_i. For s′ ≠ s_i the power of s′ in d_i divides the power of
s′ in K_{q_i}, which is a power of s′ that is ≤ q_i and ≠ q_i. Hence
P*(d_i) = q_i, and the d_i are distinct.   ∎

**Lemma 2.3.** Let p be prime and y ≥ 1 an integer with y < p and
K_y > 4p. For every residue h mod p there is a rational ρ with K_y ρ ∈ Z,
1/4 ≤ ρ ≤ 1/2, and ρ ≡ h (mod p).

*Proof.* K_y is prime to p (y < p). The interval [K_y/4, K_y/2] has length
K_y/4 > p, so it contains p consecutive integers, one of which, t, satisfies
t ≡ h K_y (mod p). Put ρ = t/K_y.   ∎

**Lemma 2.4.** Let Ψ be a cover function and J_1 ≥ 1 with

    Ψ(q)·(√q + 2) < q   for all real q > J_1.                        (2.2)

There is y_1 = y_1(Ψ, J_1) such that for every integer y ≥ y_1 and every
rational ρ_0 with K_y ρ_0 ∈ Z and 1/4 ≤ ρ_0 ≤ 1/2 there is a set 𝒟 of
distinct positive integers with ρ_0 = ∑_{d∈𝒟} 1/d, every d | K_y, and every
d ≤ 3yΨ(y).

*Proof.* Let J = ⌊(log y)/2⌋, and choose y_1 so that for y ≥ y_1:
(A) J > J_1 and J ≥ t_ψ; (B) 2/√J + (π(y) + √y + y^(1/3) log y/log 2)/y
≤ 1/4. ((B) holds for large y by (P2).)

Let q run through the prime powers in (J, y] in decreasing order, q = s^a.
We keep a residual ρ (initially ρ_0) and a set 𝒟_1 (initially empty), with

    (Inv) when q's turn comes, K_q ρ ∈ Z.

Initially q is the largest prime power ≤ y and K_q = K_y, so (Inv) holds.

*The step at q = s^a.* Let τ = min(√q, y/q) > 0 and let t_q be the smaller
of ⌈τ⌉, ⌈τ⌉ + 1 that is not divisible by s. Then τ ≤ t_q < τ + 2, s ∤ t_q.
By (Inv), v_s(den ρ) ≤ a, so qρ is s-integral. Since Ψ is a cover function,
there is a set B of distinct integers in [1, Ψ(s)], none divisible by s,
with w(B) ≡ t_q·(qρ) (mod s) and real w(B) ≤ 1. Put
ρ′ = ρ − ∑_{b∈B} 1/(q t_q b) and add the integers q t_q b (b ∈ B) to 𝒟_1.

For b ∈ B, as s ≤ q, Ψ is nondecreasing, and q > J > J_1,

    t_q·b ≤ (√q + 2)Ψ(s) ≤ (√q + 2)Ψ(q) < q.                          (2.3)

*(Inv) is preserved*, i.e. K_{q−1}ρ′ ∈ Z. At the prime s:
qρ′ = qρ − t_q^(−1) w(B), where all terms are s-integral, and modulo s this
is qρ − t_q^(−1) t_q qρ = 0; so v_s(qρ′) ≥ 1 and the power of s in den ρ′ is
≤ s^(a−1) ≤ q − 1. At s′ ≠ s: the power of s′ in den(1/(q t_q b)) equals its
power in t_q b, which is ≤ t_q b < q by (2.3); the power of s′ in den ρ is
≤ q by (Inv) and is not q (q is a power of s), so it is ≤ q − 1. So every
prime power dividing den ρ′ is ≤ q − 1, which is K_{q−1}ρ′ ∈ Z. The next
prime power q′ < q satisfies K_{q′} = K_{q−1}, so (Inv) holds at its turn;
after the least prime power q > J, K_{q−1} = K_J.

*The new denominators* d = q t_q b. The exact power of s in d is q (s ∤ t_q,
s ∤ b), so the powers of s dividing d are s^e with e ≤ a, and those with
e < a are ≤ q/s < q (they divide d but need not divide t_q b: for
y = q = 2^a with a ≥ 3 and ρ_0 = 1/4 + 1/q, the first step has
τ = t_q = 1 and qρ_0 = q/4 + 1 odd, B = {1} is a valid choice, and it gives
d = q, with 2 | d but 2 ∤ t_q b = 1). For a prime s′ ≠ s, the exact power of s′ in d is its exact
power in t_q b, so every power of s′ dividing d divides t_q b and is
≤ t_q b < q by (2.3). So P*(d) = q ≤ y and d | K_y. Denominators from different q have
different P*; for the same q they differ because the b do. Moreover
d ≤ q t_q Ψ(s) < (qτ + 2q)Ψ(y) ≤ 3yΨ(y), as qτ ≤ y and q ≤ y.

*Total subtracted.* At q it is w(B)/(q t_q) ≤ 1/(qτ) = max(q^(−3/2), 1/y).
Using ∑_{k>J} k^(−3/2) ≤ 2/√J and (P6)(i), the total over q ∈ (J, y] is at
most 2/√J + (π(y) + √y + y^(1/3) log y/log 2)/y ≤ 1/4 by (B).

*The end.* The final residual ρ_J satisfies 0 ≤ ρ_0 − 1/4 ≤ ρ_J ≤ ρ_0 < 1
and K_J ρ_J ∈ Z. Lemma 2.2 gives ρ_J = ∑_{d∈𝒟_2} 1/d with distinct d | K_J.
These have P*(d) ≤ J, so they differ from the elements of 𝒟_1 (P* > J);
they divide K_y; and by (A) and (P1), d ≤ K_J = e^(ψ(J)) ≤ e^(2J) ≤ y ≤
3yΨ(y). Put 𝒟 = 𝒟_1 ∪ 𝒟_2; by construction ρ_0 = ∑_{d∈𝒟} 1/d.   ∎

(The multiplier t_q is what keeps the total small: with t_q = 1 the amount
at q would be up to 1/q, and ∑ 1/q over primes in (J, y] does not tend to 0.
Three properties of t_q are used at once: t_q b < q, s ∤ t_q, and
q t_q ≥ qτ = min(q^(3/2), y).)

### 2.5 Lemma 2.5 (one round) and the proof of Theorem 2.6

**Lemma 2.5.** Let Ψ be a cover function satisfying (2.2) for some J_1. For
t ≥ 2 put y_t = ⌈2 log t⌉ (an integer ≥ 2). There is p_1 = p_1(Ψ, J_1) such
that Ψ⁺(t) = p_1 + 3y_tΨ(y_t) is a cover function. Moreover, for every prime
p ≥ p_1 and every residue h, B can be chosen with all elements dividing
K_{y_p} and with w(B) ∈ [1/4, 1/2].

*Proof.* Ψ⁺ is nondecreasing and ≥ 1. Choose p_1 such that for every prime
p ≥ p_1, with y = y_p: y < p, y ≥ y_1(Ψ, J_1), y ≥ t_ψ, and
0.8 log p ≥ log 4. Let p ≥ p_1 and h be given. By (P1),
log K_y = ψ(y) ≥ 0.9y ≥ 1.8 log p ≥ log(4p), and K_y ≠ 4p since p ∤ K_y; so
K_y > 4p. Lemma 2.3 gives ρ_0 ∈ [1/4, 1/2] with K_yρ_0 ∈ Z and ρ_0 ≡ h;
Lemma 2.4 gives 𝒟 with ρ_0 = ∑_{d∈𝒟} 1/d, each d | K_y and
d ≤ 3yΨ(y) ≤ Ψ⁺(p). Since y < p, no d is divisible by p, and reducing
modulo p gives w(𝒟) ≡ h. Take B = 𝒟. For primes s < p_1 use ∅ or a
singleton in [s−1], whose element is < p_1 ≤ Ψ⁺(s).   ∎

*Proof of Theorem 2.6.* First iteration. Φ_0 (Lemma 2.1′) is a cover function and
Φ_0(q)(√q + 2)/q → 0, so (2.2) holds for some absolute J_1. Lemma 2.5 gives
the cover function Φ_1(t) = p_1 + 3y_tΦ_0(y_t). For t ≥ 16: y_t ≤ 2 log t + 1
≤ 3 log t, log log t ≥ 1.01, and log y_t ≤ log log t + log 3 ≤
2.1 log log t; so Φ_0(y_t) ≤ (s_0 + 2 + 2·2.1^12)(log log t)^12 and

    Φ_1(t) ≤ C_1·log t·(log log t)^12   (t ≥ 16)                       (2.4)

with the absolute C_1 = p_1 + 9(s_0 + 2 + 2·2.1^12).

In the second iteration, by (2.4), Φ_1(q)(√q + 2)/q → 0, so (2.2) holds for Φ_1 with some
absolute J_1′, and Lemma 2.5 gives the cover function
Φ_2(t) = p_2 + 3y_tΦ_1(y_t), together with, for every prime p ≥ p_2 and
every h, a set B with w(B) ≡ h, w(B) ∈ [1/4, 1/2], all elements dividing
K_{y_p} (hence prime to p, as y_p < p) and ≤ 3y_pΦ_1(y_p).

If log log log t ≥ 1 (so log t ≥ e^e > 15 and y_t ≥ 31): y_t ≤ 3 log t,
log y_t ≤ 2 log log t, log log y_t ≤ log 2 + log log log t ≤
2 log log log t, and by (2.4)
3y_tΦ_1(y_t) ≤ 9 log t·C_1·2 log log t·2^12(log log log t)^12.
With C_0 = 9·2^13·C_1 + 1 and p_0 ≥ p_2 chosen with log log log p_0 ≥ 1 and
p_2 ≤ log p_0,

    Φ_2(t) ≤ C_0·log t·log log t·(log log log t)^12   (t ≥ p_0),       (2.5)

and the sets B above satisfy (1)–(3) for every prime p ≥ p_0.   ∎

### 2.6 What Part II uses

Fix the absolute cover function Φ = Φ_2 and the constants C_0, p_0 of
(2.5). For every odd prime p put F_p = min(⌊Φ(p)⌋, p − 1).

**Corollary 2.7.** For every odd prime p and every residue h mod p there is
B ⊆ [F_p] with w(B) ≡ h (mod p) and real w(B) ≤ 1. Moreover F_p < p,
F_p ≤ Φ(p), and for n ≥ p_0 and every odd prime p ≤ n (F_p is not defined
at p = 2, and is never used there),

    F_p ≤ Φ(n) ≤ F := C_0·l·u·(log u)^12.                               (2.6)

*Proof.* If ⌊Φ(p)⌋ ≤ p − 1, the cover-function property gives B of integers
≤ Φ(p), i.e. B ⊆ [F_p]. Otherwise F_p = p − 1 and B = ∅ or a singleton in
[p−1] works. (2.6) is the monotonicity of Φ and (2.5) at t = n.   ∎

*Remark (on the height).* Step 4 needs log F = u + log u + O(log log u):
the main term of μ is (r/2)(log F)²/(2l), and only an error
O(u log log u/l) is allowed. So the height must be l·u·(log u)^O(1); the
exponent 12 could be any constant.


## 3. A counting lemma and a weighted prime sum

### 3.1 Lemma 3.1 (counting)

For real z ≥ 1 write V_r(z) = V_r(⌊z⌋).

**Lemma 3.1.** There is an absolute z_0 such that for every integer z ≥ z_0
and every integer r ≥ 1, log|V_r(z)| ≤ 6 log(r+1)·z log log z/log z.

*Proof.* Let Y = z/log z and let 𝒟_z be the set of k ≤ z having a prime
power divisor > Y. Write x = ∑_{k≤z} a_k/k as x′ + x″, with x′ the sum over
k ∉ 𝒟_z and x″ over k ∈ 𝒟_z. For k ∉ 𝒟_z every prime power dividing k is
≤ Y, so k | K_Y; hence x′ ∈ K_Y^(−1)Z ∩ [0, rH_z], at most 1 + rK_YH_z
values. x″ is determined by (a_k)_{k∈𝒟_z}: at most (r+1)^{|𝒟_z|} values. So

    |V_r(z)| ≤ (1 + rK_YH_z)(r+1)^{|𝒟_z|}.                              (3.1)

Each k ∈ 𝒟_z is a multiple of a prime power q with Y < q ≤ z, so
|𝒟_z| ≤ ∑_{Y<q≤z} z/q. By (P4) and (P6)(ii),
|𝒟_z| ≤ z(log log z − log log Y + 4C_M/log Y) + 6z/√Y. Here
log log z − log log Y = −log(1 − log log z/log z) ≤ 2 log log z/log z once
log log z/log z ≤ 1/2; log Y ≥ (log z)/2; and 6z/√Y = 6√(z log z). Hence
|𝒟_z| ≤ 3z log log z/log z for z ≥ z_0.

By (P1), log K_Y = ψ(Y) ≤ 2Y = 2z/log z (Y ≥ t_ψ), and H_z ≤ 1 + log z, so
log(1 + rK_YH_z) ≤ log(2r) + 2z/log z + log(1 + log z). For z ≥ z_0 we have
2z/log z + log(1 + log z) ≤ (log 2)·X and X ≥ 1, where
X = z log log z/log z; with log(2r) ≤ 2 log(r+1) the right side is at most
2 log(r+1)X + log(r+1)X = 3 log(r+1)X. Adding log(r+1)|𝒟_z| ≤ 3 log(r+1)X
proves the claim.   ∎

### 3.2 Lemma 3.2 (a weighted prime sum)

**Lemma 3.2.** Let n ≥ 16, 1 < Z′ ≤ √n real, L = log Z′ (so 0 < L ≤ l/2),
y = n/Z′, and m_p = ⌊n/p⌋ for primes p ≤ n. Then:

    (3.2) 0 < H_{m_p} − log(n/p) ≤ 1 for every prime p ≤ n;
    (3.3) ∑_{y<p≤n} 1/p ≤ 2L/l + 6C_M/l;
    (3.4) ∑_{y<p≤n} log(n/p)/p = I(L) + θ·4C_M L/l, where
          I(L) = ∫_0^L v/(l−v) dv = −L − l log(1 − L/l) and
          L²/(2l) ≤ I(L) ≤ L²/(2l) + 2L³/(3l²);
    (3.5) ∑_{y<p≤n} H_{m_p}/p = L²/(2l)
                         + θ·(2L³/(3l²) + (4C_M + 2)L/l + 6C_M/l).

*Proof.* (3.2): for an integer m ≥ 1, log(m+1) < H_m ≤ 1 + log m; apply it
with m = ⌊n/p⌋, for which m ≤ n/p < m + 1.

(3.3): by (P4), the sum is log log n − log log y + R_2(n) − R_2(y). Since
log y = l − L ≥ l/2, |R_2(n) − R_2(y)| ≤ 2C_M/l + 4C_M/l, and
log log n − log log y = −log(1 − L/l) ≤ 2L/l since L/l ≤ 1/2.

(3.4): let g(t) = l/log t − 1 = log(n/t)/log t on [y, n] (here
y ≥ √n ≥ 4 > 1, so log t > 0); it is nonnegative (positive on [y, n) and
zero at t = n), C¹ and decreasing, g(n) = 0, g(y) = L/(l − L) ≤ 2L/l. With A, R as in (P3),

    ∑_{y<p≤n} log(n/p)/p = ∑_{y<p≤n} g(p)(log p)/p = ∫_{(y,n]} g dA
                          = ∫_y^n g(t) dt/t + ∫_{(y,n]} g dR.

Integration by parts gives ∫_{(y,n]} g dR = g(n)R(n) − g(y)R(y) −
∫_y^n R(t)g′(t) dt, so |∫ g dR| ≤ C_M g(y) + C_M∫_y^n|g′| = 2C_M g(y) ≤
4C_M L/l. In the main integral put t = n e^(−v): log t = l − v,
g = v/(l−v), dt/t = −dv, and v runs from L to 0; so it equals I(L). The
closed form is ∫ (l/(l−v) − 1) dv. Finally v/(l−v) = v/l + v²/(l(l−v)) with
0 ≤ v²/(l(l−v)) ≤ 2v²/l² for 0 ≤ v ≤ l/2, which gives the bounds for I(L).

(3.5): add (3.4) and the sum of (3.2) over the primes, bounded by (3.3).   ∎

Two uses. In Steps 4 and 6, L is of size u, and (3.5) reads
L²/(2l) + O(u/l). In Step 3a, Z′ = √n and L = l/2; then (3.4) is used in its
exact form, I(l/2) = (log 2 − 1/2)l.


## 4. Part II: the theorem

Throughout, r ≥ 1 is fixed, and "for n large" means for n beyond a
threshold that depends on r only, unless another dependence is named
(Section 6.1 lists them). For a prime p ≤ n we use Q_p, m_p, c_p, S_p as in
Section 0.2, and

    Λ = L_n^(−1)Z,   δ = rad(L_n)/L_n,   M_0 = ∏_{p≤√n} Q_p.

For x = b/L_n ∈ Λ, Q_p x = b/c_p is p-integral and

    s_p(x) = (Q_p x) mod p,

so s_p: Λ → Z/p is a group homomorphism. F = F(n) = C_0 l u (log u)^12 and
the heights F_p ≤ F are those of Corollary 2.7; for n large, n ≥ p_0 and
F ≤ √n/2.

### Step 1. Local conditions, the lower bound D, reflection, classes

**(1a) Residue formula; necessity.** If x = ∑_{k≤n} a_k/k with integers a_k,
then for every prime p ≤ n

    s_p(x) = ∑_{j≤m_p} a_{Q_p j}/j   (mod p).                            (4.1)

Indeed Q_p x = ∑_k a_k Q_p/k. If Q_p ∤ k then v_p(k) < v_p(Q_p), so
v_p(Q_p/k) ≥ 1 and Q_p/k ≡ 0 (mod p). The multiples of Q_p in [n] are
Q_p j with 1 ≤ j ≤ m_p, and for them Q_p/k = 1/j with j < p.

If all a_k ∈ {0,…,r}, the right side of (4.1) is in S_p. So every element
of V_r(n) is locally admissible.

**(1b) The lower bound D.** For p > √n let N_p = {p, 2p, …, m_p p}, the
multiples of p in [n]. For distinct primes p, p′ > √n the sets N_p, N_{p′}
are disjoint (no integer ≤ n is divisible by two primes > √n). For a
locally admissible x put

    D(x) = ∑_{√n<p≤n} d_p(s_p(x))/p.

**Claim.** If x ∈ V_r(n), then x ≥ D(x).
Write x = ∑ a_k/k with digits in {0,…,r}. Dropping indices outside the N_p,
x ≥ ∑_{√n<p≤n} p^(−1)∑_{j≤m_p} a_{pj}/j. By (4.1) the vector
(a_{pj})_{j≤m_p} has residue s_p(x), so its real sum is ≥ d_p(s_p(x)).

**(1c) Reflection.** Let σ_p = r·∑_{j≤m_p} j^(−1) mod p (= rH_{m_p} mod p).
The map (a_j) → (r − a_j) is a bijection of {0,…,r}^{m_p}; it sends a vector
with residue s and real sum w to one with residue σ_p − s and real sum
rH_{m_p} − w. Hence

    S_p = σ_p − S_p,                                                    (4.2)
    d_p(s) + d_p(σ_p − s) ≤ rH_{m_p}   (p > √n, s ∈ S_p).               (4.3)

For (4.3): the largest real sum of a vector with residue s is
rH_{m_p} − d_p(σ_p − s), and it is at least the smallest, d_p(s).

By (4.1) with all a_k = r, s_p(rH_n) = σ_p; as s_p is a homomorphism,
s_p(rH_n − x) = σ_p − s_p(x). With (4.2): x is locally admissible iff
rH_n − x is. Also x ∈ V_r(n) iff rH_n − x ∈ V_r(n) (replace a_k by r − a_k).
With (1b),

    x ∈ V_r(n)  ⇒  D(x) ≤ x  and  D(rH_n − x) ≤ rH_n − x.               (4.4)

**(1d) Classes.** The map s = (s_p)_{p≤n}: Λ → ∏_{p≤n} Z/p sends b/L_n to
(b c_p^(−1) mod p)_p. By the Chinese remainder theorem it is onto, and its
kernel is {b/L_n : rad(L_n) | b} = δZ. For a tuple t = (t_p) let
C_t = {x ∈ Λ : s(x) = t}, a coset of δZ. Let 𝒯 = ∏_{p≤n} S_p. The locally
admissible set is the disjoint union of the C_t, t ∈ 𝒯.

- 1/δ = L_n/rad(L_n) is an integer, so 1 ∈ δZ: the admissible set is
  invariant under x → x+1, each class has exactly 1/δ points in any
  half-open interval of length 1, and K = |𝒯|/δ.
- δ < 4/n: L_n/rad(L_n) is divisible by Q_2/2, and Q_2 > n/2.
- An interval of length λ ≥ 0 (open, closed or half-open) contains at least
  λ/δ − 1 and at most λ/δ + 1 points of any one class.                (4.5)
- D is constant on each class; write D(t) = ∑_{√n<p≤n} d_p(t_p)/p. If U is
  uniform on 𝒯, its coordinates U_p are independent and uniform on S_p, and
  D(U) has the law of X. So μ = E D(U), σ² = Var D(U), and
  W = max_{t∈𝒯} D(t) = ∑_{√n<p≤n} max_s d_p(s)/p.
- For t ∈ 𝒯 put t̃ = (σ_p − t_p)_p. By (4.2), t → t̃ is a bijection of 𝒯,
  and x ∈ C_t iff rH_n − x ∈ C_{t̃}. Put D̃(t) = D(t̃); then E D̃(U) = μ.

**(1e) Removing the large primes.** Let x be locally admissible. For each
p > √n choose (a_{pj})_{j≤m_p} ∈ {0,…,r}^{m_p} with residue s_p(x) and real
sum d_p(s_p(x)). Put x_1 = x − ∑_{√n<p≤n}∑_{j≤m_p} a_{pj}/(pj) = x − D(x).
Then x_1 ∈ Λ and by (4.1), for p > √n, s_p(x_1) = s_p(x) − ∑_j a_{pj}/j = 0
(the sets N_{p′}, p′ ≠ p, contain no multiple of p). So v_p(x_1) ≥ 0 for
every p > √n, and as den(x_1) | L_n,

    den(x_1) | M_0.

### Step 2. Levels, pools, the reservoir G

Let n be large enough that n ≥ p_0 and F ≤ √n/2.

**(2a) Levels.** A *level* is an odd prime power q = p^a ≤ n with a ≥ 1 and
p ≤ √n. It is *ordinary* if qF_p ≤ n and *exceptional* if qF_p > n. An
exceptional level equals Q_p: if q < Q_p then qp ≤ Q_p ≤ n and F_p < p, so
qF_p < n. Call an odd prime p ≤ √n exceptional if Q_pF_p > n. Then

    Q_p > n/F_p ≥ n/F   and   m_p = ⌊n/Q_p⌋ < F_p ≤ F.                   (4.6)

**(2b) Pools.** For an ordinary level q = p^a let T_q be the largest power of
two with T_q ≤ n/(qF_p) (T_q ≥ 1 and T_q > n/(2qF_p)), and
Pool_q = {qT_q b : 1 ≤ b ≤ F_p}. For an exceptional level q = Q_p let
Pool_q = {Q_p j : 1 ≤ j ≤ m_p}, the set of all multiples of Q_p in [n].

**(2c) Properties.** Let k ∈ Pool_q, q = p^a. Then (i) k ≤ n; (ii) the exact
power of p dividing k is q, and every power of an odd prime p″ ≠ p dividing
k is < p ≤ q; (iii) k is not a power of two; (iv) every prime dividing k is
≤ √n.
Ordinary: k = qT_qb ≤ qT_qF_p ≤ n; p divides neither b ≤ F_p < p nor T_q, so
the exact power of p is q; a power of an odd p″ ≠ p dividing k divides b, so
it is ≤ b < p; (iii) as the odd q ≥ 3 divides k; the primes dividing k are
2, p and primes ≤ b < p ≤ √n. Exceptional: k = Q_pj ≤ n, j ≤ m_p < p, and
the same argument applies with j in place of b.
By (ii), q is the largest odd prime power exactly dividing any element of
Pool_q, so pools of different levels are disjoint.

**(2d) The reservoir.** Let R_2 be the set of powers of two in [n] (1
included), and G = {k ≤ n : no prime > √n divides k, k in no pool,
k ∉ R_2}. Then [n] is the disjoint union of the sets N_p (p > √n), the
pools, G and R_2 (an integer with a prime factor > √n lies in exactly one
N_p; pools and R_2 have no such factor by (iv) and (iii)). Every k ∈ G has
k ≥ 3 and k | M_0.

**Fact (E).** For an exceptional prime p, the only part of this partition
containing a multiple of Q_p is Pool_{Q_p}.

### Step 3. Completion

**Proposition 4.1.** There is n_0(r) such that for n ≥ n_0(r), with

    η = η(n) = 9C_0·u·(log u)^12/√n,

every locally admissible x with D(x) + η ≤ x ≤ rH_n/2 lies in V_r(n).

Digits are assigned to the parts of the partition (2d) in this order: the
sets N_p, then G, then the pools in decreasing order of level, then R_2.
Let x be as in the proposition.

**(3.0)** On the sets N_p use the digits of (1e). What remains is
x_1 = x − D(x), with η ≤ x_1 ≤ rH_n/2 and den(x_1) | M_0.

**(3a) Greedy step on G.**

*Claim: w(G) ≥ H_n/2 for n ≥ n_1 (absolute).* By (2d),
w(G) = H_n − ∑_{p>√n} w(N_p) − ∑_q w(Pool_q) − w(R_2).
- ∑_{p>√n} w(N_p) = ∑_{√n<p≤n} H_{m_p}/p. By Lemma 3.2 with Z′ = √n,
  L = l/2, using (3.2), (3.3) and (3.4): this is at most
  I(l/2) + 2C_M + 1 + 6C_M/l = (log 2 − 1/2)l + O(1).
- Ordinary level: w(Pool_q) = H_{F_p}/(qT_q) < 2F_pH_{F_p}/n ≤
  2F(1 + log F)/n. Exceptional level: by (4.6),
  w(Pool_q) = H_{m_p}/Q_p ≤ F(1 + log F)/n. There are at most √n·l/log 2
  levels, so ∑_q w(Pool_q) ≤ 2F(1 + log F)l/(√n log 2) → 0.
- w(R_2) < 2.
Hence w(G) ≥ l − (log 2 − 1/2)l − O(1) = (3/2 − log 2)l − O(1), and as
3/2 − log 2 > 0.8 and H_n ≤ l + 1, w(G) ≥ H_n/2 for n large.

*The step.* If x_1 ≤ 1 put x_2 = x_1 and give digit 0 to all of G.
Otherwise run through the pairs (k, i), k ∈ G, 1 ≤ i ≤ r, in a fixed order,
with a residual starting at x_1: at each pair, if the residual is > 1,
subtract 1/k and raise the digit of k by one; if it is ≤ 1, stop. Each
subtraction is ≤ 1/3 (k ≥ 3) and is made from a residual > 1, so the
residual stays > 2/3. The run stops before the pairs are exhausted: after
all pairs the residual would be x_1 − r·w(G) ≤ rH_n/2 − rH_n/2 = 0. Let x_2
be the residual at the stop; then 2/3 < x_2 ≤ 1. In both cases, for n with
η ≤ 2/3,

    η ≤ x_2 ≤ 1,   den(x_2) | M_0,   digits on G in {0,…,r}.            (4.7)

**(3b) The levels in decreasing order.** List the levels q_1 > … > q_N (the
last is 3). Keep a residual ρ, starting at x_2; every ρ that occurs is x
minus a sum of terms a_k/k (integers a_k) over indices already used, so
ρ ∈ Λ.

*(Inv_i)*: just before q_i is treated, every odd prime power dividing
den(ρ) is a level and is ≤ q_i.

(Inv_1) holds: den(x_2) | M_0, so every odd prime power dividing it is a
level, and q_1 is the largest level.

Treat q = q_i = p^a. By (Inv_i), v_p(den ρ) ≤ a, so qρ is p-integral; let
h = (qρ) mod p.

*Case 1: q ordinary.* T = T_q is prime to p. By Corollary 2.7 there is
B ⊆ [F_p] with w(B) ≡ T·h (mod p) and w(B) ≤ 1. Give digit 1 to the indices
qTb (b ∈ B), which lie in Pool_q, digit 0 to the rest of Pool_q, and put
ρ′ = ρ − w(B)/(qT). The amount subtracted is ≤ 1/(qT) < 2F_p/n ≤ 2F/n.

*Case 2: q exceptional*, so q = Q_p with p exceptional. Then
h = s_p(ρ) = s_p(x): the first equality is s_p = (Q_p ·) mod p; for the
second, x − ρ is a sum of a_k/k over the indices used so far (in the N_{p′},
in G, and in pools of levels > q), none of which is a multiple of Q_p by
Fact (E), so (4.1) gives s_p(x − ρ) = 0. As x is locally admissible,
h ∈ S_p: there is (a_j) ∈ {0,…,r}^{m_p} with ∑_j a_j/j ≡ h (mod p). Give
digit a_j to Q_pj (these are the elements of Pool_q) and put
ρ′ = ρ − ∑_{j≤m_p} a_j/(Q_pj). The amount is ≤ rH_{m_p}/Q_p.

*(Inv_{i+1}) holds.* Every prime power dividing den(ρ′) divides den(ρ) or
an index just used; those indices are ≤ n with prime factors ≤ √n by (2c).
So every odd prime power dividing den(ρ′) is a level. At p: in Case 1,
qρ′ = qρ − T^(−1)w(B) ≡ h − T^(−1)Th = 0; in Case 2, qρ′ = qρ − ∑ a_j/j ≡
h − h = 0 (mod p). So v_p(qρ′) ≥ 1 and the power of p in den(ρ′) is ≤ q/p.
At p″ ≠ p odd: the exact power of p″ in den(ρ) is either 1 (p″ need not
divide den(ρ)) or, by (Inv_i), a level ≤ q, and it is ≠ q as q is a power
of p; so it is < q. Its exact power in an index just used is 1 or < p ≤ q
by (2c)(ii). The exact power of p″ in den(ρ′) is at most the larger of
these, hence < q; so it is either 1 or a power p″^b (b ≥ 1) with p″^b < q.
Likewise the exact power of p in den(ρ′) is either 1 or p^b with
1 ≤ b ≤ a − 1. So for every odd prime the exact power dividing den(ρ′) is
1 or < q; when it is not 1, it is an odd prime power dividing den(ρ′),
hence a level (as shown above), and a level below q is ≤ q_{i+1}. After q_N = 3, no odd
prime divides the denominator: with ρ_fin the final residual, den(ρ_fin)
is a power of two dividing L_n, i.e. it divides Q_2.

**(3c) The cost.** Let Cost = x_2 − ρ_fin ≥ 0.

*Number of levels.* Levels with a ∈ {1, 2} number ≤ 2π(√n); those with a ≥ 3
have p ≤ n^(1/3), a ≤ l/log 2. By (P2), N ≤ 2π(√n) + n^(1/3)l/log 2 ≤
(4 + o(1))√n/l.

*Ordinary levels* cost in total ≤ N·2F/n ≤ (8 + o(1))F/(√n l) =
(8 + o(1))C_0u(log u)^12/√n.

*Exceptional levels.* By (4.6) each costs ≤ r(1 + log F)/Q_p with
Q_p > n/F ≥ 2√n ≥ 2p, so Q_p = p^a with a ≥ 2. For a = 2: p > √(n/F), and
by (P5),

    ∑_{p>√(n/F)} p^(−2) ≤ (1 + o(1))/(√(n/F)·log√(n/F)) = (2 + o(1))√F/(√n l),

as log(n/F) = (1 − o(1))l. For a ≥ 3: p ≤ n^(1/3) and 1/Q_p < F/n, total
≤ F n^(−2/3) = o(√F/(√n l)). So the exceptional levels cost in total

    ≤ r(1 + log F)(2 + o(1))√F/(√n l) = (2√C_0 + o(1))·r·u^(3/2)(log u)^6/√(n l),

since 1 + log F = (1 + o(1))u and √F = √(C_0 l u)(log u)^6. The ratio of
this to C_0u(log u)^12/√n is O(r u^(1/2)/((log u)^6√l)) → 0.

Hence for n ≥ n_0(r): ordinary total ≤ 8.5C_0u(log u)^12/√n, exceptional
total ≤ 0.5C_0u(log u)^12/√n, and Cost ≤ η. The o(1) terms do not depend
on x. By (4.7), 0 ≤ x_2 − η ≤ ρ_fin ≤ x_2 ≤ 1.

(The factor 1/log of (P5) is needed here: with ∑_{p>y}p^(−2) ≤ 2/y only,
the exceptional bound would be of order r u^(3/2)(log u)^6√l/√n, larger
than η and than σ.)

**(3d) Binary finish.** ρ_fin ∈ [0,1] and Q_2ρ_fin ∈ Z, Q_2 = 2^e ≤ n. If
ρ_fin = 1, give digit 1 to the index 1; otherwise write
ρ_fin = ∑_{i=1}^e ε_i 2^(−i), ε_i ∈ {0,1}, and give digit ε_i to 2^i. All
other indices of R_2 get 0.

**Conclusion.** Every k ≤ n received exactly one digit in {0,…,r}, and
x = ∑ a_k/k. So x ∈ V_r(n).   ∎

What was used about x: the range D(x) + η ≤ x ≤ rH_n/2; s_p(x) ∈ S_p for
p > √n (1e); s_p(x) ∈ S_p for exceptional p ≤ √n (Case 2). The number η
and the threshold n_0(r) are the same for all locally admissible x.

**The sandwich.** For n ≥ n_0(r) and x locally admissible:

    (i)   x ∈ V_r(n) ⇒ D(x) ≤ x and D(rH_n − x) ≤ rH_n − x;
    (ii)  x ≤ rH_n/2 and x ≥ D(x) + η ⇒ x ∈ V_r(n);
    (iii) x ≥ rH_n/2 and rH_n − x ≥ D(rH_n − x) + η ⇒ x ∈ V_r(n).

(i) is (4.4); (ii) is Proposition 4.1; (iii) is (ii) applied to rH_n − x,
which is locally admissible, followed by reflection.

### Step 4. Upper bounds for W and μ

**(4a)** For p > √n and s ∈ S_p, 0 ≤ d_p(s) ≤ rH_{m_p}, and averaging (4.3)
over s (s → σ_p − s is a bijection of S_p),

    E d_p(U_p) ≤ rH_{m_p}/2.                                            (4.8)

**(4b) Primes √n < p ≤ n/F.** Here m = m_p = ⌊n/p⌋ ≥ ⌊F⌋ ≥ F_p. Let
T = ⌊m/F_p⌋ ≥ 1; T ≤ m < p. For a residue s, Corollary 2.7 gives
B ⊆ [F_p] with w(B) ≡ Ts (mod p), w(B) ≤ 1. The vector with digit 1 at the
indices Tb (b ∈ B; distinct, ≤ TF_p ≤ m) and 0 elsewhere has residue
T^(−1)w(B) ≡ s and real sum w(B)/T ≤ 1/T. So S_p = Z/p and
d_p(s) ≤ 1/T ≤ 2F_p/m (⌊y⌋ ≥ y/2 for y ≥ 1). Also m ≥ n/(2p). Hence

    d_p(s)/p ≤ 4F/n   for every s and every prime √n < p ≤ n/F.          (4.9)

(The constant 4 comes from two uses of ⌊y⌋ ≥ y/2 and suffices below. The
sharper bound 2F/n also holds, with no divisibility condition on m: since
⌊⌊y⌋/f⌋ = ⌊y/f⌋ for real y ≥ 0 and integers f ≥ 1, T = ⌊n/(pF_p)⌋, and
n/(pF_p) ≥ F/F_p ≥ 1, so T ≥ n/(2pF_p) and d_p(s)/p ≤ 1/(pT) ≤ 2F_p/n ≤
2F/n.)
There are at most π(n/F) ≤ 2(n/F)/log(n/F) ≤ 4n/(Fl) such primes, so they
contribute at most 16/l to W, and to μ.

**(4c) Primes n/F < p ≤ n.** Use d_p ≤ rH_{m_p} and (4.8). By (3.5) with
Z′ = F, L = log F = u + log u + 12 log log u + log C_0,

    ∑_{n/F<p≤n} H_{m_p}/p = (log F)²/(2l) + O(u/l),

and (log F)² = u² + 2u log u + 24u log log u + O(u), so
(log F)²/(2l) = E + (12 + o(1))u log log u/l.

*Result.*

    W ≤ rE + (12 + o(1))·r·u log log u/l,
    μ ≤ (r/2)E + (6 + o(1))·r·u log log u/l.                            (4.10)

This step uses only (4.3), Corollary 2.7, Lemma 3.2 and (P2): the bound
π(n/F) ≤ 2(n/F)/log(n/F) in (4b) is (P2) at t = n/F, which is ≥ √n ≥ t_π
for large n (F ≤ √n/2).

**(4d) The largest summand.** By (4.9), and d_p(s)/p ≤ rH_{m_p}/p ≤
r(1 + log F)F/n for p > n/F (m_p < F there),

    M_n := max_{√n<p≤n} max_s d_p(s)/p ≤ max(4, r(1 + log F))·F/n.       (4.11)

### Step 5. Injective blocks and their variance

Let Z = Z(n) = ⌊lu/(log u)²⌋. For n large, z_0 ≤ Z < √n and

    log Z = u + log u − 2 log log u + o(1).                             (4.12)

**(5a) Few primes are not injective.** Let p ∈ (n/Z, n]; then p > √n,
Q_p = p and m = m_p ≤ Z − 1 < p. The residue of a digit vector (a_j)_{j≤m}
is the residue of the p-integral rational v = ∑ a_j/j, so there is a map
red_p: V_r(m) → S_p, v → v mod p, and it is onto. Call p *injective* if
red_p is one-to-one.

If p is not injective, there are v ≠ v′ in V_r(m) ⊆ V_r(Z) with v ≡ v′ (mod
p). Then N = L_Z(v − v′) is a non-zero integer divisible by p (p > Z, so
p ∤ L_Z), and |N| ≤ L_Z rH_Z, so log|N| ≤ 2Z + log r + log(1 + log Z) by
(P1). The number of primes > n/Z dividing N is at most
log|N|/log(n/Z) ≤ 3Z/l for n large. There are at most |V_r(Z)|² pairs.
By Lemma 3.1,

    #{p ∈ (n/Z, n] not injective} ≤ |V_r(Z)|²·3Z/l
         ≤ exp(12 log(r+1)·Z log log Z/log Z + log(3Z/l)).

By (4.12), for n large, log Z ≥ u and log log Z ≤ 2 log u, so
Z log log Z/log Z ≤ 2l/log u; and log(3Z/l) ≤ log(3u) ≤ (log 2)l/log u.
So the exponent is ≤ 25 log(r+1)·l/log u, and

    #{p ∈ (n/Z, n] not injective} ≤ n^(ε_n),  ε_n = 25 log(r+1)/log u → 0. (4.13)

**(5b) Injective blocks.** If p ∈ (n/Z, n] is injective, red_p is a
bijection, d_p(s) is the unique v ∈ V_r(m) with v ≡ s, and d_p(U_p) is
uniform on V_r(m). As V_r(m) is symmetric under v → rH_m − v and contains
rH_m,

    E d_p(U_p) = rH_m/2,   max_s d_p(s) = rH_m,   Var d_p(U_p) = 𝒱_r(m),

where 𝒱_r(m) is the variance of the uniform distribution on V_r(m).

**Lemma 5.1.** liminf_{m→∞} 𝒱_r(m)/H_m² ≥ r²/32.

*Proof.* Work at height m in place of n, and write A = rH_m/2 and W_m, η_m,
δ_m, 𝒯_m, D_m for the quantities W, η, δ, 𝒯, D at height m. Let
m ≥ n_0(r).

Upper count: V_r(m) consists of admissible points (at height m) in [0, 2A],
so by (4.5), |V_r(m)| ≤ |𝒯_m|(2A/δ_m + 1).

Lower count: if x is admissible at height m and W_m + η_m ≤ x ≤ A/2, then
D_m(x) + η_m ≤ W_m + η_m ≤ x ≤ rH_m/2, so x ∈ V_r(m) by Proposition 4.1 at
height m. By (4.5), |V_r(m) ∩ [0, A/2]| ≥ |𝒯_m|((A/2 − W_m − η_m)/δ_m − 1).
By the symmetry v → 2A − v, the same holds for V_r(m) ∩ [3A/2, 2A], which is
disjoint from it. So the proportion of elements of V_r(m) at distance
≥ A/2 from the mean A is at least 2(A/2 − W_m − η_m − δ_m)/(2A + δ_m).

As m → ∞: A → ∞, η_m → 0, δ_m → 0, and W_m → 0 by (4.10) at height m (Step
4 does not use the present step). So this proportion is ≥ 1/2 − o(1), and
𝒱_r(m) ≥ (1/2 − o(1))(A/2)² = (r²/32 − o(1))H_m².   ∎

### Step 6. Lower bounds for W and μ; the size of σ

**(6a)** Only injective primes p ∈ (n/Z, n] are used; all other terms are
≥ 0. By (5b),

    μ ≥ (r/2)(∑_{n/Z<p≤n} H_{m_p}/p − ∑′ H_{m_p}/p),
    W ≥ r(∑_{n/Z<p≤n} H_{m_p}/p − ∑′ H_{m_p}/p),

where ∑′ runs over the non-injective primes in (n/Z, n]. Each term of ∑′
is ≤ (1 + log Z)Z/n, and by (4.13) there are ≤ n^(ε_n) of them, so
∑′ ≤ (1 + log Z)Z n^(ε_n−1) = o(1/l). By (3.5) with Z′ = Z and (4.12),
∑_{n/Z<p≤n} H_{m_p}/p = (log Z)²/(2l) + O(u/l), and
(log Z)² = u² + 2u log u − (4 + o(1))u log log u. Hence

    W ≥ rE − (2 + o(1))·r·u log log u/l,
    μ ≥ (r/2)E − (1 + o(1))·r·u log log u/l.                            (4.14)

With (4.10): μ = (r/2)E + O_r(u log log u/l) and W = rE + O_r(u log log u/l).

**(6b) The size of σ.** σ² = ∑_{√n<p≤n} Var(d_p(U_p))/p².

*Upper bound.* For √n < p ≤ n/F, by (4.9) d_p(U_p)/p ∈ [0, 4F/n], so its
variance is ≤ (4F/n)²; with ≤ 4n/(Fl) such primes the total is
≤ 64F/(nl). For n/F < p ≤ n, d_p(U_p) ∈ [0, rH_{m_p}] with m_p < F, so
Var ≤ (r(1 + log F)/2)², and by (P5), ∑_{p>n/F} p^(−2) ≤
(1 + o(1))F/(nl). Together

    σ² ≤ (r²/4 + o(1))u²F/(nl) = (r²C_0/4 + o(1))u³(log u)^12/n.       (4.15)

*Lower bound.* Use the injective primes p ∈ (n/Z, 2n/Z]. For them
m_p ≥ ⌊Z/2⌋ → ∞, H_{m_p} ≥ log(Z/2) ≥ u for n large by (4.12), and
p^(−2) ≥ Z²/(4n²). By (5b) and Lemma 5.1, Var d_p(U_p) ≥ (r²/32 − o(1))u².
By (P2) and (4.13) there are ≥ (1 − o(1))n/(Zl) of them. So

    σ² ≥ (r²/128 − o(1))u²Z/(nl) = (r²/128 − o(1))u³/(n(log u)²).       (4.16)

From (4.15) and (4.16), log(σ√n) = (3/2)log u + O(log log u), so
σ = n^(−1/2)u^(3/2+o(1)). This completes assertion (a).

### Step 7. The Gaussian law, the threshold, the count, signed sums

**(7a) Central limit theorem for X.** Let Y_p = (d_p(U_p) − E d_p(U_p))/p,
√n < p ≤ n: independent, mean 0, |Y_p| ≤ M_n, ∑ Var Y_p = σ² > 0 (by
(4.16)). By (4.11) and (4.16),

    M_n/σ = O_r( (l u (log u)^12·u/n)·(√n log u/u^(3/2)) ) → 0.

So for each ε > 0 and n large (depending on r, ε) no |Y_p| exceeds εσ and
the Lindeberg sum vanishes. By (LF) and its consequence, for every real t
and every sequence t_n → t,

    P(X ≤ μ + t_nσ) → Φ(t).                                              (4.17)

**(7b) The Gaussian law (assertion b).** Let z be real, a = μ + zσ, and
I_n an interval with centre a and length h = h_n, where h/σ → 0 and
h/δ = h L_n/rad(L_n) → ∞. For n large (depending on r, z and (h_n)),
a + h/2 ≤ rH_n/2 and h/δ > 1. Let 𝒩 be the number of locally admissible
points in I_n, and 𝒩_V the number of those in V_r(n). By (1d) and (4.5)
each class C_t, t ∈ 𝒯, has between h/δ − 1 and h/δ + 1 points in I_n, so
|𝒯|(h/δ − 1) ≤ 𝒩 ≤ |𝒯|(h/δ + 1).
Since |𝒯| ≥ 1 (each S_p contains 0) and h/δ > 1, this gives 0 < 𝒩 < ∞
for these n, so the proportion 𝒩_V/𝒩 is defined for all large n (Section
0.3), and the assertion concerns these values.

Upper bound: if x ∈ V_r(n) ∩ C_t ∩ I_n then D(t) = D(x) ≤ x ≤ a + h/2 by the
sandwich (i), so 𝒩_V ≤ (h/δ + 1)·#{t ∈ 𝒯 : D(t) ≤ a + h/2} =
(h/δ + 1)|𝒯|·P(X ≤ a + h/2).

Lower bound: if D(t) ≤ a − h/2 − η then every x ∈ C_t ∩ I_n has
D(x) + η ≤ a − h/2 ≤ x ≤ a + h/2 ≤ rH_n/2, so x ∈ V_r(n) by the sandwich
(ii); hence 𝒩_V ≥ (h/δ − 1)|𝒯|·P(X ≤ a − h/2 − η).

Therefore

    ((h/δ − 1)/(h/δ + 1))·P(X ≤ μ + (z − h/(2σ) − η/σ)σ) ≤ 𝒩_V/𝒩
        ≤ ((h/δ + 1)/(h/δ − 1))·P(X ≤ μ + (z + h/(2σ))σ).

Here h/σ → 0, h/δ → ∞ by hypothesis, and by (4.16)
η/σ = O_r((log u)^13/√u) → 0. By (4.17) both probabilities tend to Φ(z),
so 𝒩_V/𝒩 → Φ(z). (Such sequences h_n exist, since δ < 4/n and σn → ∞.)

**(7c) The threshold, c > r/2.** Let x be locally admissible with
cu²/l ≤ x ≤ rH_n − cu²/l. Suppose x ≤ rH_n/2. By (4.10),
D(x) + η ≤ W + η ≤ (r/2)u²/l + r u log u/l + O_r(u log log u/l) + η, and
(c − r/2)u²/l exceeds r u log u/l + O_r(u log log u/l) + η for n large
(depending on r and c). So D(x) + η ≤ cu²/l ≤ x and x ∈ V_r(n) by (ii). If
x > rH_n/2, apply this to rH_n − x, which is locally admissible and lies in
the same range, and reflect.

**(7d) The threshold, c ≤ r/2.** Choose t* ∈ 𝒯 with D(t*) = W (for p > √n
let t*_p maximise d_p on S_p; other coordinates arbitrary in S_p). The
class C_{t*} is a coset of δZ, so it contains x with W − δ ≤ x < W. This x
is locally admissible and x < W = D(x), so x ∉ V_r(n) by (1b). By (4.14)
and δ < 4/n,

    x ≥ W − δ ≥ (r/2)u²/l + r u log u/l − (2 + o(1))r u log log u/l − 4/n
      > (r/2)u²/l ≥ cu²/l

for n large (depending on r only), since log u/log log u → ∞; and
x < W ≤ rH_n − cu²/l for n large, since W → 0 and H_n → ∞. So for every
c ≤ r/2 and every large n, [cu²/l, rH_n − cu²/l] contains a locally
admissible point outside V_r(n). With (7c) this proves assertion (c).

**(7e) The count (assertion d).** Fix t ∈ 𝒯 and put ℓ_t = rH_n − D(t) −
D̃(t). By (1d) and the sandwich (i),
V_r(n) ∩ C_t ⊆ C_t ∩ [D(t), rH_n − D̃(t)]. Conversely let x ∈ C_t with
D(t) + η ≤ x ≤ rH_n − D̃(t) − η. If x ≤ rH_n/2, x ∈ V_r(n) by (ii). If
x ≥ rH_n/2, then rH_n − x ∈ C_{t̃} and rH_n − x ≥ D̃(t) + η =
D(rH_n − x) + η, so x ∈ V_r(n) by (iii). For n large, ℓ_t ≥ rH_n − 2W ≥ 2η.
By (4.5),

    (ℓ_t − 2η)/δ − 1 ≤ |V_r(n) ∩ C_t| ≤ ℓ_t/δ + 1.

Summing over t ∈ 𝒯 and using that t → t̃ is a bijection of 𝒯, so that
∑_t ℓ_t = |𝒯|(rH_n − 2μ), and K = |𝒯|/δ:

    |V_r(n)|/K = rH_n − 2μ + θ(2η + δ).

Finally 2η + δ ≤ 18C_0u(log u)^12/√n + 4/n, and (log u)^12 ≤ (48/e)^12u^(1/4)
for u ≥ 1 (the maximum of 12 log y − y/4 over y > 0 is at y = 48), so
|V_r(n)|/K = rH_n − 2μ + O_r(u^(5/4)/√n).

**(7f) Signed sums (assertion e).** {∑_{k≤n} ε_k/k : ε_k ∈ {−1,0,1}} =
{∑_{k≤n}(a_k − 1)/k : a_k ∈ {0,1,2}} = V_2(n) − H_n. With the convention
that every rational y, in the signed sumset or not, is locally admissible
when y + H_n is (for r = 2), the translation
x → x − H_n maps admissible points to admissible points and V_2(n) onto the
signed sumset, so each assertion for r = 2 becomes the corresponding
assertion for the signed sumset (intervals centred at μ + zσ − H_n, the
range [cu²/l − H_n, H_n − cu²/l], and |signed sumset|/K = 2H_n − 2μ +
O(u^(5/4)/√n), since the translation is a bijection and K is unchanged).   ∎

This completes the proof of the statement.


## 5. Remarks

### 5.1 Where uniformity in the residue tuple is used

Proposition 4.1 holds for every locally admissible x in its range with one
η and one threshold n_0(r): the cost bound of (3c) is a sum over levels of
bounds valid for every residue (Corollary 2.7 for ordinary levels; the
bound rH_{m_p}/Q_p for every digit vector at exceptional ones). This
uniformity is used in Lemma 5.1 (the lower count for all tuples of 𝒯_m), in
(7b) (the set of classes with D(t) ≤ a − h/2 − η is an event {X ≤ const}),
in (7c) (one threshold for all x), and in (7e) (the same 2η for every
class).

### 5.2 The primes p ≤ √n

The blocks Q_p·[m_p] (all multiples of Q_p in [n]), for all primes p ≤ n,
are pairwise disjoint: if Q_pj = Q_{p′}j′ with p ≠ p′, j ≤ m_p < p,
j′ ≤ m_{p′} < p′, then Q_{p′} | j and Q_p | j′, so p′ ≤ j < p and
p ≤ j′ < p′. So the argument of (1b), run over all primes, gives the
sharper necessary condition x ≥ D(x) + E_0(x) with
E_0(x) = ∑_{p≤√n} d_p(s_p(x))/Q_p, where d_p is defined at every p as in
the statement. One has 0 ≤ E_0(x) ≤ η for n large, uniformly in x:
the prime 2 contributes < 2/n; a non-exceptional odd p contributes
≤ 4F/n by the dilation argument of (4b) with Q_p in place of p; and the
exceptional ones contribute at most the exceptional cost of (3c). So the
statement could equally be made with D + E_0, and nothing in (a)–(e)
changes. E_0 is not of one size at all points: s_p(0) = 0 and d_p(0) = 0,
so E_0(0) = 0 for every n. For a residue tuple U = (U_p)_{p≤√n} with
independent U_p uniform on S_p, put E_0(U) = ∑_{p≤√n} d_p(U_p)/Q_p, and let
σ be as in the statement at the same n. verify.py (Section 6.3) computes
E E_0(U)/σ ≈ 0.724, 0.576, 0.516 at n = 1500, ≈ 0.758, 0.622, 0.546 at
n = 10^4 and ≈ 0.663, 0.584, 0.519 at n = 10^5, for r = 1, 2, 3, and
max E_0/σ between 1.01 and 1.56 at these n. These are values of this one
statistic at these three n; the edge profile of V_r(n) is not computed
there.

### 5.3 The case c = r/2

By (4.10) and (4.14), W = (r/2)u²/l + r u log u/l + O_r(u log log u/l). At
c = r/2 the main terms cancel, and the second-order term r u log u/l is
positive and larger than the error by the factor log u/log log u → ∞. This
is why (4.14) needs an error o(u log u/l). The term "+ log u" comes from
the height of the cover (log F = u + log u + …) in the upper bound and from
the factor u in Z = lu/(log u)² in the lower bound.


## 6. Dependencies, points checked line by line, finite checks

### 6.1 What each "n large" depends on

Absolute: C_P, t_ψ, t_π, C_M, B_1, s_0, C_1, p_1, p_2, C_0, p_0, z_0, n_1.
Depending on r: n_0(r) (only through the exceptional cost in (3c)); (4.13)
(through log r); Lemma 5.1 (through n_0(r)); (4.14), (4.16); the count. On
r and ε: M_n ≤ εσ in (7a). On r, z and (h_n): (7b). On r and c: (7c), not
uniform as c → r/2. (7d) depends on r only.

### 6.2 The points most likely to fail, and how each is settled

- **(S1) The short cover.** Lemma 2.1: bad primes b with the same j all
  divide one non-zero integer N_j of size ≤ (2Mη + 2)x; the number of j is
  at most 4Mη + 3 (it can be smaller; there may be no bad b at all); the margins 9λ^9 ≤ λ^10/2 and (π²/4)λ² > λ hold for λ ≥ 40.
  Lemma 2.4: the three conditions on the multiplier — t_q b < q (from (2.2)
  via (2.3)), s ∤ t_q (choice among two consecutive integers), and
  q t_q ≥ min(q^(3/2), y) (from t_q ≥ τ) — are verified in the step.
- **(S2) Exceptional levels.** Pool_{Q_p} is the set of all multiples of Q_p
  in [n], every level's pool is removed from G, and the N_p have a prime
  factor > √n; so no index used before level Q_p is a multiple of Q_p
  (Fact (E)), and h = s_p(x) ∈ S_p.
- **(S3) The completion cost.** The factor 1/log of (P5) at the levels
  Q_p = p² is used in (3c). The upper bound (8 + o(1))C_0u(log u)^12/√n
  for the ordinary cost is a fixed fraction of η, not o(η); no lower bound
  for the actual ordinary cost is claimed (it is 0 when every chosen B is
  empty). Only the total upper bound against η matters, and it is
  ≤ 9C_0u(log u)^12/√n = η.
- **(S4) Injectivity.** (4.13): all but n^(o(1)) primes in (n/Z, n] are
  injective, with Z = ⌊lu/(log u)²⌋.
- **(S5) c = r/2.** W ≥ rE − (2 + o(1))r u log log u/l, so
  W − (r/2)u²/l ≥ r u log u/l − (2 + o(1))r u log log u/l > 0.
- **Dilation constant.** (4.9) has 4F/n, from two uses of ⌊y⌋ ≥ y/2;
  (4.11) carries it.
- **Order of steps.** Step 4 uses only (4.3), Corollary 2.7, Lemma 3.2 and
  (P2);
  Lemma 5.1 uses Proposition 4.1 and Step 4 at height m; Step 6 uses Lemma
  5.1. There is no circularity.
- **w(G) ≥ H_n/2.** The exact value I(l/2) = (log 2 − 1/2)l (Lemma 3.2 at
  L = l/2) is convenient but not needed: the explicit upper bound in (3.4)
  at L = l/2 gives I(l/2) ≤ (1/8 + 1/12)l = 5l/24 < l/2, which also
  suffices; only an estimate with an unspecified error constant, such as
  L²/(2l) + O(L³/l²), would be inconclusive there.
  It is an asymptotic fact with a non-explicit threshold n_1. At n = 2000
  it fails for the trivial covers F_p = p − 1 (w(G) ≈ 3.64 < H_n/2 ≈ 4.09)
  and holds for the least covers (w(G) ≈ 4.19); see verify.py, check T1.

### 6.3 Finite checks (verify.py)

`verify.py` recomputes the following. Its checks run serially, one after
another, in one Python worker process, which the parent process starts
through a process pool of size 1; for T3 the worker compiles the block
program with a C++ compiler in a subprocess and runs it as a separate
executable with one computation thread. Part I (checks P1–P7): in floating point,
cos y ≤ exp(−y²/2) on a grid of [0, π/2] (P1), the Fourier identity behind
Lemma 2.1 for random subset sums of inverses in complex doubles with
tolerance 10^(−9) (P2), and the numerical inequalities of Lemma 2.1 at
λ = 40 only, in doubles (P3); exactly, Lemmas 2.2 and 2.3 on explicit
inputs (P4, P5) and the step of Lemma 2.4 with searched covers at y = 3000
(P6). In P6, t_q is chosen from ⌈τ⌉ = min(⌈√q⌉, ⌈y/q⌉) (the ceiling is
monotone), with ⌈√q⌉ = ⌊√(q − 1)⌋ + 1 and ⌈y/q⌉ computed in integers, and
the bounds τ ≤ t_q < τ + 2 and q t_q ≥ min(q^(3/2), y) are tested by the
integer comparisons t_q² ≥ q or q t_q ≥ y; (t_q − 2 < 0 or
(t_q − 2)² < q) and (t_q − 2)q < y; and (q t_q)² ≥ q³ or q t_q ≥ y. P7 checks the closed form
I(l/2) = (log 2 − 1/2)l symbolically, and compares
sup_{u≥1} (log u)^12/u^(1/4) with (48/e)^12 only on a grid of log u in
[0, 200]; this sampling does not certify the supremum, which is proved in
(7e) (the restriction u ≥ 1 matters: as u decreases to 0 the expression
tends to infinity). On exact V_r(n), 2 ≤ n ≤ 13, r = 1, 2, 3, it checks
necessity, (4.1), reflection, x ≥ D(x), rH_n − x ≥ D(rH_n − x),
x ≥ D(x) + E_0(x), K = (L_n/rad L_n)∏|S_p| by direct count, and the
per-class containment and counting identity of (7e) (T2). For each of the
36 cases it computes two counts: the admissible points x that satisfy
x ≥ D(x) and rH_n − x ≥ D(rH_n − x) but are not in V_r(n), and those that
also satisfy the sharper tests with E_0; it prints these two counts only
for n ∈ {6, 10, 12, 13} at each r, and does not list or identify the absent
points themselves. It
runs the completion of Step 3 level by level (trivial covers F_p = p − 1
and searched covers) at n ∈ {150, 600, 2000}, r ∈ {1, 2, 3}, on 500 random
admissible x ∈ [rH_n/4, rH_n/2] each, checking disjoint index sets and the
denominator invariant at every level reached, h = s_p(x) at every
exceptional level reached, and, on completed outputs only, digits ≤ r and
the final sum; samples with an exhausted greedy step are counted separately,
not treated as errors, and insufficient slack is tracked as a separate
status, which is not reached in these 18 configurations (T1).

At n ∈ {1500, 10^4, 10^5} (T3) it computes d_p on every block √n < p ≤ n
by a min-cost dynamic program modulo p, with m = m_p. A block is processed
in exact integers (units 1/L_m; 64-bit when rL_mH_m < 2^61, 128-bit
otherwise) when L_m ≤ 2^126, L_mH_m < 2^124 and rL_mH_m < 2^125/(p + 1);
each product and sum in computing L_m and L_mH_m is tested against its
cap before it is formed, so no 128-bit overflow occurs. Otherwise the
block is processed in double precision with tolerance 10^(−9); this
happens for 0, 5 and 140 blocks per r at n = 1500, 10^4 and 10^5. A block
whose scaled sum fits in 125 bits can still fall in the double branch
(for example n = 10^5, p = 1259, r = 1, m = 79). Every block of (n/Z, n]
is required to be exact, and is. On these blocks it checks (4.2), (4.3),
(4.8), the mean rH_m/2 and the maximum rH_m on injective blocks (5b), on
every exact injective block the third identity of (5b) (|S_p| = |V_r(m)|,
and the sum and the sum of squares of d_p over S_p equal those over the
distinct elements of V_r(m), as exact integers, so the two variances
agree), and the dilation bound d_p ≤ 1/⌊m/F*_p⌋ with the least cover
height F*_p. It reports μ, W, σ, the number of non-injective primes in
(n/Z, n], and the mean of E_0(U) over uniform residue tuples U and the
maximum of E_0, each divided by σ (Section 5.2), as readings.

These finite checks test identities and edge cases. They do not test the
asymptotic statement, any threshold "n large", or Theorem 2.6 at the
heights it asserts (the covers used at small n are trivial or found by
search). They do not compute the edge profile of V_r(n) at
n ∈ {1500, 10^4, 10^5}, and no statement about the position of that edge
at these n is made; the readings of E_0 in Section 5.2 concern one
statistic of E_0 only, and assertion (b) concerns n → ∞.
