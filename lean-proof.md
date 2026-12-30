# How the Lean proof follows the written proof

The written proof is `sources/proof.md`. This file lists, section by section, every lemma and
every separate argument of it, with the Lean theorem that proves it or replaces it. A row marked
**replaced** says exactly what Lean proves instead; in each such case the Lean statement is what
the later steps use.

All theorems are in the namespace `HarmonicDigitSumsGaussianEdgeAndThreshold` (the helpers of `EdgeGauss.lean` in
`HarmonicDigitSumsGaussianEdgeAndThreshold.Gauss`). Module names are given without the prefix.

## Two departures that run through the whole proof

1. **No prime number theorem.** Section 1.1 cites (PNT). Lean uses only Chebyshev's bounds from
   Mathlib (`Chebyshev.theta_ge`, `Chebyshev.theta_le_log4_mul_x`, `Chebyshev.pi_le_log4_mul_div`,
   `Chebyshev.psi_le_const_mul_self`, `Chebyshev.psi_eq_log_lcmUpto`,
   `Chebyshev.two_pow_le_mul_lcmUpto`) and Mertens' first estimate, which it proves
   (`AP_sub_log_abs_le` in `Mertens`). The table below compares (P1)–(P6) separately.
   It records the exact lcm identity in (P1), the wider prime interval in (P2),
   the Mertens and reciprocal bounds in (P3)–(P4), the constant in the finite
   square tail bound in (P5) and the elementary counts used for (P6).
2. **No Lindeberg–Feller theorem.** Section 1.2 cites (LF). Lean proves the only case used, a
   central limit theorem for centred, bounded, uniformly small summands on a finite product of
   finite sets (`clt_box` in `CLT`), through characteristic functions and Lévy's continuity theorem
   (Mathlib's `ProbabilityMeasure.tendsto_iff_tendsto_charFun`).

The modules communicate through propositions defined in `Statements` (`CoverProp`,
`BaseCoverProp`, `RecipProp`, `SqRecipProp`, `PrimeCountProp`, `PiUpperProp`, `MainSumProp`,
`CompletionProp`). Each is proved in the library (`cover_prop`, `baseCover_prop`, `recip_prop`,
`sqRecip_prop`, `primeCount_prop`, `piUpper_prop`, `mainSum_prop`, `completion`), and `Main`
discharges them, so no compared theorem assumes any of these interfaces. Where such a proposition
says only that a constant exists, a row below may name the value that the proof supplies; the
proposition itself does not record it.

## Section 0. Statement and notation

| Written step | Lean | Status |
|---|---|---|
| 0.1–0.3 the statement and its reading | `Challenge.lean`; `sources/target.md` | Eight results cover (a)–(e). The ninth, `harmonic_digit_sums_edge`, combines (a), the conclusion of (b) for every sequence of windows, (c) and (d). The existence of window lengths is in `gaussian_edge`. |
| 0.2: `Q_p ≤ n < p Q_p`, `1 ≤ m_p ≤ p − 1`, `c_p` an integer prime to `p` | `Qp_le`, `lt_mul_Qp`, `one_le_mp`, `mp_lt`, `cp_mul_Qp`, `coprime_cp` (`Basic`) | proved |
| 0.2: for a prime `√n < p ≤ n`, `Q_p = p` and `m_p = ⌊n/p⌋` | `Qp_eq_self`, `mp_eq_div` (`Basic`) | proved, for a prime `p` with `p ≤ n` and `n < p²` |
| 0.2: every rational `y`, in the signed sumset or not, is locally admissible for it when `y + H_n` is locally admissible for `r = 2` | `SignedLocallyAdmissible` (`Defs`) | the definition, for every real `y` |
| 0.2: the example at `n = 3`: `1/6 ∉ V_2(3)`, so `−5/3` is not a signed sum, but `1/6 = −5/3 + H_3` is locally admissible for `r = 2` | `sixth_not_mem_V`, `neg_five_thirds_not_mem_signedSumset`, `neg_five_thirds_signedAdmissible`, `mem_S_of_mp_eq_one` (`EdgeWindow`) | proved; the least nonzero elements `1/3` and `1/2` of `V_2(3)` are not computed, as `1/6 ∉ V_2(3)` is what the example uses |
| 0.3: the proportion is defined for an interval with at least one and only finitely many admissible points | `proportion`, `signedProportion` (`Defs`) | the Lean quotients are defined for every set, with value `0` when the count `Set.ncard` is `0` (no or infinitely many admissible points); `gaussian_edge` and `signed_transfer` prove that the windows have at least one and only finitely many for all large `n` |
| 0.3: a bounded interval contains only finitely many admissible points | `admissible_finite_of_subset_Icc` (`EdgeWindow`) | proved, for every set contained in a closed bounded interval `[a, c]` |
| 0.3: for `n = 2` the admissible points are the integers and half-integers, and `[1/8, 1/4]` contains none | `admissible_two_iff` (for `r ≥ 1`), `no_admissible_Icc_eighth_quarter` (for every `r`) (`EdgeWindow`) | proved |
| 0.3: an unbounded interval contains infinitely many admissible points | `admissible_intCast`, `admissible_infinite_of_not_bddAbove`, `admissible_infinite_of_not_bddBelow` (`EdgeWindow`) | proved, for a nonempty order-connected set that is not bounded above, or not bounded below: it contains infinitely many integers, and every integer is admissible. The written proof uses the invariance under `x ↦ x + 1`; Lean shifts the admissible point `0` by integers (`Remarks.locallyAdmissible_add_int`) |
| 0.3: the admissible set is invariant under `x ↦ x + 1`, so `K` counts the admissible points of every interval `[a,a+1)` | see the section "Invariance and Remark 5.2" below | proved |
| 0.4: `d ∣ K_y` iff every prime power dividing `d` is `≤ y` | used through Mathlib's `Nat.factorization_lcmUpto` (`factorization_lcmUpto'`, `factorization_le_log` in `Basic`; `lcmUpto_succ_of_eq_pow`, `not_pow_dvd_lcmUpto_pred` in `CoverGrid`) | proved where used |

## Section 1. Cited results and their consequences

| Written step | Lean | Status |
|---|---|---|
| 1.1 (PNT) | not used | **replaced** by Chebyshev's bounds (Mathlib) and the rows below |
| 1.2 (LF) and its consequence for `t_n → t` | `clt_box` (`CLT`) | **replaced.** Lean proves: for coordinates uniform on a finite box `boxF (P n) (A n)`, summands `Y n p` with `∑_x Y n p x = 0`, `|Y| ≤ M_n`, `s_n² = ∑_p Var`, `s_n > 0` eventually, `M_n/s_n → 0` and `τ_n → t`, the proportion of the box with `∑_p Y ≤ τ_n s_n` tends to `Φ(t)`. The Lindeberg condition is not assumed: it holds because the summands are bounded by `M_n = o(s_n)`. |
| (LF) proof: the characteristic function factorises | `charFun_box` (`CLT`) | proved: exact product formula |
| (LF) proof: Taylor bound for `e^{iy}` | `norm_exp_mul_I_sub_le` (`CLTFactor`) | proved: `‖e^{iy} − (1 + iy − y²/2)‖ ≤ |y|³` for `|y| ≤ 1` |
| (LF) proof: one factor, the product, the limit | `norm_charSum_sub_exp_le`, `norm_prod_sub_prod_le`, `tendsto_prod_charSum` (`CLTFactor`, `CLT`) | proved |
| (LF) proof: from weak convergence to `P(· ≤ t)` | Mathlib `ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto'`; `empLaw_Iic`, `Phi_eq_gaussianReal` (`CLT`) | proved: `Φ` is the distribution function of `gaussianReal 0 1`, whose frontier `{t}` is null |
| (P1) `log K_t = ψ(t)` | Mathlib `Chebyshev.psi_eq_log_lcmUpto` | proved |
| (P1) `0.9 t ≤ ψ(t) ≤ 2t` | `log_lcmUpto_le` (`CountingC`): `log L_N ≤ (log 4 + 4) N`; Mathlib `Chebyshev.two_pow_le_mul_lcmUpto`: `2^y ≤ (y+1) K_y` | **replaced.** The upper bound has the constant `log 4 + 4`; the lower bound is used only to get `K_y > 4p` in Lemma 2.5, which `2^y ≤ (y+1)K_y` gives with `y_t = ⌈4 log t⌉`. |
| (P2) `π(t) ≤ 2t/log t` | `piUpper_prop` (`PrimeSumsA`) | **replaced:** `π(x) ≤ (2 log 4 + 2) x/log x` for integers `x ≥ 2` (from `Chebyshev.pi_le_log4_mul_div`) |
| (P2) `π(2t) − π(t) ≥ t/(2 log t)` | `theta_sub_ge`, `primeCount_prop` (`PrimeSumsA`) | **replaced:** `(x, 4x]` contains at least `x/(2 log x)` primes for integers `x ≥ 60⁴` (from `θ(4x) − θ(x) ≥ x`) |
| (P3) Mertens' first estimate | `AP_sub_log_abs_le` (`Mertens`): `|∑_{p≤N} log p/p − log N| ≤ 21` for `N ≥ 1`; `abs_AP_sub_sub_le` (`PrimeSumsA`) | **replaced:** proved from `log N! = ∑ Λ(d)⌊N/d⌋` and Chebyshev's bounds, not from (PNT) |
| (P4) Mertens' second estimate | `recip_bound`, `recip_prop` (`PrimeSumsA`) | **replaced:** `∑_{y<p≤N} 1/p ≤ (log N − log y + 42)/log y` for integers `2 ≤ y ≤ N`; no constant `B_1` |
| (P5) `∑_{p>y} p^{-2} ≤ (1 + ε_5(y))/(y log y)` | `sqRecip_prop` (`PrimeSumsA`), with `abel_Ioc`, `sum_inv_sq_le` | **replaced:** `∑_{y<p≤N} 1/p² ≤ 3 C_π/(y log y)` for integers `y ≥ 2` and all natural `N`, for the constant `C_π` obtained from `piUpper_prop` |
| (P6)(i) prime powers `p^a ≤ t`, `a ≥ 2` | `card_primePow_le` (`CoverRound`) | **replaced:** the number of prime powers `≤ y` is at most `π(y) + ⌊√y⌋·log₂ y`, enough for Lemma 2.4 |
| (P6)(ii) `∑ 1/p^a` over prime powers `> Y`, `a ≥ 2` | `card_badSet_le` (`CountingA`) | **replaced** inside Lemma 3.1 (see there) |

## Section 2. Part I: short covers

| Written step | Lean | Status |
|---|---|---|
| 2.1 cover function | `IsCoverFn` (`Statements`) | definition: nondecreasing on `[2, ∞)`, at least 1, and the cover property |
| Lemma 2.1, the identity behind (2.1) | `subset_count_fourier` (`CoverBaseA`) | proved, with `ZMod.stdAddChar` |
| Lemma 2.1, `|(1 + e(y))/2| = |cos πy|` and the factor bound | `sq_norm_one_add_stdAddChar`, `two_mul_min_le_sin`, `norm_one_add_le_of_far`, `norm_one_add_le_two`, `norm_prod_le` (`CoverBaseA`) | **replaced:** Lean bounds a good factor by `2(1 − 2/L⁸)` through Jordan's inequality `sin y ≥ 2y/π` instead of `cos y ≤ exp(−y²/2)` |
| (2.1): small products give every residue | `exists_subset_sum_of_prod_le` (`CoverBaseB`) | proved |
| Lemma 2.1, the bad primes | `card_prime_dvd_le`, `card_bad_le` (`CoverBaseB`) | proved |
| Lemma 2.1, the margins | `eventually_params` (`CoverBaseC`) | **replaced:** Lean takes `L = ⌊log s⌋ + 1`, `M = L¹²`, `k = L¹⁰` primes in `(L¹², 4L¹²]` (from `primeCount_prop`), and its own margins for `L ≥ L₀` |
| Lemma 2.1 | `lemma_2_1` (`CoverBaseC`) | **replaced.** The written lemma holds for every prescribed set `P`. Lean proves existence: for a prime `s` with `L = ⌊log s⌋ + 1` satisfying the parameter bounds of the preceding row, there is a set `P` of `L¹⁰` primes `b` with `L¹² < b ≤ 4L¹²` and `b < s` whose inverses have every residue modulo `s` as a subset sum. Only such an existence is used later |
| Lemma 2.1′ | `trivial_cover`, `baseCover_prop` (`CoverBaseC`) | **replaced:** the cover function is `(4 + e^{L₀})(1 + |log t|)^12` in place of `s_0 + 2 + 2(log t)^12` |
| 2.4: `K_q = s K_{q−1}` at `q = s^a`, else `K_m = K_{m−1}` | `lcmUpto_succ_of_eq_pow`, `lcmUpto_succ_of_not_isPrimePow` (`CoverGrid`) | proved |
| Lemma 2.2 (mixed radix) | `mixed_radix` (`CoverGrid`) | **replaced:** for `0 ≤ N < K_m`, `N/K_m = ∑_{d∈D} 1/d` with distinct `d ∣ K_m`; the bound `P*(d) ≤ m` is carried as `d ∣ K_m` |
| Lemma 2.3 | `grid_point` (`CoverGrid`) | proved: for `4p < K_y` an integer `N` with `K_y/4 ≤ N ≤ K_y/2` and `N ≡ h K_y (mod p)` |
| Lemma 2.4: `τ_q`, `t_q` and their three properties | `tauq`, `tmul`, `le_tmul`, `tmul_lt`, `not_dvd_tmul` (`CoverStep`) | proved |
| Lemma 2.4: the step, (Inv), the new denominators | `grid_descent` (`CoverStep`) | **replaced:** an induction on `m ∈ [J, y]` with the residual written as an integer numerator over `K_m`; divisibility by `s` is a congruence in `ZMod s` |
| Lemma 2.4: total subtracted | `level_cost_le`, `inv_pow_three_halves_le`, `sum_inv_pow_three_halves_le`, `budget_le`, `eventually_card_primePow_div` (`CoverStep`, `CoverRound`) | proved: total `≤ 2/√J + #{prime powers ≤ y}/y ≤ 1/4` for large `y` |
| Lemma 2.4, the end (`K_J ≤ y`) | `grid_cover` (`CoverRound`) | **replaced:** `J = ⌊log y/8⌋` (not `/2`), with `ψ(J) ≤ (log 4 + 4) J` |
| Lemma 2.5 | `round_cover_ge` (`CoverRound`); `round_cover` is the same without the lower bound | **replaced:** `y_t = ⌈4 log t⌉` (not `⌈2 log t⌉`); for `p ≥ p₁` the set `B` has elements `≤ 3 y_p Ψ(y_p)`, none divisible by `p`, `w(B) ≡ h` and `1/4 ≤ w(B) ≤ 1/2`; `Ψ⁺` is a cover function |
| (2.2) for polylogarithmic heights | `h22_of_polylog` (`CoverFinal`) | proved |
| (2.4) the height after the first iteration | `Psi0`, `Phi1`, `ylog_bounds`, `Phi1_le_polylog` (`CoverFinal`) | **replaced:** `Φ₁(t) ≤ (p₁ + 12·4¹² C)(1 + log t)^13`, which is enough for (2.2) in the second iteration |
| (2.5) the height after the second iteration | `round_two_height_le` (`CoverFinal`) | **replaced:** a bound on `3 y_t Φ₁(y_t)` alone, with Lean's constants, for `C ≥ 1`, `t ≥ 3` and `log t`, `log log t`, `log log log t ≥ 1`. This is the term that bounds each element of `B`, which is enough for Theorem 2.6. The full cover function `Φ₂(t) = p₂ + 3 y_t Φ₁(y_t)` also includes `p₂`, and Lean does not bound it |
| Theorem 2.6 | `short_cover_full` (`CoverFinal`) | proved: for primes `p ≥ P`, `B` with `1 ≤ b < p`, `b ≤ C₀ log p log log p (log log log p)^12`, `p ∤ b`, `∑ b⁻¹ ≡ h` and `1/4 ≤ ∑ 1/b ≤ 1/2` |
| Corollary 2.7 and (2.6) | `cover_prop_of_base`, `Gh`, `Fbase_eq_Gh`, `Gh_mono` (`CoverFinal`); `cover_prop` (`Main`) | **replaced:** Lean uses one height for all primes `p ≤ n`: elements `b < p` with `b ≤ C·l u (log u)^12` (`CoverProp`), in place of the heights `F_p = min(⌊Φ(p)⌋, p − 1)` |
| Remark on the height | — | a remark; no claim |

## Section 3. A counting lemma and a weighted prime sum

| Written step | Lean | Status |
|---|---|---|
| (3.1) `|V_r(z)| ≤ (1 + r K_Y H_z)(r+1)^{|𝒟_z|}` | `numSet`, `card_numSet_le` (`CountingA`) | **replaced:** on integer numerators `L_z v`, `|numSet r z| ≤ (r z K_Y + 1)(r+1)^{|bad|}` for every `Y ≤ z` (using `H_z ≤ z`) |
| `|𝒟_z| ≤ ∑_{Y<q≤z} z/q` and its bound | `card_badSet_le`, `card_badSet_real_le` (`CountingA`, `CountingC`) | **replaced:** for `2 ≤ Y ≤ z`, `|bad| ≤ ∑_{p≤z} ⌊z/p^{⌊log_p Y⌋+1}⌋ ≤ z(C_π + C_R + log z − log Y)/log Y` from `piUpper_prop` and `recip_prop`; replaces (P4) and (P6)(ii) |
| `log K_Y ≤ 2Y` | `log_lcmUpto_le` (`CountingC`) | **replaced:** `(log 4 + 4) Y` |
| Lemma 3.1 | `log_card_numSet_le` (`CountingC`) and the estimates in `few_noninjective` (`CountingC`) | **replaced:** at `z = Z = ⌊l u/(log u)²⌋`, `Y = ⌊l/u⌋`, `log |numSet r Z|` is `o(l)` with explicit terms; this is all (4.13) needs |
| (3.2) `0 < H_{m_p} − log(n/p) ≤ 1` | `harmonic_div_sub_log` (`PrimeSumsB`) | **replaced:** `0 ≤ H_{⌊N/p⌋} − (log N − log p) ≤ 1`, which is enough |
| (3.3) | `recip_bound` (`PrimeSumsA`) | **replaced:** `(log N − log y + 42)/log y` |
| (3.4), Stieltjes integration by parts and `I(L)` | `abel_Ioc` (`PrimeSumsA`), `gW_succ_le`, `sum_Ioc_telescope` and the bounds inside `mainSum_prop` (`PrimeSumsB`) | **replaced:** a finite summation by parts with `g(k) = (log N − log k)/log k`; Lean proves `−L/l ≤ M − L²/(2l) ≤ L³/l²` for the main sum `M` directly and never forms `I(L)` |
| (3.5) | `mainSum_prop` (`PrimeSumsB`) | **replaced:** for integers `2 ≤ y ≤ N ≤ y²` and `L = log N − log y`, `|∑_{y<p≤N} H_{⌊N/p⌋}/p − L²/(2 log N)| ≤ 168(L³/log² N + (L+1)/log N)` |
| the use of (3.4) at `L = l/2` (`I(l/2) = (log 2 − 1/2) l`) | `w_Gset_half` (`CompletionG`) | **replaced:** see `w(G) ≥ H_n/2` in Step 3 |

## Section 4, Step 1. Local conditions, the lower bound `D`, reflection, classes

| Written step | Lean | Status |
|---|---|---|
| (4.1) residue formula | `sres_numerN` (`Necessity`), from `sres_numer` (`Basic`) | proved: `s_p(numer a) = ∑_{j ≤ m_p} a_{Q_p j}/j` in `ZMod p` |
| (1a) every element of `V_r(n)` is locally admissible | `locallyAdmissible_of_mem_V` (`Necessity`) | proved |
| (1b) the blocks `N_p` are disjoint | `blockN_disjoint` (`Necessity`) | proved |
| (1b) Claim: `x ∈ V_r(n) ⇒ x ≥ D(x)` | `block_ge`, `Dnum_le`, `Dnum_le_of_mem_V` (`Necessity`) | proved |
| (4.2) `S_p = σ_p − S_p` | `sigmaP_sub_mem` (`Necessity`) | proved: `s ∈ S_p ⇒ σ_p − s ∈ S_p` (applied twice this is the equality) |
| (4.3) `d_p(s) + d_p(σ_p − s) ≤ r H_{m_p}` | `d_add_d_reflect_le` (`Necessity`) | proved |
| `s_p(rH_n − x) = σ_p − s_p(x)`; reflection of admissibility and of `V_r(n)` | `sres_numerN_const`, `sres_sub`, `locallyAdmissible_reflect_iff`, `mem_V_reflect_iff` (`Necessity`) | proved |
| (4.4) | `Dnum_le_of_mem_V` with `mem_V_reflect` (`Necessity`) | proved |
| (1d) the residues depend only on `b mod rad(L_n)`; Chinese remainder theorem | `sres_emod`, `fullTuple_injOn`, `image_fullTuple` (`ClassesA`) | proved: a bijection from `[0, rad(L_n))` onto the residue vectors |
| (1d) the admissible set is a disjoint union of classes | `sum_good`, `ncard_eq_sum_classes` (`ClassesA`, `ClassesB`) | proved |
| (1d) `1/δ ∈ ℤ`; each class has `1/δ` points in `[0, 1)`; `K = |𝒯|/δ` | `class_count_exact`, `K_eq` (`ClassesB`, `ClassesC`) | proved: `K = N_small·|𝒯|·L_n/rad(L_n)`, where `N_small = ∏_{p ≤ √n}|S_p|` because Lean's tuples `𝒯` run over the primes `p > √n` only |
| (1d) `δ < 4/n` | `delta_le` (`ClassesC`) | **replaced.** The exported bound is `δ ≤ 4/n` for `n ≥ 1`, which suffices for the window and count estimates. |
| (4.5) | `class_count_le`, `le_class_count` (`ClassesB`); summed over classes in `count_window`, `count_sum` (`ClassesC`) | proved |
| (1d) `D` is constant on classes, `D(t) = X(t)` | `X_largeTuple`, `largeTuple_mem_TF` (`ClassesC`) | proved |
| (1d) `U` uniform on `𝒯` has independent uniform coordinates; `μ = E D(U)`, `σ² = Var D(U)` | definitions of `Tuples`, `mu`, `sigma` (`Challenge.lean`); `mu_eq_sum`, `sigma_sq_eq_sum` (`Product`) | proved: `μ = ∑_p E d_p(U_p)/p` and `σ² = ∑_p Var(d_p(U_p)/p)` |
| (1d) `W = max_t D(t) = ∑_p max_s d_p(s)/p` | `X_le_W`, `W_le` (`BoundsLocal`), `exists_X_eq_W` (`EdgeThreshold`) | **replaced:** Lean uses `W = max_{t ∈ 𝒯} X(t)` (its definition) and that the maximum is attained; the product formula is not needed |
| (1d) `t ↦ t̃` is a bijection of `𝒯`, `x ∈ C_t ⇔ rH_n − x ∈ C_{t̃}`, `E D̃(U) = μ` | `sres_sub`, `sres_numerN_const`, `sigmaP_sub_mem` (`Necessity`); `reflT`, `reflT_mem`, `reflT_reflT`, `largeTuple_reflect`, `sum_X_reflT` (`EdgeCount`) | **replaced.** At every prime `p ≤ n`, `sres_sub` and `sres_numerN_const` give `s_p(rH_n − x) = σ_p − s_p(x)`, and `sigmaP_sub_mem` gives `σ_p − t_p ∈ S_p` (Step 1c). The involution `reflT` acts on the tuples of the large primes `√n < p ≤ n` only, with `0` elsewhere, on which `D` and `X` depend: `largeTuple_reflect` is the class statement for these coordinates and `sum_X_reflT` gives `E D̃(U) = μ`. The bijection of the full `𝒯` is not formed |
| (1e) removing the large primes; `den(x_1) ∣ M_0` | `completion_det` (`CompletionD`), with `blockN_eq`, `sres_sum` (`CompletionD`), `blockDigits`, `digitSum_blockDigits`, `Qp_dvd_numerN`, `sres_numerN_eq_zero` (`CompletionA`), `mem_Nall_of_dvd`, `Nall_not_Qdvd` (`CompletionB`) | **replaced:** Lean subtracts the block digits from the integer numerator and records the divisibility of the remainder by `Q_p` for `p > √n` |

## Step 2. Levels, pools, the reservoir `G`

| Written step | Lean | Status |
|---|---|---|
| (2a) levels, ordinary and exceptional; (4.6) | `smallOdd`, `Fp`, `Tq`, `pool`, `ord_le`, `pool_shape`, `F_lt_Qp` (`CompletionB`); `levelCost_le` (`CompletionF`) | proved, with one height `F` for all primes (Corollary 2.7 row). A level is exceptional when it is `Q_p` and `n < Q_p F_p`, which is the first inequality of (4.6); `ord_le` gives `p^a F_p ≤ n` at every other level. `m_p < F_p ≤ F` is proved inside `pool_shape` and `levelCost_le`. `F_lt_Qp` gives `F < Q_p` at an exceptional prime when `F² ≤ n` |
| (2b) pools | `pool`, `poolsUpTo` (`CompletionB`) | definitions |
| (2c) properties (i)–(iv); pools of different levels are disjoint | `pool_shape`, `pool_dvd`, `pool_prime_le`, `pool_not_Qdvd`, `pool_not_R2`, `pool_disjoint_poolsLE` (same prime), `poolsOf_disjoint_poolsUpTo` (different primes) (`CompletionB`) | proved |
| (2d) `R_2`, `G` and the partition of `[n]` | `R2`, `Nall`, `Gset`, `Nall_disjoint_pools`, `Nall_disjoint_R2`, `pools_disjoint_R2`, `Gset_subset`, `three_le_of_mem_Gset` (`CompletionB`) | proved |
| Fact (E) | `mem_pool_of_dvd`, `Gset_not_Qdvd` (`CompletionB`) | proved |

## Step 3. Completion (Proposition 4.1) and the sandwich

| Written step | Lean | Status |
|---|---|---|
| 3.0 assembling digits on disjoint index sets | `VA_add`, `VA_union_subset` (`Basic`); `VA_sum`, `VA_one_subset`, `VA_num` (`CompletionA`) | proved |
| (3a) greedy fill from `G` | `VA_greedy` (`CompletionA`) | proved |
| (3a) `w(G) ≥ H_n/2` | `w_Gset_ge`, `w_Nall_le`, `w_pools_le`, `w_R2_le` (`CompletionE`); `sum_large_le`, `nall_arith`, `w_Gset_half` (`CompletionG`) | **replaced:** Lean does not use `I(l/2)`. It splits the primes `√n < p ≤ n` at `n^{3/4}` and bounds each range with `recip_bound`, which proves `w(⋃ N_p) ≤ l/2 − 5/2`; with the pools and `R_2` this gives `w(G) ≥ H_n/2` for large `n` |
| (3b) one level, one prime | `ord_step`, `exc_step`, `level_step`, `prime_step` (`CompletionC`) | proved |
| (3b) all small primes; the invariants (Inv_1), (Inv_2) | `levels_claim` (`CompletionC`) | **replaced:** Lean tracks integer numerators over `L_n` with divisibility invariants (`p^{e−a} ∣ c`, and `Q_{p′} ∣ c` for the primes already treated) instead of valuations, and treats the primes from the largest down |
| (3c) the cost of one level | `levelCost_le`, `costLE_le`, `costUpTo_le` (`CompletionF`) | proved |
| (3c) the total cost | `sum_log_le`, `card_cubic_le`, `sum_exc_le` (`CompletionF`); `smallOdd_subset_primesIoc`, `ycut_bounds`, `cost_le` (`CompletionH`) | **replaced:** cost `≤ (16 C_π C + 3) u (log u)^12/√n`, with (P5) up to a constant (`sqRecip_prop`) at `y = ⌊√(n/F)⌋` and the small primes counted with `piUpper_prop` |
| (3d) binary finish with `R_2` | `VA_binary_lt`, `VA_binary` (`CompletionA`); `binary_finish`, `lcmUpto_eq_two_mul_odd` (`CompletionC`) | proved |
| Proposition 4.1 | `completion_at` (`CompletionI`, one fixed large `n`), `completion_prop` (`CompletionI`), `completion` (`Main`) | proved: with `η = C* u (log u)^12/√n` and `C* = 16 C_π C + 3`, for all large `n`, every admissible `b/L_n` with `D + η ≤ b/L_n ≤ rH_n/2` lies in `V_r(n)` (`CompletionProp r`) |
| the sandwich (i) | (4.4) row | proved |
| the sandwich (ii) | `CompletionProp r` | proved |
| the sandwich (iii) | `locallyAdmissible_reflect`, `mem_V_reflect_iff` (`Necessity`), with (ii) | proved inside the upper-half branches of `mem_V_of_bounds` (`EdgeCount`) and `mem_V_of_window` (`EdgeThreshold`): (ii) at `rH_n − x`, which is locally admissible, then `mem_V_reflect_iff`. Both theorems state it within two-sided ranges: `mem_V_of_bounds` for `X(t) + η ≤ x ≤ rH_n − X(t̃) − η`, and `mem_V_of_window` for `x ∈ [c₀, rH_n − c₀]` with `W + η ≤ c₀` |

## Step 4. Upper bounds for `W` and `μ`

Lean takes the height `F = ⌈C·l u (log u)^12⌉` of `CoverProp` (`FnC` in `BoundsW`) for every
prime, with `CoverAt n F` (`BoundsUpper`) the cover property at height `F`.

| Written step | Lean | Status |
|---|---|---|
| (4a) `0 ≤ d_p(s) ≤ r H_{m_p}` | `d_nonneg`, `d_le_rH` (`Necessity`) | proved |
| (4.8) `E d_p(U_p) ≤ r H_{m_p}/2` | `sum_SF_reflect`, `meanP_le` (`BoundsLocal`) | proved: `E d_p(U_p)/p ≤ r H_{m_p}/2/p` |
| (4b) the dilated cover | `d_le_of_cover` (`BoundsLocal`), `mem_S_of_cover` (`StepFour`) | proved |
| (4b) `S_p = ℤ/p` for `√n < p ≤ n/F` | `S_eq_univ_of_dilate` (`StepFour`) | proved |
| (4.9) `d_p(s)/p ≤ 4F/n` for `√n < p ≤ n/F` | `d_div_le_dilate` (`BoundsUpper`) | proved |
| the remark after (4.9): `d_p(s)/p ≤ 2F/n`, with no divisibility condition on `m` | `d_div_le_dilate_two` (`EdgeWindow`) | proved, under the hypotheses of `d_div_le_dilate`, from `T = ⌊n/(pF)⌋ ≥ 1` and `n < 2TpF`; the later steps use only the bound `4F/n` |
| (4b) these primes add `≤ 16/l` | `pi_term_le` (`BoundsW`) | **replaced:** `π(n/F)·4F/n ≤ 8 C_π/l` |
| (4c) (3.5) at `Z′ = F` and `(log F)²/(2l) = E + O(u log log u/l)` | `log_FnC_bounds`, `MS_at` (`BoundsW`), `MS_near_E` (`BoundsMain`) | **replaced:** `|∑_{n/F<p≤n} H_{⌊n/p⌋}/p − E| ≤ K·u log log u/l` for a constant `K`; the coefficient 12 is not computed |
| (4c) the split of `W` and `μ` at `n/F` | `largePrimes_filter_gt`, `sum_largePrimes_split_le`, `X_le_split`, `mu_le_split`, `W_at`, `mu_at` (`BoundsUpper`, `BoundsW`) | proved |
| (4.10) | `upper_asymp` (`BoundsW`), first two parts | **replaced:** `W ≤ rE + K u log log u/l` and `μ ≤ (r/2)E + K u log log u/l` for all large `n`, with some `K` in place of `(12 + o(1))r` and `(6 + o(1))r` |
| (4.11) the largest summand | `d_div_le_max` (`BoundsUpper`), `max_at` (`BoundsW`), `upper_asymp` fourth part | **replaced:** `d_p(s)/p ≤ (4 + r(1 + log F))F/n`, and so `≤ K l u² (log u)^12/n` |

## Step 5. Injective blocks and their variance

| Written step | Lean | Status |
|---|---|---|
| `Z = ⌊l u/(log u)²⌋` and (4.12) | `Zc` (`Statements`), `log_Zreal`, `eventually_Zc` (`BoundsLower`) | **replaced:** for large `n`, `u + log u − 2 log log u − log 2 ≤ log Z ≤ u + log u − 2 log log u`, and `1 ≤ Z`, `4Z² ≤ n`, `Z ≤ l²` |
| (5a) the map `red_p`; injective primes | `InjectiveP` (`Statements`) | **replaced:** a prime is injective when digit vectors on `[1, m_p]` with the same residue have the same real sum, which is the injectivity of `red_p`; the map itself is not formed |
| (5a) a non-injective prime `√n < p ≤ n` with `n < Zp` divides `L_Z(v − v′)` | `numZ_mem_numSet`, `digitSum_eq_numZ`, `numZ_zmod`, `exists_pair_of_not_injective` (`CountingB`) | proved |
| (5a) few prime factors `> n/Z` | `card_mul_log_two_le` (`CountingA`) | **replaced:** `#S·log 2 ≤ log D` for a set `S` of primes dividing a positive integer `D` |
| (4.13) | `card_noninj_le` (`CountingB`), `few_noninjective` (`CountingC`) | **replaced:** at most `√n` primes `p ∈ (n/Z, n]` are not injective, for all large `n` (in place of `n^{ε_n}`) |
| (5b) for injective `p`, `d_p(s)` is the digit sum, `E d_p(U_p) = rH_m/2`, `max_s d_p(s) = rH_m` | `d_eq_of_inj`, `d_reflect_inj`, `meanP_inj`, `d_sigmaP_inj`, `d_le_rH` (`BoundsLocal`, `Necessity`) | proved |
| (5b) `Var d_p(U_p) = 𝒱_r(m)` | `VarV`, `varP_inj` (`BoundsLocal`) | proved: `Var(d_p(U_p)/p) = 𝒱_r(m_p)/p²` when `m_p < p` |
| Lemma 5.1, at one height | `VarV_ge_at` (`BoundsVar`) | **replaced:** if `η ≥ 0`, `W_m + η + δ_m ≤ A/4` with `A = rH_m/2 > 0` and Proposition 4.1 holds at height `m` with slack `η`, then `𝒱_r(m) ≥ A²/24`. The upper count `|V_r(m)| ≤ N_small|𝒯_m|(2A/δ_m + 1)`, the lower count on `[W_m + η, A/2]` and its reflection to `[3A/2, 2A]` are as written; Lean proves `12·|V_r(m) ∩ [0, A/2]| ≥ |V_r(m)|` and, by the reflection, `|V_r(m) ∩ [3A/2, 2A]| = |V_r(m) ∩ [0, A/2]|`, so the two tails together hold at least `1/6` of `V_r(m)`, where the written proof has at least `1/2 − o(1)` |
| Lemma 5.1 | `VarV_lower` (`EdgeSigma`), with `tendsto_E`, `tendsto_errU`, `tendsto_eta`, `tendsto_delta`, `one_le_harmonic` | **replaced:** `𝒱_r(m) ≥ H_m²/96` for all large `m` (in place of `liminf 𝒱_r(m)/H_m² ≥ r²/32`); it uses Step 4 at height `m` (`upper_asymp`) and Proposition 4.1 at height `m` |

## Step 6. Lower bounds for `W` and `μ`; the size of `σ`

| Written step | Lean | Status |
|---|---|---|
| (6a) `μ, W ≥ (r/2), r · (∑_{n/Z<p≤n} H_{m_p}/p − ∑′)` | `lower_at` (`BoundsLower`) | proved |
| (6a) `∑′ = o(1/l)` | `noninj_sum_le` (`BoundsLower`) | **replaced:** `∑′ ≤ √n (1 + log Z) Z/n`, which is `o(u log log u/l)` |
| (6a) (3.5) at `Z′ = Z`, `(log Z)² = u² + 2u log u − (4 + o(1)) u log log u` | `cutoff_facts`, `cutoff_log` (`BoundsHeight`), `MS_near_E` (`BoundsMain`) | **replaced:** `|∑_{n/Z<p≤n} H_{⌊n/p⌋}/p − E| ≤ K u log log u/l` |
| (4.14) | `lower_asymp` (`BoundsLower`) | **replaced:** `rE − K u log log u/l ≤ W` and `(r/2)E − K u log log u/l ≤ μ` for all large `n`, with some `K` |
| (a) for `μ` and `W` | `errU_nonneg_ev`, `isBigO_of_errU`, `mu_asymp_of`, `W_asymp_of` (`EdgeA`) | proved |
| (4.15) | `varP_le` (`BoundsLocal`), `sigma_sq_le_split` (`BoundsUpper`), `sigma_at` (`BoundsW`), `upper_asymp` third part | **replaced:** `σ² ≤ K u³ (log u)^12/n` with some `K` in place of `r²C_0/4 + o(1)`; uses `sqRecip_prop` for (P5) |
| (4.16), the primes used | `prime_window_facts`, `sum_varP_le_sigma_sq` (`EdgeSigma`) | **replaced:** Lean uses the injective primes of `(x, 4x]` with `x = ⌊n/Z⌋` (not `(n/Z, 2n/Z]`, as `primeCount_prop` counts `(x, 4x]`); they are large primes with `m_p < p` and `m_p + 1 > Z/4` |
| (4.16), one prime | `varP_window_ge` (`EdgeSigma`) | **replaced:** `Var(d_p(U_p)/p) ≥ (log (Z/4))²/(96 (4x)²)`, from `varP_inj`, `VarV_lower` and `log_add_one_le_harmonic` (Mathlib) |
| (4.16), the count of primes | `card_window_inj_ge` (`EdgeSigma`) | proved: at least `π(4x) − π(x) − √n` injective primes, by `few_noninjective` |
| (4.16) | `sigma_arith`, `sigma_sq_lower` (`EdgeSigma`) | **replaced:** `σ² ≥ c u³/(n (log u)²)` for all large `n` with some `c > 0` (the proof uses `c₁/24576` for a prime-count constant `c₁ > 0`) in place of `r²/128 − o(1)` |
| `log(σ√n) = (3/2) log u + O(log log u)`, so `σ = n^{-1/2} u^{3/2+o(1)}` | `epsSigma`, `sigma_eq_rpow`, `epsSigma_bounds`, `tendsto_lw_ratio`, `sigma_asymp_of` (`EdgeA`) | proved, with `ε_n = log(σ√n)/log u − 3/2` |

## Step 7. The Gaussian law, the threshold, the count, signed sums

| Written step | Lean | Status |
|---|---|---|
| (7a) `M_n/σ → 0` | `Gauss.max_ratio_sq_le`, `Gauss.tendsto_zero_of_sq_le`, `Gauss.eventually_sigma_pos` (`EdgeGauss`) | proved, from `upper_asymp` and `sigma_sq_lower` |
| (4.17) | `Gauss.clt_TF` (`EdgeGauss`), from `clt_box` | proved: `#{t ∈ 𝒯 : X(t) ≤ μ + τ_n σ}/|𝒯| → Φ(t)` for `τ_n → t` |
| (7b) the counts of admissible points | `Gauss.den_eq`, `Gauss.count_window_true`, `Gauss.count_window_X` (`EdgeGauss`) | proved, from `count_window` |
| (7b) upper bound for `𝒩_V` | `Gauss.num_subset_upper` (`EdgeGauss`) | proved, from `Dnum_le_of_mem_V` |
| (7b) lower bound for `𝒩_V`; `a + h/2 ≤ rH_n/2` | `Gauss.lower_subset`, `Gauss.E_errU_le`, `Gauss.eventually_hi_le` (`EdgeGauss`) | proved, from `CompletionProp` |
| (7b) the two-sided bound and the ratios | `Gauss.ratio_bounds`, `Gauss.tendsto_ratios`, `Gauss.proportion_bounds_at` (`EdgeGauss`) | proved |
| (7b) `η/σ → 0` | `Gauss.eta_ratio_sq_eq`, `Gauss.eta_div_sigma` (`EdgeGauss`) | proved |
| (7b) the limit `Φ(z)` | `Gauss.window_tendsto` (`EdgeGauss`) | proved |
| (7b) `0 < 𝒩 < ∞` for all large `n`, so the proportion is defined there | `Phi_pos`, `eventually_finite_nonempty_of_tendsto` (`EdgeWindow`), used in `gaussian_edge` and `signed_transfer` (`Main`) | **replaced:** the written proof bounds `𝒩` below by `|𝒯|(h/δ − 1) > 0`. Lean derives the same conclusion from the limit: `Φ(z) > 0`, so for all large `n` the quotient is positive, its denominator `Set.ncard` is not `0`, and the set of admissible points of `I_n` is finite and nonempty |
| (7b) such `h_n` exist | `Gauss.n_div_four_le`, `Gauss.exists_window` (`EdgeGauss`) | proved, with `h_n = σ/log n` |
| (b) | `gaussian_edge_of` (`EdgeGauss`), `gaussian_edge` (`Main`) | proved |
| (7c) `c > r/2` | `mem_V_of_W`, `mem_V_of_window`, `ineq_up`, `eventually_W_add_eta` (`EdgeThreshold`) | proved |
| (7d) `c ≤ r/2`: `t*` with `D(t*) = W` | `exists_X_eq_W` (`EdgeThreshold`) | proved |
| (7d) a point of `C_{t*}` just below `W` | `exists_window`, `exists_gap` (`EdgeThreshold`) | **replaced:** an admissible `x ∈ (W − 3δ, W)` outside `V_r(n)` (in place of `[W − δ, W)`); the proof finds it by (4.5) on an interval of length `3δ`, in a class whose tuple attains `W` |
| (7d) `x ∈ [cu²/l, rH_n − cu²/l]` | `ineq_low`, `ineq_hi`, `eventually_gap` (`EdgeThreshold`) | proved, from `lower_asymp`, `upper_asymp` and `delta_le` |
| (c) | `threshold_of` (`EdgeThreshold`), `threshold` (`Main`) | proved |
| (7e) `V_r(n) ∩ C_t ⊆ C_t ∩ [D(t), rH_n − D̃(t)]` | `mem_V_bounds` (`EdgeCount`) | proved |
| (7e) the inner inclusion with slack | `mem_V_of_bounds` (`EdgeCount`) | proved under completion at this height for admissible points with `X(t) + η ≤ x ≤ rH_n − X(t̃) − η` |
| (7e) `∑_t ℓ_t = |𝒯|(rH_n − 2μ)` | `rH_eq_numer`, `block_const`, `sum_rH_mp_le`, `X_add_X_reflT_le`, `sum_reflect_form` (`EdgeCount`) | proved |
| (7e) `|V_r(n)|/K = rH_n − 2μ + θ(2η + δ)` | `count_at` (`EdgeCount`) | proved under completion at this height with slack `η ≥ 0`: the absolute error is at most `2η + δ` |
| (7e) `(log u)^12 ≤ (48/e)^12 u^{1/4}` and the final bound | `lv12_le`, `err_le` (`EdgeCount`) | **replaced:** `(log u)^12 ≤ u^{1/4}` once `(log u)^48 ≤ u`, so `2η + 4/n ≤ (2C + 4) u^{5/4}/√n` for large `n` |
| (d) | `count_of` (`EdgeCount`), `count` (`Main`) | proved |
| (7f) the signed sumset is `V_2(n) − H_n` | `signedSumset_eq_of`, `mem_signedSumset_iff` (`EdgeSigned`) | proved |
| (7f) the transfer of the limit in (b), (c) and (d) at `r = 2` by translation by `−H_n` | `signedProportion_eq`, `signed_edge_iff`, `ncard_signedSumset`, `signed_transfer_of` (`EdgeSigned`) | proved; `signed_transfer` (`Main`) adds, by `eventually_finite_nonempty_of_tendsto`, that the translated windows have at least one and only finitely many admissible points for all large `n` |
| (e) | `signedSumset_eq`, `signed_transfer` (`Main`) | proved |

## Section 5. Remarks

| Written step | Lean | Status |
|---|---|---|
| 5.1 uniformity in the residue tuple | `CompletionProp` (one constant `C` and one threshold for every admissible `b`) | proved as part of `completion_prop`; the uses are the rows of Lemma 5.1, (7b), (7c), (7e) |
| 5.2 | see the section "Invariance and Remark 5.2" below | |
| 5.3 the case `c = r/2` | `threshold_of` with `c = r/2` (the case `c ≤ r/2` of (7d)) | proved |

## Invariance and Remark 5.2

All in `Remarks` (namespace `HarmonicDigitSumsGaussianEdgeAndThreshold.Remarks`), except the row that names `EdgeWindow`.

| Written step | Lean | Status |
|---|---|---|
| Step 1d / 0.3: the admissible set is invariant under `x ↦ x + 1` | `sres_int_mul_lcm`, `locallyAdmissible_add_int`, `locallyAdmissible_add_one_iff` | proved: `s_p(k L_n) = 0`, so the numerator may move by `k L_n` |
| 0.3: `K` is the number of admissible points of every interval `[a,a+1)` | `ncard_admissible_Ico` | proved: for every real `a`, `[a, a+1)` holds exactly `K r n` admissible points (`Int.fract` is a bijection onto the admissible points of `[0, 1)`) |
| 5.2 the blocks `Q_p·[m_p]`, `p ≤ n`, are pairwise disjoint | `blockQ`, `blockQ_disjoint` | proved |
| 5.2 `x ∈ V_r(n) ⇒ x ≥ D(x) + E_0(x)` | `blockQ_subset`, `blockQ_ge`, `Dnum_add_E0_eq`, `Dnum_add_E0_le_of_mem_V`, with `E0` and `lowPrimes` | proved |
| 5.2 `0 ≤ E_0(x)` | `d_nonneg'`, `E0_nonneg` | proved |
| 5.2 `E_0(x) ≤ η` for `n` large, uniformly in `x`: the prime 2, the non-exceptional odd primes (dilation), the exceptional ones (the cost of (3c)) | `d_div_Q2_le`, `levelCost_nonneg`, `levelCost_top_le`, `d_div_Qp_le_cost`, `E0_le_cost`, `E0_le_at`, `E0_le` | **replaced:** Lean proves `0 ≤ E_0 ≤ C′ u (log u)^12/√n` for all large `n` and every numerator `b`, with `C′ = 4(16 C_π C + 3) + 2r`; this is the order of `η` (whose constant is `16 C_π C + 3`) rather than `η` itself, and the remark uses it only to say that `E_0` is negligible |
| 5.2 `E_0(0) = 0` for every `n`, as `s_p(0) = 0` and `d_p(0) = 0` | `d_zero`, `E0_zero` (`EdgeWindow`) | proved |
| 5.2 "nothing in (a)–(e) changes"; the values of `E E_0(U)/σ` and `max E_0/σ` that `verify.py` computes at three `n` | — | commentary and finite computations; no claim of the theorem |

## Section 6. Dependencies and checks

| Written step | Lean | Status |
|---|---|---|
| 6.1 what each "n large" depends on | every "n large" is a `∀ᶠ n in atTop` whose threshold depends on the theorem's arguments | commentary; no claim |
| 6.2 (S1)–(S5) and the order of the steps | the rows of Lemma 2.1, Lemma 2.4, Step 2 (Fact (E)), (3c), (4.13) and (7d) | each point is one of the rows above; the import order of the modules has no cycle |
| 6.2 `w(G) ≥ H_n/2` | `w_Gset_half` (`CompletionG`) | **replaced** (see Step 3) |
| 6.3 finite checks | — | not formalized: illustrations that the proof does not rely on |
