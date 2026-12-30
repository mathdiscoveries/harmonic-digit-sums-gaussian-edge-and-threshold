#!/usr/bin/env python3
"""Finite checks for the theorem in target.md (harmonic digit sums).

Self-contained: needs Python 3.9+, numpy, sympy and a C++17 compiler
(c++, clang++ or g++) for the block tables at n = 1500, 10^4, 10^5.  The
C++ source is embedded below and compiled in a temporary folder.  The
groups of checks run one after another in one worker process, started
by the parent process through a process pool of size 1; the check T3
compiles the block program in a compiler subprocess and runs it as a
separate executable with one computation thread; the exit status also requires that
every expected check reported a result.

What is checked (exact integer/rational arithmetic unless said otherwise)

  P   Part I of proof.md.  In floating point: cos y <= exp(-y^2/2) on a
      grid of [0, pi/2] (P1), the Fourier identity behind Lemma 2.1 in
      complex doubles with tolerance 1e-9 (P2), the inequalities of
      Lemma 2.1 at lambda = 40 only, in doubles (P3).  Exactly: Lemma 2.2
      (mixed radix, P4), Lemma 2.3 (projection, P5), and the step of
      Lemma 2.4 (adaptive grid) on explicit inputs with searched covers
      (P6; t_q and its bounds are computed by integer comparisons).  P7: the closed form
      I(l/2) = (log 2 - 1/2) l symbolically (sympy), and the value
      (48/e)^12 of sup_{u >= 1} (log u)^12/u^(1/4) only on a grid of
      log u in [0, 200]; this sampling does not certify the supremum
      (the proof does, in Step 7e).
  T2  exact V_r(n) for 2 <= n <= 13, r = 1, 2, 3: necessity, the residue
      formula, reflection, x >= D(x), rH - x >= D(rH - x), the sharper
      x >= D(x) + E_0(x), the formula for K by direct count, the per-class
      count of the counting step, and the finite-n slack (absent points
      that pass the necessary tests).
  T1  the completion algorithm of Proposition 4.1 (Step 3 of proof.md),
      level by level, with trivial covers (F_p = p - 1) and with searched
      covers, for n in {150, 600, 2000}, r in {1, 2, 3}, on 500 random
      admissible x in [rH_n/4, rH_n/2] each.  For each of the 500 samples:
      disjoint index sets and the denominator invariant at every level
      reached, and h = s_p(x) at every exceptional level reached.  Samples
      whose greedy step is exhausted reach no level; they are counted, and
      samples with insufficient slack are counted separately.  On
      completed outputs only: digits <= r and output sum = x.  Readings:
      realized costs against the bounds, and w(G) against H_n/2.
  T3  block data at n in {1500, 10^4, 10^5}, r in {1, 2, 3}: d_p by a
      min-cost dynamic program mod p on every block sqrt n < p <= n.
      Costs are exact integers (units 1/L_m, m = m_p) when L_m <= 2^126,
      L_m H_m < 2^124 and r L_m H_m < 2^125/(p+1) (int64 when
      r L_m H_m < 2^61).  The cap is tested before each lcm
      multiplication and before each addition to L_m H_m; r L_m H_m is
      then formed, which is safe for r <= 3, and selects the precision.
      If a condition fails, the block runs in double
      precision with tolerance 1e-9 (0, 5 and 140 blocks per r at
      n = 1500, 10^4, 10^5).  Every block of (n/Z, n] must be exact.
      Checked: the pairing inequality, the symmetry of S_p,
      E d_p <= r H_m / 2, mean r H_m / 2 and maximum r H_m on injective
      blocks, and on every exact injective block the variance identity
      Var d_p(U_p) = variance of the uniform law on the distinct elements
      of V_r(m) (|S_p|, sum and sum of squares compared as exact integers
      with V_r(m) computed in Python), the dilation bound
      d_p(s) <= 1/floor(m/F*_p) with the least cover height F*_p.
      Readings: the number of non-injective primes in (n/Z, n], mu, W,
      sigma, and the mean and maximum of E_0 = sum_{p <= sqrt n}
      d_p/Q_p over uniform residue tuples, divided by sigma.
  M   negative controls: forged inputs that the checks must reject.

Readings (mu, W, sigma, prime sums, costs) are printed as READING and are
not checks.  Agreement proves nothing asymptotic.

Exit status 0 only if every check passes.
"""

# Standard Library
import math
import os
import random
import shutil
import subprocess
import sys
import tempfile
import time
import traceback
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction
from pathlib import Path

# Third Party
import numpy as np

EXPECTED_CHECKS = 57
WORKERS = 1  # one worker process; the checks run one after another
RESULTS = []  # (name, passed) of the task running in this process
LINES = []  # its output lines, printed by the parent process


def check(name, ok, detail=''):
    RESULTS.append((name, bool(ok)))
    LINES.append(('PASS  ' if ok else 'FAIL  ') + name +
                 ('  ' + detail if detail else ''))


def reading(name, detail):
    LINES.append('READING  ' + name + '  ' + detail)


# --------------------------------------------------------------- basics
def primes_upto(n):
    if n < 2:
        return []
    s = bytearray([1]) * (n + 1)
    s[0] = s[1] = 0
    for i in range(2, math.isqrt(n) + 1):
        if s[i]:
            s[i * i::i] = bytearray(len(s[i * i::i]))
    return [i for i in range(n + 1) if s[i]]


def lcm_upto(m):
    L = 1
    for k in range(2, m + 1):
        L = L * k // math.gcd(L, k)
    return L


def top_power(p, n):
    q = p
    while q * p <= n:
        q *= p
    return q


def vp(x, p):
    v = 0
    while x % p == 0:
        x //= p
        v += 1
    return v


def factor(k):
    out, d = {}, 2
    while d * d <= k:
        while k % d == 0:
            out[d] = out.get(d, 0) + 1
            k //= d
        d += 1
    if k > 1:
        out[k] = out.get(k, 0) + 1
    return out


def largest_pp(k):
    f = factor(k)
    return max((p**a for p, a in f.items()), default=1)


def harm(m):
    return sum(Fraction(1, j) for j in range(1, m + 1))


def block_dict(p, m, r):
    """Exact block table by residue: dict s -> (least cost * Lm, vector)."""
    Lm = lcm_upto(m)
    best = {0: (0, ())}
    for j in range(1, m + 1):
        inv, w = pow(j, -1, p), Lm // j
        nb = {}
        for s, (c, vec) in best.items():
            for a in range(r + 1):
                t = (s + a * inv) % p
                v = c + a * w
                if t not in nb or v < nb[t][0]:
                    nb[t] = (v, vec + (a, ))
        best = nb
    return best, Lm


def block_np(p, m, r):
    """Exact block table with numpy for the T1 and M2 inputs (int64, or
    Python ints in an object array if too long).

    The object array requires all scaled costs to be below 2**400, and the
    choice array requires digits that fit in int8.

    Returns (cost, choices, Lm): cost[s] = least real sum * Lm with residue
    s (INF if s is not reached), choices[j-1][s] = digit of j in one
    minimiser reaching s after items 1..j (each choices[j-1] is a bytes
    object, so indexing it gives a Python int).
    """
    Lm = lcm_upto(m)
    if r * sum(Lm // j for j in range(1, m + 1)) < 2**61:
        INF, dt = np.int64(2**62), np.int64
    else:  # exact Python integers in an object array
        INF, dt = 2**400, object
    cur = np.full(p, INF, dt)
    cur[0] = 0
    choices = []
    for j in range(1, m + 1):
        inv, w = pow(j, -1, p), Lm // j
        new = cur.copy()
        ch = np.zeros(p, np.int8)
        tmp = cur
        for a in range(1, r + 1):
            rolled = np.roll(tmp, inv)
            tmp = np.where(rolled >= INF, INF, rolled + w)
            better = tmp < new
            new[better] = tmp[better]
            ch[better] = a
        choices.append(ch.tobytes())
        cur = new
    return cur, choices, Lm


INV_CACHE = {}


def backtrack(p, m, choices, s):
    inv = INV_CACHE.get((p, m))
    if inv is None:
        inv = INV_CACHE[(p, m)] = [0] + [pow(j, -1, p)
                                         for j in range(1, m + 1)]
    vec = [0] * m
    for j in range(m, 0, -1):
        a = choices[j - 1][s]
        vec[j - 1] = a
        s = (s - a * inv[j]) % p
    if s != 0:
        raise AssertionError('backtrack did not return to 0')
    return vec


def cover_table(s, Fcap):
    """Least height F <= Fcap such that every residue mod the prime s is
    w(B) mod s with B a subset of [F], s not dividing b, real w(B) <= 1;
    returns (F, dict residue -> B) or (None, None)."""
    Fmax = min(Fcap, s - 1)
    best = {0: (Fraction(0), ())}
    for b in range(1, Fmax + 1):
        if b % s == 0:
            continue
        inv = pow(b, -1, s)
        nb = dict(best)
        for t, (c, B) in best.items():
            v = c + Fraction(1, b)
            if v > 1:
                continue
            u = (t + inv) % s
            if u not in nb or v < nb[u][0]:
                nb[u] = (v, B + (b, ))
        best = nb
        if len(best) == s:
            return b, {t: B for t, (c, B) in best.items()}
    return None, None


def cover_np(s, Fcap=40):
    """Same as cover_table, numpy int64 version for larger s (Fcap <= 40),
    returning only the height and per-residue sets on request."""
    Fmax = min(Fcap, s - 1)
    L = lcm_upto(Fmax)
    INF = np.int64(2**62)
    cur = np.full(s, INF, np.int64)
    cur[0] = 0
    chs = []
    for b in range(1, Fmax + 1):
        inv, w = pow(b, -1, s), L // b
        rolled = np.roll(cur, inv)
        t = np.where(rolled >= INF, INF, rolled + w)
        t[t > L] = INF
        better = t < cur
        cur = np.where(better, t, cur)
        chs.append(better)
        if (cur < INF).all():
            return b, chs, L
    return None, None, None


def cover_set(s, chs, h):
    """Backtrack a set from cover_np choices (0/1 knapsack)."""
    B = []
    for b in range(len(chs), 0, -1):
        if chs[b - 1][h]:
            B.append(b)
            h = (h - pow(b, -1, s)) % s
    if h != 0:
        raise AssertionError('cover backtrack failed')
    return sorted(B)


# ============================================================== Part I
def run_P1_P5():
    # P1: cos y <= exp(-y^2/2) on [0, pi/2] (grid; proof is analytic)
    ys = np.linspace(0, math.pi / 2, 20001)
    check('P1 cos y <= exp(-y^2/2) on [0, pi/2]',
          bool(np.all(np.cos(ys) <= np.exp(-ys**2 / 2) + 1e-15)),
          '20001 grid points')

    # P2: Fourier identity of Lemma 2.1 on a small exact case
    ok = True
    for s, P in ((11, [3, 5, 7]), (13, [2, 3, 5, 7]), (31, [2, 3, 5, 7,
                                                             11])):
        inv = {b: pow(b, -1, s) for b in P}
        counts = [0] * s
        for mask in range(1 << len(P)):
            y = sum(inv[b] for i, b in enumerate(P) if mask >> i & 1) % s
            counts[y] += 1
        for a in range(s):
            tot = 0
            for t in range(s):
                pr = complex(1, 0)
                for b in P:
                    e = complex(math.cos(2 * math.pi * t * inv[b] / s),
                                math.sin(2 * math.pi * t * inv[b] / s))
                    pr *= (1 + e) / 2
                ang = -2 * math.pi * t * a / s
                tot += complex(math.cos(ang), math.sin(ang)) * pr
            if abs(tot / s - counts[a] / 2**len(P)) > 1e-9:
                ok = False
    check('P2 Fourier inversion for random subset sums of inverses', ok,
          's = 11, 13, 31')

    # P3: the numerical inequalities of Lemma 2.1 at lambda >= 40.  Each
    # side is checked at lambda = 40 and its monotone form is in proof.md.
    lam = 40.0
    M = math.ceil(lam**12)
    eta = lam**-4
    c1 = 4 * M * eta + 3 <= 4.5 * lam**8
    c2 = math.log(2 * M * eta + 2) + lam <= 2 * lam
    c3 = 9 * lam**9 <= lam**10 / 2
    c4 = (math.pi**2 / 4) * lam**2 > lam
    c5 = M / (2 * math.log(2 * M)) >= lam**10 + 2
    c6 = (lam**10 + 1) / lam**12 <= 1
    check('P3 Lemma 2.1 numerical inequalities at lambda = 40',
          c1 and c2 and c3 and c4 and c5 and c6,
          '4M eta+3<=4.5 l^8, log(2M eta+2)+l<=2l, 9l^9<=l^10/2, '
          '(pi^2/4)l^2>l, M/(2log 2M)>=l^10+2, k/M<=1')

    # P4: mixed radix (Lemma 2.2)
    rng = random.Random(11)
    ok, cnt = True, 0
    for J in list(range(1, 40)) + [60, 90, 150]:
        KJ = lcm_upto(J)
        pps = sorted(q for q in range(2, J + 1) if len(factor(q)) == 1)
        for _ in range(25):
            t = rng.randrange(KJ)
            rho = Fraction(t, KJ)
            # digits by successive division, largest prime power first
            ds, tt = [], t
            for q in reversed(pps):
                sq = next(iter(factor(q)))
                u = tt % sq
                tt //= sq
                if u:
                    Kq = lcm_upto(q)
                    if Kq % u:
                        ok = False
                    d = Kq // u
                    ds.append(d)
                    if largest_pp(d) != q:
                        ok = False
            if tt != 0 or sum(Fraction(1, d) for d in ds) != rho:
                ok = False
            if len(set(ds)) != len(ds) or any(KJ % d for d in ds):
                ok = False
            cnt += 1
    check('P4 Lemma 2.2 mixed radix', ok,
          '%d grid points, J <= 150: exact sum, distinct d | K_J, '
          'P*(d_i) = q_i' % cnt)

    # P5: projection (Lemma 2.3), all residues for primes 11..400
    ok, cnt = True, 0
    for p in primes_upto(400):
        if p < 11:
            continue
        y = 1
        while not (lcm_upto(y) > 4 * p):
            y += 1
        if y >= p:
            ok = False
            continue
        Ky = lcm_upto(y)
        lo = -(-Ky // 4)
        for h in range(p):
            # the integer t in [Ky/4, Ky/2] with t = h Ky mod p
            t = lo + ((h * Ky - lo) % p)
            rho = Fraction(t, Ky)
            if not (Fraction(1, 4) <= rho <= Fraction(1, 2)):
                ok = False
            if (rho.numerator * pow(rho.denominator, -1, p) - h) % p:
                ok = False
            cnt += 1
    check('P5 Lemma 2.3 projection onto the grid', ok,
          '%d residues, primes 11..400, least y with K_y > 4p' % cnt)


def run_P6():
    # P6: the step of Lemma 2.4 (adaptive grid) with searched covers
    y = 3000
    Ky = lcm_upto(y)
    prims = primes_upto(y)
    covers = {}
    for s in prims:
        F, chs, Lc = cover_np(s)
        if F is None:
            check('P6 searched cover heights up to 3000', False,
                  'no cover of height <= 40 for s=%d' % s)
            return
        covers[s] = (F, chs)
    Psi = {}  # nondecreasing envelope of the searched heights
    run = 1
    for s in prims:
        run = max(run, covers[s][0])
        Psi[s] = run
    pps = sorted(q for q in range(2, y + 1) if len(factor(q)) == 1)

    def tq_of(q, sq):
        # tau = min(sqrt(q), y/q); ceil is monotone, so
        # ceil(tau) = min(ceil(sqrt q), ceil(y/q)), both in integers
        t = min(math.isqrt(q - 1) + 1, -(-y // q))
        if t % sq == 0:
            t += 1
        return t

    def ge_tau(t, q):
        # t >= min(sqrt(q), y/q), in integers (t >= 0)
        return t * t >= q or t * q >= y

    def lt_tau_plus_2(t, q):
        # t < min(sqrt(q), y/q) + 2, in integers
        w = t - 2
        return (w < 0 or w * w < q) and w * q < y

    # J: least such that t_q * Psi(s) < q for every prime power q in (J,y]
    J = 1
    for q in pps:
        sq = next(iter(factor(q)))
        t = tq_of(q, sq)
        if t * Psi[sq] >= q:
            J = max(J, q)
    Kcum = [1, 1]
    for k in range(2, y + 1):
        Kcum.append(Kcum[-1] * k // math.gcd(Kcum[-1], k))
    KJ = Kcum[J]
    ok, total_max, nterms_max, dmax = True, Fraction(0), 0, 0
    trials = 0
    for p in (3001, 10007, 1000003, 998244353, 10**9 + 7):
        for h in (0, 1, 2, p // 2, p - 1):
            lo = -(-Ky // 4)
            R0 = lo + ((h * Ky - lo) % p)  # rho_0 = R0 / K_y
            if not (4 * R0 >= Ky and 2 * R0 <= Ky):
                ok = False
            R, D1 = R0, []
            for q in reversed(pps):
                if q <= J:
                    break
                sq = next(iter(factor(q)))
                if (R * Kcum[q]) % Ky:
                    ok = False  # invariant (Inv): K_q rho integral
                tq = tq_of(q, sq)
                if not (ge_tau(tq, q) and lt_tau_plus_2(tq, q) and tq % sq):
                    ok = False
                # q t_q >= min(q^(3/2), y), squared where needed: integers
                if not ((q * tq)**2 >= q**3 or q * tq >= y):
                    ok = False
                g = Ky // q
                pv = sq**vp(g, sq)
                if R % pv:
                    ok = False  # q rho not s-integral
                    break
                hq = (R // pv) % sq * pow((g // pv) % sq, -1, sq) % sq
                F, chs = covers[sq]
                B = cover_set(sq, chs, hq * tq % sq)
                if sum(Fraction(1, b) for b in B) > 1:
                    ok = False
                if sum(pow(b, -1, sq) for b in B) % sq != hq * tq % sq:
                    ok = False
                for b in B:
                    if tq * b >= q or b > Psi[sq]:
                        ok = False
                    d = q * tq * b
                    if largest_pp(d) != q or Ky % d or d > 3 * y * Psi[
                            prims[-1]]:
                        ok = False
                    D1.append(d)
                    R -= Ky // d
                # after the step the power of s in den(rho) is <= q/s
                g2 = Ky // (q // sq)
                if R % (sq**vp(g2, sq)):
                    ok = False
            total = Fraction(R0 - R, Ky)
            total_max = max(total_max, total)
            if R < 0 or (R * KJ) % Ky:
                ok = False
                continue
            # mixed radix on the rest
            tt, D2 = R * KJ // Ky, []
            for q in reversed([q for q in pps if q <= J]):
                sq = next(iter(factor(q)))
                u = tt % sq
                tt //= sq
                if u:
                    D2.append(Kcum[q] // u)
            Dall = D1 + D2
            if tt != 0 or len(set(Dall)) != len(Dall):
                ok = False
            if any(Ky % d for d in Dall) or any(d % p == 0 for d in Dall):
                ok = False
            if sum(Ky // d for d in Dall) != R0:
                ok = False
            red = sum(pow(d % p, -1, p) for d in Dall) % p
            if red != h % p:
                ok = False
            nterms_max = max(nterms_max, len(Dall))
            dmax = max(dmax, max(D1, default=0))
            trials += 1
    check(
        'P6 Lemma 2.4 step with searched covers, y=3000', ok and trials ==
        25, '%d targets; J=%d (least J with t_q Psi(s) < q above J); '
        'invariant, s !| t_q, q t_q >= min(q^1.5, y), P*(d)=q, d | K_y, '
        'grid part d <= 3 y Psi(y) = %d, exact sum and residue; maximum '
        'total subtracted approximately %.4f' %
        (trials, J, 3 * y * Psi[prims[-1]], float(total_max)))


def run_P7():
    # P7: closed forms (sympy is needed only here)
    import sympy
    l, v = sympy.symbols('l v', positive=True)
    I = sympy.integrate(v / (l - v), (v, 0, l / 2))
    ok7 = sympy.simplify(I - (sympy.log(2) - sympy.Rational(1, 2)) * l) == 0
    xs = np.linspace(0.0, 200.0, 200001)  # x = log u
    vals = 12 * np.log(np.maximum(xs, 1e-300)) - xs / 4
    sup_ok = bool(np.max(vals) <= 12 * math.log(48 / math.e) + 1e-9)
    check('P7 I(l/2) = (log 2 - 1/2) l and sup (log u)^12/u^(1/4)',
          ok7 and sup_ok, 'sympy integral; sup = (48/e)^12 at log u = 48')


# ======================================================= T2 small exact
def small_case(n, r):
    P = primes_upto(n)
    L = lcm_upto(n)
    rad = math.prod(P)
    HL = sum(L // k for k in range(1, n + 1))
    top = r * HL
    V = np.zeros(top + 1, bool)
    V[0] = True
    for k in range(1, n + 1):
        w = L // k
        new = V.copy()
        for a in range(1, r + 1):
            new[a * w:] |= V[:top + 1 - a * w]
        V = new
    vals = np.nonzero(V)[0].astype(np.int64)
    Q = {p: top_power(p, n) for p in P}
    m = {p: n // Q[p] for p in P}
    c = {p: L // Q[p] for p in P}
    cinv = {p: pow(c[p] % p, -1, p) for p in P}
    tab = {}
    for p in P:
        best, Lm = block_dict(p, m[p], r)
        arr = np.full(p, -1, np.int64)
        for s, (cost, vec) in best.items():
            arr[s] = cost
        tab[p] = (arr, Lm)
    sigma = {
        p: r * sum(pow(j, -1, p) for j in range(1, m[p] + 1)) % p
        for p in P
    }
    big = [p for p in P if p * p > n]
    small = [p for p in P if p * p <= n]
    out = {}

    # residue formula s_p(1/k) = 1/j if k = Q_p j else 0
    ok = True
    for p in P:
        for k in range(1, n + 1):
            got = (L // k) * cinv[p] % p
            want = pow(k // Q[p], -1, p) if k % Q[p] == 0 else 0
            ok &= got == want
    out['residue'] = ok

    def residues(bs):
        return {p: (bs % p) * cinv[p] % p for p in P}

    def admissible(res):
        good = np.ones(len(next(iter(res.values()))), bool)
        for p in P:
            good &= tab[p][0][res[p]] >= 0
        return good

    def Dval(res, primes, usep):
        tot = np.zeros(len(next(iter(res.values()))), np.int64)
        for p in primes:
            arr, Lm = tab[p]
            fac = L // ((p if usep else Q[p]) * Lm)
            tot += arr[res[p]] * fac
        return tot

    res = residues(vals)
    out['necessity'] = bool(admissible(res).all())
    # reflection
    sym_S = all((tab[p][0][s] >= 0) == (tab[p][0][(sigma[p] - s) % p] >= 0)
                for p in P for s in range(p))
    out['reflection'] = bool(np.array_equal(V, V[::-1])) and sym_S and all(
        top * cinv[p] % p == sigma[p] for p in P)
    D = Dval(res, big, True)
    E0 = Dval(res, small, False)
    comp = top - vals
    Dc = Dval(residues(comp), big, True)
    out['below'] = bool(np.all(vals >= D)) and bool(np.all(comp >= Dc))
    out['sharper'] = bool(np.all(vals >= D + E0))
    # K by direct count over [0, L)
    bs = np.arange(L, dtype=np.int64)
    Kdirect = int(admissible(residues(bs)).sum())
    prodS = math.prod(int((tab[p][0] >= 0).sum()) for p in P)
    out['K'] = (Kdirect, (L // rad) * prodS)
    # per-class count; a class is b mod rad
    cls = np.arange(rad, dtype=np.int64)
    rc = residues(cls)
    adm = admissible(rc)
    cl = cls[adm]
    rc = {p: rc[p][adm] for p in P}
    Dt = Dval(rc, big, True)
    rct = {p: (sigma[p] - rc[p]) % p for p in P}
    Dtt = Dval(rct, big, True)
    E0t = Dval(rc, small, False)
    lo, hi = Dt, top - Dtt

    def window(lo_, hi_):
        a = -((-(lo_ - cl)) // rad)
        b = (hi_ - cl) // rad
        return np.maximum(b - a + 1, 0)

    win = window(lo, hi)
    win2 = window(Dt + E0t, top - Dtt - Dval(rct, small, False))
    cntV = np.bincount(vals % rad, minlength=rad)[cl]
    out['class_in'] = bool(np.all(cntV <= win2)) and bool(np.all(win2 <=
                                                                 win))
    out['class_ub'] = bool(np.all(win <= (hi - lo) // rad + 1))
    out['pair_sum'] = int(Dt.sum()) == int(Dtt.sum())
    T = len(cl)
    mu = Fraction(int(Dt.sum()), T * L)
    Vsize = len(vals)
    K = Fraction(L, rad) * T
    out['count'] = (Vsize, float(Vsize / K), float(Fraction(top, L) -
                                                    2 * mu))
    out['absent'] = (int((win - cntV).sum()), int((win2 - cntV).sum()))
    # every class meets the count identity sum_t l_t = |T| (rH - 2 mu)
    out['ell'] = int((hi - lo).sum()) == T * top - 2 * int(Dt.sum())
    return out


def run_T2():
    ok_all = {
        k: True
        for k in ('residue', 'necessity', 'reflection', 'below', 'sharper',
                  'K', 'class_in', 'class_ub', 'pair_sum', 'ell')
    }
    rows = []
    for r in (1, 2, 3):
        for n in range(2, 14):
            o = small_case(n, r)
            for k in ok_all:
                if k == 'K':
                    ok_all[k] &= o['K'][0] == o['K'][1]
                else:
                    ok_all[k] &= bool(o[k])
            rows.append((n, r, o['count'], o['absent'], o['K'][0]))
    names = {
        'residue': 'residue formula (4.1) for every p <= n, k <= n',
        'necessity': 'every element of V_r(n) is locally admissible',
        'reflection': 'V, S_p symmetric; s_p(rH_n) = sigma_p',
        'below': 'x >= D(x) and rH - x >= D(rH - x) on all of V',
        'sharper': 'x >= D(x) + E_0(x) on all of V',
        'K': 'K = (L/rad) prod |S_p| by direct count over [0, L)',
        'class_in': 'V cap C_t inside [D(t)+E_0(t), rH - D~(t) - E_0~(t)]',
        'class_ub': 'window count <= l_t/delta + 1 for every class',
        'pair_sum': 'sum_t D(t~) = sum_t D(t)',
        'ell': 'sum_t l_t = |T| (rH - 2 mu)',
    }
    for k, v in ok_all.items():
        check('T2 ' + names[k], v, '36 pairs (n, r), 2 <= n <= 13')
    for n, r, cnt, ab, K in rows:
        if n in (6, 10, 12, 13):
            reading(
                'T2 n=%d r=%d' % (n, r),
                '|V|=%d K=%d |V|/K=%.4f rH-2mu=%.4f; absent admissible '
                'points passing x>=D and rH-x>=D(rH-x): %d; passing the '
                'sharper E_0 tests too: %d' %
                (cnt[0], K, cnt[1], cnt[2], ab[0], ab[1]))


# =================================================== T1 the completion
class Completion:
    """The partition of Step 2 and the completion of Step 3 at (n, r)."""

    def __init__(self, n, r, kind, blocks):
        self.n, self.r, self.kind = n, r, kind
        P = primes_upto(n)
        self.P = P
        self.L = L = lcm_upto(n)
        self.rad = math.prod(P)
        self.HL = sum(L // k for k in range(1, n + 1))
        self.top = r * self.HL
        self.Lk = [0] + [L // k for k in range(1, n + 1)]
        self.Q = {p: top_power(p, n) for p in P}
        self.m = {p: n // self.Q[p] for p in P}
        self.c = {p: L // self.Q[p] for p in P}
        self.cinv = {p: pow(self.c[p] % p, -1, p) for p in P}
        self.big = [p for p in P if p * p > n]
        self.small = [p for p in P if p * p <= n]
        self.blocks = blocks  # p -> (cost, choices, Lm)
        self.vecs = {}  # (p, s) -> minimising digit vector
        self.S = {p: np.array([v < 2**62 for v in blocks[p][0]])
                  for p in P}
        self.Slist = {p: [int(t) for t in np.nonzero(self.S[p])[0]]
                      for p in P}
        self.Hm = {p: harm(self.m[p]) for p in P}
        self.fac = {
            p: L // (p * blocks[p][2])
            for p in self.big
        }
        # CRT basis mod rad
        self.e = {}
        for p in P:
            M = self.rad // p
            self.e[p] = M * pow(M % p, -1, p) % self.rad
        # covers for odd p <= sqrt n
        self.F, self.cov = {}, {}
        for p in self.small:
            if p == 2:
                continue
            if kind == 'trivial':
                self.F[p] = p - 1
                self.cov[p] = {
                    h: (() if h == 0 else (pow(h, -1, p), ))
                    for h in range(p)
                }
            else:
                F, tab = cover_table(p, p - 1)
                self.F[p], self.cov[p] = F, tab
        for p in self.F:
            for h, B in self.cov[p].items():
                assert all(1 <= b <= self.F[p] for b in B)
                assert sum(Fraction(1, b) for b in B) <= 1
                assert sum(pow(b, -1, p) for b in B) % p == h
        self.Fmax = max(self.F.values())
        # levels
        lev = []
        for p in self.small:
            if p == 2:
                continue
            q = p
            while q <= n:
                lev.append((q, p))
                q *= p
        lev.sort(reverse=True)
        self.levels = []
        pools, owner = {}, {}
        for q, p in lev:
            if q * self.F[p] <= n:
                T = 1
                while 2 * T * q * self.F[p] <= n:
                    T *= 2
                pool = [q * T * b for b in range(1, self.F[p] + 1)]
                self.levels.append((q, p, 'ord', T))
            else:
                if q != self.Q[p]:
                    raise AssertionError('exceptional level below Q_p')
                pool = [q * j for j in range(1, self.m[p] + 1)]
                self.levels.append((q, p, 'exc', None))
            pools[q] = pool
        self.pools = pools
        # partition of [n]
        part = [None] * (n + 1)
        okp = True
        for p in self.big:
            for j in range(1, self.m[p] + 1):
                okp &= part[p * j] is None
                part[p * j] = ('N', p)
        for q, pool in pools.items():
            p = next(iter(factor(q)))
            for k in pool:
                okp &= 1 <= k <= n and part[k] is None
                f = factor(k)
                okp &= p**f.get(p, 0) == q
                okp &= all(pp**a < p for pp, a in f.items()
                           if pp not in (2, p))
                okp &= (k & (k - 1)) != 0
                okp &= all(pp * pp <= n for pp in f)
                part[k] = ('pool', q)
        R2 = []
        t = 1
        while t <= n:
            okp &= part[t] is None
            part[t] = ('R2', )
            R2.append(t)
            t *= 2
        self.G = [k for k in range(1, n + 1) if part[k] is None]
        M0 = math.prod(self.Q[p] for p in self.small)
        okp &= all(k >= 3 and M0 % k == 0 for k in self.G)
        for k in self.G:
            part[k] = ('G', )
        # Fact (E): all multiples of Q_p lie in Pool_{Q_p} (exceptional p)
        for q, p, typ, _ in self.levels:
            if typ == 'exc':
                okp &= all(part[k] == ('pool', q)
                           for k in range(q, n + 1, q))
        self.part_ok = okp
        self.part = part
        self.wG = sum(Fraction(1, k) for k in self.G)
        self.Q2 = self.Q[2]
        self.M0 = M0
        # denominator bound before each level i: odd prime powers <= q_i
        self.dbound = []
        for q, p, typ, T in self.levels:
            D = self.Q2
            for pp in self.small:
                if pp == 2:
                    continue
                e = 1
                while e * pp <= min(q, n):
                    e *= pp
                D *= e if pp <= q else 1
            self.dbound.append(D)

    def vec(self, p, s):
        out = self.vecs.get((p, s))
        if out is None:
            out = backtrack(p, self.m[p], self.blocks[p][1], s)
            self.vecs[p, s] = out
        return out

    def h_at(self, R, q, p):
        """(q rho) mod p for rho = R/L, and whether q rho is p-integral."""
        g = self.L // q
        v = vp(g, p)
        pv = p**v
        if R % pv:
            return None, pv
        return (R // pv) % p * pow((g // pv) % p, -1, p) % p, pv

    def run(self, rng):
        n, r, L = self.n, self.r, self.L
        tup = {p: rng.choice(self.Slist[p]) for p in self.P}
        b0 = sum((tup[p] * self.c[p] % p) * self.e[p]
                 for p in self.P) % self.rad
        lo = -((-(self.top - 4 * b0)) // (4 * self.rad))
        hi = (self.top - 2 * b0) // (2 * self.rad)
        k = rng.randint(lo, hi)
        b = b0 + k * self.rad
        assert 4 * b >= self.top and 2 * b <= self.top
        err = []
        res = {p: b % p * self.cinv[p] % p for p in self.P}
        if any(res[p] != tup[p] for p in self.P):
            err.append('crt')
        Dsc = sum(
            int(self.blocks[p][0][res[p]]) * self.fac[p] for p in self.big)
        R = b - Dsc
        info = {'status': None, 'err': err}
        if R < 0:
            info['status'] = 'below_D'
            return info
        a = [0] * (n + 1)
        used = [False] * (n + 1)
        for p in self.big:
            vec = self.vec(p, res[p])
            for j, aj in enumerate(vec, 1):
                if used[p * j]:
                    err.append('overlap')
                used[p * j] = True
                a[p * j] = aj
        # greedy on G
        if R > L:
            done = False
            for kk in self.G:
                for _ in range(r):
                    if R <= L:
                        done = True
                        break
                    R -= self.Lk[kk]
                    a[kk] += 1
                if done or R <= L:
                    done = True
                    break
            if R > L:
                info['status'] = 'greedy_exhausted'
                return info
        for kk in self.G:
            used[kk] = True
        x2 = R
        cost_ord, cost_exc = 0, 0
        for i, (q, p, typ, T) in enumerate(self.levels):
            if (R * self.dbound[i]) % L:
                err.append('invariant')
            h, pv = self.h_at(R, q, p)
            if h is None:
                err.append('p-integral')
                break
            if typ == 'ord':
                B = self.cov[p][T * h % p]
                amt = 0
                for bb in B:
                    kk = q * T * bb
                    if used[kk] or self.part[kk] != ('pool', q):
                        err.append('pool')
                    used[kk] = True
                    a[kk] = 1
                    amt += self.Lk[kk]
                if not amt * n < 2 * self.F[p] * L:
                    err.append('ord-cost')
                cost_ord += amt
            else:
                if h != res[p] or not self.S[p][h]:
                    err.append('exc-residue')
                    break
                vec = self.vec(p, h)
                amt = 0
                for j, aj in enumerate(vec, 1):
                    kk = q * j
                    if used[kk] or self.part[kk] != ('pool', q):
                        err.append('pool')
                    used[kk] = True
                    a[kk] = aj
                    amt += aj * self.Lk[kk]
                if Fraction(amt, L) > r * self.Hm[p] / q:
                    err.append('exc-cost')
                cost_exc += amt
            R -= amt
            if R % (pv * p):
                err.append('level-not-cleared')
        if (R * self.Q2) % L:
            err.append('final-denominator')
        info.update(x2=x2, cost_ord=cost_ord, cost_exc=cost_exc)
        if err:
            info['status'] = 'error'
            return info
        if R < 0:
            info['status'] = 'cost_exceeds_slack'
            return info
        N = R * self.Q2 // L
        e = self.Q2.bit_length() - 1
        if N == self.Q2:
            a[1] = 1
        else:
            for i in range(1, e + 1):
                a[2**i] = (N >> (e - i)) & 1
        if max(a) > r:
            err.append('digit')
        if sum(a[kk] * self.Lk[kk] for kk in range(1, n + 1) if a[kk]) != b:
            err.append('sum')
        info['status'] = 'error' if err else 'completed'
        info['digits'], info['b'] = a, b
        return info


def run_T1(n, r, kind):
    rng = random.Random('20261223 %d %d %s' % (n, r, kind))
    P = primes_upto(n)
    blocks = {p: block_np(p, n // top_power(p, n), r) for p in P}
    C = Completion(n, r, kind, blocks)
    stats = {}
    errs = []
    co_max = ce_max = 0
    for _ in range(500):
        info = C.run(rng)
        stats[info['status']] = stats.get(info['status'], 0) + 1
        errs += info['err']
        if info['status'] in ('completed',
                              'cost_exceeds_slack'):
            co_max = max(co_max, info['cost_ord'])
            ce_max = max(ce_max, info['cost_exc'])
    nlev = len(C.levels)
    nord = sum(1 for lv in C.levels if lv[2] == 'ord')
    Fm = C.Fmax
    ord_bound = 2 * Fm / n * nord
    lgF = 1 + math.log(Fm)
    exc_bound = sum(r * lgF / p**2 for p in P
                    if math.sqrt(n / Fm) < p <= math.sqrt(n))
    lvl_bound = float(
        sum(r * harm(C.m[p]) / q for q, p, t, _ in C.levels
            if t == 'exc'))
    ok = (C.part_ok and not errs and stats.get('error', 0) == 0
          and stats.get('completed', 0) > 0)
    check(
        'T1 completion n=%d r=%d %s covers' % (n, r, kind), ok,
        '500 admissible x in [rH/4, rH/2]: %s; %d levels '
        '(%d exceptional), F=%d' %
        (', '.join('%s %d' % kv for kv in sorted(stats.items())),
         nlev, nlev - nord, Fm, ))
    reading(
        'T1 costs n=%d r=%d %s' % (n, r, kind),
        'max ordinary %.4f vs (2F/n)#ord %.4f; max exceptional '
        '%.4f vs sum_{sqrt(n/F)<p<=sqrt n} r(1+log F)/p^2 %.4f '
        'and per-level sum r H_m/Q_p %.4f; w(G)=%.3f vs H_n/2='
        '%.3f' % (co_max / C.L, ord_bound, ce_max / C.L,
                  exc_bound, lvl_bound, float(C.wG),
                  C.HL / C.L / 2))


# ======================================================= T3 block data
CPP = r'''
#include <algorithm>
#include <atomic>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <string>
#include <thread>
#include <vector>
typedef long long ll;
typedef __int128 i128;
static ll pw(ll a, ll e, ll p) {
  ll r = 1; a %= p; if (a < 0) a += p;
  while (e) { if (e & 1) r = (ll)((i128)r * a % p);
              a = (ll)((i128)a * a % p); e >>= 1; }
  return r;
}
// decimal form of a nonnegative 128-bit integer
static std::string i128s(i128 v) {
  if (v == 0) return "0";
  std::string t; while (v > 0) { t += char('0' + (int)(v % 10)); v /= 10; }
  return std::string(t.rbegin(), t.rend());
}
static ll gcdl(ll a, ll b) { while (b) { ll t = a % b; a = b; b = t; }
                             return a; }
static i128 lcm_upto(ll m, i128 cap) {
  i128 L = 1;
  for (ll k = 2; k <= m; k++) {
    ll g = gcdl(k, (ll)(L % k)); if (L % k == 0) g = k;
    // test before multiplying, so that L / g * k is formed only when it
    // is <= cap (no signed overflow)
    if (L / g > cap / k) return -1;
    L = L / g * k;
  }
  return L;
}
// Least costs by residue.  On entry cur[0..p) is all INF.  While few
// residues are reached only those are extended; afterwards the whole array
// is rolled.  Both forms take the same minimum over the digit a of j.
// On return `hit` lists the reached residues in increasing order.
template <typename T>
static void dp(ll p, ll m, int r, const std::vector<T>& w,
               const std::vector<ll>& inv, T INF, std::vector<T>& cur,
               std::vector<ll>& hit) {
  hit.assign(1, 0); cur[0] = 0;
  std::vector<T> old; ll j = 1;
  for (; j <= m && (ll)hit.size() * 8 < p; j++) {
    size_t h = hit.size(); old.resize(h);
    for (size_t i = 0; i < h; i++) old[i] = cur[hit[i]];
    for (size_t i = 0; i < h; i++) {
      ll t = hit[i]; T v = old[i];
      for (int a = 1; a <= r; a++) {
        t += inv[j]; if (t >= p) t -= p;
        v = v + w[j];
        if (cur[t] >= INF) hit.push_back(t);
        if (v < cur[t]) cur[t] = v;
      }
    }
  }
  if (j > m) { std::sort(hit.begin(), hit.end()); return; }
  std::vector<T> nxt(p), tmp(p), tmp2(p);
  for (; j <= m; j++) {
    ll sh = inv[j]; T wj = w[j];
    std::copy(cur.begin(), cur.begin() + p, tmp.begin()); nxt = tmp;
    for (int a = 1; a <= r; a++) {
      for (ll s = 0; s < sh; s++) { T v = tmp[s - sh + p];
        tmp2[s] = (v >= INF) ? INF : v + wj; }
      for (ll s = sh; s < p; s++) { T v = tmp[s - sh];
        tmp2[s] = (v >= INF) ? INF : v + wj; }
      for (ll s = 0; s < p; s++) nxt[s] = std::min(nxt[s], tmp2[s]);
      std::swap(tmp, tmp2);
    }
    std::copy(nxt.begin(), nxt.end(), cur.begin());
  }
  hit.clear();
  for (ll s = 0; s < p; s++) if (cur[s] < INF) hit.push_back(s);
}
template <typename T>
static void stats(ll p, ll m, int r, ll sig, i128 Lm, T rH, bool isint,
                  ll Fstar, char* buf, size_t bl) {
  std::vector<ll> inv(m + 1);
  for (ll j = 1; j <= m; j++) inv[j] = pw(j, p - 2, p);
  std::vector<T> w(m + 1);
  T INF;
  if (isint) { for (ll j = 1; j <= m; j++) w[j] = (T)(Lm / j);
               INF = (T)(((i128)1) << 126); }
  else { for (ll j = 1; j <= m; j++) w[j] = (T)(1.0 / (double)j);
         INF = (T)1e300; }
  if (isint && sizeof(T) == 8) INF = (T)(((i128)1) << 62);
  static thread_local std::vector<T> cur;  // all INF between calls
  if ((ll)cur.size() < p) cur.resize(p, INF);
  std::vector<ll> hit; dp<T>(p, m, r, w, inv, INF, cur, hit);
  double tol = isint ? 0.0 : 1e-9;
  ll S = 0; int sym = 1, pair = 1, inj = 1;
  long double sd = 0, sd2 = 0, mxd = 0; i128 sdT = 0; T mx = 0;
  // exact sum of squared costs (units Lm^-2), formed only when it cannot
  // overflow: every cost is <= rH < 2^54 and at most p < 2^17 terms, so
  // the sum is < 2^125
  bool sq_ok = isint && (i128)rH < (((i128)1) << 54) && p < (1LL << 17);
  i128 sq2T = 0;
  for (ll s : hit) {
    S++;
    ll s2 = (sig - s + p) % p;
    if (cur[s2] >= INF) { sym = 0; continue; }
    T tot = cur[s] + cur[s2];
    if (isint) { if (tot > rH) pair = 0; if (tot != rH) inj = 0; }
    else { if ((double)tot > (double)rH + tol) pair = 0;
           if (std::fabs((double)tot - (double)rH) > tol) inj = 0; }
    if (isint) sdT += (i128)cur[s];
    if (sq_ok) sq2T += (i128)cur[s] * (i128)cur[s];
    if (cur[s] > mx) mx = cur[s];
    long double d = isint ? (long double)cur[s] / (long double)Lm
                          : (long double)cur[s];
    sd += d; sd2 += d * d; if (d > mxd) mxd = d;
  }
  for (ll s : hit) cur[s] = INF;
  int mean_ok, mean_eq, max_eq, dil = -1;
  if (isint) {
    i128 a = 2 * (i128)sdT, bnd = (i128)S * (i128)rH;
    mean_ok = a <= bnd; mean_eq = a == bnd; max_eq = mx == rH;
    if (Fstar > 0 && Fstar <= m) { ll T0 = m / Fstar;
      dil = ((i128)mx * T0 <= Lm); }
  } else {
    double a = 2.0 * (double)sd, bnd = (double)S * (double)rH;
    mean_ok = a <= bnd + tol * S; mean_eq = std::fabs(a - bnd) <= tol * S;
    max_eq = std::fabs((double)mx - (double)rH) <= tol;
    if (Fstar > 0 && Fstar <= m) { ll T0 = m / Fstar;
      dil = ((double)mx * T0 <= 1.0 + tol); }
  }
  int prec = isint ? (sizeof(T) == 8 ? 1 : 2) : 0;
  std::string e1 = isint ? i128s(sdT) : std::string("-1");
  std::string e2 = sq_ok ? i128s(sq2T) : std::string("-1");
  snprintf(buf, bl, "%lld %d %lld %lld %d %d %d %d %d %d %d %lld %d "
           "%.17Lg %.17Lg %.17Lg %s %s\n", p, r, m, S, prec, sym, pair,
           mean_ok, inj, mean_eq, max_eq, Fstar, dil, sd, sd2, mxd,
           e1.c_str(), e2.c_str());
}
int main(int argc, char** argv) {
  ll n = atoll(argv[1]);
  int nthreads = atoi(argv[2]);
  std::vector<int> rs; for (int i = 3; i < argc; i++) rs.push_back(atoi(argv[i]));
  std::vector<char> comp(n + 1, 0); std::vector<ll> pr;
  for (ll i = 2; i <= n; i++) if (!comp[i]) { pr.push_back(i);
    for (ll j = i * i; j <= n; j += i) comp[j] = 1; }
  std::vector<ll> big; for (ll p : pr) if (p * p > n) big.push_back(p);
  std::vector<std::string> out(big.size());
  std::atomic<size_t> next(0);
  auto work = [&]() {
    for (;;) {
      size_t idx = next.fetch_add(1); if (idx >= big.size()) break;
      ll p = big[idx], m = n / p;
      std::vector<ll> inv(m + 1);
      for (ll j = 1; j <= m; j++) inv[j] = pw(j, p - 2, p);
      // least cover height F*: B in [F], real sum <= 1, every residue
      // (impossible when [cap] has fewer than p subsets)
      ll cap = std::min<ll>(m, 80), Fstar = -1;
      if (cap >= 62 || (1LL << cap) >= p) {
        i128 Lc = lcm_upto(cap, ((i128)1) << 120);
        std::vector<i128> c(p, (i128)-1), c2; c[0] = 0;
        for (ll b = 1; b <= cap; b++) {
          ll sh = inv[b]; i128 wb = Lc / b; c2 = c;
          for (ll s = 0; s < p; s++) {
            i128 v = c[s]; if (v < 0) continue; i128 nv = v + wb;
            if (nv > Lc) continue;
            ll t = s + sh; if (t >= p) t -= p;
            if (c2[t] < 0 || nv < c2[t]) c2[t] = nv;
          }
          c.swap(c2); ll cov = 0;
          for (ll s = 0; s < p; s++) if (c[s] >= 0) cov++;
          if (cov == p) { Fstar = b; break; }
        }
      }
      std::string lines;
      for (int r : rs) {
        ll sig = 0; for (ll j = 1; j <= m; j++) sig = (sig + inv[j]) % p;
        sig = sig * r % p;
        i128 Lm = lcm_upto(m, ((i128)1) << 126);
        i128 rH = -1;
        if (Lm > 0) {
          // Hs = Lm H_m, accumulated only while it stays below 2^124
          const i128 lim = ((i128)1) << 124; i128 Hs = 0;
          for (ll j = 1; j <= m && Hs >= 0; j++) {
            i128 t = Lm / j; if (Hs >= lim - t) Hs = -1; else Hs += t; }
          if (Hs >= 0) rH = Hs * r; }
        char buf[512];
        if (rH > 0 && rH < (((i128)1) << 61))
          stats<ll>(p, m, r, sig, Lm, (ll)rH, true, Fstar, buf, sizeof buf);
        else if (rH > 0 && rH < (((i128)1) << 125) / (i128)(p + 1))
          stats<i128>(p, m, r, sig, Lm, rH, true, Fstar, buf, sizeof buf);
        else {
          double Hm = 0; for (ll j = 1; j <= m; j++) Hm += 1.0 / j;
          stats<double>(p, m, r, sig, 0, r * Hm, false, Fstar, buf,
                        sizeof buf);
        }
        lines += buf;
      }
      out[idx] = lines;
    }
  };
  unsigned nt = nthreads < 1 ? 1 : (unsigned)nthreads;
  if (nt > 4) nt = 4;
  std::vector<std::thread> th;
  for (unsigned i = 0; i < nt; i++) th.emplace_back(work);
  for (auto& t : th) t.join();
  for (auto& s : out) fputs(s.c_str(), stdout);
  return 0;
}
'''


def compile_cpp(tmp):
    src = Path(tmp) / 'blocks.cpp'
    exe = Path(tmp) / 'blocks'
    src.write_text(CPP)
    for cxx in ('c++', 'clang++', 'g++'):
        if shutil.which(cxx):
            res = subprocess.run(
                [cxx, '-O2', '-std=c++17', '-pthread',
                 str(src), '-o',
                 str(exe)],
                capture_output=True, text=True)
            if res.returncode == 0:
                return exe
    return None


def run_T3():
    with tempfile.TemporaryDirectory() as tmp:
        exe = compile_cpp(tmp)
        if exe is None:
            check('T3 C++ compiler available', False, 'no c++/clang++/g++')
            return
        block_checks(exe)


V_CACHE = {}


def distinct_V(m, r, cap):
    """The distinct elements of V_r(m), scaled by L_m, as a set of
    integers; None as soon as there are more than cap of them."""
    key = (m, r)
    if key in V_CACHE and (V_CACHE[key] is not None or
                           V_CACHE.get((m, r, 'cap'), 0) >= cap):
        got = V_CACHE[key]
        return None if got is None or len(got) > cap else got
    Lm = lcm_upto(m)
    V = {0}
    for j in range(1, m + 1):
        w = Lm // j
        V = {v + a * w for v in V for a in range(r + 1)}
        if len(V) > cap:
            V_CACHE[key], V_CACHE[(m, r, 'cap')] = None, cap
            return None
    V_CACHE[key], V_CACHE[(m, r, 'cap')] = V, cap
    return V


def E0_mean_max(n, r):
    """E_0 of Section 5.2 for a uniform residue tuple: returns
    (E E_0(U), max E_0) as Fractions, E_0 = sum_{p <= sqrt n}
    d_p(U_p)/Q_p, d_p being the least real block sum with residue U_p."""
    mean, mx = Fraction(0), Fraction(0)
    for p in primes_upto(math.isqrt(n)):
        Q = top_power(p, n)
        best, Lm = block_dict(p, n // Q, r)
        costs = [c for c, _ in best.values()]
        mean += Fraction(sum(costs), Lm * len(costs) * Q)
        mx += Fraction(max(costs), Lm * Q)
    return mean, mx


def block_checks(exe):
    # least cover heights for odd p <= sqrt n (for the F readings)
    for n in (1500, 10**4, 10**5):
        nthr = 1  # one thread for the block program
        res = subprocess.run([str(exe), str(n), str(nthr), '1', '2', '3'],
                             capture_output=True, text=True, timeout=550)
        if res.returncode:
            check('T3 block program n=%d' % n, False, res.stderr[:200])
            continue
        rows = [ln.split() for ln in res.stdout.splitlines()]
        l = math.log(n)
        u = math.log(l)
        Z = math.floor(l * u / math.log(u)**2)
        Fsmall = max(cover_np(p)[0] for p in primes_upto(math.isqrt(n))
                     if p > 2)
        for r in (1, 2, 3):
            R = [x for x in rows if int(x[1]) == r]
            nexact = sum(1 for x in R if x[4] != '0')
            sym = all(x[5] == '1' for x in R)
            pair = all(x[6] == '1' for x in R)
            mean = all(x[7] == '1' for x in R)
            inj = [x for x in R if x[8] == '1' and x[4] != '0']
            injok = all(x[9] == '1' and x[10] == '1' for x in inj)
            # third identity of (5b): on an injective block d_p(U_p) is
            # uniform on the distinct elements of V_r(m), so |S_p|, the
            # sum and the sum of squares of the costs (units 1/L_m) equal
            # those of V_r(m); compared exactly, with the variances
            var_ok, var_n = True, 0
            for x in inj:
                m, S = int(x[2]), int(x[3])
                if x[16] == '-1' or x[17] == '-1':
                    var_ok = False
                    continue
                s1, s2 = int(x[16]), int(x[17])
                V = distinct_V(m, r, S)
                if V is None or len(V) != S:
                    var_ok = False
                    continue
                t1, t2 = sum(V), sum(v * v for v in V)
                vb = Fraction(S * s2 - s1 * s1, S * S)
                vV = Fraction(S * t2 - t1 * t1, S * S)
                if (s1, s2) != (t1, t2) or vb != vV:
                    var_ok = False
                var_n += 1
            check(
                'T3 injective-block variance n=%d r=%d' % (n, r), var_ok and
                var_n == len(inj), '%d of %d injective blocks: |S_p| = '
                '|V_r(m)|, and the sum and the sum of squares of d_p over '
                'S_p equal those over the distinct elements of V_r(m) '
                '(exact integers), so Var d_p(U_p) = variance of the '
                'uniform law on V_r(m)' % (var_n, len(inj)))
            dil = [x for x in R if x[12] != '-1']
            dilok = all(x[12] == '1' for x in dil)
            window = [x for x in R if int(x[0]) * Z > n]
            win_exact = all(x[4] != '0' for x in window)
            noninj = sum(1 for x in window if x[8] != '1')
            check(
                'T3 blocks n=%d r=%d' % (n, r), sym and pair and mean and
                injok and dilok and win_exact,
                '%d blocks (%d exact, %d double): S_p symmetric, '
                'd(s)+d(sigma-s) <= rH_m, E d_p <= rH_m/2; %d injective '
                'blocks with mean rH_m/2 and max rH_m exactly; dilation '
                'd_p <= 1/floor(m/F*_p) on %d blocks with m >= F*_p' %
                (len(R), nexact, len(R) - nexact, len(inj), len(dil)))
            # readings
            mu = W = var = 0.0
            ratio_max, over2 = 0.0, 0
            for x in R:
                p, S = int(x[0]), int(x[3])
                sd, sd2, mx = float(x[13]), float(x[14]), float(x[15])
                mu += sd / S / p
                W += mx / p
                var += (sd2 / S - (sd / S)**2) / p**2
                if x[12] != '-1':
                    rat = (mx / p) / (int(x[11]) / n)
                    ratio_max = max(ratio_max, rat)
                    over2 += rat > 2
            E = (u * u / 2 + u * math.log(u)) / l
            sig = math.sqrt(var)
            e0m, e0x = E0_mean_max(n, r)
            reading(
                'T3 n=%d r=%d E_0' % (n, r),
                'uniform residue tuple U: E E_0(U) = %.5f, max E_0 = %.5f, '
                'E E_0(U)/sigma = %.3f, max E_0/sigma = %.3f (E_0(x) = '
                'sum_{p<=sqrt n} d_p(s_p(x))/Q_p; sigma from the blocks '
                'p > sqrt n)' % (float(e0m), float(e0x), float(e0m) / sig,
                                 float(e0x) / sig))
            reading(
                'T3 n=%d r=%d' % (n, r),
                'mu=%.5f W=%.5f sigma=%.6f; (r/2)E=%.5f rE=%.5f, '
                'sigma*sqrt(n)/u^1.5=%.4f; Z=%d, non-injective primes in '
                '(n/Z, n]: %d of %d; max over dilation blocks of '
                '(max d_p/p)/(F*_p/n) = %.3f (%d blocks above 2, bound 4)' %
                (mu, W, sig, r * E / 2, r * E, sig * math.sqrt(n) / u**1.5,
                 Z, noninj, len(window), ratio_max, over2))
        for Fv, lab in ((Fsmall, 'F = max F*_p over odd p <= sqrt n'),
                        (l * u * max(math.log(u), 1e-9)**12,
                         'F = l u (log u)^12')):
            lo = math.sqrt(n / Fv)
            sp2 = sum(1 / p**2 for p in primes_upto(math.isqrt(n))
                      if p > lo)
            reading(
                'T3 n=%d prime-square sum' % n,
                '%s = %.3g: sum_{sqrt(n/F)<p<=sqrt n} p^-2 = %.5f, '
                '2 sqrt(F/n)/l = %.5f, ratio %.3f' %
                (lab, Fv, sp2, 2 * math.sqrt(Fv / n) / l,
                 sp2 / (2 * math.sqrt(Fv / n) / l)))


# ================================================== M negative controls
def run_M():
    # M1: n=3, r=2, x=1/6 is admissible, below D(x) and not in V_2(3)
    n, r = 3, 2
    L = lcm_upto(n)
    vals = set()
    for a1 in range(3):
        for a2 in range(3):
            for a3 in range(3):
                vals.add(Fraction(a1, 1) + Fraction(a2, 2) + Fraction(a3, 3))
    x = Fraction(1, 6)
    b = x * L
    P = primes_upto(n)
    adm = True
    Dx = Fraction(0)
    for p in P:
        Q = top_power(p, n)
        m = n // Q
        best, Lm = block_dict(p, m, r)
        cp = L // Q
        sp = int(b) * pow(cp % p, -1, p) % p
        adm &= sp in best
        if p * p > n:
            Dx += Fraction(best[sp][0], Lm) / p
    check('M1 an admissible point below D(x) is absent (n=3, r=2, x=1/6)',
          adm and Dx > x and x not in vals,
          'admissible=%s D(x)=%s' % (adm, Dx))
    # M2: the completion checker rejects a forged digit vector
    C = Completion(150, 1, 'searched',
                   {p: block_np(p, 150 // top_power(p, 150), 1)
                    for p in primes_upto(150)})
    rng = random.Random(5)
    got = None
    for _ in range(200):
        info = C.run(rng)
        if info['status'] == 'completed':
            got = info
            break
    ok2 = False
    if got is not None:
        a = list(got['digits'])
        k = next(k for k in range(150, 0, -1) if a[k] == 0)
        a[k] = 1
        ok2 = (sum(a[j] * C.Lk[j] for j in range(1, 151)) != got['b'] and
               sum(got['digits'][j] * C.Lk[j]
                   for j in range(1, 151)) == got['b'])
    check('M2 a forged digit vector (one digit changed) is rejected', ok2,
          'n=150 r=1: the sum test separates the true and forged vectors')
    # M3: projection without K_y > 4p misses residues (p=7, y=3)
    p, y = 7, 3
    Ky = lcm_upto(y)
    hit = {
        Fraction(t, Ky).numerator * pow(Fraction(t, Ky).denominator, -1, p)
        % p
        for t in range(Ky + 1) if Fraction(1, 4) <= Fraction(t, Ky) <=
        Fraction(1, 2)
    }
    check('M3 the hypothesis K_y > 4p of Lemma 2.3 matters', len(hit) < p,
          'K_3 = 6: %d of 7 residues in [1/4, 1/2]' % len(hit))
    # M4: a non-admissible target exists (n=600: S_599 != Z/599)
    best, Lm = block_dict(599, 1, 1)
    check('M4 local condition is a real restriction (n=600, p=599)',
          len(best) == 2, '|S_599| = %d' % len(best))


def cpu():
    t = os.times()
    return t.user + t.system + t.children_user + t.children_system


def run_task(task):
    """Run one group of checks in a worker; an exception is a failure."""
    fn, args = task
    RESULTS.clear()
    LINES.clear()
    label = ' '.join([fn.__name__[4:]] + [str(x) for x in args])
    c0, w0 = cpu(), time.time()
    try:
        fn(*args)
    except Exception:
        check(label + ' raised an exception', False, traceback.format_exc())
    LINES.append('TIME  %s: %.1f s CPU, %.1f s wall' %
                 (label, cpu() - c0, time.time() - w0))
    return list(RESULTS), list(LINES)


def main():
    w0 = time.time()
    tasks = [(run_T3, ()), (run_P6, ()), (run_P1_P5, ()), (run_P7, ()),
             (run_T2, ()), (run_M, ())]
    tasks += [(run_T1, (n, r, kind)) for n in (2000, 600, 150)
              for r in (1, 2, 3) for kind in ('trivial', 'searched')]
    results = []
    workers = min(WORKERS, os.cpu_count() or 1)
    with ProcessPoolExecutor(max_workers=workers) as pool:
        for res, lines in pool.map(run_task, tasks):
            results += res
            print('\n'.join(lines), flush=True)
    nf = sum(1 for _, ok in results if not ok)
    names = {name for name, _ in results}
    complete = len(results) == len(names) == EXPECTED_CHECKS
    if not complete:
        print('FAIL  expected %d distinct checks, got %d (%d distinct)' %
              (EXPECTED_CHECKS, len(results), len(names)))
    print('%d checks, %d failed; %.1f s CPU (all processes), %.1f s wall. '
          'Finite checks of exact identities and edge cases; the asymptotic '
          'statement is not checked here.' %
          (len(results), nf, cpu(), time.time() - w0))
    return 0 if complete and nf == 0 else 1


if __name__ == '__main__':
    sys.exit(main())
