"""
Zero-float exact rational (Fraction / int) certification for Paper 78:
Exact Renewal Bounds for Sidon Sets and gamma-Golomb Rulers.

Certifies:
  - Theorem 1 (Theorem A): diam(A) > (k^2 - (4*sqrt(2)/3)*k^(3/2)) / gamma
    for ALL integers gamma >= 1 and ALL k >= 1.
  - Theorem 2 (Theorem B): |A| < sqrt(gamma*N) + (2*sqrt(2)/3)*(gamma*N)^(1/4) + 4/9
    for ALL integers gamma >= 1 and ALL N >= 1.
  - Theorem 4 (Theorem D): elementary inequality G_1(t) >= -1/2 (via e^3 > 16)
    underlying h(s) >= 8/3 for all s > 0.
  - Theorem 5 (Theorem E): exact symmetric boxcar mixture identity and K-atom
    convex interpolant identities for K in {1, 2, 4, 8, 16}.

ZERO floats, ZERO math imports, 100% fractions.Fraction + int exact arithmetic.
"""

from fractions import Fraction


def fact(n):
    res = 1
    for i in range(2, n + 1):
        res *= i
    return res


def exp_interval(x, terms=24):
    """Exact rational enclosure [lo, hi] of exp(x) for Fraction x >= 0.
    Uses Taylor series sum_{j=0}^{terms} x^j/j! and self-contained geometric
    tail bound R <= (x^{terms+1}/(terms+1)!) * (terms+2)/(terms+2-x) for
    0 <= x < terms + 2 (no prior upper bound on e assumed).
    """
    assert x >= 0
    assert x < terms + 2
    s = Fraction(0)
    xp = Fraction(1)
    f = 1
    for j in range(terms + 1):
        if j > 0:
            xp *= x
            f *= j
        s += xp / f
    next_term = (xp * x) / (f * (terms + 1))
    rem = next_term * Fraction(terms + 2, 1) / (Fraction(terms + 2, 1) - x)
    return (s, s + rem)


def iv_add(a, b):
    return (a[0] + b[0], a[1] + b[1])


def iv_sub(a, b):
    return (a[0] - b[1], a[1] - b[0])


def iv_mul(a, b):
    prods = (a[0] * b[0], a[0] * b[1], a[1] * b[0], a[1] * b[1])
    return (min(prods), max(prods))


def iv_scale(c, a):
    if c >= 0:
        return (c * a[0], c * a[1])
    return (c * a[1], c * a[0])


def exp_iv_range(iv, terms=24):
    """Since exp is strictly increasing, exp([a, b]) = [exp_lo(a), exp_hi(b)]."""
    lo, _ = exp_interval(iv[0], terms)
    _, hi = exp_interval(iv[1], terms)
    return (lo, hi)


def g_point_interval(z):
    """Exact rational enclosure [lo, hi] of g(z) = r(z) - 2 at rational z in [1, 4].
    Uses the exact step formula on [m, m+1):
        r(z) = e^z + sum_{j=1}^m (-1)^j * ((z-j)^j/j! + (z-j)^{j-1}/(j-1)!) * e^{z-j}.
    At z = 1 evaluates the right limit r(1+) = e - 1; at z = 4 uses m = 3 by continuity.
    """
    if z == Fraction(4):
        m = 3
    else:
        m = int(z)
    assert 1 <= m <= 3
    res = exp_interval(z, terms=24)
    for j in range(1, m + 1):
        u = z - j
        fj = fact(j)
        fjm1 = fact(j - 1)
        poly = (u ** j) * Fraction(1, fj) + (u ** (j - 1)) * Fraction(1, fjm1)
        term_iv = iv_scale(poly, exp_interval(u, terms=24))
        if j % 2 == 1:
            res = iv_sub(res, term_iv)
        else:
            res = iv_add(res, term_iv)
    return (res[0] - 2, res[1] - 2)


def g_interval_on_cell(a, b, lip):
    """Exact rational enclosure [lo, hi] of g(z) on [a, b] via Mean Value Theorem:
    |g(z) - g(mid)| <= lip * (b - a) / 2, where lip >= sup_{(a, b)} |g'|.
    """
    assert a <= b
    mid = (a + b) * Fraction(1, 2)
    hw = (b - a) * Fraction(1, 2)
    lo, hi = g_point_interval(mid)
    err = lip * hw
    return (lo - err, hi + err)


def certify_constants():
    """Certify exact rational brackets for e and sqrt(2)."""
    e_lo, e_hi = exp_interval(Fraction(1), terms=24)
    assert e_hi < Fraction(3), "Failed to certify e < 3"
    assert e_lo > Fraction(27182818284, 10 ** 10)
    assert e_hi < Fraction(27182818285, 10 ** 10)

    s2_lo = Fraction(1414213562373095, 10 ** 15)
    s2_hi = Fraction(1414213562373096, 10 ** 15)
    assert s2_lo * s2_lo < 2 < s2_hi * s2_hi
    return (e_lo, e_hi), (s2_lo, s2_hi)


def certify_theorem_A(e_iv, s2_iv):
    """Certify Theorem 1 (Theorem A):
    diam(A) > (k^2 - (4*sqrt(2)/3)*k^(3/2)) / gamma for ALL k >= 1, gamma >= 1.
    """
    e_lo, e_hi = e_iv
    s2_lo, s2_hi = s2_iv
    c_lo = Fraction(2, 3) * s2_lo
    c_hi = Fraction(2, 3) * s2_hi
    b_lo = Fraction(4, 3) * s2_lo
    b_hi = Fraction(4, 3) * s2_hi

    # Step 1: k = 1..12 via trivial difference counting diam(A) >= k*(k-1)/(2*gamma)
    # Strict inequality k*(k-1)/2 > k^2 - b*k^{3/2}  <=>  128*k > 9*(k+1)^2.
    for k in range(1, 13):
        assert 128 * k > 9 * (k + 1) * (k + 1), f"Counting bound failed at k={k}"

    # Step 2: k >= 13 and gamma >= k: diam(A) >= k - 1 >= (k^2 - k)/gamma > (k^2 - b*k^{3/2})/gamma
    # Equivalent to b*sqrt(k) > 1, certified by b_lo > 1.
    assert b_lo > 1

    # Step 3: Certify sup_{s in [1, 2]} |g(s)| = 3 - e < 282/1000.
    # On (1, 2), g'(s) = e^{s-1}*(e - 1 - s), so g increases on [1, e-1] and decreases on [e-1, 2].
    B12_analytic_hi = Fraction(3) - e_lo
    assert B12_analytic_hi < Fraction(282, 1000)
    # Certify max g(e-1) = e^{e-2} - 2 < 3 - e (sound: LHS_hi < RHS_lo):
    e_minus_2_iv = (e_lo - 2, e_hi - 2)
    g_max_12_iv = exp_iv_range(e_minus_2_iv)
    assert g_max_12_iv[1] - 2 < Fraction(3) - e_hi
    # Certify g(2) = e^2 - 2*e - 2 > e - 3 (sound: LHS_lo > RHS_hi):
    e2_iv = iv_mul(e_iv, e_iv)
    g2_lo = e2_iv[0] - 2 * e_hi - 2
    assert g2_lo > e_hi - 3
    # Cross-check sup_{[1,2]} |g| with 64 MVT subcells (using |g'| <= 1 < 3 on (1, 2)):
    assert e_hi - 2 < 1 and e_hi * (3 - e_lo) < 1
    B12_mvt_hi = Fraction(0)
    for j in range(64):
        lo, hi = g_interval_on_cell(
            Fraction(1) + Fraction(j, 64),
            Fraction(1) + Fraction(j + 1, 64),
            Fraction(1),
        )
        B12_mvt_hi = max(B12_mvt_hi, abs(lo), abs(hi))
    assert B12_mvt_hi < Fraction(29, 100)

    # Step 4: For k >= 13 and 1 <= gamma <= k - 1:
    # Bracket sqrt(13):
    s13_lo = Fraction(360555, 100000)
    s13_hi = Fraction(360556, 100000)
    assert s13_lo * s13_lo < 13 < s13_hi * s13_hi

    # (a) Monotonicity of Main(gamma) in gamma: 1/sqrt(1 - b/sqrt(k)) < c*sqrt(k)
    # <=> (8/9)*k*(1 - b/sqrt(k)) > 1. Since k - b*sqrt(k) increases for k >= 13, check k = 13:
    assert Fraction(8, 9) * 13 * (1 - b_hi / s13_lo) > 1

    # (b) Monotonicity of prefactor (k - gamma)*X(gamma) in gamma:
    # Need k - 1 - b*sqrt(k) > 0 for k >= 13; check k = 13:
    assert 13 - 1 - b_hi * s13_hi > 0

    # (c) Positivity of k - c*sqrt(k) - 4/9 for k >= 13 (before squaring):
    assert 13 - c_hi * s13_hi - Fraction(4, 9) > 0

    # (d) Exact squaring identity:
    # (k - c*sqrt(k) - 4/9)^2 - (k^2 - 2*c*k^{3/2} + 1) = (16*sqrt(2)/27)*sqrt(k) - 65/81 > 0 for k >= 1:
    assert Fraction(16, 27) * s2_lo > Fraction(65, 81)

    # (e) Verify M_*(k) = 1 + sqrt((k - b*sqrt(k))/2) >= 2 for k >= 13 (i.e. k - b*sqrt(k) >= 2):
    assert 13 - b_hi * s13_hi > 2

    # (f) Verify tail/k < gap/k for ALL n = floor(M_*(k) - 2) >= 0:
    rhs_margin = Fraction(8, 9) - Fraction(16, 81 * 13)
    C_tail = B12_analytic_hi * Fraction(1, 3)
    lhs_n0 = C_tail * (s2_hi * (s2_hi * 2 + 2) + Fraction(4, 3))
    assert lhs_n0 < rhs_margin, f"Theorem A n=0 check failed: {lhs_n0} >= {rhs_margin}"

    # Verify strict decrease of 2^{-n} * (A_lin * n + B_lin) for all n >= 0:
    A_lin = s2_hi * s2_hi
    B_lin = 2 * s2_hi * s2_hi + 2 * s2_hi + Fraction(4, 3)
    assert A_lin < B_lin

    return {
        "B12_hi": B12_analytic_hi,
        "lhs_n0": lhs_n0,
        "rhs_margin": rhs_margin,
        "ratio_n0": lhs_n0 / rhs_margin,
    }


def certify_theorem_B(e_iv, s2_iv):
    """Certify Theorem 2 (Theorem B):
    |A| < sqrt(gamma*N) + (2*sqrt(2)/3)*(gamma*N)^(1/4) + 4/9
    for ALL integers gamma >= 1 and ALL integers N >= 1.
    """
    e_lo, e_hi = e_iv
    s2_lo, s2_hi = s2_iv
    c_lo = Fraction(2, 3) * s2_lo
    c_hi = Fraction(2, 3) * s2_hi

    # Step 1: Small gamma*N in {1, 2, 3}:
    # Since |A| <= N <= gamma*N, verify gamma*N < sqrt(gamma*N) + c*(gamma*N)^(1/4) + 4/9.
    assert 1 + c_lo + Fraction(4, 9) > 1
    assert Fraction(118, 100) ** 4 < 2
    assert s2_lo + c_lo * Fraction(118, 100) + Fraction(4, 9) > 2
    assert Fraction(173, 100) ** 2 < 3 and Fraction(131, 100) ** 4 < 3
    assert Fraction(173, 100) + c_lo * Fraction(131, 100) + Fraction(4, 9) > 3

    # Step 2: Verify Q'(k) > 0 for k >= k_0(u) and u >= sqrt(2):
    # Q'(k) >= 2*u^2 + c*u - (4/3)*E(M) >= 4 + (4/3) - (4/3)*((3-e)/3) > 0:
    B12_hi = Fraction(3) - e_lo
    assert Fraction(16, 3) - Fraction(4, 9) * B12_hi > 0

    # Step 3: Lipschitz bounds on (1, 2), (2, 3), (3, 4):
    # On (1, 2): |g'| <= 1.
    # Since sup_{[1,2]} |g| <= 3 - e < 3/10, Contraction Lemma gives
    # sup_{[2,3]} |g| < 3/20 and sup_{[3,4]} |g| < 3/40.
    # On (m, m+1) (m >= 2), g'(z) = g(z) - g(z-1), giving lip([2,3]) = 9/20, lip([3,4]) = 9/40.
    assert B12_hi < Fraction(3, 10)
    lip_by_int = {1: Fraction(1), 2: Fraction(9, 20), 3: Fraction(9, 40)}

    # Certify B4 = sup_{[3, 4]} |g| < 9/2000 via 512 exact MVT subcells on [3, 4]:
    B4_hi = Fraction(0)
    for j in range(512):
        lo, hi = g_interval_on_cell(
            Fraction(3) + Fraction(j, 512),
            Fraction(3) + Fraction(j + 1, 512),
            lip_by_int[3],
        )
        B4_hi = max(B4_hi, abs(lo), abs(hi))
    assert B4_hi < Fraction(9, 2000), f"B4_hi = {B4_hi} >= 9/2000"

    # Step 4: Finite range M in [2, 4] (128 cells of width 1/64):
    K = 64
    g_cells = {}
    for idx in range(K, 4 * K):
        a = Fraction(idx, K)
        b = Fraction(idx + 1, K)
        m_int = idx // K
        g_cells[idx] = g_interval_on_cell(a, b, lip_by_int[m_int])

    w_bins = []
    for j in range(K):
        a = Fraction(j, K)
        b = Fraction(j + 1, K)
        w = (b * b - a * a) * Fraction(1, 2) - (b * b * b - a * a * a) * Fraction(1, 3)
        assert w > 0
        w_bins.append(w)
    assert sum(w_bins) == Fraction(1, 6)

    min_margin_finite = None
    for p in range(2 * K, 4 * K):
        M_lo = Fraction(p, K)
        M_hi = Fraction(p + 1, K)
        E_ub = Fraction(0)
        for j in range(K):
            idx0 = p - K + j
            g_lo = min(g_cells[idx0][0], g_cells[idx0 + 1][0])
            E_ub += (-2) * w_bins[j] * g_lo
        u_lo = s2_lo * (M_lo - 1)
        u_hi = s2_hi * (M_hi - 1)
        gap_lo = Fraction(5, 9) * c_lo * u_lo + Fraction(56, 81)
        if E_ub <= 0:
            margin_lo = gap_lo
        else:
            poly_hi = (
                u_hi ** 3
                + c_hi * (u_hi ** 2)
                + Fraction(8, 9) * u_hi
                - Fraction(5, 9) * c_lo
            )
            margin_lo = gap_lo - s2_hi * E_ub * poly_hi
        assert margin_lo > 0, f"Theorem B finite failed at p={p}: margin={margin_lo}"
        if min_margin_finite is None or margin_lo < min_margin_finite:
            min_margin_finite = margin_lo

    # Step 5: Infinite tail M in [4, inf), n = floor(M - 4) >= 0:
    # For n >= 3, tail_hi(n+1)/tail_hi(n) < (1/2) * ((n+5)/(n+4))^3 <= (1/2)*(8/7)^3 = 256/343 < 1.
    assert Fraction(1, 2) * (Fraction(8, 7) ** 3) < 1
    tail_margins = []
    for n in range(0, 5):
        u_lo = s2_lo * (n + 3)
        u_hi = s2_hi * (n + 4)
        gap_lo = Fraction(5, 9) * c_lo * u_lo + Fraction(56, 81)
        poly_hi = u_hi ** 3 + c_hi * (u_hi ** 2) + Fraction(8, 9) * u_hi
        tail_hi = (B4_hi * Fraction(1, 3)) * Fraction(1, 2 ** n) * s2_hi * poly_hi
        margin_lo = gap_lo - tail_hi
        assert margin_lo > 0, f"Theorem B tail failed at n={n}: margin={margin_lo}"
        tail_margins.append((n, margin_lo))

    return {
        "B4_hi": B4_hi,
        "min_margin_finite": min_margin_finite,
        "tail_margins": tail_margins,
    }


def certify_theorem_D_elementary(e_iv):
    """Certify elementary inequality e^3 > 16 => 1 - 2*ln(2) > -1/2,
    which yields G_1(t) >= -1/2 for all t >= 0 and h(s) >= 2s + 2/3 >= 8/3 for all s >= 1.
    """
    e_lo, _ = e_iv
    assert e_lo * e_lo * e_lo > 16
    return True


def certify_theorem_E_identities():
    """Certify exact algebraic identities for Theorem 5 (Theorem E):
      1. R_lin(s) = (2/3)*(1 - s)^2*(2 + s) = int_s^1 4*theta^3*(1/theta)*(1 - s/theta) dtheta.
      2. K-atom symmetric boxcar mixture weights sum to 1, have a_K = 4*K^2/(3*K^2 + 1),
         and satisfy R^(K)(s) >= (3*K^2/(3*K^2 + 1)) * R_lin(s) at knots and midpoints.
    """
    for num in range(0, 21):
        s = Fraction(num, 20)
        lhs = Fraction(2, 3) * ((1 - s) ** 2) * (2 + s)
        rhs = Fraction(4, 3) * (1 - s ** 3) - 2 * s * (1 - s ** 2)
        assert lhs == rhs
    assert Fraction(4, 3) * Fraction(2, 3) == Fraction(8, 9)

    for K in (1, 2, 4, 8, 16):
        denom = 3 * K * K + 1
        p = {}
        for j in range(1, K):
            p[j] = Fraction(12 * (j ** 3), K * K * denom)
        p[K] = Fraction(6 * K - 2, denom)
        assert sum(p.values()) == Fraction(1)
        a_K = sum(p[j] * Fraction(K, j) for j in range(1, K + 1))
        assert a_K == Fraction(4 * K * K, denom)
        scale = Fraction(3 * K * K, denom)
        # Verify R^(K)(s) == scale * R_lin(s) at all knots j/K and >= at all midpoints (j+1/2)/K:
        for idx in range(0, 2 * K + 1):
            s = Fraction(idx, 2 * K)
            r_lin = Fraction(2, 3) * ((1 - s) ** 2) * (2 + s)
            r_K = Fraction(0)
            for j in range(1, K + 1):
                theta = Fraction(j, K)
                if s < theta:
                    r_K += p[j] * (Fraction(1) - s / theta) / theta
            if idx % 2 == 0:
                assert r_K == scale * r_lin
            else:
                assert r_K > scale * r_lin
    return True


def fmt(frac, digits=8):
    """Decimal string formatting using integer arithmetic ONLY (zero floats)."""
    neg = frac < 0
    f = -frac if neg else frac
    scale = 10 ** digits
    scaled = (f.numerator * scale) // f.denominator
    ip = scaled // scale
    fp = scaled % scale
    return ("-" if neg else "") + f"{ip}.{fp:0{digits}d}"


def main():
    e_iv, s2_iv = certify_constants()
    res_A = certify_theorem_A(e_iv, s2_iv)
    res_B = certify_theorem_B(e_iv, s2_iv)
    res_D = certify_theorem_D_elementary(e_iv)
    res_E = certify_theorem_E_identities()

    print("=== PAPER 78 ZERO-FLOAT EXACT RATIONAL CERTIFICATION: ALL PASS ===")
    print(f"e bracket:       [{fmt(e_iv[0], 10)}, {fmt(e_iv[1], 10)}]")
    print(f"sqrt(2) bracket: [{fmt(s2_iv[0], 10)}, {fmt(s2_iv[1], 10)}]")
    print(f"2*sqrt(2)/3:     [{fmt(Fraction(2, 3) * s2_iv[0], 10)}, {fmt(Fraction(2, 3) * s2_iv[1], 10)}]")
    print(f"4*sqrt(2)/3:     [{fmt(Fraction(4, 3) * s2_iv[0], 10)}, {fmt(Fraction(4, 3) * s2_iv[1], 10)}]")
    print(f"[THEOREM 1 / A] B12_hi = {fmt(res_A['B12_hi'])} < 0.282, n=0 ratio = {fmt(res_A['ratio_n0'])} < 1")
    print(f"[THEOREM 2 / B] B4_hi = {fmt(res_B['B4_hi'])} < 0.0045, min margin [2,4] = +{fmt(res_B['min_margin_finite'])}")
    for n, m in res_B["tail_margins"]:
        print(f"  tail n={n} (M in [{n + 4}, {n + 5})): margin >= +{fmt(m)} > 0")
    print(f"[THEOREM 4 / D] e^3 > 16 => G_1(t) >= -1/2 => h(s) >= 8/3: {res_D}")
    print(f"[THEOREM 5 / E] Exact mixture + K-atom interpolants (K=1,2,4,8,16): {res_E}")


if __name__ == "__main__":
    main()
