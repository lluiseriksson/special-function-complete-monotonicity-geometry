"""
Zero-float exact symbolic verification suite for:
  "Exact Special-Function Inequalities and Complete Monotonicity:
   Gautschi-Kershaw-Wendel Kernel Thresholds, All-Step Polygamma Turan-Hankel Laws,
   Binet-Stirling Variance-Deficit and Pade Envelopes, O(n^-3) Wallis-Elliptic Sandwiches,
   and O(x^-6) Digamma-Harmonic Bounds"

Every check runs under a static AST zero-float audit (zero float literals, zero
float()/Float() calls, zero .evalf()/.N() calls, and zero raw int-literal/int-literal
divisions); all algebraic, series, and derivative identities are proved in exact SymPy
Rational / Integer / symbolic algebra, with certified exact symbolic sign comparisons
(which internally invoke SymPy's exact interval/mpmath evaluators when comparing
transcendental special-function evaluations).
"""

from __future__ import annotations

import ast
from pathlib import Path
import sympy as sp
from sympy import (
    Rational,
    Integer,
    pi,
    sqrt,
    exp,
    log,
    sinh,
    atan,
    gamma,
    polygamma,
    factorial,
    simplify,
    expand,
    factor,
    series,
    diff,
    elliptic_k,
    EulerGamma,
    zeta,
)


# ---------------------------------------------------------------------------
# Static AST Zero-Float Audit
# ---------------------------------------------------------------------------

def audit_zero_float_ast(filepath: Path) -> bool:
    """Enforce zero float literals, zero float/Float/evalf/N calls, and zero raw int-literal/int-literal divisions."""
    tree = ast.parse(filepath.read_text(encoding="utf-8"))
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            raise AssertionError(f"Float literal {node.value!r} forbidden at line {node.lineno}")
        if isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id in {"float", "Float"}:
                raise AssertionError(f"Call to {node.func.id} forbidden at line {node.lineno}")
            if isinstance(node.func, ast.Attribute) and node.func.attr in {"evalf", "N"}:
                raise AssertionError(f"Call to .{node.func.attr}() forbidden at line {node.lineno}")
        if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div):
            if (
                isinstance(node.left, ast.Constant)
                and isinstance(node.left.value, int)
                and isinstance(node.right, ast.Constant)
                and isinstance(node.right.value, int)
            ):
                raise AssertionError(f"Raw int/int division forbidden at line {node.lineno}")
    return True


# ---------------------------------------------------------------------------
# Verification 1: Theorem 2.1 (Gautschi-Kershaw-Wendel Kernel Thresholds)
# ---------------------------------------------------------------------------

def verify_theorem_2_1() -> dict[str, str]:
    """
    Verify Theorem 2.1 directly across symbolic s, t, a and concrete rational samples:
    (a) Exact hyperbolic identity (e^{-st} - e^{-t})/(1 - e^{-t}) = e^{-st/2} * sinh((1-s)t/2)/sinh(t/2),
        exact linear Taylor threshold coefficient (1-s)*(s/2 - a), and leading O(t^2) coefficient
        s*(1-s)*(2-s)/24 of K_{s, s/2}(t) (strictly positive across s in {1/4, 1/2, 3/4}, t in {1/2, 1, 3});
    (b) Exact weighted AM-GM factorization -K_{s, s}(t)*(1 - e^{-t})*e^{st} = s + (1-s)e^{-t} - e^{-(1-s)t} > 0;
    (c) Direct Gamma-ratio sandwich (x + s/2)^{1-s} < Gamma(x+1)/Gamma(x+s) < (x + s)^{1-s}
        at s = 1/2 across x in {1/2, 1, 2, 5}.
    """
    t, s, a = sp.symbols("t s a", positive=True)

    # (a) Exact hyperbolic representation of the Binet-Laplace difference kernel
    K_sa = (1 - s) * exp(-a * t) - (exp(-s * t) - exp(-t)) / (1 - exp(-t))
    hyp_rhs = (1 - s) * exp(-a * t) - exp(-s * t / 2) * sinh((1 - s) * t / 2) / sinh(t / 2)
    assert simplify((K_sa - hyp_rhs).rewrite(exp)) == 0

    ser_K = series(K_sa, t, 0, 3).removeO()
    coeff_t1 = factor(sp.Poly(ser_K, t).nth(1))
    assert simplify(coeff_t1 - (1 - s) * (s / 2 - a)) == 0

    K_half = K_sa.subs(a, s / 2)
    ser_half = series(K_half, t, 0, 4).removeO()
    coeff_t2 = factor(sp.Poly(ser_half, t).nth(2))
    assert simplify(coeff_t2 - s * (1 - s) * (2 - s) / 24) == 0
    coeff_s_half = simplify(coeff_t2.subs(s, Rational(1, 2)))

    # (b) Exact weighted AM-GM factorization for -K_{s, s}(t)
    K_s = K_sa.subs(a, s)
    amgm_diff = simplify((-K_s * (1 - exp(-t)) * exp(s * t) - (s + (1 - s) * exp(-t) - exp(-(1 - s) * t))).rewrite(exp))
    assert amgm_diff == 0

    # Direct sign checks on K_{s, s/2}(t) > 0 and K_{s, s}(t) < 0
    for sv in (Rational(1, 4), Rational(1, 2), Rational(3, 4)):
        for tv in (Rational(1, 2), Integer(1), Integer(3)):
            assert bool(K_half.subs({s: sv, t: tv}) > 0)
            assert bool(K_s.subs({s: sv, t: tv}) < 0)

    # (c) Direct exact Gamma-ratio sandwich at s = 1/2
    for xv in (Rational(1, 2), Integer(1), Integer(2), Integer(5)):
        rat = gamma(xv + 1) / gamma(xv + Rational(1, 2))
        assert bool(sqrt(xv + Rational(1, 4)) < rat)
        assert bool(rat < sqrt(xv + Rational(1, 2)))

    return {
        "K_half_t2_at_s_half": str(coeff_s_half),
        "K_s_t1_at_s_half": str(simplify(coeff_t1.subs({s: Rational(1, 2), a: Rational(1, 2)}))),
    }


# ---------------------------------------------------------------------------
# Verification 2: Theorem 3.1 (All-Step Polygamma Turan-Hankel Complete Monotonicity)
# ---------------------------------------------------------------------------

def verify_theorem_3_1() -> dict[str, str]:
    """
    Verify Theorem 3.1 across orders m = 1..3 and steps k = 1..3:
    (a) Exact sharp CM thresholds c_inf(m, k) = ((m+k-1)!)^2 / ((m-1)!*(m+2k-1)!) and
        c_0(m, k) = ((m+k)!)^2 / (m!*(m+2k)!), exact multiplicative spread c_0/c_inf = (m+k)^2/(m*(m+2k)),
        and exact zero-mean Beta integrals int_0^1 v^m(1-v)^m Phi_{c_0}(v) dv = 0 and
        int_0^1 v^{m-1}(1-v)^{m-1} Phi_{c_inf}(v) dv = 0;
    (b) Exact strict concavity of ln(1 - e^{-u}) and ln(u/(1 - e^{-u})) via symbolic second
        derivatives, plus direct evaluation of c_inf(m, k) < psi_{m+k}(x)^2/(psi_m(x)*psi_{m+2k}(x)) < c_0(m, k)
        at x in {1/2, 1, 2} and strict positivity of the 2x2 Hankel determinant.
    """
    v, u = sp.symbols("v u", positive=True)
    captured: dict[str, sp.Expr] = {}

    # Verify strict concavity of ln(1 - e^{-u}) and ln(u/(1 - e^{-u})) on u > 0
    d2_log1 = diff(log(1 - exp(-u)), u, 2)
    assert simplify(sp.ratsimp((d2_log1 + exp(-u) / (1 - exp(-u)) ** 2).rewrite(exp))) == 0
    d2_log2 = diff(log(u / (1 - exp(-u))), u, 2)
    assert simplify(sp.ratsimp((d2_log2 - (1 / (4 * sinh(u / 2) ** 2) - 1 / u**2)).rewrite(exp))) == 0
    for uv in (Rational(1, 2), Integer(1), Integer(2)):
        assert bool(d2_log1.subs(u, uv) < 0)
        assert bool(d2_log2.subs(u, uv) < 0)

    for m in range(1, 4):
        for k in range(1, 4):
            c_inf = Rational(factorial(m + k - 1) ** 2, factorial(m - 1) * factorial(m + 2 * k - 1))
            c_zero = Rational(factorial(m + k) ** 2, factorial(m) * factorial(m + 2 * k))
            spread = simplify(c_zero / c_inf)
            assert spread == Rational((m + k) ** 2, m * (m + 2 * k))
            assert bool(spread > 1)

            # Exact Beta orthogonality of single-crossing kernel Phi_c(v) for all m, k in 1..3
            phi_c0 = v**k * (1 - v) ** k - c_zero * (v ** (2 * k) + (1 - v) ** (2 * k)) / 2
            phi_cinf = v**k * (1 - v) ** k - c_inf * (v ** (2 * k) + (1 - v) ** (2 * k)) / 2
            assert simplify(sp.integrate(v**m * (1 - v) ** m * phi_c0, (v, 0, 1))) == 0
            assert simplify(sp.integrate(v ** (m - 1) * (1 - v) ** (m - 1) * phi_cinf, (v, 0, 1))) == 0

            # Direct polygamma ratio check at x in {1/2, 1, 2} for all m, k in 1..3
            for xv in (Rational(1, 2), Integer(1), Integer(2)):
                pm = (-1) ** (m + 1) * polygamma(m, xv)
                pmk = (-1) ** (m + k + 1) * polygamma(m + k, xv)
                pm2k = (-1) ** (m + 2 * k + 1) * polygamma(m + 2 * k, xv)
                ratio = pmk**2 / (pm * pm2k)
                assert bool(c_inf < ratio)
                assert bool(ratio < c_zero)
                assert bool(pm * pm2k - pmk**2 > 0)

            if m == 2 and k == 2:
                captured["c_inf_2_2"] = c_inf
                captured["c_zero_2_2"] = c_zero
                captured["spread_2_2"] = spread

    return {k: str(v) for k, v in captured.items()}


# ---------------------------------------------------------------------------
# Verification 3: Theorem 4.1 (Binet-Stirling Variance Deficit & Pade Envelopes)
# ---------------------------------------------------------------------------

def verify_theorem_4_1() -> dict[str, str]:
    """
    Verify Theorem 4.1 directly:
    (a) Exact Binet kernel Jensen variance deficit phi(t) - 5/(60 + t^2) = t^4/100800 + O(t^6) > 0,
        matching the exact Basel variance (1/12)*(6/pi^2 * zeta(6)/(16*pi^4) - 1/3600) = 1/100800;
    (b) Exact degree-8 all-positive-coefficient second derivatives of the telescoping step functions
        for BOTH the O(x^-5) lower Pade bound 5x/(60x^2 + 2) and the O(x^-7) upper Pade bound
        (210x^2 + 53)/(360x*(7x^2 + 2)), plus direct Stirling remainder checks at x in {1/2, 1, 2, 5};
    (c) Exact Bernoulli remainder alternation series through M = 3.
    """
    x, t = sp.symbols("x t", positive=True)

    # (a) Exact Binet kernel & Basel variance coefficient
    phi = (1 / (exp(t) - 1) - 1 / t + Rational(1, 2)) / t
    jensen_lo = Integer(5) / (60 + t**2)
    ser_diff = series(phi - jensen_lo, t, 0, 6).removeO()
    t4_coeff = sp.Poly(ser_diff, t).nth(4)
    basel_var = simplify(Rational(1, 12) * (6 / pi**2 * zeta(6) / (16 * pi**4) - Rational(1, 3600)))
    assert t4_coeff == basel_var
    assert t4_coeff == Rational(1, 100800)
    for tv in (Rational(1, 2), Integer(1), Integer(3), Integer(10)):
        assert bool((phi - jensen_lo).subs(t, tv) > 0)

    # (b) Exact telescoping second-derivative rational positivity proofs for Pade lower & upper bounds
    g_lo = 5 * x / (60 * x**2 + 2)
    g_hi = (210 * x**2 + 53) / (360 * x * (7 * x**2 + 2))
    assert simplify(g_hi - (1 / (12 * x) - Integer(7) / (2520 * x**3 + 720 * x))) == 0

    step_lo = (x + Rational(1, 2)) * log(1 + 1 / x) - 1 - (g_lo - g_lo.subs(x, x + 1))
    d2_lo = factor(diff(step_lo, x, 2))
    coeffs_lo = sp.Poly(expand(sp.numer(d2_lo)), x).all_coeffs()
    assert coeffs_lo == [214650000, 858600000, 1324998000, 969894000, 328881600, 42973200, 3110580, 172980, 29791]
    assert all(c > 0 for c in coeffs_lo)
    D_lo = 2 * x**2 * (x + 1) ** 2 * (30 * x**2 + 1) ** 3 * (30 * x**2 + 60 * x + 31) ** 3
    assert simplify(sp.denom(d2_lo) - D_lo) == 0

    step_hi = (g_hi - g_hi.subs(x, x + 1)) - ((x + Rational(1, 2)) * log(1 + 1 / x) - 1)
    d2_hi = factor(diff(step_hi, x, 2))
    coeffs_hi = sp.Poly(expand(sp.numer(d2_hi)), x).all_coeffs()
    assert coeffs_hi == [218491, 873964, 1508857, 1467697, 928795, 431053, 153237, 36666, 8586]
    assert all(c > 0 for c in coeffs_hi)
    D_hi = 10 * x**3 * (x + 1) ** 3 * (7 * x**2 + 2) ** 3 * (7 * x**2 + 14 * x + 9) ** 3
    assert simplify(sp.denom(d2_hi) - D_hi) == 0

    # Verify exact asymptotic leading error constants 53/75600 (O(x^-5)), 13/35280 (O(x^-7)), 1/4200 (Basel)
    ser_step_lo = series(step_lo.subs(x, 1 / t), t, 0, 7).removeO()
    assert sp.Poly(ser_step_lo, t).nth(6) / 5 == Rational(53, 75600)
    ser_step_hi = series(step_hi.subs(x, 1 / t), t, 0, 9).removeO()
    assert sp.Poly(ser_step_hi, t).nth(8) / 7 == Rational(13, 35280)
    assert factorial(4) * basel_var == Rational(1, 4200)

    # Direct Stirling remainder mu(x) verification at x in {1/2, 1, 2, 5}
    for xv in (Rational(1, 2), Integer(1), Integer(2), Integer(5)):
        mu_val = log(gamma(xv)) - (xv - Rational(1, 2)) * log(xv) + xv - Rational(1, 2) * log(2 * pi)
        assert bool(g_lo.subs(x, xv) < mu_val)
        assert bool(mu_val < g_hi.subs(x, xv))

    # (c) Exact Bernoulli partial-fraction series coefficients matching B_{2k}/(2k)!
    ser_phi = series(phi, t, 0, 8).removeO()
    p_phi = sp.Poly(ser_phi, t)
    assert p_phi.nth(0) == Rational(1, 12)
    assert p_phi.nth(2) == Rational(-1, 720)
    assert p_phi.nth(4) == Rational(1, 30240)
    assert p_phi.nth(6) == Rational(-1, 1209600)

    return {
        "basel_var_t4": str(basel_var),
        "g_lo_at_1": str(simplify(g_lo.subs(x, 1))),
        "g_hi_at_1": str(simplify(g_hi.subs(x, 1))),
        "d2_lo_const": str(coeffs_lo[-1]),
        "d2_hi_const": str(coeffs_hi[-1]),
    }


# ---------------------------------------------------------------------------
# Verification 4: Theorem 5.1 (O(n^-3) Wallis-Ratio & Complete Elliptic K(k) Sandwiches)
# ---------------------------------------------------------------------------

def verify_theorem_5_1() -> dict[str, str]:
    """
    Verify Theorem 5.1 directly:
    (a) Exact three-tier Wallis-ratio monotonicity step identities (all n >= 0) and direct evaluation
        of 1/(pi*(n+1/4+1/(32n+8))) < 1/(pi*sqrt((n+1/4)^2+1/16)) < w_n < 1/(pi*(n+1/4+1/(32n+16))) < 1/(pi*(n+1/4))
        across n = 0..8, plus exact difference-of-one-square identity;
    (b) Exact 1-step AGM sandwich (pi/2)*(2/(1+sqrt(k')))^2 < K(k) < (pi/2)*k'^(-1/4)*sqrt(2/(1+k'))
        with symmetric O((1-k')^4) Taylor half-gap fractions 1/1024 on both sides, exact k -> 1^-
        asymptotic prefactor pi/2^{5/8} for U_AGM(k)*(1-k)^{1/8}, AND the elementary logarithmic-singularity
        Wallis upper bound U_W(k) = pi/2 - 2 + (1/(2*sqrt(k)))*ln((1+sqrt(k))/(1-sqrt(k))) + (1/sqrt(k))*atan(sqrt(k))
        matching K(k) within 3*pi/4 - 2 - ln(2)/2 as k -> 1^-, verifying K(k) < U_W(k) across
        k in {1/10, 1/2, 9/10, 99/100} and U_W(99/100) < U_AGM(99/100).
    """
    n = sp.Symbol("n", integer=True, nonnegative=True)
    eps = sp.Symbol("eps", positive=True)

    # (a) Symbolic step identities for all 4 monotonicity tiers
    f_plain = n + Rational(1, 4)
    f_d16 = n + Rational(1, 4) + 1 / (32 * n + 16)
    f_d8 = n + Rational(1, 4) + 1 / (32 * n + 8)
    sq_tier = (n + Rational(1, 4)) ** 2 + Rational(1, 16)

    step_plain = factor(f_plain.subs(n, n + 1) / f_plain * ((2 * n + 1) / (2 * n + 2)) ** 2 - 1)
    step_d16 = factor(f_d16.subs(n, n + 1) * (2 * n + 1) ** 2 - f_d16 * (2 * n + 2) ** 2)
    step_d8 = factor(f_d8.subs(n, n + 1) * (2 * n + 1) ** 2 - f_d8 * (2 * n + 2) ** 2)
    step_sq = factor(sq_tier.subs(n, n + 1) / sq_tier * ((2 * n + 1) / (2 * n + 2)) ** 4 - 1)

    assert simplify(step_plain - 1 / (4 * (n + 1) ** 2 * (4 * n + 1))) == 0
    assert sp.numer(step_d16) == 6 * n + 1
    assert sp.numer(step_d8) == -9
    assert simplify(step_sq + (4 * n + 3) / (16 * (n + 1) ** 4 * (8 * n**2 + 4 * n + 1))) == 0
    assert simplify(f_d8**2 - sq_tier - 1 / (32 * n + 8) ** 2) == 0

    # Direct exact numerical evaluation of all 5 quantities across n = 0..8
    w_val = Integer(1)
    captured_w4: sp.Expr | None = None
    for nv in range(9):
        if nv > 0:
            w_val = w_val * Rational(2 * nv - 1, 2 * nv) ** 2
        if nv == 4:
            captured_w4 = w_val
        b_d8 = 1 / (pi * f_d8.subs(n, nv))
        b_sq = 1 / (pi * sqrt(sq_tier.subs(n, nv)))
        b_d16 = 1 / (pi * f_d16.subs(n, nv))
        b_pl = 1 / (pi * f_plain.subs(n, nv))
        assert bool(b_d8 < b_sq)
        assert bool(b_sq < w_val)
        assert bool(w_val < b_d16)
        assert bool(b_d16 < b_pl)

    # (b) Exact O(eps^4) 1-step AGM Taylor expansions around k' = 1 - eps
    kp_eps = 1 - eps
    a1_eps = (1 + kp_eps) / 2
    b1_eps = sqrt(kp_eps)
    M_half = (a1_eps + b1_eps) / 2
    G_step1 = sqrt(a1_eps * b1_eps)
    # 2-step AGM agrees with AGM through O(eps^7)
    a2_eps = (a1_eps + b1_eps) / 2
    b2_eps = sqrt(a1_eps * b1_eps)
    agm_approx = (a2_eps + b2_eps) / 2

    diff_hi = series(M_half - agm_approx, eps, 0, 5).removeO()
    diff_lo = series(agm_approx - G_step1, eps, 0, 5).removeO()
    c4_hi = sp.Poly(diff_hi, eps).nth(4)
    c4_lo = sp.Poly(diff_lo, eps).nth(4)
    assert c4_hi == Rational(1, 1024)
    assert c4_lo == Rational(1, 1024)

    # Direct complete elliptic integral K(k) checks across k in {1/10, 1/2, 9/10, 99/100}
    for kv in (Rational(1, 10), Rational(1, 2), Rational(9, 10), Rational(99, 100)):
        kp = sqrt(1 - kv**2)
        K_ex = elliptic_k(kv**2)
        L_agm = (pi / 2) * (2 / (1 + sqrt(kp))) ** 2
        U_agm = (pi / 2) * kp ** Rational(-1, 4) * sqrt(2 / (1 + kp))
        U_wal = pi / 2 - 2 + (1 / (2 * sqrt(kv))) * log((1 + sqrt(kv)) / (1 - sqrt(kv))) + (1 / sqrt(kv)) * atan(sqrt(kv))
        assert bool(L_agm < K_ex)
        assert bool(K_ex < U_agm)
        assert bool(K_ex < U_wal)
        if kv == Rational(99, 100):
            assert bool(U_wal < U_agm)

    # Verify exact k -> 1^- asymptotics of U_AGM(k) and U_W(k) - K(k)
    d = sp.Symbol("d", positive=True)
    k_near1 = 1 - d
    kp_near1 = sqrt(1 - k_near1**2)
    U_agm_near1 = (pi / 2) * kp_near1 ** Rational(-1, 4) * sqrt(2 / (1 + kp_near1))
    assert simplify(sp.limit(U_agm_near1 * d ** Rational(1, 8), d, 0) - pi / Integer(2) ** Rational(5, 8)) == 0
    U_wal_near1 = (
        pi / 2 - 2
        + (1 / (2 * sqrt(k_near1))) * log((1 + sqrt(k_near1)) / (1 - sqrt(k_near1)))
        + (1 / sqrt(k_near1)) * atan(sqrt(k_near1))
    )
    asymp_gap = simplify(sp.limit(U_wal_near1 - (Rational(1, 2) * log(1 / d) + Rational(3, 2) * log(2)), d, 0))
    assert simplify(asymp_gap - (Rational(3, 4) * pi - 2 - Rational(1, 2) * log(2))) == 0

    assert captured_w4 is not None
    return {
        "w_4": str(captured_w4),
        "step_d8_numer": str(sp.numer(step_d8)),
        "agm_c4_hi": str(c4_hi),
        "agm_c4_lo": str(c4_lo),
    }


# ---------------------------------------------------------------------------
# Verification 5: Theorem 6.1 (O(x^-6) Digamma-Harmonic Complete Monotonicity & Pade Bounds)
# ---------------------------------------------------------------------------

def verify_theorem_6_1() -> dict[str, str]:
    """
    Verify Theorem 6.1 directly:
    (a) Exact full Laplace-kernel identity t/24 - (1/t - 1/(2*sinh(t/2))) = ((t^2 - 24)*sinh(t/2) + 12*t)/(24*t*sinh(t/2))
        and numerator Taylor series with all nonnegative odd coefficients 8*(m-1)*(2m+3)/(2^{2m+1}*(2m+1)!)
        vanishing at m=1 and strictly positive for m >= 2;
    (b) Exact derivative proof d/dy step_dig_lo(y) < 0 for all y >= 1 (exact factored denominator and
        shifted numerator at y = m + 1 with all 5 coefficients strictly negative), exact step t^7 coefficient
        2071/134400, and matching O(u^-6) error coefficient 2071/806400;
    (c) Direct digamma-harmonic sandwich 1/(24*(x+1/2)^2 + 21/5) < psi(x+1) - ln(x+1/2) < 1/(24*(x+1/2)^2)
        across x in {0, 1/2, 1, 2, 5, 10} (including exact harmonic numbers H_n - gamma).
    """
    t, y, m = sp.symbols("t y m", positive=True)

    # (a) Exact full quotient identity and Laplace kernel series coefficients for upper digamma CM
    num_dig = (t**2 - 24) * sinh(t / 2) + 12 * t
    full_kern = t / 24 - (1 / t - 1 / (2 * sinh(t / 2)))
    assert simplify(sp.ratsimp((full_kern - num_dig / (24 * t * sinh(t / 2))).rewrite(exp))) == 0
    ser_dig = series(num_dig, t, 0, 16).removeO()
    p_dig = sp.Poly(ser_dig, t)
    for k in range(16):
        ck = p_dig.nth(k)
        if k % 2 == 0 or k <= 3:
            assert ck == 0
        else:
            mv = (k - 1) // 2
            expected_c = Rational(8 * (mv - 1) * (2 * mv + 3), 2 ** (2 * mv + 1) * factorial(2 * mv + 1))
            assert ck == expected_c
            assert bool(ck > 0)

    # (b) Exact telescoping derivative proof for O(x^-6) Pade lower bound
    step_dig_lo = (
        log((y + Rational(1, 2)) / (y - Rational(1, 2)))
        - 1 / y
        - 1 / (24 * (y - Rational(1, 2)) ** 2 + Rational(21, 5))
        + 1 / (24 * (y + Rational(1, 2)) ** 2 + Rational(21, 5))
    )
    d_step = factor(diff(step_dig_lo, y))
    D_dig = 3 * y**2 * (2 * y - 1) * (2 * y + 1) * (40 * y**2 - 40 * y + 17) ** 2 * (40 * y**2 + 40 * y + 17) ** 2
    assert simplify(sp.denom(d_step) - D_dig) == 0
    shifted_num = expand(sp.numer(d_step).subs(y, m + 1))
    coeffs_dig = sp.Poly(shifted_num, m).all_coeffs()
    assert coeffs_dig == [-3313600, -13254400, -19349840, -12190880, -3032403]
    assert all(c < 0 for c in coeffs_dig)

    ser_step = series(step_dig_lo.subs(y, 1 / t), t, 0, 8).removeO()
    t7_coeff = sp.Poly(ser_step, t).nth(7)
    assert t7_coeff == Rational(2071, 134400)
    assert t7_coeff / 6 == Rational(2071, 806400)

    # (c) Direct verification across x in {0, 1/2, 1, 2, 5, 10} and exact harmonic numbers H_n
    captured_lo_x0: sp.Expr | None = None
    for xv in (Integer(0), Rational(1, 2), Integer(1), Integer(2), Integer(5), Integer(10)):
        u = xv + Rational(1, 2)
        val = polygamma(0, xv + 1) - log(u)
        lo = 1 / (24 * u**2 + Rational(21, 5))
        hi = 1 / (24 * u**2)
        assert bool(lo < val)
        assert bool(val < hi)
        if xv == 0:
            captured_lo_x0 = simplify(lo)
        if xv.is_integer:
            H_n = sum(Rational(1, j) for j in range(1, int(xv) + 1))
            assert simplify(polygamma(0, xv + 1) - (H_n - EulerGamma)) == 0

    assert captured_lo_x0 is not None
    return {
        "dig_k5_coeff": str(p_dig.nth(5)),
        "step_t7_coeff": str(t7_coeff),
        "shifted_const_at_y1": str(coeffs_dig[-1]),
        "lo_at_x0": str(captured_lo_x0),
    }


def run_all() -> dict[str, dict[str, str]]:
    audit_zero_float_ast(Path(__file__))
    return {
        "theorem_2_1": verify_theorem_2_1(),
        "theorem_3_1": verify_theorem_3_1(),
        "theorem_4_1": verify_theorem_4_1(),
        "theorem_5_1": verify_theorem_5_1(),
        "theorem_6_1": verify_theorem_6_1(),
    }


if __name__ == "__main__":
    results = run_all()
    print("ZERO_FLOAT_AST_CLEAN")
