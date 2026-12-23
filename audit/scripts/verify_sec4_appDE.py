#!/usr/bin/env python3
"""Standalone v1 audit (arXiv:2611.23376), Python 3 + sympy + mpmath.

Run from the repository root: python3 audit/scripts/verify_sec4_appDE.py
All data below come from the equations and captions. No network or input files.
Exact identities use SymPy. The second pass uses mpmath and bracketed roots.
A failed check raises even under python -O. No rounded result feeds a calculation.
"""

from itertools import product
from math import factorial
import sympy as sp
import mpmath
from mpmath import mp

mp.dps = 70
D, ln, pi, rt = sp.diff, sp.log, sp.pi, sp.sqrt(2)
num, log, sq, P = mp.mpf, mp.log, mp.sqrt, mp.pi
counts = dict(exact=0, numeric=0, order=0)
fmt = lambda t: mp.nstr(t, 16)


def eq(name, lhs, rhs=0):
    residual = sp.factor(sp.expand_log(lhs - rhs))
    if residual != 0 and sp.simplify(residual) != 0:
        raise AssertionError((name, residual))
    counts["exact"] += 1


def near(name, lhs, rhs=0, tol="1e-50"):
    if not abs(lhs - rhs) <= num(tol) * max(1, abs(lhs), abs(rhs)):
        raise AssertionError((name, lhs, rhs))
    counts["numeric"] += 1


def require(name, ok):
    if not ok:
        raise AssertionError(name)
    counts["order"] += 1


def rounded(name, value, printed):
    places = len(printed.split(".")[1])
    require(name, abs(value - num(printed)) < num("0.5") / 10**places)
    print(name, fmt(value), "rounds to", printed)


r, k, l, b, g, q, M, lam, energy = sp.symbols("r k l b g q M lam E", positive=True)
C = 2 * rt * k * q / g
L = ln(b * g * r / (rt * q))
f = r**2 / l**2 - M - C * r * L
At = rt * r / g * (L - 1)
phi, S, Q = -At, 4 * pi**2 * r / k, 2 * pi * q
mass = pi / k * (r**2 / l**2 - C * r * L)
T = r / (2 * pi * l**2) - C * (L + 1) / (4 * pi)
idx = range(3)
coords = (sp.Symbol("t"), r, sp.Symbol("angle"))
F = sp.Function("f")(r)
metric = sp.diag(-F, 1 / F, r**2)
inv = metric.inv()


def christ(i, j, h):
    return (
        sum(
            inv[i, a]
            * (D(metric[a, h], coords[j]) + D(metric[a, j], coords[h]) - D(metric[j, h], coords[a]))
            for a in idx
        )
        / 2
    )


G = [[[christ(i, j, h) for h in idx] for j in idx] for i in idx]


def curvature(i, j):
    return sum(
        D(G[a][i][j], coords[a])
        - D(G[a][i][a], coords[j])
        + sum(G[a][a][h] * G[h][i][j] - G[a][j][h] * G[h][i][a] for h in idx)
        for a in idx
    )


def fields():
    eq("4.1", metric.det(), -(r**2))
    ric = inv * sp.Matrix(3, 3, curvature)
    ein = ric - sp.eye(3) * ric.trace() / 2
    z, B = sp.symbols("z B", positive=True)  # z=-P, B=|beta gamma|
    H = 2 * b * sp.sqrt(z) / B * (1 - ln(2 * sp.sqrt(z) / B))
    hp = -D(H, z)
    eq("D.2 H_P", hp, b * ln(2 * sp.sqrt(z) / B) / (B * sp.sqrt(z)))
    eq("D.2 zero field", hp.subs(z, B**2 / 4))
    Pu = sp.Matrix([[0, -q / r, 0], [q / r, 0, 0], [0, 0, 0]])
    Pd = metric * Pu * metric
    invP = sp.trace(Pu.T * Pd) / 4
    eq("D.5", invP, -(q**2) / (2 * r**2))
    eq("D.5 rt", Pd[1, 0], -q / r)
    eq("D.3 flux", D(r * Pu[1, 0], r))
    # Independent variation of contravariant P^{rt}, before imposing the solution.
    U, V, p, a = sp.symbols("U V p a", positive=True)
    Huv = H.subs(z, U * V * p**2 / 2)
    lag = p * a - Huv
    eq("D.1,3", D(lag, p), a + U * V * p * hp.subs(z, U * V * p**2 / 2))
    eq("D.1,18 electric surface", D(lag, a), p)
    # General symmetric g and independent antisymmetric P. The volume variation
    # contributes separately. This checks the metric-dependent part of P.
    a0, a1, a2, a3, a4, a5 = sp.symbols("a0:6")
    i0, i1, i2 = sp.symbols("i0:3")
    mat = sp.Matrix([[a0, a1, a2], [a1, a3, a4], [a2, a4, a5]])
    biv = sp.Matrix([[0, i0, i1], [-i0, 0, i2], [-i1, -i2, 0]])
    scalar = sp.trace(biv.T * mat * biv * mat) / 4
    for i, j in product(idx, repeat=2):
        if i <= j:
            eq(
                "D.4 general metric",
                D(scalar, mat[i, j]) * (2 if i == j else 1),
                (biv * mat * biv.T)[i, j],
            )
    # Metric variation of the density for arbitrary electric diagonal metric.
    W = sp.Symbol("W", positive=True)
    vol = sp.sqrt(U * V * W)
    for h in (U, V, W):
        t = 2 * h / vol * D(vol * lag, h)
        t = t.subs(a, -U * V * p * hp.subs(z, U * V * p**2 / 2))
        eq(
            "D.4 density variation",
            t,
            -Huv if h != W else -Huv - U * V * p**2 * hp.subs(z, U * V * p**2 / 2),
        )
    ev = {z: -invP, B: b * g}
    h, dh = H.subs(ev), hp.subs(ev)
    eq("D.2 on shell", h, C * (1 + L) / (2 * k * r))
    eq("D.6", dh * Pd[1, 0], rt * L / g)
    eq("4.3", D(At, r), dh * Pd[1, 0])
    stress = -dh * inv * Pd * inv * Pd.T + (2 * invP * dh - h) * sp.eye(3)
    for i, j in product(idx, repeat=2):
        eq("D.4 mixed", stress[i, j], sp.diag(-h, -h, -C / (2 * k * r))[i, j])
        eq(
            "D.7 Einstein all components",
            ein[i, j].subs(F, f).doit() - sp.eye(3)[i, j] / l**2,
            k * stress[i, j],
        )
    eq("4.2 radial integral", D(f - r**2 / l**2, r), -2 * k * r * h)
    print("PASS 4.1-4.4, D.1-D.7 action, field and curvature reductions")


def phase():
    # Compute J^r and Q^{tr} from tensors, not the paper's pullbacks.
    df = sp.Function("df")(r)
    da, dm, dq, dr = sp.symbols("dA dM dq dr")
    h = metric.diff(F) * df

    def nab(a, b, c):
        return D(h[a, b], coords[c]) - sum(G[d][c][a] * h[d, b] + G[d][c][b] * h[a, d] for d in idx)

    def curvP(i, j, a, b):
        return (inv[i, a] * inv[j, b] - inv[i, b] * inv[j, a]) / (4 * k)

    J = r * sum(2 * curvP(1, a, b, c) * nab(a, b, c) for a, b, c in product(idx, repeat=3)) + q * da
    eq("D.18 i_xi Theta", -J, (r * D(df, r) + df) / (2 * k) - q * da)

    def nabxi(a, b):
        return D(metric[b, 0], coords[a]) - sum(G[d][a][b] * metric[d, 0] for d in idx)

    def noether(i, j):
        return -2 * sum(curvP(i, j, a, b) * nabxi(a, b) for a, b in product(idx, repeat=2))

    pull = r * (noether(0, 1) - noether(1, 0)) / 2 - q * At
    eq("D.19,20", pull, r * D(F, r) / (2 * k) - q * At)
    dH = 2 * pi * (r * D(df, r) / (2 * k) - q * da - At * dq + J)
    eq("D.21", dH, -pi * df / k - 2 * pi * At * dq)
    variation = D(f, M) * dm + D(f, q) * dq
    eq("D.22 metric", variation, -dm - 2 * k * At * dq)
    eq("D.22 conserved", dH.subs(df, variation).doit(), pi * dm / k)
    eq("D.23", dH.subs(df, -D(f, r) * dr).doit(), T * D(S, r) * dr + phi * D(Q, q) * dq)
    eq("4.5 area", 2 * pi * r / (4 * k / (8 * pi)), S)
    eq("4.6", T, D(f, r) / (4 * pi))
    eq("4.7", phi, rt * r * (1 - L) / g)
    eq("4.8", D(mass, r) * dr + D(mass, q) * dq, T * D(S, r) * dr + phi * 2 * pi * dq)
    eq("4.9", T * S + phi * Q, 2 * mass)
    eq("4.10", mass, sp.solve(f, M)[0] * pi / k)
    eq("4.11", f, k / pi * (mass - pi * M / k))
    eq("4.12", pi / k * (M - k * energy / pi), pi * M / k - energy)
    eq("4.13", f.subs(M, M - k * energy / pi), f + k * energy / pi)
    loss = sp.Symbol("loss")
    eq("4.14", Q.subs(q, q - loss / (2 * pi)), Q - loss)
    eq("4.15", S.subs(r, lam) - S, 4 * pi**2 * (lam - r) / k)
    eq("4.29,30", mass.subs({r: lam * r, q: lam * q}), lam**2 * mass)
    eq("4.31", (S.subs(r, dr) - S).subs({r: lam * r, dr: lam * dr}), lam * (S.subs(r, dr) - S))
    eq("D.24", r * D(mass, r) + q * D(mass, q), 2 * mass)
    print("PASS 4.5-4.15, 4.29-4.31, D.18-D.24 circle charge and first law")


def adapted():
    # F(x)=ell^2 f(r_+ x)/r_+^2. The omitted scale is restored in numerical tests.
    x, a, y, m, v, Z, rho = sp.symbols("x alpha y mu nu Z rho", positive=True)
    raw = x * x - m - v * x * ln(Z * x)
    base = x * x - m - x * (1 - m)
    one = base - v * x * ln(x)
    eq("D.8", raw - one, x * raw.subs(x, 1))
    two = base - x / a * base.subs(x, a) * ln(x) / ln(a)
    eq("D.9", one - two, x / a * one.subs(x, a) * ln(x) / ln(a))
    eq("D.9 inner", two.subs(x, a))
    eq("D.9 outer", two.subs(x, 1))
    A, B = 1 - a + a * ln(a), a - 1 - ln(a)
    mu = a * A / B
    eq("D.10-12", sp.solve(D(two, x).subs(x, a), m)[0], mu)
    N = (1 - a) * ln(y) - (1 - y) * ln(a)
    den = a * (1 - y) * ln(a) - y * (1 - a) * ln(y)
    mt = a * y * N / den
    eq("D.13-15", sp.solve(two.subs(x, y), m)[0], mt)
    eq("D.15 increasing", D(ln(a) / (1 - a), a), A / (a * (1 - a) ** 2))
    eq("D.15 decreasing", D(a * ln(a) / (1 - a), a), -B / (1 - a) ** 2)
    for end, expect in [(a, mu), (1, a * B / A)]:
        eq("D.16,17 numerator", N.subs(y, end))
        eq("D.16,17 denominator", den.subs(y, end))
        eq("D.16,17 first derivatives", (D(a * y * N, y) / D(den, y)).subs(y, end), expect)
    eq("D.17 outer degeneracy", D(two, x).subs({m: a * B / A, x: 1}))
    nu = (rho - 1) ** 2 / (rho * (1 - rho + rho * ln(rho)))
    sig = (rho - 1) * ((rho + 1) * ln(rho) - 2 * (rho - 1)) / (rho * (1 - rho + rho * ln(rho)))
    vv = (base.subs(x, a) / (a * ln(a))).subs(m, mu)
    eq("E.1", vv.subs(a, 1 / rho), nu)
    eq("E.2", D(two, x).subs(x, 1).subs(m, mu).subs(a, 1 / rho), sig)
    eq("E.4", one.subs(x, 1 + x), (1 + m - v) * x + x * x + v * (x - (1 + x) * ln(1 + x)))
    print("PASS D.8-D.17, E.1-E.2, E.4 elimination and both limits")


def stationary():
    for n, target in enumerate(
        [
            pi / k * (2 * r / l**2 - C * (L + 1)),
            pi / k * (2 / l**2 - C / r),
            2 * rt * pi * q / (g * r**2),
        ],
        1,
    ):
        eq("4.18", D(mass, r, n), target)
    t = sp.Symbol("t", positive=True)  # t = -w
    h = C * l**2 / 2
    K = 2 * pi * k * q**2 * l**2 / g**2
    ev = {r: h * t, b: sp.exp(t - 1) / (k * l**2 * t)}
    eq("4.19", -t * sp.exp(-t), (-1 / (sp.E * k * b * l**2)).subs(ev))
    eq("4.20-21", D(mass, r).subs(ev))
    eq("4.20-21 sign", D(mass, r, 2).subs(ev), 2 * pi / (k * l**2) * (t - 1) / t)
    eq("4.22-23", mass.subs(ev), K * t * (2 - t))
    eq("4.24", ev[b].subs(t, 2) * k * l**2, sp.E / 2)
    eq("4.26,28", f.subs(M, k / pi * K * t * (2 - t)).subs(ev))
    eq("4.27", -k / (pi * D(f, r)), -1 / D(mass, r))
    eq("4.32-33", K * t * (2 - t), k * l**2 * Q**2 / (2 * pi * g**2) * t * (2 - t))
    for n in range(4):
        eq(
            "4.35",
            D(f, r, n).subs({r: h, b: 1 / (k * l**2), M: k * K / pi}),
            0 if n < 3 else 2 / (l**2 * h),
        )
    print("PASS 4.18-4.28, 4.32-4.35 stationary identities (t=-w)")


def channels():
    I, J, Y, Z, H, eta, A, c, s, p, R = sp.symbols("I J Y Z H eta A c s p R", positive=True)
    E = energy

    def gap(j, loss):
        return j * (1 - loss / Y) ** 2 - I + E

    eq("4.36", gap(J, Z), J / Y**2 * (Y - Z) ** 2 - (I - E))
    dR = -(1 - phi * eta) / D(mass, r)
    eq("4.37", D(mass, r) * dR - D(mass, q) * eta / (2 * pi), -1)
    eq("4.38", gap(I, eta * E), (1 - 2 * eta * I / Y) * E + eta**2 * I * E**2 / Y**2)
    eq("tangency", gap(I, Y * E / (2 * I)), E**2 / (4 * I))
    eq("tangent factor", 1 - Q * phi / (2 * mass), r * D(mass, r) / (2 * mass))
    eq("footnote 1 at Rdot=0", -eta * D(phi, q) * (-eta / (2 * pi)), eta**2 * r / (rt * pi * g * q))
    Es = Y**2 / (eta**2 * I) * (2 * eta * I / Y - 1)
    eq("4.39", gap(I, eta * E).subs(E, Es))
    eq("4.39 slope", D(gap(I, eta * E), E).subs(E, Es), 2 * eta * I / Y - 1)
    exponential = (Y - H) * (1 - sp.exp(-A * E / c))
    eq("4.40", D(exponential, E), A / c * (Y - exponential - H))
    eq("4.40 IC", exponential.subs(E, 0))
    # Use mleft>0 for arbitrary real powers.
    x = sp.Symbol("mleft", positive=True)
    frac = Y * (1 - (x / I) ** p)
    eq("4.41", D(Y - frac, x), p * (Y - frac) / x)
    eq("4.41 IC", frac.subs(x, I))
    eq("4.41 gap", gap(I, frac).subs(E, I - x), I * (x / I) ** (2 * p) - x)
    eq("4.42", gap(J, Y * (1 - s)).subs(E, I - J * s * s))
    eq(
        "4.43 exponential",
        (Y - exponential.subs(E, c)).subs(H, Y * (s - sp.exp(-A)) / (1 - sp.exp(-A))),
        Y * s,
    )
    eq("4.43 fractional", ln(s) - p * ln(J * s * s / I), ln(s) - p * (ln(J / I) + 2 * ln(s)))
    pre = Y * (1 - sp.sqrt(1 - E / I))
    ret = Y * (1 - sp.sqrt(1 - E**2 / (I * R)))
    eq("4.44", gap(I, pre))
    eq("4.44 factor", D(pre, E) * sp.sqrt(1 - E / I), Y / (2 * I))
    eq("4.45", ret.subs(E, R), pre.subs(E, R))
    eq("4.45 IC", D(ret, E).subs(E, 0))
    eq("4.46", gap(I, ret), E * (1 - E / R))
    eq("4.47", S.subs(r, r * (1 - ret.subs(E, R) / Y)) - S, S * (sp.sqrt(1 - R / I) - 1))
    print("PASS 4.36-4.47, tangency and Footnote 1")


def series():
    for n in range(3, 13):
        eq("E.3", D(f, r, n), (-1) ** (n + 1) * factorial(n - 2) * C / r ** (n - 1))
    n = sp.Symbol("n", integer=True, positive=True)
    eq("E.3 induction", D(r ** (1 - n), r), -(n - 1) / r**n)
    u, x, s, v = sp.symbols("u x sigma nu", positive=True)
    b2 = 1 - v / 2
    exact = s * x + x**2 + v * (x - (1 + x) * ln(1 + x))
    brace = s + x + v * (1 - (1 + x) / x * ln(1 + x))
    eq("E.6", x * brace, exact)
    eq("E.6 extension", sp.limit(brace, x, 0), s)
    printed = [
        -1 / s,
        -b2 / s**3,
        (s * v / 6 - 2 * b2**2) / s**5,
        (-5 * b2**3 + 5 * s * v * b2 / 6 + s**2 * v / 12) / s**7,
    ]
    poly = exact.series(x, 0, 5).removeO().expand()
    # Solve u+F(x)=0 one coefficient at a time, then compare to LB.
    inv_series = 0
    for j, want in enumerate(printed, 1):
        coef = -sp.expand(u + poly.subs(x, inv_series)).coeff(u, j) / s
        eq("E.7 recursive " + str(j), coef, want)
        lb = (
            (-1) ** j
            / sp.Integer(j)
            * (brace ** (-j)).series(x, 0, j).removeO().expand().coeff(x, j - 1)
        )
        eq("E.6 LB " + str(j), lb, want)
        inv_series += want * u**j
        print("E.7 A" + str(j), sp.factor(coef))
    eq(
        "4.17",
        r * inv_series.subs(u, k * l**2 * energy / (pi * r**2)),
        sum(
            w * (k * l**2 / pi) ** j * r ** (1 - 2 * j) * energy**j
            for j, w in enumerate(printed, 1)
        ),
    )
    eq("4.16 leading term", S * (-1 / s) * k * l**2 / (pi * r**2), -4 * pi * l**2 / (r * s))
    print("PASS E.3, E.5-E.7 and 4.16-4.17")
    return sp.lambdify((s, v), printed, "mpmath")


def matter_samples():
    # No assumption that beta, gamma or q have separate positive signs.
    for sb, sg in product([-1, 1], repeat=2):
        B, G, Q0, K, L0, R = map(num, ["1.27", "0.83", "1.13", "0.71", "1.19", "2.4"])
        B, G, Q0 = sb * B, sg * G, sb * sg * Q0
        M0 = num("0.4")

        def black(x, y=Q0, m=M0):
            return x * x / L0**2 - m - 2 * sq(2) * K * y * x / G * log(B * G * x / (sq(2) * y))

        def at(x, y=Q0):
            return sq(2) * x / G * (log(B * G * x / (sq(2) * y)) - 1)

        def structure(t):
            z = sq(-4 * t) / abs(B * G)
            return B * z * (1 - log(z))

        t = -(Q0**2) / (2 * R**2)
        h, hp = structure(t), mp.diff(structure, t)
        near("D.2 HP zero", mp.diff(structure, -((B * G) ** 2) / 4))
        # Vary the matter density with F held fixed and P^{rt} independent.
        electric = mp.diff(at, R)

        def density(u, v, w, p):
            return sq(u * v * w) * (p * electric - structure(-u * v * p * p / 2))

        params = [num(2), num(".5"), R * R, Q0 / R]
        for j, target in enumerate([-h, -h, 2 * t * hp - h, 0]):

            def perturbed(d):
                args = params.copy()
                args[j] *= 1 + d
                return density(*args)

            near("D.1,3,4 action variation", 2 * mp.diff(perturbed, 0) / R, target)
        near("4.3-4.4, D.5-6", mp.diff(at, R), -hp * Q0 / R)
        fp = mp.diff(black, R)
        near("D.7 radial", fp / (2 * R) - 1 / L0**2, -K * h)
        near("angular", mp.diff(black, R, 2) / 2 - 1 / L0**2, K * (2 * t * hp - h))
        for n in range(3, 10):
            near(
                "E.3",
                mp.diff(black, R, n),
                (-1) ** (n + 1) * factorial(n - 2) * 2 * sq(2) * K * Q0 / G / R ** (n - 1),
            )
        T0, S0 = fp / (4 * P), 4 * P**2 * R / K
        m0 = lambda x, y: P * black(x, y, 0) / K
        near("4.5-11 Smarr", 2 * m0(R, Q0), T0 * S0 - at(R) * 2 * P * Q0)
        near("4.8 radial", mp.diff(lambda x: m0(x, Q0), R), T0 * S0 / R)
        near("4.8 charge", mp.diff(lambda y: m0(R, y), Q0), -2 * P * at(R))
        near("4.29 Euler", m0(3 * R, 3 * Q0), 9 * m0(R, Q0))
        near("4.11 affine", black(R), K * m0(R, Q0) / P - M0)
        dm, dq = num(".31"), num("-.13")
        for radius in (R, 10 * R, 1000 * R):
            df = lambda x: mp.diff(lambda t: black(x, Q0 + t * dq, M0 + t * dm), 0)
            near("metric variation", df(radius), -dm - 2 * K * at(radius) * dq)

            def circ(t):
                y = Q0 + t * dq
                return radius * mp.diff(lambda x: black(x, y, M0 + t * dm), radius) / (
                    2 * K
                ) - y * at(radius, y)

            theta = (radius * mp.diff(df, radius) + df(radius)) / (2 * K) - Q0 * mp.diff(
                lambda t: at(radius, Q0 + t * dq), 0
            )
            near("D.18-22", 2 * P * (mp.diff(circ, 0) - theta), P * dm / K)
            dr = -df(radius) / mp.diff(black, radius)
            near("D.23", P / K * mp.diff(black, radius) * dr - 2 * P * at(radius) * dq, P * dm / K)
    print("PASS signed electric samples, arbitrary couplings and three circle radii")


def bisect(fn, lo, hi, steps=210):
    lo, hi = num(lo), num(hi)
    a, b = fn(lo), fn(hi)
    require("bracket", (a < 0 < b or b < 0 < a))
    for _ in range(steps):
        mid = (lo + hi) / 2
        val = fn(mid)
        if not val:
            return mid
        if (val < 0) == (a < 0):
            lo = mid
        else:
            hi = mid
    return (lo + hi) / 2


def reduced_samples():
    for a in map(num, ["0.002", "0.2", "0.71", "0.999"]):
        A, B = 1 - a + a * log(a), a - 1 - log(a)
        mu = a * A / B

        def mt(y):
            N = (1 - a) * log(y) - (1 - y) * log(a)
            den = a * (1 - y) * log(a) - y * (1 - a) * log(y)
            require("D.15 positivity", N > 0 and den > 0)
            return a * y * N / den

        for y in (a + (1 - a) / 7, (a + 1) / 2, 1 - (1 - a) / 20):
            m = mt(y)
            v = (a * a - m - a * (1 - m)) / (a * log(a))
            # Reconstruct the original dimensionless logarithm from the roots.
            Z = mp.exp((1 - m) / v)
            original = lambda x: x * x - m - v * x * log(Z * x)
            base = lambda x: x * x - m - x * (1 - m)
            z = num("1.23")
            near("D.8 away from roots", original(z), base(z) - v * z * log(z))
            near("D.9 away from roots", original(z), base(z) - z * base(a) * log(z) / (a * log(a)))
            for x in (a, y, num(1)):
                near("D.8-15 root", original(x))
            require(
                "D.13-14 slopes",
                mp.diff(original, a) > 0 > mp.diff(original, y) and mp.diff(original, 1) > 0,
            )
        near("D.16", mt(a + num("1e-28")), mu, "1e-24")
        near("D.17", mt(1 - num("1e-28")), a * B / A, "1e-24")
        for m, x, sign in [(mu, a, -1), (a * B / A, num(1), 1)]:
            v = (a * a - m - a * (1 - m)) / (a * log(a))
            fn = lambda z: z * z - m - z * (1 - m) - v * z * log(z)
            near("D.10-12,16-17", mp.diff(fn, x))
            require("D.10,16-17", sign * mp.diff(fn, x, 2) > 0)
    # Convex-sector caveat, M is the metric parameter.
    fn = lambda x: x * x + num(".5") + 2 * sq(2) * x * log(x / sq(2))
    roots = [bisect(fn, "1e-12", ".3"), bisect(fn, ".3", 2)]
    print("Negative M example: f(0.3) =", fmt(fn(num(".3"))), "roots", *map(fmt, roots))
    for z in roots:
        near("convex counterexample", fn(z))
    for t in map(num, ["1.0001", "1.2", "1.35", "1.5", "3.4"]):
        w0, w1 = [mp.lambertw(-1 / (mp.e * t), j) for j in (0, -1)]
        require("4.19,24", -1 < w0 < 0 and w1 < -1 and ((w1 > -2) == (t < mp.e / 2)))
        require(
            "4.22-24", -w0 * (w0 + 2) > -w1 * (w1 + 2) and ((-w1 * (w1 + 2) > 0) == (t < mp.e / 2))
        )
    near("4.24 boundary", (-2) * mp.exp(-2), -1 / (mp.e * (mp.e / 2)))
    ft = lambda x: x * x - 2 - 2 * sq(2) * x * log(x / sq(2))
    for n in range(4):
        near("4.35", mp.diff(ft, sq(2), n), 0 if n < 3 else sq(2))
    print("PASS reduced roots, limits, sign windows, triple zero")


class Example:
    """All captions have kappa=ell=1. Q below is physical, g stays fixed."""

    def __init__(self, beta, gamma):
        self.beta, self.g, self.Y = num(beta), gamma, 2 * P * gamma
        # Locate stationary points without W or the closed masses.
        derivative = lambda x: mp.diff(lambda y: self.m(y, self.Y), x)
        self.d = bisect(derivative, ".01", sq(2))
        self.e = bisect(derivative, sq(2), 8)
        self.I, self.J = self.m(self.d, self.Y), self.m(self.e, self.Y)
        self.plus = self.root(self.I, self.Y, 2)
        self.small = self.root(self.J, self.Y, 0)
        for branch, r0, m0 in [(0, self.d, self.I), (-1, self.e, self.J)]:
            w = mp.lambertw(-1 / (mp.e * self.beta), branch)
            near("4.19", w * mp.exp(w), -1 / (mp.e * self.beta))
            near("4.20-21", r0, -sq(2) * w)
            near("4.22-23", m0, -2 * P * w * (w + 2))
            near("4.32-33", m0, -(self.Y**2) * w * (w + 2) / (2 * P * self.g**2))
            near("4.26,28 stationary", derivative(r0))
            require("4.26,28 curvature", mp.diff(derivative, r0) * (-1 if branch == 0 else 1) > 0)
            near("critical potential", self.potential(r0, self.Y), 2 * m0 / self.Y)
        print("beta", fmt(self.beta), "Q", fmt(self.Y), "Mi", fmt(self.I), "Me", fmt(self.J))
        print(
            "rmax, rmin, initial outer, final neutral inner",
            *map(fmt, (self.d, self.e, self.plus, self.small)),
        )

    def m(self, x, y):
        h = sq(2) * y / (2 * P * self.g)
        return P * (x * x - 2 * h * x * log(self.beta * x / h))

    def potential(self, x, y):
        return sq(2) * x / self.g * (1 - log(self.beta * self.g * x * 2 * P / (sq(2) * y)))

    def root(self, m, y, j):
        scale = y / self.Y
        edges = [num("1e-18"), self.d * scale, self.e * scale, num(16)]
        return bisect(lambda x: self.m(x, y) - m, edges[j], edges[j + 1])

    def history(self, name, c, remaining, split=0, mode="merge"):
        """Solve all existing simple branches. Verify endpoint multiplicities separately."""
        I, J, Y = self.I, self.J, self.Y
        factors = []
        for n in range(41):
            E = c * n / 40
            s = remaining(E)
            y, m = Y * s, I - E
            upper, lower = self.m(self.d * s, y) - m, self.m(self.e * s, y) - m
            near("4.36 i", upper, I * s * s - m)
            near("4.36 e", lower, J * s * s - m)
            require("4.4 running", y / self.g > 0)
            if n == 40 and mode == "merge":
                near("outer merger", lower)
                roots = [self.root(m, y, 0), self.e * s, self.e * s]
                near("surviving root", roots[0], self.small * s)
                near("zero temperature", mp.diff(lambda x: self.m(x, y), roots[-1]))
            elif n == 0 or mode == "preserve" or (n == 40 and mode == "return"):
                near("inner double", upper)
                roots = [self.d * s, self.d * s, self.root(m, y, 2)]
                near("4.30 critical", roots[2], self.plus * s)
            elif E < split:
                require("delayed single branch", upper < 0 and lower < 0)
                roots = [self.root(m, y, 2)]
            else:
                require("4.34 strip", upper > 0 > lower)
                roots = [self.root(m, y, j) for j in range(3)]
                require("3 ordered", 0 < roots[0] < roots[1] < roots[2])
                require(
                    "slopes",
                    all(
                        (-1) ** j * mp.diff(lambda x: self.m(x, y), z) > 0
                        for j, z in enumerate(roots)
                    ),
                )
            for z in roots:
                near("4.12-14 full root", self.m(z, y), m)
                near("4.30 scaled", self.m(z / s, Y), m / s**2)
            outer = roots[-1]
            eta = -Y * mp.diff(remaining, E)
            factor = 1 - self.potential(outer, y) * eta
            factors.append(factor)
            require("horizon energy", factor > 0)
            if mode == "preserve":
                near(
                    "4.44 constant",
                    factor,
                    self.plus * mp.diff(lambda x: self.m(x, Y), self.plus) / (2 * I),
                )
            if n == 20:
                print(name, "midpoint radii", *map(fmt, roots))
                # Independent centered differences, holding gamma fixed.
                h = num("1e-19")
                for j, z in enumerate(roots):
                    if j < 2 and len(roots) == 3 and mode == "preserve":
                        continue
                    branch = 2 if len(roots) == 1 else j
                    pos = lambda t: self.root(I - t, Y * remaining(t), branch)
                    slope = mp.diff(lambda x: self.m(x, y), z)
                    velocity = (pos(E + h) - pos(E - h)) / (2 * h)
                    near(
                        "4.27,37 velocity",
                        velocity,
                        -(1 - eta * self.potential(z, y)) / slope,
                        "1e-33",
                    )
                scale = num("1.57")
                outer2 = self.root(scale**2 * m, scale * y, 2)
                start2 = self.root(scale**2 * I, scale * Y, 2)
                near("4.31", 4 * P**2 * (outer2 - start2), scale * 4 * P**2 * (outer - self.plus))
        print(
            name,
            "Qf, Mf, Rf, Rf/r+, min sampled factor",
            *map(fmt, (y, m, outer, outer / self.plus, min(factors))),
        )
        if mode != "merge":
            near("4.47", 4 * P**2 * (outer - self.plus), 4 * P**2 * self.plus * (sq(1 - c / I) - 1))
        if mode != "preserve":

            def separation(delta):
                t = split + delta
                y = Y * remaining(t)
                return self.root(I - t, y, 1) - self.root(I - t, y, 0)

            h = num("1e-10")
            order = log(separation(2 * h) / separation(h)) / log(2)
            near("inner splitting power", order, 1 if name == "tangent" else num(".5"), "1e-8")
            if mode == "return":
                near(
                    "inner return power",
                    log(separation(c - 2 * h) / separation(c - h)) / log(2),
                    num(".5"),
                    "1e-8",
                )
        return outer

    def inverse(self, printed):
        R, Y, I = self.plus, self.Y, self.I
        rho = R / self.d
        v = (rho - 1) ** 2 / (rho * (1 - rho + rho * log(rho)))
        s = (rho - 1) * ((rho + 1) * log(rho) - 2 * (rho - 1)) / (rho * (1 - rho + rho * log(rho)))
        near("E.1", v, 2 * sq(2) / R)
        mr = lambda x: self.m(x, Y)
        near("E.2", s, mp.diff(mr, R) / (P * R))
        near("E.3 curvature", mp.diff(mr, R, 2) / P, 2 - v)
        require("outer simple", s > 0 and 0 < v < 2)
        A = printed(s, v)
        print("rho, nu, sigma", *map(fmt, (rho, v, s)), "A1..4", *map(fmt, A))
        # Numerical reversion in physical units from derivatives of the original m.
        co = mp.taylor(mr, R, 8)
        a = [num(0)]
        for n in range(1, 9):
            power = [num(1)] + [num(0)] * n
            residual = num(n == 1)
            for j in range(1, n + 1):
                power = [
                    sum(power[d - h] * a[h] for h in range(1, min(d, n - 1) + 1))
                    for d in range(n + 1)
                ]
                residual += co[j] * power[n]
            a.append(-residual / co[1])
            if n <= 4:
                near("4.17 E.7", a[n], A[n - 1] * R ** (1 - 2 * n) / P**n)

            # E.6 by a Cauchy coefficient sum on a small complex circle.
            def integrand(z):
                return (s + z + v * (1 - (1 + z) * mp.log1p(z) / z)) ** (-n) / z ** (n - 1)

            lb = (-1) ** n * sum(integrand(z / 100) for z in mp.unitroots(64)) / (64 * n)
            near("E.5-6 LB numerical", a[n], lb * R ** (1 - 2 * n) / P**n)
        near("4.15-16 thermal", 4 * P**2 * a[1], -4 * P**2 / co[1])
        for E in [(I - self.J) / 3, (I - self.J) * num("1e-6")]:
            root = self.root(I - E, Y, 2)
            x, u = root / R - 1, E / (P * R**2)
            near("E.4", u + s * x + x * x + v * (x - (1 + x) * mp.log1p(x)))
            if E < num(".001"):
                near(
                    "4.16 entropy",
                    4 * P**2 * (root - R),
                    4 * P**2 * mp.polyval(a[::-1], E),
                    "1e-48",
                )

    def footnote(self):
        # Build an actual simple horizon with eta Phi=1, then follow its local branch.
        z, Y = self.e + num(".001"), self.Y
        m = self.m(z, Y)
        eta = 1 / self.potential(z, Y)

        def factor(t):
            y = Y - eta * t
            return 1 - eta * self.potential(self.root(m - t, y, 2), y)

        h = num("1e-18")
        near("footnote zero", factor(0), 0, "1e-45")
        actual = (factor(h) - factor(-h)) / (2 * h)
        near(
            "footnote derivative",
            actual,
            eta**2 * z / (sq(2) * P * self.g * (Y / (2 * P))),
            "1e-26",
        )
        require("footnote sign", actual > 0)
        print("Footnote 1 local derivative", fmt(actual))


def figures(printed):
    a = Example("1.2", num(1))
    I, J, Y = a.I, a.J, a.Y
    gap = I - J
    rounded("Fig 2 Ec", gap, "1.856")
    a.inverse(printed)
    a.footnote()
    a.history("Fig2 neutral", gap, lambda t: 1 + 0 * t)
    R = gap / 2
    zero = mp.e * sq(2) / a.beta
    require("Fig 5 uniform negative potential", zero > a.e and a.m(zero, Y) < I - R)
    print("Fig 5 Er, zero of potential, mass there", *map(fmt, (R, zero, a.m(zero, Y))))
    p1 = a.history("preserving", R, lambda t: sq(1 - t / I), mode="preserve")
    p2 = a.history("returning", R, lambda t: sq(1 - t * t / (I * R)), mode="return")
    near("Fig 5 common endpoint", p1, p2)
    print("Fig 5 common entropy change", fmt(4 * P**2 * (p2 - a.plus)))
    a = Example("1.35", 4 / P)
    I, J, Y = a.I, a.J, a.Y
    near("Fig 3 Q", Y, 8)
    a.inverse(printed)
    for name, h, claimed in [
        ("neutral", "0", "3.9347"),
        ("tangent", ".5", "4.0606"),
        ("delayed", ".75", "4.0930"),
    ]:
        eta = num(h) * Y / I
        remaining = lambda t: 1 - eta * t / Y
        c = bisect(lambda t: a.m(a.e * remaining(t), Y * remaining(t)) - I + t, 0, I)
        rounded("Fig 4 " + name + " Ec", c, claimed)
        es = 0
        if name == "delayed":
            es = bisect(lambda t: a.m(a.d * remaining(t), Y * remaining(t)) - I + t, I / 2, c)
            near("4.39", es, (2 * eta * I / Y - 1) * Y**2 / (eta**2 * I))
            rounded("Fig 4 delayed Es", es, "3.6477")
            print("Fig 4f Es/Ec, rsplit/r+", fmt(es / c), fmt(a.d * remaining(es) / a.plus))
        a.history(name, c, remaining, es)
    for name, sf, claimed in [
        ("exponential", num(".86"), "3.9787"),
        ("fractional", num(".65"), "4.0323"),
    ]:
        c = I - a.m(a.e * sf, Y * sf)
        near("4.42", c, I - J * sf**2)
        rounded("Fig 4 " + name + " Ec", c, claimed)
        if name == "exponential":
            H = (sf - mp.exp(-3)) / (1 - mp.exp(-3))
            remaining = lambda t: H + (1 - H) * mp.exp(-3 * t / c)
            require("residual", 0 <= H < sf)
            print("residual fraction", fmt(H))
        else:
            p = log(sf) / log((J / I) * sf**2)
            rounded("Fig 3 p", p, "0.1063")
            rounded("Fig 4e p", p, "0.106")
            require("4.43 bounds", 0 < p < num(".5"))
            remaining = lambda t: (1 - t / I) ** p
        near("4.40-43 initial", remaining(0), 1)
        near("4.40-43 final", remaining(c), sf)
        h = -I * mp.diff(remaining, 0)
        require("nonlinear initial slope", 0 < h < num(".5"))
        print("initial slope Mi/Q units", fmt(h))
        a.history(name, c, remaining)


if __name__ == "__main__":
    print("SymPy", sp.__version__, "mpmath", mpmath.__version__, "dps", mp.dps)
    fields()
    phase()
    adapted()
    stationary()
    channels()
    coeffs = series()
    matter_samples()
    reduced_samples()
    figures(coeffs)
    print("PASS all checks:", counts)
