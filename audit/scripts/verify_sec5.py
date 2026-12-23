# /// script
# requires-python = ">=3.10"
# dependencies = ["mpmath==1.3.0", "sympy==1.14.0"]
# ///
"""Audit arXiv:2611.23376v1, Section 5 and Figure 6.

uv run audit/scripts/verify_sec5.py
uv run --with pymupdf audit/scripts/verify_sec5.py --pdf /path/to/2611.23376v1.pdf
The optional PDF check uses the vector paths on PDF page 29. All physics
checks run offline without that file. Tests raise even under python -O.
"""

import argparse
from collections import Counter
from dataclasses import dataclass
from pathlib import Path

import sympy as sp
from mpmath import mp

mp.dps = 80
F, sqrt, pi, log, diff = mp.mpf, mp.sqrt, mp.pi, mp.log, mp.diff
counts = Counter()


def check(condition, label):
    if not condition:
        raise AssertionError(label)
    counts["tests"] += 1


def close(a, b, label, tol="1e-55"):
    # Relative unless the expected value is zero.
    scale = abs(b) if b else 1
    check(abs(a - b) <= F(tol) * scale, f"{label}: {a} vs {b}")
    counts["numeric equalities"] += 1


def show(label, *xs):
    print(label, *(mp.nstr(v, 17) for v in xs))


def same(expr, target, label):
    residual = sp.factor(sp.simplify(expr - target))
    check(residual == 0, f"{label}: residual {residual}")
    counts["symbolic identities"] += 1


def appendix(nu, sigma):
    h = 1 - nu / 2
    return (
        -1 / sigma,
        -h / sigma**3,
        (sigma * nu / 6 - 2 * h**2) / sigma**5,
        (-5 * h**3 + 5 * sigma * nu * h / 6 + sigma**2 * nu / 12) / sigma**7,
    )


def symbolic():
    P, root, D = sp.pi, sp.sqrt, sp.diff
    # q/gamma positive. The formulas continue to q,gamma both negative.
    r, k, l, b, g, q, d, h, x, y, K = sp.symbols("r k l b g q d h x y K", positive=True)
    w = -1 - d
    a = root(2) * k * q * l**2 / g
    re = -a * w
    B = 4 * P**2 / k
    m = P / k * (r**2 / l**2 - 2 * root(2) * k * q * r / g * sp.log(b * g * r / (root(2) * q)))
    at_min = {r: re, b: sp.exp(d) / ((1 + d) * k * l**2)}
    m1, m2, m3 = [D(m, r, i) for i in (1, 2, 3)]
    same(m1.subs(at_min), 0, "5.1 stationary")
    me = -2 * P * k * q**2 * l**2 * w * (w + 2) / g**2
    same(m.subs(at_min), me, "5.1 critical mass")
    same(me.subs(q, q - y / (2 * P)), me * (1 - y / (2 * P * q)) ** 2, "5.1 charge update")
    H = 2 * P * (1 + w) / (k * l**2 * w)
    J = 2 * root(2) * P * q / (g * re**2)
    same(m2.subs(r, re), H, "5.2 curvature")
    same(m3.subs(r, re), J, "5.2 third derivative")
    R = l * root(k * w / (P * (1 + w)))
    A = root(k * (1 + w) / (P * w)) / (2 * P * l)
    check(R.is_positive and A.is_positive and H.is_positive, "5.2 signs")
    same(H * R**2 / 2, 1, "5.2 inverse")
    same(H * R / B, A, "5.2 temperature")
    R2 = -J / (3 * H**2)
    same(H * R * R2 + J * R**3 / 6, 0, "5.2 next term")
    T = m1 / B
    same(-D(B / m1, r) * (-1 / m1), D(T, r) * (-1 / m1) / T**2, "5.3 concavity")
    # m'(r)(r-y) - m(r) + m(y) vanishes at r=y and grows for r>y>=re.
    same(D(m1 * (r - y) - m + m.subs(r, y), r), m2 * (r - y), "5.4 tangent")
    same(B * (re - r), B * re - B * r, "5.5 entropy difference")
    phi = root(2) * r / g * (1 - sp.log(b * g * r / (root(2) * q)))
    same(D(m, q) / (2 * P), phi, "5.5-6 work")
    t = sp.Symbol("t", positive=True)
    E, U, V = (sp.Function(s) for s in ("E", "U", "V"))
    et, qt, rt = E(t), q - U(E(t)) / (2 * P), V(t)
    L = -D(m.subs({r: rt, q: qt}), t)
    flux = -D(2 * P * qt, t)
    same(-D(me - et, t), D(et, t), "5.6 luminosity")
    same(flux / D(et, t), D(U(x), x).subs(x, et), "5.6 charge")
    same((T.subs({r: rt, q: qt})) * D(B * rt, t), -L + phi.subs({r: rt, q: qt}) * flux, "5.6 first law")
    same(D(y - et, t), -D(et, t), "5.7 gap")
    same(A * root(K), root(k * K * (1 + w) / (P * w)) / (2 * P * l), "5.8 amplitude")

    # Appendix E reversion through fourth order, independent of numerical roots.
    v, s, u = sp.symbols("v s u", positive=True)
    series = sum(c * u**j for j, c in enumerate(appendix(v, s), 1))
    poly = sp.series(s * h + h**2 + v * (h - (1 + h) * sp.log(1 + h)), h, 0, 5).removeO()
    for j in range(1, 5):
        coef = sum(poly.coeff(h, i) * sp.expand(series**i).coeff(u, j) for i in range(1, j + 1))
        same(coef, -int(j == 1), f"E.4/E.7 degree {j}")

    n, L0, A0, ep, T0 = sp.symbols("n L0 A0 ep T0", positive=True)
    nu = sp.Symbol("nu", real=True)
    lum = sp.Function("lum")
    same(D(sp.Integral(1 / lum(y), (y, x, h)), x) * (-lum(x)), 1, "5.9 FTC")
    same(D((h ** (1 - nu) - x ** (1 - nu)) / ((1 - nu) * L0), x), -1 / (L0 * x**nu), "5.10 power")
    same(D(sp.log(h / x) / L0, x), -1 / (L0 * x), "5.10 log")
    # Positive base z=x0^(1-nu)-(1-nu)L0*t eliminates real power ambiguities.
    same(D(x ** (1 / (1 - nu)), x) * (-(1 - nu) * L0), -L0 * x ** (nu / (1 - nu)), "5.10 ODE")
    same(D(h * sp.exp(-L0 * t), t), -L0 * h * sp.exp(-L0 * t), "5.10 exponential")
    temp = A0 * x ** (n / 2)
    rate = D(temp, x) * L0 * x**nu
    epsilon = n * L0 / (4 * P * A0) * x ** (nu - 1 - n / 2)
    same((1 / (2 * P * temp)) / (temp / rate), rate / (2 * P * temp**2), "5.11 times")
    same(rate / (2 * P * temp**2), epsilon, "5.12 exponent")
    p = 1 + n / 2 - nu
    log_ad = sp.log(n * L0 / (4 * P * A0 * ep)) / p
    same(n * L0 * sp.exp(-p * log_ad) / (4 * P * A0), ep, "5.13 threshold")
    lower = T0 / (1 + 2 * P * ep * T0 * t)
    same(D(1 / lower, t), 2 * P * ep, "5.14 extremal cooling")
    same(D(1 / V(t), t), -D(V(t), t) / V(t) ** 2, "5.14 reciprocal")

    same(B * R, 2 / A, "5.15 entropy")
    same(
        sp.limit((B * (H * R * h + J * R**2 * h**2 / 2) / (H + J * R * h)) / h, h, 0),
        2 / A,
        "5.15 heat capacity",
    )
    same(D(2 * root(x) / A, x), 1 / (A * root(x)), "5.16 primitive")
    same(B * R2 * ((x - y) - x), -B * R2 * y, "5.16 regular correction")
    gap = m - me
    defect = 2 * gap * m2 - m1**2
    same(D(defect, r), 2 * gap * m3, "5.17 defect")
    same(D(T / root(gap), r), defect / (2 * B * gap ** sp.Rational(3, 2)), "5.17 monotone ratio")
    same(D(root(gap), r, 2), defect / (4 * gap ** sp.Rational(3, 2)), "5.17 convex sqrt")
    # y = sqrt(1-omega/x)
    same(2 * root(x) * (root(x) - y * root(x)), x * (1 - y * y) * 2 / (1 + y), "5.17 chord")
    C = m1 / D(T, r)
    same((y / (2 * C * T)) / (y / (4 * gap)), 1 + defect / m1**2, "5.18 exact relative factor")
    same((A * root(x) / x) ** 2, A**2 / x, "5.19 thermal")
    same(A**2, k * (1 + w) / (4 * P**3 * l**2 * w), "5.20 scale")
    Se = B * re
    same((J * h**3 / 6) / (H * h**2 / 2), B * h / (3 * Se * d), "5.21 cubic")
    G = 2 * P * k * q**2 * l**2 * (-w) * d**3 / g**2
    same(A**2 * (Se * d) ** 2 / 4, G, "5.22 both forms")
    same((2 * root(x) / A / (Se * d)) ** 2, x / G, "5.23 window")
    lam = sp.exp(d) / (1 + d)
    same(w * sp.exp(w), -1 / (sp.E * lam), "Lambert relation")
    same(sp.limit((lam - 1) / d**2, d, 0), sp.Rational(1, 2), "5.24 inversion")
    same(sp.limit(A**2 / d, d, 0), k / (4 * P**3 * l**2), "5.24 thermal")
    same(sp.limit(G / d**3, d, 0), 2 * P * k * q**2 * l**2 / g**2, "5.24 geometric")
    z = 1 / root(h) + L0 * t / 2
    same(D(z**-2, t), -L0 / z**3, "5.25 gap")
    same(-D(A0 / z, t) / (2 * P * (A0 / z) ** 2), L0 / (4 * P * A0), "5.25 adiabaticity")
    print("Symbolic checks passed:", counts["symbolic identities"])


@dataclass(frozen=True)
class Model:
    k: object = F(1)
    l: object = F(1)
    g: object = F(1)
    b: object = F(6) / 5

    def a(self, q):
        return sqrt(2) * self.k * q * self.l**2 / self.g

    def m(self, r, q):
        return (
            pi
            / (self.k * self.l**2)
            * (r * r - 2 * self.a(q) * r * log(self.b * self.g * r / (sqrt(2) * q)))
        )

    def temp(self, r, q):
        return (
            r / self.l**2
            - sqrt(2) * self.k * q / self.g * (1 + log(self.b * self.g * r / (sqrt(2) * q)))
        ) / (2 * pi)

    def phi(self, r, q):
        return sqrt(2) * r / self.g * (1 - log(self.b * self.g * r / (sqrt(2) * q)))

    @property
    def B(self):
        return 4 * pi**2 / self.k

    def w(self, branch=-1):
        return mp.lambertw(-1 / (mp.e * self.k * self.b * self.l**2), branch)

    def re(self, q):
        return -self.a(q) * self.w()

    def A(self, K=1):
        w = self.w()
        return sqrt(self.k * K * (1 + w) / (pi * w)) / (2 * pi * self.l)

    def outer(self, q, gap, side=1):
        # Bracket with stationary radii, then bisect the ORIGINAL mass function.
        re = self.re(q)
        if gap == 0:
            return re
        target = self.m(re, q) + gap
        left, right = (re, 2 * re) if side == 1 else (-self.a(q) * self.w(0), re)

        def f(r):
            return side * (self.m(r, q) - target)

        while side == 1 and f(right) < 0:
            right *= 2
        check(f(left) < 0 < f(right), "bracket")
        for _ in range(250):
            mid = (left + right) / 2
            if f(mid) < 0:
                left = mid
            else:
                right = mid
        return (left + right) / 2


def figure(model, pdf):
    q = F(1)
    B = model.B
    re, ri = model.re(q), -model.a(q) * model.w(0)
    m = lambda r: model.m(r, q)
    me, mi = m(re), m(ri)
    ec = mi - me
    rp = model.outer(q, ec)
    T0 = model.temp(rp, q)
    show("Fig 6 w0, w-1, ri, re, r+:", model.w(0), model.w(), ri, re, rp)
    show("Mi, Me, Ec, T0:", mi, me, ec, T0)
    close(m(rp), mi, "initial horizon")
    for r in (ri, re):
        close(diff(m, r), 0, "critical point")
    rho = rp / ri
    den = rho * (1 - rho + rho * log(rho))
    nu = (rho - 1) ** 2 / den
    sigma = (rho - 1) * ((rho + 1) * log(rho) - 2 * (rho - 1)) / den
    close(nu, 2 * model.a(q) / rp, "E.1")
    close(sigma, model.l**2 * 4 * pi * T0 / rp, "E.2")
    uc = model.k * model.l**2 * ec / (pi * rp**2)
    coefs = appendix(nu, sigma)
    show("rho, nu_E, sigma, uc:", rho, nu, sigma, uc)
    show("A1..A4:", *coefs)

    def trunc(fraction, order):
        return B * rp * sum(c * (fraction * uc) ** j for j, c in enumerate(coefs[:order], 1))

    exact = B * (re - rp)
    close(trunc(1, 1), -ec / T0, "thermal")
    check(abs(exact + F("43.209")) < F(".0005"), "Fig 6 rounding")
    for order, reported in [(2, 40), (4, 29)]:
        error = 100 * abs(trunc(1, order) / exact - 1)
        show(f"Order {order} endpoint, relative error (%):", trunc(1, order), error)
        check(abs(error - reported) < F(".5"), "Fig 6 percent rounding")
    print("E/Ec, exact, thermal, quadratic, quartic")
    for j in range(41):
        f = F(j) / 40
        r = model.outer(q, ec * (1 - f))
        ds = B * (r - rp)
        close(m(r), mi - ec * f, "Fig 6 level")
        if j:
            check(ds < trunc(f, 4) < trunc(f, 2) < -f * ec / T0, "5.4 and curve ordering")
        if j % 10 == 0 or j == 39:
            show(" ", f, ds, -f * ec / T0, trunc(f, 2), trunc(f, 4))
        if j < 40:
            # Differentiate via the inverse differential operator, with m from (4.11).
            t = lambda z: model.temp(z, q)
            dEdR = -diff(m, r)
            d2S = diff(lambda z: -B / diff(m, z), r) / dEdR
            close(d2S, diff(t, r) / dEdR / t(r) ** 2, "5.3")
            check(d2S < 0, "5.3 strict")
    if pdf:
        vector_check(pdf, lambda ds: (mi - m(rp + ds / B)) / ec, trunc, exact)
    return rp, mi, me


def vector_check(pdf, energy_fraction, trunc, exact):
    """Compare all path vertices in page points, using the labelled tick marks."""
    import pymupdf

    with pymupdf.open(pdf) as doc:
        draws = doc[28].get_drawings()
    paths = [v["items"] for v in draws if len(v["items"]) == 400]
    ticks = [v["rect"] for v in draws if len(v["items"]) == 1]
    xs = sorted(r.x0 for r in ticks if 298 < r.y0 < 299 and 2.7 < r.height < 3 and r.width == 0)
    ys = sorted(r.y0 for r in ticks if 193 < r.x0 < 194 and 2.7 < r.width < 3 and r.height == 0)
    check((len(paths), len(xs), len(ys)) == (4, 6, 5), "Fig 6 vector layout v1")
    width, unit = xs[-1] - xs[0], (ys[-1] - ys[0]) / 40
    for path, order in zip(paths, (0, 1, 2, 4), strict=True):
        vertices = [path[0][1]] + [seg[2] for seg in path]
        residuals = []
        for point in vertices:
            f, ds = F(point.x - xs[0]) / width, F(ys[0] - point.y) / unit
            # Compare horizontally for the exact curve (vertical tangent).
            error = (energy_fraction(ds) - f) * width if not order else (trunc(f, order) - ds) * unit
            residuals.append(abs(error))
        if not order:
            check(abs((vertices[-1].y - ys[0]) + exact * unit) < 0.2, "Fig 6 endpoint")
        show(f"PDF order {order or 'exact'}: max residual (pt) for 401 vertices", max(residuals))
        check(max(residuals) < 0.3, "Fig 6 sub-point precision")


def paths(model, rp, mi, me):
    """Parametrize exact horizon histories by s decreasing from 1 to 0."""
    for qf, n in [(F(1), 1), (F("1.05"), 1), (F(".95"), 1), (F(".95"), 2)]:
        check_path(model, rp, mi, me, qf, n)


def check_path(model, rp, mi, me, qf, n):
    re, B = model.re(1), model.B
    power = 3 - n
    q = lambda s: qf + (1 - qf) * s**power
    r = lambda s: re * q(s) + (rp - re) * s
    mass = lambda s: model.m(r(s), q(s))
    charge = lambda s: 2 * pi * q(s)
    ec = mi - mass(0)
    close(mi - ec, me * (1 - (charge(1) - charge(0)) / (2 * pi)) ** 2, "5.1")
    check(mp.sign(ec - (mi - me)) == mp.sign(1 - qf), "5.1 charge direction")

    # The charged integrand is regular in s even for quadratic contact.
    def work(s):
        return (diff(mass, s) - model.phi(r(s), q(s)) * diff(charge, s)) / model.temp(r(s), q(s))

    integral = -mp.quadgl(work, [0, 1], maxdegree=4)
    limit = B * (model.re(charge(0) / (2 * pi)) - rp)
    close(integral, limit, "5.5 integrated work")
    show(f"qf={qf}, n={n}: Ec, limiting exponent", ec, integral)
    E = lambda t: mi - mass(mp.exp(-t))
    for j in range(1, 11):
        s = F(j) / 11
        check(me * q(s) ** 2 < mass(s) < mi * q(s) ** 2, "three horizons")
        # Nonconstant speed ds/dt=-s, and a generally nonlinear Qem(E).
        t = -log(s)
        L = -diff(lambda t: mass(mp.exp(-t)), t)
        J = -diff(lambda t: charge(mp.exp(-t)), t)
        close(diff(E, t), L, "5.6 L")
        close(J / L, diff(charge, s) / diff(mass, s), "5.6 J/L")
        net = L - model.phi(r(s), q(s)) * J
        check(L > 0 and net > 0, "5.6 energy positivity")
        close(diff(lambda t: B * r(mp.exp(-t)), t), -net / model.temp(r(s), q(s)), "entropy rate")
        close(diff(lambda t: ec - E(t), t), -L, "5.7")
    # Determine K by differentiating the path, independently of (5.8).
    G = lambda s: mass(s) - me * q(s) ** 2
    coeff = diff(mass, 0, power) / mp.factorial(power)
    K = diff(G, 0, 2) / (2 * coeff**n)
    check(K > 0 and coeff > 0, "path contact")
    if qf == 1:
        close(K, 1, "neutral K")
    s = F("1e-16")
    x = mass(s) - mass(0)
    close(G(s), K * x**n, "contact", "1e-13")
    close(model.temp(r(s), q(s)), model.A(K) * x ** (F(n) / 2), "5.8", "1e-13")
    close(B * (r(s) - rp), limit, "5.5 limit", "1e-13")
    show("  K, A_T:", K, model.A(K))


def dynamics(A):
    x0, L0, eps = F(".04"), F(".0001"), F(".01")

    def gap(t, nu):
        p = 1 - nu
        if not p:
            return x0 * mp.exp(-L0 * t)
        return (x0**p - p * L0 * t) ** (1 / p)

    for nu in map(F, ("-0.5", "0", "0.5", "0.99", "1", "1.01", "1.5", "2.5")):
        p = 1 - nu
        times = []
        close(gap(0, nu), x0, "5.10 initial")
        for f in map(F, (".9", ".2", ".02", ".002")):
            x = x0 * f
            elapsed = mp.quad(lambda z, nu=nu: 1 / (L0 * z**nu), [x, x0])
            close(gap(elapsed, nu), x, "5.9 quadrature vs 5.10")
            close(diff(lambda t, nu=nu: gap(t, nu), elapsed), -L0 * x**nu, "5.10 derivative")
            times.append(elapsed)
        # Successive decades towards zero have time ratio 10^(nu-1).
        ratio = (times[-1] - times[-2]) / (times[-2] - times[-3])
        close(ratio, 10 ** (-p), "5.10 time ratio")
        check((ratio < 1 if p > 0 else ratio > 1) if p else abs(ratio - 1) < F("1e-55"), "convergence")
        if p > 0:
            tc = x0**p / (p * L0)
            close(times[-3] + (times[-2] - times[-3]) / (1 - ratio), tc, "5.10 finite time")
            show(f"nu={nu} decade ratio, elapsed to endpoint:", ratio, tc)
        else:
            show(f"nu={nu} infinite time, decade ratio:", ratio)
    # A non-power law with an explicit solution.
    elapsed = F(123)
    x = x0 / ((1 + x0) * mp.exp(L0 * elapsed) - x0)
    close(mp.quad(lambda z: 1 / (L0 * z * (1 + z)), [x, x0]), elapsed, "5.9 non-power")

    for n in map(F, (".6", "1", "2", "3")):
        for nu in (F(".5"), F(1), 1 + n / 2, 2 + n / 2):

            def ad(x, n=n, nu=nu):
                rate = abs(diff(lambda y: A * y ** (n / 2), x) * L0 * x**nu)
                T = A * x ** (n / 2)
                close((1 / (2 * pi * T)) / (T / rate), rate / (2 * pi * T * T), "5.11")
                return rate / (2 * pi * T * T)

            p = 1 + n / 2 - nu
            close(ad(x0), n * L0 * x0 ** (-p) / (4 * pi * A), "5.12")
            close(ad(x0 / 100) / ad(x0), F(100) ** p, "5.12 exponent")
            if p > 0:
                threshold = (n * L0 / (4 * pi * A * eps)) ** (1 / p)
                close(ad(threshold), eps, "5.13")
                check(ad(threshold / 2) > eps > ad(threshold * 2), "5.13 crossing direction")
                if (n, nu) == (1, 1):
                    check(ad(x0) < eps and threshold < x0, "5.13 initially adiabatic example")
                    show("5.13 n=nu=1, L0=0.0001, eps*=0.01, gap:", threshold)
    # Inverse temperature with bounded oscillatory derivative, and equality.
    T0 = A * sqrt(x0)
    for t in map(F, ("0", ".01", "1", "100", "1e6")):
        bound = T0 / (1 + 2 * pi * eps * T0 * t)
        for theta in (F(1), F(".4")):

            def temp(u, theta=theta):
                return 1 / (1 / T0 + 2 * pi * eps * (theta * u + (1 - theta) * mp.sin(u)))

            check(abs(diff(temp, t)) / (2 * pi * temp(t) ** 2) <= eps + F("1e-65"), "5.14 hypothesis")
            if theta == 1 or t == 0:
                close(temp(t), bound, "5.14 equality")
            else:
                check(temp(t) > bound, "5.14 strict")
        T = lambda u: A / (x0 ** (-F(".5")) + L0 * u / 2)
        close(T(t), A * sqrt(gap(t, F("1.5"))), "5.25")
        close(abs(diff(T, t)) / (2 * pi * T(t) ** 2), L0 / (4 * pi * A), "5.25 constant")
        close(T(t), T0 / (1 + L0 * T0 * t / (2 * A)), "5.25 saturates 5.14")
    show("5.25 constant epsilon:", L0 / (4 * pi * A))


def neutral(model, q):
    B, re, A, w = model.B, model.re(q), model.A(), model.w()
    d = abs(1 + w)
    check(-2 < w < -1 and w / (1 + w) > 0 and (1 + w) / w > 0, "5.2 W branch")
    m = lambda r: model.m(r, q)
    T = lambda r: model.temp(r, q)
    H, J = diff(m, re, 2), diff(m, re, 3)
    R = model.l * sqrt(model.k * w / (pi * (1 + w)))
    close(H, 2 * pi * (1 + w) / (model.k * model.l**2 * w), "5.2 H")
    close(A**2, model.k * (1 + w) / (4 * pi**3 * model.l**2 * w), "5.20")
    Se = B * re
    G = A**2 * (Se * d) ** 2 / 4
    close(G, 2 * pi * model.k * q**2 * model.l**2 * abs(w) * d**3 / model.g**2, "5.22")
    show(f"q={q}, gamma={model.g}: R coeff, A, A^2, Se*d, Egeom:", R, A, A**2, Se * d, G)
    # Test the subleading coefficients, including uniformity for omega << x.
    R2 = -J / (3 * H**2)
    T2 = (H * R2 + J * R**2 / 2) / B
    for power in (12, 24):
        x = F(10) ** (-power)
        y = sqrt(x)
        r = model.outer(q, x)
        middle = model.outer(q, x, -1)
        for sign, z in ((1, r), (-1, middle)):
            close((z - re) / y, sign * R, "5.2 radius", 100 * y)
            close(T(z) / y, sign * A, "5.2 temperature", 100 * y)
            close((z - re - sign * R * y) / x, R2, "5.2 next radius", 100 * y)
            close((T(z) - sign * A * y) / x, T2, "5.2 next temperature", 100 * y)
        close((r - middle) / y, 2 * R, "separation", 100 * x)
        C = diff(m, r) / diff(T, r)
        S = B * (r - re)
        close(S, 2 * y / A, "5.15 entropy", 100 * y)
        close(C, 2 * y / A, "5.15 heat", 100 * y)
        close(2 * x / (C * T(r)), 1, "5.18 quadratic", 100 * y)
        # For exact power-law luminosity the full temperature is still
        # higher than the leading solution, even in the marginal history.
        check(T(r) > A * y, "5.25 strict finite-gap temperature offset")
        L0 = F(".0001")
        eps_full = L0 * x * y / (C * 2 * pi * T(r) ** 2)
        close(eps_full, L0 / (4 * pi * A), "5.12/25 exact neutral asymptote", 100 * y)
        close(r * T(r) ** 3 / (re * A**3 * x * y), 1, "2+1 blackbody power", 100 * y)
        close((T(r) / x) ** 2, A**2 / x, "5.19", 100 * y)
        close((S / (Se * d)) ** 2, x / G, "5.23", 100 * y)
        for f in map(F, ("1e-10", ".1", ".8", "1")):
            omega = f * x
            r2 = model.outer(q, x - omega)
            loss = B * (r - r2)
            leading = 2 * (y - sqrt(x - omega)) / A
            close((loss - leading) / omega, B * R2, "5.16 remainder", 100 * y)
            bound = omega / T(r) * 2 / (1 + sqrt(1 - f))
            check(loss > bound, "5.17 near endpoint")
            close(loss, bound, "5.17 leading saturation", 100 * y)

    # Strict inequality globally on the increasing branch, including radii
    # past the upper critical mass. Parameterize final states by their radius.
    prev = A
    for i in range(-14, 5):
        h = re * F(10) ** i
        r = re + h
        x = m(r) - m(re)
        m1, m2 = diff(m, r), diff(m, r, 2)
        check(0 < m1**2 < 2 * x * m2 and diff(m, r, 3) > 0, "5.17 defect")
        check(T(r) / sqrt(x) > prev, "5.17 ratio increases")
        prev = T(r) / sqrt(x)
        close(J * h**3 / 6 / (H * h**2 / 2), B * h / (3 * Se * d), "5.21 cubic")
        C = m1 / diff(T, r)
        check(2 * x / (C * T(r)) > 1, "5.18 correction sign")
        for frac in map(F, ("0", ".1", ".5", ".99", ".99999")):
            r2 = re + frac * h
            rem = m(r2) - m(re)
            omega = x - rem
            check(B * (r - r2) > omega / T(r) * 2 / (1 + sqrt(rem / x)), "5.17 global")
            counts["global bound samples"] += 1
    return G


def scales():
    model = Model()
    G = neutral(model, F(1))
    test = Model(k=F("1.3"), l=F(".75"), g=F("-1.8"), b=F("1.6"))
    neutral(test, F("-2.4"))
    # Increase q at fixed couplings for a controlled overlap example.
    q = F("1e4")
    re = model.re(q)
    d = abs(1 + model.w())
    x = sqrt(model.A() ** 2 * G * q**2)
    r = model.outer(q, x)
    S = model.B * (r - re)
    T = model.temp(r, q)
    C = diff(lambda r: model.m(r, q), r) / diff(lambda r: model.temp(r, q), r)
    close((model.A() * model.B * re * d / 2) ** 2, G * q**2, "charge scaling")
    check(model.A() ** 2 * 1000 < x < G * q**2 / 1000, "5.23 separation")
    check(100 < S < model.B * re * d / 100 and T / x < F(".01") and C > 100, "5.19/21 overlap")
    show("Overlap q=10000: x, T/x, S-Se, C, (S-Se)/(Se*d):", x, T / x, S, C, S / (model.B * re * d))
    for i in (2, 6, 12, 24):
        delta = F(10) ** (-i)
        mdl = Model(b=1 + delta)
        d = -1 - mdl.w()
        close(mp.exp(d) / (1 + d), mdl.b, "Lambert")
        G = (mdl.A() * mdl.B * mdl.re(1) * d / 2) ** 2
        ratios = (d / sqrt(2 * delta), mdl.A() ** 2 / (d / (4 * pi**3)), G / (2 * pi * d**3))
        for v in ratios:
            close(v, 1, "5.24", 2 * d)
        show(f"5.24 lambda-1=1e-{i}: d, A^2, Egeom normalized:", *ratios)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--pdf", type=Path, help="optional v1 PDF for vector comparison")
    args = parser.parse_args()
    print(f"Section 5 | SymPy {sp.__version__} | mpmath precision {mp.dps} decimal digits")
    symbolic()
    model = Model()
    paths(model, *figure(model, args.pdf))
    dynamics(model.A())
    scales()
    print("PASS", dict(counts))


if __name__ == "__main__":
    main()
