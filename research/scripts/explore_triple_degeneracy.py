"""Derive the fixed-charge cubic model and check it against the NLED mass.

Run with Python 3, SymPy and mpmath. All energies use the physical mass πM/κ.
"""
import mpmath as mp
import sympy as sp


def check(lhs, rhs):
    diff = sp.simplify(lhs - rhs)
    if diff != 0:
        raise AssertionError(f"{lhs} != {rhs}, residual {diff}")


def symbolic():
    # Only the ratio q/γ enters. Positive representatives cover the real sector.
    k, ell, q, g, r, x, E, d = sp.symbols("k ell q gamma r x E d", positive=True)
    pi, sqrt, rat = sp.pi, sp.sqrt, sp.Rational
    t = sqrt(2) * k * q * ell**2 / g
    M = 2 * pi * k * q**2 * ell**2 / g**2
    s = 4 * pi**2 / k
    S = s * t
    B = sp.Symbol("B", positive=True)
    mass = pi / k * (r**2 - 2 * t * r * sp.log(B * r / t)) / ell**2
    jet = [sp.diff(mass, r, i) for i in range(5)]
    vals = [sp.simplify(f.subs({r: t, B: 1})) for f in jet]
    b, fourth = vals[3:]
    for value, target in zip(vals, [M, 0, 0, 2 * sqrt(2) * pi * q / (g * t**2),
                                    -4 * sqrt(2) * pi * q / (g * t**3)]):
        check(value, target)
    check(b, sqrt(2) * pi * g / (k**2 * q * ell**4))
    check(fourth, -2 * b / t)
    cubic = b * x**3 / 6
    check(abs(fourth * x**4 / 24) / cubic, s * x / (2 * S))
    print("Triple jet:", vals)

    third = rat(1, 3)
    radius = (6 * E / b)**third
    check(cubic.subs(x, radius), E)
    T = sp.diff(cubic, x).subs(x, radius) / s
    A = k * (36 * b)**third / (8 * pi**2)
    check(T, A * E**(2 * third))
    excess = s * radius
    capacity = 1 / sp.diff(T, E)
    check(excess, 3 * E**third / A)
    check(capacity, excess / 2)
    check(1 / (2 * capacity * T), 1 / (3 * E))
    m = sp.Symbol("m", positive=True)
    check(sp.diff(x**m, x) / sp.diff(sp.diff(x**m, x) / s, x) / (s * x), 1 / (m - 1))
    # v = (1 - ω/E)^(1/3) parametrizes the whole physical interval.
    v = sp.Symbol("v", nonnegative=True)
    ds = excess.subs(E, E * v**3) - excess
    ratio = sp.cancel(-ds * T / (E * (1 - v**3)))
    check(ratio, 3 / (1 + v + v**2))
    check(ratio.subs(v, 0), 3)
    check(sp.limit(ratio, v, 1), 1)
    check(sp.diff(ratio, v), -3 * (1 + 2 * v) / (1 + v + v**2)**2)

    th = sp.simplify(A**3)
    geom = sp.simplify(cubic.subs(x, 2 * t))
    check(T.subs(E, th), th)
    check(th, 9 * k**3 * b / (128 * pi**6))
    check(th, 9 * sqrt(2) * k * g / (128 * pi**5 * q * ell**4))
    check(geom, 8 * M / 3)
    prefactor = sp.simplify(geom / th / S**3)
    check(prefactor, rat(8, 27))
    print("A3 =", sp.simplify(A), "\nEth3 =", th, "\nEgeom3 =", geom)
    print("Egeom3 / (Eth3 St^3) =", prefactor)

    re = t * (1 + d)
    branch = {r: re, B: sp.exp(d) / (1 + d)}
    check(jet[1].subs(branch), 0)
    a, j = (sp.simplify(f.subs(branch)) for f in jet[2:4])
    check(a, 2 * pi / (k * ell**2) * d / (1 + d))
    check(j, b / (1 + d)**2)
    poly = a * x**2 / 2 + j * x**3 / 6
    cross = sp.solve(a / 2 - j * x / 6, x)[0]
    check(cross, 3 * re * d)
    check(poly.subs(x, cross), 9 * a**3 / j**2)
    th2 = 2 * a / s**2
    geom2 = M * (1 + d) * d**3
    check(geom2 / th2, (s * re * d)**2 / 4)
    check(poly.subs(x, re * d * v), geom2 * (v**2 + v**3 / 3))
    check(poly.subs(x, cross), 18 * geom2)
    dstar = (sp.sqrt(1 + 8 / S) - 1) / 2
    check((geom2 / th2).subs(d, dstar), 1)
    print("xc / (re d) = 3, total crossover / Egeom = 18")

    L, nu, sigma = sp.symbols("L nu sigma", positive=True)
    eps = sp.diff(T, E) * L * E**nu / (2 * pi * T**2)
    check(eps, L / (3 * pi * A) * E**(nu - rat(5, 3)))
    bb = eps.subs({L: sigma * 2 * pi * t * A**3, nu: 2})
    check(bb, 2 * sigma * t * A**2 / 3 * E**third)
    check(sp.limit(bb, E, 0, dir="+"), 0)
    print("Blackbody ε_ad / E^(1/3) =", sp.simplify(bb / E**third))


def numerical():
    mp.mp.dps = 100
    pi = mp.pi

    def close(actual, expected, tol="1e-65"):
        if not mp.almosteq(actual, expected, rel_eps=mp.mpf(tol), abs_eps=mp.mpf("1e-85")):
            raise AssertionError((actual, expected))

    for params in [(1, 1, 1, 1), ("0.7", "2.3", -17, "-1.2")]:
        k, ell, q, g = map(mp.mpf, params)
        t = mp.sqrt(2) * k * q * ell**2 / g
        slope = 4 * pi**2 / k
        M = pi * t**2 / (k * ell**2)

        def mass(r, B=1):
            beta = B / (k * ell**2)
            log = mp.log(beta * g * r / (mp.sqrt(2) * q))
            return pi / k * (r**2 / ell**2 - 2 * mp.sqrt(2) * k * q * r / g * log)

        b = mp.diff(mass, t, 3)
        close(b, mp.sqrt(2) * pi * g / (k**2 * q * ell**4))
        close(mp.diff(mass, t, 4), -2 * b / t)
        A = mp.cbrt(36 * b) / (2 * slope)
        close((b * (2 * t)**3 / 6) / A**3, 8 * (slope * t)**3 / 27)
        for power in (2, 6, 12):
            x = t * mp.mpf(10)**(-power)
            gap = mass(t + x) - M
            err = 1 - gap / (b * x**3 / 6)
            if not 0 < err < x / (2 * t):
                raise AssertionError("Taylor remainder bound failed")
            close(err / (x / (2 * t)), 1, str(x / t))
        for frac in map(mp.mpf, ("1e-20", "0.2", "0.9999999", "1")):
            E = 100 * A**3
            T = A * mp.cbrt(E)**2
            ds = slope * (mp.cbrt(6 * E * (1 - frac) / b) - mp.cbrt(6 * E / b))
            v = mp.cbrt(1 - frac)
            close(-ds * T / (frac * E), 3 / (1 + v + v**2))
        for d in map(mp.mpf, ("0.4", "0.01", "1e-8", "1e-16")):
            B = mp.exp(d) / (1 + d)
            re = -t * mp.lambertw(-1 / (mp.e * B), -1)
            close(re, t * (1 + d))
            a, j = [mp.diff(lambda r: mass(r, B), re, n) for n in (2, 3)]
            xc = 3 * a / j
            close(xc, 3 * re * d)
            close(a * xc**2 / 2 + j * xc**3 / 6, 18 * M * (1 + d) * d**3)
        print("100-digit numerical checks passed for (κ, ℓ, q, γ) =", params)


if __name__ == "__main__":
    symbolic()
    numerical()
