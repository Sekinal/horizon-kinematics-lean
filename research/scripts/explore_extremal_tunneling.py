"""Exact checks and high-precision tests for departure from outer extremality."""

import mpmath as mp
import sympy as sp


def check(expr):
    assert sp.simplify(expr) == 0, expr


def channels():
    M, E, Q, a, eta, A, R, d = sp.symbols("M E Q alpha eta A R d", nonzero=True)
    phi = 2 * M / Q
    gap = lambda x: M * (1 - x / Q) ** 2 - M + E
    u = sp.sqrt(1 - E / M)
    track = Q * (1 - u)
    check(gap(0) - E)
    check(gap(track))
    k = sp.Symbol("k")
    check(gap(track + Q * k * E**3) - M * k * E**3 * (k * E**3 - 2 * u))
    check(track.diff(E, 2).subs(E, 0) - Q / (4 * M**2))
    check(1 - u * phi * track.diff(E))
    check(gap(eta * E) - (1 - eta * phi) * E - M * (eta * E / Q) ** 2)
    check(gap(E / phi) - E**2 / (4 * M))
    x = E / phi + a * E**2 / 2
    J = gap(x).diff(E, 2).subs(E, 0)
    check(J - 1 / (2 * M) + phi * a)
    check(sp.solve(J, a)[0] - Q / (4 * M**2))
    # Euler scaling gives Phi_r = -A R/Q. The root moves by d E from the moving minimum.
    H = 1 - (phi * (1 - x / Q) - A * R / Q * d * E) * x.diff(E)
    check(H.diff(E).subs(E, 0) - J - A * R * d / (2 * M))
    check(
        (J + A * R * d / (2 * M)).subs(a, (1 / (2 * M) + A * d**2) / phi)
        - A * d * (R / (2 * M) - d)
    )
    print("Gap curvature:", J, "  H/E limit: A d (R/(2M) - d)")


def local_poles():
    y, t, b, e, eps, P, D, G, K = sp.symbols("y t b e eps P D f3 K")
    F = sp.Symbol("f2", positive=True)
    c = sp.Symbol("c", positive=True)
    f = F * y**2 / 2 + G * y**3 / 6 + K * y**4
    v = 1 - sp.sqrt(1 - f)
    check(v.series(y, 0, 4).removeO() - F * y**2 / 4 - G * y**3 / 12)
    N = eps - e * (P + D * y + K * y**2)
    direct = sp.residue(N / v, y, 0)
    check(direct + 4 * e * D / F + 4 * G * (eps - e * P) / (3 * F**2))
    cubic = f - K * y**4 - c * t**2
    pair = 0
    for sign in (-1, 1):
        root = sign * sp.sqrt(2 * c / F) * t + b * t**2
        poly = cubic.subs(y, root).expand()
        check(poly.coeff(t, 2))
        (shift,) = sp.solve(poly.coeff(t, 3), b)
        check(shift + c * G / (3 * F**2))
        residue = (2 * N / cubic.diff(y)).subs(y, root.subs(b, shift))
        pair += residue.series(t, 0, 1).removeO()
    check(pair - direct)
    # Principal part on an upper semicircle traversed from left to right.
    rho, theta, lead, res = sp.symbols("rho theta lead res", real=True)
    z = rho * sp.exp(sp.I * theta)
    arc = (lead / z**2 + res / z) * sp.diff(z, theta)
    check(sp.integrate(sp.im(sp.expand(arc)), (theta, sp.pi, 0)) + sp.pi * res)
    print("Direct residue = finite pair sum =", direct)


def nled():
    k, L, q, g, r, w, B = sp.symbols("k L q gamma r w beta", nonzero=True)
    R = -sp.sqrt(2) * k * q * L**2 * w / g
    log = sp.log(B * g * r / (sp.sqrt(2) * q))
    geom = r**2 / L**2 - 2 * sp.sqrt(2) * k * q * r / g * log
    potential = sp.sqrt(2) * r / g * (1 - log)
    at = lambda z: z.subs(log, -1 - w).subs(r, R)
    M = -2 * sp.pi * k * q**2 * L**2 * w * (w + 2) / g**2
    P = at(potential)
    check(at(geom.diff(r)))
    check(sp.pi / k * at(geom) - M)
    check(M - sp.pi * q * P)
    check(M.diff(q) / (2 * sp.pi) - P)
    F, G, D = at(geom.diff(r, 2)), at(geom.diff(r, 3)), at(potential.diff(r))
    check(F - 2 * (w + 1) / (L**2 * w))
    check(G - sp.sqrt(2) * g / (k * q * L**4 * w**2))
    check(D + sp.pi / k * F * R / (2 * sp.pi * q))
    check(-4 * D / F + 2 * sp.sqrt(2) * L**2 * w / g)
    check(-4 * G / (3 * F**2) + sp.sqrt(2) * g / (3 * k * q * (1 + w) ** 2))
    print("NLED f2, f3, Phi_r:", *(sp.factor(z) for z in (F, G, D)))


def numerical():
    mp.mp.dps = 90
    pi, s = mp.pi, mp.sqrt(2)
    # kappa = ell = gamma = q = 1
    beta = mp.mpf("1.1")
    w, u = (mp.lambertw(-1 / (mp.e * beta), j) for j in (-1, 0))
    R, peak, Q = -s * w, -s * u, 2 * pi
    m = lambda r: pi * (r * r - 2 * s * r * mp.log(beta * r / s))
    P = lambda r: s * r * (1 - mp.log(beta * r / s))
    M, F, G = m(R), 2 * (w + 1) / w, s / w**2
    A = pi * F
    inner = lambda E: mp.findroot(
        lambda r: m(r) - M + E, (peak / 10, peak), solver="bisect", maxsteps=320
    )
    E = mp.mpf("1e-22")
    i = inner(0)
    assert 0 < inner(E) < i < peak < R and abs(inner(E) - i) < E
    print("Entropy jump:", mp.nstr(4 * pi**2 * (i - R), 16))
    for ratio in (mp.mpf("0.5"), mp.mpf("1.5")):
        d = ratio * R / (2 * M)
        a = (1 / (2 * M) + A * d**2) / P(R)
        x = E / P(R) + a * E**2 / 2
        scale = 1 - x / Q
        roots = [
            mp.findroot(
                lambda r, scale=scale: scale**2 * m(r / scale) - M + E,
                scale * R + sign * d * E,
                df=lambda r, scale=scale: scale * mp.diff(m, r / scale),
                solver="newton",
            )
            for sign in (-1, 1)
        ]
        H = 1 - scale * P(roots[1] / scale) * (1 / P(R) + a * E)
        assert abs((roots[1] - roots[0]) / E - 2 * d) < 100 * E
        assert abs(H / E - A * d * (R / (2 * M) - d)) < 100 * E
        print("d/(R/2M) =", ratio, "  H/E =", mp.nstr(H / E, 16))
    for e in (0, 1 / P(R), mp.mpf("0.2")):
        direct = -4 * e * mp.diff(P, R) / F - 4 * G * (1 - e * P(R)) / (3 * F**2)
        for delta in (mp.mpf("1e-10"), mp.mpf("1e-26")):
            total = 0
            for sign in (-1, 1):
                y0 = sign * mp.sqrt(2 * delta / F) - G * delta / (3 * F**2)
                y = mp.findroot(
                    lambda z, delta=delta: F * z**2 / 2 + G * z**3 / 6 - delta,
                    y0,
                    df=lambda z: F * z + G * z**2 / 2,
                    solver="newton",
                )
                assert abs(y - y0) < 10 * delta ** mp.mpf("1.5")
                total += 2 * (1 - e * P(R + y)) / (F * y + G * y**2 / 2)
            assert abs(total - direct) < 100 * delta
        print("Direct and split:", mp.nstr(direct, 16), mp.nstr(total, 16))


if __name__ == "__main__":
    channels()
    local_poles()
    nled()
    numerical()
