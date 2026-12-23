"""Rotating and evolving logarithmic NLED-BTZ horizons. Run with SymPy and mpmath."""

import mpmath as mp
import sympy as sp


def check(expr):
    residual = sp.simplify(expr)
    if residual != 0:
        raise AssertionError(residual)


def geometry():
    """Check the mixed Einstein equations for arbitrary static lapse f."""
    t, r, phi, j, q = sp.symbols("t r phi J q", real=True)
    coords = (t, r, phi)
    f = sp.Function("f")(r)
    omega = j / (2 * r**2)
    g = sp.Matrix([[-f, 0, -j / 2], [0, 1 / (f + r**2 * omega**2), 0],
                   [-j / 2, 0, r**2]])
    check(g.det() + r**2)
    inv = g.inv().applyfunc(sp.factor)
    # P_rt = -q/r, consistently with H_P P_rt = F_rt in NLEDBTZ.
    P = sp.Matrix([[0, q/r, 0], [-q/r, 0, 0], [0, 0, 0]])
    raised = (inv * P * inv).applyfunc(sp.factor)
    check(sum(P.multiply_elementwise(raised))/4 + q**2/(2*r**2))
    current = sp.Matrix([sp.diff(r*raised[1, i], r)/r for i in range(3)])
    assert current.applyfunc(sp.factor) == sp.Matrix([0, 0, -q*j/r**4])
    assert P * current == sp.zeros(3, 1)
    # Generalized CS term with auxiliary scalars t and -q Omega, unit coupling.
    check(-sp.diff(-q*omega, r)/r - current[2])
    indices = range(3)
    gamma = [[[sp.factor(sum(inv[a, d] * (
        g[d, b].diff(coords[c]) + g[d, c].diff(coords[b]) - g[b, c].diff(coords[d])
    ) for d in indices)/2) for c in indices] for b in indices] for a in indices]
    ric = sp.Matrix(3, 3, lambda i, k: sum(
        gamma[a][i][k].diff(coords[a]) - gamma[a][i][a].diff(coords[k]) +
        sum(gamma[a][a][b]*gamma[b][i][k] - gamma[a][k][b]*gamma[b][i][a]
            for b in indices) for a in indices))
    mixed = (inv * ric).applyfunc(sp.factor)
    einstein = mixed - sp.eye(3)*mixed.trace()/2
    radial, angular = f.diff(r)/(2*r), f.diff(r, 2)/2
    projector = raised * P.T / (-q**2/r**2)
    for entry in einstein - angular*sp.eye(3) - (radial-angular)*projector:
        check(entry)
    print("Geometry: mixed Einstein tensor, displacement invariant and CS current verified.")


def symbolic():
    r, q, k, ell, beta, gamma, lam = sp.symbols("r q k ell beta gamma lambda", positive=True)
    j, M, v, y = sp.symbols("J M v y", real=True)
    pi, s2 = sp.pi, sp.sqrt(2)
    logarg = beta*gamma*r/(s2*q)
    f = r**2/ell**2 - 2*s2*k*q*r/gamma*sp.log(logarg)
    lapse = f - M + j**2/(4*r**2)
    mass = pi/k*(f + j**2/(4*r**2))
    S, Q, L = 4*pi**2*r/k, 2*pi*q, pi*j/k
    temp, omega = lapse.diff(r)/(4*pi), j/(2*r**2)
    potential = s2*r/gamma*(1-sp.log(logarg))
    check(lapse - k/pi*(mass - pi*M/k))
    for a, b, c in [(r, S, temp), (q, Q, potential), (j, L, omega)]:
        check(mass.diff(a)/b.diff(a) - c)
    check(mass.subs({r: lam*r, q: lam*q, j: lam**2*j}, simultaneous=True) - lam**2*mass)
    check(2*mass - temp*S - potential*Q - 2*omega*L)
    check(sp.limit(mass.subs(j, 0), r, 0, dir="+"))
    check(sp.limit(r**2*mass, r, 0, dir="+") - pi*j**2/(4*k))
    a = s2*k*q*ell**2/gamma
    H = 2*r**3*f.diff(r)
    G = 3*f.diff(r) + 2*(r-a)/ell**2
    check(H.diff(r) - 2*r**2*G)
    check(G.diff(r) - (8*r-6*a)/(ell**2*r))
    check(H - j**2 - 2*r**3*lapse.diff(r))
    check(H - 4*r**3*(a-r)/(3*ell**2) - 2*r**3*G/3)
    print("First law, J_phys = pi J/k, Smarr weights (1,1,2), barrier and fold verified.")

    R, z, m = (sp.Function(name)(v) for name in ("R", "z", "m"))
    F = f.subs(q, z) - k*m/pi
    kap = F.diff(r).subs(r, R)/2
    T = kap/(2*pi)
    flux = -m.diff(v) + potential.subs({q: z, r: R})*2*pi*z.diff(v)
    check(F.diff(v).subs(r, R) - k*flux/pi)
    check(F.subs(r, R).diff(v) - k/pi*(flux + T*4*pi**2/k*R.diff(v)))
    speed = (F.subs(r, R+y) - F.subs(r, R))/2 - R.diff(v)
    check(speed.subs(y, 0) + R.diff(v))
    check(speed.diff(y).subs(y, 0) - kap)
    check(speed.diff(y, 2).subs(y, 0)/2 - (R-a.subs(q, z))/(2*ell**2*R))
    # Non-affine radial geodesic acceleration, with tangent (1,F/2).
    check(F.diff(v)/2 + F*F.diff(r)/4 + (F*F.diff(r)-F.diff(v))/2
          - F*F.diff(r)/2 - F.diff(r)/2*(F/2))
    print("Dynamic flux, null acceleration and comoving Taylor coefficients verified.")



def numerical():
    """Use k = ell = gamma = q_initial = 1 and beta = 6/5."""
    mp.mp.dps = 65
    pi, a, B = mp.pi, mp.sqrt(2), mp.mpf(6)/5

    def close(x, y):
        if abs(x-y) > mp.mpf("1e-50") * max(1, abs(x), abs(y)):
            raise AssertionError((x, y))

    def root(f, l, h):
        assert f(l)*f(h) < 0
        x = mp.findroot(f, (l, h), solver="bisect", maxsteps=250, tol=mp.mpf("1e-60"))
        close(f(x), 0)
        return x

    def mass(r, j, q=1):
        return pi*(r**2 - 2*a*q*r*mp.log(B*r/(a*q)) + j**2/(4*r**2))

    def profile(r):
        return 4*r**3*(r-a*(1+mp.log(B*r/a))) if r else mp.mpf(0)

    left, right = [-a*mp.lambertw(-1/(mp.e*B), branch) for branch in (0, -1)]
    x = -3*mp.lambertw(-4*mp.exp(-mp.mpf(4)/3)/(3*B))/4
    c = a*x
    jc = 2*a**2*mp.sqrt(x**3*(1-x)/3)
    assert 0 < c < left < a < right
    close(profile(c), jc**2)
    close(mp.diff(profile, c), 0)
    assert mp.diff(profile, c, 2) < 0
    # Independently solve both fold equations in dimensional variables.
    rc, spin = mp.findroot((lambda r, j: mp.diff(lambda s: mass(s, j), r),
                            lambda r, j: mp.diff(lambda s: mass(s, j), r, 2)),
                           (mp.mpf(".45"), mp.mpf(".35")))
    close(rc, c)
    close(spin, jc)
    print("Fold radius and |J_crit|:", mp.nstr([rc, spin], 26))
    for factor in [mp.mpf(".5"), mp.mpf("1.5")]:
        j = factor*jc
        brackets = [(0, c), (c, left)] if factor < 1 else []
        brackets.append((right, 8))
        points = [root(lambda t: profile(t)-j**2, l, h) for l, h in brackets]
        values = [mass(t, j) for t in points]
        for t in points:
            close(mp.diff(lambda s: mass(s, j), t), 0)
        level = (max(values[0], values[2])+values[1])/2 if factor < 1 else values[0]+1
        edges = [mp.mpf("1e-5"), *points, mp.mpf(8)]
        roots = [root(lambda t: mass(t, j)-level, l, h) for l, h in zip(edges, edges[1:])]
        assert len(roots) == (4 if factor < 1 else 2)
        print(f"|J|/Jcrit = {factor}, stationary radii {mp.nstr(points, 14)}")
        print("  critical masses", mp.nstr(values, 14))
        print("  mass", mp.nstr(level, 14), "roots", mp.nstr(roots, 14))

    def integrand(s, bend, dynamic):
        R = 4-s/10
        q = 1-s/1000 + bend*s*(1-s)/2000
        j = 0 if dynamic else (20-s)/100 + bend*s*(1-s)/200
        m = lambda t: mass(4-t/10, 0 if dynamic else (20-t)/100 + bend*t*(1-t)/200,
                           1-t/1000 + bend*t*(1-t)/2000)
        lum = -mp.diff(m, s)
        charge_loss = 2*pi*(1/mp.mpf(1000)-bend*(1-2*s)/2000)
        spin_loss = 0 if dynamic else pi*(mp.mpf(".01")-bend*(1-2*s)/200)
        potential = a*R*(1-mp.log(B*R/(a*q)))
        T = (2*R-2*a*q*(1+mp.log(B*R/(a*q)))-j**2/(2*R**3))/(4*pi)
        flux = lum-potential*charge_loss-j*spin_loss/(2*R**2)
        assert min(lum, T, flux) > 0
        return flux/T

    for bend in (0, 1):
        action = mp.quad(lambda s: integrand(s, bend, False), [0, 1])/2
        close(action, 2*pi**2/10)
    integral = mp.quad(lambda s: integrand(s, 1, True), [0, 1])
    close(integral, 4*pi**2/10)
    print("Two rotating paths, Im I =", mp.nstr(action, 18))
    print("Vaidya path, -Delta S =", mp.nstr(integral, 18))


if __name__ == "__main__":
    geometry()
    symbolic()
    numerical()
