"""First-order running-source BTZ tests. Requires SymPy and mpmath.

The energy differential is assumed to be 2*pi*dM/kappa with no work term.
All powers of the emitted fraction are retained. Units have hbar = 1.
"""

import sympy as sp
from mpmath import mp


def check(lhs, rhs):
    difference = sp.simplify(lhs - rhs)
    if difference != 0:
        raise AssertionError(difference)


def symbolic():
    m, m0, k, ell, a, f0, r = sp.symbols("M M0 kappa ell A F0 r", positive=True)
    # A = N * ell_p.  y = Mf/M0 = 1 - x, with y positive.
    y, x = sp.symbols("y x", positive=True)
    energy, s, z = sp.symbols("E s z", real=True)
    pi, sqrt, log, diff = sp.pi, sp.sqrt, sp.log, sp.diff
    f = sp.Function("F")(m)
    alpha = 2*a*f/(m*ell**2)
    eps = alpha*ell/(2*sqrt(m))
    tb = sqrt(m)/(2*pi*ell)
    rb = ell*sqrt(m)
    rh = rb*(1 + eps*(1-log(sqrt(m))))
    metric = r**2/ell**2 - m + alpha*r*log(r/(sp.E*ell))
    temp = tb*(1+eps)
    for expression in (metric, diff(metric, r)/(4*pi) - temp):
        horizon = expression.subs(r, rh)
        check(horizon.subs(a, 0), 0)
        check(diff(horizon, a).subs(a, 0), 0)

    factor = 1 - 1/(2*z)
    check(factor.subs(z, -sp.S.Half), 2)
    mass = 2*pi*m/k
    entropy = 8*pi**2*rb/k
    check(diff(mass, m), tb*diff(entropy, m))
    q = 4*pi**2*a/k
    density = diff(mass, m)*(1-eps)/tb
    check(density, diff(entropy, m) - q*f/m**2)
    check(1/temp - (1-eps)/tb, eps**2/(tb*(1+eps)))
    check(diff(temp, m), (1+2*eps*(m*diff(f, m)/f-1))/(4*pi*ell*sqrt(m)))

    # Evaluate the constant and power-law correction integrals by primitives.
    constant = sp.integrate(f0/m**2, (m, m0*y, m0))
    check(constant, f0/m0*(1-y)/y)
    primitive = f0/m0*(m/m0)**(s-1)/(s-1)
    check(diff(primitive, m), f0*(m/m0)**s/m**2)
    shape = (1-y**(s-1))/(s-1)
    check(primitive.subs(m, m0) - primitive.subs(m, m0*y), f0/m0*shape)
    check(sp.limit(shape, s, 1), -log(y))
    check(sp.integrate(f0/(m*m0), (m, m0*y, m0)), -f0/m0*log(y))

    # Displaced BTZ area versus the local curvature-dependent NMG Wald term.
    geom = 8*pi**2*rh/k
    check(density - diff(geom, m), q*(2-log(m))*(f-m*diff(f, m))/m**2)
    p = (log(m)-1)/m
    check(diff(p, m), (2-log(m))/m**2)
    check(p.subs(m, 2*sp.E), p.subs(m, 4*sp.E))
    geom_q = (geom-entropy).subs(f, f0)
    check(q*constant - geom_q.subs(m, m0*y) + geom_q.subs(m, m0),
          q*f0*(p.subs(m, m0*y)-p.subs(m, m0)))
    # For the static circular metric the mixed Ricci eigenvalues are u,u,v.
    u = -(diff(metric, r, 2) + diff(metric, r)/r)/2
    v = -diff(metric, r)/r
    wald = 1 + 2*ell**2*(2*u - sp.Rational(3, 4)*(2*u+v))
    check(wald, 2 + alpha*ell**2/r*(log(r/ell)-sp.S.Half))
    local = (4*pi**2/k*rh*wald.subs(r, rh))
    check(local.subs(a, 0), entropy)
    check(diff(local, a).subs(a, 0), diff(q*f/m, a))
    check(diff(entropy+q*f/m, m)-density, q*diff(f, m)/m)

    # At equal E the Einstein fractional loss is twice the NMG one.
    xn = k*energy/(2*pi*m0)
    xe = k*energy/(pi*m0)
    check(xe, 2*xn)
    slope = (-(1-eps)/tb).subs({f: f0}).subs(m, m0)
    for multiplicity, fraction in ((2, xn), (1, xe)):
        mf = m0 - k*energy/(multiplicity*pi)
        check(multiplicity*pi*(m0-mf)/k, energy)
        check(mf, m0*(1-fraction))
        base = multiplicity*4*pi**2*ell*sqrt(m0)/k*(sqrt(1-fraction)-1)
        check(base, sp.Rational(multiplicity, 2)*(entropy.subs(m, mf)-entropy.subs(m, m0)))
        corr = q*f0/m0*(fraction/(1-fraction) if multiplicity == 2 else -log(1-fraction)/2)
        check(diff(base+corr, energy).subs(energy, 0), slope)
    ratio = x/((1-x)*(-log(1-x)))
    check(sp.limit(ratio, x, 0, dir="+"), 1)
    assert sp.limit(ratio, x, 1, dir="-") == sp.oo
    check(diff(-log(1-2*x)-2*x/(1-x), x), 2*x**2/((1-2*x)*(1-x)**2))
    print("Symbolic horizon, charge, entropy, residual, limits and cooling checks passed.")


def numerical():
    mp.dps = 70
    pi, sqrt, log, quad = mp.pi, mp.sqrt, mp.log, mp.quad
    m0, k, ell, a, f0 = map(mp.mpf, ("4", "1.3", "3", "0.008", "0.25"))
    q = 4*pi**2*a/k
    b = 4*pi**2*ell*sqrt(m0)/k
    c = q*f0/m0

    def close(lhs, rhs):
        if not mp.almosteq(lhs, rhs, rel_eps=mp.mpf("1e-56"), abs_eps=mp.mpf("1e-56")):
            raise AssertionError((lhs, rhs))

    def eps(m, source):
        return a*source(m)/(ell*m**mp.mpf("1.5"))

    def integrate(mf, source):
        return -quad(lambda m: (2*pi/k)*(2*pi*ell/sqrt(m))*(1-eps(m, source)), [mf, m0])

    for x in map(mp.mpf, ("0.0001", "0.2", "0.49", "0.8", "0.95")):
        y, mf = 1-x, m0*(1-x)
        classical = 2*b*(sqrt(y)-1)
        for s in map(mp.mpf, ("-0.5", "0", "0.4", "1", "1.75")):
            def source(m):
                return f0*(m/m0)**s

            shape = -log(y) if s == 1 else -mp.expm1((s-1)*log(y))/(s-1)
            close(integrate(mf, source), classical+c*shape)
            if s <= 0:
                assert shape > -log(y)
            assert eps(mf, source) < mp.mpf("0.04")

        def varying(m):
            return f0*mp.exp(1-m/m0)

        def geom(m):
            return 8*pi**2/k*ell*sqrt(m)*(1+eps(m, varying)*(1-log(sqrt(m))))

        residual = integrate(mf, varying) - (geom(mf)-geom(m0))
        close(residual, -q*quad(lambda m: (2-log(m))*varying(m)*(1+m/m0)/m**2, [mf, m0]))
        assert integrate(mf, varying) - classical > c*x/y

    print("70-digit quadrature passed for five powers and an exponential source.")
    print("Constant F, M0=4, kappa=1.3, ell=3, N*ell_p=0.008, F0=0.25")
    fields = ("comparison", "E_NMG", "E_NLED", "x_NMG", "x_NLED", "base_NMG",
              "base_NLED", "corr_NMG", "corr_NLED")
    print(" ".join(f"{name:>12}" for name in fields))
    x = mp.mpf("0.3")
    for same_energy in (False, True):
        xe = 2*x if same_energy else x
        en, ee = 2*pi*m0*x/k, pi*m0*xe/k
        mn, me = m0 - k*en/(2*pi), m0 - k*ee/pi
        close(2*pi*(m0-mn)/k, en)
        close(pi*(m0-me)/k, ee)
        bn, be = 2*b*(sqrt(mn/m0)-1), b*(sqrt(me/m0)-1)
        cn, ce = c*x/(1-x), -c*log(1-xe)/2
        close(integrate(mn, lambda _: f0), bn+cn)
        if same_energy:
            close(en, ee)
            assert bn > be and cn < ce
        else:
            close(en, 2*ee)
            close(bn, 2*be)
            assert cn > 2*ce
        label = "fixed E" if same_energy else "fixed x"
        row = (en, ee, x, xe, bn, be, cn, ce)
        print(f"{label:>12} " + " ".join(f"{mp.nstr(v, 8):>12}" for v in row))
    print("All checks passed.")


if __name__ == "__main__":
    symbolic()
    numerical()
