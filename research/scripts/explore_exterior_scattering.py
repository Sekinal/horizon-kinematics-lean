"""Exact exterior identities and an illustrative finite-radius scattering test.

Run with python3 and SymPy/mpmath. Units in the numerical example are
κ = ℓ = γ_NLED = q = 1. A free lead is attached at a chosen matching radius.
"""

import mpmath as mp
import sympy as sp


def zero(expr):
    reduced = sp.simplify(expr)
    if reduced != 0:
        raise AssertionError(reduced)


def symbolic():
    r, ell, A = sp.symbols("r ell A", positive=True)
    t, theta, m, s, e, M, C = sp.symbols("t theta m s e M C", real=True)
    omega = sp.Symbol("omega")
    f, phi, R = (sp.Function(n)(r) for n in ("f", "Phi", "R"))
    phase = sp.exp(sp.I * (m * theta - omega * t))
    field = phase * R
    metric = sp.diag(-f, 1 / f, r**2)
    volume = sp.sqrt(-metric.det())
    inv = metric.inv()

    def dt(u):
        return sp.diff(u, t) + sp.I * e * phi * u

    kg = (dt(volume * inv[0, 0] * dt(field))
          + sp.diff(volume * inv[1, 1] * sp.diff(field, r), r)
          + sp.diff(volume * inv[2, 2] * sp.diff(field, theta), theta)) / volume - s * field
    shift = omega - e * phi
    radial = sp.diff(r * f * R.diff(r), r) / r + (shift**2 / f - m**2 / r**2 - s) * R
    zero(kg / phase - radial)

    psi = sp.sqrt(r) * R
    dxx = f * sp.diff(f * psi.diff(r), r)
    potential = sp.simplify((dxx + shift**2 * psi - f * sp.sqrt(r) * radial) / psi)
    zero(potential - f * (m**2 / r**2 + s + f.diff(r) / (2*r) - f / (4*r**2)))
    zero(potential.subs(f, 0).doit())
    F = r**2 / ell**2 - M - C * r * sp.log(A*r)
    V = potential.subs(f, F).doit()
    zero(V - F * (s + 3 / (4*ell**2) + (m**2 + M/4) / r**2
                  - C * (sp.log(A*r) + 2) / (4*r)))
    zero(sp.limit(V / r**2, r, sp.oo) - (s + 3 / (4*ell**2)) / ell**2)
    delta = sp.Symbol("Delta")
    zero(delta * (delta - 2) - s * ell**2 - ((delta - 1)**2 - (1 + s * ell**2)))
    print("KG and Liouville residuals vanish. V =", potential)

    x, W, g, k = sp.symbols("x W g k", real=True)
    u, v = (sp.Function(n)(x) for n in ("u", "v"))
    wr = u * v.diff(x) - u.diff(x) * v
    zero(wr.diff(x).subs({u.diff(x, 2): -W*u, v.diff(x, 2): -W*v}))
    # v = conjugate(u) for the current and energy checks.
    zero(((v*u.diff(x) - u*v.diff(x)) / (2*sp.I)).diff(x).subs(
        {u.diff(x, 2): -W*u, v.diff(x, 2): -W*v}))
    zero((v*u.diff(x)).diff(x).subs(u.diff(x, 2), (W + g**2)*u)
         - (v.diff(x)*u.diff(x) + (W + g**2)*v*u))
    a, b = sp.symbols("a b", complex=True)
    free = a * sp.exp(-sp.I*k*x) + b * sp.exp(sp.I*k*x)
    pair = sp.conjugate(free) * free.diff(x)
    zero((pair - sp.conjugate(pair)) / (2*sp.I)
         - k * (b*sp.conjugate(b) - a*sp.conjugate(a)))

    Q, L, J, alpha, L0, Lq, c = sp.symbols("Q L J alpha L0 Lq c", positive=True)
    X = M / (alpha * Q**2)
    rate = -L * X.diff(M) - J * X.diff(Q)
    zero(rate + L / (alpha * Q**2) * (1 - 2*M/Q * J/L))
    threshold = Q / (2*M)
    zero(rate - 2*M*L / (alpha * Q**3) * (J/L - threshold))
    zero(rate.subs({L: L0 + Lq, J: c * Lq})
         - 2*M / (alpha * Q**3) * ((c - threshold)*Lq - threshold*L0))
    print("NLED limit, indicial roots, currents, energy and flux thresholds verified.")


def numerical():
    mp.mp.dps = 45
    beta, R = mp.mpf("1.1"), mp.mpf("2.8")
    A, C = beta / mp.sqrt(2), 2 * mp.sqrt(2)
    M = R**2 - C * R * mp.log(A*R)
    w = mp.lambertw(-1 / (mp.e * beta), -1)
    assert 1 < beta < mp.e / 2 and R > -mp.sqrt(2) * w

    def exterior(r):
        log = mp.log(A*r)
        f = r**2 - M - C*r*log
        fp = 2*r - C*(1 + log)
        # Massless, axisymmetric, unit scalar charge.
        V = f * (fp / (2*r) - f / (4*r**2))
        return f, V, mp.sqrt(2)*r*(1 - log)

    f0, V0, Phi = exterior(R)
    assert mp.almosteq(f0, 0) and mp.almosteq(V0, 0) and Phi > 0
    for j in range(-12, 21):
        r = R + mp.mpf(10)**j
        f, V, _ = exterior(r)
        assert f > 0 and V > 0
    assert abs(V / r**2 - mp.mpf("0.75")) < mp.mpf("1e-16")

    def scatter(omega, steps):
        # Integrate (ψ, dψ/dx) in log(r-R) with midpoint transfer matrices.
        # Each frozen real equation has a unit-determinant propagator.
        kH = omega - Phi
        z, slope = mp.mpc(1), -mp.j*kH
        lo, hi = mp.log(mp.mpf("1e-8")), mp.log(mp.mpf("1.4"))
        h = (hi - lo) / steps
        # Symmetric fourth-order composition of the midpoint steps.
        weight = 1 / (2 - mp.root(2, 3))
        y = lo
        for _ in range(steps):
            for step in (weight*h, (1 - 2*weight)*h, weight*h):
                dr = mp.exp(y + step/2)
                f, V, potential = exterior(R + dr)
                dx = dr * step / f
                W = (omega - potential)**2 - V
                angle = mp.sqrt(W) * dx
                a, b = mp.cos(angle), dx * mp.sinc(angle)
                z, slope = a*z + b*slope, a*slope - W*b*z
                y += step
        # Match to a free lead with k = omega, choosing x = 0 at the join.
        incoming = (z + mp.j*slope/omega)/2
        outgoing = (z - mp.j*slope/omega)/2
        reflect, transmit = abs(outgoing/incoming)**2, abs(1/incoming)**2
        grey = kH / omega * transmit
        assert abs(reflect + grey - 1) < mp.mpf("1e-35")
        return reflect, grey

    print("Free lead at r = 4.2, unit charge, m = s = 0")
    for factor in (mp.mpf("0.5"), mp.mpf(1), mp.mpf("1.5")):
        coarse, _ = scatter(Phi * factor, 600)
        reflect, grey = scatter(Phi * factor, 1200)
        print("resolution change", mp.nstr(abs(coarse - reflect), 3))
        assert abs(coarse - reflect) < mp.mpf("0.00005")
        if factor == 1:
            assert mp.almosteq(reflect, 1) and grey == 0
        else:
            assert (reflect - 1) * (1 - factor) > 0
        print(f"ω/Φ+ = {float(factor):.1f}   |R|² = {float(reflect):.6f}   Γ = {float(grey):.6f}")


if __name__ == "__main__":
    symbolic()
    numerical()
