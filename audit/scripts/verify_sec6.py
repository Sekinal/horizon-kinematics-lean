# /// script
# requires-python = ">=3.10"
# dependencies = ["sympy==1.14.0", "mpmath==1.3.0"]
# ///
"""Audit arXiv:2611.23376v1 §6. Run with uv run audit/scripts/verify_sec6.py.

F denotes the positive scalar source amplitude at the seed mass. For (6.7)
M is M_0, and neither F nor alpha is updated as energy is extracted.
"""
import mpmath as mp
import sympy as s
from sympy import E as e, Rational, diff, log, pi, sqrt

r, ell, M, k, a, N, lp, F, w = s.symbols(
    "r ell M kappa alpha N ell_p F omega", positive=True
)
alpha = 2*N*lp*F/(M*ell**2)
f = r**2/ell**2 - M + a*r*log(r/(e*ell))
rb = ell*sqrt(M)
tb = sqrt(M)/(2*pi*ell)
eps = a*ell/(2*sqrt(M))


def check(label, ok):
    if not ok:
        raise AssertionError(label)
    print("PASS", label)


def equal(label, lhs, rhs):
    # Expand logs only where SymPy can establish the argument conditions.
    residual = s.factor(s.expand_log(s.cancel(lhs - rhs)))
    if residual != 0:
        raise AssertionError(f"{label} residual = {residual}")
    print("PASS", label)


def nmg():
    """Check the linearized field equations of arXiv:2404.10127, (3)-(4),(14)-(15)."""
    def d(g):
        return diff(g, r)

    def box(g):
        return d(r*f*d(g))/r

    # Mixed Ricci eigenvalues (A,A,B). For the tensor Laplacian the
    # r and phi entries also have connection terms of opposite signs.
    A = -(d(d(f)) + d(f)/r)/2
    B = -d(f)/r
    R = 2*A + B
    mix = 2*f*(A-B)/r**2
    components = [
        ("tt", A, box(A), d(f)*d(R)/2, 1),
        ("rr", A, box(A)-mix, f*d(d(R))+d(f)*d(R)/2, 1),
        ("phi", B, box(B)+mix, f*d(R)/r, -2),
    ]
    for name, p, lap, hess, weight in components:
        K = (2*lap - (hess+box(R))/2 - 8*p**2 + 9*R*p/2
             + (24*(2*A**2+B**2)-13*R**2)/8)
        # lambda = m_g^2 = -1/(2 ell^2)
        lhs = p - R/2 - 1/(2*ell**2) + ell**2*K
        equal(f"(6.1) {name} BTZ vacuum", lhs.subs(a, 0), 0)
        equal(f"(6.2) {name} first-order source", alpha*diff(lhs, a).subs(a, 0),
              weight*N*lp*F/r**3)
    check("(6.2) alpha positive", alpha.is_positive)

    # Differentiate the curvature Lagrangian w.r.t. one mixed Ricci
    # eigenvalue at fixed metric, then evaluate on locally AdS3 BTZ.
    x, y, z, m2 = s.symbols("x y z m_g_sq", real=True, nonzero=True)
    L = x+y+z - (x*x+y*y+z*z - Rational(3, 8)*(x+y+z)**2)/m2
    factor = diff(L, x).subs({i: -2/ell**2 for i in (x, y, z)})
    equal("Footnote 2 Wald multiplier", factor, 1-1/(2*m2*ell**2))
    equal("Footnote 2 special point", factor.subs(m2, -1/(2*ell**2)), 2)


def geometry():
    # Match the r log r coefficient and the reference scale separately.
    u, beta = -a/(2*sqrt(2)*k), -a/(2*e*k*ell)  # u = q/gamma
    check("(6.3) both signs negative", u.is_negative and beta.is_negative)
    reality = s.cancel(beta/u)
    equal("(6.3) beta gamma/q", reality, sqrt(2)/(e*ell))
    check("(6.3) real logarithm", reality.is_positive)
    f42 = r**2/ell**2 - M - 2*sqrt(2)*k*u*r*log(beta*r/(sqrt(2)*u))
    equal("(6.1)-(6.3) matched metric", f42, f)
    equal("(6.4) epsilon normalization", eps.subs(a, alpha), N*lp*F/(ell*M**Rational(3, 2)))
    slope = diff(f, r)
    base = {r: rb, a: 0}
    equal("(6.4) seed root", f.subs(base), 0)
    equal("(6.5) seed temperature", slope.subs(base)/(4*pi), tb)
    # Implicit derivative, computed without using the claimed displacement.
    dr = s.expand_log(-diff(f, a).subs(base)/slope.subs(base))
    equal("(6.4) relative shift including 1/2", a*dr/rb, eps*(1-log(M)/2))
    equal("(6.4) threshold at exp(2)", f.subs(r, rb).subs(M, e**2), 0)
    t = s.symbols("t", positive=True)
    check("(6.4) shrink above threshold", s.simplify(dr.subs(M, s.exp(2+t))).is_negative)
    check("(6.4) grow below threshold", s.simplify(dr.subs(M, s.exp(2-t))).is_positive)
    equal("(6.5) radial derivative", slope, 2*r/ell**2 + a*log(r/ell))
    dslope = (diff(slope, a)+dr*diff(slope, r)).subs(base)
    equal("(6.5) log cancellation", dslope, 1)
    dT = dslope/(4*pi)
    equal("(6.5) relative temperature shift", a*dT/tb, eps)
    # Differentiate log R_sc - log R_B, with R = exp(-omega/T).
    ratio = w/tb - w/(tb+a*dT)
    equal("(6.6) zeroth order", ratio.subs(a, 0), 0)
    equal("(6.6) leading log ratio", alpha*diff(ratio, a).subs(a, 0), 2*pi*N*lp*F*w/M**2)
    return dr, dT


def entropy(dr, dT):
    y, energy = s.symbols("y energy", positive=True)  # y = M_f/M_0
    c = k/pi
    area = 4*pi**2/k
    mf = M-c*energy
    equal("(6.7) physical mass loss", pi*(M-mf)/k, energy)
    r1 = rb+a*dr
    delta = area*(r1.subs(M, M*y)-r1)
    equal("(6.7) log sqrt difference", log(sqrt(M*y))-log(sqrt(M)), log(y)/2)
    equal("(6.7) coefficient before matching", diff(delta, a), -pi**2*ell**2*log(y)/k)
    btz = area*rb*(sqrt(y)-1)
    correction = -2*pi**2*N*lp*F*log(y)/(k*M)
    equal("(6.7) endpoint subtraction", delta.subs(a, alpha), btz+correction)
    # y = exp(-t), t>0 parametrizes the full open physical interval.
    t = s.Symbol("t", positive=True)
    check("(6.7) log correction positive", correction.subs(y, s.exp(-t)).is_positive)
    result = (btz+correction).subs(y, mf/M)
    equal("(6.7) zero energy", result.subs(energy, 0), 0)
    neg_invT = -1/tb + a*dT/tb**2
    equal("(6.7) first law for every fixed final mass",
          diff(result, energy), neg_invT.subs(M, mf).subs(a, alpha))
    equal("(6.7) small-energy slope", diff(result, energy).subs(energy, 0),
          -(1-eps.subs(a, alpha))/tb)

    # Exact fixed-alpha NLED identities. On the root f=0 the slope
    # equals a sum of positive terms, independently of log(r/ell).
    p, h = diff(f, r), diff(f, r, 2)
    equal("(6.7) on-shell slope", p-f/r, a+M/r+r/ell**2)
    equal("(6.7) excess slope over BTZ", p-f/r-4*pi*tb, a+(r-rb)**2/(r*ell**2))
    equal("(6.7) curvature", h, 2/ell**2+a/r)
    check("(6.7) strict convexity", h.is_positive)
    velocity = -c/p
    dtemp = diff(p/(4*pi), r)*velocity
    equal("(6.7) exact cooling rate", dtemp, -c*h/(4*pi*p))
    equal("(6.7) entropy slope", area*velocity, -4*pi/p)
    equal("(6.7) entropy curvature", area*diff(velocity, r)*velocity, -4*k*h/p**3)
    # Independent finite-difference certificate of strict tangent bound.
    rf = s.Symbol("rf", positive=True)
    gap = f.subs(r, rf)-f-p*(rf-r)
    equal("(6.7) convex tangent gap", gap, (rf-r)**2/ell**2+a*rf*(r/rf-1-log(r/rf)))


def numerics():
    """Solve the unexpanded metric by bisection and differentiate numerically."""
    mp.mp.dps = 80
    L, K, omega = map(mp.mpf, ("1.7", "0.83", "0.69"))
    P = mp.pi

    def solve(m, a0):
        def metric(x):
            return (x/L)**2 - m + a0*x*mp.log(x/(mp.e*L))

        lo, hi = 0, L*(mp.sqrt(m)+mp.e)
        for _ in range(270):
            mid = (lo+hi)/2
            if metric(mid) > 0:
                hi = mid
            else:
                lo = mid
        if abs(metric(mid)) > mp.mpf("1e-72"):
            raise AssertionError("root residual")
        return mid, mp.diff(metric, mid)/(4*P)

    def trial(m, eta, fraction):
        b = L*mp.sqrt(m)
        T = mp.sqrt(m)/(2*P*L)
        a0 = 2*mp.sqrt(m)*eta/L
        ri, ti = solve(m, a0)
        rf, tf = solve(m*(1-fraction), a0)
        Eout = P*m*fraction/K
        ds = 4*P**2*(rf-ri)/K
        if not (0 < tf < ti and ti > T and rf < ri and ds < -Eout/ti):
            raise AssertionError(f"exact cooling or bound at {m}, {eta}, {fraction}")
        if m == mp.e**2:
            if abs(ri-b) > mp.mpf("1e-72"):
                raise AssertionError("threshold")
        elif (b-ri)*(m-mp.e**2) <= 0:
            raise AssertionError("radius sign")
        logratio = mp.log(mp.exp(-omega/ti)/mp.exp(-omega/T))
        return (ri/b-1-eta*(1-mp.log(m)/2), ti/T-1-eta,
                logratio*T/omega-eta,
                ds*K/(4*P**2*b) - (mp.sqrt(1-fraction)-1-eta*mp.log1p(-fraction)/2))

    cases = 0
    for m in (mp.mpf("0.04"), mp.mpf(1), mp.e**2, mp.mpf(25)):
        for eta in map(mp.mpf, ("1e-6", "0.03", "1.2")):
            for x in map(mp.mpf, ("1e-8", "0.37", "0.99999999")):
                trial(m, eta, x)
                cases += 1
    check(f"{cases} exact NLED cases including the threshold and near depletion", cases == 36)
    # Test the order only at fixed mass and energy, within the expansion regime.
    errors = [trial(mp.mpf(25), mp.mpf(z), mp.mpf("0.37")) for z in ("1e-6", "5e-7")]
    for eq, x, y in zip(range(4, 8), *errors):
        ratio = abs(x/y)
        check(f"(6.{eq}) residual ratio on halving epsilon = {mp.nstr(ratio, 10)}",
              abs(ratio-4) < mp.mpf("0.001") and abs(x) < mp.mpf("1e-10"))


if __name__ == "__main__":
    nmg()
    entropy(*geometry())
    numerics()
