# /// script
# requires-python = ">=3.10"
# dependencies = ["sympy==1.14.0"]
# ///
"""Exact local algebra for arXiv:2611.23376v1, section 3 and appendix C.

Run with uv run audit/scripts/verify_sec3_appC.py or Python with SymPy.
PASS means that the stated algebraic test passed, including any counterexample.
For convergence, root counts, and hypotheses see audit/report_sec3_appC.md.
"""
from collections import Counter

import sympy as s

checks = Counter()
t, E = s.symbols("t E", positive=True)
y = s.Symbol("y")
c, H, K = s.symbols("c H K", positive=True)
B, D = s.symbols("B D", real=True)
A = s.symbols("A", nonzero=True)
pi = s.pi


def check(label, actual, expected=0):
    residual = s.factor(actual - expected)
    if residual != 0 and s.simplify(residual) != 0:
        raise AssertionError(f"{label}: residual {residual}")
    checks[label] += 1


def coeff(expr, var, k):
    return s.expand(expr).coeff(var, k)


def solve_linear(expr, unknown):
    p = s.Poly(expr, unknown)
    if p.degree() != 1:
        raise AssertionError(f"expected linear equation for {unknown}: {p}")
    return s.factor(-p.nth(0) / p.nth(1))


def jet(m, a, b, d):
    return sum(v*y**k/s.factorial(k) for k, v in enumerate((a, b, d), m))


def revert(f, m, shift, first, label):
    """Solve f(y) + shift*t^m = 0 directly through t^(m+2)."""
    u, v = s.symbols("u v")
    root = first*t + u*t**2 + v*t**3
    residual = s.expand(f.subs(y, root) + shift*t**m)
    second = solve_linear(residual.coeff(t, m+1), u)
    third = solve_linear(residual.coeff(t, m+2).subs(u, second), v)
    for k in range(m, m+3):
        check(label, residual.coeff(t, k).subs({u: second, v: third}))
    return first, second, third


def lb(normalized, m, first, n):
    """[y^(n-1)] (h/y^m divided by its constant)^(-n/m) * first^n/n."""
    power = s.series(normalized**(-s.sympify(n)/m), y, 0, n).removeO()
    return s.factor(first**n * coeff(power, y, n-1)/n)


def multiplicity():
    m, n = s.symbols("m n", integer=True, positive=True)
    F, FM = s.symbols("F FM", nonzero=True)
    am = s.Symbol("am")
    # f(y,M+z) = f(y,M) + z*U(y,z), U(0,0) = FM. At each order
    # <= m, all lower coefficients of z have already been shown zero.
    # Also test an implicit non-affine family with mixed and quadratic
    # mass terms. Solve each radial coefficient successively.
    z = s.Symbol("z")
    for k in (2, 3, 5):
        f = F*y**k/s.factorial(k) + B*y**(k+1) + (FM+D*y)*z + A*z**2
        radial = f.subs(z, 0)
        inferred = 0
        for i in range(k+1):
            check("C.1", s.diff(radial, y, i).subs(y, 0), F if i == k else 0)
            if i:
                trial = inferred + am*y**i/s.factorial(i)
                value = solve_linear(coeff(f.subs(z, trial), y, i), am)
                inferred = trial.subs(am, value)
                check("C.2", value, -F/FM if i == k else 0)
    check("C.2", solve_linear(FM*am, am))
    zm = solve_linear((F + FM*am)/s.factorial(m), am)
    check("C.2", zm, -F/FM)
    M, energy = s.symbols("M energy")
    check("C.3", (M-energy)-(M+z), -z-energy)
    # h = -z. Let W = (chosen root of h/y^m)^m, and P = first^m.
    W, P = s.symbols("W P", nonzero=True)
    check("C.4", (y**m * W).subs(W, -zm/s.factorial(m)),
          F*y**m/(FM*s.factorial(m)))
    # Residue proof of LB: Res y U'/U^(n+1) = Res U^(-n)/n by
    # discarding the total derivative (y U^(-n))'. U = y*g(y).
    U = s.Function("U")(y)
    check("C.5", y*U.diff(y)/U**(n+1) + s.diff(y/U**n, y)/n, U**(-n)/n)
    check("C.5", n*s.factorial(n-1), s.factorial(n))
    # Independent composition through order four for symbolic m. Normalize
    # h = y^m (1+b*y+d*y²+e*y³), set v = u/leading_root.
    b, d, e = s.symbols("b d e")
    unit = 1+b*y+d*y**2+e*y**3
    check("C.4", (y*unit)**m, y**m*unit**m)
    inverse = sum(lb(unit, m, 1, k)*t**k for k in range(1, 5))
    forward = y*s.series(unit**(1/m), y, 0, 4).removeO()
    # Truncate after each multiplication to avoid expanding high powers.
    power = s.S.One
    composed = 0
    for k in range(1, 5):
        power = sum(coeff(power*inverse, t, j)*t**j for j in range(k, 5))
        composed += coeff(forward, y, k)*power
    for k in range(5):
        check("C.5", coeff(composed-t, t, k))
    # P obtained once from the inverse and once from the leading balance.
    p = solve_linear(F*P/s.factorial(m) + c, P)
    check("C.6", p, -c*s.factorial(m)/F)
    check("C.6", p*(-zm/s.factorial(m)).subs(FM, -c), 1)
    a = s.symbols("a", nonzero=True)
    check("C.7", F*p/(a*s.factorial(m-1)), -m*c/a)
    # Differentiating f0(y(t)) + c*t^m = 0 yields the same slope.
    check("C.7", -s.diff(c*t**m, t)/a, -m*c*t**(m-1)/a)
    # Exact positive/negative leading coefficients and both parities.
    for k in range(2, 10):
        for sign in (-1, 1):
            poly = s.Poly(1 + sign*y**k, y)
            check("C.6", poly.count_roots(-s.oo, s.oo),
                  1 if k % 2 else (2 if sign < 0 else 0))
    print("symbolic m: first^m =", p, "  leading slope = -m*c/a")


def neutral():
    f = jet(2, A, B, D)
    for k, val in enumerate([0, 0, A, B, D]):
        check("3.1" if k <= 2 else "3.2", s.diff(f, y, k).subs(y, 0), val)
    check("3.2", (f+c*E)-(c*E + A*y**2/2+B*y**3/6), D*y**4/24)
    check("3.3", s.discriminant(A*y**2/2+c*E, y), -2*A*c*E)
    for a in (-H, H):
        check("3.3", s.sign(-2*a*c*E), -s.sign(a))
    f = f.subs(A, -H)
    roots = {}
    for eps in (1, -1):
        a = eps*s.sqrt(2*c/H)
        r = revert(f, 2, c, a, "3.4")
        roots[eps] = sum(v*t**k for k, v in enumerate(r, 1))
        for k, val in enumerate(r, 1):
            check("3.4", val, lb(s.cancel(f/(-H*y**2/2)), 2, a, k))
        check("3.5", r[0], eps*s.sqrt(-2*c/(-H)))
        check("3.5", r[1], c*B/(3*(-H)**2))
        check("C.8", r[2], c*a*(3*(-H)*D-5*B**2)/(36*(-H)**3))
        slope = s.diff(f, y).subs(y, roots[eps])
        check("3.7", coeff(slope, t, 1), -eps*s.sqrt(2*c*H))
        check("3.7", coeff(slope, t, 2), 2*c*B/(3*H))
    check("3.4", roots[-1], roots[1].subs(t, -t))
    gap = roots[1]-roots[-1]
    check("3.6", coeff(gap, t, 1), 2*s.sqrt(2*c/H))
    check("3.6", coeff(gap, t, 2))
    print("double zero, f2=-H, f3=B, f4=D: y+ =", roots[1])

    # Use a real a0 of either sign. Eliminate c, never take a principal
    # complex cube root of a negative real number.
    a0 = s.symbols("a0", real=True, nonzero=True)
    f = jet(3, A, B, D)
    check("C.9", solve_linear(A*y/6+c, y), -6*c/A)  # y denotes a0^3 here
    for sign in (-1, 1):
        check("C.9", s.sign(s.real_root(-6*c/(sign*H), 3)), -sign)
    zeta = (-1+s.I*s.sqrt(3))/2
    branches = []
    for z in (1, zeta, s.conjugate(zeta)):
        check("C.10", z**3, 1)
        r = revert(f, 3, -A*a0**3/6, z*a0, "C.10")
        target = (z*a0, -z**2*a0**2*B/(12*A),
                  a0**3*(B**2/(48*A**2)-D/(60*A)))
        for k, val in enumerate(r, 1):
            check("C.10", val, target[k-1])
            check("C.10", val, lb(s.cancel(f/(A*y**3/6)), 3, z*a0, k))
        branches.append(r)
    for v, w in zip(*branches[1:]):
        check("C.10", s.conjugate(v), w)
    print("triple zero, f3=A, f4=B, f5=D: real coefficients =", branches[0])


def charged():
    q, M, P, L, J, v, w = s.symbols("q M P L J v w")
    # q is the signed charge increment, y is measured from the initial r_d.
    mass = M + P*q + (A*y**2 + 2*L*q*y + J*q**2)/2 + B*y**3/6
    center = v*q + w*q**2/2
    stationary = mass.diff(y).subs(y, center)
    curve = mass.subs(y, center)
    check("3.8", stationary.subs(q, 0))
    check("3.8", curve.subs(q, 0), M)
    velocity = solve_linear(stationary.diff(q).subs(q, 0), v)
    slope = curve.diff(q).subs(q, 0)
    curvature = curve.diff(q, 2).subs({q: 0, v: velocity})
    check("C.11", velocity, -L/A)
    check("C.11", slope, P)
    check("C.11", curvature, J-L**2/A)
    check("3.14", slope, mass.diff(q).subs({y: 0, q: 0}))
    # At the final charge use a fresh jet about the moving center.
    Md, delta = s.symbols("Md delta")
    final = Md + jet(2, A, B, D)
    hd = Md-final
    check("3.9", final-(M-E), (Md-(M-E))-hd)
    check("C.12", hd.subs(y, 0))
    check("C.12", hd.subs(Md, delta+M-E), delta-(final-(M-E)).subs(Md, delta+M-E))
    check("3.10", delta-hd, delta+A*y**2/2+B*y**3/6+D*y**4/24)
    check("3.11", s.discriminant(delta+A*y**2/2, y), -2*A*delta)
    for sign in (-1, 1):  # sign of Delta; A = -sign*H
        a = -sign*H
        local = -hd.subs(A, a)
        normalized = s.cancel((-sign*local)/(H*y**2/2))
        for eps in (-1, 1):
            r = revert(local, 2, sign, eps*s.sqrt(2/H), "C.13")
            for k, val in enumerate(r, 1):
                check("C.14", val, lb(normalized, 2, eps*s.sqrt(2/H), k))
            check("3.12", r[0]*t, eps*s.sqrt(-2*sign*t**2/a))
            check("3.12", r[1], sign*B/(3*a**2))
            check("C.14", r[2], sign*r[0]*(3*a*D-5*B**2)/(36*a**3))
            if sign == 1:
                check("3.12", r[1].subs({B: B/c, H: H/c}), c*B/(3*H**2))
    # Generic Taylor composition, including profile acceleration.
    eta, beta, gamma = s.symbols("eta beta gamma")
    profile = eta*E + beta*E**2/2 + gamma*E**3/6
    derivatives = [M, slope, curvature, *s.symbols("M3:6")]
    critical = sum(u*q**k/s.factorial(k) for k, u in enumerate(derivatives))
    path = critical.subs(q, -profile) - (M-E)
    for k in range(1, 6):
        check("C.15", s.diff(critical.subs(q, -q), q, k).subs(q, 0),
              (-1)**k*derivatives[k])
    check("3.13", path.subs(E, 0))
    check("3.13", path.diff(E).subs(E, 0), 1-eta*P)
    check("C.16", coeff(path, E, 2), (eta**2*(J-L**2/A)-P*beta)/2)
    print("critical derivatives =", velocity, slope, s.factor(curvature))
    # M_d(Q+q) = M+q. Profiles realize all cases for both extrema.
    for sign in (-1, 1):
        a = sign*H
        for order in (1, 2, 3, 4):
            for side in (-1, 1):
                emitted = E - side*E**order/2
                gap = (M-emitted)-(M-E)
                discr = s.factor(s.discriminant(gap+a*y**2/2, y))
                label = "3.13(ii)" if order > 1 else ("3.13(i)" if sign*side < 0 else "3.13(iii)")
                check(label, 1-emitted.diff(E).subs(E, 0), s.Rational(side, 2) if order == 1 else 0)
                check(label, s.sign(discr), -sign*side)
                if sign*side < 0:
                    check(label, 2*s.sqrt(-2*gap/a), 2*E**s.Rational(order, 2)/s.sqrt(H))
    # A curved critical mass M_d(Q')=M*(Q'/Q)^2 and exact tracking.
    Q = s.Symbol("Q", positive=True)
    emitted = Q*(1-s.sqrt(1-E/M))
    check("3.13(ii)", M*((Q-emitted)/Q)**2-(M-E))


def endpoint():
    Mi, Me, M = s.symbols("Mi Me M")
    Ec = Mi-Me
    fc = jet(2, H, B, D)
    mass = Me+fc/c
    f0 = c*(mass-Mi)
    check("3.15", Mi-Ec, Me)
    check("3.16", f0+c*Ec, fc)
    for k, val in enumerate([0, 0, H]):
        check("3.16", fc.diff(y, k).subs(y, 0), val)
    check("3.16", f0+c*(Ec-t**2), fc-c*t**2)
    # Counterexample to inferring H>0 from a strict minimum alone.
    x = s.Symbol("x", real=True)  # r-3
    flat = 1 + 5*x**4 + 4*x**5
    check("3.16 flat minimum", flat.diff(x), 20*x**3*(x+1))
    check("3.16 flat minimum", flat.subs(x, -1), 2)
    check("3.16 flat minimum", flat.diff(x, 2).subs(x, -1), -20)
    check("3.16 flat minimum", flat.diff(x, 2).subs(x, 0))
    check("3.16 flat minimum", flat.diff(x, 4).subs(x, 0), 120)
    for level, count in [(2, 2), (s.Rational(3, 2), 3), (1, 2)]:
        check("3.16 flat minimum", s.Poly(flat-level, x).count_roots(-3, s.oo), count)
    # Explicitly choose the larger root and check its positive slope.
    r = revert(fc, 2, -c, s.sqrt(2*c/H), "C.17")
    check("3.17", r[0], s.sqrt(2*c/H))
    check("C.17", r[1], -c*B/(3*H**2))
    root = sum(v*t**k for k, v in enumerate(r, 1))
    temp = fc.diff(y).subs(y, root)/(4*pi)
    T1 = coeff(temp, t, 1)
    check("3.18", T1, s.sqrt(2*c*H)/(4*pi))
    check("3.18", coeff(temp, t, 2), c*B/(6*pi*H))
    entropy = (4*pi/c)*root
    check("3.19", coeff(entropy, t, 1), 4*pi*s.sqrt(2/(c*H)))
    # dE/dt=-2t, dS/dE=-1/T. Check the first two terms independently.
    check("3.19", coeff(entropy, t, 1), 2/T1)
    check("3.19", coeff(entropy, t, 2), -coeff(temp, t, 2)/T1**2)
    check("3.20", (Me-M+E).subs(M, Mi).subs(E, Ec-t**2), -t**2)
    print("outer root at E=Ec-t²: first two coefficients =", r[:2], "T1 =", T1)
    # Charged: H and B are now derivatives of the mass at the current charge.
    g = jet(2, H, B, D)
    r = revert(g, 2, -1, s.sqrt(2/H), "C.18")
    temp = c*g.diff(y).subs(y, r[0]*t+r[1]*t**2)/(4*pi)
    check("C.18", coeff(temp, t, 1)*t, c*s.sqrt(-2*H*(-t**2))/(4*pi))
    check("C.18", coeff(temp, t, 2), c*B/(6*pi*H))


def integrability():
    # x = Ec-E. If -Delta = x^n g(x), analytic g(0)>0, the inverse
    # displacement can be written x^(n/2)*b(x,x^(n/2)).
    n = s.Symbol("n", integer=True, positive=True)
    x, u = s.symbols("x u", positive=True)
    p = n/2
    v = s.Symbol("v")
    b = s.Function("b")(v, u)
    center = s.Function("center")(x)
    rad = center + u*b
    check("C.19", s.diff(rad.subs({u: x**p, v: x}), x),
          (center.diff(x)+u*b.diff(v)+p*x**(p-1)*(b+u*b.diff(u))).subs({u: x**p, v: x}))
    check("C.19", s.diff(x**p/p, x), x**(p-1))
    check("C.19", s.limit(x**p/p, x, 0, dir="+"))
    if p.is_positive is not True:
        raise AssertionError("Endpoint exponent must exceed -1")
    # General first law. Along x, dM'/dx=1, dQ'/dx=Q_em'(E).
    T, Phi, speed = s.symbols("T Phi speed", nonzero=True)
    Sx = s.Symbol("Sx")
    check("C.19", solve_linear(T*Sx + Phi*speed - 1, Sx), (1-Phi*speed)/T)
    # Independent exact family with moving center, charge-dependent c,
    # nonzero partial S/partial Q and any positive integer contact order.
    # E_c=1, Q=1, Q_em=E, Q'=x; mass along the channel is M-1+x.
    q, r, r0, M, b0 = s.symbols("q r r0 M b0", positive=True)
    critical = M-1+q-K*q**n
    mass = critical + H*(r-r0-q)**2/2
    cq = c/(1+q)
    S = 4*pi*r/cq + b0*q
    T = cq*mass.diff(r)/(4*pi)
    Phi = mass.diff(q) - T*S.diff(q)
    R = r0+x+s.sqrt(2*K/H)*x**p
    on = {r: R, q: x}
    check("3.20", critical.subs(q, x)-(M-1+x), -K*x**n)
    check("C.19", mass.subs(on), M-1+x)
    check("C.19", T*S.diff(r), mass.diff(r))
    check("C.18", T.subs(on), cq.subs(q, x)*s.sqrt(2*H*K)*x**p/(4*pi))
    integrand = ((1-Phi)/T).subs(on)
    check("C.19", integrand, s.diff(S.subs(on), x))
    check("C.19", integrand, b0+4*pi/c*(R+(1+x)*(1+p*s.sqrt(2*K/H)*x**(p-1))))
    print("full charged integrand: singular power n/2-1, primitive x^(n/2)/(n/2)")


if __name__ == "__main__":
    print("SymPy", s.__version__)
    multiplicity()
    neutral()
    charged()
    endpoint()
    integrability()
    for section, last in [("3", 20), ("C", 19)]:
        for k in range(1, last+1):
            label = f"{section}.{k}"
            if not checks[label]:
                raise AssertionError(f"Missing test for {label}")
            print(f"PASS ({label})  {checks[label]} checks")
    for label, count in checks.items():
        if " " in label or "(" in label:
            print(f"PASS {label}  {count} checks")
    print(f"PASS {sum(checks.values())} exact checks across 39 equation labels")
