#!/usr/bin/env -S uv run --script
# /// script
# requires-python = ">=3.10"
# dependencies = ["sympy==1.14.0"]
# ///
"""Exact checks for arXiv:2611.23376v1, Section 2 and Appendices A and B.

Run with uv run --script audit/scripts/verify_sec2_appAB.py, or Python with
SymPy installed. The companion report proves the all-order and interval steps.
Inputs such as the stationary first law and the KPW rule are conditional.
"""
from itertools import count
from math import factorial as fac

try:
    import sympy as s
except ModuleNotFoundError as exc:
    # The system Python may lack SymPy even when uv has cached the script environment.
    if exc.name != "sympy" or __name__ != "__main__":
        raise
    import os
    import shutil
    import sys

    uv = shutil.which("uv")
    if not uv or os.environ.get("SEC2_UV_RETRY"):
        raise SystemExit("SymPy required. Run uv run --script audit/scripts/verify_sec2_appAB.py")
    os.environ["SEC2_UV_RETRY"] = "1"
    os.execv(uv, [uv, "run", "--offline", "--script", *sys.argv])

pi = s.pi
checks = count(1)
E, x, y, M, Q, q = s.symbols("E x y M Q q", real=True)
T, c, fr = s.symbols("T c f_r", positive=True)
fm, m1 = s.symbols("f_M m1", nonzero=True)
fq, phi, eta = s.symbols("f_Q Phi eta", real=True)


def check(name, condition):
    if condition != True:  # Accept SymPy BooleanTrue too. Never skip under python -O.
        raise AssertionError(f"{name}: {condition}")
    print(f"PASS {next(checks):03}  {name}")


def eq(name, actual, expected=0):
    diff = s.cancel(actual - expected)
    if diff != 0:
        diff = s.simplify(diff)
    if diff != 0:
        raise AssertionError(f"{name}: residual {diff}")
    check(name, True)


def coef(expr, var, n):
    return s.expand(expr).coeff(var, n)


def jet(expr, var, order):
    return s.series(expr, var, 0, order+1).removeO().expand()


def geometry():
    F, v, p, eps, e, At = s.symbols("F v p eps e A_t", real=True)
    w = s.sqrt(1-F)
    J = s.Matrix([[1, -w/F], [0, 1]])
    g = (J.T * s.diag(-F, 1/F) * J).applyfunc(s.cancel)
    check("2.1,2.3 metric pullback", g == s.Matrix([[-F, w], [w, 1]]))
    eq("2.2,2.3 determinant even at F=0", g.det(), -1)
    null = (s.Matrix([[1, v]]) * g * s.Matrix([1, v]))[0]
    eq("2.4 both null slopes", null, (v+w-1)*(v+w+1))
    out = 1-w
    eq("2.4 outgoing root rationalization", out, F/(1+w))
    f2 = s.Symbol("f_rr")
    local = out.subs(F, fr*y + f2*y**2/2)
    eq("2.4 through quadratic order", jet(local, y, 2),
       fr*y/2 + (f2/4+fr**2/8)*y**2)
    inv = g.inv().applyfunc(s.simplify)
    check("B.2 inverse metric", inv == s.Matrix([[-1, w], [w, F]]))
    # Stationary generator K = partial_tau. Gamma^a_tt = -g^ar d_r g_tt/2.
    accel = inv[:, 1].subs(F, 0) * fr/2
    eq("2.8 horizon acceleration, radial", accel[1])
    eq("2.8 surface gravity / (2 pi)", accel[0]/(2*pi), fr/(4*pi))
    # Simplicity by itself does not supply a quadratic remainder.
    u = s.Symbol("u", positive=True)
    weak = out.subs(F, u+u**s.Rational(3, 2))
    eq("2.4 C1 edge case, next power is 3/2",
       s.limit((weak-u/2)/u**s.Rational(3, 2), u, 0, dir="+"), s.Rational(1, 2))

    A = J.T * s.Matrix([At, 0])
    dL = s.Matrix([0, At*w/F])
    Areg = A + dL
    check("B.1 radial gauge cancellation", Areg == s.Matrix([At, 0]))
    dI = s.Matrix([-eps, p])
    check("B.1 kinetic momentum invariant", (dI+e*dL-e*Areg-dI+e*A).applyfunc(s.simplify)
          == s.zeros(2, 1))
    shift = s.Symbol("reference_shift")
    W = eps-e*phi
    eq("B.1 change A_tau by a constant", (eps-e*shift)-e*(phi-shift), W)
    k = dI-e*Areg.subs(At, -phi)  # dI now denotes the regular phase gradient
    hj = (k.T * inv * k)[0]
    eq("B.2 charged HJ contraction", hj, F*p**2-2*w*W*p-W**2)
    pout, pin = W/out, -W/(1+w)
    eq("B.3 factorization", hj, F*(p-pout)*(p-pin))
    for mode, root, speed in [("out", pout, out), ("in", pin, -1-w)]:
        tangent = inv * k.subs(p, root)
        eq(f"B.3 {mode} characteristic", tangent[1], speed*tangent[0])
    eq("B.3 ingoing finite", pin.subs(F, 0), -W/2)
    U, W0 = s.symbols("mass_transverse W0", positive=True)
    root = (w*W0+s.sqrt(W0**2-F*U))/F
    eq("B.3 bounded mass/transverse term, positive horizon energy",
       s.limit(F*root, F, 0), 2*W0)
    eq("B.4 fixed-background work increment",
       s.diff(pout, eps)+eta*s.diff(pout, e), (1-eta*phi)/out)


def residues():
    d, L, H = s.symbols("delta L H", positive=True)
    v2, phir = s.symbols("v2 Phi_r", real=True)
    v = 2*pi*T*y+v2*y**2
    numer = 1-eta*(phi+phir*y)
    eq("B.6 slope from 2.4 and 2.8", (fr/2).subs(fr, 4*pi*T), v.diff(y).subs(y, 0))
    R = s.residue(numer/v, y, 0)
    eq("B.5,B.6 moving-pole residue at fixed transfer", R, (1-eta*phi)/(2*pi*T))
    eq("B.6 threshold removes the simple pole", R.subs(eta, 1/phi))
    kernel = s.im(1/(y-s.I*d))
    eq("B.7 imaginary kernel primitive", s.diff(s.atan(y/d), y), kernel)
    area = s.limit(s.atan(H/d)-s.atan(-L/d), d, 0, dir="+")
    eq("B.7 inside to outside", area, pi)
    eq("2.7 reversed radial sign", -area*R.subs(eta, 0), -1/(2*T))
    dM = s.diff(M-x, x)
    eq("2.5,2.7,2.9 two reversals", dM*(-area)*R.subs(eta, 0), 1/(2*T))
    eq("2.26,2.28,B.7 shell sign and half factor", area*R, -(dM-phi*(-eta))/(2*T))
    eq("2.10-2.12 neutral exponent derivative", -2*area*R.subs(eta, 0), dM/T)
    # A fixed interval [M-E, M] can contain more than the selected root.
    r = s.Symbol("r")
    f = (r-(M-x))*(r-(M-x)+1)/8
    for root, slope in [(M-x, s.Rational(1, 8)), (M-x-1, -s.Rational(1, 8))]:
        eq(f"2.6,2.7 example zero {root}", f.subs(r, root))
        eq(f"2.7 example slope {slope}", s.diff(f, r).subs(r, root), slope)
    check("2.7 both poles inside for M=4 E=3/2 x=1/4",
          all(s.Rational(5, 2) < root < 4 for root in [s.Rational(15, 4), s.Rational(11, 4)]))


def inversion():
    m2, m3, m4, m5 = s.symbols("m2:6")
    ms = (m1, m2, m3, m4, m5)
    s1, s2, s3, s4 = s.symbols("s1:5")
    sr = (s1, s2, s3, s4)
    m = M+sum(z*y**j/fac(j) for j, z in enumerate(ms, 1))
    h = m.subs(y, 0)-m
    eq("2.13-2.15,A.1 implicit derivative", fr+fm*(-fr/fm))
    eq("2.14,A.1 zero constant", h.subs(y, 0))
    eq("2.15,A.1 linear coefficient", h.diff(y).subs({y: 0, m1: -fr/fm}), fr/fm)
    U = s.cancel(h/y)
    eq("2.16 removable value", 1/U.subs(y, 0), -1/m1)
    # Revert by triangular substitution only. No LB or printed a_n as input.
    Y = s.S.Zero
    a = {}
    for n in range(1, 5):
        unknown = s.Symbol("unknown")
        trial = Y+unknown*E**n
        equation = coef(h.subs(y, trial)-E, E, n)
        eq(f"A.1 coefficient of unknown a{n}", equation.diff(unknown), -m1)
        a[n] = s.factor(s.solve(equation, unknown)[0])
        Y += a[n]*E**n
    published = [-1/m1, -m2/(2*m1**3), (m1*m3-3*m2**2)/(6*m1**5),
                 (10*m1*m2*m3-m1**2*m4-15*m2**3)/(24*m1**7)]
    g = s.Symbol("g0")+sum(z*y**j/fac(j) for j, z in enumerate(sr, 1))
    composed = g.subs(y, Y)-g.subs(y, 0)
    b = {}
    for n in range(1, 5):
        eq(f"A.5 a{n} vs triangular solution", a[n], published[n-1])
        eq(f"2.16 LB a{n}", s.diff(U**(-n), y, n-1).subs(y, 0)/fac(n), a[n])
        unit = 1+sum(ms[j]*y**j/(fac(j+1)*m1) for j in range(1, n))
        extracted = coef(jet(unit**(-n), y, n-1), y, n-1)*(-1)**n/(n*m1**n)
        eq(f"A.4 truncated binomial n={n}", extracted, a[n])
        b[n] = s.factor(coef(composed, E, n))
        # [y^-1] g h'/h^(n+1) = [y^n] g h'/U^(n+1), retaining m_(n+1).
        res = coef(jet(g*h.diff(y)/U**(n+1), y, n), y, n)
        eq(f"A.2 change of variable n={n}", res, b[n])
        lb = s.diff(g.diff(y)/U**n, y, n-1).subs(y, 0)/fac(n)
        eq(f"A.2,A.3,2.17 derivative residue n={n}", lb, b[n])
        eq(f"A.8 linear entropy b{n}", b[n].subs({s1: 4*pi/c, s2: 0, s3: 0, s4: 0}),
           4*pi*a[n]/c)
    printed = [-s1/m1, (m1*s2-m2*s1)/(2*m1**3),
               (m1*m3-3*m2**2)*s1/(6*m1**5)+m2*s2/(2*m1**4)-s3/(6*m1**3)]
    for n, value in enumerate(printed, 1):
        eq(f"A.6 b{n} vs direct composition", b[n], value)
    eq("A.7 first law and geometric temperature", (-fr/fm)/(fr/(4*pi)), -4*pi/fm)
    eq("A.8 affine slope", (-4*pi/fm).subs(fm, -c), 4*pi/c)
    r, V, G = s.symbols("r V G", positive=True)
    D = s.Symbol("D", integer=True, positive=True)
    area_S = V*r**(D-2)/(4*G)
    eq("2.18 area derivative", area_S.diff(r), V*(D-2)*r**(D-3)/(4*G))
    eq("2.18 D=3 linear", area_S.subs(D, 3).diff(r, 2))
    F0 = c*(m-M)
    eq("2.19,2.20 shift", c*(m-(M-E))-F0, c*E)
    eq("2.19 affine h", h, -F0/c)
    f2, f3, f4 = s.symbols("f2:5")
    fs = (fr, f2, f3, f4)
    affine = [ -c/fr, -c**2*f2/(2*fr**3), c**3*(fr*f3-3*f2**2)/(6*fr**5),
               c**4*(10*fr*f2*f3-fr**2*f4-15*f2**3)/(24*fr**7)]
    for n in range(1, 5):
        eq(f"2.21,A.5 affine a{n}", a[n].subs({z: f/c for z, f in zip(ms, fs)}), affine[n-1])
    # Derive entropy radial jets by differentiating m'(y)/T(m(y)).
    TM, TMM = s.symbols("T_M T_MM")
    temp = T+TM*(m-M)+TMM*(m-M)**2/2
    first_law = {z: s.diff(m.diff(y)/temp, y, j).subs(y, 0) for j, z in enumerate(sr[:3])}
    C = s.Symbol("C_Q", nonzero=True)
    eq("2.23 inverse derivative", temp.diff(y).subs({y: 0, TM: 1/C}), m1/C)
    eq("2.22,A.6 b1", b[1].subs(first_law), -1/T)
    eq("2.22,A.6 b2", b[2].subs(first_law).subs(TM, 1/C), -1/(2*C*T**2))
    eq("A.6 b3 independent cubic prediction", b[3].subs(first_law),
       (TMM/T**2-2*TM**2/T**3)/6)


def suppression():
    # Global proof in report: t'(x)=-1/C(x), D(x)=-x/t(0)-Delta S(x).
    # Sign certificates for D'' and D' wherever 0<t(x)<t(0).
    cap, drop = s.symbols("capacity drop", positive=True)
    t = s.Function("t")(x)
    gap_prime = 1/t-1/t.subs(x, 0)
    curvature = gap_prime.diff(x).subs({t.diff(x): -1/cap, t: T})
    eq("2.22,2.23 gap curvature", curvature, 1/(cap*T**2))
    check("2.23 positive curvature throughout for positive C", curvature.is_positive)
    gap_slope = s.factor(gap_prime.subs({t.subs(x, 0): T+drop, t: T}))
    check("2.23 positive slope after temperature drop", gap_slope.is_positive)
    eq("2.23 initial gap slope", gap_prime.subs(x, 0))
    # Exact nonconstant positive capacity example, 1/t = 1 + x + x^2.
    end = s.Symbol("end", positive=True)
    invt = 1+x+x**2
    check("2.23 variable C example", (-1/(1/invt).diff(x)).subs(x, end).is_positive)
    check("2.23 strict integral bound example", (s.integrate(invt, (x, 0, end))-end).is_positive)
    # Positive initial C alone fails. 1+x-2x^2=(1-x)(1+2x)>0 for 0<=x<1.
    invt = 1+x-2*x**2
    eq("2.23 initial C counterexample", (-1/(1/invt).diff(x)).subs(x, 0), 1)
    a = s.Rational(9, 10)
    eq("2.23 tangent exceeded if C condition lost", -s.integrate(invt, (x, 0, a))+a,
       s.Rational(81, 1000))


def charged():
    # Independent small E and q=Q_em. z is the state charge *increment*.
    z, scale = s.symbols("z scale")
    mq, mrr, mrq, mqq = s.symbols("m_Q m_rr m_rQ m_QQ")
    sr, sq, srr, srq, sqq = s.symbols("S_r S_Q S_rr S_rQ S_QQ")
    m = M+m1*y+mq*z+(mrr*y**2+2*mrq*y*z+mqq*z**2)/2
    S = sr*y+sq*z+(srr*y**2+2*srq*y*z+sqq*z**2)/2  # subtract initial constant

    def at0(expr):
        return expr.subs({y: 0, z: 0})

    def joint2(expr):
        return jet(expr.subs({E: E*scale, q: q*scale}), scale, 2).subs(scale, 1)

    # (i) Direct triangular solution of m(y,-q) = M-E.
    mfinal = m.subs(z, -q)
    y1 = s.solve(m1*y-mq*q+E, y)[0]
    y2 = -s.expand(mfinal.subs(y, y1)-M+E)/m1
    eq("2.25 first variation", fr*((fm*E+fq*q)/fr)-fm*E-fq*q)
    eq("2.32 mass chart vs f chart", y1.subs({m1: -fr/fm, mq: -fq/fm}), (fm*E+fq*q)/fr)
    eq("2.29 full endpoint through degree two", joint2(mfinal.subs(y, y1+y2)-M+E))
    base = mfinal.subs(y, 0)
    h = base-mfinal
    shifted = E+base-M
    eq("2.30 zero at reference radius", h.subs(y, 0))
    eq("2.31,A.9 exact residual identity", h-shifted, M-E-mfinal)
    eq("A.9 shift signs", shifted, E-mq*q+mqq*q**2/2)
    # (ii) Recenter the radial LB series at the FINAL charge.
    Sfinal = S.subs(z, -q)
    mr_f = mfinal.diff(y).subs(y, 0)
    sr_f = Sfinal.diff(y).subs(y, 0)
    a1 = -1/mr_f
    a2 = -mrr/(2*mr_f**3)
    lb_y = joint2(a1*shifted+a2*shifted**2)
    eq("A.10 shifted radial inverse vs direct", lb_y, y1+y2)
    b1 = -sr_f/mr_f
    b2 = (mr_f*srr-mrr*sr_f)/(2*mr_f**3)
    baseline = Sfinal.subs(y, 0)
    eq("A.11 fixed-radius change", baseline, -sq*q+sqq*q**2/2)
    lb_s = joint2(baseline+b1*shifted+b2*shifted**2)
    eq("A.11 shifted entropy vs direct", lb_s, joint2(Sfinal.subs(y, y1+y2)))
    # (iii) Compute mass-coordinate Hessian without using the series inverse.
    def dM(expr):
        return expr.diff(y)/m.diff(y)

    def dQ(expr):
        return expr.diff(z)-m.diff(z)*dM(expr)

    law = {sr: m1/T, sq: (mq-phi)/T}
    eq("A.12 fixed-charge derivative", at0(dM(S)).subs(law), 1/T)
    eq("A.12 fixed-mass derivative", at0(dQ(S)).subs(law), -phi/T)
    eq("2.33 Hessian cross symmetry", at0(dM(dQ(S))), at0(dQ(dM(S))))
    hessian = at0(E**2*dM(dM(S))+2*E*q*dM(dQ(S))+q**2*dQ(dQ(S)))
    taylor = -(E-phi*q)/T+hessian/2
    eq("2.33 full bivariate Hessian vs A.11", lb_s.subs(law), taylor.subs(law))
    acc = s.Symbol("Qem_second")
    curved = eta*E+acc*E**2/2
    eq("2.33 nonlinear profile excess coefficient",
       coef(taylor.subs(q, curved)-taylor.subs(q, eta*E), E, 2), phi*acc/(2*T))
    # Check chain rule directly via a state polynomial, with two paths.
    A, B, C = s.symbols("S_MM S_MQ S_QQ")
    state = y/T-phi*z/T+(A*y**2+2*B*y*z+C*z**2)/2
    for label, profile in [("linear", eta*x), ("curved", eta*x+acc*x*(E-x))]:
        path = {y: (M-x)-M, z: (Q-profile)-Q}
        eq(f"2.24 {label} initial", profile.subs(x, 0))
        eq(f"2.24 {label} final", profile.subs(x, E), eta*E)
        # S_M=1/T and S_Q=-Phi/T at the running state.
        integrand = (state.diff(y)+profile.diff(x)*state.diff(z)).subs(path)/2
        eq(f"2.26,2.28 {label} pullback", integrand, -state.subs(path).diff(x)/2)
        eq(f"2.27 {label} endpoint", -2*s.integrate(integrand, (x, 0, E)),
           state.subs({y: -E, z: -eta*E}))
    # m=r+2Q, S=r+Q, Phi=T=1, dq/dx=3/4. Entropy falls while r grows.
    vel = (y1/E).subs(q, eta*E).subs({m1: 1, mq: 2, eta: s.Rational(3, 4)})
    eq("2.32 explicit charge dependence: radial growth", vel, s.Rational(1, 2))
    eq("2.32 explicit charge dependence: entropy decrease", vel-s.Rational(3, 4),
       -s.Rational(1, 4))


if __name__ == "__main__":
    print(f"arXiv:2611.23376v1 | SymPy {s.__version__} | exact identities and edge cases")
    for group in (geometry, residues, inversion, suppression, charged):
        print(f"\n[{group.__name__}]")
        group()
    print(f"\n{next(checks)-1} checks passed. See the report for hypotheses and all-order proofs.")
