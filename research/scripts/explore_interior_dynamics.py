"""Dimensionless NLED-BTZ strip. Run with Python 3, SymPy and mpmath."""
from mpmath import mp
import sympy as sp


def symbolic():
    x, B, R = sp.symbols("x B R", positive=True)
    m = x**2 - 2*x*sp.log(B*x)
    g = m.diff(x)/2
    H = sp.cancel((g**2).diff(x)/m.diff(x))
    assert sp.simplify(H - (1-1/x)) == 0 and sp.simplify(H.diff(x) - 1/x**2) == 0
    print("d(g²)/dm =", H, "   g(1) =", sp.simplify(g.subs(x, 1)))

    v, k, alpha, C, m0 = sp.symbols("v k alpha C m0", real=True)
    rate = 2*(k-alpha)
    sol = m0 + C*(sp.exp(rate*v)-1)/rate
    assert sp.simplify(sol.diff(v) - C*sp.exp(rate*v)) == 0
    assert sp.simplify(sp.limit(sol, k, alpha) - m0 - C*v) == 0
    A, D = sp.symbols("A D", nonzero=True, real=True)
    f = A*x**2/2 + D*x**3/6
    stress = (2*f*f.diff(x, 2)-f.diff(x)**2)/f**2
    assert sp.simplify(sp.limit(x*stress, x, 0)-4*D/(3*A)) == 0
    assert sp.diff(-2/(A*x), x) == 2/(A*x**2)
    assert sp.diff(-sp.log(x)/(2*k), x) == -1/(2*k*x)
    gap = x*(1-x/R)
    assert sp.simplify(gap - R/4 + (x-R/2)**2/R) == 0
    area = sp.integrate(sp.sqrt(1-x**2), (x, -1, 1))*R**sp.Rational(3, 2)/4
    assert area == sp.pi*R**sp.Rational(3, 2)/8
    print("Returning phase =", area, "   local stress residue =", 4*D/(3*A))


def scan(B):
    # x = r / turnRadius. Scale mass by pi*turnRadius²/(κ*ℓ²)
    # and surface gravity by turnRadius/ℓ².
    def mass(x):
        return x*(x-2*mp.log(B*x))

    def slope(x):
        return x-1-mp.log(B*x)

    d, e = [-mp.lambertw(-1/(mp.e*B), j) for j in (0, -1)]
    mi, me = mass(d), mass(e)
    assert 0 < d < 1 < e < 2 and 0 < me < mi
    assert mass(4) > mi  # bracket for this sample
    peak = mp.log(B)
    assert mp.almosteq(-slope(mp.mpf(1)), peak)
    grid = {mp.mpf(j)/80 for j in range(1, 80)}
    for n in (3, 6, 9, 12, 16, 20):
        t = mp.mpf(10)**(-n)
        grid.update((t, 1-t))
    t_peak = (mass(1)-me)/(mi-me)
    grid.add(t_peak)
    ratios = []
    for t in sorted(grid):
        M = me + t*(mi-me)

        def root(lo, hi, increasing):
            # No evaluation of log(0). Orientation is known branch by branch.
            for _ in range(160):
                mid = (lo+hi)/2
                if (mass(mid) < M) == increasing:
                    lo = mid
                else:
                    hi = mid
            r = (lo+hi)/2
            assert abs(mass(r)-M) < mp.mpf('1e-44')
            return r

        i, z, o = root(0, d, True), root(d, e, False), root(e, 4, True)
        km, kz, kp = slope(i), -slope(z), slope(o)
        assert 0 < i < d < z < e < o and 0 < kz < min(km, kp)
        assert kz <= peak + mp.mpf('1e-50')
        assert kz**2 < (1/d-1)*(mi-M) < km**2
        assert kz**2 < (1-1/e)*(M-me) < kp**2
        if t == t_peak:
            assert abs(kz-peak) < mp.mpf('1e-50')
        if t == min(grid):
            assert abs(kp/kz-1) < mp.mpf('1e-8')
        if t == max(grid):
            assert abs(km/kz-1) < mp.mpf('1e-8')
        ratios.append(kp/kz)
    assert all(a < b for a, b in zip(ratios, ratios[1:]))
    print("  ".join(mp.nstr(x, 13) for x in
                    (B, t_peak, peak, ratios[0], ratios[-1])), len(grid))


if __name__ == "__main__":
    mp.dps = 65
    symbolic()
    print("B  t_peak  max(k0)  first(beta_SCC)  last(beta_SCC)  count")
    for coupling in ("1.000001", "1.01", "1.1", "1.2", "1.35", "1.35914"):
        scan(mp.mpf(coupling))
    R = mp.mpf("0.73")
    assert mp.almosteq(mp.quad(lambda x: mp.sqrt(x*(1-x/R)), [0, R]),
                       mp.pi*R*mp.sqrt(R)/8)
    print("All checks passed. beta_SCC > 1 and strictly increasing with mass on each grid.")
