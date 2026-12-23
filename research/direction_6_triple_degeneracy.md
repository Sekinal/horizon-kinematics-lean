# Direction 6 · Thermodynamics near a triple horizon

**Result.** At triple degeneracy the cubic window has width ratio
$E_{\rm geom,3}/E_{\rm th,3}=(2S_t/3)^3$. Large $S_t$ therefore permits both
geometric control and small thermal quanta. At any fixed positive detuning the
innermost regime is still quadratic. The order of limits matters.

Use the physical mass $m=\pi M/\kappa$ on the horizon, at fixed $q/\gamma>0$
and $\beta>0$, as in [Aguirre Cortés et al., §§4, 5.2–5.3 and 7](https://arxiv.org/pdf/2611.23376v1).
Write $B=\kappa\beta\ell^2$, $s=4\pi^2/\kappa$, $S(r)=sr$ and
$$
t=r_t=\sqrt2\,\kappa q\ell^2/\gamma,\quad
M_t=\pi t^2/(\kappa\ell^2),\quad S_t=st,\quad
m(r)=\frac{\pi}{\kappa\ell^2}\left[r^2-2tr\log(Br/t)\right].
$$

## Full mass function and error control

At $B=1$, $(m,m',m'')(t)=(M_t,0,0)$. The next derivatives are
$$
b=m'''(t)=\frac{2\sqrt2\pi q}{\gamma t^2}
=\frac{\sqrt2\pi\gamma}{\kappa^2q\ell^4}>0,\qquad
m^{(4)}(t)=-\frac{4\sqrt2\pi q}{\gamma t^3}=-\frac{2b}{t}<0.
$$
In particular, $t^2=2\kappa^2 q^2\ell^4/\gamma^2$ leaves a factor $\sqrt2$
in the numerator of $b$. Using $1/\sqrt2$ would halve both $b$ and $E_{\rm th,3}$.

For any positive stationary radius $a$ and $x=R_+-a>0$, set
$P(x)=m''(a)x^2/2+m'''(a)x^3/6$. Taylor's theorem gives some $z\in(a,a+x)$ with
$$
\frac{P(x)-[m(a+x)-m(a)]}{m'''(a)x^3/6}
=\frac{x}{2a}\left(\frac a z\right)^3\in(0,x/(2a)).
$$
At $a=t$, the absolute quartic-to-cubic **term** ratio is exactly
$x/(2t)=(S-S_t)/(2S_t)$. Its parity point defines a scale, not a precision guarantee.

## Exact cubic model

Let $E=\Delta E=bx^3/6$ and $T=m'_{\rm cubic}/s=bx^2/(2s)$. Then
$$
x=(6E/b)^{1/3},\quad T=AE^{2/3},\quad
A=A_{T,3}=\frac{\kappa}{8\pi^2}(36b)^{1/3}
=\left(\frac{9\sqrt2\,\kappa\gamma}{128\pi^5 q\ell^4}\right)^{1/3}.
$$
For $E>0$, $S-S_t=3E^{1/3}/A$ and $C_Q=dE/dT=3E^{1/3}/(2A)=(S-S_t)/2$.
In general $E=cx^m$, $S-S_{\rm crit}=sx$ and $T=(dE/dx)/s$ imply
$C_Q/(S-S_{\rm crit})=1/(m-1)$, giving $1$ for a double zero and $1/2$ for a triple zero.

For $0<\omega\le E$, let $u=1-\omega/E$. Factoring a difference of cubes gives
$$
\Delta S_\omega=\frac3A[(E-\omega)^{1/3}-E^{1/3}],\qquad
\frac{-\Delta S_\omega}{\omega/T}=\frac3{1+u^{1/3}+u^{2/3}},\qquad
\frac{\omega}{2C_Q T}=\frac{\omega}{3E}.
$$
The ratio increases strictly from the soft limit $1$ to $3$ at full gap emission.
The double-zero endpoint is $2$ and its relative correction is $\omega/(4E)$.

## Thermal and geometric control

$$
E_{\rm th,3}=A^3=\frac{9\kappa^3 b}{128\pi^6}
=\frac{9\sqrt2\,\kappa\gamma}{128\pi^5q\ell^4},\quad
E_{\rm geom,3}=\frac b6(2t)^3=\frac43bt^3=\frac83 M_t,\quad
\frac{E_{\rm geom,3}}{E_{\rm th,3}}=\frac8{27}S_t^3.
$$
At fixed couplings the scales vary as $1/|q|$ and $q^2$. The two small parameters
$T/E$ and $x/(2t)$ are the cube roots of $E_{\rm th,3}/E$ and $E/E_{\rm geom,3}$.
For a factor $F\ge1$ on both energy margins, $F E_{\rm th,3}<E<E_{\rm geom,3}/F$
is possible exactly when $F^2<(2S_t/3)^3$. The thermal condition concerns typical
$\omega\sim T$. It fails sufficiently close to $E=0$ at any finite $S_t$.

## Detuning and crossover

For $1<B<e/2$, $d=-(1+w_{-1})\in(0,1)$ and $B=e^d/(1+d)$.
Set $a=r_{\min}=t(1+d)$, $S_e=sa$, $x=R_+-a$ and measure the gap from $m(a)$.
Then
$$
m_2=\frac{2\pi}{\kappa\ell^2}\frac d{1+d},\qquad
m_3=\frac{2\sqrt2\pi q}{\gamma a^2}=\frac b{(1+d)^2},\qquad
m_2=m_3 a d.
$$
Using the paper's $A_T^2=\kappa d/[4\pi^3\ell^2(1+d)]$ and
$E_{\rm geom}=M_t(1+d)d^3=m_2(ad)^2/2$, one obtains
$$
\frac{P(x)}{E_{\rm geom}}=y^2+y^3/3,\qquad y=\frac{x}{ad},\qquad
x_\times=\frac{3m_2}{m_3}=3ad,\quad
P(x_\times)=9\frac{m_2^3}{m_3^2}=18E_{\rm geom}.
$$
The factor $1+d$ is already in $a$. Each equal term contributes
$(9/2)m_2^3/m_3^2$. The profile holds throughout the crossover, with the
full-mass error bounded above by $yd/2$ times the cubic term.

The quadratic width is $E_{\rm geom}/A_T^2=(S_e d/2)^2$. It is large for
$d\gg 2/S_e$ and the open interval is empty for $d\le 2/S_e$. Equality means
$d=2/S_e(d)$, or $d_*=(\sqrt{1+8/S_t}-1)/2$ at fixed $S_t$.
This lies inside $(0,1)$ only for $S_t>1$.

For small positive $d$, cubic dominance also needs $x\gg3ad$.
A sufficient scale hierarchy is
$$
\max\{E_{\rm th,3}/(1+d)^2,\ 18E_{\rm geom}\}\ll P(x)
\ll (1+d)E_{\rm geom,3}.
$$
The upper-to-lower ratio tends to $(2S_t/3)^3$ as $d\to0^+$.
These are comparison scales from the local cubic term and the mixed polynomial.
Quadratic closure alone does not establish a wide cubic window at arbitrary $d$.

## Adiabaticity

For $\dot E=-L_0 E^\nu$ and $T=AE^{2/3}$,
$$
\epsilon_{\rm ad}=\frac{|\dot T|}{2\pi T^2}
=\frac{L_0}{3\pi A}E^{\nu-5/3}.
$$
The marginal exponent shifts from $3/2$ to $5/3$. With the stipulated fixed
circumference blackbody law $L=\sigma_3(2\pi t)T^3$, one gets $\nu=2$ and
$\epsilon_{\rm ad}=(2\sigma_3 t A^2/3)E^{1/3}\to0$.
The double-zero blackbody law is marginal. Strict adiabaticity here is conditional
on the luminosity model. It controls slow evolution even where the canonical
finite-energy approximation has ceased to be reliable.
