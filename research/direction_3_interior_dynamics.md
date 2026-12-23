# Interior dynamics of the three-horizon strip

This extends [Aguirre Cortés et al., §7 and Eqs. 4.44–4.47](https://arxiv.org/pdf/2611.23376v1) within the static family and the prescribed flux model. Lean results are in `HorizonKinematics.Future.InteriorDynamics`. Throughout, $M$ is physical mass, $c=\kappa_{\rm grav}/\pi$, and $f=c(m(r,q)-M)$.

## The geometric ratio has infimum one

Write $d,e$ for the inner maximum and outer minimum of $m$, with values $M_i,M_e$. At fixed charge in the multihorizon sector,

$$
0<r_-<d<r_0<e<R_+,\qquad
(\kappa_-,\kappa_0,\kappa_+)=\tfrac12(f'(r_-),-f'(r_0),f'(R_+)).
$$

All three are positive. **Both $\beta_{\rm in}=\kappa_-/\kappa_0$ and $\beta_{\rm SCC}=\kappa_+/\kappa_0$ strictly exceed one throughout the open strip.** The latter is strictly increasing in $M$, hence strictly decreasing during neutral emission. There is no interior minimum.

The proof uses $H(r)=cf''(r)/2$, strictly increasing since $f'''>0$. On each branch $d[(f'/2)^2]/dm=H$. Cauchy's mean value theorem puts every secant strictly between the endpoint curvatures, including secants from a stationary point. With $A_i=-H(d)>0, A_e=H(e)>0, \Delta=M_i-M,\delta=M-M_e$, this gives

$$
\kappa_0^2<A_i\Delta<\kappa_-^2,\qquad
\kappa_0^2<A_e\delta<\kappa_+^2 .
$$

As $M$ increases, the outer secant from $e$ increases and the middle secant from $e$ decreases. Squeezing these secants at each fold gives the exact limits below. See `Sector.secant`, `hierarchy`, `betaSCC_strictMono`, `splitting` and `coalescence`.

| Approach | Merging gravities | Surviving gravity | $(\beta_{\rm in},\beta_{\rm SCC})$ |
|---|---|---|---|
| $M\uparrow M_i$ | $\kappa_-\sim\kappa_0\sim\sqrt{A_i\Delta}$ | $\kappa_+\to\kappa_+(M_i)>0$ | $(1,+\infty)$ |
| $M\downarrow M_e$ | $\kappa_+\sim\kappa_0\sim\sqrt{A_e\delta}$ | $\kappa_-\to\kappa_-(M_e)>0$ | $(+\infty,1)$ |

The Cauchy gravity peaks at $r_0=a=\sqrt2\kappa_{\rm grav} q\ell^2/\gamma$, where $f''=0$. Its value is $(a/\ell^2)\log B$ for $B=\kappa_{\rm grav}\beta\ell^2$. With $x=r/a$, the scaled mass and signed gravity are $x^2-2x\log(Bx)$ and $x-1-\log(Bx)$. The 65-digit mpmath scan checks 92 masses for each of six couplings from 1.000001 to 1.35914. All 552 points obey both bounds and each grid shows strict increase. At $B=1.2$, the peak occurs at $\delta/(M_i-M_e)\simeq0.57482345$.

## Decay, blueshift and SCC

The [Christodoulou regularity comparison](https://arxiv.org/pdf/1808.04832#page=5) uses the spectral gap ratio $\beta_{\rm QNM}=\alpha/\kappa_0$. Applying its $1/2$ threshold to the geometric ratio would require spectral input. A large geometric ratio at splitting reflects a **vanishing** local blueshift rate. These results leave the spectrum, boundary conditions and nonlinear SCC open.

For the specified Ori–Poisson–Israel inspired ODE let $\lambda=2(\kappa_0-\alpha)$. The amplified flux is $C_0 e^{\lambda v}$. For $C_0>0$ the solution is

$$
m_{\rm int}(v)=m_0+C_0
\begin{cases}
(e^{\lambda v}-1)/\lambda & \lambda\ne0,\\
v & \lambda=0 .
\end{cases}
$$

It diverges exponentially for $\beta_{\rm QNM}<1$, linearly at equality, and approaches $m_0+C_0/[2(\alpha-\kappa_0)]$ above one. Every fixed $\alpha>0$ gives saturation near both endpoints. Exponential growth occurs somewhere iff $\alpha<\max\kappa_0$ (`corners`, `active_iff`). This threshold belongs to the imposed ODE. A mass-dependent decay rate would require a new comparison.

## Double zeros and semiclassical sensitivity

For the linear model $f=2\kappa_0(r_0-r)$, $r_*=-\log(r_0-r)/(2\kappa_0)$ gives $r_0-r=e^{-2\kappa_0 r_*}$. For $f=A(r-d)^2/2$, $A<0$, the primitive $-2/[A(r-d)]$ gives $|r-d|=2/(|A||r_*|)$. These inversions are exact with zero integration constant in the local models.

On a stationary ray with $U=r$ and $dr/du=-f/2$, $-\partial_u\log|du/dU|=-f'/2\to0$ at a double zero. The coordinate choice matters. For the geometric part of a reduced Polyakov stress diagnostic, omitting normalization and the state term, Lean proves the smooth-metric identity

$$
\lim_{r\to d}(r-d)\frac{2ff''-(f')^2}{f^2}
=\frac{4f'''(d)}{3f''(d)}.
$$

The numerator has derivative $2ff'''$. The residue is nonzero here, giving a simple pole (`stress_residue`, `Sector.inner_stress`). [McMaken, Ref. 54](https://arxiv.org/abs/2303.03562) also finds state-dependent effects involving the outer horizon. The local calculation alone cannot determine a full renormalized stress tensor.

## Returning bubble

Set $R=E_r\in(0,M_i)$. Along Eq. 4.45, $\Delta(E)=E(1-E/R)=R/4-(E-R/2)^2/R$ has its unique peak at $R/2$. Thus $\sqrt\Delta\le\sqrt R/2$. The leading separation and middle gravity are bounded by this quantity times $2\sqrt{-2c/f''(d)}$ and $D=\sqrt{A_i}$, respectively. The curvature at the stationary radius is charge independent at fixed couplings. The gravity bound even holds for the exact middle branch (`returning_bound`).

The surviving-root condition is $M_i-E\ge M_e[1-E^2/(M_i R)]$. For example, $R<M_i-M_e$ suffices throughout. Without it or an equivalent check, a positive inner gap alone does not ensure three horizons.

For continuous histories with $E(0)=0,E(T)=R$ and continuous $E'=L\ge L_{\min}>0$, the semicircle substitution $x=2E/R-1$ and time reparametrization give

$$
\int_0^R\sqrt{\Delta(E)}\,dE=\frac\pi8 R^{3/2},\qquad
T\le R/L_{\min},\qquad
0\le\int_0^T\kappa_0(t)\,dt\le\frac{D\pi R^{3/2}}{8L_{\min}}.
$$

Thus the accumulated exponential factor is finite, potentially large. This is consistent with the finite-lifetime analysis of [Carballo-Rubio et al., Ref. 55](https://arxiv.org/abs/2607.03916). A finite phase alone makes no general claim about dynamical backreaction.
