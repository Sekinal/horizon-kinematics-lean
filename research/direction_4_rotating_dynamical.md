# Direction 4 · Rotating and evolving logarithmic NLED–BTZ horizons

[Section 7 of arXiv:2611.23376v1](https://arxiv.org/pdf/2611.23376v1#page=39) suggests two extensions. In the multihorizon sector the rotating family has **four distinct positive horizons on an open mass interval** for every subcritical nonzero spin. The two *innermost* stationary radii merge at the threshold. In advanced time, the net horizon flux determines both the causal character of a simple outer trapping horizon and the integrated entropy change.

## Rotation and the force-free current

Use the paper's static lapse $f(r)-M$ and physical horizon mass $m=\pi f/\kappa$. Here
$u=\beta\gamma r/(\sqrt2 q)>0$ and
$f=r^2/\ell^2-2\sqrt2\kappa qr\log u/\gamma$. Take
$$
ds^2=-N^2dt^2+dr^2/N^2+r^2(d\phi-\Omega dt)^2,\qquad
\Omega=J/(2r^2),\qquad N^2=f-M+J^2/(4r^2).
$$
Follow the generalized Chern–Simons construction in [Hale et al., Eqs. 9–11 and 18–23](https://arxiv.org/pdf/2412.04329#page=2). For $P_{rt}=-q/r$, raising indices gives $P^{rt}=q/r$ and $P^{r\phi}=q\Omega/r$. Hence $P=-q^2/(2r^2)$ is unchanged and
$$
j^\nu=\nabla_\mu P^{\mu\nu}=-qJr^{-4}(\partial_\phi)^\nu,\qquad F_{\mu\nu}j^\nu=0.
$$
The field is purely electric. With $(\star(dt\wedge dr))^\sharp=-\partial_\phi/r$ (star followed by index raising), unit coupling and auxiliary scalars $t,-q\Omega$ generate this current locally. Both auxiliary gradients wedge to zero with the electric two-form. The generalized term is metric independent. For $A=f'/(2r)$ and $D=f''/2$, SymPy checks the full mixed Einstein tensor
$G^\mu{}_\nu=D\delta^\mu{}_\nu+(A-D)P^{\mu\alpha}P_{\nu\alpha}/(2P)$.
Thus the two static Einstein equations and the constitutive law from `NLEDBTZ` still apply. This local check makes no assumption of a source-free rotating electric field.

### Thermodynamics and emission

Write $\mathcal M=\pi M/\kappa$, $Q=2\pi q$, $L=\pi J/\kappa$, $S=4\pi^2r/\kappa$, $\Phi=\sqrt2r(1-\log u)/\gamma$. Then
$$
m_J=m+\frac{\pi J^2}{4\kappa r^2},\quad N^2=\frac{\kappa}{\pi}(m_J-\mathcal M),\quad
T_J=\frac{\partial_r N^2}{4\pi}=T_0-\frac{J^2}{8\pi r^3}.
$$
The partials in $(r,q,J)$ are $(4\pi^2 T_J/\kappa,2\pi\Phi,\pi\Omega/\kappa)$. In particular $\partial_L m_J=\Omega$. Every differentiable horizon path obeys
$d\mathcal M=T_JdS+\Phi dQ+\Omega dL$. Scaling $(r,q,J)$ by $(\lambda,\lambda,\lambda^2)$ for $\lambda>0$ multiplies $m_J$ by $\lambda^2$, giving $2m_J=T_JS+\Phi Q+2\Omega L$.

With $\mathcal M'= -1$ in emitted energy and emitted **physical** charge and spin, set $w=1-\Phi Q'_{\rm em}-\Omega L'_{\rm em}$. On a simple branch with integrable quotient,
$$
\operatorname{Im} I=\tfrac12\int_0^E w/T_J\,dE'=-\tfrac12\Delta S.
$$
For $T_J>0$, $w>0$ is ordinary emission, $w=0$ the threshold and $w<0$ the superradiant sign. The FTC fixes the integral for given horizon endpoints. A negative integrand alone supplies no amplification rate.

## Exact spin threshold

In the multihorizon sector let $a=\sqrt2\kappa q\ell^2/\gamma>0$, $B=\kappa\beta\ell^2\in(1,e/2)$ and $x=r/a$. Denote the static maximum and minimum radii by $A_0<a<B_0$. For $J\ne0$, $m_J>m$ at every positive radius and $m_J\to+\infty$ at zero, while $m\to0$. Both grow unboundedly at infinity. The derivative has the sign of $H-J^2$, where
$$
H=2r^3 f'=\frac{4a^4}{\ell^2}x^3[x-1-\log(Bx)],\quad
H'=2r^2G,\quad G=3f'+2(r-a)/\ell^2,\quad G'=\frac{8r-6a}{\ell^2r}.
$$
$H(0)=H(A_0)=0$ by continuous extension. Rolle's theorem, the sign change of $G'$ and $G(A_0)<0$ give a single peak $c<A_0$ with $c<3a/4$. Between $A_0$ and $B_0$, $H\le0$. Beyond $B_0$ it increases without bound. Solving $G(c)=0$ gives
$$
x_c=-\tfrac34 W_0\!\left(-\frac{4e^{-4/3}}{3B}\right),\quad c=ax_c,\qquad
J_{\rm crit}^2=H(c)=\frac{4c^3(a-c)}{3\ell^2}.
$$

* For $0<|J|<J_{\rm crit}$ the extrema are a minimum $r_i$, a maximum $r_m$ and a minimum $r_o$ with $0<r_i<c<r_m<A_0<B_0<r_o$. The four branches strictly decrease, increase, decrease and increase. Exactly four positive roots occur for $\max(m_J(r_i),m_J(r_o))<\mathcal M<m_J(r_m)$. Both lower bounds are strictly below the upper bound.
* At equality the inner pair meets at $c$. Since $H''(c)=2c^2G'(c)<0$, the mass has a stationary inflection there. The outer minimum persists.
* For $|J|>J_{\rm crit}$ the sole stationary radius is $r_o>B_0$. Below, at and above its mass there are respectively zero, one degenerate and two distinct positive horizons.

For $\kappa=\ell=\gamma=q=1$, $\beta=1.2$, independent simultaneous solution of $m_J'=m_J''=0$ gives $c=0.495749808346209$ and $J_{\rm crit}=0.386272874831343$. The script checks the Lambert formula and brackets roots on each monotone branch.

| $\lvert J\rvert/J_{\rm crit}$ | Physical mass | Positive radii |
|---:|---:|---|
| 0.5 | 4.4227467811184 | 0.12464142, 0.35849268, 1.15297854, 3.43622720 |
| 1.5 | 3.9689999116308 | 1.50098047, 3.27186798 |

## Evolving trapping horizons

In advanced coordinates use $ds^2=-Fdv^2+2dv\,dr+r^2d\phi^2$ with
$F=(\kappa/\pi)[m(r,q(v))-\mathcal M(v)]$. The Kodama vector is $\partial_v$ with the future orientation. The outgoing expansion is $F/(2r)$ and the ingoing expansion is $-1/r$. On a differentiable positive branch $F(v,R(v))=0$,
$\kappa_H=\Box_{(2)}r/2=F_r/2$ and $T_H=\kappa_H/(2\pi)=T_0(q(v),R(v))$.
This uses the orbit-space prescription in [Vanzo et al., Ref. 36](https://arxiv.org/abs/1106.4153). The prescribed histories may require additional matter flux.

Let $L_{\rm rad}=-\dot{\mathcal M}$, $J_{\rm rad}=-\dot Q$ and $W=L_{\rm rad}-\Phi J_{\rm rad}$. Differentiating the horizon equation yields
$$
F_v=\kappa W/\pi,\qquad
\dot{\mathcal M}=T_H\dot S+\Phi\dot Q,\qquad
\dot R=-\frac{F_v}{F_r}=-\frac{W}{(4\pi^2/\kappa)T_H}.
$$
The velocity requires $T_H\ne0$. The induced metric is $2\dot R\,dv^2+R^2d\phi^2$. At positive temperature evaporation ($W>0$) is timelike, balance ($W=0$) null, and accretion ($W<0$) spacelike. Balance fixes the instantaneous radius even if mass and charge vary. On a simple branch with integrable quotient,
$\int_{v_0}^{v_1}W/T_H\,dv=-[S(R(v_1))-S(R(v_0))]$.
This is a first-law identity. It does not independently derive a dynamical emission spectrum.

Outgoing radial null rays obey $\dot r=F/2$ with non-affinity $F_r/2$ in parameter $v$. At fixed $v$, for $y=r-R(v)$,
$$
\dot y=\kappa_H y-\dot R+\frac{R-a(v)}{2\ell^2R}y^2+O(y^3),
\qquad a(v)=\sqrt2\kappa q(v)\ell^2/\gamma .
$$
The exact zero of the **linearized** comoving speed is $y_*=\dot R/\kappa_H$. The trapping horizon remains at $y=0$. The nonlinear instantaneous zero solves $F(v,R+y)=2\dot R$ and generally differs from $y_*$. No event horizon follows from this local calculation. If $|\dot R|\le\epsilon\kappa_H R$ with $\kappa_H>0$, then $|y_*|/R\le\epsilon$, recovering the stationary linear pole as the motion vanishes. Claiming $O(\epsilon_{\rm ad})$ for the relative shift requires this speed bound with $\epsilon=O(\epsilon_{\rm ad})$. The paper's $|\dot T_H|/(2\pi T_H^2)$ alone cannot bound independent charge and radius variations.

### Verification scope

[Lean](../HorizonKinematics/Future/RotatingDynamical.lean) proves the scalar current, thermodynamics, both FTC identities, spin threshold and branch counts (`fold_formula` and `spin_regimes`), causal signs, geodesic equation, $O(y^2)$ linearization error and relative shift bound. The [SymPy/mpmath script](scripts/explore_rotating_dynamical.py) checks the tensor algebra, quadratic coefficient and numerical examples. For $R=4-s/10$, $0\le s\le1$, two distinct rotating paths between the same endpoints yield $\operatorname{Im}I=\pi^2/5$. The evolving nonrotating path yields $-\Delta S=2\pi^2/5$.
