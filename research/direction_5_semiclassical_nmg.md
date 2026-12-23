# Direction 5 · Finite-energy BTZ emission with a running NMG source

**The comparison depends on what is held fixed.** For constant positive source amplitude, the NMG enhancement exceeds twice the frozen Einstein–NLED enhancement at equal fractional seed loss. At equal physical energy it is smaller than the frozen enhancement. Both have the same infinitesimal emission slope.

**Scope.** [Aguirre Cortés et al., §§6–7 and footnote 2](https://arxiv.org/pdf/2611.23376v1#page=35) leave the backreacted NMG Hamiltonian and entropy open. Here we assume the charge differential remains $dH=(2\pi/\kappa)dM$ through first order, with no separate work term. This gives a conditional finite-energy prediction. For instance, a correction $H=2\pi M/\kappa+A h(M)$ would add $A h'(M)/T_B$ to the entropy density and change the fixed-energy endpoint. Deriving the renormalized charge and quantum matter contribution requires additional physical input.

## Energy and integrated first law

Write $A=N\ell_p$, $F=F_{\rm sc}$, $F_0=F(M_0)$, $x=1-M_f/M_0$, $y=1-x$, and take positive parameters with $0<M_f<M_0$. Set
$$
B=\frac{4\pi^2\ell\sqrt{M_0}}{\kappa},\qquad
K=\frac{4\pi^2 A}{\kappa},\qquad Q=\frac{K F_0}{M_0}.
$$
At $m_g^2\ell^2=-1/2$ the BTZ multiplier $1-1/(2m_g^2\ell^2)$ is 2. Thus $S_B=8\pi^2\ell\sqrt M/\kappa$ and $T_B=\sqrt M/(2\pi\ell)$ give $T_B S_B'=2\pi/\kappa$. With zero mass offset, $H=2\pi M/\kappa$. Emitting energy $E$ gives $M_f=M_0-\kappa E/(2\pi)$ and exactly
$$
\Delta S_B(E)=2B\left(\sqrt{1-\frac{\kappa E}{2\pi M_0}}-1\right).
$$

For $\alpha=2AF/(M\ell^2)$, let $\epsilon=AF/(\ell M^{3/2})$. Equations (6.4)–(6.5) give $r_{\rm lin}=\ell\sqrt M[1+\epsilon(1-\tfrac12\log M)]$ and $T_1=T_B(1+\epsilon)$. Retain first order in $A$ and all orders in $x$. For continuous $F$,
$$
\rho=\frac{2\pi}{\kappa T_B}(1-\epsilon)=S_B'-K\frac{F}{M^2},\qquad
\Delta S_1=-\int_{M_f}^{M_0}\rho\,dM
=2B(\sqrt y-1)+K\int_{M_f}^{M_0}\frac{F(M)}{M^2}\,dM.
$$
For any real $s$ and $F=F_0(M/M_0)^s$, the last term is $Q J_s(x)$, where
$$
J_s(x)=
\begin{cases}
(1-y^{s-1})/(s-1) & s\ne1,\\
-\log y & s=1.
\end{cases}
\qquad J_0(x)=x/(1-x).
$$
Constant $F$ still gives a running $\alpha\propto1/M$. The $s=1$ profile freezes $\alpha$. [Chernicoff et al., §III, following Eq. (14)](https://arxiv.org/pdf/2404.10127#page=7) give $F(0)=\zeta(3)/(2\pi^3)$ for transparent boundary conditions and report a local maximum near $M=0.65$. A constant approximates the small-mass limit. Check the source bound below on the actual interval.

## Equal fraction versus equal energy

Equation (6.7) at Einstein fractional loss $u=\kappa E/(\pi M_0)$ gives $B(\sqrt{1-u}-1)-(Q/2)\log(1-u)$.

* **Equal fraction** ($u=x$). NMG loses twice the energy. If $F(M)\ge F_0>0$ throughout, the NMG enhancement is at least $Qx/y$. This strictly exceeds twice the frozen correction, $-Q\log y$. The strict inequality follows from $\log(1/y)<1/y-1$. The ratio to twice the frozen term tends to 1 as $x\downarrow0$ by continuity. For constant $F$ it is $x/[y(-\log y)]\sim1/[y(-\log y)]$ as $x\uparrow1$. For profiles satisfying $F(M)\ge F_0$ on $(0,M_0]$ this gives a lower bound and divergence, with no universal leading coefficient.
* **Equal energy** ($u=2x$, $0<x<1/2$). Strict concavity gives $2(\sqrt{1-x}-1)>\sqrt{1-2x}-1$. For constant $F$ the corrections obey $Qx/(1-x)<-(Q/2)\log(1-2x)$. The frozen correction minus the NMG correction, after dividing by $Q/2$, starts at zero with derivative $2x^2/[(1-2x)(1-x)^2]>0$. This ordering need not extend to a larger running source.

For both models $\partial_E\Delta S_1(0)=-(1-\epsilon_0)/T_B(M_0)=-1/T_{\rm sc}(M_0)+O(\epsilon_0^2/T_B(M_0))$. The endpoint divergence concerns the truncated coefficient. A controlled expansion needs $\epsilon$ and $|\epsilon(1-\tfrac12\log M)|$ small across the interval.

## What the displaced area misses

Use $[g]_0^f=g(M_f)-g(M_0)$. The entropy from the displaced BTZ area alone is $G=8\pi^2 r_{\rm lin}/\kappa=S_B+KF(2-\log M)/M$. Direct differentiation and subtraction give
$$
\rho-G'=K\frac{(2-\log M)(F-MF')}{M^2},\qquad
\Delta S_1-[G]_0^f=K\left(\int_{M_f}^{M_0}\frac{F}{M^2}dM
-\left[\frac{F(2-\log M)}M\right]_0^f\right).
$$
For power laws replace the integral by $F_0 J_s/M_0$. Local agreement occurs exactly at $M=e^2$ or $MF'=F$. For constant $F_0$ the finite residual is
$$
K F_0\left[\frac{\log M-1}{M}\right]_0^f.
$$
It is strictly negative for $M_0\le e^2$ and strictly positive for $M_f\ge e^2$. Universal nonvanishing is false. The interval $[2e,4e]$ cancels exactly, and $F\propto M$ cancels on every interval.

**Curvature matters.** From [Ref. 41, Eq. (2)](https://arxiv.org/pdf/2404.10127#page=4), the local gravitational Wald multiplier is $1-(R^t{}_t+R^r{}_r-3R/4)/m_g^2$ by differentiating the Ricci polynomial in the two normal directions. For the circular metric $R^t{}_t=R^r{}_r=-(f''+f'/r)/2$ and $R^\phi{}_\phi=-f'/r$. At the special point this gives
$$
1+2\ell^2(-f''/4+f'/(2r))
=2+\frac{\alpha\ell^2}{r}\left(\log(r/\ell)-\tfrac12\right).
$$
Multiplying by $4\pi^2r_h/\kappa$ and expanding gives $S_{\rm loc}=S_B+KF/M$. Lean takes the reduced multiplier as input and verifies the algebra. Hence $\rho-S_{\rm loc}'=-KF'/M$. For $C^1$ profiles the remaining finite difference is $K\int_{M_f}^{M_0} F'/M\,dM$, zero for constant $F$. Assigning the entire displaced-area residual to quantum matter would therefore overcount the curvature term.

## Cooling threshold

For $p=MF'/F$,
$$
T_1'=\frac{1+2\epsilon(p-1)}{4\pi\ell\sqrt M}.
$$
Loss of mass cools the hole iff the numerator is positive. At $p=1-1/(2\epsilon)$ the slope vanishes and the inverse slope is singular. Below this threshold $C=(2\pi/\kappa)/T_1'<0$. For constant $F$ the formal turning mass is $(2AF_0/\ell)^{2/3}$, where $\epsilon=1/2$. First order alone cannot establish a physical sign reversal there. A reliable conclusion also requires control of derivatives of omitted terms.

## Reproduction

Run `python3 research/scripts/explore_semiclassical_nmg.py` with SymPy and mpmath for symbolic identities, 70-digit quadrature and the comparison table. Run `lake env lean HorizonKinematics/Future/SemiclassicalNMG.lean` for proofs of the truncated model.
