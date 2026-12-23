# Emission from an initially extremal NLED–BTZ black hole

[Section 7 of arXiv:2611.23376v1](https://arxiv.org/pdf/2611.23376v1#page=37) asks which stationary histories leave an outer double zero and how to treat its tunneling pole. The two questions have different answers. A neutral emission changes the identity of the event horizon discontinuously. A local contour at the initial horizon has a finite signed imaginary contribution, but it does not determine the probability of that transition.

## Initial data and exact channel test

Use physical mass and charge, $Q=2\pi q$, and $f=(\kappa/\pi)(m-M)$. Fix $q/\gamma>0$, $\beta>0$, $1<\kappa\beta\ell^2<\mathrm e/2$. Write $w=W_{-1}(-1/(\mathrm e\kappa\beta\ell^2))\in(-2,-1)$ and $r_{\max}$ for the stationary radius on $W_0$. The outer minimum satisfies
$$
R=r_{\min}=-\sqrt2\kappa q\ell^2w/\gamma,\qquad
M=M_e=-2\pi\kappa q^2\ell^2w(w+2)/\gamma^2>0.
$$
Stationarity gives $T_H(R)=0$. Smarr and quadratic homogeneity give $M=\Phi_e Q/2$ and $dM_e/dQ=\Phi_e=2M/Q$.

Let $x(E)=Q_{\rm em}(E)$, $x(0)=0$, $s=1-x/Q>0$, and $u=\sqrt{1-E/M}$ for $0\le E<M$. The gap factors exactly as
$$
\Delta=M s^2-(M-E)=M(s+u)\left(\frac{x_*(E)-x(E)}{Q}\right),
\qquad x_*=Q(1-u).
$$
At final charge $sq$, a positive gap excludes every root at or above $s r_{\max}$ by monotonicity on both sides of $sR$. Zero preserves the double zero. A negative gap gives two simple outer roots provided $M-E<M_{\max}(sq)$, automatic near departure by continuity. This upper bound matters for finite changes.

* **Neutral.** $\Delta=E$. For $0<E<M$, the only positive root is simple and lies in $(0,r_{\max})$. Its limit is the original innermost root $i=r_-(M)$ by strict monotonicity there. The event-horizon entropy therefore jumps by
  $\lim_{E\downarrow0}[S_+(M-E)-S_+(M)]=(4\pi^2/\kappa)(i-R)<0$.
  The smaller horizon survives, so losing the outer pair does not expose the central singularity in this stationary family.
* **Tracking.** $x=x_*$ scales every radius by $u$ since $m(ur,uq)=u^2 m(r,q)$. The running potential is $u\Phi_e$, and $x_*'=Q/(2Mu)$, so $1-\Phi_+x_*'=0$ throughout. The simple-horizon action formula would give $0/0$ here.
* **Transverse.** For $x'(0)=\eta$, $\Delta'(0)=1-\eta\Phi_e$. A positive value destroys the pair immediately. Transverse recovery requires a negative value, the superradiant sign.
* **Linear.** For $x=\eta E$, $\Delta=(1-\eta\Phi_e)E+M(\eta E/Q)^2$. At $\eta=1/\Phi_e$ this is $E^2/(4M)$. Every linear channel with nonnegative initial horizon energy has positive gap for every $E>0$. The horizon interpretation holds within the sector above.

## Tangent recovery and running energy

For $x'(0)=1/\Phi_e$ and $x''(0)=\alpha_2$,
$$
J=\Delta''(0)=\frac{2M}{Q^2}\Phi_e^{-2}-\Phi_e\alpha_2
=\frac1{2M}-\frac{2M}Q\alpha_2 .
$$
Linear splitting requires $J<0$, equivalently $\alpha_2/Q>1/(4M^2)$. For $Q>0$ this gives $\alpha_2>Q/(4M^2)$, with the inequality reversed for $Q<0$. Positive $J$ excludes the pair. At equality the exact channel test still applies. For example, $x=x_*+QkE^3$ gives $\Delta=MkE^3(kE^3-2u)$, so $k>0$ recovers the pair at higher order.

Set $A=m_{rr}(R,q)=\pi f_2/\kappa>0$, $d=\sqrt{-J/A}$ and $v=R/(2M)$. For $J<0$, the roots satisfy $r_\pm^{\rm pair}=sR\pm dE+o(E)$ and separate by $2dE+o(E)$. Indeed, after dividing the radius by $s$, the horizon equation becomes $s^2[m(R+y,q)-M]=-\Delta$. The quadratic term fixes $d$, and the intermediate value theorem gives both branches.

Since $\Phi_r(R,q)=-AR/Q$, evaluating the potential at the moving outer root gives
$$
\lim_{E\downarrow0}\frac{1-\Phi_+(E)x'(E)}E
=J-\Phi_r(R,q)d/\Phi_e=A d(v-d).
$$
**Recovery can have positive running horizon energy.** It is positive for $0<d<v$, negative for $d>v$, and $o(E)$ at $d=v$. Using only the potential at the moving minimum misses the term $Adv$.

## Direct pole and the two-root limit

Use the outgoing phase of [Appendix B, Eq. B.3](https://arxiv.org/pdf/2611.23376v1#page=42). For $y=r-R$, write $f=f_2y^2/2+f_3y^3/6+O(y^4)$ with $f_2>0$. Rationalization gives $\dot r=f_2y^2/4+f_3y^3/12+O(y^4)$. With $N=\varepsilon-e\Phi$ the leading coefficient of $N/\dot r$ is $4N(R)/f_2$ at order $y^{-2}$. Differentiating the regular extension of $y^2N/\dot r$ gives
$$
\mathcal R=-\frac{4e\Phi'_e}{f_2}-\frac{4 f_3 N(R)}{3 f_2^2}.
$$
For NLED–BTZ,
$$
f_2=\frac{2(1+w)}{\ell^2w}>0,\quad
f_3=\frac{\sqrt2\gamma}{\kappa q\ell^4w^2}>0,\quad
\Phi'_e=\frac{\sqrt2(1+w)}{\gamma},\quad
\Phi_e=-\frac{2\kappa q\ell^2 w(w+2)}{\gamma^2},
$$
$$
\mathcal R=-2\sqrt2\ell^2w\frac e\gamma-
\frac{\sqrt2\gamma}{3\kappa q(1+w)^2}(\varepsilon-e\Phi_e).
$$
At threshold the double term cancels and the residue has the sign of $e/\gamma$, positive for a positive-energy threshold probe. For neutral $\varepsilon>0$ it is strictly negative. An upper semicircle from left to right gives $\operatorname{Im}I_{\rm arc}=-\pi\mathcal R$, hence $4\pi f_3\varepsilon/(3 f_2^2)$ for a neutral probe. For nonzero $N(R)$ the double term contributes a real divergence. Reversing orientation flips the signed imaginary part.

For $f_\delta=f_2 y^2/2+f_3y^3/6-c\delta$, $c>0$, the local zeros are
$$
y_\pm=\pm\sqrt{2c\delta/f_2}-\frac{cf_3}{3 f_2^2}\delta+O(\delta^{3/2}).
$$
Their phase residues are $U(y_\pm)/y_\pm$ with $U(y)=2N(R+y)/(f_2+f_3y/2)$. Subtracting the two cubic equations gives
$$
\frac1{y_+}+\frac1{y_-}=\frac{f_3/6}{f_2/2+(f_3/6)(y_++y_-)}.
$$
Thus the sum tends to $2U'(0)+U(0)f_3/(3f_2)=\mathcal R$. A contour enclosing only the outer root generally has a divergent limit. The two-root identity alone cannot select the physical contour, justify a thermal rate at $T_H=0$, or extend the entropy exponent across a branch jump.

## Verification

[Lean](../HorizonKinematics/Future/ExtremalTunneling.lean) proves the stationary results, real asymptotic coefficients, the imaginary integral of the complex principal part, and the two-root limit. For NLED the log argument is positive at $R$ and the square root is taken near 1, so both admit local holomorphic branches. The real coefficients then uniquely determine the Laurent principal part. [SymPy and mpmath](scripts/explore_extremal_tunneling.py) independently check the formulas and test both running-energy signs and the residue sum at 90-digit working precision.
