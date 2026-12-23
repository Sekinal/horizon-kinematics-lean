# Exterior scalar scattering and flux-selected evaporation

[Direction 2, §7](https://arxiv.org/pdf/2611.23376v1#page=38) asks how the exterior affects the net energy and charge losses. The results below concern a minimally coupled **test scalar** on a fixed background and instantaneous evolution through the stationary family. The coupled gravitational and NLED stability problem remains open.

## Radial equation

Write $s=\mu^2$ as a signed mass-squared parameter. For $ds^2=-fdt^2+dr^2/f+r^2d\varphi^2$, the volume density is $r$ at $r>0$. With $D=\partial-ieA$ and $A_t=-\Phi$, the time and angular derivatives of $e^{-i\omega t+im\varphi}R(r)$ have multipliers $-i\Omega$ and $im$, where $\Omega=\omega-e\Phi(r)$. Thus $r^{-1}D_a(rg^{ab}D_b\phi)-s\phi=0$ reduces off the horizon to

$$
\mathcal K[R]=\frac{(rfR')'}r+
\left(\frac{\Omega^2}{f}-\frac{m^2}{r^2}-s\right)R=0.
$$

Let $x=r_*$, $\partial_x=f\partial_r$, $\psi=\sqrt r R$. Using $(\sqrt r)''=-1/(4r^{3/2})$ gives the identity

$$
-\psi_{xx}+(V-\Omega^2)\psi=-f\sqrt r\,\mathcal K[R],\qquad
V=f\left(\frac{m^2}{r^2}+s+\frac{f'}{2r}-\frac{f}{4r^2}\right).
$$

The negative last term is essential. The two equations are equivalent for $r>0$, $f\ne0$. At a regular positive root $R_+$, $V(R_+)=0$ even for a multiple root. See `separate_KG`, `liouville_identity`, `liouville_iff` and `horizon_zero`.

## NLED-BTZ barrier and stability

Use $M_0$ for the metric parameter, $M=\pi M_0/\kappa$ for physical mass, $Q=2\pi q$, $A=\beta\gamma/(\sqrt2 q)>0$, $C=2\sqrt2\kappa q/\gamma$. Substituting $f=r^2/\ell^2-M_0-Cr\log(Ar)$ and $f'=2r/\ell^2-C[1+\log(Ar)]$ gives

$$
V=f\left[s+\frac{3}{4\ell^2}+\frac{m^2+M_0/4}{r^2}
-\frac C{4r}\big(\log(Ar)+2\big)\right],
\qquad
\lim_{r\to\infty}\frac V{r^2}=\frac{s+3/(4\ell^2)}{\ell^2}.
$$

Since $\log(Ar)/r\to0$, $V\to+\infty$ for $s\ell^2>-3/4$. At equality the displayed limit alone leaves the sign undetermined. For neutral $R\sim r^{-\Delta}$ the leading equation is $\Delta(\Delta-2)=s\ell^2$. Real exponents require the [AdS₃ BF bound](https://link.springer.com/article/10.1007/s10714-025-03455-5) $s\ell^2\ge-1$. This permits a negative leading barrier. See `nled_effective`, `ads_limit`, `ads_diverges` and `bf_iff`.

**Sufficient conditions for strict exterior positivity.** Take $q/\gamma>0$, $\beta>0$, $1<\kappa\beta\ell^2<\exp(1)/2$, $M\ge M_e(Q)$, $s\ge0$ and arbitrary $m$. There is a largest root $R_+\ge r_e$ with $r_e$ the larger stationary radius. Beyond $r_e$, $f'$ increases strictly from zero. For $r>R_+$ the mean value theorem yields $0<f(r)<(r-R_+)f'(r)<rf'(r)$. Hence $2rf'-f>0$ and $V>0$, including the exterior of the extremal hole. See `positive_exterior_exists`.

**Energy argument.** For a neutral mode with $\omega=i\sigma$, $\sigma>0$, set $U=V+\sigma^2$. For a classical solution of $\psi_{xx}=U\psi$ on a tortoise interval with continuous real $U$,

$$
\int_a^b\big(|\psi_x|^2+U|\psi|^2\big)\,dx
=\left[\operatorname{Re}(\bar\psi\psi_x)\right]_a^b .
$$

For $V\ge0$ this is strictly positive on any nondegenerate compact interval containing a point with $\psi\ne0$. If the real boundary term tends to zero at each end along an exhaustion, its monotonicity forces it to vanish everywhere. This excludes all such growing modes, including normalizable ones. Square integrability alone need not enforce the boundary condition. For example $e^{\sigma x}$ on $(-\infty,0)$ with $V=0$ is square integrable and satisfies a Robin condition with nonzero boundary term.

At $\omega=0$, $U=V-e^2\Phi^2$. If $U\ge0$ under the same boundary hypotheses, the solution is constant and vanishes if $U$ is positive anywhere. A charged static solution needs this adjusted sign test. The argument does not establish general charged mode stability. See `energy_identity`, `energy_positive`, `VanishingEnds`, `no_imaginary_frequency` and `static_rigidity`.

## Scattering and radiation

For real frequency, $W=(\omega-e\Phi)^2-V$ is real. For two solutions of $\psi_{xx}=-W\psi$, the derivative of $\psi_1\psi_{2,x}-\psi_{1,x}\psi_2$ vanishes by cancellation. Taking the conjugate pair gives the constant current $j=\operatorname{Im}(\bar\psi\psi_x)$. The superposition $Ae^{-ikx}+Be^{ikx}$ has current $k(|B|^2-|A|^2)$.

Assume the wave and its first derivative approach the corresponding free data, with $(A,B)=(1,\mathcal R)$ at an open end $k_\infty>0$ and $(\mathcal T,0)$ at the horizon $k_H=\omega-e\Phi_+$. Matching currents gives

$$
|\mathcal R|^2+\Gamma=1,\qquad
\Gamma=\frac{k_H}{k_\infty}|\mathcal T|^2.
$$

* For $k_H\ge0$, $0\le\Gamma\le1$ and $|\mathcal R|\le1$.
* $|\mathcal R|>1$ exactly when $\mathcal T\ne0$ and $\omega<e\Phi_+$.
* Perfect reflection gives zero net current. For $k_H\ne0$ this forces $\mathcal T=0$ with a purely ingoing horizon. At threshold the current alone places no restriction on $\mathcal T$.

The last result also holds directly for a zero-current boundary without free asymptotics. It precludes steady escape through that boundary. AdS infinity lies at finite $x$, and $\Phi=\sqrt2 r[1-\log(Ar)]/\gamma$ grows in magnitude. A free channel needs an explicit boundary model. See `wronskian_conserved`, `current_conserved`, `current_limit`, `balance`, `ordinary`, `amplification_iff` and `reflecting_current`.

Under the additional [thermal Hawking prescription, Eq. (5)](https://arxiv.org/pdf/hep-th/0409024#page=10) for an open bosonic channel with no incident bath, the spectrum per mode is $d^2N/(dt\,d\omega)=\Gamma/[2\pi(\exp(k_H/T_H)-1)]$ in natural units, with a limit required at threshold. Weight by $\omega$ and $e$, sum and integrate over channels, then subtract any returning flux consistently. This prescription requires a quantum state and a thermal regime. Current conservation alone fixes neither the spectrum nor the net luminosity.

**Numerical check.** The script uses $\kappa=\ell=\gamma=q=e=1$, $\beta=1.1$, $R_+=2.8$, $m=s=0$, ingoing data at $R_++10^{-8}$ and a free lead at $r=4.2$ with $k_\infty=\omega$. Doubling the integration steps from 600 to 1200 changes $|\mathcal R|^2$ by less than $2\times10^{-6}$ for these samples. These values depend on the matching prescription.

| $\omega/\Phi_+$ | $\lvert\mathcal R\rvert^2$ | $\Gamma$ |
|---:|---:|---:|
| 0.5 | 3.67964 | −2.67964 |
| 1 | 1 | 0 |
| 1.5 | 0.10260 | 0.89740 |

## Which trajectories approach outer coalescence?

For $w=W_{-1}$ (outer) or $W_0$ (inner) evaluated at $-1/[\exp(1)\kappa\beta\ell^2]$, the physical critical mass is $M_d(Q)=-\kappa\ell^2w(w+2)Q^2/(2\pi\gamma^2)$. Thus $X=M/M_e$ equals one at outer coalescence and $M_i/M_e>1$ at inner degeneracy, where $Y=M/M_i=1$.

Let $\dot M=-L$, $\dot Q=-J$, $L>0$, $Q\ne0$, $\eta=J/L$. Differentiating either quadratic critical mass gives $\dot M_d=-2M_dJ/Q$, hence

$$
\dot X=-\frac L{M_e}\left(1-\frac{2M}Q\eta\right),
\qquad
\dot Y=-\frac L{M_i}\left(1-\frac{2M}Q\eta\right).
$$

For positive $M,Q,M_e$, the sign of $\dot X$ equals the sign of $\eta-\theta$, $\theta=Q/(2M)$. Below threshold, $X>1$ decreases toward outer coalescence. Above it, $X$ increases. Equality throughout an interval preserves both ratios and any initial degeneracy. For negative $Q$ the inequalities reverse. Instantaneous approach does not imply arrival in finite time.

**Thermal and charged emission.** Suppose $L=L_0+L_q$, $L_0>0$, $L_q\ge0$, $J=cL_q$ with $c=e/\omega$ for a single charged channel at $\omega>0$. The sign of $\dot X$ is exactly that of $(c-\theta)L_q-\theta L_0$. Neutral emission or $c\le\theta$ always decreases $X$. For $c>\theta$, the crossover is $L_q/L_0=\theta/(c-\theta)$, with approach below and retreat above. This comparison also applies to an effective discharge channel once its charge-to-energy flux ratio is specified. It does not compute a Schwinger rate. See `critical_ratios`, `evolution`, `flux_trichotomy`, `preserve_ratio`, `competition_dynamics` and `neutral_dominated`.
