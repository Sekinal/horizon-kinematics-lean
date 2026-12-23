# Paper Specification: arXiv:2611.23376v1 [hep-th] (17 Nov 2026)

**Title:** Horizon kinematics and the fine structure induced by finite-energy Hawking radiation  
**Authors:** M. A. Aguirre Cortés, Moisés Bravo-Gaete, Julio A. Méndez-Zavaleta, and Efraín Rojas Marcial  
**Target:** Prepared for submission to JCAP

---

## Section 2: KPW probability for finite-energy emission
- **Eq (2.1):** Static metric in $D \ge 3$: $ds^2 = -f(r; \mathcal{M}, \lambda^A) dt^2 + dr^2 / f(r; \mathcal{M}, \lambda^A) + r^2 d\Sigma^2_{D-2,k}$.
- **Eq (2.2):** Initial simple outer event horizon: $f(r_+; \mathcal{M}, \lambda^A) = 0$, $\partial_r f(r_+; \mathcal{M}, \lambda^A) > 0$.
- **Eq (2.3):** Painlevé time: $d\tau = dt + \frac{\sqrt{1-f}}{f} dr$.
- **Eq (2.4):** Outgoing radial null geodesic: $\dot{r} = 1 - \sqrt{1-f} = \frac{1}{2}\partial_r f(r_+)(r - r_+) + O((r - r_+)^2)$.
- **Eq (2.5)-(2.6):** Running mass $\mathcal{M}' = \mathcal{M} - \mathcal{E}'$, $R_+(\mathcal{E}') = r_+(\mathcal{M} - \mathcal{E}', \lambda^A)$, $f[R_+(\mathcal{E}'); \mathcal{M} - \mathcal{E}', \lambda^A] = 0$, $R_+(0) = r_+$.
- **Eq (2.7)-(2.9):** $\operatorname{Im} I = \operatorname{Im}\int_{r_{\text{in}}}^{r_{\text{out}}}\int_{\mathcal{M}}^{\mathcal{M}-\mathcal{E}} \frac{d\mathcal{H}}{\dot{r}} dr$, $T_H(\mathcal{E}') = \frac{1}{4\pi}\partial_r f[R_+(\mathcal{E}'); \mathcal{M}-\mathcal{E}', \lambda^A]$, $\operatorname{Im}\int \frac{dr}{\dot{r}} = -\frac{1}{2T_H(\mathcal{E}')}$, $\operatorname{Im} I = \frac{1}{2}\int_0^{\mathcal{E}} \frac{d\mathcal{E}'}{T_H(\mathcal{E}')}$.
- **Eq (2.10)-(2.12):** First law $d\mathcal{M}' = T_H(\mathcal{E}') d\mathcal{S} + \sum_{a=1}^{n_q} \Phi_a(\mathcal{E}') d\mathcal{Q}^a$. Neutral: $\Delta\mathcal{S} = -\int_0^{\mathcal{E}} \frac{d\mathcal{E}'}{T_H(\mathcal{E}')}$, $\operatorname{Im} I = -\frac{1}{2}\Delta\mathcal{S}$, $\Gamma_{\text{KPW}} \simeq \exp(\Delta\mathcal{S})$.
- **Eq (2.13)-(2.17):** Local mass function $\mathcal{M} = \mathfrak{m}(r)$, $\Delta r_+(\mathcal{E}) = R_+(\mathcal{E}) - r_+$, $h(y) := \mathfrak{m}(r_+) - \mathfrak{m}(r_+ + y)$, $\mathcal{E} = h(\Delta r_+)$, $\partial_y h(0) = -\partial_r \mathfrak{m}(r_+) = \partial_r f / \partial_{\mathcal{M}} f \neq 0$.
  Lagrange-Bürmann:
  - $a_n = \frac{1}{n!}[\partial_y^{n-1}(y/h(y))^n]_{y=0}$, $\Delta r_+ = \sum_{n\ge 1} a_n \mathcal{E}^n$.
  - $b_n = \frac{1}{n!}[\partial_y^{n-1}\{\partial_y \mathcal{S}(r_+ + y, \lambda^A)(y/h(y))^n\}]_{y=0}$, $\Delta\mathcal{S} = \sum_{n\ge 1} b_n \mathcal{E}^n$.
- **Eq (2.18):** Einstein area entropy $\mathcal{S}(r_+) = \frac{\text{Vol}(\Sigma_{D-2,k})}{4G_D} r_+^{D-2}$.
- **Eq (2.19)-(2.21):** Affine mass dependence $f(r; \mathcal{M}, \lambda^A) = c[\mathfrak{m}(r) - \mathcal{M}]$, $c > 0$. Consistency: $d\mathcal{S}/dr_+ = 4\pi/c$. Shift: $f(r; \mathcal{M}-\mathcal{E}, \lambda^A) = f_0(r) + c\mathcal{E}$.
  $\Delta r_+ = -\frac{c\mathcal{E}}{\partial_r f_0(r_+)} - \frac{c^2 \partial_r^2 f_0(r_+)}{2[\partial_r f_0(r_+)]^3}\mathcal{E}^2 + O(\mathcal{E}^3)$.
- **Eq (2.22)-(2.23):** Thermal expansion $\Delta\mathcal{S} = -\frac{\mathcal{E}}{T_H} - \frac{\mathcal{E}^2}{2C_{\mathcal{Q}}T_H^2} + O(\mathcal{E}^3)$, $C_{\mathcal{Q}} := (\partial\mathcal{M}/\partial T_H)_{\mathcal{Q}^a}$. If $C_{\mathcal{Q}} > 0$ throughout simple outer branch, $T_H$ decreases as energy is extracted and $\Delta\mathcal{S} \le -\mathcal{E}/T_H$.
- **Eq (2.24)-(2.33):** Charged emission channel $\mathcal{C}: [0,\mathcal{E}] \to \mathbb{R}^2$, $\mathcal{E}' \mapsto (\mathcal{M}-\mathcal{E}', \mathcal{Q}-\mathcal{Q}_{\text{em}}(\mathcal{E}'))$. $\Phi(r) := -A_t(r)$, $\Phi_+ := \Phi(R_+)$.
  - $\operatorname{Im} I = -\frac{1}{2}\int_{\mathcal{C}} \frac{d\mathcal{M}' - \Phi_+ d\mathcal{Q}'}{T_H} = \frac{1}{2}\int_0^{\mathcal{E}} \frac{1 - \Phi_+(\mathcal{E}')(d\mathcal{Q}_{\text{em}}/d\mathcal{E}')}{T_H(\mathcal{E}')} d\mathcal{E}'$.
  - Path independence: $\Delta\mathcal{S} = \mathcal{S}(\mathcal{M}-\mathcal{E}, \mathcal{Q}-\mathcal{Q}_{\text{em}}, \lambda^A) - \mathcal{S}(\mathcal{M}, \mathcal{Q}, \lambda^A)$.
  - Ordinary positive horizon-energy channel: $d\mathcal{E}' - \Phi_+ d\mathcal{Q}_{\text{em}} > 0$.
  - $h(y; \mathcal{Q}_{\text{em}}) := \mathfrak{m}(r_+, \mathcal{Q}-\mathcal{Q}_{\text{em}}) - \mathfrak{m}(r_+ + y, \mathcal{Q}-\mathcal{Q}_{\text{em}})$, $h(\Delta r_+; \mathcal{Q}_{\text{em}}) = \mathcal{E} + \mathfrak{m}(r_+, \mathcal{Q}-\mathcal{Q}_{\text{em}}) - \mathcal{M}$.
  - Eq (2.32): $\Delta r_+ = \frac{(\partial_{\mathcal{M}} f)\mathcal{E} + (\partial_{\mathcal{Q}} f)\mathcal{Q}_{\text{em}}}{\partial_r f} + \cdots$.
  - Eq (2.33): $\Delta\mathcal{S} = -\frac{\mathcal{E} - \Phi_+\mathcal{Q}_{\text{em}}}{T_H} + \frac{1}{2}[(\partial_{\mathcal{M}}^2\mathcal{S})\mathcal{E}^2 + 2(\partial_{\mathcal{M}}\partial_{\mathcal{Q}}\mathcal{S})\mathcal{E}\mathcal{Q}_{\text{em}} + (\partial_{\mathcal{Q}}^2\mathcal{S})\mathcal{Q}_{\text{em}}^2] + \cdots$.
  - Smooth nonlinear profile with $\mathcal{Q}_{\text{em}}'(0) = \eta$ adds $\frac{\Phi_+}{2T_H}(\partial_{\mathcal{E}}^2 \mathcal{Q}_{\text{em}})(0)\mathcal{E}^2$ to linear-profile expansion.

---

## Appendix A & Appendix B
- **Eq (A.4)-(A.5):**
  - $a_1 = -\frac{1}{\partial_r\mathfrak{m}}$, $a_2 = -\frac{\partial_r^2\mathfrak{m}}{2(\partial_r\mathfrak{m})^3}$, $a_3 = \frac{(\partial_r\mathfrak{m})(\partial_r^3\mathfrak{m}) - 3(\partial_r^2\mathfrak{m})^2}{6(\partial_r\mathfrak{m})^5}$,
  - $a_4 = \frac{10(\partial_r\mathfrak{m})(\partial_r^2\mathfrak{m})(\partial_r^3\mathfrak{m}) - (\partial_r\mathfrak{m})^2\partial_r^4\mathfrak{m} - 15(\partial_r^2\mathfrak{m})^3}{24(\partial_r\mathfrak{m})^7}$.
- **Eq (A.6):**
  - $b_1 = -\frac{\partial_r\mathcal{S}}{\partial_r\mathfrak{m}}$,
  - $b_2 = \frac{(\partial_r\mathfrak{m})(\partial_r^2\mathcal{S}) - (\partial_r^2\mathfrak{m})(\partial_r\mathcal{S})}{2(\partial_r\mathfrak{m})^3}$,
  - $b_3 = \frac{(\partial_r\mathfrak{m})(\partial_r^3\mathfrak{m}) - 3(\partial_r^2\mathfrak{m})^2}{6(\partial_r\mathfrak{m})^5}\partial_r\mathcal{S} + \frac{(\partial_r^2\mathfrak{m})(\partial_r^2\mathcal{S})}{2(\partial_r\mathfrak{m})^4} - \frac{\partial_r^3\mathcal{S}}{6(\partial_r\mathfrak{m})^3}$.
- **Eq (A.7)-(A.8):** $\partial_r\mathfrak{m}(r_+) = -\frac{\partial_r f}{\partial_{\mathcal{M}} f}$, $\partial_r\mathcal{S}(r_+) = -\frac{4\pi}{\partial_{\mathcal{M}} f}$; for affine family $\partial_r\mathcal{S}(r_+) = 4\pi/c$, $b_n = (4\pi/c) a_n$.
- **Eq (A.9)-(A.12):** Charged inverse with $\widetilde{\mathcal{E}} := \mathcal{E} + \mathfrak{m}(r_+, \mathcal{Q}'(\mathcal{E})) - \mathcal{M}$, $\partial_r\mathcal{S} = \frac{\partial_r\mathfrak{m}}{T_H}$, $\partial_{\mathcal{Q}}\mathcal{S} = \frac{\partial_{\mathcal{Q}}\mathfrak{m} - \Phi_+}{T_H}$.
- **Eq (B.1)-(B.7):** Regular gauge $A^{\text{reg}} = A + d\Lambda = A_t d\tau$, $\partial_r\Lambda = A_t\sqrt{1-f}/f$, $I^{\text{reg}} = I + e\Lambda$.
  Massless HJ equation in Painlevé metric: $f p_r^2 - 2\sqrt{1-f}(\varepsilon - e\Phi)p_r - (\varepsilon - e\Phi)^2 = 0$.
  Outgoing solution: $p_r^{\text{out}} = \frac{\varepsilon - e\Phi}{1 - \sqrt{1-f}} = \frac{\varepsilon - e\Phi}{\dot{r}}$.
  Residue: $\dot{r} = 2\pi T_H(\mathcal{E}')y + O(y^2)$, $\Phi(r) = \Phi_+(\mathcal{E}') + O(y)$, giving (B.7).

---

## Section 3 & Appendix C: Degenerate horizons & Puiseux-Lagrange series
- **Eq (3.1)-(3.7):** Double zero $f_0(r_d) = \partial_r f_0(r_d) = 0$, $\partial_r^2 f_0(r_d) \neq 0$.
  Splitting sector: $\partial_r^2 f_0(r_d) < 0$.
  $\Delta r_d^{(\epsilon)}(\mathcal{E}) = \epsilon\sqrt{-\frac{2c\mathcal{E}}{\partial_r^2 f_0(r_d)}} + \frac{c\partial_r^3 f_0(r_d)}{3[\partial_r^2 f_0(r_d)]^2}\mathcal{E} + O(\mathcal{E}^{3/2})$, $\epsilon = \pm 1$.
  Separation: $r_{d,f}^{(+)} - r_{d,f}^{(-)} = 2\sqrt{-\frac{2c\mathcal{E}}{\partial_r^2 f_0(r_d)}} + O(\mathcal{E}^{3/2})$.
  Slopes: $\partial_r f(r_{d,f}^{(\epsilon)}; \mathcal{M}-\mathcal{E}, \lambda^A) = -\epsilon\sqrt{-2c\mathcal{E}\partial_r^2 f_0(r_d)} + O(\mathcal{E})$.
- **Eq (C.1)-(C.10):** Multiplicity $m \ge 2$:
  - $(a_1^{(j)})^m = -\frac{c m!}{\partial_r^m f_0(r_d)}$.
  - Slope: $\partial_r f[r_d + \Delta r_j(\mathcal{E}); \mathcal{M}-\mathcal{E}, \lambda^A] = -\frac{mc}{a_1^{(j)}}\mathcal{E}^{(m-1)/m} + O(\mathcal{E})$.
  - For $m=2$: $a_3^{(\varepsilon)} = \frac{c a_1^{(\varepsilon)}}{36[\partial_r^2 f_0(r_d)]^3}\{3\partial_r^2 f_0(r_d)\partial_r^4 f_0(r_d) - 5[\partial_r^3 f_0(r_d)]^2\}$.
  - For $m=3$: $a_1^{(0)} = \sqrt[3]{-\frac{6c}{\partial_r^3 f_0(r_d)}}$, $\zeta_j = e^{2\pi i j/3}$,
    $a_1^{(j)} = \zeta_j a_1^{(0)}$,
    $a_2^{(j)} = -\frac{\zeta_j^2 [a_1^{(0)}]^2 \partial_r^4 f_0(r_d)}{12 \partial_r^3 f_0(r_d)}$,
    $a_3^{(j)} = [a_1^{(0)}]^3 \left\{ \frac{[\partial_r^4 f_0(r_d)]^2}{48[\partial_r^3 f_0(r_d)]^2} - \frac{\partial_r^5 f_0(r_d)}{60\partial_r^3 f_0(r_d)} \right\}$.
- **Eq (3.8)-(3.14) & (C.11)-(C.16):** Critical mass curve $\mathcal{M}_d(\mathcal{Q}') := \mathfrak{m}[r_d(\mathcal{Q}'), \mathcal{Q}']$, $\partial_r\mathfrak{m}[r_d(\mathcal{Q}'), \mathcal{Q}'] = 0$.
  - $\frac{dr_d}{d\mathcal{Q}'} = -\frac{\partial_r\partial_{\mathcal{Q}}\mathfrak{m}}{\partial_r^2\mathfrak{m}}$, $\frac{d\mathcal{M}_d}{d\mathcal{Q}'} = \partial_{\mathcal{Q}}\mathfrak{m}$, $\frac{d^2\mathcal{M}_d}{d\mathcal{Q}'^2} = \partial_{\mathcal{Q}}^2\mathfrak{m} - \frac{(\partial_r\partial_{\mathcal{Q}}\mathfrak{m})^2}{\partial_r^2\mathfrak{m}}$.
  - $\Delta\mathcal{M}_d := \mathcal{M}_d(\mathcal{Q}-\mathcal{Q}_{\text{em}}) - (\mathcal{M}-\mathcal{E})$. Discriminant $-2(\partial_r^2\mathfrak{m})\Delta\mathcal{M}_d$.
  - Eq (3.12): $r_{d,f}^{(\epsilon)} = r_d[\mathcal{Q}'(\mathcal{E})] + \epsilon\sqrt{-\frac{2\Delta\mathcal{M}_d}{\partial_r^2\mathfrak{m}}} + \frac{\partial_r^3\mathfrak{m}}{3(\partial_r^2\mathfrak{m})^2}\Delta\mathcal{M}_d + O(|\Delta\mathcal{M}_d|^{3/2})$.
  - Eq (3.13) & (C.16): $\Delta\mathcal{M}_d(\mathcal{E}) = (1 - \eta \frac{d\mathcal{M}_d}{d\mathcal{Q}})\mathcal{E} + \frac{1}{2}[\eta^2 \frac{d^2\mathcal{M}_d}{d\mathcal{Q}^2} - \frac{d\mathcal{M}_d}{d\mathcal{Q}}(\partial_{\mathcal{E}}^2\mathcal{Q}_{\text{em}})(0)]\mathcal{E}^2 + O(\mathcal{E}^3)$.
  - Eq (3.14): If $\partial_{\mathcal{Q}}\mathfrak{m}(r, \mathcal{Q}) = \Phi(r)$, then $d\mathcal{M}_d/d\mathcal{Q} = \Phi_d := \Phi[r_d(\mathcal{Q})]$.
- **Eq (3.15)-(3.20) & (C.17)-(C.19):** Outer coalescence:
  - $\mathcal{M}_i := \mathfrak{m}(r_d)$, $\mathcal{M}_e := \mathfrak{m}(r_e)$, $\mathcal{E}_c = \mathcal{M}_i - \mathcal{M}_e > 0$.
  - $f_c(r) := f_0(r) + c\mathcal{E}_c$, $f_c(r_e) = \partial_r f_c(r_e) = 0$, $\partial_r^2 f_c(r_e) > 0$.
  - $R_+(\mathcal{E}) = r_e + \sqrt{\frac{2c}{\partial_r^2 f_c(r_e)}}(\mathcal{E}_c - \mathcal{E})^{1/2} - \frac{c\partial_r^3 f_c(r_e)}{3[\partial_r^2 f_c(r_e)]^2}(\mathcal{E}_c - \mathcal{E}) + O((\mathcal{E}_c - \mathcal{E})^{3/2})$.
  - $T_H(\mathcal{E}) = \frac{\sqrt{2c\partial_r^2 f_c(r_e)}}{4\pi}(\mathcal{E}_c - \mathcal{E})^{1/2} + O(\mathcal{E}_c - \mathcal{E})$.
  - $\Delta\mathcal{S}(\mathcal{E}) = \Delta\mathcal{S}(\mathcal{E}_c) + 4\pi\sqrt{\frac{2}{c\partial_r^2 f_c(r_e)}}(\mathcal{E}_c - \mathcal{E})^{1/2} + O(\mathcal{E}_c - \mathcal{E})$.
  - Charged: $\Delta\mathcal{M}_e(\mathcal{E}') := \mathcal{M}_e[\mathcal{Q}-\mathcal{Q}_{\text{em}}(\mathcal{E}')] - \mathcal{M} + \mathcal{E}' < 0$, $T_H(\mathcal{E}) = \frac{c}{4\pi}\sqrt{-2\partial_r^2\mathfrak{m}\Delta\mathcal{M}_e} + O(|\Delta\mathcal{M}_e|)$.
  - Eq (C.19): For $\Delta\mathcal{M}_e \sim -K(\mathcal{E}_c - \mathcal{E})^n$, $\frac{1-\Phi_+(\partial_{\mathcal{E}}\mathcal{Q}_{\text{em}})}{T_H} = -\frac{d}{d\mathcal{E}}\mathcal{S}[R_+(\mathcal{E}), \mathcal{Q}'(\mathcal{E})] = O(1) + O((\mathcal{E}_c-\mathcal{E})^{n/2-1})$, integrable for every $n \ge 1$.

---

## Section 4 & Appendix D & Appendix E: Nonlinearly charged BTZ black hole
- **Eq (4.1)-(4.4):** Metric $ds^2 = -f(r)dt^2 + dr^2/f(r) + r^2 d\varphi^2$,
  - $f(r) = \frac{r^2}{\ell^2} - M - \frac{2\sqrt{2}\kappa q r}{\gamma}\ln\left(\frac{\beta\gamma r}{\sqrt{2}q}\right)$,
  - $A = \frac{\sqrt{2}r}{\gamma}\left[\ln\left(\frac{\beta\gamma r}{\sqrt{2}q}\right) - 1\right] dt$,
  - Reality condition $\frac{\beta\gamma}{q} > 0$, multihorizon $q/\gamma > 0$ and $\beta > 0$.
- **Eq (D.1)-(D.7):** Plebanski $\mathcal{H}(\mathcal{P}) = \frac{\beta\sqrt{-4\mathcal{P}}}{|\beta\gamma|}\left[1 - \ln\left(\frac{\sqrt{-4\mathcal{P}}}{|\beta\gamma|}\right)\right]$ for $\mathcal{P} < 0$.
  - $rP^{rt} = q$, $P_{rt} = -q/r$, $\mathcal{P}(r) = -q^2/(2r^2)$.
  - $F_{rt} = \partial_r A_t = \frac{\sqrt{2}}{\gamma}\ln\left(\frac{\beta\gamma r}{\sqrt{2}q}\right)$.
  - Radial Einstein eq: $\frac{\partial_r f(r)}{2r} - \frac{1}{\ell^2} = -\kappa\mathcal{H}[\mathcal{P}(r)] = -\frac{\sqrt{2}\kappa q}{\gamma r}\left[1 + \ln\left(\frac{\beta\gamma r}{\sqrt{2}q}\right)\right]$.
  - Angular Einstein eq: $\frac{1}{2}\partial_r^2 f(r) - \frac{1}{\ell^2} = \kappa T^\varphi_\varphi = \kappa(2\mathcal{P}\mathcal{H}_{\mathcal{P}} - \mathcal{H})$.
- **Eq (4.5)-(4.11) & (D.18)-(D.24):**
  - $\mathcal{M} = \frac{\pi M}{\kappa}$, $\mathcal{Q} = 2\pi q$, $\mathcal{S} = \frac{4\pi^2}{\kappa} r_+$.
  - $T_H = \frac{\partial_r f(r_+)}{4\pi} = \frac{r_+}{2\pi\ell^2} - \frac{\sqrt{2}\kappa q}{2\pi\gamma}\left[\ln\left(\frac{\beta\gamma r_+}{\sqrt{2}q}\right) + 1\right]$.
  - $\Phi_e = -A_t(r_+) = \frac{\sqrt{2}r_+}{\gamma}\left[1 - \ln\left(\frac{\beta\gamma r_+}{\sqrt{2}q}\right)\right]$.
  - First law: $d\mathcal{M} = T_H d\mathcal{S} + \Phi_e d\mathcal{Q}$. Smarr relation: $\mathcal{M} = \frac{1}{2}(T_H\mathcal{S} + \Phi_e\mathcal{Q})$.
  - $\mathfrak{m}(r,q) := \frac{\pi}{\kappa}\left[\frac{r^2}{\ell^2} - \frac{2\sqrt{2}\kappa q r}{\gamma}\ln\left(\frac{\beta\gamma r}{\sqrt{2}q}\right)\right]$, $f(r; \mathcal{M}, q) = \frac{\kappa}{\pi}[\mathfrak{m}(r,q) - \mathcal{M}]$.
  - Homogeneity (4.29): $\mathfrak{m}(\lambda r, \lambda q) = \lambda^2 \mathfrak{m}(r,q)$ for $\lambda > 0$.
- **Eq (D.8)-(D.17):** Horizon-adapted parametrizations:
  - (D.8) one root $r_+$; (D.9) two roots $0 < r_- < r_+$;
  - (D.11)-(D.12): $\alpha = r_-/r_+ \in (0,1)$, $\mu = M\ell^2/r_+^2$, $\mu(\alpha) = \frac{\alpha(1-\alpha+\alpha\ln\alpha)}{\alpha-1-\ln\alpha}$.
  - (D.14)-(D.15): $\tilde{r}_- = r_-/r_+$, $\tilde{r}_0 = r_0/r_+$, $0 < \tilde{r}_- < \tilde{r}_0 < 1$,
    $\widetilde{M} = \frac{r_+^2 \tilde{r}_0 \tilde{r}_-}{\ell^2} \frac{(1-\tilde{r}_-)\ln\tilde{r}_0 - (1-\tilde{r}_0)\ln\tilde{r}_-}{\tilde{r}_-(1-\tilde{r}_0)\ln\tilde{r}_- - \tilde{r}_0(1-\tilde{r}_-)\ln\tilde{r}_0} > 0$.
  - (D.16) $\lim_{\tilde{r}_0\to\tilde{r}_-} \widetilde{M} = \frac{r_+^2}{\ell^2}\mu(\alpha) > 0$.
  - (D.17) $\lim_{\tilde{r}_0\to 1} \widetilde{M} = \frac{r_+^2\tilde{r}_-}{\ell^2}\frac{\tilde{r}_- - 1 - \ln\tilde{r}_-}{1 - \tilde{r}_- + \tilde{r}_-\ln\tilde{r}_-} > 0$.
- **Eq (4.18)-(4.24):** Derivatives of $\mathfrak{m}$:
  - $\partial_r\mathfrak{m} = \frac{\pi}{\kappa}\left(\frac{2r}{\ell^2} - \frac{2\sqrt{2}\kappa q}{\gamma}\left[\ln\left(\frac{\beta\gamma r}{\sqrt{2}q}\right) + 1\right]\right)$,
  - $\partial_r^2\mathfrak{m} = \frac{\pi}{\kappa}\left(\frac{2}{\ell^2} - \frac{2\sqrt{2}\kappa q}{\gamma r}\right)$,
  - $\partial_r^3\mathfrak{m} = \frac{2\sqrt{2}\pi q}{\gamma r^2}$.
  - $w_k := W_k\left(-\frac{1}{e\kappa\beta\ell^2}\right)$ for $k = 0, -1$, where $\kappa\beta\ell^2 > 1$, $-1 < w_0 < 0$, $w_{-1} < -1$.
  - $r_{\max} = -\frac{\sqrt{2}\kappa q\ell^2}{\gamma} w_0$, $r_{\min} = -\frac{\sqrt{2}\kappa q\ell^2}{\gamma} w_{-1}$.
  - $\mathcal{M}_i = -\frac{2\pi\kappa q^2\ell^2}{\gamma^2} w_0(w_0+2)$, $\mathcal{M}_e = -\frac{2\pi\kappa q^2\ell^2}{\gamma^2} w_{-1}(w_{-1}+2)$.
  - Positivity of $\mathcal{M}_e$: $1 < \kappa\beta\ell^2 < e/2 \iff -2 < w_{-1} < -1 \iff 0 < \mathcal{M}_e < \mathcal{M}_i$.
- **Eq (4.25)-(4.47):**
  - Fig 2 sampling: $\kappa=\ell=\gamma=q=1, \beta=6/5 \implies \mathcal{E}_c = \mathcal{M}_i - \mathcal{M}_e \simeq 1.856$.
  - Scaling (4.30)-(4.31): $r_a(\mathcal{M}', q') = \frac{q'}{q} r_a(\mathcal{M}' q^2/q'^2, q)$, $\Delta\mathcal{S}_\lambda(\lambda^2\mathcal{E}) = \lambda\Delta\mathcal{S}(\mathcal{E})$.
  - Critical curves (4.32)-(4.33): $\mathcal{M}_i(\mathcal{Q}) = -\frac{\kappa\ell^2\mathcal{Q}^2}{2\pi\gamma^2} w_0(w_0+2)$, $\mathcal{M}_e(\mathcal{Q}) = -\frac{\kappa\ell^2\mathcal{Q}^2}{2\pi\gamma^2} w_{-1}(w_{-1}+2)$.
  - Triple-zero limit (4.35): $\kappa\beta\ell^2 = 1 \implies w_0 = w_{-1} = -1$, $r_t = \frac{\sqrt{2}\kappa q\ell^2}{\gamma}$, $\mathcal{M}_t = \frac{2\pi\kappa q^2\ell^2}{\gamma^2}$, $f(r_t) = f'(r_t) = f''(r_t) = 0, f'''(r_t) > 0$.
  - Signed mass differences (4.36): $\Delta\mathcal{M}_l(\mathcal{E}) = \mathcal{M}_l(\mathcal{Q})[1 - \mathcal{Q}_{\text{em}}(\mathcal{E})/\mathcal{Q}]^2 - \mathcal{M}_i(\mathcal{Q}) + \mathcal{E}$.
  - Root velocity (4.37): $\frac{dr_a}{d\mathcal{E}} = -\frac{1 - \Phi(r_a) d\mathcal{Q}_{\text{em}}/d\mathcal{E}}{\partial_r\mathfrak{m}[r_a, q(\mathcal{E})]}$.
  - Linear channel (4.38)-(4.39): $\Delta\mathcal{M}_i(\mathcal{E}) = (1 - \frac{2\eta\mathcal{M}_i}{\mathcal{Q}})\mathcal{E} + \frac{\eta^2\mathcal{M}_i}{\mathcal{Q}^2}\mathcal{E}^2$; at tangent $\eta = \mathcal{Q}/(2\mathcal{M}_i)$, $1-\eta\Phi_+ = \frac{r_+\partial_r\mathfrak{m}(r_+,q)}{2\mathcal{M}_i} > 0$; Footnote 1: if $1-\eta\Phi_+ = 0$ then $d(1-\eta\Phi_+)/d\mathcal{E} = \frac{\eta^2 R_+}{\sqrt{2}\pi\gamma q(\mathcal{E})} > 0$; delayed splitting $\mathcal{E}_s = \frac{\mathcal{Q}^2}{\eta^2\mathcal{M}_i}(\frac{2\eta\mathcal{M}_i}{\mathcal{Q}} - 1)$.
  - Exponential depletion (4.40), Proportional fractional loss (4.41), Endpoint relations (4.42)-(4.43): $\mathcal{E}_c = \mathcal{M}_i - \mathcal{M}_e s_f^2$, $\frac{\mathcal{Q}_{\text{res}}}{\mathcal{Q}} = \frac{s_f - e^{-a}}{1 - e^{-a}}$, $p = \frac{\ln s_f}{\ln[(\mathcal{M}_e/\mathcal{M}_i)s_f^2]} \in (0, 1/2)$.
  - Fig 3 & 4 numerical values: $\kappa=\ell=1, \beta=27/20, q=\gamma=4/\pi, \mathcal{Q}=8$, $p\simeq 0.1063$, $\mathcal{E}_s\simeq 3.6477$, $\mathcal{E}_c \simeq 3.9347, 4.0606, 4.0930, 3.9787, 4.0323$.
  - Degeneracy-preserving channel (4.44): $\mathcal{Q}_{\text{em}}(\mathcal{E}) = \mathcal{Q}[1 - \sqrt{1 - \mathcal{E}/\mathcal{M}_i}]$, outer factor $\frac{r_+\partial_r\mathfrak{m}(r_+,q)}{2\mathcal{M}_i}$.
  - Returning channel (4.45)-(4.47): $\mathcal{Q}_{\text{em}}(\mathcal{E}) = \mathcal{Q}[1 - \sqrt{1 - \mathcal{E}^2/(\mathcal{M}_i\mathcal{E}_r)}]$, $\Delta\mathcal{M}_i(\mathcal{E}) = \mathcal{E}(1 - \mathcal{E}/\mathcal{E}_r)$, $\Delta\mathcal{S}(\mathcal{E}_r) = \mathcal{S}(0)[\sqrt{1 - \mathcal{E}_r/\mathcal{M}_i} - 1]$.
- **Appendix E (E.1)-(E.7):**
  - $\rho := r_+/r_- > 1$, $\nu(\rho) := \frac{2\sqrt{2}\kappa q\ell^2}{\gamma r_+} = \frac{(\rho-1)^2}{\rho(1-\rho+\rho\ln\rho)}$, $\sigma(\rho) := \frac{\ell^2}{r_+}\partial_r f_0(r_+) = \frac{(\rho-1)[(\rho+1)\ln\rho - 2(\rho-1)]}{\rho(1-\rho+\rho\ln\rho)}$.
  - $\partial_r^n f_0(r) = (-1)^{n+1}(n-2)!\frac{2\sqrt{2}\kappa q}{\gamma r^{n-1}}$ for $n \ge 3$.
  - Exact dimensionless eq (E.4): $0 = u + \sigma x + x^2 + \nu[x - (1+x)\ln(1+x)]$.
  - Coefficients (E.7):
    $\mathcal{A}_1 = -1/\sigma$,
    $\mathcal{A}_2 = -(1 - \nu/2)/\sigma^3$,
    $\mathcal{A}_3 = (\sigma\nu/6 - 2(1-\nu/2)^2)/\sigma^5$,
    $\mathcal{A}_4 = \frac{1}{\sigma^7}\left[-5(1-\nu/2)^3 + \frac{5}{6}\sigma\nu(1-\nu/2) + \frac{1}{12}\sigma^2\nu\right]$.

---

## Section 5: Approach to outer coalescence
- **Eq (5.1)-(5.5):**
  - $R_+(\mathcal{E}) = r_{\min}[q(\mathcal{E})] + \ell\sqrt{\frac{\kappa w_{-1}}{\pi(1+w_{-1})}}\sqrt{-\Delta\mathcal{M}_e} + O(|\Delta\mathcal{M}_e|)$,
  - $T_H(\mathcal{E}) = \frac{1}{2\pi\ell}\sqrt{\frac{\kappa(1+w_{-1})}{\pi w_{-1}}}\sqrt{-\Delta\mathcal{M}_e} + O(|\Delta\mathcal{M}_e|)$.
  - Neutral concavity: $\frac{d^2\Delta\mathcal{S}}{d\mathcal{E}^2} = \frac{1}{T_H^2}\frac{dT_H}{d\mathcal{E}} < 0$, global bound $\Delta\mathcal{S}(\mathcal{E}) < -\mathcal{E}/T_H(0)$ for $0 < \mathcal{E} \le \mathcal{E}_c$.
  - Fig 6: $\kappa=\ell=\gamma=q=1, \beta=6/5$, $\Delta\mathcal{S}(\mathcal{E}_c) \simeq -43.209$, quadratic & quartic relative errors ~40% and 29%.
  - Limiting exponent (5.5): $\lim_{\mathcal{E}\to\mathcal{E}_c^-} \ln\Gamma_{\text{KPW}} \simeq \frac{4\pi^2}{\kappa}[r_{\min}(\mathcal{Q}_f/(2\pi)) - r_+]$.
- **Eq (5.6)-(5.14):**
  - $L_{\text{rad}} = -d\mathcal{M}'/dt > 0$, $J_{\text{rad}} = -d\mathcal{Q}'/dt$, $d\mathcal{S}/dt = -(L_{\text{rad}}-\Phi_+ J_{\text{rad}})/T_H$.
  - $\Delta\mathcal{E}(t) := \mathcal{E}_c - \mathcal{E}(t) > 0$, $d\Delta\mathcal{E}/dt = -L_{\text{rad}}$.
  - $-\Delta\mathcal{M}_e \sim K(\Delta\mathcal{E})^n$, $T_H \sim A_T (\Delta\mathcal{E})^{n/2}$, $A_T := \frac{1}{2\pi\ell}\sqrt{\frac{\kappa K(1+w_{-1})}{\pi w_{-1}}} > 0$.
  - Power-law $L_{\text{rad}} = L_0(\Delta\mathcal{E})^\nu$: exact solution (5.10), finite time iff $\nu < 1$ with $t_c - t_0 = (\Delta\mathcal{E}_0)^{1-\nu}/[(1-\nu)L_0]$.
  - Adiabaticity $\epsilon_{\text{ad}} := \frac{|dT_H/dt|}{2\pi T_H^2} \sim \frac{nL_0}{4\pi A_T}(\Delta\mathcal{E})^{\nu-1-n/2}$. Breakdown scale $\Delta\mathcal{E}_{\text{ad}} = \left(\frac{nL_0}{4\pi A_T \epsilon_*}\right)^{1/(1+n/2-\nu)}$.
  - Uniform bound (5.14): $\epsilon_{\text{ad}} \le \epsilon_* \implies |d(1/T_H)/dt| \le 2\pi\epsilon_* \implies T_H(t) \ge \frac{T_H(t_0)}{1 + 2\pi\epsilon_* T_H(t_0)(t-t_0)}$.
- **Eq (5.15)-(5.25):**
  - Neutral ($K=1, n=1$): $\mathcal{S} - \mathcal{S}_e = \frac{2\sqrt{\Delta\mathcal{E}}}{A_T} + O(\Delta\mathcal{E})$, $C_{\mathcal{Q}} = \frac{2\sqrt{\Delta\mathcal{E}}}{A_T} + O(\Delta\mathcal{E})$.
  - $\Delta\mathcal{S}_\omega = \frac{2}{A_T}[\sqrt{\Delta\mathcal{E}-\omega} - \sqrt{\Delta\mathcal{E}}] + O(\omega)$.
  - Exact NLED inequality: for $r > r_{\min}$, $[\partial_r\mathfrak{m}(r)]^2 < 2[\mathfrak{m}(r)-\mathcal{M}_e]\partial_r^2\mathfrak{m}(r)$, implying $T_H/\sqrt{\Delta\mathcal{E}}$ strictly increases, hence exact bound (5.17):
    $-\Delta\mathcal{S}_\omega > \frac{\omega}{T_H} \frac{2}{1 + \sqrt{1 - \omega/\Delta\mathcal{E}}}$ for $0 < \omega \le \Delta\mathcal{E}$.
  - Relative quadratic correction (5.18): $\frac{\omega}{2C_{\mathcal{Q}}T_H} = \frac{\omega}{4\Delta\mathcal{E}}[1 + O(\sqrt{\Delta\mathcal{E}})]$.
  - Scales (5.20)-(5.24): $A_T^2 = \frac{\kappa(1+w_{-1})}{4\pi^3\ell^2 w_{-1}}$, cubic/quadratic ratio $\frac{\mathcal{S}-\mathcal{S}_e}{3\mathcal{S}_e|1+w_{-1}|}$,
    $\mathcal{E}_{\text{geom}} := \frac{A_T^2}{4}[\mathcal{S}_e|1+w_{-1}|]^2 = \frac{2\pi\kappa q^2\ell^2}{\gamma^2}|w_{-1}||1+w_{-1}|^3$.
    Triple-degeneracy parameter $d := |1+w_{-1}| \in (0,1)$: $\kappa\beta\ell^2 = e^d/(1+d)$, $d \sim \sqrt{2(\kappa\beta\ell^2 - 1)}$,
    $A_T^2 \sim \frac{\kappa}{4\pi^3\ell^2}d$, $\mathcal{E}_{\text{geom}} \sim \frac{2\pi\kappa q^2\ell^2}{\gamma^2}d^3$.
  - Marginal case $n=1, \nu=3/2$ (5.25): $\Delta\mathcal{E}(t) = [(\Delta\mathcal{E}_0)^{-1/2} + \frac{L_0}{2}(t-t_0)]^{-2}$, $T_H(t) = \frac{A_T}{(\Delta\mathcal{E}_0)^{-1/2} + L_0(t-t_0)/2}$.

---

## Section 6: Horizon emission from the quantum-backreacted BTZ geometry
- **Eq (6.1)-(6.3):**
  - $f_{\text{sc}}(r; M) = \frac{r^2}{\ell^2} - M + \alpha_{\text{sc}}(M) r \ln\left(\frac{r}{e\ell}\right)$, $\alpha_{\text{sc}}(M) := \frac{2N\ell_p F_{\text{sc}}(M)}{M\ell^2} > 0$.
  - Matching to Eq (4.2): $\frac{q}{\gamma} = -\frac{\alpha_{\text{sc}}(M)}{2\sqrt{2}\kappa}$, $\beta = -\frac{\alpha_{\text{sc}}(M)}{2e\kappa\ell}$.
- **Eq (6.4)-(6.6):**
  - $r_B := \ell\sqrt{M}$, $\varepsilon_q(M) := \frac{\alpha_{\text{sc}}(M)\ell}{2\sqrt{M}} = \frac{N\ell_p F_{\text{sc}}(M)}{\ell M^{3/2}}$.
  - $\frac{r_h}{r_B} = 1 + \varepsilon_q(1 - \ln\sqrt{M}) + O(\varepsilon_q^2)$.
  - $4\pi\delta T_H = \frac{2(r_h - r_B)}{\ell^2} + \alpha_{\text{sc}}\ln(r_B/\ell) = \alpha_{\text{sc}}$ (logarithms cancel!).
  - $\frac{T_{\text{sc}}}{T_B} = 1 + \varepsilon_q + O(\varepsilon_q^2)$, $T_B := \frac{\sqrt{M}}{2\pi\ell}$.
  - $\ln\left(\frac{\mathcal{R}_H^{\text{sc}}(\omega)}{\mathcal{R}_H^{\text{BTZ}}(\omega)}\right) = \frac{2\pi N\ell_p F_{\text{sc}}(M)}{M^2}\omega + O\left(\frac{\omega}{T_B}\varepsilon_q^2\right)$.
- **Footnote 2:** For NMG at $m_g^2\ell^2 = -1/2$, Wald entropy $\mathcal{S}_{\text{NMG}} = (1 - 1/(2m_g^2\ell^2))\mathcal{S}_E = 2\mathcal{S}_E$.
- **Eq (6.7):** Fixed $\alpha_0 := \alpha_{\text{sc}}(M_0)$, $M_f = M_0 - \frac{\kappa\mathcal{E}}{\pi} > 0$:
  - $\Delta\mathcal{S}_{\text{NLED}} = \frac{4\pi^2\ell\sqrt{M_0}}{\kappa}\left[\sqrt{1 - \frac{\kappa\mathcal{E}}{\pi M_0}} - 1\right] - \frac{2\pi^2 N\ell_p F_{\text{sc}}(M_0)}{\kappa M_0}\ln\left(1 - \frac{\kappa\mathcal{E}}{\pi M_0}\right) + O[\varepsilon_q(M_0)^2]$.
  - Second term positive for $0 < \mathcal{E} < \pi M_0/\kappa$; small-$\mathcal{E}$ limit reproduces $-\mathcal{E}/T_{\text{sc}}(M_0)$ to first order in $\varepsilon_q(M_0)$.
  - Along fixed-$\alpha_0$ continuation: $\partial_r^2 f = 2/\ell^2 + \alpha_0/r > 0 \implies$ exact $\Delta\mathcal{S}_{\text{NLED}} < -\mathcal{E}/T_H(0)$.
