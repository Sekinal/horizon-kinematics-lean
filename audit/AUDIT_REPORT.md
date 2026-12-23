# Comprehensive Audit Report: arXiv:2611.23376v1

**Paper:** *Horizon kinematics and the fine structure induced by finite-energy Hawking radiation*  
**Authors:** M. A. Aguirre Cortés, Moisés Bravo-Gaete, Julio A. Méndez-Zavaleta, and Efraín Rojas Marcial (17 Nov 2026)  
**Verification Method:** 5-agent `gpt-6.3-astra` Codex CLI symbolic/numerical verification swarm + 6-agent `gpt-6.3-astra` Lean 4 (`v4.16.0` + Mathlib) formalization swarm.

---

## Executive Verdict

- **Numbered Equations Audited:** **201** numbered equations across Sections 2–6 and Appendices A–E, plus Footnotes 1–2 and Figures 1–6.
- **Mathematical / Numerical Errors Found in Paper:** **0**
- **Equations with Exact Mathematical Subtleties / Explicit Domain Hypotheses Cataloged:** **54** (all explicitly handled in our Lean 4 formalization)
- **Automated Symbolic & Numerical Checks Passed:** **7,194** checks across 5 reproducible Python scripts (`audit/scripts/verify_*.py`)
- **Lean 4 Formal Verification:** **6,486 lines**, **433 public theorems & lemmas**, **0 `sorry`**, **0 `admit`**, **0 custom axioms** (all 433 checked via `#print axioms` to depend only on standard Lean axioms `propext`, `Classical.choice`, `Quot.sound`).

---

## Section-by-Section Summary

| Audit Scope | Equations | VERIFIED | SUBTLETY | ISSUE | Automated Checks | Verification Script |
|---|---:|---:|---:|---:|---:|---|
| Sec. 2 & App. A–B | 52 | 34 | 18 | 0 | 114 symbolic | `audit/scripts/verify_sec2_appAB.py` |
| Sec. 3 & App. C | 39 | 30 | 9 | 0 | 263 symbolic | `audit/scripts/verify_sec3_appC.py` |
| Sec. 4 & App. D–E | 78 | 58 | 20 | 0 | 5,477 (137 symbolic + 2,951 numeric + 2,389 order) | `audit/scripts/verify_sec4_appDE.py` |
| Sec. 5 & Fig. 6 | 25 | 18 | 7 | 0 | 1,294 (51 symbolic + 644 numeric + 190 bound + PDF curve checks) | `audit/scripts/verify_sec5.py` |
| Sec. 6 & Footnote 2 | 7 + fn. 2 | 7 + fn. 2 | 0 | 0 | 46 checks (36 cases at 80-digit precision) | `audit/scripts/verify_sec6.py` |
| **Total** | **201 + fn.** | **147 + fn.** | **54** | **0** | **7,194** | — |

---

## Key Mathematical & Numerical Verifications

1. **Lagrange–Bürmann & Composed Entropy Coefficients (App. A, Eqs. A.4–A.6):**
   All signs, factorials, and denominators in $a_1, a_2, a_3, a_4$ and $b_1, b_2, b_3$ are exact; under the first law and fixed-charge heat capacity $C_{\mathcal{Q}}$, $b_1, b_2$ reproduce Eq. (2.22); for affine blackening functions $f = c[\mathfrak{m}(r)-\mathcal{M}]$, $d\mathcal{S}/dr_+ = 4\pi/c$ and $b_n = (4\pi/c) a_n$.
2. **Puiseux–Lagrange Series for Degenerate Horizons (Sec. 3, App. C):**
   Double-zero coefficients through $a_3^{(\varepsilon)}$ in Eq. (C.8) (denominators 36, coefficients 3 and $-5$), triple-zero coefficients through $a_3^{(j)}$ in Eq. (C.10) (denominators 12, 48, 60), arbitrary-multiplicity slope Eq. (C.7), critical-curve derivatives Eq. (C.11), quadratic tangency expansion Eq. (C.16), sign flip between Eq. (3.5) and outer coalescence Eq. (C.17), and integrability of the charged integrand Eq. (C.19) for all $n \ge 1$ are all exact.
3. **Nonlinearly Charged BTZ Black Hole & Field Equations (Sec. 4, App. D–E):**
   Plebanski $\mathcal{H}(\mathcal{P})$, constitutive relation $F_{rt} = \mathcal{H}_{\mathcal{P}} P_{rt}$, radial and angular Einstein equations, covariant phase space first law, Euler degree-2 homogeneity, Smarr relation, three-horizon $\widetilde{M} > 0$ and both extremal limits (D.16)–(D.17), Lambert $W$ critical curves, triple-zero collapse at $\kappa\beta\ell^2 = 1$, Footnote 1 persistence of $1 - \eta\Phi_+ > 0$, all emission profiles (4.38)–(4.47), and all Appendix E formulas $\nu(\rho), \sigma(\rho), \mathcal{A}_1, \dots, \mathcal{A}_4$ are exact.
4. **Figures 2–6 Independent Numerical Confirmation:**
   - **Fig. 2** ($\kappa=\ell=\gamma=q=1, \beta=6/5$): $\mathcal{E}_c = \mathcal{M}_i - \mathcal{M}_e = 1.8559126489$ (paper: $\simeq 1.856$).
   - **Figs. 3–4** ($\kappa=\ell=1, \beta=27/20, q=\gamma=4/\pi, \mathcal{Q}=8$): $p \simeq 0.1063$, $\mathcal{E}_s \simeq 3.6477$, and all five coalescence energies $\mathcal{E}_c \simeq 3.9347, 4.0606, 4.0930, 3.9787, 4.0323$ match to all reported digits.
   - **Fig. 5** ($\kappa=\ell=\gamma=q=1, \beta=6/5, \mathcal{E}_r = (\mathcal{M}_i - \mathcal{M}_e)/2$): both the degeneracy-preserving and returning channels reach the exact same final state with $\Delta\mathcal{S}(\mathcal{E}_r) = -14.3033733482$.
   - **Fig. 6**: Exact $\Delta\mathcal{S}(\mathcal{E}_c) = -43.2087925325$ (paper: $\simeq -43.209$), quadratic truncation $-25.9235791827$ (relative error $40.004\%$, paper: $\approx 40\%$), quartic truncation $-30.5279850122$ (relative error $29.348\%$, paper: $\approx 29\%$). All 1,604 extracted vector curve vertices match within $0.024$ PDF points.
5. **Approach to Outer Coalescence (Sec. 5):**
   Both square-root coefficients in Eq. (5.2), concavity bound Eq. (5.4), power-law ODE Eq. (5.10) with finite-time criterion $\nu < 1$, uniform adiabatic cooling lower bound Eq. (5.14), exact NLED convexity inequality $[\partial_r\mathfrak{m}]^2 < 2(\mathfrak{m} - \mathcal{M}_e)\partial_r^2\mathfrak{m}$ and full-gap emission bound Eq. (5.17), both formulas for $\mathcal{E}_{\text{geom}}$ in Eq. (5.22), and triple-degeneracy scaling $\kappa\beta\ell^2 = e^d/(1+d)$ with $d^3$ vs. $d$ contraction in Eq. (5.24) are all exact.
6. **Quantum-Backreacted BTZ Geometry (Sec. 6 & Footnote 2):**
   Exact NLED matching Eq. (6.3) satisfies $\beta\gamma/q = \sqrt{2}/(e\ell) > 0$; perturbative horizon displacement Eq. (6.4) shrinks iff $M > e^2$; logarithms cancel identically in $\delta T_H$ giving Eq. (6.5); emission enhancement Eq. (6.6) and Wald entropy factor $2$ (Footnote 2) hold exactly; the factor of $2$ in the logarithmic term of Eq. (6.7) is exact, positive on $0 < \mathcal{E} < \pi M_0/\kappa$, reproduces $-\mathcal{E}/T_{\text{sc}}(M_0)$ at $O(\varepsilon_q)$, and the exact fixed-$\alpha_0$ NLED exponent obeys the strict global cooling bound $\Delta\mathcal{S}_{\text{NLED}} < -\mathcal{E}/T_H(0)$.

---

## Notable Mathematical Subtleties Identified (and Formalized Explicitly in Lean)

1. **Nondegeneracy in Eq. (3.16):** Reaching a local minimum $f_c(r_e) = f_c'(r_e) = 0$ alone does not guarantee square-root coalescence; strict curvature $f_c''(r_e) > 0$ is essential. Our Lean module `HorizonKinematics/DegenerateHorizons.lean` explicitly formalizes the quartic counterexample $f_c(r) = (r - r_e)^4$, which yields $(\mathcal{E}_c - \mathcal{E})^{1/4}$ coalescence (`quartic_not_square_root`).
2. **Positive-Mass Qualification after Eq. (4.18):** In the $q/\gamma < 0$ convex sector, $\mathfrak{m}(r, q)$ is strictly convex with $\mathfrak{m}(0^+, q) = 0$ and $\mathfrak{m}'(0^+) = -\infty$, so uniqueness of the positive horizon requires $\mathcal{M} > 0$ (negative masses can admit two positive roots). This is explicitly captured in `HorizonKinematics/NLEDBTZ.lean`.
3. **Positive Lower Merger Mass Interval Eq. (4.24):** The condition $1 < \kappa\beta\ell^2 < e/2$ characterizes $0 < \mathcal{M}_e < \mathcal{M}_i$ (ensuring the outer coalescence occurs at positive mass); three-root geometries can still occur for $\kappa\beta\ell^2 \ge e/2$ at nonpositive mass levels.
4. **Regularity & Branch Hypotheses for Eqs. (2.22), (5.10), (5.14), (C.19):** All differentiability, continuity, positivity, and first-zero conditions (e.g., Footnote 1 persistence of $1 - \eta\Phi_+ > 0$ via first-zero argument; uniform adiabatic bound on a closed interval) are stated explicitly as Lean hypotheses without hidden assumptions.
5. **External Citation Note (Sec. 6):** Ref. [41, Eq. (20)] contains a length-normalization discrepancy in its displayed radius formula; Section 6 of the present paper uses the correct normalization throughout.
