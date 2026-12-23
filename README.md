# Horizon Kinematics in Lean 4

Machine-checked Lean 4 (`v4.16.0` + Mathlib) formalization and independent symbolic/numerical audit of:

> **Horizon kinematics and the fine structure induced by finite-energy Hawking radiation**  
> M. A. Aguirre Cortés, Moisés Bravo-Gaete, Julio A. Méndez-Zavaleta, and Efraín Rojas Marcial  
> [arXiv:2611.23376v1 [hep-th]](https://arxiv.org/abs/2611.23376v1) (17 Nov 2026)

---

## Highlights

- **Complete Paper Audit (0 Errors Found):** Every one of the **201 numbered equations**, Footnotes 1–2, and Figures 1–6 was independently verified by a 5-agent `gpt-6.3-astra` Codex CLI verification swarm running **7,194 symbolic and numerical checks** (see [`audit/AUDIT_REPORT.md`](audit/AUDIT_REPORT.md)).
- **Complete Lean 4 Formalization:** Built by a 6-agent `gpt-6.3-astra` Codex CLI swarm into **7 modular Lean 4 files** totaling **6,486 lines** and **433 public theorems & lemmas**.
- **Zero Trust Debt:**
  - `0` uses of `sorry`, `admit`, `sorryAx`, `unsafe`, or `native_decide`
  - `0` custom `axiom` declarations
  - All **433/433** public theorems & lemmas verified via `#print axioms` to depend strictly on Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`)
  - Clean `lake build` with zero errors and zero warnings.

---

## Repository Structure

```text
horizon-kinematics-lean/
├── HorizonKinematics.lean                 # Root import aggregating all 7 modules
├── HorizonKinematics/
│   ├── Basic.lean                         # Core definitions & Lambert W₀ / W₋₁ existence/uniqueness (352 lines, 15 thms)
│   ├── KPWInversion.lean                  # Sec. 2 & App. A–B: KPW tunneling, LB inversion, HJ roots (580 lines, 46 thms)
│   ├── DegenerateHorizons.lean            # Sec. 3 & App. C: Puiseux m=2,3,m, critical curves, C.19 (1,150 lines, 68 thms)
│   ├── NLEDBTZ.lean                       # Sec. 4.1–4.2 & App. D: Plebanski, Einstein eqs, Lambert W, 3-root (1,165 lines, 105 thms)
│   ├── EmissionChannels.lean              # Sec. 4.2–4.3 & App. E: channels, Footnote 1, quartic A₁–A₄ (1,091 lines, 60 thms)
│   ├── OuterCoalescence.lean              # Sec. 5: ODEs, cooling bound (5.14), NLED bound (5.17), scaling (1,424 lines, 90 thms)
│   └── QuantumBTZ.lean                    # Sec. 6 & fn. 2: NMG matching, log cancellation, ΔS_NLED (724 lines, 49 thms)
├── audit/
│   ├── AUDIT_REPORT.md                    # Unified audit report across all 201 equations & 6 figures
│   ├── report_*.md                        # Per-agent audit summaries
│   └── scripts/verify_*.py                # Reproducible SymPy/mpmath verification scripts (7,194 checks)
├── paper/
│   └── paper_spec.md                      # Equation-by-equation specification transcribed from the PDF
├── scripts/
│   └── verify_all.sh                      # End-to-end build + forbidden-token + axiom verification script
├── lakefile.toml
├── lake-manifest.json
└── lean-toolchain                         # leanprover/lean4:v4.16.0
```

---

## Module & Equation Coverage Map

| Lean Module | Paper Scope | Formalized Highlights |
|---|---|---|
| [`HorizonKinematics/Basic.lean`](HorizonKinematics/Basic.lean) | Shared Foundations | Static black hole definitions, `NLEDBTZParams`, affine identity Eq. (4.11), and complete existence/uniqueness proofs (`existsUnique_lambertW0`, `existsUnique_lambertWNeg1`, `lambertW_at_neg_inv_e`) for both real Lambert $W$ branches on $(-1/e, 0)$ without axioms. |
| [`HorizonKinematics/KPWInversion.lean`](HorizonKinematics/KPWInversion.lean) | Sec. 2, App. A & B | Painlevé speed expansion (2.4), neutral & charged KPW FTC path independence (2.9–2.12, 2.26–2.28), affine consistency $\partial_r\mathcal{S} = 4\pi/c$ (A.7–A.8), exact 4th-order Lagrange–Bürmann polynomial inversion $a_1 \dots a_4$ & $b_1 \dots b_3$ (A.4–A.6), heat capacity thermal expansion & global suppression bound $\Delta\mathcal{S} < -\mathcal{E}/T_H$ (2.22–2.23), charged Hessian + nonlinear profile term (2.32–2.33, A.9–A.12), Painlevé massless Hamilton–Jacobi roots & residue (B.1–B.7). |
| [`HorizonKinematics/DegenerateHorizons.lean`](HorizonKinematics/DegenerateHorizons.lean) | Sec. 3, App. C | Double-zero discriminant & Puiseux cancellation through $a_3^{(\varepsilon)}$ (3.1–3.7, C.8), root separation & slope laws, arbitrary multiplicity $m \ge 2$ leading root & slope (C.6–C.7), complex & real triple-zero $m=3$ cancellation through $a_3^{(j)}$ (C.9–C.10), critical curve implicit derivatives (3.8–3.14, C.11–C.16), outer coalescence expansions (3.17–3.20, C.17–C.18), MeasureTheory integrability of Eq. (C.19) for all $n \ge 1$ vs. divergence of bare $1/T_H$ for $n \ge 2$, and quartic counterexample proving strict curvature $f_c''(r_e) > 0$ is necessary in Eq. (3.16). |
| [`HorizonKinematics/NLEDBTZ.lean`](HorizonKinematics/NLEDBTZ.lean) | Sec. 4.1–4.2, App. D | Plebanski $\mathcal{H}(\mathcal{P})$, constitutive relation $F_{rt} = \mathcal{H}_{\mathcal{P}} P_{rt}$, radial & angular Einstein equations (D.2–D.7), exact derivatives $\partial_r^1, \partial_r^2, \partial_r^3, \partial_q$ of $\mathfrak{m}$ (4.18), first law (4.8), covariant phase space variation (D.22), Euler degree-2 homogeneity (4.29), Smarr relation (4.9, D.24), horizon-adapted forms (D.8–D.9), inner degeneracy $\mu(\alpha) > 0$ (D.12), three-horizon $\widetilde{M} > 0$ (D.15) & both extremal limits via `Filter.Tendsto` (D.16–D.17), Lambert $W$ stationary points & positivity equivalence $1 < \kappa\beta\ell^2 < e/2$ (4.19–4.24), 1/2/3-root existence & uniqueness, and triple-zero collapse at $\kappa\beta\ell^2 = 1$ (4.35). |
| [`HorizonKinematics/EmissionChannels.lean`](HorizonKinematics/EmissionChannels.lean) | Sec. 4.2–4.3, App. E | Neutral & charged horizon velocities (4.27, 4.37), signed mass differences (4.36), linear channel classification & delayed splitting $\mathcal{E}_s$ (4.38–4.39), tangent positivity & Footnote 1 persistence of $1 - \eta\Phi_+ > 0$, exponential depletion (4.40) & proportional fractional loss (4.41–4.43) with $0 < p < 1/2$, degeneracy-preserving $p=1/2$ channel (4.44), returning channel (4.45–4.47) sharing the exact final state and tunneling exponent, Appendix E $\nu(\rho), \sigma(\rho) > 0$, inductive derivative tower $\partial_r^n f_0$ (E.3), exact dimensionless equation (E.4), and quartic inversion $\mathcal{A}_1 \dots \mathcal{A}_4$ (E.7) with $O(\mathcal{E}^5)$ asymptotic error (`two_horizon_tunneling`). |
| [`HorizonKinematics/OuterCoalescence.lean`](HorizonKinematics/OuterCoalescence.lean) | Sec. 5 | Charge-independent curvature at $r_{\min}$ and near-extremal coefficients (5.2, 5.8, 5.20), neutral concavity & global bound (5.3–5.5), exact power-law & exponential ODE solutions with finite-time criterion `finite_time_iff` ($\nu < 1$) (5.10, 5.25), adiabaticity scaling (5.11–5.13), **uniform adiabatic cooling lower bound** Eq. (5.14) excluding $T_H = 0$ in finite boundary time, **exact NLED convexity inequality** $[\partial_r\mathfrak{m}]^2 < 2(\mathfrak{m}-\mathcal{M}_e)\partial_r^2\mathfrak{m}$ and **full-gap emission suppression bound** Eq. (5.17), exact $\mathcal{E}_{\text{geom}}$ identity Eq. (5.22), and triple-degeneracy scaling $\kappa\beta\ell^2 = e^d/(1+d)$ with $d^3$ vs. $d$ contraction Eq. (5.24). |
| [`HorizonKinematics/QuantumBTZ.lean`](HorizonKinematics/QuantumBTZ.lean) | Sec. 6 & fn. 2 | Exact NLED–quantum-BTZ matching & reality condition (6.1–6.3), implicit horizon branch (`exists_horizon_branch`, `hasDerivAt_r_h`), horizon shrinking iff $M > e^2$ (6.4), exact logarithm cancellation in $\delta T_H$ & $T_{\text{sc}}/T_B = 1 + \varepsilon_q + O(\varepsilon_q^2)$ (6.5), simultaneous smaller-and-hotter regime, emission ratio enhancement (6.6), NMG Wald entropy factor 2 (Footnote 2), finite-energy $\Delta\mathcal{S}_{\text{NLED}}$ with exact factor-of-2 logarithmic term & $O(\varepsilon_q^2)$ error (6.7), and exact fixed-$\alpha_0$ strict convexity & global cooling bound $\Delta\mathcal{S}_{\text{NLED}} < -\mathcal{E}/T_H(0)$. |

---

## Reproducing Verification

### Build and Axiom Audit (Lean 4)

```bash
# Build all 7 modules (uses Lean 4.16.0 + Mathlib v4.16.0)
lake build

# Run full build + zero-sorry/axiom audit across all 433 theorems
bash scripts/verify_all.sh
```

### Independent Symbolic & Numerical Audit (Python)

```bash
python3 audit/scripts/verify_sec2_appAB.py
python3 audit/scripts/verify_sec3_appC.py
python3 audit/scripts/verify_sec4_appDE.py
python3 audit/scripts/verify_sec5.py
python3 audit/scripts/verify_sec6.py
```
