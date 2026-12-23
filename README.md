# Horizon Kinematics in Lean 4

Machine-checked Lean 4 (`v4.16.0` + Mathlib) formalization, independent symbolic/numerical audit, and full Section 7 future-directions research extension of:

> **Horizon kinematics and the fine structure induced by finite-energy Hawking radiation**  
> M. A. Aguirre Cortés, Moisés Bravo-Gaete, Julio A. Méndez-Zavaleta, and Efraín Rojas Marcial  
> [arXiv:2611.23376v1 [hep-th]](https://arxiv.org/abs/2611.23376v1) (17 Nov 2026)

---

## Highlights

- **Complete Paper Audit (0 Errors Found):** Every one of the **201 numbered equations**, Footnotes 1–2, and Figures 1–6 was independently verified by a 5-agent `gpt-6.3-astra` Codex CLI swarm running **7,194 symbolic and numerical checks** (see [`audit/AUDIT_REPORT.md`](audit/AUDIT_REPORT.md)).
- **Complete Paper Formalization (7 Modules):** Built by a 6-agent `gpt-6.3-astra` Codex CLI swarm into **6,486 lines** and **433 public theorems & lemmas** covering Sections 2–6 and Appendices A–E.
- **All 6 Section 7 Future Directions Tackled & Formalized (6 Modules):** Built by a second 6-agent `gpt-6.3-astra` research & formalization swarm into **4,952 additional lines** and **314 new public theorems & lemmas**, backed by 6 research memos and 6 SymPy/mpmath exploration scripts (see [`research/FUTURE_WORK_SUMMARY.md`](research/FUTURE_WORK_SUMMARY.md)).
- **Zero Trust Debt (Total: 13 Modules, 11,438 Lines, 747 Public Theorems & Lemmas):**
  - `0` uses of `sorry`, `admit`, `sorryAx`, `unsafe`, or `native_decide`
  - `0` custom `axiom` declarations
  - All **747/747** public theorems & lemmas verified via `#print axioms` to depend strictly on Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`)
  - Clean `lake build` with zero errors and zero warnings.

---

## Repository Structure

```text
horizon-kinematics-lean/
├── HorizonKinematics.lean                           # Root import aggregating all 13 modules
├── HorizonKinematics/
│   ├── Basic.lean                                   # Core definitions & Lambert W₀ / W₋₁ (352 lines, 15 thms)
│   ├── KPWInversion.lean                            # Sec. 2 & App. A–B (580 lines, 46 thms)
│   ├── DegenerateHorizons.lean                      # Sec. 3 & App. C (1,150 lines, 68 thms)
│   ├── NLEDBTZ.lean                                 # Sec. 4.1–4.2 & App. D (1,165 lines, 105 thms)
│   ├── EmissionChannels.lean                        # Sec. 4.2–4.3 & App. E (1,091 lines, 60 thms)
│   ├── OuterCoalescence.lean                        # Sec. 5 (1,424 lines, 90 thms)
│   ├── QuantumBTZ.lean                              # Sec. 6 & fn. 2 (724 lines, 49 thms)
│   ├── Future.lean                                  # Aggregator for all 6 Section 7 future directions
│   └── Future/
│       ├── ExtremalTunneling.lean                   # Dir. 1: Extremal transitions & double-pole residue (1,125 lines, 56 thms)
│       ├── ExteriorScattering.lean                  # Dir. 2: Regge–Wheeler, superradiance & flux paths (709 lines, 48 thms)
│       ├── InteriorDynamics.lean                    # Dir. 3: β_SCC > 1 hierarchy, mass inflation & bubbles (838 lines, 56 thms)
│       ├── RotatingDynamical.lean                   # Dir. 4: Rotating CS-NLED-BTZ & Kodama–Hayward (942 lines, 50 thms)
│       ├── SemiclassicalNMG.lean                    # Dir. 5: Running-source NMG vs. frozen NLED (661 lines, 47 thms)
│       └── TripleDegeneracyThermal.lean             # Dir. 6: Cubic thermal window & strict adiabaticity (677 lines, 57 thms)
├── audit/
│   ├── AUDIT_REPORT.md                              # Unified audit report (201 equations, 6 figures, 0 errors)
│   ├── report_*.md                                  # Per-agent audit summaries
│   └── scripts/verify_*.py                          # Reproducible SymPy/mpmath audit scripts (7,194 checks)
├── research/
│   ├── FUTURE_WORK_SUMMARY.md                       # Unified summary of all 6 Section 7 future directions
│   ├── direction_*.md                               # Detailed research memos for Directions 1–6
│   └── scripts/explore_*.py                         # Independent SymPy/mpmath exploration & check scripts
├── paper/
│   └── paper_spec.md                                # Equation-by-equation specification transcribed from PDF
├── scripts/
│   └── verify_all.sh                                # Full Lake build + forbidden-token + 747-theorem axiom check
├── lakefile.toml
├── lake-manifest.json
└── lean-toolchain                                   # leanprover/lean4:v4.16.0
```

---

## Reproducing Verification

### Full Lean 4 Build & 747-Theorem Axiom Audit

```bash
# Build all 13 modules (Lean 4.16.0 + Mathlib v4.16.0)
lake build

# Run full build + zero-sorry/axiom audit across all 747 public theorems
bash scripts/verify_all.sh
```

### Symbolic & Numerical Verification Scripts

```bash
# Original paper audit (Sections 2–6, Appendices A–E, Figures 2–6)
for s in audit/scripts/verify_*.py; do python3 "$s"; done

# Section 7 future directions exploration & verification (Directions 1–6)
for s in research/scripts/explore_*.py; do python3 "$s"; done
```
