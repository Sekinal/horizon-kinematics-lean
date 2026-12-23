## Audit complete — Section 5 and Figure 6

All 25 equations in [arXiv:2611.23376v1, Section 5](https://arxiv.org/pdf/2611.23376v1#page=28) are supported at their stated approximation order.

| Status | Count |
|---|---:|
| VERIFIED | 18 |
| SUBTLETY | 7 |
| ISSUE in paper | 0 |

**All 1,294 Python checks passed**, including 51 symbolic identities, 644 numerical equality or convergence checks, and 190 samples of the strict emission bound.

### Figure 6 results

| Quantity | Independent result |
|---|---:|
| \(E_c\) | 1.855912648897 |
| Exact \(\Delta S(E_c)\) | −43.2087925325 |
| Quadratic truncation | −25.9235791827 |
| Quadratic relative error | **40.003926%** |
| Quartic truncation | −30.5279850122 |
| Quartic relative error | **29.347748%** |

All 1,604 extracted PDF curve vertices agree within 0.024 PDF points.

### Key findings

- Both square-root coefficients in (5.2) have the correct signs.
- The strict NLED inequality and (5.17) hold through full-gap emission.
- Both expressions for \(E_{\rm geom}\) in (5.22) agree exactly.
- **Specification issue:** The spec presents (5.13) and (5.25) as equalities. The original paper correctly qualifies them as leading approximations.

### Deliverables

- [Comprehensive equation-by-equation audit report](audit/report_sec5.md)
- [Python verification script](audit/scripts/verify_sec5.py)
- [Lean proofs](audit/scripts/VerifySec5.lean)
- [Execution log](audit/logs/verify_sec5.log)

Lean compilation passed without `sorry`. The checked proofs cover (5.14), the mathematical core of (5.17), and (5.22). Instantiating the abstract branch hypotheses with the explicit logarithmic NLED mass function remains separate formalization work.

Original PDF checked against :codex-file-citation{path="/Users/thermostatic/Downloads/2611.23376v1.pdf" purpose="source"}.