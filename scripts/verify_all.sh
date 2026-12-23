#!/usr/bin/env bash
set -euo pipefail

echo "==> Building HorizonKinematics (paper + all 6 Section 7 future directions) with Lake..."
lake build

echo "==> Auditing forbidden tokens and checking #print axioms across all 13 modules (in parallel)..."
python3 - <<'PY'
import re, subprocess
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

mods = [
    ("HorizonKinematics/Basic.lean", "HorizonKinematics.Basic", "HorizonKinematics"),
    ("HorizonKinematics/KPWInversion.lean", "HorizonKinematics.KPWInversion", "HorizonKinematics.KPWInversion"),
    ("HorizonKinematics/DegenerateHorizons.lean", "HorizonKinematics.DegenerateHorizons", "HorizonKinematics.DegenerateHorizons"),
    ("HorizonKinematics/NLEDBTZ.lean", "HorizonKinematics.NLEDBTZ", "HorizonKinematics.NLEDBTZ"),
    ("HorizonKinematics/EmissionChannels.lean", "HorizonKinematics.EmissionChannels", "HorizonKinematics.EmissionChannels"),
    ("HorizonKinematics/OuterCoalescence.lean", "HorizonKinematics.OuterCoalescence", "HorizonKinematics.OuterCoalescence"),
    ("HorizonKinematics/QuantumBTZ.lean", "HorizonKinematics.QuantumBTZ", "HorizonKinematics.QuantumBTZ"),
    ("HorizonKinematics/Future/ExtremalTunneling.lean", "HorizonKinematics.Future.ExtremalTunneling", "HorizonKinematics.Future.ExtremalTunneling"),
    ("HorizonKinematics/Future/ExteriorScattering.lean", "HorizonKinematics.Future.ExteriorScattering", "HorizonKinematics.Future.ExteriorScattering"),
    ("HorizonKinematics/Future/InteriorDynamics.lean", "HorizonKinematics.Future.InteriorDynamics", "HorizonKinematics.Future.InteriorDynamics"),
    ("HorizonKinematics/Future/RotatingDynamical.lean", "HorizonKinematics.Future.RotatingDynamical", "HorizonKinematics.Future.RotatingDynamical"),
    ("HorizonKinematics/Future/SemiclassicalNMG.lean", "HorizonKinematics.Future.SemiclassicalNMG", "HorizonKinematics.Future.SemiclassicalNMG"),
    ("HorizonKinematics/Future/TripleDegeneracyThermal.lean", "HorizonKinematics.Future.TripleDegeneracyThermal", "HorizonKinematics.Future.TripleDegeneracyThermal"),
]

forbidden = re.compile(r'\b(sorry|admit|sorryAx|axiom|unsafe|native_decide)\b')
allowed = {
    "(none)", "propext", "Classical.choice", "Quot.sound",
    "propext, Classical.choice", "propext, Quot.sound",
    "Classical.choice, Quot.sound", "propext, Classical.choice, Quot.sound",
}

def check_mod(item):
    path_str, import_mod, root_ns = item
    p = Path(path_str)
    text = p.read_text()
    lines = text.splitlines()
    code_only = re.sub(r'/-.*?-/', '', text, flags=re.S)
    code_only = re.sub(r'--.*', '', code_only)
    m = forbidden.search(code_only)
    if m:
        raise RuntimeError(f"FORBIDDEN TOKEN {m.group(0)} in {p}")

    ns_stack = []
    thms = []
    for line in lines:
        s = line.strip()
        m_ns = re.match(r'^namespace\s+([A-Za-z0-9_.]+)', s)
        if m_ns:
            ns_stack.append(m_ns.group(1))
            continue
        m_end = re.match(r'^end\s+([A-Za-z0-9_.]+)', s)
        if m_end and ns_stack and ns_stack[-1] == m_end.group(1):
            ns_stack.pop()
            continue
        mt = re.match(r'^(?:@\[[^\]]+\]\s*)*(theorem|lemma)\s+([A-Za-z_][A-Za-z0-9_\']*)', s)
        if mt:
            cur_ns = ".".join(ns_stack) if ns_stack else root_ns
            thms.append(f"{cur_ns}.{mt.group(2)}")

    script = f"import {import_mod}\n" + "".join(f"#print axioms {fq}\n" for fq in thms)
    proc = subprocess.run(["lake", "env", "lean", "--stdin"], input=script, capture_output=True, text=True)
    if proc.returncode != 0:
        raise RuntimeError(f"{path_str} failed:\n{proc.stderr}\n{proc.stdout}")

    checked = 0
    axiom_sets = set()
    for m_ax in re.finditer(r"depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms", proc.stdout, flags=re.S):
        checked += 1
        if m_ax.group(1) is None:
            axiom_sets.add("(none)")
        else:
            norm = ", ".join(tok.strip() for tok in m_ax.group(1).split(",") if tok.strip())
            axiom_sets.add(norm)
    if checked != len(thms):
        raise RuntimeError(f"{path_str}: expected {len(thms)} axiom reports, got {checked}\n{proc.stdout[:1000]}")
    for ax in axiom_sets:
        if ax not in allowed:
            raise RuntimeError(f"{path_str}: disallowed axiom set {ax}")
    return path_str, len(lines), len(thms), axiom_sets

print(f"{'Module':<54} {'Lines':>6} {'Thms':>6}")
print("-" * 70)
total_lines = 0
total_thms = 0
all_axioms = set()
with ThreadPoolExecutor(max_workers=6) as ex:
    for path_str, nlines, nthms, axset in ex.map(check_mod, mods):
        total_lines += nlines
        total_thms += nthms
        all_axioms |= axset
        print(f"{path_str:<54} {nlines:>6} {nthms:>6}", flush=True)

print("-" * 70)
print(f"{'TOTAL (13 modules)':<54} {total_lines:>6} {total_thms:>6}")
print(f"\nPASS: {total_thms}/{total_thms} public theorems/lemmas verified with strictly standard axioms: {sorted(all_axioms)}")
PY
