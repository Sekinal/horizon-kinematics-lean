#!/usr/bin/env bash
set -euo pipefail

echo "==> Building HorizonKinematics with Lake..."
lake build

echo "==> Auditing forbidden tokens and checking #print axioms across all public theorems..."
python3 - <<'PY'
import re, subprocess
from pathlib import Path

mods = [
    ("Basic", "HorizonKinematics"),
    ("KPWInversion", "HorizonKinematics.KPWInversion"),
    ("DegenerateHorizons", "HorizonKinematics.DegenerateHorizons"),
    ("NLEDBTZ", "HorizonKinematics.NLEDBTZ"),
    ("EmissionChannels", "HorizonKinematics.EmissionChannels"),
    ("OuterCoalescence", "HorizonKinematics.OuterCoalescence"),
    ("QuantumBTZ", "HorizonKinematics.QuantumBTZ"),
]

forbidden = re.compile(r'\b(sorry|admit|sorryAx|axiom|unsafe|native_decide)\b')
all_print = ["import HorizonKinematics\n"]
total_thms = 0

for mod, ns in mods:
    p = Path("HorizonKinematics") / f"{mod}.lean"
    text = p.read_text()
    code_only = re.sub(r'/-.*?-/', '', text, flags=re.S)
    code_only = re.sub(r'--.*', '', code_only)
    m = forbidden.search(code_only)
    if m:
        raise SystemExit(f"FORBIDDEN TOKEN {m.group(0)} in {p}")
    cur_ns = ns
    for line in text.splitlines():
        s = line.strip()
        if s.startswith("namespace NLEDBTZParams"):
            cur_ns = "HorizonKinematics.NLEDBTZParams"
        elif s.startswith("end NLEDBTZParams"):
            cur_ns = ns
        mt = re.match(r'^(?:@\[[^\]]+\]\s*)*(theorem|lemma)\s+([A-Za-z_][A-Za-z0-9_\']*)', s)
        if mt:
            total_thms += 1
            all_print.append(f"#print axioms {cur_ns}.{mt.group(2)}\n")

proc = subprocess.run(["lake", "env", "lean", "--stdin"], input="".join(all_print), capture_output=True, text=True)
if proc.returncode != 0:
    print(proc.stderr)
    raise SystemExit(proc.returncode)

allowed = {
    "(none)", "propext", "Classical.choice", "Quot.sound",
    "propext, Classical.choice", "propext, Quot.sound",
    "Classical.choice, Quot.sound", "propext, Classical.choice, Quot.sound",
}
checked = 0
axiom_sets = set()
for line in proc.stdout.splitlines():
    if "depends on axioms:" in line:
        checked += 1
        ax = re.search(r'depends on axioms: \[(.*)\]', line).group(1)
        axiom_sets.add(ax)
    elif "does not depend on any axioms" in line:
        checked += 1
        axiom_sets.add("(none)")

assert checked == total_thms, f"Expected {total_thms} axiom reports, got {checked}"
for ax in axiom_sets:
    assert ax in allowed, f"Disallowed axiom set: {ax}"

print(f"PASS: {checked}/{total_thms} theorems verified. Distinct axiom sets: {sorted(axiom_sets)}")
PY
