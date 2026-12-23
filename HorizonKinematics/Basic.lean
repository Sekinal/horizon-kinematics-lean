import Mathlib

/-!
# Horizon Kinematics — Core Definitions and Shared Foundations

Core mathematical definitions for the Lean 4 formalization of:
*M. A. Aguirre Cortés, M. Bravo-Gaete, J. A. Méndez-Zavaleta, and E. Rojas Marcial*,
"Horizon kinematics and the fine structure induced by finite-energy Hawking radiation"
(arXiv:2611.23376v1).

This module establishes:
1. General static black hole definitions (Sec. 2–3): Hawking temperature, affine blackening
   families, Gullstrand–Painlevé outgoing null geodesic speed, Einstein area entropy,
   horizon mass-shift functions, and critical mass differences.
2. Nonlinearly charged BTZ black hole definitions (Sec. 4–5, App. D–E): parameter bundle,
   blackening function, gauge potential, thermodynamic quantities, mass–radius function,
   Plebanski structural function `H(P)`, and Lambert `W` real branches `W₀` and `W₋₁`
   (including complete existence and uniqueness proofs on `(-1/e, 0)`).
3. Quantum-backreacted BTZ definitions (Sec. 6).
-/

namespace HorizonKinematics

open Real

/-! ## 1. General Static Black Hole Definitions (Sections 2 & 3) -/

/-- Hawking temperature `T_H = (∂_r f) / (4π)` for a simple horizon slope `df` (Eq. 2.8). -/
noncomputable def hawkingTemp (df : ℝ) : ℝ :=
  df / (4 * Real.pi)

/-- Outgoing radial null geodesic speed in Gullstrand–Painlevé coordinates:
`ṙ = 1 - √(1 - f)` (Eq. 2.4). -/
noncomputable def painleveSpeed (f : ℝ) : ℝ :=
  1 - Real.sqrt (1 - f)

/-- Affine blackening function `f(r; M) = c (m(r) - M)` (Eq. 2.19). -/
def affineBlackening (c : ℝ) (m : ℝ → ℝ) (M r : ℝ) : ℝ :=
  c * (m r - M)

/-- Neutral horizon shift function `h(y) = m(r₊) - m(r₊ + y)` (Eq. 2.14). -/
def neutralShift (m : ℝ → ℝ) (r₀ y : ℝ) : ℝ :=
  m r₀ - m (r₀ + y)

/-- Charged horizon shift function at fixed final charge `Q - Q_em`:
`h(y; Q_em) = m(r₊, Q - Q_em) - m(r₊ + y, Q - Q_em)` (Eq. 2.30). -/
def chargedShift (m : ℝ → ℝ → ℝ) (r₀ Q Qem y : ℝ) : ℝ :=
  m r₀ (Q - Qem) - m (r₀ + y) (Q - Qem)

/-- Effective shifted emitted energy `Ẽ = E + m(r₊, Q - Q_em) - M` (Eq. A.9). -/
def shiftedEnergy (m : ℝ → ℝ → ℝ) (r₀ M Q Qem E : ℝ) : ℝ :=
  E + m r₀ (Q - Qem) - M

/-- Einstein area entropy in `D` spacetime dimensions (Eq. 2.18). -/
noncomputable def einsteinAreaEntropy (vol GD : ℝ) (D : ℕ) (r : ℝ) : ℝ :=
  vol / (4 * GD) * r ^ (D - 2)

/-- Signed mass difference relative to a critical curve `M_d(Q')`:
`ΔM_d = M_d(Q - Q_em) - (M - E)` (Eqs. 3.9, 3.20). -/
def criticalMassDiff (Md : ℝ → ℝ) (M Q Qem E : ℝ) : ℝ :=
  Md (Q - Qem) - (M - E)

/-- Adiabaticity parameter `ε_ad = |dT_H/dt| / (2π T_H²)` (Eq. 5.11). -/
noncomputable def adiabaticityParam (TH dTH : ℝ) : ℝ :=
  |dTH| / (2 * Real.pi * TH ^ 2)

/-! ## 2. Real Branches of the Lambert W Function -/

/-- The defining equation `w e^w = x` of the Lambert W function. -/
def IsLambertW (x w : ℝ) : Prop :=
  w * Real.exp w = x

/-- The principal real branch `W₀(x)` satisfies `w e^w = x` and `w ≥ -1`. -/
def IsLambertW0 (x w : ℝ) : Prop :=
  IsLambertW x w ∧ -1 ≤ w

/-- The lower real branch `W₋₁(x)` satisfies `w e^w = x` and `w ≤ -1`. -/
def IsLambertWNeg1 (x w : ℝ) : Prop :=
  IsLambertW x w ∧ w ≤ -1

/-- The auxiliary function `φ(w) = w e^w`. -/
noncomputable def lambertAux (w : ℝ) : ℝ :=
  w * Real.exp w

lemma hasDerivAt_lambertAux (w : ℝ) :
    HasDerivAt lambertAux ((w + 1) * Real.exp w) w := by
  have h1 : HasDerivAt (fun t : ℝ => t) 1 w := hasDerivAt_id w
  have h2 : HasDerivAt Real.exp (Real.exp w) w := Real.hasDerivAt_exp w
  have h := h1.mul h2
  convert h using 1
  ring

lemma continuous_lambertAux : Continuous lambertAux :=
  continuous_id.mul Real.continuous_exp

lemma strictMonoOn_lambertAux_Ici : StrictMonoOn lambertAux (Set.Ici (-1 : ℝ)) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici (-1))
  · exact continuous_lambertAux.continuousOn
  · intro w hw
    rw [interior_Ici] at hw
    have hw' : -1 < w := hw
    rw [(hasDerivAt_lambertAux w).deriv]
    exact mul_pos (by linarith) (Real.exp_pos w)

lemma strictAntiOn_lambertAux_Iic : StrictAntiOn lambertAux (Set.Iic (-1 : ℝ)) := by
  apply strictAntiOn_of_deriv_neg (convex_Iic (-1))
  · exact continuous_lambertAux.continuousOn
  · intro w hw
    rw [interior_Iic] at hw
    have hw' : w < -1 := hw
    rw [(hasDerivAt_lambertAux w).deriv]
    exact mul_neg_of_neg_of_pos (by linarith) (Real.exp_pos w)

lemma lambertAux_neg_one : lambertAux (-1) = -(Real.exp 1)⁻¹ := by
  simp [lambertAux, Real.exp_neg]

lemma lambertAux_zero : lambertAux 0 = 0 := by
  simp [lambertAux]

lemma tendsto_lambertAux_atBot :
    Filter.Tendsto lambertAux Filter.atBot (nhds 0) := by
  have h0 : Filter.Tendsto (fun y : ℝ => y * Real.exp (-y)) Filter.atTop (nhds 0) := by
    have hpow := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
    simpa [pow_one] using hpow
  have hneg : Filter.Tendsto (fun y : ℝ => -(y * Real.exp (-y))) Filter.atTop (nhds 0) := by
    simpa using h0.neg
  have hcomp := hneg.comp Filter.tendsto_neg_atBot_atTop
  refine hcomp.congr (fun w => ?_)
  simp [lambertAux]

/-- Existence and uniqueness of the principal branch `W₀(x) ∈ (-1, 0)` for `x ∈ (-1/e, 0)`. -/
theorem existsUnique_lambertW0 {x : ℝ} (hx1 : -(Real.exp 1)⁻¹ < x) (hx2 : x < 0) :
    ∃! w : ℝ, IsLambertW0 x w ∧ -1 < w ∧ w < 0 := by
  have hmem : x ∈ Set.Icc (lambertAux (-1)) (lambertAux 0) := by
    rw [lambertAux_neg_one, lambertAux_zero]
    exact ⟨le_of_lt hx1, le_of_lt hx2⟩
  obtain ⟨w, hwIcc, hweq⟩ :=
    intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ 0)
      continuous_lambertAux.continuousOn hmem
  have hw_gt : -1 < w := by
    rcases eq_or_lt_of_le hwIcc.1 with rfl | h
    · exfalso; rw [lambertAux_neg_one] at hweq; linarith
    · exact h
  have hw_lt : w < 0 := by
    rcases eq_or_lt_of_le hwIcc.2 with rfl | h
    · exfalso; rw [lambertAux_zero] at hweq; linarith
    · exact h
  refine ⟨w, ⟨⟨hweq, hwIcc.1⟩, hw_gt, hw_lt⟩, ?_⟩
  rintro w' ⟨⟨hw'eq, hw'ge⟩, _, _⟩
  exact strictMonoOn_lambertAux_Ici.injOn hw'ge hwIcc.1 (hw'eq.trans hweq.symm)

/-- Existence and uniqueness of the lower branch `W₋₁(x) ∈ (-∞, -1)` for `x ∈ (-1/e, 0)`. -/
theorem existsUnique_lambertWNeg1 {x : ℝ} (hx1 : -(Real.exp 1)⁻¹ < x) (hx2 : x < 0) :
    ∃! w : ℝ, IsLambertWNeg1 x w ∧ w < -1 := by
  have hev : ∀ᶠ u in Filter.atBot, x < lambertAux u := by
    exact tendsto_lambertAux_atBot.eventually (lt_mem_nhds hx2)
  rw [Filter.eventually_atBot] at hev
  obtain ⟨M, hM⟩ := hev
  let a : ℝ := min M (-2)
  have ha_le : a ≤ -1 := le_trans (min_le_right M (-2)) (by norm_num)
  have ha_val : x < lambertAux a := hM a (min_le_left M (-2))
  have hmem : x ∈ Set.Icc (lambertAux (-1)) (lambertAux a) := by
    rw [lambertAux_neg_one]
    exact ⟨le_of_lt hx1, le_of_lt ha_val⟩
  obtain ⟨w, hwIcc, hweq⟩ :=
    intermediate_value_Icc' ha_le continuous_lambertAux.continuousOn hmem
  have hw_lt : w < -1 := by
    rcases eq_or_lt_of_le hwIcc.2 with rfl | h
    · exfalso; rw [lambertAux_neg_one] at hweq; linarith
    · exact h
  refine ⟨w, ⟨⟨hweq, hwIcc.2⟩, hw_lt⟩, ?_⟩
  rintro w' ⟨⟨hw'eq, hw'le⟩, _⟩
  exact strictAntiOn_lambertAux_Iic.injOn hw'le hwIcc.2 (hw'eq.trans hweq.symm)

/-- At `x = -1/e`, both real branches coincide at `w = -1`. -/
theorem lambertW_at_neg_inv_e {w : ℝ} (hw : IsLambertW (-(Real.exp 1)⁻¹) w) :
    w = -1 := by
  rcases le_total w (-1) with hle | hge
  · exact strictAntiOn_lambertAux_Iic.injOn hle (Set.right_mem_Iic) (hw.trans lambertAux_neg_one.symm)
  · exact strictMonoOn_lambertAux_Ici.injOn hge (Set.left_mem_Ici) (hw.trans lambertAux_neg_one.symm)

/-! ## 3. Nonlinearly Charged BTZ Black Hole Definitions (Sec. 4–5, App. D–E) -/

/-- Coupling parameters `(κ, ℓ, β, γ)` of the three-dimensional Einstein–NLED theory. -/
structure NLEDBTZParams where
  κ : ℝ
  ℓ : ℝ
  β : ℝ
  γ : ℝ
  hκ : 0 < κ
  hℓ : 0 < ℓ
  hβ : β ≠ 0
  hγ : γ ≠ 0

namespace NLEDBTZParams

/-- Dimensionless coupling combination `B = κ β ℓ²`. -/
def couplingB (p : NLEDBTZParams) : ℝ :=
  p.κ * p.β * p.ℓ ^ 2

/-- Common argument `-1 / (e κ β ℓ²)` of the Lambert W branches (Eq. 4.19). -/
noncomputable def lambertArg (p : NLEDBTZParams) : ℝ :=
  -(1 / (Real.exp 1 * p.couplingB))

/-- Reality condition `β γ / q > 0` for the logarithmic term (Eq. 4.4). -/
def IsRealSector (p : NLEDBTZParams) (q : ℝ) : Prop :=
  0 < p.β * p.γ / q

/-- Multihorizon positive-mass sector `q/γ > 0`, `β > 0`, `1 < κ β ℓ² < e / 2` (Eq. 4.24). -/
noncomputable def IsMultiHorizonSector (p : NLEDBTZParams) (q : ℝ) : Prop :=
  0 < q / p.γ ∧ 0 < p.β ∧ 1 < p.couplingB ∧ p.couplingB < Real.exp 1 / 2

lemma isRealSector_of_multiHorizon {p : NLEDBTZParams} {q : ℝ}
    (h : p.IsMultiHorizonSector q) : p.IsRealSector q := by
  rcases h with ⟨hqγ, hβ, _, _⟩
  unfold IsRealSector
  have h1 : p.β * p.γ / q = p.β / (q / p.γ) := by
    have hγ : p.γ ≠ 0 := p.hγ
    have hq : q ≠ 0 := by
      intro hq0; rw [hq0, zero_div] at hqγ; exact lt_irrefl 0 hqγ
    field_simp
  rw [h1]
  exact div_pos hβ hqγ

/-- Blackening function `f(r)` of the nonlinearly charged BTZ family (Eq. 4.2). -/
noncomputable def metric (p : NLEDBTZParams) (M q r : ℝ) : ℝ :=
  r ^ 2 / p.ℓ ^ 2 - M -
    (2 * Real.sqrt 2 * p.κ * q * r / p.γ) * Real.log (p.β * p.γ * r / (Real.sqrt 2 * q))

/-- Purely electric gauge potential component `A_t(r)` (Eq. 4.3). -/
noncomputable def gaugeAt (p : NLEDBTZParams) (q r : ℝ) : ℝ :=
  (Real.sqrt 2 * r / p.γ) * (Real.log (p.β * p.γ * r / (Real.sqrt 2 * q)) - 1)

/-- Conjugate electric potential `Φ(r) = -A_t(r)` (Eq. 4.7). -/
noncomputable def potential (p : NLEDBTZParams) (q r : ℝ) : ℝ :=
  -p.gaugeAt q r

/-- Physical black hole mass `M_phys = π M / κ` (Eq. 4.5). -/
noncomputable def physMass (p : NLEDBTZParams) (M : ℝ) : ℝ :=
  Real.pi * M / p.κ

/-- Physical electric charge `Q = 2π q` (Eq. 4.5). -/
noncomputable def physCharge (q : ℝ) : ℝ :=
  2 * Real.pi * q

/-- Gravitational (Bekenstein–Hawking) entropy `S = (4π² / κ) r` (Eq. 4.5). -/
noncomputable def entropy (p : NLEDBTZParams) (r : ℝ) : ℝ :=
  4 * Real.pi ^ 2 / p.κ * r

/-- Local mass–radius function `m(r, q)` (Eq. 4.10). -/
noncomputable def massFn (p : NLEDBTZParams) (q r : ℝ) : ℝ :=
  (Real.pi / p.κ) *
    (r ^ 2 / p.ℓ ^ 2 -
      (2 * Real.sqrt 2 * p.κ * q * r / p.γ) * Real.log (p.β * p.γ * r / (Real.sqrt 2 * q)))

/-- Hawking temperature `T_H(r, q)` at horizon radius `r` (Eq. 4.6). -/
noncomputable def temp (p : NLEDBTZParams) (q r : ℝ) : ℝ :=
  r / (2 * Real.pi * p.ℓ ^ 2) -
    (Real.sqrt 2 * p.κ * q) / (2 * Real.pi * p.γ) *
      (Real.log (p.β * p.γ * r / (Real.sqrt 2 * q)) + 1)

/-- Plebanski structural function `H(P)` on `P < 0` (Eq. D.2). -/
noncomputable def plebanskiH (p : NLEDBTZParams) (P : ℝ) : ℝ :=
  (p.β * Real.sqrt (-4 * P) / |p.β * p.γ|) *
    (1 - Real.log (Real.sqrt (-4 * P) / |p.β * p.γ|))

/-- Electromagnetic invariant `P(r) = -q² / (2r²)` (Eq. D.5). -/
noncomputable def invariantP (q r : ℝ) : ℝ :=
  -(q ^ 2) / (2 * r ^ 2)

/-- Stationary radius associated with a Lambert branch value `w`:
`r_stat = -(√2 κ q ℓ² / γ) w` (Eqs. 4.20–4.21). -/
noncomputable def statRadius (p : NLEDBTZParams) (q w : ℝ) : ℝ :=
  -(Real.sqrt 2 * p.κ * q * p.ℓ ^ 2 / p.γ) * w

/-- Critical mass as a function of integration constant `q` and Lambert branch `w`
(Eqs. 4.22–4.23). -/
noncomputable def critMass (p : NLEDBTZParams) (q w : ℝ) : ℝ :=
  -(2 * Real.pi * p.κ * q ^ 2 * p.ℓ ^ 2 / p.γ ^ 2) * w * (w + 2)

/-- Critical mass curve as a function of physical charge `Q = 2π q` and Lambert branch `w`
(Eqs. 4.32–4.33). -/
noncomputable def critMassQ (p : NLEDBTZParams) (Q w : ℝ) : ℝ :=
  -(p.κ * p.ℓ ^ 2 * Q ^ 2 / (2 * Real.pi * p.γ ^ 2)) * w * (w + 2)

/-- Eq. (4.11): the blackening function has the exact affine mass form
`f(r; M, q) = (κ / π) [m(r, q) - M_phys]`. -/
theorem metric_eq_affine (p : NLEDBTZParams) (M q r : ℝ) :
    p.metric M q r = affineBlackening (p.κ / Real.pi) (p.massFn q) (p.physMass M) r := by
  have hκ : p.κ ≠ 0 := ne_of_gt p.hκ
  have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
  unfold metric affineBlackening massFn physMass
  field_simp
  ring

/-- Eq. (4.7): explicit form of the conjugate electric potential `Φ_e = -A_t(r)`. -/
theorem potential_eq (p : NLEDBTZParams) (q r : ℝ) :
    p.potential q r =
      (Real.sqrt 2 * r / p.γ) * (1 - Real.log (p.β * p.γ * r / (Real.sqrt 2 * q))) := by
  unfold potential gaugeAt
  ring

/-- Consistency between `critMass` in `q` (Eqs. 4.22–4.23) and `critMassQ` in `Q = 2π q`
(Eqs. 4.32–4.33). -/
theorem critMass_eq_critMassQ (p : NLEDBTZParams) (q w : ℝ) :
    p.critMass q w = p.critMassQ (physCharge q) w := by
  unfold critMass critMassQ physCharge
  have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
  have hγ : p.γ ≠ 0 := p.hγ
  field_simp
  ring

/-- The Lambert argument lies in `(-1/e, 0)` whenever `κ β ℓ² > 1`. -/
theorem lambertArg_mem_Ioo {p : NLEDBTZParams} (hB : 1 < p.couplingB) :
    -(Real.exp 1)⁻¹ < p.lambertArg ∧ p.lambertArg < 0 := by
  unfold lambertArg
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  have hBpos : 0 < p.couplingB := by linarith
  constructor
  · have h1 : Real.exp 1 < Real.exp 1 * p.couplingB := by nlinarith
    have h2 : (Real.exp 1 * p.couplingB)⁻¹ < (Real.exp 1)⁻¹ :=
      inv_strictAnti₀ he h1
    rw [one_div]
    linarith
  · have hpos : 0 < 1 / (Real.exp 1 * p.couplingB) := div_pos one_pos (mul_pos he hBpos)
    linarith

end NLEDBTZParams

/-! ## 4. Quantum-Backreacted BTZ Definitions (Section 6) -/

/-- Semiclassical coupling `α_sc(M) = 2 N ℓ_p F_sc(M) / (M ℓ²)` (Eq. 6.2). -/
noncomputable def qbtzAlpha (N ℓp F M ℓ : ℝ) : ℝ :=
  2 * N * ℓp * F / (M * ℓ ^ 2)

/-- Quantum-backreacted BTZ blackening function in NMG (Eq. 6.1). -/
noncomputable def qbtzMetric (ℓ M α r : ℝ) : ℝ :=
  r ^ 2 / ℓ ^ 2 - M + α * r * Real.log (r / (Real.exp 1 * ℓ))

/-- Uncorrected BTZ event-horizon radius `r_B = ℓ √M`. -/
noncomputable def btzRadius (ℓ M : ℝ) : ℝ :=
  ℓ * Real.sqrt M

/-- Uncorrected BTZ Hawking temperature `T_B = √M / (2π ℓ)` (Eq. 6.5). -/
noncomputable def btzTemp (ℓ M : ℝ) : ℝ :=
  Real.sqrt M / (2 * Real.pi * ℓ)

/-- Dimensionless quantum perturbation parameter `ε_q(M) = α_sc ℓ / (2 √M)`. -/
noncomputable def qbtzEps (α ℓ M : ℝ) : ℝ :=
  α * ℓ / (2 * Real.sqrt M)

end HorizonKinematics
