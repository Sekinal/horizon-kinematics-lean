import HorizonKinematics.Basic
import HorizonKinematics.QuantumBTZ

/-!
# Running-source BTZ evaporation at the NMG special point

The integrated model assumes the classical charge differential survives to first order
and no separate work term is present. All first-order equalities concern truncated
expressions. The displaced BTZ area is a diagnostic, not a curvature calculation.
-/

namespace HorizonKinematics.Future.SemiclassicalNMG

open Real Filter MeasureTheory QuantumBTZ
open scoped Topology
noncomputable section

variable {κ ℓ M M₀ Mf E N ℓp F₀ x s D : ℝ} {F : ℝ → ℝ}

def nmgFactor (mg2_ell2 : ℝ) := 1 - 1 / (2 * mg2_ell2)

@[simp] theorem nmgFactor_special : nmgFactor (-1/2) = 2 := by norm_num [nmgFactor]

def nmgMass (κ M : ℝ) := 2 * (π * M / κ)

def nmgWaldEntropy (κ r : ℝ) := 2 * (4 * π^2 / κ * r)

theorem nmgWaldEntropy_eq (κ r : ℝ) : nmgWaldEntropy κ r = 8 * π^2 / κ * r := by
  unfold nmgWaldEntropy
  ring

theorem mass_deriv (κ M : ℝ) : HasDerivAt (nmgMass κ) (2 * π / κ) M := by
  convert (((hasDerivAt_id' M).const_mul π).div_const κ).const_mul 2 using 1
  ring

theorem classical_first_law (hk : 0 < κ) (ℓ : ℝ) (hm : 0 < M) :
    HasDerivAt (fun m => nmgWaldEntropy κ (btzRadius ℓ m)) ((2 * π / κ) / btzTemp ℓ M) M := by
  simp_rw [nmgWaldEntropy_eq, btzRadius]
  convert ((Real.hasDerivAt_sqrt hm.ne').const_mul ℓ).const_mul (8 * π^2 / κ) using 1
  unfold btzTemp
  field_simp
  ring

def finalMass (κ M₀ E : ℝ) := M₀ - κ * E / (2 * π)

theorem energy_balance (hk : 0 < κ) (M₀ E : ℝ) :
    nmgMass κ (finalMass κ M₀ E) = nmgMass κ M₀ - E := by
  unfold nmgMass finalMass
  field_simp
  ring

theorem seed_drop (κ M₀ E : ℝ) :
    2 * (M₀ - finalMass κ M₀ E) = M₀ - (M₀ - κ * E / π) := by
  unfold finalMass
  ring

theorem fractional_drop (hi : 0 < M₀) (Mf : ℝ) :
    M₀ * (1 - (M₀ - Mf) / M₀) = Mf := by field_simp

theorem classical_exponent (hi : 0 < M₀) (κ ℓ E : ℝ) :
    nmgWaldEntropy κ (btzRadius ℓ (finalMass κ M₀ E)) -
      nmgWaldEntropy κ (btzRadius ℓ M₀) =
    8 * π^2 * ℓ * √M₀ / κ * (√(1 - κ * E / (2 * π * M₀)) - 1) := by
  have h : finalMass κ M₀ E = M₀ * (1 - κ * E / (2 * π * M₀)) := by
    unfold finalMass
    field_simp
    ring
  rw [h, nmgWaldEntropy_eq, nmgWaldEntropy_eq, btzRadius, btzRadius, sqrt_mul hi.le]
  ring

/-! ## The first-order first law -/

def eps (ℓ N ℓp : ℝ) (F : ℝ → ℝ) (m : ℝ) :=
  qbtzEps (qbtzAlpha N ℓp (F m) m ℓ) ℓ m

def coeff (κ N ℓp : ℝ) := 4 * π^2 * N * ℓp / κ

def density (κ ℓ N ℓp : ℝ) (F : ℝ → ℝ) (m : ℝ) :=
  (2 * π / κ) * (1 / btzTemp ℓ m) * (1 - eps ℓ N ℓp F m)

def deltaS (κ ℓ N ℓp : ℝ) (F : ℝ → ℝ) (M₀ Mf : ℝ) :=
  -(∫ m in Mf..M₀, density κ ℓ N ℓp F m)

theorem density_eq (hl : 0 < ℓ) (hm : 0 < M) (κ N ℓp : ℝ) (F : ℝ → ℝ) :
    density κ ℓ N ℓp F M = (2 * π / κ) / btzTemp ℓ M - coeff κ N ℓp * (F M / M^2) := by
  have h := emission_linear_term hl hm N ℓp (F M) 1
  unfold density eps coeff
  rw [mul_sub, mul_assoc _ _ (qbtzEps ..), h]
  ring

private lemma kernel_int (hf : 0 < Mf) (ho : Mf ≤ M₀)
    (hc : ContinuousOn F (Set.Icc Mf M₀)) :
    IntervalIntegrable (fun m => F m / m^2) volume Mf M₀ := by
  apply ContinuousOn.intervalIntegrable
  rw [Set.uIcc_of_le ho]
  exact hc.div (continuousOn_id.pow 2) fun m hm => pow_ne_zero _ (hf.trans_le hm.1).ne'

theorem integrated_first_law (hk : 0 < κ) (hl : 0 < ℓ) (hf : 0 < Mf) (ho : Mf ≤ M₀)
    (hc : ContinuousOn F (Set.Icc Mf M₀)) (N ℓp : ℝ) :
    deltaS κ ℓ N ℓp F M₀ Mf =
      8 * π^2 * ℓ / κ * (√Mf - √M₀) + coeff κ N ℓp * ∫ m in Mf..M₀, F m / m^2 := by
  have pos (m : ℝ) (hm : m ∈ Set.uIcc Mf M₀) : 0 < m := by
    rw [Set.uIcc_of_le ho] at hm
    exact hf.trans_le hm.1
  have hi : IntervalIntegrable (fun m => (2 * π / κ) / btzTemp ℓ m) volume Mf M₀ :=
    (continuousOn_const.div (f := fun _ => 2 * π / κ)
      (g := btzTemp ℓ) (by unfold btzTemp; fun_prop)
      (fun m hm => (btzTemp_pos hl (pos m hm)).ne')).intervalIntegrable
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun m hm => classical_first_law hk ℓ (pos m hm)) hi
  unfold deltaS
  rw [intervalIntegral.integral_congr (g := fun m =>
      (2 * π / κ) / btzTemp ℓ m - coeff κ N ℓp * (F m / m^2))
      (fun m hm => density_eq hl (pos m hm) κ N ℓp F),
    intervalIntegral.integral_sub hi ((kernel_int hf ho hc).const_mul _),
    he, intervalIntegral.integral_const_mul]
  unfold nmgWaldEntropy btzRadius
  ring

/-! ## Constant and real power profiles -/

theorem constant_integral (hf : 0 < Mf) (ho : Mf ≤ M₀) (F₀ : ℝ) :
    (∫ m in Mf..M₀, F₀ / m^2) = F₀ / Mf - F₀ / M₀ := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun m => -(F₀ / m)) _
    (kernel_int hf ho (continuousOn_const (c := F₀)))]
  · ring
  intro m hm
  rw [Set.uIcc_of_le ho] at hm
  have hp := hf.trans_le hm.1
  convert ((hasDerivAt_const m F₀).div (hasDerivAt_id' m) hp.ne').neg using 1
  ring

private theorem frac_bounds (hi : 0 < M₀) (hx : 0 ≤ x) (hx' : x < 1) :
    0 < M₀ * (1-x) ∧ M₀ * (1-x) ≤ M₀ :=
  ⟨mul_pos hi (sub_pos.mpr hx'), by nlinarith⟩

theorem constant_fraction (hi : 0 < M₀) (hx : 0 ≤ x) (hx' : x < 1) (F₀ : ℝ) :
    (∫ m in M₀*(1-x)..M₀, F₀ / m^2) = F₀ / M₀ * (x / (1-x)) := by
  obtain ⟨hf, ho⟩ := frac_bounds hi hx hx'
  rw [constant_integral hf ho]
  have h := sub_pos.mpr hx'
  field_simp
  ring

theorem deltaS_constant (hk : 0 < κ) (hl : 0 < ℓ) (hi : 0 < M₀)
    (hx : 0 ≤ x) (hx' : x < 1) (N ℓp F₀ : ℝ) :
    deltaS κ ℓ N ℓp (fun _ => F₀) M₀ (M₀*(1-x)) =
      8 * π^2 * ℓ * √M₀ / κ * (√(1-x) - 1) +
      4 * π^2 * N * ℓp * F₀ / (κ * M₀) * (x / (1-x)) := by
  obtain ⟨hf, ho⟩ := frac_bounds hi hx hx'
  rw [integrated_first_law hk hl hf ho continuousOn_const, constant_fraction hi hx hx',
    sqrt_mul hi.le, coeff]
  ring

def powerProfile (M₀ F₀ s m : ℝ) := F₀ * (m / M₀) ^ s

def powerShape (s x : ℝ) :=
  if s = 1 then -log (1-x) else (1 - (1-x) ^ (s-1)) / (s-1)

private lemma power_cont (hi : 0 < M₀) (hf : 0 < Mf) (F₀ s : ℝ) :
    ContinuousOn (powerProfile M₀ F₀ s) (Set.Icc Mf M₀) := by
  apply continuousOn_const.mul
  apply (continuousOn_id.div_const M₀).rpow_const
  exact fun _ hm => Or.inl (div_pos (hf.trans_le hm.1) hi).ne'

theorem power_integral (hi : 0 < M₀) (hx : 0 ≤ x) (hx' : x < 1) (F₀ s : ℝ) :
    (∫ m in M₀*(1-x)..M₀, powerProfile M₀ F₀ s m / m^2) =
      F₀ / M₀ * powerShape s x := by
  obtain ⟨hf, ho⟩ := frac_bounds hi hx hx'
  have pos (m : ℝ) (hm : m ∈ Set.uIcc (M₀*(1-x)) M₀) : 0 < m := by
    rw [Set.uIcc_of_le ho] at hm
    exact hf.trans_le hm.1
  have h := kernel_int hf ho (power_cont hi hf F₀ s)
  have he : M₀ * (1-x) / M₀ = 1-x := by field_simp
  unfold powerShape
  split
  next hs =>
    subst s
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun m => F₀ / M₀ * log (m / M₀)) _ h, div_self hi.ne', log_one, he]
    · ring
    intro m hm
    have hp := pos m hm
    convert (((hasDerivAt_id' m).div_const M₀).log (div_pos hp hi).ne').const_mul
      (F₀ / M₀) using 1
    rw [powerProfile, Real.rpow_one]
    field_simp
    ring
  next hs =>
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun m => F₀ / M₀ * (m / M₀) ^ (s-1) / (s-1)) _ h, div_self hi.ne',
      Real.one_rpow, he]
    · ring
    intro m hm
    have hp := pos m hm
    have hn := sub_ne_zero.mpr hs
    have hn' := (div_pos hp hi).ne'
    convert ((((hasDerivAt_id' m).div_const M₀).rpow_const (p := s-1)
      (Or.inl hn')).const_mul (F₀ / M₀)).div_const (s-1) using 1
    rw [powerProfile, Real.rpow_sub_one hn' (s-1), Real.rpow_sub_one hn' s]
    field_simp
    ring

theorem deltaS_power (hk : 0 < κ) (hl : 0 < ℓ) (hi : 0 < M₀)
    (hx : 0 ≤ x) (hx' : x < 1) (N ℓp F₀ s : ℝ) :
    deltaS κ ℓ N ℓp (powerProfile M₀ F₀ s) M₀ (M₀*(1-x)) =
      8 * π^2 * ℓ * √M₀ / κ * (√(1-x) - 1) +
      4 * π^2 * N * ℓp * F₀ / (κ * M₀) * powerShape s x := by
  obtain ⟨hf, ho⟩ := frac_bounds hi hx hx'
  rw [integrated_first_law hk hl hf ho (power_cont hi hf F₀ s),
    power_integral hi hx hx', sqrt_mul hi.le, coeff]
  ring

@[simp] theorem powerShape_one (x : ℝ) : powerShape 1 x = -log (1-x) := by simp [powerShape]

/-! ## Displaced classical area and the residual required by the first law -/

def geometric (κ ℓ N ℓp : ℝ) (F : ℝ → ℝ) (m : ℝ) :=
  nmgWaldEntropy κ (r_h_lin ℓ m (qbtzAlpha N ℓp (F m) m ℓ))

theorem geometric_eq (hk : 0 < κ) (hl : 0 < ℓ) (hm : 0 < M) (N ℓp : ℝ) (F : ℝ → ℝ) :
    geometric κ ℓ N ℓp F M = nmgWaldEntropy κ (btzRadius ℓ M) +
      coeff κ N ℓp * (F M / M * (2 - log M)) := by
  rw [geometric, r_h_lin_eq ℓ _ hm, log_sqrt hm.le, qbtzAlpha,
    nmgWaldEntropy_eq, nmgWaldEntropy_eq, coeff]
  field_simp
  ring

theorem geometric_deriv (hk : 0 < κ) (hl : 0 < ℓ) (hm : 0 < M)
    (hd : HasDerivAt F D M) (N ℓp : ℝ) :
    HasDerivAt (geometric κ ℓ N ℓp F)
      (density κ ℓ N ℓp F M -
        coeff κ N ℓp * (2 - log M) * (F M - M * D) / M^2) M := by
  have d := ((hd.div (hasDerivAt_id' M) hm.ne').mul
    ((Real.hasDerivAt_log hm.ne').const_sub 2)).const_mul (coeff κ N ℓp)
  have h := (classical_first_law hk ℓ hm).add d
  rw [density_eq hl hm]
  refine HasDerivAt.congr_of_eventuallyEq ?_ (f := fun m =>
    nmgWaldEntropy κ (btzRadius ℓ m) + coeff κ N ℓp * (F m / m * (2 - log m))) ?_
  · convert h using 1
    field_simp
    ring
  · filter_upwards [lt_mem_nhds hm] with m h using geometric_eq hk hl h N ℓp F

theorem geometric_match_iff (hk : 0 < κ) (hl : 0 < ℓ) (hm : 0 < M)
    (hd : HasDerivAt F D M) (hN : 0 < N) (hp : 0 < ℓp) :
    deriv (geometric κ ℓ N ℓp F) M = density κ ℓ N ℓp F M ↔
      M = exp 2 ∨ F M = M * D := by
  have hn : coeff κ N ℓp ≠ 0 := by unfold coeff; positivity
  have he : 2 = log M ↔ M = exp 2 := by
    rw [← Real.exp_eq_exp, Real.exp_log hm]
    exact eq_comm
  rw [(geometric_deriv hk hl hm hd N ℓp).deriv, sub_eq_self, div_eq_zero_iff]
  simp only [mul_eq_zero, hn, false_or, sub_eq_zero, he, pow_ne_zero 2 hm.ne', or_false]

def sourceResidual (κ ℓ N ℓp : ℝ) (F : ℝ → ℝ) (M₀ Mf : ℝ) :=
  deltaS κ ℓ N ℓp F M₀ Mf - (geometric κ ℓ N ℓp F Mf - geometric κ ℓ N ℓp F M₀)

theorem residual_eq (hk : 0 < κ) (hl : 0 < ℓ) (hf : 0 < Mf) (ho : Mf ≤ M₀)
    (hc : ContinuousOn F (Set.Icc Mf M₀)) (N ℓp : ℝ) :
    sourceResidual κ ℓ N ℓp F M₀ Mf = coeff κ N ℓp *
      ((∫ m in Mf..M₀, F m / m^2) - F Mf / Mf * (2 - log Mf) +
        F M₀ / M₀ * (2 - log M₀)) := by
  rw [sourceResidual, integrated_first_law hk hl hf ho hc,
    geometric_eq hk hl hf, geometric_eq hk hl (hf.trans_le ho)]
  unfold nmgWaldEntropy btzRadius
  ring

def residualPrimitive (m : ℝ) := (log m - 1) / m

theorem residual_constant (hk : 0 < κ) (hl : 0 < ℓ) (hf : 0 < Mf) (ho : Mf ≤ M₀)
    (N ℓp F₀ : ℝ) :
    sourceResidual κ ℓ N ℓp (fun _ => F₀) M₀ Mf =
      coeff κ N ℓp * F₀ * (residualPrimitive Mf - residualPrimitive M₀) := by
  rw [residual_eq hk hl hf ho continuousOn_const, constant_integral hf ho]
  unfold residualPrimitive
  ring

private lemma primitive_deriv (hm : 0 < M) :
    HasDerivAt residualPrimitive ((2 - log M) / M^2) M := by
  convert ((Real.hasDerivAt_log hm.ne').sub_const 1).div (hasDerivAt_id' M) hm.ne' using 1
  field_simp
  ring

/-- Away from a crossing of exp 2 the constant-profile residual is strictly signed. -/
theorem residual_nonzero (hk : 0 < κ) (hl : 0 < ℓ) (hf : 0 < Mf) (ho : Mf < M₀)
    (hN : 0 < N) (hp : 0 < ℓp) (hF : 0 < F₀) (hs : M₀ ≤ exp 2 ∨ exp 2 ≤ Mf) :
    sourceResidual κ ℓ N ℓp (fun _ => F₀) M₀ Mf ≠ 0 := by
  rw [residual_constant hk hl hf ho.le]
  refine mul_ne_zero (by unfold coeff; positivity) (sub_ne_zero.mpr ?_)
  have hc : ContinuousOn residualPrimitive (Set.Icc Mf M₀) :=
    fun _ hm => (primitive_deriv (hf.trans_le hm.1)).continuousAt.continuousWithinAt
  rcases hs with hs | hs
  · have h : StrictMonoOn residualPrimitive (Set.Icc Mf M₀) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hc
      intro m hm
      rw [interior_Icc] at hm
      have h := hf.trans hm.1
      rw [(primitive_deriv h).deriv]
      exact div_pos (sub_pos.mpr ((log_lt_iff_lt_exp h).2 (hm.2.trans_le hs))) (by positivity)
    exact (h ⟨le_rfl, ho.le⟩ ⟨ho.le, le_rfl⟩ ho).ne
  · have h : StrictAntiOn residualPrimitive (Set.Icc Mf M₀) := by
      apply strictAntiOn_of_deriv_neg (convex_Icc _ _) hc
      intro m hm
      rw [interior_Icc] at hm
      have h := hf.trans hm.1
      rw [(primitive_deriv h).deriv]
      exact div_neg_of_neg_of_pos (sub_neg.mpr ((lt_log_iff_exp_lt h).2
        (hs.trans_lt hm.1))) (by positivity)
    exact (h ⟨le_rfl, ho.le⟩ ⟨ho.le, le_rfl⟩ ho).ne'

/-- An exact cancellation across the stationary point, even at constant positive F. -/
theorem residual_cancellation (hk : 0 < κ) (hl : 0 < ℓ) (N ℓp F₀ : ℝ) :
    sourceResidual κ ℓ N ℓp (fun _ => F₀) (4 * exp 1) (2 * exp 1) = 0 := by
  rw [residual_constant hk hl (by positivity) (by linarith [exp_pos 1])]
  unfold residualPrimitive
  rw [log_mul (by norm_num : (2 : ℝ) ≠ 0) (exp_pos 1).ne',
    log_mul (by norm_num : (4 : ℝ) ≠ 0) (exp_pos 1).ne', log_exp,
    show (4 : ℝ) = 2 * 2 by norm_num, log_mul (by norm_num) (by norm_num)]
  ring

/-! ## Comparison with the frozen Einstein–NLED correction in (6.7) -/

theorem log_gap (hx : 0 < x) (hx' : x < 1) : -log (1-x) < x / (1-x) := by
  have hp := sub_pos.mpr hx'
  have h := log_lt_sub_one_of_pos (inv_pos.mpr hp)
    (by intro h; rw [inv_eq_one] at h; linarith)
  rw [log_inv, show (1-x)⁻¹ - 1 = x / (1-x) by field_simp] at h
  exact h

theorem kernel_lower (hi : 0 < M₀) (hx : 0 ≤ x) (hx' : x < 1)
    (hc : ContinuousOn F (Set.Icc (M₀*(1-x)) M₀))
    (hF : ∀ m ∈ Set.Icc (M₀*(1-x)) M₀, F M₀ ≤ F m) :
    F M₀ / M₀ * (x / (1-x)) ≤ ∫ m in M₀*(1-x)..M₀, F m / m^2 := by
  obtain ⟨hf, ho⟩ := frac_bounds hi hx hx'
  rw [← constant_fraction hi hx hx']
  exact intervalIntegral.integral_mono_on ho (kernel_int hf ho continuousOn_const)
    (kernel_int hf ho hc) fun m hm => div_le_div_of_nonneg_right (hF m hm) (sq_nonneg m)

theorem strict_dominance (hk : 0 < κ) (hi : 0 < M₀) (hx : 0 < x) (hx' : x < 1)
    (hN : 0 < N) (hp : 0 < ℓp) (h₀ : 0 < F M₀)
    (hc : ContinuousOn F (Set.Icc (M₀*(1-x)) M₀))
    (hF : ∀ m ∈ Set.Icc (M₀*(1-x)) M₀, F M₀ ≤ F m) :
    2 * (-(2 * π^2 * N * ℓp * F M₀ / (κ * M₀)) * log (1-x)) <
      coeff κ N ℓp * ∫ m in M₀*(1-x)..M₀, F m / m^2 := by
  have h : 0 < coeff κ N ℓp := by unfold coeff; positivity
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left (kernel_lower hi hx.le hx' hc hF) h.le)
  convert mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left (log_gap hx hx') (div_pos h₀ hi)) h using 1
  unfold coeff
  ring

/-- At equal physical energy the Einstein fractional loss is 2x. The ordering
of the two constant-source enhancements reverses on the common domain. -/
theorem fixed_energy_gap (hx : 0 < x) (hx' : 2*x < 1) :
    2 * (x / (1-x)) < -log (1-2*x) := by
  let g := fun t : ℝ => -log (1-2*t) - 2 * (t / (1-t))
  have d (t : ℝ) (ht : t ≤ x) :
      HasDerivAt g (2*t^2 / ((1-2*t)*(1-t)^2)) t := by
    have h : 0 < 1-2*t := by linarith
    have h' : 0 < 1-t := by linarith
    have i := hasDerivAt_id' t
    convert ((((i.const_mul 2).const_sub 1).log h.ne').neg.sub
      ((i.div (i.const_sub 1) h'.ne').const_mul 2)) using 1
    field_simp
    ring
  have mono : StrictMonoOn g (Set.Icc 0 x) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun t ht => (d t ht.2).continuousAt.continuousWithinAt)
    intro t ht
    rw [interior_Icc] at ht
    rw [(d t ht.2.le).deriv]
    have ht₀ := ht.1
    have h : 0 < 1-2*t := by linarith [ht.2]
    have h' : 0 < 1-t := by linarith
    positivity
  have h := mono ⟨le_rfl, hx.le⟩ ⟨hx.le, le_rfl⟩ hx
  rw [show g 0 = 0 by simp [g]] at h
  exact sub_pos.mp h

/-- At equal energy the classical NMG exponent is less negative.
Both sides are normalized by the positive initial Einstein entropy. -/
theorem fixed_energy_classical (hx : 0 < x) (hx' : 2*x < 1) :
    √(1-2*x) - 1 < 2 * (√(1-x) - 1) := by
  have ha := sq_sqrt (show 0 ≤ 1-2*x by linarith)
  have hb := sq_sqrt (show 0 ≤ 1-x by linarith)
  have hc : √(1-2*x) ≠ 1 := by intro h; rw [h] at ha; nlinarith
  have hd : (1 + √(1-2*x))^2 < (2 * √(1-x))^2 := by
    nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hc)]
  have h : 1 + √(1-2*x) < 2 * √(1-x) := by
    by_contra! hn
    exact (not_le_of_gt hd) (pow_le_pow_left₀ (by positivity) hn 2)
  linarith

/-! ## Small physical energy and the enhancement ratio -/

private theorem integral_slope (hi : 0 < M₀) (hc : ContinuousOn F (Set.Ioi 0)) (c : ℝ) :
    HasDerivAt (fun t => ∫ m in (M₀ - c*t)..M₀, F m) (c * F M₀) 0 := by
  have h := intervalIntegral.integral_hasDerivAt_left
    (IntervalIntegrable.refl (a := M₀)) (hc.stronglyMeasurableAtFilter isOpen_Ioi M₀ hi)
    (hc.continuousAt (isOpen_Ioi.mem_nhds hi))
  convert h.comp_of_eq 0 (((hasDerivAt_id' (0 : ℝ)).const_mul c).const_sub M₀)
    (by simp) using 1
  ring

theorem small_energy (hk : 0 < κ) (hl : 0 < ℓ) (hi : 0 < M₀)
    (hc : ContinuousOn F (Set.Ioi 0)) (N ℓp : ℝ) :
    HasDerivAt (fun E => deltaS κ ℓ N ℓp F M₀ (finalMass κ M₀ E))
      (-1 / btzTemp ℓ M₀ + eps ℓ N ℓp F M₀ / btzTemp ℓ M₀) 0 := by
  have hd : ContinuousOn (density κ ℓ N ℓp F) (Set.Ioi 0) := by
    apply ContinuousOn.congr (f := fun m =>
      (2 * π / κ) / btzTemp ℓ m - coeff κ N ℓp * (F m / m^2))
    · exact (continuousOn_const.div (g := btzTemp ℓ) (by unfold btzTemp; fun_prop)
        fun m hm => (btzTemp_pos hl hm).ne').sub (continuousOn_const.mul
          (hc.div (continuousOn_id.pow 2) fun m hm => pow_ne_zero _ (ne_of_gt hm)))
    · exact fun m hm => density_eq hl hm _ _ _ _
  convert (integral_slope hi hd (κ / (2 * π))).neg using 1
  · funext E
    unfold deltaS finalMass
    rw [div_mul_eq_mul_div]
  · unfold density
    have ht := btzTemp_pos hl hi
    field_simp
    ring

theorem same_energy_slope (hk : 0 < κ) (hl : 0 < ℓ) (hi : 0 < M₀)
    (hc : ContinuousOn F (Set.Ioi 0)) (N ℓp : ℝ) :
    deriv (fun E => deltaS κ ℓ N ℓp F M₀ (finalMass κ M₀ E)) 0 =
      deriv (deltaS_NLED_firstOrder κ ℓ M₀ N ℓp (F M₀)) 0 := by
  rw [(small_energy hk hl hi hc N ℓp).deriv,
    (hasDerivAt_deltaS_NLED_firstOrder hk hl hi N ℓp (F M₀)).deriv]
  rfl

def enhancementRatio (F : ℝ → ℝ) (M₀ x : ℝ) :=
  (∫ m in M₀*(1-x)..M₀, F m / m^2) / (F M₀ / M₀ * -log (1-x))

private lemma ratio_at_zero {f g : ℝ → ℝ} {a : ℝ}
    (df : HasDerivAt f a 0) (dg : HasDerivAt g a 0)
    (hf : f 0 = 0) (hg : g 0 = 0) (ha : a ≠ 0) :
    Tendsto (fun t => f t / g t) (𝓝[>] 0) (𝓝 1) := by
  have h := (df.tendsto_slope_zero.div dg.tendsto_slope_zero ha).mono_left
    (nhdsGT_le_nhdsNE 0)
  rw [div_self ha] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  simp only [zero_add, hf, hg, sub_zero, smul_eq_mul]
  exact mul_div_mul_left _ _ (inv_ne_zero (ne_of_gt ht))

theorem ratio_small (hi : 0 < M₀) (hc : ContinuousOn F (Set.Ioi 0)) (h₀ : 0 < F M₀) :
    Tendsto (enhancementRatio F M₀) (𝓝[>] 0) (𝓝 1) := by
  have h : ContinuousOn (fun m => F m / m^2) (Set.Ioi 0) :=
    hc.div (continuousOn_id.pow 2) fun _ hm => pow_ne_zero _ (ne_of_gt hm)
  apply ratio_at_zero (f := fun t => ∫ m in M₀*(1-t)..M₀, F m / m^2)
    (g := fun t => F M₀ / M₀ * -log (1-t)) (a := F M₀ / M₀)
  · convert integral_slope hi h M₀ using 1
    · funext t
      rw [mul_sub, mul_one]
    · field_simp
      ring
  · convert (((hasDerivAt_id' (0 : ℝ)).const_sub 1).log (by norm_num)).neg.const_mul
      (F M₀ / M₀) using 1
    norm_num
  · simp
  · simp
  · positivity

def constantRatio (x : ℝ) := x / ((1-x) * -log (1-x))

theorem ratio_constant (hi : 0 < M₀) (hx : 0 ≤ x) (hx' : x < 1) (h₀ : 0 < F₀) :
    enhancementRatio (fun _ => F₀) M₀ x = constantRatio x := by
  rw [enhancementRatio, constant_fraction hi hx hx', mul_div_mul_left _ _ (div_pos h₀ hi).ne',
    constantRatio, div_div]

theorem constantRatio_small : Tendsto constantRatio (𝓝[>] 0) (𝓝 1) := by
  apply (ratio_small (M₀ := 1) zero_lt_one (F := fun _ => 1)
    continuousOn_const zero_lt_one).congr'
  filter_upwards [self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds zero_lt_one)] with x hx hx'
  exact ratio_constant zero_lt_one (le_of_lt hx) hx' zero_lt_one

theorem ratio_lower (hi : 0 < M₀) (hx : 0 < x) (hx' : x < 1) (h₀ : 0 < F M₀)
    (hc : ContinuousOn F (Set.Icc (M₀*(1-x)) M₀))
    (hF : ∀ m ∈ Set.Icc (M₀*(1-x)) M₀, F M₀ ≤ F m) :
    constantRatio x ≤ enhancementRatio F M₀ x := by
  rw [← ratio_constant hi hx.le hx' h₀, enhancementRatio, constant_fraction hi hx.le hx',
    enhancementRatio]
  exact div_le_div_of_nonneg_right (kernel_lower hi hx.le hx' hc hF)
    (mul_pos (div_pos h₀ hi) (neg_pos.mpr (log_neg (sub_pos.mpr hx')
      (sub_lt_self _ hx)))).le

private lemma near_one : ∀ᶠ x : ℝ in 𝓝[<] 1, 0 < x ∧ x < 1 :=
  (eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds zero_lt_one)).and self_mem_nhdsWithin

theorem constantRatio_asymptotic :
    Tendsto (fun x => constantRatio x * ((1-x) * -log (1-x))) (𝓝[<] 1) (𝓝 1) := by
  apply (tendsto_id.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [near_one] with x hx
  have hp := sub_pos.mpr hx.2
  exact (div_mul_cancel₀ x (mul_pos hp (neg_pos.mpr (log_neg hp
    (sub_lt_self _ hx.1)))).ne').symm

theorem constantRatio_diverges : Tendsto constantRatio (𝓝[<] 1) atTop := by
  have ht : Tendsto (fun x : ℝ => 1-x) (𝓝[<] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
        (tendsto_id.mono_left (nhdsWithin_le_nhds : 𝓝[<] (1 : ℝ) ≤ 𝓝 1))
    · filter_upwards [near_one] with x hx using sub_pos.mpr hx.2
  have h : Tendsto (fun x : ℝ => (1-x) * -log (1-x) / x) (𝓝[<] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hlog := ((tendsto_log_mul_rpow_nhds_zero zero_lt_one).comp ht).neg
      simpa [Function.comp_def, mul_comm] using hlog.div
        (tendsto_id.mono_left nhdsWithin_le_nhds) one_ne_zero
    · filter_upwards [near_one] with x hx
      have hp := sub_pos.mpr hx.2
      exact div_pos (mul_pos hp (neg_pos.mpr (log_neg hp (sub_lt_self _ hx.1)))) hx.1
  simpa only [Pi.inv_def, inv_div] using h.inv_tendsto_nhdsGT_zero

theorem ratio_diverges (hi : 0 < M₀) (h₀ : 0 < F M₀) (hc : ContinuousOn F (Set.Ioi 0))
    (hF : ∀ m ∈ Set.Ioc 0 M₀, F M₀ ≤ F m) :
    Tendsto (enhancementRatio F M₀) (𝓝[<] 1) atTop := by
  refine tendsto_atTop_mono' _ ?_ constantRatio_diverges
  filter_upwards [near_one] with x hx
  have hf := (frac_bounds hi hx.1.le hx.2).1
  exact ratio_lower hi hx.1 hx.2 h₀ (hc.mono fun _ hm => hf.trans_le hm.1)
    fun m hm => hF m ⟨hf.trans_le hm.1, hm.2⟩

/-! ## Cooling for a differentiable source -/

def temperature (ℓ N ℓp : ℝ) (F : ℝ → ℝ) (m : ℝ) :=
  btzTemp ℓ m * (1 + eps ℓ N ℓp F m)

theorem temperature_eq (hl : 0 < ℓ) (hm : 0 < M) (N ℓp : ℝ) (F : ℝ → ℝ) :
    temperature ℓ N ℓp F M = btzTemp ℓ M + N * ℓp / (2 * π * ℓ^2) * (F M / M) := by
  rw [temperature, eps, qbtzEps_alpha N ℓp _ hl hm, btzTemp]
  field_simp
  ring

def coolingFactor (ℓ N ℓp : ℝ) (F : ℝ → ℝ) (M D : ℝ) :=
  1 + 2 * eps ℓ N ℓp F M * (M * D / F M - 1)

theorem temperature_deriv (hl : 0 < ℓ) (hm : 0 < M) (hF : 0 < F M)
    (hd : HasDerivAt F D M) (N ℓp : ℝ) :
    HasDerivAt (temperature ℓ N ℓp F) (coolingFactor ℓ N ℓp F M D / (4 * π * ℓ * √M)) M := by
  have h := ((Real.hasDerivAt_sqrt hm.ne').div_const (2 * π * ℓ)).add
    ((hd.div (hasDerivAt_id' M) hm.ne').const_mul (N * ℓp / (2 * π * ℓ^2)))
  refine HasDerivAt.congr_of_eventuallyEq ?_ (f := fun m =>
    btzTemp ℓ m + N * ℓp / (2 * π * ℓ^2) * (F m / m)) ?_
  · convert h using 1
    rw [coolingFactor, eps, qbtzEps_alpha N ℓp _ hl hm]
    field_simp
    ring_nf
    rw [sq_sqrt hm.le, show √M ^ 3 = M * √M by rw [pow_succ, sq_sqrt hm.le]]
    ring
  · filter_upwards [lt_mem_nhds hm] with m h using temperature_eq hl h N ℓp F

theorem cooling_iff (hl : 0 < ℓ) (hm : 0 < M) (hF : 0 < F M)
    (hd : HasDerivAt F D M) (N ℓp : ℝ) :
    0 < deriv (temperature ℓ N ℓp F) M ↔
      0 < 1 + 2 * eps ℓ N ℓp F M * (M * D / F M - 1) := by
  rw [(temperature_deriv hl hm hF hd N ℓp).deriv, lt_div_iff₀ (by positivity), zero_mul]
  rfl

theorem critical_slope_iff (hl : 0 < ℓ) (hm : 0 < M) (hF : 0 < F M)
    (hd : HasDerivAt F D M) (hN : 0 < N) (hp : 0 < ℓp) :
    deriv (temperature ℓ N ℓp F) M = 0 ↔
      M * D / F M = 1 - 1 / (2 * eps ℓ N ℓp F M) := by
  have he : 0 < eps ℓ N ℓp F M := by unfold eps qbtzEps qbtzAlpha; positivity
  rw [(temperature_deriv hl hm hF hd N ℓp).deriv, div_eq_iff (by positivity), zero_mul,
    coolingFactor, show (M * D / F M = 1 - 1 / (2 * eps ℓ N ℓp F M)) ↔
      1 / (2 * eps ℓ N ℓp F M) = 1 - M * D / F M by constructor <;> intro h <;> linarith,
    div_eq_iff (by positivity)]
  constructor <;> intro h <;> nlinarith

theorem negative_capacity_iff (hk : 0 < κ) (hl : 0 < ℓ) (hm : 0 < M) (hF : 0 < F M)
    (hd : HasDerivAt F D M) (hN : 0 < N) (hp : 0 < ℓp) :
    deriv (nmgMass κ) M / deriv (temperature ℓ N ℓp F) M < 0 ↔
      M * D / F M < 1 - 1 / (2 * eps ℓ N ℓp F M) := by
  have he : 0 < eps ℓ N ℓp F M := by unfold eps qbtzEps qbtzAlpha; positivity
  rw [(mass_deriv κ M).deriv, (temperature_deriv hl hm hF hd N ℓp).deriv,
    div_neg_iff, div_lt_iff₀ (by positivity : 0 < 4 * π * ℓ * √M), zero_mul]
  have h : 0 < 2 * π / κ := by positivity
  simp only [h, not_lt_of_ge h.le, true_and, false_and, or_false]
  rw [coolingFactor, lt_sub_comm, div_lt_iff₀ (by positivity)]
  constructor <;> intro h' <;> nlinarith

/-! ## Local gravitational curvature term

For the static circular ansatz, take the reduced Wald multiplier
1 + 2ℓ²(-f''/4 + f'/(2r)) as input. The next identity is its algebraic
evaluation on the metric in (6.1). It does not postulate a matter entropy.
-/

theorem curvature_multiplier (hl : 0 < ℓ) {r : ℝ} (hr : 0 < r) (α : ℝ) :
    1 + 2 * ℓ^2 * (-(2 / ℓ^2 + α / r) / 4 +
      (2 * r / ℓ^2 + α * log (r / ℓ)) / (2 * r)) =
      2 + α * ℓ^2 / r * (log (r / ℓ) - 1/2) := by
  field_simp
  ring

/-- In the term already proportional to α the log is evaluated at r_B. -/
def localWald (κ ℓ N ℓp : ℝ) (F : ℝ → ℝ) (m : ℝ) :=
  geometric κ ℓ N ℓp F m + 4 * π^2 / κ * qbtzAlpha N ℓp (F m) m ℓ *
    ℓ^2 * (log (btzRadius ℓ m / ℓ) - 1/2)

theorem localWald_eq (hk : 0 < κ) (hl : 0 < ℓ) (hm : 0 < M) (N ℓp : ℝ) (F : ℝ → ℝ) :
    localWald κ ℓ N ℓp F M = nmgWaldEntropy κ (btzRadius ℓ M) + coeff κ N ℓp * (F M / M) := by
  rw [localWald, geometric_eq hk hl hm, btzRadius_div hl, log_sqrt hm.le, qbtzAlpha, coeff]
  field_simp
  ring

theorem localWald_deriv (hk : 0 < κ) (hl : 0 < ℓ) (hm : 0 < M)
    (hd : HasDerivAt F D M) (N ℓp : ℝ) :
    HasDerivAt (localWald κ ℓ N ℓp F) (density κ ℓ N ℓp F M + coeff κ N ℓp * D / M) M := by
  have h := (classical_first_law hk ℓ hm).add
    ((hd.div (hasDerivAt_id' M) hm.ne').const_mul (coeff κ N ℓp))
  refine HasDerivAt.congr_of_eventuallyEq ?_ (f := fun m =>
    nmgWaldEntropy κ (btzRadius ℓ m) + coeff κ N ℓp * (F m / m)) ?_
  · convert h using 1
    rw [density_eq hl hm]
    field_simp
    ring
  · filter_upwards [lt_mem_nhds hm] with m h using localWald_eq hk hl h N ℓp F

theorem localWald_constant (hk : 0 < κ) (hl : 0 < ℓ) (hf : 0 < Mf) (ho : Mf ≤ M₀)
    (N ℓp F₀ : ℝ) :
    deltaS κ ℓ N ℓp (fun _ => F₀) M₀ Mf =
      localWald κ ℓ N ℓp (fun _ => F₀) Mf - localWald κ ℓ N ℓp (fun _ => F₀) M₀ := by
  rw [integrated_first_law hk hl hf ho continuousOn_const, constant_integral hf ho,
    localWald_eq hk hl hf, localWald_eq hk hl (hf.trans_le ho)]
  unfold nmgWaldEntropy btzRadius
  ring

/-- For a C¹ source, the finite remainder after including local curvature is
the oriented integral of the source derivative. -/
theorem localWald_residual (hk : 0 < κ) (hl : 0 < ℓ) (hf : 0 < Mf) (ho : Mf ≤ M₀)
    {dF : ℝ → ℝ} (hd : ∀ m ∈ Set.Icc Mf M₀, HasDerivAt F (dF m) m)
    (hc : ContinuousOn dF (Set.Icc Mf M₀)) (N ℓp : ℝ) :
    deltaS κ ℓ N ℓp F M₀ Mf - (localWald κ ℓ N ℓp F Mf - localWald κ ℓ N ℓp F M₀) =
      coeff κ N ℓp * ∫ m in Mf..M₀, dF m / m := by
  have hF : ContinuousOn F (Set.Icc Mf M₀) :=
    fun m hm => (hd m hm).continuousAt.continuousWithinAt
  have hi : IntervalIntegrable (fun m => dF m / m) volume Mf M₀ := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le ho]
    exact hc.div continuousOn_id fun _ hm => (hf.trans_le hm.1).ne'
  have h : (∫ m in Mf..M₀, dF m / m - F m / m^2) = F M₀ / M₀ - F Mf / Mf := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun m => F m / m) _
      (hi.sub (kernel_int hf ho hF))
    intro m hm
    rw [Set.uIcc_of_le ho] at hm
    have hp := hf.trans_le hm.1
    convert (hd m hm).div (hasDerivAt_id' m) hp.ne' using 1
    field_simp
    ring
  rw [intervalIntegral.integral_sub hi (kernel_int hf ho hF)] at h
  rw [integrated_first_law hk hl hf ho hF, localWald_eq hk hl hf,
    localWald_eq hk hl (hf.trans_le ho), sub_eq_iff_eq_add.mp h]
  unfold nmgWaldEntropy btzRadius
  ring

end
end HorizonKinematics.Future.SemiclassicalNMG
