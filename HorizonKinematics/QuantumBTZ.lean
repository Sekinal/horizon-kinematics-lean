import HorizonKinematics.Basic

/-!
# Quantum-backreacted BTZ geometry (Section 6)

The matching is exact. The perturbative formulas refer to a local branch of zeros
through the BTZ radius. In the finite-energy problem the coupling is frozen at
the initial mass, both for the linearized entropy and for the exact cooling bound.
-/

namespace HorizonKinematics.QuantumBTZ

open Real Filter Asymptotics
open scoped Topology
noncomputable section

variable {ℓ M α r κ M0 N ℓp F E ω : ℝ}

/-! ## Equations (6.1)–(6.3) -/

theorem qbtzAlpha_pos (hN : 0 < N) (hp : 0 < ℓp) (hF : 0 < F)
    (hM : 0 < M) (hl : 0 < ℓ) : 0 < qbtzAlpha N ℓp F M ℓ := by
  unfold qbtzAlpha
  positivity

theorem qbtzEps_alpha (N ℓp F : ℝ) (hl : 0 < ℓ) (hM : 0 < M) :
    qbtzEps (qbtzAlpha N ℓp F M ℓ) ℓ M = N * ℓp * F / (ℓ * M * √M) := by
  unfold qbtzEps qbtzAlpha
  field_simp
  ring

section Matching
variable (p : NLEDBTZParams) {q : ℝ}
  (ha : 0 < α) (hq : q = -α * p.γ / (2 * √2 * p.κ))
  (hb : p.β = -α / (2 * exp 1 * p.κ * p.ℓ))

include ha hq in
theorem matched_charge :
    q / p.γ = -α / (2 * √2 * p.κ) ∧ q / p.γ < 0 := by
  have hk := p.hκ
  have hg := p.hγ
  have eq : q / p.γ = -α / (2 * √2 * p.κ) := by
    rw [hq]
    field_simp
    ring
  exact ⟨eq, eq.symm ▸ div_neg_of_neg_of_pos (neg_neg_of_pos ha) (by positivity)⟩

include ha hq hb in
theorem matched_reality :
    p.β * p.γ / q = √2 / (exp 1 * p.ℓ) ∧ p.IsRealSector q := by
  have hk := p.hκ
  have hl := p.hℓ
  have hg := p.hγ
  have eq : p.β * p.γ / q = √2 / (exp 1 * p.ℓ) := by
    rw [hb, hq]
    field_simp
    ring
  refine ⟨eq, ?_⟩
  unfold NLEDBTZParams.IsRealSector
  rw [eq]
  positivity

include ha hq hb in
/-- The matching even holds without imposing positivity of the mass or radius. -/
theorem matched_metric (M r : ℝ) :
    p.metric M q r = qbtzMetric p.ℓ M α r := by
  have hk := p.hκ
  have hl := p.hℓ
  have harg : p.β * p.γ * r / (√2 * q) = r / (exp 1 * p.ℓ) := by
    calc
      _ = (p.β * p.γ / q) * r / √2 := by simp only [div_eq_mul_inv, mul_inv_rev]; ring
      _ = _ := by rw [(matched_reality p ha hq hb).1]; field_simp; ring
  have hcoef : 2 * √2 * p.κ * q * r / p.γ = -α * r := by
    calc
      _ = 2 * √2 * p.κ * (q / p.γ) * r := by ring
      _ = _ := by rw [(matched_charge p ha hq).1]; field_simp; ring
  unfold NLEDBTZParams.metric qbtzMetric
  rw [harg, hcoef]
  ring

end Matching

/-! ## Radial derivatives and temperature -/

private lemma log_arg (hl : 0 < ℓ) (hr : 0 < r) :
    log (r / (exp 1 * ℓ)) = log (r / ℓ) - 1 := by
  rw [log_div hr.ne' (by positivity), log_mul (exp_pos 1).ne' hl.ne',
    log_exp, log_div hr.ne' hl.ne']
  ring

theorem hasDerivAt_qbtzMetric (M α : ℝ) (hl : 0 < ℓ) (hr : 0 < r) :
    HasDerivAt (qbtzMetric ℓ M α) (2 * r / ℓ^2 + α * log (r / ℓ)) r := by
  have d := hasDerivAt_id' r
  have dl := (d.div_const (exp 1 * ℓ)).log (by dsimp; positivity)
  convert (((d.pow 2).div_const (ℓ^2)).sub_const M).add ((d.const_mul α).mul dl) using 1
  rw [log_arg hl hr]
  field_simp
  ring

theorem hasDerivAt_radialSlope (α : ℝ) (hl : 0 < ℓ) (hr : 0 < r) :
    HasDerivAt (deriv (qbtzMetric ℓ M α)) (2 / ℓ^2 + α / r) r := by
  have d := hasDerivAt_id' r
  have dl := (d.div_const ℓ).log (by dsimp; positivity)
  have h : HasDerivAt (fun x => 2 * x / ℓ^2 + α * log (x / ℓ)) (2 / ℓ^2 + α / r) r := by
    convert ((d.const_mul 2).div_const (ℓ^2)).add (dl.const_mul α) using 1
    field_simp
  apply h.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hr] with x hx using (hasDerivAt_qbtzMetric M α hl hx).deriv

theorem qbtzMetric_deriv2 (M : ℝ) (hl : 0 < ℓ) (ha : 0 < α) (hr : 0 < r) :
    deriv (deriv (qbtzMetric ℓ M α)) r = 2 / ℓ^2 + α / r ∧ 0 < 2 / ℓ^2 + α / r :=
  ⟨(hasDerivAt_radialSlope α hl hr).deriv, by positivity⟩

theorem strictConvexOn_qbtzMetric (M : ℝ) (hl : 0 < ℓ) (ha : 0 < α) :
    StrictConvexOn ℝ (Set.Ioi 0) (qbtzMetric ℓ M α) := by
  apply strictConvexOn_of_deriv2_pos' (convex_Ioi _)
  · exact fun x hx => (hasDerivAt_qbtzMetric M α hl hx).continuousAt.continuousWithinAt
  · intro x hx
    change 0 < deriv (deriv (qbtzMetric ℓ M α)) x
    rw [(qbtzMetric_deriv2 M hl ha hx).1]
    exact (qbtzMetric_deriv2 M hl ha hx).2

/-- Exact Hawking temperature evaluated at a given radius. -/
def qbtzTemp (ℓ α r : ℝ) := hawkingTemp (2 * r / ℓ^2 + α * log (r / ℓ))

theorem qbtzTemp_eq (M α : ℝ) (hl : 0 < ℓ) (hr : 0 < r) :
    qbtzTemp ℓ α r = hawkingTemp (deriv (qbtzMetric ℓ M α) r) := by
  rw [(hasDerivAt_qbtzMetric M α hl hr).deriv]
  rfl


/-! ## Equations (6.4) and (6.5) -/

/-- First-order horizon radius, with the BTZ value included. -/
def r_h_lin (ℓ M α : ℝ) :=
  btzRadius ℓ M * (1 + qbtzEps α ℓ M * (1 - log (√M)))

lemma btzRadius_pos (hl : 0 < ℓ) (hM : 0 < M) : 0 < btzRadius ℓ M :=
  mul_pos hl (sqrt_pos.2 hM)

lemma btzTemp_pos (hl : 0 < ℓ) (hM : 0 < M) : 0 < btzTemp ℓ M := by
  unfold btzTemp
  positivity

lemma btzRadius_div (hl : 0 < ℓ) (M : ℝ) : btzRadius ℓ M / ℓ = √M := by
  unfold btzRadius
  field_simp

lemma btzRadius_sq (ℓ : ℝ) (hM : 0 < M) : btzRadius ℓ M ^ 2 = ℓ^2 * M := by
  rw [btzRadius, mul_pow, sq_sqrt hM.le]

theorem r_h_lin_eq (ℓ α : ℝ) (hM : 0 < M) :
    r_h_lin ℓ M α = btzRadius ℓ M + α * (ℓ^2 / 2 * (1 - log (√M))) := by
  unfold r_h_lin btzRadius qbtzEps
  field_simp
  ring

@[simp] theorem r_h_lin_zero (ℓ M : ℝ) : r_h_lin ℓ M 0 = btzRadius ℓ M := by
  simp [r_h_lin, qbtzEps]

theorem hasDerivAt_r_h_lin (ℓ α : ℝ) (hM : 0 < M) :
    HasDerivAt (r_h_lin ℓ M) (ℓ^2 / 2 * (1 - log (√M))) α := by
  simp_rw [show r_h_lin ℓ M = fun a => btzRadius ℓ M + a * (ℓ^2 / 2 * (1 - log (√M)))
    from funext fun a => r_h_lin_eq ℓ a hM]
  simpa only [one_mul] using
    ((hasDerivAt_id' α).mul_const (ℓ^2 / 2 * (1 - log (√M)))).const_add (btzRadius ℓ M)

/-- Both the value and first derivative of the metric residual vanish. -/
theorem r_h_lin_cancellation (hl : 0 < ℓ) (hM : 0 < M) :
    qbtzMetric ℓ M 0 (r_h_lin ℓ M 0) = 0 ∧
    HasDerivAt (fun a => qbtzMetric ℓ M a (r_h_lin ℓ M a)) 0 0 := by
  constructor
  · rw [r_h_lin_zero, qbtzMetric, btzRadius_sq ℓ hM]
    field_simp
  · have d := hasDerivAt_r_h_lin ℓ 0 hM
    have dl := (d.div_const (exp 1 * ℓ)).log (by
      rw [r_h_lin_zero]
      exact (div_pos (btzRadius_pos hl hM) (by positivity)).ne')
    convert (((d.pow 2).div_const (ℓ^2)).sub_const M).add
      (((hasDerivAt_id' (0 : ℝ)).mul d).mul dl) using 1
    rw [r_h_lin_zero, log_arg hl (btzRadius_pos hl hM), btzRadius_div hl]
    field_simp
    ring

theorem r_h_lin_shrinks_iff (hl : 0 < ℓ) (hM : 0 < M) (ha : 0 < α) :
    r_h_lin ℓ M α < btzRadius ℓ M ↔ exp 2 < M := by
  have neg (x : ℝ) : α * (ℓ^2 / 2) * x < 0 ↔ x < 0 := by
    simpa only [mul_zero] using (mul_lt_mul_left (show 0 < α * (ℓ^2 / 2) by positivity) :
      α * (ℓ^2 / 2) * x < α * (ℓ^2 / 2) * 0 ↔ x < 0)
  rw [r_h_lin_eq ℓ α hM, add_lt_iff_neg_left, ← mul_assoc, neg, sub_neg, log_sqrt hM.le,
    ← log_lt_log_iff (exp_pos 2) hM, log_exp]
  constructor <;> intro h <;> linarith

theorem temperature_log_cancellation (α : ℝ) (hl : 0 < ℓ) (hM : 0 < M) :
    2 * (r_h_lin ℓ M α - btzRadius ℓ M) / ℓ^2 +
      α * log (btzRadius ℓ M / ℓ) = α := by
  rw [r_h_lin_eq ℓ α hM, btzRadius_div hl]
  field_simp
  ring

theorem temperature_ratio (α : ℝ) (hl : 0 < ℓ) (hM : 0 < M) :
    (btzTemp ℓ M + α / (4 * π)) / btzTemp ℓ M = 1 + qbtzEps α ℓ M := by
  unfold btzTemp qbtzEps
  field_simp
  ring

theorem smaller_and_hotter (hl : 0 < ℓ) (ha : 0 < α) (h : exp 2 < M) :
    r_h_lin ℓ M α < btzRadius ℓ M ∧ btzTemp ℓ M < btzTemp ℓ M + α / (4 * π) :=
  ⟨(r_h_lin_shrinks_iff hl ((exp_pos 2).trans h) ha).2 h,
    lt_add_of_pos_right _ (by positivity)⟩

/-! ## Neutral-probe enhancement (6.6) and Footnote 2 -/

theorem emission_ratio (ω ε : ℝ) (hl : 0 < ℓ) (hM : 0 < M) (he : 1 + ε ≠ 0) :
    -ω / (btzTemp ℓ M * (1 + ε)) - -ω / btzTemp ℓ M =
      (ω / btzTemp ℓ M) * ε / (1 + ε) := by
  have ht := btzTemp_pos hl hM
  field_simp
  ring

theorem emission_remainder (ω ε : ℝ) (hl : 0 < ℓ) (hM : 0 < M) (he : 1 + ε ≠ 0) :
    -ω / (btzTemp ℓ M * (1 + ε)) - -ω / btzTemp ℓ M - (ω / btzTemp ℓ M) * ε =
      -(ω / btzTemp ℓ M) * ε^2 / (1 + ε) := by
  rw [emission_ratio ω ε hl hM he]
  have ht := btzTemp_pos hl hM
  field_simp
  ring

theorem emission_linear_term (hl : 0 < ℓ) (hM : 0 < M) (N ℓp F ω : ℝ) :
    (ω / btzTemp ℓ M) * qbtzEps (qbtzAlpha N ℓp F M ℓ) ℓ M =
      2 * π * N * ℓp * F / M^2 * ω := by
  rw [qbtzEps_alpha N ℓp F hl hM, btzTemp]
  field_simp
  ring_nf
  rw [sq_sqrt hM.le]
  ring

theorem emission_enhancement (hl : 0 < ℓ) (hM : 0 < M) (hN : 0 < N)
    (hp : 0 < ℓp) (hF : 0 < F) (hw : 0 < ω) :
    let ε := qbtzEps (qbtzAlpha N ℓp F M ℓ) ℓ M
    0 < 2 * π * N * ℓp * F / M^2 * ω ∧
    0 < -ω / (btzTemp ℓ M * (1 + ε)) - -ω / btzTemp ℓ M := by
  intro ε
  have ht := btzTemp_pos hl hM
  have he : 0 < ε := by unfold ε qbtzEps qbtzAlpha; positivity
  rw [emission_ratio ω ε hl hM (by positivity)]
  constructor <;> positivity

theorem wald_entropy {mg2_ell2 : ℝ} (SE : ℝ) (h : mg2_ell2 = -1 / 2) :
    (1 - 1 / (2 * mg2_ell2)) * SE = 2 * SE := by
  rw [h]
  ring


/-! ## Equation (6.7) with the initial coupling held fixed -/

def deltaS_NLED_firstOrder (κ ℓ M0 N ℓp F E : ℝ) :=
  (4 * π^2 * ℓ * √M0 / κ) * (√(1 - κ * E / (π * M0)) - 1) -
    (2 * π^2 * N * ℓp * F / (κ * M0)) * log (1 - κ * E / (π * M0))

private lemma frozen_radius (hl : 0 < ℓ) (hi : 0 < M0) (hm : 0 < M) (N ℓp F : ℝ) :
    r_h_lin ℓ M (qbtzAlpha N ℓp F M0 ℓ) =
      ℓ * √M + N * ℓp * F / M0 * (1 - log M / 2) := by
  rw [r_h_lin_eq ℓ _ hm, log_sqrt hm.le, qbtzAlpha, btzRadius]
  field_simp
  ring

/-- The factor 2 in the logarithm comes from subtracting the two log square roots. -/
theorem deltaS_NLED_eq (hk : 0 < κ) (hl : 0 < ℓ) (hi : 0 < M0)
    (hf : 0 < M0 - κ * E / π) (N ℓp F : ℝ) :
    (4 * π^2 / κ) * (r_h_lin ℓ (M0 - κ * E / π) (qbtzAlpha N ℓp F M0 ℓ) -
      r_h_lin ℓ M0 (qbtzAlpha N ℓp F M0 ℓ)) =
      deltaS_NLED_firstOrder κ ℓ M0 N ℓp F E := by
  have heq : 1 - κ * E / (π * M0) = (M0 - κ * E / π) / M0 := by
    field_simp
    ring
  rw [frozen_radius hl hi hf, frozen_radius hl hi hi, deltaS_NLED_firstOrder,
    heq, sqrt_div hf.le, log_div hf.ne' hi.ne']
  have hs : √M0 ≠ 0 := (sqrt_pos.2 hi).ne'
  generalize √(M0 - κ * E / π) = y
  generalize log (M0 - κ * E / π) = z
  field_simp
  ring

theorem log_correction_pos (hk : 0 < κ) (hi : 0 < M0) (hN : 0 < N)
    (hp : 0 < ℓp) (hF : 0 < F) (hE : 0 < E) (hmax : E < π * M0 / κ) :
    0 < -(2 * π^2 * N * ℓp * F / (κ * M0)) * log (1 - κ * E / (π * M0)) := by
  have hlt : κ * E / (π * M0) < 1 :=
    (div_lt_one (by positivity)).2 (by rw [mul_comm κ]; exact (lt_div_iff₀ hk).1 hmax)
  exact mul_pos_of_neg_of_neg (neg_neg_of_pos (by positivity))
    (log_neg (sub_pos.2 hlt) (sub_lt_self _ (by positivity)))

@[simp] theorem deltaS_NLED_zero (κ ℓ M0 N ℓp F : ℝ) :
    deltaS_NLED_firstOrder κ ℓ M0 N ℓp F 0 = 0 := by
  simp [deltaS_NLED_firstOrder]

theorem hasDerivAt_deltaS_NLED_firstOrder (hk : 0 < κ) (hl : 0 < ℓ) (hi : 0 < M0)
    (N ℓp F : ℝ) :
    HasDerivAt (deltaS_NLED_firstOrder κ ℓ M0 N ℓp F)
      (-1 / btzTemp ℓ M0 + qbtzEps (qbtzAlpha N ℓp F M0 ℓ) ℓ M0 / btzTemp ℓ M0) 0 := by
  have d := (((hasDerivAt_id' (0 : ℝ)).const_mul κ).div_const (π * M0)).const_sub 1
  have ds := (d.sqrt (by norm_num)).sub_const 1
  have dl := d.log (by norm_num)
  convert (ds.const_mul (4 * π^2 * ℓ * √M0 / κ)).sub
    (dl.const_mul (2 * π^2 * N * ℓp * F / (κ * M0))) using 1
  rw [qbtzEps_alpha N ℓp F hl hi, btzTemp]
  norm_num
  field_simp
  ring_nf
  rw [show √M0 ^ 3 = M0 * √M0 by rw [pow_succ, sq_sqrt hi.le],
      show √M0 ^ 4 = M0 ^ 2 by rw [show 4 = 2 * 2 by rfl, pow_mul, sq_sqrt hi.le],
      sq_sqrt hi.le]
  ring


/-! ## Exact horizons and global cooling at fixed coupling -/

private lemma metric_continuousOn (M α : ℝ) (hl : 0 < ℓ) {u v : ℝ} (hu : 0 < u) :
    ContinuousOn (qbtzMetric ℓ M α) (Set.Icc u v) :=
  fun _ hx => (hasDerivAt_qbtzMetric M α hl (hu.trans_le hx.1)).continuousAt.continuousWithinAt

/-- Bracket a zero between the classical radius and the zero of the logarithm. -/
theorem horizon_exists (hl : 0 < ℓ) (hM : 0 < M) (ha : 0 < α) :
    ∃ r, 0 < r ∧ qbtzMetric ℓ M α r = 0 := by
  let u := min (btzRadius ℓ M) (exp 1 * ℓ)
  let v := max (btzRadius ℓ M) (exp 1 * ℓ)
  have hb := btzRadius_pos hl hM
  have he : 0 < exp 1 * ℓ := by positivity
  have hu : 0 < u := lt_min hb he
  have hub : u ≤ btzRadius ℓ M := min_le_left _ _
  have hbv : btzRadius ℓ M ≤ v := le_max_left _ _
  have h1 : qbtzMetric ℓ M α u ≤ 0 := by
    apply add_nonpos
    · apply sub_nonpos.mpr
      rw [div_le_iff₀ (by positivity), mul_comm M, ← btzRadius_sq ℓ hM]
      exact pow_le_pow_left₀ hu.le hub 2
    · exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
        (log_nonpos (by positivity) ((div_le_one he).2 (min_le_right _ _)))
  have h2 : 0 ≤ qbtzMetric ℓ M α v := by
    apply add_nonneg
    · apply sub_nonneg.mpr
      rw [le_div_iff₀ (by positivity), mul_comm M, ← btzRadius_sq ℓ hM]
      exact pow_le_pow_left₀ hb.le hbv 2
    · exact mul_nonneg (mul_nonneg ha.le (hb.le.trans hbv))
        (log_nonneg ((one_le_div he).2 (le_max_right _ _)))
  obtain ⟨x, hx, heq⟩ := intermediate_value_Icc (hub.trans hbv)
    (metric_continuousOn M α hl hu) (show 0 ∈ Set.Icc _ _ from ⟨h1, h2⟩)
  exact ⟨x, hu.trans_le hx.1, heq⟩

theorem horizon_slope_pos (hl : 0 < ℓ) (hM : 0 < M) (ha : 0 < α)
    (hr : 0 < r) (hz : qbtzMetric ℓ M α r = 0) :
    0 < 2 * r / ℓ^2 + α * log (r / ℓ) := by
  rw [qbtzMetric, log_arg hl hr] at hz
  have hid : 2 * r / ℓ^2 + α * log (r / ℓ) = M / r + r / ℓ^2 + α := by
    field_simp at hz ⊢
    linear_combination ℓ^2 * hz
  rw [hid]
  positivity


/-- Strict tangent inequality in either radial direction. -/
theorem metric_tangent_gap (M : ℝ) (hl : 0 < ℓ) (ha : 0 < α) {u v : ℝ}
    (hu : 0 < u) (hv : 0 < v) (hne : u ≠ v) :
    (2 * v / ℓ^2 + α * log (v / ℓ)) * (u - v) <
      qbtzMetric ℓ M α u - qbtzMetric ℓ M α v := by
  have hlog := log_lt_sub_one_of_pos (div_pos hv hu)
    (mt (div_eq_one_iff_eq hu.ne').mp hne.symm)
  have hpos : 0 < (u-v)^2/ℓ^2 + α*u*(v/u - 1 - log (v/u)) :=
    add_pos_of_nonneg_of_pos (by positivity) (mul_pos (mul_pos ha hu) (sub_pos.mpr hlog))
  rw [← sub_pos]
  convert hpos using 1
  unfold qbtzMetric
  rw [log_arg hl hu, log_arg hl hv, log_div hv.ne' hu.ne',
    log_div hu.ne' hl.ne', log_div hv.ne' hl.ne']
  field_simp
  ring

/-- Above a positive-mass horizon, the metric is strictly positive. -/
private theorem positive_outside (hl : 0 < ℓ) (hM : 0 < M) (ha : 0 < α)
    (hr : 0 < r) (hz : qbtzMetric ℓ M α r = 0) {s : ℝ} (hs : r < s) :
    0 < qbtzMetric ℓ M α s := by
  have h := metric_tangent_gap M hl ha (hr.trans hs) hr hs.ne'
  rw [hz, sub_zero] at h
  exact (mul_pos (horizon_slope_pos hl hM ha hr hz) (sub_pos.2 hs)).trans h

theorem horizon_existsUnique (hl : 0 < ℓ) (hM : 0 < M) (ha : 0 < α) :
    ∃! r, 0 < r ∧ qbtzMetric ℓ M α r = 0 := by
  obtain ⟨x, hx, he⟩ := horizon_exists hl hM ha
  refine ⟨x, ⟨hx, he⟩, ?_⟩
  rintro y ⟨hy, hyz⟩
  rcases lt_trichotomy y x with h | h | h
  · exact ((positive_outside hl hM ha hy hyz h).ne' he).elim
  · exact h
  · exact ((positive_outside hl hM ha hx he h).ne' hyz).elim

theorem unique_simple_horizon (hl : 0 < ℓ) (hM : 0 < M) (ha : 0 < α) :
    ∃! r, 0 < r ∧ qbtzMetric ℓ M α r = 0 ∧ 0 < deriv (qbtzMetric ℓ M α) r := by
  obtain ⟨x, ⟨hx, he⟩, hu⟩ := horizon_existsUnique hl hM ha
  refine ⟨x, ⟨hx, he, ?_⟩, fun y hy => hu y ⟨hy.1, hy.2.1⟩⟩
  rw [(hasDerivAt_qbtzMetric M α hl hx).deriv]
  exact horizon_slope_pos hl hM ha hx he

theorem qbtzTemp_strictMonoOn (hl : 0 < ℓ) (ha : 0 < α) :
    StrictMonoOn (qbtzTemp ℓ α) (Set.Ioi 0) := by
  intro u hu v _ huv
  have hu' : 0 < u := hu
  exact div_lt_div_of_pos_right
    (add_lt_add (div_lt_div_of_pos_right (by linarith : 2 * u < 2 * v) (by positivity))
      (mul_lt_mul_of_pos_left (log_lt_log (div_pos hu' hl)
        (div_lt_div_of_pos_right huv hl)) ha)) (by positivity)


section Cooling

variable {r₀ r_f : ℝ} (hl : 0 < ℓ) (hk : 0 < κ) (hi : 0 < M0)
  (ha : 0 < α) (hE : 0 < E) (h₀ : 0 < r₀) (hf : 0 < r_f)
  (hz : qbtzMetric ℓ M0 α r₀ = 0)
  (hzf : qbtzMetric ℓ (M0 - κ * E / π) α r_f = 0)

include hzf in
private lemma metric_after_loss : qbtzMetric ℓ M0 α r_f = -(κ * E / π) := by
  unfold qbtzMetric at *
  linarith

include hl hk hi ha hE h₀ hf hz hzf

theorem horizon_shrinks : 0 < r_f ∧ r_f < r₀ := by
  have hn : qbtzMetric ℓ M0 α r_f < 0 := by
    rw [metric_after_loss hzf]
    exact neg_neg_of_pos (by positivity)
  refine ⟨hf, ?_⟩
  rcases lt_trichotomy r_f r₀ with h | h | h
  · exact h
  · exact (hn.ne (h.symm ▸ hz)).elim
  · exact (hn.asymm (positive_outside hl hi ha h₀ hz h)).elim

theorem horizon_cools : qbtzTemp ℓ α r_f < qbtzTemp ℓ α r₀ :=
  qbtzTemp_strictMonoOn hl ha hf h₀ (horizon_shrinks hl hk hi ha hE h₀ hf hz hzf).2

/-- No perturbative approximation or assumption of small emitted energy is needed. -/
theorem global_cooling_bound :
    (4 * π^2 / κ) * (r_f - r₀) < -E / qbtzTemp ℓ α r₀ := by
  have hp := horizon_slope_pos hl hi ha h₀ hz
  have hlt := (horizon_shrinks hl hk hi ha hE h₀ hf hz hzf).2
  have h := metric_tangent_gap M0 hl ha hf h₀ hlt.ne
  rw [metric_after_loss hzf, hz, sub_zero] at h
  have h' := mul_lt_mul_of_pos_left h
    (show 0 < 4 * π^2 / (κ * (2 * r₀ / ℓ^2 + α * log (r₀ / ℓ))) by positivity)
  unfold qbtzTemp hawkingTemp
  generalize 2 * r₀ / ℓ^2 + α * log (r₀ / ℓ) = s at hp h' ⊢
  convert h' using 1 <;> field_simp <;> ring

end Cooling


/-! ## An exact local branch through the BTZ horizon

Factoring the difference of squares gives an equation of the form
`r - r_B = α * displacement ℓ M r`. This avoids dividing by a logarithm
and also covers the transition mass `M = exp 2`. -/

private def displacement (ℓ M x : ℝ) :=
  ℓ^2 * x * (1 - log (x / ℓ)) / (x + btzRadius ℓ M)

private lemma displacement_diff (hl : 0 < ℓ) (hm : 0 < M) (hr : 0 < r) :
    DifferentiableAt ℝ (displacement ℓ M) r := by
  have hb := btzRadius_pos hl hm
  unfold displacement
  fun_prop (disch := positivity)

private lemma displacement_base (hl : 0 < ℓ) (hm : 0 < M) :
    displacement ℓ M (btzRadius ℓ M) = ℓ^2 / 2 * (1 - log (√M)) := by
  have hb := btzRadius_pos hl hm
  rw [displacement, btzRadius_div hl]
  field_simp
  ring

private lemma metric_factored (hl : 0 < ℓ) (hm : 0 < M) (hr : 0 < r) (a : ℝ) :
    qbtzMetric ℓ M a r =
      (r - btzRadius ℓ M - a * displacement ℓ M r) * (r + btzRadius ℓ M) / ℓ^2 := by
  have hb := btzRadius_pos hl hm
  rw [qbtzMetric, log_arg hl hr, displacement]
  field_simp
  ring_nf
  rw [btzRadius_sq ℓ hm]

/-- A two-sided germ of positive roots, including for small negative perturbations.
For positive coupling the global uniqueness theorem identifies these roots. -/
theorem exists_horizon_branch (hl : 0 < ℓ) (hm : 0 < M) :
    ∃ R : ℝ → ℝ, R 0 = btzRadius ℓ M ∧
      (∀ᶠ a in 𝓝 0, 0 < R a ∧ qbtzMetric ℓ M a (R a) = 0) ∧
      HasDerivAt R (ℓ^2 / 2 * (1 - log (√M))) 0 := by
  let b := btzRadius ℓ M
  let g := displacement ℓ M
  let I := Set.Icc (b/2) (2*b)
  have hb : 0 < b := btzRadius_pos hl hm
  have hpos (x : ℝ) (hx : x ∈ I) : 0 < x := lt_of_lt_of_le (by positivity) hx.1
  have cg : ContinuousOn g I :=
    fun x hx => (displacement_diff hl hm (hpos x hx)).continuousAt.continuousWithinAt
  let f := fun a x : ℝ => x - b - a * g x
  have cf (x : ℝ) : Continuous (fun a => f a x) := by unfold f; fun_prop
  have hleft : ∀ᶠ a in 𝓝 0, f a (b/2) < 0 :=
    (cf _).continuousAt.eventually (gt_mem_nhds (by unfold f; linarith))
  have hright : ∀ᶠ a in 𝓝 0, 0 < f a (2*b) :=
    (cf (2*b)).continuousAt.eventually (lt_mem_nhds (by simp only [f, zero_mul, sub_zero]; linarith))
  let R := fun a => Classical.epsilon (fun x => x ∈ I ∧ f a x = 0)
  have hs : ∀ᶠ a in 𝓝 0, R a ∈ I ∧ R a - b = a * g (R a) := by
    filter_upwards [hleft, hright] with a ha ha'
    have c : ContinuousOn (f a) I :=
      (continuousOn_id.sub continuousOn_const).sub (continuousOn_const.mul cg)
    have hex : ∃ x ∈ I, f a x = 0 := intermediate_value_Icc
      (by linarith : b/2 ≤ 2*b) c (show 0 ∈ Set.Icc _ _ from ⟨ha.le, ha'.le⟩)
    have hx : R a ∈ I ∧ f a (R a) = 0 := Classical.epsilon_spec hex
    exact ⟨hx.1, sub_eq_zero.mp hx.2⟩
  have hzero : R 0 = b := sub_eq_zero.mp (by simpa only [zero_mul] using hs.self_of_nhds.2)
  refine ⟨R, hzero, ?_, ?_⟩
  · filter_upwards [hs] with a ha
    have hp := hpos _ ha.1
    refine ⟨hp, ?_⟩
    rw [metric_factored hl hm hp, ha.2, sub_self, zero_mul, zero_div]
  · obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn cg
    have hO : (fun a => R a - b) =O[𝓝 0] (fun a => a) := by
      apply isBigO_iff.mpr
      refine ⟨C, ?_⟩
      filter_upwards [hs] with a ha
      rw [ha.2, norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (hC _ ha.1) (norm_nonneg _)
    have ht : Tendsto R (𝓝 0) (𝓝 b) := by
      simpa using (hO.trans_tendsto tendsto_id).add_const b
    have hg : Tendsto g (𝓝 b) (𝓝 (ℓ^2 / 2 * (1 - log (√M)))) := by
      rw [← displacement_base hl hm]
      exact (displacement_diff hl hm hb).continuousAt
    rw [hasDerivAt_iff_tendsto_slope]
    apply ((hg.comp ht).mono_left nhdsWithin_le_nhds).congr'
    filter_upwards [hs.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with a ha ha0
    rw [slope_def_field, hzero, ha.2, sub_zero, Function.comp_apply]
    exact (mul_div_cancel_left₀ _ (show a ≠ 0 from ha0)).symm


/-- A choice of exact horizon near zero coupling. Only its germ at zero is used. -/
def r_h (ℓ M : ℝ) : ℝ → ℝ :=
  if h : 0 < ℓ ∧ 0 < M then (exists_horizon_branch h.1 h.2).choose
  else fun _ => btzRadius ℓ M

theorem r_h_spec (hl : 0 < ℓ) (hm : 0 < M) :
    r_h ℓ M 0 = btzRadius ℓ M ∧
      ∀ᶠ a in 𝓝 0, 0 < r_h ℓ M a ∧ qbtzMetric ℓ M a (r_h ℓ M a) = 0 := by
  rw [r_h, dif_pos ⟨hl, hm⟩]
  have hs := (exists_horizon_branch hl hm).choose_spec
  exact ⟨hs.1, hs.2.1⟩

/-- The derivative is for a branch of exact roots, not just the linear ansatz. -/
theorem hasDerivAt_r_h (hl : 0 < ℓ) (hm : 0 < M) :
    HasDerivAt (r_h ℓ M) (ℓ^2 / 2 * (1 - log (√M))) 0 := by
  rw [r_h, dif_pos ⟨hl, hm⟩]
  exact (exists_horizon_branch hl hm).choose_spec.2.2

private lemma branch_shift (hl : 0 < ℓ) (hm : 0 < M) :
    ∀ᶠ a in 𝓝 0, r_h ℓ M a - btzRadius ℓ M = a * displacement ℓ M (r_h ℓ M a) := by
  filter_upwards [(r_h_spec hl hm).2] with a ha
  have hb := btzRadius_pos hl hm
  have hz := ha.2
  rw [metric_factored hl hm ha.1, div_eq_zero_iff, mul_eq_zero] at hz
  exact sub_eq_zero.mp ((hz.resolve_right (by positivity)).resolve_right (add_pos ha.1 hb).ne')

/-- Multiplication by the perturbation turns a differentiable coefficient's
first-order variation into a quadratic error. -/
private lemma quadratic_error {g : ℝ → ℝ} (hg : DifferentiableAt ℝ g 0) :
    (fun a => a * (g a - g 0)) =O[𝓝 0] (fun a => a^2) := by
  simpa only [sub_zero, sq] using (isBigO_refl (fun a : ℝ => a) (𝓝 0)).mul hg.isBigO_sub

private lemma eps_scale (hl : 0 < ℓ) (hm : 0 < M) :
    (fun a : ℝ => a^2) =O[𝓝 0] (fun a => qbtzEps a ℓ M ^ 2) := by
  apply (isBigO_self_const_mul ((ℓ / (2 * √M))^2) (by positivity)
    (fun a : ℝ => a^2) (𝓝 0)).congr_right
  intro a
  unfold qbtzEps
  ring

private lemma shift_diff (hl : 0 < ℓ) (hm : 0 < M) :
    DifferentiableAt ℝ (fun a => displacement ℓ M (r_h ℓ M a)) 0 := by
  have hp : 0 < r_h ℓ M 0 := (r_h_spec hl hm).1.symm ▸ btzRadius_pos hl hm
  exact (displacement_diff hl hm hp).comp 0 (hasDerivAt_r_h hl hm).differentiableAt

theorem horizon_ratio_error (hl : 0 < ℓ) (hm : 0 < M) :
    (fun a => r_h ℓ M a / btzRadius ℓ M -
      (1 + qbtzEps a ℓ M * (1 - log (√M)))) =O[𝓝 0] (fun a => a^2) := by
  have h := quadratic_error ((shift_diff hl hm).div_const (btzRadius ℓ M))
  apply h.congr' _ (EventuallyEq.refl _ _)
  filter_upwards [branch_shift hl hm] with a ha
  rw [(r_h_spec hl hm).1, displacement_base hl hm,
    mul_sub, mul_div_assoc', ← ha]
  rw [btzRadius, qbtzEps]
  field_simp
  ring

theorem horizon_ratio_expansion (hl : 0 < ℓ) (hm : 0 < M) :
    (fun a => r_h ℓ M a / btzRadius ℓ M -
      (1 + qbtzEps a ℓ M * (1 - log (√M)))) =o[𝓝 0] (fun a => a) ∧
    (fun a => r_h ℓ M a / btzRadius ℓ M -
      (1 + qbtzEps a ℓ M * (1 - log (√M)))) =O[𝓝 0] (fun a => qbtzEps a ℓ M ^ 2) :=
  ⟨(horizon_ratio_error hl hm).trans_isLittleO (isLittleO_pow_id (by decide)),
    (horizon_ratio_error hl hm).trans (eps_scale hl hm)⟩


/-- The coefficient of the fractional temperature change along the exact branch. -/
private def tempCoeff (ℓ M a : ℝ) :=
  (2 * displacement ℓ M (r_h ℓ M a) / ℓ^2 + log (r_h ℓ M a / ℓ)) / (4 * π * btzTemp ℓ M)

private lemma tempCoeff_diff (hl : 0 < ℓ) (hm : 0 < M) :
    DifferentiableAt ℝ (tempCoeff ℓ M) 0 := by
  have hd := shift_diff hl hm
  have dr := (hasDerivAt_r_h hl hm).differentiableAt
  have hn : r_h ℓ M 0 / ℓ ≠ 0 := by
    rw [(r_h_spec hl hm).1, btzRadius_div hl]
    positivity
  exact (((hd.const_mul 2).div_const (ℓ^2)).add ((dr.div_const ℓ).log hn)).div_const _

private lemma tempCoeff_base (hl : 0 < ℓ) (hm : 0 < M) (a : ℝ) :
    a * tempCoeff ℓ M 0 = qbtzEps a ℓ M := by
  rw [tempCoeff, (r_h_spec hl hm).1, displacement_base hl hm, btzRadius_div hl,
    btzTemp, qbtzEps]
  field_simp
  ring

private lemma branch_temp (hl : 0 < ℓ) (hm : 0 < M) :
    ∀ᶠ a in 𝓝 0, qbtzTemp ℓ a (r_h ℓ M a) =
      btzTemp ℓ M * (1 + a * tempCoeff ℓ M a) := by
  have ht := btzTemp_pos hl hm
  have ht0 : 4 * π * btzTemp ℓ M = 2 * btzRadius ℓ M / ℓ^2 := by
    rw [btzTemp, btzRadius]
    field_simp
    ring
  filter_upwards [branch_shift hl hm] with a ha
  rw [qbtzTemp, hawkingTemp, tempCoeff, div_eq_iff (by positivity)]
  symm
  calc
    _ = 4 * π * btzTemp ℓ M + a *
        (2 * displacement ℓ M (r_h ℓ M a) / ℓ^2 + log (r_h ℓ M a / ℓ)) := by
      field_simp
      ring
    _ = _ := by
      rw [ht0]
      linear_combination (-2 / ℓ^2) * ha

/-- Equation (6.5) as an asymptotic statement about the exact horizon. -/
theorem temperature_ratio_expansion (hl : 0 < ℓ) (hm : 0 < M) :
    (fun a => qbtzTemp ℓ a (r_h ℓ M a) / btzTemp ℓ M -
      (1 + qbtzEps a ℓ M)) =O[𝓝 0] (fun a => qbtzEps a ℓ M ^ 2) := by
  have ht := btzTemp_pos hl hm
  apply ((quadratic_error (tempCoeff_diff hl hm)).trans (eps_scale hl hm)).congr'
    _ (EventuallyEq.refl _ _)
  filter_upwards [branch_temp hl hm] with a ha
  rw [ha, mul_div_cancel_left₀ _ ht.ne', mul_sub, tempCoeff_base hl hm]
  ring


/-- The metric evaluated on the linearized radius is quadratically small. -/
theorem metric_residual_order (hl : 0 < ℓ) (hm : 0 < M) :
    (fun a => qbtzMetric ℓ M a (r_h_lin ℓ M a)) =O[𝓝 0] (fun a => a^2) := by
  let b := btzRadius ℓ M
  let g := displacement ℓ M
  let R := r_h_lin ℓ M
  have hb : 0 < b := btzRadius_pos hl hm
  have hz : R 0 = b := r_h_lin_zero ℓ M
  have dr : DifferentiableAt ℝ R 0 := (hasDerivAt_r_h_lin ℓ 0 hm).differentiableAt
  have dg : DifferentiableAt ℝ g (R 0) := displacement_diff hl hm (hz.symm ▸ hb)
  let c := fun a => (g b - g (R a)) * (R a + b) / ℓ^2
  have dc : DifferentiableAt ℝ c 0 :=
    (((dg.comp 0 dr).const_sub (g b)).mul (dr.add_const b)).div_const _
  have hc : c 0 = 0 := by simp [c, hz]
  have hp : ∀ᶠ a in 𝓝 0, 0 < R a :=
    dr.continuousAt.eventually (lt_mem_nhds (hz.symm ▸ hb))
  apply (quadratic_error dc).congr' _ (EventuallyEq.refl _ _)
  filter_upwards [hp] with a ha
  have hd : R a - b = a * g b := by
    unfold R g b
    rw [r_h_lin_eq ℓ a hm, displacement_base hl hm]
    ring
  change a * (c a - c 0) = qbtzMetric ℓ M a (R a)
  rw [hc, metric_factored hl hm ha, hd]
  unfold c g b
  ring

/-- Equation (6.6) including the error from evaluating the temperature
at the true perturbed horizon. -/
theorem emission_expansion (ω : ℝ) (hl : 0 < ℓ) (hm : 0 < M) :
    (fun a => -ω / qbtzTemp ℓ a (r_h ℓ M a) - -ω / btzTemp ℓ M -
      (ω / btzTemp ℓ M) * qbtzEps a ℓ M) =O[𝓝 0]
      (fun a => (ω / btzTemp ℓ M) * qbtzEps a ℓ M ^ 2) := by
  let c := tempCoeff ℓ M
  let d := fun a => 1 + a * c a
  have dc : DifferentiableAt ℝ c 0 := tempCoeff_diff hl hm
  have dd : DifferentiableAt ℝ d 0 := (differentiableAt_id'.mul dc).const_add 1
  have hd : d 0 = 1 := by simp [d]
  have hn : d 0 ≠ 0 := by rw [hd]; norm_num
  have ho := (quadratic_error (dc.div dd hn)).trans (eps_scale hl hm)
  apply ((isBigO_refl (fun _ : ℝ => ω / btzTemp ℓ M) (𝓝 0)).mul ho).congr'
    _ (EventuallyEq.refl _ _)
  filter_upwards [branch_temp hl hm, dd.continuousAt.eventually_ne hn] with a ha hne
  change (ω / btzTemp ℓ M) * (a * (c a / d a - c 0 / d 0)) = _
  rw [hd, div_one, mul_sub a, mul_div_assoc', ha, emission_ratio ω _ hl hm hne,
    ← tempCoeff_base hl hm]
  unfold d c
  ring

/-- A common perturbation at both endpoints gives the quadratic remainder in (6.7). -/
theorem frozen_entropy_error (hl : 0 < ℓ) (hi : 0 < M0)
    (hf : 0 < M0 - κ * E / π) :
    (fun a => 4 * π^2 / κ * (r_h ℓ (M0 - κ * E / π) a - r_h ℓ M0 a) -
      4 * π^2 / κ * (r_h_lin ℓ (M0 - κ * E / π) a - r_h_lin ℓ M0 a)) =O[𝓝 0]
      (fun a => qbtzEps a ℓ M0 ^ 2) := by
  have err {m : ℝ} (hm : 0 < m) :
      (fun a => r_h ℓ m a - r_h_lin ℓ m a) =O[𝓝 0] (fun a => a^2) := by
    apply ((horizon_ratio_error hl hm).const_mul_left (btzRadius ℓ m)).congr_left
    intro a
    rw [mul_sub, mul_div_cancel₀ _ (btzRadius_pos hl hm).ne', r_h_lin]
  apply ((((err hf).sub (err hi)).const_mul_left (4 * π^2 / κ)).trans
    (eps_scale hl hi)).congr_left
  intro a
  ring

end
end HorizonKinematics.QuantumBTZ
