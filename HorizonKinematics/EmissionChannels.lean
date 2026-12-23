import HorizonKinematics.Basic

/-!
# Charged BTZ emission and the two-horizon expansion

Sections 4.2–4.3 and Appendix E. Upper-case charge is physical charge.
The mass argument of `metric` is the integration constant, whereas `massFn`
and the signed gaps use physical mass.
-/

noncomputable section
namespace HorizonKinematics.EmissionChannels
open Real Filter Set Topology NLEDBTZParams

variable (p : NLEDBTZParams) {M q R E Q η Mi Me : ℝ}

private def L (q r : ℝ) := log (p.β * p.γ * r / (√2 * q))
private def C (q : ℝ) := 2 * √2 * p.κ * q / p.γ

private theorem log_path {u r : ℝ → ℝ} {v w : ℝ}
    (hu : HasDerivAt u v E) (hr : HasDerivAt r w E)
    (hq : u E ≠ 0) (hR : r E ≠ 0) :
    HasDerivAt (fun t => L p (u t) (r t)) (w / r E - v / u E) E := by
  have hb := p.hβ
  have hg := p.hγ
  have hs : √2 ≠ 0 := by positivity
  convert ((hr.const_mul (p.β * p.γ)).div (hu.const_mul (√2))
    (mul_ne_zero hs hq)).log (div_ne_zero (mul_ne_zero (mul_ne_zero hb hg) hR) (mul_ne_zero hs hq)) using 1
  dsimp
  field_simp
  ring

private theorem log_radial (q : ℝ) (hq : q ≠ 0) (hR : 0 < R) :
    HasDerivAt (L p q) (1 / R) R := by
  simpa using log_path p (hasDerivAt_const R q) (hasDerivAt_id' R) hq hR.ne'

private theorem metric_slope (M q : ℝ) (hq : q ≠ 0) (hR : 0 < R) :
    HasDerivAt (p.metric M q)
      (2 * R / p.ℓ^2 - C p q * (L p q R + 1)) R := by
  have d := hasDerivAt_id' R
  have h := (((d.pow 2).div_const (p.ℓ^2)).sub_const M).sub
    (((d.const_mul (2 * √2 * p.κ * q)).div_const p.γ).mul (log_radial p q hq hR))
  convert h using 1
  unfold C
  dsimp
  field_simp [hR.ne', p.hγ, p.hℓ.ne']
  ring

theorem metric_temp (M q : ℝ) (hq : q ≠ 0) (hR : 0 < R) :
    deriv (p.metric M q) R = 4 * π * p.temp q R := by
  rw [(metric_slope p M q hq hR).deriv]
  unfold C L temp
  field_simp [pi_ne_zero, p.hγ, p.hℓ.ne']
  ring


/-- Eq. 4.27. The horizon identity need only hold locally along the branch. -/
theorem neutral_velocity {r : ℝ → ℝ} (hr : DifferentiableAt ℝ r E)
    (hR : 0 < r E) (hq : q ≠ 0)
    (hz : ∀ᶠ t in 𝓝 E, p.metric (M - p.κ / π * t) q (r t) = 0)
    (hs : deriv (p.metric (M - p.κ / π * E) q) (r E) ≠ 0) :
    deriv r E = -p.κ / (π * deriv (p.metric (M - p.κ / π * E) q) (r E)) := by
  let m := M - p.κ / π * E
  have d := (metric_slope p m q hq hR).differentiableAt.hasDerivAt
  have h := (d.comp E hr.hasDerivAt).add
    (((hasDerivAt_id' E).sub_const E).const_mul (p.κ / π))
  have z : HasDerivAt (fun _ : ℝ => (0 : ℝ)) _ E := h.congr_of_eventuallyEq (by
    filter_upwards [hz] with t ht
    simp only [Function.comp_apply, m, metric] at ht ⊢
    linarith)
  have a := z.unique (hasDerivAt_const E (0 : ℝ))
  change deriv (p.metric m q) (r E) ≠ 0 at hs
  apply (eq_div_iff (mul_ne_zero pi_ne_zero hs)).2
  field_simp [pi_ne_zero] at a
  linarith

private theorem mass_path {u r : ℝ → ℝ} {v w : ℝ}
    (hu : HasDerivAt u v E) (hr : HasDerivAt r w E)
    (hq : u E ≠ 0) (hR : 0 < r E) :
    HasDerivAt (fun t => p.massFn (u t) (r t))
      (4 * π^2 / p.κ * p.temp (u E) (r E) * w +
        2 * π * p.potential (u E) (r E) * v) E := by
  have d := (((hr.pow 2).div_const (p.ℓ^2)).sub
    ((((hu.const_mul (2 * √2 * p.κ)).mul hr).div_const p.γ).mul
      (log_path p hu hr hq hR.ne'))).const_mul (π / p.κ)
  convert d using 1
  rw [potential_eq]
  unfold L temp
  norm_num
  generalize log _ = l
  field_simp (config := {maxDischargeDepth := 30}) [pi_ne_zero, p.hκ.ne', p.hγ, p.hℓ.ne', hR.ne', hq]
  ring

theorem mass_slope (hq : q ≠ 0) (hR : 0 < R) :
    HasDerivAt (p.massFn q) (4 * π^2 / p.κ * p.temp q R) R := by
  simpa using mass_path p (hasDerivAt_const R q) (hasDerivAt_id' R) hq hR

/-- Eq. 4.37, in physical emission variables. -/
theorem charged_velocity {r F : ℝ → ℝ} {v : ℝ} (hr : DifferentiableAt ℝ r E)
    (hF : HasDerivAt F v E) (hR : 0 < r E) (hq : q - F E / (2 * π) ≠ 0)
    (hz : ∀ᶠ t in 𝓝 E, p.massFn (q - F t / (2 * π)) (r t) = M - t)
    (hs : deriv (p.massFn (q - F E / (2 * π))) (r E) ≠ 0) :
    deriv r E = -(1 - p.potential (q - F E / (2 * π)) (r E) * v) /
      deriv (p.massFn (q - F E / (2 * π))) (r E) := by
  have h := mass_path p ((hF.div_const (2 * π)).const_sub q) hr.hasDerivAt hq hR
  have a := h.unique (((hasDerivAt_id' E).const_sub M).congr_of_eventuallyEq hz)
  apply (eq_div_iff hs).2
  rw [(mass_slope p hq hR).deriv]
  rw [show 2 * π * p.potential (q - F E / (2 * π)) (r E) * -(v / (2 * π)) =
    -p.potential (q - F E / (2 * π)) (r E) * v by field_simp [pi_ne_zero]; ring] at a
  linarith

/-- Eq. 4.36, with the initial values of the two critical masses as arguments. -/
def gap (Ml Mi Q F E : ℝ) := Ml * (1 - F / Q)^2 - Mi + E

theorem critical_gap (w₀ wl : ℝ) (F : ℝ → ℝ) (E : ℝ) (hQ : Q ≠ 0) :
    criticalMassDiff (fun x => p.critMassQ x wl) (p.critMassQ Q w₀) Q (F E) E =
      gap (p.critMassQ Q wl) (p.critMassQ Q w₀) Q (F E) E := by
  unfold criticalMassDiff gap critMassQ
  field_simp [p.hγ, pi_ne_zero]
  ring


/-! ### Linear extraction -/

theorem linear_gap (Mi Q η E : ℝ) :
    gap Mi Mi Q (η * E) E =
      (1 - 2 * η * Mi / Q) * E + η^2 * Mi / Q^2 * E^2 := by
  unfold gap
  simp only [div_eq_mul_inv, inv_pow]
  ring

theorem immediate (hm : 0 < Mi) (h : η * Mi / Q < 1/2) (he : 0 < E) :
    0 < gap Mi Mi Q (η * E) E := by
  rw [linear_gap]
  apply add_pos_of_pos_of_nonneg _ (by positivity)
  apply mul_pos _ he
  rw [mul_assoc 2, mul_div_assoc]
  linarith

theorem tangent (hm : 0 < Mi) (hQ : Q ≠ 0) (he : 0 < E) :
    gap Mi Mi Q (Q / (2 * Mi) * E) E = E^2 / (4 * Mi) ∧
    0 < gap Mi Mi Q (Q / (2 * Mi) * E) E := by
  have h : gap Mi Mi Q (Q / (2 * Mi) * E) E = E^2 / (4 * Mi) := by
    rw [linear_gap]
    field_simp
    ring
  exact ⟨h, h.symm ▸ (show 0 < E^2 / (4 * Mi) by positivity)⟩

theorem tangent_sqrt (hm : 0 < Mi) (hQ : Q ≠ 0) (he : 0 < E) :
    √(gap Mi Mi Q (Q / (2 * Mi) * E) E) = E / (2 * √Mi) := by
  rw [(tangent hm hQ he).1, sqrt_div (by positivity), sqrt_sq he.le,
    sqrt_mul (by norm_num), show √4 = 2 by rw [show (4:ℝ) = 2^2 by norm_num, sqrt_sq (by norm_num)]]

def splitEnergy (Mi Q η : ℝ) := Q^2 / (η^2 * Mi) * (2 * η * Mi / Q - 1)

/-- The second zero leaves strictly positive mass and charge. -/
theorem delayed (hm : 0 < Mi) (hQ : 0 < Q)
    (lo : 1/2 < η * Mi / Q) (hi : η * Mi / Q < 1) :
    let s := splitEnergy Mi Q η
    0 < s ∧ 0 < Q - η * s ∧ 0 < Mi - s ∧ gap Mi Mi Q (η * s) s = 0 ∧
    (∀ E ∈ Ioo 0 s, gap Mi Mi Q (η * E) E < 0) ∧
    (∀ E > s, 0 < gap Mi Mi Q (η * E) E) := by
  have ha : 0 < η := pos_of_mul_pos_left
    ((div_pos_iff_of_pos_right hQ).mp (by linarith : 0 < η * Mi / Q)) hm.le
  let s := splitEnergy Mi Q η
  have hs : 0 < s := by
    apply mul_pos (by positivity : 0 < Q^2 / (η^2 * Mi))
    rw [mul_assoc 2, mul_div_assoc]
    linarith
  have hq : 0 < Q - η * s := by
    have a := (div_lt_iff₀ hQ).mp hi
    rw [show Q - η * s = Q * (Q - η * Mi) / (η * Mi) by
      unfold s splitEnergy; field_simp; ring]
    exact div_pos (mul_pos hQ (by linarith)) (by positivity)
  have fac (t : ℝ) : gap Mi Mi Q (η * t) t = η^2 * Mi / Q^2 * t * (t - s) := by
    rw [linear_gap]
    unfold s splitEnergy
    field_simp
    ring
  have hz : gap Mi Mi Q (η * s) s = 0 := by rw [fac, sub_self, mul_zero]
  refine ⟨hs, hq, ?_, hz, ?_, ?_⟩
  · have a : 0 < 1 - η * s / Q := sub_pos.mpr ((div_lt_iff₀ hQ).mpr (by linarith))
    unfold gap at hz
    change 0 < Mi - s
    linarith [mul_pos hm (sq_pos_of_pos a)]
  · intro t ht
    rw [fac]
    exact mul_neg_of_pos_of_neg (mul_pos (by positivity) ht.1) (sub_neg.mpr ht.2)
  · intro t ht
    rw [fac]
    exact mul_pos (mul_pos (by positivity) (hs.trans ht)) (sub_pos.mpr ht)

/-- The product of two distinct roots would have to be negative. -/
theorem coalescence_unique (hQ : 0 < Q) (hm : 0 < Me) (hi : Me < Mi)
    (lo : 0 < η * Mi / Q) (hu : η * Mi / Q < 1) :
    ∃! t : ℝ, t ∈ Ioo 0 Mi ∧ gap Me Mi Q (η * t) t = 0 ∧ 0 < Q - η * t := by
  let f := fun t => gap Me Mi Q (η * t) t
  have hM := hm.trans hi
  have ha : 0 < η := pos_of_mul_pos_left ((div_pos_iff_of_pos_right hQ).mp lo) hM.le
  have hc : Continuous f := by unfold f gap; fun_prop
  have h0 : f 0 < 0 := by simpa [f, gap] using sub_neg.mpr hi
  have h1 : 0 < f Mi := by
    unfold f gap
    rw [sub_add_cancel]
    exact mul_pos hm (sq_pos_of_pos (sub_pos.mpr hu))
  obtain ⟨x, hx, hz⟩ := intermediate_value_Ioo hM.le hc.continuousOn
    (show (0 : ℝ) ∈ Ioo (f 0) (f Mi) from ⟨h0,h1⟩)
  refine ⟨x, ⟨hx, hz, sub_pos.mpr ((mul_lt_mul_of_pos_left hx.2 ha).trans
    (by simpa using (div_lt_iff₀ hQ).mp hu))⟩, ?_⟩
  rintro y ⟨hy, hyz, _⟩
  have h : (y - x) * (Mi - Me + Me * (η / Q)^2 * x * y) = 0 := by
    unfold f gap at hz
    unfold gap at hyz
    linear_combination x * hyz - y * hz
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right
    (add_pos_of_pos_of_nonneg (sub_pos.mpr hi)
      (mul_nonneg (mul_nonneg (by positivity) hx.1.le) hy.1.le)).ne')


/-- Euler identity for the two extensive variables. -/
theorem smarr (q R : ℝ) :
    R * (4 * π^2 / p.κ * p.temp q R) + physCharge q * p.potential q R =
      2 * p.massFn q R := by
  rw [potential_eq]
  unfold physCharge temp massFn
  generalize log _ = l
  field_simp (config := {maxDischargeDepth := 30}) [pi_ne_zero, p.hκ.ne', p.hγ, p.hℓ.ne']
  ring

theorem tangent_factor (hm : 0 < Mi) (hR : 0 < R) (hz : p.massFn q R = Mi)
    (ht : 0 < p.temp q R) :
    1 - physCharge q / (2 * Mi) * p.potential q R =
      R * (4 * π^2 / p.κ * p.temp q R) / (2 * Mi) ∧
    0 < 1 - physCharge q / (2 * Mi) * p.potential q R := by
  have h := smarr p q R
  rw [hz] at h
  have hk := p.hκ
  have a : 1 - physCharge q / (2 * Mi) * p.potential q R =
      R * (4 * π^2 / p.κ * p.temp q R) / (2 * Mi) := by
    rw [div_mul_eq_mul_div, sub_div' _ _ _ (by positivity : 2 * Mi ≠ 0)]
    congr 1
    linarith
  rw [a]
  exact ⟨rfl, by positivity⟩

private theorem potential_stationary {u r : ℝ → ℝ} {v : ℝ}
    (hu : HasDerivAt u v E) (hr : HasDerivAt r 0 E) (hq : u E ≠ 0) (hR : 0 < r E) :
    HasDerivAt (fun t => p.potential (u t) (r t)) (√2 * r E / (p.γ * u E) * v) E := by
  have d := (((hr.const_mul (√2)).div_const p.γ).mul
    ((log_path p hu hr hq hR.ne').sub_const 1)).neg
  convert d using 1
  simp only [mul_zero, zero_div, zero_mul, zero_add]
  ring

theorem potential_charge (hq : q ≠ 0) (hR : 0 < R) :
    HasDerivAt (fun t => p.potential t R) (√2 * R / (p.γ * q)) q := by
  simpa using potential_stationary p (hasDerivAt_id' q) (hasDerivAt_const q R) hq hR

def remainingQ (q η t : ℝ) := q - η * t / (2 * π)

def outerFactor (q η : ℝ) (r : ℝ → ℝ) (t : ℝ) :=
  1 - η * p.potential (remainingQ q η t) (r t)

private theorem remaining_deriv (q η t : ℝ) :
    HasDerivAt (remainingQ q η) (-(η / (2 * π))) t := by
  simpa [remainingQ] using
    ((((hasDerivAt_id' t).const_mul η).div_const (2 * π)).const_sub q)

/-- Footnote 1. At a zero of the factor the outer horizon is stationary. -/
theorem factor_at_zero {r : ℝ → ℝ} (hr : DifferentiableAt ℝ r E)
    (hR : 0 < r E) (hq : 0 < remainingQ q η E / p.γ)
    (hz : ∀ᶠ t in 𝓝 E, p.massFn (remainingQ q η t) (r t) = M - t)
    (hs : deriv (p.massFn (remainingQ q η E)) (r E) ≠ 0)
    (h : outerFactor p q η r E = 0) :
    deriv r E = 0 ∧
    HasDerivAt (outerFactor p q η r)
      (η^2 * r E / (√2 * π * p.γ * remainingQ q η E)) E ∧
    0 < η^2 * r E / (√2 * π * p.γ * remainingQ q η E) := by
  have hn := left_ne_zero_of_mul (show remainingQ q η E * p.γ⁻¹ ≠ 0 by
    rw [← div_eq_mul_inv]; exact hq.ne')
  have he : η ≠ 0 := by intro he; simp [outerFactor, he] at h
  have d : HasDerivAt (fun t : ℝ => η * t) η E := by
    simpa using (hasDerivAt_id' E).const_mul η
  have hv : deriv r E = 0 := by
    rw [charged_velocity p (q := q) hr d hR hn hz hs, mul_comm _ η]
    change -(outerFactor p q η r E) / _ = _
    rw [h, neg_zero, zero_div]
  refine ⟨hv, ?_, ?_⟩
  · have a := potential_stationary p (remaining_deriv q η E)
      (show HasDerivAt r 0 E by rw [← hv]; exact hr.hasDerivAt) hn hR
    convert (a.const_mul η).const_sub 1 using 1
    field_simp [pi_ne_zero, p.hγ, hn]
    ring_nf
    norm_num
  · have hp : 0 < p.γ * remainingQ q η E := by
      rw [mul_comm, ← div_mul_cancel₀ (remainingQ q η E) p.hγ, mul_assoc, ← sq]
      exact mul_pos hq (sq_pos_of_ne_zero p.hγ)
    rw [mul_assoc (√2 * π)]
    exact div_pos (mul_pos (sq_pos_of_ne_zero he) hR) (mul_pos (by positivity) hp)


/-- A first zero on a compact interval would have a nonpositive left derivative. -/
theorem positive_persists {a b : ℝ} {f : ℝ → ℝ} (hab : a ≤ b)
    (hc : ContinuousOn f (Icc a b)) (ha : 0 < f a)
    (hd : ∀ x ∈ Icc a b, f x = 0 → ∃ v > 0, HasDerivAt f v x) : 0 < f b := by
  by_contra! hb
  let Z := Icc a b ∩ f ⁻¹' {0}
  have hcZ : IsCompact Z := IsCompact.of_isClosed_subset isCompact_Icc
    (hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  obtain ⟨c, hc', hz⟩ := intermediate_value_Icc' hab hc (show (0:ℝ) ∈ Icc (f b) (f a)
    from ⟨hb, ha.le⟩)
  obtain ⟨x, ⟨hx, hxz⟩, hmin⟩ := hcZ.exists_isLeast ⟨c, hc', hz⟩
  change f x = 0 at hxz
  have hax : a < x := lt_of_le_of_ne hx.1 (by intro he; rw [he, hxz] at ha; simp at ha)
  obtain ⟨v, hv, d⟩ := hd x hx hxz
  have hpos := ((hasDerivAt_iff_tendsto_slope.mp d).mono_left
    (nhdsLT_le_nhdsNE x)).eventually (lt_mem_nhds hv)
  obtain ⟨y, hxy, hay, hyx⟩ := (hpos.and
    ((eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds hax)).and
      (self_mem_nhdsWithin : Iio x ∈ 𝓝[<] x))).exists
  change y < x at hyx
  change a < y at hay
  change 0 < slope f x y at hxy
  rw [slope_def_field, hxz, sub_zero] at hxy
  have hy := (lt_div_iff_of_neg (sub_neg.mpr hyx)).mp hxy
  rw [zero_mul] at hy
  obtain ⟨z, hz', hf⟩ := intermediate_value_Icc' hay.le
    (hc.mono (Icc_subset_Icc_right (hyx.le.trans hx.2)))
    (show (0:ℝ) ∈ Icc (f y) (f a) from ⟨hy.le, ha.le⟩)
  exact (not_le.mpr (hz'.2.trans_lt hyx)) (hmin
    (show z ∈ Z from ⟨⟨hz'.1, hz'.2.trans (hyx.le.trans hx.2)⟩, hf⟩))

theorem outer_factor_persists {a b : ℝ} {r : ℝ → ℝ} (hab : a ≤ b)
    (hr : ∀ t ∈ Icc a b, DifferentiableAt ℝ r t)
    (hR : ∀ t ∈ Icc a b, 0 < r t) (hq : ∀ t ∈ Icc a b, 0 < remainingQ q η t / p.γ)
    (hz : ∀ t ∈ Icc a b, ∀ᶠ x in 𝓝 t, p.massFn (remainingQ q η x) (r x) = M - x)
    (hs : ∀ t ∈ Icc a b, deriv (p.massFn (remainingQ q η t)) (r t) ≠ 0)
    (ha : 0 < outerFactor p q η r a) : 0 < outerFactor p q η r b := by
  apply positive_persists hab _ ha
  · intro t ht h
    obtain ⟨_, d, hv⟩ := factor_at_zero p (hr t ht) (hR t ht) (hq t ht) (hz t ht) (hs t ht) h
    exact ⟨_, hv, d⟩
  · intro t ht
    have hn : remainingQ q η t ≠ 0 := by
      intro h
      have a' := hq t ht
      simp [h] at a'
    have d := log_path p (remaining_deriv q η t) (hr t ht).hasDerivAt hn (hR t ht).ne'
    exact (((((((hr t ht).hasDerivAt.const_mul (√2)).div_const p.γ).mul
      (d.sub_const 1)).neg.const_mul η).const_sub 1).continuousAt.continuousWithinAt)


/-! ### Nonlinear emission profiles -/

variable {a Ec s b Er : ℝ}

def exponential (Q Qres a Ec t : ℝ) := (Q - Qres) * (1 - exp (-a * t / Ec))

theorem exponential_ode (Q Qres a Ec E : ℝ) :
    HasDerivAt (fun t => Q - exponential Q Qres a Ec t)
      (-(a / Ec) * (Q - exponential Q Qres a Ec E - Qres)) E := by
  convert ((((((hasDerivAt_id' E).const_mul (-a)).div_const Ec).exp.const_sub 1).const_mul
    (Q - Qres)).const_sub Q) using 1
  unfold exponential
  ring

theorem exponential_initial (Q Qres a Ec : ℝ) :
    Q - exponential Q Qres a Ec 0 = Q ∧
    HasDerivAt (exponential Q Qres a Ec) (a * (Q - Qres) / Ec) 0 := by
  constructor
  · simp [exponential]
  · convert (((((hasDerivAt_id' (0:ℝ)).const_mul (-a)).div_const Ec).exp.const_sub 1).const_mul
      (Q - Qres)) using 1
    simp
    ring

theorem exponential_endpoint (Qres : ℝ) (hQ : 0 < Q) (ha : 0 < a) (hc : Ec ≠ 0) :
    Q - exponential Q Qres a Ec Ec = s * Q ↔
      Qres / Q = (s - exp (-a)) / (1 - exp (-a)) := by
  have h : 0 < 1 - exp (-a) := sub_pos.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos ha))
  unfold exponential
  rw [mul_div_cancel_right₀ _ hc, div_eq_div_iff hQ.ne' h.ne']
  constructor <;> intro e <;> linarith

theorem residual_nonneg {Qres : ℝ} (hQ : 0 < Q) (ha : 0 < a) (hc : Ec ≠ 0)
    (hf : Q - exponential Q Qres a Ec Ec = s * Q) :
    0 ≤ Qres ↔ exp (-a) ≤ s := by
  have h : 0 < 1 - exp (-a) := sub_pos.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos ha))
  have e : 0 ≤ Qres / Q ↔ 0 ≤ Qres := by rw [le_div_iff₀ hQ, zero_mul]
  rw [← e, (exponential_endpoint Qres hQ ha hc).mp hf, le_div_iff₀ h, zero_mul, sub_nonneg]

def fractional (Q Mi b t : ℝ) := Q * (1 - (1 - t / Mi) ^ b)

private theorem frac_base (hm : 0 < Mi) (he : E < Mi) : 0 < 1 - E / Mi :=
  sub_pos.mpr ((div_lt_iff₀ hm).mpr (by simpa using he))

theorem fractional_ode (b : ℝ) (hQ : Q ≠ 0) (hm : 0 < Mi) (he : E < Mi) :
    deriv (fun t => Q - fractional Q Mi b t) E / (Q - fractional Q Mi b E) =
      b * deriv (fun t => Mi - t) E / (Mi - E) := by
  have hx := frac_base hm he
  have d := (((hasDerivAt_id' E).div_const Mi).const_sub 1).rpow_const
    (p := b) (Or.inl hx.ne')
  rw [show (fun t => Q - fractional Q Mi b t) = (fun t => Q * (1 - t / Mi)^b) by
    funext t; unfold fractional; ring, (d.const_mul Q).deriv,
    ((hasDerivAt_id' E).const_sub Mi).deriv]
  rw [show Q - fractional Q Mi b E = Q * (1 - E / Mi)^b by unfold fractional; ring]
  rw [Real.rpow_sub_one hx.ne']
  have hp := (Real.rpow_pos_of_pos hx b).ne'
  have hn := (sub_pos.mpr he).ne'
  generalize (1 - E / Mi)^b = y at hp ⊢
  rw [div_eq_div_iff (mul_ne_zero hQ hp) hn]
  field_simp [hx.ne']
  ring

private theorem gap_scale (Ml Mi t z : ℝ) (hQ : Q ≠ 0) :
    gap Ml Mi Q (Q * (1 - z)) t = Ml * z^2 - Mi + t := by
  unfold gap
  rw [mul_div_cancel_left₀ _ hQ, sub_sub_cancel]

theorem fractional_gap (hQ : Q ≠ 0) (hm : 0 < Mi) (he : E ∈ Ioo 0 Mi)
    (hb : b ∈ Ioo 0 (1/2)) :
    gap Mi Mi Q (fractional Q Mi b E) E =
      Mi * ((1 - E / Mi)^(2 * b) - (1 - E / Mi)) ∧
    0 < gap Mi Mi Q (fractional Q Mi b E) E := by
  have hx := frac_base hm he.2
  have h : (1 - E / Mi : ℝ)^(2 * b) = ((1 - E / Mi)^b)^2 := by
    simpa [mul_comm] using Real.rpow_mul_natCast hx.le b 2
  have e : gap Mi Mi Q (fractional Q Mi b E) E =
      Mi * ((1 - E / Mi)^(2 * b) - (1 - E / Mi)) := by
    unfold fractional
    rw [gap_scale _ _ _ _ hQ, h]
    field_simp
    ring
  refine ⟨e, e.symm ▸ mul_pos hm (sub_pos.mpr ?_)⟩
  simpa using Real.rpow_lt_rpow_of_exponent_gt hx
    (sub_lt_self 1 (div_pos he.1 hm)) (by linarith [hb.2] : 2 * b < 1)

def endpointEnergy (Mi Me s : ℝ) := Mi - Me * s^2
def endpointPower (Mi Me s : ℝ) := log s / log (Me / Mi * s^2)

theorem endpoint_iff {F : ℝ} (hQ : Q ≠ 0) (hf : Q - F = s * Q) :
    gap Me Mi Q F Ec = 0 ↔ Ec = endpointEnergy Mi Me s := by
  rw [show F = Q * (1 - s) by linarith, gap_scale _ _ _ _ hQ]
  unfold endpointEnergy
  constructor <;> intro h <;> linarith

theorem fractional_endpoint (Q : ℝ) (hm : 0 < Me) (hi : Me < Mi)
    (hs : 0 < s) (hs' : s < 1) :
    let t := endpointEnergy Mi Me s
    let b := endpointPower Mi Me s
    t ∈ Ioo 0 Mi ∧ b ∈ Ioo 0 (1/2) ∧ Q - fractional Q Mi b t = s * Q := by
  have hM := hm.trans hi
  have hr := div_pos hm hM
  have hl : Me / Mi < 1 := (div_lt_iff₀ hM).mpr (by simpa)
  have h1 := log_neg hs hs'
  have h2 := log_neg hr hl
  have h3 : log (Me / Mi * s^2) = log (Me / Mi) + 2 * log s := by
    rw [log_mul hr.ne' (by positivity), log_pow]; norm_num
  have hn : log (Me / Mi * s^2) < 0 := by linarith
  dsimp only [endpointEnergy, endpointPower]
  refine ⟨⟨sub_pos.mpr (lt_trans (mul_lt_of_lt_one_right hm (by nlinarith)) hi),
    sub_lt_self _ (by positivity)⟩, ⟨div_pos_of_neg_of_neg h1 hn,
      (div_lt_iff_of_neg hn).mpr (by linarith)⟩, ?_⟩
  unfold fractional
  rw [show 1 - (Mi - Me * s^2) / Mi = Me / Mi * s^2 by field_simp,
    rpow_def_of_pos (by positivity), mul_div_cancel₀ _ hn.ne, exp_log hs]
  ring


/-! ### Degeneracy-preserving and returning channels -/

def scale (Mi t : ℝ) := √(1 - t / Mi)
def preserving (Q Mi t : ℝ) := Q * (1 - scale Mi t)
def returning (Q Mi Er t : ℝ) := Q * (1 - √(1 - t^2 / (Mi * Er)))

theorem preserving_half (Q Mi : ℝ) : preserving Q Mi = fractional Q Mi (1/2) := by
  funext t
  simp [preserving, scale, fractional, sqrt_eq_rpow]

theorem preserving_gap (hm : 0 < Mi) (hQ : Q ≠ 0) (he : E < Mi) :
    gap Mi Mi Q (preserving Q Mi E) E = 0 := by
  unfold preserving scale
  rw [gap_scale _ _ _ _ hQ, sq_sqrt (frac_base hm he).le]
  field_simp

private theorem scale_sq (hm : 0 < Mi) (he : E < Mi) :
    (scale Mi E)^2 * Mi = Mi - E := by
  unfold scale
  rw [sq_sqrt (frac_base hm he).le, sub_mul, div_mul_cancel₀ _ hm.ne', one_mul]

theorem homogeneous {z : ℝ} (hz : 0 < z) (q R : ℝ) :
    p.massFn (z * q) (z * R) = z^2 * p.massFn q R ∧
    p.potential (z * q) (z * R) = z * p.potential q R := by
  have h : p.β * p.γ * (z * R) / (√2 * (z * q)) = p.β * p.γ * R / (√2 * q) := by
    rw [← mul_assoc, mul_comm _ z, show √2 * (z * q) = z * (√2 * q) by ring,
      mul_assoc, mul_div_mul_left _ _ hz.ne']
  unfold massFn potential gaugeAt
  rw [h]
  constructor <;> ring

theorem preserving_charge (q Mi E : ℝ) :
    q - preserving (physCharge q) Mi E / (2 * π) = scale Mi E * q := by
  unfold preserving physCharge
  field_simp [pi_ne_zero]
  ring

/-- A bijection on positive roots, including every inner root. -/
theorem scaled_horizon_iff (hm : 0 < Mi) (he : E < Mi) (q R : ℝ) :
    p.massFn (scale Mi E * q) (scale Mi E * R) = Mi - E ↔ p.massFn q R = Mi := by
  have hz : 0 < scale Mi E := sqrt_pos.2 (frac_base hm he)
  rw [(homogeneous p hz q R).1, ← scale_sq hm he, mul_right_inj' (by positivity)]

def IsOuter (M q R : ℝ) : Prop := IsGreatest {r | 0 < r ∧ p.massFn q r = M} R

theorem scaled_outer (hm : 0 < Mi) (he : E < Mi) (hr : IsOuter p Mi q R) :
    IsOuter p (Mi - E) (scale Mi E * q) (scale Mi E * R) := by
  have hz : 0 < scale Mi E := sqrt_pos.2 (frac_base hm he)
  refine ⟨⟨mul_pos hz hr.1.1, (scaled_horizon_iff p hm he q R).2 hr.1.2⟩, ?_⟩
  rintro y ⟨hy, hy'⟩
  rw [mul_comm, ← div_le_iff₀ hz]
  apply hr.2
  refine ⟨div_pos hy hz, (scaled_horizon_iff p hm he q _).1 ?_⟩
  rwa [mul_div_cancel₀ _ hz.ne']

theorem preserving_deriv (Q : ℝ) (hm : 0 < Mi) (he : E < Mi) :
    HasDerivAt (preserving Q Mi) (Q / (2 * Mi * scale Mi E)) E := by
  convert (((((hasDerivAt_id' E).div_const Mi).const_sub 1).sqrt
    (frac_base hm he).ne').const_sub 1).const_mul Q using 1
  unfold scale
  ring

theorem preserving_factor (hm : 0 < Mi) (he : E < Mi) (hq : q ≠ 0) (hR : 0 < R)
    (hr : p.massFn q R = Mi) (ht : 0 < p.temp q R) :
    let H := 1 - p.potential (scale Mi E * q) (scale Mi E * R) *
      deriv (preserving (physCharge q) Mi) E
    H = R * deriv (p.massFn q) R / (2 * Mi) ∧ 0 < H := by
  have hz : 0 < scale Mi E := sqrt_pos.2 (frac_base hm he)
  dsimp only
  rw [(preserving_deriv _ hm he).deriv, (homogeneous p hz q R).2,
    (mass_slope p hq hR).deriv,
    show scale Mi E * p.potential q R * (physCharge q / (2 * Mi * scale Mi E)) =
      physCharge q / (2 * Mi) * p.potential q R by field_simp; ring]
  exact tangent_factor p hm hR hr ht

theorem returning_initial (Q Mi Er : ℝ) :
    returning Q Mi Er 0 = 0 ∧ HasDerivAt (returning Q Mi Er) 0 0 := by
  refine ⟨by simp [returning], ?_⟩
  convert ((((((hasDerivAt_id' (0:ℝ)).pow 2).div_const (Mi * Er)).const_sub 1).sqrt
    (by simp)).const_sub 1).const_mul Q using 1
  norm_num

private theorem return_base (hr : 0 < Er) (hm : Er < Mi) (he : E ∈ Icc 0 Er) :
    0 < 1 - E^2 / (Mi * Er) := by
  have h := hr.trans hm
  apply sub_pos.mpr
  rw [div_lt_iff₀ (by positivity : 0 < Mi * Er), one_mul]
  nlinarith [he.1, he.2, mul_lt_mul_of_pos_right hm hr]

theorem returning_increasing (hQ : 0 < Q) (hr : 0 < Er) (hm : Er < Mi) :
    StrictMonoOn (returning Q Mi Er) (Icc 0 Er) := by
  intro x hx y hy hxy
  apply mul_lt_mul_of_pos_left _ hQ
  apply sub_lt_sub_left
  apply sqrt_lt_sqrt (return_base hr hm hy).le
  apply sub_lt_sub_left
  exact div_lt_div_of_pos_right (by nlinarith [hx.1]) (mul_pos (hr.trans hm) hr)

theorem returning_gap (hQ : Q ≠ 0) (hr : 0 < Er) (hm : Er < Mi) (he : E ∈ Icc 0 Er) :
    gap Mi Mi Q (returning Q Mi Er E) E = E * (1 - E / Er) := by
  have hM := hr.trans hm
  unfold returning
  rw [gap_scale _ _ _ _ hQ, sq_sqrt (return_base hr hm he).le]
  field_simp
  ring

theorem returning_signs (hQ : Q ≠ 0) (hr : 0 < Er) (hm : Er < Mi) :
    gap Mi Mi Q (returning Q Mi Er 0) 0 = 0 ∧
    gap Mi Mi Q (returning Q Mi Er Er) Er = 0 ∧
    ∀ t ∈ Ioo 0 Er, 0 < gap Mi Mi Q (returning Q Mi Er t) t := by
  rw [returning_gap hQ hr hm (left_mem_Icc.mpr hr.le),
    returning_gap hQ hr hm (right_mem_Icc.mpr hr.le), div_self hr.ne']
  refine ⟨zero_mul _, by ring, ?_⟩
  intro t ht
  rw [returning_gap hQ hr hm (Ioo_subset_Icc_self ht)]
  exact mul_pos ht.1 (frac_base hr ht.2)

def finalState (Mi Q : ℝ) (F : ℝ → ℝ) (t : ℝ) := (Mi - t, Q - F t)

theorem same_endpoint (Q : ℝ) (hr : 0 < Er) (hm : Er < Mi) :
    finalState Mi Q (preserving Q Mi) Er = (Mi - Er, Q * scale Mi Er) ∧
    finalState Mi Q (returning Q Mi Er) Er = (Mi - Er, Q * scale Mi Er) := by
  have hM := hr.trans hm
  unfold finalState preserving returning scale
  rw [show Er^2 / (Mi * Er) = Er / Mi by field_simp; ring]
  constructor <;> congr 1 <;> ring

/-- Eq. 4.47 holds for either profile and any choices of final outer roots. -/
theorem same_exponent {R₁ R₂ : ℝ} (hr : 0 < Er) (hm : Er < Mi)
    (h0 : IsOuter p Mi q R)
    (h1 : IsOuter p (Mi - Er) (q - preserving (physCharge q) Mi Er / (2 * π)) R₁)
    (h2 : IsOuter p (Mi - Er) (q - returning (physCharge q) Mi Er Er / (2 * π)) R₂) :
    p.entropy R₁ - p.entropy R = p.entropy R₂ - p.entropy R ∧
    p.entropy R₂ - p.entropy R = p.entropy R * (√(1 - Er / Mi) - 1) := by
  have h := same_endpoint (physCharge q) hr hm
  have e := congrArg Prod.snd (h.2.trans h.1.symm)
  simp only [finalState, sub_right_inj] at e
  rw [e, preserving_charge] at h2
  rw [preserving_charge] at h1
  have ho := scaled_outer p (hr.trans hm) hm h0
  rw [IsGreatest.unique h1 ho, IsGreatest.unique h2 ho]
  exact ⟨rfl, by unfold entropy scale; ring⟩


/-! ### Appendix E. Two-horizon parameters -/

variable {ρ r : ℝ}

def nuParam (ρ : ℝ) := (ρ - 1)^2 / (ρ * (1 - ρ + ρ * log ρ))
def sigmaParam (ρ : ℝ) :=
  (ρ - 1) * ((ρ + 1) * log ρ - 2 * (ρ - 1)) / (ρ * (1 - ρ + ρ * log ρ))

theorem log_gap_pos (h : 1 < ρ) : 0 < 1 - ρ + ρ * log ρ := by
  have hp := zero_lt_one.trans h
  have d := Real.log_lt_sub_one_of_pos (inv_pos.mpr hp) (inv_lt_one_of_one_lt₀ h).ne
  rw [log_inv] at d
  have a := mul_lt_mul_of_pos_left d hp
  rw [mul_sub, mul_inv_cancel₀ hp.ne'] at a
  linarith

theorem nu_pos (h : 1 < ρ) : 0 < nuParam ρ :=
  div_pos (sq_pos_of_pos (sub_pos.mpr h)) (mul_pos (zero_lt_one.trans h) (log_gap_pos h))

theorem sigma_pos (h : 1 < ρ) : 0 < sigmaParam ρ := by
  let g := fun x : ℝ => (x + 1) * log x - 2 * (x - 1)
  have mono : StrictMonoOn g (Ici 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _)
    · exact ((continuousOn_id.add continuousOn_const).mul
        (continuousOn_id.log (fun x hx => (zero_lt_one.trans_le hx).ne'))).sub
          (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))
    intro x hx
    rw [interior_Ici] at hx
    have hx' : 1 < x := hx
    have hp := zero_lt_one.trans hx'
    have d := hasDerivAt_id' x
    have a := ((d.add_const 1).mul (Real.hasDerivAt_log hp.ne')).sub
      ((d.sub_const 1).const_mul 2)
    unfold g
    rw [a.deriv]
    apply (mul_pos_iff_of_pos_left hp).mp
    rw [show x * (1 * log x + (x + 1) * x⁻¹ - 2 * 1) = 1 - x + x * log x by
      field_simp; ring]
    exact log_gap_pos hx'
  have d := mono (left_mem_Ici : (1:ℝ) ∈ Ici 1) h.le h
  simp [g] at d
  exact div_pos (mul_pos (sub_pos.mpr h) (sub_pos.mpr d))
    (mul_pos (zero_lt_one.trans h) (log_gap_pos h))

private theorem log_scale {z : ℝ} (hz : 0 < z) (hR : 0 < R) (hq : q ≠ 0) :
    L p q (z * R) = L p q R + log z := by
  unfold L
  rw [show p.β * p.γ * (z * R) / (√2 * q) = p.β * p.γ * R / (√2 * q) * z by ring,
    log_mul _ hz.ne']
  exact div_ne_zero (mul_ne_zero (mul_ne_zero p.hβ p.hγ) hR.ne') (by positivity)

private def V (q R : ℝ) := 2 * √2 * p.κ * q * p.ℓ^2 / (p.γ * R)

/-- Exact finite change about a positive reference radius. -/
private theorem rescale_metric (M : ℝ) {z : ℝ} (hz : 0 < z) (hR : 0 < R) (hq : q ≠ 0) :
    p.ℓ^2 / R^2 * (p.metric M q (z * R) - p.metric M q R) =
    p.ℓ^2 / R * deriv (p.metric M q) R * (z - 1) + (z - 1)^2 +
      V p q R * (z - 1 - z * log z) := by
  rw [(metric_slope p M q hq hR).deriv]
  have h := log_scale p hz hR hq
  unfold L at h ⊢
  unfold metric C V
  rw [h]
  field_simp (config := {maxDischargeDepth := 30}) [p.hℓ.ne', p.hγ, hR.ne']
  ring

/-- E.1 and E.2 from the two horizon equations and the inner double zero. -/
theorem two_horizon_params (hr : 0 < r) (hR : r < R) (hq : q ≠ 0)
    (h₁ : p.metric M q r = 0) (hd : deriv (p.metric M q) r = 0)
    (h₂ : p.metric M q R = 0) :
    2 * √2 * p.κ * q * p.ℓ^2 / (p.γ * R) = nuParam (R / r) ∧
    p.ℓ^2 / R * deriv (p.metric M q) R = sigmaParam (R / r) := by
  let z := R / r
  have hz : 1 < z := (one_lt_div hr).mpr hR
  have hp := zero_lt_one.trans hz
  have he : z * r = R := div_mul_cancel₀ _ hr.ne'
  have ht := rescale_metric p M hp hr hq
  rw [he, h₁, h₂, hd] at ht
  have hv : V p q r * (1 - z + z * log z) = (z - 1)^2 := by linarith
  have hv' : V p q R * z = V p q r := by
    unfold V z
    have h := hr.trans hR
    field_simp [p.hγ]
    ring
  have hn : V p q R = nuParam z := by
    unfold nuParam
    rw [eq_div_iff (mul_pos hp (log_gap_pos hz)).ne', ← mul_assoc, hv', hv]
  refine ⟨hn, ?_⟩
  have hl := log_scale p hp hr hq
  rw [he] at hl
  rw [(metric_slope p M q hq hr).deriv] at hd
  have slope : deriv (p.metric M q) R = 2 * (R - r) / p.ℓ^2 - C p q * log z := by
    rw [(metric_slope p M q hq (hr.trans hR)).deriv, hl]
    linear_combination hd
  have hS : p.ℓ^2 / R * deriv (p.metric M q) R =
      2 * (z - 1) / z - V p q R * log z := by
    rw [slope]
    have h := hr.trans hR
    unfold C V z
    field_simp (config := {maxDischargeDepth := 20}) [p.hℓ.ne', p.hγ]
    ring
  rw [hS, hn]
  change _ = sigmaParam z
  unfold nuParam sigmaParam
  have hg := log_gap_pos hz
  field_simp
  ring


/-! ### E.3. Successive radial derivatives -/

private theorem second (M q : ℝ) (hR : 0 < R) :
    iteratedDeriv 2 (p.metric M q) R = 2 / p.ℓ^2 - C p q / R := by
  rw [show 2 = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
  by_cases hq : q = 0
  · subst q
    have e : deriv (p.metric M 0) = fun y => 2*y / p.ℓ^2 := by
      funext y
      have a := (((hasDerivAt_id' y).pow 2).div_const (p.ℓ^2)).sub_const M
      unfold metric
      simpa using a.deriv
    rw [e, (((hasDerivAt_id' R).const_mul 2).div_const (p.ℓ^2)).deriv]
    simp [C]
  have d := (((hasDerivAt_id' R).const_mul 2).div_const (p.ℓ^2)).sub
    (((log_radial p q hq hR).add_const 1).const_mul (C p q))
  have h : HasDerivAt (deriv (p.metric M q)) _ R := d.congr_of_eventuallyEq (by
    filter_upwards [lt_mem_nhds hR] with y hy using (metric_slope p M q hq hy).deriv)
  rw [h.deriv]
  ring

theorem second_horizon {ν : ℝ} (M : ℝ) (hR : 0 < R)
    (hv : 2 * √2 * p.κ * q * p.ℓ^2 / (p.γ * R) = ν) :
    iteratedDeriv 2 (p.metric M q) R = (2 - ν) / p.ℓ^2 := by
  rw [second p M q hR, ← hv]
  unfold C
  field_simp [p.hγ, p.hℓ.ne']
  ring

private theorem inv_deriv (k : ℕ) (hR : 0 < R) :
    HasDerivAt (fun y : ℝ => (y^(k+1))⁻¹) (-((k+1:ℕ) : ℝ) * (R^(k+2))⁻¹) R := by
  convert ((hasDerivAt_id' R).pow (k+1)).inv (by dsimp; positivity) using 1
  simp only [Nat.add_sub_cancel, pow_succ, mul_one]
  have hn := (pow_pos hR k).ne'
  field_simp
  ring

private theorem tower (M q : ℝ) (k : ℕ) :
    ∀ y : ℝ, 0 < y → iteratedDeriv (k + 3) (p.metric M q) y =
      (-1:ℝ)^(k+4) * (Nat.factorial (k+1) : ℝ) * C p q * (y^(k+2))⁻¹ := by
  induction k with
  | zero =>
    intro y hy
    rw [show 0 + 3 = 2 + 1 from rfl, iteratedDeriv_succ]
    have d := ((inv_deriv 0 hy).const_mul (C p q)).const_sub (2 / p.ℓ^2)
    have h : HasDerivAt (iteratedDeriv 2 (p.metric M q)) _ y := d.congr_of_eventuallyEq (by
      filter_upwards [lt_mem_nhds hy] with t ht
      rw [second p M q ht]
      simp [div_eq_mul_inv])
    rw [h.deriv]
    norm_num
  | succ k ih =>
    intro y hy
    rw [show k.succ + 3 = (k + 3) + 1 from rfl, iteratedDeriv_succ]
    have d := (inv_deriv (k+1) hy).const_mul
      ((-1:ℝ)^(k+4) * (Nat.factorial (k+1) : ℝ) * C p q)
    have h : HasDerivAt (iteratedDeriv (k + 3) (p.metric M q)) _ y :=
      d.congr_of_eventuallyEq (by filter_upwards [lt_mem_nhds hy] with t ht using ih t ht)
    rw [h.deriv, Nat.factorial_succ (k+1), Nat.cast_mul,
      show k.succ + 4 = (k+4) + 1 from rfl, pow_succ (-1:ℝ) (k+4)]
    ring

theorem metric_derivative_tower (M q : ℝ) (hR : 0 < R)
    (n : ℕ) (hn : 3 ≤ n) :
    iteratedDeriv n (p.metric M q) R = (-1:ℝ)^(n+1) * (Nat.factorial (n-2) : ℝ) *
      (2 * √2 * p.κ * q / (p.γ * R^(n-1))) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [tower p M q k R hR, show k+3-2 = k+1 by omega, show k+3-1 = k+2 by omega]
  unfold C
  ring

/-! ### E.4. Dimensionless horizon equation -/

def dimEnergy (R E : ℝ) := p.κ * p.ℓ^2 / (π * R^2) * E
def horizonEq (σ ν u x : ℝ) := u + σ * x + x^2 + ν * (x - (1 + x) * log (1 + x))

/-- The shift in the integration constant is κ/π times the emitted physical energy. -/
theorem dimensionless {x σ ν : ℝ} (E : ℝ) (hx : -1 < x) (hR : 0 < R) (hq : q ≠ 0)
    (hz : p.metric M q R = 0)
    (hs : p.ℓ^2 / R * deriv (p.metric M q) R = σ)
    (hv : 2 * √2 * p.κ * q * p.ℓ^2 / (p.γ * R) = ν) :
    p.metric (M - p.κ / π * E) q (R * (1 + x)) = 0 ↔
      horizonEq σ ν (dimEnergy p R E) x = 0 := by
  have h := rescale_metric p M (show 0 < 1 + x by linarith) hR hq
  change V p q R = ν at hv
  rw [hz, sub_zero, hs, hv, add_sub_cancel_left, mul_comm (1 + x) R] at h
  have h' : p.metric (M - p.κ / π * E) q (R * (1 + x)) =
      p.metric M q (R * (1 + x)) + p.κ / π * E := by unfold metric; ring
  have hℓ := p.hℓ
  rw [← mul_eq_zero_iff_left (show p.ℓ^2 / R^2 ≠ 0 by positivity), h', mul_add, h]
  unfold horizonEq dimEnergy
  ring_nf

/-- Version with the integration constant itself decreased by E. -/
theorem dimensionless_metric {x σ ν : ℝ} (E : ℝ) (hx : -1 < x) (hR : 0 < R) (hq : q ≠ 0)
    (hz : p.metric M q R = 0)
    (hs : p.ℓ^2 / R * deriv (p.metric M q) R = σ)
    (hv : 2 * √2 * p.κ * q * p.ℓ^2 / (p.γ * R) = ν) :
    p.metric (M - E) q (R * (1 + x)) = 0 ↔
      horizonEq σ ν (p.ℓ^2 / R^2 * E) x = 0 := by
  have d := dimensionless p (π / p.κ * E) hx hR hq hz hs hv
  rwa [show p.κ / π * (π / p.κ * E) = E by field_simp [pi_ne_zero, p.hκ.ne']; ring,
    show dimEnergy p R (π / p.κ * E) = p.ℓ^2 / R^2 * E by
      unfold dimEnergy; field_simp [pi_ne_zero, p.hκ.ne']; ring] at d


/-- E.6. Factor out the radius shift and take the removable limit. -/
def brace (σ ν x : ℝ) := σ + x + ν * (1 - (1 + x) / x * log (1 + x))

theorem brace_factor (σ ν u x : ℝ) :
    horizonEq σ ν u x = u + x * brace σ ν x := by
  unfold horizonEq brace
  by_cases hx : x = 0
  · simp [hx]
  field_simp
  ring

theorem brace_limit (σ ν : ℝ) : Tendsto (brace σ ν) (𝓝[≠] 0) (𝓝 σ) := by
  have h : Tendsto (fun x : ℝ => x⁻¹ * log (1+x)) (𝓝[≠] 0) (𝓝 1) := by
    simpa [smul_eq_mul] using (hasDerivAt_log (show (1:ℝ) ≠ 0 by norm_num)).tendsto_slope_zero
  have d : Tendsto (fun x : ℝ => x) (𝓝[≠] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have a := (tendsto_const_nhds (x := σ) |>.add d).add
    (tendsto_const_nhds (x := ν) |>.mul ((tendsto_const_nhds (x := (1:ℝ))).sub
      (((tendsto_const_nhds (x := (1:ℝ))).add d).mul h)))
  unfold brace
  simpa [div_eq_mul_inv, mul_assoc] using a

/-! ### E.5–E.7. Taylor estimate and quartic reversion -/

open Asymptotics

def logQuartic (x : ℝ) := -x^2 / 2 + x^3 / 6 - x^4 / 12

theorem log_remainder :
    (fun x : ℝ => (x - (1+x)*log (1+x)) - logQuartic x) =O[𝓝 0] (fun x => x^5) := by
  apply IsBigO.of_bound 5
  have hn : ∀ᶠ x : ℝ in 𝓝 0, |x| < 1/2 :=
    (continuous_abs.continuousAt (x := (0:ℝ))).eventually (gt_mem_nhds (by norm_num))
  filter_upwards [hn] with x hx
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow]
  let t := -x + x^2 / 2 - x^3 / 3 + x^4 / 4 + log (1+x)
  have ht : |t| ≤ |x|^5 / (1 - |x|) := by
    have h := abs_log_sub_add_sum_range_le (show |-x| < 1 by rw [abs_neg]; linarith) 4
    norm_num [Finset.sum_range_succ, abs_neg] at h
    unfold t
    convert h using 2
    ring
  have h' : |t| ≤ 2 * |x|^5 := by
    apply ht.trans
    rw [div_le_iff₀ (by linarith : 0 < 1 - |x|)]
    nlinarith [mul_nonneg (pow_nonneg (abs_nonneg x) 5) (show 0 ≤ 1/2 - |x| by linarith)]
  have h₁ : |1 + x| ≤ 2 := by
    have a := abs_add_le (1:ℝ) x
    rw [abs_one] at a
    linarith
  rw [show x - (1+x)*log (1+x) - logQuartic x = x^5 / 4 - (1+x)*t by
    unfold logQuartic t; ring]
  apply (abs_sub _ _).trans
  rw [abs_mul, abs_div, abs_pow, abs_of_pos (by norm_num : (0:ℝ) < 4)]
  linarith [mul_le_mul h₁ h' (abs_nonneg _) (by norm_num), pow_nonneg (abs_nonneg x) 5]

def calA1 (σ : ℝ) := -1 / σ
def calA2 (σ ν : ℝ) := -(1 - ν/2) / σ^3
def calA3 (σ ν : ℝ) := (σ * ν/6 - 2 * (1 - ν/2)^2) / σ^5
def calA4 (σ ν : ℝ) :=
  (-5 * (1 - ν/2)^3 + 5/6 * σ * ν * (1 - ν/2) + 1/12 * σ^2 * ν) / σ^7

def inverseQuartic (σ ν u : ℝ) :=
  calA1 σ * u + calA2 σ ν * u^2 + calA3 σ ν * u^3 + calA4 σ ν * u^4

/-- The coefficients in degrees one through four, respectively. -/
theorem quartic_coefficients {σ : ℝ} (ν : ℝ) (hs : σ ≠ 0) :
    let b := 1 - ν/2
    let A := calA1 σ
    let B := calA2 σ ν
    let D := calA3 σ ν
    let F := calA4 σ ν
    1 + σ*A = 0 ∧
    σ*B + b*A^2 = 0 ∧
    σ*D + 2*b*A*B + ν/6*A^3 = 0 ∧
    σ*F + b*(2*A*D + B^2) + ν/2*A^2*B - ν/12*A^4 = 0 := by
  dsimp only [calA1, calA2, calA3, calA4]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp <;> ring


/-- The polynomial multiplying the first omitted power. -/
def reversionTail (ν A B D F u : ℝ) :=
  let w := D + F*u
  let y := B + w*u
  let z := A + y*u
  (1 - ν/2) * (2*A*F + (y+B)*w) +
    ν/6 * (3*A^2*w + 3*A*y^2 + u*y^3) -
    ν/12 * (y * (z^3 + z^2*A + z*A^2 + A^3))

set_option maxHeartbeats 1000000 in
private theorem substitute (σ ν A B D F u : ℝ) :
    let x := A*u + B*u^2 + D*u^3 + F*u^4
    let b := 1 - ν/2
    u + σ*x + x^2 + ν * logQuartic x =
      (1 + σ*A)*u + (σ*B + b*A^2)*u^2 +
      (σ*D + 2*b*A*B + ν/6*A^3)*u^3 +
      (σ*F + b*(2*A*D + B^2) + ν/2*A^2*B - ν/12*A^4)*u^4 +
      u^5 * reversionTail ν A B D F u := by
  unfold reversionTail logQuartic
  dsimp only
  ring

/-- Exact identity in u, without truncating the substituted polynomial. -/
theorem quartic_inversion {σ : ℝ} (ν u : ℝ) (hs : σ ≠ 0) :
    let x := inverseQuartic σ ν u
    u + σ*x + x^2 + ν * logQuartic x =
      u^5 * reversionTail ν (calA1 σ) (calA2 σ ν) (calA3 σ ν) (calA4 σ ν) u := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := quartic_coefficients ν hs
  dsimp only [inverseQuartic]
  rw [substitute, h₁, h₂, h₃, h₄]
  ring

/-- E.5. The exact dimensionless equation also has residual of order five. -/
theorem quartic_residual {σ : ℝ} (ν : ℝ) (hs : σ ≠ 0) :
    (fun u => horizonEq σ ν u (inverseQuartic σ ν u)) =O[𝓝 0] (fun u => u^5) := by
  let X := inverseQuartic σ ν
  let P := reversionTail ν (calA1 σ) (calA2 σ ν) (calA3 σ ν) (calA4 σ ν)
  have hc : Continuous X := by unfold X inverseQuartic; fun_prop
  have ht : Tendsto X (𝓝 0) (𝓝 0) := by
    simpa [show X 0 = 0 by simp [X, inverseQuartic]] using hc.continuousAt (x := 0) |>.tendsto
  have hX : X =O[𝓝 0] (fun u => u) := by
    let Y := fun u => calA1 σ + calA2 σ ν*u + calA3 σ ν*u^2 + calA4 σ ν*u^3
    have hy : Continuous Y := by unfold Y; fun_prop
    have h := (hy.continuousAt (x := 0)).tendsto.isBigO_one ℝ
    have he : X = fun u => Y u * u := by funext u; unfold X Y inverseQuartic; ring
    rw [he]
    simpa using h.mul (isBigO_refl (fun u : ℝ => u) (𝓝 0))
  have hlog := ((log_remainder.comp_tendsto ht).trans (hX.pow 5)).const_mul_left ν
  have hp : Continuous P := by unfold P reversionTail; fun_prop
  have htail : (fun u => u^5 * P u) =O[𝓝 0] (fun u => u^5) := by
    simpa using (isBigO_refl (fun u : ℝ => u^5) (𝓝 0)).mul
      ((hp.continuousAt (x := 0)).tendsto.isBigO_one ℝ)
  apply (htail.add hlog).congr_left
  intro u
  change u^5 * P u + ν * ((X u - (1 + X u)*log (1 + X u)) - logQuartic (X u)) =
    horizonEq σ ν u (X u)
  unfold P X horizonEq
  rw [← quartic_inversion ν u hs]
  ring


private theorem strict_slope (σ ν : ℝ) :
    HasStrictDerivAt (fun x => -horizonEq σ ν 0 x) (-σ) 0 := by
  have d : HasStrictDerivAt (fun x : ℝ => x) 1 0 := hasStrictDerivAt_id _
  have e := d.const_add 1
  have g := d.sub (e.mul (e.log (by norm_num)))
  convert ((((d.const_mul σ).const_add 0).add (hasStrictDerivAt_pow 2 (0:ℝ))).add
    (g.const_mul ν)).neg using 1
  norm_num

theorem inverse_expansion {σ : ℝ} (ν : ℝ) (hs : σ ≠ 0) {x : ℝ → ℝ}
    (hx : Tendsto x (𝓝 0) (𝓝 0)) (he : ∀ᶠ u in 𝓝 0, horizonEq σ ν u (x u) = 0) :
    (fun u => x u - inverseQuartic σ ν u) =O[𝓝 0] (fun u => u^5) := by
  have hc : Continuous (inverseQuartic σ ν) := by unfold inverseQuartic; fun_prop
  have ht : Tendsto (inverseQuartic σ ν) (𝓝 0) (𝓝 0) := by
    simpa [show inverseQuartic σ ν 0 = 0 by simp [inverseQuartic]] using
      (hc.continuousAt (x := 0)).tendsto
  have d := (strict_slope σ ν).hasStrictFDerivAt_equiv (neg_ne_zero.mpr hs)
  have a := d.isBigO_sub_rev.comp_tendsto (hx.prod_mk_nhds ht)
  apply IsBigO.trans _ (quartic_residual ν hs)
  apply a.trans_eventuallyEq
  filter_upwards [he] with u hu
  simp only [Function.comp_apply, horizonEq] at hu ⊢
  linarith

/-- The expansion is attained by a local inverse through the unperturbed root. -/
theorem exists_inverse_expansion {σ : ℝ} (ν : ℝ) (hs : σ ≠ 0) :
    ∃ x : ℝ → ℝ, x 0 = 0 ∧ HasDerivAt x (calA1 σ) 0 ∧
      (∀ᶠ u in 𝓝 0, horizonEq σ ν u (x u) = 0) ∧
      (fun u => x u - inverseQuartic σ ν u) =O[𝓝 0] (fun u => u^5) := by
  let f := fun x => -horizonEq σ ν 0 x
  have d : HasStrictDerivAt f (-σ) 0 := strict_slope σ ν
  have hn := neg_ne_zero.mpr hs
  let x := d.localInverse f (-σ) 0 hn
  have df := d.hasStrictFDerivAt_equiv hn
  have hf : f 0 = 0 := by simp [f, horizonEq]
  have hx : x (f 0) = 0 := df.localInverse_apply_image
  have hd : HasDerivAt x (-σ)⁻¹ (f 0) := (d.to_localInverse hn).hasDerivAt
  have hr : ∀ᶠ u in 𝓝 (f 0), f (x u) = u := df.eventually_right_inverse
  rw [hf] at hx hd hr
  have he : ∀ᶠ u in 𝓝 0, horizonEq σ ν u (x u) = 0 := by
    filter_upwards [hr] with u hu
    unfold f horizonEq at hu
    unfold horizonEq
    linarith
  refine ⟨x, hx, by simpa [calA1, div_eq_mul_inv, inv_neg] using hd, he, inverse_expansion ν hs ?_ he⟩
  simpa [hx] using hd.continuousAt.tendsto

/-! ### Dimensional restoration (4.15–4.17) -/

def dimensional (R A : ℝ) (n : ℕ) := R * A * (p.κ * p.ℓ^2 / (π * R^2))^n

theorem restore_quartic (R σ ν E : ℝ) :
    R * inverseQuartic σ ν (dimEnergy p R E) =
      dimensional p R (calA1 σ) 1 * E +
      dimensional p R (calA2 σ ν) 2 * E^2 +
      dimensional p R (calA3 σ ν) 3 * E^3 +
      dimensional p R (calA4 σ ν) 4 * E^4 := by
  unfold dimensional inverseQuartic dimEnergy
  ring

theorem restore_a1 {σ : ℝ} (hq : q ≠ 0) (hR : 0 < R)
    (hs : p.ℓ^2 / R * deriv (p.metric M q) R = σ) :
    dimensional p R (calA1 σ) 1 = -p.κ / (4 * π^2 * p.temp q R) := by
  rw [← hs, metric_temp p M q hq hR]
  unfold dimensional calA1
  by_cases ht : p.temp q R = 0
  · simp [ht]
  field_simp (config := {maxDischargeDepth := 30}) [p.hℓ.ne', pi_ne_zero, hR.ne']
  ring

theorem entropy_shift (R y : ℝ) :
    p.entropy (R + y) - p.entropy R = 4 * π^2 / p.κ * y := by
  unfold entropy
  ring

theorem thermal_coefficient {σ : ℝ} (hq : q ≠ 0) (hR : 0 < R)
    (hs : p.ℓ^2 / R * deriv (p.metric M q) R = σ) :
    4 * π^2 / p.κ * dimensional p R (calA1 σ) 1 = -1 / p.temp q R := by
  rw [restore_a1 p hq hR hs]
  by_cases ht : p.temp q R = 0
  · simp [ht]
  field_simp [p.hκ.ne', pi_ne_zero]
  ring

/-- The local branch through the simple outer root and its tunneling exponent.
The energy here is physical, and the bound is two-sided near zero. -/
theorem two_horizon_tunneling (hr : 0 < r) (hR : r < R) (hq : q ≠ 0)
    (h₁ : p.metric M q r = 0) (hd : deriv (p.metric M q) r = 0)
    (h₂ : p.metric M q R = 0) :
    let σ := sigmaParam (R / r)
    let ν := nuParam (R / r)
    ∃ y : ℝ → ℝ, y 0 = R ∧
      (∀ᶠ E in 𝓝 0, 0 < y E ∧ p.metric (M - p.κ / π * E) q (y E) = 0) ∧
      (fun E => p.entropy (y E) - p.entropy R -
        4 * π^2 / p.κ * (R * inverseQuartic σ ν (dimEnergy p R E))) =O[𝓝 0]
        (fun E => E^5) := by
  let σ := sigmaParam (R / r)
  let ν := nuParam (R / r)
  have hp := hr.trans hR
  obtain ⟨hv, hs⟩ := two_horizon_params p hr hR hq h₁ hd h₂
  have hσ : 0 < σ := sigma_pos ((one_lt_div hr).mpr hR)
  obtain ⟨x, hx, dx, he, hxO⟩ := exists_inverse_expansion ν hσ.ne'
  let U := dimEnergy p R
  have hu : U 0 = 0 := by simp [U, dimEnergy]
  have ct : Continuous U := by unfold U dimEnergy; fun_prop
  have ht : Tendsto U (𝓝 0) (𝓝 0) := by simpa [hu] using (ct.continuousAt (x := 0)).tendsto
  have xt : Tendsto x (𝓝 0) (𝓝 0) := by simpa [hx] using dx.continuousAt.tendsto
  refine ⟨fun E => R * (1 + x (U E)), by simp [hu, hx], ?_, ?_⟩
  · filter_upwards [ht.eventually he, (xt.comp ht).eventually
      (lt_mem_nhds (by norm_num : (-1:ℝ) < 0))] with E hE hpos
    change -1 < x (U E) at hpos
    exact ⟨mul_pos hp (by linarith), (dimensionless p E hpos hp hq h₂ hs hv).mpr hE⟩
  · have huO : U =O[𝓝 0] (fun E => E) :=
      isBigO_const_mul_self _ _ _
    have h := ((hxO.comp_tendsto ht).trans (huO.pow 5)).const_mul_left (4 * π^2 / p.κ * R)
    apply h.congr_left
    intro E
    simp only [Function.comp_apply, entropy, U, σ, ν]
    ring

end HorizonKinematics.EmissionChannels

