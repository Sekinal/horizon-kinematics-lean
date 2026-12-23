import HorizonKinematics.Basic

/-! # Charged BTZ solutions, thermodynamics and critical horizons
Sections 4.1–4.2 and Appendix D. The metric parameter M and the physical
mass πM/κ are distinguished throughout. -/
noncomputable section
namespace HorizonKinematics.NLEDBTZ

open Real Filter Set NLEDBTZParams
open scoped Topology

variable {p : NLEDBTZParams} {q r M x y a R w : ℝ}

lemma charge_ne (h : p.IsRealSector q) : q ≠ 0 := by
  intro e
  simp [IsRealSector, e] at h

lemma realSector (hq : 0 < q / p.γ) (hb : 0 < p.β) : p.IsRealSector q := by
  unfold IsRealSector
  rw [← div_div_eq_mul_div]
  exact div_pos hb hq

def logArg (p : NLEDBTZParams) (q r : ℝ) := p.β * p.γ * r / (√2 * q)

lemma logArg_pos (h : p.IsRealSector q) (hr : 0 < r) : 0 < logArg p q r := by
  rw [show logArg p q r = p.β * p.γ / q * (r / √2) by
    unfold logArg
    ring]
  exact mul_pos h (by positivity)

lemma log_curve {u v : ℝ → ℝ} {du dv s : ℝ}
    (hu : HasDerivAt u du s) (hv : HasDerivAt v dv s)
    (h : p.IsRealSector (v s)) (hr : 0 < u s) :
    HasDerivAt (fun t => log (logArg p (v t) (u t))) (du / u s - dv / v s) s := by
  have hq := charge_ne h
  have hb := p.hβ
  have hg := p.hγ
  have ht : √2 ≠ 0 := by positivity
  have hd := (hu.const_mul (p.β * p.γ)).div (hv.const_mul (√2)) (mul_ne_zero ht hq)
  convert hd.log (logArg_pos h hr).ne' using 1
  field_simp
  ring

def slopeF (p : NLEDBTZParams) (q r : ℝ) :=
  2 * r / p.ℓ^2 - 2 * √2 * p.κ * q / p.γ * (log (logArg p q r) + 1)

def curvature (p : NLEDBTZParams) (q r : ℝ) :=
  2 / p.ℓ^2 - 2 * √2 * p.κ * q / (p.γ * r)

lemma mass_curve {u v : ℝ → ℝ} {du dv s : ℝ}
    (hu : HasDerivAt u du s) (hv : HasDerivAt v dv s)
    (h : p.IsRealSector (v s)) (hr : 0 < u s) :
    HasDerivAt (fun t => p.massFn (v t) (u t))
      (π / p.κ * slopeF p (v s) (u s) * du + 2 * π * p.potential (v s) (u s) * dv) s := by
  have hc := (((hv.const_mul (2 * √2 * p.κ)).mul hu).div_const p.γ).mul
    (log_curve hu hv h hr)
  have hq := charge_ne h
  have hk := p.hκ
  have hl := p.hℓ
  have hg := p.hγ
  convert ((((hu.pow 2).div_const (p.ℓ ^ 2)).sub hc).const_mul (π / p.κ)) using 1
  unfold slopeF potential gaugeAt logArg
  field_simp
  ring

theorem mass_deriv (h : p.IsRealSector q) (hr : 0 < r) :
    HasDerivAt (p.massFn q) (π / p.κ * slopeF p q r) r := by
  simpa using mass_curve (hasDerivAt_id' r) (hasDerivAt_const r q) h hr

theorem mass_charge_deriv (h : p.IsRealSector q) (hr : 0 < r) :
    HasDerivAt (fun z => p.massFn z r) (2 * π * p.potential q r) q := by
  simpa using mass_curve (hasDerivAt_const q r) (hasDerivAt_id' q) h hr

lemma slope_deriv (h : p.IsRealSector q) (hr : 0 < r) :
    HasDerivAt (slopeF p q) (curvature p q r) r := by
  have hd := log_curve (hasDerivAt_id' r) (hasDerivAt_const r q) h hr
  convert (((hasDerivAt_id' r).const_mul 2).div_const (p.ℓ^2)).sub
    ((hd.add_const 1).const_mul (2 * √2 * p.κ * q / p.γ)) using 1
  unfold curvature
  ring

lemma curvature_deriv (p : NLEDBTZParams) (q : ℝ) (hr : 0 < r) :
    HasDerivAt (curvature p q) (2 * √2 * p.κ * q / (p.γ * r^2)) r := by
  have hg := p.hγ
  have hd := (hasDerivAt_const r (2 * √2 * p.κ * q)).div
    ((hasDerivAt_id' r).const_mul p.γ) (mul_ne_zero hg hr.ne')
  convert hd.const_sub (2 / p.ℓ^2) using 1
  field_simp
  ring

theorem mass_second (h : p.IsRealSector q) (hr : 0 < r) :
    HasDerivAt (deriv (p.massFn q)) (π / p.κ * curvature p q r) r := by
  apply ((slope_deriv h hr).const_mul (π / p.κ)).congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hr] with t ht using (mass_deriv h ht).deriv

theorem mass_third (h : p.IsRealSector q) (hr : 0 < r) :
    HasDerivAt (deriv (deriv (p.massFn q))) (2 * √2 * π * q / (p.γ * r^2)) r := by
  have hk := p.hκ
  have hg := p.hγ
  have hd := (curvature_deriv p q hr).const_mul (π / p.κ)
  rw [show 2 * √2 * π * q / (p.γ * r^2) =
    π / p.κ * (2 * √2 * p.κ * q / (p.γ * r^2)) by field_simp; ring]
  apply hd.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hr] with t ht using (mass_second h ht).deriv

theorem metric_deriv (M : ℝ) (h : p.IsRealSector q) (hr : 0 < r) :
    HasDerivAt (p.metric M q) (slopeF p q r) r := by
  have hk := p.hκ
  have hπ := pi_pos
  convert (((mass_deriv h hr).sub_const (p.physMass M)).const_mul (p.κ / π)) using 1
  · funext t
    exact metric_eq_affine p M q t
  · field_simp
    ring

theorem metric_second (M : ℝ) (h : p.IsRealSector q) (hr : 0 < r) :
    HasDerivAt (deriv (p.metric M q)) (curvature p q r) r := by
  apply (slope_deriv h hr).congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hr] with t ht using (metric_deriv M h ht).deriv

theorem metric_third (M : ℝ) (h : p.IsRealSector q) (hr : 0 < r) :
    HasDerivAt (deriv (deriv (p.metric M q))) (2 * √2 * p.κ * q / (p.γ * r^2)) r := by
  apply (curvature_deriv p q hr).congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hr] with t ht using (metric_second M h ht).deriv


/-! ### Electric sector and Einstein equations (D.2–D.7) -/

def HP (p : NLEDBTZParams) (P : ℝ) :=
  2 * p.β * log (√(-4 * P) / |p.β * p.γ|) / (|p.β * p.γ| * √(-4 * P))

theorem plebanski_deriv (p : NLEDBTZParams) {P : ℝ} (hn : P < 0) :
    HasDerivAt p.plebanskiH (HP p P) P := by
  have hb := abs_pos.mpr (mul_ne_zero p.hβ p.hγ)
  have ht : 0 < -4 * P := by linarith
  have hs := sqrt_pos.mpr ht
  have hd := ((hasDerivAt_id' P).const_mul (-4)).sqrt ht.ne'
  have hz := (hd.div_const |p.β * p.γ|).log (div_pos hs hb).ne'
  convert ((hd.const_mul p.β).div_const |p.β * p.γ|).mul (hz.const_sub 1) using 1
  unfold HP
  generalize √(-4 * P) = z at hs ⊢
  generalize |p.β * p.γ| = b at hb ⊢
  field_simp
  ring

theorem electric_flux (q : ℝ) (hr : 0 < r) :
    r * (q / r) = q ∧ (-q / r) * (q / r) / 2 = invariantP q r := by
  unfold invariantP
  exact ⟨by field_simp, by ring⟩

lemma invariant_neg (h : p.IsRealSector q) (hr : 0 < r) : invariantP q r < 0 := by
  exact div_neg_of_neg_of_pos (neg_neg_of_pos (sq_pos_of_ne_zero (charge_ne h))) (by positivity)

lemma sqrt_invariant (h : p.IsRealSector q) (hr : 0 < r) :
    √(-4 * invariantP q r) = |p.β * p.γ| / logArg p q r := by
  have hq := charge_ne h
  have hb := p.hβ
  have hg := p.hγ
  have hp := logArg_pos h hr
  refine (Real.sqrt_eq_iff_mul_self_eq_of_pos (div_pos
    (abs_pos.mpr (mul_ne_zero hb hg)) hp)).mpr ?_
  rw [← sq, div_pow, sq_abs]
  unfold logArg invariantP
  rw [div_pow, mul_pow (√2), Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  field_simp
  ring

lemma log_invariant (h : p.IsRealSector q) (hr : 0 < r) :
    log (√(-4 * invariantP q r) / |p.β * p.γ|) = -log (logArg p q r) := by
  have hb := abs_pos.mpr (mul_ne_zero p.hβ p.hγ)
  have hp := logArg_pos h hr
  rw [sqrt_invariant h hr, ← log_inv]
  congr 1
  field_simp
  ring

theorem plebanski_eval (h : p.IsRealSector q) (hr : 0 < r) :
    p.plebanskiH (invariantP q r) =
      √2 * q / (p.γ * r) * (1 + log (logArg p q r)) := by
  have hb := p.hβ
  have hg := p.hγ
  have ha := abs_pos.mpr (mul_ne_zero hb hg)
  have hq := charge_ne h
  unfold plebanskiH
  rw [log_invariant h hr, sqrt_invariant h hr, sub_neg_eq_add]
  unfold logArg
  field_simp
  ring

def fieldRT (p : NLEDBTZParams) (q r : ℝ) := √2 / p.γ * log (logArg p q r)

theorem gauge_deriv (h : p.IsRealSector q) (hr : 0 < r) :
    HasDerivAt (p.gaugeAt q) (fieldRT p q r) r := by
  have hd := log_curve (hasDerivAt_id' r) (hasDerivAt_const r q) h hr
  have hg := p.hγ
  convert (((hasDerivAt_id' r).const_mul (√2)).div_const p.γ).mul (hd.sub_const 1) using 1
  unfold fieldRT
  rw [zero_div]
  field_simp
  ring

theorem constitutive (h : p.IsRealSector q) (hr : 0 < r) :
    fieldRT p q r = HP p (invariantP q r) * (-q / r) := by
  have hb := p.hβ
  have hg := p.hγ
  have hq := charge_ne h
  have hs : √2 ≠ 0 := by positivity
  unfold HP fieldRT
  rw [log_invariant h hr, sqrt_invariant h hr, ← mul_div_assoc |p.β * p.γ|, ← sq, sq_abs]
  unfold logArg
  field_simp
  ring_nf
  norm_num [Real.sq_sqrt]
  ring

theorem radial_einstein (M : ℝ) (h : p.IsRealSector q) (hr : 0 < r) :
    deriv (p.metric M q) r / (2 * r) - 1 / p.ℓ^2 = -p.κ * p.plebanskiH (invariantP q r) := by
  have hl := p.hℓ
  have hg := p.hγ
  rw [(metric_deriv M h hr).deriv, plebanski_eval h hr]
  unfold slopeF
  field_simp
  ring

theorem angular_einstein (M : ℝ) (h : p.IsRealSector q) (hr : 0 < r) :
    1/2 * deriv (deriv (p.metric M q)) r - 1 / p.ℓ^2 =
      p.κ * (2 * invariantP q r * HP p (invariantP q r) - p.plebanskiH (invariantP q r)) := by
  have he : 2 * invariantP q r * HP p (invariantP q r) = q / r * fieldRT p q r := by
    rw [constitutive h hr]
    unfold invariantP
    ring
  rw [(metric_second M h hr).deriv, he, plebanski_eval h hr]
  unfold fieldRT curvature
  ring


/-! ### Thermodynamic identities and scaling -/

theorem horizon_iff (p : NLEDBTZParams) (M q r : ℝ) :
    p.metric M q r = 0 ↔ p.massFn q r = p.physMass M := by
  rw [metric_eq_affine, affineBlackening, mul_eq_zero, sub_eq_zero,
    or_iff_right (div_pos p.hκ pi_pos).ne']

lemma slope_temp (p : NLEDBTZParams) (q r : ℝ) :
    slopeF p q r = 4 * π * p.temp q r := by
  have hπ := pi_pos
  have hg := p.hγ
  have hl := p.hℓ
  unfold slopeF logArg temp
  field_simp
  ring

theorem temp_eq (M : ℝ) (h : p.IsRealSector q) (hr : 0 < r) :
    p.temp q r = hawkingTemp (deriv (p.metric M q) r) := by
  rw [hawkingTemp, (metric_deriv M h hr).deriv, slope_temp, mul_div_cancel_left₀ _ (by positivity)]

theorem mass_temp_deriv (h : p.IsRealSector q) (hr : 0 < r) :
    HasDerivAt (p.massFn q) (4 * π^2 / p.κ * p.temp q r) r := by
  convert mass_deriv h hr using 1
  rw [slope_temp]
  ring

theorem first_law {u v : ℝ → ℝ} {s : ℝ}
    (hu : DifferentiableAt ℝ u s) (hv : DifferentiableAt ℝ v s)
    (h : p.IsRealSector (v s)) (hr : 0 < u s) :
    HasDerivAt (fun t => p.massFn (v t) (u t))
      (p.temp (v s) (u s) * deriv (fun t => p.entropy (u t)) s +
       p.potential (v s) (u s) * deriv (fun t => physCharge (v t)) s) s := by
  unfold entropy physCharge
  rw [(hu.hasDerivAt.const_mul _).deriv, (hv.hasDerivAt.const_mul _).deriv]
  convert mass_curve hu.hasDerivAt hv.hasDerivAt h hr using 1
  rw [slope_temp]
  ring

theorem metric_charge_deriv (M : ℝ) (h : p.IsRealSector q) (hr : 0 < r) :
    HasDerivAt (fun z => p.metric M z r) (-2 * p.κ * p.gaugeAt q r) q := by
  have hπ := pi_pos
  convert (((mass_charge_deriv h hr).sub_const (p.physMass M)).const_mul (p.κ / π)) using 1
  · funext t
    exact metric_eq_affine p M t r
  · unfold potential
    field_simp
    ring

/-- D.18–D.22 after pullback to the circle. The variations of the
radial derivative and of the potential cancel in the Hamiltonian. -/
theorem circle_variation (p : NLEDBTZParams) (r q df df' dA dq : ℝ) :
    2 * π * ((r * df' / (2 * p.κ) - q * dA - p.gaugeAt q r * dq) -
      ((r * df' + df) / (2 * p.κ) - q * dA)) =
    -π * df / p.κ - 2 * π * p.gaugeAt q r * dq := by ring

theorem conserved_variation (p : NLEDBTZParams) (r q dM dq : ℝ) :
    -π * (-dM - 2 * p.κ * p.gaugeAt q r * dq) / p.κ -
      2 * π * p.gaugeAt q r * dq = π * dM / p.κ := by
  have hk := p.hκ
  field_simp
  ring

theorem smarr (p : NLEDBTZParams) (q r : ℝ) :
    p.massFn q r = 1/2 * (p.temp q r * p.entropy r + p.potential q r * physCharge q) := by
  have hk := p.hκ
  have hl := p.hℓ
  have hg := p.hγ
  have hπ := pi_pos
  unfold massFn temp entropy potential gaugeAt physCharge
  field_simp
  ring

theorem euler_mass (h : p.IsRealSector q) (hr : 0 < r) :
    r * deriv (p.massFn q) r + q * deriv (fun t => p.massFn t r) q = 2 * p.massFn q r := by
  rw [(mass_temp_deriv h hr).deriv, (mass_charge_deriv h hr).deriv, smarr]
  unfold entropy physCharge
  ring

theorem mass_homogeneous (p : NLEDBTZParams) (q r : ℝ) {c : ℝ} (hc : 0 < c) :
    p.massFn (c*q) (c*r) = c^2 * p.massFn q r := by
  have he : p.β * p.γ * (c*r) / (√2 * (c*q)) = p.β * p.γ * r / (√2 * q) := by
    rw [show p.β * p.γ * (c*r) = c * (p.β * p.γ * r) by ring,
        show √2 * (c*q) = c * (√2 * q) by ring, mul_div_mul_left _ _ hc.ne']
  unfold massFn
  rw [he]
  ring

theorem root_scaling (p : NLEDBTZParams) (M r : ℝ) {q q' : ℝ} (hc : 0 < q'/q) :
    p.massFn q' ((q'/q)*r) = M ↔ p.massFn q r = M * (q/q')^2 := by
  have hq : q ≠ 0 := by intro e; simp [e] at hc
  have hm := mass_homogeneous p q r hc
  rw [div_mul_cancel₀ _ hq] at hm
  rw [hm, mul_comm, ← eq_div_iff (pow_ne_zero 2 hc.ne'), div_eq_mul_inv, ← inv_pow, inv_div]

theorem entropy_scaling (p : NLEDBTZParams) (c r s : ℝ) :
    p.entropy (c*s) - p.entropy (c*r) = c * (p.entropy s - p.entropy r) := by
  unfold entropy
  ring


/-! ### Horizon-adapted mass and its endpoint limits -/

def gapA (x : ℝ) := 1 - x + x * log x
def gapB (x : ℝ) := x - 1 - log x

lemma log_gaps (hx : 0 < x) (hl : x < 1) : 0 < gapA x ∧ 0 < gapB x := by
  have hi := log_lt_sub_one_of_pos (inv_pos.mpr hx) (one_lt_inv₀ hx |>.mpr hl).ne'
  rw [log_inv] at hi
  have hm := mul_lt_mul_of_pos_left hi hx
  rw [mul_sub, mul_inv_cancel₀ hx.ne'] at hm
  unfold gapA gapB
  exact ⟨by linarith, by linarith [log_lt_sub_one_of_pos hx hl.ne]⟩

def muDegenerate (a : ℝ) := a * gapA a / gapB a

theorem muDegenerate_pos (ha : 0 < a) (hl : a < 1) : 0 < muDegenerate a := by
  obtain ⟨u,v⟩ := log_gaps ha hl
  exact div_pos (mul_pos ha u) v

lemma ratio_derivs (hx : 0 < x) (hl : x < 1) :
    HasDerivAt (fun t => log t / (1-t)) (gapA x / (x * (1-x)^2)) x ∧
    HasDerivAt (fun t => t * log t / (1-t)) (-gapB x / (1-x)^2) x := by
  have hd := (hasDerivAt_id' x).const_sub 1
  have hu := Real.hasDerivAt_log hx.ne'
  have hn := sub_pos.mpr hl
  constructor
  · convert hu.div hd hn.ne' using 1
    unfold gapA
    field_simp
  · convert ((hasDerivAt_id' x).mul hu).div hd hn.ne' using 1
    unfold gapB
    field_simp
    ring

theorem log_ratio_mono : StrictMonoOn (fun t => log t / (1-t)) (Ioo 0 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioo _ _)
  · exact fun _ ht => (ratio_derivs ht.1 ht.2).1.continuousAt.continuousWithinAt
  intro t ht
  obtain ⟨hu,hv⟩ := interior_subset ht
  rw [(ratio_derivs hu hv).1.deriv]
  exact div_pos (log_gaps hu hv).1 (mul_pos hu (sq_pos_of_pos (sub_pos.mpr hv)))

theorem mul_log_ratio_anti : StrictAntiOn (fun t => t * log t / (1-t)) (Ioo 0 1) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioo _ _)
  · exact fun _ ht => (ratio_derivs ht.1 ht.2).2.continuousAt.continuousWithinAt
  intro t ht
  obtain ⟨hu,hv⟩ := interior_subset ht
  rw [(ratio_derivs hu hv).2.deriv]
  exact div_neg_of_neg_of_pos (neg_neg_of_pos (log_gaps hu hv).2)
    (sq_pos_of_pos (sub_pos.mpr hv))

def massNum (a y : ℝ) := (1-a) * log y - (1-y) * log a
def massDen (a y : ℝ) := a * (1-y) * log a - y * (1-a) * log y

def threeHorizonMass (R L a y : ℝ) :=
  R^2 * y * a / L^2 * (massNum a y / massDen a y)

lemma mass_factors_pos (ha : 0 < a) (hay : a < y) (hy : y < 1) :
    0 < massNum a y ∧ 0 < massDen a y := by
  have u : a ∈ Ioo (0 : ℝ) 1 := ⟨ha, hay.trans hy⟩
  have v : y ∈ Ioo (0 : ℝ) 1 := ⟨ha.trans hay, hy⟩
  have ea := sub_pos.mpr u.2
  have ey := sub_pos.mpr hy
  have hm := (div_lt_div_iff₀ ea ey).mp (log_ratio_mono u v hay)
  have hn := (div_lt_div_iff₀ ey ea).mp (mul_log_ratio_anti u v hay)
  unfold massNum massDen
  constructor <;> linarith

theorem threeHorizonMass_pos {L : ℝ} (hR : 0 < R) (hL : 0 < L)
    (ha : 0 < a) (hay : a < y) (hy : y < 1) : 0 < threeHorizonMass R L a y := by
  obtain ⟨u,v⟩ := mass_factors_pos ha hay hy
  have := ha.trans hay
  exact mul_pos (by positivity) (div_pos u v)

private lemma quotient_limit {f g : ℝ → ℝ} {b u v : ℝ}
    (hf : HasDerivAt f u b) (hg : HasDerivAt g v b)
    (ef : f b = 0) (eg : g b = 0) (hv : v ≠ 0) :
    Tendsto (fun t => f t / g t) (𝓝[≠] b) (𝓝 (u/v)) := by
  apply ((hasDerivAt_iff_tendsto_slope.mp hf).div
    (hasDerivAt_iff_tendsto_slope.mp hg) hv).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hn : t - b ≠ 0 := sub_ne_zero.mpr ht
  rw [Pi.div_apply, slope_def_field, slope_def_field, ef, eg, sub_zero, sub_zero, div_div_div_cancel_right₀ hn]

lemma mass_factor_derivs (a : ℝ) (hx : 0 < x) :
    HasDerivAt (massNum a) ((1-a)/x + log a) x ∧
    HasDerivAt (massDen a) (-a * log a - (1-a) * (log x + 1)) x := by
  have hd := hasDerivAt_id' x
  have he := Real.hasDerivAt_log hx.ne'
  constructor
  · convert (he.const_mul (1-a)).sub ((hd.const_sub 1).mul_const (log a)) using 1
    ring
  · convert (((hd.const_sub 1).const_mul a).mul_const (log a)).sub
      ((hd.mul_const (1-a)).mul he) using 1
    field_simp
    ring

private lemma mass_limit (R L : ℝ) {b u v : ℝ} (hb : 0 < b)
    (hn : massNum a b = 0) (hd : massDen a b = 0)
    (hu : (1-a)/b + log a = u) (hv : -a * log a - (1-a) * (log b + 1) = v)
    (hne : v ≠ 0) :
    Tendsto (threeHorizonMass R L a) (𝓝[≠] b) (𝓝 (R^2 * b * a / L^2 * (u/v))) := by
  obtain ⟨df,dg⟩ := mass_factor_derivs a hb
  rw [hu] at df
  rw [hv] at dg
  have hc : ContinuousAt (fun t => R^2 * t * a / L^2) b := by fun_prop
  exact (hc.tendsto.mono_left nhdsWithin_le_nhds).mul (quotient_limit df dg hn hd hne)

theorem inner_limit (R L : ℝ) (ha : 0 < a) (hl : a < 1) :
    Tendsto (threeHorizonMass R L a) (𝓝[>] a) (𝓝 (R^2 / L^2 * muDegenerate a)) := by
  have h := mass_limit R L (a := a) (u := gapA a / a) (v := gapB a) ha
    (by unfold massNum; ring) (by unfold massDen; ring)
    (by unfold gapA; field_simp; ring) (by unfold gapB; ring) (log_gaps ha hl).2.ne'
  convert h.mono_left (nhdsGT_le_nhdsNE a) using 2
  unfold muDegenerate
  have hb := (log_gaps ha hl).2
  by_cases hL : L = 0
  · simp [hL]
  field_simp
  ring

theorem outer_limit (R L : ℝ) (ha : 0 < a) (hl : a < 1) :
    Tendsto (threeHorizonMass R L a) (𝓝[<] 1)
      (𝓝 ((R^2 * a / L^2) * (a - 1 - log a) / (1 - a + a * log a))) := by
  have h := mass_limit R L (a := a) (u := -gapB a) (v := -gapA a) one_pos
    (by simp [massNum]) (by simp [massDen])
    (by unfold gapB; ring) (by unfold gapA; rw [log_one]; ring)
    (neg_ne_zero.mpr (log_gaps ha hl).1.ne')
  rw [neg_div_neg_eq, mul_one, ← mul_div_assoc] at h
  exact h.mono_left (nhdsLT_le_nhdsNE 1)

theorem extremal_limits_pos {L : ℝ} (hR : 0 < R) (hL : 0 < L) (ha : 0 < a) (hl : a < 1) :
    0 < R^2 / L^2 * muDegenerate a ∧
    0 < (R^2 * a / L^2) * (a - 1 - log a) / (1 - a + a * log a) := by
  obtain ⟨u,v⟩ := log_gaps ha hl
  exact ⟨mul_pos (by positivity) (muDegenerate_pos ha hl),
    div_pos (mul_pos (by positivity) v) u⟩


/-! ### Elimination of the logarithmic constants (D.8–D.15)

Write x = r/R, a = r₋/R and K = R²/ℓ². The polynomial part after
eliminating the outer root is (x - 1)(Kx + M). -/

def base (K M x : ℝ) := (x-1) * (K*x + M)
def coeff (p : NLEDBTZParams) (q R : ℝ) := 2 * √2 * p.κ * q * R / p.γ
def oneRoot (K M V x : ℝ) := base K M x - V * x * log x
def twoRoot (K M a x : ℝ) := base K M x - x * base K M a * log x / (a * log a)

lemma log_scaled (h : p.IsRealSector q) (hR : 0 < R) (hx : 0 < x) :
    log (logArg p q (R*x)) = log (logArg p q R) + log x := by
  rw [← log_mul (logArg_pos h hR).ne' hx.ne']
  congr 1
  unfold logArg
  ring

theorem one_root_form (h : p.IsRealSector q) (hR : 0 < R)
    (eR : p.metric M q R = 0) (hx : 0 < x) :
    p.metric M q (R*x) = oneRoot (R^2/p.ℓ^2) M (coeff p q R) x := by
  have he := log_scaled h hR hx
  unfold logArg at he
  unfold metric at eR ⊢
  unfold oneRoot base coeff
  rw [he]
  linear_combination x * eR

theorem two_root_form (h : p.IsRealSector q) (hR : 0 < R)
    (eR : p.metric M q R = 0) (ha : 0 < a) (hl : a < 1)
    (ea : p.metric M q (R*a) = 0) (hx : 0 < x) :
    p.metric M q (R*x) = twoRoot (R^2/p.ℓ^2) M a x := by
  rw [one_root_form h hR eR ha, oneRoot, sub_eq_zero] at ea
  rw [one_root_form h hR eR hx, oneRoot, twoRoot, ea]
  have hn := (log_neg ha hl).ne
  field_simp
  ring

lemma scaled_deriv (h : p.IsRealSector q) (hR : 0 < R)
    (eR : p.metric M q R = 0) (hx : 0 < x) :
    R * deriv (p.metric M q) (R*x) =
      2 * (R^2 / p.ℓ^2) * x - R^2 / p.ℓ^2 + M - coeff p q R * (log x + 1) := by
  rw [(metric_deriv M h (mul_pos hR hx)).deriv, slopeF, log_scaled h hR hx]
  unfold metric at eR
  unfold coeff logArg
  linear_combination eR

theorem inner_degeneracy (h : p.IsRealSector q) (hR : 0 < R)
    (eR : p.metric M q R = 0) (hr : 0 < r) (hl : r < R) (er : p.metric M q r = 0) :
    deriv (p.metric M q) r = 0 ↔ M * p.ℓ^2 / R^2 = muDegenerate (r/R) := by
  let b := r/R
  have hb : 0 < b := div_pos hr hR
  have hu : b < 1 := (div_lt_one hR).mpr hl
  have he : R*b = r := mul_div_cancel₀ _ hR.ne'
  have hd := scaled_deriv h hR eR hb
  rw [he] at hd
  have ef := one_root_form h hR eR hb
  rw [he, er, oneRoot, base] at ef
  have key : b * log b * R * deriv (p.metric M q) r =
      R^2 / p.ℓ^2 * b * gapA b - M * gapB b := by
    unfold gapA gapB
    linear_combination b * log b * hd - (log b + 1) * ef
  have hn := mul_ne_zero (mul_ne_zero hb.ne' (log_neg hb hu).ne) hR.ne'
  rw [← mul_eq_zero_iff_left hn, key, sub_eq_zero]
  change _ ↔ M * p.ℓ^2 / R^2 = b * gapA b / gapB b
  have hg := (log_gaps hb hu).2
  have hL := p.hℓ
  field_simp
  constructor <;> intro e <;> linarith

theorem outer_degeneracy (h : p.IsRealSector q) (hR : 0 < R)
    (eR : p.metric M q R = 0) (ha : 0 < a) (hl : a < 1)
    (ea : p.metric M q (R*a) = 0) :
    deriv (p.metric M q) R = 0 ↔ M = R^2 / p.ℓ^2 * a * gapB a / gapA a := by
  have hd := scaled_deriv h hR eR one_pos
  rw [mul_one, log_one] at hd
  rw [one_root_form h hR eR ha, oneRoot, base] at ea
  have key : a * log a * R * deriv (p.metric M q) R =
      M * gapA a - R^2 / p.ℓ^2 * a * gapB a := by
    unfold gapA gapB
    linear_combination a * log a * hd + ea
  have hn := mul_ne_zero (mul_ne_zero ha.ne' (log_neg ha hl).ne) hR.ne'
  rw [← mul_eq_zero_iff_left hn, key, sub_eq_zero, eq_div_iff (log_gaps ha hl).1.ne']

theorem third_root_iff (h : p.IsRealSector q) (hR : 0 < R)
    (eR : p.metric M q R = 0) (ha : 0 < a) (hay : a < y) (hy : y < 1)
    (ea : p.metric M q (R*a) = 0) :
    p.metric M q (R*y) = 0 ↔ M = threeHorizonMass R p.ℓ a y := by
  have hn := mul_ne_zero ha.ne' (log_neg ha (hay.trans hy)).ne
  have hd := (mass_factors_pos ha hay hy).2
  rw [two_root_form h hR eR ha (hay.trans hy) ea (ha.trans hay),
    twoRoot, sub_eq_zero, eq_div_iff hn, threeHorizonMass, ← mul_div_assoc,
    eq_div_iff hd.ne']
  unfold base massNum massDen
  constructor <;> intro e <;> linear_combination -e


/-! ### Convexity, stationary radii and the Lambert branches -/

def turnRadius (p : NLEDBTZParams) (q : ℝ) := √2 * p.κ * q * p.ℓ^2 / p.γ

lemma turn_eq (p : NLEDBTZParams) (q : ℝ) :
    turnRadius p q = (√2 * p.κ * p.ℓ^2) * (q/p.γ) := by unfold turnRadius; ring

lemma turn_pos (hq : 0 < q/p.γ) : 0 < turnRadius p q := by
  rw [turn_eq]
  have := p.hκ
  have := p.hℓ
  positivity

lemma curvature_eq (p : NLEDBTZParams) (q : ℝ) (hr : 0 < r) :
    curvature p q r = 2 * (r - turnRadius p q) / (p.ℓ^2 * r) := by
  have hl := p.hℓ
  have hg := p.hγ
  unfold curvature turnRadius
  field_simp
  ring

lemma curvature_pos (hr : 0 < r) (ht : turnRadius p q < r) : 0 < curvature p q r := by
  rw [curvature_eq p q hr]
  exact div_pos (mul_pos two_pos (sub_pos.mpr ht)) (mul_pos (sq_pos_of_pos p.hℓ) hr)

lemma curvature_neg (hr : 0 < r) (ht : r < turnRadius p q) : curvature p q r < 0 := by
  rw [curvature_eq p q hr]
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg two_pos (sub_neg.mpr ht))
    (mul_pos (sq_pos_of_pos p.hℓ) hr)

lemma mass_continuous (h : p.IsRealSector q) : Continuous (p.massFn q) := by
  have e : p.massFn q = fun t => π / p.κ * (t^2 / p.ℓ^2 -
      (2 * √2 * p.κ * q / p.γ) * (t * log (logArg p q 1) + t * log t)) := by
    funext t
    by_cases ht : t = 0
    · simp [massFn, ht]
    have he : logArg p q t = logArg p q 1 * t := by unfold logArg; ring
    change π / p.κ * (_ - _ * log (logArg p q t)) = _
    rw [he, log_mul (logArg_pos h one_pos).ne' ht]
    ring
  rw [e]
  have hc := Real.continuous_mul_log
  exact continuous_const.mul ((continuous_id'.pow 2 |>.div_const _).sub
    (continuous_const.mul ((continuous_id'.mul continuous_const).add hc)))

@[simp] lemma mass_zero (p : NLEDBTZParams) (q : ℝ) : p.massFn q 0 = 0 := by
  simp [massFn]

theorem one_sector_second_pos (h : p.IsRealSector q) (hq : q/p.γ < 0) (hr : 0 < r) :
    0 < deriv (deriv (p.massFn q)) r := by
  rw [(mass_second h hr).deriv]
  apply mul_pos (div_pos pi_pos p.hκ) (curvature_pos hr _)
  rw [turn_eq]
  exact lt_trans (mul_neg_of_pos_of_neg
    (mul_pos (mul_pos (by positivity) p.hκ) (sq_pos_of_pos p.hℓ)) hq) hr

theorem one_sector_convex (h : p.IsRealSector q) (hq : q/p.γ < 0) :
    StrictConvexOn ℝ (Ici 0) (p.massFn q) := by
  apply strictConvexOn_of_deriv2_pos (convex_Ici _) (mass_continuous h).continuousOn
  rw [interior_Ici]
  exact fun _ hr => one_sector_second_pos h hq hr

theorem one_sector_unique (h : p.IsRealSector q) (hq : q/p.γ < 0)
    (hm : 0 < M) (hx : 0 < x) (hy : 0 < y)
    (ex : p.massFn q x = M) (ey : p.massFn q y = M) : x = y := by
  have aux : ∀ u v, 0 < u → u < v → p.massFn q u = M → p.massFn q v = M → False := by
    intro u v hu huv eu ev
    have hs := (one_sector_convex h hq).convexOn.slope_mono_adjacent
      (left_mem_Ici (a := (0 : ℝ))) (show v ∈ Ici 0 from (hu.trans huv).le) hu huv
    rw [mass_zero, eu, ev, sub_zero, sub_zero, sub_self, zero_div] at hs
    exact not_le_of_gt (div_pos hm hu) hs
  exact le_antisymm (le_of_not_gt fun e => aux y x hy e ey ex)
    (le_of_not_gt fun e => aux x y hx e ex ey)

theorem stat_pos (hq : 0 < q/p.γ) (hw : w < 0) : 0 < p.statRadius q w :=
  mul_pos_of_neg_of_neg (neg_neg_of_pos (turn_pos hq)) hw

lemma stat_log (hq : 0 < q/p.γ) (hw : IsLambertW p.lambertArg w) :
    log (logArg p q (p.statRadius q w)) = -w - 1 := by
  have hg := p.hγ
  have hn : q ≠ 0 := by intro e; simp [e] at hq
  have hb : p.couplingB ≠ 0 := mul_ne_zero (mul_ne_zero p.hκ.ne' p.hβ)
    (pow_ne_zero _ p.hℓ.ne')
  have he : logArg p q (p.statRadius q w) = -p.couplingB * w := by
    unfold logArg statRadius couplingB
    field_simp
    ring
  suffices -p.couplingB * w = exp (-w - 1) by rw [he, this, log_exp]
  apply mul_right_cancel₀ (exp_pos w).ne'
  rw [mul_assoc, show w * exp w = p.lambertArg from hw, ← exp_add,
    show -w - 1 + w = -1 by ring, exp_neg, lambertArg]
  field_simp
  ring

theorem stat_slope (hq : 0 < q/p.γ) (hw : IsLambertW p.lambertArg w) :
    slopeF p q (p.statRadius q w) = 0 := by
  have hl := p.hℓ
  have hg := p.hγ
  rw [slopeF, stat_log hq hw]
  unfold statRadius
  field_simp
  ring

theorem stationary (hq : 0 < q/p.γ) (hb : 0 < p.β)
    (hw : IsLambertW p.lambertArg w) (hn : w < 0) :
    HasDerivAt (p.massFn q) 0 (p.statRadius q w) := by
  simpa only [stat_slope hq hw, mul_zero] using
    mass_deriv (realSector hq hb) (stat_pos hq hn)

theorem stat_mass (hq : 0 < q/p.γ) (hw : IsLambertW p.lambertArg w) :
    p.massFn q (p.statRadius q w) = p.critMass q w := by
  have hl := p.hℓ
  have hg := p.hγ
  have hk := p.hκ
  have he := stat_log hq hw
  unfold logArg at he
  rw [massFn, he]
  unfold critMass statRadius
  field_simp
  ring_nf
  norm_num [Real.sq_sqrt]
  ring

theorem stat_order {u v : ℝ} (hq : 0 < q/p.γ)
    (hu : -1 < u) (hu' : u < 0) (hv : v < -1) :
    0 < p.statRadius q u ∧ p.statRadius q u < turnRadius p q ∧
      turnRadius p q < p.statRadius q v := by
  have ht := turn_pos hq
  refine ⟨stat_pos hq hu', ?_⟩
  change -turnRadius p q * u < _ ∧ _ < -turnRadius p q * v
  constructor <;> nlinarith

theorem stat_second_signs {u v : ℝ} (hq : 0 < q/p.γ) (hb : 0 < p.β)
    (hu : -1 < u) (hu' : u < 0) (hv : v < -1) :
    deriv (deriv (p.massFn q)) (p.statRadius q u) < 0 ∧
    0 < deriv (deriv (p.massFn q)) (p.statRadius q v) := by
  obtain ⟨ha,hat,htb⟩ := stat_order hq hu hu' hv
  have hh := realSector hq hb
  have hb' := (turn_pos hq).trans htb
  rw [(mass_second hh ha).deriv, (mass_second hh hb').deriv]
  exact ⟨mul_neg_of_pos_of_neg (div_pos pi_pos p.hκ) (curvature_neg ha hat),
    mul_pos (div_pos pi_pos p.hκ) (curvature_pos hb' htb)⟩


theorem crit_pos_iff (hq : 0 < q/p.γ) (hw : w < 0) :
    0 < p.critMass q w ↔ -2 < w := by
  have hn : q ≠ 0 := by intro e; simp [e] at hq
  have hg := p.hγ
  have hk := p.hκ
  have hl := p.hℓ
  unfold critMass
  rw [mul_pos_iff_of_pos_left (mul_pos_of_neg_of_neg (neg_neg_of_pos (by positivity)) hw)]
  constructor <;> intro e <;> linarith

theorem lower_branch_bound (hB : 1 < p.couplingB)
    (hw : IsLambertW p.lambertArg w) (hl : w < -1) :
    -2 < w ↔ p.couplingB < exp 1 / 2 := by
  have he := exp_pos 1
  have hb : 0 < p.couplingB := by linarith
  have h2 : lambertAux (-2) = -((exp 1 * (exp 1 / 2))⁻¹) := by
    unfold lambertAux
    rw [show (-2 : ℝ) = -(1+1) by norm_num, exp_neg, exp_add]
    field_simp
    ring
  rw [← strictAntiOn_lambertAux_Iic.lt_iff_lt (show w ∈ Iic (-1 : ℝ) from hl.le)
    (show (-2 : ℝ) ∈ Iic (-1 : ℝ) by norm_num),
    show lambertAux w = p.lambertArg from hw, h2, lambertArg, one_div, neg_lt_neg_iff,
    inv_lt_inv₀ (by positivity) (by positivity), mul_lt_mul_left he]

/-- A pair of distinct real branches at the same coupling. -/
structure Branches (p : NLEDBTZParams) (u v : ℝ) : Prop where
  principal : IsLambertW p.lambertArg u
  lower : IsLambertW p.lambertArg v
  left : -1 < u
  right : u < 0
  below : v < -1

theorem branches_exist (hB : 1 < p.couplingB) : ∃ u v, Branches p u v := by
  obtain ⟨h1,h2⟩ := lambertArg_mem_Ioo hB
  obtain ⟨u, ⟨eu,hu,hu'⟩, _⟩ := existsUnique_lambertW0 h1 h2
  obtain ⟨v, ⟨ev,hv⟩, _⟩ := existsUnique_lambertWNeg1 h1 h2
  exact ⟨u,v,eu.1,ev.1,hu,hu',hv⟩

variable {u v : ℝ}

lemma slope_decreasing (h : p.IsRealSector q) :
    StrictAntiOn (slopeF p q) (Ioc 0 (turnRadius p q)) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioc _ _)
  · exact fun _ ht => (slope_deriv h ht.1).continuousAt.continuousWithinAt
  rw [interior_Ioc]
  intro t ht
  rw [(slope_deriv h ht.1).deriv]
  exact curvature_neg ht.1 ht.2

lemma slope_increasing (h : p.IsRealSector q) (hq : 0 < q/p.γ) :
    StrictMonoOn (slopeF p q) (Ici (turnRadius p q)) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici _)
  · exact fun _ ht => (slope_deriv h ((turn_pos hq).trans_le ht)).continuousAt.continuousWithinAt
  rw [interior_Ici]
  intro t ht
  have hp := (turn_pos hq).trans ht
  rw [(slope_deriv h hp).deriv]
  exact curvature_pos hp ht

theorem derivative_signs (h : p.IsRealSector q) (hq : 0 < q/p.γ) (b : Branches p u v) :
    (∀ t ∈ Ioo 0 (p.statRadius q u), 0 < deriv (p.massFn q) t) ∧
    (∀ t ∈ Ioo (p.statRadius q u) (p.statRadius q v), deriv (p.massFn q) t < 0) ∧
    (∀ t ∈ Ioi (p.statRadius q v), 0 < deriv (p.massFn q) t) := by
  obtain ⟨ha,hat,htc⟩ := stat_order hq b.left b.right b.below
  have hA : p.statRadius q u ∈ Ioc 0 (turnRadius p q) := ⟨ha,hat.le⟩
  have hC : p.statRadius q v ∈ Ici (turnRadius p q) := htc.le
  have ea := stat_slope hq b.principal
  have ec := stat_slope hq b.lower
  have hk := div_pos pi_pos p.hκ
  refine ⟨?_,?_,?_⟩
  · intro t ht
    rw [(mass_deriv h ht.1).deriv]
    apply mul_pos hk
    rw [← ea]
    exact slope_decreasing h ⟨ht.1,(ht.2.trans hat).le⟩ hA ht.2
  · intro t ht
    have hp := ha.trans ht.1
    rw [(mass_deriv h hp).deriv]
    apply mul_neg_of_pos_of_neg hk
    rcases le_total t (turnRadius p q) with he|he
    · rw [← ea]
      exact slope_decreasing h hA ⟨hp,he⟩ ht.1
    · rw [← ec]
      exact slope_increasing h hq he hC ht.2
  · intro t ht
    have hp := htc.trans ht
    rw [(mass_deriv h ((turn_pos hq).trans hp)).deriv]
    apply mul_pos hk
    rw [← ec]
    exact slope_increasing h hq hC hp.le ht

theorem mass_monotonicity (h : p.IsRealSector q) (hq : 0 < q/p.γ) (b : Branches p u v) :
    StrictMonoOn (p.massFn q) (Icc 0 (p.statRadius q u)) ∧
    StrictAntiOn (p.massFn q) (Icc (p.statRadius q u) (p.statRadius q v)) ∧
    StrictMonoOn (p.massFn q) (Ici (p.statRadius q v)) := by
  obtain ⟨h1,h2,h3⟩ := derivative_signs h hq b
  have hc := mass_continuous h
  exact ⟨strictMonoOn_of_deriv_pos (convex_Icc _ _) hc.continuousOn (by rwa [interior_Icc]),
    strictAntiOn_of_deriv_neg (convex_Icc _ _) hc.continuousOn (by rwa [interior_Icc]),
    strictMonoOn_of_deriv_pos (convex_Ici _) hc.continuousOn (by rwa [interior_Ici])⟩

theorem local_extrema (h : p.IsRealSector q) (hq : 0 < q/p.γ) (b : Branches p u v) :
    IsLocalMax (p.massFn q) (p.statRadius q u) ∧ IsLocalMin (p.massFn q) (p.statRadius q v) := by
  obtain ⟨ha,hat,htc⟩ := stat_order hq b.left b.right b.below
  obtain ⟨hi,hd,ho⟩ := mass_monotonicity h hq b
  exact ⟨isLocalMax_of_mono_anti ha (hat.trans htc)
      (hi.monotoneOn.mono Ioc_subset_Icc_self) (hd.antitoneOn.mono Ico_subset_Icc_self),
    isLocalMin_of_anti_mono (hat.trans htc) (lt_add_one _)
      (hd.antitoneOn.mono Ioc_subset_Icc_self) (ho.monotoneOn.mono Ico_subset_Ici_self)⟩

theorem critical_order (h : p.IsRealSector q) (hq : 0 < q/p.γ) (b : Branches p u v) :
    p.critMass q v < p.critMass q u := by
  obtain ⟨_,hat,htc⟩ := stat_order hq b.left b.right b.below
  have e := (hat.trans htc).le
  rw [← stat_mass hq b.lower, ← stat_mass hq b.principal]
  exact (mass_monotonicity h hq b).2.1 (left_mem_Icc.mpr e)
    (right_mem_Icc.mpr e) (hat.trans htc)

theorem critical_window (h : p.IsMultiHorizonSector q) (b : Branches p u v) :
    0 < p.critMass q v ∧ p.critMass q v < p.critMass q u := by
  have he := (lower_branch_bound h.2.2.1 b.lower b.below).mpr h.2.2.2
  exact ⟨(crit_pos_iff h.1 (by linarith [b.below] : v < 0)).mpr he,
    critical_order (isRealSector_of_multiHorizon h) h.1 b⟩


/-! ### Counting the positive roots -/

theorem mass_atTop (h : p.IsRealSector q) : Tendsto (p.massFn q) atTop atTop := by
  have hlog : Tendsto (fun t : ℝ => log (logArg p q t) / t) atTop (𝓝 0) := by
    have e := (tendsto_inv_atTop_zero.const_mul (log (logArg p q 1))).add
      Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
    rw [mul_zero, zero_add] at e
    apply e.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have et := log_scaled h one_pos ht
    rw [one_mul] at et
    change _ + log t / t = _
    rw [et, add_div]
    ring
  have hf := (tendsto_const_nhds (x := 1 / p.ℓ^2)).sub
    (hlog.const_mul (2 * √2 * p.κ * q / p.γ))
  rw [mul_zero, sub_zero] at hf
  have hl := p.hℓ
  have hg := p.hγ
  have hk := p.hκ
  have ht : Tendsto (fun t : ℝ => t^2) atTop atTop := tendsto_pow_atTop (by norm_num)
  apply ((ht.atTop_mul (by positivity) hf).const_mul_atTop (div_pos pi_pos hk)).congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht'
  unfold massFn logArg
  field_simp
  ring

lemma mass_above (h : p.IsRealSector q) (a M : ℝ) :
    ∃ t, a < t ∧ M < p.massFn q t :=
  ((eventually_gt_atTop a).and ((mass_atTop h).eventually (eventually_gt_atTop M))).exists

theorem one_sector_existsUnique (h : p.IsRealSector q) (hq : q/p.γ < 0) (hm : 0 < M) :
    ∃! t, 0 < t ∧ p.massFn q t = M := by
  obtain ⟨z,hz,ez⟩ := mass_above h 0 M
  have e : p.massFn q 0 < M := by simpa using hm
  obtain ⟨t,ht,et⟩ := intermediate_value_Ioo hz.le (mass_continuous h).continuousOn
    (show M ∈ Ioo _ _ from ⟨e,ez⟩)
  exact ⟨t, ⟨ht.1,et⟩, fun _ hu => one_sector_unique h hq hm hu.1 ht.1 hu.2 et⟩

/-- Each branch contains one root and the listed roots exhaust the positive level set. -/
def ThreeRoots (p : NLEDBTZParams) (q u v M : ℝ) : Prop :=
  ∃ ri rm ro, 0 < ri ∧ ri < p.statRadius q u ∧
    p.statRadius q u < rm ∧ rm < p.statRadius q v ∧ p.statRadius q v < ro ∧
    p.massFn q ri = M ∧ p.massFn q rm = M ∧ p.massFn q ro = M ∧
    ∀ t, 0 < t → p.massFn q t = M → t = ri ∨ t = rm ∨ t = ro

theorem three_roots_of_pos (h : p.IsRealSector q) (hq : 0 < q/p.γ) (b : Branches p u v)
    (hm : 0 < M) (he : p.critMass q v < M) (hi : M < p.critMass q u) :
    ThreeRoots p q u v M := by
  obtain ⟨ha,hat,htc⟩ := stat_order hq b.left b.right b.below
  obtain ⟨h1,h2,h3⟩ := mass_monotonicity h hq b
  have hc := mass_continuous h
  rw [← stat_mass hq b.lower] at he
  rw [← stat_mass hq b.principal] at hi
  have e : p.massFn q 0 < M := by simpa using hm
  obtain ⟨z,hz,ez⟩ := mass_above h (p.statRadius q v) M
  obtain ⟨i,pi',ei⟩ := intermediate_value_Ioo ha.le hc.continuousOn
    (show M ∈ Ioo _ _ from ⟨e,hi⟩)
  obtain ⟨m,pm,em⟩ := intermediate_value_Ioo' (hat.trans htc).le hc.continuousOn
    (show M ∈ Ioo _ _ from ⟨he,hi⟩)
  obtain ⟨o,po,eo⟩ := intermediate_value_Ioo hz.le hc.continuousOn
    (show M ∈ Ioo _ _ from ⟨he,ez⟩)
  refine ⟨i,m,o,pi'.1,pi'.2,pm.1,pm.2,po.1,ei,em,eo,?_⟩
  intro t ht et
  rcases le_total t (p.statRadius q u) with ht'|ht'
  · exact Or.inl (h1.injOn ⟨ht.le,ht'⟩ (Ioo_subset_Icc_self pi') (et.trans ei.symm))
  right
  rcases le_total t (p.statRadius q v) with ht''|ht''
  · exact Or.inl (h2.injOn ⟨ht',ht''⟩ (Ioo_subset_Icc_self pm) (et.trans em.symm))
  · exact Or.inr (h3.injOn ht'' po.1.le (et.trans eo.symm))

theorem three_roots (h : p.IsMultiHorizonSector q) (b : Branches p u v)
    (he : p.critMass q v < M) (hi : M < p.critMass q u) : ThreeRoots p q u v M :=
  three_roots_of_pos (isRealSector_of_multiHorizon h) h.1 b
    ((critical_window h b).1.trans he) he hi

theorem three_horizons (h : p.IsMultiHorizonSector q) (b : Branches p u v)
    (he : p.critMass q v < p.physMass M) (hi : p.physMass M < p.critMass q u) :
    ∃ i m o, 0 < i ∧ i < m ∧ m < o ∧
      ∀ t, 0 < t → (p.metric M q t = 0 ↔ t = i ∨ t = m ∨ t = o) := by
  obtain ⟨i,m,o,hi',hia,ham,hmc,hco,ei,em,eo,allRoots⟩ := three_roots h b he hi
  refine ⟨i,m,o,hi',hia.trans ham,hmc.trans hco,?_⟩
  intro t ht
  rw [horizon_iff]
  refine ⟨allRoots t ht,?_⟩
  rintro (rfl|rfl|rfl)
  · exact ei
  · exact em
  · exact eo


/-! ### Critical metric parameters and the triple zero -/

lemma physMass_inverse (p : NLEDBTZParams) (m : ℝ) : p.physMass (p.κ / π * m) = m := by
  have hk := p.hκ
  have hp := pi_pos
  unfold physMass
  field_simp

theorem critical_metric (hq : 0 < q/p.γ) (hb : 0 < p.β)
    (hw : IsLambertW p.lambertArg w) (hn : w < 0) :
    p.metric (p.κ / π * p.critMass q w) q (p.statRadius q w) = 0 ∧
    deriv (p.metric (p.κ / π * p.critMass q w) q) (p.statRadius q w) = 0 := by
  rw [horizon_iff, physMass_inverse, stat_mass hq hw,
    (metric_deriv _ (realSector hq hb) (stat_pos hq hn)).deriv, stat_slope hq hw]
  exact ⟨rfl,rfl⟩

def tripleMass (p : NLEDBTZParams) (q : ℝ) := 2 * π * p.κ * q^2 * p.ℓ^2 / p.γ^2

lemma branch_point (hB : p.couplingB = 1) : p.lambertArg = -(exp 1)⁻¹ := by
  simp [lambertArg,hB]

theorem branch_collapse (hB : p.couplingB = 1) :
    IsLambertW0 p.lambertArg (-1) ∧ IsLambertWNeg1 p.lambertArg (-1) ∧
    ∀ z, IsLambertW p.lambertArg z → z = -1 := by
  rw [branch_point hB]
  exact ⟨⟨lambertAux_neg_one, le_rfl⟩, ⟨lambertAux_neg_one, le_rfl⟩,
    fun _ hz => lambertW_at_neg_inv_e hz⟩

theorem triple_values (p : NLEDBTZParams) (q : ℝ) :
    p.statRadius q (-1) = turnRadius p q ∧ p.critMass q (-1) = tripleMass p q := by
  unfold statRadius turnRadius critMass tripleMass
  constructor <;> ring

theorem triple_zero (hq : 0 < q/p.γ) (hB : p.couplingB = 1) :
    let t := turnRadius p q
    let f := p.metric (p.κ / π * tripleMass p q) q
    0 < t ∧ f t = 0 ∧ deriv f t = 0 ∧ deriv (deriv f) t = 0 ∧
      0 < deriv (deriv (deriv f)) t := by
  have hk := p.hκ
  have hl := p.hℓ
  have hb : 0 < p.β := by
    by_contra! hh
    have e := mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos hk.le hh) (sq_nonneg p.ℓ)
    unfold couplingB at hB
    linarith
  have ht := turn_pos hq
  have h := realSector hq hb
  have hc := critical_metric hq hb (branch_collapse hB).1.1 (by norm_num)
  rw [(triple_values p q).1, (triple_values p q).2] at hc
  refine ⟨ht,hc.1,hc.2,?_,?_⟩
  · rw [(metric_second _ h ht).deriv, curvature_eq p q ht, sub_self, mul_zero, zero_div]
  · rw [(metric_third _ h ht).deriv,
      show 2 * √2 * p.κ * q / (p.γ * turnRadius p q ^ 2) =
        (2 * √2 * p.κ / turnRadius p q ^ 2) * (q/p.γ) by ring]
    exact mul_pos (by positivity) hq


/-! ### Additional variational and emission identities -/

/-- Variation with respect to the electric displacement z, with fixed
inverse metric components U, V and electric field E (D.1–D.3). -/
theorem electric_action_deriv (p : NLEDBTZParams) {U V z : ℝ} (E : ℝ)
    (hn : U*V*z^2/2 < 0) :
    HasDerivAt (fun t => E*t + p.plebanskiH (U*V*t^2/2))
      (E + U*V*z*HP p (U*V*z^2/2)) z := by
  have hd := ((((hasDerivAt_id' z).pow 2).const_mul (U*V)).div_const 2)
  convert ((hasDerivAt_id' z).const_mul E).add ((plebanski_deriv p hn).comp z hd) using 1
  ring

theorem metric_variation {m c : ℝ → ℝ} {s dm dc : ℝ}
    (hm : HasDerivAt m dm s) (hc : HasDerivAt c dc s)
    (h : p.IsRealSector (c s)) (hr : 0 < r) :
    HasDerivAt (fun t => p.metric (m t) (c t) r)
      (-dm - 2 * p.κ * p.gaugeAt (c s) r * dc) s := by
  convert ((metric_charge_deriv 0 h hr).comp s hc).sub hm using 1
  · funext t
    simp only [Function.comp_apply, metric]
    ring
  · ring

theorem entropy_area (p : NLEDBTZParams) (r : ℝ) :
    p.entropy r = 2 * π * r / (4 * (p.κ / (8 * π))) := by
  have hk := p.hκ
  have hp := pi_pos
  unfold entropy
  field_simp
  ring

theorem emission_shifts (p : NLEDBTZParams) (M q r s E Q : ℝ) :
    p.physMass (M - p.κ/π*E) = p.physMass M - E ∧
    p.metric (M - p.κ/π*E) q r = p.metric M q r + p.κ/π*E ∧
    physCharge (q - Q/(2*π)) = physCharge q - Q ∧
    p.entropy s - p.entropy r = 4*π^2/p.κ * (s-r) := by
  have hk := p.hκ
  have hp := pi_pos
  refine ⟨?_,?_,?_,?_⟩
  · unfold physMass
    field_simp
    ring
  · unfold metric
    ring
  · unfold physCharge
    field_simp
    ring
  · unfold entropy
    ring

/-- The energy variable scales quadratically while entropy differences
scale linearly, for both the initial and final horizons. -/
theorem emission_scaling {c E z : ℝ} (hc : 0 < c)
    (hi : p.massFn q r = M) (hf : p.massFn z x = M - E) :
    p.massFn (c*q) (c*r) = c^2 * M ∧
    p.massFn (c*z) (c*x) = c^2 * M - c^2 * E ∧
    p.entropy (c*x) - p.entropy (c*r) = c * (p.entropy x - p.entropy r) := by
  rw [mass_homogeneous p q r hc, mass_homogeneous p z x hc, hi, hf, mul_sub]
  exact ⟨rfl,rfl,entropy_scaling p c r x⟩

/-- Termwise conversion of the dimensionless horizon expansion (4.17).
The identity works for every order and hence every finite truncation. -/
theorem radius_series_scaling (p : NLEDBTZParams) (A : ℕ → ℝ)
    (E r : ℝ) (s : Finset ℕ) :
    r * ∑ n ∈ s, A n * (p.κ * p.ℓ^2 * E / (π*r^2))^n =
      ∑ n ∈ s, (A n * (p.κ * p.ℓ^2 / π)^n * (r / (r^2)^n)) * E^n := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n _
  simp only [div_pow, mul_pow]
  ring

/-- Neutral velocity (4.27) and the leading entropy variation (4.16)
along a differentiable simple horizon branch. -/
theorem neutral_velocity {ρ : ℝ → ℝ} {E : ℝ}
    (h : p.IsRealSector q) (hr : 0 < ρ E) (hd : DifferentiableAt ℝ ρ E)
    (he : ∀ᶠ t in 𝓝 E, p.massFn q (ρ t) = M - t)
    (hs : deriv (p.massFn q) (ρ E) ≠ 0) :
    deriv ρ E = -1 / deriv (p.massFn q) (ρ E) ∧
    deriv (fun t => p.entropy (ρ t)) E = -1 / p.temp q (ρ E) := by
  have hm := (mass_deriv h hr).differentiableAt.hasDerivAt
  have hc : HasDerivAt (fun t => M - t)
      (deriv (p.massFn q) (ρ E) * deriv ρ E) E :=
    (hm.comp E hd.hasDerivAt).congr_of_eventuallyEq (he.mono fun _ e => e.symm)
  have ev : deriv ρ E = -1 / deriv (p.massFn q) (ρ E) := by
    rw [eq_div_iff hs, mul_comm]
    exact hc.unique ((hasDerivAt_id' E).const_sub M)
  refine ⟨ev,?_⟩
  unfold entropy
  rw [(hd.hasDerivAt.const_mul _).deriv, ev, (mass_temp_deriv h hr).deriv,
    div_mul_eq_div_div, mul_div_assoc', mul_div_cancel₀]
  exact (div_pos (by positivity) p.hκ).ne'

/-- The open strip (4.32–4.34) expressed using physical charge. -/
theorem physical_strip (h : p.IsMultiHorizonSector q) (b : Branches p u v)
    (he : p.critMassQ (physCharge q) v < M) (hi : M < p.critMassQ (physCharge q) u) :
    ThreeRoots p q u v M := by
  rw [← critMass_eq_critMassQ] at he hi
  exact three_roots h b he hi


theorem stationary_iff (hq : 0 < q/p.γ) (hb : 0 < p.β)
    (b : Branches p u v) (hr : 0 < r) :
    deriv (p.massFn q) r = 0 ↔ r = p.statRadius q u ∨ r = p.statRadius q v := by
  obtain ⟨d1,d2,d3⟩ := derivative_signs (realSector hq hb) hq b
  constructor
  · intro e
    rcases lt_trichotomy r (p.statRadius q u) with hl|he|hg
    · exact False.elim ((d1 r ⟨hr,hl⟩).ne' e)
    · exact Or.inl he
    rcases lt_trichotomy r (p.statRadius q v) with hl|he|hg'
    · exact False.elim ((d2 r ⟨hg,hl⟩).ne e)
    · exact Or.inr he
    · exact False.elim ((d3 r hg').ne' e)
  · rintro (rfl|rfl)
    · exact (stationary hq hb b.principal b.right).deriv
    · exact (stationary hq hb b.lower (by linarith [b.below])).deriv

/-- The positive critical energy is the width of the mass interval. -/
theorem critical_energy (h : p.IsMultiHorizonSector q) (b : Branches p u v) (E : ℝ) :
    0 < p.critMass q u - p.critMass q v ∧
    (p.critMass q v < p.critMass q u - E ∧ p.critMass q u - E < p.critMass q u ↔
      0 < E ∧ E < p.critMass q u - p.critMass q v) := by
  refine ⟨sub_pos.mpr (critical_window h b).2, ?_⟩
  constructor <;> rintro ⟨e1,e2⟩ <;> constructor <;> linarith

/-- At the upper endpoint the inner two horizons coincide. At the lower
endpoint the outer two coincide. The remaining roots are simple. -/
theorem critical_horizons (h : p.IsMultiHorizonSector q) (b : Branches p u v) :
    (∃ o, p.statRadius q v < o ∧ 0 < deriv (p.massFn q) o ∧
      ∀ t, 0 < t → (p.massFn q t = p.critMass q u ↔ t = p.statRadius q u ∨ t = o)) ∧
    (∃ i, 0 < i ∧ i < p.statRadius q u ∧ 0 < deriv (p.massFn q) i ∧
      ∀ t, 0 < t → (p.massFn q t = p.critMass q v ↔ t = i ∨ t = p.statRadius q v)) := by
  have hr := isRealSector_of_multiHorizon h
  obtain ⟨hp,ho⟩ := critical_window h b
  obtain ⟨ha,hat,htc⟩ := stat_order h.1 b.left b.right b.below
  obtain ⟨hi,hm,hout⟩ := mass_monotonicity hr h.1 b
  obtain ⟨di,_,do'⟩ := derivative_signs hr h.1 b
  have ea := stat_mass h.1 b.principal
  have ec := stat_mass h.1 b.lower
  have hc := mass_continuous hr
  have hac := (hat.trans htc).le
  obtain ⟨z,hz,ez⟩ := mass_above hr (p.statRadius q v) (p.critMass q u)
  obtain ⟨o,po,eo⟩ := intermediate_value_Ioo hz.le hc.continuousOn
    (show p.critMass q u ∈ Ioo _ _ from ⟨ec.trans_lt ho,ez⟩)
  obtain ⟨i,hi',ei⟩ := intermediate_value_Ioo ha.le hc.continuousOn
    (show p.critMass q v ∈ Ioo _ _ from ⟨(mass_zero p q).trans_lt hp,ho.trans_eq ea.symm⟩)
  constructor
  · refine ⟨o,po.1,do' o po.1,?_⟩
    intro t ht
    constructor
    · intro et
      rcases le_total t (p.statRadius q u) with h1|h1
      · exact Or.inl (hi.injOn ⟨ht.le,h1⟩ ⟨ha.le,le_rfl⟩ (et.trans ea.symm))
      rcases le_total t (p.statRadius q v) with h2|h2
      · exact Or.inl (hm.injOn ⟨h1,h2⟩ ⟨le_rfl,hac⟩ (et.trans ea.symm))
      exact Or.inr (hout.injOn h2 po.1.le (et.trans eo.symm))
    · rintro (rfl|rfl)
      · exact ea
      · exact eo
  · refine ⟨i,hi'.1,hi'.2,di i hi',?_⟩
    intro t ht
    constructor
    · intro et
      rcases le_total t (p.statRadius q u) with h1|h1
      · exact Or.inl (hi.injOn ⟨ht.le,h1⟩ (Ioo_subset_Icc_self hi') (et.trans ei.symm))
      rcases le_total t (p.statRadius q v) with h2|h2
      · exact Or.inr (hm.injOn ⟨h1,h2⟩ ⟨hac,le_rfl⟩ (et.trans ec.symm))
      exact Or.inr (hout.injOn h2 left_mem_Ici (et.trans ec.symm))
    · rintro (rfl|rfl)
      · exact ei
      · exact ec

end HorizonKinematics.NLEDBTZ
end
