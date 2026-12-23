import HorizonKinematics.Basic
import HorizonKinematics.NLEDBTZ
import HorizonKinematics.OuterCoalescence

/-! # Cubic thermodynamics at the NLED triple horizon
The Taylor remainder concerns the full mass function. All exact fractional power laws
below refer to the cubic truncation at fixed charge and positive displacement. -/

noncomputable section
namespace HorizonKinematics.Future.TripleDegeneracyThermal

open Real Filter Set NLEDBTZ
open scoped Topology

variable {p : NLEDBTZParams} {q r a b x E A ω w d : ℝ}

def m₃ (p : NLEDBTZParams) (q r : ℝ) := 2 * √2 * π * q / (p.γ * r ^ 2)
def m₄ (p : NLEDBTZParams) (q r : ℝ) := -4 * √2 * π * q / (p.γ * r ^ 3)

lemma third_pos (hq : 0 < q / p.γ) (hr : 0 < r) : 0 < m₃ p q r := by
  rw [show m₃ p q r = 2 * √2 * π / r ^ 2 * (q / p.γ) by unfold m₃; ring]
  exact mul_pos (by positivity) hq

theorem fourth_derivative (h : p.IsRealSector q) (hr : 0 < r) :
    HasDerivAt (deriv (deriv (deriv (p.massFn q)))) (m₄ p q r) r := by
  have hg := p.hγ
  have hd := (hasDerivAt_const r (2 * √2 * π * q)).div
    (((hasDerivAt_id' r).pow 2).const_mul p.γ) (mul_ne_zero hg (pow_ne_zero 2 hr.ne'))
  have he : HasDerivAt (m₃ p q) (m₄ p q r) r := by
    convert hd using 1
    unfold m₄
    field_simp
    ring
  apply he.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hr] with t ht using (mass_third h ht).deriv

theorem triple_derivatives (hq : 0 < q / p.γ) (hb : 0 < p.β) (hB : p.couplingB = 1) :
    let t := turnRadius p q
    let f := p.massFn q
    f t = tripleMass p q ∧ deriv f t = 0 ∧ deriv (deriv f) t = 0 ∧
    deriv (deriv (deriv f)) t = m₃ p q t ∧
    deriv (deriv (deriv (deriv f))) t = m₄ p q t := by
  have ht := turn_pos hq
  have hs := realSector hq hb
  have hw := (branch_collapse hB).1.1
  have hm := stat_mass hq hw
  have hd := stationary hq hb hw (by norm_num)
  rw [(triple_values p q).1, (triple_values p q).2] at hm
  rw [(triple_values p q).1] at hd
  refine ⟨hm, hd.deriv, ?_, (mass_third hs ht).deriv, (fourth_derivative hs ht).deriv⟩
  simp only [(mass_second hs ht).deriv, curvature_eq p q ht, sub_self, mul_zero, zero_div]

theorem third_closed (p : NLEDBTZParams) (q : ℝ) :
    m₃ p q (turnRadius p q) = √2 * π * p.γ / (p.κ ^ 2 * q * p.ℓ ^ 4) := by
  unfold m₃ turnRadius
  by_cases h : q = 0
  · simp [h]
  have := p.hκ
  have := p.hℓ
  have := p.hγ
  rw [div_pow, mul_pow, mul_pow, mul_pow, sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  field_simp
  ring

theorem fourth_sign (hq : 0 < q / p.γ) (hr : 0 < r) :
    m₄ p q r = -2 * m₃ p q r / r ∧ m₄ p q r < 0 := by
  have he : m₄ p q r = -2 * m₃ p q r / r := by unfold m₄ m₃; ring
  exact ⟨he, he.symm ▸ div_neg_of_neg_of_pos
    (mul_neg_of_neg_of_pos (by norm_num) (third_pos hq hr)) hr⟩

def gap23 (a b x : ℝ) := a / 2 * x ^ 2 + b / 6 * x ^ 3

/-- Lagrange remainder, valid uniformly at every positive stationary radius. -/
theorem stationary_taylor (h : p.IsRealSector q) (ha : 0 < a)
    (hs : deriv (p.massFn q) a = 0) (hx : 0 < x) :
    ∃ z ∈ Ioo a (a + x), p.massFn q (a + x) - p.massFn q a =
      gap23 (deriv (deriv (p.massFn q)) a) (m₃ p q a) x + m₄ p q z / 24 * x ^ 4 := by
  have hax : a < a + x := by linarith
  have hu := uniqueDiffOn_Icc hax
  have hc (n : ℕ) (y : ℝ) (hy : y ∈ Icc a (a + x)) :
      ContDiffAt ℝ n (p.massFn q) y := by
    have := p.hγ
    have := p.hℓ
    have := charge_ne h
    have hl : ContDiffAt ℝ n (fun u => log (logArg p q u)) y :=
      (show ContDiffAt ℝ n (logArg p q) y by unfold logArg; fun_prop (disch := positivity)).log
        (logArg_pos h (ha.trans_le hy.1)).ne'
    unfold NLEDBTZParams.massFn
    unfold logArg at hl
    fun_prop (disch := positivity)
  have hc' (n : ℕ) : ContDiffOn ℝ n (p.massFn q) (Icc a (a + x)) :=
    fun y hy => (hc n y hy).contDiffWithinAt
  have he (n : ℕ) (y : ℝ) (hy : y ∈ Icc a (a + x)) :
      iteratedDerivWithin n (p.massFn q) (Icc a (a + x)) y =
        iteratedDeriv n (p.massFn q) y := by
    rw [iteratedDerivWithin_eq_iteratedFDerivWithin, iteratedDeriv_eq_iteratedFDeriv,
      iteratedFDerivWithin_eq_iteratedFDeriv hu (hc n y hy) hy]
  obtain ⟨z, hz, hz'⟩ := taylor_mean_remainder_lagrange hax (hc' 3)
    (((hc' 4).differentiableOn_iteratedDerivWithin (m := 3) (by exact_mod_cast (by decide : (3 : ℕ) < 4)) hu).mono
      Ioo_subset_Icc_self)
  refine ⟨z, hz, ?_⟩
  have hea := fun n => he n a (left_mem_Icc.mpr hax.le)
  rw [taylorWithinEval_succ, taylorWithinEval_succ, taylorWithinEval_succ,
    hea, hea, hea, he _ z (Ioo_subset_Icc_self hz)] at hz'
  norm_num [iteratedDeriv_succ, Nat.factorial, hs, (mass_third h ha).deriv,
    (fourth_derivative h (ha.trans hz.1)).deriv] at hz'
  unfold gap23 m₃
  linarith

theorem truncation_ratio (hq : 0 < q / p.γ) (hr : 0 < r) (hx : 0 < x) :
    |m₄ p q r / 24 * x ^ 4| / (m₃ p q r / 6 * x ^ 3) = x / (2 * r) ∧
    x / (2 * r) = (p.entropy (r + x) - p.entropy r) / (2 * p.entropy r) := by
  have hj := third_pos hq hr
  have := p.hκ
  constructor
  · rw [(fourth_sign hq hr).1, abs_of_neg (by
      exact mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos
        (div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) hj) hr)
        (by norm_num)) (by positivity))]
    field_simp
    ring
  · unfold NLEDBTZParams.entropy
    field_simp [pi_ne_zero]
    ring

/-! ## Fixed-charge cubic model -/

/-- Uniform relative error bound, normalized by the cubic term.
At the triple point the quadratic term vanishes by triple_derivatives. -/
theorem stationary_error (hq : 0 < q / p.γ) (hb : 0 < p.β) (ha : 0 < a)
    (hs : deriv (p.massFn q) a = 0) (hx : 0 < x) :
    let err := gap23 (deriv (deriv (p.massFn q)) a) (m₃ p q a) x -
      (p.massFn q (a + x) - p.massFn q a)
    err / (m₃ p q a / 6 * x ^ 3) ∈ Ioo 0 (x / (2 * a)) := by
  obtain ⟨z, hz, he⟩ := stationary_taylor (realSector hq hb) ha hs hx
  have hp := ha.trans hz.1
  have hg := p.hγ
  have hn := NLEDBTZ.charge_ne (realSector hq hb)
  have hratio : a / z < 1 := (div_lt_one hp).mpr hz.1
  dsimp only
  rw [he, sub_add_cancel_left, show -(m₄ p q z / 24 * x ^ 4) / (m₃ p q a / 6 * x ^ 3) =
    x / (2 * a) * (a / z) ^ 3 by
      unfold m₃ m₄
      field_simp [pi_ne_zero]
      ring]
  exact ⟨by positivity, mul_lt_of_lt_one_right (by positivity)
    (pow_lt_one₀ (by positivity) hratio (by decide))⟩

def root3 (E : ℝ) := E ^ (1 / 3 : ℝ)
def energy (b x : ℝ) := b / 6 * x ^ 3
def displacement (b E : ℝ) := root3 (6 * E / b)
def coeff (p : NLEDBTZParams) (b : ℝ) := p.κ / (8 * π ^ 2) * root3 (36 * b)
def temp (A E : ℝ) := A * E ^ (2 / 3 : ℝ)
def excess (A E : ℝ) := 3 * root3 E / A
def capacity (A E : ℝ) := (3 / 2) * root3 E / A

lemma root_cube (hE : 0 ≤ E) : root3 E ^ 3 = E := by
  unfold root3
  rw [← Real.rpow_mul_natCast hE]
  norm_num

lemma root_sq (hE : 0 ≤ E) : E ^ (2 / 3 : ℝ) = root3 E ^ 2 := by
  unfold root3
  rw [← Real.rpow_mul_natCast hE]
  norm_num

lemma root_pos (hE : 0 < E) : 0 < root3 E := Real.rpow_pos_of_pos hE _
lemma root_nonneg (hE : 0 ≤ E) : 0 ≤ root3 E := Real.rpow_nonneg hE _

theorem inverse_energy (hb : 0 < b) (hE : 0 ≤ E) :
    energy b (displacement b E) = E := by
  rw [energy, displacement, root_cube (by positivity)]
  field_simp
  ring

theorem inverse_displacement (hb : 0 < b) (hx : 0 ≤ x) :
    displacement b (energy b x) = x := by
  have he : 0 ≤ 6 * energy b x / b := by unfold energy; positivity
  apply (pow_left_inj₀ (root_nonneg he) hx (by decide : 3 ≠ 0)).mp
  rw [root_cube he, energy]
  field_simp

lemma coeff_pos (p : NLEDBTZParams) (hb : 0 < b) : 0 < coeff p b :=
  mul_pos (div_pos p.hκ (by positivity)) (root_pos (by positivity))

theorem coeff_closed (p : NLEDBTZParams) (q : ℝ) :
    coeff p (m₃ p q (turnRadius p q)) =
      p.κ / (8 * π ^ 2) * root3 (36 * √2 * π * p.γ / (p.κ ^ 2 * q * p.ℓ ^ 4)) := by
  rw [third_closed, coeff, ← mul_div_assoc]
  ring_nf

lemma root_product (hb : 0 < b) (hE : 0 ≤ E) :
    root3 (36 * b) * displacement b E = 6 * root3 E := by
  have hx := root_nonneg (show 0 ≤ 6 * E / b by positivity)
  have hc := root_pos (show 0 < 36 * b by positivity)
  unfold displacement
  have := root_nonneg hE
  apply (pow_left_inj₀ (by positivity) (by positivity) (by decide : 3 ≠ 0)).mp
  rw [mul_pow, mul_pow, root_cube hE, root_cube (by positivity), root_cube (by positivity)]
  field_simp
  ring

theorem temperature_law (p : NLEDBTZParams) (hb : 0 < b) (hE : 0 ≤ E) :
    p.κ / (4 * π ^ 2) * (b / 2) * displacement b E ^ 2 = temp (coeff p b) E := by
  have hc := root_cube (show 0 ≤ 36 * b by positivity)
  rw [temp, root_sq hE, show root3 E = root3 (36 * b) * displacement b E / 6 by
    rw [root_product hb hE]; ring, coeff]
  ring_nf
  ring_nf at hc
  rw [hc]
  ring

theorem entropy_law (p : NLEDBTZParams) (r : ℝ) (hb : 0 < b) (hE : 0 ≤ E) :
    p.entropy (r + displacement b E) - p.entropy r = excess (coeff p b) E := by
  rw [excess, eq_div_iff (coeff_pos p hb).ne']
  unfold NLEDBTZParams.entropy coeff
  have := p.hκ
  field_simp [pi_ne_zero]
  linear_combination 4 * π ^ 2 * p.κ * root_product hb hE

/-- Inverse equation of state and its derivative at the physical temperature. -/
def energyAtTemp (A T : ℝ) := (T / A) ^ (3 / 2 : ℝ)

theorem heat_capacity (hA : 0 < A) (hE : 0 < E) :
    energyAtTemp A (temp A E) = E ∧
    HasDerivAt (energyAtTemp A) (capacity A E) (temp A E) ∧
    capacity A E = excess A E / 2 := by
  have ht : temp A E / A = E ^ (2 / 3 : ℝ) := by unfold temp; field_simp
  have hp : 0 < temp A E / A := ht.symm ▸ Real.rpow_pos_of_pos hE _
  refine ⟨?_, ?_, by unfold capacity excess; ring⟩
  · rw [energyAtTemp, ht, ← Real.rpow_mul hE.le]
    norm_num
  · convert (((hasDerivAt_id' (temp A E)).div_const A).rpow_const
      (p := (3 / 2 : ℝ)) (Or.inl hp.ne')) using 1
    rw [ht, ← Real.rpow_mul hE.le, show (2 / 3 : ℝ) * (3 / 2 - 1) = 1 / 3 by norm_num]
    unfold capacity root3
    ring

/-- For E = c x^m, S - S₀ = k x, T = (m c/k) x^(m-1), take the
parametric derivative dE/dT. The formula applies to all real m > 1. -/
theorem capacity_ratio {c k m : ℝ} (hc : 0 < c) (hk : 0 < k) (hm : 1 < m) (hx : 0 < x) :
    (deriv (fun y : ℝ => c * y ^ m) x /
      deriv (fun y : ℝ => m * c / k * y ^ (m - 1)) x) / (k * x) = 1 / (m - 1) := by
  have hd (z : ℝ) := (hasDerivAt_id' x).rpow_const (p := z) (Or.inl hx.ne')
  rw [((hd m).const_mul c).deriv, ((hd (m - 1)).const_mul (m * c / k)).deriv,
    Real.rpow_sub_one hx.ne' (m - 1)]
  have := Real.rpow_pos_of_pos hx (m - 1)
  have := sub_pos.mpr hm
  have : 0 < m := by linarith
  field_simp
  ring

theorem relative_correction (hA : 0 < A) (hE : 0 < E) (ω : ℝ) :
    ω / (2 * capacity A E * temp A E) = ω / (3 * E) := by
  unfold capacity temp
  rw [root_sq hE.le, show 2 * (3 / 2 * root3 E / A) * (A * root3 E ^ 2) =
    3 * root3 E ^ 3 by field_simp; ring, root_cube hE.le]

/-! ## Neutral finite-energy emission -/

def kpw (A E ω : ℝ) := excess A (E - ω) - excess A E
def fraction (E ω : ℝ) := 1 - ω / E
def enhancement (E ω : ℝ) :=
  3 / (1 + root3 (fraction E ω) + fraction E ω ^ (2 / 3 : ℝ))

theorem kpw_formula (A E ω : ℝ) :
    kpw A E ω = 3 / A * (root3 (E - ω) - root3 E) := by
  unfold kpw excess
  ring

lemma fraction_mem (hE : 0 < E) (hω : ω ∈ Icc 0 E) : fraction E ω ∈ Icc 0 1 :=
  ⟨sub_nonneg.mpr ((div_le_one hE).mpr hω.2),
    sub_le_self _ (div_nonneg hω.1 hE.le)⟩

theorem kpw_ratio (hA : 0 < A) (hE : 0 < E) (ho : 0 < ω) (hle : ω ≤ E) :
    -kpw A E ω / (ω / temp A E) = enhancement E ω := by
  have hu := (fraction_mem hE ⟨ho.le, hle⟩).1
  have hr := root_pos hE
  have hn := root_nonneg hu
  have hf : E - ω = E * fraction E ω := by unfold fraction; field_simp
  have hh : root3 (E - ω) = root3 E * root3 (fraction E ω) := by
    rw [hf, root3, Real.mul_rpow hE.le hu]
    rfl
  have he : root3 E ^ 3 * (1 - root3 (fraction E ω) ^ 3) = ω := by
    rw [root_cube hE.le, root_cube hu]
    linarith
  rw [kpw_formula, hh, temp, root_sq hE.le, enhancement, root_sq hu]
  have hp : 0 < 1 + root3 (fraction E ω) + root3 (fraction E ω) ^ 2 := by positivity
  field_simp
  linear_combination 3 * A * he

theorem enhancement_strict (hE : 0 < E) :
    StrictMonoOn (enhancement E) (Icc 0 E) := by
  intro u hu v hv huv
  have h1 := (fraction_mem hE hu).1
  have h2 := (fraction_mem hE hv).1
  have hlt : fraction E v < fraction E u :=
    sub_lt_sub_left (div_lt_div_of_pos_right huv hE) _
  have ht : root3 (fraction E v) < root3 (fraction E u) :=
    Real.rpow_lt_rpow h2 hlt (by norm_num)
  have := root_nonneg h2
  unfold enhancement
  rw [root_sq h1, root_sq h2]
  exact div_lt_div_of_pos_left (by norm_num) (by positivity)
    (add_lt_add (add_lt_add_left ht _) (pow_lt_pow_left₀ ht this (by decide)))

theorem enhancement_endpoints (hE : 0 < E) :
    Tendsto (enhancement E) (𝓝[>] 0) (𝓝 1) ∧ enhancement E E = 3 := by
  have hz : enhancement E 0 = 1 := by norm_num [enhancement, fraction, root3]
  constructor
  · have hc : ContinuousAt (enhancement E) 0 := by
      unfold enhancement root3 fraction
      fun_prop (disch := norm_num)
    rw [← hz]
    exact hc.continuousWithinAt
  · norm_num [enhancement, fraction, root3, hE.ne', Real.zero_rpow]

theorem kpw_full_gap (hA : 0 < A) (hE : 0 < E) :
    -kpw A E E / (E / temp A E) = 3 :=
  (kpw_ratio hA hE hE le_rfl).trans (enhancement_endpoints hE).2

theorem kpw_strict (hA : 0 < A) (hE : 0 < E) :
    StrictMonoOn (fun ω => -kpw A E ω / (ω / temp A E)) (Ioc 0 E) := by
  intro u hu v hv huv
  dsimp only
  rw [kpw_ratio hA hE hu.1 hu.2, kpw_ratio hA hE hv.1 hv.2]
  exact enhancement_strict hE ⟨hu.1.le, hu.2⟩ ⟨hv.1.le, hv.2⟩ huv

theorem kpw_limit (hA : 0 < A) (hE : 0 < E) :
    Tendsto (fun ω => -kpw A E ω / (ω / temp A E)) (𝓝[>] 0) (𝓝 1) := by
  apply (enhancement_endpoints hE).1.congr'
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hE)]
    with ω ho hl using (kpw_ratio hA hE ho (le_of_lt hl)).symm

/-! ## Cubic scales and quantitative separation -/

def thermal3 (p : NLEDBTZParams) (b : ℝ) := coeff p b ^ 3
def geometric3 (b r : ℝ) := energy b (2 * r)

theorem thermal_threshold (hA : 0 < A) (hE : 0 < E) :
    temp A E / E = 1 ↔ E = A ^ 3 := by
  have hr := root_pos hE
  rw [temp, root_sq hE.le, div_eq_iff hE.ne', one_mul]
  constructor
  · intro h
    have ha : A = root3 E := by
      apply mul_right_cancel₀ (pow_ne_zero 2 hr.ne')
      rw [h, ← pow_succ', root_cube hE.le]
    rw [ha, root_cube hE.le]
  · intro h
    have ha := (pow_left_inj₀ hr.le hA.le (by decide : 3 ≠ 0)).mp
      ((root_cube hE.le).trans h)
    rw [ha, ← pow_succ', h]

theorem thermal_cube (p : NLEDBTZParams) (hb : 0 < b) :
    thermal3 p b = 9 * p.κ ^ 3 * b / (128 * π ^ 6) := by
  rw [thermal3, coeff, mul_pow, root_cube (by positivity)]
  ring

theorem thermal_closed (hq : 0 < q / p.γ) :
    thermal3 p (m₃ p q (turnRadius p q)) =
      9 * √2 * p.κ * p.γ / (128 * π ^ 5 * q * p.ℓ ^ 4) := by
  have := p.hκ
  have := p.hℓ
  have hn : q ≠ 0 := by intro hz; simp [hz] at hq
  rw [thermal_cube p (third_pos hq (turn_pos hq)), third_closed]
  field_simp [pi_ne_zero]
  ring

/-- The two control parameters are cube roots of the energy ratios. -/
theorem control_parameters (p : NLEDBTZParams) (hb : 0 < b) (hr : 0 < r) (hE : 0 < E) :
    (temp (coeff p b) E / E) ^ 3 = thermal3 p b / E ∧
    (displacement b E / (2 * r)) ^ 3 = E / geometric3 b r := by
  constructor
  · rw [temp, div_pow, mul_pow, root_sq hE.le, ← pow_mul, Nat.mul_comm 2 3,
      pow_mul, root_cube hE.le, thermal3]
    field_simp
    ring
  · rw [displacement, div_pow, root_cube (by positivity), geometric3, energy]
    field_simp
    ring

theorem geometric_formula (b r : ℝ) : geometric3 b r = 4 / 3 * b * r ^ 3 := by
  unfold geometric3 energy
  ring

theorem geometric_closed (hq : 0 < q / p.γ) :
    geometric3 (m₃ p q (turnRadius p q)) (turnRadius p q) = 8 / 3 * tripleMass p q := by
  have ht := turn_pos hq
  have hg := p.hγ
  rw [geometric_formula, m₃]
  field_simp
  unfold turnRadius tripleMass
  field_simp
  ring_nf
  rw [show √2 ^ 4 = (4 : ℝ) by
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num]
  rw [sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  ring

theorem cubic_window (p : NLEDBTZParams) (hb : 0 < b) (r : ℝ) :
    geometric3 b r / thermal3 p b = 8 / 27 * p.entropy r ^ 3 := by
  have := p.hκ
  rw [geometric_formula, thermal_cube p hb, NLEDBTZParams.entropy]
  field_simp [pi_ne_zero]
  ring

/-- Require a prescribed multiplicative margin F on both sides. -/
theorem separated_window {lo hi F : ℝ} (hl : 0 < lo) (hf : 0 < F) :
    (∃ D : ℝ, F * lo < D ∧ D * F < hi) ↔ F ^ 2 < hi / lo := by
  rw [lt_div_iff₀ hl, show F ^ 2 * lo = F * lo * F by ring]
  constructor
  · rintro ⟨D, h, h'⟩
    exact (mul_lt_mul_of_pos_right h hf).trans h'
  · intro h
    obtain ⟨D, hD, hD'⟩ := exists_between ((lt_div_iff₀ hf).mpr h)
    exact ⟨D, hD, (lt_div_iff₀ hf).mp hD'⟩

theorem cubic_overlap (p : NLEDBTZParams) (hb : 0 < b) (r : ℝ) {F : ℝ} (hf : 0 < F) :
    (∃ D : ℝ, F * thermal3 p b < D ∧ D * F < geometric3 b r) ↔
      F ^ 2 < 8 / 27 * p.entropy r ^ 3 := by
  rw [separated_window (show 0 < thermal3 p b from pow_pos (coeff_pos p hb) 3) hf, cubic_window p hb]

/-! ## Uniform quadratic-to-cubic crossover -/

def cross (a b : ℝ) := 3 * a / b

theorem equal_terms (ha : 0 < a) (hb : 0 < b) (hx : 0 < x) :
    (a / 2 * x ^ 2 = b / 6 * x ^ 3 ↔ x = cross a b) ∧
    (b / 6 * x ^ 3) / (a / 2 * x ^ 2) = x / cross a b := by
  unfold cross
  constructor
  · rw [eq_div_iff hb.ne']
    constructor
    · intro h
      apply mul_right_cancel₀ (pow_ne_zero 2 hx.ne')
      linear_combination -6 * h
    · intro h
      linear_combination -x ^ 2 / 6 * h
  · field_simp
    ring

theorem crossover_energy (a : ℝ) (hb : 0 < b) :
    a / 2 * cross a b ^ 2 = 9 / 2 * a ^ 3 / b ^ 2 ∧
    gap23 a b (cross a b) = 9 * a ^ 3 / b ^ 2 := by
  unfold gap23 cross
  constructor
  · ring
  · field_simp
    ring

open OuterCoalescence in
theorem lower_data (h : p.IsMultiHorizonSector q) (hw : IsLambertWNeg1 p.lambertArg w) :
    let rₑ := p.statRadius q w
    let δ := degeneracy w
    let f := p.massFn q
    δ ∈ Ioo 0 1 ∧ δ = -(1 + w) ∧ rₑ = turnRadius p q * (1 + δ) ∧
    deriv f rₑ = 0 ∧
    deriv (deriv f) rₑ = 2 * π / (p.κ * p.ℓ ^ 2) * δ / (1 + δ) ∧
    deriv (deriv (deriv f)) rₑ = m₃ p q rₑ := by
  have hl := lower_strict h hw
  have he : degeneracy w = -(1 + w) := abs_of_neg (by linarith)
  have hh := NLEDBTZ.stationary h.1 h.2.1 hw.1 (by linarith)
  refine ⟨degeneracy_mem h hw, he, ?_, hh.deriv, ?_,
    (mass_third (realSector h.1 h.2.1) (radius_pos h hl)).deriv⟩
  · dsimp only
    rw [he, NLEDBTZParams.statRadius, turnRadius]
    ring
  · dsimp only
    rw [(radial_curvature_min h hl).1, he, show 1 + -(1 + w) = -w by ring]
    ring

open OuterCoalescence in
theorem lower_cross (h : p.IsMultiHorizonSector q) (hl : w < -1) :
    let rₑ := p.statRadius q w
    let a := deriv (deriv (p.massFn q)) rₑ
    let b := m₃ p q rₑ
    cross a b = 3 * rₑ * degeneracy w ∧
    E_geom p q w = a / 2 * (rₑ * degeneracy w) ^ 2 := by
  have hr := radius_pos h hl
  have hb := third_pos h.1 hr
  have hj : m₃ p q (p.statRadius q w) = thirdRadial p q (p.statRadius q w) := by
    rw [← third_eq h hr]
    exact (mass_third (realSector h.1 h.2.1) hr).deriv.symm
  dsimp only
  constructor
  · rw [cross, div_eq_iff hb.ne', hj, second_eq h hr, ← curvature_third_relation h hl]
    unfold degeneracy
    ring
  · rw [(radial_curvature_min h hl).1, E_geom, tempCoeffAT_sq p hl]
    unfold NLEDBTZParams.entropy degeneracy
    have := p.hκ
    have := p.hℓ
    have : w ≠ 0 := by linarith
    field_simp [pi_ne_zero]
    ring

/- Universal profile in units of rₑ d and the paper's E_geom.
The terms are equal at y = 3, giving a total of 18 E_geom. -/
open OuterCoalescence in
theorem uniform_profile (h : p.IsMultiHorizonSector q) (hl : w < -1) (y : ℝ) :
    let rₑ := p.statRadius q w
    let a := deriv (deriv (p.massFn q)) rₑ
    let b := m₃ p q rₑ
    gap23 a b (rₑ * degeneracy w * y) = E_geom p q w * (y ^ 2 + y ^ 3 / 3) := by
  have hb := third_pos h.1 (radius_pos h hl)
  obtain ⟨h1, h2⟩ := lower_cross h hl
  rw [cross, div_eq_iff hb.ne'] at h1
  dsimp only
  rw [h2, gap23]
  linear_combination -(p.statRadius q w * degeneracy w) ^ 2 * y ^ 3 / 18 * h1

open OuterCoalescence in
theorem crossover_scale (h : p.IsMultiHorizonSector q) (hl : w < -1) :
    let rₑ := p.statRadius q w
    let a := deriv (deriv (p.massFn q)) rₑ
    let b := m₃ p q rₑ
    gap23 a b (cross a b) = 18 * E_geom p q w := by
  dsimp only
  rw [(lower_cross h hl).1, show 3 * p.statRadius q w * degeneracy w =
    p.statRadius q w * degeneracy w * 3 by ring, uniform_profile h hl]
  ring

open OuterCoalescence

theorem quadratic_window (p : NLEDBTZParams) (q : ℝ) (hl : w < -1) :
    E_geom p q w / tempCoeffAT p 1 w ^ 2 =
      1 / 4 * p.entropy (p.statRadius q w) ^ 2 * degeneracy w ^ 2 := by
  have := tempCoeffAT_pos p one_pos hl
  unfold E_geom degeneracy
  rw [abs_of_neg (by linarith : 1 + w < 0)]
  field_simp
  ring

theorem quadratic_threshold (h : p.IsMultiHorizonSector q) (hl : w < -1) :
    let S := p.entropy (p.statRadius q w)
    let lo := tempCoeffAT p 1 w ^ 2
    let hi := E_geom p q w
    (hi = lo ↔ degeneracy w = 2 / S) ∧
    (lo < hi ↔ 2 / S < degeneracy w) ∧
    (hi ≤ lo ↔ degeneracy w ≤ 2 / S) := by
  intro S lo hi
  have hs : 0 < S := mul_pos (entropySlope_pos p) (radius_pos h hl)
  have hd : 0 ≤ degeneracy w := abs_nonneg _
  have hp : 0 < lo := pow_pos (tempCoeffAT_pos p one_pos hl) 2
  have hr : hi / lo = (degeneracy w * S / 2) ^ 2 := by
    unfold hi lo S
    rw [quadratic_window p q hl]
    ring
  have hn : 0 ≤ degeneracy w * S / 2 := by positivity
  have he : hi = lo ↔ degeneracy w = 2 / S := by
    rw [← div_eq_one_iff_eq hp.ne', hr, ← one_pow 2,
      pow_left_inj₀ hn zero_le_one (by decide), eq_div_iff hs.ne']
    constructor <;> intro e <;> linarith
  have ho : lo < hi ↔ 2 / S < degeneracy w := by
    rw [← one_lt_div hp, hr, ← one_pow 2, pow_lt_pow_iff_left₀ zero_le_one hn (by decide),
      div_lt_iff₀ hs]
    constructor <;> intro e <;> linarith
  exact ⟨he, ho, by simpa only [not_lt] using not_congr ho⟩

/-- Explicit closure point when the limiting entropy S is held fixed
and the extremal entropy is S (1 + d). -/
theorem closure_root {S : ℝ} (hs : 0 < S) (hd : 0 < d) :
    d = 2 / (S * (1 + d)) ↔ d = (√(1 + 8 / S) - 1) / 2 := by
  have hr := sq_sqrt (show 0 ≤ 1 + 8 / S by positivity)
  have he : d = (√(1 + 8 / S) - 1) / 2 ↔ 2 * d + 1 = √(1 + 8 / S) := by
    constructor <;> intro e <;> linarith
  rw [he, ← pow_left_inj₀ (by positivity) (sqrt_nonneg _) (by decide : 2 ≠ 0), hr,
    eq_div_iff (by positivity : S * (1 + d) ≠ 0)]
  field_simp
  constructor <;> intro e <;> linarith

theorem quadratic_overlap (p : NLEDBTZParams) (q : ℝ) (hl : w < -1) {F : ℝ} (hf : 0 < F) :
    (∃ D : ℝ, F * tempCoeffAT p 1 w ^ 2 < D ∧ D * F < E_geom p q w) ↔
      F ^ 2 < 1 / 4 * p.entropy (p.statRadius q w) ^ 2 * degeneracy w ^ 2 := by
  rw [separated_window (pow_pos (tempCoeffAT_pos p one_pos hl) 2) hf, quadratic_window p q hl]

/-- At fixed charge, the cubic coefficient at the minimum varies continuously. -/
theorem nearby_third (p : NLEDBTZParams) (q d : ℝ) :
    m₃ p q (p.statRadius q (-(1 + d))) = m₃ p q (turnRadius p q) / (1 + d) ^ 2 := by
  rw [show p.statRadius q (-(1 + d)) = turnRadius p q * (1 + d) by
    unfold NLEDBTZParams.statRadius turnRadius; ring]
  unfold m₃
  rw [mul_pow, ← mul_assoc p.γ, ← div_div]

/-- In mixed-model energy units require both the thermal and crossover
lower bounds. The limiting ratio is the same as for the pure cubic window. -/
theorem takeover_limit (hq : 0 < q / p.γ) :
    let t := turnRadius p q
    let b := m₃ p q t
    Tendsto (fun δ : ℝ =>
      geometric3 (b / (1 + δ) ^ 2) (t * (1 + δ)) /
        max (thermal3 p (b / (1 + δ) ^ 2)) (18 * E_geom p q (-(1 + δ))))
      (𝓝[>] 0) (𝓝 (8 / 27 * p.entropy t ^ 3)) := by
  intro t b
  have hb : 0 < b := third_pos hq (turn_pos hq)
  have hp : 0 < thermal3 p b := pow_pos (coeff_pos p hb) 3
  let f := fun δ : ℝ => geometric3 (b / (1 + δ) ^ 2) (t * (1 + δ)) /
    max (thermal3 p (b / (1 + δ) ^ 2)) (18 * (geometricScale p q * (1 + δ) * δ ^ 3))
  have hc : ContinuousAt f 0 := by
    have hz : max (thermal3 p (b / (1 + (0 : ℝ)) ^ 2))
        (18 * (geometricScale p q * (1 + 0) * 0 ^ 3)) ≠ 0 := by
      simpa [max_eq_left hp.le] using hp.ne'
    unfold f geometric3 energy thermal3 coeff root3
    fun_prop (disch := first | exact hz | norm_num)
  have he : f 0 = 8 / 27 * p.entropy t ^ 3 := by
    simp [f, max_eq_left hp.le, cubic_window p hb]
  rw [← he]
  apply (hc.continuousWithinAt (s := Ioi 0)).tendsto.congr'
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  rw [geometric_d p q (show 0 < δ from hδ)]

/-! ## Power-law cooling and 2+1 dimensional blackbody radiation -/

variable {D : ℝ → ℝ} {t L ν σ : ℝ}

theorem cubic_adiabaticity (hA : 0 < A) (hL : 0 < L) (hD : 0 < D t)
    (hd : HasDerivAt D (-L * D t ^ ν) t) :
    adiabaticityParam (temp A (D t)) (deriv (fun s => temp A (D s)) t) =
      L / (3 * π * A) * D t ^ (ν - 5 / 3) := by
  have he := adiabaticity_scaling hA (by norm_num : (0 : ℝ) < 4 / 3) hL hD hd
  dsimp only at he
  rw [show (4 / 3 : ℝ) / 2 = 2 / 3 by norm_num,
    show ν - 1 - 2 / 3 = ν - 5 / 3 by ring] at he
  unfold temp
  rw [he]
  ring

theorem marginal_exponents (ν : ℝ) :
    (ν - 1 - (1 : ℝ) / 2 = 0 ↔ ν = 3 / 2) ∧
    (ν - 1 - (2 : ℝ) / 3 = 0 ↔ ν = 5 / 3) ∧ (5 / 3 : ℝ) < 2 := by
  constructor
  · constructor <;> intro h <;> linarith
  · exact ⟨by constructor <;> intro h <;> linarith, by norm_num⟩

def blackbody (σ r T : ℝ) := σ * (2 * π * r) * T ^ 3
def epsilonBB (σ r A E : ℝ) := 2 * σ * r * A ^ 2 / 3 * root3 E

theorem blackbody_power (σ r A : ℝ) (hE : 0 ≤ E) :
    blackbody σ r (temp A E) = blackbody σ r A * E ^ 2 := by
  unfold blackbody temp
  rw [root_sq hE, mul_pow, ← pow_mul, Nat.mul_comm 2 3, pow_mul, root_cube hE]
  ring

theorem blackbody_adiabaticity (hA : 0 < A) (hσ : 0 < σ) (hr : 0 < r) (hD : 0 < D t)
    (hd : HasDerivAt D (-(blackbody σ r (temp A (D t)))) t) :
    adiabaticityParam (temp A (D t)) (deriv (fun s => temp A (D s)) t) =
      epsilonBB σ r A (D t) := by
  have hp : 0 < blackbody σ r A := by unfold blackbody; positivity
  have he : HasDerivAt D (-(blackbody σ r A) * D t ^ (2 : ℝ)) t := by
    rw [Real.rpow_two, neg_mul, ← blackbody_power σ r A hD.le]
    exact hd
  rw [cubic_adiabaticity hA hp hD he, show (2 : ℝ) - 5 / 3 = 1 / 3 by norm_num]
  unfold epsilonBB blackbody root3
  field_simp [pi_ne_zero]
  ring

theorem strict_adiabaticity (σ r A : ℝ) :
    Tendsto (epsilonBB σ r A) (𝓝[>] 0) (𝓝 0) := by
  have hc : Continuous (epsilonBB σ r A) := by
    unfold epsilonBB root3
    fun_prop (disch := norm_num)
  have hz : epsilonBB σ r A 0 = 0 := by norm_num [epsilonBB, root3, Real.zero_rpow]
  simpa only [hz] using (hc.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto

/-- Along any positive blackbody solution whose energy tends to zero. -/
theorem strict_along_solution (hA : 0 < A) (hσ : 0 < σ) (hr : 0 < r)
    (hD : Tendsto D atTop (𝓝[>] 0))
    (hd : ∀ᶠ s in atTop, HasDerivAt D (-(blackbody σ r (temp A (D s)))) s) :
    Tendsto (fun s => adiabaticityParam (temp A (D s)) (deriv (fun u => temp A (D u)) s))
      atTop (𝓝 0) := by
  apply ((strict_adiabaticity σ r A).comp hD).congr'
  filter_upwards [hd, hD.eventually self_mem_nhdsWithin] with s hs hp
    using (blackbody_adiabaticity hA hσ hr hp hs).symm

end HorizonKinematics.Future.TripleDegeneracyThermal
