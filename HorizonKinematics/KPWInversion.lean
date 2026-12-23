import HorizonKinematics.Basic

/-!
# KPW emission and horizon inversion (Section 2, Appendices A and B)

The stationary first law and the oriented pole prescription are physical inputs.
The inverse and entropy series are identities in ℝ[X] modulo powers of X, where
X represents emitted energy. No convergence assumption is needed for these identities.
All temperatures along emission paths are functions of *extracted* energy.
-/

namespace HorizonKinematics.KPWInversion

open Real Set Filter Topology Asymptotics
noncomputable section

/-! ## Painlevé coordinates and the neutral action -/

/-- Eqs. (2.1)–(2.3). Pullback of the radial metric away from its coordinate singularity. -/
theorem painleve_metric {f : ℝ} (hf : f ≠ 0) (h : f ≤ 1) (dτ dr : ℝ) :
    -f * (dτ - √(1 - f) / f * dr) ^ 2 + dr ^ 2 / f =
      -f * dτ ^ 2 + 2 * √(1 - f) * dτ * dr + dr ^ 2 := by
  field_simp
  linear_combination -(f ^ 2 * dr ^ 2) * Real.sq_sqrt (sub_nonneg.mpr h)

/-- Eq. (2.4). Both radial null slopes, including at the horizon. -/
theorem null_slopes {f : ℝ} (h : f ≤ 1) (v : ℝ) :
    -f + 2 * √(1 - f) * v + v ^ 2 = 0 ↔
      v = painleveSpeed f ∨ v = -1 - √(1 - f) := by
  rw [show -f + 2 * √(1 - f) * v + v ^ 2 =
      (v - painleveSpeed f) * (v - (-1 - √(1 - f))) by
        unfold painleveSpeed
        linear_combination -Real.sq_sqrt (sub_nonneg.mpr h)]
  simp only [mul_eq_zero, sub_eq_zero]

@[simp] theorem painleveSpeed_zero : painleveSpeed 0 = 0 := by simp [painleveSpeed]

/-- Eq. (2.4). The outgoing root has slope one half in the blackening variable. -/
theorem hasDerivAt_painleveSpeed : HasDerivAt painleveSpeed (1 / 2) 0 := by
  have hd := (((hasDerivAt_id' (0 : ℝ)).const_sub 1).sqrt (by norm_num)).const_sub 1
  norm_num [painleveSpeed] at hd ⊢
  exact hd

theorem painleveSpeed_horizon_deriv {f : ℝ → ℝ} {r df : ℝ}
    (hz : f r = 0) (hd : HasDerivAt f df r) :
    HasDerivAt (fun x => painleveSpeed (f x)) (1 / 2 * df) r := by
  have h : HasDerivAt painleveSpeed (1 / 2) (f r) := hz.symm ▸ hasDerivAt_painleveSpeed
  exact h.comp r hd

/-- Eq. (2.4). Differentiability suffices for the little-o remainder. -/
theorem painleveSpeed_expansion {f : ℝ → ℝ} {r df : ℝ}
    (hz : f r = 0) (hd : HasDerivAt f df r) :
    (fun x => painleveSpeed (f x) - 1 / 2 * df * (x - r)) =o[𝓝 r] (fun x => x - r) := by
  simpa only [hz, painleveSpeed_zero, sub_zero, smul_eq_mul, mul_comm (1 / 2 * df)]
    using hasDerivAt_iff_isLittleO.mp (painleveSpeed_horizon_deriv hz hd)

/-- FTC with the sign appropriate to extracted energy. -/
private theorem emission_integral {S K : ℝ → ℝ} {E : ℝ} (hE : 0 ≤ E)
    (hS : ∀ x ∈ Icc 0 E, HasDerivAt S (-(K x)) x)
    (hK : IntervalIntegrable K MeasureTheory.volume 0 E) :
    (∫ x in (0 : ℝ)..E, K x) = -(S E - S 0) := by
  have hd : ∀ x ∈ uIcc 0 E, HasDerivAt S (-(K x)) x := by
    rwa [uIcc_of_le hE]
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f' := fun x => -K x) hd hK.neg
  rw [intervalIntegral.integral_neg] at h
  rw [← h, neg_neg]

/-- Eqs. (2.9)–(2.11). The neutral first law integrated along the running horizon. -/
theorem neutral_integral {S TH : ℝ → ℝ} {E : ℝ} (hE : 0 ≤ E)
    (hS : ∀ x ∈ Icc 0 E, HasDerivAt S (-1 / TH x) x)
    (hT : ContinuousOn (fun x => 1 / TH x) (Icc 0 E)) :
    (∫ x in (0 : ℝ)..E, 1 / TH x) = -(S E - S 0) := by
  apply emission_integral hE _ (hT.intervalIntegrable_of_Icc hE)
  simpa only [neg_div] using hS

/-- Eq. (2.12). The imaginary action is minus half the entropy change. -/
theorem neutral_action {S TH : ℝ → ℝ} {E : ℝ} (hE : 0 ≤ E)
    (hS : ∀ x ∈ Icc 0 E, HasDerivAt S (-1 / TH x) x)
    (hT : ContinuousOn (fun x => 1 / TH x) (Icc 0 E)) :
    1 / 2 * (∫ x in (0 : ℝ)..E, 1 / TH x) = -(1 / 2) * (S E - S 0) := by
  rw [neutral_integral hE hS hT]
  ring

theorem kpw_exponent {imI ΔS : ℝ} (h : imI = -(1 / 2) * ΔS) :
    Real.exp (-2 * imI) = Real.exp ΔS := by rw [h]; congr 1; ring

/-! ## Horizon derivatives and the affine family -/

/-- Eqs. (2.5)–(2.6), (2.13)–(2.14). Mass conservation on the chosen branch. -/
theorem neutralShift_iff (m : ℝ → ℝ) (r M E y : ℝ) (h : m r = M) :
    neutralShift m r y = E ↔ m (r + y) = M - E := by
  rw [neutralShift, h]
  constructor <;> intro he <;> linarith

/-- Eq. (2.15). The minus sign comes from measuring emitted mass. -/
theorem neutralShift_deriv {m : ℝ → ℝ} {r m₁ : ℝ} (h : HasDerivAt m m₁ r) :
    HasDerivAt (neutralShift m r) (-m₁) 0 := by
  have hd : HasDerivAt m m₁ (r + 0) := by simpa
  simpa only [mul_one] using
    (hd.comp 0 ((hasDerivAt_id' (0 : ℝ)).const_add r)).const_sub (m r)

/-- Eq. (A.7). Differentiate the identity f(r,m(r)) = 0 on a local horizon branch.
The two entries of the differential are the radial and mass partials. -/
theorem implicit_horizon_deriv {f : ℝ × ℝ → ℝ} {m : ℝ → ℝ}
    {r m₁ fr fM : ℝ} {D : (ℝ × ℝ) →L[ℝ] ℝ}
    (hf : HasFDerivAt f D (r, m r)) (hD : ∀ u v, D (u, v) = fr * u + fM * v)
    (hm : HasDerivAt m m₁ r) (hz : ∀ᶠ x in 𝓝 r, f (x, m x) = 0) (hne : fM ≠ 0) :
    m₁ = -fr / fM := by
  have h0 : HasDerivAt (fun x => f (x, m x)) 0 r :=
    (hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq hz
  have h := (hf.comp_hasDerivAt r ((hasDerivAt_id' r).prod hm)).unique h0
  rw [hD] at h
  apply (eq_div_iff hne).mpr
  linarith

/-- Eq. (A.7). Combine the implicit derivative with the geometric temperature. -/
theorem implicit_entropy_deriv {fr fM m₁ S₁ : ℝ} (hr : fr ≠ 0) (hM : fM ≠ 0)
    (hm : m₁ = -fr / fM) (hlaw : m₁ = hawkingTemp fr * S₁) :
    S₁ = -(4 * π) / fM := by
  rw [hm, hawkingTemp] at hlaw
  apply mul_left_cancel₀ (show fr / (4 * π) ≠ 0 by exact div_ne_zero hr (by positivity))
  rw [← hlaw]
  field_simp [Real.pi_ne_zero]
  ring

/-- Eq. (2.18). Radial derivative of the Einstein area entropy. -/
theorem area_entropy_deriv (vol G : ℝ) (D : ℕ) (r : ℝ) :
    HasDerivAt (einsteinAreaEntropy vol G D)
      (vol / (4 * G) * (↑(D - 2) * r ^ (D - 2 - 1))) r :=
  (hasDerivAt_pow (D - 2) r).const_mul _

/-- Eq. (2.20). The emitted mass changes the entire profile by a constant. -/
theorem affine_shift (c : ℝ) (m : ℝ → ℝ) (M E r : ℝ) :
    affineBlackening c m (M - E) r = affineBlackening c m M r + c * E := by
  unfold affineBlackening
  ring

theorem affine_radial_deriv {m : ℝ → ℝ} {m₁ r : ℝ} (c M : ℝ) (hm : HasDerivAt m m₁ r) :
    HasDerivAt (affineBlackening c m M) (c * m₁) r :=
  (hm.sub_const M).const_mul c

/-- Eq. (A.8). Nonzero mass slope and the first law force a constant entropy slope. -/
theorem affine_entropy_slope {m₁ S₁ T c : ℝ} (hm : m₁ ≠ 0)
    (ht : T = c * m₁ / (4 * π)) (hlaw : m₁ = T * S₁) :
    S₁ = 4 * π / c := by
  have hc : c ≠ 0 := by
    rintro rfl
    simp [ht, hm] at hlaw
  rw [ht, div_mul_eq_mul_div, eq_div_iff (by positivity : 4 * π ≠ 0)] at hlaw
  apply (eq_div_iff hc).mpr
  apply mul_left_cancel₀ hm
  linear_combination -hlaw

/-- Eq. (A.8) on a whole interval of the simple branch. -/
theorem affine_entropy_difference {S m : ℝ → ℝ} {c r₁ r₂ : ℝ} (hr : r₁ ≤ r₂)
    (hS : ContinuousOn S (Icc r₁ r₂))
    (h : ∀ r ∈ Ioo r₁ r₂, ∃ u v : ℝ, HasDerivAt m u r ∧ HasDerivAt S v r ∧
      u ≠ 0 ∧ u = hawkingTemp (c * u) * v) :
    S r₂ - S r₁ = 4 * π / c * (r₂ - r₁) := by
  rcases hr.eq_or_lt with rfl | hlt
  · simp
  have hd : ∀ r ∈ Ioo r₁ r₂, HasDerivAt S (4 * π / c) r := by
    intro r hr
    obtain ⟨u, v, _, hv, hu, hlaw⟩ := h r hr
    rwa [← affine_entropy_slope hu (c := c) rfl hlaw]
  obtain ⟨_, _, he⟩ := exists_hasDerivAt_eq_slope S (fun _ => 4 * π / c) hlt hS hd
  exact (eq_div_iff (sub_ne_zero.mpr hlt.ne')).mp he |>.symm

/-! ## Lagrange–Bürmann coefficients and exact truncated composition -/

/-- Eq. (A.5), with mᵢ the i-th radial derivative (no factorial included). -/
def lbCoeff1 (m₁ : ℝ) := -1 / m₁
def lbCoeff2 (m₁ m₂ : ℝ) := -m₂ / (2 * m₁ ^ 3)
def lbCoeff3 (m₁ m₂ m₃ : ℝ) := (m₁ * m₃ - 3 * m₂ ^ 2) / (6 * m₁ ^ 5)
def lbCoeff4 (m₁ m₂ m₃ m₄ : ℝ) :=
  (10 * m₁ * m₂ * m₃ - m₁ ^ 2 * m₄ - 15 * m₂ ^ 3) / (24 * m₁ ^ 7)

/-- Eq. (A.6), for an arbitrary radial entropy. -/
def entropyCoeff1 (m₁ S₁ : ℝ) := -S₁ / m₁
def entropyCoeff2 (m₁ m₂ S₁ S₂ : ℝ) := (m₁ * S₂ - m₂ * S₁) / (2 * m₁ ^ 3)
def entropyCoeff3 (m₁ m₂ m₃ S₁ S₂ S₃ : ℝ) :=
  lbCoeff3 m₁ m₂ m₃ * S₁ + m₂ * S₂ / (2 * m₁ ^ 4) - S₃ / (6 * m₁ ^ 3)

section Polynomials
open Polynomial

/-- The inverse displacement through order three. -/
def inverseCubic (u v w : ℝ) : ℝ[X] :=
  C (lbCoeff1 u) * X + C (lbCoeff2 u v) * X ^ 2 + C (lbCoeff3 u v w) * X ^ 3

/-- The inverse displacement through order four. -/
def inverseQuartic (u v w z : ℝ) : ℝ[X] :=
  inverseCubic u v w + C (lbCoeff4 u v w z) * X ^ 4

/-- Eq. (A.5). Substitution into the negative mass increment. -/
def massSubstitution (u v w z : ℝ) : ℝ[X] :=
  let y := inverseQuartic u v w z;
  -(C u * y + C (v / 2) * y ^ 2 + C (w / 6) * y ^ 3 + C (z / 24) * y ^ 4)

set_option maxHeartbeats 800000 in
/-- Eqs. (2.16), (A.4)–(A.5). The coefficient of X is one and the coefficients
of 1, X², X³ and X⁴ vanish. Expand the finite Cauchy products coefficientwise. -/
theorem inverse_coefficients (u v w z : ℝ) (hu : u ≠ 0) (n : ℕ) (hn : n < 5) :
    (massSubstitution u v w z).coeff n = if n = 1 then 1 else 0 := by
  unfold massSubstitution
  dsimp only
  generalize hy : inverseQuartic u v w z = y
  rw [pow_succ y 3, pow_succ y 2, sq y]
  simp only [coeff_neg, coeff_sub, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X]
  interval_cases n <;>
    simp only [coeff_mul, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero,
      Finset.sum_singleton, Nat.reduceAdd] <;>
    norm_num [← hy, inverseQuartic, inverseCubic, coeff_X, coeff_X_pow, coeff_C_mul,
      lbCoeff1, lbCoeff2, lbCoeff3, lbCoeff4] <;> field_simp <;> ring

/-- Eq. (2.16). Exact reversion in the polynomial ring modulo X⁵. -/
theorem inverse_mod_X_five (u v w z : ℝ) (hu : u ≠ 0) :
    X ^ 5 ∣ massSubstitution u v w z - X := by
  rw [X_pow_dvd_iff]
  intro n hn
  simp only [coeff_sub, inverse_coefficients u v w z hu n hn, coeff_X, eq_comm (a := n), sub_self]

set_option maxHeartbeats 500000 in
/-- Eqs. (2.17), (A.6). Composition with the entropy Taylor polynomial modulo X⁴. -/
theorem entropy_mod_X_four (u v w p q s : ℝ) (hu : u ≠ 0) :
    let y := inverseCubic u v w
    X ^ 4 ∣ (C p * y + C (q / 2) * y ^ 2 + C (s / 6) * y ^ 3) -
      (C (entropyCoeff1 u p) * X + C (entropyCoeff2 u v p q) * X ^ 2 +
        C (entropyCoeff3 u v w p q s) * X ^ 3) := by
  dsimp only
  rw [X_pow_dvd_iff]
  intro n hn
  generalize hy : inverseCubic u v w = y
  rw [pow_succ y 2, sq y]
  simp only [coeff_neg, coeff_sub, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X]
  interval_cases n <;>
    simp only [coeff_mul, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero,
      Finset.sum_singleton, Nat.reduceAdd] <;>
    norm_num [← hy, inverseCubic, coeff_X, coeff_X_pow, coeff_C_mul,
      entropyCoeff1, entropyCoeff2, entropyCoeff3, lbCoeff1, lbCoeff2, lbCoeff3] <;> field_simp <;> ring

/-- Eq. (A.8). For a linear entropy increment, the scaling law holds at every
order of any polynomial truncation of the displacement. -/
theorem affine_entropy_coeff (c : ℝ) (y : ℝ[X]) (n : ℕ) :
    (C (4 * π / c) * y).coeff n = 4 * π / c * y.coeff n :=
  coeff_C_mul _

end Polynomials

/-- Eq. (2.21). The first two coefficients expressed using derivatives of f₀. -/
theorem affine_inverse_coefficients {c u v fr frr : ℝ} (hc : c ≠ 0) (hu : u ≠ 0)
    (h₁ : fr = c * u) (h₂ : frr = c * v) :
    lbCoeff1 u = -c / fr ∧ lbCoeff2 u v = -(c ^ 2 * frr) / (2 * fr ^ 3) := by
  rw [h₁, h₂, lbCoeff1, lbCoeff2]
  constructor <;> field_simp
  ring

/-- Eq. (A.8). With affine entropy, composition scales each displacement coefficient. -/
theorem affine_entropy_coefficients (c u v w : ℝ) :
    entropyCoeff1 u (4 * π / c) = 4 * π / c * lbCoeff1 u ∧
    entropyCoeff2 u v (4 * π / c) 0 = 4 * π / c * lbCoeff2 u v ∧
    entropyCoeff3 u v w (4 * π / c) 0 0 = 4 * π / c * lbCoeff3 u v w := by
  simp only [entropyCoeff1, entropyCoeff2, entropyCoeff3, lbCoeff1, lbCoeff2,
    mul_zero, zero_div, add_zero, sub_zero]
  refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> ring

/-! ## Thermal limit and suppression -/

/-- Eq. (2.22). The linear term uses just the first law at the initial horizon. -/
theorem thermal_linear {u p T : ℝ} (hu : u ≠ 0) (hp : p = u / T) :
    entropyCoeff1 u p = -1 / T := by
  rw [entropyCoeff1, hp, neg_div, neg_div, div_right_comm, div_self hu]

/-- Eqs. (2.22)–(2.23). Differentiate the *local* radial first law
S' = m'/T to determine S''. Here m' and S' denote functions on the branch. -/
theorem thermal_coefficients {m' S' T : ℝ → ℝ} {r m₂ CQ : ℝ}
    (hm : m' r ≠ 0) (ht : T r ≠ 0) (hc : CQ ≠ 0)
    (hlaw : ∀ᶠ x in 𝓝 r, S' x = m' x / T x)
    (hdm : HasDerivAt m' m₂ r) (hdT : HasDerivAt T (m' r / CQ) r) :
    entropyCoeff1 (m' r) (S' r) = -1 / T r ∧
    entropyCoeff2 (m' r) m₂ (S' r) (deriv S' r) = -1 / (2 * CQ * T r ^ 2) := by
  have hS := (hdm.div hdT ht).congr_of_eventuallyEq (f₁ := S') hlaw
  refine ⟨thermal_linear hm hlaw.self_of_nhds, ?_⟩
  rw [entropyCoeff2, hS.deriv, hlaw.self_of_nhds]
  field_simp
  ring

/-- Eq. (2.23). Positive heat capacity along the path implies strict cooling. -/
theorem cooling_of_positive_capacity {T CQ : ℝ → ℝ} {E : ℝ}
    (ht : ContinuousOn T (Icc 0 E))
    (hd : ∀ x ∈ Ioo 0 E, HasDerivAt T (-1 / CQ x) x)
    (hc : ∀ x ∈ Ioo 0 E, 0 < CQ x) :
    StrictAntiOn T (Icc 0 E) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc 0 E) ht
  rw [interior_Icc]
  intro x hx
  rw [(hd x hx).deriv, neg_div]
  exact neg_neg_of_pos (one_div_pos.mpr (hc x hx))

/-- Eq. (2.23). The mean value point lies strictly after the start of emission.
Strict cooling already suffices, even without continuity of T. -/
theorem suppression_strict {S T : ℝ → ℝ} {E : ℝ} (hE : 0 < E)
    (hs : ContinuousOn S (Icc 0 E))
    (hd : ∀ x ∈ Ioo 0 E, HasDerivAt S (-1 / T x) x)
    (hp : ∀ x ∈ Icc 0 E, 0 < T x) (ha : StrictAntiOn T (Icc 0 E)) :
    S E - S 0 < -E / T 0 := by
  obtain ⟨x, hx, he⟩ := exists_hasDerivAt_eq_slope S (fun t => -1 / T t) hE hs hd
  have hx' := Ioo_subset_Icc_self hx
  have hdrop := ha (left_mem_Icc.mpr hE.le) hx' hx.1
  have hlt := neg_lt_neg (one_div_lt_one_div_of_lt (hp x hx') hdrop)
  rw [← neg_div, he, sub_zero] at hlt
  convert (div_lt_iff₀ hE).mp hlt using 1
  ring

/-- The non-strict version includes the channel of zero length. -/
theorem suppression {S T : ℝ → ℝ} {E : ℝ} (hE : 0 ≤ E)
    (hs : ContinuousOn S (Icc 0 E))
    (hd : ∀ x ∈ Ioo 0 E, HasDerivAt S (-1 / T x) x)
    (hp : ∀ x ∈ Icc 0 E, 0 < T x) (ha : StrictAntiOn T (Icc 0 E)) :
    S E - S 0 ≤ -E / T 0 := by
  rcases hE.eq_or_lt with rfl | h
  · simp
  exact (suppression_strict h hs hd hp ha).le

/-! ## Charged emission -/

/-- Eqs. (2.24)–(2.26). Pull back the stationary entropy differential
(dM - Φ dQ)/T along the emission path. -/
theorem charged_path_deriv {S : ℝ × ℝ → ℝ} {D : (ℝ × ℝ) →L[ℝ] ℝ}
    {M Q x η Φ T : ℝ} {q : ℝ → ℝ}
    (hs : HasFDerivAt S D (M - x, Q - q x))
    (hlaw : ∀ u v, D (u, v) = (u - Φ * v) / T) (hq : HasDerivAt q η x) :
    HasDerivAt (fun t => S (M - t, Q - q t)) (-(1 - Φ * η) / T) x := by
  have hp := ((hasDerivAt_id' x).const_sub M).prod (hq.const_sub Q)
  convert hs.comp_hasDerivAt x hp using 1
  rw [hlaw]
  ring

/-- Eqs. (2.24)–(2.28). The integral depends only on the two endpoint states.
An integrable kernel suffices, in particular a continuous one on the segment. -/
theorem charged_action {S : ℝ → ℝ → ℝ} {q q' Φ T : ℝ → ℝ} {M Q E : ℝ}
    (hE : 0 ≤ E) (hq : q 0 = 0)
    (hlaw : ∀ x ∈ Icc 0 E, HasDerivAt (fun t => S (M - t) (Q - q t))
      (-(1 - Φ x * q' x) / T x) x)
    (hi : IntervalIntegrable (fun x => (1 - Φ x * q' x) / T x) MeasureTheory.volume 0 E) :
    1 / 2 * (∫ x in (0 : ℝ)..E, (1 - Φ x * q' x) / T x) =
      -(1 / 2) * (S (M - E) (Q - q E) - S M Q) := by
  simp only [neg_div] at hlaw
  rw [emission_integral hE hlaw hi, hq, sub_zero, sub_zero]
  ring

/-- Eq. (2.29). Positive horizon-energy flux at positive temperature lowers entropy. -/
theorem charged_entropy_drop {S T Φ q' : ℝ → ℝ} {E : ℝ} (hE : 0 < E)
    (hc : ContinuousOn S (Icc 0 E))
    (hd : ∀ x ∈ Ioo 0 E, HasDerivAt S (-(1 - Φ x * q' x) / T x) x)
    (hp : ∀ x ∈ Ioo 0 E, 0 < 1 - Φ x * q' x ∧ 0 < T x) : S E < S 0 := by
  have ha : StrictAntiOn S (Icc 0 E) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc 0 E) hc
    rw [interior_Icc]
    intro x hx
    rw [(hd x hx).deriv]
    exact div_neg_of_neg_of_pos (neg_neg_of_pos (hp x hx).1) (hp x hx).2
  exact ha (left_mem_Icc.mpr hE.le) (right_mem_Icc.mpr hE.le) hE

/-- Eqs. (2.30)–(2.31), (A.9). The inversion is at fixed *final* charge. -/
theorem chargedShift_iff (m : ℝ → ℝ → ℝ) (r₀ M Q Qem E Δr : ℝ) :
    chargedShift m r₀ Q Qem Δr = shiftedEnergy m r₀ M Q Qem E ↔
      m (r₀ + Δr) (Q - Qem) = M - E := by
  unfold chargedShift shiftedEnergy
  constructor <;> intro h <;> linarith

/-- Eqs. (A.9)–(A.11). Apply the neutral inversion at the shifted charge. -/
theorem chargedShift_neutral (m : ℝ → ℝ → ℝ) (r Q q : ℝ) :
    chargedShift m r Q q = neutralShift (fun x => m x (Q - q)) r := rfl

/-- Eq. (2.32). Scale the emitted pair (E,q) by t and differentiate the moving
horizon constraint at t = 0. This gives the first variation in any direction. -/
theorem charged_displacement {f : ℝ × ℝ × ℝ → ℝ} {R : ℝ → ℝ}
    {D : (ℝ × ℝ × ℝ) →L[ℝ] ℝ} {M Q E q fr fM fQ dR : ℝ}
    (hf : HasFDerivAt f D (R 0, M, Q))
    (hD : ∀ u v w, D (u, v, w) = fr * u + fM * v + fQ * w)
    (hr : fr ≠ 0) (hR : HasDerivAt R dR 0)
    (hz : ∀ᶠ t in 𝓝 0, f (R t, M - t * E, Q - t * q) = 0) :
    dR = (fM * E + fQ * q) / fr := by
  have h₁ := ((hasDerivAt_id' (0 : ℝ)).mul_const E).const_sub M
  have h₂ := ((hasDerivAt_id' (0 : ℝ)).mul_const q).const_sub Q
  have hf' : HasFDerivAt f D (R 0, M - 0 * E, Q - 0 * q) := by simpa
  have h0 : HasDerivAt (fun t => f (R t, M - t * E, Q - t * q)) 0 0 :=
    (hasDerivAt_const 0 (0 : ℝ)).congr_of_eventuallyEq hz
  have he := (hf'.comp_hasDerivAt 0 (hR.prod (h₁.prod h₂))).unique h0
  rw [hD] at he
  apply (eq_div_iff hr).mpr
  linear_combination he

/-- Eq. (A.12). Evaluate dm = T dS + Φ dQ on both coordinate vectors.
The charge derivative here holds radius fixed. -/
theorem charged_first_law {m S : ℝ × ℝ → ℝ} {r Q T Φ : ℝ}
    {Dm DS : (ℝ × ℝ) →L[ℝ] ℝ}
    (hm : HasFDerivAt m Dm (r, Q)) (hs : HasFDerivAt S DS (r, Q))
    (ht : T ≠ 0) (hlaw : ∀ u v, Dm (u, v) = T * DS (u, v) + Φ * v) :
    deriv (fun x => S (x, Q)) r = deriv (fun x => m (x, Q)) r / T ∧
    deriv (fun x => S (r, x)) Q = (deriv (fun x => m (r, x)) Q - Φ) / T := by
  have dr := (hasDerivAt_id' r).prod (hasDerivAt_const r Q)
  have dq := (hasDerivAt_const Q r).prod (hasDerivAt_id' Q)
  have sr := (hs.comp_hasDerivAt r dr).deriv
  have mr := (hm.comp_hasDerivAt r dr).deriv
  have sq' := (hs.comp_hasDerivAt Q dq).deriv
  have mq := (hm.comp_hasDerivAt Q dq).deriv
  simp only [Function.comp_def] at sr mr sq' mq
  rw [sr, mr, sq', mq, hlaw, hlaw]
  constructor <;> field_simp

/-! ### Second variation of the charged channel -/

/-- A second-order Peano remainder. Only the first derivative must be available
on a neighborhood. Its derivative is required just at the expansion point. -/
private theorem quadratic_remainder {F G : ℝ → ℝ} {a b : ℝ}
    (hF : ∀ᶠ t in 𝓝 0, HasDerivAt F (G t) t) (ha : G 0 = a)
    (hG : HasDerivAt G b 0) :
    (fun t => F t - F 0 - a * t - b / 2 * t ^ 2) =o[𝓝[≠] 0] (fun t => t ^ 2) := by
  let R := fun t => F t - F 0 - a * t - b / 2 * t ^ 2
  let D := fun t => G t - a - b * t
  have hR : ∀ᶠ t in 𝓝 0, HasDerivAt R (D t) t := by
    filter_upwards [hF] with t ht
    have h := ((ht.sub_const (F 0)).sub ((hasDerivAt_id' t).const_mul a)).sub
      ((hasDerivAt_pow 2 t).const_mul (b / 2))
    convert h using 1
    dsimp [D]
    norm_num
    ring
  have hD : HasDerivAt D 0 0 := by
    simpa [D] using (hG.sub_const a).sub ((hasDerivAt_id' (0 : ℝ)).const_mul b)
  have hd : Tendsto (fun t => D t / (2 * t)) (𝓝[≠] 0) (𝓝 0) := by
    have he := (hasDerivAt_iff_tendsto_slope.mp hD).div_const 2
    have hz : D 0 = 0 := by simp [D, ha]
    simpa only [slope_def_field, hz, sub_zero, zero_div, div_div, mul_comm (2 : ℝ)] using he
  have hn : ∀ᶠ t : ℝ in 𝓝[≠] 0, t ≠ 0 := self_mem_nhdsWithin
  apply (isLittleO_iff_tendsto' (hn.mono fun t ht h => (pow_ne_zero 2 ht h).elim)).mpr
  apply HasDerivAt.lhopital_zero_nhds' (f := R) (f' := D) (g' := fun t => 2 * t)
    (hR.filter_mono nhdsWithin_le_nhds) _ _ _ _ hd
  · exact Eventually.of_forall fun t => by simpa using hasDerivAt_pow 2 t
  · exact hn.mono fun t ht => mul_ne_zero two_ne_zero ht
  · have hr : R 0 = 0 := by simp [R]
    simpa only [hr] using
      (hR.self_of_nhds.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ)))
  · simpa using (continuousAt_id.pow 2 :
      ContinuousAt (fun t : ℝ => t ^ 2) 0).continuousWithinAt (s := {0}ᶜ) |>.tendsto

/-- Eq. (2.33). The Hessian in the direction (-E,-q) has a positive mixed term. -/
theorem charged_hessian (E q T Φ SMM SMQ SQQ : ℝ) :
    1 / T * (-E) + (-Φ / T) * (-q) +
      (SMM * (-E) ^ 2 + 2 * SMQ * (-E) * (-q) + SQQ * (-q) ^ 2) / 2 =
    -(E - Φ * q) / T + (SMM * E ^ 2 + 2 * SMQ * E * q + SQQ * q ^ 2) / 2 := by
  ring

/-- Eq. (2.33). Move along (M - t E, Q - q(t)). The maps A and B are the
two rows of the entropy Hessian at the starting state. The last term is due
solely to profile curvature ξ = q''(0). Take E = 1 for the energy parameter,
or q(t) = t η for the straight channel in direction (E,η). -/
theorem charged_profile_expansion
    {S SM SQ : ℝ × ℝ → ℝ} {D : ℝ × ℝ → (ℝ × ℝ) →L[ℝ] ℝ}
    {A B : (ℝ × ℝ) →L[ℝ] ℝ} {q q' : ℝ → ℝ}
    {M Q E η ξ T Φ SMM SMQ SQQ : ℝ}
    (hs : ∀ᶠ p in 𝓝 (M, Q), HasFDerivAt S (D p) p)
    (hD : ∀ p u v, D p (u, v) = SM p * u + SQ p * v)
    (hm : SM (M, Q) = 1 / T) (he : SQ (M, Q) = -Φ / T)
    (hM : HasFDerivAt SM A (M, Q)) (hQ : HasFDerivAt SQ B (M, Q))
    (hA : ∀ u v, A (u, v) = SMM * u + SMQ * v)
    (hB : ∀ u v, B (u, v) = SMQ * u + SQQ * v)
    (hq : q 0 = 0) (hη : q' 0 = η) (hdq : ∀ᶠ t in 𝓝 0, HasDerivAt q (q' t) t)
    (hξ : HasDerivAt q' ξ 0) :
    (fun t => S (M - t * E, Q - q t) - S (M, Q) - (-(E - Φ * η) / T) * t -
      ((SMM * E ^ 2 + 2 * SMQ * E * η + SQQ * η ^ 2) / 2 * t ^ 2 +
        Φ / (2 * T) * ξ * t ^ 2)) =o[𝓝[≠] 0] (fun t => t ^ 2) := by
  let P := fun t => (M - t * E, Q - q t)
  let G := fun t => SM (P t) * (-E) + SQ (P t) * (-q' t)
  have hP : ∀ᶠ t in 𝓝 0, HasDerivAt P (-E, -q' t) t := by
    filter_upwards [hdq] with t ht
    simpa only [one_mul] using
      (((hasDerivAt_id' t).mul_const E).const_sub M).prod (ht.const_sub Q)
  have h0 : P 0 = (M, Q) := by simp [P, hq]
  have hp := hP.self_of_nhds
  have ht : Tendsto P (𝓝 0) (𝓝 (M, Q)) := h0 ▸ hp.continuousAt
  have hF : ∀ᶠ t in 𝓝 0, HasDerivAt (S ∘ P) (G t) t := by
    filter_upwards [hP, ht.eventually hs] with t hpt hst
    simpa only [hD] using hst.comp_hasDerivAt t hpt
  have hG0 : G 0 = -(E - Φ * η) / T := by
    dsimp only [G]
    rw [h0, hm, he, hη]
    ring
  rw [← h0] at hM hQ
  have hG := ((hM.comp_hasDerivAt 0 hp).mul_const (-E)).add
    ((hQ.comp_hasDerivAt 0 hp).mul hξ.neg)
  have h := quadratic_remainder hF hG0 hG
  simp only [Function.comp_apply, h0, he, hη, hA, hB] at h
  refine h.congr' (Eventually.of_forall fun t => ?_) (Eventually.of_forall fun _ => rfl)
  dsimp [P]
  ring

/-! ## Regular gauge and the Hamilton–Jacobi equation -/

/-- Eq. (B.1). The radial part from the change of time is canceled by dΛ. -/
theorem regular_gauge (At f dτ dr : ℝ) :
    At * (dτ - √(1 - f) / f * dr) + (At * √(1 - f) / f) * dr = At * dτ := by
  ring

/-- Eq. (B.1). Gauge invariance of each component of the kinetic covector. -/
theorem kinetic_momentum_invariant (dI e A dΛ : ℝ) :
    dI + e * dΛ - e * (A + dΛ) = dI - e * A := by ring

/-- Eqs. (B.2)–(B.3). Factor the quadratic before dividing by either slope.
This also covers zero kinetic energy, where the two roots coincide. -/
theorem hamilton_jacobi_roots {f : ℝ} (h₀ : 0 < f) (h₁ : f < 1) (ε e Φ p : ℝ) :
    f * p ^ 2 - 2 * √(1 - f) * (ε - e * Φ) * p - (ε - e * Φ) ^ 2 = 0 ↔
      p = (ε - e * Φ) / painleveSpeed f ∨ p = -(ε - e * Φ) / (1 + √(1 - f)) := by
  have hs := Real.sq_sqrt (sub_nonneg.mpr h₁.le)
  have hout : painleveSpeed f ≠ 0 := by
    unfold painleveSpeed
    intro h
    rw [← sub_eq_zero.mp h] at hs
    linarith
  have hin : 1 + √(1 - f) ≠ 0 := by positivity
  have factor : f * p ^ 2 - 2 * √(1 - f) * (ε - e * Φ) * p - (ε - e * Φ) ^ 2 =
      (p * painleveSpeed f - (ε - e * Φ)) * (p * (1 + √(1 - f)) - -(ε - e * Φ)) := by
    unfold painleveSpeed
    linear_combination p ^ 2 * hs
  rw [factor, mul_eq_zero, sub_eq_zero, sub_eq_zero, eq_div_iff hout, eq_div_iff hin]

/-- Eq. (B.3). Outgoing canonical radial momentum in the regular gauge. -/
theorem hamilton_jacobi_outgoing {f : ℝ} (h₀ : 0 < f) (h₁ : f < 1) (ε e Φ : ℝ) :
    let p := (ε - e * Φ) / painleveSpeed f
    f * p ^ 2 - 2 * √(1 - f) * (ε - e * Φ) * p - (ε - e * Φ) ^ 2 = 0 :=
  (hamilton_jacobi_roots h₀ h₁ ε e Φ _).mpr (Or.inl rfl)

/-- Eq. (B.4). Fixed-background variation of the outgoing root. -/
theorem outgoing_increment (f ε e Φ dε de : ℝ) :
    ((ε + dε) - (e + de) * Φ) / painleveSpeed f - (ε - e * Φ) / painleveSpeed f =
      (dε - Φ * de) / painleveSpeed f := by ring

/-- Eq. (B.6). At a simple horizon the linear coefficient is 2π T_H. -/
theorem horizon_speed_slope {f : ℝ → ℝ} {r df : ℝ}
    (hz : f r = 0) (hd : HasDerivAt f df r) :
    HasDerivAt (fun x => painleveSpeed (f x)) (2 * π * hawkingTemp df) r := by
  rw [show 2 * π * hawkingTemp df = 1 / 2 * df by
    unfold hawkingTemp
    field_simp [Real.pi_ne_zero]
    ring]
  exact painleveSpeed_horizon_deriv hz hd

/-- Eqs. (B.5)–(B.6). The coefficient of the moving pole as a punctured limit.
Continuity of the potential is enough, even at the threshold 1 - Φ η = 0. -/
theorem pole_residue {f Φ : ℝ → ℝ} {r df : ℝ} (η : ℝ)
    (hz : f r = 0) (hd : HasDerivAt f df r) (hs : df ≠ 0) (hc : ContinuousAt Φ r) :
    Tendsto (fun x => (x - r) * ((1 - Φ x * η) / painleveSpeed (f x)))
      (𝓝[≠] r) (𝓝 ((1 - Φ r * η) / (2 * π * hawkingTemp df))) := by
  have hv := hasDerivAt_iff_tendsto_slope.mp (horizon_speed_slope hz hd)
  have hn : 2 * π * hawkingTemp df ≠ 0 := by
    unfold hawkingTemp
    exact mul_ne_zero (by positivity) (div_ne_zero hs (by positivity))
  have ht : ContinuousAt (fun x => 1 - Φ x * η) r :=
    continuousAt_const.sub (hc.mul continuousAt_const)
  have hnum := ht.tendsto.mono_left (nhdsWithin_le_nhds (s := {r}ᶜ))
  refine (hnum.div hv hn).congr (fun x => ?_)
  change (1 - Φ x * η) / slope (fun y => painleveSpeed (f y)) r x = _
  simp only [slope_def_field, hz, painleveSpeed_zero, sub_zero, div_div_eq_mul_div]
  ring

/-- Eqs. (2.9), (B.7). Apply the oriented weight π to the pole coefficient.
The running increments have dM/dE = -1 and dQ/dE = -η. -/
theorem pole_factor (T Φ η : ℝ) :
    π * ((1 - Φ * η) / (2 * π * T)) = -((-1) - Φ * (-η)) / (2 * T) := by
  by_cases h : T = 0
  · simp [h]
  field_simp [Real.pi_ne_zero]
  ring

end
end HorizonKinematics.KPWInversion

