import HorizonKinematics.Basic
import HorizonKinematics.NLEDBTZ

/-! Exterior scalar waves and instantaneous flux selection. The scalar mass
parameter s is signed mass squared. M in the metric is the integration
constant, whereas the trajectory uses physical mass and charge. -/

noncomputable section
namespace HorizonKinematics.Future.ExteriorScattering

open Real Filter Set NLEDBTZParams NLEDBTZ
open scoped Topology ComplexConjugate

section Radial

variable {f : ℝ → ℝ} {R : ℝ → ℂ} {r : ℝ}

def effective (f : ℝ → ℝ) (m s r : ℝ) : ℝ :=
  f r * (m^2 / r^2 + s + deriv f r / (2*r) - f r / (4*r^2))

def tortoise (f : ℝ → ℝ) (u : ℝ → ℂ) (r : ℝ) : ℂ :=
  (f r : ℂ) * deriv u r

def rescale (R : ℝ → ℂ) (r : ℝ) : ℂ := (√r : ℝ) * R r

def radialFlux (f : ℝ → ℝ) (R : ℝ → ℂ) (r : ℝ) : ℂ :=
  (r : ℂ) * tortoise f R r

/-- Ω = ω - e Φ(r), possibly complex. -/
def radialKG (f : ℝ → ℝ) (R : ℝ → ℂ) (m s r : ℝ) (Ω : ℂ) : ℂ :=
  deriv (radialFlux f R) r / r + (Ω^2 / f r - (m^2 / r^2 + s : ℝ)) * R r

/-- D = ∂ + a on an exponential mode, with a constant along its coordinate. -/
def covD (a : ℂ) (u : ℝ → ℂ) (x : ℝ) := deriv u x + a * u x

lemma exp_mode (a b C : ℂ) :
    covD a (fun x => Complex.exp (b * x) * C) =
      fun x : ℝ => Complex.exp (b * x) * ((b + a) * C) := by
  funext x
  unfold covD
  rw [((((hasDerivAt_id' x).ofReal_comp.const_mul b).cexp).mul_const C).deriv]
  simp only [Complex.ofReal_one]
  ring

lemma radial_phase (f : ℝ → ℝ) (R : ℝ → ℂ) (E : ℂ) (r : ℝ) :
    deriv (radialFlux f (fun y => E * R y)) r = E * deriv (radialFlux f R) r := by
  have he : radialFlux f (fun y => E * R y) = fun x => E * radialFlux f R x := by
    funext x
    unfold radialFlux tortoise
    rw [deriv_const_mul_field]
    ring
  rw [he, deriv_const_mul_field]

/-- The temporal and angular second derivatives in the separated KG operator.
The electric connection is +i e Φ since A_t = -Φ. -/
theorem separate_KG (f : ℝ → ℝ) (R : ℝ → ℂ) (m s r e Φ : ℝ) (ω : ℂ) (t θ : ℝ) :
    let a := Complex.I * e * Φ
    let b := -Complex.I * ω
    let c := Complex.I * m
    let E := Complex.exp (b * t) * Complex.exp (c * θ)
    (-(covD a (covD a (fun x => Complex.exp (b*x) *
      (Complex.exp (c*θ) * R r))) t) / f r +
      deriv (radialFlux f (fun y => E * R y)) r / r +
      covD 0 (covD 0 (fun x => Complex.exp (c*x) *
        (Complex.exp (b*t) * R r))) θ / (r : ℂ)^2 - s * E * R r) =
      E * radialKG f R m s r (ω - e * (Φ : ℂ)) := by
  dsimp only
  rw [exp_mode, exp_mode, exp_mode, exp_mode, radial_phase]
  unfold radialKG
  push_cast
  ring_nf
  simp only [Complex.I_sq]
  ring

theorem horizon_zero (m s : ℝ) (h : f r = 0) : effective f m s r = 0 := by
  simp [effective, h]

private lemma sqrt_second (hr : 0 < r) :
    HasDerivAt (fun x : ℝ => 1 / (2 * √x)) (-1 / (4 * (√r)^3)) r := by
  have hs := Real.sqrt_pos.mpr hr
  convert (hasDerivAt_const r (1 : ℝ)).div
    ((Real.hasDerivAt_sqrt hr.ne').const_mul 2) (by positivity) using 1
  field_simp
  ring

set_option maxHeartbeats 600000 in
/-- Identity of differential expressions before imposing either equation. -/
theorem liouville_identity (m s : ℝ) (Ω : ℂ) (hr : 0 < r) (hn : f r ≠ 0)
    (hf : DifferentiableAt ℝ f r) (hR : ∀ᶠ x in 𝓝 r, DifferentiableAt ℝ R x)
    (hRR : DifferentiableAt ℝ (deriv R) r) :
    -tortoise f (tortoise f (rescale R)) r +
      effective f m s r * rescale R r - Ω^2 * rescale R r =
    -(f r : ℂ) * (√r : ℝ) * radialKG f R m s r Ω := by
  have h₁ := (Real.hasDerivAt_sqrt hr.ne').ofReal_comp
  have h₂ := (sqrt_second hr).ofReal_comp
  have dR := hR.self_of_nhds.hasDerivAt
  have hψ := (h₂.mul dR).add (h₁.mul hRR.hasDerivAt)
  have hψ' : HasDerivAt (deriv (rescale R)) _ r :=
    hψ.congr_of_eventuallyEq (by
      filter_upwards [hR, lt_mem_nhds hr] with y hy hp
      exact (((Real.hasDerivAt_sqrt hp.ne').ofReal_comp).mul hy.hasDerivAt).deriv)
  have df := hf.hasDerivAt.ofReal_comp
  have dflux := (hasDerivAt_id' r).ofReal_comp.mul (df.mul hRR.hasDerivAt)
  unfold radialKG radialFlux tortoise
  rw [(df.mul hψ').deriv, dflux.deriv]
  unfold effective rescale
  rw [(h₁.mul dR).deriv]
  push_cast
  have hs : (↑(√r) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hr).ne'
  have hc : (f r : ℂ) ≠ 0 := by exact_mod_cast hn
  rw [show (r : ℂ) = (↑(√r) : ℂ)^2 by exact_mod_cast (Real.sq_sqrt hr.le).symm]
  generalize (↑(√r) : ℂ) = z at hs ⊢
  field_simp (disch := norm_num [mul_ne_zero_iff, hs, hc, pow_ne_zero])
  ring

theorem liouville_iff (m s : ℝ) (Ω : ℂ) (hr : 0 < r) (hn : f r ≠ 0)
    (hf : DifferentiableAt ℝ f r) (hR : ∀ᶠ x in 𝓝 r, DifferentiableAt ℝ R x)
    (hRR : DifferentiableAt ℝ (deriv R) r) :
    -tortoise f (tortoise f (rescale R)) r + effective f m s r * rescale R r =
      Ω^2 * rescale R r ↔ radialKG f R m s r Ω = 0 := by
  rw [← sub_eq_zero, liouville_identity m s Ω hr hn hf hR hRR,
    mul_eq_zero, or_iff_right]
  exact mul_ne_zero (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hn))
    (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hr).ne')

end Radial

section Exterior

variable {p : NLEDBTZParams} {q r u v : ℝ}

/-- C is the coefficient multiplying r log(Ar) in the subtracted term. -/
def logCoeff (p : NLEDBTZParams) (q : ℝ) := 2 * √2 * p.κ * q / p.γ

theorem nled_effective (M m s : ℝ) (h : p.IsRealSector q) (hr : 0 < r) :
    effective (p.metric M q) m s r =
    (r^2 / p.ℓ^2 - M - logCoeff p q * r * log (logArg p q r)) *
      (s + 3 / (4*p.ℓ^2) + (m^2 + M/4) / r^2 -
        logCoeff p q / 4 * ((log (logArg p q r) + 2) / r)) := by
  rw [effective, (metric_deriv M h hr).deriv]
  have e : p.metric M q r = r^2 / p.ℓ^2 - M - logCoeff p q * r * log (logArg p q r) := by
    unfold metric logArg logCoeff
    ring
  rw [e]
  congr 1
  unfold slopeF logCoeff
  have hl := p.hℓ
  have hg := p.hγ
  field_simp
  ring

private lemma log_decay (h : p.IsRealSector q) (a : ℝ) :
    Tendsto (fun t => (log (logArg p q t) + a) / t) atTop (𝓝 0) := by
  have e := (tendsto_inv_atTop_zero.const_mul (log (logArg p q 1) + a)).add
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  rw [mul_zero, zero_add] at e
  apply e.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  have et := log_scaled h one_pos ht
  rw [one_mul] at et
  change _ + log t / t = _
  rw [et, add_div, add_div]
  ring

def barrier (ℓ s : ℝ) := (s + 3 / (4*ℓ^2)) / ℓ^2

theorem ads_limit (M m s : ℝ) (h : p.IsRealSector q) :
    Tendsto (fun r => effective (p.metric M q) m s r / r^2) atTop
      (𝓝 (barrier p.ℓ s)) := by
  have ht : Tendsto (fun t : ℝ => t^2) atTop atTop := tendsto_pow_atTop (by norm_num)
  have hd (a : ℝ) : Tendsto (fun t : ℝ => a / t^2) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp ht).const_mul a
  have hf := ((tendsto_const_nhds (x := 1/p.ℓ^2)).sub (hd M)).sub
    ((log_decay h 0).const_mul (logCoeff p q))
  have hv := ((tendsto_const_nhds (x := s + 3/(4*p.ℓ^2))).add (hd (m^2 + M/4))).sub
    ((log_decay h 2).const_mul (logCoeff p q / 4))
  rw [sub_zero, mul_zero, sub_zero] at hf
  rw [add_zero, mul_zero, sub_zero] at hv
  rw [barrier, div_eq_inv_mul, ← one_div]
  apply (hf.mul hv).congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht'
  rw [nled_effective M m s h ht', mul_div_right_comm]
  congr 1
  dsimp
  have hl := p.hℓ
  field_simp
  ring

/-- The neutral AdS indicial polynomial has real roots precisely at or above BF. -/
theorem bf_iff (ℓ s : ℝ) :
    (∃ Δ : ℝ, Δ * (Δ - 2) = s * ℓ^2) ↔ -1 ≤ s * ℓ^2 := by
  constructor
  · rintro ⟨Δ, h⟩
    nlinarith [sq_nonneg (Δ - 1)]
  · intro h
    refine ⟨1 + √(1 + s * ℓ^2), ?_⟩
    nlinarith [Real.sq_sqrt (show 0 ≤ 1 + s * ℓ^2 by linarith)]

theorem barrier_pos_iff {ℓ s : ℝ} (hl : 0 < ℓ) :
    0 < barrier ℓ s ↔ -3/4 < s * ℓ^2 := by
  unfold barrier
  rw [div_pos_iff_of_pos_right (sq_pos_of_pos hl)]
  field_simp
  constructor <;> intro h <;> linarith

theorem ads_diverges (M m s : ℝ) (h : p.IsRealSector q) (hs : -3/4 < s * p.ℓ^2) :
    Tendsto (effective (p.metric M q) m s) atTop atTop := by
  have ht : Tendsto (fun t : ℝ => t^2) atTop atTop := tendsto_pow_atTop (by norm_num)
  apply (ht.atTop_mul ((barrier_pos_iff p.hℓ).mpr hs) (ads_limit M m s h)).congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht'
  exact mul_div_cancel₀ _ (pow_ne_zero 2 ht'.ne')

/-- Above the outer stationary point the mean value slope is strictly
smaller than the endpoint slope, even for a degenerate starting horizon. -/
theorem exterior_pos {M R s : ℝ} (m : ℝ) (hs : 0 ≤ s)
    (h : p.IsMultiHorizonSector q) (b : Branches p u v)
    (hR : p.statRadius q v ≤ R) (eR : p.metric M q R = 0) (hr : R < r) :
    0 < p.metric M q r ∧ 0 < effective (p.metric M q) m s r := by
  have hq := isRealSector_of_multiHorizon h
  have ht := (stat_order h.1 b.left b.right b.below).2.2
  have h0 := (turn_pos h.1).trans_le (ht.le.trans hR)
  have hp := h0.trans hr
  obtain ⟨x, hx, he⟩ := exists_hasDerivAt_eq_slope (p.metric M q) (slopeF p q) hr
    (fun y hy => (metric_deriv M hq (h0.trans_le hy.1)).continuousAt.continuousWithinAt)
    (fun y hy => metric_deriv M hq (h0.trans hy.1))
  rw [eR, sub_zero, eq_div_iff (sub_pos.mpr hr).ne'] at he
  have mono := slope_increasing hq h.1
  have tx := ht.trans (hR.trans_lt hx.1)
  have px := (stat_slope h.1 b.lower).symm.trans_lt
    (mono ht.le tx.le (hR.trans_lt hx.1))
  have sx := mono tx.le (tx.trans hx.2).le hx.2
  have pf : 0 < p.metric M q r := he ▸ mul_pos px (sub_pos.mpr hr)
  refine ⟨pf, mul_pos pf ?_⟩
  rw [(metric_deriv M hq hp).deriv, add_sub_assoc]
  apply add_pos_of_nonneg_of_pos (add_nonneg (by positivity) hs)
  apply sub_pos.mpr
  have bound : p.metric M q r < slopeF p q r * r := by
    rw [← he]
    exact mul_lt_mul_of_pos_right sx (sub_pos.mpr hr) |>.trans
      (mul_lt_mul_of_pos_left (sub_lt_self r h0) (px.trans sx))
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [mul_lt_mul_of_pos_right bound hp, mul_pos pf hp]

theorem positive_exterior_exists {M s : ℝ} (m : ℝ) (hs : 0 ≤ s)
    (h : p.IsMultiHorizonSector q) (b : Branches p u v)
    (hm : p.critMass q v ≤ p.physMass M) :
    ∃ R, 0 < R ∧ p.metric M q R = 0 ∧ ∀ r > R,
      0 < p.metric M q r ∧ 0 < effective (p.metric M q) m s r := by
  have hq := isRealSector_of_multiHorizon h
  obtain ⟨z, hz, ez⟩ := mass_above hq (p.statRadius q v) (p.physMass M)
  rw [← stat_mass h.1 b.lower] at hm
  obtain ⟨R, hR, e⟩ := intermediate_value_Icc hz.le (mass_continuous hq).continuousOn
    (show p.physMass M ∈ Icc _ _ from ⟨hm, ez.le⟩)
  have eR := (horizon_iff p M q R).mpr e
  exact ⟨R, (stat_pos h.1 (by linarith [b.below] : v < 0)).trans_le hR.1, eR,
    fun _ hr => exterior_pos m hs h b hR.1 eR hr⟩

end Exterior

section Modes

variable {U V : ℝ → ℝ} {ψ φ : ℝ → ℂ} {x a b γ : ℝ} {D : Set ℝ}

/-- ψ'' = U ψ. Take U = V + γ² for neutral growth and U = -W for scattering. -/
def ModeAt (U : ℝ → ℝ) (ψ : ℝ → ℂ) (x : ℝ) : Prop :=
  DifferentiableAt ℝ ψ x ∧ HasDerivAt (deriv ψ) ((U x : ℂ) * ψ x) x

/-- Bridge from a classical Schrödinger solution to a real ODE coefficient. -/
theorem schrodinger_mode {Ω : ℂ} (hd : DifferentiableAt ℝ ψ x)
    (hdd : DifferentiableAt ℝ (deriv ψ) x)
    (he : -deriv (deriv ψ) x + V x * ψ x = Ω^2 * ψ x)
    (hu : (U x : ℂ) = (V x : ℂ) - Ω^2) : ModeAt U ψ x := by
  refine ⟨hd, ?_⟩
  rw [hu, show ((V x : ℂ) - Ω^2) * ψ x = deriv (deriv ψ) x by linear_combination he]
  exact hdd.hasDerivAt

theorem real_frequency {ω e : ℝ} {Φ : ℝ → ℝ}
    (hd : DifferentiableAt ℝ ψ x) (hdd : DifferentiableAt ℝ (deriv ψ) x)
    (he : -deriv (deriv ψ) x + V x * ψ x = ((ω : ℂ) - e * (Φ x : ℂ))^2 * ψ x) :
    ModeAt (fun y => V y - (ω - e * Φ y)^2) ψ x :=
  schrodinger_mode hd hdd he (by push_cast; rfl)

def wronskian (ψ φ : ℝ → ℂ) (x : ℝ) :=
  ψ x * deriv φ x - deriv ψ x * φ x

theorem wronskian_deriv (h : ModeAt U ψ x) (g : ModeAt U φ x) :
    HasDerivAt (wronskian ψ φ) 0 x := by
  convert (h.1.hasDerivAt.mul g.2).sub (h.2.mul g.1.hasDerivAt) using 1
  ring

def pairing (ψ : ℝ → ℂ) (x : ℝ) := conj (ψ x) * deriv ψ x
def current (ψ : ℝ → ℂ) (x : ℝ) := (pairing ψ x).im
def boundary (ψ : ℝ → ℂ) (x : ℝ) := (pairing ψ x).re
def density (U : ℝ → ℝ) (ψ : ℝ → ℂ) (x : ℝ) :=
  ‖deriv ψ x‖^2 + U x * ‖ψ x‖^2

/-- Both identities come from a single complex product rule. -/
theorem pairing_deriv (h : ModeAt U ψ x) :
    HasDerivAt (pairing ψ) (↑(density U ψ x) : ℂ) x := by
  have hd : HasDerivAt (fun t => conj (ψ t)) (conj (deriv ψ x)) x :=
    Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt x h.1.hasDerivAt
  convert hd.mul h.2 using 1
  unfold density
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  push_cast
  rw [← Complex.mul_conj, ← Complex.mul_conj]
  ring

theorem current_deriv (h : ModeAt U ψ x) : HasDerivAt (current ψ) 0 x := by
  exact Complex.imCLM.hasFDerivAt.comp_hasDerivAt x (pairing_deriv h)

theorem boundary_deriv (h : ModeAt U ψ x) :
    HasDerivAt (boundary ψ) (density U ψ x) x :=
  Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (pairing_deriv h)

private theorem const_on {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hd : Convex ℝ D) (h : ∀ x ∈ D, HasDerivAt f 0 x)
    (ha : a ∈ D) (hb : b ∈ D) : f a = f b := by
  have ht := hd.norm_image_sub_le_of_norm_deriv_le
    (fun x hx => (h x hx).differentiableAt)
    (C := 0) (fun x hx => by rw [(h x hx).deriv, norm_zero]) hb ha
  simpa [sub_eq_zero] using ht

theorem wronskian_conserved (hd : Convex ℝ D)
    (h : ∀ x ∈ D, ModeAt U ψ x) (g : ∀ x ∈ D, ModeAt U φ x)
    (ha : a ∈ D) (hb : b ∈ D) : wronskian ψ φ a = wronskian ψ φ b :=
  const_on hd (fun x hx => wronskian_deriv (h x hx) (g x hx)) ha hb

theorem current_conserved (hd : Convex ℝ D) (h : ∀ x ∈ D, ModeAt U ψ x)
    (ha : a ∈ D) (hb : b ∈ D) : current ψ a = current ψ b :=
  const_on hd (fun x hx => current_deriv (h x hx)) ha hb

private theorem density_continuous (hc : ContinuousOn U D) (h : ∀ x ∈ D, ModeAt U ψ x) :
    ContinuousOn (density U ψ) D := by
  have h₁ : ContinuousOn ψ D := fun x hx => (h x hx).1.continuousAt.continuousWithinAt
  have h₂ : ContinuousOn (deriv ψ) D := fun x hx => (h x hx).2.continuousAt.continuousWithinAt
  exact (h₂.norm.pow 2).add (hc.mul (h₁.norm.pow 2))

/-- Integration by parts on any compact subinterval. No exchange of
improper limits and derivatives is needed. -/
theorem energy_identity (hab : a ≤ b) (hc : ContinuousOn U (Icc a b))
    (h : ∀ x ∈ Icc a b, ModeAt U ψ x) :
    (∫ x in a..b, density U ψ x) = boundary ψ b - boundary ψ a := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · rw [uIcc_of_le hab]
    exact fun x hx => boundary_deriv (h x hx)
  · exact (density_continuous hc h).intervalIntegrable_of_Icc hab

theorem energy_positive (hab : a < b) (hc : ContinuousOn U (Icc a b))
    (h : ∀ x ∈ Icc a b, ModeAt U ψ x) (hu : ∀ x ∈ Icc a b, 0 ≤ U x)
    (hx : x ∈ Icc a b) (hp : 0 < U x) (hn : ψ x ≠ 0) :
    0 < ∫ y in a..b, density U ψ y := by
  apply intervalIntegral.integral_pos hab (density_continuous hc h)
  · exact fun y hy => add_nonneg (sq_nonneg _)
      (mul_nonneg (hu y ⟨hy.1.le, hy.2⟩) (sq_nonneg _))
  · exact ⟨x, hx, add_pos_of_nonneg_of_pos (sq_nonneg _)
      (mul_pos hp (sq_pos_of_pos (norm_pos_iff.mpr hn)))⟩

/-- Exhaust the exterior by compact intervals. This works equally for
a finite AdS endpoint or an infinite scattering endpoint. -/
def VanishingEnds (ψ : ℝ → ℂ) (D : Set ℝ) : Prop :=
  ∃ l r : ℕ → ℝ, (∀ x ∈ D, ∀ᶠ n in atTop,
    l n ∈ D ∧ r n ∈ D ∧ l n < x ∧ x < r n) ∧
    Tendsto (fun n => boundary ψ (l n)) atTop (𝓝 0) ∧
    Tendsto (fun n => boundary ψ (r n)) atTop (𝓝 0)

theorem density_vanishes (hd : Convex ℝ D) (hc : ContinuousOn U D)
    (h : ∀ x ∈ D, ModeAt U ψ x) (hu : ∀ x ∈ D, 0 ≤ U x)
    (he : VanishingEnds ψ D) (hx : x ∈ D) : density U ψ x = 0 := by
  obtain ⟨l, r, hext, hl, hr⟩ := he
  have dh : ∀ y ∈ D, HasDerivAt (boundary ψ) (density U ψ y) y :=
    fun y hy => boundary_deriv (h y hy)
  have mono : MonotoneOn (boundary ψ) D := by
    apply monotoneOn_of_deriv_nonneg hd
      (fun y hy => (dh y hy).continuousAt.continuousWithinAt)
      (fun y hy => (dh y (interior_subset hy)).differentiableAt.differentiableWithinAt)
    intro y hy
    rw [(dh y (interior_subset hy)).deriv]
    exact add_nonneg (sq_nonneg _) (mul_nonneg (hu y (interior_subset hy)) (sq_nonneg _))
  have zero : ∀ y ∈ D, boundary ψ y = 0 := by
    intro y hy
    exact le_antisymm
      (ge_of_tendsto hr ((hext y hy).mono fun _ e => mono hy e.2.1 e.2.2.2.le))
      (le_of_tendsto hl ((hext y hy).mono fun _ e => mono e.1 hy e.2.2.1.le))
  have hnn : ∀ y ∈ D, 0 ≤ density U ψ y := fun y hy =>
    add_nonneg (sq_nonneg _) (mul_nonneg (hu y hy) (sq_nonneg _))
  by_contra hn
  obtain ⟨n, ha, hb, hax, hxb⟩ := (hext x hx).exists
  have sub : Icc (l n) (r n) ⊆ D := hd.ordConnected.out ha hb
  have hs := fun y hy => h y (sub hy)
  have hab := hax.trans hxb
  have pos := intervalIntegral.integral_pos hab (density_continuous (hc.mono sub) hs)
    (fun y hy => hnn y (sub ⟨hy.1.le, hy.2⟩))
    ⟨x, ⟨hax.le, hxb.le⟩, lt_of_le_of_ne (hnn x hx) (Ne.symm hn)⟩
  rw [energy_identity hab.le (hc.mono sub) hs, zero _ hb, zero _ ha, sub_self] at pos
  exact lt_irrefl _ pos

theorem mode_vanishes (hd : Convex ℝ D) (hc : ContinuousOn U D)
    (h : ∀ x ∈ D, ModeAt U ψ x) (hu : ∀ x ∈ D, 0 ≤ U x)
    (he : VanishingEnds ψ D) (hx : x ∈ D) (hp : 0 < U x) : ψ x = 0 := by
  by_contra hn
  have pos : 0 < density U ψ x := add_pos_of_nonneg_of_pos (sq_nonneg _)
    (mul_pos hp (sq_pos_of_pos (norm_pos_iff.mpr hn)))
  exact pos.ne' (density_vanishes hd hc h hu he hx)

/-- At ω = 0 take U = V - (eΦ)². Even for a merely nonnegative U the
solution must be constant and vanishes if U is positive anywhere. -/
theorem static_rigidity (hd : Convex ℝ D) (hc : ContinuousOn U D)
    (h : ∀ x ∈ D, ModeAt U ψ x) (hu : ∀ x ∈ D, 0 ≤ U x)
    (he : VanishingEnds ψ D) :
    (∀ a ∈ D, ∀ b ∈ D, ψ a = ψ b) ∧
    ((∃ y ∈ D, 0 < U y) → ∀ x ∈ D, ψ x = 0) := by
  have dh : ∀ y ∈ D, HasDerivAt ψ 0 y := by
    intro y hy
    have hz := density_vanishes hd hc h hu he hy
    unfold density at hz
    have dz : ‖deriv ψ y‖^2 = 0 := by
      linarith [sq_nonneg ‖deriv ψ y‖, mul_nonneg (hu y hy) (sq_nonneg ‖ψ y‖)]
    rw [← norm_eq_zero.mp (sq_eq_zero_iff.mp dz)]
    exact (h y hy).1.hasDerivAt
  refine ⟨fun _ ha _ hb => const_on hd dh ha hb, ?_⟩
  rintro ⟨y, hy, hp⟩ x hx
  exact (const_on hd dh hx hy).trans (mode_vanishes hd hc h hu he hy hp)

/-- Excludes every nonzero neutral growing mode with these boundary
conditions, without additionally needing an L² hypothesis. -/
theorem no_growing_mode (hd : Convex ℝ D) (hc : ContinuousOn V D) (hg : 0 < γ)
    (hv : ∀ x ∈ D, 0 ≤ V x) (h : ∀ x ∈ D, ModeAt (fun y => V y + γ^2) ψ x)
    (he : VanishingEnds ψ D) : ∀ x ∈ D, ψ x = 0 := by
  have hp : ∀ x ∈ D, 0 < V x + γ^2 := fun x hx =>
    add_pos_of_nonneg_of_pos (hv x hx) (sq_pos_of_pos hg)
  exact fun x hx => mode_vanishes hd (hc.add continuousOn_const) h
    (fun y hy => (hp y hy).le) he hx (hp x hx)

theorem no_imaginary_frequency (hd : Convex ℝ D) (hc : ContinuousOn V D) (hg : 0 < γ)
    (hv : ∀ x ∈ D, 0 ≤ V x) (he : VanishingEnds ψ D)
    (h : ∀ x ∈ D, DifferentiableAt ℝ ψ x ∧ DifferentiableAt ℝ (deriv ψ) x ∧
      -deriv (deriv ψ) x + V x * ψ x = (Complex.I * γ)^2 * ψ x) :
    ∀ x ∈ D, ψ x = 0 := by
  apply no_growing_mode hd hc hg hv _ he
  intro x hx
  obtain ⟨h₁, h₂, h₃⟩ := h x hx
  apply schrodinger_mode h₁ h₂ h₃
  push_cast
  rw [mul_pow, Complex.I_sq]
  ring

end Modes

section Scattering

variable {D : Set ℝ} {ψ : ℝ → ℂ} {U : ℝ → ℝ} {R T : ℂ} {k kH ω e Φ : ℝ}

def wave (A : ℂ) (k x : ℝ) := A * Complex.exp (↑(k*x) * Complex.I)

lemma wave_norm (A : ℂ) (k x : ℝ) : ‖wave A k x‖ = ‖A‖ := by
  rw [wave, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]

lemma wave_deriv (A : ℂ) (k x : ℝ) :
    HasDerivAt (wave A k) (Complex.I * k * wave A k x) x := by
  convert (((((hasDerivAt_id' x).const_mul k).ofReal_comp.mul_const
    Complex.I).cexp).const_mul A) using 1
  unfold wave
  push_cast
  ring

def freeValue (A B : ℂ) (k x : ℝ) := wave A (-k) x + wave B k x
def freeSlope (A B : ℂ) (k x : ℝ) :=
  Complex.I * k * (wave B k x - wave A (-k) x)

theorem free_deriv (A B : ℂ) (k x : ℝ) :
    HasDerivAt (freeValue A B k) (freeSlope A B k x) x := by
  convert (wave_deriv A (-k) x).add (wave_deriv B k x) using 1
  unfold freeSlope
  push_cast
  ring

theorem free_current (A B : ℂ) (k x : ℝ) :
    (conj (freeValue A B k x) * freeSlope A B k x).im =
      k * (‖B‖^2 - ‖A‖^2) := by
  rw [← wave_norm B k x, ← wave_norm A (-k) x]
  unfold freeValue freeSlope
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  simp [Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
  ring

/-- C¹ asymptotics. The filter may approach a finite matching surface. -/
def PlaneEnd (ψ : ℝ → ℂ) (l : Filter ℝ) (k : ℝ) (A B : ℂ) : Prop :=
  Tendsto (fun x => ψ x - freeValue A B k x) l (𝓝 0) ∧
  Tendsto (fun x => deriv ψ x - freeSlope A B k x) l (𝓝 0)

theorem current_limit {l : Filter ℝ} {A B : ℂ} (h : PlaneEnd ψ l k A B) :
    Tendsto (current ψ) l (𝓝 (k * (‖B‖^2 - ‖A‖^2))) := by
  have h₁ : Tendsto (fun x => conj (ψ x - freeValue A B k x)) l (𝓝 0) := by
    simpa [Function.comp_def] using (Complex.continuous_conj.tendsto 0).comp h.1
  have hb : IsBoundedUnder (· ≤ ·) l (norm ∘ freeSlope A B k) := by
    refine ⟨‖Complex.I * (k : ℂ)‖ * (‖B‖ + ‖A‖), eventually_map.mpr
      (Eventually.of_forall fun x => ?_)⟩
    simp only [Function.comp_apply, freeSlope, norm_mul]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    simpa only [wave_norm] using norm_sub_le (wave B k x) (wave A (-k) x)
  have ha : IsBoundedUnder (· ≤ ·) l (norm ∘ (fun x => conj (freeValue A B k x))) := by
    refine ⟨‖A‖ + ‖B‖, eventually_map.mpr (Eventually.of_forall fun x => ?_)⟩
    simp only [Function.comp_apply, RCLike.norm_conj, freeValue]
    simpa only [wave_norm] using norm_add_le (wave A (-k) x) (wave B k x)
  have hz := ((h₁.mul h.2).add (h₁.zero_mul_isBoundedUnder_le hb)).add
    (isBoundedUnder_le_mul_tendsto_zero ha h.2)
  simp only [mul_zero, add_zero] at hz
  have he := ((Complex.continuous_im.tendsto 0).comp hz).add_const (k * (‖B‖^2 - ‖A‖^2))
  rw [Complex.zero_im, zero_add] at he
  apply he.congr
  intro x
  simp only [Function.comp_apply, current, pairing, ← free_current A B k x, ← Complex.add_im]
  congr 1
  rw [map_sub]
  ring

/-- Equality of limiting currents on a connected exterior. -/
theorem match_currents {l r : Filter ℝ} [l.NeBot] [r.NeBot] {j₁ j₂ : ℝ}
    (hd : Convex ℝ D) (h : ∀ x ∈ D, ModeAt U ψ x)
    (hl : ∀ᶠ x in l, x ∈ D) (hr : ∀ᶠ x in r, x ∈ D)
    (h₁ : Tendsto (current ψ) l (𝓝 j₁)) (h₂ : Tendsto (current ψ) r (𝓝 j₂)) :
    j₁ = j₂ := by
  obtain ⟨a, ha⟩ := hl.exists
  have aux {f : Filter ℝ} [f.NeBot] {j : ℝ} (hf : ∀ᶠ x in f, x ∈ D)
      (hj : Tendsto (current ψ) f (𝓝 j)) : j = current ψ a :=
    tendsto_nhds_unique_of_eventuallyEq hj tendsto_const_nhds
      (hf.mono fun _ hx => current_conserved hd h hx ha)
  exact (aux hl h₁).trans (aux hr h₂).symm

def greybody (k kH : ℝ) (T : ℂ) := kH / k * ‖T‖^2

theorem balance {l r : Filter ℝ} [l.NeBot] [r.NeBot]
    (hd : Convex ℝ D) (h : ∀ x ∈ D, ModeAt U ψ x)
    (hl : ∀ᶠ x in l, x ∈ D) (hr : ∀ᶠ x in r, x ∈ D) (hk : 0 < k)
    (hh : PlaneEnd ψ l kH T 0) (hi : PlaneEnd ψ r k 1 R) :
    ‖R‖^2 + greybody k kH T = 1 := by
  have he := match_currents hd h hl hr (current_limit hh) (current_limit hi)
  simp only [norm_zero, norm_one, zero_pow (by decide : 2 ≠ 0), one_pow] at he
  unfold greybody
  rw [div_mul_eq_mul_div, ← eq_sub_iff_add_eq', div_eq_iff hk.ne']
  linarith

theorem ordinary (hk : 0 < k) (hω : e * Φ ≤ ω)
    (hb : ‖R‖^2 + greybody k (ω - e * Φ) T = 1) :
    ‖R‖ ≤ 1 ∧ 0 ≤ greybody k (ω - e * Φ) T ∧ greybody k (ω - e * Φ) T ≤ 1 := by
  have hg : 0 ≤ greybody k (ω - e * Φ) T :=
    mul_nonneg (div_nonneg (sub_nonneg.mpr hω) hk.le) (sq_nonneg _)
  exact ⟨(sq_le_one_iff₀ (norm_nonneg _)).mp (by linarith), hg, by linarith [sq_nonneg ‖R‖]⟩

theorem amplification_iff (hk : 0 < k)
    (hb : ‖R‖^2 + greybody k (ω - e * Φ) T = 1) :
    1 < ‖R‖ ↔ T ≠ 0 ∧ ω < e * Φ := by
  constructor
  · intro hr
    constructor
    · rintro rfl
      simp only [greybody, norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero] at hb
      linarith [(one_lt_sq_iff₀ (norm_nonneg R)).mpr hr]
    · exact lt_of_not_ge fun he => not_le_of_gt hr (ordinary hk he hb).1
  · rintro ⟨ht, hω⟩
    have hg : greybody k (ω - e * Φ) T < 0 :=
      mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos (sub_neg.mpr hω) hk)
        (sq_pos_of_pos (norm_pos_iff.mpr ht))
    exact (one_lt_sq_iff₀ (norm_nonneg R)).mp (by linarith)

theorem reflecting (hk : 0 < k) (hh : kH ≠ 0)
    (hb : ‖R‖^2 + greybody k kH T = 1) (hr : ‖R‖ = 1) : T = 0 := by
  rw [hr, one_pow, greybody] at hb
  have hz : kH / k * ‖T‖^2 = 0 := by linarith
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hz).resolve_left
    (div_ne_zero hh hk.ne')))

/-- A reflecting AdS end needs no plane-wave model there. -/
theorem reflecting_current {l r : Filter ℝ} [l.NeBot] [r.NeBot]
    (hd : Convex ℝ D) (h : ∀ x ∈ D, ModeAt U ψ x)
    (hl : ∀ᶠ x in l, x ∈ D) (hr : ∀ᶠ x in r, x ∈ D)
    (hh : PlaneEnd ψ l kH T 0) (hi : Tendsto (current ψ) r (𝓝 0))
    (hn : kH ≠ 0) : T = 0 := by
  have he := match_currents hd h hl hr (current_limit hh) hi
  simpa [hn] using he

end Scattering

section Dynamics

variable {p : NLEDBTZParams} {u v q t L J L₀ Lq : ℝ} {M Q : ℝ → ℝ}

/-- v is the lower Lambert branch and u the principal branch. -/
def X (p : NLEDBTZParams) (v M Q : ℝ) := M / p.critMassQ Q v
def Y (p : NLEDBTZParams) (u M Q : ℝ) := M / p.critMassQ Q u

theorem critical_ratios (h : p.IsMultiHorizonSector q) (b : Branches p u v) :
    let Q := physCharge q
    let Me := p.critMassQ Q v
    let Mi := p.critMassQ Q u
    X p v Me Q = 1 ∧ Y p u Mi Q = 1 ∧ X p v Mi Q = Mi / Me ∧ 1 < X p v Mi Q := by
  obtain ⟨hp, ho⟩ := critical_window h b
  dsimp only [X, Y]
  rw [← critMass_eq_critMassQ, ← critMass_eq_critMassQ]
  exact ⟨div_self hp.ne', div_self (hp.trans ho).ne', rfl, (one_lt_div hp).mpr ho⟩

def etaFlux (J L : ℝ) := J / L
def threshold (M Q : ℝ) := Q / (2*M)

theorem critical_derivative (p : NLEDBTZParams) (v : ℝ)
    (hQ : HasDerivAt Q (-J) t) (hn : Q t ≠ 0) :
    HasDerivAt (fun y => p.critMassQ (Q y) v)
      (-(2 * p.critMassQ (Q t) v / Q t) * J) t := by
  unfold critMassQ
  convert (((((hQ.pow 2).const_mul (p.κ * p.ℓ^2)).div_const
    (2 * π * p.γ^2)).neg).mul_const v).mul_const (v+2) using 1
  have hg := p.hγ
  have hp := pi_pos
  field_simp
  ring

/-- Valid on either quadratic branch, including for signed nonzero charge. -/
theorem evolution (hM : HasDerivAt M (-L) t) (hQ : HasDerivAt Q (-J) t)
    (hL : 0 < L) (hn : Q t ≠ 0) (hp : 0 < p.critMassQ (Q t) v) :
    HasDerivAt (fun y => X p v (M y) (Q y))
      (-(L / p.critMassQ (Q t) v) * (1 - (2 * M t / Q t) * etaFlux J L)) t := by
  convert hM.div (critical_derivative p v hQ hn) hp.ne' using 1
  unfold etaFlux
  field_simp
  ring

theorem inner_evolution (hM : HasDerivAt M (-L) t) (hQ : HasDerivAt Q (-J) t)
    (hL : 0 < L) (hn : Q t ≠ 0) (hp : 0 < p.critMassQ (Q t) u) :
    HasDerivAt (fun y => Y p u (M y) (Q y))
      (-(L / p.critMassQ (Q t) u) * (1 - (2 * M t / Q t) * etaFlux J L)) t :=
  evolution hM hQ hL hn hp

theorem flux_trichotomy (hM : HasDerivAt M (-L) t) (hQ : HasDerivAt Q (-J) t)
    (hL : 0 < L) (hm : 0 < M t) (hq : 0 < Q t) (hp : 0 < p.critMassQ (Q t) v) :
    let d := deriv (fun y => X p v (M y) (Q y)) t
    let θ := threshold (M t) (Q t)
    (etaFlux J L < θ ↔ d < 0) ∧ (etaFlux J L = θ ↔ d = 0) ∧
      (θ < etaFlux J L ↔ 0 < d) := by
  let K := L / p.critMassQ (Q t) v * (2 * M t / Q t)
  have hK : 0 < K := by unfold K; positivity
  have hd : deriv (fun y => X p v (M y) (Q y)) t =
      K * (etaFlux J L - threshold (M t) (Q t)) := by
    rw [(evolution hM hQ hL hq.ne' hp).deriv]
    unfold K threshold
    field_simp
    ring
  dsimp only
  rw [hd, mul_eq_zero, or_iff_right hK.ne', sub_eq_zero, mul_pos_iff_of_pos_left hK,
    sub_pos, mul_neg_iff, or_iff_left (not_and_of_not_left _ (not_lt_of_ge hK.le)),
    and_iff_right hK, sub_neg]
  exact ⟨Iff.rfl, Iff.rfl, Iff.rfl⟩

/-- Following the threshold on an interval preserves the ratio everywhere
there. Choosing the principal branch preserves initial inner degeneracy. -/
theorem preserve_ratio {D : Set ℝ} {a b : ℝ} {lum charge : ℝ → ℝ}
    (hd : Convex ℝ D) (ha : a ∈ D) (hb : b ∈ D)
    (h : ∀ t ∈ D, HasDerivAt M (-(lum t)) t ∧ HasDerivAt Q (-(charge t)) t ∧
      0 < lum t ∧ 0 < M t ∧ 0 < Q t ∧ 0 < p.critMassQ (Q t) v ∧
        etaFlux (charge t) (lum t) = threshold (M t) (Q t)) :
    X p v (M a) (Q a) = X p v (M b) (Q b) := by
  apply const_on (f := fun y => X p v (M y) (Q y)) hd _ ha hb
  intro y hy
  obtain ⟨dm,dq,hl,hm,hq,hp,he⟩ := h y hy
  have hzero := (flux_trichotomy dm dq hl hm hq hp).2.1.mp he
  exact hzero ▸ (evolution dm dq hl hq.ne' hp).differentiableAt.hasDerivAt

/-- The charged channel has charge per unit energy c = e/ω.
The neutral contribution shifts the crossover by exactly θ L₀. -/
theorem competition (c θ : ℝ) (h₀ : 0 < L₀) (hc : 0 ≤ Lq) :
    let η := etaFlux (c * Lq) (L₀ + Lq)
    (η < θ ↔ (c - θ) * Lq < θ * L₀) ∧
    (η = θ ↔ (c - θ) * Lq = θ * L₀) ∧
    (θ < η ↔ θ * L₀ < (c - θ) * Lq) := by
  have hl := add_pos_of_pos_of_nonneg h₀ hc
  dsimp only [etaFlux]
  rw [div_lt_iff₀ hl, div_eq_iff hl.ne', lt_div_iff₀ hl]
  refine ⟨?_, ?_, ?_⟩ <;> constructor <;> intro he <;> linarith

theorem competition_dynamics (c : ℝ) (h₀ : 0 < L₀) (hc : 0 ≤ Lq)
    (hM : HasDerivAt M (-(L₀ + Lq)) t) (hQ : HasDerivAt Q (-(c * Lq)) t)
    (hm : 0 < M t) (hq : 0 < Q t) (hp : 0 < p.critMassQ (Q t) v) :
    let d := deriv (fun y => X p v (M y) (Q y)) t
    let θ := threshold (M t) (Q t)
    (d < 0 ↔ (c - θ) * Lq < θ * L₀) ∧ (d = 0 ↔ (c - θ) * Lq = θ * L₀) ∧
      (0 < d ↔ θ * L₀ < (c - θ) * Lq) := by
  obtain ⟨a,b,d⟩ := flux_trichotomy hM hQ (add_pos_of_pos_of_nonneg h₀ hc) hm hq hp
  obtain ⟨e,f,g⟩ := competition c (threshold (M t) (Q t)) h₀ hc
  exact ⟨a.symm.trans e, b.symm.trans f, d.symm.trans g⟩

theorem neutral_dominated {e ω : ℝ} (h₀ : 0 < L₀) (hc : 0 ≤ Lq)
    (hM : HasDerivAt M (-(L₀ + Lq)) t) (hQ : HasDerivAt Q (-(e / ω * Lq)) t)
    (hm : 0 < M t) (hq : 0 < Q t) (hp : 0 < p.critMassQ (Q t) v)
    (h : e / ω * Lq = 0 ∨ e / ω ≤ threshold (M t) (Q t) ∨
      etaFlux (e / ω * Lq) (L₀ + Lq) < threshold (M t) (Q t)) :
    deriv (fun y => X p v (M y) (Q y)) t < 0 := by
  have ht : 0 < threshold (M t) (Q t) := by unfold threshold; positivity
  apply (flux_trichotomy hM hQ (add_pos_of_pos_of_nonneg h₀ hc) hm hq hp).1.mp
  rcases h with hz | he | he
  · rw [etaFlux, hz, zero_div]
    exact ht
  · exact (competition (e / ω) _ h₀ hc).1.mpr
      (lt_of_le_of_lt (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr he) hc) (mul_pos ht h₀))
  · exact he

end Dynamics

end HorizonKinematics.Future.ExteriorScattering
end
