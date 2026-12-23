import HorizonKinematics.Basic
import HorizonKinematics.NLEDBTZ

/-! # Spin and evolving trapping horizons for the logarithmic BTZ family

The spin bifurcation is reduced to a horizontal section of a single function
independent of spin. The time-dependent results use advanced time and physical mass.
-/

noncomputable section
namespace HorizonKinematics.Future.RotatingDynamical

open Real Filter Set NLEDBTZParams NLEDBTZ Asymptotics
open scoped Topology

variable {p : NLEDBTZParams} {q r J M u v : ℝ}

def rotMetric (p : NLEDBTZParams) (M q J r : ℝ) :=
  p.metric M q r + J^2 / (4 * r^2)

def rotMassFn (p : NLEDBTZParams) (q J r : ℝ) :=
  p.massFn q r + π / p.κ * (J^2 / (4 * r^2))

def physAngMom (p : NLEDBTZParams) (J : ℝ) := π * J / p.κ

def rotOmega (J r : ℝ) := J / (2 * r^2)

def rotTemp (p : NLEDBTZParams) (q J r : ℝ) :=
  p.temp q r - J^2 / (8 * π * r^3)

theorem rot_affine (p : NLEDBTZParams) (M q J r : ℝ) :
    rotMetric p M q J r = p.κ / π * (rotMassFn p q J r - p.physMass M) := by
  have := p.hκ
  rw [rotMetric, metric_eq_affine, affineBlackening, rotMassFn]
  generalize J^2 / (4 * r^2) = z
  field_simp
  ring

theorem rot_horizon_iff (p : NLEDBTZParams) (M q J r : ℝ) :
    rotMetric p M q J r = 0 ↔ rotMassFn p q J r = p.physMass M := by
  rw [rot_affine, mul_eq_zero, sub_eq_zero, or_iff_right (div_pos p.hκ pi_pos).ne']

/-- With P^{rt} = q/r the only current is angular. Its contraction with
the electric two-form vanishes, since the latter has no angular index. -/
theorem angular_current (q J : ℝ) (hr : 0 < r) :
    deriv (fun x => q * rotOmega J x) r / r = -(q * J) / r^4 := by
  have d := (hasDerivAt_const r J).div (((hasDerivAt_id' r).pow 2).const_mul 2)
    (by positivity)
  unfold rotOmega
  rw [(d.const_mul q).deriv]
  field_simp
  ring

private lemma spin_curve {R j : ℝ → ℝ} {s : ℝ}
    (hR : DifferentiableAt ℝ R s) (hj : DifferentiableAt ℝ j s) (hr : 0 < R s) :
    HasDerivAt (fun t => j t ^ 2 / (4 * R t ^ 2))
      (rotOmega (j s) (R s) * deriv j s - j s ^ 2 / (2 * R s ^ 3) * deriv R s) s := by
  convert (hj.hasDerivAt.pow 2).div ((hR.hasDerivAt.pow 2).const_mul 4) (by positivity) using 1
  unfold rotOmega
  field_simp
  ring

theorem rot_first_law {R z j : ℝ → ℝ} {s : ℝ}
    (hR : DifferentiableAt ℝ R s) (hz : DifferentiableAt ℝ z s)
    (hj : DifferentiableAt ℝ j s) (h : p.IsRealSector (z s)) (hr : 0 < R s) :
    HasDerivAt (fun t => rotMassFn p (z t) (j t) (R t))
      (rotTemp p (z s) (j s) (R s) * deriv (fun t => p.entropy (R t)) s +
       p.potential (z s) (R s) * deriv (fun t => physCharge (z t)) s +
       rotOmega (j s) (R s) * deriv (fun t => physAngMom p (j t)) s) s := by
  convert (first_law hR hz h hr).add ((spin_curve hR hj hr).const_mul (π / p.κ)) using 1
  unfold entropy physAngMom rotTemp
  rw [(hR.hasDerivAt.const_mul _).deriv, ((hj.hasDerivAt.const_mul π).div_const _).deriv]
  have := p.hκ
  field_simp
  ring

theorem rot_radial (h : p.IsRealSector q) (hr : 0 < r) :
    HasDerivAt (rotMassFn p q J) (π / p.κ * (slopeF p q r - J^2 / (2*r^3))) r := by
  have d := spin_curve (differentiableAt_id' (x := r)) (differentiableAt_const J) hr
  simp only [deriv_const', deriv_id'', mul_zero, mul_one] at d
  convert (mass_deriv h hr).add (d.const_mul (π / p.κ)) using 1
  ring

theorem rot_metric_deriv (M J : ℝ) (h : p.IsRealSector q) (hr : 0 < r) :
    HasDerivAt (rotMetric p M q J) (4 * π * rotTemp p q J r) r := by
  convert (((rot_radial (J := J) h hr).sub_const (p.physMass M)).const_mul (p.κ / π)) using 1
  · funext t
    exact rot_affine p M q J t
  · rw [slope_temp, rotTemp]
    have := p.hκ
    field_simp
    ring

theorem rot_charge_deriv (J : ℝ) (h : p.IsRealSector q) (hr : 0 < r) :
    HasDerivAt (fun z => rotMassFn p z J r) (2 * π * p.potential q r) q :=
  (mass_charge_deriv h hr).add_const _

theorem rot_spin_deriv (p : NLEDBTZParams) (q J : ℝ) (hr : 0 < r) :
    HasDerivAt (fun j => rotMassFn p q j r) (rotOmega J r * (π / p.κ)) J := by
  convert ((((hasDerivAt_id' J).pow 2).div_const (4*r^2)).const_mul (π / p.κ)).const_add
    (p.massFn q r) using 1
  have := p.hκ
  unfold rotOmega
  field_simp
  ring

theorem rot_physical_spin_deriv (p : NLEDBTZParams) (q J : ℝ) (hr : 0 < r) :
    HasDerivAt (fun L => rotMassFn p q (p.κ / π * L) r) (rotOmega J r) (physAngMom p J) := by
  have hk := p.hκ
  have hp := pi_pos
  have e : p.κ / π * physAngMom p J = J := by unfold physAngMom; field_simp; ring
  have d := (rot_spin_deriv p q (p.κ / π * physAngMom p J) hr).comp (physAngMom p J)
    ((hasDerivAt_id' _).const_mul (p.κ / π))
  rw [e] at d
  convert d using 1
  field_simp

theorem rot_homogeneous (p : NLEDBTZParams) (q J r : ℝ) {c : ℝ} (hc : 0 < c) :
    rotMassFn p (c*q) (c^2*J) (c*r) = c^2 * rotMassFn p q J r := by
  unfold rotMassFn
  rw [mass_homogeneous p q r hc]
  by_cases hr : r = 0
  · simp [hr]
  have := p.hκ
  field_simp
  ring

theorem rot_smarr (p : NLEDBTZParams) (q J r : ℝ) :
    2 * rotMassFn p q J r = rotTemp p q J r * p.entropy r +
      p.potential q r * physCharge q + 2 * rotOmega J r * physAngMom p J := by
  rw [rotMassFn, smarr]
  unfold rotTemp rotOmega entropy physAngMom
  by_cases hr : r = 0
  · simp [hr]
  have := p.hκ
  field_simp
  ring


/-! ## Emission along a simple rotating branch -/

private theorem entropy_integral {S K : ℝ → ℝ} {a b : ℝ}
    (hd : ∀ x ∈ uIcc a b, HasDerivAt S (-(K x)) x)
    (hi : IntervalIntegrable K MeasureTheory.volume a b) :
    (∫ x in a..b, K x) = -(S b - S a) := by
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f' := fun x => -K x) hd hi.neg
  rw [intervalIntegral.integral_neg] at e
  rw [← e, neg_neg]

def horizonEnergy (Φ Ω dQ dJ : ℝ) := 1 - Φ*dQ - Ω*dJ

theorem channel_sign {Φ Ω dQ dJ T : ℝ} (ht : 0 < T) :
    (0 < horizonEnergy Φ Ω dQ dJ / T ↔ Φ*dQ + Ω*dJ < 1) ∧
    (horizonEnergy Φ Ω dQ dJ / T < 0 ↔ 1 < Φ*dQ + Ω*dJ) := by
  rw [div_pos_iff_of_pos_right ht, div_lt_iff₀ ht, zero_mul]
  unfold horizonEnergy
  constructor <;> constructor <;> intro e <;> linarith

/-- Emitted charge and angular momentum are physical quantities. The identity
also holds across a change of channel sign if the temperature stays nonzero. -/
theorem rotating_kpw {R z j Qem Jem : ℝ → ℝ} {E : ℝ}
    (path : ∀ s ∈ uIcc 0 E, DifferentiableAt ℝ R s ∧ DifferentiableAt ℝ z s ∧
      DifferentiableAt ℝ j s ∧ p.IsRealSector (z s) ∧ 0 < R s ∧
      rotTemp p (z s) (j s) (R s) ≠ 0 ∧
      HasDerivAt (fun t => rotMassFn p (z t) (j t) (R t)) (-1) s ∧
      HasDerivAt (fun t => physCharge (z t)) (-deriv Qem s) s ∧
      HasDerivAt (fun t => physAngMom p (j t)) (-deriv Jem s) s)
    (hi : IntervalIntegrable (fun s => horizonEnergy (p.potential (z s) (R s))
      (rotOmega (j s) (R s)) (deriv Qem s) (deriv Jem s) /
        rotTemp p (z s) (j s) (R s)) MeasureTheory.volume 0 E) :
    1/2 * (∫ s in (0:ℝ)..E, horizonEnergy (p.potential (z s) (R s))
      (rotOmega (j s) (R s)) (deriv Qem s) (deriv Jem s) /
        rotTemp p (z s) (j s) (R s)) = -(1/2) * (p.entropy (R E) - p.entropy (R 0)) := by
  rw [entropy_integral (S := fun s => p.entropy (R s)) _ hi]
  · ring
  intro s hs
  obtain ⟨hr,hz,hj,h,hp,ht,hm,hQ,hJ⟩ := path s hs
  have e := (rot_first_law hr hz hj h hp).unique hm
  rw [hQ.deriv,hJ.deriv] at e
  have d : DifferentiableAt ℝ (fun t => p.entropy (R t)) s := hr.const_mul _
  convert d.hasDerivAt using 1
  rw [← neg_div, div_eq_iff ht]
  unfold horizonEnergy
  linarith

/-! ## The centrifugal barrier -/

theorem shift_pos (p : NLEDBTZParams) (q : ℝ) (hj : J ≠ 0) (hr : 0 < r) :
    p.massFn q r < rotMassFn p q J r :=
  lt_add_of_pos_right _ (mul_pos (div_pos pi_pos p.hκ) (by positivity))

theorem static_zero_limit (p : NLEDBTZParams) (q : ℝ) :
    Tendsto (p.massFn q) (𝓝[>] 0) (𝓝 0) := by
  have hc : Continuous (p.massFn q) := by
    by_cases hq : q = 0
    · unfold massFn
      simp only [hq, mul_zero, zero_mul, zero_div, sub_zero]
      fun_prop
    have he : p.massFn q = fun t => π / p.κ * (t^2 / p.ℓ^2 -
        (2 * √2 * p.κ * q / p.γ) * (t * log (logArg p q 1) + t * log t)) := by
      funext t
      by_cases ht : t = 0
      · simp [ht]
      have hb := p.hβ
      have hg := p.hγ
      have hn : logArg p q 1 ≠ 0 := by unfold logArg; positivity
      change π / p.κ * (_ - _ * log (logArg p q t)) = _
      rw [show logArg p q t = logArg p q 1 * t by unfold logArg; ring, log_mul hn ht]
      ring
    rw [he]
    exact continuous_const.mul ((continuous_id'.pow 2 |>.div_const _).sub
      (continuous_const.mul ((continuous_id'.mul continuous_const).add Real.continuous_mul_log)))
  simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))

theorem spin_barrier (p : NLEDBTZParams) (q : ℝ) (hj : J ≠ 0) :
    Tendsto (rotMassFn p q J) (𝓝[>] 0) atTop := by
  apply (static_zero_limit p q).add_atTop
  have d : Tendsto (fun r : ℝ => (r⁻¹)^2) (𝓝[>] 0) atTop :=
    (tendsto_pow_atTop (by norm_num : (2:ℕ) ≠ 0)).comp tendsto_inv_nhdsGT_zero
  apply (d.const_mul_atTop (mul_pos (div_pos pi_pos p.hκ)
    (show 0 < J^2 / 4 by positivity))).congr
  intro x
  ring

/-- Positive stationary radii are sections of this curve at height J². -/
def spinProfile (p : NLEDBTZParams) (q r : ℝ) := 2*r^3 * slopeF p q r

def profileFactor (p : NLEDBTZParams) (q r : ℝ) :=
  3 * slopeF p q r + 2 * (r - turnRadius p q) / p.ℓ^2

theorem profile_deriv (h : p.IsRealSector q) (hr : 0 < r) :
    HasDerivAt (spinProfile p q) (2*r^2 * profileFactor p q r) r := by
  convert (((hasDerivAt_id' r).pow 3).const_mul 2).mul (slope_deriv h hr) using 1
  rw [profileFactor, curvature_eq p q hr]
  have := p.hℓ
  field_simp
  ring

lemma factor_deriv (h : p.IsRealSector q) (hr : 0 < r) :
    HasDerivAt (profileFactor p q) ((8*r - 6*turnRadius p q) / (p.ℓ^2*r)) r := by
  convert ((slope_deriv h hr).const_mul 3).add
    ((((hasDerivAt_id' r).sub_const (turnRadius p q)).const_mul 2).div_const (p.ℓ^2)) using 1
  rw [curvature_eq p q hr]
  have := p.hℓ
  field_simp
  ring

lemma profile_continuous (h : p.IsRealSector q) : Continuous (spinProfile p q) := by
  have e : spinProfile p q = fun t => 2*t^2 * (p.κ / π * p.massFn q t +
      t^2 / p.ℓ^2 - 2 * √2 * p.κ * q / p.γ * t) := by
    funext t
    have := p.hκ
    have := p.hℓ
    have hg := p.hγ
    unfold spinProfile slopeF logArg massFn
    field_simp
    ring
  rw [e]
  have := mass_continuous h
  fun_prop


/-- A sharp threshold, specified by a unique interior peak before the static maximum. -/
structure Peak (p : NLEDBTZParams) (q A c : ℝ) : Prop where
  pos : 0 < c
  lt : c < A
  branch : c < 3 * turnRadius p q / 4
  critical : profileFactor p q c = 0
  rise : StrictMonoOn (spinProfile p q) (Icc 0 c)
  fall : StrictAntiOn (spinProfile p q) (Icc c A)

@[simp] lemma profile_zero (p : NLEDBTZParams) (q : ℝ) : spinProfile p q 0 = 0 := by
  simp [spinProfile]

lemma peak_exists {A : ℝ} (h : p.IsRealSector q) (ha : 0 < A)
    (hat : A < turnRadius p q) (ea : slopeF p q A = 0) : ∃ c, Peak p q A c := by
  have hc := profile_continuous h
  have endpt : spinProfile p q 0 = spinProfile p q A := by
    rw [profile_zero, spinProfile, ea, mul_zero]
  obtain ⟨c,⟨h0,hcA⟩,ec⟩ := exists_hasDerivAt_eq_zero ha hc.continuousOn endpt
    (f' := fun x => 2*x^2 * profileFactor p q x) (fun _ hx => profile_deriv h hx.1)
  have ez : profileFactor p q c = 0 := (mul_eq_zero.mp ec).resolve_left (by positivity)
  let d := 3 * turnRadius p q / 4
  have hd : 0 < d := by dsimp [d]; linarith
  have hl := p.hℓ
  have down : StrictAntiOn (profileFactor p q) (Ioc 0 d) := by
    apply strictAntiOn_of_deriv_neg (convex_Ioc _ _)
    · exact fun _ hx => (factor_deriv h hx.1).continuousAt.continuousWithinAt
    rw [interior_Ioc]
    intro x hx
    rw [(factor_deriv h hx.1).deriv]
    exact div_neg_of_neg_of_pos (by dsimp [d] at hx; linarith [hx.2])
      (mul_pos (sq_pos_of_pos hl) hx.1)
  have up : StrictMonoOn (profileFactor p q) (Ici d) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _)
    · exact fun _ hx => (factor_deriv h (hd.trans_le hx)).continuousAt.continuousWithinAt
    rw [interior_Ici]
    intro x hx
    have hx' : d < x := hx
    rw [(factor_deriv h (hd.trans hx')).deriv]
    exact div_pos (by dsimp [d] at hx'; linarith)
      (mul_pos (sq_pos_of_pos hl) (hd.trans hx'))
  have neg : profileFactor p q A < 0 := by
    rw [profileFactor, ea, mul_zero, zero_add]
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg two_pos (sub_neg.mpr hat)) (by positivity)
  have right : ∀ x, d ≤ x → x < A → profileFactor p q x < 0 :=
    fun _ hx hxa => (up hx (hx.trans hxa.le) hxa).trans neg
  have hcd : c < d := lt_of_not_ge fun e => (right c e hcA).ne ez
  refine ⟨c,h0,hcA,hcd,ez,?_,?_⟩
  · apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hc.continuousOn
    rw [interior_Icc]
    intro x hx
    rw [(profile_deriv h hx.1).deriv]
    exact mul_pos (mul_pos two_pos (sq_pos_of_pos hx.1))
      (ez.symm.trans_lt (down ⟨hx.1,(hx.2.trans hcd).le⟩ ⟨h0,hcd.le⟩ hx.2))
  · apply strictAntiOn_of_deriv_neg (convex_Icc _ _) hc.continuousOn
    rw [interior_Icc]
    intro x hx
    have hp := h0.trans hx.1
    rw [(profile_deriv h hp).deriv]
    apply mul_neg_of_pos_of_neg (by positivity)
    rcases le_total x d with he|he
    · exact (down ⟨h0,hcd.le⟩ ⟨hp,he⟩ hx.1).trans_eq ez
    · exact right x he hx.2

lemma radial_sign (h : p.IsRealSector q) (hr : 0 < r) :
    deriv (rotMassFn p q J) r =
      (π / p.κ / (2*r^3)) * (spinProfile p q r - J^2) := by
  rw [(rot_radial h hr).deriv, spinProfile]
  rw [div_eq_mul_inv (π / p.κ), mul_assoc (π / p.κ)]
  congr 1
  field_simp
  ring

/-- The outer stationary point survives for every nonzero spin. -/
lemma outer_crossing {B : ℝ} (h : p.IsRealSector q) (hq : 0 < q/p.γ)
    (ht : turnRadius p q < B) (eB : slopeF p q B = 0) (hj : J ≠ 0) :
    ∃ z, B < z ∧ spinProfile p q z = J^2 ∧
      StrictMonoOn (spinProfile p q) (Ici B) := by
  have hb := (turn_pos hq).trans ht
  have inc := slope_increasing h hq
  have hp : StrictMonoOn (spinProfile p q) (Ici B) := by
    intro x hx y hy hxy
    have px := hb.trans_le hx
    have hx' : turnRadius p q ≤ x := ht.le.trans hx
    have hy' := hx'.trans hxy.le
    exact mul_lt_mul_of_le_of_lt_of_nonneg_of_pos
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ px.le hxy.le 3) two_pos.le)
      (inc hx' hy' hxy) (eB.symm.le.trans (inc.monotoneOn ht.le hx' hx))
      (by have := px.trans hxy; positivity)
  have he := eB.symm.trans_lt (inc ht.le (ht.le.trans (lt_add_one B).le) (lt_add_one B))
  have lim : Tendsto (fun t : ℝ => 2*t^3 * slopeF p q (B+1)) atTop atTop :=
    ((tendsto_pow_atTop (by norm_num : (3:ℕ) ≠ 0)).const_mul_atTop two_pos).atTop_mul_const he
  obtain ⟨t,ht',hv⟩ := ((eventually_gt_atTop (B+1)).and
    (lim.eventually (eventually_gt_atTop (J^2)))).exists
  have bt := (lt_add_one B).trans ht'
  have et : J^2 < spinProfile p q t := hv.trans_le (mul_le_mul_of_nonneg_left
    (inc (ht.le.trans (lt_add_one B).le) (ht.le.trans bt.le) ht').le
    (by have := hb.trans bt; positivity))
  have eb : spinProfile p q B < J^2 := by
    rw [spinProfile, eB, mul_zero]
    exact sq_pos_of_ne_zero hj
  obtain ⟨z,hz,ez⟩ := intermediate_value_Ioo bt.le (profile_continuous h).continuousOn
    (show J^2 ∈ Ioo _ _ from ⟨eb,et⟩)
  exact ⟨z,hz.1,ez,hp⟩

lemma middle_nonpos (h : p.IsRealSector q) (hq : 0 < q/p.γ)
    (b : Branches p u v) (hr : r ∈ Icc (p.statRadius q u) (p.statRadius q v)) :
    spinProfile p q r ≤ 0 := by
  obtain ⟨ha,hat,htb⟩ := stat_order hq b.left b.right b.below
  have hp := ha.trans_le hr.1
  apply mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 2*r^3 by positivity)
  rcases le_total r (turnRadius p q) with e|e
  · exact (slope_decreasing h).antitoneOn ⟨ha,hat.le⟩ ⟨hp,e⟩ hr.1 |>.trans_eq
      (stat_slope hq b.principal)
  · exact (slope_increasing h hq).monotoneOn e htb.le hr.2 |>.trans_eq (stat_slope hq b.lower)


variable {x y z c : ℝ}

def criticalSpin (p : NLEDBTZParams) (q c : ℝ) := √(spinProfile p q c)

lemma Peak.height {A : ℝ} (k : Peak p q A c) :
    0 < spinProfile p q c := by
  rw [← profile_zero p q]
  exact k.rise (left_mem_Icc.mpr k.pos.le) (right_mem_Icc.mpr k.pos.le) k.pos

theorem spin_threshold (h : p.IsMultiHorizonSector q) (b : Branches p u v) :
    ∃ c, Peak p q (p.statRadius q u) c ∧ 0 < criticalSpin p q c ∧
      ∀ J : ℝ, |J| = criticalSpin p q c → deriv (rotMassFn p q J) c = 0 ∧
        deriv (spinProfile p q) c = 0 := by
  obtain ⟨ha,hat,_⟩ := stat_order h.1 b.left b.right b.below
  have hs := isRealSector_of_multiHorizon h
  obtain ⟨c,k⟩ := peak_exists hs ha hat (stat_slope h.1 b.principal)
  refine ⟨c,k,sqrt_pos.mpr k.height,?_⟩
  intro j hj
  rw [radial_sign hs k.pos, ← sq_abs j, hj, criticalSpin, sq_sqrt k.height.le,
    (profile_deriv hs k.pos).deriv, k.critical, sub_self, mul_zero, mul_zero]
  exact ⟨rfl,rfl⟩

/-- Exact critical spin and principal Lambert branch. -/
theorem fold_formula {A : ℝ} (h : p.IsMultiHorizonSector q) (k : Peak p q A c) :
    criticalSpin p q c ^ 2 = 4*c^3*(turnRadius p q - c)/(3*p.ℓ^2) ∧
    IsLambertW0 (-(4/(3*p.couplingB)) * exp (-(4/3)))
      (-(4*c/(3*turnRadius p q))) := by
  have ht := turn_pos h.1
  have hl := p.hℓ
  have hk := p.hκ
  have hg := p.hγ
  have hb := h.2.1
  have hq := charge_ne (isRealSector_of_multiHorizon h)
  have hc := k.critical
  unfold profileFactor at hc
  constructor
  · rw [criticalSpin, sq_sqrt k.height.le, spinProfile]
    linear_combination (norm := ring) 2*c^3/3 * hc
  have arg : logArg p q c = p.couplingB * c / turnRadius p q := by
    unfold logArg couplingB turnRadius
    field_simp
    ring
  have form : slopeF p q c = 2/p.ℓ^2 *
      (c - turnRadius p q * (log (logArg p q c) + 1)) := by
    unfold slopeF turnRadius
    field_simp
    ring
  rw [form] at hc
  have eq : -(4*c/(3*turnRadius p q)) = -(4/3) - log (logArg p q c) := by
    field_simp at hc ⊢
    linarith
  refine ⟨?_,?_⟩
  · unfold IsLambertW
    rw [eq, exp_sub, exp_log (logArg_pos (isRealSector_of_multiHorizon h) k.pos)]
    rw [← eq, arg]
    have hp := k.pos
    have hB := h.2.2.1
    have hB' : 0 < p.couplingB := by linarith
    field_simp
    ring
  · rw [neg_le_neg_iff, div_le_iff₀ (by positivity)]
    linarith [k.branch]

lemma rot_cont (J : ℝ) (h : p.IsRealSector q) :
    ContinuousOn (rotMassFn p q J) (Ioi 0) :=
  fun _ ht => (rot_radial h ht).continuousAt.continuousWithinAt

private lemma radial_neg (h : p.IsRealSector q) (hr : 0 < r)
    (e : spinProfile p q r < J^2) : deriv (rotMassFn p q J) r < 0 := by
  rw [radial_sign h hr]
  exact mul_neg_of_pos_of_neg (div_pos (div_pos pi_pos p.hκ) (by positivity)) (sub_neg.mpr e)

private lemma radial_pos (h : p.IsRealSector q) (hr : 0 < r)
    (e : J^2 < spinProfile p q r) : 0 < deriv (rotMassFn p q J) r := by
  rw [radial_sign h hr]
  exact mul_pos (div_pos (div_pos pi_pos p.hκ) (by positivity)) (sub_pos.mpr e)

private lemma outer_signs (h : p.IsMultiHorizonSector q) (b : Branches p u v) (hj : J ≠ 0) :
    ∃ z, p.statRadius q v < z ∧
      (∀ t ∈ Ico (p.statRadius q u) z, deriv (rotMassFn p q J) t < 0) ∧
      (∀ t ∈ Ioi z, 0 < deriv (rotMassFn p q J) t) := by
  have hs := isRealSector_of_multiHorizon h
  obtain ⟨ha,hat,htb⟩ := stat_order h.1 b.left b.right b.below
  obtain ⟨z,hz,ez,inc⟩ := outer_crossing hs h.1 htb (stat_slope h.1 b.lower) hj
  refine ⟨z,hz,?_,?_⟩
  · intro t ht
    apply radial_neg hs (ha.trans_le ht.1)
    rcases le_total t (p.statRadius q v) with e|e
    · exact lt_of_le_of_lt (middle_nonpos hs h.1 b ⟨ht.1,e⟩) (sq_pos_of_ne_zero hj)
    · exact (inc e hz.le ht.2).trans_eq ez
  · intro t ht
    exact radial_pos hs (((ha.trans hat).trans htb).trans (hz.trans ht))
      (ez.symm.trans_lt (inc hz.le (hz.trans ht).le ht))

structure FourBranches (f : ℝ → ℝ) (x y z : ℝ) : Prop where
  pos : 0 < x
  xy : x < y
  yz : y < z
  first : StrictAntiOn f (Ioc 0 x)
  second : StrictMonoOn f (Icc x y)
  third : StrictAntiOn f (Icc y z)
  last : StrictMonoOn f (Ici z)

lemma FourBranches.extrema {f : ℝ → ℝ} (g : FourBranches f x y z) :
    IsLocalMin f x ∧ IsLocalMax f y ∧ IsLocalMin f z :=
  ⟨isLocalMin_of_anti_mono g.pos g.xy g.first.antitoneOn
    (g.second.monotoneOn.mono Ico_subset_Icc_self),
   isLocalMax_of_mono_anti g.xy g.yz (g.second.monotoneOn.mono Ioc_subset_Icc_self)
    (g.third.antitoneOn.mono Ico_subset_Icc_self),
   isLocalMin_of_anti_mono g.yz (lt_add_one _) (g.third.antitoneOn.mono Ioc_subset_Icc_self)
    (g.last.monotoneOn.mono Ico_subset_Ici_self)⟩

/-- The two inner extrema lie strictly inside the old maximum.
The final minimum lies strictly outside the old minimum. -/
theorem subcritical (h : p.IsMultiHorizonSector q) (b : Branches p u v)
    (k : Peak p q (p.statRadius q u) c) (hj : J ≠ 0) (small : |J| < criticalSpin p q c) :
    ∃ x y z, x < c ∧ c < y ∧ y < p.statRadius q u ∧ p.statRadius q v < z ∧
      FourBranches (rotMassFn p q J) x y z := by
  have hs := isRealSector_of_multiHorizon h
  have cont := (profile_continuous hs).continuousOn
    (s := Icc 0 c)
  have lo : spinProfile p q 0 < J^2 := by simpa using sq_pos_of_ne_zero hj
  have high : J^2 < spinProfile p q c := by
    have e := pow_lt_pow_left₀ small (abs_nonneg J) (by norm_num : (2:ℕ) ≠ 0)
    rwa [sq_abs, criticalSpin, sq_sqrt k.height.le] at e
  have low : spinProfile p q (p.statRadius q u) < J^2 := by
    rw [spinProfile, stat_slope h.1 b.principal, mul_zero]
    exact sq_pos_of_ne_zero hj
  obtain ⟨x,⟨hx,hxc⟩,ex⟩ := intermediate_value_Ioo k.pos.le cont
    (show J^2 ∈ Ioo _ _ from ⟨lo,high⟩)
  obtain ⟨y,⟨hcy,hya⟩,ey⟩ := intermediate_value_Ioo' k.lt.le
    (profile_continuous hs).continuousOn (show J^2 ∈ Ioo _ _ from ⟨low,high⟩)
  obtain ⟨z,hz,neg,pos⟩ := outer_signs h b hj
  obtain ⟨_,hat,htb⟩ := stat_order h.1 b.left b.right b.below
  have hy := k.pos.trans hcy
  have hyz := (hya.trans hat).trans (htb.trans hz)
  have hc := rot_cont J hs
  refine ⟨x,y,z,hxc,hcy,hya,hz,hx,hxc.trans hcy,hyz,?_,?_,?_,?_⟩
  · apply strictAntiOn_of_deriv_neg (convex_Ioc _ _) (hc.mono Ioc_subset_Ioi_self)
    rw [interior_Ioc]
    intro t ht
    exact radial_neg hs ht.1 ((k.rise ⟨ht.1.le,(ht.2.trans hxc).le⟩
      ⟨hx.le,hxc.le⟩ ht.2).trans_eq ex)
  · apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (hc.mono fun _ ht => hx.trans_le ht.1)
    rw [interior_Icc]
    intro t ht
    apply radial_pos hs (hx.trans ht.1)
    rcases le_total t c with e|e
    · exact ex.symm.trans_lt (k.rise ⟨hx.le,hxc.le⟩ ⟨(hx.trans ht.1).le,e⟩ ht.1)
    · exact ey.symm.trans_lt (k.fall ⟨e,(ht.2.trans hya).le⟩ ⟨hcy.le,hya.le⟩ ht.2)
  · apply strictAntiOn_of_deriv_neg (convex_Icc _ _) (hc.mono fun _ ht => hy.trans_le ht.1)
    rw [interior_Icc]
    intro t ht
    rcases le_total t (p.statRadius q u) with e|e
    · exact radial_neg hs (hy.trans ht.1)
        ((k.fall ⟨hcy.le,hya.le⟩ ⟨(hcy.trans ht.1).le,e⟩ ht.1).trans_eq ey)
    · exact neg t ⟨e,ht.2⟩
  · apply strictMonoOn_of_deriv_pos (convex_Ici _) (hc.mono fun _ ht => (hy.trans hyz).trans_le ht)
    rwa [interior_Ici]


/-- Above the fold there is one critical point, a minimum beyond the
static outer minimum. -/
theorem supercritical (h : p.IsMultiHorizonSector q) (b : Branches p u v)
    (k : Peak p q (p.statRadius q u) c) (large : criticalSpin p q c < |J|) :
    ∃ z, p.statRadius q v < z ∧
      (∀ t, 0 < t → (deriv (rotMassFn p q J) t = 0 ↔ t = z)) ∧
      StrictAntiOn (rotMassFn p q J) (Ioc 0 z) ∧ StrictMonoOn (rotMassFn p q J) (Ici z) := by
  have hs := isRealSector_of_multiHorizon h
  have hj := abs_pos.mp ((sqrt_pos.mpr k.height).trans large)
  have high : spinProfile p q c < J^2 := by
    have e := pow_lt_pow_left₀ large (sqrt_nonneg _) (by norm_num : (2:ℕ) ≠ 0)
    rwa [sq_abs, criticalSpin, sq_sqrt k.height.le] at e
  obtain ⟨z,hz,neg,pos⟩ := outer_signs h b hj
  obtain ⟨ha,hat,htb⟩ := stat_order h.1 b.left b.right b.below
  have hp := (ha.trans hat).trans (htb.trans hz)
  have left : ∀ t ∈ Ioo 0 z, deriv (rotMassFn p q J) t < 0 := by
    intro t ht
    rcases le_total (p.statRadius q u) t with e|e
    · exact neg t ⟨e,ht.2⟩
    apply radial_neg hs ht.1
    apply lt_of_le_of_lt _ high
    rcases le_total t c with he|he
    · exact k.rise.monotoneOn ⟨ht.1.le,he⟩ ⟨k.pos.le,le_rfl⟩ he
    · exact k.fall.antitoneOn ⟨le_rfl,k.lt.le⟩ ⟨he,e⟩ he
  have hc := rot_cont J hs
  have down := strictAntiOn_of_deriv_neg (convex_Ioc 0 z) (hc.mono Ioc_subset_Ioi_self)
    (by rwa [interior_Ioc])
  have up := strictMonoOn_of_deriv_pos (convex_Ici z) (hc.mono fun _ ht => hp.trans_le ht)
    (by rwa [interior_Ici])
  have hm := isLocalMin_of_anti_mono hp (lt_add_one z) down.antitoneOn
    (up.monotoneOn.mono Ico_subset_Ici_self)
  refine ⟨z,hz,?_,down,up⟩
  intro t ht
  refine ⟨fun et => ?_,fun e => e.symm ▸ hm.deriv_eq_zero⟩
  rcases lt_trichotomy t z with he|he|he
  · exact False.elim ((left t ⟨ht,he⟩).ne et)
  · exact he
  · exact False.elim ((pos t he).ne' et)

private lemma inner_root (h : p.IsRealSector q) (hj : J ≠ 0) (hx : 0 < x)
    (hm : rotMassFn p q J x < M) : ∃ a, 0 < a ∧ a < x ∧ rotMassFn p q J a = M := by
  obtain ⟨t,⟨ht,htx⟩,et⟩ := ((show ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Ioo 0 x from
    Ioo_mem_nhdsGT hx).and ((spin_barrier p q hj).eventually (eventually_gt_atTop M))).exists
  obtain ⟨a,ha,ea⟩ := intermediate_value_Ioo' htx.le
    ((rot_cont J h).mono (Icc_subset_Ioi_iff htx.le |>.mpr ht))
    (show M ∈ Ioo _ _ from ⟨hm,et⟩)
  exact ⟨a,ht.trans ha.1,ha.2,ea⟩

private lemma outer_root (h : p.IsRealSector q) (hj : J ≠ 0) (hz : 0 < z)
    (hm : rotMassFn p q J z < M) : ∃ a, z < a ∧ rotMassFn p q J a = M := by
  obtain ⟨t,ht,et⟩ := mass_above h z M
  obtain ⟨a,ha,ea⟩ := intermediate_value_Ioo ht.le
    ((rot_cont J h).mono (Icc_subset_Ioi_iff ht.le |>.mpr hz))
    (show M ∈ Ioo _ _ from ⟨hm,et.trans (shift_pos p q hj (hz.trans ht))⟩)
  exact ⟨a,ha.1,ea⟩

/-- Full open four-horizon mass window and exhaustive root count. -/
theorem four_horizons (h : p.IsRealSector q) (hj : J ≠ 0)
    (g : FourBranches (rotMassFn p q J) x y z) :
    let f := rotMassFn p q J
    max (f x) (f z) < f y ∧ ∀ m ∈ Ioo (max (f x) (f z)) (f y),
      ∃ a b d e, 0 < a ∧ a < b ∧ b < d ∧ d < e ∧
        ∀ t, 0 < t → (rotMetric p (p.κ / π * m) q J t = 0 ↔
          t = a ∨ t = b ∨ t = d ∨ t = e) := by
  let f := rotMassFn p q J
  have hx := g.pos
  have hy := hx.trans g.xy
  have hz := hy.trans g.yz
  refine ⟨max_lt (g.second (left_mem_Icc.mpr g.xy.le) (right_mem_Icc.mpr g.xy.le) g.xy)
    (g.third (left_mem_Icc.mpr g.yz.le) (right_mem_Icc.mpr g.yz.le) g.yz),?_⟩
  intro m hm
  obtain ⟨mx,mz⟩ := max_lt_iff.mp hm.1
  obtain ⟨a,ha,hax,ea⟩ := inner_root h hj hx mx
  obtain ⟨b,hb,eb⟩ := intermediate_value_Ioo g.xy.le
    ((rot_cont J h).mono ((Icc_subset_Ioi_iff g.xy.le).mpr hx))
    (show m ∈ Ioo (f x) (f y) from ⟨mx,hm.2⟩)
  obtain ⟨d,hd,ed⟩ := intermediate_value_Ioo' g.yz.le
    ((rot_cont J h).mono ((Icc_subset_Ioi_iff g.yz.le).mpr hy))
    (show m ∈ Ioo (f z) (f y) from ⟨mz,hm.2⟩)
  obtain ⟨e,he,ee⟩ := outer_root h hj hz mz
  refine ⟨a,b,d,e,ha,hax.trans hb.1,hb.2.trans hd.1,hd.2.trans he,?_⟩
  intro t ht
  rw [rot_horizon_iff, physMass_inverse]
  constructor
  · intro et
    rcases le_total t x with h1|h1
    · exact Or.inl (g.first.injOn ⟨ht,h1⟩ ⟨ha,hax.le⟩ (et.trans ea.symm))
    right
    rcases le_total t y with h2|h2
    · exact Or.inl (g.second.injOn ⟨h1,h2⟩ (Ioo_subset_Icc_self hb) (et.trans eb.symm))
    right
    rcases le_total t z with h3|h3
    · exact Or.inl (g.third.injOn ⟨h2,h3⟩ (Ioo_subset_Icc_self hd) (et.trans ed.symm))
    · exact Or.inr (g.last.injOn h3 he.le (et.trans ee.symm))
  · rintro (rfl|rfl|rfl|rfl)
    · exact ea
    · exact eb
    · exact ed
    · exact ee

/-- Classification by physical mass when the profile has a single well. -/
theorem two_horizons (h : p.IsRealSector q) (hj : J ≠ 0) (hz : 0 < z)
    (down : StrictAntiOn (rotMassFn p q J) (Ioc 0 z))
    (up : StrictMonoOn (rotMassFn p q J) (Ici z)) :
    let f := rotMassFn p q J
    (∀ t, 0 < t → t ≠ z → f z < f t) ∧
    ∀ m, f z < m → ∃ a b, 0 < a ∧ a < z ∧ z < b ∧
      ∀ t, 0 < t → (rotMetric p (p.κ / π * m) q J t = 0 ↔ t = a ∨ t = b) := by
  constructor
  · intro t ht he
    rcases lt_or_gt_of_ne he with e|e
    · exact down ⟨ht,e.le⟩ ⟨hz,le_rfl⟩ e
    · exact up left_mem_Ici e.le e
  intro m hm
  obtain ⟨a,ha,haz,ea⟩ := inner_root h hj hz hm
  obtain ⟨b,hb,eb⟩ := outer_root h hj hz hm
  refine ⟨a,b,ha,haz,hb,?_⟩
  intro t ht
  rw [rot_horizon_iff, physMass_inverse]
  constructor
  · intro et
    rcases le_total t z with e|e
    · exact Or.inl (down.injOn ⟨ht,e⟩ ⟨ha,haz.le⟩ (et.trans ea.symm))
    · exact Or.inr (up.injOn e hb.le (et.trans eb.symm))
  · rintro (rfl|rfl)
    · exact ea
    · exact eb


/-- The same positive threshold works for both regimes, with no choice of
Lambert roots, auxiliary radii or stationary points required from the caller. -/
theorem spin_regimes (h : p.IsMultiHorizonSector q) :
    ∃ Jcrit : ℝ, 0 < Jcrit ∧
    (∀ J : ℝ, 0 < |J| → |J| < Jcrit →
      ∃ lo hi : ℝ, 0 < lo ∧ lo < hi ∧ ∀ m ∈ Ioo lo hi,
        ∃ a b d e, 0 < a ∧ a < b ∧ b < d ∧ d < e ∧
          ∀ t, 0 < t → (rotMetric p (p.κ / π * m) q J t = 0 ↔
            t = a ∨ t = b ∨ t = d ∨ t = e)) ∧
    (∀ J : ℝ, Jcrit < |J| →
      ∃ z, 0 < z ∧ (∀ t, 0 < t → (deriv (rotMassFn p q J) t = 0 ↔ t = z)) ∧
        (∀ t, 0 < t → t ≠ z → rotMassFn p q J z < rotMassFn p q J t) ∧
        ∀ m, rotMassFn p q J z < m →
          ∃ a b, 0 < a ∧ a < z ∧ z < b ∧
            ∀ t, 0 < t → (rotMetric p (p.κ / π * m) q J t = 0 ↔ t = a ∨ t = b)) := by
  obtain ⟨u,v,b⟩ := branches_exist h.2.2.1
  obtain ⟨c,k,hc,_⟩ := spin_threshold h b
  obtain ⟨ha,hat,htb⟩ := stat_order h.1 b.left b.right b.below
  have hs := isRealSector_of_multiHorizon h
  refine ⟨criticalSpin p q c,hc,?_,?_⟩
  · intro j hj small
    obtain ⟨x,y,z,hxc,_,_,_,g⟩ := subcritical h b k (abs_pos.mp hj) small
    obtain ⟨gap,roots⟩ := four_horizons hs (abs_pos.mp hj) g
    have hx := (mass_monotonicity hs h.1 b).1 (left_mem_Icc.mpr ha.le)
      ⟨g.pos.le,(hxc.trans k.lt).le⟩ g.pos
    rw [mass_zero] at hx
    exact ⟨_,_,lt_max_of_lt_left (hx.trans (shift_pos p q (abs_pos.mp hj) g.pos)),gap,roots⟩
  · intro j large
    obtain ⟨z,hz,unique,down,up⟩ := supercritical h b k large
    have hp := ((ha.trans hat).trans htb).trans hz
    exact ⟨z,hp,unique,two_horizons hs (abs_pos.mp (hc.trans large)) hp down up⟩

/-! ## Advanced-time geometry and fluxes

Here m is already the physical mass. No stationarity or slow variation
is imposed on the mass or charge history. -/

section Dynamic

variable {m Q R : ℝ → ℝ} {s : ℝ}

def vaidya (p : NLEDBTZParams) (m Q : ℝ → ℝ) (s r : ℝ) :=
  p.κ / π * (p.massFn (Q s) r - m s)

def haywardKappa (p : NLEDBTZParams) (m Q R : ℝ → ℝ) (s : ℝ) :=
  deriv (vaidya p m Q s) (R s) / 2

def haywardTemp (p : NLEDBTZParams) (m Q R : ℝ → ℝ) (s : ℝ) :=
  haywardKappa p m Q R s / (2*π)

def luminosity (m : ℝ → ℝ) (s : ℝ) := -deriv m s

/-- Q parametrizes q, so the radiated current uses its physical normalization. -/
def chargeFlux (Q : ℝ → ℝ) (s : ℝ) := -deriv (fun t => physCharge (Q t)) s

def netFlux (p : NLEDBTZParams) (m Q R : ℝ → ℝ) (s : ℝ) :=
  luminosity m s - p.potential (Q s) (R s) * chargeFlux Q s

structure HorizonAt (p : NLEDBTZParams) (m Q R : ℝ → ℝ) (s : ℝ) : Prop where
  mass : DifferentiableAt ℝ m s
  charge : DifferentiableAt ℝ Q s
  radius : DifferentiableAt ℝ R s
  sector : p.IsRealSector (Q s)
  pos : 0 < R s
  horizon : ∀ᶠ t in 𝓝 s, vaidya p m Q t (R t) = 0

lemma vaidya_radial (m : ℝ → ℝ) (h : p.IsRealSector (Q s)) (hr : 0 < r) :
    HasDerivAt (vaidya p m Q s) (slopeF p (Q s) r) r := by
  convert (((mass_deriv h hr).sub_const (m s)).const_mul (p.κ / π)) using 1
  have := p.hκ
  have := pi_pos
  field_simp
  ring

theorem hayward_eq (h : HorizonAt p m Q R s) :
    haywardTemp p m Q R s = p.temp (Q s) (R s) := by
  rw [haywardTemp, haywardKappa, (vaidya_radial m h.sector h.pos).deriv, slope_temp]
  field_simp
  ring

lemma vaidya_time (h : HorizonAt p m Q R s) :
    HasDerivAt (fun t => vaidya p m Q t (R s)) (p.κ / π * netFlux p m Q R s) s := by
  convert ((((mass_charge_deriv h.sector h.pos).comp s h.charge.hasDerivAt).sub
    h.mass.hasDerivAt).const_mul (p.κ / π)) using 1
  unfold netFlux luminosity chargeFlux physCharge
  rw [(h.charge.hasDerivAt.const_mul _).deriv]
  ring

theorem dynamical_first_law (h : HorizonAt p m Q R s) :
    deriv m s = haywardTemp p m Q R s * deriv (fun t => p.entropy (R t)) s +
      p.potential (Q s) (R s) * deriv (fun t => physCharge (Q t)) s := by
  have eq : m =ᶠ[𝓝 s] (fun t => p.massFn (Q t) (R t)) := by
    filter_upwards [h.horizon] with t ht
    exact (sub_eq_zero.mp ((mul_eq_zero.mp ht).resolve_left (div_pos p.hκ pi_pos).ne')).symm
  rw [hayward_eq h]
  exact ((first_law h.radius h.charge h.sector h.pos).congr_of_eventuallyEq eq).deriv

lemma flux_balance (h : HorizonAt p m Q R s) :
    netFlux p m Q R s =
      -(haywardTemp p m Q R s * deriv (fun t => p.entropy (R t)) s) := by
  rw [netFlux, luminosity, chargeFlux, dynamical_first_law h]
  ring

theorem horizon_velocity (h : HorizonAt p m Q R s) (ht : haywardTemp p m Q R s ≠ 0) :
    deriv R s = -deriv (fun t => vaidya p m Q t (R s)) s / deriv (vaidya p m Q s) (R s) ∧
    deriv R s = -netFlux p m Q R s / ((4*π^2/p.κ) * haywardTemp p m Q R s) := by
  have hk := p.hκ
  have hp := pi_pos
  have hs := flux_balance h
  unfold entropy at hs
  rw [(h.radius.hasDerivAt.const_mul _).deriv] at hs
  have hd : deriv (vaidya p m Q s) (R s) = 4*π*haywardTemp p m Q R s := by
    unfold haywardTemp haywardKappa
    field_simp
    ring
  rw [(vaidya_time h).deriv, hd, hs]
  constructor <;> field_simp <;> ring

/-- Squared norm per dv² at fixed angle for a graph with radial velocity w. -/
def radialNorm (F w : ℝ) := -F + 2*w

theorem induced_metric (h : HorizonAt p m Q R s) (dv : ℝ) :
    radialNorm (vaidya p m Q s (R s)) (deriv R s) * dv^2 = 2 * deriv R s * dv^2 := by
  rw [radialNorm, h.horizon.self_of_nhds, neg_zero, zero_add]

theorem causal_character (h : HorizonAt p m Q R s) (ht : 0 < haywardTemp p m Q R s) :
    let w := deriv R s
    let n := radialNorm (vaidya p m Q s (R s)) w
    let l := netFlux p m Q R s
    (0 < l → w < 0 ∧ n < 0) ∧ (l = 0 → w = 0 ∧ n = 0) ∧ (l < 0 → 0 < w ∧ 0 < n) := by
  dsimp only [radialNorm]
  rw [h.horizon.self_of_nhds, neg_zero, zero_add, (horizon_velocity h ht.ne').2]
  have hd := mul_pos (div_pos (show 0 < 4*π^2 by positivity) p.hκ) ht
  refine ⟨fun e => ?_,fun e => ?_,fun e => ?_⟩
  · have hn := div_neg_of_neg_of_pos (neg_neg_of_pos e) hd
    exact ⟨hn,mul_neg_of_pos_of_neg two_pos hn⟩
  · simp [e]
  · have hn := div_pos (neg_pos.mpr e) hd
    exact ⟨hn,mul_pos two_pos hn⟩

theorem dynamical_tunneling {a b : ℝ}
    (path : ∀ t ∈ uIcc a b, HorizonAt p m Q R t ∧ haywardTemp p m Q R t ≠ 0)
    (hi : IntervalIntegrable (fun t => netFlux p m Q R t / haywardTemp p m Q R t)
      MeasureTheory.volume a b) :
    (∫ t in a..b, netFlux p m Q R t / haywardTemp p m Q R t) =
      -(p.entropy (R b) - p.entropy (R a)) := by
  apply entropy_integral (S := fun t => p.entropy (R t)) _ hi
  intro t ht
  obtain ⟨h,hn⟩ := path t ht
  have hd : DifferentiableAt ℝ (fun u => p.entropy (R u)) t := h.radius.const_mul _
  rw [flux_balance h, neg_div, neg_neg, mul_div_cancel_left₀ _ hn]
  exact hd.hasDerivAt

theorem outgoing_null_iff (F w : ℝ) : radialNorm F w = 0 ↔ w = F / 2 := by
  unfold radialNorm
  constructor <;> intro he <;> linarith

/-- With v as parameter, the radial geodesic equation is non-affine.
The connection terms are Γʳᵥᵥ = (F Fᵣ - Fᵥ)/2, Γʳᵥᵣ = -Fᵣ/2 and Γᵛᵥᵥ = Fᵣ/2. -/
theorem null_acceleration (F Fv Fr w : ℝ) (h : radialNorm F w = 0) :
    (Fv + Fr*w)/2 + (F*Fr - Fv)/2 - Fr*w = (Fr/2)*w := by
  rw [(outgoing_null_iff _ _).mp h]
  ring

/-- Differentiate the null equation along an actual outgoing ray. -/
theorem outgoing_geodesic {ρ : ℝ → ℝ}
    (hm : DifferentiableAt ℝ m s) (hq : DifferentiableAt ℝ Q s)
    (hr : DifferentiableAt ℝ ρ s) (h : p.IsRealSector (Q s)) (hp : 0 < ρ s)
    (hn : ∀ᶠ t in 𝓝 s, radialNorm (vaidya p m Q t (ρ t)) (deriv ρ t) = 0) :
    let F := vaidya p m Q s (ρ s)
    let Fr := deriv (vaidya p m Q s) (ρ s)
    let Fv := deriv (fun t => vaidya p m Q t (ρ s)) s
    deriv (deriv ρ) s + (F*Fr - Fv)/2 - Fr * deriv ρ s = Fr/2 * deriv ρ s := by
  have dt := (((mass_charge_deriv h hp).comp s hq.hasDerivAt).sub hm.hasDerivAt).const_mul
    (p.κ / π)
  have d : HasDerivAt (fun t => vaidya p m Q t (ρ t))
      (deriv (fun t => vaidya p m Q t (ρ s)) s +
       deriv (vaidya p m Q s) (ρ s) * deriv ρ s) s := by
    convert (((mass_curve hr.hasDerivAt hq.hasDerivAt h hp).sub hm.hasDerivAt).const_mul
      (p.κ / π)) using 1
    rw [(vaidya_radial m h hp).deriv]
    have de : HasDerivAt (fun t => vaidya p m Q t (ρ s)) _ s := dt
    rw [de.deriv]
    have := p.hκ
    have := pi_pos
    field_simp
    ring
  have eq : deriv ρ =ᶠ[𝓝 s] (fun t => vaidya p m Q t (ρ t) / 2) :=
    hn.mono fun _ ht => (outgoing_null_iff _ _).mp ht
  dsimp only
  rw [((d.div_const 2).congr_of_eventuallyEq eq).deriv]
  exact null_acceleration _ _ _ _ hn.self_of_nhds

def comoving (p : NLEDBTZParams) (m Q R : ℝ → ℝ) (s y : ℝ) :=
  vaidya p m Q s (R s + y) / 2 - deriv R s

theorem outgoing_evolution {ρ : ℝ → ℝ} (hr : DifferentiableAt ℝ ρ s)
    (hR : DifferentiableAt ℝ R s) (hn : radialNorm (vaidya p m Q s (ρ s)) (deriv ρ s) = 0) :
    deriv ρ s = vaidya p m Q s (ρ s) / 2 ∧
    deriv (fun t => ρ t - R t) s = comoving p m Q R s (ρ s - R s) := by
  have e := (outgoing_null_iff _ _).mp hn
  refine ⟨e,?_⟩
  rw [(hr.hasDerivAt.sub hR.hasDerivAt).deriv, comoving, add_sub_cancel, e]


/-- A local second-order estimate. Apply the mean value bound to the
remainder on a ball whose radius is the size of the displacement. -/
private lemma quadratic_remainder {f g : ℝ → ℝ}
    (hd : ∀ᶠ t in 𝓝 (0:ℝ), HasDerivAt f (g t) t)
    (hg : DifferentiableAt ℝ g 0) :
    (fun t => f t - f 0 - g 0*t) =O[𝓝 0] (fun t => t^2) := by
  obtain ⟨C,hC,hb⟩ := hg.isBigO_sub.exists_pos
  obtain ⟨δ,hδ,he⟩ := Metric.eventually_nhds_iff.mp (hd.and (isBigOWith_iff.mp hb))
  refine isBigO_iff.mpr ⟨C,Metric.eventually_nhds_iff.mpr ⟨δ,hδ,?_⟩⟩
  intro t ht
  let S := Metric.closedBall (0:ℝ) ‖t‖
  have sub : ∀ x ∈ S, dist x 0 < δ := by
    intro x hx
    exact lt_of_le_of_lt (Metric.mem_closedBall.mp hx) (by rwa [dist_zero_right] at ht)
  have d : ∀ x ∈ S, HasDerivWithinAt (fun u => f u - f 0 - g 0*u) (g x - g 0) S x := by
    intro x hx
    have h1 := (he (sub x hx)).1
    have h2 := (hasDerivAt_id' x).const_mul (g 0)
    rw [mul_one] at h2
    exact ((h1.sub_const (f 0)).sub h2).hasDerivWithinAt
  have b : ∀ x ∈ S, ‖g x - g 0‖ ≤ C*‖t‖ := by
    intro x hx
    have hx' := Metric.mem_closedBall.mp hx
    rw [dist_zero_right] at hx'
    exact (he (sub x hx)).2.trans (mul_le_mul_of_nonneg_left (by simpa using hx') hC.le)
  have bound := (convex_closedBall (0:ℝ) ‖t‖).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f' := fun x => g x - g 0) d b (Metric.mem_closedBall_self (norm_nonneg t))
    (show t ∈ S by simp [S])
  simpa only [sub_self, mul_zero, sub_zero, norm_mul, pow_two, mul_assoc] using bound

theorem moving_expansion (h : HorizonAt p m Q R s) :
    (fun y => comoving p m Q R s y - (haywardKappa p m Q R s*y - deriv R s))
      =O[𝓝 0] (fun y => y^2) := by
  let g := fun y => slopeF p (Q s) (R s + y) / 2
  have hd : ∀ᶠ y in 𝓝 (0:ℝ), HasDerivAt (comoving p m Q R s) (g y) y := by
    have he : ∀ᶠ y in 𝓝 (0:ℝ), 0 < R s + y :=
      ((continuousAt_const (y := R s)).add (continuousAt_id' 0)).eventually
        (lt_mem_nhds (by simpa using h.pos : 0 < R s + 0))
    filter_upwards [he] with y hy
    have d := (vaidya_radial m h.sector hy).comp y ((hasDerivAt_id' y).const_add (R s))
    rw [mul_one] at d
    exact (d.div_const 2).sub_const (deriv R s)
  have hg : DifferentiableAt ℝ g 0 :=
    ((slope_deriv h.sector (by simpa using h.pos : 0 < R s + 0)).differentiableAt.comp 0
      (differentiableAt_id'.const_add (R s))).div_const _
  apply (quadratic_remainder hd hg).congr_left
  intro y
  dsimp only [g,comoving,haywardKappa]
  rw [add_zero, h.horizon.self_of_nhds, (vaidya_radial m h.sector h.pos).deriv]
  ring

/-- The exact zero of the linearized comoving speed. The trapping
horizon itself remains at y = 0. -/
def linearShift (κ speed : ℝ) := speed / κ

theorem linear_zero {κ speed y : ℝ} (hk : κ ≠ 0) :
    κ*y - speed = 0 ↔ y = linearShift κ speed := by
  rw [sub_eq_zero, linearShift, eq_div_iff hk, mul_comm]

theorem slow_motion {κ speed ε : ℝ} (hk : 0 < κ) (hr : 0 < r)
    (h : |speed| ≤ ε * (κ*r)) : |linearShift κ speed| / r ≤ ε := by
  rw [linearShift, abs_div, abs_of_pos hk, div_le_iff₀ hr, div_le_iff₀ hk]
  linarith

end Dynamic

end HorizonKinematics.Future.RotatingDynamical
end
