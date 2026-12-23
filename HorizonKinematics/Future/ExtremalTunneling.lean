import HorizonKinematics.Basic
import HorizonKinematics.NLEDBTZ
import HorizonKinematics.DegenerateHorizons

/-! # Departure from a degenerate outer horizon
Mass and charge in the channel equations are physical. The radial coordinate
in the local pole calculations is displacement from the stationary radius.
All departure limits are from positive energies. -/

noncomputable section
namespace HorizonKinematics.Future.ExtremalTunneling
open Real Filter Set Topology Asymptotics NLEDBTZParams NLEDBTZ DegenerateHorizons

variable {p : NLEDBTZParams} {q u w M Q E η α A B c : ℝ}

theorem completeBranches (h : p.IsMultiHorizonSector q) (hw : IsLambertWNeg1 p.lambertArg w) :
    ∃ u, Branches p u w := by
  obtain ⟨u,v,b⟩ := branches_exist h.2.2.1
  have he : v = w := strictAntiOn_lambertAux_Iic.injOn b.below.le hw.2
    (b.lower.trans hw.1.symm)
  exact ⟨u, he ▸ b⟩

def curve (p : NLEDBTZParams) (w Q : ℝ) := p.critMassQ Q w

theorem curve_scaled (p : NLEDBTZParams) (w q x : ℝ) :
    curve p w (physCharge q * x) = p.critMass q w * x^2 := by
  rw [critMass_eq_critMassQ]
  unfold curve critMassQ
  ring

lemma Q_ne (h : p.IsMultiHorizonSector q) : physCharge q ≠ 0 :=
  mul_ne_zero (by positivity) (charge_ne (isRealSector_of_multiHorizon h))

theorem curve_deriv (p : NLEDBTZParams) (w Q : ℝ) :
    HasDerivAt (curve p w) (2 * curve p w Q / Q) Q := by
  unfold curve critMassQ
  convert ((((((hasDerivAt_id' Q).pow 2).const_mul (p.κ*p.ℓ^2)).div_const
    (2*π*p.γ^2)).neg.mul_const w).mul_const (w+2)) using 1
  by_cases h : Q = 0
  · simp [h]
  rw [div_eq_iff h]
  ring

theorem extremal_law (h : p.IsMultiHorizonSector q) (hw : IsLambertWNeg1 p.lambertArg w) :
    let R := p.statRadius q w
    let m := p.critMass q w
    let Φ := p.potential q R
    p.temp q R = 0 ∧ m = 1/2 * Φ * physCharge q ∧
    Φ = 2*m / physCharge q ∧ HasDerivAt (curve p w) Φ (physCharge q) := by
  dsimp only
  have ht := stat_slope h.1 hw.1
  rw [slope_temp] at ht
  have hz := (mul_eq_zero.mp ht).resolve_left (by positivity)
  have hs := smarr p q (p.statRadius q w)
  rw [stat_mass h.1 hw.1, hz, zero_mul, zero_add] at hs
  have he : p.potential q (p.statRadius q w) = 2*p.critMass q w / physCharge q := by
    rw [eq_div_iff (Q_ne h), hs]
    ring
  refine ⟨hz, by rw [hs]; ring, he, ?_⟩
  rw [he, critMass_eq_critMassQ]
  exact curve_deriv ..

/-! ## The outer barrier and the neutral discontinuity -/

theorem barrier (h : p.IsMultiHorizonSector q) (b : Branches p u w)
    (hm : M < p.critMass q w) {r : ℝ} (hr : p.statRadius q u ≤ r) :
    0 < p.massFn q r - M := by
  obtain ⟨_,hd,hi⟩ := mass_monotonicity (isRealSector_of_multiHorizon h) h.1 b
  rw [← stat_mass h.1 b.lower] at hm
  apply sub_pos.mpr
  apply hm.trans_le
  rcases le_total r (p.statRadius q w) with he|he
  · exact hd.antitoneOn ⟨hr,he⟩ ⟨hr.trans he,le_rfl⟩ he
  exact hi.monotoneOn left_mem_Ici he he

def Sole (p : NLEDBTZParams) (q u M i : ℝ) : Prop :=
  0 < i ∧ i < p.statRadius q u ∧ 0 < deriv (p.massFn q) i ∧
  p.massFn q i = M ∧ ∀ r, 0 < r → p.massFn q r = M → r = i

theorem neutral (h : p.IsMultiHorizonSector q) (b : Branches p u w)
    (he : 0 < E) (hl : E < p.critMass q w) :
    criticalMassDiff (curve p w) (p.critMass q w) (physCharge q) 0 E = E ∧
    (∀ r ≥ p.statRadius q u, 0 < p.massFn q r - (p.critMass q w - E)) ∧
    ∃ i, Sole p q u (p.critMass q w - E) i := by
  have hr := isRealSector_of_multiHorizon h
  have ha := stat_pos h.1 b.right
  have hb {r : ℝ} := barrier h b (sub_lt_self (p.critMass q w) he) (r := r)
  refine ⟨by simp [criticalMassDiff,curve,← critMass_eq_critMassQ], fun _ => hb, ?_⟩
  obtain ⟨i,hi,ei⟩ := intermediate_value_Ioo ha.le (mass_continuous hr).continuousOn
    (show p.critMass q w - E ∈ Ioo _ _ from
      ⟨by rw [mass_zero]; exact sub_pos.mpr hl, sub_pos.mp (hb le_rfl)⟩)
  refine ⟨i, hi.1, hi.2, (derivative_signs hr h.1 b).1 i hi, ei, ?_⟩
  intro r hp er
  have lt : r < p.statRadius q u := lt_of_not_ge fun ge =>
    (sub_pos.mp (hb ge)).ne er.symm
  exact (mass_monotonicity hr h.1 b).1.injOn ⟨hp.le,lt.le⟩ (Ioo_subset_Icc_self hi)
    (er.trans ei.symm)

private lemma select_local {f : ℝ → ℝ → Prop} (h : ∀ᶠ t in 𝓝[>] 0, ∃ x, f t x) :
    ∃ g : ℝ → ℝ, ∀ᶠ t in 𝓝[>] 0, f t (g t) := by
  classical
  exact ⟨fun t => if a : ∃ x, f t x then a.choose else 0, h.mono fun t ht => by
    simp only [dif_pos ht]; exact ht.choose_spec⟩

theorem entropy_jump (h : p.IsMultiHorizonSector q) (b : Branches p u w) :
    ∃ i : ℝ, ∃ R : ℝ → ℝ, 0 < i ∧ i < p.statRadius q u ∧
      p.massFn q i = p.critMass q w ∧
      (∀ᶠ t in 𝓝[>] 0, Sole p q u (p.critMass q w - t) (R t)) ∧
      Tendsto (fun t => p.entropy (R t) - p.entropy (p.statRadius q w)) (𝓝[>] 0)
        (𝓝 (4*π^2/p.κ * (i - p.statRadius q w))) ∧
      4*π^2/p.κ * (i - p.statRadius q w) < 0 := by
  obtain ⟨i,hi,hiu,_,roots⟩ := (critical_horizons h b).2
  have ei := (roots i hi).2 (.inl rfl)
  have ht : Tendsto (fun t => p.critMass q w - t) (𝓝[>] 0) (𝓝 (p.critMass q w)) := by
    simpa using ((show Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) from tendsto_id.mono_left nhdsWithin_le_nhds)).const_sub
      (p.critMass q w)
  obtain ⟨R,hR⟩ := select_local (f := fun t => Sole p q u (p.critMass q w - t)) (by
    filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds (critical_window h b).1)] with t h₁ h₂ using (neutral h b h₁ h₂).2.2)
  have mono := (mass_monotonicity (isRealSector_of_multiHorizon h) h.1 b).1
  have ti : Tendsto R (𝓝[>] 0) (𝓝 i) := by
    apply tendsto_order.2
    constructor
    · intro a ha
      by_cases hp : 0 < a
      · have hv := (mono ⟨hp.le,(ha.trans hiu).le⟩ ⟨hi.le,hiu.le⟩ ha).trans_eq ei
        filter_upwards [hR,ht.eventually_const_lt hv] with t hs hx
        exact (mono.lt_iff_lt ⟨hp.le,(ha.trans hiu).le⟩ ⟨hs.1.le,hs.2.1.le⟩).mp
          (hx.trans_eq hs.2.2.2.1.symm)
      filter_upwards [hR] with t hs using (le_of_not_gt hp).trans_lt hs.1
    · intro a ha
      filter_upwards [hR,self_mem_nhdsWithin] with t hs hp
      exact lt_trans ((mono.lt_iff_lt ⟨hs.1.le,hs.2.1.le⟩ ⟨hi.le,hiu.le⟩).mp
        (by rw [hs.2.2.2.1,ei]; exact sub_lt_self _ hp)) ha
  obtain ⟨_,ha,hc⟩ := stat_order h.1 b.left b.right b.below
  refine ⟨i,R,hi,hiu,ei,hR,?_,mul_neg_of_pos_of_neg (div_pos (by positivity) p.hκ)
    (sub_neg.mpr (hiu.trans (ha.trans hc)))⟩
  rw [mul_sub]
  exact (ti.const_mul (4*π^2/p.κ)).sub_const _

/-! ## Charge profiles -/

def scale (M E : ℝ) := √(1-E/M)
def tracking (M Q E : ℝ) := Q * (1 - scale M E)
def fraction (Q x : ℝ) := 1 - x/Q

theorem normalized (h : p.IsMultiHorizonSector q) (w x : ℝ) :
    curve p w (physCharge q - x) = p.critMass q w * fraction (physCharge q) x ^ 2 := by
  rw [← curve_scaled]
  congr 1
  unfold fraction
  rw [mul_sub,mul_one,mul_div_cancel₀ _ (Q_ne h)]

lemma scale_pos (hm : 0 < M) (he : E < M) : 0 < scale M E :=
  sqrt_pos.2 (sub_pos.mpr ((div_lt_one hm).mpr he))

theorem potential_scale (p : NLEDBTZParams) (q r : ℝ) (hc : 0 < c) :
    p.potential (c*q) (c*r) = c * p.potential q r := by
  rw [potential_eq,potential_eq, show p.β*p.γ*(c*r) = c*(p.β*p.γ*r) by ring,
    show √2*(c*q) = c*(√2*q) by ring, mul_div_mul_left _ _ hc.ne']
  ring

lemma tracking_deriv (Q : ℝ) (hm : 0 < M) (he : E < M) :
    HasDerivAt (tracking M Q) (Q/(2*M*scale M E)) E := by
  have hp := sub_pos.mpr ((div_lt_one hm).mpr he)
  convert (((((hasDerivAt_id' E).div_const M).const_sub 1).sqrt hp.ne').const_sub 1).const_mul Q
    using 1
  unfold scale
  field_simp
  ring

theorem preservation (h : p.IsMultiHorizonSector q) (b : Branches p u w)
    (he : E < p.critMass q w) :
    let m := p.critMass q w
    let z := tracking m (physCharge q)
    let s := scale m E
    physCharge q - z E = physCharge (s*q) ∧
    criticalMassDiff (curve p w) m (physCharge q) (z E) E = 0 ∧
    (∀ r, p.massFn (s*q) (s*r) = m-E ↔ p.massFn q r = m) ∧
    1 - p.potential (s*q) (p.statRadius (s*q) w) * deriv z E = 0 := by
  intro m z s
  have hm := (critical_window h b).1
  have hp := scale_pos hm he
  have hs : s^2 * m = m-E := by
    rw [show s^2 = 1-E/m from sq_sqrt (sub_pos.mpr ((div_lt_one hm).mpr he)).le,
      sub_mul, one_mul, div_mul_cancel₀ _ hm.ne']
  have eq : physCharge q - z E = physCharge q * s := by unfold z tracking s; ring
  refine ⟨eq.trans (by unfold physCharge; ring), ?_, ?_, ?_⟩
  · unfold criticalMassDiff
    rw [eq,curve_scaled,mul_comm,hs,sub_self]
  · intro r
    rw [mass_homogeneous _ _ _ hp, ← hs]
    exact mul_right_inj' (pow_ne_zero 2 hp.ne')
  · rw [show p.statRadius (s*q) w = s*p.statRadius q w by unfold statRadius; ring,
      potential_scale p q _ hp, (extremal_law h ⟨b.lower,b.below.le⟩).2.2.1,
      (tracking_deriv (physCharge q) hm he).deriv]
    have hn := Q_ne h
    field_simp
    ring

theorem linear_gap (h : p.IsMultiHorizonSector q) (b : Branches p u w) (η E : ℝ) :
    criticalMassDiff (curve p w) (p.critMass q w) (physCharge q) (η*E) E =
    (1-η*p.potential q (p.statRadius q w))*E + p.critMass q w * (η*E/physCharge q)^2 := by
  unfold criticalMassDiff
  rw [normalized h, (extremal_law h ⟨b.lower,b.below.le⟩).2.2.1]
  unfold fraction
  ring

theorem linear_no_go (h : p.IsMultiHorizonSector q) (b : Branches p u w)
    (he : 0 < E) (hn : 0 ≤ 1-η*p.potential q (p.statRadius q w)) :
    0 < criticalMassDiff (curve p w) (p.critMass q w) (physCharge q) (η*E) E := by
  rw [linear_gap h b]
  by_cases hz : η = 0
  · simpa [hz] using he
  exact add_pos_of_nonneg_of_pos (mul_nonneg hn he.le)
    (mul_pos (critical_window h b).1 (sq_pos_of_ne_zero
      (div_ne_zero (mul_ne_zero hz he.ne') (Q_ne h))))

theorem tangent_linear (h : p.IsMultiHorizonSector q) (b : Branches p u w)
    (he : 0 < E) :
    let m := p.critMass q w
    let Φ := p.potential q (p.statRadius q w)
    Φ⁻¹ = physCharge q/(2*m) ∧
    criticalMassDiff (curve p w) m (physCharge q) (Φ⁻¹*E) E = E^2/(4*m) ∧
    0 < E^2/(4*m) := by
  dsimp only
  have hm := (critical_window h b).1
  have hn := Q_ne h
  rw [linear_gap h b,(extremal_law h ⟨b.lower,b.below.le⟩).2.2.1,inv_div]
  refine ⟨rfl, ?_, by positivity⟩
  field_simp
  ring

variable {x : ℝ → ℝ}

def remQ (q : ℝ) (x : ℝ → ℝ) (t : ℝ) := fraction (physCharge q) (x t) * q

theorem gap_geometry (h : p.IsMultiHorizonSector q) (b : Branches p u w)
    (hs : 0 < fraction (physCharge q) (x E)) :
    let q' := remQ q x E
    let m := p.critMass q w - E
    let Δ := gap (curve p w) x (physCharge q) E
    p.IsMultiHorizonSector q' ∧ Δ = p.critMass q' w - m ∧
    (0 < Δ → ∀ r ≥ p.statRadius q' u, 0 < p.massFn q' r - m) ∧
    (Δ < 0 → m < p.critMass q' u → ThreeRoots p q' u w m) := by
  intro q' m Δ
  have h' : p.IsMultiHorizonSector q' :=
    ⟨by unfold q' remQ; rw [mul_div_assoc]; exact mul_pos hs h.1, h.2⟩
  have hd : Δ = p.critMass q' w - m := by
    unfold Δ gap criticalMassDiff m
    rw [normalized h, show curve p w (physCharge q) = _ from (critMass_eq_critMassQ p q w).symm]
    unfold q' remQ critMass
    ring
  rw [hd]
  exact ⟨h',rfl,fun hd _ => barrier h' b (sub_pos.mp hd),
    fun hd => three_roots h' b (sub_neg.mp hd)⟩

private lemma right_id : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
  tendsto_id.mono_left nhdsWithin_le_nhds

lemma ratio {f : ℝ → ℝ} {a : ℝ} (h : HasDerivAt f a 0) :
    Tendsto (fun t => (f t - f 0)/t) (𝓝[>] 0) (𝓝 a) := by
  simpa [smul_eq_mul,div_eq_inv_mul] using h.tendsto_slope_zero_right

theorem transverse (h : p.IsMultiHorizonSector q) (b : Branches p u w)
    (hz : x 0 = 0) (hx : HasDerivAt x η 0) :
    let D := gap (curve p w) x (physCharge q)
    let H := 1 - η * p.potential q (p.statRadius q w)
    HasDerivAt D H 0 ∧ (deriv D 0 < 0 ↔ H < 0) ∧
    (0 < H → ∀ᶠ t in 𝓝[>] 0, 0 < D t ∧
      ∀ r ≥ p.statRadius (remQ q x t) u, 0 < p.massFn (remQ q x t) r - (p.critMass q w-t)) ∧
    (H < 0 → ∀ᶠ t in 𝓝[>] 0, ThreeRoots p (remQ q x t) u w (p.critMass q w-t)) := by
  intro D H
  have hd : HasDerivAt D H 0 := gap_derivative hx (by
    rw [hz,sub_zero]; exact (extremal_law h ⟨b.lower,b.below.le⟩).2.2.2)
  have h0 : D 0 = 0 := by simp [D,gap,criticalMassDiff,hz]
  have ht := ratio hd
  simp only [h0,sub_zero] at ht
  have hs : Tendsto (fun t => fraction (physCharge q) (x t)) (𝓝[>] 0) (𝓝 1) := by
    simpa [fraction,hz] using ((hx.continuousAt.tendsto.comp right_id).div_const
      (physCharge q)).const_sub 1
  have hq : Tendsto (remQ q x) (𝓝[>] 0) (𝓝 q) := by simpa [remQ] using hs.mul_const q
  have hi : Tendsto (fun t => p.critMass (remQ q x t) u) (𝓝[>] 0) (𝓝 (p.critMass q u)) :=
    (show Continuous (fun z => p.critMass z u) by unfold critMass; fun_prop).continuousAt.tendsto.comp hq
  have hm : Tendsto (fun t => p.critMass q w - t) (𝓝[>] 0) (𝓝 (p.critMass q w)) := by
    simpa using right_id.const_sub (p.critMass q w)
  refine ⟨hd, by rw [hd.deriv], ?_, ?_⟩
  · intro hp
    filter_upwards [hs.eventually_const_lt zero_lt_one,ht.eventually_const_lt hp,
      self_mem_nhdsWithin] with t h₁ h₂ h₃
    have hh := (div_pos_iff_of_pos_right (show 0 < t from h₃)).mp h₂
    exact ⟨hh,(gap_geometry h b (x := x) h₁).2.2.1 hh⟩
  · intro hp
    filter_upwards [hs.eventually_const_lt zero_lt_one,ht.eventually_lt_const hp,
      self_mem_nhdsWithin,hm.eventually_lt hi (critical_window h b).2] with t h₁ h₂ h₃ h₄
    exact (gap_geometry h b (x := x) h₁).2.2.2
      (by have ht' := (div_lt_iff₀ (show 0 < t from h₃)).mp h₂; simpa using ht') h₄

lemma curve_second (h : p.IsMultiHorizonSector q) (w : ℝ) :
    HasDerivAt (deriv (curve p w)) (2*p.critMass q w / physCharge q^2) (physCharge q) := by
  have hn := Q_ne h
  convert ((hasDerivAt_id' (physCharge q)).const_mul (2*p.critMass q w / physCharge q^2))
    using 1
  · funext z
    rw [(curve_deriv p w z).deriv,critMass_eq_critMassQ]
    by_cases hz : z = 0
    · simp [hz,curve,critMassQ]
    unfold curve critMassQ
    have hg := p.hγ
    have hp := pi_pos
    field_simp
    ring
  · ring

def acceleration (M Q α : ℝ) := 1/(2*M) - (2*M/Q)*α

theorem recovery_test (hm : 0 < M) :
    acceleration M Q α < 0 ↔ 1/(4*M^2) < α/Q := by
  unfold acceleration
  rw [sub_neg,show 2*M/Q*α = 2*M*(α/Q) by ring, ← div_lt_iff₀' (by positivity : 0 < 2*M)]
  ring_nf

theorem tangent (h : p.IsMultiHorizonSector q) (b : Branches p u w)
    (hz : x 0 = 0) (hx : HasDerivAt x (p.potential q (p.statRadius q w))⁻¹ 0)
    (ha : HasDerivAt (deriv x) α 0) (hs : ∀ᶠ t in 𝓝 0, DifferentiableAt ℝ x t) :
    let D := gap (curve p w) x (physCharge q)
    let m := p.critMass q w
    let J := acceleration m (physCharge q) α
    HasDerivAt D 0 0 ∧ HasDerivAt (deriv D) J 0 ∧
      Tendsto (fun t => D t/t^2) (𝓝[>] 0) (𝓝 (J/2)) := by
  intro D m J
  have law := (extremal_law h ⟨b.lower,b.below.le⟩).2.2
  obtain ⟨h0,h1,h2⟩ := gap_derivatives hz hx ha law.2 (curve_second h w) hs
    (Eventually.of_forall fun z => (curve_deriv p w z).differentiableAt)
  have hn := Q_ne h
  have hm := (critical_window h b).1
  rw [law.1,inv_mul_cancel₀ (by positivity),sub_self] at h1
  have hj : HasDerivAt (deriv D) J 0 := h2.congr_deriv (by
    unfold J m acceleration
    rw [law.1,inv_div]
    field_simp
    ring)
  refine ⟨h1,hj,(quadratic_contact (continuousAt_const (y := (1 : ℝ))) h0 h1 hj ?_).1⟩
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds hs] with t hd
  exact (gap_derivative hd.hasDerivAt (curve_deriv p w _)).differentiableAt

/-! ## A two-sided radial Taylor expansion and the pole coefficients -/

private lemma integrate_order {F G : ℝ → ℝ} {L : ℝ} (n : ℕ)
    (h0 : F 0 = 0) (hd : ∀ᶠ y in 𝓝 0, HasDerivAt F (G y) y)
    (hg : Tendsto (fun y => G y / y^n) (𝓝[≠] 0) (𝓝 L)) :
    Tendsto (fun y => F y / y^(n+1)) (𝓝[≠] 0) (𝓝 (L/(n+1))) := by
  apply HasDerivAt.lhopital_zero_nhds' (f' := G) (g' := fun y => (n+1 : ℝ)*y^n)
  · exact hd.filter_mono nhdsWithin_le_nhds
  · exact Eventually.of_forall fun y => by simpa using hasDerivAt_pow (n+1) y
  · filter_upwards [self_mem_nhdsWithin] with y hy
    exact mul_ne_zero (by positivity) (pow_ne_zero n hy)
  · simpa [h0] using hd.self_of_nhds.continuousAt.continuousWithinAt
      (s := ({0} : Set ℝ)ᶜ) |>.tendsto
  · simpa using (tendsto_nhdsWithin_of_tendsto_nhds
      (tendsto_id (α := ℝ) (x := 𝓝 0)) (s := ({0} : Set ℝ)ᶜ)).pow (n+1)
  · exact (hg.div_const _).congr fun y => by rw [div_div, mul_comm]

/-- Fourth-order control with a genuine limiting fourth coefficient. -/
theorem radial_taylor {F G H K : ℝ → ℝ} {C : ℝ}
    (hf : F 0 = 0) (hg : G 0 = 0) (hh : H 0 = A) (hk : K 0 = B)
    (df : ∀ᶠ y in 𝓝 0, HasDerivAt F (G y) y)
    (dg : ∀ᶠ y in 𝓝 0, HasDerivAt G (H y) y)
    (dh : ∀ᶠ y in 𝓝 0, HasDerivAt H (K y) y)
    (dk : HasDerivAt K C 0) :
    Tendsto (fun y => (F y - (A/2*y^2+B/6*y^3))/y^4) (𝓝[≠] 0) (𝓝 (C/24)) := by
  have h1 : Tendsto (fun y => (K y-B)/y^1) (𝓝[≠] 0) (𝓝 C) := by
    simpa [smul_eq_mul,hk,div_eq_inv_mul] using hasDerivAt_iff_tendsto_slope_zero.mp dk
  have h2 := integrate_order (F := fun y => H y - (A+B*y)) 1 (by simp [hh]) (by
    filter_upwards [dh] with y hy
    exact (hy.sub (((hasDerivAt_id' y).const_mul B).const_add A)).congr_deriv (by ring)) h1
  have h3 := integrate_order (F := fun y => G y - (A*y+B/2*y^2)) 2 (by simp [hg]) (by
    filter_upwards [dg] with y hy
    exact (hy.sub (((hasDerivAt_id' y).const_mul A).add
      ((hasDerivAt_pow 2 y).const_mul (B/2)))).congr_deriv (by norm_num; ring)) h2
  convert integrate_order (F := fun y => F y - (A/2*y^2+B/6*y^3)) 3 (by simp [hf]) (by
    filter_upwards [df] with y hy
    exact (hy.sub (((hasDerivAt_pow 2 y).const_mul (A/2)).add
      ((hasDerivAt_pow 3 y).const_mul (B/6)))).congr_deriv (by norm_num; ring)) h3 using 2
  norm_num
  ring

def CubicJet (F : ℝ → ℝ) (A B : ℝ) : Prop :=
  (fun y => F y - (A/2*y^2 + B/6*y^3)) =O[𝓝 0] (fun y => y^4)

variable {F V : ℝ → ℝ}

theorem CubicJet.factor (h : CubicJet F A B) :
    ∃ g : ℝ → ℝ, g 0 = A/2 ∧ HasDerivAt g (B/6) 0 ∧ ∀ y, F y = y^2*g y := by
  let g := fun y : ℝ => if y = 0 then A/2 else F y / y^2
  have hz : g 0 = A/2 := by simp [g]
  obtain ⟨k,_,hk⟩ := IsBigO.exists_eq_mul h
  have hf : F 0 = 0 := by simpa using hk.self_of_nhds
  refine ⟨g,hz,?_,?_⟩
  · have ht := (IsBigO.trans_isLittleO h (isLittleO_pow_pow
      (by decide : 3 < 4))).tendsto_div_nhds_zero
    rw [hasDerivAt_iff_tendsto_slope_zero]
    apply ((ht.mono_left nhdsWithin_le_nhds).add_const (B/6) |>.congr' ?_ |>.trans
      (by simp))
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hn : y ≠ 0 := hy
    simp only [zero_add,hz,g,if_neg hn,smul_eq_mul]
    field_simp
    ring
  · intro y
    by_cases hy : y = 0
    · simp [hy,hf]
    simp [g,hy,mul_div_cancel₀]

theorem speed_jet (h : CubicJet F A B) :
    (fun y => painleveSpeed (F y) - (A/4*y^2+B/12*y^3)) =O[𝓝 0] (fun y => y^4) := by
  obtain ⟨g,_,hg,he⟩ := h.factor
  have ht : Tendsto F (𝓝 0) (𝓝 0) := by
    simpa using (((tendsto_id (x := 𝓝 (0 : ℝ))).pow 2).mul
      hg.continuousAt.tendsto).congr (fun y => (he y).symm)
  have hd := (ht.const_sub 1).sqrt.const_add 1
  have hp : 1 + √(1-(0:ℝ)) ≠ 0 := by positivity
  have hv : (fun y => painleveSpeed (F y)) =O[𝓝 0] (fun y => y^2) := by
    refine (((hg.continuousAt.tendsto.div hd hp).isBigO_one ℝ).mul
      (isBigO_refl (fun y : ℝ => y^2) _)).congr' ?_ (by simp)
    filter_upwards [ht.eventually_lt_const zero_lt_one] with y hy
    unfold painleveSpeed
    rw [Pi.div_apply, div_mul_eq_mul_div, div_eq_iff (by positivity)]
    nlinarith [sq_sqrt (sub_pos.mpr hy).le, he y]
  refine (((IsBigO.add h ((hv.mul hv).congr_right (fun y => by
    show y^2*y^2 = y^4; ring)))).const_mul_left (1/2 : ℝ)).congr' ?_ .rfl
  filter_upwards [ht.eventually_lt_const zero_lt_one] with y hy
  unfold painleveSpeed
  linarith [sq_sqrt (sub_pos.mpr hy).le]

/-- Real Laurent coefficients via a differentiable extension of y² times the
integrand. For meromorphic germs these are the usual Laurent coefficients. -/
def PoleData (f : ℝ → ℝ) (lead res : ℝ) : Prop :=
  ∃ g : ℝ → ℝ, g 0 = lead ∧ HasDerivAt g res 0 ∧
    ∀ᶠ y in 𝓝[≠] 0, g y = y^2*f y

def residue (A B ε e Φ D : ℝ) := -(4/A)*e*D - 4*B/(3*A^2)*(ε-e*Φ)

theorem direct {ε e D : ℝ} (h : CubicJet F A B) (hp : 0 < A) (hv : HasDerivAt V D 0) :
    PoleData (fun y => (ε-e*V y)/painleveSpeed (F y))
      (4*(ε-e*V 0)/A) (residue A B ε e (V 0) D) := by
  have hj : CubicJet (fun y => painleveSpeed (F y)) (A/2) (B/2) := by
    unfold CubicJet
    exact (speed_jet h).congr_left fun y => by ring
  obtain ⟨g,hz,hg,he⟩ := hj.factor
  have hn : g 0 ≠ 0 := by rw [hz]; positivity
  refine ⟨fun y => (ε-e*V y)/g y, ?_,
    (((hv.const_mul e).const_sub ε).div hg hn).congr_deriv ?_, ?_⟩
  · simp only [hz]; ring
  · rw [hz]
    unfold residue
    field_simp
    ring
  · filter_upwards [self_mem_nhdsWithin] with y hy
    have hn' : y ≠ 0 := hy
    rw [he, ← mul_div_assoc, mul_div_mul_left _ _ (pow_ne_zero 2 hn')]

theorem inverse_speed (h : CubicJet F A B) (hp : 0 < A) :
    PoleData (fun y => 1 / painleveSpeed (F y)) (4/A) (-(4*B/(3*A^2))) := by
  simpa [residue] using direct (ε := 1) (e := 0) h hp (hasDerivAt_const (0 : ℝ) (0 : ℝ))

/-! ## Specialization to the outer NLED minimum -/

def lapse (p : NLEDBTZParams) (q w y : ℝ) :=
  p.metric (p.κ/π*p.critMass q w) q (p.statRadius q w + y)

def f₂ (p : NLEDBTZParams) (w : ℝ) := 2*(1+w)/(p.ℓ^2*w)
def f₃ (p : NLEDBTZParams) (q w : ℝ) := √2*p.γ/(p.κ*q*p.ℓ^4*w^2)
def electric (p : NLEDBTZParams) (w : ℝ) := √2*(1+w)/p.γ

theorem lapse_eq (p : NLEDBTZParams) (q w y : ℝ) :
    lapse p q w y = p.κ/π * (p.massFn q (p.statRadius q w + y) - p.critMass q w) := by
  rw [lapse,metric_eq_affine,physMass_inverse]; rfl

lemma signs (h : p.IsMultiHorizonSector q) (b : Branches p u w) :
    0 < f₂ p w ∧ 0 < f₃ p q w := by
  have hw : w < 0 := by linarith [b.below]
  have hl := p.hℓ
  have hk := p.hκ
  constructor
  · exact div_pos_of_neg_of_neg (by linarith [b.below]) (mul_neg_of_pos_of_neg (by positivity) hw)
  · have hq := inv_pos.mpr h.1
    rw [inv_div] at hq
    unfold f₃
    rw [show √2*p.γ/(p.κ*q*p.ℓ^4*w^2) = √2*(p.γ/q)/(p.κ*p.ℓ^4*w^2) by
      rw [div_mul_eq_div_div, div_mul_eq_div_div]; ring]
    have hw0 := hw.ne
    positivity

lemma shift_deriv {a d t : ℝ} (hd : HasDerivAt F d (a+t)) :
    HasDerivAt (fun y => F (a+y)) d t :=
  (hd.comp t ((hasDerivAt_id' t).const_add a)).congr_deriv (by ring)

theorem phi_radial (h : p.IsMultiHorizonSector q) (b : Branches p u w) :
    HasDerivAt (fun y => p.potential q (p.statRadius q w + y)) (electric p w) 0 := by
  apply shift_deriv
  rw [add_zero]
  have hr := stat_pos h.1 (show w < 0 by linarith [b.below])
  apply (gauge_deriv (isRealSector_of_multiHorizon h) hr).neg.congr_deriv
  unfold fieldRT electric
  rw [stat_log h.1 b.lower]
  ring

theorem nled_jet (h : p.IsMultiHorizonSector q) (b : Branches p u w) :
    CubicJet (lapse p q w) (f₂ p w) (f₃ p q w) := by
  let R := p.statRadius q w
  have hw : w < 0 := by linarith [b.below]
  have hr : 0 < R := stat_pos h.1 hw
  have hh := isRealSector_of_multiHorizon h
  have hn := charge_ne hh
  have hg := p.hγ
  have hl := p.hℓ
  have hk := p.hκ
  have hr' : ∀ᶠ y in 𝓝 (0 : ℝ), 0 < R+y := by
    exact ((continuousAt_const.add continuousAt_id).eventually
      (lt_mem_nhds (by simpa using hr : 0 < R+(0:ℝ))))
  have hz : lapse p q w 0 = 0 := by
    rw [lapse,add_zero]; exact (critical_metric h.1 h.2.1 b.lower hw).1
  let K := fun y => 2*√2*p.κ*q/(p.γ*(R+y)^2)
  have dk : DifferentiableAt ℝ K 0 := by
    unfold K
    fun_prop (disch := simp [hg,hr.ne'])
  have ht := radial_taylor (A := f₂ p w) (B := f₃ p q w)
    (G := fun y => slopeF p q (R+y)) (H := fun y => curvature p q (R+y))
    hz (by simp only [add_zero]; exact stat_slope h.1 b.lower)
    (by
      simp only [add_zero]
      have hw0 := hw.ne
      unfold R curvature statRadius f₂
      field_simp
      ring)
    (by
      have hw0 := hw.ne
      unfold R f₃ statRadius
      rw [add_zero]
      field_simp
      ring_nf
      rw [show (√2)^3 = 2*√2 by rw [show (3:ℕ) = 2+1 by rfl,pow_succ,sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]]
      ring)
    (hr'.mono fun y hy => shift_deriv (metric_deriv _ hh hy))
    (hr'.mono fun y hy => shift_deriv (slope_deriv hh hy))
    (hr'.mono fun y hy => shift_deriv (curvature_deriv p q hy)) dk.hasDerivAt
  unfold CubicJet
  have ho := isBigO_of_div_tendsto_nhds
    (f := fun y => lapse p q w y - (f₂ p w/2*y^2+f₃ p q w/6*y^3))
    (g := fun y : ℝ => y^4) (by
      filter_upwards [self_mem_nhdsWithin] with y hy
      exact fun h0 => False.elim ((pow_ne_zero 4 (show y ≠ 0 from hy)) h0)) _ ht
  obtain ⟨C,hC⟩ := ho.bound
  apply IsBigO.of_bound C
  filter_upwards [eventually_nhdsWithin_iff.mp hC] with y hy
  by_cases he : y = 0
  · simp [he,hz]
  exact hy he

def nledRes (p : NLEDBTZParams) (q w ε e : ℝ) :=
  -2*√2*p.ℓ^2*w*(e/p.γ) -
    √2*p.γ/(3*p.κ*q*(1+w)^2)*(ε-e*p.potential q (p.statRadius q w))

theorem nled_direct (h : p.IsMultiHorizonSector q) (b : Branches p u w) (ε e : ℝ) :
    PoleData (fun y => (ε-e*p.potential q (p.statRadius q w + y))/painleveSpeed (lapse p q w y))
      (4*(ε-e*p.potential q (p.statRadius q w))/f₂ p w) (nledRes p q w ε e) := by
  have hd := direct (ε := ε) (e := e) (nled_jet h b) (signs h b).1 (phi_radial h b)
  rw [add_zero] at hd
  have hw : w < 0 := by linarith [b.below]
  have hw' : 1+w < 0 := by linarith [b.below]
  have hl := p.hℓ
  have hn := charge_ne (isRealSector_of_multiHorizon h)
  have hg := p.hγ
  have hk := p.hκ
  have hw0 := hw.ne
  have hw1 := hw'.ne
  convert hd using 1
  unfold residue nledRes f₂ f₃ electric
  field_simp
  ring

theorem residue_signs (h : p.IsMultiHorizonSector q) (b : Branches p u w)
    {ε e : ℝ} (he : 0 < ε) (hc : 0 < e/p.γ) :
    nledRes p q w ε 0 < 0 ∧
    0 < nledRes p q w (e*p.potential q (p.statRadius q w)) e := by
  have hw : w < 0 := by linarith [b.below]
  have hw' : 1+w < 0 := by linarith [b.below]
  have hl := p.hℓ
  have hk := p.hκ
  have hq := inv_pos.mpr h.1
  rw [inv_div] at hq
  unfold nledRes
  simp only [zero_div,mul_zero,zero_mul,sub_zero,zero_sub,sub_self,neg_neg,neg_lt_zero]
  constructor
  · rw [show √2*p.γ/(3*p.κ*q*(1+w)^2) = √2*(p.γ/q)/(3*p.κ*(1+w)^2) by
      simp only [div_eq_mul_inv,mul_inv_rev]; ring]
    have hw1 := hw'.ne
    positivity
  · exact mul_pos (mul_pos_of_neg_of_neg
      (mul_neg_of_neg_of_pos (by norm_num) (by positivity)) hw) hc

/-! ## Constructing both local roots (including for nonanalytic profiles) -/

variable {T D : ℝ → ℝ} {L σ : ℝ}

/-- Given a positive level T² D, solve on either side by the intermediate
value theorem, with an interval shrinking at the required rate. -/
theorem local_root (hf : Continuous F) (hj : CubicJet F A B) (ha : 0 < A)
    (ht : Tendsto T (𝓝[>] 0) (𝓝 0)) (hp : ∀ᶠ t in 𝓝[>] 0, 0 < T t)
    (hd : Tendsto D (𝓝[>] 0) (𝓝 L)) (hl : 0 < L) (hs : σ^2 = 1) :
    ∃ y : ℝ → ℝ, Tendsto y (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun t => y t / T t) (𝓝[>] 0) (𝓝 (σ*√(L/(A/2)))) ∧
      ∀ᶠ t in 𝓝[>] 0, 0 < σ*y t ∧ F (y t) = T t ^ 2 * D t := by
  obtain ⟨g,hz,hg,he⟩ := hj.factor
  let C := √(4*L/A)
  have hc : 0 < C := by unfold C; positivity
  have eq : C^2*(A/2) = 2*L := by
    unfold C
    rw [sq_sqrt (by positivity)]
    field_simp
    ring
  have ht' : Tendsto (fun t => σ*(C*T t)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (ht.const_mul C).const_mul σ
  have hlim := (hg.continuousAt.tendsto.comp ht').const_mul (C^2)
  rw [hz,eq] at hlim
  have hf0 : F 0 = 0 := by simp [he]
  obtain ⟨z,hz'⟩ := select_local (f := fun t z => z ∈ Ioo 0 (C*T t) ∧
      F (σ*z) = T t^2 * D t) (by
    filter_upwards [hp,hd.eventually_const_lt hl,hd.eventually_lt hlim (by linarith)]
      with t h₁ h₂ h₃
    apply intermediate_value_Ioo (f := fun z => F (σ*z)) (mul_pos hc h₁).le
      (hf.comp (continuous_const.mul continuous_id)).continuousOn
    constructor
    · simpa [hf0] using mul_pos (sq_pos_of_pos h₁) h₂
    · rw [he,mul_pow,hs,one_mul,mul_pow,mul_assoc,mul_left_comm]
      exact mul_lt_mul_of_pos_left h₃ (sq_pos_of_pos h₁))
  have tz : Tendsto z (𝓝[>] 0) (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using ht.const_mul C : Tendsto (fun t => C*T t) _ (𝓝 0))
      (hz'.mono fun _ e => e.1.1.le) (hz'.mono fun _ e => e.1.2.le)
  have ty : Tendsto (fun t => σ*z t) (𝓝[>] 0) (𝓝 0) := by simpa using tz.const_mul σ
  refine ⟨_,ty,?_,?_⟩
  · have hg' := hg.continuousAt.tendsto.comp ty
    rw [hz] at hg'
    refine (((hd.div hg' (by positivity)).sqrt).const_mul σ).congr' ?_
    filter_upwards [hz',hp,hg'.eventually_const_lt (half_pos ha)] with t h₁ h₂ h₃
    change 0 < g (σ*z t) at h₃
    have e := h₁.2
    rw [he,mul_pow,hs,one_mul] at e
    have ee : D t / g (σ*z t) = (z t / T t)^2 := by
      rw [div_pow,div_eq_div_iff h₃.ne' (pow_ne_zero _ h₂.ne')]
      linarith
    change σ*√(D t / g (σ*z t)) = _
    rw [ee,sqrt_sq (div_nonneg h₁.1.1.le h₂.le),mul_div_assoc]
  · filter_upwards [hz'] with t e
    exact ⟨by rw [← mul_assoc,← sq,hs,one_mul]; exact e.1.1,e.2⟩

/-! ## Coalescing simple poles -/

def cubic (A B y : ℝ) := A/2*y^2+B/6*y^3
def split (A B c δ y : ℝ) := cubic A B y - c*δ
def simpleRes (A B ε e : ℝ) (V : ℝ → ℝ) (y : ℝ) :=
  2*(ε-e*V y)/(A+B/2*y)/y

def SimplePole (A B c δ ε e : ℝ) (V : ℝ → ℝ) (y : ℝ) : Prop :=
  split A B c δ y = 0 ∧ deriv (split A B c δ) y ≠ 0 ∧
  Tendsto (fun z => (z-y)*((ε-e*V z)/painleveSpeed (split A B c δ z)))
    (𝓝[≠] y) (𝓝 (simpleRes A B ε e V y))

lemma simple_pole {y δ ε e : ℝ} (hy : y ≠ 0) (hn : A+B/2*y ≠ 0)
    (he : cubic A B y = c*δ) (hv : ContinuousAt V y) :
    SimplePole A B c δ ε e V y := by
  have hz : split A B c δ y = 0 := sub_eq_zero.mpr he
  have hd : HasDerivAt (split A B c δ) ((A+B/2*y)*y) y := by
    apply (((((hasDerivAt_pow 2 y).const_mul (A/2)).add
      ((hasDerivAt_pow 3 y).const_mul (B/6))).sub_const (c*δ))).congr_deriv
    norm_num
    ring
  refine ⟨hz,hd.deriv.symm ▸ mul_ne_zero hn hy,?_⟩
  have hs : HasDerivAt (fun z => painleveSpeed (split A B c δ z)) ((A+B/2*y)*y/2) y := by
    apply (((hd.const_sub 1).sqrt (by simp [hz])).const_sub 1).congr_deriv
    simp [hz,neg_div]
  have ht := hasDerivAt_iff_tendsto_slope.mp hs
  have h0 : (A+B/2*y)*y/2 ≠ 0 := by positivity
  have hh := (((hv.tendsto.const_mul e).const_sub ε).mono_left nhdsWithin_le_nhds).div ht h0
  convert hh.congr' _ using 2
  · unfold simpleRes
    rw [div_div,div_div_eq_mul_div,mul_comm 2]
  · filter_upwards [self_mem_nhdsWithin] with z h
    simp [slope,smul_eq_mul,hz,painleveSpeed,div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc]

def SplitBranch (A B c σ : ℝ) (y : ℝ → ℝ) : Prop :=
  Tendsto y (𝓝[>] 0) (𝓝 0) ∧
  (∀ᶠ δ in 𝓝[>] 0, 0 < σ*y δ ∧ cubic A B (y δ) = c*δ) ∧
  (fun δ => y δ - (σ*√(2*c*δ/A) - c*B/(3*A^2)*δ))
    =O[𝓝[>] 0] (fun δ : ℝ => δ^(3/2 : ℝ))

theorem split_branch (ha : 0 < A) (hc : 0 < c) (hs : σ^2 = 1) (B : ℝ) :
    ∃ y, SplitBranch A B c σ y := by
  have ht : Tendsto Real.sqrt (𝓝[>] 0) (𝓝 0) := by simpa using right_id.sqrt
  have hp : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < √t :=
    by filter_upwards [self_mem_nhdsWithin] with t h using sqrt_pos.mpr h
  have hj : CubicJet (cubic A B) A B := by
    apply IsBigO.of_bound 0
    simp [cubic]
  obtain ⟨y,hy,_,he⟩ := local_root (by unfold cubic; fun_prop) hj ha ht hp
    tendsto_const_nhds hc hs
  have hh : ∀ᶠ t in 𝓝[>] 0, 0 < σ*y t ∧ cubic A B (y t) = c*t := by
    filter_upwards [he,self_mem_nhdsWithin] with t e ht
    rw [sq_sqrt (le_of_lt ht),mul_comm t c] at e
    exact e
  have hb : FoldBranch (-c) A B σ y := by
    refine ⟨hy,fun _ => 0,0,tendsto_const_nhds,?_⟩
    filter_upwards [hh] with t e
    refine ⟨e.1.le,?_⟩
    unfold cubic at e
    linarith [e.2]
  have hpos : 0 < -2 * -c / A := by rw [neg_mul_neg]; positivity
  refine ⟨y,hy,hh,(fold_asymptotic ha.ne' hpos hs hb).congr_left fun t => ?_⟩
  unfold a1_double a2_double
  rw [show 2*c*t/A = (-2 * -c/A)*t by ring, sqrt_mul hpos.le]
  ring

private lemma reciprocal_sum {y z : ℝ} (hy : y ≠ 0) (hz : z ≠ 0) (hne : y ≠ z)
    (he : cubic A B y = cubic A B z) (hd : A/2+B/6*(y+z) ≠ 0) :
    1/y + 1/z = (B/6)/(A/2+B/6*(y+z)) := by
  have eq : (y+z)*(A/2+B/6*(y+z)) - B/6*y*z = 0 := by
    apply (mul_eq_zero.mp (show (y-z)*((y+z)*(A/2+B/6*(y+z)) - B/6*y*z) = 0 by
      unfold cubic at he
      linear_combination he)).resolve_left (sub_ne_zero.mpr hne)
  rw [eq_div_iff hd]
  field_simp only [hy,hz]
  linarith

theorem split_limit {y z : ℝ → ℝ} {ε e d : ℝ} (ha : 0 < A)
    (hy : SplitBranch A B c 1 y) (hz : SplitBranch A B c (-1) z)
    (hv : HasDerivAt V d 0) :
    Tendsto (fun t => simpleRes A B ε e V (y t) + simpleRes A B ε e V (z t))
      (𝓝[>] 0) (𝓝 (residue A B ε e (V 0) d)) := by
  let U := fun r => 2*(ε-e*V r)/(A+B/2*r)
  have hu : HasDerivAt U ((-2*e*d*A-2*(ε-e*V 0)*(B/2))/A^2) 0 := by
    apply ((((hv.const_mul e).const_sub ε).const_mul 2).div
      (((hasDerivAt_id' (0:ℝ)).const_mul (B/2)).const_add A) (by simpa using ha.ne')).congr_deriv
    simp
    ring
  have ht := (continuousAt_dslope_same.mpr hu.differentiableAt).tendsto
  rw [dslope_same,hu.deriv] at ht
  have hl := ((hy.1.add hz.1).const_mul (B/6)).const_add (A/2)
  simp only [add_zero,mul_zero] at hl
  have hsum := ((ht.comp hy.1).add (ht.comp hz.1)).add
    ((tendsto_const_nhds (x := B/6) |>.div hl (half_pos ha).ne').const_mul (U 0))
  convert hsum.congr' _ using 2
  · unfold U residue
    simp only [mul_zero,add_zero]
    field_simp
    ring
  · filter_upwards [hy.2.1,hz.2.1,hl.eventually_ne (half_pos ha).ne'] with t ey ez hn
    have py : 0 < y t := by simpa using ey.1
    have pz : z t < 0 := by simpa using ez.1
    have he := reciprocal_sum py.ne' pz.ne (pz.trans py).ne' (ey.2.trans ez.2.symm) hn
    change dslope U 0 (y t) + dslope U 0 (z t) + U 0 * (_ / _) =
      U (y t)/y t + U (z t)/z t
    rw [← he,dslope_of_ne _ py.ne',dslope_of_ne _ pz.ne]
    simp only [slope,smul_eq_mul,vsub_eq_sub,sub_zero]
    ring

theorem regularization (ha : 0 < A) (hc : 0 < c) (B ε e : ℝ) {d : ℝ}
    (hv : HasDerivAt V d 0) (hv' : ∀ᶠ r in 𝓝 0, ContinuousAt V r) :
    ∃ y z, SplitBranch A B c 1 y ∧ SplitBranch A B c (-1) z ∧
      (∀ᶠ t in 𝓝[>] 0, SimplePole A B c t ε e V (y t) ∧ SimplePole A B c t ε e V (z t)) ∧
      Tendsto (fun t => simpleRes A B ε e V (y t) + simpleRes A B ε e V (z t))
        (𝓝[>] 0) (𝓝 (residue A B ε e (V 0) d)) := by
  obtain ⟨y,hy⟩ := split_branch ha hc (by norm_num : (1:ℝ)^2 = 1) B
  obtain ⟨z,hz⟩ := split_branch ha hc (by norm_num : (-1:ℝ)^2 = 1) B
  refine ⟨y,z,hy,hz,?_,split_limit ha hy hz hv⟩
  have ht : ∀ᶠ r in 𝓝 (0:ℝ), A+B/2*r ≠ 0 :=
    (show ContinuousAt (fun r => A+B/2*r) 0 by fun_prop).eventually_ne (by simpa using ha.ne')
  filter_upwards [hy.2.1,hz.2.1,hy.1.eventually ht,hz.1.eventually ht,
    hy.1.eventually hv',hz.1.eventually hv'] with t ey ez ny nz vy vz
  exact ⟨simple_pole (right_ne_zero_of_mul ey.1.ne') ny ey.2 vy,
    simple_pole (right_ne_zero_of_mul ez.1.ne') nz ez.2 vz⟩

/-! ## Nonlinear tangent recovery and horizon energy -/

def dilation (q : ℝ) (x : ℝ → ℝ) (t : ℝ) := fraction (physCharge q) (x t)
def radius (p : NLEDBTZParams) (q w : ℝ) (x y : ℝ → ℝ) (t : ℝ) :=
  dilation q x t * (p.statRadius q w + y t)
def massCurvature (p : NLEDBTZParams) (w : ℝ) := π/p.κ * f₂ p w
def energy (p : NLEDBTZParams) (q : ℝ) (x R : ℝ → ℝ) (t : ℝ) :=
  1 - p.potential (remQ q x t) (R t) * deriv x t

lemma dilation_limit (q : ℝ) (hz : x 0 = 0) (hx : ContinuousAt x 0) :
    Tendsto (dilation q x) (𝓝[>] 0) (𝓝 1) := by
  simpa [dilation,fraction,hz] using
    ((hx.tendsto.comp right_id).div_const (physCharge q)).const_sub 1

lemma scaled_equation (h : p.IsMultiHorizonSector q) (w : ℝ)
    (hs : 0 < dilation q x E) (y : ℝ → ℝ) :
    dilation q x E ^ 2 * lapse p q w (y E) + p.κ/π*gap (curve p w) x (physCharge q) E =
      p.κ/π * (p.massFn (remQ q x E) (radius p q w x y E) - (p.critMass q w - E)) := by
  rw [lapse_eq,radius,show remQ q x E = dilation q x E*q from rfl,mass_homogeneous _ _ _ hs]
  unfold gap criticalMassDiff
  rw [normalized h, show curve p w (physCharge q) = _ from (critMass_eq_critMassQ p q w).symm]
  unfold dilation
  ring

lemma curvature_pos' (h : p.IsMultiHorizonSector q) (b : Branches p u w) :
    0 < massCurvature p w := mul_pos (div_pos pi_pos p.hκ) (signs h b).1

lemma electric_slope (h : p.IsMultiHorizonSector q) (b : Branches p u w) :
    electric p w * (p.potential q (p.statRadius q w))⁻¹ =
      -(massCurvature p w * (p.statRadius q w/(2*p.critMass q w))) := by
  rw [(extremal_law h ⟨b.lower,b.below.le⟩).2.2.1,inv_div]
  have hw : w ≠ 0 := ne_of_lt (by linarith [b.below])
  have hm := (critical_window h b).1
  have hk := p.hκ
  have hl := p.hℓ
  have hg := p.hγ
  unfold electric massCurvature f₂ statRadius physCharge
  field_simp
  ring

theorem recovering_branch (h : p.IsMultiHorizonSector q) (b : Branches p u w)
    (hs : Tendsto (dilation q x) (𝓝[>] 0) (𝓝 1))
    {J : ℝ} (hj : J < 0)
    (hd : Tendsto (fun t => gap (curve p w) x (physCharge q) t/t^2) (𝓝[>] 0) (𝓝 (J/2)))
    (hσ : σ^2 = 1) :
    ∃ y : ℝ → ℝ, Tendsto y (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun t => dilation q x t*y t/t) (𝓝[>] 0) (𝓝 (σ*√(-J/massCurvature p w))) ∧
      ∀ᶠ t in 𝓝[>] 0, p.statRadius (remQ q x t) u < radius p q w x y t ∧
        0 < σ*(radius p q w x y t - p.statRadius (remQ q x t) w) ∧
        p.massFn (remQ q x t) (radius p q w x y t) = p.critMass q w - t := by
  have ht : Tendsto (fun t => t/dilation q x t) (𝓝[>] 0) (𝓝 0) := by
    simpa using right_id.div hs one_ne_zero
  have hp : ∀ᶠ t in 𝓝[>] 0, 0 < t/dilation q x t := by
    filter_upwards [self_mem_nhdsWithin,hs.eventually_const_lt zero_lt_one] with t he h'
    exact div_pos he h'
  have hc : Continuous (lapse p q w) := by
    simp_rw [show lapse p q w = fun y => _ from funext (lapse_eq p q w)]
    exact continuous_const.mul (((mass_continuous (isRealSector_of_multiHorizon h)).comp
      (continuous_const.add continuous_id)).sub continuous_const)
  have hk := div_pos p.hκ pi_pos
  obtain ⟨y,hy,hl,he⟩ := local_root hc (nled_jet h b) (signs h b).1 ht hp
    (hd.neg.const_mul (p.κ/π)) (mul_pos hk (by linarith)) hσ
  refine ⟨y,hy,?_,?_⟩
  · rw [show -J/massCurvature p w = p.κ/π * -(J/2) / (f₂ p w/2) by
      unfold massCurvature; simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]; ring]
    exact hl.congr fun t => by simp only [div_div_eq_mul_div]; ring
  · obtain ⟨_,hu,hw⟩ := stat_order h.1 b.left b.right b.below
    filter_upwards [he,hs.eventually_const_lt zero_lt_one,self_mem_nhdsWithin,
      hy.eventually_const_lt (sub_neg.mpr (hu.trans hw))] with t hy' h' ht' hu'
    have et : t ≠ 0 := (show 0 < t from ht').ne'
    have st (v : ℝ) : p.statRadius (remQ q x t) v = dilation q x t*p.statRadius q v := by
      unfold statRadius remQ dilation
      ring
    refine ⟨?_,?_,?_⟩
    · rw [radius,st]
      exact mul_lt_mul_of_pos_left (by linarith) h'
    · rw [radius,st,mul_add,add_sub_cancel_left,mul_left_comm]
      exact mul_pos h' hy'.1
    · apply sub_eq_zero.mp
      apply (mul_eq_zero.mp (show p.κ/π * (p.massFn (remQ q x t) (radius p q w x y t) -
          (p.critMass q w-t)) = 0 by
        rw [← scaled_equation h w h',hy'.2]
        field_simp
        ring)).resolve_left hk.ne'

/-- Leading horizon energy on a moving outer branch. The electrostatic
derivative here is evaluated at the displaced root. -/
theorem running_limit (h : p.IsMultiHorizonSector q) (b : Branches p u w)
    (hz : x 0 = 0) (hx : HasDerivAt x (p.potential q (p.statRadius q w))⁻¹ 0)
    (ha : HasDerivAt (deriv x) α 0) {y : ℝ → ℝ} {d : ℝ}
    (hy : Tendsto y (𝓝[>] 0) (𝓝 0))
    (hd : Tendsto (fun t => dilation q x t*y t/t) (𝓝[>] 0) (𝓝 d)) :
    Tendsto (fun t => energy p q x (radius p q w x y) t/t) (𝓝[>] 0)
      (𝓝 (acceleration (p.critMass q w) (physCharge q) α +
        massCurvature p w * (p.statRadius q w/(2*p.critMass q w))*d)) := by
  let Φ := p.potential q (p.statRadius q w)
  let V := fun r => p.potential q (p.statRadius q w + r)
  let H := fun t => 1-dilation q x t*Φ*deriv x t
  have law : Φ = 2*p.critMass q w/physCharge q :=
    (extremal_law h ⟨b.lower,b.below.le⟩).2.2.1
  have hm := (critical_window h b).1
  have hn := Q_ne h
  have hφ : Φ ≠ 0 := by rw [law]; positivity
  have h0 : H 0 = 0 := by
    unfold H dilation fraction
    rw [hz,hx.deriv,zero_div,sub_zero,one_mul,mul_inv_cancel₀ hφ,sub_self]
  have hh : HasDerivAt H (acceleration (p.critMass q w) (physCharge q) α) 0 := by
    apply (((((hx.div_const (physCharge q)).const_sub 1).mul_const Φ).mul ha).const_sub
      1).congr_deriv
    rw [hz,hx.deriv]
    change -(_ * Φ⁻¹ + _ * α) = _
    unfold acceleration
    dsimp only [Φ] at law ⊢
    rw [law,inv_div]
    field_simp
    ring
  have ht := ratio hh
  simp only [h0,sub_zero] at ht
  have hs := dilation_limit q hz hx.continuousAt
  have hv := (continuousAt_dslope_same.mpr (phi_radial h b).differentiableAt).tendsto
  rw [dslope_same,(phi_radial h b).deriv] at hv
  have hx' := ha.continuousAt.tendsto.comp right_id
  rw [hx.deriv] at hx'
  have hl := ht.sub (((hv.comp hy).mul hx').mul hd)
  rw [electric_slope h b,neg_mul,sub_neg_eq_add] at hl
  apply hl.congr'
  filter_upwards [hs.eventually_const_lt zero_lt_one] with t hp
  have he : y t * dslope V 0 (y t) = V (y t) - Φ := by
    simpa [smul_eq_mul,V,Φ] using sub_smul_dslope V 0 (y t)
  rw [energy,radius,show remQ q x t = dilation q x t*q from rfl,potential_scale _ _ _ hp]
  change (1-dilation q x t*Φ*deriv x t)/t -
    dslope V 0 (y t)*deriv x t*(dilation q x t*y t/t) =
      (1-dilation q x t*V (y t)*deriv x t)/t
  rw [show V (y t) = _ from (sub_eq_iff_eq_add.mp he.symm)]
  ring

/-- A linearly moving root forces the second-order gap coefficient.
In particular nonzero linear splitting cannot occur at equality. -/
theorem necessary_curvature (h : p.IsMultiHorizonSector q) (b : Branches p u w)
    {J d : ℝ} {y : ℝ → ℝ}
    (hs : Tendsto (dilation q x) (𝓝[>] 0) (𝓝 1))
    (hy : Tendsto y (𝓝[>] 0) (𝓝 0))
    (hd : Tendsto (fun t => dilation q x t*y t/t) (𝓝[>] 0) (𝓝 d))
    (hg : Tendsto (fun t => gap (curve p w) x (physCharge q) t/t^2) (𝓝[>] 0) (𝓝 (J/2)))
    (he : ∀ᶠ t in 𝓝[>] 0, p.massFn (remQ q x t) (radius p q w x y t) = p.critMass q w-t) :
    J = -massCurvature p w*d^2 := by
  obtain ⟨g,h0,hg',eq⟩ := (nled_jet h b).factor
  have hl := ((hd.pow 2).mul (hg'.continuousAt.tendsto.comp hy)).add (hg.const_mul (p.κ/π))
  have hz : d^2*g 0 + p.κ/π*(J/2) = 0 := by
    apply tendsto_nhds_unique hl
    apply tendsto_const_nhds.congr'
    filter_upwards [he,hs.eventually_const_lt zero_lt_one] with t e hp
    have idt := scaled_equation h w hp y
    rw [e,sub_self,mul_zero,eq] at idt
    change 0 = (dilation q x t*y t/t)^2*g (y t) + p.κ/π*(_/t^2)
    linear_combination -(1/t^2)*idt
  rw [h0] at hz
  have hk := p.hκ
  have hπ := pi_pos
  unfold massCurvature
  field_simp at hz ⊢
  linarith

def Pair (p : NLEDBTZParams) (q u w m r s : ℝ) : Prop :=
  p.statRadius q u < r ∧ r < p.statRadius q w ∧ p.statRadius q w < s ∧
  p.massFn q r = m ∧ p.massFn q s = m ∧
  deriv (p.massFn q) r < 0 ∧ 0 < deriv (p.massFn q) s

/-- The physical radii on both sides of the moving minimum and the actual
running energy factor at the event horizon. -/
theorem nonlinear_recovery (h : p.IsMultiHorizonSector q) (b : Branches p u w)
    (hz : x 0 = 0) (hx : HasDerivAt x (p.potential q (p.statRadius q w))⁻¹ 0)
    (ha : HasDerivAt (deriv x) α 0) (hs : ∀ᶠ t in 𝓝 0, DifferentiableAt ℝ x t)
    (hr : 1/(4*p.critMass q w ^ 2) < α/physCharge q) :
    let m := p.critMass q w
    let a := massCurvature p w
    let d := √(-acceleration m (physCharge q) α/a)
    0 < d ∧ ∃ R S : ℝ → ℝ,
      (∀ᶠ t in 𝓝[>] 0, Pair p (remQ q x t) u w (m-t) (R t) (S t)) ∧
      Tendsto (fun t => (S t - R t)/t) (𝓝[>] 0) (𝓝 (2*d)) ∧
      Tendsto (fun t => energy p q x S t/t) (𝓝[>] 0)
        (𝓝 (a*d*(p.statRadius q w/(2*m)-d))) := by
  intro m a d
  have hj := (recovery_test (critical_window h b).1).mpr hr
  have hp := curvature_pos' h b
  have hd := div_pos (neg_pos.mpr hj) hp
  have hg := (tangent h b hz hx ha hs).2.2
  have ht := dilation_limit q hz hx.continuousAt
  obtain ⟨y,hy,dy,ey⟩ := recovering_branch h b ht hj hg (by norm_num : (1:ℝ)^2 = 1)
  obtain ⟨z,_,dz,ez⟩ := recovering_branch h b ht hj hg (by norm_num : (-1:ℝ)^2 = 1)
  rw [one_mul] at dy
  rw [neg_one_mul] at dz
  refine ⟨sqrt_pos.mpr hd, radius p q w x z, radius p q w x y, ?_, ?_, ?_⟩
  · filter_upwards [ey,ez,ht.eventually_const_lt zero_lt_one] with t e f ht'
    have hq := (gap_geometry h b (x := x) (E := t) ht').1
    obtain ⟨_,hm,ho⟩ := derivative_signs (isRealSector_of_multiHorizon hq) hq.1 b
    have h₁ := sub_pos.mp (show 0 < _ - _ by simpa only [one_mul] using e.2.1)
    have h₂ := sub_neg.mp (show _ - _ < 0 by simpa only [neg_one_mul,neg_pos] using f.2.1)
    exact ⟨f.1,h₂,h₁,f.2.2,e.2.2,hm _ ⟨f.1,h₂⟩,ho _ h₁⟩
  · rw [show 2*d = d - -d by ring]
    exact (dy.sub dz).congr fun t => by unfold radius; ring
  · have he : acceleration m (physCharge q) α = -a*d^2 := by
      unfold d
      rw [sq_sqrt hd.le]
      have hn : a ≠ 0 := hp.ne'
      field_simp
      ring
    have hl := running_limit h b hz hx ha hy dy
    convert hl using 2
    change a*d*(_-d) = acceleration m (physCharge q) α + a*_ * d
    rw [he]
    ring

theorem energy_sign {H : ℝ → ℝ} {a d v : ℝ} (ha : 0 < a) (hd : 0 < d)
    (he : Tendsto (fun t => H t/t) (𝓝[>] 0) (𝓝 (a*d*(v-d)))) :
    (d < v → ∀ᶠ t in 𝓝[>] 0, 0 < H t) ∧
    (v < d → ∀ᶠ t in 𝓝[>] 0, H t < 0) ∧
    (v = d → Tendsto (fun t => H t/t) (𝓝[>] 0) (𝓝 0)) := by
  refine ⟨fun h => ?_,fun h => ?_,fun h => by simpa [h] using he⟩
  · filter_upwards [he.eventually_const_lt (mul_pos (mul_pos ha hd) (sub_pos.mpr h)),
      self_mem_nhdsWithin] with t hp ht
    exact (div_pos_iff_of_pos_right ht).mp hp
  · filter_upwards [he.eventually_lt_const (mul_neg_of_pos_of_neg (mul_pos ha hd)
      (sub_neg.mpr h)), self_mem_nhdsWithin] with t hp ht
    simpa using (div_lt_iff₀ (show 0 < t from ht)).mp hp

/-- A positive quadratic gap also excludes the outer roots. -/
theorem nonlinear_loss (h : p.IsMultiHorizonSector q) (b : Branches p u w)
    (hz : x 0 = 0) (hx : HasDerivAt x (p.potential q (p.statRadius q w))⁻¹ 0)
    (ha : HasDerivAt (deriv x) α 0) (hs : ∀ᶠ t in 𝓝 0, DifferentiableAt ℝ x t)
    (hr : 0 < acceleration (p.critMass q w) (physCharge q) α) :
    ∀ᶠ t in 𝓝[>] 0, ∀ r ≥ p.statRadius (remQ q x t) u,
      0 < p.massFn (remQ q x t) r - (p.critMass q w-t) := by
  have hg := (tangent h b hz hx ha hs).2.2
  filter_upwards [(dilation_limit q hz hx.continuousAt).eventually_const_lt zero_lt_one,
    hg.eventually_const_lt (half_pos hr),self_mem_nhdsWithin] with t ht he hp
  exact (gap_geometry h b (x := x) (E := t) ht).2.2.1
    ((div_pos_iff_of_pos_right (sq_pos_of_pos (show 0 < t from hp))).mp he)

theorem linear_barrier (h : p.IsMultiHorizonSector q) (b : Branches p u w)
    (he : 0 < E) (hn : 0 ≤ 1-η*p.potential q (p.statRadius q w))
    (hs : 0 < fraction (physCharge q) (η*E)) :
    ∀ r ≥ p.statRadius (fraction (physCharge q) (η*E)*q) u,
      0 < p.massFn (fraction (physCharge q) (η*E)*q) r - (p.critMass q w-E) := by
  apply (gap_geometry h b (x := fun t => η*t) (E := E) hs).2.2.1
  unfold gap
  rw [show curve p w (physCharge q) = _ from (critMass_eq_critMassQ p q w).symm]
  exact linear_no_go h b he hn

/-! ## Signed semicircular contribution of the principal part -/

/-- Parameterizing the upper indentation by z = ρ exp(iθ) gives
Im[(a/z² + b/z) i z] = (a/ρ) cos θ + b. The orientation is π to zero. -/
theorem arc_imaginary (a b ρ : ℝ) (hρ : 0 < ρ) :
    (∫ θ : ℝ in π..0, let z := (ρ:ℂ)*Complex.exp (θ*Complex.I)
      (((a:ℂ)/z^2 + (b:ℂ)/z)*(z*Complex.I)).im) = -π*b := by
  have eq (θ : ℝ) :
      let z := (ρ:ℂ)*Complex.exp (θ*Complex.I)
      (((a:ℂ)/z^2 + (b:ℂ)/z)*(z*Complex.I)).im = a/ρ*cos θ + b := by
    intro z
    have hn : (ρ:ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
    have hz : z ≠ 0 := mul_ne_zero hn (Complex.exp_ne_zero _)
    rw [← mul_assoc,Complex.mul_I_im,
      show ((a:ℂ)/z^2 + (b:ℂ)/z)*z = (a:ℂ)/z+b by field_simp; ring]
    unfold z
    rw [← div_div,div_eq_mul_inv _ (Complex.exp _),← Complex.exp_neg,
      ← neg_mul, ← Complex.ofReal_neg, ← Complex.ofReal_div]
    rw [Complex.add_re,Complex.mul_re,Complex.exp_ofReal_mul_I_re]
    simp
  simp_rw [eq]
  rw [intervalIntegral.integral_add,intervalIntegral.integral_const_mul,integral_cos,
    intervalIntegral.integral_const]
  · simp
  · exact (show Continuous (fun θ : ℝ => a/ρ*cos θ) by fun_prop).intervalIntegrable _ _
  · exact intervalIntegrable_const


theorem closed_potential (h : p.IsMultiHorizonSector q) (b : Branches p u w) :
    p.potential q (p.statRadius q w) = -2*p.κ*q*p.ℓ^2*w*(w+2)/p.γ^2 := by
  rw [(extremal_law h ⟨b.lower,b.below.le⟩).2.2.1]
  have hq := charge_ne (isRealSector_of_multiHorizon h)
  have hg := p.hγ
  have hπ := pi_pos
  unfold critMass physCharge
  field_simp
  ring

theorem threshold_sign (b : Branches p u w) (e : ℝ) :
    0 < nledRes p q w (e*p.potential q (p.statRadius q w)) e ↔ 0 < e/p.γ := by
  have hw : w < 0 := by linarith [b.below]
  have hl := p.hℓ
  unfold nledRes
  rw [sub_self,mul_zero,sub_zero,mul_pos_iff_of_pos_left
    (mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos (by norm_num) (by positivity)) hw)]

theorem positive_charge_test (hm : 0 < M) (hq : 0 < Q) :
    acceleration M Q α < 0 ↔ Q/(4*M^2) < α := by
  rw [recovery_test hm,lt_div_iff₀ hq]
  ring_nf

theorem negative_charge_test (hm : 0 < M) (hq : Q < 0) :
    acceleration M Q α < 0 ↔ α < Q/(4*M^2) := by
  rw [recovery_test hm,lt_div_iff_of_neg hq]
  ring_nf


/-- Higher-order contact with the tracking channel. The sign is decided
by the first deviation from tracking, even for non-polynomial profiles. -/
theorem tracking_comparison (h : p.IsMultiHorizonSector q) (b : Branches p u w)
    (he : E < p.critMass q w) {z : ℝ} (hs : 0 < fraction (physCharge q) z) :
    let m := p.critMass q w
    let Q := physCharge q
    let Δ := criticalMassDiff (curve p w) m Q z E
    Δ = m * (fraction Q z + scale m E) * ((tracking m Q E - z)/Q) ∧
    (Δ < 0 ↔ tracking m Q E / Q < z/Q) ∧
    (Δ = 0 ↔ z = tracking m Q E) ∧
    (0 < Δ ↔ z/Q < tracking m Q E / Q) := by
  intro m Q Δ
  have hm : 0 < m := (critical_window h b).1
  have hn : Q ≠ 0 := Q_ne h
  have hp : 0 < m * (fraction Q z + scale m E) :=
    mul_pos hm (add_pos hs (scale_pos hm he))
  have eq : Δ = m * (fraction Q z + scale m E) * ((tracking m Q E-z)/Q) := by
    have ht : (tracking m Q E-z)/Q = fraction Q z - scale m E := by
      unfold tracking fraction
      rw [sub_div,mul_div_cancel_left₀ _ hn]
      ring
    have hm' : m * scale m E^2 = m-E := by
      unfold scale
      rw [sq_sqrt (sub_pos.mpr ((div_lt_one hm).mpr he)).le,mul_sub,mul_one,mul_div_cancel₀ _ hm.ne']
    rw [ht]
    unfold Δ criticalMassDiff Q
    rw [normalized h]
    change m * fraction Q z ^ 2 - (m-E) = _
    linear_combination hm'
  refine ⟨eq,?_,?_,?_⟩
  · rw [eq,sub_div,← mul_zero (m * (fraction Q z + scale m E)),mul_lt_mul_left hp,sub_neg]
  · rw [eq,mul_eq_zero,or_iff_right hp.ne',div_eq_zero_iff,or_iff_left hn,sub_eq_zero,eq_comm]
  · rw [eq,mul_pos_iff_of_pos_left hp,sub_div,sub_pos]

end HorizonKinematics.Future.ExtremalTunneling
end
