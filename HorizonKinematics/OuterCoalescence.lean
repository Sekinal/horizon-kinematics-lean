import HorizonKinematics.Basic

/-!
# Approach to outer coalescence (Section 5)

We use the physical mass throughout. On a neutral branch the first law is
`m' = B T`, with constant entropy gradient `B`. Passing to radius as the
integration variable removes the singularity of the inverse temperature
at the endpoint. The auxiliary branch argument follows VerifySec5.
-/

noncomputable section
namespace HorizonKinematics.OuterCoalescence

open Real Set Filter Topology Asymptotics

/-! ### Convexity and the integrated first law -/

section BranchBounds

structure Branch (a : ℝ) (g p h j : ℝ → ℝ) : Prop where
  base : g a = 0
  critical : p a = 0
  dg : ∀ x, a ≤ x → HasDerivAt g (p x) x
  dp : ∀ x, a ≤ x → HasDerivAt p (h x) x
  dh : ∀ x, a ≤ x → HasDerivAt h (j x) x
  slope : ∀ x, a < x → 0 < p x
  third : ∀ x, a < x → 0 < j x

variable {a b r B : ℝ} {g p h j : ℝ → ℝ}

theorem Branch.gap (H : Branch a g p h j) (hr : a < r) : 0 < g r := by
  have mono : StrictMonoOn g (Ici a) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici a)
    · exact fun x hx => (H.dg x hx).continuousAt.continuousWithinAt
    rw [interior_Ici]
    intro x hx
    rw [(H.dg x (le_of_lt hx)).deriv]
    exact H.slope x hx
  simpa [H.base] using mono (left_mem_Ici) (mem_Ici.mpr hr.le) hr

theorem Branch.defect (H : Branch a g p h j) (hr : a < r) :
    p r ^ 2 < 2 * g r * h r := by
  let F := fun x => 2 * g x * h x - p x ^ 2
  have hd (x : ℝ) (hx : a ≤ x) : HasDerivAt F (2 * g x * j x) x := by
    convert (((H.dg x hx).const_mul 2).mul (H.dh x hx)).sub ((H.dp x hx).pow 2) using 1
    norm_num
  have mono : StrictMonoOn F (Ici a) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici a)
    · exact fun x hx => (hd x hx).continuousAt.continuousWithinAt
    rw [interior_Ici]
    intro x hx
    rw [(hd x (le_of_lt hx)).deriv]
    exact mul_pos (mul_pos (by norm_num) (H.gap hx)) (H.third x hx)
  have hm := mono left_mem_Ici (mem_Ici.mpr hr.le) hr
  simpa [F, H.base, H.critical, sub_pos] using hm

/-- The derivative of √g is a positive constant times T/√g. -/
theorem Branch.mono (H : Branch a g p h j) :
    StrictMonoOn (fun x => p x / (2 * √(g x))) (Ioi a) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioi a)
  · intro x hx
    have hx' : a ≤ x := le_of_lt hx
    exact ((H.dp x hx').div (((H.dg x hx').sqrt (H.gap hx).ne').const_mul 2)
      (by have := H.gap hx; positivity)).continuousAt.continuousWithinAt
  rw [interior_Ioi]
  intro x hx
  have hx' : a ≤ x := le_of_lt hx
  have hs : 0 < √(g x) := Real.sqrt_pos.mpr (H.gap hx)
  rw [((H.dp x hx').div (((H.dg x hx').sqrt (H.gap hx).ne').const_mul 2)
    (by positivity)).deriv]
  apply div_pos _ (by positivity)
  apply sub_pos.mpr
  rw [← mul_div_assoc, ← mul_div_assoc, div_lt_iff₀ (by positivity)]
  nlinarith [congrArg (fun y => 4 * h x * y) (Real.sq_sqrt (H.gap hx).le), H.defect hx]

/-- b is the post-emission radius and may equal a. This evaluates the first-law integral in radius coordinates. -/
theorem Branch.emission (H : Branch a g p h j) (hab : a ≤ b) (hbr : b < r) (hB : 0 < B) :
    let ω := g r - g b
    ω / (p r / B) * (2 / (1 + √(1 - ω / g r))) < B * (r - b) := by
  dsimp only
  have hr := hab.trans_lt hbr
  have hg := H.gap hr
  have hp := H.slope r hr
  have hb : 0 ≤ g b := by
    rcases hab.eq_or_lt with he | ht
    · rw [← he, H.base]
    exact (H.gap ht).le
  have cont : ContinuousOn g (Icc b r) :=
    fun x hx => (H.dg x (hab.trans hx.1)).continuousAt.continuousWithinAt
  obtain ⟨c,hc,he⟩ := exists_hasDerivAt_eq_slope (fun x => √(g x))
    (fun x => p x / (2 * √(g x))) hbr cont.sqrt
    (fun x hx => (H.dg x (hab.trans hx.1.le)).sqrt (H.gap (hab.trans_lt hx.1)).ne')
  have chord := H.mono (mem_Ioi.mpr (hab.trans_lt hc.1)) (mem_Ioi.mpr hr) hc.2
  dsimp only at chord he
  rw [he] at chord
  have hs := Real.sqrt_pos.mpr hg
  have hs' := Real.sqrt_nonneg (g b)
  have hs2 : 0 < 1 + √(g b) / √(g r) := by positivity
  rw [show 1 - (g r - g b) / g r = g b / g r by field_simp, Real.sqrt_div hb]
  calc
    _ = B * ((√(g r) - √(g b)) * (2 * √(g r)) / p r) := by
      field_simp
      nlinarith [congrArg (fun z => 2 * B * √(g r) * z) (Real.sq_sqrt hg.le),
        congrArg (fun z => 2 * B * √(g r) * z) (Real.sq_sqrt hb)]
    _ < _ := by
      apply mul_lt_mul_of_pos_left _ hB
      rw [div_lt_iff₀ hp, mul_comm (r - b)]
      exact (div_lt_div_iff₀ (sub_pos.mpr hbr) (by positivity)).mp chord

/-- (5.14), with C = 2π ε*. Only the upper bound on the reciprocal slope is needed. -/
theorem cooling {T v : ℝ → ℝ} {t₀ t C : ℝ} (ht : t₀ < t) (hC : 0 ≤ C)
    (pos : ∀ x ∈ Icc t₀ t, 0 < T x)
    (hc : ContinuousOn T (Icc t₀ t))
    (hd : ∀ x ∈ Ioo t₀ t, HasDerivAt T (v x) x)
    (slow : ∀ x ∈ Ioo t₀ t, |v x| / T x ^ 2 ≤ C) :
    T t₀ / (1 + C * T t₀ * (t - t₀)) ≤ T t := by
  have invD : ∀ x ∈ Ioo t₀ t, HasDerivAt (fun s => (T s)⁻¹) (-v x / T x ^ 2) x :=
    fun x hx => (hd x hx).inv (pos x (Ioo_subset_Icc_self hx)).ne'
  obtain ⟨c,hc,he⟩ := exists_hasDerivAt_eq_slope (fun s => (T s)⁻¹)
    (fun s => -v s / T s ^ 2) ht
    (hc.inv₀ fun x hx => (pos x hx).ne') invD
  have h := (div_le_div_of_nonneg_right (neg_le_abs (v c)) (sq_nonneg (T c))).trans (slow c hc)
  rw [he, div_le_iff₀ (sub_pos.mpr ht)] at h
  have h0 := pos t₀ (left_mem_Icc.mpr ht.le)
  have h1 := pos t (right_mem_Icc.mpr ht.le)
  have h2 := sub_pos.mpr ht
  rw [div_le_iff₀ (by positivity)]
  field_simp at h
  rw [div_le_iff₀ (mul_pos h1 h0)] at h
  linarith

end BranchBounds

/-! ### Physical derivatives and the stationary point -/

variable {p : NLEDBTZParams} {q w r : ℝ}

def entropySlope (p : NLEDBTZParams) := 4 * π ^ 2 / p.κ

lemma entropySlope_pos (p : NLEDBTZParams) : 0 < entropySlope p :=
  div_pos (by positivity) p.hκ

def chargeFactor (p : NLEDBTZParams) (q : ℝ) := √2 * p.κ * q / p.γ

def curvature (p : NLEDBTZParams) (q r : ℝ) :=
  2 * π / p.κ * (1 / p.ℓ ^ 2 - chargeFactor p q / r)

def thirdRadial (p : NLEDBTZParams) (q r : ℝ) :=
  2 * π / p.κ * chargeFactor p q / r ^ 2

lemma chargeFactor_pos (h : p.IsMultiHorizonSector q) : 0 < chargeFactor p q := by
  unfold chargeFactor
  rw [mul_div_assoc]
  exact mul_pos (mul_pos (by positivity) p.hκ) h.1

lemma charge_ne (h : p.IsMultiHorizonSector q) : q ≠ 0 := by
  intro he
  have := h.1
  simp [he] at this

lemma radius_pos (h : p.IsMultiHorizonSector q) (hw : w < -1) :
    0 < p.statRadius q w := by
  rw [show p.statRadius q w = chargeFactor p q * p.ℓ ^ 2 * (-w) by
    unfold NLEDBTZParams.statRadius chargeFactor
    ring]
  have := chargeFactor_pos h
  have := p.hℓ
  have : 0 < -w := by linarith
  positivity

lemma log_deriv (h : p.IsMultiHorizonSector q) (hr : 0 < r) :
    HasDerivAt (fun x => log (p.β * p.γ * x / (√2 * q))) (1 / r) r := by
  have hq := charge_ne h
  have hγ := p.hγ
  have hβ := p.hβ
  have hi : HasDerivAt (fun x : ℝ => x) 1 r := hasDerivAt_id r
  convert (((hi.const_mul (p.β * p.γ)).div_const (√2 * q)).log
    (by dsimp; exact div_ne_zero (by positivity) (by positivity))) using 1
  field_simp

set_option maxHeartbeats 800000 in
/-- Radial first law in physical units. -/
theorem mass_deriv (h : p.IsMultiHorizonSector q) (hr : 0 < r) :
    HasDerivAt (p.massFn q) (entropySlope p * p.temp q r) r := by
  have hi : HasDerivAt (fun x : ℝ => x) 1 r := hasDerivAt_id r
  have hk := p.hκ
  have hl := p.hℓ
  have hg := p.hγ
  convert ((((hi.pow 2).div_const (p.ℓ ^ 2)).sub
    (((hi.const_mul (2 * √2 * p.κ * q)).div_const p.γ).mul
      (log_deriv h hr))).const_mul (π / p.κ)) using 1
  unfold entropySlope NLEDBTZParams.temp
  field_simp [pi_ne_zero]
  ring

lemma temp_deriv (h : p.IsMultiHorizonSector q) (hr : 0 < r) :
    HasDerivAt (p.temp q) (curvature p q r / entropySlope p) r := by
  have hi : HasDerivAt (fun x : ℝ => x) 1 r := hasDerivAt_id r
  have hk := p.hκ
  have hl := p.hℓ
  have hg := p.hγ
  convert ((hi.div_const (2 * π * p.ℓ ^ 2)).sub
    (((log_deriv h hr).add_const 1).const_mul (√2 * p.κ * q / (2 * π * p.γ)))) using 1
  unfold curvature chargeFactor entropySlope
  field_simp [pi_ne_zero]
  ring

lemma slope_deriv (h : p.IsMultiHorizonSector q) (hr : 0 < r) :
    HasDerivAt (fun x => entropySlope p * p.temp q x) (curvature p q r) r := by
  convert (temp_deriv h hr).const_mul (entropySlope p) using 1
  rw [mul_div_cancel₀ _ (entropySlope_pos p).ne']

lemma curvature_deriv (p : NLEDBTZParams) (q : ℝ) (hr : 0 < r) :
    HasDerivAt (curvature p q) (thirdRadial p q r) r := by
  have hi : HasDerivAt (fun x : ℝ => x) 1 r := hasDerivAt_id r
  convert ((((hasDerivAt_const r (chargeFactor p q)).div hi hr.ne').const_sub
    (1 / p.ℓ ^ 2)).const_mul (2 * π / p.κ)) using 1
  unfold thirdRadial
  ring

lemma second_eq (h : p.IsMultiHorizonSector q) (hr : 0 < r) :
    deriv (deriv (p.massFn q)) r = curvature p q r := by
  apply HasDerivAt.deriv
  apply (slope_deriv h hr).congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hr] with x hx using (mass_deriv h hx).deriv

lemma third_eq (h : p.IsMultiHorizonSector q) (hr : 0 < r) :
    deriv (deriv (deriv (p.massFn q))) r = thirdRadial p q r := by
  apply HasDerivAt.deriv
  apply (curvature_deriv p q hr).congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hr] with x hx using second_eq h hx

lemma third_pos (h : p.IsMultiHorizonSector q) (hr : 0 < r) :
    0 < thirdRadial p q r :=
  div_pos (mul_pos (div_pos (by positivity) p.hκ) (chargeFactor_pos h)) (by positivity)

lemma lambert_exp (h : p.IsMultiHorizonSector q) (hw : IsLambertWNeg1 p.lambertArg w) :
    -w * p.couplingB = exp (-(1 + w)) := by
  have he := hw.1
  unfold IsLambertW NLEDBTZParams.lambertArg at he
  have hb : 0 < p.couplingB := lt_trans zero_lt_one h.2.2.1
  rw [exp_neg, exp_add]
  field_simp [exp_ne_zero] at he ⊢
  nlinarith

lemma stationary_log_arg (h : p.IsMultiHorizonSector q)
    (hw : IsLambertWNeg1 p.lambertArg w) :
    p.β * p.γ * p.statRadius q w / (√2 * q) = exp (-(1 + w)) := by
  have hq := charge_ne h
  have hg := p.hγ
  rw [← lambert_exp h hw]
  unfold NLEDBTZParams.statRadius NLEDBTZParams.couplingB
  field_simp
  ring

lemma stationary (h : p.IsMultiHorizonSector q) (hw : IsLambertWNeg1 p.lambertArg w) :
    p.temp q (p.statRadius q w) = 0 := by
  have hg := p.hγ
  have hl := p.hℓ
  unfold NLEDBTZParams.temp
  rw [stationary_log_arg h hw, log_exp]
  unfold NLEDBTZParams.statRadius
  field_simp [pi_ne_zero]
  ring

lemma curvature_min (h : p.IsMultiHorizonSector q) (hw : w < -1) :
    curvature p q (p.statRadius q w) = 2 * π / (p.κ * p.ℓ ^ 2) * (1 + w) / w := by
  have hk := p.hκ
  have hl := p.hℓ
  have hg := p.hγ
  have hq := charge_ne h
  have hw' : w ≠ 0 := by linarith
  unfold curvature chargeFactor NLEDBTZParams.statRadius
  field_simp
  ring

/-- Eq. (5.2). No charge dependence survives in the second derivative. -/
theorem radial_curvature_min (h : p.IsMultiHorizonSector q) (hw : w < -1) :
    let m₂ := deriv (deriv (p.massFn q)) (p.statRadius q w)
    m₂ = 2 * π / (p.κ * p.ℓ ^ 2) * (1 + w) / w ∧ 0 < m₂ := by
  dsimp only
  rw [second_eq h (radius_pos h hw), curvature_min h hw]
  have := p.hκ
  have := p.hℓ
  exact ⟨rfl, div_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (by positivity)
    (by linarith)) (by linarith)⟩

/-- The coefficient for a gap of order K times the nth power, Eq. (5.8). -/
def tempCoeffAT (p : NLEDBTZParams) (K wm1 : ℝ) :=
  (1 / (2 * π * p.ℓ)) * √(p.κ * K * (1 + wm1) / (π * wm1))

lemma radicand_pos (p : NLEDBTZParams) {K : ℝ} (hK : 0 < K) (hw : w < -1) :
    0 < p.κ * K * (1 + w) / (π * w) :=
  div_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (mul_pos p.hκ hK) (by linarith))
    (mul_neg_of_pos_of_neg pi_pos (by linarith))

lemma tempCoeffAT_pos (p : NLEDBTZParams) {K : ℝ} (hK : 0 < K) (hw : w < -1) :
    0 < tempCoeffAT p K w :=
  mul_pos (div_pos one_pos (mul_pos (by positivity) p.hℓ))
    (sqrt_pos.mpr (radicand_pos p hK hw))

theorem tempCoeffAT_sq (p : NLEDBTZParams) (hw : w < -1) :
    tempCoeffAT p 1 w ^ 2 = p.κ * (1 + w) / (4 * π ^ 3 * p.ℓ ^ 2 * w) := by
  have := p.hℓ
  have hw' : w ≠ 0 := by linarith
  unfold tempCoeffAT
  rw [mul_pow, div_pow, sq_sqrt (radicand_pos p one_pos hw).le, one_pow, mul_one]
  rw [div_mul_div_comm, one_mul]
  congr 1
  ring

theorem leading_coefficients (h : p.IsMultiHorizonSector q) (hw : w < -1) :
    let m₂ := deriv (deriv (p.massFn q)) (p.statRadius q w)
    √(2 / m₂) = p.ℓ * √(p.κ * w / (π * (1 + w))) ∧
    p.κ / (4 * π ^ 2) * √(2 * m₂) =
      1 / (2 * π * p.ℓ) * √(p.κ * (1 + w) / (π * w)) := by
  have hk := p.hκ
  have hl := p.hℓ
  have hw' : w ≠ 0 := by linarith
  have hw1 : 1 + w ≠ 0 := by linarith
  have hR := radial_curvature_min h hw
  dsimp only at hR ⊢
  constructor
  · have hu : 0 < p.κ * w / (π * (1 + w)) :=
      div_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hk (by linarith))
        (mul_neg_of_pos_of_neg pi_pos (by linarith))
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    rw [sq_sqrt (div_nonneg (by norm_num) hR.2.le), mul_pow, sq_sqrt hu.le, hR.1]
    field_simp [pi_ne_zero]
    ring
  · have hu := radicand_pos p one_pos hw
    rw [mul_one] at hu
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow, mul_pow, sq_sqrt (mul_nonneg (by norm_num) hR.2.le), sq_sqrt hu.le, hR.1]
    field_simp [pi_ne_zero]
    ring

/-! ### The outer branch and exact suppression -/

def gap (p : NLEDBTZParams) (q w x : ℝ) :=
  p.massFn q x - p.massFn q (p.statRadius q w)

lemma outer_curvature_pos (h : p.IsMultiHorizonSector q) (hw : w < -1)
    (hr : p.statRadius q w ≤ r) : 0 < curvature p q r := by
  have hm : StrictMonoOn (curvature p q) (Ioi 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioi _)
    · exact fun x hx => (curvature_deriv p q hx).continuousAt.continuousWithinAt
    rw [interior_Ioi]
    intro x hx
    rw [(curvature_deriv p q hx).deriv]
    exact third_pos h hx
  have ha := radius_pos h hw
  have hc := (radial_curvature_min h hw).2
  rw [second_eq h ha] at hc
  exact hc.trans_le (hm.monotoneOn ha (ha.trans_le hr) hr)

lemma outer_temp_pos (h : p.IsMultiHorizonSector q) (hw : IsLambertWNeg1 p.lambertArg w)
    (hw' : w < -1) (hr : p.statRadius q w < r) : 0 < p.temp q r := by
  have ha := radius_pos h hw'
  have hm : StrictMonoOn (p.temp q) (Ici (p.statRadius q w)) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _)
    · exact fun x hx => (temp_deriv h (ha.trans_le hx)).continuousAt.continuousWithinAt
    rw [interior_Ici]
    intro x hx
    rw [(temp_deriv h (ha.trans hx)).deriv]
    exact div_pos (outer_curvature_pos h hw' (le_of_lt hx)) (entropySlope_pos p)
  simpa only [stationary h hw] using hm left_mem_Ici (mem_Ici.mpr hr.le) hr

lemma outer_branch (h : p.IsMultiHorizonSector q) (hw : IsLambertWNeg1 p.lambertArg w)
    (hw' : w < -1) :
    Branch (p.statRadius q w) (gap p q w) (fun x => entropySlope p * p.temp q x)
      (curvature p q) (thirdRadial p q) where
  base := sub_self _
  critical := by rw [stationary h hw, mul_zero]
  dg _ hx := (mass_deriv h ((radius_pos h hw').trans_le hx)).sub_const _
  dp _ hx := slope_deriv h ((radius_pos h hw').trans_le hx)
  dh _ hx := curvature_deriv p q ((radius_pos h hw').trans_le hx)
  slope _ hx := mul_pos (entropySlope_pos p) (outer_temp_pos h hw hw' hx)
  third _ hx := third_pos h ((radius_pos h hw').trans hx)

lemma lower_strict (h : p.IsMultiHorizonSector q) (hw : IsLambertWNeg1 p.lambertArg w) :
    w < -1 := by
  refine hw.2.lt_of_ne ?_
  rintro rfl
  have he := hw.1
  unfold IsLambertW at he
  rw [exp_neg, neg_one_mul] at he
  exact (NLEDBTZParams.lambertArg_mem_Ioo h.2.2.1).1.ne he

theorem exact_NLED_inequality (h : p.IsMultiHorizonSector q)
    (hw : IsLambertWNeg1 p.lambertArg w) (hr : p.statRadius q w < r) :
    deriv (p.massFn q) r ^ 2 <
      2 * (p.massFn q r - p.massFn q (p.statRadius q w)) * deriv (deriv (p.massFn q)) r := by
  have hw' := lower_strict h hw
  have hr' := (radius_pos h hw').trans hr
  rw [(mass_deriv h hr').deriv, second_eq h hr']
  exact (outer_branch h hw hw').defect hr

theorem strictMonoOn_temp_div_sqrt_gap (h : p.IsMultiHorizonSector q)
    (hw : IsLambertWNeg1 p.lambertArg w) :
    StrictMonoOn (fun x => p.temp q x / √(gap p q w x)) (Ioi (p.statRadius q w)) := by
  intro x hx y hy hxy
  have hm := (outer_branch h hw (lower_strict h hw)).mono hx hy hxy
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ entropySlope p / 2 by
    have := entropySlope_pos p; positivity)
  convert hm using 1 <;> ring

/-- Eq. (5.17) in radius coordinates. The first law turns the entropy integral
into B times the radial displacement, including at the double horizon. -/
theorem emission_bound_radius (h : p.IsMultiHorizonSector q)
    (hw : IsLambertWNeg1 p.lambertArg w) {b : ℝ} (hb : p.statRadius q w ≤ b)
    (hbr : b < r) :
    let ω := p.massFn q r - p.massFn q b
    ω / p.temp q r * (2 / (1 + √(1 - ω / gap p q w r))) <
      -(p.entropy b - p.entropy r) := by
  have hh := (outer_branch h hw (lower_strict h hw)).emission hb hbr (entropySlope_pos p)
  dsimp only at hh ⊢
  rw [mul_div_cancel_left₀ _ (entropySlope_pos p).ne',
    show gap p q w r - gap p q w b = p.massFn q r - p.massFn q b by unfold gap; ring] at hh
  convert hh using 1
  unfold NLEDBTZParams.entropy entropySlope
  ring

/-- Existence of the final outer horizon for every energy through the full gap. -/
theorem emission_bound (h : p.IsMultiHorizonSector q)
    (hw : IsLambertWNeg1 p.lambertArg w) (hr : p.statRadius q w < r)
    {ω : ℝ} (hω : 0 < ω) (hmax : ω ≤ gap p q w r) :
    ∃ b ∈ Ico (p.statRadius q w) r, p.massFn q b = p.massFn q r - ω ∧
      ω / p.temp q r * (2 / (1 + √(1 - ω / gap p q w r))) <
        -(p.entropy b - p.entropy r) := by
  have ha := radius_pos h (lower_strict h hw)
  have hc : ContinuousOn (p.massFn q) (Icc (p.statRadius q w) r) :=
    fun _ hx => (mass_deriv h (ha.trans_le hx.1)).continuousAt.continuousWithinAt
  unfold gap at hmax
  obtain ⟨b, hb, he⟩ := intermediate_value_Icc hr.le hc
    (show p.massFn q r - ω ∈ Icc (p.massFn q (p.statRadius q w)) (p.massFn q r)
      from ⟨by linarith, by linarith⟩)
  have hbr := hb.2.lt_of_ne (by intro e; rw [e] at he; linarith)
  refine ⟨b, ⟨hb.1, hbr⟩, he, ?_⟩
  simpa only [he, sub_sub_cancel] using emission_bound_radius h hw hb.1 hbr

theorem full_gap_bound (h : p.IsMultiHorizonSector q)
    (hw : IsLambertWNeg1 p.lambertArg w) (hr : p.statRadius q w < r) :
    2 * gap p q w r / p.temp q r < -(p.entropy (p.statRadius q w) - p.entropy r) := by
  have hg := (outer_branch h hw (lower_strict h hw)).gap hr
  have hh := emission_bound_radius h hw (le_refl _) hr
  change gap p q w r / p.temp q r * (2 / (1 + √(1 - gap p q w r / gap p q w r))) < _ at hh
  rw [div_self hg.ne', sub_self, sqrt_zero, add_zero, div_one] at hh
  convert hh using 1
  ring

/-! ### Neutral evolution and the limiting exponent -/

/-- The strict tangent bound, including b = r_min. -/
theorem neutral_global_bound (h : p.IsMultiHorizonSector q)
    (hw : IsLambertWNeg1 p.lambertArg w) {b E : ℝ} (hb : p.statRadius q w ≤ b)
    (hbr : b < r) (hE : 0 < E) (hm : p.massFn q b = p.massFn q r - E) :
    p.entropy b - p.entropy r < -E / p.temp q r := by
  have hr := hb.trans_lt hbr
  have ht := outer_temp_pos h hw (lower_strict h hw) hr
  have hg := (outer_branch h hw (lower_strict h hw)).gap hr
  have hs : √(1 - E / gap p q w r) ≤ 1 := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨zero_le_one, by have := div_pos hE hg; linarith⟩
  have hf : 1 ≤ 2 / (1 + √(1 - E / gap p q w r)) :=
    (le_div_iff₀ (by positivity)).mpr (by linarith)
  have he := emission_bound_radius h hw hb hbr
  dsimp only at he
  rw [hm, sub_sub_cancel] at he
  rw [neg_div]
  linarith [mul_le_mul_of_nonneg_left hf (div_pos hE ht).le]

lemma inverse_radius_deriv {R : ℝ → ℝ} {E M : ℝ} (h : p.IsMultiHorizonSector q)
    (hr : 0 < R E) (ht : 0 < p.temp q (R E)) (hc : ContinuousAt R E)
    (hm : ∀ᶠ x in 𝓝 E, p.massFn q (R x) = M - x) :
    HasDerivAt R (-(entropySlope p * p.temp q (R E))⁻¹) E := by
  rw [← inv_neg]
  apply HasDerivAt.of_local_left_inverse hc ((mass_deriv h hr).const_sub M)
    (neg_ne_zero.mpr (mul_pos (entropySlope_pos p) ht).ne')
  filter_upwards [hm] with x hx
  rw [hx, sub_sub_cancel]

/-- Eq. (5.3). The branch need only be continuous locally and obey the mass
balance. Its differentiability follows by local inversion. -/
theorem neutral_concavity {R : ℝ → ℝ} {E M r₀ : ℝ} (h : p.IsMultiHorizonSector q)
    (hw : IsLambertWNeg1 p.lambertArg w) (hr : p.statRadius q w < R E)
    (hc : ∀ᶠ x in 𝓝 E, ContinuousAt R x)
    (hm : ∀ᶠ x in 𝓝 E, p.massFn q (R x) = M - x) :
    let T := fun x => p.temp q (R x)
    let S := fun x => p.entropy (R x) - p.entropy r₀
    deriv T E < 0 ∧ deriv (deriv S) E = 1 / T E ^ 2 * deriv T E ∧
      deriv (deriv S) E < 0 := by
  intro T S
  have hw' := lower_strict h hw
  have ha := radius_pos h hw'
  have hB := entropySlope_pos p
  have ht : 0 < T E := outer_temp_pos h hw hw' hr
  have hdR := inverse_radius_deriv h (ha.trans hr) ht hc.self_of_nhds hm
  have hdT : HasDerivAt T _ E := (temp_deriv h (ha.trans hr)).comp E hdR
  have hneg : deriv T E < 0 := by
    rw [hdT.deriv]
    exact mul_neg_of_pos_of_neg (div_pos (outer_curvature_pos h hw' hr.le) hB)
      (neg_lt_zero.mpr (inv_pos.mpr (mul_pos hB ht)))
  have hfirst : deriv S =ᶠ[𝓝 E] fun x => -(T x)⁻¹ := by
    filter_upwards [hc, hm.eventually_nhds, hc.self_of_nhds.eventually (lt_mem_nhds hr)]
      with x hcx hmx hx
    have htx := outer_temp_pos h hw hw' hx
    have hd := inverse_radius_deriv h (ha.trans hx) htx hcx hmx
    have ds : HasDerivAt S _ x := (hd.const_mul (entropySlope p)).sub_const (p.entropy r₀)
    rw [ds.deriv]
    unfold T
    field_simp
  have he : deriv (deriv S) E = 1 / T E ^ 2 * deriv T E := by
    rw [((hdT.inv ht.ne').neg.congr_of_eventuallyEq hfirst).deriv, hdT.deriv]
    ring
  exact ⟨hneg, he, he.symm ▸ mul_neg_of_pos_of_neg (by positivity) hneg⟩

theorem limiting_exponent (p : NLEDBTZParams) (Qf w r₀ : ℝ) :
    p.entropy (p.statRadius (Qf / (2 * π)) w) - p.entropy r₀ =
      4 * π ^ 2 / p.κ * (p.statRadius (Qf / (2 * π)) w - r₀) :=
  (mul_sub _ _ _).symm

theorem exponent_limit {R : ℝ → ℝ} {Ec Qf w r₀ : ℝ}
    (hR : Tendsto R (𝓝[<] Ec) (𝓝 (p.statRadius (Qf / (2 * π)) w))) :
    Tendsto (fun E => p.entropy (R E) - p.entropy r₀) (𝓝[<] Ec)
      (𝓝 (4 * π ^ 2 / p.κ * (p.statRadius (Qf / (2 * π)) w - r₀))) := by
  rw [← limiting_exponent]
  exact (hR.const_mul (4 * π ^ 2 / p.κ)).sub_const _

/-! ### Radiation balance and the exact leading ODE -/

/-- Eq. (5.6), from conservation of energy and charge and the first law. -/
theorem entropy_rate {M Q S : ℝ → ℝ} {L J T Φ t : ℝ}
    (hM : HasDerivAt M (-L) t) (hQ : HasDerivAt Q (-J) t)
    (hS : DifferentiableAt ℝ S t) (hT : 0 < T)
    (law : deriv M t = T * deriv S t + Φ * deriv Q t) :
    HasDerivAt S (-(L - Φ * J) / T) t := by
  rw [hM.deriv, hQ.deriv] at law
  convert hS.hasDerivAt using 1
  rw [div_eq_iff hT.ne']
  linarith

set_option maxHeartbeats 1200000 in
/-- The charged first law along a differentiable path of NLED horizons.
The factor 2π converts the charge parameter into physical charge. -/
theorem charged_first_law {R u : ℝ → ℝ} {t v j : ℝ}
    (h : p.IsMultiHorizonSector (u t)) (hr : 0 < R t)
    (hdR : HasDerivAt R v t) (hdu : HasDerivAt u j t) :
    HasDerivAt (fun s => p.massFn (u s) (R s))
      (p.temp (u t) (R t) * (entropySlope p * v) +
        p.potential (u t) (R t) * (2 * π * j)) t := by
  have hu := charge_ne h
  have hk := p.hκ
  have hl := p.hℓ
  have hb := p.hβ
  have hg := p.hγ
  have hdlog : HasDerivAt (fun s => log (p.β * p.γ * R s / (√2 * u s)))
      (v / R t - j / u t) t := by
    convert (((hdR.const_mul (p.β * p.γ)).div (hdu.const_mul (√2))
      (by positivity)).log (by dsimp; positivity)) using 1
    field_simp
    ring
  convert ((((hdR.pow 2).div_const (p.ℓ ^ 2)).sub
    ((((hdu.const_mul (2 * √2 * p.κ)).mul hdR).div_const p.γ).mul hdlog)).const_mul
      (π / p.κ)) using 1
  rw [p.potential_eq]
  unfold NLEDBTZParams.temp entropySlope
  field_simp [pi_ne_zero]
  ring

theorem nled_entropy_rate {R u : ℝ → ℝ} {t v j L J : ℝ}
    (h : p.IsMultiHorizonSector (u t)) (hr : 0 < R t)
    (hdR : HasDerivAt R v t) (hdu : HasDerivAt u j t)
    (hM : HasDerivAt (fun s => p.massFn (u s) (R s)) (-L) t)
    (hQ : HasDerivAt (fun s => NLEDBTZParams.physCharge (u s)) (-J) t)
    (ht : 0 < p.temp (u t) (R t)) :
    HasDerivAt (fun s => p.entropy (R s))
      (-(L - p.potential (u t) (R t) * J) / p.temp (u t) (R t)) t := by
  have hs : HasDerivAt (fun s => p.entropy (R s)) (entropySlope p * v) t :=
    hdR.const_mul (entropySlope p)
  apply entropy_rate hM hQ hs.differentiableAt ht
  rw [(charged_first_law h hr hdR hdu).deriv, hs.deriv]
  exact congrArg (fun z => p.temp (u t) (R t) * (entropySlope p * v) +
    p.potential (u t) (R t) * z) (hdu.const_mul (2 * π)).deriv.symm

theorem remaining_energy_rate {E : ℝ → ℝ} {L t : ℝ} (Ec : ℝ)
    (hE : HasDerivAt E L t) :
    HasDerivAt (fun x => Ec - E x) (-L) t := hE.const_sub Ec

def bracket (D L ν t₀ t : ℝ) := D ^ (1 - ν) - (1 - ν) * L * (t - t₀)

def powerGap (D L ν t₀ t : ℝ) := bracket D L ν t₀ t ^ (1 / (1 - ν))

def exponentialGap (D L t₀ t : ℝ) := D * exp (-L * (t - t₀))

def criticalTime (D L ν t₀ : ℝ) := t₀ + D ^ (1 - ν) / ((1 - ν) * L)

section Dynamics
variable {D L ν t₀ t A n ε : ℝ}

theorem power_initial (hD : 0 < D) (hn : ν ≠ 1) (L t₀ : ℝ) :
    powerGap D L ν t₀ t₀ = D := by
  simp only [powerGap, bracket, sub_self, mul_zero, sub_zero, one_div]
  exact Real.rpow_rpow_inv hD.le (sub_ne_zero.mpr hn.symm)

theorem power_ode (hn : ν ≠ 1) (hb : 0 < bracket D L ν t₀ t) :
    HasDerivAt (powerGap D L ν t₀) (-L * powerGap D L ν t₀ t ^ ν) t := by
  have hn' := sub_ne_zero.mpr hn.symm
  have hi : HasDerivAt (fun x : ℝ => x) 1 t := hasDerivAt_id t
  have hd : HasDerivAt (bracket D L ν t₀) (-((1 - ν) * L)) t := by
    simpa only [mul_one] using
      (((hi.sub_const t₀).const_mul ((1 - ν) * L)).const_sub (D ^ (1 - ν)))
  convert hd.rpow_const (p := 1 / (1 - ν)) (Or.inl hb.ne') using 1
  unfold powerGap
  rw [← Real.rpow_mul hb.le, show 1 / (1 - ν) * ν = 1 / (1 - ν) - 1 by field_simp]
  field_simp
  ring

theorem exponential_ode (D L t₀ t : ℝ) :
    HasDerivAt (exponentialGap D L t₀) (-L * exponentialGap D L t₀ t) t := by
  have hi : HasDerivAt (fun x : ℝ => x) 1 t := hasDerivAt_id t
  convert (((hi.sub_const t₀).const_mul (-L)).exp.const_mul D) using 1
  unfold exponentialGap
  ring

theorem exponential_initial (D L t₀ : ℝ) : exponentialGap D L t₀ t₀ = D := by
  simp [exponentialGap]

theorem exponential_pos (hD : 0 < D) (L t₀ t : ℝ) : 0 < exponentialGap D L t₀ t :=
  mul_pos hD (exp_pos _)

theorem superlinear_pos (hD : 0 < D) (hL : 0 < L) (hn : 1 < ν) (ht : t₀ ≤ t) :
    0 < bracket D L ν t₀ t ∧ 0 < powerGap D L ν t₀ t := by
  have hb : 0 < bracket D L ν t₀ t :=
    sub_pos.mpr (lt_of_le_of_lt
      (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr hn.le) hL.le) (sub_nonneg.mpr ht)) (Real.rpow_pos_of_pos hD _))
  exact ⟨hb, Real.rpow_pos_of_pos hb _⟩

theorem sublinear_hit (hD : 0 < D) (hL : 0 < L) (hn : ν < 1) (t₀ : ℝ) :
    let tc := criticalTime D L ν t₀
    t₀ < tc ∧ tc - t₀ = D ^ (1 - ν) / ((1 - ν) * L) ∧
      (∀ s < tc, 0 < bracket D L ν t₀ s ∧ 0 < powerGap D L ν t₀ s) ∧
      powerGap D L ν t₀ tc = 0 := by
  intro tc
  have hp := sub_pos.mpr hn
  have hC := mul_pos hp hL
  have he : tc - t₀ = D ^ (1 - ν) / ((1 - ν) * L) := by unfold tc criticalTime; ring
  have hz : bracket D L ν t₀ tc = 0 := by
    unfold bracket
    rw [he, mul_div_cancel₀ _ hC.ne', sub_self]
  refine ⟨sub_pos.mp (he.symm ▸ div_pos (Real.rpow_pos_of_pos hD _) hC), he, ?_, ?_⟩
  · intro s hs
    have hb : 0 < bracket D L ν t₀ s := by
      unfold bracket at hz ⊢
      linarith [mul_lt_mul_of_pos_left (sub_lt_sub_right hs t₀) hC]
    exact ⟨hb, Real.rpow_pos_of_pos hb _⟩
  · unfold powerGap
    rw [hz, Real.zero_rpow (by positivity)]

theorem sublinear_limit (hD : 0 < D) (hL : 0 < L) (hn : ν < 1) (t₀ : ℝ) :
    Tendsto (powerGap D L ν t₀) (𝓝[<] (criticalTime D L ν t₀)) (𝓝 0) := by
  have hc : Continuous (powerGap D L ν t₀) := by
    unfold powerGap bracket
    exact Continuous.rpow_const (by fun_prop) (fun _ => Or.inr
      (div_nonneg zero_le_one (sub_nonneg.mpr hn.le)))
  have hl := hc.tendsto (criticalTime D L ν t₀)
  rw [(sublinear_hit hD hL hn t₀).2.2.2] at hl
  exact tendsto_nhdsWithin_of_tendsto_nhds hl

/-- Physical evolution up to the first zero of the bracket, inclusive. -/
def solution (D L ν t₀ : ℝ) :=
  if ν = 1 then exponentialGap D L t₀ else powerGap D L ν t₀

theorem finite_time_iff (hD : 0 < D) (hL : 0 < L) (ν t₀ : ℝ) :
    (∃ t > t₀, solution D L ν t₀ t = 0) ↔ ν < 1 := by
  constructor
  · rintro ⟨s, hs, he⟩
    by_contra! hn
    unfold solution at he
    split at he
    · exact (exponential_pos hD _ _ _).ne' he
    · exact (superlinear_pos hD hL (lt_of_le_of_ne hn (Ne.symm ‹ν ≠ 1›)) hs.le).2.ne' he
  · intro hn
    have hh := sublinear_hit hD hL hn t₀
    exact ⟨_, hh.1, by rw [solution, if_neg hn.ne]; exact hh.2.2.2⟩

/-- Eqs. (5.11)–(5.12), for the leading power laws. -/
theorem adiabaticity_scaling {E : ℝ → ℝ} (hA : 0 < A) (hn : 0 < n) (hL : 0 < L)
    (hE : 0 < E t) (hd : HasDerivAt E (-L * E t ^ ν) t) :
    let T := fun s => A * E s ^ (n / 2)
    adiabaticityParam (T t) (deriv T t) =
      n * L / (4 * π * A) * E t ^ (ν - 1 - n / 2) := by
  intro T
  have hdT : HasDerivAt T _ t :=
    (hd.rpow_const (p := n / 2) (Or.inl hE.ne')).const_mul A
  unfold adiabaticityParam
  rw [hdT.deriv, abs_of_neg (by
    exact mul_neg_of_pos_of_neg hA (mul_neg_of_neg_of_pos
      (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hL)
        (Real.rpow_pos_of_pos hE _)) (by positivity)) (Real.rpow_pos_of_pos hE _)))]
  unfold T
  rw [Real.rpow_sub hE, Real.rpow_sub hE, Real.rpow_sub hE, Real.rpow_one]
  have := Real.rpow_pos_of_pos hE (n / 2)
  field_simp [pi_ne_zero]
  ring

/-- Eq. (5.13). The constant-adiabaticity case is excluded. -/
theorem breakdown_iff (hD : 0 < D) (hA : 0 < A) (hn : 0 < n) (hL : 0 < L)
    (he : 0 < ε) (hne : ν ≠ 1 + n / 2) :
    n * L / (4 * π * A) * D ^ (ν - 1 - n / 2) = ε ↔
      D = (n * L / (4 * π * A * ε)) ^ (1 / (1 + n / 2 - ν)) := by
  have hn' := sub_ne_zero.mpr hne.symm
  have hp := Real.rpow_pos_of_pos hD (1 + n / 2 - ν)
  have hb : 0 < n * L / (4 * π * A * ε) := by positivity
  rw [show ν - 1 - n / 2 = -(1 + n / 2 - ν) by ring, Real.rpow_neg hD.le,
    one_div, ← Real.rpow_left_inj hD.le (Real.rpow_nonneg hb.le _) hn',
    Real.rpow_inv_rpow hb.le hn']
  field_simp [pi_ne_zero]
  constructor <;> intro h <;> linarith

def marginalDenom (D L t₀ t : ℝ) := D ^ (-(1 / 2 : ℝ)) + L / 2 * (t - t₀)

def marginalGap (D L t₀ t : ℝ) := (marginalDenom D L t₀ t ^ 2)⁻¹

def marginalTemp (D L A t₀ t : ℝ) := A / marginalDenom D L t₀ t

lemma marginal_bracket (D L t₀ t : ℝ) :
    bracket D L (3 / 2) t₀ t = marginalDenom D L t₀ t := by
  unfold bracket marginalDenom
  rw [show (1 : ℝ) - 3 / 2 = -(1 / 2) by norm_num]
  ring

theorem marginal_solution (D L t₀ : ℝ) :
    powerGap D L (3 / 2) t₀ = marginalGap D L t₀ := by
  funext t
  unfold powerGap marginalGap
  rw [marginal_bracket, show (1 : ℝ) / (1 - 3 / 2) = ((-2 : ℤ) : ℝ) by norm_num,
    Real.rpow_intCast]
  norm_num
  rfl

theorem marginal_laws (hD : 0 < D) (hL : 0 < L) (hA : 0 < A) (ht : t₀ ≤ t) :
    let E := marginalGap D L t₀
    let T := marginalTemp D L A t₀
    HasDerivAt E (-L * E t ^ (3 / 2 : ℝ)) t ∧ T t = A * √(E t) ∧
    HasDerivAt T (-(A * (L / 2)) / marginalDenom D L t₀ t ^ 2) t ∧
    adiabaticityParam (T t) (deriv T t) = L / (4 * π * A) := by
  intro E T
  have hb := (superlinear_pos hD hL (by norm_num : (1 : ℝ) < 3 / 2) ht).1
  have hd := power_ode (by norm_num : (3 / 2 : ℝ) ≠ 1) hb
  rw [marginal_solution] at hd
  rw [marginal_bracket] at hb
  have hi : HasDerivAt (fun x : ℝ => x) 1 t := hasDerivAt_id t
  have hden : HasDerivAt (marginalDenom D L t₀) (L / 2) t := by
    simpa only [mul_one] using
      (((hi.sub_const t₀).const_mul (L / 2)).const_add (D ^ (-(1 / 2 : ℝ))))
  have hdT : HasDerivAt T (-(A * (L / 2)) / marginalDenom D L t₀ t ^ 2) t := by
    convert (hasDerivAt_const t A).div hden hb.ne' using 1
    ring
  refine ⟨hd, ?_, hdT, ?_⟩
  · unfold T E marginalTemp marginalGap
    rw [Real.sqrt_inv, Real.sqrt_sq hb.le, div_eq_mul_inv]
  · unfold adiabaticityParam
    rw [hdT.deriv, neg_div, abs_neg, abs_of_pos (by positivity)]
    unfold T marginalTemp
    field_simp [pi_ne_zero]
    ring
end Dynamics

/-! ### Uniform adiabatic cooling -/

/-- Eq. (5.14), allowing one-sided differentiability at the endpoints. -/
theorem uniform_cooling {T : ℝ → ℝ} {t₀ t ε : ℝ} (ht : t₀ ≤ t) (he : 0 ≤ ε)
    (hd : DifferentiableOn ℝ T (Icc t₀ t)) (hp : ∀ s ∈ Icc t₀ t, 0 < T s)
    (hs : ∀ s ∈ Ioo t₀ t, adiabaticityParam (T s) (deriv T s) ≤ ε) :
    T t₀ / (1 + 2 * π * ε * T t₀ * (t - t₀)) ≤ T t := by
  rcases ht.eq_or_lt with rfl | ht
  · simp
  apply cooling (v := deriv T) ht (by positivity) hp hd.continuousOn
  · intro x hx
    exact (hd.differentiableAt (Icc_mem_nhds hx.1 hx.2)).hasDerivAt
  intro x hx
  have hh := hs x hx
  have hx' := hp x (Ioo_subset_Icc_self hx)
  unfold adiabaticityParam at hh
  rw [div_le_iff₀ (by positivity)] at hh ⊢
  linarith

/-- No zero at any finite endpoint. Positivity and adiabaticity are required
only before the endpoint, and even a one-sided limiting value suffices. -/
theorem no_finite_zero {T : ℝ → ℝ} {t₀ tc ε c : ℝ} (ht : t₀ < tc) (he : 0 ≤ ε)
    (hd : DifferentiableOn ℝ T (Ico t₀ tc)) (hp : ∀ s ∈ Ico t₀ tc, 0 < T s)
    (hs : ∀ s ∈ Ioo t₀ tc, adiabaticityParam (T s) (deriv T s) ≤ ε)
    (hc : Tendsto T (𝓝[<] tc) (𝓝 c)) : 0 < c := by
  have h0 := hp t₀ ⟨le_rfl, ht⟩
  have hdt := sub_pos.mpr ht
  have hb : 0 < 1 + 2 * π * ε * T t₀ * (tc - t₀) := by positivity
  have hlim : Tendsto (fun s => T t₀ / (1 + 2 * π * ε * T t₀ * (s - t₀)))
      (𝓝[<] tc) (𝓝 (T t₀ / (1 + 2 * π * ε * T t₀ * (tc - t₀)))) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds
    exact tendsto_const_nhds.div (tendsto_const_nhds.add
      (tendsto_const_nhds.mul (tendsto_id.sub_const _))) hb.ne'
  apply (div_pos h0 hb).trans_le (le_of_tendsto_of_tendsto hlim hc ?_)
  filter_upwards [Ico_mem_nhdsLT ht] with s h
  have sub : Icc t₀ s ⊆ Ico t₀ tc := fun _ hx => ⟨hx.1, hx.2.trans_lt h.2⟩
  exact uniform_cooling h.1 he (hd.mono sub) (fun x hx => hp x (sub hx))
    (fun x hx => hs x ⟨hx.1, hx.2.trans h.2⟩)

/-! ### Leading entropy and heat capacity -/

theorem sqrt_emission_identity {D ω : ℝ} (hD : 0 < D) (hω : ω ≤ D) :
    2 * (√(D - ω) - √D) = -ω * 2 / (√D * (1 + √(1 - ω / D))) := by
  have hb := sub_nonneg.mpr hω
  have hs := sqrt_pos.mpr hD
  rw [show 1 - ω / D = (D - ω) / D by field_simp, sqrt_div hb,
    mul_add, mul_one, mul_div_cancel₀ _ hs.ne', eq_div_iff (by positivity)]
  nlinarith [sq_sqrt hb, sq_sqrt hD.le]

theorem quadratic_ratio {A D : ℝ} (ω : ℝ) (hA : 0 < A) (hD : 0 < D) :
    let T := A * √D
    let C := 2 * √D / A
    ω / (2 * C * T) = ω / (4 * D) := by
  dsimp only
  congr 1
  field_simp
  nlinarith [sq_sqrt hD.le]

/-! ### Thermal and geometric energy windows -/

lemma curvature_third_relation (h : p.IsMultiHorizonSector q) (hw : w < -1) :
    let a := p.statRadius q w
    thirdRadial p q a * a * |1 + w| = curvature p q a := by
  dsimp only
  rw [curvature_min h hw, abs_of_neg (by linarith : 1 + w < 0)]
  have hk := p.hκ
  have hl := p.hℓ
  have hg := p.hγ
  have hq := charge_ne h
  have hw' : w ≠ 0 := by linarith
  unfold thirdRadial chargeFactor NLEDBTZParams.statRadius
  field_simp
  ring

theorem cubic_quadratic_ratio (h : p.IsMultiHorizonSector q) (hw : w < -1)
    (hr : p.statRadius q w < r) :
    let a := p.statRadius q w
    let m := p.massFn q
    (deriv (deriv (deriv m)) a / 6 * (r - a) ^ 3) /
        (deriv (deriv m) a / 2 * (r - a) ^ 2) =
      (p.entropy r - p.entropy a) / (3 * p.entropy a * |1 + w|) := by
  intro a m
  have ha : 0 < a := radius_pos h hw
  have hd : 0 < r - a := sub_pos.mpr hr
  have hj := third_pos h ha
  have hb := entropySlope_pos p
  have hw' : 0 < |1 + w| := abs_pos.mpr (by linarith)
  unfold m
  rw [third_eq h ha, second_eq h ha, ← curvature_third_relation h hw]
  change (thirdRadial p q a / 6 * (r - a) ^ 3) /
      (thirdRadial p q a * a * |1 + w| / 2 * (r - a) ^ 2) =
    (entropySlope p * r - entropySlope p * a) / (3 * (entropySlope p * a) * |1 + w|)
  field_simp
  ring

def E_geom (p : NLEDBTZParams) (q w : ℝ) :=
  tempCoeffAT p 1 w ^ 2 / 4 * (p.entropy (p.statRadius q w) * |1 + w|) ^ 2

theorem geometric_energy (p : NLEDBTZParams) (q : ℝ) (hw : w < -1) :
    E_geom p q w =
      2 * π * p.κ * q ^ 2 * p.ℓ ^ 2 / p.γ ^ 2 * |w| * |1 + w| ^ 3 := by
  have hk := p.hκ
  have hl := p.hℓ
  have hg := p.hγ
  have hw' : w ≠ 0 := by linarith
  unfold E_geom NLEDBTZParams.entropy NLEDBTZParams.statRadius
  rw [tempCoeffAT_sq p hw, abs_of_neg (by linarith : w < 0),
    abs_of_neg (by linarith : 1 + w < 0)]
  field_simp [pi_ne_zero]
  ring_nf
  norm_num [Real.sq_sqrt]
  ring

def degeneracy (w : ℝ) := |1 + w|

theorem coupling_identity (h : p.IsMultiHorizonSector q)
    (hw : IsLambertWNeg1 p.lambertArg w) :
    p.couplingB = exp (degeneracy w) / (1 + degeneracy w) := by
  have hw' := lower_strict h hw
  have hp : 0 < 1 + degeneracy w := by unfold degeneracy; positivity
  rw [eq_div_iff hp.ne']
  unfold degeneracy
  rw [abs_of_neg (by linarith : 1 + w < 0), ← lambert_exp h hw]
  ring

theorem degeneracy_mem (h : p.IsMultiHorizonSector q)
    (hw : IsLambertWNeg1 p.lambertArg w) : degeneracy w ∈ Ioo 0 1 := by
  have hw' := lower_strict h hw
  have hl : -2 < w := by
    by_contra! hle
    have he := strictAntiOn_lambertAux_Iic.antitoneOn
      (mem_Iic.mpr hw.2) (mem_Iic.mpr (by norm_num : (-2 : ℝ) ≤ -1)) hle
    change -2 * exp (-2) ≤ w * exp w at he
    rw [show w * exp w = p.lambertArg from hw.1, show (-2 : ℝ) = -(1 + 1) by norm_num,
      exp_neg, exp_add] at he
    unfold NLEDBTZParams.lambertArg at he
    have hb : 0 < p.couplingB := zero_lt_one.trans h.2.2.1
    have he1 := exp_pos 1
    field_simp at he
    rw [div_le_div_iff₀ (by positivity) (by positivity)] at he
    nlinarith [mul_lt_mul_of_pos_left h.2.2.2 he1]
  unfold degeneracy
  rw [abs_of_neg (by linarith : 1 + w < 0)]
  exact ⟨by linarith, by linarith⟩

/-! ### Triple-degeneracy limits

The asymptotics use w = -(1+d) with κ, ℓ, γ and q fixed. The eliminated
coupling β varies according to the Lambert identity above. -/

theorem coupling_asymptotic :
    Tendsto (fun d : ℝ => (exp d / (1 + d) - 1) / (d ^ 2 / 2)) (𝓝[>] 0) (𝓝 1) := by
  have hp : ∀ᶠ d : ℝ in 𝓝[>] 0, 0 < d := self_mem_nhdsWithin
  apply HasDerivAt.lhopital_zero_nhds_right
    (f' := fun d => d * exp d / (1 + d) ^ 2) (g' := fun d => d)
  · filter_upwards [hp] with d hd
    have hi : HasDerivAt (fun x : ℝ => x) 1 d := hasDerivAt_id d
    convert (((Real.hasDerivAt_exp d).div (hi.const_add 1)
      (by dsimp; positivity)).sub_const 1) using 1
    ring
  · filter_upwards with d
    have hi : HasDerivAt (fun x : ℝ => x) 1 d := hasDerivAt_id d
    convert (hi.pow 2).div_const 2 using 1
    norm_num
  · exact hp.mono fun _ hd => hd.ne'
  · have hc : ContinuousAt (fun d : ℝ => exp d / (1 + d) - 1) 0 := by fun_prop (disch := norm_num)
    simpa using hc.continuousWithinAt (s := Ioi 0)
        |>.tendsto
  · have hc : ContinuousAt (fun d : ℝ => d ^ 2 / 2) 0 := by fun_prop
    simpa using hc.continuousWithinAt (s := Ioi 0) |>.tendsto
  · have hc : ContinuousAt (fun d : ℝ => exp d / (1 + d) ^ 2) 0 := by fun_prop (disch := norm_num)
    have hl : Tendsto (fun d : ℝ => exp d / (1 + d) ^ 2) (𝓝[>] 0) (𝓝 1) := by
      simpa using hc.continuousWithinAt (s := Ioi 0) |>.tendsto
    apply hl.congr'
    filter_upwards [hp] with d hd
    field_simp
    ring

def thermalScale (p : NLEDBTZParams) := p.κ / (4 * π ^ 3 * p.ℓ ^ 2)
def geometricScale (p : NLEDBTZParams) (q : ℝ) :=
  2 * π * p.κ * q ^ 2 * p.ℓ ^ 2 / p.γ ^ 2

lemma thermalScale_pos (p : NLEDBTZParams) : 0 < thermalScale p := by
  have := p.hℓ
  exact div_pos p.hκ (by positivity)

lemma thermal_d (p : NLEDBTZParams) {d : ℝ} (hd : 0 < d) :
    tempCoeffAT p 1 (-(1 + d)) ^ 2 = thermalScale p * d / (1 + d) := by
  rw [tempCoeffAT_sq p (by linarith)]
  unfold thermalScale
  have := p.hℓ
  have h : 0 < 1 + d := by positivity
  rw [show 1 + -(1 + d) = -d by ring, mul_neg, mul_neg, neg_div_neg_eq]
  rw [← div_div, div_mul_eq_mul_div]

lemma geometric_d (p : NLEDBTZParams) (q : ℝ) {d : ℝ} (hd : 0 < d) :
    E_geom p q (-(1 + d)) = geometricScale p q * (1 + d) * d ^ 3 := by
  rw [geometric_energy p q (by linarith), abs_neg, abs_of_pos (by positivity : 0 < 1 + d),
    show 1 + -(1 + d) = -d by ring, abs_neg, abs_of_pos hd]
  rfl

theorem thermal_asymptotic (p : NLEDBTZParams) :
    (fun d : ℝ => tempCoeffAT p 1 (-(1 + d)) ^ 2) ~[𝓝[>] 0]
      (fun d => thermalScale p * d) := by
  have ht := thermalScale_pos p
  have hp : ∀ᶠ d : ℝ in 𝓝[>] 0, 0 < d := self_mem_nhdsWithin
  apply (isEquivalent_iff_tendsto_one (hp.mono fun _ hd => (mul_pos ht hd).ne')).mpr
  have hc : ContinuousAt (fun d : ℝ => 1 / (1 + d)) 0 := by fun_prop (disch := norm_num)
  have hl : Tendsto (fun d : ℝ => 1 / (1 + d)) (𝓝[>] 0) (𝓝 1) := by
    simpa using hc.continuousWithinAt (s := Ioi 0) |>.tendsto
  apply hl.congr'
  filter_upwards [hp] with d hd
  rw [Pi.div_apply, thermal_d p hd]
  field_simp

theorem geometric_asymptotic (p : NLEDBTZParams) (hq : q ≠ 0) :
    (fun d : ℝ => E_geom p q (-(1 + d))) ~[𝓝[>] 0]
      (fun d => geometricScale p q * d ^ 3) := by
  have hg : 0 < geometricScale p q := by
    have := p.hκ
    have := p.hℓ
    have := p.hγ
    unfold geometricScale
    positivity
  have hp : ∀ᶠ d : ℝ in 𝓝[>] 0, 0 < d := self_mem_nhdsWithin
  apply (isEquivalent_iff_tendsto_one (hp.mono fun d hd => (mul_pos hg (pow_pos hd 3)).ne')).mpr
  have hl : Tendsto (fun d : ℝ => 1 + d) (𝓝[>] 0) (𝓝 1) := by
    simpa using (continuous_const.add continuous_id : Continuous (fun d : ℝ => 1 + d))
      |>.continuousWithinAt (x := 0) (s := Ioi 0) |>.tendsto
  apply hl.congr'
  filter_upwards [hp] with d hd
  rw [Pi.div_apply, geometric_d p q hd]
  field_simp
  ring

def windowRatio (p : NLEDBTZParams) (q d : ℝ) :=
  E_geom p q (-(1 + d)) / tempCoeffAT p 1 (-(1 + d)) ^ 2

theorem window_ratio_limits (p : NLEDBTZParams) (q : ℝ) :
    windowRatio p q =O[𝓝[>] 0] (fun d => d ^ 2) ∧
      Tendsto (windowRatio p q) (𝓝[>] 0) (𝓝 0) := by
  let F := fun d : ℝ => geometricScale p q / thermalScale p * (1 + d) ^ 2
  have hp : ∀ᶠ d : ℝ in 𝓝[>] 0, 0 < d := self_mem_nhdsWithin
  have he : ∀ᶠ d in 𝓝[>] 0, windowRatio p q d = F d * d ^ 2 := by
    filter_upwards [hp] with d hd
    unfold windowRatio F
    rw [geometric_d p q hd, thermal_d p hd]
    have := thermalScale_pos p
    field_simp
    ring
  have hc : Continuous F := by unfold F; fun_prop
  have hl : Tendsto F (𝓝[>] 0) (𝓝 (F 0)) := hc.continuousWithinAt
  constructor
  · apply isBigO_of_div_tendsto_nhds _ (F 0)
    · apply hl.congr'
      filter_upwards [hp, he] with d hd hed
      rw [Pi.div_apply, hed, mul_div_cancel_right₀ _ (by positivity : d ^ 2 ≠ 0)]
    · filter_upwards [hp] with d hd using fun hz => False.elim ((pow_pos hd 2).ne' hz)
  · have hz : Tendsto (fun d : ℝ => d ^ 2) (𝓝[>] 0) (𝓝 0) := by
      simpa using (continuous_id.pow 2 : Continuous (fun d : ℝ => d ^ 2))
        |>.continuousWithinAt (x := 0) (s := Ioi 0) |>.tendsto
    have hlim := hl.mul hz
    rw [mul_zero] at hlim
    exact hlim.congr' (he.mono fun _ h => h.symm)

/-! ### Explicit remainder estimates for (5.2), (5.15) and (5.16)

Applying the Cauchy mean value theorem twice gives a quadratic gap with
curvature evaluated at an intermediate radius. This yields error estimates
without differentiating a big-O term. -/

section Estimates

variable {a x y : ℝ} {g P H J : ℝ → ℝ}

lemma Branch.curvature_mono (b : Branch a g P H J) : StrictMonoOn H (Ici a) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici _)
  · exact fun z hz => (b.dh z hz).continuousAt.continuousWithinAt
  rw [interior_Ici]
  intro z hz
  rw [(b.dh z (le_of_lt hz)).deriv]
  exact b.third z hz

lemma Branch.linear_mvt (b : Branch a g P H J) (hx : a < x) :
    ∃ c ∈ Ioo a x, P x = H c * (x - a) := by
  obtain ⟨c, hc, he⟩ := exists_hasDerivAt_eq_slope P H hx
    (fun z hz => (b.dp z hz.1).continuousAt.continuousWithinAt) (fun z hz => b.dp z hz.1.le)
  rw [b.critical, sub_zero, eq_div_iff (sub_pos.mpr hx).ne'] at he
  exact ⟨c, hc, he.symm⟩

lemma Branch.quadratic_mvt (b : Branch a g P H J) (hx : a < x) :
    ∃ c ∈ Ioo a x, 2 * g x = H c * (x - a) ^ 2 := by
  obtain ⟨u, hu, he⟩ := exists_ratio_hasDerivAt_eq_ratio_slope g P hx
    (fun z hz => (b.dg z hz.1).continuousAt.continuousWithinAt)
    (fun z hz => b.dg z hz.1.le) (fun z => (z - a) ^ 2) (fun z => 2 * (z - a))
    (by fun_prop) (by
      intro z _
      have hi : HasDerivAt (fun t : ℝ => t) 1 z := hasDerivAt_id z
      simpa using (hi.sub_const a).pow 2)
  obtain ⟨c, hc, hp⟩ := b.linear_mvt hu.1
  rw [b.base, sub_zero, sub_self, zero_pow (by decide : 2 ≠ 0), sub_zero, hp] at he
  refine ⟨c, ⟨hc.1, hc.2.trans hu.2⟩, ?_⟩
  apply mul_right_cancel₀ (sub_pos.mpr hu.1).ne'
  linarith

def approxRadius (k D : ℝ) := √(2 * D / k)

/-- All slopes lie in the same interval, of width at most J(a) (x-a)². -/
lemma Branch.enclosure (b : Branch a g P H J) (hk : 0 < H a) (hx : a < x)
    (hj : ∀ z > a, J z ≤ J a) :
    let u := approxRadius (H a) (g x)
    H a * (x - a) ≤ P x ∧ P x ≤ H x * (x - a) ∧
    x - a ≤ u ∧ H a * u ≤ H x * (x - a) ∧
    H x * (x - a) - H a * (x - a) ≤ J a * (x - a) ^ 2 := by
  intro u
  have ht := sub_pos.mpr hx
  have hm := b.curvature_mono
  have hh := hm left_mem_Ici (mem_Ici.mpr hx.le) hx
  have hh' := hk.trans hh
  obtain ⟨c, hc, he⟩ := b.linear_mvt hx
  obtain ⟨d, hd, hg⟩ := b.quadratic_mvt hx
  have hlo := hm left_mem_Ici (mem_Ici.mpr hd.1.le) hd.1
  have hhi := hm (mem_Ici.mpr hd.1.le) (mem_Ici.mpr hx.le) hd.2
  have hu : 0 ≤ u := sqrt_nonneg _
  have hu2 : H a * u ^ 2 = H d * (x - a) ^ 2 := by
    unfold u approxRadius
    rw [sq_sqrt (div_nonneg (mul_nonneg (by norm_num) (b.gap hx).le) hk.le),
      mul_div_cancel₀ _ hk.ne', hg]
  have hu1 : x - a ≤ u := by
    have hsq : (x - a) ^ 2 ≤ u ^ 2 := by
      apply le_of_mul_le_mul_left _ hk
      rw [hu2]
      exact mul_le_mul_of_nonneg_right hlo.le (sq_nonneg _)
    nlinarith
  refine ⟨?_, ?_, hu1, ?_, ?_⟩
  · rw [he]
    exact mul_le_mul_of_nonneg_right
      (hm left_mem_Ici (mem_Ici.mpr hc.1.le) hc.1).le ht.le
  · rw [he]
    exact mul_le_mul_of_nonneg_right
      (hm (mem_Ici.mpr hc.1.le) (mem_Ici.mpr hx.le) hc.2).le ht.le
  · apply le_of_mul_le_mul_right _ ht
    calc
      _ ≤ H a * u * u := mul_le_mul_of_nonneg_left hu1 (by positivity)
      _ = H d * (x - a) ^ 2 := by linarith
      _ ≤ H x * (x - a) * (x - a) := by
        rw [mul_assoc, ← sq]
        exact mul_le_mul_of_nonneg_right hhi.le (sq_nonneg _)
  · obtain ⟨z, hz, hz'⟩ := exists_hasDerivAt_eq_slope H J hx
      (fun v hv => (b.dh v hv.1).continuousAt.continuousWithinAt)
      (fun v hv => b.dh v hv.1.le)
    have ht' := hj z hz.1
    rw [hz', div_le_iff₀ ht] at ht'
    linarith [mul_le_mul_of_nonneg_right ht' ht.le]

lemma third_le_min (h : p.IsMultiHorizonSector q) (hw : w < -1)
    (hx : p.statRadius q w < x) : thirdRadial p q x ≤ thirdRadial p q (p.statRadius q w) := by
  have ha := radius_pos h hw
  unfold thirdRadial
  exact div_le_div_of_nonneg_left
    (mul_pos (div_pos (by positivity) p.hκ) (chargeFactor_pos h)).le
    (by positivity) (by nlinarith)

lemma Branch.radius_error (b : Branch a g P H J) (hk : 0 < H a)
    (hj : ∀ z > a, J z ≤ J a) (hy : a ≤ y) (hx : y < x) :
    |(approxRadius (H a) (g x) - approxRadius (H a) (g y)) - (x - y)| ≤
      J a / H a ^ 2 * (g x - g y) := by
  let u := fun z => approxRadius (H a) (g z)
  let F := fun z => u z - z
  let v := fun z => P z / (H a * u z) - 1
  have dc : ContinuousOn g (Icc y x) :=
    fun z hz => (b.dg z (hy.trans hz.1)).continuousAt.continuousWithinAt
  have dF : ∀ z ∈ Ioo y x, HasDerivAt F (v z) z := by
    intro z hz
    have ha := hy.trans_lt hz.1
    have hg := b.gap ha
    have hi : HasDerivAt (fun t : ℝ => t) 1 z := hasDerivAt_id z
    convert ((((b.dg z ha.le).const_mul 2).div_const (H a)).sqrt
      (by dsimp; positivity)).sub hi using 1
    unfold v u approxRadius
    field_simp
    ring
  obtain ⟨z, hz, he⟩ := exists_ratio_hasDerivAt_eq_ratio_slope F v hx
    ((((continuousOn_const.mul dc).div_const (H a)).sqrt).sub continuousOn_id) dF
    g P dc (fun z hz => b.dg z (hy.trans hz.1.le))
  have ha := hy.trans_lt hz.1
  have hp := b.slope z ha
  have hu : 0 < u z := sqrt_pos.mpr (div_pos (mul_pos (by norm_num) (b.gap ha)) hk)
  have hJ := (b.third z ha).trans_le (hj z ha)
  obtain ⟨h1,h2,h3,h4,h5⟩ := b.enclosure hk ha hj
  have h6 := mul_le_mul_of_nonneg_left h3 hk.le
  have hv : |v z| ≤ J a / H a ^ 2 * P z := by
    unfold v
    rw [div_sub_one (by positivity), abs_div, abs_of_pos (by positivity : 0 < H a * u z),
      div_le_iff₀ (by positivity)]
    calc
      _ ≤ J a * (z - a) ^ 2 := abs_le.mpr ⟨by unfold u; linarith, by unfold u; linarith⟩
      _ ≤ _ := by
        have hmul := mul_le_mul h1 h6 (mul_nonneg hk.le (sub_nonneg.mpr ha.le)) hp.le
        have hn := mul_le_mul_of_nonneg_left hmul (div_nonneg hJ.le (sq_nonneg (H a)))
        convert hn using 1
        · field_simp
          ring
        · ring
  have hdiff : 0 ≤ g x - g y := by
    obtain ⟨c, hc, hce⟩ := exists_hasDerivAt_eq_slope g P hx dc
      (fun _ h => b.dg _ (hy.trans h.1.le))
    rw [eq_div_iff (sub_pos.mpr hx).ne'] at hce
    rw [← hce]
    exact (mul_pos (b.slope c (hy.trans_lt hc.1)) (sub_pos.mpr hx)).le
  rw [show approxRadius (H a) (g x) - approxRadius (H a) (g y) - (x - y) =
    F x - F y by unfold F u; ring]
  apply le_of_mul_le_mul_right _ hp
  rw [← abs_of_pos hp, ← abs_mul, abs_of_pos hp, ← he, abs_mul, abs_of_nonneg hdiff]
  linarith [mul_le_mul_of_nonneg_left hv hdiff]

lemma Branch.point_errors (b : Branch a g P H J) (hk : 0 < H a)
    (hj : ∀ z > a, J z ≤ J a) (hx : a < x) :
    let u := approxRadius (H a) (g x)
    let err := J a / H a ^ 2 * g x
    |u - (x - a)| ≤ err ∧ |P x - H a * u| ≤ 2 * H a * err ∧
      |P x / H x - u| ≤ 3 * err := by
  intro u err
  have he : |u - (x - a)| ≤ err := by
    simpa [u, err, approxRadius, b.base] using b.radius_error hk hj (le_refl a) hx
  have hJ := (b.third x hx).trans_le (hj x hx)
  obtain ⟨h1,h2,h3,h4,h5⟩ := b.enclosure hk hx hj
  have hh := b.curvature_mono left_mem_Ici (mem_Ici.mpr hx.le) hx
  have hh' := hk.trans hh
  have ht := sub_pos.mpr hx
  have hg := b.gap hx
  have he0 : 0 ≤ err := (abs_nonneg _).trans he
  have hu : u ^ 2 = 2 * g x / H a := sq_sqrt (by positivity)
  have h6 : H a * (x - a) ≤ H a * u := mul_le_mul_of_nonneg_left h3 hk.le
  have h7 : J a * (x - a) ^ 2 ≤ 2 * H a * err := by
    calc
      _ ≤ J a * u ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.le h3 2) hJ.le
      _ = _ := by rw [hu]; unfold err; field_simp; ring
  refine ⟨he, abs_le.mpr ⟨by unfold u at *; linarith, by unfold u at *; linarith⟩, ?_⟩
  have h8 : |P x / H x - (x - a)| ≤ 2 * err := by
    rw [div_sub' _ _ _ hh'.ne', abs_div, abs_of_pos hh', div_le_iff₀ hh']
    have h9 := mul_le_mul_of_nonneg_left hh.le he0
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  linarith [abs_sub_le (P x / H x) (x - a) u, abs_sub_comm (x - a) u]

end Estimates

lemma leading_terms (h : p.IsMultiHorizonSector q) (hw : w < -1)
    {D : ℝ} (hD : 0 ≤ D) :
    let k := curvature p q (p.statRadius q w)
    let u := approxRadius k D
    let A := tempCoeffAT p 1 w
    u = p.ℓ * √(p.κ * w / (π * (1 + w))) * √D ∧
      k * u = entropySlope p * (A * √D) ∧ entropySlope p * u = 2 * √D / A := by
  intro k u A
  have hk : 0 < k := outer_curvature_pos h hw le_rfl
  have hB := entropySlope_pos p
  have ht : 0 < A := tempCoeffAT_pos p one_pos hw
  have hc := leading_coefficients h hw
  dsimp only at hc
  rw [second_eq h (radius_pos h hw)] at hc
  have hba : entropySlope p * A = √(2 * k) := by
    unfold A tempCoeffAT
    rw [mul_one, ← hc.2]
    unfold entropySlope k
    have := p.hκ
    field_simp [pi_ne_zero]
    ring
  have hu : u ^ 2 = 2 * D / k := sq_sqrt (by positivity)
  have hu' : 0 ≤ u := sqrt_nonneg _
  refine ⟨?_, ?_, ?_⟩
  · rw [← hc.1, ← sqrt_mul (by positivity)]
    unfold u approxRadius k
    rw [div_mul_eq_mul_div]
  · rw [← mul_assoc, hba]
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow, hu, mul_pow, sq_sqrt (by positivity), sq_sqrt hD]
    field_simp
    ring
  · rw [eq_div_iff ht.ne', mul_right_comm, hba]
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow, hu, sq_sqrt (by positivity), mul_pow, sq_sqrt hD]
    field_simp
    ring

/-- Fixed-charge heat capacity T (dS/dr)/(dT/dr). -/
def heatCapacity (p : NLEDBTZParams) (q r : ℝ) :=
  p.temp q r * entropySlope p / deriv (p.temp q) r

/-- Explicit linear-in-gap errors for radius, temperature, entropy and heat capacity.
The constants depend on the stationary radius, never on the final radius. -/
theorem outer_expansions (h : p.IsMultiHorizonSector q)
    (hw : IsLambertWNeg1 p.lambertArg w) (hr : p.statRadius q w < r) :
    let a := p.statRadius q w
    let k := curvature p q a
    let D := gap p q w r
    let A := tempCoeffAT p 1 w
    let err := thirdRadial p q a / k ^ 2 * D
    |r - a - p.ℓ * √(p.κ * w / (π * (1 + w))) * √D| ≤ err ∧
    |p.temp q r - A * √D| ≤ 2 * k * err / entropySlope p ∧
    |p.entropy r - p.entropy a - 2 * √D / A| ≤ entropySlope p * err ∧
    |heatCapacity p q r - 2 * √D / A| ≤ entropySlope p * (3 * err) := by
  intro a k D A err
  have hw' := lower_strict h hw
  have b := outer_branch h hw hw'
  have hk : 0 < k := outer_curvature_pos h hw' le_rfl
  have hb := entropySlope_pos p
  have hd : 0 < D := b.gap hr
  obtain ⟨hu, ht, hs⟩ := leading_terms h hw' hd.le
  obtain ⟨h1, h2, h3⟩ := b.point_errors hk (fun _ hz => third_le_min h hw' hz) hr
  have h1' := h1
  rw [abs_sub_comm] at h1'
  refine ⟨by rw [← hu]; exact h1', ?_, ?_, ?_⟩
  · rw [le_div_iff₀ hb, mul_comm, ← abs_of_pos hb, ← abs_mul,
      mul_sub, ← ht]
    exact h2
  · change |entropySlope p * r - entropySlope p * a - 2 * √D / A| ≤ _
    rw [← hs, ← mul_sub, ← mul_sub, abs_mul, abs_of_pos hb]
    exact mul_le_mul_of_nonneg_left h1' hb.le
  · have hC : heatCapacity p q r =
        entropySlope p * (entropySlope p * p.temp q r / curvature p q r) := by
      unfold heatCapacity
      rw [(temp_deriv h ((radius_pos h hw').trans hr)).deriv, div_div_eq_mul_div]
      ring
    rw [hC, ← hs, ← mul_sub, abs_mul, abs_of_pos hb]
    exact mul_le_mul_of_nonneg_left h3 hb.le

/-- Eq. (5.16) with an explicit O(ω) remainder, uniform up to full-gap emission. -/
theorem emission_expansion (h : p.IsMultiHorizonSector q)
    (hw : IsLambertWNeg1 p.lambertArg w) {b : ℝ} (hb : p.statRadius q w ≤ b) (hr : b < r) :
    let a := p.statRadius q w
    let D := gap p q w r
    let ω := p.massFn q r - p.massFn q b
    |p.entropy b - p.entropy r - 2 / tempCoeffAT p 1 w * (√(D - ω) - √D)| ≤
      entropySlope p * (thirdRadial p q a / curvature p q a ^ 2 * ω) := by
  intro a D ω
  have hw' := lower_strict h hw
  have H := outer_branch h hw hw'
  have hB := entropySlope_pos p
  have he := H.radius_error (outer_curvature_pos h hw' le_rfl)
    (fun _ hz => third_le_min h hw' hz) hb hr
  have hg : 0 ≤ gap p q w b := by
    rcases hb.eq_or_lt with h' | h'
    · rw [← h', H.base]
    exact (H.gap h').le
  have hD : 0 < D := H.gap (hb.trans_lt hr)
  have hω : D - ω = gap p q w b := by unfold D ω gap; ring
  rw [show gap p q w r - gap p q w b = ω by unfold ω gap; ring] at he
  have hu := mul_le_mul_of_nonneg_left he hB.le
  rw [← abs_of_pos hB, ← abs_mul, abs_of_pos hB, mul_sub, mul_sub,
    (leading_terms h hw' hD.le).2.2, (leading_terms h hw' hg).2.2] at hu
  rw [hω]
  convert hu using 2
  unfold NLEDBTZParams.entropy entropySlope
  ring

/-- The mass gap used above is exactly minus the critical mass difference. -/
theorem mass_min (h : p.IsMultiHorizonSector q) (hw : IsLambertWNeg1 p.lambertArg w) :
    p.massFn q (p.statRadius q w) = p.critMass q w := by
  have hg := p.hγ
  have hl := p.hℓ
  have hk := p.hκ
  unfold NLEDBTZParams.massFn
  rw [stationary_log_arg h hw, log_exp]
  unfold NLEDBTZParams.statRadius NLEDBTZParams.critMass
  field_simp
  ring_nf
  norm_num [Real.sq_sqrt]
  ring

theorem gap_eq_neg_critical (h : p.IsMultiHorizonSector q)
    (hw : IsLambertWNeg1 p.lambertArg w) {M E Q Qem : ℝ}
    (hQ : Q - Qem = NLEDBTZParams.physCharge q) (hm : p.massFn q r = M - E) :
    gap p q w r = -criticalMassDiff (fun x => p.critMassQ x w) M Q Qem E := by
  unfold gap criticalMassDiff
  rw [hm, mass_min h hw, hQ, p.critMass_eq_critMassQ]
  ring

/-- Eq. (5.4) for every positive emitted energy up to and including Ec.
The surviving outer radius is unique. -/
theorem neutral_energy_bound (h : p.IsMultiHorizonSector q)
    (hw : IsLambertWNeg1 p.lambertArg w) (hr : p.statRadius q w < r)
    {E : ℝ} (hE : 0 < E) (hmax : E ≤ gap p q w r) :
    ∃! b, p.statRadius q w ≤ b ∧ p.massFn q b = p.massFn q r - E ∧
      p.entropy b - p.entropy r < -E / p.temp q r := by
  obtain ⟨b, hb, hm, _⟩ := emission_bound h hw hr hE hmax
  refine ⟨b, ⟨hb.1, hm, neutral_global_bound h hw hb.1 hb.2 hE hm⟩, ?_⟩
  rintro x ⟨hx, hx', _⟩
  have H := outer_branch h hw (lower_strict h hw)
  have mono : StrictMonoOn (gap p q w) (Ici (p.statRadius q w)) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _)
    · exact fun z hz => (H.dg z hz).continuousAt.continuousWithinAt
    rw [interior_Ici]
    intro z hz
    rw [(H.dg z (le_of_lt hz)).deriv]
    exact H.slope z hz
  apply mono.injOn hx hb.1
  unfold gap
  rw [hm, hx']

/-- Eq. (5.8), inserting the leading mass difference into the square-root law. -/
theorem leading_gap_power (p : NLEDBTZParams) {K D : ℝ} (hK : 0 < K)
    (hD : 0 < D) (w n : ℝ) :
    tempCoeffAT p 1 w * √(K * D ^ n) = tempCoeffAT p K w * D ^ (n / 2) := by
  unfold tempCoeffAT
  rw [mul_one, show p.κ * K * (1 + w) / (π * w) =
    K * (p.κ * (1 + w) / (π * w)) by ring, sqrt_mul hK.le, sqrt_mul hK.le,
    sqrt_eq_rpow (D ^ n), ← Real.rpow_mul hD.le, show n * (1 / 2) = n / 2 by ring]
  ring


/-- Eq. (5.5) for a varying charge. Vanishing gap forces convergence of the
outer radius, since the positive lower curvature is independent of charge. -/
theorem exponent_limit_of_gap {R q' : ℝ → ℝ} {Ec Qf r₀ : ℝ}
    (hw : IsLambertWNeg1 p.lambertArg w)
    (hs : ∀ᶠ x in 𝓝[<] Ec, p.IsMultiHorizonSector (q' x) ∧ p.statRadius (q' x) w < R x)
    (hq : Tendsto q' (𝓝[<] Ec) (𝓝 (Qf / (2 * π))))
    (hg : Tendsto (fun x => gap p (q' x) w (R x)) (𝓝[<] Ec) (𝓝 0)) :
    Tendsto (fun E => p.entropy (R E) - p.entropy r₀) (𝓝[<] Ec)
      (𝓝 (4 * π ^ 2 / p.κ * (p.statRadius (Qf / (2 * π)) w - r₀))) := by
  apply exponent_limit
  let k := 2 * π / (p.κ * p.ℓ ^ 2) * (1 + w) / w
  have hc : Continuous (fun z => p.statRadius z w) := by
    unfold NLEDBTZParams.statRadius
    fun_prop
  have ha := (hc.tendsto (Qf / (2 * π))).comp hq
  have hu : Tendsto (fun x => approxRadius k (gap p (q' x) w (R x))) (𝓝[<] Ec) (𝓝 0) := by
    simpa [approxRadius] using ((hg.const_mul 2).div_const k).sqrt
  have hlim := ha.add hu
  rw [add_zero] at hlim
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' ha hlim
  · exact hs.mono fun _ h => h.2.le
  filter_upwards [hs] with x hx
  have hw' := lower_strict hx.1 hw
  have hh := ((outer_branch hx.1 hw hw').enclosure (outer_curvature_pos hx.1 hw' le_rfl)
    hx.2 (fun _ hz => third_le_min hx.1 hw' hz)).2.2.1
  rw [curvature_min hx.1 hw'] at hh
  exact sub_le_iff_le_add'.mp hh

/-- Equivalent inverse form of the square-root approach to B = 1. -/
theorem inverse_coupling_asymptotic :
    Tendsto (fun d : ℝ => √(2 * (exp d / (1 + d) - 1)) / d) (𝓝[>] 0) (𝓝 1) := by
  have ht := coupling_asymptotic.sqrt
  rw [sqrt_one] at ht
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with d hd
  have hp : 0 < d := hd
  rw [show (exp d / (1 + d) - 1) / (d ^ 2 / 2) =
      2 * (exp d / (1 + d) - 1) / d ^ 2 by field_simp; ring,
    sqrt_div' _ (sq_nonneg d), sqrt_sq hp.le]

end HorizonKinematics.OuterCoalescence

