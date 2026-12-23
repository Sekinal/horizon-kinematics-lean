import HorizonKinematics.Basic

/-!
# Degenerate horizons (Section 3 and Appendix C)

The local analytic inversion theorem gives the full Lagrange–Bürmann series.
The finite double and triple substitutions have explicit polynomial residuals
independent of the convergence radius. Physical endpoint estimates use
right-hand limits in the positive energy or remaining energy.
-/

namespace HorizonKinematics.DegenerateHorizons

noncomputable section

open Real Filter Topology Asymptotics Set MeasureTheory

/-! ## Real folds (3.1–3.4, 3.10–3.11) -/

def discriminant (δ A : ℝ) := -2 * A * δ

theorem fold_pair {δ A : ℝ} (h : 0 < discriminant δ A) :
    0 < √(-2 * δ / A) ∧
    ∀ y : ℝ, δ + A / 2 * y ^ 2 = 0 ↔ y = √(-2 * δ / A) ∨ y = -√(-2 * δ / A) := by
  unfold discriminant at h
  have hA : A ≠ 0 := by rintro rfl; simp at h
  have hp : 0 < -2 * δ / A := by
    rw [show -2 * δ / A = -2 * A * δ / A ^ 2 by field_simp; ring]
    exact div_pos h (sq_pos_of_ne_zero hA)
  refine ⟨sqrt_pos.mpr hp, fun y => ?_⟩
  rw [← sq_eq_sq_iff_eq_or_eq_neg, sq_sqrt hp.le, eq_div_iff hA]
  constructor <;> intro hy <;> linarith

theorem fold_absent {δ A : ℝ} (h : discriminant δ A < 0) :
    ∀ y : ℝ, δ + A / 2 * y ^ 2 ≠ 0 := by
  intro y hy
  have he : discriminant δ A = (A * y) ^ 2 := by
    unfold discriminant
    linear_combination -2 * A * hy
  rw [he] at h
  exact not_lt_of_ge (sq_nonneg _) h

theorem neutral_split {c E f₂ : ℝ} (hc : 0 < c) (hE : 0 < E) (hf : f₂ < 0) :
    0 < -2 * c * E * f₂ ∧
    ∃ u v : ℝ, u < v ∧ ∀ y : ℝ, c * E + f₂ / 2 * y ^ 2 = 0 ↔ y = u ∨ y = v := by
  have hd : 0 < discriminant (c * E) f₂ :=
    mul_pos (mul_pos_of_neg_of_neg (by norm_num) hf) (mul_pos hc hE)
  obtain ⟨hp, he⟩ := fold_pair hd
  exact ⟨by unfold discriminant at hd; linarith,
    _, _, neg_lt_self hp, fun y => (he y).trans or_comm⟩

theorem neutral_absent {c E f₂ : ℝ} (hc : 0 < c) (hE : 0 < E) (hf : 0 < f₂) :
    -2 * c * E * f₂ < 0 ∧ ∀ y : ℝ, c * E + f₂ / 2 * y ^ 2 ≠ 0 := by
  have hd : discriminant (c * E) f₂ < 0 :=
    mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) hf) (mul_pos hc hE)
  exact ⟨by unfold discriminant at hd; linarith, fold_absent hd⟩

/-! ## Double zero (3.5–3.7, C.8) -/

def puiseux {K : Type*} [CommRing K] (a b d s : K) := a * s + b * s ^ 2 + d * s ^ 3

def a1_double (c A ε : ℝ) := ε * √(-2 * c / A)
def a2_double (c A B _ε : ℝ) := c * B / (3 * A ^ 2)
def a3_double (c A B D ε : ℝ) :=
  c * a1_double c A ε * (3 * A * D - 5 * B ^ 2) / (36 * A ^ 3)

theorem double_parity (c A B D ε : ℝ) :
    a1_double c A (-ε) = (-1) ^ 1 * a1_double c A ε ∧
    a2_double c A B (-ε) = (-1) ^ 2 * a2_double c A B ε ∧
    a3_double c A B D (-ε) = (-1) ^ 3 * a3_double c A B D ε := by
  unfold a3_double a2_double a1_double
  constructor
  · ring
  constructor <;> ring

/-- Signed c also covers the outer minimum and both charged sectors. -/
theorem double_coefficients {c A ε : ℝ} (B D : ℝ) (hA : A ≠ 0)
    (hs : 0 ≤ -2 * c / A) (hε : ε ^ 2 = 1) :
    let a := a1_double c A ε
    let b := a2_double c A B ε
    let d := a3_double c A B D ε
    c + A * a ^ 2 / 2 = 0 ∧
    A * a * b + B * a ^ 3 / 6 = 0 ∧
    A * (b ^ 2 + 2 * a * d) / 2 + B * a ^ 2 * b / 2 + D * a ^ 4 / 24 = 0 := by
  have ha : c + A * a1_double c A ε ^ 2 / 2 = 0 := by
    rw [a1_double, mul_pow, hε, sq_sqrt hs]
    field_simp
    ring
  refine ⟨ha, ?_⟩
  unfold a3_double a2_double
  generalize a1_double c A ε = a at *
  have hc : c = -(A * a ^ 2 / 2) := eq_neg_of_add_eq_zero_left ha
  rw [hc]
  constructor <;> field_simp <;> ring_nf

/-- The explicit polynomial multiplying s⁵ in the quartic residual. -/
def doubleTail (A B D a b d s : ℝ) :=
  let u := b + d * s
  let x := a + s * u
  A / 2 * d * (u + b) + B / 6 * (3 * a ^ 2 * d + 3 * a * u ^ 2 + s * u ^ 3) +
    D / 24 * u * (x + a) * (x ^ 2 + a ^ 2)

set_option maxHeartbeats 800000 in
theorem double_inversion {c A ε : ℝ} (B D s : ℝ) (hA : A ≠ 0)
    (hs : 0 ≤ -2 * c / A) (hε : ε ^ 2 = 1) :
    let a := a1_double c A ε
    let b := a2_double c A B ε
    let d := a3_double c A B D ε
    let y := puiseux a b d s
    c * s ^ 2 + A / 2 * y ^ 2 + B / 6 * y ^ 3 + D / 24 * y ^ 4 =
      s ^ 5 * doubleTail A B D a b d s := by
  obtain ⟨h₂, h₃, h₄⟩ := double_coefficients B D hA hs hε
  dsimp only [puiseux, doubleTail]
  linear_combination s ^ 2 * h₂ + s ^ 3 * h₃ + s ^ 4 * h₄

def doubleShift (c A B D ε E : ℝ) :=
  puiseux (a1_double c A ε) (a2_double c A B ε) (a3_double c A B D ε) (√E)

lemma sqrt_cube {E : ℝ} (h : 0 ≤ E) : (√E) ^ 3 = E ^ (3 / 2 : ℝ) := by
  rw [sqrt_eq_rpow, ← rpow_mul_natCast h]
  norm_num

theorem separation_exact {c A E : ℝ} (B D : ℝ) (hc : 0 < c) (hA : A < 0) (hE : 0 ≤ E) :
    doubleShift c A B D 1 E - doubleShift c A B D (-1) E =
      2 * √(-2 * c * E / A) + 2 * a3_double c A B D 1 * E ^ (3 / 2 : ℝ) := by
  have hp : 0 ≤ -2 * c / A :=
    (div_pos_of_neg_of_neg (by linarith) hA).le
  rw [show -2 * c * E / A = -2 * c / A * E by ring, sqrt_mul hp, ← sqrt_cube hE]
  unfold doubleShift puiseux a3_double a2_double a1_double
  ring

theorem separation {c A : ℝ} (B D : ℝ) (hc : 0 < c) (hA : A < 0) :
    (fun E => doubleShift c A B D 1 E - doubleShift c A B D (-1) E -
      2 * √(-2 * c * E / A)) =O[𝓝[>] 0] (fun E : ℝ => E ^ (3 / 2 : ℝ)) := by
  refine ((isBigO_refl _ _).const_mul_left (2 * a3_double c A B D 1)).congr' ?_ .rfl
  filter_upwards [self_mem_nhdsWithin] with E hE
  rw [separation_exact B D hc hA (le_of_lt hE), add_sub_cancel_left]

def slopeJet (A B y : ℝ) := A * y + B / 2 * y ^ 2

lemma slope_exact (A B a b : ℝ) {E : ℝ} (hE : 0 ≤ E) :
    slopeJet A B (a * √E + b * E) =
      A * a * √E + (A * b + B / 2 * (a + b * √E) ^ 2) * E := by
  have he : a * √E + b * E = (a + b * √E) * √E := by
    rw [add_mul, mul_assoc, ← sq, sq_sqrt hE]
  rw [slopeJet, he, mul_pow, sq_sqrt hE, ← he]
  ring

private lemma continuous_remainder {f g p : ℝ → ℝ} (hp : Continuous p)
    (he : ∀ E : ℝ, 0 < E → f E = p E * g E) :
    f =O[𝓝[>] 0] g := by
  have h := ((hp.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))).isBigO_one ℝ
  refine (h.mul (isBigO_refl g _)).congr' ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with E hE using (he E hE).symm
  · simp

theorem neutral_slope {c A : ℝ} (B ε : ℝ) (hc : 0 < c) (hA : A < 0) :
    (fun E => slopeJet A B (a1_double c A ε * √E + a2_double c A B ε * E) -
      -ε * √(-2 * c * E * A)) =O[𝓝[>] 0] (fun E : ℝ => E) := by
  let a := a1_double c A ε
  let b := a2_double c A B ε
  refine continuous_remainder (p := fun E => A * b + B / 2 * (a + b * √E) ^ 2)
    (by fun_prop) ?_
  intro E hE
  have hp : 0 ≤ -2 * c / A := (div_pos_of_neg_of_neg (by linarith) hA).le
  have he : √(-2 * c * E * A) = √(-2 * c / A) * √E * -A := by
    rw [show -2 * c * E * A = -2 * c / A * E * A ^ 2 by field_simp [hA.ne]; ring,
      sqrt_mul (mul_nonneg hp hE.le), sqrt_mul hp, sqrt_sq_eq_abs, abs_of_neg hA]
  rw [slope_exact _ _ _ _ hE.le, he]
  unfold a b a1_double
  ring

/-! ## Arbitrary multiplicity and the three cubic branches (C.1–C.10) -/

/-- A zero of order at least m, expressed in raw derivatives. -/
def VanishesTo (f : ℝ → ℝ) (x : ℝ) (m : ℕ) : Prop :=
  ∀ j < m, iteratedDeriv j f x = 0

section Order
open scoped ContDiff

private lemma flat_product {s : Set ℝ} {x : ℝ} (hs : IsOpen s) (hx : x ∈ s)
    {f g : ℝ → ℝ} {n : ℕ} (hf : ContDiffOn ℝ ∞ f s) (hg : ContDiffOn ℝ ∞ g s)
    (h : VanishesTo f x n) :
    iteratedDeriv n (fun r => f r * g r) x = iteratedDeriv n f x * g x := by
  induction n generalizing f g with
  | zero => simp
  | succ n ih =>
    have hf' : ContDiffOn ℝ ∞ (deriv f) s := hf.deriv_of_isOpen hs (by simp)
    have hg' : ContDiffOn ℝ ∞ (deriv g) s := hg.deriv_of_isOpen hs (by simp)
    have he : deriv (fun r => f r * g r) =ᶠ[𝓝 x]
        (fun r => deriv f r * g r) + (fun r => f r * deriv g r) := by
      filter_upwards [hs.mem_nhds hx] with r hr
      exact deriv_mul ((hf.differentiableOn (by simp) r hr).differentiableAt (hs.mem_nhds hr))
        ((hg.differentiableOn (by simp) r hr).differentiableAt (hs.mem_nhds hr))
    have hadd := iteratedDerivWithin_add hx hs.uniqueDiffOn
      (contDiffOn_infty.mp (hf'.mul hg) n) (contDiffOn_infty.mp (hf.mul hg') n)
    simp only [iteratedDerivWithin_eq_iteratedFDerivWithin, iteratedFDerivWithin_of_isOpen n hs hx,
      ← iteratedDeriv_eq_iteratedFDeriv] at hadd
    have hz : VanishesTo (deriv f) x n := fun j hj => by
      rw [← iteratedDeriv_succ']
      exact h _ (Nat.succ_lt_succ hj)
    rw [iteratedDeriv_succ', he.iteratedDeriv_eq n, hadd, ih hf' hg hz,
      ih hf hg' (fun j hj => h j (by omega)), h n (Nat.lt_succ_self _), zero_mul, add_zero,
      iteratedDeriv_succ']

/-- C.1–C.2. Write the local mass difference as f times its smooth
factor G. For a non-affine family G is the negative reciprocal of the
mass divided difference, with G(rd) = -1 / ∂M f. -/
theorem mass_multiplicity {s : Set ℝ} {rd M fM : ℝ} {f mass G : ℝ → ℝ} {m : ℕ}
    (hm : 2 ≤ m) (hs : IsOpen s) (hx : rd ∈ s)
    (hf : ContDiffOn ℝ ∞ f s) (hG : ContDiffOn ℝ ∞ G s)
    (he : ∀ᶠ r in 𝓝 rd, mass r = M + f r * G r) (hd : G rd = -1 / fM)
    (h : VanishesTo f rd m) :
    (∀ j : ℕ, 0 < j → j < m → iteratedDeriv j mass rd = 0) ∧
    iteratedDeriv m mass rd = -iteratedDeriv m f rd / fM := by
  have eq (j : ℕ) (hj : 0 < j) (hle : j ≤ m) :
      iteratedDeriv j mass rd = iteratedDeriv j f rd * G rd := by
    rw [Filter.EventuallyEq.iteratedDeriv_eq j (show mass =ᶠ[𝓝 rd]
      (fun r => M + f r * G r) from he), iteratedDeriv_const_add hj]
    exact flat_product hs hx hf hG (fun k hk => h k (lt_of_lt_of_le hk hle))
  constructor
  · intro j hj hlt
    rw [eq j hj hlt.le, h j hlt, zero_mul]
  · rw [eq m (by omega) le_rfl, hd]
    ring

end Order

theorem affine_coordinate (mass : ℝ → ℝ) (rd c y : ℝ) (hc : c ≠ 0) :
    neutralShift mass rd y = -affineBlackening c mass (mass rd) (rd + y) / c := by
  unfold neutralShift affineBlackening
  field_simp
  ring

/-- The coordinate u = y w(y), with w an m-th root of the regular factor. -/
theorem local_coordinate {K : Type*} [CommRing K] (m : ℕ) (y w ζ E : K)
    (h : y ^ m * w ^ m = E) (hz : ζ ^ m = 1) : (ζ * (y * w)) ^ m = E := by
  rw [mul_pow, hz, one_mul, mul_pow, h]

/-- Root-of-unity dependence of the inverse coefficients in (C.5), (C.14).
Here D is the (n-1)-st derivative of the n-th power of the reciprocal factor. -/
def inverseCoefficient {K : Type*} [Field K] (n : ℕ) (ζ D : K) :=
  ζ ^ n * D / (n.factorial : K)

theorem inverse_parity {K : Type*} [Field K] (n : ℕ) (ζ D : K) :
    inverseCoefficient n (-ζ) D = (-1) ^ n * inverseCoefficient n ζ D := by
  unfold inverseCoefficient
  rw [neg_pow]
  ring

/-! ### Analytic coordinate and convergence (C.3–C.5, C.13–C.15) -/

section Series

variable {K : Type*} [RCLike K]

/-- Taylor's series with its constant term removed and a rescaled argument. -/
private lemma scaled_series {f : K → K} {a : K} (hf : AnalyticAt K f a) (ζ : K) :
    ∀ᶠ t in 𝓝 (0 : K), HasSum (fun n : ℕ =>
      inverseCoefficient (n + 1) ζ (iteratedDeriv (n + 1) f a) * t ^ (n + 1))
      (f (a + ζ * t) - f a) := by
  have ht : Tendsto (fun t : K => ζ * t) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_const.mul continuous_id : Continuous (fun t : K => ζ * t)).tendsto 0
  filter_upwards [ht.eventually hf.hasFPowerSeriesAt.eventually_hasSum] with t h
  have hs := (hasSum_nat_add_iff' 1).mpr h
  simp only [FormalMultilinearSeries.apply_eq_pow_smul_coeff,
    FormalMultilinearSeries.coeff_ofScalars, smul_eq_mul, Finset.sum_range_one, pow_zero,
    iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul] at hs
  refine hs.congr_fun fun n => ?_
  rw [inverseCoefficient, mul_pow]
  ring

private lemma analytic_deriv {f : K → K} (hf : AnalyticAt K f 0) :
    AnalyticAt K (deriv f) 0 :=
  ((ContinuousLinearMap.apply K K (1 : K)).analyticAt _).comp hf.fderiv

private lemma local_add {f g : K → K} (hf : AnalyticAt K f 0)
    (hg : AnalyticAt K g 0) (n : ℕ) :
    iteratedDeriv n (f + g) 0 = iteratedDeriv n f 0 + iteratedDeriv n g 0 := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    have he : deriv (f + g) =ᶠ[𝓝 0] (deriv f + deriv g) := by
      filter_upwards [hf.eventually_analyticAt, hg.eventually_analyticAt] with x h₁ h₂
      exact (h₁.differentiableAt.hasDerivAt.add h₂.differentiableAt.hasDerivAt).deriv
    simp only [iteratedDeriv_succ', he.iteratedDeriv_eq n, ih (analytic_deriv hf) (analytic_deriv hg)]

private lemma local_mul_id {f : K → K} (hf : AnalyticAt K f 0) (n : ℕ) :
    iteratedDeriv (n + 1) (fun x => x * f x) 0 = ((n + 1 : ℕ) : K) * iteratedDeriv n f 0 := by
  have he (g : K → K) (hg : AnalyticAt K g 0) :
      deriv (fun x => x * g x) =ᶠ[𝓝 0] (g + fun x => x * deriv g x) := by
    filter_upwards [hg.eventually_analyticAt] with x hx
    simpa using ((hasDerivAt_id' x).mul hx.differentiableAt.hasDerivAt).deriv
  induction n generalizing f with
  | zero =>
    rw [iteratedDeriv_one, (he f hf).eq_of_nhds]
    simp
  | succ n ih =>
    have ha : AnalyticAt K (fun x => x * deriv f x) 0 := analyticAt_id.mul (analytic_deriv hf)
    rw [iteratedDeriv_succ', (he f hf).iteratedDeriv_eq _, local_add hf ha,
      ih (analytic_deriv hf), iteratedDeriv_succ', Nat.cast_succ (n + 1)]
    ring

/-- One integration-by-parts step on Taylor coefficients. With u(x) = x w(x),
differentiating g/w^N contributes a term cancelled by x g w'/w^(N+1). -/
private lemma inversion_step {g w : K → K} (hg : AnalyticAt K g 0)
    (hw : AnalyticAt K w 0) (hne : w 0 ≠ 0) (n : ℕ) :
    iteratedDeriv (n + 1) (fun x => g x * deriv (fun y => y * w y) x *
      (w x)⁻¹ ^ (n + 2)) 0 =
    iteratedDeriv n (fun x => deriv g x * (w x)⁻¹ ^ (n + 1)) 0 := by
  let P := fun x => g x * (w x)⁻¹ ^ (n + 1)
  let R := fun x => g x * deriv w x * (w x)⁻¹ ^ (n + 2)
  have hP : AnalyticAt K P 0 := hg.mul ((hw.inv hne).pow _)
  have hR : AnalyticAt K R 0 := (hg.mul (analytic_deriv hw)).mul ((hw.inv hne).pow _)
  have hXR : AnalyticAt K (fun x => x * R x) 0 := analyticAt_id.mul hR
  have h₁ : (fun x => g x * deriv (fun y => y * w y) x * (w x)⁻¹ ^ (n + 2))
      =ᶠ[𝓝 0] (P + fun x => x * R x) := by
    filter_upwards [hw.eventually_analyticAt, hw.continuousAt.eventually_ne hne] with x hx hn
    dsimp only [Pi.add_apply, P, R]
    rw [((hasDerivAt_id' x).mul hx.differentiableAt.hasDerivAt).deriv, pow_succ _ (n + 1)]
    field_simp
    ring
  let N := ((n + 1 : ℕ) : K)
  have h₂ : (fun x => deriv g x * (w x)⁻¹ ^ (n + 1))
      =ᶠ[𝓝 0] (deriv P + fun x => N * R x) := by
    filter_upwards [hg.eventually_analyticAt, hw.eventually_analyticAt,
      hw.continuousAt.eventually_ne hne] with x hx hy hn
    dsimp only [Pi.add_apply, P, R]
    rw [(hx.differentiableAt.hasDerivAt.mul
      ((hy.differentiableAt.hasDerivAt.inv hn).pow (n + 1))).deriv, Nat.add_sub_cancel]
    unfold N
    ring
  have hNR : AnalyticAt K (fun x => N * R x) 0 := analyticAt_const.mul hR
  rw [h₁.iteratedDeriv_eq _, h₂.iteratedDeriv_eq _, local_add hP hXR, local_mul_id hR,
    local_add (analytic_deriv hP) hNR, iteratedDeriv_const_mul hR.contDiffAt, iteratedDeriv_succ']

/-- Lagrange–Bürmann for the local inverse Y of u(x) = x w(x). -/
theorem lagrange_burmann {w Y f : K → K} (hw : AnalyticAt K w 0) (hne : w 0 ≠ 0)
    (hY : AnalyticAt K Y 0) (h₀ : Y 0 = 0) (hi : ∀ᶠ z in 𝓝 0, Y z * w (Y z) = z)
    (hf : AnalyticAt K f 0) (n : ℕ) :
    iteratedDeriv (n + 1) (f ∘ Y) 0 =
      iteratedDeriv n (fun x => deriv f x * (w x)⁻¹ ^ (n + 1)) 0 := by
  let u : K → K := fun x => x * w x
  have hu : AnalyticAt K u 0 := analyticAt_id.mul hw
  have hd : deriv u 0 = w 0 :=
    ((hasDerivAt_id' (0 : K)).mul hw.differentiableAt.hasDerivAt).deriv.trans (by simp)
  have hd₀ : deriv u 0 ≠ 0 := hd.symm ▸ hne
  have hdu := (analytic_deriv hu).continuousAt.eventually_ne hd₀
  have ht : Tendsto Y (𝓝 0) (𝓝 0) := by simpa [h₀] using hY.continuousAt.tendsto
  have he (F : K → K) (hF : AnalyticAt K F 0) :
      deriv (F ∘ Y) =ᶠ[𝓝 0] ((deriv F / deriv u) ∘ Y) := by
    have hei : deriv (u ∘ Y) =ᶠ[𝓝 0] deriv id := (show u ∘ Y =ᶠ[𝓝 0] id from hi).deriv
    filter_upwards [hei, ht.eventually hdu, ht.eventually hu.eventually_analyticAt,
      ht.eventually hF.eventually_analyticAt, hY.eventually_analyticAt] with z hz hn h₁ h₂ h₃
    rw [deriv_comp z h₁.differentiableAt h₃.differentiableAt, deriv_id] at hz
    rw [deriv_comp z h₂.differentiableAt h₃.differentiableAt, Function.comp_apply,
      Pi.div_apply, eq_div_iff hn]
    linear_combination deriv F (Y z) * hz
  induction n generalizing f with
  | zero =>
    rw [iteratedDeriv_one, (he f hf).eq_of_nhds, Function.comp_apply, h₀, Pi.div_apply, hd]
    simp [div_eq_mul_inv]
  | succ n ih =>
    let g := deriv f / deriv u
    have hg : AnalyticAt K g 0 := (analytic_deriv hf).div (analytic_deriv hu) hd₀
    have hc : (fun x => deriv f x * (w x)⁻¹ ^ (n + 2)) =ᶠ[𝓝 0]
        (fun x => g x * deriv u x * (w x)⁻¹ ^ (n + 2)) := by
      filter_upwards [hdu] with x hx
      dsimp only [g, Pi.div_apply]
      rw [div_mul_cancel₀ _ hx]
    rw [iteratedDeriv_succ', (he f hf).iteratedDeriv_eq _, ih hg, hc.iteratedDeriv_eq _]
    exact (inversion_step hg hw hne n).symm

/-- Given the analytic choice w of the m-th root of h(y)/y^m,
the inverse of y ↦ y w(y) exists, is analytic, and gives convergent
series at every root of unity. Here t is the m-th root of energy. -/
theorem analytic_puiseux {w h : K → K} {m : ℕ}
    (hw : AnalyticAt K w 0) (hne : w 0 ≠ 0)
    (hh : ∀ᶠ y in 𝓝 0, h y = y ^ m * w y ^ m) :
    ∃ Y : K → K, AnalyticAt K Y 0 ∧ Y 0 = 0 ∧ HasDerivAt Y (w 0)⁻¹ 0 ∧
      ∀ ζ : K, ζ ^ m = 1 → ∀ᶠ t in 𝓝 0,
        h (Y (ζ * t)) = t ^ m ∧
        HasSum (fun n : ℕ => inverseCoefficient (n + 1) ζ
          (iteratedDeriv n (fun x => (w x)⁻¹ ^ (n + 1)) 0) * t ^ (n + 1)) (Y (ζ * t)) := by
  let u : K → K := fun y => y * w y
  have hu : AnalyticAt K u 0 := analyticAt_id.mul hw
  have hu₀ : u 0 = 0 := zero_mul _
  have hd : deriv u 0 = w 0 := by
    exact ((hasDerivAt_id' (0 : K)).mul hw.differentiableAt.hasDerivAt).deriv.trans (by simp)
  have hd' := (hu.contDiffAt.hasStrictDerivAt (le_refl 1)).congr_deriv hd
  have hi := hd'.hasStrictFDerivAt_equiv hne
  let Y := hi.localInverse u _ _
  have hY : AnalyticAt K Y 0 := by
    have ha := (hi.toPartialHomeomorph u).analyticAt_symm'
      hi.mem_toPartialHomeomorph_source hu hi.hasFDerivAt.fderiv
    change AnalyticAt K Y (u 0) at ha
    rwa [hu₀] at ha
  have hY₀ : Y 0 = 0 := by simpa only [hu₀] using hi.localInverse_apply_image
  have hYd : HasDerivAt Y (w 0)⁻¹ 0 := by
    simpa only [hu₀] using (hd'.to_localInverse hne).hasDerivAt
  refine ⟨Y, hY, hY₀, hYd, fun ζ hz => ?_⟩
  have ht : Tendsto (fun t : K => ζ * t) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_const.mul continuous_id : Continuous (fun t : K => ζ * t)).tendsto 0
  have htY : Tendsto Y (𝓝 0) (𝓝 0) := by simpa [hY₀] using hY.continuousAt.tendsto
  have huY : ∀ᶠ z in 𝓝 0, u (Y z) = z := by
    simpa only [hu₀] using hi.eventually_right_inverse
  filter_upwards [ht.eventually huY, (htY.comp ht).eventually hh, scaled_series hY ζ]
    with t ht₁ ht₂ hs
  constructor
  · simp only [Function.comp_apply] at ht₂
    rw [ht₂, ← mul_pow, show Y (ζ * t) * w (Y (ζ * t)) = ζ * t from ht₁, mul_pow, hz, one_mul]
  · have hcoeff (n : ℕ) : iteratedDeriv (n + 1) Y 0 =
        iteratedDeriv n (fun x => (w x)⁻¹ ^ (n + 1)) 0 := by
      simpa only [Function.id_comp, deriv_id, one_mul] using
        lagrange_burmann hw hne hY hY₀ huY analyticAt_id n
    simpa only [zero_add, hY₀, sub_zero, hcoeff] using hs

end Series

section Multiplicity
variable {K : Type*} [Field K] [CharZero K]

lemma normalized_leading {m : ℕ} {a c F : K} (hF : F ≠ 0)
    (ha : a ^ m = -c * (m.factorial : K) / F) :
    F / (m.factorial : K) * a ^ m = -c := by
  have hn : (m.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  rw [ha]
  field_simp
  ring

theorem leading_inversion {m : ℕ} {a c F s E : K} (hF : F ≠ 0)
    (ha : a ^ m = -c * (m.factorial : K) / F) (hs : s ^ m = E) :
    c * E + F / (m.factorial : K) * (a * s) ^ m = 0 := by
  rw [mul_pow, hs, ← mul_assoc, normalized_leading hF ha]
  ring

theorem leading_slope {m : ℕ} (hm : 2 ≤ m) {a c F : K} (hF : F ≠ 0) (ha₀ : a ≠ 0)
    (ha : a ^ m = -c * (m.factorial : K) / F) :
    F / ((m - 1).factorial : K) * a ^ (m - 1) = -(m : K) * c / a := by
  have hm' : m - 1 + 1 = m := by omega
  have hf : m.factorial = m * (m - 1).factorial := by
    simpa only [hm'] using Nat.factorial_succ (m - 1)
  have hn : ((m - 1).factorial : K) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  apply (eq_div_iff ha₀).mpr
  rw [mul_assoc, ← pow_succ, hm', ha, hf, Nat.cast_mul]
  field_simp
  ring

end Multiplicity

theorem leading_real {m : ℕ} (hm : 2 ≤ m) {a c F E : ℝ} (hF : F ≠ 0) (hE : 0 ≤ E)
    (ha : a ^ m = -c * (m.factorial : ℝ) / F) :
    c * E + F / (m.factorial : ℝ) * (a * E ^ (1 / (m : ℝ))) ^ m = 0 := by
  rw [one_div]
  exact leading_inversion hF ha (rpow_inv_natCast_pow hE (by omega))

theorem leading_slope_real {m : ℕ} (hm : 2 ≤ m) {a c F E : ℝ} (hF : F ≠ 0)
    (hE : 0 ≤ E) (ha₀ : a ≠ 0) (ha : a ^ m = -c * (m.factorial : ℝ) / F) :
    F / ((m - 1).factorial : ℝ) * (a * E ^ (1 / (m : ℝ))) ^ (m - 1) =
      -(m : ℝ) * c / a * E ^ (((m : ℝ) - 1) / m) := by
  rw [mul_pow, ← mul_assoc, leading_slope hm hF ha₀ ha, ← rpow_mul_natCast hE,
    Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
  ring_nf

def oddRoot (m : ℕ) (x : ℝ) :=
  if x < 0 then -((-x) ^ (m : ℝ)⁻¹) else x ^ (m : ℝ)⁻¹

lemma oddRoot_pow {m : ℕ} (hm : Odd m) (x : ℝ) : oddRoot m x ^ m = x := by
  have hn : m ≠ 0 := by obtain ⟨k, hk⟩ := hm; omega
  unfold oddRoot
  split_ifs with h
  · rw [hm.neg_pow, rpow_inv_natCast_pow (by linarith : 0 ≤ -x) hn, neg_neg]
  · exact rpow_inv_natCast_pow (le_of_not_gt h) hn

theorem odd_unique {m : ℕ} (hm : Odd m) (x : ℝ) : ∃! y : ℝ, y ^ m = x :=
  ⟨oddRoot m x, oddRoot_pow hm x, fun _ h => hm.strictMono_pow.injective
    (h.trans (oddRoot_pow hm x).symm)⟩

theorem even_roots {m : ℕ} (hm : Even m) (hne : m ≠ 0) {x : ℝ} :
    (x < 0 → ¬ ∃ y : ℝ, y ^ m = x) ∧
    (0 < x → ∃ u : ℝ, 0 < u ∧ ∀ y : ℝ, y ^ m = x ↔ y = u ∨ y = -u) := by
  constructor
  · rintro hx ⟨y, rfl⟩
    exact not_lt_of_ge (hm.pow_nonneg y) hx
  intro hx
  let u := x ^ (m : ℝ)⁻¹
  have hu : 0 < u := rpow_pos_of_pos hx _
  have he : u ^ m = x := rpow_inv_natCast_pow hx.le hne
  refine ⟨u, hu, fun y => ⟨fun hy => ?_, ?_⟩⟩
  · have hab : |y| = u := (pow_left_inj₀ (abs_nonneg y) hu.le hne).mp
      (by rw [hm.pow_abs, hy, he])
    rcases le_total 0 y with h | h
    · exact Or.inl ((abs_of_nonneg h).symm.trans hab)
    · rw [abs_of_nonpos h] at hab
      exact Or.inr (by linarith)
  · rintro (rfl | rfl)
    · exact he
    · rw [hm.neg_pow, he]

def realCubic (c A : ℝ) := oddRoot 3 (-6 * c / A)

theorem triple_unique {c E A : ℝ} (hc : 0 < c) (hE : 0 < E) (hA : A ≠ 0) :
    (∃! y : ℝ, c * E + A / 6 * y ^ 3 = 0) ∧
    ∀ y : ℝ, c * E + A / 6 * y ^ 3 = 0 → (0 < A → y < 0) ∧ (A < 0 → 0 < y) := by
  have ho : Odd 3 := by decide
  have he (y : ℝ) : c * E + A / 6 * y ^ 3 = 0 ↔ y ^ 3 = -6 * (c * E) / A := by
    rw [eq_div_iff hA]
    constructor <;> intro hy <;> linarith
  constructor
  · simp_rw [he]
    exact odd_unique ho _
  intro y hy
  rw [he] at hy
  constructor
  · intro h
    apply ho.strictMono_pow.lt_iff_lt.mp
    change y ^ 3 < (0 : ℝ) ^ 3
    rw [hy, zero_pow (by decide : 3 ≠ 0)]
    exact div_neg_of_neg_of_pos (by nlinarith) h
  · intro h
    apply ho.strictMono_pow.lt_iff_lt.mp
    change (0 : ℝ) ^ 3 < y ^ 3
    rw [hy, zero_pow (by decide : 3 ≠ 0)]
    exact div_pos_of_neg_of_neg (by nlinarith) h

section Cubic
variable {K : Type*} [Field K]

/-- b₀ is the chosen real cube root, embedded in the coefficient field. -/
def a1_triple (b₀ ζ : K) := ζ * b₀
def a2_triple (A B b₀ ζ : K) := -(a1_triple b₀ ζ) ^ 2 * B / (12 * A)
def a3_triple (A B D b₀ : K) := b₀ ^ 3 * (B ^ 2 / (48 * A ^ 2) - D / (60 * A))

def tripleTail (A B D a b d s : K) :=
  let u := b + d * s
  let x := a + s * u
  A / 6 * (3 * a * d * (u + b) + u ^ 3) +
  B / 24 * (4 * a ^ 3 * d + 6 * a ^ 2 * u ^ 2 + 4 * a * s * u ^ 3 + s ^ 2 * u ^ 4) +
  D / 120 * u * (x ^ 4 + x ^ 3 * a + x ^ 2 * a ^ 2 + x * a ^ 3 + a ^ 4)

def tripleResidual (c A B D b₀ ζ s : K) : Prop :=
  let a := a1_triple b₀ ζ
  let b := a2_triple A B b₀ ζ
  let d := a3_triple A B D b₀
  let y := puiseux a b d s
  c * s ^ 3 + A / 6 * y ^ 3 + B / 24 * y ^ 4 + D / 120 * y ^ 5 =
    s ^ 6 * tripleTail A B D a b d s

variable [CharZero K]

theorem triple_coefficients {c A b₀ ζ : K} (B D : K)
    (hA : A ≠ 0) (hb : b₀ ^ 3 = -6 * c / A) (hz : ζ ^ 3 = 1) :
    let a := a1_triple b₀ ζ
    let b := a2_triple A B b₀ ζ
    let d := a3_triple A B D b₀
    c + A * a ^ 3 / 6 = 0 ∧ A * a ^ 2 * b / 2 + B * a ^ 4 / 24 = 0 ∧
    A * (a ^ 2 * d + a * b ^ 2) / 2 + B * a ^ 3 * b / 6 + D * a ^ 5 / 120 = 0 := by
  have he : a1_triple b₀ ζ ^ 3 = b₀ ^ 3 := by rw [a1_triple, mul_pow, hz, one_mul]
  constructor
  · rw [he, hb]
    field_simp
    ring
  dsimp only [a2_triple, a3_triple]
  rw [← he]
  generalize a1_triple b₀ ζ = a
  constructor <;> field_simp <;> ring_nf
  field_simp
  ring

set_option maxHeartbeats 1500000 in
theorem triple_inversion {c A b₀ ζ : K} (B D s : K)
    (hA : A ≠ 0) (hb : b₀ ^ 3 = -6 * c / A) (hz : ζ ^ 3 = 1) :
    tripleResidual c A B D b₀ ζ s := by
  obtain ⟨h₃, h₄, h₅⟩ := triple_coefficients B D hA hb hz
  dsimp only [tripleResidual, puiseux, tripleTail]
  linear_combination s ^ 3 * h₃ + s ^ 4 * h₄ + s ^ 5 * h₅

end Cubic

theorem triple_real (c A B D s : ℝ) (hA : A ≠ 0) :
    tripleResidual c A B D (realCubic c A) 1 s :=
  triple_inversion B D s hA (oddRoot_pow (by decide : Odd 3) _) (one_pow _)

theorem triple_complex (c A B D : ℝ) (ζ s : ℂ) (hA : A ≠ 0) (hz : ζ ^ 3 = 1) :
    tripleResidual (c : ℂ) A B D (realCubic c A) ζ s := by
  refine triple_inversion (K := ℂ) B D s (by exact_mod_cast hA) ?_ hz
  exact_mod_cast (show realCubic c A ^ 3 = -6 * c / A from oddRoot_pow (by decide : Odd 3) _)

/-! ## Charged emission and the moving critical curve (3.8–3.14, C.11–C.16) -/

def radial (m : ℝ → ℝ → ℝ) (r q : ℝ) := deriv (fun x => m x q) r
def charge (m : ℝ → ℝ → ℝ) (r q : ℝ) := deriv (m r) q
def critical (m : ℝ → ℝ → ℝ) (r : ℝ → ℝ) (q : ℝ) := m (r q) q

/-- Total differentiability with specified radial and charge partials. -/
def HasPartials (m : ℝ → ℝ → ℝ) (x q R P : ℝ) : Prop :=
  HasFDerivAt (Function.uncurry m)
    (R • ContinuousLinearMap.fst ℝ ℝ ℝ + P • ContinuousLinearMap.snd ℝ ℝ ℝ) (x, q)

variable {m : ℝ → ℝ → ℝ} {r : ℝ → ℝ} {Q : ℝ}

lemma HasPartials.along {R P v : ℝ} (h : HasPartials m (r Q) Q R P)
    (hr : HasDerivAt r v Q) : HasDerivAt (critical m r) (R * v + P) Q := by
  unfold HasPartials at h
  have he := h.comp_hasDerivAt (f := fun q => (r q, q)) Q (hr.prod (hasDerivAt_id' Q))
  simpa [critical, Function.comp_def, Function.uncurry, smul_eq_mul] using he

/-- Regularity and stationarity on a neighborhood of the charge of interest. -/
def StationaryAt (m : ℝ → ℝ → ℝ) (r : ℝ → ℝ) (q : ℝ) : Prop :=
  DifferentiableAt ℝ r q ∧ radial m (r q) q = 0 ∧
    HasPartials m (r q) q (radial m (r q) q) (charge m (r q) q)

lemma critical_first (h : StationaryAt m r Q) :
    HasDerivAt (critical m r) (charge m (r Q) Q) Q := by
  simpa [h.2.1] using h.2.2.along h.1.hasDerivAt

/-- C.11. The two rows of the Hessian have the same mixed entry L. -/
theorem critical_derivatives {A L J : ℝ} (hA : A ≠ 0)
    (h : ∀ᶠ q in 𝓝 Q, StationaryAt m r q)
    (hR : HasPartials (radial m) (r Q) Q A L)
    (hP : HasPartials (charge m) (r Q) Q L J) :
    HasDerivAt r (-L / A) Q ∧
    HasDerivAt (critical m r) (charge m (r Q) Q) Q ∧
    HasDerivAt (deriv (critical m r)) (J - L ^ 2 / A) Q := by
  have hr := h.self_of_nhds.1.hasDerivAt
  have hzero : HasDerivAt (critical (radial m) r) 0 Q :=
    (hasDerivAt_const Q (0 : ℝ)).congr_of_eventuallyEq (h.mono fun _ hq => hq.2.1)
  have hv := (hR.along hr).unique hzero
  have he : deriv r Q = -L / A := (eq_div_iff hA).mpr (by linarith)
  refine ⟨hr.congr_deriv he, critical_first h.self_of_nhds, ?_⟩
  have hp := hP.along (hr.congr_deriv he)
  exact (hp.congr_deriv (show L * (-L / A) + J = J - L ^ 2 / A by ring)).congr_of_eventuallyEq
    (h.mono fun _ hq => (critical_first hq).deriv)

theorem critical_potential {Φ : ℝ → ℝ} (h : StationaryAt m r Q)
    (hp : HasDerivAt (m (r Q)) (Φ (r Q)) Q) :
    deriv (critical m r) Q = Φ (r Q) := (critical_first h).deriv.trans hp.deriv

/-- The final horizon equation at the moving center (C.12). -/
theorem charged_center (M Qem E y : ℝ) :
    criticalMassDiff (critical m r) M Q Qem E =
      chargedShift m (r (Q - Qem)) Q Qem y ↔
    m (r (Q - Qem) + y) (Q - Qem) = M - E := by
  unfold criticalMassDiff critical chargedShift
  constructor <;> intro he <;> linarith

/-- The two leading terms at either extremum. -/
def chargedShiftJet (δ A B ε : ℝ) := ε * √(-2 * δ / A) + B / (3 * A ^ 2) * δ

/-- Both the δ and |δ|^(3/2) terms cancel, leaving an explicit δ² factor. -/
theorem charged_unfolding {δ A ε : ℝ} (B : ℝ) (h : 0 < discriminant δ A)
    (hε : ε ^ 2 = 1) :
    let t := ε * √(-2 * δ / A)
    let b := B / (3 * A ^ 2)
    let y := chargedShiftJet δ A B ε
    δ + A / 2 * y ^ 2 + B / 6 * y ^ 3 =
      δ ^ 2 * (A / 2 * b ^ 2 + B / 6 * b * (-6 / A + 3 * t * b + b ^ 2 * δ)) := by
  have hA : A ≠ 0 := by intro hA; simp [discriminant, hA] at h
  have ht : (ε * √(-2 * δ / A)) ^ 2 = -2 * δ / A := by
    rw [mul_pow, hε, one_mul, sq_sqrt (sqrt_pos.mp (fold_pair h).1).le]
  dsimp only [chargedShiftJet]
  generalize ε * √(-2 * δ / A) = t at *
  have h₁ : δ + A / 2 * t ^ 2 = 0 := by rw [ht]; field_simp; ring
  have h₂ : A * t * (B / (3 * A ^ 2)) * δ + B / 6 * t ^ 3 = 0 := by
    rw [pow_succ t 2, ht]
    field_simp
    ring
  linear_combination h₁ + h₂ + (B / 2 * (B / (3 * A ^ 2)) * δ) * ht

def gap (M q : ℝ → ℝ) (Q E : ℝ) := criticalMassDiff M (M Q) Q (q E) E

/-- The all-orders expansion (C.15) as a convergent sum for small energies. -/
theorem analytic_gap {M q : ℝ → ℝ} (hM : AnalyticAt ℝ M Q) (hq : ContinuousAt q 0)
    (h₀ : q 0 = 0) :
    ∀ᶠ E in 𝓝 0, HasSum (fun n : ℕ => (-1 : ℝ) ^ (n + 1) *
      iteratedDeriv (n + 1) M Q / ((n + 1).factorial : ℝ) * q E ^ (n + 1))
      (gap M q Q E - E) := by
  have ht : Tendsto q (𝓝 0) (𝓝 0) := by simpa [h₀] using hq.tendsto
  filter_upwards [ht.eventually (scaled_series hM (-1))] with E he
  rw [show gap M q Q E - E = M (Q + -1 * q E) - M Q by
    unfold gap criticalMassDiff
    rw [neg_one_mul, ← sub_eq_add_neg]
    ring]
  exact he

lemma gap_derivative {M q : ℝ → ℝ} {E η P : ℝ}
    (hq : HasDerivAt q η E) (hM : HasDerivAt M P (Q - q E)) :
    HasDerivAt (gap M q Q) (1 - η * P) E := by
  have he := (hM.comp E (hq.const_sub Q)).sub ((hasDerivAt_id' E).const_sub (M Q))
  exact he.congr_deriv (by ring)

/-- C.16 including acceleration of the emitted charge. -/
theorem gap_derivatives {M q : ℝ → ℝ} {η β P J : ℝ}
    (h₀ : q 0 = 0) (hq : HasDerivAt q η 0) (hq₂ : HasDerivAt (deriv q) β 0)
    (hM : HasDerivAt M P Q) (hM₂ : HasDerivAt (deriv M) J Q)
    (hq' : ∀ᶠ E in 𝓝 0, DifferentiableAt ℝ q E)
    (hM' : ∀ᶠ x in 𝓝 Q, DifferentiableAt ℝ M x) :
    gap M q Q 0 = 0 ∧ HasDerivAt (gap M q Q) (1 - η * P) 0 ∧
    HasDerivAt (deriv (gap M q Q)) (η ^ 2 * J - P * β) 0 := by
  have hQ : Q - q 0 = Q := by rw [h₀, sub_zero]
  refine ⟨by simp [gap, criticalMassDiff, h₀], gap_derivative hq (by rw [hQ]; exact hM), ?_⟩
  have ht : Tendsto (fun E => Q - q E) (𝓝 0) (𝓝 Q) := by
    simpa only [hQ] using (hq.const_sub Q).continuousAt.tendsto
  have hj : HasDerivAt (deriv M) J (Q - q 0) := by rw [hQ]; exact hM₂
  have hd := (hq₂.mul (hj.comp 0 (hq.const_sub Q))).const_sub 1
  apply HasDerivAt.congr_of_eventuallyEq (hd.congr_deriv _)
  · filter_upwards [hq', ht.eventually hM'] with E h₁ h₂
    exact (gap_derivative h₁.hasDerivAt h₂.hasDerivAt).deriv
  · simp only [Function.comp_apply, hQ, hM.deriv, hq.deriv]
    ring

/-! ### Departure from the critical curve -/

def SignCases (A Δ : ℝ → ℝ) (k : ℝ) : Prop :=
  (k * A 0 < 0 → ∀ᶠ E in 𝓝[>] 0, 0 < discriminant (Δ E) (A E)) ∧
  (0 < k * A 0 → ∀ᶠ E in 𝓝[>] 0, discriminant (Δ E) (A E) < 0)

/-- Case (ii), including arbitrary finite contact order p. The curvature
may vary with the final charge. -/
theorem contact_sign {Δ A : ℝ → ℝ} {p : ℕ} {k : ℝ}
    (hA : ContinuousAt A 0)
    (h : Tendsto (fun E => Δ E / E ^ p) (𝓝[>] 0) (𝓝 k)) : SignCases A Δ k := by
  have ht := h.mul (hA.tendsto.mono_left nhdsWithin_le_nhds)
  constructor
  · intro hk
    filter_upwards [ht.eventually_lt_const hk, self_mem_nhdsWithin] with E he hE
    change Δ E / E ^ p * A E < 0 at he
    rw [div_mul_eq_mul_div, div_lt_iff₀ (pow_pos (show 0 < E from hE) p)] at he
    unfold discriminant
    linarith
  · intro hk
    filter_upwards [ht.eventually_const_lt hk, self_mem_nhdsWithin] with E he hE
    change 0 < Δ E / E ^ p * A E at he
    rw [div_mul_eq_mul_div, lt_div_iff₀ (pow_pos (show 0 < E from hE) p)] at he
    unfold discriminant
    linarith

private lemma first_limit {Δ : ℝ → ℝ} {k : ℝ} (h₀ : Δ 0 = 0) (h : HasDerivAt Δ k 0) :
    Tendsto (fun E => Δ E / E) (𝓝[>] 0) (𝓝 k) := by
  simpa [h₀, smul_eq_mul, div_eq_inv_mul] using h.tendsto_slope_zero_right

/-- Cases (i) and (iii) of (3.13). -/
theorem transverse_sign {M q A : ℝ → ℝ} {η P : ℝ} (hA : ContinuousAt A 0)
    (h₀ : q 0 = 0) (hq : HasDerivAt q η 0) (hM : HasDerivAt M P Q) :
    SignCases A (gap M q Q) (1 - η * P) := by
  apply contact_sign (p := 1) hA
  simp only [pow_one]
  exact first_limit (by simp [gap, criticalMassDiff, h₀])
    (gap_derivative hq (by rw [h₀, sub_zero]; exact hM))

/-- A tangent path with nonzero acceleration has contact order two. -/
theorem quadratic_contact {Δ A : ℝ → ℝ} {J : ℝ} (hA : ContinuousAt A 0)
    (h₀ : Δ 0 = 0) (h₁ : HasDerivAt Δ 0 0) (h₂ : HasDerivAt (deriv Δ) J 0)
    (hd : ∀ᶠ E in 𝓝[>] 0, DifferentiableAt ℝ Δ E) :
    Tendsto (fun E => Δ E / E ^ 2) (𝓝[>] 0) (𝓝 (J / 2)) ∧ SignCases A Δ (J / 2) := by
  suffices ht : Tendsto (fun E => Δ E / E ^ 2) (𝓝[>] 0) (𝓝 (J / 2)) from
    ⟨ht, contact_sign hA ht⟩
  apply HasDerivAt.lhopital_zero_nhds_right (f' := deriv Δ) (g' := fun E => 2 * E)
  · exact hd.mono fun _ h => h.hasDerivAt
  · exact Eventually.of_forall fun E => by simpa using hasDerivAt_pow 2 E
  · filter_upwards [self_mem_nhdsWithin] with E hE
    exact (mul_pos (by norm_num) (show 0 < E from hE)).ne'
  · simpa [h₀] using h₁.continuousAt.continuousWithinAt (s := Ioi 0) |>.tendsto
  · have ht : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using ht.pow 2
  · refine ((first_limit h₁.deriv h₂).div_const 2).congr' (Eventually.of_forall fun E => ?_)
    ring

theorem exact_tracking (M q : ℝ → ℝ) (Q E : ℝ) :
    gap M q Q E = 0 ↔ M (Q - q E) = M Q - E := sub_eq_zero

/-- Separation in the quadratic model at contact order p, in the real sector. -/
theorem contact_separation {k A E : ℝ} (p : ℕ) (hk : 0 ≤ -2 * k / A) (hE : 0 ≤ E) :
    2 * √(-2 * (k * E ^ p) / A) = 2 * √(-2 * k / A) * E ^ ((p : ℝ) / 2) := by
  rw [show -2 * (k * E ^ p) / A = -2 * k / A * E ^ p by ring, sqrt_mul hk,
    sqrt_eq_rpow (E ^ p), ← rpow_natCast_mul hE, mul_assoc, div_eq_mul_one_div (p : ℝ)]

/-! ## Coalescence (3.15–3.20, C.17–C.18)

Use x = Ec - E as the independent variable at the outer endpoint.
The same local inversion applies to a signed mass gap at an inner fold.
-/

theorem endpoint_mass (m : ℝ → ℝ) (rd re c E r : ℝ) (h : m re < m rd) :
    let Ec := m rd - m re
    0 < Ec ∧ m rd - Ec = m re ∧
    affineBlackening c m (m rd) r + c * Ec = affineBlackening c m (m re) r ∧
    affineBlackening c m (m rd - E) r = affineBlackening c m (m re) r - c * (Ec - E) := by
  refine ⟨sub_pos.mpr h, by ring, ?_, ?_⟩ <;> unfold affineBlackening <;> ring

theorem endpoint_sign_flip (c H B : ℝ) :
    a2_double (-c) H B 1 = -a2_double c H B 1 := by
  unfold a2_double
  ring

private lemma bounded_factor {f g p : ℝ → ℝ} {l : ℝ}
    (hp : Tendsto p (𝓝[>] 0) (𝓝 l))
    (he : ∀ᶠ x in 𝓝[>] 0, f x = p x * g x) : f =O[𝓝[>] 0] g := by
  refine ((hp.isBigO_one ℝ).mul (isBigO_refl g _)).congr' (he.mono fun _ h => h.symm) ?_
  simp

/-- Local root hypothesis with a regular fourth-order remainder along the
branch. The sign condition selects one of the two roots. -/
def FoldBranch (c A B ε : ℝ) (y : ℝ → ℝ) : Prop :=
  Tendsto y (𝓝[>] 0) (𝓝 0) ∧
  ∃ K : ℝ → ℝ, ∃ k : ℝ, Tendsto K (𝓝[>] 0) (𝓝 k) ∧
    ∀ᶠ x in 𝓝[>] 0, 0 ≤ ε * y x ∧
      c * x + (A / 2 + y x * (B / 6 + y x * K x)) * y x ^ 2 = 0

private lemma sqrt_right : Tendsto Real.sqrt (𝓝[>] 0) (𝓝 0) := by
  simpa using (continuous_sqrt.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto

/-- A genuine root has a bounded next coefficient, without assuming
convergence of the inverse series. First divide by √x, then rationalize
the difference of the two squares twice. -/
theorem fold_expansion {c A B ε : ℝ} {y : ℝ → ℝ} (hA : A ≠ 0)
    (hs : 0 < -2 * c / A) (hε : ε ^ 2 = 1) (hy : FoldBranch c A B ε y) :
    ∃ v : ℝ → ℝ, Tendsto v (𝓝[>] 0) (𝓝 (a2_double c A B ε)) ∧
      (fun x => v x - a2_double c A B ε) =O[𝓝[>] 0] Real.sqrt ∧
      ∀ᶠ x in 𝓝[>] 0, y x = a1_double c A ε * √x + v x * x := by
  obtain ⟨hy, K, k, hK, he⟩ := hy
  let a := a1_double c A ε
  let b := a2_double c A B ε
  have ha : a ^ 2 = -2 * c / A := by
    unfold a a1_double
    rw [mul_pow, hε, one_mul, sq_sqrt hs.le]
  have ha₀ : a ≠ 0 := by intro h; rw [← ha, h] at hs; norm_num at hs
  have hb : A * a * b + B * a ^ 3 / 6 = 0 := (double_coefficients B 0 hA hs.le hε).2.1
  let F := fun x => A / 2 + y x * (B / 6 + y x * K x)
  have hF : Tendsto F (𝓝[>] 0) (𝓝 (A / 2)) := by
    simpa [F] using (tendsto_const_nhds (x := A / 2)).add
      (hy.mul ((tendsto_const_nhds (x := B / 6)).add (hy.mul hK)))
  have hh : A / 2 ≠ 0 := div_ne_zero hA (by norm_num)
  let u := fun x => ε * √(-c / F x)
  have hu : Tendsto u (𝓝[>] 0) (𝓝 a) := by
    have ht := ((tendsto_const_nhds (x := -c)).div hF hh).sqrt.const_mul ε
    rw [show -c / (A / 2) = -2 * c / A by ring] at ht
    exact ht
  have hu' : ∀ᶠ x in 𝓝[>] 0, y x = u x * √x ∧ F x * u x ^ 2 = -c := by
    filter_upwards [he, hF.eventually_ne hh, self_mem_nhdsWithin] with x hx hf hpos
    have hx' : 0 < x := hpos
    have hsq : -c / F x * x = y x ^ 2 := by
      rw [div_mul_eq_mul_div, div_eq_iff hf]
      have heq : c * x + F x * y x ^ 2 = 0 := hx.2
      linarith
    have hp : 0 ≤ -c / F x := nonneg_of_mul_nonneg_left (hsq.symm ▸ sq_nonneg _) hx'
    constructor
    · have ht : √(y x ^ 2) = ε * y x := by
        rw [← sqrt_sq hx.1, mul_pow, hε, one_mul]
      unfold u
      rw [mul_assoc, ← sqrt_mul hp, hsq, ht, ← mul_assoc, ← sq, hε, one_mul]
    · unfold u
      rw [mul_pow, hε, one_mul, sq_sqrt hp, mul_div_cancel₀ _ hf]
  let L := fun x => A / 2 * (u x + a)
  have hL : Tendsto L (𝓝[>] 0) (𝓝 (A * a)) := by
    convert (hu.add_const a).const_mul (A / 2) using 2
    ring
  have hn := mul_ne_zero hA ha₀
  let v := fun x => -((B / 6 + √x * u x * K x) * u x ^ 3) / L x
  have hv : Tendsto v (𝓝[>] 0) (𝓝 b) := by
    have ht := ((((sqrt_right.mul hu).mul hK).const_add (B / 6)).mul
      (hu.pow 3)).neg.div hL hn
    have ht' : -(B / 6 * a ^ 3) / (A * a) = b := (div_eq_iff hn).mpr (by linarith)
    simpa only [zero_mul, add_zero, ht'] using ht
  have hv' : ∀ᶠ x in 𝓝[>] 0, u x - a = v x * √x := by
    filter_upwards [hu', hL.eventually_ne hn] with x hx hl
    unfold v
    rw [div_mul_eq_mul_div, eq_div_iff hl]
    have hfx := hx.2
    unfold F at hfx
    rw [hx.1] at hfx
    have hc : c + A * a ^ 2 / 2 = 0 := (double_coefficients B 0 hA hs.le hε).1
    unfold L
    linear_combination hfx - hc
  refine ⟨v, hv, ?_, ?_⟩
  · have hw := (((((hu.pow 2).add (hu.mul_const a)).add_const (a ^ 2)).mul hv).const_mul
        (B / 6) |>.add ((hu.pow 4).mul hK) |>.add (hv.const_mul (A / 2 * b))).neg.div hL hn
    apply bounded_factor hw
    filter_upwards [hv', hL.eventually_ne hn] with x hx hl
    change v x - b = _ / L x * √x
    rw [div_mul_eq_mul_div, eq_div_iff hl]
    have hm : v x * L x = -((B / 6 + √x * u x * K x) * u x ^ 3) := div_mul_cancel₀ _ hl
    unfold L at hm ⊢
    linear_combination hm - hb -
      (B / 6 * (u x ^ 2 + u x * a + a ^ 2) + A / 2 * b) * hx
  · filter_upwards [hu', hv', self_mem_nhdsWithin] with x hx hvx hpos
    rw [hx.1, show u x = a + v x * √x by linarith, add_mul, mul_assoc, ← sq,
      sq_sqrt (le_of_lt hpos)]


theorem fold_asymptotic {c A B ε : ℝ} {y : ℝ → ℝ} (hA : A ≠ 0)
    (hs : 0 < -2 * c / A) (hε : ε ^ 2 = 1) (hy : FoldBranch c A B ε y) :
    (fun x => y x - (a1_double c A ε * √x + a2_double c A B ε * x))
      =O[𝓝[>] 0] (fun x : ℝ => x ^ (3 / 2 : ℝ)) := by
  obtain ⟨v, _, hv, he⟩ := fold_expansion hA hs hε hy
  refine (hv.mul (isBigO_refl (fun x : ℝ => x) _)).congr' ?_ ?_
  · filter_upwards [he] with x hx
    rw [hx]
    ring
  · filter_upwards [self_mem_nhdsWithin] with x hx
    have hp : 0 ≤ x := le_of_lt hx
    rw [← sqrt_cube hp, pow_succ, sq_sqrt hp, mul_comm]

theorem branch_separation {c A B : ℝ} {y z : ℝ → ℝ} (hc : 0 < c) (hA : A < 0)
    (hy : FoldBranch c A B 1 y) (hz : FoldBranch c A B (-1) z) :
    (fun E => y E - z E - 2 * √(-2 * c * E / A))
      =O[𝓝[>] 0] (fun E : ℝ => E ^ (3 / 2 : ℝ)) := by
  have hs : 0 < -2 * c / A := div_pos_of_neg_of_neg (by linarith) hA
  have h := (fold_asymptotic hA.ne hs (by norm_num) hy).sub
    (fold_asymptotic hA.ne hs (by norm_num) hz)
  refine h.congr' (Eventually.of_forall fun E => ?_) .rfl
  dsimp only
  rw [show -2 * c * E / A = -2 * c / A * E by ring, sqrt_mul hs.le]
  unfold a1_double a2_double
  ring

/-- Leading term for a quantity with radial derivative P and regular
quadratic remainder. -/
theorem fold_observable {c A B ε P Z₀ : ℝ} {y Z : ℝ → ℝ} (hA : A ≠ 0)
    (hs : 0 < -2 * c / A) (hε : ε ^ 2 = 1) (hy : FoldBranch c A B ε y)
    {G : ℝ → ℝ} {g : ℝ} (hG : Tendsto G (𝓝[>] 0) (𝓝 g))
    (hZ : ∀ᶠ x in 𝓝[>] 0, Z x = Z₀ + P * y x + G x * y x ^ 2) :
    (fun x => Z x - (Z₀ + P * a1_double c A ε * √x)) =O[𝓝[>] 0] (fun x : ℝ => x) := by
  obtain ⟨v, hv, _, he⟩ := fold_expansion hA hs hε hy
  let a := a1_double c A ε
  apply bounded_factor ((hv.const_mul P).add (hG.mul (((hv.mul sqrt_right).const_add a).pow 2)))
  filter_upwards [he, hZ, self_mem_nhdsWithin] with x hx hz hp
  have ht : y x = (a + v x * √x) * √x := by
    rw [hx, add_mul, mul_assoc, ← sq, sq_sqrt (le_of_lt hp)]
  rw [hz, ht, mul_pow, sq_sqrt (le_of_lt hp), ← ht, hx]
  unfold a
  ring

theorem outer_radius {c H B : ℝ} {R : ℝ → ℝ} {re : ℝ} (hc : 0 < c) (hH : 0 < H)
    (hy : FoldBranch (-c) H B 1 (fun x => R x - re)) :
    (fun x => R x - (re + √(2 * c / H) * √x - c * B / (3 * H ^ 2) * x))
      =O[𝓝[>] 0] (fun x : ℝ => x ^ (3 / 2 : ℝ)) := by
  have hs : 0 < -2 * -c / H := by rw [neg_mul_neg]; positivity
  refine (fold_asymptotic hH.ne' hs (by norm_num) hy).congr'
    (Eventually.of_forall fun x => ?_) .rfl
  rw [a1_double, neg_mul_neg, a2_double]
  ring

def tempCoeff (c H : ℝ) := √(2 * c * H) / (4 * π)
def entropyCoeff (c H : ℝ) := 4 * π * √(2 / (c * H))

lemma outer_leading {c H : ℝ} (hH : 0 < H) :
    H * a1_double (-c) H 1 = √(2 * c * H) := by
  rw [a1_double, neg_mul_neg, one_mul,
    show 2 * c * H = H ^ 2 * (2 * c / H) by field_simp; ring,
    sqrt_mul (sq_nonneg _), sqrt_sq hH.le]

/-- (3.18) for a slope with the usual Taylor remainder. -/
theorem outer_temperature {c H B : ℝ} {y df G : ℝ → ℝ} {g : ℝ}
    (hc : 0 < c) (hH : 0 < H) (hy : FoldBranch (-c) H B 1 y)
    (hG : Tendsto G (𝓝[>] 0) (𝓝 g))
    (hd : ∀ᶠ x in 𝓝[>] 0, df x = H * y x + G x * y x ^ 2) :
    (fun x => hawkingTemp (df x) - tempCoeff c H * √x)
      =O[𝓝[>] 0] (fun x : ℝ => x) := by
  have hs : 0 < -2 * -c / H := by rw [neg_mul_neg]; positivity
  have h := fold_observable (Z := df) (Z₀ := 0) (P := H) hH.ne' hs (by norm_num)
    hy hG (by simpa using hd)
  rw [outer_leading hH] at h
  refine (h.const_mul_left (1 / (4 * π))).congr' (Eventually.of_forall fun x => ?_) .rfl
  unfold hawkingTemp tempCoeff
  ring

/-- (3.19). The affine first law supplies the radial derivative 4π/c. -/
theorem outer_entropy {c H B Sc : ℝ} {y S G : ℝ → ℝ} {g : ℝ}
    (hc : 0 < c) (hH : 0 < H) (hy : FoldBranch (-c) H B 1 y)
    (hG : Tendsto G (𝓝[>] 0) (𝓝 g))
    (hd : ∀ᶠ x in 𝓝[>] 0, S x = Sc + 4 * π / c * y x + G x * y x ^ 2) :
    (fun x => S x - (Sc + entropyCoeff c H * √x))
      =O[𝓝[>] 0] (fun x : ℝ => x) := by
  have hs : 0 < -2 * -c / H := by rw [neg_mul_neg]; positivity
  have he : 4 * π / c * a1_double (-c) H 1 = entropyCoeff c H := by
    rw [a1_double, neg_mul_neg, one_mul, entropyCoeff,
      show 2 * c / H = c ^ 2 * (2 / (c * H)) by field_simp; ring,
      sqrt_mul (sq_nonneg _), sqrt_sq hc.le]
    field_simp
    ring
  rw [← he]
  exact fold_observable hH.ne' hs (by norm_num) hy hG hd

theorem endpoint_product {c H : ℝ} (hc : 0 < c) (hH : 0 < H) :
    tempCoeff c H * entropyCoeff c H = 2 := by
  unfold tempCoeff entropyCoeff
  rw [div_mul_eq_mul_div, ← mul_assoc, mul_comm _ (4 * π), mul_assoc,
    ← sqrt_mul (by positivity)]
  have h : 2 * c * H * (2 / (c * H)) = 4 := by field_simp; ring
  rw [h, show √(4 : ℝ) = 2 from (sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)]
  field_simp

/-- (3.20), (C.18). At fixed final charge set x = -ΔMₑ. -/
theorem charged_temperature {H B : ℝ} {y dm G : ℝ → ℝ} {g : ℝ}
    (c : ℝ) (hH : 0 < H) (hy : FoldBranch (-1) H B 1 y)
    (hG : Tendsto G (𝓝[>] 0) (𝓝 g))
    (hd : ∀ᶠ x in 𝓝[>] 0, dm x = H * y x + G x * y x ^ 2) :
    (fun x => hawkingTemp (c * dm x) - c / (4 * π) * √(-2 * H * (-x)))
      =O[𝓝[>] 0] (fun x : ℝ => x) := by
  refine ((outer_temperature one_pos hH hy hG hd).const_mul_left c).congr'
    (Eventually.of_forall fun x => ?_) .rfl
  dsimp only
  rw [show -2 * H * -x = 2 * 1 * H * x by ring, sqrt_mul (by positivity)]
  unfold hawkingTemp tempCoeff
  ring

/-! ## Endpoint integrability (C.19) -/

/-- In the variable x = Ec - E, the first law reads
1 = T S' + Φ Qem'. -/
theorem first_law_integrand {T Φ q' S' : ℝ} (hT : T ≠ 0)
    (h : T * S' + Φ * q' = 1) : (1 - Φ * q') / T = S' :=
  (div_eq_iff hT).mpr (by linarith)

/-- Pull back a regular entropy function of (x, x^(n/2)) to the channel.
The derivative of its second argument supplies the singular power. -/
theorem channel_derivative {S : ℝ → ℝ → ℝ} {x p U V : ℝ} (hx : 0 < x)
    (h : HasPartials S x (x ^ p) U V) :
    HasDerivAt (fun t : ℝ => S t (t ^ p)) (U + V * p * x ^ (p - 1)) x := by
  unfold HasPartials at h
  have he := h.comp_hasDerivAt (f := fun t => (t, t ^ p)) x
    ((hasDerivAt_id' x).prod (Real.hasDerivAt_rpow_const (Or.inl hx.ne')))
  simpa [Function.comp_def, Function.uncurry, smul_eq_mul, mul_assoc] using he

theorem integrable_charged_power {δ : ℝ} (hδ : 0 < δ) {n : ℕ} (hn : 1 ≤ n) :
    IntegrableOn (fun x : ℝ => x ^ ((n : ℝ) / 2 - 1)) (Ioo 0 δ) := by
  rw [intervalIntegral.integrableOn_Ioo_rpow_iff hδ]
  have hp : (1 : ℝ) ≤ n := by exact_mod_cast hn
  linarith

theorem integrable_bare_iff {δ : ℝ} (hδ : 0 < δ) (n : ℕ) :
    IntegrableOn (fun x : ℝ => x ^ (-(n : ℝ) / 2)) (Ioo 0 δ) ↔ n < 2 := by
  rw [intervalIntegral.integrableOn_Ioo_rpow_iff hδ]
  have he : (n : ℝ) < 2 ↔ n < 2 := by norm_cast
  rw [← he]
  constructor <;> intro h <;> linarith

theorem bare_diverges {δ : ℝ} (hδ : 0 < δ) {n : ℕ} (hn : 2 ≤ n) :
    ¬ IntegrableOn (fun x : ℝ => x ^ (-(n : ℝ) / 2)) (Ioo 0 δ) := by
  rw [integrable_bare_iff hδ]
  exact not_lt_of_ge hn

theorem integrable_full {δ C D : ℝ} (hδ : 0 < δ) {n : ℕ} (hn : 1 ≤ n)
    {g : ℝ → ℝ} (hg : ContinuousOn g (Ioo 0 δ))
    (bound : ∀ x ∈ Ioo (0 : ℝ) δ, ‖g x‖ ≤ C + D * x ^ ((n : ℝ) / 2 - 1)) :
    IntegrableOn g (Ioo 0 δ) := by
  have ho : IntegrableOn (fun _ : ℝ => C) (Ioo 0 δ) :=
    integrableOn_const.mpr (Or.inr measure_Ioo_lt_top)
  apply (ho.add ((integrable_charged_power hδ hn).const_mul D)).mono'
    (hg.aestronglyMeasurable measurableSet_Ioo)
  exact (ae_restrict_mem measurableSet_Ioo).mono bound

/-- The local Big O estimate alone suffices on a sufficiently short interval,
provided the full integrand is continuous away from zero. -/
theorem integrable_of_endpoint_estimate {n : ℕ} (hn : 1 ≤ n) {g u v : ℝ → ℝ}
    {d : ℝ} (hd : 0 < d) (hg : ContinuousOn g (Ioo 0 d))
    (he : ∀ᶠ x in 𝓝[>] 0, g x = u x + v x)
    (hu : u =O[𝓝[>] 0] (fun _ => (1 : ℝ)))
    (hv : v =O[𝓝[>] 0] (fun x : ℝ => x ^ ((n : ℝ) / 2 - 1))) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ d ∧ IntegrableOn g (Ioo 0 δ) := by
  obtain ⟨C, hC⟩ := isBigO_iff.mp hu
  obtain ⟨D, hD⟩ := isBigO_iff.mp hv
  obtain ⟨b, hb, H⟩ := (nhdsGT_basis 0).mem_iff.mp (he.and (hC.and hD))
  have hp := lt_min hd hb
  refine ⟨_, hp, min_le_left _ _, integrable_full (C := C) (D := D) hp hn
    (hg.mono (Ioo_subset_Ioo_right (min_le_left _ _))) ?_⟩
  intro x hx
  obtain ⟨h, h₁, h₂⟩ := H (show x ∈ Ioo 0 b from ⟨hx.1, lt_of_lt_of_le hx.2 (min_le_right _ _)⟩)
  simp only [norm_one, mul_one] at h₁
  rw [Real.norm_eq_abs (x ^ ((n : ℝ) / 2 - 1)), abs_of_nonneg (rpow_nonneg hx.1.le _)] at h₂
  rw [h]
  exact (norm_add_le _ _).trans (add_le_add h₁ h₂)

/-- C.19 applied directly to the first-law quotient. S represents the
regular entropy in the two arguments (x, x^(n/2)). Its two partials
along the channel have finite limits. -/
theorem charged_action_integrable {n : ℕ} (hn : 1 ≤ n) {d : ℝ} (hd : 0 < d)
    {S : ℝ → ℝ → ℝ} {T Φ q' U V : ℝ → ℝ} {u v : ℝ}
    (hU : Tendsto U (𝓝[>] 0) (𝓝 u)) (hV : Tendsto V (𝓝[>] 0) (𝓝 v))
    (hS : ∀ᶠ x in 𝓝[>] 0, HasPartials S x (x ^ ((n : ℝ) / 2)) (U x) (V x))
    (hlaw : ∀ᶠ x in 𝓝[>] 0, T x ≠ 0 ∧
      T x * deriv (fun t => S t (t ^ ((n : ℝ) / 2))) x + Φ x * q' x = 1)
    (hg : ContinuousOn (fun x => (1 - Φ x * q' x) / T x) (Ioo 0 d)) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ d ∧
      IntegrableOn (fun x => (1 - Φ x * q' x) / T x) (Ioo 0 δ) := by
  let p := (n : ℝ) / 2
  refine integrable_of_endpoint_estimate (u := U) (v := fun x => V x * p * x ^ (p - 1))
    hn hd hg ?_ (hU.isBigO_one ℝ) (bounded_factor (hV.mul_const p) (Eventually.of_forall fun _ => rfl))
  filter_upwards [hS, hlaw, self_mem_nhdsWithin] with x hx hl hp
  exact (first_law_integrand hl.1 hl.2).trans (channel_derivative hp hx).deriv

/-! ## Why the strict curvature hypothesis in (3.16) matters -/

def quartic (re r : ℝ) := (r - re) ^ 4

theorem quartic_minimum (re : ℝ) :
    quartic re re = 0 ∧ (∀ r ≠ re, quartic re re < quartic re r) ∧
    IsLocalMin (quartic re) re ∧ deriv (quartic re) re = 0 ∧
    deriv (deriv (quartic re)) re = 0 := by
  have hd : deriv (quartic re) = fun r => 4 * (r - re) ^ 3 := by
    funext r
    apply HasDerivAt.deriv
    exact (((hasDerivAt_id' r).sub_const re).pow 4).congr_deriv (by norm_num)
  refine ⟨by simp [quartic], ?_, ?_, by simp [hd], ?_⟩
  · intro r hr
    simp only [quartic, sub_self, zero_pow (by decide : 4 ≠ 0)]
    exact lt_of_le_of_ne (by positivity) (pow_ne_zero _ (sub_ne_zero.mpr hr)).symm
  · exact Eventually.of_forall fun r => by simp [quartic]; positivity
  · rw [hd]
    simp

theorem quartic_coalescence (re : ℝ) {x : ℝ} (hx : 0 < x) :
    let R := re + x ^ (1 / 4 : ℝ)
    re < R ∧ quartic re R - x = 0 ∧ ∀ r, quartic re r - x = 0 → r ≤ R := by
  have he : (x ^ (1 / 4 : ℝ)) ^ 4 = x := by
    simpa [one_div] using rpow_inv_natCast_pow hx.le (by decide : (4 : ℕ) ≠ 0)
  have hp : 0 < x ^ (1 / 4 : ℝ) := rpow_pos_of_pos hx _
  refine ⟨lt_add_of_pos_right _ hp, by simp only [quartic, add_sub_cancel_left, he, sub_self], ?_⟩
  intro r hr
  by_contra! h
  have hlt : x ^ (1 / 4 : ℝ) < r - re := by linarith
  have hpow := pow_lt_pow_left₀ hlt hp.le (by decide : (4 : ℕ) ≠ 0)
  unfold quartic at hr
  linarith

theorem quartic_not_square_root :
    ¬ (fun x : ℝ => x ^ (1 / 4 : ℝ)) =O[𝓝[>] 0] Real.sqrt := by
  intro h
  obtain ⟨C, hC⟩ := isBigO_iff.mp h
  have ht : Tendsto (fun x : ℝ => x ^ (1 / 4 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun x : ℝ => x ^ (1 / 4 : ℝ)) :=
      continuous_id.rpow_const (fun _ => Or.inr (by norm_num))
    simpa using (hc.continuousWithinAt (s := Ioi 0) (x := 0)).tendsto
  have hsmall := (ht.const_mul C).eventually_lt_const (show C * 0 < 1 by simp)
  obtain ⟨x, hx, h₁, h₂⟩ := ((self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] 0) |>
    Filter.Eventually.and (p := fun x => x ∈ Ioi 0) <| hC.and hsmall).exists
  have hp : 0 < x ^ (1 / 4 : ℝ) := rpow_pos_of_pos hx _
  have he : √x = (x ^ (1 / 4 : ℝ)) ^ 2 := by
    rw [sqrt_eq_rpow, ← rpow_mul_natCast (le_of_lt hx)]
    norm_num
  rw [Real.norm_eq_abs, abs_of_pos hp, Real.norm_eq_abs, abs_of_nonneg (sqrt_nonneg _), he] at h₁
  nlinarith [mul_lt_mul_of_pos_right h₂ hp]

end

end HorizonKinematics.DegenerateHorizons
