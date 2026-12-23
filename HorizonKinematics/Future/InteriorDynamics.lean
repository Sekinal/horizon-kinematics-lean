import HorizonKinematics.Basic
import HorizonKinematics.NLEDBTZ
import HorizonKinematics.EmissionChannels

/-! Interior dynamics at fixed physical mass normalization, and the returning channel. -/
noncomputable section
namespace HorizonKinematics.Future.InteriorDynamics

open Real Set Filter Topology NLEDBTZ NLEDBTZParams

/-- Fixed charge and couplings, with the two real stationary branches. -/
structure Sector where
  p : NLEDBTZParams
  q : ℝ
  u : ℝ
  v : ℝ
  h : p.IsMultiHorizonSector q
  b : Branches p u v

namespace Sector
variable (s : Sector) {M x y : ℝ}

abbrev d := s.p.statRadius s.q s.u
abbrev e := s.p.statRadius s.q s.v
abbrev turn := turnRadius s.p s.q
abbrev Mi := s.p.critMass s.q s.u
abbrev Me := s.p.critMass s.q s.v
abbrev strip := Ioo s.Me s.Mi
abbrev mass := s.p.massFn s.q
abbrev slope := slopeF s.p s.q
abbrev H (r : ℝ) := s.p.κ / (2 * π) * curvature s.p s.q r
def g (r : ℝ) := s.slope r / 2

lemma realQ : s.p.IsRealSector s.q := isRealSector_of_multiHorizon s.h
lemma order : 0 < s.d ∧ s.d < s.turn ∧ s.turn < s.e :=
  stat_order s.h.1 s.b.left s.b.right s.b.below
lemma de : s.d < s.e := s.order.2.1.trans s.order.2.2
lemma ep : 0 < s.e := s.order.1.trans s.de
lemma window : s.Me < s.Mi := (critical_window s.h s.b).2
lemma md : s.mass s.d = s.Mi := stat_mass s.h.1 s.b.principal
lemma me : s.mass s.e = s.Me := stat_mass s.h.1 s.b.lower
lemma gd : s.g s.d = 0 := by unfold g slope d; rw [stat_slope s.h.1 s.b.principal, zero_div]
lemma ge : s.g s.e = 0 := by unfold g slope e; rw [stat_slope s.h.1 s.b.lower, zero_div]
lemma mono : StrictMonoOn s.mass (Icc 0 s.d) ∧ StrictAntiOn s.mass (Icc s.d s.e) ∧
    StrictMonoOn s.mass (Ici s.e) := mass_monotonicity s.realQ s.h.1 s.b

theorem metric_half (P : ℝ) (hx : 0 < x) :
    s.g x = deriv (s.p.metric P s.q) x / 2 := by rw [(metric_deriv P s.realQ hx).deriv]; rfl

def rMinus := Function.invFunOn s.mass (Icc 0 s.d)
def rZero := Function.invFunOn s.mass (Icc s.d s.e)
def rPlus := Function.invFunOn s.mass (Ici s.e)
def kMinus (M : ℝ) := s.g (s.rMinus M)
def kZero (M : ℝ) := -s.g (s.rZero M)
def kPlus (M : ℝ) := s.g (s.rPlus M)
def betaSCC (M : ℝ) := s.kPlus M / s.kZero M
def betaIn (M : ℝ) := s.kMinus M / s.kZero M

structure Roots (M : ℝ) : Prop where
  i : s.rMinus M ∈ Ioo 0 s.d
  z : s.rZero M ∈ Ioo s.d s.e
  o : s.e < s.rPlus M
  im : s.mass (s.rMinus M) = M
  zm : s.mass (s.rZero M) = M
  om : s.mass (s.rPlus M) = M

theorem roots (hM : M ∈ s.strip) : s.Roots M := by
  obtain ⟨i,z,o,hi,hi',hz,hz',ho,ei,ez,eo,_⟩ := three_roots s.h s.b hM.1 hM.2
  have I : s.rMinus M = i := ei ▸ s.mono.1.injOn.leftInvOn_invFunOn
    (show i ∈ Icc 0 s.d from ⟨hi.le,hi'.le⟩)
  have Z : s.rZero M = z := ez ▸ s.mono.2.1.injOn.leftInvOn_invFunOn
    (show z ∈ Icc s.d s.e from ⟨hz.le,hz'.le⟩)
  have O : s.rPlus M = o := eo ▸ s.mono.2.2.injOn.leftInvOn_invFunOn
    (show o ∈ Ici s.e from ho.le)
  exact ⟨I.symm ▸ And.intro hi hi', Z.symm ▸ And.intro hz hz', O.symm ▸ ho,
    I.symm ▸ ei, Z.symm ▸ ez, O.symm ▸ eo⟩

lemma signs : (∀ r ∈ Ioo 0 s.d, 0 < s.g r) ∧ (∀ r ∈ Ioo s.d s.e, s.g r < 0) ∧
    (∀ r ∈ Ioi s.e, 0 < s.g r) := by
  obtain ⟨a,b,c⟩ := derivative_signs s.realQ s.h.1 s.b
  have hp := div_pos pi_pos s.p.hκ
  refine ⟨?_,?_,?_⟩
  · intro r hr
    have h := a r hr
    rw [(mass_deriv s.realQ hr.1).deriv] at h
    exact div_pos (pos_of_mul_pos_right h hp.le) two_pos
  · intro r hr
    have h := b r hr
    rw [(mass_deriv s.realQ (s.order.1.trans hr.1)).deriv] at h
    exact div_neg_of_neg_of_pos (neg_of_mul_neg_right h hp.le) two_pos
  · intro r hr
    have h := c r hr
    rw [(mass_deriv s.realQ (s.ep.trans hr)).deriv] at h
    exact div_pos (pos_of_mul_pos_right h hp.le) two_pos

theorem positive (hM : M ∈ s.strip) : 0 < s.kMinus M ∧ 0 < s.kZero M ∧ 0 < s.kPlus M :=
  ⟨s.signs.1 _ (s.roots hM).i, neg_pos.mpr (s.signs.2.1 _ (s.roots hM).z),
    s.signs.2.2 _ (s.roots hM).o⟩

lemma Hmono : StrictMonoOn s.H (Ioi 0) := by
  have hp := div_pos s.p.hκ (mul_pos two_pos pi_pos)
  apply strictMonoOn_of_deriv_pos (convex_Ioi _)
  · exact fun r hr => ((curvature_deriv s.p s.q hr).const_mul _).continuousAt.continuousWithinAt
  rw [interior_Ioi]
  intro r hr
  rw [((curvature_deriv s.p s.q hr).const_mul (s.p.κ / (2 * π))).deriv]
  apply mul_pos hp
  rw [show 2 * √2 * s.p.κ * s.q / (s.p.γ * r^2) =
      2 * √2 * s.p.κ * (s.q / s.p.γ) / r^2 by ring]
  have := s.h.1
  have := s.p.hκ
  have : 0 < r := hr
  positivity

/-- Cauchy's mean value theorem in the mass coordinate. -/
theorem secant (hx : 0 < x) (hxy : x < y) (hm : s.mass y ≠ s.mass x)
    (hn : ∀ t ∈ Ioo x y, s.g t ≠ 0) :
    (s.g y ^ 2 - s.g x ^ 2) / (s.mass y - s.mass x) ∈ Ioo (s.H x) (s.H y) := by
  have hd (t : ℝ) (ht : 0 < t) : HasDerivAt (fun r => s.g r ^ 2)
      (s.slope t * curvature s.p s.q t / 2) t := by
    convert ((slope_deriv s.realQ ht).div_const 2).pow 2 using 1
    simp only [slope, Nat.reduceSub, pow_one, Nat.cast_ofNat]
    ring
  obtain ⟨t,ht,he⟩ := exists_ratio_hasDerivAt_eq_ratio_slope (fun r => s.g r ^ 2)
    (fun r => s.slope r * curvature s.p s.q r / 2) hxy
    (fun r hr => (hd r (hx.trans_le hr.1)).continuousAt.continuousWithinAt)
    (fun r hr => hd r (hx.trans hr.1)) s.mass (fun r => π / s.p.κ * s.slope r)
    (mass_continuous s.realQ).continuousOn (fun _ hr => mass_deriv s.realQ (hx.trans hr.1))
  have ht' := hx.trans ht.1
  have hs : s.slope t ≠ 0 := fun h => hn t ht (by rw [g,h,zero_div])
  have hk := s.p.hκ
  have hπ := pi_pos
  have eq : (s.g y ^ 2 - s.g x ^ 2) / (s.mass y - s.mass x) = s.H t := by
    apply (div_eq_iff (sub_ne_zero.mpr hm)).mpr
    unfold H
    field_simp at he ⊢
    apply mul_left_cancel₀ hs
    linear_combination -he
  rw [eq]
  exact ⟨s.Hmono hx ht' ht.1, s.Hmono ht' (hx.trans hxy) ht.2⟩


theorem split_bounds (hM : M ∈ s.strip) :
    s.kMinus M ^ 2 / (s.Mi - M) ∈ Ioo (-s.H s.d) (-s.H (s.rMinus M)) ∧
    s.kZero M ^ 2 / (s.Mi - M) ∈ Ioo (-s.H (s.rZero M)) (-s.H s.d) := by
  have r := s.roots hM
  have a := s.secant r.i.1 r.i.2 (by rw [s.md,r.im]; exact hM.2.ne')
    (fun t ht => (s.signs.1 t ⟨r.i.1.trans ht.1,ht.2⟩).ne')
  have b := s.secant s.order.1 r.z.1 (by rw [s.md,r.zm]; exact hM.2.ne)
    (fun t ht => (s.signs.2.1 t ⟨ht.1,ht.2.trans r.z.2⟩).ne)
  rw [s.md,r.im,s.gd,zero_pow (by decide : 2 ≠ 0),zero_sub,neg_div] at a
  rw [s.md,r.zm,s.gd,zero_pow (by decide : 2 ≠ 0),sub_zero,← neg_sub s.Mi M,div_neg] at b
  simp only [kMinus,kZero,neg_sq,mem_Ioo]
  exact ⟨⟨neg_lt.mp a.2,lt_neg.mp a.1⟩,⟨neg_lt.mp b.2,lt_neg.mp b.1⟩⟩

theorem coalescence_bounds (hM : M ∈ s.strip) :
    s.kZero M ^ 2 / (M - s.Me) ∈ Ioo (s.H (s.rZero M)) (s.H s.e) ∧
    s.kPlus M ^ 2 / (M - s.Me) ∈ Ioo (s.H s.e) (s.H (s.rPlus M)) := by
  have r := s.roots hM
  have a := s.secant (s.order.1.trans r.z.1) r.z.2 (by rw [s.me,r.zm]; exact hM.1.ne)
    (fun t ht => (s.signs.2.1 t ⟨r.z.1.trans ht.1,ht.2⟩).ne)
  have b := s.secant s.ep r.o (by rw [s.me,r.om]; exact hM.1.ne')
    (fun t ht => (s.signs.2.2 t ht.1).ne')
  rw [s.me,r.zm,s.ge,zero_pow (by decide : 2 ≠ 0),zero_sub,← neg_sub M s.Me,neg_div_neg_eq] at a
  rw [s.me,r.om,s.ge,zero_pow (by decide : 2 ≠ 0),sub_zero] at b
  rw [kZero,neg_sq]
  exact ⟨a,b⟩

theorem hierarchy (hM : M ∈ s.strip) :
    1 < s.betaSCC M ∧ 1 < s.betaIn M := by
  obtain ⟨i,z,o⟩ := s.positive hM
  obtain ⟨a,b⟩ := s.split_bounds hM
  obtain ⟨c,d'⟩ := s.coalescence_bounds hM
  have hi := (div_lt_div_iff_of_pos_right (sub_pos.mpr hM.2)).mp (b.2.trans a.1)
  have ho := (div_lt_div_iff_of_pos_right (sub_pos.mpr hM.1)).mp (c.2.trans d'.1)
  exact ⟨(one_lt_div z).mpr (by nlinarith), (one_lt_div z).mpr (by nlinarith)⟩

/-- The peak is attained when the middle horizon crosses the inflection radius. -/
theorem peak : s.mass s.turn ∈ s.strip ∧
    IsGreatest (s.kZero '' s.strip) (-s.g s.turn) := by
  obtain ⟨hd,dt,te⟩ := s.order
  have t : s.turn ∈ Icc s.d s.e := ⟨dt.le,te.le⟩
  have m : s.mass s.turn ∈ s.strip := by
    rw [strip,← s.me,← s.md]
    exact ⟨s.mono.2.1 t (right_mem_Icc.mpr s.de.le) te,
      s.mono.2.1 (left_mem_Icc.mpr s.de.le) t dt⟩
  have z : s.rZero (s.mass s.turn) = s.turn := s.mono.2.1.injOn.leftInvOn_invFunOn t
  refine ⟨m,⟨_,m,by rw [kZero,z]⟩,?_⟩
  rintro _ ⟨M,hM,rfl⟩
  apply neg_le_neg
  apply div_le_div_of_nonneg_right _ two_pos.le
  have hp := hd.trans (s.roots hM).z.1
  rcases le_total (s.rZero M) s.turn with h|h
  · exact (slope_decreasing s.realQ).antitoneOn ⟨hp,h⟩ ⟨hd.trans dt,le_rfl⟩ h
  · exact (slope_increasing s.realQ s.h.1).monotoneOn left_mem_Ici h h

private lemma root_limit {l : Filter ℝ} {r : ℝ → ℝ} {a b c : ℝ}
    (hl : Tendsto id l (𝓝 M)) (hs : ∀ᶠ m in l, m ∈ s.strip)
    (hi : InjOn s.mass (Icc a b)) (hc : c ∈ Icc a b) (hm : s.mass c = M)
    (hr : ∀ m ∈ s.strip, r m ∈ Icc a b ∧ s.mass (r m) = m) : Tendsto r l (𝓝 c) := by
  apply isCompact_Icc.tendsto_nhds_of_unique_mapClusterPt
    (hs.mono fun m h => (hr m h).1)
  intro t ht h
  haveI : NeBot (𝓝 t ⊓ map r l) := h
  have h₁ : Tendsto s.mass (𝓝 t ⊓ map r l) (𝓝 (s.mass t)) :=
    (mass_continuous s.realQ).continuousAt.tendsto.mono_left inf_le_left
  have h₂ : Tendsto s.mass (map r l) (𝓝 M) :=
    tendsto_map' (hl.congr' (hs.mono fun m h' => (hr m h').2.symm))
  exact hi ht hc ((tendsto_nhds_unique h₁ (h₂.mono_left inf_le_right)).trans hm.symm)

lemma endpoints :
    (s.e < s.rPlus s.Mi ∧ s.mass (s.rPlus s.Mi) = s.Mi) ∧
    (s.rMinus s.Me ∈ Ioo 0 s.d ∧ s.mass (s.rMinus s.Me) = s.Me) := by
  obtain ⟨⟨o,ho,_,eo⟩,⟨i,hi,hi',_,ei⟩⟩ := critical_horizons s.h s.b
  have a : s.mass o = s.Mi := (eo o (s.ep.trans ho)).mpr (.inr rfl)
  have b : s.mass i = s.Me := (ei i hi).mpr (.inl rfl)
  have O : s.rPlus s.Mi = o := a ▸ s.mono.2.2.injOn.leftInvOn_invFunOn
    (show o ∈ Ici s.e from ho.le)
  have I : s.rMinus s.Me = i := b ▸ s.mono.1.injOn.leftInvOn_invFunOn
    (show i ∈ Icc 0 s.d from ⟨hi.le,hi'.le⟩)
  rw [O,I]
  exact ⟨⟨ho,a⟩,⟨⟨hi,hi'⟩,b⟩⟩

lemma radius_limits {l : Filter ℝ} (hl : Tendsto id l (𝓝 M))
    (hs : ∀ᶠ m in l, m ∈ s.strip) (hM : M = s.Mi ∨ M = s.Me) :
    Tendsto s.rMinus l (𝓝 (s.rMinus M)) ∧ Tendsto s.rZero l (𝓝 (s.rZero M)) ∧
    Tendsto s.rPlus l (𝓝 (s.rPlus M)) := by
  have i : s.rMinus s.Mi = s.d := by
    rw [← s.md]; exact s.mono.1.injOn.leftInvOn_invFunOn (right_mem_Icc.mpr s.order.1.le)
  have z : s.rZero s.Mi = s.d := by
    rw [← s.md]; exact s.mono.2.1.injOn.leftInvOn_invFunOn (left_mem_Icc.mpr s.de.le)
  have z' : s.rZero s.Me = s.e := by
    rw [← s.me]; exact s.mono.2.1.injOn.leftInvOn_invFunOn (right_mem_Icc.mpr s.de.le)
  have o : s.rPlus s.Me = s.e := by
    rw [← s.me]; exact s.mono.2.2.injOn.leftInvOn_invFunOn left_mem_Ici
  obtain ⟨⟨ho,eo⟩,⟨hi,ei⟩⟩ := s.endpoints
  have a (m : ℝ) (h : m ∈ s.strip) := s.roots h
  refine ⟨s.root_limit hl hs s.mono.1.injOn ?_ ?_
    (fun m h => ⟨Ioo_subset_Icc_self (a m h).i,(a m h).im⟩),
    s.root_limit hl hs s.mono.2.1.injOn ?_ ?_
    (fun m h => ⟨Ioo_subset_Icc_self (a m h).z,(a m h).zm⟩),
    s.root_limit (b := s.rPlus s.Mi) hl hs (s.mono.2.2.injOn.mono Icc_subset_Ici_self) ?_ ?_ ?_⟩
  · rcases hM with rfl|rfl
    · rw [i]; exact right_mem_Icc.mpr s.order.1.le
    · exact Ioo_subset_Icc_self hi
  · rcases hM with rfl|rfl
    · rw [i,s.md]
    · exact ei
  · rcases hM with rfl|rfl
    · rw [z]; exact left_mem_Icc.mpr s.de.le
    · rw [z']; exact right_mem_Icc.mpr s.de.le
  · rcases hM with rfl|rfl
    · rw [z,s.md]
    · rw [z',s.me]
  · rcases hM with rfl|rfl
    · exact right_mem_Icc.mpr ho.le
    · rw [o]; exact left_mem_Icc.mpr ho.le
  · rcases hM with rfl|rfl
    · exact eo
    · rw [o,s.me]
  · intro m h
    have r := a m h
    refine ⟨⟨r.o.le,?_⟩,r.om⟩
    exact ((s.mono.2.2.lt_iff_lt r.o.le ho.le).mp (by rw [r.om,eo]; exact h.2)).le


private lemma Hlim {l : Filter ℝ} {r : ℝ → ℝ} (hx : 0 < x) (hr : Tendsto r l (𝓝 x)) :
    Tendsto (fun m => s.H (r m)) l (𝓝 (s.H x)) :=
  ((curvature_deriv s.p s.q hx).const_mul _).continuousAt.tendsto.comp hr

private lemma glim {l : Filter ℝ} {r : ℝ → ℝ} (hx : 0 < x) (hr : Tendsto r l (𝓝 x)) :
    Tendsto (fun m => s.g (r m)) l (𝓝 (s.g x)) :=
  ((slope_deriv s.realQ hx).div_const 2).continuousAt.tendsto.comp hr

/-- The first member is the other merging horizon, the second is Cauchy. -/
structure Fold (l : Filter ℝ) (k gap : ℝ → ℝ) (A : ℝ) : Prop where
  coeff : 0 < A
  first : Tendsto (fun m => k m / √(gap m)) l (𝓝 √A)
  middle : Tendsto (fun m => s.kZero m / √(gap m)) l (𝓝 √A)
  first_zero : Tendsto k l (𝓝 0)
  middle_zero : Tendsto s.kZero l (𝓝[>] 0)
  rate : Asymptotics.IsBigO l s.kZero (fun m => √(gap m))
  ratio : Tendsto (fun m => k m / s.kZero m) l (𝓝 1)

private lemma fold_limit {l : Filter ℝ} {k gap : ℝ → ℝ} {A : ℝ} (hA : 0 < A)
    (hp : ∀ᶠ m in l, 0 < k m ∧ 0 < s.kZero m ∧ 0 < gap m)
    (hk : Tendsto k l (𝓝 0)) (hz : Tendsto s.kZero l (𝓝 0))
    (ha : Tendsto (fun m => k m ^ 2 / gap m) l (𝓝 A))
    (hb : Tendsto (fun m => s.kZero m ^ 2 / gap m) l (𝓝 A)) : s.Fold l k gap A := by
  have a : Tendsto (fun m => k m / √(gap m)) l (𝓝 √A) := by
    apply ha.sqrt.congr'
    filter_upwards [hp] with m h
    rw [sqrt_div (sq_nonneg _),sqrt_sq h.1.le]
  have b : Tendsto (fun m => s.kZero m / √(gap m)) l (𝓝 √A) := by
    apply hb.sqrt.congr'
    filter_upwards [hp] with m h
    rw [sqrt_div (sq_nonneg _),sqrt_sq h.2.1.le]
  refine ⟨hA,a,b,hk,tendsto_nhdsWithin_iff.mpr ⟨hz,hp.mono fun _ h => h.2.1⟩,
    Asymptotics.isBigO_of_div_tendsto_nhds ?_ _ b,?_⟩
  · filter_upwards [hp] with m h using fun e => ((sqrt_pos.mpr h.2.2).ne' e).elim
  · have t := a.div b (sqrt_pos.mpr hA).ne'
    rw [div_self (sqrt_pos.mpr hA).ne'] at t
    apply t.congr'
    filter_upwards [hp] with m h
    exact div_div_div_cancel_right₀ (sqrt_pos.mpr h.2.2).ne' _ _

theorem splitting :
    s.Fold (𝓝[<] s.Mi) s.kMinus (fun m => s.Mi - m) (-s.H s.d) ∧
    0 < s.kPlus s.Mi ∧ Tendsto s.kPlus (𝓝[<] s.Mi) (𝓝 (s.kPlus s.Mi)) ∧
    Tendsto s.betaSCC (𝓝[<] s.Mi) atTop := by
  have hs : ∀ᶠ m in 𝓝[<] s.Mi, m ∈ s.strip := Ioo_mem_nhdsLT s.window
  obtain ⟨i,z,o⟩ := s.radius_limits (tendsto_id.mono_left nhdsWithin_le_nhds) hs (.inl rfl)
  have hi : s.rMinus s.Mi = s.d := by
    rw [← s.md]; exact s.mono.1.injOn.leftInvOn_invFunOn (right_mem_Icc.mpr s.order.1.le)
  have hz : s.rZero s.Mi = s.d := by
    rw [← s.md]; exact s.mono.2.1.injOn.leftInvOn_invFunOn (left_mem_Icc.mpr s.de.le)
  rw [hi] at i
  rw [hz] at z
  have hd := s.order.1
  have ho := s.endpoints.1.1
  have pos : 0 < s.kPlus s.Mi := s.signs.2.2 _ ho
  have lim : Tendsto s.kPlus (𝓝[<] s.Mi) (𝓝 (s.kPlus s.Mi)) := s.glim (s.ep.trans ho) o
  have f : s.Fold (𝓝[<] s.Mi) s.kMinus (fun m => s.Mi - m) (-s.H s.d) := by
    apply s.fold_limit (neg_pos.mpr (mul_neg_of_pos_of_neg (div_pos s.p.hκ (mul_pos two_pos pi_pos))
      (curvature_neg hd s.order.2.1)))
    · exact hs.mono fun m h => ⟨(s.positive h).1,(s.positive h).2.1,sub_pos.mpr h.2⟩
    · simpa only [s.gd] using s.glim hd i
    · simpa only [s.gd,neg_zero] using (s.glim hd z).neg
    · exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (s.Hlim hd i).neg
        (hs.mono fun _ h => (s.split_bounds h).1.1.le)
        (hs.mono fun _ h => (s.split_bounds h).1.2.le)
    · exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (s.Hlim hd z).neg tendsto_const_nhds
        (hs.mono fun _ h => (s.split_bounds h).2.1.le)
        (hs.mono fun _ h => (s.split_bounds h).2.2.le)
  exact ⟨f,pos,lim,by simpa only [betaSCC,div_eq_mul_inv,Pi.inv_apply] using lim.mul_atTop pos f.middle_zero.inv_tendsto_nhdsGT_zero⟩

theorem coalescence :
    s.Fold (𝓝[>] s.Me) s.kPlus (fun m => m - s.Me) (s.H s.e) ∧
    0 < s.kMinus s.Me ∧ Tendsto s.kMinus (𝓝[>] s.Me) (𝓝 (s.kMinus s.Me)) ∧
    Tendsto s.betaIn (𝓝[>] s.Me) atTop := by
  have hs : ∀ᶠ m in 𝓝[>] s.Me, m ∈ s.strip := Ioo_mem_nhdsGT s.window
  obtain ⟨i,z,o⟩ := s.radius_limits (tendsto_id.mono_left nhdsWithin_le_nhds) hs (.inr rfl)
  have ho : s.rPlus s.Me = s.e := by
    rw [← s.me]; exact s.mono.2.2.injOn.leftInvOn_invFunOn left_mem_Ici
  have hz : s.rZero s.Me = s.e := by
    rw [← s.me]; exact s.mono.2.1.injOn.leftInvOn_invFunOn (right_mem_Icc.mpr s.de.le)
  rw [ho] at o
  rw [hz] at z
  have he := s.ep
  have hi := s.endpoints.2.1
  have pos : 0 < s.kMinus s.Me := s.signs.1 _ hi
  have lim : Tendsto s.kMinus (𝓝[>] s.Me) (𝓝 (s.kMinus s.Me)) := s.glim hi.1 i
  have f : s.Fold (𝓝[>] s.Me) s.kPlus (fun m => m - s.Me) (s.H s.e) := by
    apply s.fold_limit (mul_pos (div_pos s.p.hκ (mul_pos two_pos pi_pos))
      (curvature_pos he s.order.2.2))
    · exact hs.mono fun m h => ⟨(s.positive h).2.2,(s.positive h).2.1,sub_pos.mpr h.1⟩
    · simpa only [s.ge] using s.glim he o
    · simpa only [s.ge,neg_zero] using (s.glim he z).neg
    · exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (s.Hlim he o)
        (hs.mono fun _ h => (s.coalescence_bounds h).2.1.le)
        (hs.mono fun _ h => (s.coalescence_bounds h).2.2.le)
    · exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (s.Hlim he z) tendsto_const_nhds
        (hs.mono fun _ h => (s.coalescence_bounds h).1.1.le)
        (hs.mono fun _ h => (s.coalescence_bounds h).1.2.le)
  exact ⟨f,pos,lim,by simpa only [betaIn,div_eq_mul_inv,Pi.inv_apply] using lim.mul_atTop pos f.middle_zero.inv_tendsto_nhdsGT_zero⟩


/-- As mass increases the outer ratio increases strictly. Evaporation reverses this order. -/
theorem betaSCC_strictMono : StrictMonoOn s.betaSCC s.strip := by
  intro a ha b hb hab
  have A := s.roots ha
  have B := s.roots hb
  have ho := (s.mono.2.2.lt_iff_lt A.o.le B.o.le).mp (by rw [A.om,B.om]; exact hab)
  have hz : s.rZero b < s.rZero a := by
    by_contra! h
    have t := s.mono.2.1.antitoneOn (Ioo_subset_Icc_self A.z) (Ioo_subset_Icc_self B.z) h
    rw [A.zm,B.zm] at t
    exact not_le.mpr hab t
  have o := s.secant (s.ep.trans A.o) ho (by rw [A.om,B.om]; exact hab.ne')
    (fun t ht => (s.signs.2.2 t (A.o.trans ht.1)).ne')
  have z := s.secant (s.order.1.trans B.z.1) hz (by rw [A.zm,B.zm]; exact hab.ne)
    (fun t ht => (s.signs.2.1 t ⟨B.z.1.trans ht.1,ht.2.trans A.z.2⟩).ne)
  rw [A.om,B.om] at o
  rw [A.zm,B.zm,← neg_sub b a,← neg_sub (s.g (s.rZero b) ^ 2),neg_div_neg_eq] at z
  obtain ⟨z₀,o₀⟩ := s.coalescence_bounds ha
  have io : s.kPlus a ^ 2 / (a - s.Me) <
      (s.kPlus b ^ 2 - s.kPlus a ^ 2) / (b-a) := o₀.2.trans o.1
  have iz : (s.kZero b ^ 2 - s.kZero a ^ 2) / (b-a) < s.kZero a ^ 2 / (a-s.Me) := by
    simp only [kZero,neg_sq] at z₀ ⊢
    exact z.2.trans z₀.1
  have da := sub_pos.mpr ha.1
  have db := sub_pos.mpr hb.1
  have ab := sub_pos.mpr hab
  have up : s.kPlus a ^ 2 / (a-s.Me) < s.kPlus b ^ 2 / (b-s.Me) := by
    rw [div_lt_div_iff₀ da db]
    linarith only [(div_lt_div_iff₀ da ab).mp io]
  have down : s.kZero b ^ 2 / (b-s.Me) < s.kZero a ^ 2 / (a-s.Me) := by
    rw [div_lt_div_iff₀ db da]
    linarith only [(div_lt_div_iff₀ ab da).mp iz]
  obtain ⟨_,za,oa⟩ := s.positive ha
  obtain ⟨_,zb,ob⟩ := s.positive hb
  have t := div_lt_div₀ up down.le (by positivity) (by positivity)
  rw [div_div_div_cancel_right₀ da.ne',div_div_div_cancel_right₀ db.ne',
    ← div_pow,← div_pow] at t
  unfold betaSCC
  exact lt_of_pow_lt_pow_left₀ 2 (by positivity) t

end Sector


/-! ### Prescribed flux model in advanced time -/

def betaQNM (α k : ℝ) := α / k

theorem qnm_threshold {k : ℝ} (hk : 0 < k) (α : ℝ) :
    (betaQNM α k < 1 ↔ α < k) ∧ (1 < betaQNM α k ↔ k < α) :=
  ⟨div_lt_one hk,one_lt_div hk⟩

def interior (m C k α v : ℝ) :=
  if k = α then m + C * v
  else m + C / (2 * (k - α)) * (exp (2 * (k - α) * v) - 1)

theorem flux (C k α v : ℝ) :
    C * exp (-2 * α * v) * exp (2 * k * v) = C * exp (2 * (k - α) * v) := by
  rw [mul_assoc,← exp_add]
  ring_nf

theorem initial (m C k α : ℝ) : interior m C k α 0 = m := by simp [interior]

theorem interior_deriv (m C k α v : ℝ) :
    HasDerivAt (interior m C k α) (C * exp (2 * (k - α) * v)) v := by
  unfold interior
  by_cases h : k = α
  · subst α
    simpa using ((hasDerivAt_id' v).const_mul C).const_add m
  · have hd := (((((hasDerivAt_id' v).const_mul (2 * (k-α))).exp).sub_const 1).const_mul
      (C / (2 * (k-α)))).const_add m
    simp only [if_neg h]
    convert hd using 1
    have := sub_ne_zero.mpr h
    field_simp
    ring

variable {C k α : ℝ}

theorem inflation (m : ℝ) (hC : 0 < C) (h : α < k) :
    Tendsto (interior m C k α) atTop atTop := by
  have hp := mul_pos two_pos (sub_pos.mpr h)
  have ht : Tendsto (fun v => exp (2 * (k-α) * v)) atTop atTop :=
    tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hp)
  unfold interior
  simp only [if_neg h.ne']
  exact tendsto_atTop_add_const_left _ _ ((tendsto_atTop_add_const_right _ (-1) ht).const_mul_atTop
    (div_pos hC hp))

theorem marginal (m k : ℝ) (hC : 0 < C) :
    (∀ v, interior m C k k v = m + C * v) ∧ Tendsto (interior m C k k) atTop atTop := by
  unfold interior
  simp only [if_true]
  exact ⟨fun _ => trivial, tendsto_atTop_add_const_left _ m (tendsto_id.const_mul_atTop hC)⟩

theorem saturation (m C : ℝ) (h : k < α) :
    Tendsto (interior m C k α) atTop (𝓝 (m + C / (2 * (α-k)))) := by
  have ht : Tendsto (fun v => exp (2 * (k-α) * v)) atTop (𝓝 0) :=
    tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith : 2 * (k-α) < 0))
  unfold interior
  simp only [if_neg h.ne]
  convert ((ht.sub_const 1).const_mul (C / (2 * (k-α)))).const_add m using 2
  rw [← neg_sub k α, mul_neg,div_neg]
  ring

theorem corners (s : Sector) (ha : 0 < α) (m C : ℝ) :
    let quiet := fun M => s.kZero M < α ∧ Tendsto (interior m C (s.kZero M) α)
      atTop (𝓝 (m + C / (2 * (α - s.kZero M))))
    (∀ᶠ M in 𝓝[<] s.Mi, quiet M) ∧ (∀ᶠ M in 𝓝[>] s.Me, quiet M) := by
  have aux {l : Filter ℝ} (h : Tendsto s.kZero l (𝓝[>] 0)) :=
    ((tendsto_nhdsWithin_iff.mp h).1.eventually (gt_mem_nhds ha)).mono
      (fun _ he => And.intro he (saturation m C he))
  exact ⟨aux s.splitting.1.middle_zero,aux s.coalescence.1.middle_zero⟩

theorem active_iff (s : Sector) :
    (∃ M ∈ s.strip, α < s.kZero M) ↔ α < -s.g s.turn := by
  obtain ⟨_,⟨M,hM,e⟩,bound⟩ := s.peak
  exact ⟨fun ⟨m,hm,h⟩ => h.trans_le (bound ⟨m,hm,rfl⟩),
    fun h => ⟨M,hM,h.trans_eq e.symm⟩⟩


/-! ### Local tortoise primitives and their inverses -/

def simpleStar (k d r : ℝ) := -(1 / (2*k)) * log (d-r)
def doubleStar (A d r : ℝ) := (-2/A) * (r-d)⁻¹

variable {A d r : ℝ}

theorem simple_deriv (hk : 0 < k) (hr : r < d) :
    HasDerivAt (simpleStar k d) (1 / (2*k*(d-r))) r := by
  have hn := sub_pos.mpr hr
  convert ((((hasDerivAt_id' r).const_sub d).log hn.ne').const_mul (-(1/(2*k)))) using 1
  field_simp

theorem simple_peeling (hk : 0 < k) (hr : r < d) :
    d-r = exp (-2*k*simpleStar k d r) := by
  rw [show -2*k*simpleStar k d r = log (d-r) by unfold simpleStar; field_simp,
    exp_log (sub_pos.mpr hr)]

theorem simple_diverges (hk : 0 < k) (d : ℝ) :
    Tendsto (simpleStar k d) (𝓝[<] d) atTop := by
  have ht : Tendsto (fun r => d-r) (𝓝[<] d) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨by simpa using (tendsto_id.mono_left (nhdsWithin_le_nhds (s := Iio d)
      (a := d))).const_sub d, by filter_upwards [self_mem_nhdsWithin] with x hx using sub_pos.mpr (show x < d from hx)⟩
  exact (tendsto_log_nhdsWithin_zero_right.comp ht).const_mul_atBot_of_neg
    (neg_neg_of_pos (by positivity : 0 < 1 / (2*k)))

theorem double_deriv (A : ℝ) (hr : r ≠ d) :
    HasDerivAt (doubleStar A d) (1 / (A / 2 * (r-d)^2)) r := by
  have hn := sub_ne_zero.mpr hr
  convert ((((hasDerivAt_id' r).sub_const d).inv hn).const_mul (-2/A)) using 1
  field_simp

theorem double_peeling (hA : A < 0) (hr : r ≠ d) :
    |r-d| = 2 / (|A| * |doubleStar A d r|) := by
  have hn := sub_ne_zero.mpr hr
  have ha := hA.ne
  rw [doubleStar,abs_mul,abs_div,abs_neg,abs_of_pos (two_pos : (0 : ℝ) < 2),abs_inv]
  field_simp
  ring

theorem double_diverges (hA : A < 0) (d : ℝ) :
    Tendsto (doubleStar A d) (𝓝[>] d) atTop := by
  have ht : Tendsto (fun r => r-d) (𝓝[>] d) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨by simpa using (tendsto_id.mono_left (nhdsWithin_le_nhds (s := Ioi d)
      (a := d))).sub_const d, by filter_upwards [self_mem_nhdsWithin] with x hx using sub_pos.mpr (show d < x from hx)⟩
  exact ht.inv_tendsto_nhdsGT_zero.const_mul_atTop (div_pos_of_neg_of_neg (by norm_num) hA)

open MeasureTheory in
theorem simple_integral {a b : ℝ} (hk : 0 < k) (hab : a ≤ b) (hb : b < d) :
    (∫ r in a..b, 1 / (2*k*(d-r))) = simpleStar k d b - simpleStar k d a := by
  have h (r : ℝ) (hr : r ∈ uIcc a b) := (mem_Icc.mp (uIcc_of_le hab ▸ hr)).2.trans_lt hb
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r hr => simple_deriv hk (h r hr))
  apply ContinuousOn.intervalIntegrable
  exact continuousOn_const.div (by fun_prop) fun r hr =>
    mul_ne_zero (by positivity) (sub_ne_zero.mpr (h r hr).ne')

open MeasureTheory in
theorem double_integral {a b : ℝ} (hA : A < 0) (ha : d < a) (hab : a ≤ b) :
    (∫ r in a..b, 1 / (A / 2 * (r-d)^2)) = doubleStar A d b - doubleStar A d a := by
  have h (r : ℝ) (hr : r ∈ uIcc a b) := ha.trans_le (mem_Icc.mp (uIcc_of_le hab ▸ hr)).1
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r hr => double_deriv A (h r hr).ne')
  apply ContinuousOn.intervalIntegrable
  exact continuousOn_const.div (by fun_prop) fun r hr =>
    mul_ne_zero (div_ne_zero hA.ne two_ne_zero) (pow_ne_zero _ (sub_ne_zero.mpr (h r hr).ne'))

/-- Local ray coordinate U = r along a fixed advanced null ray, dr/du = -f/2. -/
def effective (J : ℝ → ℝ) (u : ℝ) := -deriv (fun t => log |J t|) u

theorem effective_ray {f R : ℝ → ℝ} {u D : ℝ}
    (hr : HasDerivAt R (-(f (R u))/2) u) (hf : HasDerivAt f D (R u))
    (hn : f (R u) ≠ 0) :
    effective (fun t => -2 / f (R t)) u = -D/2 := by
  have hj := (hasDerivAt_const u (-2 : ℝ)).div (hf.comp u hr) hn
  have hd := hj.log (div_ne_zero (by norm_num) hn)
  simp only [effective,log_abs]
  rw [show (fun t => log (-2 / f (R t))) =
    (fun t => log (-2 / (f ∘ R) t)) from rfl,hd.deriv]
  simp only [Function.comp_apply]
  field_simp
  ring

theorem effective_limit {f R : ℝ → ℝ} {l : Filter ℝ}
    (hR : Tendsto R l (𝓝 d)) (hd : HasDerivAt f 0 d)
    (hc : ContinuousAt (deriv f) d)
    (hr : ∀ᶠ u in l, HasDerivAt R (-(f (R u))/2) u ∧ DifferentiableAt ℝ f (R u) ∧
      f (R u) ≠ 0) :
    Tendsto (effective (fun t => -2 / f (R t))) l (𝓝 0) := by
  have h := (hc.tendsto.comp hR).neg.div_const 2
  rw [hd.deriv,neg_zero,zero_div] at h
  exact h.congr' (hr.mono fun _ a => (effective_ray a.1 a.2.1.hasDerivAt a.2.2).symm)

/-- Local geometric contribution to a reduced stress diagnostic. No quantum
state term, angular factor or overall normalization is included. -/
def stress (f g h : ℝ → ℝ) (r : ℝ) := (2*f r*h r - g r^2)/f r^2

/-- Exact pole residue for a smooth double zero. Differentiating the
numerator cancels both first-derivative terms, leaving 2 f f'''. -/
theorem stress_residue {f g h j : ℝ → ℝ} (hf : f d = 0) (hg : g d = 0)
    (hh : h d ≠ 0) (hj : ContinuousAt j d)
    (hd : ∀ᶠ r in 𝓝 d, HasDerivAt f (g r) r ∧ HasDerivAt g (h r) r ∧ HasDerivAt h (j r) r) :
    Tendsto (fun r => (r-d) * stress f g h r) (𝓝[≠] d) (𝓝 (4*j d/(3*h d))) := by
  obtain ⟨df,dg,dh⟩ := hd.self_of_nhds
  have hs : Tendsto (fun r => g r / (r-d)) (𝓝[≠] d) (𝓝 (h d)) := by
    simpa only [funext (slope_def_field g d),hg,sub_zero] using
      (hasDerivAt_iff_tendsto_slope.mp dg)
  have hn : ∀ᶠ r in 𝓝[≠] d, r-d ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin] with r hr using sub_ne_zero.mpr hr
  have ht : Tendsto (fun r => r-d) (𝓝[≠] d) (𝓝 0) := by
    simpa using (tendsto_id.mono_left (nhdsWithin_le_nhds (a := d) (s := {d}ᶜ))).sub_const d
  have hd' := eventually_nhdsWithin_of_eventually_nhds (s := {d}ᶜ) hd
  have hf' : Tendsto (fun r => f r / (r-d)^2) (𝓝[≠] d) (𝓝 (h d/2)) := by
    apply HasDerivAt.lhopital_zero_nhds' (f' := g) (g' := fun r => 2*(r-d))
      (hd'.mono fun _ a => a.1)
    · exact Eventually.of_forall fun r => by
        simpa using ((hasDerivAt_id' r).sub_const d).pow 2
    · exact hn.mono fun _ a => mul_ne_zero two_ne_zero a
    · simpa only [hf] using df.continuousAt.continuousWithinAt
        (s := {d}ᶜ) |>.tendsto
    · simpa using ht.pow 2
    · exact (hs.div_const 2).congr fun r => by simp only [div_eq_mul_inv,mul_inv_rev]; ring
  let N := fun r => 2*f r*h r - g r^2
  have hN : Tendsto (fun r => N r / (r-d)^3) (𝓝[≠] d) (𝓝 (2*(h d/2)*j d/3)) := by
    apply HasDerivAt.lhopital_zero_nhds' (f' := fun r => 2*f r*j r) (g' := fun r => 3*(r-d)^2)
    · filter_upwards [hd'] with r hr
      convert ((hr.1.const_mul 2).mul hr.2.2).sub (hr.2.1.pow 2) using 1
      ring
    · exact Eventually.of_forall fun r => by
        simpa using ((hasDerivAt_id' r).sub_const d).pow 3
    · exact hn.mono fun r a => by dsimp; positivity
    · have hc : ContinuousAt N d := ((continuousAt_const.mul df.continuousAt).mul
        dh.continuousAt).sub (dg.continuousAt.pow 2)
      simpa only [N,hf,hg,mul_zero,zero_mul,zero_pow (by decide : 2 ≠ 0),sub_zero] using
        (tendsto_nhdsWithin_of_tendsto_nhds (s := {d}ᶜ) hc.tendsto)
    · simpa using ht.pow 3
    · exact (((hf'.const_mul 2).mul (tendsto_nhdsWithin_of_tendsto_nhds hj.tendsto)).div_const
        3).congr fun r => by simp only [div_eq_mul_inv,mul_inv_rev]; ring
  have hp := hN.div (hf'.pow 2) (by positivity)
  rw [show 2*(h d/2)*j d/3 / (h d/2)^2 = 4*j d/(3*h d) by field_simp; ring] at hp
  apply hp.congr'
  filter_upwards [hn] with r hr
  dsimp only [N,stress,Pi.div_apply]
  by_cases hfr : f r = 0
  · simp [hfr]
  field_simp
  ring

def Sector.innerMetric (s : Sector) := s.p.metric (s.p.κ/π*s.Mi) s.q
def Sector.third (s : Sector) (r : ℝ) := 2 * √2 * s.p.κ * s.q / (s.p.γ * r^2)

theorem Sector.inner_stress (s : Sector) :
    Tendsto (fun r => |stress s.innerMetric s.slope (curvature s.p s.q) r|) (𝓝[≠] s.d) atTop := by
  have hp := s.order.1
  have ha := (curvature_neg hp s.order.2.1).ne
  have hb : s.third s.d ≠ 0 := by
    have := s.p.hκ
    have := s.p.hγ
    have := charge_ne s.realQ
    unfold third
    positivity
  have hj : ContinuousAt s.third s.d := by
    have := s.p.hγ
    unfold third
    apply ContinuousAt.div (by fun_prop) (by fun_prop)
    positivity
  have hw : s.innerMetric s.d = 0 :=
    (critical_metric s.h.1 s.h.2.1 s.b.principal s.b.right).1
  have hr := stress_residue hw (stat_slope s.h.1 s.b.principal) ha hj
    ((eventually_gt_nhds hp).mono fun r h => ⟨metric_deriv _ s.realQ h,
      slope_deriv s.realQ h,curvature_deriv _ _ h⟩)
  have hl : Tendsto (fun r : ℝ => |r-s.d|) (𝓝[≠] s.d) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨by simpa using ((tendsto_id.mono_left
      (nhdsWithin_le_nhds (a := s.d) (s := {s.d}ᶜ))).sub_const s.d).abs,?_⟩
    filter_upwards [self_mem_nhdsWithin] with r h using abs_pos.mpr (sub_ne_zero.mpr h)
  apply (hr.abs.mul_atTop (abs_pos.mpr (by positivity)) hl.inv_tendsto_nhdsGT_zero).congr'
  filter_upwards [self_mem_nhdsWithin] with r h
  have hn : r-s.d ≠ 0 := sub_ne_zero.mpr h
  rw [Pi.inv_apply,abs_mul]
  field_simp
/-! ### Returning channel, in emitted energy E with return energy R -/

def departure (R E : ℝ) := E * (1-E/R)
def profile (R E : ℝ) := √(departure R E)

variable {R E : ℝ}

theorem returning_departure {Q Mi : ℝ} (hq : Q ≠ 0) (hR : 0 < R) (hm : R < Mi)
    (he : E ∈ Icc 0 R) :
    EmissionChannels.gap Mi Mi Q (EmissionChannels.returning Q Mi R E) E = departure R E :=
  EmissionChannels.returning_gap hq hR hm he

theorem square_completion (hR : 0 < R) (E : ℝ) :
    departure R E = R/4 - (E - R/2)^2/R := by
  unfold departure
  field_simp
  ring

theorem bubble_peak (hR : 0 < R) :
    R/2 ∈ Icc (0 : ℝ) R ∧ IsGreatest (departure R '' Icc 0 R) (R/4) ∧
    ∀ E, departure R E = R/4 ↔ E = R/2 := by
  have mid : R/2 ∈ Icc (0 : ℝ) R := ⟨by linarith,by linarith⟩
  refine ⟨mid,⟨⟨_,mid,by simp [square_completion hR]⟩,?_⟩,?_⟩
  · rintro _ ⟨x,_,rfl⟩
    rw [square_completion hR]
    exact sub_le_self _ (by positivity)
  · intro x
    rw [square_completion hR,sub_eq_self,div_eq_zero_iff]
    simp [hR.ne',sub_eq_zero]

theorem profile_bound (hR : 0 < R) (he : E ∈ Icc 0 R) :
    profile R E ≤ √R / 2 := by
  apply sqrt_le_iff.mpr
  rw [div_pow,sq_sqrt hR.le]
  norm_num
  exact ⟨by positivity,(bubble_peak hR).2.1.2 ⟨E,he,rfl⟩⟩

/-- Applies to the separation coefficient and the Cauchy coefficient. -/
theorem leading_bound (hR : 0 < R) (he : E ∈ Icc 0 R) {D : ℝ} (hD : 0 ≤ D) :
    D * profile R E ≤ D * √R / 2 := by
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (profile_bound hR he) hD

theorem phase (hR : 0 < R) :
    (∫ E in (0 : ℝ)..R, √(E * (1-E/R))) = π / 8 * R ^ (3/2 : ℝ) := by
  have h (x : ℝ) : √(x*(1-x/R)) = √R / 2 * √(1 - (2/R*x + (-1))^2) := by
    rw [show x*(1-x/R) = (R/4)*(1-(2/R*x + (-1))^2) by field_simp; ring,
      sqrt_mul (by positivity),sqrt_div hR.le,show √(4 : ℝ) = 2 by rw [show (4 : ℝ) = 2^2 by norm_num, sqrt_sq two_pos.le]]
  simp_rw [h]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_add (fun x : ℝ => √(1-x^2))
      (show (2 : ℝ)/R ≠ 0 by positivity) (-1),
    mul_zero,zero_add,div_mul_cancel₀ _ hR.ne',show (2 : ℝ) + -1 = 1 by norm_num,
    integral_sqrt_one_sub_sq,smul_eq_mul,show (3/2 : ℝ) = 1+1/2 by norm_num,
    Real.rpow_add hR,Real.rpow_one,← sqrt_eq_rpow]
  field_simp
  ring


/-- At fixed couplings and branch the curvature is independent of charge. -/
theorem Sector.inner_curvature (s : Sector) :
    curvature s.p s.q s.d = 2*(s.u+1)/(s.p.ℓ^2*s.u) := by
  rw [curvature_eq _ _ s.order.1, show s.d = -s.turn * s.u from rfl]
  have ht : 0 < s.turn := turn_pos s.h.1
  have hu := s.b.right.ne
  have hl := s.p.hℓ
  change 2 * (-s.turn * s.u - s.turn) / _ = _
  field_simp
  ring

/-- In fact the leading inner coefficient bounds the exact middle gravity. -/
theorem Sector.exact_bound (s : Sector) {M : ℝ} (hm : M ∈ Icc s.Me s.Mi) :
    0 ≤ s.kZero M ∧ s.kZero M ≤ √(-s.H s.d) * √(s.Mi-M) := by
  rcases hm.1.eq_or_lt with h|he
  · subst M
    have z : s.rZero s.Me = s.e := by
      rw [← s.me]; exact s.mono.2.1.injOn.leftInvOn_invFunOn (right_mem_Icc.mpr s.de.le)
    rw [kZero,z,s.ge,neg_zero]
    exact ⟨le_rfl,by positivity⟩
  rcases hm.2.eq_or_lt with h|hi
  · subst M
    have z : s.rZero s.Mi = s.d := by
      rw [← s.md]; exact s.mono.2.1.injOn.leftInvOn_invFunOn (left_mem_Icc.mpr s.de.le)
    rw [kZero,z,s.gd,neg_zero]
    exact ⟨le_rfl,by positivity⟩
  have hp := (s.positive ⟨he,hi⟩).2.1
  have ha := s.splitting.1.coeff
  have ht := (div_lt_iff₀ (sub_pos.mpr hi)).mp (s.split_bounds ⟨he,hi⟩).2.2
  refine ⟨hp.le,?_⟩
  simpa only [sqrt_sq hp.le,sqrt_mul ha.le] using sqrt_le_sqrt ht.le

open MeasureTheory

/-- Quantitative finite-duration bound, using E' = L ≥ Lmin and a continuous
gravity history bounded by D times the energy profile. -/
theorem finite_phase {T Lmin D : ℝ} {energy L K : ℝ → ℝ}
    (hR : 0 < R) (hT : 0 ≤ T) (hL : 0 < Lmin) (hD : 0 ≤ D)
    (e0 : energy 0 = 0) (eT : energy T = R)
    (hd : ∀ t ∈ Icc 0 T, HasDerivAt energy (L t) t)
    (hc : ContinuousOn L (Icc 0 T)) (hl : ∀ t ∈ Icc 0 T, Lmin ≤ L t)
    (hk : ContinuousOn K (Icc 0 T))
    (hb : ∀ t ∈ Icc 0 T, 0 ≤ K t ∧ K t ≤ D * profile R (energy t)) :
    T ≤ R / Lmin ∧ IntervalIntegrable K volume 0 T ∧
      (∫ t in (0 : ℝ)..T, K t) ∈ Icc 0 (D/Lmin * (π/8 * R^(3/2 : ℝ))) := by
  have hu := uIcc_of_le hT
  have hd' : ∀ t ∈ uIcc 0 T, HasDerivAt energy (L t) t := hu.symm ▸ hd
  have hc' : ContinuousOn L (uIcc 0 T) := hu.symm ▸ hc
  have hk' : ContinuousOn K (uIcc 0 T) := hu.symm ▸ hk
  have hp : Continuous (profile R) := by unfold profile departure; fun_prop
  have he : ContinuousOn energy (uIcc 0 T) := fun t ht =>
    (hd' t ht).continuousAt.continuousWithinAt
  have hI := intervalIntegral.integral_eq_sub_of_hasDerivAt hd' hc'.intervalIntegrable
  have hJ := intervalIntegral.integral_comp_mul_deriv hd' hc' hp
  rw [e0,eT,sub_zero] at hI
  rw [e0,eT,show (∫ x in (0 : ℝ)..R, profile R x) = _ from phase hR] at hJ
  refine ⟨?_,hk'.intervalIntegrable,intervalIntegral.integral_nonneg hT
    (fun t ht => (hb t ht).1),?_⟩
  · have ht := intervalIntegral.integral_mono_on hT
      (intervalIntegrable_const (c := Lmin)) hc'.intervalIntegrable hl (μ := volume)
    rw [hI,intervalIntegral.integral_const,smul_eq_mul,sub_zero] at ht
    exact (le_div_iff₀ hL).mpr ht
  · rw [← hJ,← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on hT hk'.intervalIntegrable
      (continuousOn_const.mul ((hp.comp_continuousOn he).mul hc')).intervalIntegrable
    intro t ht
    apply (hb t ht).2.trans
    dsimp only [Function.comp_apply]
    have lp := hl t ht
    have pp : 0 ≤ profile R (energy t) := sqrt_nonneg _
    rw [div_mul_eq_mul_div,← mul_assoc,le_div_iff₀ hL]
    exact mul_le_mul_of_nonneg_left lp (mul_nonneg hD pp)


/-- Pointwise hypothesis for finite_phase at the actual remaining charge.
The strip condition checks survival of the middle and outer roots. -/
theorem returning_bound (s w : Sector) (hp : w.p = s.p) (hu : w.u = s.u)
    (hR : 0 < R) (hm : R < s.Mi) (he : E ∈ Icc 0 R)
    (hq : physCharge w.q = physCharge s.q -
      EmissionChannels.returning (physCharge s.q) s.Mi R E)
    (hs : w.Me ≤ s.Mi - E) :
    0 ≤ w.kZero (s.Mi - E) ∧
      w.kZero (s.Mi - E) ≤ √(-s.H s.d) * profile R E := by
  have hn : physCharge s.q ≠ 0 := by
    have := charge_ne s.realQ
    unfold physCharge
    positivity
  have hw : w.Mi = s.Mi * (1 - EmissionChannels.returning (physCharge s.q) s.Mi R E /
      physCharge s.q)^2 := by
    rw [Sector.Mi,critMass_eq_critMassQ,hp,hu,hq]
    generalize EmissionChannels.returning (physCharge s.q) s.Mi R E = F
    rw [Sector.Mi,critMass_eq_critMassQ]
    rw [show physCharge s.q - F = physCharge s.q * (1-F/physCharge s.q) by
      rw [mul_sub,mul_one,mul_div_cancel₀ _ hn]]
    unfold critMassQ
    ring
  have gap : w.Mi - (s.Mi - E) = departure R E := by
    rw [hw,← returning_departure hn hR hm he]
    unfold EmissionChannels.gap
    ring
  have hge : 0 ≤ departure R E :=
    mul_nonneg he.1 (sub_nonneg.mpr ((div_le_one hR).mpr he.2))
  have h := w.exact_bound (M := s.Mi - E) ⟨hs,sub_nonneg.mp (gap.symm ▸ hge)⟩
  have eq : w.H w.d = s.H s.d := by
    unfold Sector.H
    rw [w.inner_curvature,s.inner_curvature,hp,hu]
  rw [gap,eq] at h
  exact h

end HorizonKinematics.Future.InteriorDynamics
end
