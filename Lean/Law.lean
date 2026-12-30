import Mathlib.Topology.Connected.Clopen
import Mathlib.Tactic.Choose
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Probability.ConditionalProbability

/-!
# One-field canonical probability on the marked bounce

The field measure is arbitrary. For a circle, use Lebesgue measure restricted to
one half-open period. The positive factor W permits the spatial volume convention
to be kept explicit. R is the upper endpoint of the momentum fibre.
-/

noncomputable section
open Set MeasureTheory ProbabilityTheory Real
open scoped ENNReal

namespace PC6472.Law

variable {M : Type*} [MeasurableSpace M]

/-- The event that the field lies in A and the fractional momentum lies in (s,t). -/
def band (R : M → ℝ) (A : Set M) (s t : ℝ) : Set (M × ℝ) :=
  {z | z.1 ∈ A ∧ s * R z.1 < z.2 ∧ z.2 < t * R z.1}

/-- The open momentum strip. The field itself is unrestricted. -/
def strip (R : M → ℝ) : Set (M × ℝ) := band R univ (-1) 1

/-- Canonical area with constant factor W, extended by zero off the marked strip. -/
def canonical (μ : Measure M) (R : M → ℝ) (W : ℝ) : Measure (M × ℝ) :=
  ENNReal.ofReal W • (μ.prod volume).restrict (strip R)

/-- The total canonical area in real units. -/
def Z (μ : Measure M) (R : M → ℝ) (W : ℝ) : ℝ := W * (2 * ∫ x, R x ∂μ)

/-- The normalised measure, conditional on marking a transverse bounce. -/
def law (μ : Measure M) (R : M → ℝ) (W : ℝ) : Measure (M × ℝ) :=
  (ENNReal.ofReal (Z μ R W))⁻¹ • canonical μ R W

variable {R : M → ℝ} {A : Set M} {s t W : ℝ} {μ : Measure M}

omit [MeasurableSpace M] in
theorem mem_strip {z : M × ℝ} : z ∈ strip R ↔ |z.2| < R z.1 := by
  simp [strip, band, abs_lt]

omit [MeasurableSpace M] in
theorem mem_band (hR : ∀ x, 0 < R x) {z : M × ℝ} :
    z ∈ band R A s t ↔ z.1 ∈ A ∧ z.2 / R z.1 ∈ Ioo s t := by
  simp [band, lt_div_iff₀ (hR z.1), div_lt_iff₀ (hR z.1)]

theorem band_measurable (hm : Measurable R) (hA : MeasurableSet A) (s t : ℝ) :
    MeasurableSet (band R A s t) :=
  (hA.preimage measurable_fst).inter
    ((measurableSet_lt (measurable_const.mul (hm.comp measurable_fst)) measurable_snd).inter
      (measurableSet_lt measurable_snd (measurable_const.mul (hm.comp measurable_fst))))

theorem strip_measurable (hm : Measurable R) : MeasurableSet (strip R) :=
  band_measurable hm MeasurableSet.univ _ _

omit [MeasurableSpace M] in
theorem band_subset (hR : ∀ x, 0 < R x) (hs : -1 ≤ s) (ht : t ≤ 1) :
    band R A s t ⊆ strip R := by
  intro z hz
  rw [strip, mem_band hR]
  exact ⟨mem_univ _, Ioo_subset_Ioo hs ht ((mem_band hR).mp hz).2⟩

/-- Tonelli's theorem applied to the actual Borel set in field–momentum space. -/
theorem band_area (hm : Measurable R) (hR : ∀ x, 0 < R x) (hi : Integrable R μ)
    (hA : MeasurableSet A) (hst : s ≤ t) :
    (μ.prod volume) (band R A s t) = ENNReal.ofReal ((t - s) * ∫ x in A, R x ∂μ) := by
  rw [Measure.prod_apply (band_measurable hm hA s t), ← integral_const_mul,
    ofReal_integral_eq_lintegral_ofReal (hi.restrict.const_mul _) (Filter.Eventually.of_forall
      (fun x => mul_nonneg (sub_nonneg.mpr hst) (hR x).le)), ← lintegral_indicator hA]
  apply lintegral_congr
  intro x
  by_cases hx : x ∈ A
  · have hsec : Prod.mk x ⁻¹' band R A s t = Ioo (s * R x) (t * R x) := by
      ext p
      simp [band, hx]
    rw [hsec, Real.volume_Ioo, indicator_of_mem hx, sub_mul]
  · have hsec : Prod.mk x ⁻¹' band R A s t = ∅ := by
      ext p
      simp [band, hx]
    rw [hsec, measure_empty, indicator_of_notMem hx]

theorem canonical_area (hm : Measurable R) (hR : ∀ x, 0 < R x) (hi : Integrable R μ)
    (hW : 0 < W) : canonical μ R W univ = ENNReal.ofReal (Z μ R W) := by
  unfold canonical strip Z
  rw [smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
    band_area hm hR hi MeasurableSet.univ (by norm_num), Measure.restrict_univ,
    ENNReal.ofReal_mul hW.le]
  norm_num

theorem integral_radius_pos (hR : ∀ x, 0 < R x) (hi : Integrable R μ) (hμ : 0 < μ univ) :
    0 < ∫ x, R x ∂μ := by
  rw [integral_pos_iff_support_of_nonneg (fun x => (hR x).le) hi]
  have he : Function.support R = univ := by
    ext x
    simp [Function.mem_support, (hR x).ne']
  rwa [he]

theorem Z_pos (hR : ∀ x, 0 < R x) (hi : Integrable R μ) (hμ : 0 < μ univ)
    (hW : 0 < W) : 0 < Z μ R W :=
  mul_pos hW (mul_pos (by norm_num) (integral_radius_pos hR hi hμ))

theorem law_probability (hm : Measurable R) (hR : ∀ x, 0 < R x) (hi : Integrable R μ)
    (hμ : 0 < μ univ) (hW : 0 < W) : IsProbabilityMeasure (law μ R W) := by
  constructor
  rw [law, smul_apply, smul_eq_mul, canonical_area hm hR hi hW]
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (Z_pos hR hi hμ hW)).ne'
    ENNReal.ofReal_ne_top

theorem law_supported (hm : Measurable R) (hR : ∀ x, 0 < R x) (hi : Integrable R μ)
    (hμ : 0 < μ univ) (hW : 0 < W) : law μ R W (strip R) = 1 := by
  have := law_probability hm hR hi hμ hW
  rw [← measure_univ (μ := law μ R W)]
  simp [law, canonical, Measure.restrict_apply' (strip_measurable hm)]

/-- Joint law for the field and the signed momentum fraction.
The prefactor W cancels exactly. -/
theorem joint_law (hm : Measurable R) (hR : ∀ x, 0 < R x) (hi : Integrable R μ)
    (hμ : 0 < μ univ) (hW : 0 < W) (hA : MeasurableSet A)
    (hs : -1 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) :
    law μ R W (band R A s t) =
      ENNReal.ofReal (((t - s) * ∫ x in A, R x ∂μ) / (2 * ∫ x, R x ∂μ)) := by
  rw [law, smul_apply, smul_eq_mul, canonical, smul_apply, smul_eq_mul,
    Measure.restrict_apply' (strip_measurable hm), inter_eq_left.mpr (band_subset hR hs ht),
    band_area hm hR hi hA hst, ← ENNReal.ofReal_mul hW.le, ← ENNReal.div_eq_inv_mul,
    ← ENNReal.ofReal_div_of_pos (Z_pos hR hi hμ hW), Z, mul_div_mul_left _ _ hW.ne']


/-- A probability whose density is constant almost everywhere must have the above
normalisation. Constancy is the input supplied by the geometric argument. -/
theorem unique_constant_density (hm : Measurable R) (hR : ∀ x, 0 < R x) (hi : Integrable R μ)
    (hW : 0 < W) {ν : Measure (M × ℝ)} [IsProbabilityMeasure ν]
    {f : M × ℝ → ℝ≥0∞} {c : ℝ≥0∞} (hn : ν = (canonical μ R W).withDensity f)
    (hf : f =ᵐ[canonical μ R W] fun _ => c) : ν = law μ R W := by
  have hv : ν univ = 1 := measure_univ
  rw [hn, withDensity_congr_ae hf, withDensity_const] at hv ⊢
  rw [smul_apply, smul_eq_mul, canonical_area hm hR hi hW] at hv
  rw [ENNReal.eq_inv_of_mul_eq_one_left hv, law]

/-- Conditioning on E is exactly restriction and renormalisation of the original area.
This includes no assertion that any particular event is dynamically attainable. -/
theorem conditional_law (hm : Measurable R) (hR : ∀ x, 0 < R x) (hi : Integrable R μ)
    (hW : 0 < W) {E : Set (M × ℝ)} (hE : MeasurableSet E)
    (hp : 0 < canonical μ R W E) :
    IsProbabilityMeasure (cond (law μ R W) E) ∧
      ∀ F, cond (law μ R W) E F = canonical μ R W (E ∩ F) / canonical μ R W E := by
  have hf : canonical μ R W univ ≠ ∞ := by
    rw [canonical_area hm hR hi hW]
    exact ENNReal.ofReal_ne_top
  have eq : law μ R W = cond (canonical μ R W) univ := by
    rw [law, ProbabilityTheory.cond, canonical_area hm hR hi hW, Measure.restrict_univ]
  rw [eq, cond_cond_eq_cond_inter' MeasurableSet.univ hE hf, univ_inter]
  refine ⟨cond_isProbabilityMeasure_of_finite hp.ne' ?_, fun F => ?_⟩
  · exact ne_of_lt (lt_of_le_of_lt (measure_mono (subset_univ E)) (lt_top_iff_ne_top.mpr hf))
  · rw [cond_apply hE, ENNReal.div_eq_inv_mul]

/-- Compact continuous fields give positive finite area without an integrability assumption. -/
theorem compact_law [TopologicalSpace M] [BorelSpace M] [T2Space M] [CompactSpace M]
    [IsFiniteMeasure μ] (hμ : 0 < μ univ) {V : M → ℝ} (hc : Continuous V)
    (hv : ∀ x, 0 < V x) {C : ℝ} (hC : 0 < C) (hW : 0 < W) :
    0 < Z μ (fun x => C / V x) W ∧
    canonical μ (fun x => C / V x) W univ = ENNReal.ofReal (Z μ (fun x => C / V x) W) ∧
    IsProbabilityMeasure (law μ (fun x => C / V x) W) := by
  have hr : Continuous (fun x => C / V x) :=
    continuous_const.div hc (fun x => (hv x).ne')
  have hi : Integrable (fun x => C / V x) μ :=
    hr.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hp : ∀ x, 0 < C / V x := fun x => div_pos hC (hv x)
  exact ⟨Z_pos hp hi hμ hW, canonical_area hr.measurable hp hi hW,
    law_probability hr.measurable hp hi hμ hW⟩

/-- Lebesgue measure over a single half-open fundamental interval. -/
def period (L : ℝ) : Measure ℝ := volume.restrict (Ico 0 L)

theorem period_pos {L : ℝ} (hL : 0 < L) : 0 < period L univ := by
  rw [period, Measure.restrict_apply_univ, Real.volume_Ico, sub_zero]
  exact ENNReal.ofReal_pos.mpr hL

theorem period_integrable (L : ℝ) {R : ℝ → ℝ} (hR : Continuous R) :
    Integrable R (period L) :=
  (hR.continuousOn.integrableOn_compact (isCompact_Icc (a := 0) (b := L))).mono_set
    Ico_subset_Icc_self

theorem period_law {L : ℝ} (hL : 0 < L) {V : ℝ → ℝ} (hc : Continuous V)
    (hv : ∀ x, 0 < V x) {C : ℝ} (hC : 0 < C) (hW : 0 < W) :
    0 < Z (period L) (fun x => C / V x) W ∧
    canonical (period L) (fun x => C / V x) W univ =
      ENNReal.ofReal (Z (period L) (fun x => C / V x) W) ∧
    IsProbabilityMeasure (law (period L) (fun x => C / V x) W) := by
  have hr : Continuous (fun x => C / V x) :=
    continuous_const.div hc (fun x => (hv x).ne')
  have hi := period_integrable L hr
  have hp : ∀ x, 0 < C / V x := fun x => div_pos hC (hv x)
  exact ⟨Z_pos hp hi (period_pos hL) hW, canonical_area hr.measurable hp hi hW,
    law_probability hr.measurable hp hi (period_pos hL) hW⟩



private theorem primitive_algebra {P N Q V D A : ℝ} (hP : 0 < P) (hV : 0 < V)
    (hD : 0 < D) (hA : 0 < A) (h₁ : P ^ 2 + N ^ 2 = 2 * (A + D) * V)
    (h₂ : Q = (V - D) * (A + D)) :
    (1 - 2 * (1 / (1 + (N / P) ^ 2) * (Q / P ^ 2))) / D = 1 / V := by
  have hquot : 1 + (N / P) ^ 2 = 2 * (A + D) * V / P ^ 2 := by
    rw [← h₁]
    field_simp
  rw [hquot, h₂]
  field_simp
  ring

/-- A primitive with positive arctangent denominator even at the minimum. -/
def primitive (A B D x : ℝ) : ℝ :=
  (x - 2 * arctan (B * sin x / (A + B * cos x + D))) / D

private theorem potential_pos {A B : ℝ} (hAB : B < A) (hb : 0 ≤ B) (x : ℝ) :
    0 < A + B * cos x := by
  linarith [mul_le_mul_of_nonneg_left (neg_one_le_cos x) hb]

theorem primitive_derivative {A B D : ℝ} (hAB : B < A) (hb : 0 ≤ B)
    (hD : 0 < D) (hDs : D ^ 2 = A ^ 2 - B ^ 2) (x : ℝ) :
    HasDerivAt (primitive A B D) (1 / (A + B * cos x)) x := by
  have hV := potential_pos hAB hb x
  have hP := add_pos hV hD
  have hnum := (hasDerivAt_sin x).const_mul B
  have hden := (((hasDerivAt_cos x).const_mul B).const_add A).add_const D
  have h := (((hasDerivAt_id' x).sub
    ((hnum.div hden hP.ne').arctan.const_mul 2)).div_const D)
  apply h.congr_deriv
  apply primitive_algebra hP hV hD (lt_of_le_of_lt hb hAB)
  · linear_combination hDs + B ^ 2 * sin_sq_add_cos_sq x
  · linear_combination hDs + B ^ 2 * sin_sq_add_cos_sq x

theorem cosine_integral {A B D : ℝ} (hAB : B < A) (hb : 0 ≤ B)
    (hD : 0 < D) (hDs : D ^ 2 = A ^ 2 - B ^ 2) :
    (∫ x in (0 : ℝ)..2 * π, 1 / (A + B * cos x)) = 2 * π / D := by
  have hc : Continuous (fun x => 1 / (A + B * cos x)) :=
    continuous_const.div (continuous_const.add (continuous_const.mul continuous_cos))
      (fun x => (potential_pos hAB hb x).ne')
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => primitive_derivative hAB hb hD hDs x) (hc.intervalIntegrable _ _)]
  simp [primitive, sin_two_pi]

/-- Cosine potential with minimum m and height H. -/
def potential (m H F x : ℝ) : ℝ := m + H / 2 * (1 + cos (x / F))

theorem potential_continuous (m H F : ℝ) : Continuous (potential m H F) :=
  continuous_const.add (continuous_const.mul
    (continuous_const.add (continuous_cos.comp (continuous_id.div_const F))))

theorem potential_positive {m H : ℝ} (hm : 0 < m) (hH : 0 ≤ H) (F x : ℝ) :
    0 < potential m H F x :=
  add_pos_of_pos_of_nonneg hm (mul_nonneg (by positivity) (by linarith [neg_one_le_cos (x / F)]))

/-- One full period of the reciprocal potential, in the field coordinate. -/
theorem reciprocal_integral {m H F : ℝ} (hm : 0 < m) (hH : 0 ≤ H) (hF : 0 < F) :
    (∫ x, 1 / potential m H F x ∂period (2 * π * F)) =
      2 * π * F / √(m * (m + H)) := by
  have hD : 0 < √(m * (m + H)) := by positivity
  have hDs : √(m * (m + H)) ^ 2 = (m + H / 2) ^ 2 - (H / 2) ^ 2 := by
    rw [sq_sqrt (by positivity)]
    ring
  have hp : potential m H F = fun x => m + H / 2 + H / 2 * cos (x / F) := by
    funext x
    unfold potential
    ring
  rw [period, integral_Ico_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * π * F), hp]
  rw [intervalIntegral.integral_comp_div (fun x => 1 / (m + H / 2 + H / 2 * cos x)) hF.ne',
    zero_div, mul_div_cancel_right₀ _ hF.ne', cosine_integral (by linarith) (by positivity) hD hDs,
    smul_eq_mul]
  ring

/-- Positive normaliser, its exact value, and a probability measure for the physical
one-field radius and spatial volume factor. -/
theorem cosine_law {m H F κ : ℝ} (hm : 0 < m) (hH : 0 ≤ H) (hF : 0 < F) (hk : 0 < κ) :
    let μ := period (2 * π * F)
    let R := fun x => (√(2 / κ)) ^ 3 / potential m H F x
    let W := 2 * π ^ 2
    0 < Z μ R W ∧
    Z μ R W = W * 2 * (√(2 / κ)) ^ 3 * (2 * π * F / √(m * (m + H))) ∧
    canonical μ R W univ = ENNReal.ofReal (Z μ R W) ∧
    IsProbabilityMeasure (law μ R W) := by
  obtain ⟨hZ, hArea, hProb⟩ := period_law (by positivity : 0 < 2 * π * F)
    (potential_continuous m H F) (potential_positive hm hH F)
    (by positivity : 0 < (√(2 / κ)) ^ 3) (by positivity : 0 < 2 * π ^ 2)
  refine ⟨hZ, ?_, hArea, hProb⟩
  have he : (fun x => (√(2 / κ)) ^ 3 / potential m H F x) =
      fun x => (√(2 / κ)) ^ 3 * (1 / potential m H F x) := by
    funext x
    rw [← mul_div_assoc, mul_one]
  rw [Z, he, integral_const_mul, reciprocal_integral hm hH hF]
  ring

open TopologicalSpace Filter Topology

/-- Local a.e. constancy propagates on a connected domain. Positivity on
open subsets makes the constants agree on overlaps. Second countability
keeps the exceptional set null even if the original cover is uncountable. -/
theorem connected_constant {X Y : Type*} [Nonempty Y] [MeasurableSpace X] [TopologicalSpace X]
    [SecondCountableTopology X] {ν : Measure X} {D : Set X} {f : X → Y} (hd : IsConnected D)
    (hpos : ∀ U : Set X, IsOpen U → U.Nonempty → U ⊆ D → 0 < ν U)
    (hloc : ∀ x ∈ D, ∃ (U : Set X) (c : Y),
      IsOpen U ∧ x ∈ U ∧ U ⊆ D ∧ f =ᵐ[ν.restrict U] fun _ => c) :
    ∃ c : Y, f =ᵐ[ν.restrict D] fun _ => c := by
  classical
  choose! U c hU hxU hD hc using hloc
  have hnear : ∀ x ∈ D, ∀ᶠ y in 𝓝[D] x, c x = c y := by
    intro x hx
    filter_upwards [mem_nhdsWithin_of_mem_nhds ((hU x hx).mem_nhds (hxU x hx)),
      self_mem_nhdsWithin] with y hy hyD
    have hp := hpos (U x ∩ U y) ((hU x hx).inter (hU y hyD)) ⟨y, hy, hxU y hyD⟩
      (inter_subset_left.trans (hD x hx))
    have eq1 := ae_restrict_of_ae_restrict_of_subset (inter_subset_left (t := U y)) (hc x hx)
    have eq2 := ae_restrict_of_ae_restrict_of_subset (inter_subset_right (s := U x)) (hc y hyD)
    obtain ⟨z, _, hzx, hzy⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hp.ne' (eq1.and eq2)
    exact hzx.symm.trans hzy
  obtain ⟨x₀, hx₀⟩ := hd.nonempty
  have hconst : ∀ y ∈ D, c y = c x₀ := fun y hy =>
    hd.isPreconnected.induction₂ (fun a b => c a = c b) hnear
      (fun _ _ _ _ _ _ => Eq.trans) (fun _ _ _ _ => Eq.symm) hy hx₀
  obtain ⟨T, hTD, hT, he⟩ := isOpen_biUnion_countable D U hU
  have hcov : (⋃ x ∈ T, U x) = D := by
    rw [he]
    exact Subset.antisymm (iUnion₂_subset hD) (fun x hx => mem_iUnion₂.mpr ⟨x, hx, hxU x hx⟩)
  refine ⟨c x₀, ?_⟩
  rw [← hcov, ae_eq_restrict_biUnion_iff U hT]
  intro x hx
  rw [← hconst x (hTD hx)]
  exact hc x (hTD hx)

/-- Canonical area is strictly positive on nonempty open patches of the strip. -/
theorem patch_positive [TopologicalSpace M] [Measure.IsOpenPosMeasure μ]
    (hm : Measurable R) (hW : 0 < W) {U : Set (M × ℝ)}
    (ho : IsOpen U) (hne : U.Nonempty) (hs : U ⊆ strip R) :
    0 < canonical μ R W U := by
  rw [canonical, smul_apply, smul_eq_mul, Measure.restrict_apply' (strip_measurable hm),
    inter_eq_left.mpr hs]
  exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hW).ne' (ho.measure_pos _ hne).ne'

/-- In a fundamental interval, any nonempty open patch away from the cut and inside
the strip has positive canonical area. -/
theorem period_patch_positive {R : ℝ → ℝ} {L : ℝ} (hm : Measurable R) (hW : 0 < W)
    {U : Set (ℝ × ℝ)} (ho : IsOpen U) (hne : U.Nonempty) (hs : U ⊆ strip R)
    (hc : U ⊆ Ico 0 L ×ˢ univ) : 0 < canonical (period L) R W U := by
  have hp := Measure.prod_restrict (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
    (Ico 0 L) univ
  rw [Measure.restrict_univ] at hp
  rw [canonical, smul_apply, smul_eq_mul, Measure.restrict_apply' (strip_measurable hm),
    inter_eq_left.mpr hs, period, hp, Measure.restrict_apply ho.measurableSet, inter_eq_left.mpr hc]
  exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hW).ne' (ho.measure_pos _ hne).ne'

/-- The whole zero section is null, hence so is the set of frozen bounces. -/
theorem zero_section_null (μ : Measure M) (R : M → ℝ) (W : ℝ) {E : Set (M × ℝ)}
    (hs : ∀ z ∈ E, z.2 = 0) : canonical μ R W E = 0 := by
  have he : E ⊆ univ ×ˢ ({0} : Set ℝ) := fun z hz => ⟨mem_univ _, hs z hz⟩
  have hz : (μ.prod volume) (univ ×ˢ ({0} : Set ℝ)) = 0 := by
    rw [Measure.prod_prod, measure_singleton, mul_zero]
  have hr : (μ.prod volume).restrict (strip R) E = 0 :=
    measure_mono_null he (nonpos_iff_eq_zero.mp
      ((Measure.restrict_le_self (μ := μ.prod volume) (s := strip R) _).trans hz.le))
  rw [canonical, smul_apply, smul_eq_mul, hr, mul_zero]

/-- Uniqueness from local a.e. constancy off a subset of the zero section.
The connected subset D and the local constancy hypothesis encode the geometric input. -/
theorem unique_local_density [TopologicalSpace M] [SecondCountableTopology M]
    [Measure.IsOpenPosMeasure μ] (hm : Measurable R) (hR : ∀ x, 0 < R x) (hi : Integrable R μ)
    (hW : 0 < W) {ν : Measure (M × ℝ)} [IsProbabilityMeasure ν]
    {f : M × ℝ → ℝ≥0∞} (hn : ν = (canonical μ R W).withDensity f)
    {D : Set (M × ℝ)} (hd : IsConnected D) (hs : D ⊆ strip R)
    (hzero : ∀ z ∈ strip R, z ∉ D → z.2 = 0)
    (hloc : ∀ x ∈ D, ∃ (U : Set (M × ℝ)) (c : ℝ≥0∞),
      IsOpen U ∧ x ∈ U ∧ U ⊆ D ∧ f =ᵐ[(canonical μ R W).restrict U] fun _ => c) :
    ν = law μ R W := by
  have hpos : ∀ U : Set (M × ℝ), IsOpen U → U.Nonempty → U ⊆ D →
      0 < canonical μ R W U :=
    fun _ ho hne hu => patch_positive hm hW ho hne (hu.trans hs)
  obtain ⟨c, hc⟩ := connected_constant hd hpos hloc
  have hae : ∀ᵐ x ∂canonical μ R W, x ∈ D := by
    have hz := zero_section_null μ R W (E := strip R \ D) (fun z hz => hzero z hz.1 hz.2)
    have hmem : ∀ᵐ x ∂canonical μ R W, x ∈ strip R :=
      Measure.ae_smul_measure (ae_restrict_mem (strip_measurable hm)) _
    have hnot : ∀ᵐ x ∂canonical μ R W, x ∉ strip R \ D := by
      simp only [ae_iff, not_not, ofPred_mem_eq, hz]
    filter_upwards [hmem, hnot] with x hx hnx
    exact by_contra fun h => hnx ⟨hx, h⟩
  rw [Measure.restrict_eq_self_of_ae_mem hae] at hc
  exact unique_constant_density hm hR hi hW hn hc

end PC6472.Law
