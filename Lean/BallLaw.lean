import Law
import Momentum
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Probability.Independence.Basic

/-!
# Euclidean momentum balls in an orthonormal trivialisation

The input measure is a base measure times ordinary Euclidean volume,
restricted to ‖P‖ < R(q) and scaled by W^m. The calculation works over
a measurable base and then specialises to a positive continuous potential
on a compact base. It also checks invariance under a measurable change
of orthonormal frame. No construction of a manifold or of a bundle
atlas is assumed in the proofs or asserted as a conclusion.
-/

noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
namespace PC6472.BallLaw

abbrev Fibre (m : ℕ) := EuclideanSpace ℝ (Fin m)

def unitBall (m : ℕ) : Set (Fibre m) := Metric.ball 0 1

def omega (m : ℕ) : ℝ := volume.real (unitBall m)

theorem unit_volume (m : ℕ) : volume (unitBall m) = ENNReal.ofReal (omega m) :=
  (ENNReal.ofReal_toReal measure_ball_lt_top.ne).symm

theorem omega_pos (m : ℕ) : 0 < omega m :=
  ENNReal.toReal_pos (Metric.isOpen_ball.measure_pos volume
    (Metric.nonempty_ball.mpr zero_lt_one)).ne' measure_ball_lt_top.ne

theorem fibre_volume (m : ℕ) {r : ℝ} (hr : 0 < r) :
    volume (Metric.ball (0 : Fibre m) r) = ENNReal.ofReal (r ^ m * omega m) := by
  rw [Measure.addHaar_ball_of_pos volume _ hr, finrank_euclideanSpace_fin,
    ENNReal.ofReal_mul (pow_nonneg hr.le m), ← unit_volume]
  rfl

variable {M : Type*} [MeasurableSpace M] {m : ℕ} {μ : Measure M}
  {R V : M → ℝ} {A : Set M} {B : Set (Fibre m)} {W κ : ℝ}

def tube (m : ℕ) (R : M → ℝ) : Set (M × Fibre m) := {z | ‖z.2‖ < R z.1}

def fraction (R : M → ℝ) (z : M × Fibre m) : Fibre m := (R z.1)⁻¹ • z.2

/-- B may be any measurable set, including a non-radial one. -/
def band (R : M → ℝ) (A : Set M) (B : Set (Fibre m)) : Set (M × Fibre m) :=
  Prod.fst ⁻¹' A ∩ fraction R ⁻¹' B

def canonical (m : ℕ) (μ : Measure M) (R : M → ℝ) (W : ℝ) : Measure (M × Fibre m) :=
  ENNReal.ofReal (W ^ m) • (μ.prod volume).restrict (tube m R)

def Z (m : ℕ) (μ : Measure M) (R : M → ℝ) (W : ℝ) : ℝ :=
  W ^ m * omega m * ∫ q, R q ^ m ∂μ

def law (m : ℕ) (μ : Measure M) (R : M → ℝ) (W : ℝ) : Measure (M × Fibre m) :=
  (ENNReal.ofReal (Z m μ R W))⁻¹ • canonical m μ R W

theorem tube_measurable (m : ℕ) (hm : Measurable R) : MeasurableSet (tube m R) :=
  measurableSet_lt measurable_snd.norm (hm.comp measurable_fst)

theorem fraction_measurable (m : ℕ) (hm : Measurable R) :
    Measurable (fraction (m := m) R) :=
  (hm.comp measurable_fst).inv.smul measurable_snd

theorem band_measurable (hm : Measurable R) (hA : MeasurableSet A) (hB : MeasurableSet B) :
    MeasurableSet (band R A B) :=
  (hA.preimage measurable_fst).inter (hB.preimage (fraction_measurable m hm))

omit [MeasurableSpace M] in
theorem tube_eq (m : ℕ) (hr : ∀ q, 0 < R q) :
    tube m R = fraction R ⁻¹' unitBall m := by
  ext z
  simp only [tube, fraction, unitBall, mem_ofPred_eq, mem_preimage, Metric.mem_ball,
    dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hr z.1)),
    inv_mul_lt_iff₀ (hr z.1), mul_one]

/-- The physical momenta with a prescribed fractional range occupy the
Euclidean volume of that range multiplied by the m-th power of the radius. -/
theorem scaled_volume {r : ℝ} (hr : 0 < r) (B : Set (Fibre m)) :
    volume ((fun p => r⁻¹ • p) ⁻¹' B) = ENNReal.ofReal (r ^ m) * volume B := by
  rw [Measure.addHaar_preimage_smul volume (inv_ne_zero hr.ne'), finrank_euclideanSpace_fin,
    inv_pow, inv_inv, abs_of_pos (pow_pos hr m)]

theorem band_volume (hm : Measurable R) (hr : ∀ q, 0 < R q)
    (hi : Integrable (fun q => R q ^ m) μ) (hA : MeasurableSet A) (hB : MeasurableSet B) :
    (μ.prod volume) (band R A B) =
      ENNReal.ofReal (∫ q in A, R q ^ m ∂μ) * volume B := by
  rw [Measure.prod_apply (band_measurable hm hA hB),
    ofReal_integral_eq_lintegral_ofReal hi.restrict
      (Eventually.of_forall fun q => (pow_pos (hr q) m).le),
    ← lintegral_mul_const _ (hm.pow_const m).ennreal_ofReal, ← lintegral_indicator hA]
  apply lintegral_congr
  intro q
  by_cases hq : q ∈ A
  · have he : Prod.mk q ⁻¹' band R A B = (fun p => (R q)⁻¹ • p) ⁻¹' B := by
      ext p
      simp [band, fraction, hq]
    rw [he, indicator_of_mem hq, scaled_volume (hr q)]
  · have he : Prod.mk q ⁻¹' band R A B = ∅ := by
      ext p
      simp [band, hq]
    rw [he, indicator_of_notMem hq, measure_empty]

theorem canonical_band (hm : Measurable R) (hr : ∀ q, 0 < R q)
    (hi : Integrable (fun q => R q ^ m) μ) (hA : MeasurableSet A) (hB : MeasurableSet B) :
    canonical m μ R W (band R A B) = ENNReal.ofReal (W ^ m) *
      (ENNReal.ofReal (∫ q in A, R q ^ m ∂μ) * volume (B ∩ unitBall m)) := by
  have he : band R A B ∩ tube m R = band R A (B ∩ unitBall m) := by
    rw [tube_eq m hr, band, band, preimage_inter, inter_assoc]
  rw [canonical, smul_apply, smul_eq_mul, Measure.restrict_apply' (tube_measurable m hm),
    he, band_volume hm hr hi hA
      (hB.inter (show MeasurableSet (unitBall m) from Metric.isOpen_ball.measurableSet))]

theorem canonical_volume (hm : Measurable R) (hr : ∀ q, 0 < R q)
    (hi : Integrable (fun q => R q ^ m) μ) (hw : 0 < W) :
    canonical m μ R W univ = ENNReal.ofReal (Z m μ R W) := by
  have he : band R univ (univ : Set (Fibre m)) = univ := by simp [band]
  have h := canonical_band (W := W) hm hr hi MeasurableSet.univ MeasurableSet.univ
  rw [he, Measure.restrict_univ, univ_inter, unit_volume] at h
  rw [h, Z, ENNReal.ofReal_mul (mul_nonneg (pow_nonneg hw.le _) (omega_pos _).le),
    ENNReal.ofReal_mul (pow_nonneg hw.le _), mul_assoc, mul_comm (ENNReal.ofReal (omega m))]

theorem Z_pos (hr : ∀ q, 0 < R q) (hi : Integrable (fun q => R q ^ m) μ)
    (hμ : 0 < μ univ) (hw : 0 < W) : 0 < Z m μ R W :=
  mul_pos (mul_pos (pow_pos hw m) (omega_pos m))
    (Law.integral_radius_pos (fun q => pow_pos (hr q) m) hi hμ)

theorem probability (hm : Measurable R) (hr : ∀ q, 0 < R q)
    (hi : Integrable (fun q => R q ^ m) μ) (hμ : 0 < μ univ) (hw : 0 < W) :
    IsProbabilityMeasure (law m μ R W) := by
  constructor
  rw [law, smul_apply, smul_eq_mul, canonical_volume hm hr hi hw]
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (Z_pos hr hi hμ hw)).ne'
    ENNReal.ofReal_ne_top

/-- Exact factorisation for all measured field sets and fractional momenta. -/
theorem joint (hm : Measurable R) (hr : ∀ q, 0 < R q)
    (hi : Integrable (fun q => R q ^ m) μ) (hμ : 0 < μ univ) (hw : 0 < W)
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    law m μ R W (band R A B) =
      ENNReal.ofReal ((∫ q in A, R q ^ m ∂μ) / ∫ q, R q ^ m ∂μ) *
      (volume (B ∩ unitBall m) / volume (unitBall m)) := by
  have ht := Law.integral_radius_pos (fun q => pow_pos (hr q) m) hi hμ
  have he : Z m μ R W = W ^ m * ((∫ q, R q ^ m ∂μ) * omega m) := by unfold Z; ring
  rw [law, smul_apply, smul_eq_mul, canonical_band hm hr hi hA hB, ← ENNReal.div_eq_inv_mul,
    he, ENNReal.ofReal_mul (pow_nonneg hw.le m), ENNReal.ofReal_mul ht.le, unit_volume,
    ENNReal.mul_div_mul_left _ _ (ENNReal.ofReal_pos.mpr (pow_pos hw m)).ne' ENNReal.ofReal_ne_top,
    ENNReal.mul_div_mul_comm (Or.inl (ENNReal.ofReal_pos.mpr ht).ne')
      (Or.inl ENNReal.ofReal_ne_top), ENNReal.ofReal_div_of_pos ht]

theorem field_marginal (hm : Measurable R) (hr : ∀ q, 0 < R q)
    (hi : Integrable (fun q => R q ^ m) μ) (hμ : 0 < μ univ) (hw : 0 < W)
    (hA : MeasurableSet A) :
    law m μ R W (Prod.fst ⁻¹' A) =
      ENNReal.ofReal ((∫ q in A, R q ^ m ∂μ) / ∫ q, R q ^ m ∂μ) := by
  have he := joint hm hr hi hμ hw hA MeasurableSet.univ
  have hv : volume (unitBall m) ≠ 0 := by
    rw [unit_volume]
    exact (ENNReal.ofReal_pos.mpr (omega_pos m)).ne'
  rwa [band, preimage_univ, inter_univ, univ_inter, ENNReal.div_self hv measure_ball_lt_top.ne,
    mul_one] at he

theorem fraction_marginal (hm : Measurable R) (hr : ∀ q, 0 < R q)
    (hi : Integrable (fun q => R q ^ m) μ) (hμ : 0 < μ univ) (hw : 0 < W)
    (hB : MeasurableSet B) :
    law m μ R W (fraction R ⁻¹' B) = volume (B ∩ unitBall m) / volume (unitBall m) := by
  have ht := Law.integral_radius_pos (fun q => pow_pos (hr q) m) hi hμ
  have he := joint hm hr hi hμ hw MeasurableSet.univ hB
  rwa [band, preimage_univ, univ_inter, Measure.restrict_univ, div_self ht.ne',
    ENNReal.ofReal_one, one_mul] at he

theorem independent (hm : Measurable R) (hr : ∀ q, 0 < R q)
    (hi : Integrable (fun q => R q ^ m) μ) (hμ : 0 < μ univ) (hw : 0 < W) :
    IndepFun Prod.fst (fraction R) (law m μ R W) := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro A B hA hB
  rw [field_marginal hm hr hi hμ hw hA, fraction_marginal hm hr hi hμ hw hB]
  exact joint hm hr hi hμ hw hA hB

/-- Constancy of a competing density is a separate hypothesis. -/
theorem unique_constant_density (hm : Measurable R) (hr : ∀ q, 0 < R q)
    (hi : Integrable (fun q => R q ^ m) μ) (hw : 0 < W)
    {ν : Measure (M × Fibre m)} [IsProbabilityMeasure ν]
    {f : M × Fibre m → ENNReal} {c : ENNReal}
    (hn : ν = (canonical m μ R W).withDensity f)
    (hf : f =ᵐ[canonical m μ R W] fun _ => c) : ν = law m μ R W := by
  have hv : ν univ = 1 := measure_univ
  rw [hn, withDensity_congr_ae hf, withDensity_const] at hv ⊢
  rw [smul_apply, smul_eq_mul, canonical_volume hm hr hi hw] at hv
  rw [ENNReal.eq_inv_of_mul_eq_one_left hv, law]

/-- A half-open shell s ≤ ‖P/R(q)‖ < t within the unit ball. -/
def shell (m : ℕ) (s t : ℝ) : Set (Fibre m) :=
  Metric.ball 0 t \ Metric.ball 0 s

theorem shell_fraction (hd : 0 < m) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) :
    volume (shell m s t ∩ unitBall m) / volume (unitBall m) =
      ENNReal.ofReal (t ^ m - s ^ m) := by
  let : NeZero m := NeZero.of_pos hd
  have hv : volume (unitBall m) ≠ 0 := by
    rw [unit_volume]
    exact (ENNReal.ofReal_pos.mpr (omega_pos m)).ne'
  have sub : shell m s t ⊆ unitBall m := sdiff_subset.trans (Metric.ball_subset_ball ht)
  rw [inter_eq_left.mpr sub, shell, measure_sdiff (Metric.ball_subset_ball hst)
    Metric.isOpen_ball.measurableSet.nullMeasurableSet measure_ball_lt_top.ne,
    Measure.addHaar_ball volume _ (hs.trans hst), Measure.addHaar_ball volume _ hs,
    finrank_euclideanSpace_fin, ← ENNReal.sub_mul (fun _ _ => measure_ball_lt_top.ne),
    ENNReal.ofReal_sub _ (pow_nonneg hs m)]
  exact ENNReal.mul_div_cancel_right hv measure_ball_lt_top.ne

/-- A measurable fibrewise change between orthonormal frames. -/
def reframe (e : M → Fibre m ≃ₗᵢ[ℝ] Fibre m) (z : M × Fibre m) : M × Fibre m :=
  (z.1, e z.1 z.2)

theorem reframe_preserves (μ : Measure M) (W : ℝ) (hm : Measurable R)
    (e : M → Fibre m ≃ₗᵢ[ℝ] Fibre m) (he : Measurable (reframe e)) :
    MeasurePreserving (reframe e) (canonical m μ R W) (canonical m μ R W) ∧
    MeasurePreserving (reframe e) (law m μ R W) (law m μ R W) := by
  have hp : MeasurePreserving (reframe e) (μ.prod volume) (μ.prod volume) := by
    refine ⟨he, ?_⟩
    ext S hS
    rw [Measure.map_apply he hS, Measure.prod_apply (hS.preimage he), Measure.prod_apply hS]
    apply lintegral_congr
    intro q
    exact (e q).measurePreserving.measure_preimage
      (hS.preimage (measurable_const.prodMk measurable_id)).nullMeasurableSet
  have ht : reframe e ⁻¹' tube m R = tube m R := by
    ext z
    simp [tube, reframe]
  have hu := hp.restrict_preimage (tube_measurable m hm)
  rw [ht] at hu
  have hc := hu.smul_measure (ENNReal.ofReal (W ^ m))
  exact ⟨hc, hc.smul_measure (ENNReal.ofReal (Z m μ R W))⁻¹⟩

/-- The field-independent factor in the physical radius. -/
def scale (κ : ℝ) : ℝ := Real.sqrt (2 / κ) ^ 3

def radius (κ : ℝ) (V : M → ℝ) (q : M) : ℝ := Momentum.radius κ (V q)

theorem radius_integral (m : ℕ) (μ : Measure M) (κ : ℝ) (V : M → ℝ) :
    (∫ q, radius κ V q ^ m ∂μ) = scale κ ^ m * ∫ q, V q ^ (-(m : ℤ)) ∂μ := by
  rw [← integral_const_mul]
  simp only [radius, Momentum.radius, scale, div_eq_mul_inv, mul_pow, inv_pow, zpow_neg, zpow_natCast]

theorem Z_eq (m : ℕ) (μ : Measure M) (κ W : ℝ) (V : M → ℝ) :
    Z m μ (radius κ V) W =
      W ^ m * omega m * scale κ ^ m * ∫ q, V q ^ (-(m : ℤ)) ∂μ := by
  rw [Z, radius_integral, mul_assoc (W ^ m * omega m)]

section Compact
variable [TopologicalSpace M] [BorelSpace M] [CompactSpace M] [IsFiniteMeasure μ]

theorem compact_law (m : ℕ) (hμ : 0 < μ univ) (hc : Continuous V)
    (hp : ∀ q, 0 < V q) (hk : 0 < κ) (hw : 0 < W) :
    0 < Z m μ (radius κ V) W ∧
    canonical m μ (radius κ V) W univ =
      ENNReal.ofReal (W ^ m * omega m * scale κ ^ m * ∫ q, V q ^ (-(m : ℤ)) ∂μ) ∧
    IsProbabilityMeasure (law m μ (radius κ V) W) ∧
    IndepFun Prod.fst (fraction (radius κ V)) (law m μ (radius κ V) W) ∧
    ∀ (A : Set M) (B : Set (Fibre m)), MeasurableSet A → MeasurableSet B →
      law m μ (radius κ V) W (band (radius κ V) A B) =
        ENNReal.ofReal ((∫ q in A, V q ^ (-(m : ℤ)) ∂μ) / ∫ q, V q ^ (-(m : ℤ)) ∂μ) *
        (volume (B ∩ unitBall m) / volume (unitBall m)) := by
  have hr : Continuous (radius κ V) := continuous_const.div hc (fun q => (hp q).ne')
  have hpos : ∀ q, 0 < radius κ V q := fun q => Momentum.radius_pos hk (hp q)
  have hi : Integrable (fun q => radius κ V q ^ m) μ :=
    (hr.pow m).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have ht := canonical_volume hr.measurable hpos hi hw
  rw [Z_eq] at ht
  refine ⟨Z_pos hpos hi hμ hw, ht, probability hr.measurable hpos hi hμ hw,
    independent hr.measurable hpos hi hμ hw, ?_⟩
  intro A B hA hB
  have hs : 0 < scale κ := by unfold scale; positivity
  rw [joint hr.measurable hpos hi hμ hw hA hB, radius_integral, radius_integral,
    mul_div_mul_left _ _ (pow_pos hs m).ne']

theorem compact_bounds (m : ℕ) (hμ : 0 < μ univ) (hc : Continuous V)
    (hp : ∀ q, 0 < V q) (hk : 0 < κ) (hw : 0 < W) :
    0 < canonical m μ (radius κ V) W univ ∧ canonical m μ (radius κ V) W univ < ⊤ := by
  obtain ⟨hz,he,-⟩ := compact_law m hμ hc hp hk hw
  rw [← Z_eq] at he
  rw [he]
  exact ⟨ENNReal.ofReal_pos.mpr hz, ENNReal.ofReal_lt_top⟩

theorem radial_band (hd : 0 < m) (hμ : 0 < μ univ) (hc : Continuous V)
    (hp : ∀ q, 0 < V q) (hk : 0 < κ) (hw : 0 < W) (hA : MeasurableSet A)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) :
    law m μ (radius κ V) W (band (radius κ V) A (shell m s t)) =
      ENNReal.ofReal ((∫ q in A, V q ^ (-(m : ℤ)) ∂μ) / ∫ q, V q ^ (-(m : ℤ)) ∂μ) *
      ENNReal.ofReal (t ^ m - s ^ m) := by
  have hB : MeasurableSet (shell m s t) :=
    Metric.isOpen_ball.measurableSet.diff Metric.isOpen_ball.measurableSet
  rw [(compact_law m hμ hc hp hk hw).2.2.2.2 A _ hA hB, shell_fraction hd hs hst ht]

end Compact
end PC6472.BallLaw
