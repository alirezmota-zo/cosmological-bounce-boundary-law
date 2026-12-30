import BallLaw
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Topology.Metrizable.Urysohn

/-!
# From local densities in moving orthonormal frames to the marked law

A measurable reference frame records marks in a product measurable space.
On each connected field patch, the comparison with this frame is required
to be measurable. Local constancy is tested in the patch frame. The proof
first makes the density constant on that whole punctured patch, so that
it can be transported as a single assertion through the measurable change
of frame. Only then are the constants compared across patches.
-/

noncomputable section
open Set MeasureTheory TopologicalSpace
namespace PC6472.Multi
open BallLaw

variable {M Y : Type*} {m : ℕ} {R : M → ℝ} {W : ℝ} {U : Set M}

/-- The nonzero momenta over a field patch. -/
def punctured (m : ℕ) (R : M → ℝ) (U : Set M) : Set (M × Fibre m) :=
  {z | z.1 ∈ U ∧ ‖z.2‖ < R z.1 ∧ z.2 ≠ 0}

theorem punctured_unit_connected (hd : 2 ≤ m) :
    IsConnected {p : Fibre m | ‖p‖ < 1 ∧ p ≠ 0} := by
  have hdim : 1 < Module.rank ℝ (Fibre m) := by
    apply Module.one_lt_rank_of_one_lt_finrank
    rw [finrank_euclideanSpace_fin]
    exact hd
  let S := Metric.sphere (0 : Fibre m) 1
  have hS : IsConnected S := isConnected_sphere hdim 0 zero_le_one
  let F : ℝ × Fibre m → Fibre m := fun z => z.1 • z.2
  have hc : Continuous F := continuous_fst.smul continuous_snd
  have he : F '' (Ioo 0 1 ×ˢ S) = {p : Fibre m | ‖p‖ < 1 ∧ p ≠ 0} := by
    ext p
    constructor
    · rintro ⟨⟨r,u⟩, ⟨hr, hu⟩, rfl⟩
      have hu' : ‖u‖ = 1 := by simpa [S] using hu
      have heq : ‖F (r,u)‖ = r := by
        simp [F, norm_smul, hu', abs_of_pos hr.1]
      exact ⟨heq.trans_lt hr.2, norm_pos_iff.mp (hr.1.trans_eq heq.symm)⟩
    · rintro ⟨hp, hn⟩
      have h := norm_pos_iff.mpr hn
      refine ⟨(‖p‖, ‖p‖⁻¹ • p), ⟨⟨h,hp⟩, ?_⟩, smul_inv_smul₀ h.ne' p⟩
      simp [S, norm_smul, inv_mul_cancel₀ h.ne']
  rw [← he]
  exact ((isConnected_Ioo zero_lt_one).prod hS).image F hc.continuousOn

variable [TopologicalSpace M]

theorem punctured_open (m : ℕ) (hr : Continuous R) (hu : IsOpen U) :
    IsOpen (punctured m R U) :=
  (hu.preimage continuous_fst).inter
    ((isOpen_lt continuous_snd.norm (hr.comp continuous_fst)).inter
      (isOpen_ne_fun continuous_snd continuous_const))

theorem punctured_connected (hd : 2 ≤ m) (hr : Continuous R)
    (hp : ∀ q, 0 < R q) (hu : IsConnected U) : IsConnected (punctured m R U) := by
  let F : M × Fibre m → M × Fibre m := fun z => (z.1, R z.1 • z.2)
  have hc : Continuous F := continuous_fst.prodMk ((hr.comp continuous_fst).smul continuous_snd)
  have he : F '' (U ×ˢ {p : Fibre m | ‖p‖ < 1 ∧ p ≠ 0}) = punctured m R U := by
    ext z
    constructor
    · rintro ⟨⟨x,p⟩, ⟨hx, h, hn⟩, rfl⟩
      refine ⟨hx, ?_, smul_ne_zero (hp x).ne' hn⟩
      change ‖R x • p‖ < R x
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hp x)]
      exact mul_lt_of_lt_one_right (hp x) h
    · rcases z with ⟨x,p⟩
      rintro ⟨hx, h, hn⟩
      refine ⟨(x, (R x)⁻¹ • p), ⟨hx, ?_, smul_ne_zero (inv_ne_zero (hp x).ne') hn⟩,
        Prod.ext rfl (smul_inv_smul₀ (hp x).ne' p)⟩
      change ‖(R x)⁻¹ • p‖ < 1
      rwa [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hp x)),
        inv_mul_lt_iff₀ (hp x), mul_one]
  rw [← he]
  exact (hu.prod (punctured_unit_connected hd)).image F hc.continuousOn

variable [MeasurableSpace M] {μ : Measure M} {e : M → Fibre m ≃ₗᵢ[ℝ] Fibre m}
  {f : M × Fibre m → Y}

/-- Only one frame per patch is needed. Each null set in the local comparison
may depend on the neighbourhood and the frame. -/
def AtlasConst (μ : Measure M) (R : M → ℝ) (f : M × Fibre m → Y) : Prop :=
  ∀ x : M, ∃ (U : Set M) (e : M → Fibre m ≃ₗᵢ[ℝ] Fibre m),
    IsOpen U ∧ IsConnected U ∧ x ∈ U ∧ Measurable (reframe e) ∧
    ∀ z ∈ punctured m R U, ∃ (s : Set (M × Fibre m)) (c : Y),
      IsOpen s ∧ z ∈ s ∧ ∀ᵐ w ∂(μ.prod volume), w ∈ s → f (reframe e w) = c

omit [TopologicalSpace M] in
theorem reframe_product (μ : Measure M) (he : Measurable (reframe e)) :
    MeasurePreserving (reframe e) (μ.prod volume) (μ.prod volume) := by
  refine ⟨he, ?_⟩
  ext S hS
  rw [Measure.map_apply he hS, Measure.prod_apply (hS.preimage he), Measure.prod_apply hS]
  apply lintegral_congr
  intro q
  exact (e q).measurePreserving.measure_preimage
    (hS.preimage (measurable_const.prodMk measurable_id)).nullMeasurableSet

omit [TopologicalSpace M] in
theorem zero_section_null (hd : 0 < m) (μ : Measure M) (R : M → ℝ) (W : ℝ)
    {E : Set (M × Fibre m)} (h : ∀ z ∈ E, z.2 = 0) :
    canonical m μ R W E = 0 := by
  let : NeZero m := NeZero.of_pos hd
  have hs : E ⊆ univ ×ˢ ({0} : Set (Fibre m)) := fun z hz => ⟨mem_univ _, h z hz⟩
  have hz : (μ.prod volume) (univ ×ˢ ({0} : Set (Fibre m))) = 0 := by
    rw [Measure.prod_prod, measure_singleton, mul_zero]
  exact Measure.smul_absolutelyContinuous
    (Measure.absolutelyContinuous_of_le Measure.restrict_le_self (measure_mono_null hs hz))

variable [BorelSpace M] [T2Space M] [SecondCountableTopology M] [CompactSpace M]

/-- Measurability of the forward change suffices, even when the tested
density itself is given only up to almost-everywhere equality. -/
theorem reframe_embedding (he : Measurable (reframe e)) : MeasurableEmbedding (reframe e) := by
  let : MetricSpace M := metrizableSpaceMetric M
  apply he.measurableEmbedding
  have hi : Function.LeftInverse (reframe fun q => (e q).symm) (reframe e) := by
    intro z
    simp [reframe]
  exact hi.injective

/-- Transfer a whole patch to reference coordinates. Orthogonality leaves
the punctured tube invariant even for a discontinuous frame comparison. -/
theorem reframe_patch (hr : Continuous R) (ho : IsOpen U)
    (he : Measurable (reframe e)) {c : Y}
    (h : (f ∘ reframe e) =ᵐ[(μ.prod volume).restrict (punctured m R U)] fun _ => c) :
    f =ᵐ[(μ.prod volume).restrict (punctured m R U)] fun _ => c := by
  have hm := (punctured_open m hr ho).measurableSet
  rw [Filter.EventuallyEq, ae_restrict_iff' hm] at h ⊢
  rw [← (reframe_product μ he).map_eq, (reframe_embedding he).ae_map_iff]
  filter_upwards [h] with z hz
  intro hz'
  exact hz (by simpa [punctured, reframe] using hz')

variable [Measure.IsOpenPosMeasure μ] [Nonempty Y]

/-- In a single connected field patch the local comparisons determine a
single constant before applying the frame change. -/
theorem patch_constant (hd : 2 ≤ m) (hr : Continuous R) (hp : ∀ q, 0 < R q)
    (ho : IsOpen U) (hu : IsConnected U) (he : Measurable (reframe e))
    (h : ∀ z ∈ punctured m R U, ∃ (s : Set (M × Fibre m)) (c : Y),
      IsOpen s ∧ z ∈ s ∧ ∀ᵐ w ∂(μ.prod volume), w ∈ s → f (reframe e w) = c) :
    ∃ c : Y, f =ᵐ[(μ.prod volume).restrict (punctured m R U)] fun _ => c := by
  have hl : ∃ c : Y, (f ∘ reframe e) =ᵐ[(μ.prod volume).restrict
      (punctured m R U)] fun _ => c := by
    apply Law.connected_constant (punctured_connected hd hr hp hu)
      (fun _ hs hn _ => hs.measure_pos _ hn)
    intro z hz
    obtain ⟨s,c,hs,hzs,hc⟩ := h z hz
    have hs' := hs.inter (punctured_open m hr ho)
    refine ⟨s ∩ punctured m R U, c, hs', ⟨hzs,hz⟩, inter_subset_right, ?_⟩
    apply (ae_restrict_iff' hs'.measurableSet).mpr
    filter_upwards [hc] with w hw
    exact fun hw' => hw hw'.1
  obtain ⟨c, hc⟩ := hl
  exact ⟨c, reframe_patch hr ho he hc⟩

variable [ConnectedSpace M]

/-- In the common measurable coordinates the sets supporting the whole-patch
assertions are open. This auxiliary product topology is used only for
gluing those assertions and makes no continuity demand on the comparisons. -/
theorem punctured_constant (hd : 2 ≤ m) (hr : Continuous R)
    (hp : ∀ q, 0 < R q) (h : AtlasConst μ R f) :
    ∃ c : Y, f =ᵐ[(μ.prod volume).restrict (punctured m R univ)] fun _ => c := by
  apply Law.connected_constant (punctured_connected hd hr hp isConnected_univ)
    (fun _ hs hn _ => hs.measure_pos _ hn)
  intro z hz
  obtain ⟨U,e,ho,hu,hzu,he,hl⟩ := h z.1
  obtain ⟨c,hc⟩ := patch_constant hd hr hp ho hu he hl
  exact ⟨punctured m R U, c, punctured_open m hr ho, ⟨hzu,hz.2⟩,
    fun w hw => ⟨mem_univ _,hw.2⟩, hc⟩

/-- The zero section can be discarded under the canonical measure. -/
theorem atlas_constant (hd : 2 ≤ m) (hr : Continuous R)
    (hp : ∀ q, 0 < R q) (h : AtlasConst μ R f) :
    ∃ c : Y, f =ᵐ[canonical m μ R W] fun _ => c := by
  obtain ⟨c,hc⟩ := punctured_constant hd hr hp h
  rw [Filter.EventuallyEq, ae_restrict_iff' (punctured_open m hr isOpen_univ).measurableSet] at hc
  have hac : canonical m μ R W ≪ μ.prod volume :=
    Measure.smul_absolutelyContinuous.trans
      (Measure.absolutelyContinuous_of_le Measure.restrict_le_self)
  have ht : ∀ᵐ z ∂canonical m μ R W, z ∈ tube m R :=
    Measure.ae_smul_measure (ae_restrict_mem (tube_measurable m hr.measurable)) _
  have hz : ∀ᵐ z ∂canonical m μ R W, z.2 ≠ 0 := by
    rw [ae_iff]
    exact zero_section_null (by omega : 0 < m) μ R W (fun _ hh => not_not.mp hh)
  refine ⟨c, ?_⟩
  filter_upwards [ht, hz, hc.filter_mono hac.ae_le] with z hzt hzn he
  exact he ⟨mem_univ _,hzt,hzn⟩

variable [IsFiniteMeasure μ]

/-- The volume, its normalising constant and the normalised law. -/
theorem atlas_normalisation (m : ℕ) (hr : Continuous R) (hp : ∀ q, 0 < R q) (hw : 0 < W) :
    0 < Z m μ R W ∧ canonical m μ R W univ = ENNReal.ofReal (Z m μ R W) ∧
      IsProbabilityMeasure (law m μ R W) := by
  have hi : Integrable (fun q => R q ^ m) μ :=
    (hr.pow m).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hm := isOpen_univ.measure_pos μ univ_nonempty
  exact ⟨Z_pos hp hi hm hw, canonical_volume hr.measurable hp hi hw,
    probability hr.measurable hp hi hm hw⟩

variable {ν : Measure (M × Fibre m)} [IsProbabilityMeasure ν]

theorem atlas_unique_ennreal (hd : 2 ≤ m) (hr : Continuous R)
    (hp : ∀ q, 0 < R q) (hw : 0 < W) {f : M × Fibre m → ENNReal}
    (hn : ν = (canonical m μ R W).withDensity f) (h : AtlasConst μ R f) :
    ν = law m μ R W := by
  obtain ⟨c,hc⟩ := atlas_constant (W := W) hd hr hp h
  have hi : Integrable (fun q => R q ^ m) μ :=
    (hr.pow m).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  exact unique_constant_density hr.measurable hp hi hw hn hc

theorem atlas_unique (hd : 2 ≤ m) (hr : Continuous R)
    (hp : ∀ q, 0 < R q) (hw : 0 < W) {f : M × Fibre m → ℝ}
    (hn : ν = (canonical m μ R W).withDensity (fun z => ENNReal.ofReal (f z)))
    (h : AtlasConst μ R f) : ν = law m μ R W := by
  obtain ⟨c,hc⟩ := atlas_constant (W := W) hd hr hp h
  have hi : Integrable (fun q => R q ^ m) μ :=
    (hr.pow m).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  apply unique_constant_density hr.measurable hp hi hw hn (c := ENNReal.ofReal c)
  filter_upwards [hc] with z hz
  exact congrArg ENNReal.ofReal hz

end PC6472.Multi
