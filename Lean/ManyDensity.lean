import ManyTransport
import ManyModel

/-!
# Reading integrable densities in a field chart

The canonical density is extended by zero outside the admissible marks
over the chart target. The coordinate formula for field volume and a
positive lower bound for its weight give integrability of this extension.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace PC6472.Multi
open BallLaw
variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M]
    {μ : Measure M} {m : ℕ} {R : M → ℝ} {W : ℝ} {f : M × Fibre m → ℝ}

omit [TopologicalSpace M] in
theorem density_integrable {ν : Measure (M × Fibre m)} [IsProbabilityMeasure ν]
    (hf : Measurable f) (hp : ∀ z, 0 ≤ f z)
    (hn : ν = (canonical m μ R W).withDensity (fun z => ENNReal.ofReal (f z))) :
    Integrable f (canonical m μ R W) := by
  apply (lintegral_ofReal_ne_top_iff_integrable hf.aestronglyMeasurable
    (Eventually.of_forall hp)).mp
  have h := measure_ne_top ν univ
  rwa [hn,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ] at h

namespace Patch
variable (P : Patch M μ m)

/-- The extension is zero both outside the field chart and outside
the admissible momentum ball within it. -/
def density (R : M → ℝ) (f : M × Fibre m → ℝ) : Mark (Fibre m) → ℝ :=
  {z : Mark (Fibre m) | z.1 ∈ P.c.target ∧ ‖z.2‖ < R (P.c.symm z.1)}.indicator (P.read f)

theorem open_tube (hr : Continuous R) :
    IsOpen {z : Mark (Fibre m) | z.1 ∈ P.c.target ∧ ‖z.2‖ < R (P.c.symm z.1)} := by
  apply isOpen_iff_mem_nhds.mpr
  intro z hz
  have hR := hr.continuousAt.comp ((P.c.continuousAt_symm hz.1).comp continuousAt_fst)
  exact inter_mem (continuousAt_fst.preimage_mem_nhds (P.c.open_target.mem_nhds hz.1))
    (continuousAt_snd.norm.eventually_lt hR hz.2)

theorem localConst_of_density (hr : Continuous R)
    (h : ∀ z ∈ punctured m (R ∘ P.c.symm) P.c.target, ∃ s : Set (Mark (Fibre m)),
      IsOpen s ∧ z ∈ s ∧ ∃ b : ℝ, ∀ᵐ y ∂volume, y ∈ s → P.density R f y = b) :
    P.LocalConst R f := by
  intro z hz
  obtain ⟨s,hs,hzs,b,hb⟩ := h z hz
  refine ⟨_,hs.inter (P.open_tube hr),⟨hzs,hz.1,hz.2.1⟩,b,?_⟩
  filter_upwards [hb] with y hy
  intro hym
  exact (indicator_of_mem hym.2 (P.read f)).symm.trans (hy hym.1)

variable [BorelSpace M] [SFinite μ]

/-- The two coordinate transformations cancel on the chart source.
This avoids any global measurability requirement for the inverse chart. -/
private theorem integrable_read_map (hf : Integrable f (μ.prod volume)) :
    Integrable (P.read f) (((μ.prod volume).restrict (P.c.source ×ˢ (univ : Set (Fibre m)))).map
      (Prod.map P.c id)) := by
  let S := P.c.source ×ˢ (univ : Set (Fibre m))
  let T := P.c.target ×ˢ (univ : Set (Fibre m))
  let H := (μ.prod volume).restrict S
  let q : M × Fibre m → Mark (Fibre m) := Prod.map P.c id
  let u : Mark (Fibre m) → M × Fibre m := Prod.map P.c.symm id
  have hq : AEMeasurable q H := by
    have hc : AEMeasurable P.c (μ.restrict P.c.source) :=
      P.c.continuousOn.aemeasurable P.c.open_source.measurableSet
    unfold H S
    rw [← Measure.restrict_prod_eq_prod_univ]
    exact hc.prodMap measurable_id.aemeasurable
  have hu' : AEMeasurable u (volume.restrict T) := by
    have hc : AEMeasurable P.c.symm (volume.restrict P.c.target) :=
      P.c.symm.continuousOn.aemeasurable P.c.open_target.measurableSet
    unfold T
    rw [Measure.volume_eq_prod (Fibre m) (Fibre m),← Measure.restrict_prod_eq_prod_univ]
    exact hc.prodMap measurable_id.aemeasurable
  have hu : AEMeasurable u (H.map q) := by
    unfold H S q
    rw [P.map_volume]
    exact hu'.mono_ac (withDensity_absolutelyContinuous _ _)
  have hcomp : u ∘ q =ᵐ[H] id := by
    have hs : MeasurableSet S := P.c.open_source.measurableSet.prod MeasurableSet.univ
    filter_upwards [ae_restrict_mem hs] with z hz
    exact Prod.ext (P.c.left_inv hz.1) rfl
  have he : (H.map q).map u = H := by
    rw [hu.map_map_of_aemeasurable hq,Measure.map_congr hcomp,Measure.map_id]
  have hg := ((reframe_product μ P.measurable).integrable_comp hf.aestronglyMeasurable).mpr hf
  change Integrable ((f ∘ reframe P.e) ∘ u) (H.map q)
  apply Integrable.comp_aemeasurable _ hu
  rw [he]
  exact hg.mono_measure Measure.restrict_le_self

private theorem integrable_read {c : ℝ} (hc : 0 < c) (hl : ∀ q ∈ P.c.target, c ≤ P.w q)
    (hf : Integrable f (μ.prod volume)) :
    IntegrableOn (P.read f) (P.c.target ×ˢ (univ : Set (Fibre m))) volume := by
  have hi := P.integrable_read_map hf
  rw [P.map_volume] at hi
  apply (integrable_smul_measure (ENNReal.ofReal_pos.mpr hc).ne' ENNReal.ofReal_ne_top).mp
  apply hi.mono_measure
  rw [← withDensity_const]
  apply withDensity_mono
  have hs := P.c.open_target.measurableSet.prod
    (MeasurableSet.univ : MeasurableSet (univ : Set (Fibre m)))
  filter_upwards [ae_restrict_mem hs] with z hz using ENNReal.ofReal_le_ofReal (hl z.1 hz.1)

/-- The bound applies on the chart target only. Norm preservation in
the fibre identifies the reference and chart momentum tests. -/
theorem density_integrable (hr : Continuous R) (hw : 0 < W)
    {c : ℝ} (hc : 0 < c) (hl : ∀ q ∈ P.c.target, c ≤ P.w q)
    (hf : Integrable f (canonical m μ R W)) :
    Integrable (P.density R f) volume := by
  have ht : IntegrableOn f (tube m R) (μ.prod volume) :=
    (integrable_smul_measure (ENNReal.ofReal_pos.mpr (pow_pos hw m)).ne'
      ENNReal.ofReal_ne_top).mp hf
  have hi := P.integrable_read hc hl (ht.integrable_indicator (tube_measurable m hr.measurable))
  have hs := P.c.open_target.measurableSet.prod
    (MeasurableSet.univ : MeasurableSet (univ : Set (Fibre m)))
  apply (hi.integrable_indicator hs).congr
  apply Eventually.of_forall
  intro z
  by_cases hz : z.1 ∈ P.c.target
  · simp [density,read,indicator,hz,tube,reframe]
  · simp [density,indicator,hz]

theorem density_locallyIntegrable (hr : Continuous R) (hw : 0 < W)
    {c : ℝ} (hc : 0 < c) (hl : ∀ q ∈ P.c.target, c ≤ P.w q)
    (hf : Integrable f (canonical m μ R W)) :
    LocallyIntegrable (P.density R f) volume :=
  (P.density_integrable hr hw hc hl hf).locallyIntegrable

end Patch
end PC6472.Multi
