import ManyAtlas
import ManyModel

/-!
# Transferring local constancy from Euclidean charts

Positions are mapped by the field chart, while the momentum components
remain in its orthonormal frame. The chart Jacobian is the field volume
density. A transfer of an almost-everywhere assertion only uses the chart
on its source, so no measurable extension across its boundary is required.
-/

noncomputable section
open MeasureTheory Set
open scoped ContDiff
namespace PC6472.Multi
open BallLaw

/-- A field chart, an orthonormal frame compared with the reference frame,
and a smooth representative of the field volume density on the target. -/
structure Patch (M : Type*) [TopologicalSpace M] [MeasurableSpace M]
    (μ : Measure M) (m : ℕ) where
  c : OpenPartialHomeomorph M (Fibre m)
  connected : IsConnected c.source
  e : M → Fibre m ≃ₗᵢ[ℝ] Fibre m
  measurable : Measurable (reframe e)
  w : Fibre m → ℝ
  smooth : ContDiff ℝ ∞ w
  pos : ∀ q ∈ c.target, 0 < w q
  chart_volume : (μ.restrict c.source).map c =
    (volume.restrict c.target).withDensity (fun q => ENNReal.ofReal (w q))

namespace Patch

variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M]
    {μ : Measure M} {m : ℕ} (P : Patch M μ m)
    {R : M → ℝ} {f : M × Fibre m → ℝ}

/-- The value in the patch frame at a Euclidean mark. Only values over the
chart target enter the comparison. -/
def read (f : M × Fibre m → ℝ) (z : Mark (Fibre m)) : ℝ :=
  f (reframe P.e (P.c.symm z.1,z.2))

/-- Euclidean input, with the order of witnesses given by local rigidity. -/
def LocalConst (R : M → ℝ) (f : M × Fibre m → ℝ) : Prop :=
  ∀ z ∈ punctured m (R ∘ P.c.symm) P.c.target, ∃ s : Set (Mark (Fibre m)),
    IsOpen s ∧ z ∈ s ∧ ∃ b : ℝ, ∀ᵐ y ∂volume, y ∈ s → P.read f y = b

theorem read_at {x : M × Fibre m} (hx : x.1 ∈ P.c.source) :
    P.read f (Prod.map P.c id x) = f (reframe P.e x) := by
  simp [read, P.c.left_inv hx]

theorem punctured_map {x : M × Fibre m} (hx : x ∈ punctured m R P.c.source) :
    Prod.map P.c id x ∈ punctured m (R ∘ P.c.symm) P.c.target := by
  exact ⟨P.c.map_source hx.1, by simpa [P.c.left_inv hx.1] using hx.2.1, hx.2.2⟩

variable [OpensMeasurableSpace M] [SFinite μ]

/-- The Jacobian of the full chart is the weight of the field chart alone. -/
theorem map_volume :
    ((μ.prod volume).restrict (P.c.source ×ˢ (univ : Set (Fibre m)))).map (Prod.map P.c id) =
      (volume.restrict (P.c.target ×ˢ (univ : Set (Fibre m)))).withDensity
        (fun z => ENNReal.ofReal (P.w z.1)) := by
  have hc : AEMeasurable P.c (μ.restrict P.c.source) :=
    P.c.continuousOn.aemeasurable P.c.open_source.measurableSet
  rw [← Measure.restrict_prod_eq_prod_univ,
    ← Measure.map_prod_map_of_aemeasurable _ _ hc measurable_id.aemeasurable,
    Measure.map_id, P.chart_volume, prod_withDensity_left P.smooth.continuous.measurable.ennreal_ofReal,
    Measure.restrict_prod_eq_prod_univ, Measure.volume_eq_prod (Fibre m) (Fibre m)]

/-- Strict positivity on the target identifies both classes of null sets. -/
theorem ae_volume {A : Mark (Fibre m) → Prop} :
    (∀ᵐ z ∂((μ.prod volume).restrict (P.c.source ×ˢ (univ : Set (Fibre m)))).map
      (Prod.map P.c id), A z) ↔ ∀ᵐ z ∂volume, z.1 ∈ P.c.target → A z := by
  have hm := P.c.open_target.measurableSet.prod
    (MeasurableSet.univ : MeasurableSet (univ : Set (Fibre m)))
  have hw : Measurable (fun z : Mark (Fibre m) => ENNReal.ofReal (P.w z.1)) :=
    (P.smooth.continuous.measurable.comp measurable_fst).ennreal_ofReal
  rw [P.map_volume, ae_withDensity_iff hw, ae_restrict_iff' hm]
  constructor
  · intro h
    filter_upwards [h] with z hz
    exact fun ht => hz ⟨ht, mem_univ _⟩ (ENNReal.ofReal_pos.mpr (P.pos _ ht)).ne'
  · intro h
    filter_upwards [h] with z hz
    exact fun ht _ => hz ht.1

/-- Pull back an almost-everywhere statement on the target. The predicate
itself need not be measurable. -/
theorem pull {A : Mark (Fibre m) → Prop}
    (h : ∀ᵐ z ∂volume, z.1 ∈ P.c.target → A z) :
    ∀ᵐ x ∂(μ.prod volume), x.1 ∈ P.c.source → A (Prod.map P.c id x) := by
  have hc : AEMeasurable P.c (μ.restrict P.c.source) :=
    P.c.continuousOn.aemeasurable P.c.open_source.measurableSet
  have hf : AEMeasurable (Prod.map P.c id)
      ((μ.prod volume).restrict (P.c.source ×ˢ (univ : Set (Fibre m)))) := by
    rw [← Measure.restrict_prod_eq_prod_univ]
    exact hc.prodMap measurable_id.aemeasurable
  have ht := ae_of_ae_map hf ((P.ae_volume (A := A)).mpr h)
  rw [ae_restrict_iff' (P.c.open_source.measurableSet.prod MeasurableSet.univ)] at ht
  filter_upwards [ht] with x hx
  exact fun hs => hx ⟨hs, mem_univ _⟩

/-- A Euclidean comparison at every nonzero momentum gives the patch
comparison used to assemble the canonical law. -/
theorem transport (h : P.LocalConst R f) :
    ∀ x ∈ punctured m R P.c.source, ∃ (u : Set (M × Fibre m)) (b : ℝ),
      IsOpen u ∧ x ∈ u ∧ ∀ᵐ v ∂(μ.prod volume), v ∈ u → f (reframe P.e v) = b := by
  intro x hx
  obtain ⟨s,hs,hxs,b,hb⟩ := h _ (P.punctured_map hx)
  have hc : ContinuousOn (Prod.map P.c id) (P.c.source ×ˢ (univ : Set (Fibre m))) :=
    P.c.continuousOn.prodMap continuousOn_id
  refine ⟨_, b, hc.isOpen_inter_preimage (P.c.open_source.prod isOpen_univ) hs,
    ⟨⟨hx.1,mem_univ _⟩,hxs⟩, ?_⟩
  have hp := P.pull (A := fun z => z ∈ s → P.read f z = b) (hb.mono fun _ h _ => h)
  filter_upwards [hp] with v hv
  intro hvu
  exact (P.read_at (f := f) hvu.1.1).symm.trans (hv hvu.1.1 hvu.2)

theorem atlas_const (h : ∀ x : M, ∃ P : Patch M μ m, x ∈ P.c.source ∧ P.LocalConst R f) :
    AtlasConst μ R f := by
  intro x
  obtain ⟨P,hx,hP⟩ := h x
  exact ⟨P.c.source, P.e, P.c.open_source, P.connected, hx, P.measurable, P.transport hP⟩

end Patch
end PC6472.Multi
