import ManyLocal
import ManyReference
import ManyVolume
import ManyUnique
import ManyPotential

/-!
# The marked probability on an atlas

A reference frame for measurement and a field volume are constructed
from the geometry. Blindness is an explicit stationarity requirement
on a probability density. It is tested separately in each smooth chart.
-/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ContDiff ENNReal
namespace PC6472.Multi
open BallLaw
namespace Geometry
variable {M : Type} [TopologicalSpace M] [MeasurableSpace M] {m : ℕ} {V : M → ℝ}
    (G : Geometry M m V) {μ : Measure M} {κ W : ℝ}

/-- The Riemannian volume density in the chosen field coordinates. -/
def FieldVolume (μ : Measure M) : Prop :=
  ∀ i, (μ.restrict (G.c i).source).map (G.c i) =
    (volume.restrict (G.c i).target).withDensity (fun z => ENNReal.ofReal (G.w i z))

theorem volume_exists [BorelSpace M] [T2Space M] [CompactSpace M] :
    ∃ μ : Measure M, IsFiniteMeasure μ ∧ μ.IsOpenPosMeasure ∧ G.FieldVolume μ :=
  chart_volume_exists G.c G.d G.w G.covers G.dom G.dw G.weight G.transition

theorem liouville (hμ : G.FieldVolume μ) (i : M) (hw : 0 < W)
    {s : Set (Mark (Fibre m))} (hs : MeasurableSet s)
    (hu : ∀ z ∈ s, inside (G.d i) κ (G.U i) z) :
    volume ((G.d i).canonicalCoordinates W '' s) =
      canonical m ((μ.restrict (G.c i).source).map (G.c i)) (radius κ (G.U i)) W s := by
  have hw' : ∀ q ∈ (G.d i).U, G.w i q = (G.d i).volumeWeight q := by
    rw [G.dom]; exact G.weight i
  rw [Chart.liouville_canonical (G.d i) hw hs hu, (G.d i).baseVolume_eq hw', G.dom, hμ]

theorem unique_volume [BorelSpace M] [T2Space M] [CompactSpace M] :
    ∃! μ : Measure M, G.FieldVolume μ := by
  obtain ⟨μ,_,_,hμ⟩ := G.volume_exists
  exact ⟨μ,hμ,fun ν hν => chart_volume_unique G.c G.covers (fun i => (hν i).trans (hμ i).symm)⟩

local instance product_haar (n : ℕ) :
    (volume : Measure (Mark (Fibre n))).IsAddHaarMeasure := by
  rw [Measure.volume_eq_prod (Fibre n) (Fibre n)]
  infer_instance

namespace Reference
variable {G} (A : G.Reference)

def patch (hμ : G.FieldVolume μ) (i : M) : Patch M μ m :=
  ⟨G.c i,G.connected i,A.e i,A.measurable i,G.w i,G.dw i,G.weight_pos i,hμ i⟩

/-- An absolutely continuous probability subject to the
comparison postulate. No response or spanning condition occurs here. -/
def Admissible (hμ : G.FieldVolume μ) (κ W : ℝ) (ν : Measure (M × Fibre m)) : Prop :=
  IsProbabilityMeasure ν ∧ ∃ f : M × Fibre m → ℝ, Measurable f ∧ (∀ z, 0 ≤ f z) ∧
    ν = (canonical m μ (radius κ V) W).withDensity (fun z => ENNReal.ofReal (f z)) ∧
      ∀ i, Blind volume (G.d i) κ (G.U i) (G.w i)
        ((A.patch hμ i).density (radius κ V) f)

variable [BorelSpace M] [T2Space M] [CompactSpace M] [SecondCountableTopology M]
    [ConnectedSpace M] [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]

omit [T2Space M] [SecondCountableTopology M] in
theorem admissible (hμ : G.FieldVolume μ) (hk : 0 < κ) (hw : 0 < W) :
    A.Admissible hμ κ W (law m μ (radius κ V) W) := by
  obtain ⟨hz,_,hp,_⟩ := compact_law m (isOpen_univ.measure_pos μ univ_nonempty)
    G.continuous G.pos hk hw
  refine ⟨hp,fun _ => (Z m μ (radius κ V) W)⁻¹,measurable_const,
    fun _ => inv_nonneg.mpr hz.le,?_,?_⟩
  · rw [withDensity_const, ENNReal.ofReal_inv_of_pos hz]; rfl
  · intro i
    refine blind_congr ?_ (blind_constant _ _ _ (G.dw i) (Z m μ (radius κ V) W)⁻¹)
    intro z hz
    have he := G.chart_mark.mp hz
    rw [Patch.density,indicator_of_mem (show z ∈ {z : Mark (Fibre m) | z.1 ∈ (A.patch hμ i).c.target ∧
      ‖z.2‖ < radius κ V ((A.patch hμ i).c.symm z.1)} from he)]
    rfl

theorem selected (hd : 2 ≤ m) (hμ : G.FieldVolume μ) (hk : 0 < κ) (hw : 0 < W)
    {ν : Measure (M × Fibre m)} (hν : A.Admissible hμ κ W ν) :
    ν = law m μ (radius κ V) W := by
  obtain ⟨hp,f,hf,hpos,hn,hb⟩ := hν
  have hr : Continuous (radius κ V) := continuous_const.div G.continuous (fun q => (G.pos q).ne')
  have hi := density_integrable hf hpos hn
  apply atlas_unique hd hr (fun q => Momentum.radius_pos hk (G.pos q)) hw hn
  apply Patch.atlas_const
  intro i
  let P := A.patch hμ i
  refine ⟨P,G.covers i,P.localConst_of_density hr ?_⟩
  obtain ⟨c,hc,hl⟩ := G.lower i
  have hloc := P.density_locallyIntegrable hr hw hc hl hi
  intro z hz
  have hwp : ∀ q ∈ (G.d i).U, 0 < G.w i q := by rw [G.dom]; exact G.weight_pos i
  have hz' : inside (G.d i) κ (G.U i) z := G.chart_mark.mpr ⟨hz.1,hz.2.1⟩
  exact local_selection hk (G.smooth i) (G.positive i) (G.dw i) hwp hloc
    (hb i) hz' (Or.inl hz.2.2)

theorem admissible_iff (hd : 2 ≤ m) (hμ : G.FieldVolume μ) (hk : 0 < κ) (hw : 0 < W)
    (ν : Measure (M × Fibre m)) :
    A.Admissible hμ κ W ν ↔ ν = law m μ (radius κ V) W :=
  ⟨A.selected hd hμ hk hw,fun he => he.symm ▸ A.admissible hμ hk hw⟩

end Reference
end Geometry
end PC6472.Multi
