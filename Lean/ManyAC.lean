import SeveralFields
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral

/-! Independence from a choice of density. We use the ordinary
measure-theoretic definition of absolute continuity and quantify over
every nonnegative real representative of its Radon-Nikodym derivative. -/

noncomputable section
open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal
namespace PC6472.Multi
open BallLaw

theorem ac_density {X : Type} [MeasurableSpace X] {ν L : Measure X}
    [IsFiniteMeasure ν] [IsFiniteMeasure L] :
    ν ≪ L ↔ ∃ f : X → ℝ, Measurable f ∧ (∀ x, 0 ≤ f x) ∧
      ν = L.withDensity (fun x => ENNReal.ofReal (f x)) := by
  constructor
  · intro h
    refine ⟨fun x => (ν.rnDeriv L x).toReal,(ν.measurable_rnDeriv L).ennreal_toReal,
      fun _ => ENNReal.toReal_nonneg,(ν.withDensity_rnDeriv_eq L h).symm.trans ?_⟩
    apply withDensity_congr_ae
    filter_upwards [ν.rnDeriv_lt_top L] with x hx using (ENNReal.ofReal_toReal hx.ne).symm
  · rintro ⟨f,_,_,he⟩
    rw [he]
    exact withDensity_absolutelyContinuous _ _

theorem same_density {X : Type} [MeasurableSpace X] {L : Measure X} [IsFiniteMeasure L]
    {f g : X → ℝ} (hf : Measurable f) (hg : Measurable g) (hp : ∀ x, 0 ≤ f x)
    (hq : ∀ x, 0 ≤ g x) (he : L.withDensity (fun x => ENNReal.ofReal (f x)) =
      L.withDensity (fun x => ENNReal.ofReal (g x))) : f =ᵐ[L] g := by
  have ha := (withDensity_eq_iff_of_sigmaFinite hf.ennreal_ofReal.aemeasurable
    hg.ennreal_ofReal.aemeasurable).mp he
  filter_upwards [ha] with x hx using (ENNReal.ofReal_eq_ofReal_iff (hp x) (hq x)).mp hx

variable {M : Type} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
    {m : ℕ} {μ : Measure M} {R : M → ℝ} {V : M → ℝ} {κ W : ℝ}
    {f g : M × Fibre m → ℝ}

theorem Patch.density_ae [SFinite μ] (P : Patch M μ m) (hr : Continuous R) (hw : 0 < W)
    (h : f =ᵐ[canonical m μ R W] g) : P.density R f =ᵐ[volume] P.density R g := by
  let S := P.c.source ×ˢ (univ : Set (Fibre m))
  let H := (μ.prod volume).restrict S
  let q : M × Fibre m → Mark (Fibre m) := Prod.map P.c id
  let u : Mark (Fibre m) → M × Fibre m := Prod.map P.c.symm id
  have hq : AEMeasurable q H := by
    have hc := P.c.continuousOn.aemeasurable (μ := μ) P.c.open_source.measurableSet
    unfold H S
    rw [← Measure.restrict_prod_eq_prod_univ]
    exact hc.prodMap measurable_id.aemeasurable
  have hu : AEMeasurable u (H.map q) := by
    have hc : AEMeasurable P.c.symm (volume.restrict P.c.target) :=
      P.c.symm.continuousOn.aemeasurable P.c.open_target.measurableSet
    unfold H S q
    rw [P.map_volume]
    apply AEMeasurable.mono_ac _ (withDensity_absolutelyContinuous _ _)
    rw [Measure.volume_eq_prod (Fibre m) (Fibre m),← Measure.restrict_prod_eq_prod_univ]
    exact hc.prodMap measurable_id.aemeasurable
  have hcomp : u ∘ q =ᵐ[H] id := by
    have hs : MeasurableSet S := P.c.open_source.measurableSet.prod MeasurableSet.univ
    filter_upwards [ae_restrict_mem hs] with z hz using Prod.ext (P.c.left_inv hz.1) rfl
  have he : (H.map q).map u = H := by
    rw [hu.map_map_of_aemeasurable hq,Measure.map_congr hcomp,Measure.map_id]
  have hh : ∀ᵐ x ∂(H.map q).map u, reframe P.e x ∈ tube m R →
      f (reframe P.e x) = g (reframe P.e x) := by
    rw [he]
    apply ae_restrict_of_ae
    have hb : ∀ᵐ z ∂μ.prod volume, z ∈ tube m R → f z = g z := by
      apply (ae_restrict_iff' (tube_measurable m hr.measurable)).mp
      rw [EventuallyEq,canonical,ae_iff,smul_apply,smul_eq_mul,mul_eq_zero] at h
      exact ae_iff.mpr (h.resolve_left (ENNReal.ofReal_pos.mpr (pow_pos hw m)).ne')
    exact (reframe_product μ P.measurable).quasiMeasurePreserving.ae hb
  have hi := (P.ae_volume (A := fun z => reframe P.e (u z) ∈ tube m R →
      f (reframe P.e (u z)) = g (reframe P.e (u z)))).mp (ae_of_ae_map hu hh)
  filter_upwards [hi] with z hz
  unfold density
  by_cases ha : z.1 ∈ P.c.target ∧ ‖z.2‖ < R (P.c.symm z.1)
  · rw [indicator_of_mem (show z ∈ {x : Mark (Fibre m) | x.1 ∈ P.c.target ∧
      ‖x.2‖ < R (P.c.symm x.1)} from ha),indicator_of_mem ha]
    exact hz ha.1 (by simpa [tube,u,reframe] using ha.2)
  · simp [indicator,ha]


theorem blind_ae {d : Chart (Fibre m)} {U w : Fibre m → ℝ} {F H : Mark (Fibre m) → ℝ}
    (he : F =ᵐ[volume] H) (hb : Blind volume d κ U w F) :
    Blind volume d κ U w H := by
  intro δ T P Y S hδ hc hs ht hP ho hS hi htr ψ hψ hkp hsp K hK hKU hψK
  have hd := hb δ T P Y S hδ hc hs ht hP ho hS hi htr ψ hψ hkp hsp K hK hKU hψK
  apply hd.congr_of_eventuallyEq
  refine Eventually.of_forall fun ε => integral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae he] with z hz
  rw [hz]

namespace Geometry.Reference
variable {G : Geometry M m V} (A : G.Reference)

def Stationary (hμ : G.FieldVolume μ) (κ W : ℝ) (ν : Measure (M × Fibre m)) : Prop :=
  IsProbabilityMeasure ν ∧ ν ≪ canonical m μ (radius κ V) W ∧
    ∀ f : M × Fibre m → ℝ, Measurable f → (∀ z, 0 ≤ f z) →
      ν = (canonical m μ (radius κ V) W).withDensity (fun z => ENNReal.ofReal (f z)) →
        ∀ i, Blind volume (G.d i) κ (G.U i) (G.w i)
          ((A.patch hμ i).density (radius κ V) f)

theorem stationary_iff (h : BoundaryLaw G μ κ W) (hw : 0 < W) (ν : Measure (M × Fibre m)) :
    A.Stationary h.field κ W ν ↔ ν = law m μ (radius κ V) W := by
  let L := canonical m μ (radius κ V) W
  have : IsFiniteMeasure μ := h.fin
  have : IsFiniteMeasure L := ⟨by unfold L; rw [h.total]; exact ENNReal.ofReal_lt_top⟩
  rw [← h.selection A ν]
  constructor
  · rintro ⟨hp,ha,hs⟩
    obtain ⟨f,hf,hn,he⟩ := (ac_density (L := L)).mp ha
    exact ⟨hp,f,hf,hn,he,hs f hf hn he⟩
  · rintro ⟨hp,f,hf,hn,he,hb⟩
    refine ⟨hp,(ac_density (L := L)).mpr ⟨f,hf,hn,he⟩,?_⟩
    intro g hg hg' hgν i
    have heq := same_density (L := L) hf hg hn hg' (he.symm.trans hgν)
    have hr : Continuous (radius κ V) := continuous_const.div G.continuous (fun x => (G.pos x).ne')
    exact blind_ae ((A.patch h.field i).density_ae hr hw heq) (hb i)

end Geometry.Reference

/-- The statement using absolute continuity of measures, expressed for
all representatives of the density, for the physical sphere volume. -/
theorem marked_probability [T2Space M] [CompactSpace M] [SecondCountableTopology M]
    [ConnectedSpace M] (D : Riemannian M m V) (hd : 2 ≤ m) (hk : 0 < κ) :
    ∃! μ : Measure M, (∃ G, D.Presents G) ∧
      ∀ G, D.Presents G → ∃ h : BoundaryLaw G μ κ (2 * Real.pi ^ 2),
        ∀ (A : G.Reference) (ν : Measure (M × Fibre m)),
          A.Stationary h.field κ (2 * Real.pi ^ 2) ν ↔
            ν = law m μ (radius κ V) (2 * Real.pi ^ 2) := by
  obtain ⟨μ,⟨hg,hμ⟩,hu⟩ := several_fields D hd hk
  refine ⟨μ,⟨hg,fun G hG => ⟨hμ G hG,fun A => A.stationary_iff (hμ G hG) (by positivity)⟩⟩,?_⟩
  intro ν hν
  exact hu ν ⟨hν.1,fun G hG => (hν.2 G hG).choose⟩

end PC6472.Multi
