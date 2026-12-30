import Experiment
import Propagation
import Boundary

/-! The scalar selection theorem needs only the postulate about physical
comparisons. The analytic representation is proved here. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace PC6472.Physics
open PC6472.Frame
variable {κ L : ℝ} {V : ℝ → ℝ} {f : Fn}

/-- The response data are constructed on the same reference trajectory
as the physical change of potential at this coupling. -/
theorem available (hk : 0 < κ) (hV : ContDiff ℝ ∞ V) (hp : ∀ t, 0 < V t)
    (hf : LocallyIntegrable f volume) (hblind : Blind κ L V f) :
    Passage.Available f (Strip.domain L (fun s => Momentum.radius κ (V s)) (deriv V)) := by
  intro z hz
  obtain ⟨Φ,hΦ,hflow⟩ := Flow.local_flow (drift_smooth κ hV) (bounce κ V z)
  obtain ⟨P,hP,hread,hret⟩ := make_chart_returns hk hV hp hz.2.1 hΦ hflow
  have hinside : inside κ L V z := ⟨hz.1,hz.2.1⟩
  have hr := near_reading hk hV hp hinside hP hread hret
  let x := fun t : ℝ => Φ (t,bounce κ V z)
  have hx : ContDiff ℝ ∞ x := hΦ.comp (contDiff_id.prodMk contDiff_const)
  have h0 : x 0 = bounce κ V z := hflow.self_of_nhds.1
  have ho : ∀ᶠ t in 𝓝 (0:ℝ), HasDerivAt x (drift κ V (x t)) t :=
    ((tendsto_id.prodMk_nhds tendsto_const_nhds).eventually hflow).mono fun _ h => h.2
  exact assemble hk hV hp hz hP hread hx h0 ho
    (readings hk hV hp hinside hP hr ho h0 hf hblind)

/-- An absolutely continuous probability on the scalar section satisfying
the weak postulate for actual potential changes. -/
def Admissible (κ L : ℝ) (V : ℝ → ℝ) (ν : Measure Plane) : Prop :=
  IsProbabilityMeasure ν ∧ ∃ f : Fn, (∀ z, 0 ≤ f z) ∧ LocallyIntegrable f volume ∧
    ν = (Law.canonical (Law.period L) (fun q => Momentum.radius κ (V q))
      (2 * Real.pi ^ 2)).withDensity (fun z => ENNReal.ofReal (f z)) ∧ Blind κ L V f

abbrev probability (κ L : ℝ) (V : ℝ → ℝ) :=
  Law.law (Law.period L) (fun q => Momentum.radius κ (V q)) (2 * Real.pi ^ 2)

theorem selected (hk : 0 < κ) (hV : ContDiff ℝ ∞ V) (hp : ∀ q, 0 < V q)
    (hnc : ∃ q ∈ Ioo 0 L, deriv V q ≠ 0) {ν : Measure Plane}
    (hν : Admissible κ L V ν) : ν = probability κ L V := by
  obtain ⟨hprob,f,_,hf,hn,hb⟩ := hν
  have hr : Continuous (fun q => Momentum.radius κ (V q)) :=
    continuous_const.div hV.continuous (fun q => (hp q).ne')
  have hg : ContDiff ℝ ∞ (deriv V) := ContDiff.deriv' (n:=∞) (by simpa using hV)
  exact Passage.selected hr (fun q => Momentum.radius_pos hk (hp q)) hg.continuous
    hnc (by positivity) hf hn (available hk hV hp hf hb)

theorem admissible (hk : 0 < κ) (hL : 0 < L) (hV : Continuous V) (hp : ∀ q, 0 < V q) :
    Admissible κ L V (probability κ L V) := by
  let μ := Law.period L
  let R := fun q => Momentum.radius κ (V q)
  let W := 2 * Real.pi ^ 2
  have hr : Continuous R := continuous_const.div hV (fun q => (hp q).ne')
  have hpos : ∀ q, 0 < R q := fun q => Momentum.radius_pos hk (hp q)
  have hi := Law.period_integrable L hr
  have hw : 0 < W := by unfold W; positivity
  have hz := Law.Z_pos hpos hi (Law.period_pos hL) hw
  refine ⟨Law.law_probability hr.measurable hpos hi (Law.period_pos hL) hw,
    fun _ => (Law.Z μ R W)⁻¹,fun _ => inv_nonneg.mpr hz.le,locallyIntegrable_const _,
    ?_,blind_constant _ _ _ _⟩
  rw [withDensity_const, ENNReal.ofReal_inv_of_pos hz]
  rfl

theorem unique_law (hk : 0 < κ) (hV : ContDiff ℝ ∞ V) (hp : ∀ q, 0 < V q)
    (hnc : ∃ q ∈ Ioo 0 L, deriv V q ≠ 0) :
    ∃! ν : Measure Plane, Admissible κ L V ν := by
  have hL := hnc.choose_spec.1.1.trans hnc.choose_spec.1.2
  exact ⟨_,admissible hk hL hV.continuous hp,fun _ => selected hk hV hp hnc⟩

end PC6472.Physics
