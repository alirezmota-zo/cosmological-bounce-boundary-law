import Periodic
import BoundaryGeometry
import Answer
import Conditioning

/-! PC-6472. The one-field statement, including the physical selection rule,
the exact probability, crossing in the larger spacetime and the exit event. -/
noncomputable section
open MeasureTheory Filter Set Real
open scoped ContDiff Topology
namespace PC6472
open Boundary Matching

/-- A complete trajectory and its past boundary as seen by every moving
past-directed null or unit timelike direction in the expanding phase. -/
def Geometry (z : ℝ → State) : Prop :=
  Geodesics.Complete (a ∘ z) (H ∘ z) ∧
  ∀ (g : BGV.Kind) (k : ℝ) (c : Geodesics.State),
    Geodesics.Tangent c → Geodesics.PastDirected (a ∘ z) g k c →
    0 < Geodesics.time c → ∀ r : ℝ, ∃! x : ℝ → Geodesics.State,
      x r = c ∧ Geodesics.Geodesic (a ∘ z) (H ∘ z) x univ ∧
      ∃! s, Geodesics.PastLimit (a ∘ z) g k x r s

/-- Positive parameters and two quantitative inequalities are the only
model hypotheses. Admissibility quantifies over actual changes to V. -/
theorem main {κ m A F : ℝ} (hk : 0 < κ) (hm : 0 < m) (hA : 0 < A) (hF : 0 < F)
    (hwide : 12 ≤ κ * F ^ 2) (hsmall : m ≤ A / (80 * κ * F ^ 2)) (N : ℝ) :
    let V := potential m A F
    let L := 2 * π * F
    let μ := Law.period L
    let R := fun q => Momentum.radius κ (V q)
    let W := 2 * π ^ 2
    let Z := Law.Z μ R W
    let P := Law.law μ R W
    0 < Z ∧ Z = W * 2 * (√(2 / κ)) ^ 3 * (L / √(m * (m + A))) ∧
    CanonicalForm.area μ κ V = Law.canonical μ R W ∧
    Function.Periodic V L ∧ IsProbabilityMeasure P ∧ (∀ᵐ z ∂P, Enters κ V z) ∧
    (∀ ν : Measure Frame.Plane, Physics.Admissible κ L V ν ↔ ν = P) ∧
    (∀ D : Set ℝ, MeasurableSet D → ∀ s t : ℝ, -1 ≤ s → s ≤ t → t ≤ 1 →
      P (Law.band R D s t) =
        ENNReal.ofReal (((t - s) * ∫ q in D, R q ∂μ) / (2 * ∫ q, R q ∂μ))) ∧
    ∃ T > (1 : ℝ), exp N < 1 + κ * A * T ^ 2 / 12 ∧
      IsOpen (patch κ m A F T) ∧
      (let β := W * coneSlope A F T * coneRadius A F T ^ 2 / Z * (√(3 / (2 * κ * (m + A)))) ^ 3
       0 < β ∧ ENNReal.ofReal β < P (patch κ m A F T)) ∧
      ∀ p ∈ patch κ m A F T, ∃ (b : State) (z : ℝ → State),
        Datum κ V p b ∧ LongHistory κ m A F T b z ∧
        (Tendsto (rho V ∘ z) atTop (𝓝 m) ∧ Tendsto (rho V ∘ z) atBot (𝓝 m)) ∧ Geometry z ∧
        ∀ p : Geodesics.Ambient, ‖p.2‖ = 1 → Nonempty (Geodesics.Axes p) ∧
          ∀ B : Geodesics.Axes p, Geodesics.EinsteinScalarAt (a ∘ z) (H ∘ z)
            (φ ∘ z) (v ∘ z) V κ B := by
  intro V L μ R W Z P
  obtain ⟨hZ,heq,hprob,he,_,T,hT,hN,ho,hbound,hpatch⟩ := pc6472 hk hm hA hF hwide hsmall N
  have hv : ContDiff ℝ ∞ V := by unfold V potential; fun_prop
  have hpos : ∀ q, 0 < V q := fun q => hm.trans_le (potential_floor hA.le F q)
  have hL : 0 < L := by unfold L; positivity
  refine ⟨hZ,heq,CanonicalForm.area_eq_canonical μ hk hv hpos,
    Physics.cosine_periodic m A hF,hprob,he,?_,?_,T,hT,hN,ho,hbound,?_⟩
  · have hmid : 0 < π * F := by positivity
    have hnc : ∃ q ∈ Ioo 0 L, deriv V q ≠ 0 :=
      ⟨π * F / 2, ⟨half_pos hmid, by unfold L; linarith⟩,
        (potential_downhill hA hF (half_pos hmid) (half_lt_self hmid)).ne⟩
    intro ν
    exact ⟨Physics.selected hk hv hpos hnc,fun e => e.symm ▸
      (show Physics.Admissible κ L V P from Physics.admissible hk hL hv.continuous hpos)⟩
  · have hr : Continuous R := continuous_const.div hv.continuous (fun q => (hpos q).ne')
    intro D hD s t hs hst ht
    exact Law.joint_law hr.measurable (fun q => Momentum.radius_pos hk (hpos q))
      (Law.period_integrable L hr) (Law.period_pos hL) (by unfold W; positivity) hD hs hst ht
  · intro p hp
    obtain ⟨b,z,hb,hz,hρ,_⟩ := hpatch p hp
    exact ⟨b,z,hb,hz,hρ,⟨hz.geodesically_complete hb.2.2.1,
      fun g _ c ht hd hc r => hz.past_limit hb.2.2.1 g c ht hd hc r⟩,
      (hz.spacetime hb.2.2.1).2.2⟩

end PC6472
