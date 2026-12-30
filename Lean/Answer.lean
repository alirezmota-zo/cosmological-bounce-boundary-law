import Complete
import Energy
import Estimate

/-! The quantitative one-field conclusion on the explicit open patch.
The competing law clause alone requires the scalar response representation. -/
noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology
namespace PC6472.Boundary
open Matching

theorem limiting_energies {κ m A F T : ℝ} (hk : 0 < κ) (hm : 0 < m)
    (hA : 0 < A) (hF : 0 < F) (hT : 0 < T)
    {p : ℝ × ℝ} (hp : p ∈ patch κ m A F T) {b : State} {z : ℝ → State}
    (hb : Datum κ (potential m A F) p b) (hz : LongHistory κ m A F T b z) :
    Tendsto (rho (potential m A F) ∘ z) atTop (𝓝 m) ∧
    Tendsto (rho (potential m A F) ∘ z) atBot (𝓝 m) := by
  let V := potential m A F
  have hv : ∀ q, 0 < V q := fun q => hm.trans_le (potential_floor hA.le F q)
  have he : b = liftMark κ m A F p :=
    (recover (V := V) hk hv (z := p) (Law.mem_strip.mpr hp.2.1)).unique
      hb (patch_datum hk hm hA hp)
  have hcone : Cone A F T (z 0) := by rw [hz.1,he]; exact hp.2.2
  have hH : H (z 0) = 0 := by rw [hz.1]; exact hb.2.1
  obtain ⟨_,hs,hc,hh,hplus,hminus,_⟩ := hz
  exact both_energy_limits hk hm hA hF hT hcone hH hs (fun t => (hc t).2) hh hplus hminus

/-- Canonical law, matching, uniqueness from passage data, and a quantitative
complete-exit patch for any requested finite log expansion N. Parameter
lengths here refer to the reduced FLRW equations. -/
theorem pc6472 {κ m A F : ℝ} (hk : 0 < κ) (hm : 0 < m) (hA : 0 < A) (hF : 0 < F)
    (hwide : 12 ≤ κ * F ^ 2) (hsmall : m ≤ A / (80 * κ * F ^ 2)) (N : ℝ) :
    let V := potential m A F
    let L := 2 * π * F
    let μ := Law.period L
    let R := fun q => Momentum.radius κ (V q)
    let W := 2 * π ^ 2
    let Z := Law.Z μ R W
    let P := Law.law μ R W
    0 < Z ∧ Z = W * 2 * (√(2 / κ)) ^ 3 * (L / √(m * (m + A))) ∧
    IsProbabilityMeasure P ∧ (∀ᵐ z ∂P, Enters κ V z) ∧
    (∀ (ν : Measure Frame.Plane) [IsProbabilityMeasure ν] (f : Frame.Fn),
      LocallyIntegrable f volume →
      ν = (Law.canonical μ R W).withDensity (fun z => ENNReal.ofReal (f z)) →
      Passage.Available f (Strip.domain L R (deriv V)) → ν = P) ∧
    ∃ T > (1 : ℝ), exp N < 1 + κ * A * T ^ 2 / 12 ∧
      IsOpen (patch κ m A F T) ∧
      (let β := W * coneSlope A F T * coneRadius A F T ^ 2 / Z * (√(3 / (2 * κ * (m + A)))) ^ 3
       0 < β ∧ ENNReal.ofReal β < P (patch κ m A F T)) ∧
      ∀ p ∈ patch κ m A F T, ∃ (b : State) (z : ℝ → State),
        Datum κ V p b ∧ LongHistory κ m A F T b z ∧
        (Tendsto (rho V ∘ z) atTop (𝓝 m) ∧ Tendsto (rho V ∘ z) atBot (𝓝 m)) ∧
        ∀ (g : BGV.Kind) (k : ℝ), 0 < k → ∀ t : ℝ,
          Tendsto (fun u => BGV.elapsed g k (a ∘ z) u t) atBot atTop ∧
          Tendsto (fun u => BGV.elapsed g k (a ∘ z) t u) atTop atTop := by
  intro V L μ R W Z P
  obtain ⟨hZ,heq,hprob,he,huniq⟩ := cosine_boundary hm hA hF hk
  obtain ⟨T,hT,hN,ho,_,hpatch⟩ := complete_patch hk hm hA hF hwide hsmall N
  have ht := zero_lt_one.trans hT
  refine ⟨hZ,heq,hprob,he,huniq,T,hT,hN,ho,quantitative_exits hk hm hA hF ht,?_⟩
  intro p hp
  obtain ⟨b,z,hb,hz,hg⟩ := hpatch p hp
  exact ⟨b,z,hb,hz,limiting_energies hk hm hA hF ht hp hb hz,hg⟩

end PC6472.Boundary
