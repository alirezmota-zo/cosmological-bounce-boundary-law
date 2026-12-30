import ManyResult
import ManyIntrinsic

/-! The combined theorem for the volume of the unit three-sphere.
A presentation is constructed, and every presentation of the specified
metric gives the same field volume, normalisation and marked probability. -/
noncomputable section
open MeasureTheory
namespace PC6472.Multi
open BallLaw
variable {M : Type} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
    [T2Space M] [CompactSpace M] [SecondCountableTopology M] [ConnectedSpace M]
    {m : ℕ} {V : M → ℝ} {κ : ℝ}

theorem several_fields (D : Riemannian M m V) (hd : 2 ≤ m) (hk : 0 < κ) :
    ∃! μ : Measure M, (∃ G, D.Presents G) ∧
      ∀ G, D.Presents G → BoundaryLaw G μ κ (2 * Real.pi ^ 2) := by
  have hw : 0 < 2 * Real.pi ^ 2 := by positivity
  obtain ⟨G,hG⟩ := D.geometry_exists
  obtain ⟨μ,hμ,hu⟩ := G.boundary hd hk hw
  refine ⟨μ,⟨⟨G,hG⟩,?_⟩,fun ν hν => hu ν (hν.2 G hG)⟩
  intro F hF
  obtain ⟨ν,hν,_⟩ := F.boundary hd hk hw
  rw [Riemannian.same_volume hG hF hμ.field hν.field]
  exact hν

end PC6472.Multi
