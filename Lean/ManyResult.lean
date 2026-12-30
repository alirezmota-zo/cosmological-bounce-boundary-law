import ManyMetric
import ManyLaw

/-!
# Selection and matching on a compact connected Riemannian field space
The field metric is supplied by its smooth positive coordinate matrices.
Stationarity enters only in the definition of an admissible probability.
-/
noncomputable section
open MeasureTheory Set ProbabilityTheory Filter Topology
open scoped ContDiff
namespace PC6472.Multi
open BallLaw

variable {M : Type} [TopologicalSpace M] [MeasurableSpace M] {m : ℕ} {V : M → ℝ}
    {G : Geometry M m V} {μ : Measure M} {κ W : ℝ}

structure BoundaryLaw (G : Geometry M m V) (μ : Measure M) (κ W : ℝ) : Prop where
  field : G.FieldVolume μ
  reference : Nonempty G.Reference
  fin : IsFiniteMeasure μ
  full : μ.IsOpenPosMeasure
  Zpos : 0 < Z m μ (radius κ V) W
  total : canonical m μ (radius κ V) W univ =
    ENNReal.ofReal (W ^ m * omega m * BallLaw.scale κ ^ m * ∫ x, V x ^ (-(m : ℤ)) ∂μ)
  probability : IsProbabilityMeasure (law m μ (radius κ V) W)
  selection : ∀ (A : G.Reference) (ν : Measure (M × Fibre m)),
    A.Admissible field κ W ν ↔ ν = law m μ (radius κ V) W
  support : ∀ᵐ z ∂law m μ (radius κ V) W, ‖z.2‖ < radius κ V z.1
  independent : IndepFun Prod.fst (fraction (radius κ V)) (law m μ (radius κ V) W)
  sampling : ∀ (A : Set M) (B : Set (Fibre m)), MeasurableSet A → MeasurableSet B →
    law m μ (radius κ V) W (band (radius κ V) A B) =
      ENNReal.ofReal ((∫ x in A, V x ^ (-(m : ℤ)) ∂μ) / ∫ x, V x ^ (-(m : ℤ)) ∂μ) *
        (volume (B ∩ unitBall m) / volume (unitBall m))
  matching : ∀ (A : G.Reference) (i x : M) (p : Fibre m), x ∈ (G.c i).source →
    ‖p‖ < radius κ V x → Enters (G.d i) κ (G.U i) (A.coordinates i x p)
  overlap : ∀ (A : G.Reference) (i j x : M) (p : Fibre m), x ∈ (G.c i).source →
    x ∈ (G.c j).source → ‖p‖ < radius κ V x → ∀ b a : ℝ → State (Fibre m),
    Datum κ (G.U i) (A.coordinates i x p) (b 0) →
    Datum κ (G.U j) (A.coordinates j x p) (a 0) →
    (∀ᶠ t in 𝓝 0, Solves (G.d i) κ (G.U i) b t) →
    (∀ᶠ t in 𝓝 0, Solves (G.d j) κ (G.U j) a t) →
    changeState (G.T i j) (G.O i j) ∘ b =ᶠ[𝓝 0] a

variable [BorelSpace M] [T2Space M] [CompactSpace M] [SecondCountableTopology M] [ConnectedSpace M]

theorem Geometry.boundary (G : Geometry M m V) (hd : 2 ≤ m) (hk : 0 < κ) (hw : 0 < W) :
    ∃! μ : Measure M, BoundaryLaw G μ κ W := by
  obtain ⟨μ,hf,ho,hμ⟩ := G.volume_exists
  obtain ⟨hz,he,hp,hi,hs⟩ := compact_law m (isOpen_univ.measure_pos μ univ_nonempty)
    G.continuous G.pos hk hw
  refine ⟨μ,⟨hμ,G.reference_exists,hf,ho,hz,he,hp,fun A => A.admissible_iff hd hμ hk hw,
    ?_,hi,hs,fun A _ _ _ => A.enters hk,fun A _ _ _ _ hi hj hm _ _ =>
      A.same_germ hk hi hj hm⟩,fun ν hν => G.unique_volume.unique hν.field hμ⟩
  have hr : Continuous (radius κ V) := continuous_const.div G.continuous (fun q => (G.pos q).ne')
  have ha := ae_restrict_mem (μ := μ.prod volume) (tube_measurable m hr.measurable)
  exact Measure.ae_smul_measure (Measure.ae_smul_measure ha _) _

end PC6472.Multi
