import ManyMetric
import ManyLaw

/-!
# Independence of the field volume from the orthonormal presentation

Two presentations may shrink a given coordinate neighbourhood in
different ways. On the common target the metric determines the same
Gram operator and hence the same positive volume density. Restricting
the pushforwards to the common target permits comparison on the
intersection of the two sources, and these intersections still cover.
-/

noncomputable section
open MeasureTheory Set
open scoped RealInnerProductSpace
namespace PC6472.Multi.Riemannian
open BallLaw

variable {M : Type} [TopologicalSpace M] {m : ℕ} {V : M → ℝ}
  {D : Riemannian M m V} {G F : Geometry M m V}

/-- The Gram operator is determined by all of its scalar pairings. -/
theorem same_weight (hg : D.Presents G) (hf : D.Presents F)
    (i : M) (q : Fibre m) (hG : q ∈ (G.c i).target) (hF : q ∈ (F.c i).target) :
    G.w i q = F.w i q := by
  let A := (G.d i).coframe q
  let B := (F.d i).coframe q
  have he : (ContinuousLinearMap.adjoint A).comp A =
      (ContinuousLinearMap.adjoint B).comp B := by
    apply ContinuousLinearMap.ext
    intro u
    apply ext_inner_right ℝ
    intro v
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left]
    exact ((hg i).2.2.2.2 q hG u v).trans ((hf i).2.2.2.2 q hF u v).symm
  have hs : G.w i q ^ 2 = F.w i q ^ 2 := by
    rw [G.weight i q hG, F.weight i q hF, Chart.weight_gram, Chart.weight_gram]
    exact congrArg ContinuousLinearMap.det he
  nlinarith [G.weight_pos i q hG, F.weight_pos i q hF]

variable [MeasurableSpace M] [BorelSpace M]

private theorem restrict_chart (a b : OpenPartialHomeomorph M (Fibre m))
    (hc : (⇑a) = b) (hi : (⇑a.symm) = b.symm)
    {μ : Measure M} {w : Fibre m → ℝ}
    (hμ : (μ.restrict a.source).map a =
      (volume.restrict a.target).withDensity (fun z => ENNReal.ofReal (w z))) :
    (μ.restrict (a.source ∩ b.source)).map a =
      (volume.restrict (a.target ∩ b.target)).withDensity (fun z => ENNReal.ofReal (w z)) := by
  have hx : a ⁻¹' b.target ∩ a.source = a.source ∩ b.source := by
    ext x
    constructor
    · intro h
      have h' := b.map_target (show a x ∈ b.target from h.1)
      rw [← hi, a.left_inv h.2] at h'
      exact ⟨h.2,h'⟩
    · intro h
      refine ⟨?_,h.1⟩
      rw [mem_preimage,hc]
      exact b.map_source h.2
  have hm := a.continuousOn.aemeasurable (μ := μ) a.open_source.measurableSet
  have he := congrArg (fun ρ : Measure (Fibre m) => ρ.restrict b.target) hμ
  rw [Measure.restrict_map_of_aemeasurable hm b.open_target.measurableSet,
    Measure.restrict_restrict' a.open_source.measurableSet,hx,
    restrict_withDensity b.open_target.measurableSet,
    Measure.restrict_restrict b.open_target.measurableSet, inter_comm b.target] at he
  exact he

/-- Presentations of a fixed Riemannian metric yield the same Borel volume. -/
theorem same_volume {M : Type} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
    [T2Space M] [CompactSpace M] {m : ℕ} {V : M → ℝ} {D : Riemannian M m V}
    {G F : Geometry M m V} {μ ν : Measure M}
    (hg : D.Presents G) (hf : D.Presents F)
    (hμ : G.FieldVolume μ) (hν : F.FieldVolume ν) : μ = ν := by
  let c := fun i => (G.c i).restrOpen (F.c i).source (F.c i).open_source
  apply chart_volume_unique c (fun i => ⟨G.covers i,F.covers i⟩)
  intro i
  have hc : (⇑(G.c i)) = F.c i := (hg i).2.2.1.trans (hf i).2.2.1.symm
  have hi : (⇑(G.c i).symm) = (F.c i).symm :=
    (hg i).2.2.2.1.trans (hf i).2.2.2.1.symm
  have h₁ := restrict_chart (G.c i) (F.c i) hc hi (hμ i)
  have h₂ := restrict_chart (F.c i) (G.c i) hc.symm hi.symm (hν i)
  rw [inter_comm (F.c i).source,inter_comm (F.c i).target,← hc] at h₂
  change (μ.restrict ((G.c i).source ∩ (F.c i).source)).map (G.c i) =
    (ν.restrict ((G.c i).source ∩ (F.c i).source)).map (G.c i)
  rw [h₁,h₂]
  apply withDensity_congr_ae
  have hm := (G.c i).open_target.measurableSet.inter (F.c i).open_target.measurableSet
  filter_upwards [ae_restrict_mem hm] with q hq
  exact congrArg ENNReal.ofReal (same_weight hg hf i q hq.1 hq.2)

end PC6472.Multi.Riemannian
