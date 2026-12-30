import ManyVolume

/-!
# Uniqueness of the field volume

A chart identifies its source with its target. The inverse is used
only on that target. Equality there gives equality on measurable
subsets of the source. A finite subcover suffices to compare the two
measures on every measurable set, including sets of infinite mass.
-/

noncomputable section
open MeasureTheory Set
namespace PC6472.Multi
open BallLaw

variable {M : Type} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  {m : ℕ} {μ ν : Measure M}

private theorem chart_set_eq (a : OpenPartialHomeomorph M (Fibre m))
    (he : (μ.restrict a.source).map a = (ν.restrict a.source).map a)
    {s : Set M} (hs : MeasurableSet s) (hu : s ⊆ a.source) : μ s = ν s := by
  have ht : MeasurableSet (a '' s) := by
    have hm := (MeasurableEmbedding.subtypeVal a.open_target.measurableSet).measurableSet_image'
      (hs.preimage (continuousOn_iff_continuous_domRestrict.mp a.symm.continuousOn).measurable)
    change MeasurableSet (Subtype.val '' ((Subtype.val : a.target → Fibre m) ⁻¹'
      (a.symm ⁻¹' s))) at hm
    rw [a.image_eq_target_inter_inv_preimage hu, inter_comm]
    rwa [image_preimage_eq_inter_range, Subtype.range_val] at hm
  have hp : a ⁻¹' (a '' s) ∩ a.source = s := by
    ext x
    constructor
    · rintro ⟨⟨y,hy,heq⟩,hx⟩
      exact a.injOn (hu hy) hx heq ▸ hy
    · exact fun hx => ⟨⟨x,hx,rfl⟩,hu hx⟩
  have hmap (ρ : Measure M) : ((ρ.restrict a.source).map a) (a '' s) = ρ s := by
    rw [Measure.map_apply_of_aemeasurable (a.continuousOn.aemeasurable
      a.open_source.measurableSet) ht, Measure.restrict_apply' a.open_source.measurableSet, hp]
  rw [← hmap μ, ← hmap ν, he]

theorem chart_volume_unique {M : Type} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
    [T2Space M] [CompactSpace M] {m : ℕ}
    (c : M → OpenPartialHomeomorph M (Fibre m)) (h : ∀ i, i ∈ (c i).source)
    {μ ν : Measure M} (he : ∀ i, (μ.restrict (c i).source).map (c i) =
      (ν.restrict (c i).source).map (c i)) : μ = ν := by
  classical
  let U := fun i => (c i).source
  have ho : ∀ i, IsOpen (U i) := fun i => (c i).open_source
  obtain ⟨I,hI⟩ := isCompact_univ.elim_finite_subcover U ho
    (fun x _ => mem_iUnion.mpr ⟨x,h x⟩)
  have agree (J : Finset M) : ∀ s : Set M, MeasurableSet s → s ⊆ (⋃ i ∈ J, U i) → μ s = ν s := by
    induction J using Finset.induction_on with
    | empty =>
      intro s _ hs
      have hem : s = ∅ := Set.eq_empty_of_subset_empty (by simpa using hs)
      simp [hem]
    | @insert i J _ ih =>
      intro s hs hu
      have hsub : s \ U i ⊆ (⋃ k ∈ J, U k) := by
        intro x hx
        obtain ⟨k,hk,hxk⟩ := mem_iUnion₂.mp (hu hx.1)
        rcases Finset.mem_insert.mp hk with h'|h'
        · subst k
          exact (hx.2 hxk).elim
        · exact mem_iUnion₂.mpr ⟨k,h',hxk⟩
      have hm := (ho i).measurableSet
      rw [← measure_inter_add_sdiff (μ := μ) s hm, ← measure_inter_add_sdiff (μ := ν) s hm,
        chart_set_eq (c i) (he i) (hs.inter hm) inter_subset_right, ih _ (hs.diff hm) hsub]
  ext s hs
  exact agree I s hs ((subset_univ s).trans hI)

end PC6472.Multi
