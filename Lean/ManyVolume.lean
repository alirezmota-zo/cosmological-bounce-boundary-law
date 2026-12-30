import ManyLiouville

/-!
# Constructing the field volume from compatible moving frames

Orthogonality on the overlaps fixes the absolute Jacobian of coordinate
changes. Local weighted measures therefore agree on every measured
subset of an overlap. We glue along a finite subcover, taking each new
patch only once on any intersection. Compact neighbourhoods inside
the patches yield local finiteness even when chart targets are unbounded.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ContDiff RealInnerProductSpace

namespace PC6472.Multi
open BallLaw

private theorem orthogonal_abs_det {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (O : E ≃ₗᵢ[ℝ] E) :
    |O.toContinuousLinearEquiv.toContinuousLinearMap.det| = 1 := by
  let L := O.toContinuousLinearEquiv.toContinuousLinearMap
  have he : (ContinuousLinearMap.adjoint L).comp L = ContinuousLinearMap.id ℝ E := by
    apply ContinuousLinearMap.ext
    intro x
    apply ext_inner_right ℝ
    intro y
    exact (ContinuousLinearMap.adjoint_inner_left L y (L x)).trans (O.inner_map_map x y)
  have hd := gram_det L
  rw [he] at hd
  have h1 : (1:ℝ) = |L.det| ^ 2 := LinearMap.det_id.symm.trans hd
  change |L.det| = 1
  nlinarith [abs_nonneg L.det]

/-- The coframe weight on the domain is the transformed coframe weight
on the range, regardless of the orientation of the frame comparison. -/
theorem volume_transition {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (D F : Chart E) {q r : E} (hq : q ∈ D.U) (hr : r ∈ F.U)
    (L : E →L[ℝ] E) (O : E ≃ₗᵢ[ℝ] E)
    (ht : ∀ v, L (D.B q v) = F.B r (O v)) :
    |L.det| * F.volumeWeight r = D.volumeWeight q := by
  let P := O.toContinuousLinearEquiv.toContinuousLinearMap
  have he : L.toLinearMap.comp (D.B q).toLinearMap = (F.B r).toLinearMap.comp P.toLinearMap :=
    LinearMap.ext ht
  have hdet : |L.det| * |(D.B q).det| = |(F.B r).det| := by
    rw [← abs_mul]
    have h : L.det * (D.B q).det = (F.B r).det * P.det := by
      unfold ContinuousLinearMap.det
      rw [← LinearMap.det_comp, he, LinearMap.det_comp]
    rw [h, abs_mul, show |P.det| = 1 from orthogonal_abs_det O, mul_one]
  have hleft : D.volumeWeight q * |(D.B q).det| = 1 := by
    rw [Chart.volumeWeight, ← abs_mul, D.coframe_det hq, abs_one]
  have hright : F.volumeWeight r * |(F.B r).det| = 1 := by
    rw [Chart.volumeWeight, ← abs_mul, F.coframe_det hr, abs_one]
  apply mul_right_cancel₀ (right_ne_zero_of_mul_eq_one hleft)
  rw [hleft, mul_comm |L.det|, mul_assoc, hdet, hright]

namespace Volume

variable {M : Type} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M] {m : ℕ}

/-- A continuous partial map is measurable when inputs are restricted to its
measurable domain. No condition is imposed on values outside that domain. -/
private theorem preimage {N : Type} [TopologicalSpace N] [MeasurableSpace N] [BorelSpace N]
    {f : M → N} {s : Set M} {t : Set N} (hf : ContinuousOn f s)
    (hs : MeasurableSet s) (ht : MeasurableSet t) : MeasurableSet (f ⁻¹' t ∩ s) := by
  have hh := (MeasurableEmbedding.subtypeVal hs).measurableSet_image'
    (ht.preimage (continuousOn_iff_continuous_domRestrict.mp hf).measurable)
  change MeasurableSet (Subtype.val '' ((Subtype.val : s → M) ⁻¹' (f ⁻¹' t))) at hh
  rwa [image_preimage_eq_inter_range, Subtype.range_val] at hh

private theorem image (c : OpenPartialHomeomorph M (Fibre m))
    {s : Set M} (hs : MeasurableSet s) (hu : s ⊆ c.source) :
    MeasurableSet (c '' s) := by
  rw [c.image_eq_target_inter_inv_preimage hu, inter_comm]
  exact preimage c.symm.continuousOn c.open_target.measurableSet hs

private def piece (c : OpenPartialHomeomorph M (Fibre m)) (w : Fibre m → ℝ) : Measure M :=
  ((volume.restrict c.target).withDensity (fun q => ENNReal.ofReal (w q))).map c.symm

private theorem piece_apply (c : OpenPartialHomeomorph M (Fibre m)) (w : Fibre m → ℝ)
    {s : Set M} (hs : MeasurableSet s) (hu : s ⊆ c.source) :
    piece c w s = ∫⁻ q in c '' s, ENNReal.ofReal (w q) := by
  have hm : AEMeasurable c.symm (volume.restrict c.target) :=
    c.symm.continuousOn.aemeasurable c.open_target.measurableSet
  rw [piece, Measure.map_apply_of_aemeasurable (hm.mono_ac (withDensity_absolutelyContinuous _ _)) hs,
    withDensity_apply', Measure.restrict_restrict' c.open_target.measurableSet,
    c.image_eq_target_inter_inv_preimage hu, inter_comm]

private theorem overlap (a b : OpenPartialHomeomorph M (Fibre m))
    (wa wb : Fibre m → ℝ)
    (ht : ∀ q ∈ a.target, a.symm q ∈ b.source →
      ContDiffAt ℝ ∞ (b ∘ a.symm) q ∧
        |(fderiv ℝ (b ∘ a.symm) q).det| * wb (b (a.symm q)) = wa q)
    {s : Set M} (hs : MeasurableSet s) (ha : s ⊆ a.source) (hb : s ⊆ b.source) :
    piece a wa s = piece b wb s := by
  let T := b ∘ a.symm
  have hh : ∀ q ∈ a '' s, q ∈ a.target ∧ a.symm q ∈ b.source := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨a.map_source (ha hx), by rw [a.left_inv (ha hx)]; exact hb hx⟩
  have him : T '' (a '' s) = b '' s := by
    rw [image_image]
    exact Set.image_congr (fun x hx => by simp [T,a.left_inv (ha hx)])
  have hinj : InjOn T (a '' s) := fun x hx y hy h =>
    a.symm.injOn (hh x hx).1 (hh y hy).1 (b.injOn (hh x hx).2 (hh y hy).2 h)
  have hd : ∀ q ∈ a '' s, HasFDerivWithinAt T (fderiv ℝ T q) (a '' s) q :=
    fun q hq => ((ht q (hh q hq).1 (hh q hq).2).1.differentiableAt
      (by simp)).hasFDerivAt.hasFDerivWithinAt
  rw [piece_apply a wa hs ha, piece_apply b wb hs hb, ← him,
    lintegral_image_eq_lintegral_abs_det_fderiv_mul volume (image a hs ha) hd hinj]
  apply setLIntegral_congr_fun (image a hs ha)
  intro q hq
  change ENNReal.ofReal (wa q) = ENNReal.ofReal |(fderiv ℝ T q).det| *
    ENNReal.ofReal (wb (T q))
  rw [← ENNReal.ofReal_mul (abs_nonneg _)]
  exact congrArg ENNReal.ofReal (ht q (hh q hq).1 (hh q hq).2).2.symm

omit [TopologicalSpace M] [BorelSpace M] in
/-- Gluing over a finite collection preserves compatibility even with
patches not yet used in the construction. -/
private theorem glue (U : M → Set M) (ν : M → Measure M) (hU : ∀ i, MeasurableSet (U i))
    (hc : ∀ i j s, MeasurableSet s → s ⊆ U i → s ⊆ U j → ν i s = ν j s) (I : Finset M) :
    ∃ μ : Measure M, ∀ j s, MeasurableSet s → s ⊆ (⋃ i ∈ I, U i) → s ⊆ U j → μ s = ν j s := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    refine ⟨0, ?_⟩
    intro j s _ hs _
    have he : s = ∅ := Set.eq_empty_of_subset_empty (by simpa using hs)
    simp [he]
  | @insert i I _ ih =>
    obtain ⟨μ,hμ⟩ := ih
    refine ⟨(ν i).restrict (U i) + μ.restrict (U i)ᶜ, ?_⟩
    intro j s hs ht hj
    have hsub : s \ U i ⊆ (⋃ k ∈ I, U k) := by
      intro x hx
      obtain ⟨k,hk,hxk⟩ := mem_iUnion₂.mp (ht hx.1)
      rcases Finset.mem_insert.mp hk with h|h
      · subst k
        exact (hx.2 hxk).elim
      · exact mem_iUnion₂.mpr ⟨k,h,hxk⟩
    rw [add_apply, Measure.restrict_apply hs, Measure.restrict_apply hs,
      hc i j _ (hs.inter (hU i)) inter_subset_right (inter_subset_left.trans hj)]
    change ν j (s ∩ U i) + μ (s \ U i) = _
    rw [hμ j _ (hs.diff (hU i)) hsub (sdiff_subset.trans hj), measure_inter_add_sdiff s (hU i)]

private theorem push (c : OpenPartialHomeomorph M (Fibre m)) (w : Fibre m → ℝ)
    (μ : Measure M) (he : ∀ s, MeasurableSet s → s ⊆ c.source → μ s = piece c w s) :
    (μ.restrict c.source).map c =
      (volume.restrict c.target).withDensity (fun q => ENNReal.ofReal (w q)) := by
  ext t ht
  have hs := preimage c.continuousOn c.open_source.measurableSet ht
  have him : c '' (c ⁻¹' t ∩ c.source) = t ∩ c.target := by
    ext q
    constructor
    · rintro ⟨x,⟨hx,hx'⟩,rfl⟩
      exact ⟨hx,c.map_source hx'⟩
    · intro hq
      exact ⟨c.symm q, ⟨by simpa [c.right_inv hq.2] using hq.1, c.map_target hq.2⟩,
        c.right_inv hq.2⟩
  rw [Measure.map_apply_of_aemeasurable (c.continuousOn.aemeasurable c.open_source.measurableSet) ht,
    Measure.restrict_apply' c.open_source.measurableSet, he _ hs inter_subset_right,
    piece_apply c w hs inter_subset_right, him, withDensity_apply _ ht, Measure.restrict_restrict ht]

private theorem open_pos (c : M → OpenPartialHomeomorph M (Fibre m))
    (w : M → Fibre m → ℝ) (μ : Measure M) (h : ∀ i, i ∈ (c i).source)
    (hm : ∀ i, Continuous (w i)) (hp : ∀ i q, q ∈ (c i).target → 0 < w i q)
    (he : ∀ i s, MeasurableSet s → s ⊆ (c i).source → μ s = piece (c i) (w i) s) :
    μ.IsOpenPosMeasure := by
  constructor
  rintro U hU ⟨x,hx⟩
  let s := U ∩ (c x).source
  have hs : IsOpen s := hU.inter (c x).open_source
  have hi : IsOpen (c x '' s) :=
    (c x).isOpen_image_of_subset_source hs inter_subset_right
  have hn : (c x '' s).Nonempty := ⟨c x x,x,⟨hx,h x⟩,rfl⟩
  have hu : s ⊆ (c x).source := inter_subset_right
  have hh : 0 < μ s := by
    rw [he x s hs.measurableSet hu, piece_apply _ _ hs.measurableSet hu,
      lintegral_pos_iff_support (hm x).measurable.ennreal_ofReal,
      Measure.restrict_apply' hi.measurableSet]
    apply lt_of_lt_of_le (hi.measure_pos volume hn)
    apply measure_mono
    rintro _ ⟨y,hy,rfl⟩
    exact ⟨(ENNReal.ofReal_pos.mpr (hp x _ ((c x).map_source (hu hy)))).ne',y,hy,rfl⟩
  exact (hh.trans_le (measure_mono inter_subset_left)).ne'

private theorem finite [CompactSpace M] [T2Space M]
    (c : M → OpenPartialHomeomorph M (Fibre m)) (w : M → Fibre m → ℝ)
    (μ : Measure M) (h : ∀ i, i ∈ (c i).source) (hm : ∀ i, Continuous (w i))
    (hp : ∀ i q, q ∈ (c i).target → 0 < w i q)
    (he : ∀ i s, MeasurableSet s → s ⊆ (c i).source → μ s = piece (c i) (w i) s) :
    IsFiniteMeasure μ := by
  have hl : IsLocallyFiniteMeasure μ := by
    constructor
    intro x
    obtain ⟨K,hK,hx,hsub⟩ := exists_compact_subset (c x).open_source (h x)
    refine ⟨K,mem_interior_iff_mem_nhds.mp hx,?_⟩
    rw [he x K hK.measurableSet hsub, piece_apply _ _ hK.measurableSet hsub]
    have hC := hK.image_of_continuousOn ((c x).continuousOn.mono hsub)
    have hi : IntegrableOn (w x) (c x '' K) volume :=
      (hm x).continuousOn.integrableOn_compact hC
    have hp' : 0 ≤ᵐ[volume.restrict (c x '' K)] w x := by
      filter_upwards [ae_restrict_mem hC.measurableSet] with q hq
      obtain ⟨y,hy,rfl⟩ := hq
      exact (hp x _ ((c x).map_source (hsub hy))).le
    rw [← ofReal_integral_eq_lintegral_ofReal hi hp']
    exact ENNReal.ofReal_lt_top
  exact ⟨isCompact_univ.measure_lt_top⟩

end Volume

variable {M : Type} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [T2Space M] [CompactSpace M] {m : ℕ}

/-- A finite positive field measure with the specified formula in every
chart. Only the frame compatibility of the coordinate changes is imposed. -/
theorem chart_volume_exists (c : M → OpenPartialHomeomorph M (Fibre m))
    (d : M → Chart (Fibre m)) (w : M → Fibre m → ℝ)
    (h : ∀ i, i ∈ (c i).source) (dom : ∀ i, (d i).U = (c i).target)
    (hw : ∀ i, ContDiff ℝ ∞ (w i))
    (he : ∀ i q, q ∈ (c i).target → w i q = (d i).volumeWeight q)
    (ht : ∀ i j q, q ∈ (c i).target → (c i).symm q ∈ (c j).source →
      ContDiffAt ℝ ∞ (c j ∘ (c i).symm) q ∧
      ∃ O : Fibre m ≃ₗᵢ[ℝ] Fibre m, ∀ v, fderiv ℝ (c j ∘ (c i).symm) q ((d i).B q v) =
        (d j).B ((c j) ((c i).symm q)) (O v)) :
    ∃ μ : Measure M, IsFiniteMeasure μ ∧ μ.IsOpenPosMeasure ∧ ∀ i,
      (μ.restrict (c i).source).map (c i) =
        (volume.restrict (c i).target).withDensity (fun z => ENNReal.ofReal (w i z)) := by
  let U := fun i => (c i).source
  let ν := fun i => Volume.piece (c i) (w i)
  have hp (i : M) (q : Fibre m) (hq : q ∈ (c i).target) : 0 < w i q := by
    rw [he i q hq]
    exact (d i).weight_pos (by rwa [dom i])
  have hC : ∀ i j s, MeasurableSet s → s ⊆ U i → s ⊆ U j → ν i s = ν j s := by
    intro i j s hs hi hj
    apply Volume.overlap (c i) (c j) (w i) (w j) _ hs hi hj
    intro q hq hr
    obtain ⟨hd,O,hO⟩ := ht i j q hq hr
    refine ⟨hd,?_⟩
    have hr' := (c j).map_source hr
    rw [he i q hq, he j _ hr']
    exact volume_transition (d i) (d j) (by rwa [dom i]) (by rwa [dom j]) _ O hO
  have ho : ∀ i, IsOpen (U i) := fun i => (c i).open_source
  obtain ⟨I,hI⟩ := isCompact_univ.elim_finite_subcover U ho
    (fun x _ => mem_iUnion.mpr ⟨x,h x⟩)
  obtain ⟨μ,hμ⟩ := Volume.glue U ν (fun i => (ho i).measurableSet) hC I
  have hl : ∀ i s, MeasurableSet s → s ⊆ (c i).source → μ s = Volume.piece (c i) (w i) s :=
    fun i s hs hs' => hμ i s hs ((subset_univ s).trans hI) hs'
  have hm := fun i => (hw i).continuous
  exact ⟨μ,Volume.finite c w μ h hm hp hl,Volume.open_pos c w μ h hm hp hl,
    fun i => Volume.push (c i) (w i) μ (hl i)⟩

end PC6472.Multi
