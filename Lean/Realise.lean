import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Topology.Algebra.Support

/-!
# Local realisation of smooth time tests by scalar potential changes

Rolle's theorem gives injectivity on the closed passage without requiring
non-vanishing velocity at either endpoint. A compactly supported time test
can then be transferred to the field interval and extended by zero.
-/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace PC6472.Passage

variable {φ g : ℝ → ℝ} {T : ℝ}

theorem passage_injective (hc : ContinuousOn φ (Icc 0 T))
    (hv : ∀ t ∈ Ioo 0 T, deriv φ t ≠ 0) : InjOn φ (Icc 0 T) := by
  have hne : ∀ x ∈ Icc 0 T, ∀ y ∈ Icc 0 T, x < y → φ x ≠ φ y := by
    intro x hx y hy h hxy
    obtain ⟨u, hu, hzero⟩ := exists_deriv_eq_zero h
      (hc.mono (Icc_subset_Icc hx.1 hy.2)) hxy
    exact hv u ⟨hx.1.trans_lt hu.1, hu.2.trans_le hy.2⟩ hzero
  intro x hx y hy he
  exact le_antisymm (le_of_not_gt fun h => hne y hy x hx h he.symm)
    (le_of_not_gt fun h => hne x hx y hy h he)

/-- Smoothness of any local lifting follows from the inverse function theorem. -/
theorem lifted_smooth {δ : ℝ → ℝ} {t : ℝ}
    (hφ : ContDiffAt ℝ ∞ φ t) (hv : deriv φ t ≠ 0)
    (hg : ContDiff ℝ ∞ g) (he : ∀ᶠ s in 𝓝 t, δ (φ s) = g s) :
    ContDiffAt ℝ ∞ δ (φ t) := by
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hd := (hφ.differentiableAt hn).hasDerivAt
  have heq := hd.hasFDerivAt_equiv hv
  have hi := hφ.to_localInverse heq hn
  have hstrict := hφ.hasStrictFDerivAt heq hn
  apply (hg.contDiffAt.comp (φ t) hi).congr_of_eventuallyEq
  rw [← (hφ.hasStrictDerivAt hd hn).map_nhds_eq hv]
  apply eventually_map.mpr
  filter_upwards [he, hstrict.eventually_left_inverse] with s hs hi'
  exact hs.trans (congrArg g hi'.symm)

/-- Every compactly supported time test on the moving arc is induced by
a compactly supported potential change avoiding the two endpoint values. -/
theorem realise (hT : 0 < T) (hc : ContinuousOn φ (Icc 0 T))
    (hφ : ContDiffOn ℝ ∞ φ (Ioo 0 T)) (hv : ∀ t ∈ Ioo 0 T, deriv φ t ≠ 0)
    (hg : ContDiff ℝ ∞ g) (hk : HasCompactSupport g) (hs : tsupport g ⊆ Ioo 0 T) :
    ∃ δ : ℝ → ℝ, ContDiff ℝ ∞ δ ∧ HasCompactSupport δ ∧ tsupport δ ⊆ φ '' Ioo 0 T ∧
      φ 0 ∉ tsupport δ ∧ φ T ∉ tsupport δ ∧ ∀ t ∈ Ioo 0 T,
        δ (φ t) = g t ∧ deriv δ (φ t) * deriv φ t = deriv g t := by
  classical
  have hi := passage_injective hc hv
  let U := φ '' Ioo 0 T
  let δ := U.indicator (g ∘ Function.invFunOn φ (Icc 0 T))
  have he : ∀ t ∈ Ioo 0 T, δ (φ t) = g t := by
    intro t ht
    have hU : φ t ∈ U := mem_image_of_mem φ ht
    unfold δ
    rw [indicator_of_mem hU, Function.comp_apply,
      hi.leftInvOn_invFunOn (Ioo_subset_Icc_self ht)]
  have hK : IsCompact (φ '' tsupport g) :=
    hk.isCompact.image_of_continuousOn (hc.mono (hs.trans Ioo_subset_Icc_self))
  have hsub : Function.support δ ⊆ φ '' tsupport g := by
    intro p hp
    have hne := Function.mem_support.mp hp
    by_cases hU : p ∈ U
    · obtain ⟨t,ht,rfl⟩ := hU
      rw [he t ht] at hne
      exact mem_image_of_mem φ (subset_tsupport g (Function.mem_support.mpr hne))
    · exact False.elim (hne (indicator_of_notMem hU _))
  have hts : tsupport δ ⊆ U :=
    (closure_minimal hsub hK.isClosed).trans (image_mono hs)
  have he' : ∀ t ∈ Ioo 0 T, ∀ᶠ s in 𝓝 t, δ (φ s) = g s :=
    fun t ht => mem_of_superset (isOpen_Ioo.mem_nhds ht) (fun s h => he s h)
  have hsm : ContDiff ℝ ∞ δ := by
    apply contDiff_iff_contDiffAt.mpr
    intro p
    by_cases hp : p ∈ tsupport δ
    · obtain ⟨t,ht,rfl⟩ := hts hp
      exact lifted_smooth (hφ.contDiffAt (isOpen_Ioo.mem_nhds ht)) (hv t ht) hg (he' t ht)
    · exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp hp)
  refine ⟨δ,hsm,HasCompactSupport.of_support_subset_isCompact hK hsub,hts,?_,?_,?_⟩
  · intro hp
    obtain ⟨t,ht,hp'⟩ := hts hp
    exact ht.1.ne' (hi (Ioo_subset_Icc_self ht) (left_mem_Icc.mpr hT.le) hp')
  · intro hp
    obtain ⟨t,ht,hp'⟩ := hts hp
    exact ht.2.ne (hi (Ioo_subset_Icc_self ht) (right_mem_Icc.mpr hT.le) hp')
  · intro t ht
    have hd := (hφ.contDiffAt (isOpen_Ioo.mem_nhds ht)).differentiableAt (by simp)
    have hcomp := ((hsm.differentiable (by simp) (φ t)).hasDerivAt.comp t hd.hasDerivAt)
    have heq : δ ∘ φ =ᶠ[𝓝 t] g := he' t ht
    exact ⟨he t ht,hcomp.deriv.symm.trans heq.deriv_eq⟩

end PC6472.Passage
