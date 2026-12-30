import Realise
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Ring

/-!
# Smooth potential changes on a regular field passage

A single linear coordinate with nonzero velocity identifies time along
the arc. Two scalar lifts prescribe the transverse differential without
changing the potential on the arc. A cut-off localises the construction
inside any open field chart containing the closed passage.
-/

noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace PC6472.Multi
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {T : ℝ} {x v : ℝ → E} {U : Set E} {a : E →L[ℝ] ℝ} {g : ℝ → ℝ}

/-- One cut-off is identically one in a neighbourhood of the whole arc.
The union formula preserves this property wherever either factor has it. -/
private theorem chart_cutoff {K : Set E} (hK : IsCompact K) (ho : IsOpen U) (hu : K ⊆ U) :
    ∃ χ : E → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ U ∧
      ∀ y ∈ K, χ =ᶠ[𝓝 y] 1 := by
  refine hK.induction_on ?_ ?_ ?_ ?_
  · exact ⟨0,contDiff_const,HasCompactSupport.zero,by simp,fun _ h => False.elim h⟩
  · rintro S D h ⟨χ,hχ,hk,hs,he⟩
    exact ⟨χ,hχ,hk,hs,fun y hy => he y (h hy)⟩
  · rintro S D ⟨f,hf,hkf,hsf,hef⟩ ⟨j,hj,hkj,hsj,hej⟩
    refine ⟨f + j - f * j,(hf.add hj).sub (hf.mul hj),
      (hkf.add hkj).sub hkf.mul_right,?_,?_⟩
    · exact (tsupport_sub (f+j) (f*j)).trans (union_subset
        ((tsupport_add f j).trans (union_subset hsf hsj))
        ((tsupport_mul_subset_left (f := f) (g := j)).trans hsf))
    · intro y hy
      rcases hy with h|h
      · filter_upwards [hef y h] with z hz
        simp [hz]
      · filter_upwards [hej y h] with z hz
        simp [hz]
  · intro y hy
    obtain ⟨r,hr,hsub⟩ := nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds (hu hy))
    let χ : ContDiffBump y := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
    refine ⟨ball y χ.rIn,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds y χ.rIn_pos),
      χ,χ.contDiff,χ.hasCompactSupport,?_,fun _ h => χ.eventuallyEq_one_of_mem_ball h⟩
    rw [χ.tsupport_eq]
    exact hsub

/-- A change prescribing the restriction to the curve. Its differential
is proportional to the chosen coordinate covector. -/
theorem realise_tangent (hT : 0 < T) (hx : ContDiff ℝ ∞ x)
    (hv : ∀ t ∈ Ioo 0 T, HasDerivAt x (v t) t)
    (ha : ∀ t ∈ Ioo 0 T, a (v t) ≠ 0)
    (ho : IsOpen U) (hu : MapsTo x (Icc 0 T) U)
    (hg : ContDiff ℝ ∞ g) (hk : HasCompactSupport g) (hs : tsupport g ⊆ Ioo 0 T) :
    ∃ δ : E → ℝ, ContDiff ℝ ∞ δ ∧ HasCompactSupport δ ∧ tsupport δ ⊆ U ∧
      x 0 ∉ tsupport δ ∧ x T ∉ tsupport δ ∧ ∀ t ∈ Ioo 0 T,
        δ (x t) = g t ∧ fderiv ℝ δ (x t) = (deriv g t / a (v t)) • a := by
  have hφ : ContDiff ℝ ∞ (a ∘ x) := a.contDiff.comp hx
  have hφ' : ∀ t ∈ Ioo 0 T, deriv (a ∘ x) t = a (v t) :=
    fun t ht => (a.hasFDerivAt.comp_hasDerivAt t (hv t ht)).deriv
  obtain ⟨d,hd,_,_,h0,hT',he⟩ := Passage.realise hT hφ.continuous.continuousOn
    hφ.contDiffOn (fun t ht => (hφ' t ht).trans_ne (ha t ht)) hg hk hs
  obtain ⟨χ,hχ,hkχ,hsχ,hχ1⟩ := chart_cutoff (isCompact_Icc.image hx.continuous)
    ho hu.image_subset
  have off : ∀ y : E, a y ∉ tsupport d → y ∉ tsupport (χ * (d ∘ a)) := by
    intro y hy
    apply notMem_tsupport_iff_eventuallyEq.mpr
    filter_upwards [(a.continuous.tendsto y).eventually
      (notMem_tsupport_iff_eventuallyEq.mp hy)] with z hz
    simp [hz]
  refine ⟨χ * (d ∘ a),hχ.mul (hd.comp a.contDiff),hkχ.mul_right,
    (tsupport_mul_subset_left (f := χ) (g := d ∘ a)).trans hsχ,off _ h0,off _ hT',?_⟩
  intro t ht
  have hc : χ * (d ∘ a) =ᶠ[𝓝 (x t)] d ∘ a := by
    filter_upwards [hχ1 _ (mem_image_of_mem x (Ioo_subset_Icc_self ht))] with z hz
    simp [hz]
  obtain ⟨hval,hder⟩ := he t ht
  rw [hφ' t ht] at hder
  have hq : deriv d (a (x t)) = deriv g t / a (v t) := (eq_div_iff (ha t ht)).mpr hder
  refine ⟨hc.eq_of_nhds.trans hval,?_⟩
  rw [hc.fderiv_eq,((hd.differentiable (by simp) (a (x t))).hasDerivAt.comp_hasFDerivAt
    (x t) a.hasFDerivAt).fderiv,hq]

/-- A change vanishing along the arc and prescribing a differential
annihilating its velocity. Subtracting the lift of the product removes
both its value and its tangential derivative. -/
theorem realise_normal (hT : 0 < T) (hx : ContDiff ℝ ∞ x)
    (hv : ∀ t ∈ Ioo 0 T, HasDerivAt x (v t) t)
    (ha : ∀ t ∈ Ioo 0 T, a (v t) ≠ 0)
    (ho : IsOpen U) (hu : MapsTo x (Icc 0 T) U)
    (hg : ContDiff ℝ ∞ g) (hk : HasCompactSupport g) (hs : tsupport g ⊆ Ioo 0 T)
    (b : E →L[ℝ] ℝ) :
    ∃ δ : E → ℝ, ContDiff ℝ ∞ δ ∧ HasCompactSupport δ ∧ tsupport δ ⊆ U ∧
      x 0 ∉ tsupport δ ∧ x T ∉ tsupport δ ∧ ∀ t ∈ Ioo 0 T,
        δ (x t) = 0 ∧ fderiv ℝ δ (x t) = g t • (b - (b (v t) / a (v t)) • a) := by
  let j := g * (b ∘ x)
  have hj : ContDiff ℝ ∞ j := hg.mul (b.contDiff.comp hx)
  have hkj : HasCompactSupport j := hk.mul_right
  have hsj : tsupport j ⊆ Ioo 0 T :=
    (tsupport_mul_subset_left (f := g) (g := b ∘ x)).trans hs
  obtain ⟨d,hd,hkd,hsd,hd0,hdT,hed⟩ := realise_tangent hT hx hv ha ho hu hg hk hs
  obtain ⟨e,he,hke,hse,he0,heT,hee⟩ := realise_tangent hT hx hv ha ho hu hj hkj hsj
  let δ := d * (⇑b) - e
  have hsub : tsupport δ ⊆ tsupport d ∪ tsupport e :=
    (tsupport_sub (d * ⇑b) e).trans
      (union_subset_union (tsupport_mul_subset_left (f := d) (g := b)) Subset.rfl)
  refine ⟨δ,(hd.mul b.contDiff).sub he,hkd.mul_right.sub hke,hsub.trans (union_subset hsd hse),
    fun h => (hsub h).elim hd0 he0,fun h => (hsub h).elim hdT heT,?_⟩
  intro t ht
  obtain ⟨hdv,hdd⟩ := hed t ht
  obtain ⟨hev,hed'⟩ := hee t ht
  have hj' : deriv j t = deriv g t * b (x t) + g t * b (v t) :=
    (((hg.differentiable (by simp) t).hasDerivAt).mul
      (b.hasFDerivAt.comp_hasDerivAt t (hv t ht))).deriv
  constructor
  · simp [δ,hdv,hev,j]
  · have hdf := (((hd.differentiable (by simp) (x t)).hasFDerivAt.mul b.hasFDerivAt).sub
      (he.differentiable (by simp) (x t)).hasFDerivAt).fderiv
    unfold δ
    rw [hdf,hdv,hdd,hed',hj']
    ext w
    change g t * b w + b (x t) * (deriv g t / a (v t) * a w) -
      (deriv g t * b (x t) + g t * b (v t)) / a (v t) * a w =
      g t * (b w - b (v t) / a (v t) * a w)
    ring

end PC6472.Multi
