import Rigidity
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.LinearAlgebra.Trace

/-!
# Weak transport and finite-dimensional local rigidity

The infinitesimal comparison reads ∫ f div(g X) = 0 for each scalar test g.
Only the fields and the tests are differentiated. From the annihilator
condition we extract finitely many fields forming a basis at the mark.
A smooth local inverse then expresses every constant direction in that
frame. The scalar coefficients are multiplied by a test before use.
-/

noncomputable section
open MeasureTheory Filter Set Metric Module
open scoped Topology ContDiff
namespace PC6472.Multi

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {f : E → ℝ} {z : E}

def divergence (X : E → E) (x : E) : ℝ :=
  LinearMap.trace ℝ E (fderiv ℝ X x).toLinearMap

def Invariant (μ : Measure E) (f : E → ℝ) (U : Set E) (X : E → E) : Prop :=
  ∀ g : E → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g → tsupport g ⊆ U →
    ∫ x, f x * divergence (fun y => g y • X y) x ∂μ = 0

private def tr : (E →L[ℝ] E) →L[ℝ] ℝ :=
  ((LinearMap.trace ℝ E).comp (ContinuousLinearMap.coeLM ℝ)).toContinuousLinearMap

/-- The integral of the full derivative of a compactly supported smooth
vector field vanishes, as seen by testing each constant direction. -/
theorem integral_derivative (μ : Measure E) [μ.IsAddHaarMeasure]
    {Y : E → E} (hY : ContDiff ℝ ∞ Y) (hk : HasCompactSupport Y) :
    ∫ x, fderiv ℝ Y x ∂μ = 0 := by
  have hi : Integrable (fderiv ℝ Y) μ :=
    (hY.continuous_fderiv (by simp)).integrable_of_hasCompactSupport (hk.fderiv ℝ)
  apply ContinuousLinearMap.ext
  intro u
  have h₀ : Integrable (fun x => fderiv ℝ (fun _ : E => (1 : ℝ)) x u • Y x) μ := by simp
  have h₁ : Integrable (fun x => (1 : ℝ) • fderiv ℝ Y x u) μ := by
    simpa using hi.apply_continuousLinearMap u
  have h₂ : Integrable (fun x => (1 : ℝ) • Y x) μ := by
    simpa using (hY.continuous.integrable_of_hasCompactSupport (μ := μ) hk)
  have he := integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable h₀ h₁ h₂
    (fun _ _ => differentiableAt_const _) (fun x _ => hY.differentiable (by simp) x)
  rw [ContinuousLinearMap.integral_apply hi]
  simpa using he

theorem invariant_const (μ : Measure E) [μ.IsAddHaarMeasure] (c : ℝ) (U : Set E)
    {X : E → E} (hX : ContDiff ℝ ∞ X) : Invariant μ (fun _ => c) U X := by
  intro g hg hk _
  let Y := fun y => g y • X y
  have hY : ContDiff ℝ ∞ Y := hg.smul hX
  have hK : HasCompactSupport Y := hk.smul_right
  have hI : Integrable (fderiv ℝ Y) μ :=
    (hY.continuous_fderiv (by simp)).integrable_of_hasCompactSupport (hK.fderiv ℝ)
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  change ∫ x, c * tr (fderiv ℝ Y x) ∂μ = 0
  rw [integral_const_mul, tr.integral_comp_comm hI, integral_derivative μ hY hK, map_zero, mul_zero]

omit [MeasurableSpace E] [BorelSpace E] in
theorem divergence_direction {g : E → ℝ} (hg : ContDiff ℝ ∞ g) (v x : E) :
    divergence (fun y => g y • v) x = fderiv ℝ g x v := by
  unfold divergence
  rw [fderiv_smul_const (hg.differentiable (by simp) x), ContinuousLinearMap.coe_smulRight,
    LinearMap.trace_smulRight]
  rfl

omit [μ.IsAddHaarMeasure] in
private theorem sum_divergence {ι : Type*} [Fintype ι]
    (hf : LocallyIntegrable f μ) (Y : ι → E → E)
    (hY : ∀ i, ContDiff ℝ ∞ (Y i)) (hk : ∀ i, HasCompactSupport (Y i))
    (hv : ∀ i, ∫ x, f x * divergence (Y i) x ∂μ = 0) :
    ∫ x, f x * divergence (fun y => ∑ i, Y i y) x ∂μ = 0 := by
  have hi (i : ι) : Integrable (fun x => f x * divergence (Y i) x) μ :=
    hf.integrable_smul_right_of_hasCompactSupport
      (tr.continuous.comp ((hY i).continuous_fderiv (by simp)))
      (((hk i).fderiv ℝ).comp_left (map_zero tr))
  have he (x : E) : divergence (fun y => ∑ i, Y i y) x = ∑ i, divergence (Y i) x := by
    change tr (fderiv ℝ (fun y => ∑ i, Y i y) x) = _
    rw [fderiv_fun_sum (A := Y) (fun i _ => (hY i).differentiable (by simp) x), map_sum]
    rfl
  simp_rw [he, Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _ => hi i)]
  exact Finset.sum_eq_zero fun i _ => hv i

/- Multiply the locally smooth coefficient by the test. The product
is globally smooth even where the original coefficient is undefined
by the local construction and given an arbitrary value. -/
omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
private theorem tested {g a : E → ℝ} (hg : ContDiff ℝ ∞ g)
    (hk : HasCompactSupport g) (ha : ∀ x ∈ tsupport g, ContDiffAt ℝ ∞ a x) :
    ContDiff ℝ ∞ (g * a) ∧ HasCompactSupport (g * a) ∧ tsupport (g * a) ⊆ tsupport g := by
  have hs : tsupport (g * a) ⊆ tsupport g := tsupport_mul_subset_left
  refine ⟨contDiff_iff_contDiffAt.mpr ?_, HasCompactSupport.of_support_subset_isCompact
    hk.isCompact ((subset_tsupport _).trans hs), hs⟩
  intro x
  by_cases hx : x ∈ tsupport g
  · exact hg.contDiffAt.mul (ha x hx)
  · exact (contDiff_const (c := (0 : ℝ))).contDiffAt.congr_of_eventuallyEq
      (notMem_tsupport_iff_eventuallyEq.mp (mt (@hs x) hx))

section Basis
variable {ι : Type*} [Fintype ι]

private def assembler (b : Basis ι ℝ E) (X : ι → E → E) (x : E) : E →L[ℝ] E :=
  ∑ i, (b.coord i).toContinuousLinearMap.smulRight (X i x)

omit [MeasurableSpace E] [BorelSpace E] in
private theorem assembler_apply (b : Basis ι ℝ E) (X : ι → E → E) (x v : E) :
    assembler b X x v = ∑ i, (b.coord i v) • X i x := by
  change (ContinuousLinearMap.apply ℝ E v) (assembler b X x) = _
  rw [assembler, map_sum]
  rfl

omit [MeasurableSpace E] [BorelSpace E] in
private theorem assembler_smooth (b : Basis ι ℝ E) {X : ι → E → E}
    (hX : ∀ i, ContDiff ℝ ∞ (X i)) : ContDiff ℝ ∞ (assembler b X) := by
  unfold assembler
  apply ContDiff.sum
  intro i _
  exact ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ E E)
    (b.coord i).toContinuousLinearMap).contDiff.comp (hX i)

omit [MeasurableSpace E] [BorelSpace E] in
private theorem assembler_invertible (b : Basis ι ℝ E) {X : ι → E → E}
    (hz : ∀ i, X i z = b i) : (assembler b X z).IsInvertible := by
  refine ⟨ContinuousLinearEquiv.refl ℝ E, ContinuousLinearMap.ext fun v => ?_⟩
  rw [assembler_apply]
  simp_rw [hz, Basis.coord_apply, b.sum_repr]
  rfl

omit [μ.IsAddHaarMeasure] in
private theorem frame_weak_zero (hf : LocallyIntegrable f μ) (b : Basis ι ℝ E)
    {X : ι → E → E} {U : ι → Set E} {D : Set E}
    (hX : ∀ i, ContDiff ℝ ∞ (X i)) (hI : ∀ i, Invariant μ f (U i) (X i))
    (hd : ∀ x ∈ D, (assembler b X x).IsInvertible ∧ ∀ i, x ∈ U i) :
    Rigidity.WeakZero μ f D := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  intro g hg hk hs
  apply ContinuousLinearMap.ext
  intro v
  have hA := assembler_smooth b hX
  let a := fun i x => (b.coord i).toContinuousLinearMap ((assembler b X x).inverse v)
  have ha (i : ι) (x : E) (hx : x ∈ tsupport g) : ContDiffAt ℝ ∞ (a i) x := by
    have h_inv : ContDiffAt ℝ ∞ (fun y => (assembler b X y).inverse) x :=
      (hd x (hs hx)).1.contDiffAt_map_inverse.comp x hA.contDiffAt
    exact (b.coord i).toContinuousLinearMap.contDiff.contDiffAt.comp x
      (h_inv.clm_apply contDiffAt_const)
  let Y := fun i x => (g * a i) x • X i x
  have hem (i : ι) := tested hg hk (ha i)
  have hY (i : ι) : ContDiff ℝ ∞ (Y i) := (hem i).1.smul (hX i)
  have hK (i : ι) : HasCompactSupport (Y i) := (hem i).2.1.smul_right
  have hV (i : ι) : ∫ x, f x * divergence (Y i) x ∂μ = 0 :=
    hI i _ (hem i).1 (hem i).2.1 fun x hx => (hd x (hs ((hem i).2.2 hx))).2 i
  have he : (fun x => ∑ i, Y i x) = (fun x => g x • v) := by
    funext x
    simp only [Y, Pi.mul_apply, mul_smul, ← Finset.smul_sum]
    by_cases hx : x ∈ tsupport g
    · have h := (hd x (hs hx)).1.self_apply_inverse v
      rw [assembler_apply] at h
      exact congrArg (fun w : E => g x • w) h
    · have hz : g x = 0 := Function.notMem_support.mp (mt (@subset_tsupport _ _ _ _ g x) hx)
      simp [hz]
  have h := sum_divergence hf Y hY hK hV
  rw [he] at h
  simp_rw [divergence_direction hg] at h
  rw [ContinuousLinearMap.integral_apply (hf.integrable_smul_right_of_hasCompactSupport
    (hg.continuous_fderiv (by simp)) (hk.fderiv ℝ))]
  exact h

end Basis

/-- A trivial continuous annihilator at the point suffices. The available
fields may each be invariant on their own open neighbourhood. -/
theorem local_rigidity (hf : LocallyIntegrable f μ)
    (hspan : ∀ ℓ : E →L[ℝ] ℝ, (∀ U X, IsOpen U → z ∈ U → ContDiff ℝ ∞ X →
      Invariant μ f U X → ℓ (X z) = 0) → ℓ = 0) :
    ∃ U, IsOpen U ∧ z ∈ U ∧ ∃ c : ℝ, ∀ᵐ x ∂μ, x ∈ U → f x = c := by
  classical
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let S := {v : E | ∃ (U : Set E) (X : E → E), IsOpen U ∧ z ∈ U ∧ ContDiff ℝ ∞ X ∧
    Invariant μ f U X ∧ X z = v}
  have hs : Submodule.span ℝ S = ⊤ := by
    by_contra hn
    obtain ⟨ℓ,hℓ,hl⟩ := (Submodule.span ℝ S).exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr hn)
    have he := hspan ℓ.toContinuousLinearMap fun U X ho hz hX hI =>
      hl (Submodule.subset_span (show X z ∈ S from ⟨U,X,ho,hz,hX,hI,rfl⟩))
    exact hℓ (LinearMap.ext fun x => DFunLike.congr_fun he x)
  obtain ⟨T,hT,hspanT,hli⟩ := exists_linearIndependent ℝ S
  have ht : ⊤ ≤ Submodule.span ℝ (range (Subtype.val : T → E)) := by
    have he : range (Subtype.val : T → E) = T := by ext; simp
    rw [he,hspanT,hs]
  let b := Basis.mk hli ht
  let : Fintype T := FiniteDimensional.fintypeBasisIndex b
  have hex : ∀ i : T, ∃ (U : Set E) (X : E → E), IsOpen U ∧ z ∈ U ∧ ContDiff ℝ ∞ X ∧
      Invariant μ f U X ∧ X z = b i := by
    intro i
    rw [show b i = i.val from congrFun (Basis.coe_mk hli ht) i]
    exact hT i.property
  choose U X ho hz hX hI hv using hex
  have hu : ∀ᶠ x in 𝓝 z, ∀ i, x ∈ U i :=
    eventually_all.mpr fun i => (ho i).eventually_mem (hz i)
  have ha := (assembler_smooth b hX).continuous.tendsto z
  have hi := ha.eventually (assembler_invertible b hv).eventually_nhds
  obtain ⟨r,hr,hd⟩ := Metric.mem_nhds_iff.mp (hi.and hu)
  have he := frame_weak_zero hf b hX hI (D := ball z r) fun _ hx => hd hx
  exact ⟨ball z r, isOpen_ball, mem_ball_self hr,
    Rigidity.weak_const hf isOpen_ball ((convex_ball z r).isConnected
      ⟨z,mem_ball_self hr⟩) he⟩

end PC6472.Multi
