import ManyFrame
import ManyEndpoint
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Finite-dimensional first variation in a weighted chart

We pull a test density back by the actual comparison map S. Its
absolute Jacobian agrees with the signed determinant near the identity.
A smooth positive weight may account for a change of the reference volume
in coordinates.
All integrals before differentiation use a compact window in the chart.
-/

noncomputable section
open MeasureTheory Filter Set Module
open scoped Topology ContDiff
namespace PC6472.Multi

section Determinant

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A non-identity permutation moves another index besides any specified one. -/
private theorem moved {σ : Equiv.Perm ι} (hσ : σ ≠ 1) (i : ι) :
    ∃ j, j ≠ i ∧ σ j ≠ j := by
  by_contra! h
  apply hσ
  ext j
  change σ j = j
  by_cases hj : j = i
  · subst j
    by_contra h'
    exact h' (σ.injective (h (σ i) h'))
  · exact h j hj

/-- At the identity only the identity permutation contributes to the
derivative in the determinant expansion. -/
private theorem matrix_det_derivative {A : ℝ → Matrix ι ι ℝ} {B : Matrix ι ι ℝ}
    (h0 : A 0 = 1) (hd : ∀ i j, HasDerivAt (fun t => A t i j) (B i j) 0) :
    HasDerivAt (fun t => (A t).det) B.trace 0 := by
  let d := fun (σ : Equiv.Perm ι) =>
    (Int.cast (σ.sign.val) : ℝ) *
      ∑ i, (∏ j ∈ Finset.univ.erase i, A 0 (σ j) j) • (B (σ i) i)
  have hs (σ : Equiv.Perm ι) :
      HasDerivAt (fun t => (Int.cast (σ.sign.val) : ℝ) * ∏ i, A t (σ i) i) (d σ) 0 :=
    (HasDerivAt.fun_finsetProd (u := Finset.univ) (f := fun i t => A t (σ i) i)
      (f' := fun i => B (σ i) i) (fun i _ => hd _ _)).const_mul _
  simp_rw [Matrix.det_apply']
  apply (HasDerivAt.fun_sum (u := Finset.univ) (fun σ _ => hs σ)).congr_deriv
  rw [Finset.sum_eq_single 1]
  · have he (i : ι) : A 0 i i = 1 := by simp [h0]
    simp [d, he, Matrix.trace]
  · intro σ _ hσ
    unfold d
    suffices (∑ i, (∏ j ∈ Finset.univ.erase i, A 0 (σ j) j) • (B (σ i) i)) = 0 by
      rw [this,mul_zero]
    apply Finset.sum_eq_zero
    intro i _
    obtain ⟨j,hj,hj'⟩ := moved hσ i
    have he : A 0 (σ j) j = 0 := by simp [h0, hj']
    rw [Finset.prod_eq_zero (f := fun k => A 0 (σ k) k) (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩) he, zero_smul]
  · simp

end Determinant

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem det_derivative_at_identity {A : ℝ → E →L[ℝ] E} {B : E →L[ℝ] E}
    (h0 : ∀ v, A 0 v = v) (hd : ∀ v, HasDerivAt (fun t => A t v) (B v) 0) :
    HasDerivAt (fun t => LinearMap.det (A t).toLinearMap) (LinearMap.trace ℝ E B.toLinearMap) 0 := by
  let b := Module.finBasis ℝ E
  simp_rw [← LinearMap.det_toMatrix b, LinearMap.trace_eq_matrix_trace ℝ b]
  apply matrix_det_derivative
  · have he : (A 0).toLinearMap = LinearMap.id := LinearMap.ext h0
    rw [he, LinearMap.toMatrix_id]
  · intro i j
    simp_rw [LinearMap.toMatrix_apply]
    exact (b.coord i).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 (hd (b j))

theorem det_smooth :
    ContDiff ℝ ∞ (fun A : E →L[ℝ] E => LinearMap.det A.toLinearMap) := by
  let b := Module.finBasis ℝ E
  simp_rw [← LinearMap.det_toMatrix b, Matrix.det_apply', LinearMap.toMatrix_apply]
  apply ContDiff.sum
  intro σ _
  apply contDiff_const.mul
  apply contDiff_prod
  intro i _
  exact (b.coord (σ i)).toContinuousLinearMap.contDiff.comp
    (contDiff_id.clm_apply (contDiff_const (c := b i)))

variable {S : ℝ × E → E} {U K : Set E} {f g w : E → ℝ}

def spatial (S : ℝ × E → E) (t : ℝ) (z : E) : E →L[ℝ] E :=
  (fderiv ℝ S (t,z)).comp (ContinuousLinearMap.inr ℝ ℝ E)

omit [FiniteDimensional ℝ E] in
theorem spatial_eq (hs : ContDiff ℝ ∞ S) (t : ℝ) (z : E) :
    spatial S t z = fderiv ℝ (fun y => S (t,y)) z :=
  (((hs.differentiable (by simp) (t,z)).hasFDerivAt.comp z
    (hasFDerivAt_prodMk_right (𝕜 := ℝ) t z)).fderiv).symm

def jac (S : ℝ × E → E) (t : ℝ) (z : E) : ℝ :=
  LinearMap.det (spatial S t z).toLinearMap

theorem jac_smooth (hs : ContDiff ℝ ∞ S) :
    ContDiff ℝ ∞ (fun x : ℝ × E => jac S x.1 x.2) :=
  det_smooth.comp ((contDiff_infty_iff_fderiv.mp hs).2.clm_comp
    (contDiff_const (c := ContinuousLinearMap.inr ℝ ℝ E)))

omit [FiniteDimensional ℝ E] in
private theorem parameter {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {H : ℝ × E → F} (hd : Differentiable ℝ H) (ε : ℝ) (z : E) :
    HasDerivAt (fun t => H (t,z)) (fderiv ℝ H (ε,z) (1,0)) ε :=
  (hd (ε,z)).hasFDerivAt.comp_hasDerivAt ε
    ((hasDerivAt_id' ε).prodMk (hasDerivAt_const ε z))

omit [FiniteDimensional ℝ E] in
theorem spatial_identity (ho : IsOpen U) (hs : ContDiff ℝ ∞ S)
    (hi : ∀ z ∈ U, S (0,z) = z) {z : E} (hz : z ∈ U) (v : E) :
    spatial S 0 z v = v := by
  have he : (fun y : E => S (0,y)) =ᶠ[𝓝 z] _root_.id := by
    filter_upwards [ho.mem_nhds hz] with y hy using hi y hy
  have hh := ((hs.differentiable (by simp) (0,z)).hasFDerivAt.comp z
    (hasFDerivAt_prodMk_right (𝕜 := ℝ) (0 : ℝ) z))
  have hid := (hasFDerivAt_id (𝕜 := ℝ) z).congr_of_eventuallyEq he
  exact DFunLike.congr_fun (hh.unique hid) v

omit [FiniteDimensional ℝ E] in
theorem column_derivative (hs : ContDiff ℝ ∞ S) (z v : E) :
    HasDerivAt (fun ε : ℝ => spatial S ε z v)
      (fderiv ℝ (response S) z v) 0 := by
  have hd := (contDiff_infty_iff_fderiv.mp hs).2.differentiable (by simp)
  have he := (parameter hd 0 z).clm_apply
    (hasDerivAt_const (0 : ℝ) ((0 : ℝ), v))
  have hp := ((hd (0,z)).hasFDerivAt.comp z
    (hasFDerivAt_prodMk_right (𝕜 := ℝ) (0 : ℝ) z)).clm_apply
      (hasFDerivAt_const (𝕜 := ℝ) ((1 : ℝ), (0 : E)) z)
  have hs' : IsSymmSndFDerivAt ℝ S (0,z) :=
    hs.contDiffAt.isSymmSndFDerivAt (by simp)
  apply he.congr_deriv
  unfold response
  simp only [Function.comp_apply] at hp
  rw [hp.fderiv]
  simpa using hs' (1,0) (0,v)

omit [FiniteDimensional ℝ E] in
theorem jac_identity (ho : IsOpen U) (hs : ContDiff ℝ ∞ S)
    (hi : ∀ z ∈ U, S (0,z) = z) {z : E} (hz : z ∈ U) :
    jac S 0 z = 1 := by
  have he : (spatial S 0 z).toLinearMap = LinearMap.id :=
    LinearMap.ext (spatial_identity ho hs hi hz)
  rw [jac, he, LinearMap.det_id]

theorem jac_derivative (ho : IsOpen U) (hs : ContDiff ℝ ∞ S)
    (hi : ∀ z ∈ U, S (0,z) = z) {z : E} (hz : z ∈ U) :
    HasDerivAt (fun ε => jac S ε z) (divergence (response S) z) 0 :=
  det_derivative_at_identity (A := fun ε => spatial S ε z) (B := fderiv ℝ (response S) z)
    (spatial_identity ho hs hi hz) (column_derivative hs z)

theorem pullback_derivative (ho : IsOpen U) (hs : ContDiff ℝ ∞ S)
    (hi : ∀ z ∈ U, S (0,z) = z) (hg : ContDiff ℝ ∞ g) {z : E} (hz : z ∈ U) :
    HasDerivAt (fun ε => g (S (ε,z)) * jac S ε z)
      (divergence (fun y => g y • response S y) z) 0 := by
  have hd := hg.differentiable (by simp)
  have hr := (response_smooth hs).differentiable (by simp) z
  have hh := (hd (S (0,z))).hasFDerivAt.comp_hasDerivAt 0
    (parameter (hs.differentiable (by simp)) 0 z)
  apply (hh.mul (jac_derivative ho hs hi hz)).congr_deriv
  unfold divergence
  rw [fderiv_fun_smul (hd z) hr]
  simp only [Function.comp_apply, hi z hz, jac_identity ho hs hi hz, mul_one]
  change _ = LinearMap.trace ℝ E (g z • (fderiv ℝ (response S) z).toLinearMap +
    (fderiv ℝ g z).toLinearMap.smulRight (response S z))
  rw [map_add, map_smul, LinearMap.trace_smulRight, smul_eq_mul, add_comm]
  rfl

variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E}

/-- Weak stationarity of the pulled-back test density. The weight w is
the reference volume relative to additive Haar coordinates. -/
def Stable (μ : Measure E) (f : E → ℝ) (U : Set E) (w : E → ℝ) (S : ℝ × E → E) : Prop :=
  ∀ g : E → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g → tsupport g ⊆ U →
    ∀ K : Set E, IsCompact K → K ⊆ U → tsupport g ⊆ K →
    HasDerivAt (fun ε : ℝ => ∫ z in K, f z *
      ((g * w) (S (ε,z)) * |jac S ε z|) ∂μ) 0 0

omit [FiniteDimensional ℝ E] in
/-- A single compact bound on the parameter derivative suffices for local
differentiation under the integral against a locally integrable weight. -/
theorem weighted_derivative {H : ℝ × E → ℝ}
    (hf : LocallyIntegrable f μ) (hK : IsCompact K) (hH : ContDiff ℝ ∞ H) :
    HasDerivAt (fun ε : ℝ => ∫ z in K, f z * H (ε,z) ∂μ)
      (∫ z in K, f z * (fderiv ℝ H (0,z) (1,0)) ∂μ) 0 := by
  let D := fun w => fderiv ℝ H w (1,0)
  have hd : Continuous D := (hH.continuous_fderiv (by simp)).clm_apply continuous_const
  have hw := hf.integrableOn_isCompact hK
  have hint {L : ℝ × E → ℝ} (hL : Continuous L) (ε : ℝ) :
      Integrable (fun z => f z * L (ε,z)) (μ.restrict K) :=
    hw.mul_continuousOn (hL.comp (continuous_const.prodMk continuous_id)).continuousOn hK
  obtain ⟨C, hC⟩ := ((isCompact_Icc (a := (-1 : ℝ)) (b := 1)).prod hK).exists_bound_of_continuousOn
    hd.continuousOn
  have hdom : ∀ᵐ z ∂μ.restrict K, ∀ t ∈ Icc (-1 : ℝ) 1,
      ‖f z * D (t,z)‖ ≤ ‖f z‖ * C := by
    filter_upwards [ae_restrict_mem hK.measurableSet] with z hz
    intro t ht
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hC (t,z) ⟨ht,hz⟩) (norm_nonneg _)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun ε z => f z * H (ε,z)) (F' := fun ε z => f z * D (ε,z))
    (Icc_mem_nhds (by norm_num : (-1 : ℝ) < 0) zero_lt_one)
    (Eventually.of_forall fun t => (hint hH.continuous t).aestronglyMeasurable)
    (hint hH.continuous 0) (hint hd 0).aestronglyMeasurable
    hdom (hw.norm.mul_const C) (Eventually.of_forall fun z t _ =>
      (parameter (hH.differentiable (by simp)) t z).const_mul (f z))).2

/-- The compact window may be any compact neighbourhood of the support,
or the support itself. -/
theorem signed_derivative (hf : LocallyIntegrable f μ)
    (ho : IsOpen U) (hs : ContDiff ℝ ∞ S) (hi : ∀ z ∈ U, S (0,z) = z)
    (hg : ContDiff ℝ ∞ g) (hK : IsCompact K) (hku : K ⊆ U) (hsk : tsupport g ⊆ K) :
    HasDerivAt (fun ε : ℝ => ∫ z in K, f z * (g (S (ε,z)) * jac S ε z) ∂μ)
      (∫ z, f z * divergence (fun y => g y • response S y) z ∂μ) 0 := by
  let H : ℝ × E → ℝ := fun w => g (S w) * jac S w.1 w.2
  have hH : ContDiff ℝ ∞ H := (hg.comp hs).mul (jac_smooth hs)
  apply (weighted_derivative hf hK hH).congr_deriv
  have hzero : ∀ z ∈ Kᶜ, f z * divergence (fun y => g y • response S y) z = 0 := by
    intro z hz
    have hg0 : z ∉ tsupport g := mt (@hsk z) hz
    have he : (fun y => g y • response S y) =ᶠ[𝓝 z] (fun _ => (0 : E)) := by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hg0] with y hy
      change g y = 0 at hy
      simp [hy]
    rw [divergence, he.fderiv_eq, fderiv_const_apply]
    change f z * LinearMap.trace ℝ E 0 = 0
    rw [map_zero,mul_zero]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
  apply setIntegral_congr_fun hK.measurableSet
  intro z hz
  have he := (parameter (hH.differentiable (by simp)) 0 z).unique
    (pullback_derivative ho hs hi hg (hku hz))
  exact congrArg (fun r : ℝ => f z * r) he

theorem comparison_derivative (hf : LocallyIntegrable f μ)
    (ho : IsOpen U) (hs : ContDiff ℝ ∞ S) (hi : ∀ z ∈ U, S (0,z) = z)
    (hg : ContDiff ℝ ∞ g) (hK : IsCompact K) (hku : K ⊆ U) (hsk : tsupport g ⊆ K) :
    HasDerivAt (fun ε : ℝ => ∫ z in K, f z * (g (S (ε,z)) * |jac S ε z|) ∂μ)
      (∫ z, f z * divergence (fun y => g y • response S y) z ∂μ) 0 := by
  have hj : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ z ∈ K, 0 < jac S t z := by
    apply hK.eventually_forall_of_forall_eventually
    intro z hz
    have hpos : 0 < jac S 0 z := by rw [jac_identity ho hs hi (hku hz)]; exact zero_lt_one
    exact (jac_smooth hs).continuous.continuousAt.eventually (eventually_gt_nhds hpos)
  apply (signed_derivative hf ho hs hi hg hK hku hsk).congr_of_eventuallyEq
  filter_upwards [hj] with t ht
  apply setIntegral_congr_fun hK.measurableSet
  intro z hz
  simp only [abs_of_pos (ht z hz)]

theorem Stable.invariant (h : Stable μ f U w S) (hf : LocallyIntegrable f μ)
    (ho : IsOpen U) (hs : ContDiff ℝ ∞ S) (hi : ∀ z ∈ U, S (0,z) = z)
    (hw : ContDiff ℝ ∞ w) (hp : ∀ z ∈ U, 0 < w z) :
    Invariant μ f U (response S) := by
  intro g hg hk hu
  have hsub : tsupport (g / w) ⊆ tsupport g := by
    rw [div_eq_mul_inv]
    exact tsupport_mul_subset_left
  have hq : ContDiff ℝ ∞ (g / w) := by
    apply contDiff_iff_contDiffAt.mpr
    intro z
    by_cases hz : z ∈ tsupport g
    · exact hg.contDiffAt.div hw.contDiffAt (hp z (hu hz)).ne'
    · exact (contDiff_const (c := (0 : ℝ))).contDiffAt.congr_of_eventuallyEq
        (notMem_tsupport_iff_eventuallyEq.mp (mt (@hsub z) hz))
  have hK := HasCompactSupport.of_support_subset_isCompact hk.isCompact
    ((subset_tsupport _).trans hsub)
  have he : g / w * w = g := by
    funext z
    by_cases hz : z ∈ tsupport g
    · exact div_mul_cancel₀ (g z) (hp z (hu hz)).ne'
    · have h0 : g z = 0 := Function.notMem_support.mp (mt (@subset_tsupport _ _ _ _ g z) hz)
      simp [h0]
  have hD := h _ hq hK (hsub.trans hu) _ hk.isCompact hu hsub
  rw [he] at hD
  exact (comparison_derivative hf ho hs hi hg hk.isCompact hu Subset.rfl).unique hD

theorem Invariant.stable (h : Invariant μ f U (response S)) (hf : LocallyIntegrable f μ)
    (ho : IsOpen U) (hs : ContDiff ℝ ∞ S) (hi : ∀ z ∈ U, S (0,z) = z)
    (hw : ContDiff ℝ ∞ w) : Stable μ f U w S := by
  intro g hg hk hu K hK hku hsk
  have hsub : tsupport (g * w) ⊆ tsupport g := tsupport_mul_subset_left
  have hC := HasCompactSupport.of_support_subset_isCompact hk.isCompact
    ((subset_tsupport _).trans hsub)
  exact (comparison_derivative hf ho hs hi (hg.mul hw) hK hku (hsub.trans hsk)).congr_deriv
    (h _ (hg.mul hw) hC (hsub.trans hu))

theorem stable_const (μ : Measure E) [μ.IsAddHaarMeasure] (c : ℝ)
    (ho : IsOpen U) (hs : ContDiff ℝ ∞ S) (hi : ∀ z ∈ U, S (0,z) = z)
    (hw : ContDiff ℝ ∞ w) : Stable μ (fun _ => c) U w S :=
  (invariant_const μ c U (response_smooth hs)).stable (locallyIntegrable_const _) ho hs hi hw

end PC6472.Multi
