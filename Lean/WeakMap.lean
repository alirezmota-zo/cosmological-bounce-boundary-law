import Frame
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# First variation of a weighted comparison map

On a plane chart a test density is pulled back with the spatial Jacobian.
The reference map is the identity on the open chart. Only the pulled-back
test is differentiated, so a locally integrable weight is sufficient.
-/

open MeasureTheory Filter Set Metric ContinuousLinearMap
open scoped ContDiff Topology

noncomputable section
namespace PC6472.Frame

/-- The first-order displacement at a fixed point of the chart. -/
def response (S : ℝ × Plane → Plane) (z : Plane) :=
  fderiv ℝ S (0, z) (1, 0)

/-- Signed spatial Jacobian. Its value is one at the identity. -/
def jac (S : ℝ × Plane → Plane) (ε : ℝ) (z : Plane) :=
  let a := fderiv ℝ S (ε, z) (0, (1, 0))
  let b := fderiv ℝ S (ε, z) (0, (0, 1))
  a.1 * b.2 - a.2 * b.1

/-- Stationarity under the local comparison. The compact window excludes
remote preimages of the test support under any extension of the chart. -/
def Stable (f : Fn) (U : Set Plane) (S : ℝ × Plane → Plane) : Prop :=
  ∀ g : Fn, Test U g → ∀ K : Set Plane, IsCompact K → K ⊆ U → tsupport g ⊆ K →
    HasDerivAt (fun ε : ℝ => ∫ z in K, f z * (g (S (ε,z)) * jac S ε z)) 0 0

variable {S : ℝ × Plane → Plane} {f g : Fn} {U K : Set Plane}

theorem response_smooth (hs : ContDiff ℝ ∞ S) : ContDiff ℝ ∞ (response S) :=
  ((contDiff_infty_iff_fderiv.mp hs).2.comp
    (contDiff_const.prodMk contDiff_id)).clm_apply contDiff_const

theorem jac_smooth (hs : ContDiff ℝ ∞ S) :
    ContDiff ℝ ∞ (fun w : ℝ × Plane => jac S w.1 w.2) := by
  have h (v : Plane) : ContDiff ℝ ∞ (fun w => fderiv ℝ S w (0, v)) :=
    (contDiff_infty_iff_fderiv.mp hs).2.clm_apply contDiff_const
  exact ((h (1,0)).fst.mul (h (0,1)).snd).sub ((h (1,0)).snd.mul (h (0,1)).fst)

theorem parameter_derivative {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : ℝ × Plane → E} (hd : Differentiable ℝ H) (ε : ℝ) (z : Plane) :
    HasDerivAt (fun t => H (t,z)) (fderiv ℝ H (ε,z) (1,0)) ε :=
  (hd (ε,z)).hasFDerivAt.comp_hasDerivAt ε
    ((hasDerivAt_id' ε).prodMk (hasDerivAt_const ε z))

theorem spatial_identity (ho : IsOpen U) (hs : ContDiff ℝ ∞ S)
    (hi : ∀ z ∈ U, S (0,z) = z) {z : Plane} (hz : z ∈ U) (v : Plane) :
    fderiv ℝ S (0,z) (0,v) = v := by
  have he : (fun y : Plane => S (0,y)) =ᶠ[𝓝 z] _root_.id := by
    filter_upwards [ho.mem_nhds hz] with y hy using hi y hy
  have hh := ((hs.differentiable (by simp) (0,z)).hasFDerivAt.comp z
    (hasFDerivAt_prodMk_right (𝕜 := ℝ) (0 : ℝ) z))
  have hid := (hasFDerivAt_id (𝕜 := ℝ) z).congr_of_eventuallyEq he
  exact DFunLike.congr_fun (hh.unique hid) v

/-- Equality of mixed derivatives gives the spatial derivative of the response. -/
theorem column_derivative (hs : ContDiff ℝ ∞ S) (z v : Plane) :
    HasDerivAt (fun ε : ℝ => fderiv ℝ S (ε,z) (0,v))
      (fderiv ℝ (response S) z v) 0 := by
  have hd := (contDiff_infty_iff_fderiv.mp hs).2.differentiable (by simp)
  have he := (parameter_derivative hd 0 z).clm_apply
    (hasDerivAt_const (0 : ℝ) ((0 : ℝ), v))
  have hp := ((hd (0,z)).hasFDerivAt.comp z
    (hasFDerivAt_prodMk_right (𝕜 := ℝ) (0 : ℝ) z)).clm_apply
      (hasFDerivAt_const (𝕜 := ℝ) ((1 : ℝ), (0 : Plane)) z)
  have hs' : IsSymmSndFDerivAt ℝ S (0,z) :=
    hs.contDiffAt.isSymmSndFDerivAt (by simp)
  apply he.congr_deriv
  unfold response
  simp only [Function.comp_apply] at hp
  rw [hp.fderiv]
  simpa using hs' (1,0) (0,v)

theorem jac_identity (ho : IsOpen U) (hs : ContDiff ℝ ∞ S)
    (hi : ∀ z ∈ U, S (0,z) = z) {z : Plane} (hz : z ∈ U) :
    jac S 0 z = 1 := by
  simp [jac, spatial_identity ho hs hi hz]

theorem jac_derivative (ho : IsOpen U) (hs : ContDiff ℝ ∞ S)
    (hi : ∀ z ∈ U, S (0,z) = z) {z : Plane} (hz : z ∈ U) :
    HasDerivAt (fun ε => jac S ε z)
      ((fderiv ℝ (response S) z (1,0)).1 + (fderiv ℝ (response S) z (0,1)).2) 0 := by
  have h₁ (v : Plane) := (fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0
    (column_derivative hs z v)
  have h₂ (v : Plane) := (snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0
    (column_derivative hs z v)
  apply (((h₁ (1,0)).mul (h₂ (0,1))).sub ((h₂ (1,0)).mul (h₁ (0,1)))).congr_deriv
  simp [spatial_identity ho hs hi hz]

/-- The linearised pullback of a test density is its divergence along the response. -/
theorem pullback_derivative (ho : IsOpen U) (hs : ContDiff ℝ ∞ S)
    (hi : ∀ z ∈ U, S (0,z) = z) (hg : Test U g) {z : Plane} (hz : z ∈ U) :
    HasDerivAt (fun ε => g (S (ε,z)) * jac S ε z)
      (fderiv ℝ (g * fun y => (response S y).1) z (1,0) +
       fderiv ℝ (g * fun y => (response S y).2) z (0,1)) 0 := by
  have hd := hg.1.differentiable (by simp)
  have hr := (response_smooth hs).differentiable (by simp) z
  have hh := (hd (S (0,z))).hasFDerivAt.comp_hasDerivAt 0
    (parameter_derivative (hs.differentiable (by simp)) 0 z)
  have he : fderiv ℝ g z (response S z) =
      (response S z).1 * fderiv ℝ g z (1,0) + (response S z).2 * fderiv ℝ g z (0,1) := by
    have hv : response S z = (response S z).1 • ((1,0) : Plane) +
        (response S z).2 • ((0,1) : Plane) := by simp
    conv_lhs => rw [hv, map_add, map_smul, map_smul]
    rfl
  apply (hh.mul (jac_derivative ho hs hi hz)).congr_deriv
  rw [fderiv_mul (hd z) hr.fst, fderiv_mul (hd z) hr.snd,
    hr.hasFDerivAt.fst.fderiv, hr.hasFDerivAt.snd.fderiv]
  simp only [Function.comp_apply, hi z hz, jac_identity ho hs hi hz, add_apply, smul_apply,
    smul_eq_mul, comp_apply]
  rw [show fderiv ℝ S (0,z) (1,0) = response S z from rfl, he]
  simp
  ring

/-- A single compact bound on the parameter derivative suffices for local
differentiation under the integral against a locally integrable weight. -/
theorem weighted_derivative {H : ℝ × Plane → ℝ}
    (hf : LocallyIntegrable f volume) (hK : IsCompact K) (hH : ContDiff ℝ ∞ H) :
    HasDerivAt (fun ε : ℝ => ∫ z in K, f z * H (ε,z))
      (∫ z in K, f z * (fderiv ℝ H (0,z) (1,0))) 0 := by
  let D := fun w => fderiv ℝ H w (1,0)
  have hd : Continuous D := (hH.continuous_fderiv (by simp)).clm_apply continuous_const
  have hw := hf.integrableOn_isCompact hK
  have hint {L : ℝ × Plane → ℝ} (hL : Continuous L) (ε : ℝ) :
      Integrable (fun z => f z * L (ε,z)) (volume.restrict K) :=
    hw.mul_continuousOn (hL.comp (continuous_const.prodMk continuous_id)).continuousOn hK
  obtain ⟨C, hC⟩ := ((isCompact_Icc (a := (-1 : ℝ)) (b := 1)).prod hK).exists_bound_of_continuousOn
    hd.continuousOn
  have hdom : ∀ᵐ z ∂volume.restrict K, ∀ t ∈ Icc (-1 : ℝ) 1,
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
      (parameter_derivative (hH.differentiable (by simp)) t z).const_mul (f z))).2

theorem test_integrable (hf : LocallyIntegrable f volume) (hg : Test U g) (v : Plane) :
    Integrable (fun z => f z * fderiv ℝ g z v) :=
  hf.integrable_smul_right_of_hasCompactSupport
    ((hg.1.continuous_fderiv (by simp)).clm_apply continuous_const) (hg.2.1.fderiv_apply ℝ v)

/-- Evaluation of the vector-valued weak derivative on a compact test window. -/
theorem J_window (hf : LocallyIntegrable f volume) (hg : Test U g)
    (hk : tsupport g ⊆ K) (v : Plane) :
    J f g v = ∫ z in K, f z * fderiv ℝ g z v := by
  rw [J, ContinuousLinearMap.integral_apply
    (hf.integrable_smul_right_of_hasCompactSupport
      (hg.1.continuous_fderiv (by simp)) (hg.2.1.fderiv ℝ))]
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro z hz
  simp [fderiv_of_notMem_tsupport ℝ (mt (@hk z) hz)]

/-- Exact first variation of the weighted test integral, for any compact
window containing the original test support. -/
theorem comparison_derivative (hf : LocallyIntegrable f volume)
    (ho : IsOpen U) (hs : ContDiff ℝ ∞ S) (hi : ∀ z ∈ U, S (0,z) = z)
    (hg : Test U g) (hK : IsCompact K) (hku : K ⊆ U) (hsk : tsupport g ⊆ K) :
    HasDerivAt (fun ε : ℝ => ∫ z in K, f z * (g (S (ε,z)) * jac S ε z))
      (J f (g * fun z => (response S z).1) (1,0) +
       J f (g * fun z => (response S z).2) (0,1)) 0 := by
  let H : ℝ × Plane → ℝ := fun w => g (S w) * jac S w.1 w.2
  have hH : ContDiff ℝ ∞ H := (hg.1.comp hs).mul (jac_smooth hs)
  have h₁ := hg.mul (response_smooth hs).fst
  have h₂ := hg.mul (response_smooth hs).snd
  apply (weighted_derivative hf hK hH).congr_deriv
  rw [J_window hf h₁ (tsupport_mul_subset_left.trans hsk),
    J_window hf h₂ (tsupport_mul_subset_left.trans hsk),
    ← integral_add (test_integrable hf h₁ (1,0)).restrict (test_integrable hf h₂ (0,1)).restrict]
  apply setIntegral_congr_fun hK.measurableSet
  intro z hz
  have he := (parameter_derivative (hH.differentiable (by simp)) 0 z).unique
    (pullback_derivative ho hs hi hg (hku hz))
  simp only [he, mul_add]

theorem Stable.invariant (h : Stable f U S) (hf : LocallyIntegrable f volume)
    (ho : IsOpen U) (hs : ContDiff ℝ ∞ S) (hi : ∀ z ∈ U, S (0,z) = z) :
    Invariant f U (fun z => (response S z).1) (fun z => (response S z).2) := by
  intro g hg
  exact (comparison_derivative hf ho hs hi hg hg.2.1.isCompact hg.2.2 Subset.rfl).unique
    (h g hg _ hg.2.1.isCompact hg.2.2 Subset.rfl)

theorem Invariant.stable
    (h : Invariant f U (fun z => (response S z).1) (fun z => (response S z).2))
    (hf : LocallyIntegrable f volume) (ho : IsOpen U) (hs : ContDiff ℝ ∞ S)
    (hi : ∀ z ∈ U, S (0,z) = z) : Stable f U S := by
  intro g hg K hK hku hsk
  exact (comparison_derivative hf ho hs hi hg hK hku hsk).congr_deriv (h g hg)

/-- The constant density kills every test derivative by integration by parts
with respect to planar Lebesgue measure. -/
theorem J_constant (c : ℝ) (hg : Test U g) (v : Plane) :
    J (fun _ => c) g v = 0 := by
  let : Measure.IsAddHaarMeasure (volume : Measure Plane) := by
    rw [Measure.volume_eq_prod ℝ ℝ]
    infer_instance
  have hf : LocallyIntegrable (fun _ : Plane => c) volume := locallyIntegrable_const _
  have h₁ : Integrable (fun z => fderiv ℝ (fun _ : Plane => c) z v * g z) := by
    simp
  have h₂ : Integrable (fun z => c * g z) :=
    (hg.1.continuous.integrable_of_hasCompactSupport hg.2.1).const_mul c
  have he := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    h₁ (test_integrable hf hg v) h₂
    (fun _ _ => differentiableAt_const _) (fun z _ => hg.1.differentiable (by simp) z)
  rw [J_window hf hg (subset_univ _) v, Measure.restrict_univ, he]
  simp

theorem invariant_constant (c : ℝ) {a b : Fn}
    (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) :
    Invariant (fun _ => c) U a b := by
  intro g hg
  rw [J_constant c (hg.mul ha), J_constant c (hg.mul hb), add_zero]

/-- Every constant canonical density satisfies the comparison postulate. -/
theorem stable_constant (c : ℝ) (ho : IsOpen U) (hs : ContDiff ℝ ∞ S)
    (hi : ∀ z ∈ U, S (0,z) = z) : Stable (fun _ => c) U S :=
  (invariant_constant c (response_smooth hs).fst (response_smooth hs).snd).stable
    (locallyIntegrable_const _) ho hs hi

end PC6472.Frame
