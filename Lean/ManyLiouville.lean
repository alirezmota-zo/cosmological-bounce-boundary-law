import BallLaw
import ManyConnection
import ManyComparison
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Cotangent Liouville volume in a moving orthonormal frame

The frame B(q) converts orthonormal components to chart velocities.
The coframe A(q) is its inverse. We identify coordinate covectors with
vectors by the Euclidean inner product, so a momentum p recorded in the
moving frame has canonical coordinate representative W A(q)† p.
The derivative in q can contribute a shear. Its determinant depends
only on the fibre map and the first coordinate is unchanged.
-/

noncomputable section
open MeasureTheory Set Module Filter
open scoped Topology ContDiff RealInnerProductSpace
namespace PC6472.Multi

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- A lower block triangular linear map whose upper diagonal block is the identity. -/
theorem triangular_det (T : (E × E) →ₗ[ℝ] (E × E)) (D : E →ₗ[ℝ] E)
    (h₁ : ∀ u, (T u).1 = u.1) (h₂ : ∀ p, (T (0,p)).2 = D p) :
    LinearMap.det T = LinearMap.det D := by
  let b := Module.finBasis ℝ E
  let C := (LinearMap.snd ℝ E E).comp (T.comp (LinearMap.inl ℝ E E))
  have he : LinearMap.toMatrix (b.prod b) (b.prod b) T =
      Matrix.fromBlocks (LinearMap.toMatrix b b LinearMap.id) 0
        (LinearMap.toMatrix b b C) (LinearMap.toMatrix b b D) := by
    ext i j
    rcases i with i|i <;> rcases j with j|j <;>
      simp only [LinearMap.toMatrix_apply, Basis.prod_repr_inl, Basis.prod_repr_inr,
        Basis.prod_apply, Sum.elim_inl, Sum.elim_inr, Function.comp_apply,
        LinearMap.inl_apply, LinearMap.inr_apply, h₁, h₂,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
        Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, LinearMap.id_apply, map_zero,
        zero_apply]
    rfl
  rw [← LinearMap.det_toMatrix (b.prod b), he, Matrix.det_fromBlocks_zero₁₂,
    LinearMap.det_toMatrix, LinearMap.det_toMatrix, LinearMap.det_id, one_mul]

/-- In real coordinates the adjoint has the same determinant. -/
theorem det_adjoint (A : E →L[ℝ] E) :
    (ContinuousLinearMap.adjoint A).det = A.det := by
  let b := stdOrthonormalBasis ℝ E
  unfold ContinuousLinearMap.det
  rw [← ContinuousLinearMap.adjoint_toLinearMap, ← LinearMap.det_toMatrix b.toBasis,
    LinearMap.toMatrix_adjoint, Matrix.det_conjTranspose, LinearMap.det_toMatrix]
  rfl

theorem gram_det (A : E →L[ℝ] E) :
    ((ContinuousLinearMap.adjoint A).comp A).det = |A.det| ^ 2 := by
  change LinearMap.det ((ContinuousLinearMap.adjoint A).toLinearMap.comp A.toLinearMap) = _
  rw [LinearMap.det_comp, sq_abs, sq]
  exact congrArg (fun t => t * A.det) (det_adjoint A)

namespace Chart

variable (d : Chart E) {q : E} {z : Mark E} {W : ℝ}

def volumeWeight (q : E) : ℝ := |(d.coframe q).det|

def canonicalCoordinates (W : ℝ) (z : Mark E) : Mark E :=
  (z.1, W • ContinuousLinearMap.adjoint (d.coframe z.1) z.2)

theorem frame_invertible (hq : q ∈ d.U) : (d.B q).IsInvertible :=
  ⟨(LinearEquiv.ofBijective (d.B q).toLinearMap (d.basis q hq)).toContinuousLinearEquiv, rfl⟩

theorem coframe_det (hq : q ∈ d.U) : (d.coframe q).det * (d.B q).det = 1 := by
  have he : (d.coframe q).toLinearMap.comp (d.B q).toLinearMap = LinearMap.id :=
    LinearMap.ext (d.coframe_frame hq)
  unfold ContinuousLinearMap.det
  rw [← LinearMap.det_comp, he, LinearMap.det_id]

theorem weight_pos (hq : q ∈ d.U) : 0 < d.volumeWeight q :=
  abs_pos.mpr (left_ne_zero_of_mul_eq_one (d.coframe_det hq))

theorem weight_smooth (hq : q ∈ d.U) : ContDiffAt ℝ ∞ d.volumeWeight q := by
  have he : ContDiffAt ℝ ∞ (fun r => (d.coframe r).det) q :=
    det_smooth.contDiffAt.comp q (d.coframe_smooth hq)
  simpa only [volumeWeight, Real.norm_eq_abs] using! he.norm ℝ (left_ne_zero_of_mul_eq_one (d.coframe_det hq))

theorem weight_gram (q : E) :
    d.volumeWeight q ^ 2 = ((ContinuousLinearMap.adjoint (d.coframe q)).comp (d.coframe q)).det :=
  (gram_det (d.coframe q)).symm

/-- The transformed momentum has the required pairing with every field velocity. -/
theorem canonical_pairing (hz : z.1 ∈ d.U) (W : ℝ) (v : E) :
    ⟪(d.canonicalCoordinates W z).2, d.B z.1 v⟫ = W * ⟪z.2,v⟫ := by
  simp only [canonicalCoordinates, real_inner_smul_left, ContinuousLinearMap.adjoint_inner_left,
    d.coframe_frame hz]

theorem canonical_smooth (hz : z.1 ∈ d.U) (W : ℝ) :
    ContDiffAt ℝ ∞ (d.canonicalCoordinates W) z := by
  let T : (E →L[ℝ] E) →L[ℝ] (E →L[ℝ] E) :=
    (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := E) (F := E)).toContinuousLinearEquiv.toContinuousLinearMap
  have hA : ContDiffAt ℝ ∞ (fun y : Mark E => T (d.coframe y.1)) z :=
    T.contDiff.contDiffAt.comp z ((d.coframe_smooth hz).comp z contDiffAt_fst)
  exact contDiffAt_fst.prodMk (contDiffAt_const.smul (hA.clm_apply contDiffAt_snd))

/-- The spatial block is the identity, and the vertical derivative is
the linear transformation of the momentum at the fixed field point. -/
theorem canonical_det (hz : z.1 ∈ d.U) (W : ℝ) :
    (fderiv ℝ (d.canonicalCoordinates W) z).det =
      W ^ finrank ℝ E * (d.coframe z.1).det := by
  let T := fderiv ℝ (d.canonicalCoordinates W) z
  let D := ContinuousLinearMap.adjoint (d.coframe z.1)
  have hd : HasFDerivAt (d.canonicalCoordinates W) T z :=
    ((d.canonical_smooth hz W).differentiableAt (by simp)).hasFDerivAt
  have h₁ : ∀ u, (T u).1 = u.1 := fun u =>
    DFunLike.congr_fun (hd.fst.unique hasFDerivAt_fst) u
  have hf : HasFDerivAt (fun p => W • D p)
      ((ContinuousLinearMap.snd ℝ E E).comp T ∘L ContinuousLinearMap.inr ℝ E E) z.2 :=
    hd.snd.comp (f := fun p : E => (z.1,p)) z.2
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) z.1 z.2)
  have h₂ : ∀ p, (T (0,p)).2 = W • D p := fun p =>
    DFunLike.congr_fun (hf.unique (W • D).hasFDerivAt) p
  change LinearMap.det T.toLinearMap = _
  rw [triangular_det _ (W • D.toLinearMap) h₁ h₂, LinearMap.det_smul]
  exact congrArg (fun a => W ^ finrank ℝ E * a) (det_adjoint (d.coframe z.1))

theorem canonical_abs_det (hz : z.1 ∈ d.U) (hw : 0 < W) :
    |(fderiv ℝ (d.canonicalCoordinates W) z).det| =
      W ^ finrank ℝ E * d.volumeWeight z.1 := by
  rw [d.canonical_det hz, abs_mul, abs_of_pos (pow_pos hw _)]
  rfl

theorem canonical_injOn (hw : 0 < W) {s : Set (Mark E)} (hu : ∀ z ∈ s, z.1 ∈ d.U) :
    InjOn (d.canonicalCoordinates W) s := by
  rintro ⟨q,p⟩ h₁ ⟨r,t⟩ h₂ h
  have he : q = r := congrArg Prod.fst h
  subst r
  refine Prod.ext rfl ?_
  apply ext_inner_right ℝ
  intro v
  have h₃ := d.canonical_pairing (hu _ h₁) W v
  rw [h, d.canonical_pairing (hu _ h₂) W v] at h₃
  exact mul_left_cancel₀ hw.ne' h₃.symm

/-- A smooth positive representative of the volume weight near any
particular mark can be used in the comparison theorem. -/
theorem weight_extension (hz : z.1 ∈ d.U) :
    ∃ w : Mark E → ℝ, ContDiff ℝ ∞ w ∧ (∀ u, 0 < w u) ∧
      ∀ᶠ u in 𝓝 z, w u = d.volumeWeight u.1 := by
  have hu : ∀ᶠ u in 𝓝 z, u.1 ∈ d.U :=
    (continuous_fst.tendsto z).eventually (d.op.eventually_mem hz)
  let f := fun u : Mark E => Real.log (d.volumeWeight u.1)
  have hf : ∀ᶠ u in 𝓝 z, ContDiffAt ℝ ∞ f u := by
    filter_upwards [hu] with u h
    exact ((d.weight_smooth h).log (d.weight_pos h).ne').comp u contDiffAt_fst
  obtain ⟨h,hh,he⟩ := Flow.extend hf
  refine ⟨fun u => Real.exp (h u), hh.exp, fun u => Real.exp_pos _, ?_⟩
  filter_upwards [hu,he] with u h₁ h₂
  rw [h₂]
  exact Real.exp_log (d.weight_pos h₁)

variable [MeasurableSpace E] [BorelSpace E]

/-- Liouville volume in cotangent coordinates equals W^m times the
integral of the chart volume factor in moving-frame coordinates. -/
theorem liouville_volume (hw : 0 < W) {s : Set (Mark E)}
    (hs : MeasurableSet s) (hu : ∀ z ∈ s, z.1 ∈ d.U) :
    volume (d.canonicalCoordinates W '' s) = ENNReal.ofReal (W ^ finrank ℝ E) *
      ∫⁻ z in s, ENNReal.ofReal (d.volumeWeight z.1) ∂(volume.prod volume) := by
  rw [Measure.volume_eq_prod E E, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hd : ∀ z ∈ s, HasFDerivWithinAt (d.canonicalCoordinates W)
      (fderiv ℝ (d.canonicalCoordinates W) z) s z := fun z hz =>
    ((d.canonical_smooth (hu z hz) W).differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt
  rw [← lintegral_abs_det_fderiv_eq_addHaar_image (volume.prod volume) hs hd
    (d.canonical_injOn hw hu)]
  apply setLIntegral_congr_fun hs
  intro z hz
  simp only [d.canonical_abs_det (hu z hz) hw, ENNReal.ofReal_mul (pow_pos hw _).le]


/-- The base volume is extended by zero off the coordinate patch. -/
def baseVolume : Measure E :=
  volume.withDensity (d.U.indicator fun q => ENNReal.ofReal |(d.B q).det|⁻¹)

theorem liouville_product (hw : 0 < W) {s : Set (Mark E)}
    (hs : MeasurableSet s) (hu : ∀ z ∈ s, z.1 ∈ d.U) :
    volume (d.canonicalCoordinates W '' s) =
      ENNReal.ofReal (W ^ finrank ℝ E) * (d.baseVolume.prod volume) s := by
  have hB : Continuous (fun q => (d.B q).det) := (det_smooth.comp d.dB).continuous
  have hm : Measurable (d.U.indicator fun q => ENNReal.ofReal |(d.B q).det|⁻¹) :=
    hB.abs.measurable.inv.ennreal_ofReal.indicator d.op.measurableSet
  rw [d.liouville_volume hw hs hu, baseVolume, prod_withDensity_left hm,
    withDensity_apply _ hs]
  congr 1
  apply setLIntegral_congr_fun hs
  intro z hz
  have he := eq_inv_of_mul_eq_one_left (d.coframe_det (hu z hz))
  simp only [volumeWeight, he, abs_inv, indicator_of_mem (hu z hz)]

/-- Identification with a specified chart density uses its equality
to the coframe weight on the chart only. -/
theorem baseVolume_eq {w : E → ℝ} (hw : ∀ q ∈ d.U, w q = d.volumeWeight q) :
    d.baseVolume = (volume.restrict d.U).withDensity (fun q => ENNReal.ofReal (w q)) := by
  rw [baseVolume, withDensity_indicator d.op.measurableSet]
  apply withDensity_congr_ae
  filter_upwards [ae_restrict_mem d.op.measurableSet] with r hr
  rw [hw r hr, volumeWeight, eq_inv_of_mul_eq_one_left (d.coframe_det hr), abs_inv]

open BallLaw

/-- On measured subsets of the ball bundle in this patch, the product
measure used for the probability law is the canonical coordinate volume. -/
theorem liouville_canonical {m : ℕ} (D : Chart (Fibre m)) {κ W : ℝ} {V : Fibre m → ℝ}
    (hw : 0 < W) {s : Set (Mark (Fibre m))} (hs : MeasurableSet s)
    (hu : ∀ z ∈ s, inside D κ V z) :
    volume (D.canonicalCoordinates W '' s) =
      BallLaw.canonical m D.baseVolume (BallLaw.radius κ V) W s := by
  have ht : s ⊆ tube m (BallLaw.radius κ V) := fun z hz => (hu z hz).2
  rw [D.liouville_product hw hs (fun z hz => (hu z hz).1), BallLaw.canonical,
    smul_apply, smul_eq_mul, Measure.restrict_eq_self _ ht, finrank_euclideanSpace_fin]

end Chart
end PC6472.Multi
