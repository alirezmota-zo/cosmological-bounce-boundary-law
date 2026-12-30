import Curvature
import GeodesicPatch

/-!
# The homogeneous Einstein–scalar equations

Stress is constructed from the gradient of a spatially constant field.
The Klein–Gordon operator traces the covariant derivative of this gradient.
The Einstein equation means equality on every tangent pair at the event.
-/

noncomputable section
namespace PC6472.Geodesics
open Set Filter Topology
open scoped RealInnerProductSpace

variable {a H : ℝ → ℝ} {p : Ambient}

/-- Gradient of a homogeneous scalar with cosmic-time derivative w. -/
def homogeneousGradient (w : ℝ) : Ambient := (-w, 0)

theorem gradient_pairing (a : ℝ → ℝ) (p y : Ambient) (w : ℝ) :
    metric a p (homogeneousGradient w) y = w * y.1 := by
  simp [metric, homogeneousGradient]

theorem gradient_derivative {φ : ℝ → ℝ} {w : ℝ} (hφ : HasDerivAt φ w p.1)
    (a : ℝ → ℝ) (y : Ambient) :
    HasDerivAt (fun r : ℝ => φ (p + r • y).1)
      (metric a p (homogeneousGradient w) y) 0 := by
  have ht := ((hasDerivAt_id' (0 : ℝ)).mul_const y.1).const_add p.1
  rw [gradient_pairing]
  exact ((hφ.comp_of_eq 0 ht (by simp))).congr_deriv (by simp)

def stress (a : ℝ → ℝ) (p : Ambient) (U w : ℝ) (y z : Ambient) :=
  metric a p (homogeneousGradient w) y * metric a p (homogeneousGradient w) z -
    (metric a p (homogeneousGradient w) (homogeneousGradient w) / 2 + U) * metric a p y z

theorem stress_formula (a : ℝ → ℝ) (p : Ambient) (U w : ℝ) (y z : Ambient) :
    stress a p U w y z = (U + w ^ 2 / 2) * y.1 * z.1 +
      (w ^ 2 / 2 - U) * a p.1 ^ 2 * ⟪y.2,z.2⟫ := by
  rw [stress, gradient_pairing, gradient_pairing, gradient_pairing]
  simp only [homogeneousGradient, metric]
  ring

def EinsteinAt (a H : ℝ → ℝ) (B : Axes p) (κ U w : ℝ) :=
  ∀ y z, AtPoint p y → AtPoint p z → einstein a H B y z = κ * stress a p U w y z

/-- The temporal and spatial equations suffice for all tangent pairs. -/
theorem einstein_iff (hc : MetricJet a H p.1) (B : Axes p) (κ U w : ℝ) :
    EinsteinAt a H B κ U w ↔
    H p.1 ^ 2 + (a p.1 ^ 2)⁻¹ = κ * (U + w ^ 2 / 2) / 3 ∧
    deriv H p.1 = κ * (U - w ^ 2) / 3 - H p.1 ^ 2 := by
  constructor
  · intro h
    have ht := h comoving comoving (comoving_unit a p).1 (comoving_unit a p).1
    rw [einstein_formula hc B (comoving_unit a p).1, stress_formula] at ht
    simp only [comoving, inner_zero_left, spatialRate] at ht
    have hs := h _ _ (B.tangent a 0) (B.tangent a 0)
    rw [einstein_formula hc B (B.tangent a 0), stress_formula,
      mul_assoc (2 * accelerationRate H p.1 + _), mul_assoc (w ^ 2 / 2 - U),
      B.unit_length hc, show (B.unit a 0).1 = 0 by rfl] at hs
    unfold accelerationRate spatialRate at hs
    constructor <;> linarith only [ht, hs]
  · rintro ⟨h1, h2⟩ y z hy _
    rw [einstein_formula hc B hy, stress_formula, spatialRate, accelerationRate, h1, h2]
    ring

/-- Ambient derivative plus connection correction for the homogeneous
gradient. The normal term vanishes because the gradient is temporal. -/
def gradientDerivative (Γ : Correction) (w : ℝ → ℝ) (p y : Ambient) :=
  deriv (fun r : ℝ => homogeneousGradient (w (p + r • y).1)) 0 +
    Γ p y (homogeneousGradient (w p.1))

theorem gradient_covariant {w : ℝ → ℝ} {d : ℝ} (hw : HasDerivAt w d p.1)
    (a H : ℝ → ℝ) (y : Ambient) :
    gradientDerivative (christoffel a H) w p y =
      (-(d * y.1), (-(H p.1 * w p.1)) • y.2) := by
  have ht := ((hasDerivAt_id' (0 : ℝ)).mul_const y.1).const_add p.1
  have hd := (hw.comp_of_eq 0 ht (by simp)).fun_neg.prodMk (hasDerivAt_const 0 (0 : Space))
  have he : deriv (fun r : ℝ => homogeneousGradient (w (p + r • y).1)) 0 =
      (-(d * y.1), (0 : Space)) := by
    exact (hd.congr_deriv (by simp)).deriv
  rw [gradientDerivative, he]
  simp [christoffel, homogeneousGradient, Prod.mk_add_mk]

def wave (a H w : ℝ → ℝ) (B : Axes p) :=
  -metric a p (gradientDerivative (christoffel a H) w p comoving) comoving +
  ∑ i, metric a p (gradientDerivative (christoffel a H) w p (B.unit a i)) (B.unit a i)

theorem wave_formula (hc : MetricJet a H p.1) (B : Axes p)
    {w : ℝ → ℝ} {d : ℝ} (hw : HasDerivAt w d p.1) :
    wave a H w B = -d - 3 * H p.1 * w p.1 := by
  have hs : ∀ i, metric a p (gradientDerivative (christoffel a H) w p (B.unit a i))
      (B.unit a i) = -(H p.1 * w p.1) := by
    intro i
    rw [gradient_covariant hw, metric]
    simp only [show (B.unit a i).1 = 0 by rfl, mul_zero, neg_zero, zero_add,
      real_inner_smul_left]
    rw [mul_left_comm, B.unit_length hc, mul_one]
  rw [wave, gradient_covariant hw]
  simp_rw [hs]
  simp only [metric, comoving, inner_zero_right, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  ring

/-- Einstein with canonical scalar stress and □φ = V'(φ). -/
def EinsteinScalarAt (a H φ w V : ℝ → ℝ) (κ : ℝ) (B : Axes p) : Prop :=
  HasDerivAt φ (w p.1) p.1 ∧
  EinsteinAt a H B κ (V (φ p.1)) (w p.1) ∧ wave a H w B = deriv V (φ p.1)

theorem scalar_reduction (hc : MetricJet a H p.1) (B : Axes p)
    (φ w V : ℝ → ℝ) (κ : ℝ) (hw : DifferentiableAt ℝ w p.1) :
    EinsteinScalarAt a H φ w V κ B ↔
    HasDerivAt φ (w p.1) p.1 ∧
    H p.1 ^ 2 + (a p.1 ^ 2)⁻¹ = κ * (V (φ p.1) + w p.1 ^ 2 / 2) / 3 ∧
    deriv H p.1 = κ * (V (φ p.1) - w p.1 ^ 2) / 3 - H p.1 ^ 2 ∧
    deriv w p.1 = -3 * H p.1 * w p.1 - deriv V (φ p.1) := by
  rw [EinsteinScalarAt, einstein_iff hc, wave_formula hc B hw.hasDerivAt, and_assoc]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1,h2,h3,by linarith only [h4]⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1,h2,h3,by linarith only [h4]⟩

end PC6472.Geodesics

namespace PC6472.Matching

variable {κ m A F T t : ℝ} {V : ℝ → ℝ} {z : ℝ → State} {b : State}
  {p : Geodesics.Ambient}

theorem constraint_iff_friedmann (ha : 0 < a b) (κ : ℝ) (V : ℝ → ℝ) :
    curvature κ V b = 1 ↔
    H b ^ 2 + (a b ^ 2)⁻¹ = κ * (V (φ b) + v b ^ 2 / 2) / 3 := by
  unfold curvature rho
  have hp := (pow_pos ha 2).ne'
  constructor
  · intro h
    apply mul_left_cancel₀ hp
    rw [mul_add, mul_inv_cancel₀ hp]
    linarith only [h]
  · intro h
    rw [← h, add_sub_cancel_left, mul_inv_cancel₀ hp]

theorem Solves.metric_jet (h : Solves κ V z t) (ha : 0 < a (z t)) :
    Geodesics.MetricJet (a ∘ z) (H ∘ z) t :=
  ⟨ha, h.scale, h.hubble.differentiableAt⟩

/-- Within the pointwise FLRW kinematic assumptions, the four first-order
equations and the preserved constraint are equivalent to Einstein and
Klein–Gordon at this event in any spatial frame. -/
theorem einstein_scalar_iff (B : Geodesics.Axes p)
    (hc : Geodesics.MetricJet (a ∘ z) (H ∘ z) p.1)
    (hv : DifferentiableAt ℝ (v ∘ z) p.1) (κ : ℝ) (V : ℝ → ℝ) :
    Geodesics.EinsteinScalarAt (a ∘ z) (H ∘ z) (φ ∘ z) (v ∘ z) V κ B ↔
      Solves κ V z p.1 ∧ curvature κ V (z p.1) = 1 := by
  rw [Geodesics.scalar_reduction hc B _ _ _ _ hv,
    constraint_iff_friedmann (b := z p.1) hc.positive]
  constructor
  · rintro ⟨hφ, hF, hH, hvel⟩
    have dh := hc.rateH.hasDerivAt.congr_deriv hH
    have dv := hv.hasDerivAt.congr_deriv hvel
    exact ⟨hc.rate.prodMk (hφ.prodMk (dv.prodMk dh)), hF⟩
  · rintro ⟨hs, hF⟩
    exact ⟨hs.angle, hF, hs.hubble.deriv, hs.velocity.deriv⟩

/-- Local application to an arbitrary regular constrained state. -/
theorem Solves.einstein_scalar (h : Solves κ V z p.1) (ha : 0 < a (z p.1))
    (hc : curvature κ V (z p.1) = 1) (B : Geodesics.Axes p) :
    Geodesics.EinsteinScalarAt (a ∘ z) (H ∘ z) (φ ∘ z) (v ∘ z) V κ B :=
  (einstein_scalar_iff B (h.metric_jet ha) h.velocity.differentiableAt κ V).mpr ⟨h,hc⟩

/-- On the complete two-sided solution the equations hold at every event
and in every frame, including on the marked slice itself. -/
theorem LongHistory.einstein_scalar (hz : LongHistory κ m A F T b z) (ha : 0 < a b)
    (p : Geodesics.Ambient) (B : Geodesics.Axes p) :
    Geodesics.EinsteinScalarAt (a ∘ z) (H ∘ z) (φ ∘ z) (v ∘ z) (potential m A F) κ B :=
  (hz.2.1 p.1).einstein_scalar (ha.trans_le (hz.2.2.1 p.1).1) (hz.2.2.1 p.1).2 B

theorem LongHistory.spacetime (hz : LongHistory κ m A F T b z) (ha : 0 < a b) :
    let a' := a ∘ z
    let H' := H ∘ z
    Geodesics.LeviCivita a' (Geodesics.christoffel a' H') ∧ Geodesics.Complete a' H' ∧
    ∀ p : Geodesics.Ambient, ‖p.2‖ = 1 →
      Nonempty (Geodesics.Axes p) ∧ ∀ B : Geodesics.Axes p,
        Geodesics.EinsteinScalarAt a' H' (φ ∘ z) (v ∘ z) (potential m A F) κ B :=
  ⟨Geodesics.connection (hz.geodesic_background ha), hz.geodesically_complete ha,
    fun p hp => ⟨Geodesics.axes_exist hp, hz.einstein_scalar ha p⟩⟩

end PC6472.Matching
