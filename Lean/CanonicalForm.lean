import Lift
import MarkChart

/-!
# Canonical area on the one-field section

We differentiate the closed homogeneous Lagrangian, with the volume of
the unit three-sphere fixed to 2π². Varying the lapse at one gives minus
the energy. In phase coordinates we use dp ∧ dq. The section is the
actual constrained lift of the marked bounce, so the density obtained
from its pullback can be compared directly with the measure in Law.
-/

noncomputable section
open Filter Topology MeasureTheory
open scoped ContDiff
namespace PC6472.CanonicalForm
open Matching Physics PC6472.Frame

def W : ℝ := 2 * Real.pi ^ 2

theorem W_pos : 0 < W := by unfold W; positivity

/-- Cosmic time, with independent scale and scalar velocities u and w. -/
def lagrangian (κ : ℝ) (V : ℝ → ℝ) (r q u w : ℝ) : ℝ :=
  W * (-3 * r * u ^ 2 / κ + 3 * r / κ + r ^ 3 * (w ^ 2 / 2 - V q))

/-- The coordinate velocities are held fixed in this lapse variation. -/
def lapse (κ : ℝ) (V : ℝ → ℝ) (x : State) (N : ℝ) : ℝ :=
  N * lagrangian κ V (a x) (φ x) (a x * H x / N) (v x / N)

def gravity (κ : ℝ) (V : ℝ → ℝ) (x : State) : ℝ :=
  deriv (fun u => lagrangian κ V (a x) (φ x) u (v x)) (a x * H x)

def scalar (κ : ℝ) (V : ℝ → ℝ) (x : State) : ℝ :=
  deriv (fun w => lagrangian κ V (a x) (φ x) (a x * H x) w) (v x)

def energy (κ : ℝ) (V : ℝ → ℝ) (x : State) : ℝ :=
  gravity κ V x * (a x * H x) + scalar κ V x * v x -
    lagrangian κ V (a x) (φ x) (a x * H x) (v x)

variable {κ : ℝ} {V : ℝ → ℝ} {x : State} {z : Plane}

theorem gravity_partial (κ : ℝ) (V : ℝ → ℝ) (x : State) :
    HasDerivAt (fun u => lagrangian κ V (a x) (φ x) u (v x))
      (-6 * W * a x ^ 2 * H x / κ) (a x * H x) := by
  have h := ((((hasDerivAt_pow 2 (a x * H x)).const_mul (-3 * a x)).div_const κ).add_const
    (3 * a x / κ)).add_const (a x ^ 3 * (v x ^ 2 / 2 - V (φ x)))
  exact (h.const_mul W).congr_deriv (by norm_num; ring)

theorem scalar_partial (κ : ℝ) (V : ℝ → ℝ) (x : State) :
    HasDerivAt (fun w => lagrangian κ V (a x) (φ x) (a x * H x) w)
      (W * a x ^ 3 * v x) (v x) := by
  have h := (((hasDerivAt_pow 2 (v x)).div_const 2).sub_const (V (φ x))).const_mul (a x ^ 3)
  exact ((h.const_add (-3 * a x * (a x * H x) ^ 2 / κ + 3 * a x / κ)).const_mul W).congr_deriv
    (by norm_num; ring)

theorem gravity_eq (κ : ℝ) (V : ℝ → ℝ) (x : State) :
    gravity κ V x = -6 * W * a x ^ 2 * H x / κ := (gravity_partial κ V x).deriv

theorem scalar_eq (κ : ℝ) (V : ℝ → ℝ) (x : State) :
    scalar κ V x = W * a x ^ 3 * v x := (scalar_partial κ V x).deriv

theorem lapse_derivative (κ : ℝ) (V : ℝ → ℝ) (x : State) :
    HasDerivAt (lapse κ V x) (-energy κ V x) 1 := by
  have h (r : ℝ) := (hasDerivAt_const (1 : ℝ) r).fun_div (hasDerivAt_id' 1) one_ne_zero
  have hg := ((((h (a x * H x)).fun_pow 2).const_mul (-3 * a x)).div_const κ).add_const
    (3 * a x / κ)
  have hs := ((((h (v x)).fun_pow 2).div_const 2).sub_const (V (φ x))).const_mul (a x ^ 3)
  apply ((hasDerivAt_id' 1).fun_mul ((hg.fun_add hs).const_mul W)).congr_deriv
  unfold energy lagrangian
  rw [gravity_eq, scalar_eq]
  norm_num
  ring

theorem energy_eq (hk : 0 < κ) (V : ℝ → ℝ) (x : State) :
    energy κ V x = 3 * W * a x / κ * (curvature κ V x - 1) := by
  unfold energy lagrangian curvature rho
  rw [gravity_eq, scalar_eq]
  field_simp
  ring

theorem energy_constraint (hk : 0 < κ) (ha : 0 < a x) :
    energy κ V x = 0 ↔ curvature κ V x = 1 := by
  have hw := W_pos
  rw [energy_eq hk, mul_eq_zero, or_iff_right (by positivity), sub_eq_zero]

theorem lapse_constraint (hk : 0 < κ) (ha : 0 < a x) :
    deriv (lapse κ V x) 1 = 0 ↔ curvature κ V x = 1 := by
  rw [(lapse_derivative κ V x).deriv, neg_eq_zero, energy_constraint hk ha]

/-- Phase coordinates are ordered as a, φ, pₐ, pφ. -/
abbrev Phase := ℝ × ℝ × ℝ × ℝ

def legendre (κ : ℝ) (V : ℝ → ℝ) (x : State) : Phase :=
  (a x, φ x, gravity κ V x, scalar κ V x)

theorem legendre_smooth (κ : ℝ) (V : ℝ → ℝ) : ContDiff ℝ ∞ (legendre κ V) := by
  unfold legendre
  simp only [gravity_eq, scalar_eq, a, φ, H, v]
  fun_prop

def wedge {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p q : E →L[ℝ] ℝ) : E →L[ℝ] E →L[ℝ] ℝ :=
  p.smulRight q - q.smulRight p

/-- Canonical alternating form dpₐ ∧ da + dpφ ∧ dφ. -/
def omega : Phase →L[ℝ] Phase →L[ℝ] ℝ :=
  let da := ContinuousLinearMap.fst ℝ ℝ X
  let t := ContinuousLinearMap.snd ℝ ℝ X
  let dq := (ContinuousLinearMap.fst ℝ ℝ Plane).comp t
  let dp := (ContinuousLinearMap.snd ℝ ℝ Plane).comp t
  wedge ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp dp) da +
    wedge ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp dp) dq

theorem omega_apply (u w : Phase) :
    omega u w = u.2.2.1 * w.1 - u.1 * w.2.2.1 +
      (u.2.2.2 * w.2.1 - u.2.1 * w.2.2.2) := rfl

theorem omega_alt : LinearMap.IsAlt (ContinuousLinearMap.toLinearMap₁₂ omega) := by
  intro u
  change omega u u = 0
  rw [omega_apply]
  ring


/-- The constrained state at the mark (φ,P). -/
def sectionState (κ : ℝ) (V : ℝ → ℝ) : Plane → State :=
  liftState κ V ∘ bounce κ V

theorem section_smooth (hk : 0 < κ) (hV : ContDiff ℝ ∞ V) (hp : ∀ q, 0 < V q)
    (hz : |z.2| < Momentum.radius κ (V z.1)) :
    ContDiffAt ℝ ∞ (sectionState κ V) z :=
  (lift_smooth hV (bounce_domain hk hV.continuous hp z).self_of_nhds).comp z
    (bounce_smooth_at hk hV hp hz)

theorem section_regular (hk : 0 < κ) (hV : Continuous V) (hp : ∀ q, 0 < V q)
    (hz : |z.2| < Momentum.radius κ (V z.1)) :
    0 < a (sectionState κ V z) ∧ H (sectionState κ V z) = 0 ∧
    v (sectionState κ V z) ^ 2 < V (φ (sectionState κ V z)) ∧
    energy κ V (sectionState κ V z) = 0 := by
  have ht : ‖z.2‖ < Momentum.radius κ (V z.1) := by rwa [Real.norm_eq_abs]
  have hv := Momentum.velocityVec_mem hk (hp z.1) ht
  rw [Real.norm_eq_abs,sq_abs] at hv
  obtain ⟨ha,hc⟩ := lift_constraint (bounce_domain hk hV hp z).self_of_nhds
  exact ⟨ha,rfl,hv,(energy_constraint hk ha).mpr hc⟩

theorem section_phase (hk : 0 < κ) (hp : ∀ q, 0 < V q)
    (hz : |z.2| < Momentum.radius κ (V z.1)) :
    legendre κ V (sectionState κ V z) = (a (sectionState κ V z), z.1, 0, W * z.2) := by
  have hH : H (sectionState κ V z) = 0 := rfl
  have hm : Momentum.momentum κ (V (bounce κ V z).1) (bounce κ V z).2.1 = z.2 :=
    congrArg Prod.snd (mark_bounce hk hp hz)
  have hP : a (sectionState κ V z) ^ 3 * v (sectionState κ V z) = z.2 := by
    simp only [sectionState, Function.comp_apply, a, v, liftState, denominator, bounce,
      zero_pow (by decide : 2 ≠ 0), mul_zero, sub_zero]
    exact hm
  unfold legendre
  rw [gravity_eq, scalar_eq, hH, mul_zero, zero_div, mul_assoc, hP]
  rfl

/-- Pull back first by the Legendre map and then by the regular section. -/
def reduced (κ : ℝ) (V : ℝ → ℝ) (z : Plane) : Plane →L[ℝ] Plane →L[ℝ] ℝ :=
  let D := fderiv ℝ (legendre κ V) (sectionState κ V z)
  let J := fderiv ℝ (sectionState κ V) z
  (omega.bilinearComp D D).bilinearComp J J

theorem reduced_apply (hk : 0 < κ) (hV : ContDiff ℝ ∞ V) (hp : ∀ q, 0 < V q)
    (hz : |z.2| < Momentum.radius κ (V z.1)) (u w : Plane) :
    reduced κ V z u w = W * (u.2 * w.1 - u.1 * w.2) := by
  have hJ := (section_smooth hk hV hp hz).differentiableAt (by simp)
  have hD := (legendre_smooth κ V).differentiable (by simp) (sectionState κ V z)
  have hR : Continuous (fun y : Plane => Momentum.radius κ (V y.1)) :=
    continuous_const.div (hV.continuous.comp continuous_fst) (fun y => (hp y.1).ne')
  have hnear : ∀ᶠ y in 𝓝 z, |y.2| < Momentum.radius κ (V y.1) :=
    continuousAt_snd.abs.eventually_lt hR.continuousAt hz
  have he : legendre κ V ∘ sectionState κ V =ᶠ[𝓝 z]
      fun y => (a (sectionState κ V y), y.1, (0 : ℝ), W * y.2) := by
    filter_upwards [hnear] with y hy using section_phase hk hp hy
  have hq := hasFDerivAt_fst (𝕜 := ℝ) (p := z)
  have hP := (hasFDerivAt_snd (𝕜 := ℝ) (p := z)).const_mul W
  have h0 := hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) z
  have hd := hJ.fst.hasFDerivAt.prodMk (hq.prodMk (h0.prodMk hP))
  let L := fderiv ℝ (legendre κ V) (sectionState κ V z) ∘L fderiv ℝ (sectionState κ V) z
  have hv (y : Plane) : L y =
      (fderiv ℝ (fun k => (sectionState κ V k).1) z y, y.1, 0, W * y.2) := by
    unfold L
    rw [← fderiv_comp z hD hJ, he.fderiv_eq, hd.fderiv]
    rfl
  change omega (L u) (L w) = _
  rw [hv u, hv w, omega_apply]
  dsimp
  ring

theorem reduced_eq (hk : 0 < κ) (hV : ContDiff ℝ ∞ V) (hp : ∀ q, 0 < V q)
    (hz : |z.2| < Momentum.radius κ (V z.1)) :
    reduced κ V z = W • wedge (ContinuousLinearMap.snd ℝ ℝ ℝ)
      (ContinuousLinearMap.fst ℝ ℝ ℝ) := by
  exact ContinuousLinearMap.ext fun u => ContinuousLinearMap.ext fun w =>
    reduced_apply hk hV hp hz u w

theorem reduced_nondegenerate (hk : 0 < κ) (hV : ContDiff ℝ ∞ V) (hp : ∀ q, 0 < V q)
    (hz : |z.2| < Momentum.radius κ (V z.1)) {u : Plane}
    (hu : ∀ w : Plane, reduced κ V z u w = 0) : u = 0 := by
  have h₁ := hu (0,1)
  have h₂ := hu (1,0)
  rw [reduced_apply hk hV hp hz] at h₁ h₂
  exact Prod.ext (by simpa using (mul_eq_zero.mp h₁).resolve_left W_pos.ne')
    (by simpa using (mul_eq_zero.mp h₂).resolve_left W_pos.ne')

/-- Absolute area in the ordered coordinate basis (∂φ, ∂P). -/
def area (μ : Measure ℝ) (κ : ℝ) (V : ℝ → ℝ) : Measure Plane :=
  ((μ.prod volume).restrict (Law.strip (fun q => Momentum.radius κ (V q)))).withDensity
    fun z => ENNReal.ofReal |reduced κ V z (1,0) (0,1)|

/-- In particular take μ = Law.period L for a single fundamental period. -/
theorem area_eq_canonical (μ : Measure ℝ) (hk : 0 < κ) (hV : ContDiff ℝ ∞ V)
    (hp : ∀ q, 0 < V q) :
    area μ κ V = Law.canonical μ (fun q => Momentum.radius κ (V q)) (2 * Real.pi ^ 2) := by
  have hR : Continuous (fun q => Momentum.radius κ (V q)) :=
    continuous_const.div hV.continuous (fun q => (hp q).ne')
  unfold area Law.canonical
  rw [← withDensity_const]
  apply withDensity_congr_ae
  filter_upwards [ae_restrict_mem (Law.strip_measurable hR.measurable)] with y hy
  rw [reduced_apply hk hV hp (Law.mem_strip.mp hy)]
  simp only [zero_mul, zero_sub, mul_neg, mul_one, abs_neg, abs_of_pos W_pos]
  rfl

end PC6472.CanonicalForm
