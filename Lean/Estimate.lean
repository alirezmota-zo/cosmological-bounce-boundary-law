import Positive
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# A quantitative lower bound for the exit event

We inscribe a straight-sided momentum triangle in the image of the velocity
triangle. Its area is evaluated exactly. The stronger energy ceiling 3 V₀/2
yields a strict estimate with the stated ceiling 2 V₀.
-/

noncomputable section
namespace PC6472.Boundary
open Matching Set MeasureTheory Real
open scoped ENNReal

variable {κ m A F T x p d r V : ℝ}

def triangle (d r : ℝ) : Set (ℝ × ℝ) :=
  {z | z.1 ∈ Ioo 0 r ∧ |z.2| < d * z.1}

theorem triangle_area (hd : 0 < d) (hr : 0 < r) :
    volume (triangle d r) = ENNReal.ofReal (d * r ^ 2) := by
  have hs : MeasurableSet (triangle d r) :=
    (measurableSet_Ioo.preimage measurable_fst).inter
      (measurableSet_lt continuous_snd.abs.measurable (measurable_const.mul measurable_fst))
  have hi : IntegrableOn (fun x : ℝ => (2 * d) * x) (Ioo 0 r) :=
    ((continuous_const.mul continuous_id).continuousOn.integrableOn_compact
      (isCompact_Icc (a := 0) (b := r))).mono_set Ioo_subset_Icc_self
  have hn : 0 ≤ᵐ[volume.restrict (Ioo 0 r)] (fun x => (2 * d) * x) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact mul_nonneg (by positivity) hx.1.le
  have he : d * r ^ 2 = ∫ x in Ioo 0 r, (2 * d) * x := by
    rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hr.le, integral_id]
    ring
  rw [Measure.volume_eq_prod ℝ ℝ, Measure.prod_apply hs, he,
    ofReal_integral_eq_lintegral_ofReal hi hn, ← lintegral_indicator measurableSet_Ioo]
  apply lintegral_congr
  intro x
  by_cases hx : x ∈ Ioo 0 r
  · have h : Prod.mk x ⁻¹' triangle d r = Ioo (-(d*x)) (d*x) := by
      ext y
      change (x ∈ Ioo 0 r ∧ |y| < d * x) ↔ y ∈ Ioo (-(d*x)) (d*x)
      rw [and_iff_right hx, abs_lt, mem_Ioo]
    rw [h, Real.volume_Ioo, indicator_of_mem hx]
    congr 1
    ring
  · have h : Prod.mk x ⁻¹' triangle d r = ∅ := by
      ext y
      change (x ∈ Ioo 0 r ∧ |y| < d * x) ↔ False
      exact iff_false_intro (fun hy => hx hy.1)
    rw [h, measure_empty, indicator_of_notMem hx]

theorem speed_bound (hk : 0 < κ) (hV : 0 < V) (hd : d ^ 2 < V)
    (hp : |p| < Momentum.momentum κ V d) :
    |p| < Momentum.radius κ V ∧ |Momentum.velocityVec κ V p| < d := by
  have hd' := (Momentum.mem_velocity_iff _ _).mpr hd
  have hr := hp.trans ((Momentum.momentum_strictMono hk hV) (Ioo_subset_Icc_self hd')
    (right_mem_Icc.mpr (le_trans hd'.1.le hd'.2.le)) hd'.2)
  rw [Momentum.right_endpoint hk hV] at hr
  have hp' : ‖p‖ < Momentum.radius κ V := by rwa [Real.norm_eq_abs]
  have hv := Momentum.velocityVec_mem hk hV hp'
  have he := Momentum.momentumVec_velocityVec hk hV hp'
  let u := Momentum.velocityVec κ V p
  have hu : |u| ^ 2 < V := by rw [← Real.norm_eq_abs]; exact hv
  have hu' : Momentum.momentum κ V |u| = |p| := by
    rw [Momentum.momentumVec_eq hk hV, smul_eq_mul, Real.norm_eq_abs] at he
    have hz := congrArg abs he
    rw [abs_mul, abs_of_pos (pow_pos (Momentum.scale_pos hk hV _) _)] at hz
    exact hz
  rw [← hu'] at hp
  exact ⟨hr, ((Momentum.momentum_strictMono hk hV).lt_iff_lt
    (Ioo_subset_Icc_self ((Momentum.mem_velocity_iff _ _).mpr hu))
    (Ioo_subset_Icc_self hd')).mp hp⟩

def coneSlope (A F T : ℝ) := min (1 / (2 * T)) (A * T / (8 * F ^ 2))
def coneRadius (A F T : ℝ) :=
  √(cutoff A F * exp (-(rate A F * T)) / (1 + coneSlope A F T ^ 2))
def lowerScale (κ m A : ℝ) := (√(3 / (κ * (3 * (m + A) / 2)))) ^ 3

theorem cone_size
    (hx : x ∈ Ioo 0 (coneRadius A F T)) :
    (x ^ 2 + (coneSlope A F T * x) ^ 2) * exp (rate A F * T) < cutoff A F := by
  have hs := (lt_sqrt hx.1.le).mp hx.2
  rw [lt_div_iff₀ (by positivity), Real.exp_neg, ← div_eq_mul_inv,
    lt_div_iff₀ (by positivity)] at hs
  linarith only [hs]

theorem triangle_in_patch (hk : 0 < κ) (hm : 0 < m) (hA : 0 < A)
    (hF : 0 < F) (hT : 0 < T) :
    triangle (lowerScale κ m A * coneSlope A F T) (coneRadius A F T) ⊆ patch κ m A F T := by
  rintro ⟨x,p⟩ ⟨hx,hp⟩
  let c := coneSlope A F T
  let V := potential m A F x
  have hc : 0 < c := lt_min (by positivity) (by positivity)
  have hxp : 0 < x := hx.1
  have hV : 0 < V := hm.trans_le (potential_floor hA.le F x)
  have hs : (x ^ 2 + (c * x) ^ 2) * exp (rate A F * T) < cutoff A F := cone_size hx
  have hb : x ^ 2 + (c * x) ^ 2 ≤ cutoff A F :=
    (le_mul_of_one_le_right (by positivity)
      (Real.one_le_exp_iff.mpr (by unfold rate; positivity : 0 ≤ rate A F * T))).trans hs.le
  have ht : x < 2 * π * F := by
    have hxF : x < F := by nlinarith [hb.trans (min_le_left _ _), sq_nonneg (c*x)]
    exact hxF.trans (by nlinarith [mul_lt_mul_of_pos_right Real.pi_gt_three hF])
  have hv : (c * x) ^ 2 < V := by
    have ha := small_accel (b := (1,x,c*x,0)) hm hA hF hb
    change A / 2 ≤ V - (c * x) ^ 2 at ha
    linarith
  have he : Momentum.rho V (c*x) < 3 * (m + A) / 2 := by
    have htop : V ≤ m + A := by
      unfold V potential
      linarith [mul_le_mul_of_nonneg_left (Real.cos_le_one (x / F)) hA.le]
    unfold Momentum.rho
    linarith
  have hscale : lowerScale κ m A < Momentum.scale κ V (c*x) ^ 3 := by
    have hρ := Momentum.rho_pos hV (c*x)
    exact pow_lt_pow_left₀ (sqrt_lt_sqrt (by positivity)
      (div_lt_div_of_pos_left (by norm_num) (by positivity)
        (mul_lt_mul_of_pos_left he hk))) (sqrt_nonneg _) (by decide)
  have hP : |p| < Momentum.momentum κ V (c*x) := by
    change |p| < lowerScale κ m A * c * x at hp
    rw [mul_assoc] at hp
    exact hp.trans (mul_lt_mul_of_pos_right hscale (by positivity))
  obtain ⟨hr,hu⟩ := speed_bound hk hV hv hP
  let v := Momentum.velocityVec κ V p
  refine ⟨ht,hr,hxp,?_,?_,?_⟩
  · change (x ^ 2 + v ^ 2) * exp (rate A F * T) < cutoff A F
    have hh : v ^ 2 < (c*x) ^ 2 := by
      simpa only [sq_abs] using pow_lt_pow_left₀ hu (abs_nonneg _) (n := 2) (by decide)
    exact (mul_lt_mul_of_pos_right (add_lt_add_right hh _) (exp_pos _)).trans hs
  · change |v| * T < x / 2
    have hb1 : c * (2 * T) ≤ 1 := (le_div_iff₀ (by positivity)).mp (min_le_left _ _)
    linarith [mul_lt_mul_of_pos_right hu hT, mul_le_mul_of_nonneg_right hb1 hxp.le]
  · change |v| < A / (8 * F ^ 2) * x * T
    apply hu.trans_le
    have hb2 : c ≤ A*T / (8*F^2) := min_le_right _ _
    exact (mul_le_mul_of_nonneg_right hb2 hxp.le).trans (by apply le_of_eq; ring)

/-- Strict lower bound for the probability of the two-sided exit patch. -/
theorem quantitative_exits (hk : 0 < κ) (hm : 0 < m) (hA : 0 < A)
    (hF : 0 < F) (hT : 0 < T) :
    let c := coneSlope A F T
    let r := coneRadius A F T
    let W := 2 * π ^ 2
    let μ := Law.period (2 * π * F)
    let R := fun x => Momentum.radius κ (potential m A F x)
    let Z := Law.Z μ R W
    let b := W * c * r ^ 2 / Z * (√(3 / (2 * κ * (m + A)))) ^ 3
    0 < b ∧ ENNReal.ofReal b < Law.law μ R W (patch κ m A F T) := by
  intro c r W μ R Z b
  have hc : 0 < c := lt_min (by positivity) (by positivity)
  have hcut : 0 < cutoff A F := lt_min (by positivity) (by positivity)
  have hr : 0 < r := by unfold r coneRadius; positivity
  have hW : 0 < W := by unfold W; positivity
  have hZ : 0 < Z := (Law.cosine_law hm hA.le hF hk).1
  have hd : 0 < lowerScale κ m A := by unfold lowerScale; positivity
  have hm' : Measurable R := (show Continuous R from continuous_const.div
    (potential_C2 m A F).continuous (fun x => (hm.trans_le (potential_floor hA.le F x)).ne')).measurable
  have hβ : (√(3 / (2 * κ * (m + A)))) ^ 3 < lowerScale κ m A := by
    apply pow_lt_pow_left₀ _ (sqrt_nonneg _) (by decide)
    apply sqrt_lt_sqrt (by positivity)
    apply div_lt_div_of_pos_left (by norm_num) (by positivity)
    nlinarith [mul_pos hk (add_pos hm hA)]
  have hl : b < W * (lowerScale κ m A * c * r ^ 2) / Z := by
    exact (mul_lt_mul_of_pos_left hβ
      (by positivity : 0 < W * c * r ^ 2 / Z)).trans_eq (by ring)
  refine ⟨by unfold b; positivity, lt_of_lt_of_le
    ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hl) ?_⟩
  rw [ENNReal.ofReal_div_of_pos hZ, ENNReal.div_eq_inv_mul, ENNReal.ofReal_mul hW.le,
    ← triangle_area (mul_pos hd hc) hr, Law.law, smul_apply, smul_eq_mul]
  apply mul_le_mul_right
  unfold μ
  rw [Strip.area_restriction _ _ hm', smul_apply, smul_eq_mul,
    Measure.restrict_apply (patch_open hk hm hA).measurableSet]
  apply mul_le_mul_right
  apply measure_mono
  intro z hz
  have hp := triangle_in_patch hk hm hA hF hT hz
  exact ⟨hp, Law.mem_strip.mpr hp.2.1, ⟨hz.1.1.le, hp.1⟩, mem_univ _⟩

end PC6472.Boundary
