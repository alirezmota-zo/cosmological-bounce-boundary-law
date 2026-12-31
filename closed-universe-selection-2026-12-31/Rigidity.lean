import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue

open Filter Topology
namespace Bounce
noncomputable section

/-- The affine optical equation in logarithmic derivative form. -/
theorem optical (R P : ℝ → ℝ) (x r : ℝ)
    (hR : HasDerivAt R (P x) x) (hP : HasDerivAt P (-r * R x / 2) x)
    (h : R x ≠ 0) :
    HasDerivAt (fun y => P y / R y) (-r / 2 - (P x / R x)^2) x := by
  convert hP.div hR h using 1
  field_simp

/-- The integrated index estimate bounds local expansion, with
    nonnegative curvature reading in the cutoff limit. -/
theorem noExpansion (s : ℝ) (h : 0 ≤ s) (energy flux : ℕ → ℝ)
    (he : Tendsto energy atTop (𝓝 0)) (hf : Tendsto flux atTop (𝓝 0))
    (hb : ∀ i, s ≤ 4 * energy i + flux i) : s = 0 := by
  have hlim : Tendsto (fun i => 4 * energy i + flux i) atTop (𝓝 0) := by
    simpa using ((he.const_mul 4).add hf)
  exact le_antisymm (ge_of_tendsto hlim (Eventually.of_forall hb)) h

/-- Zero expansion gives a unique area radius. -/
theorem radius (R P : ℝ → ℝ) (hR : ∀ x, HasDerivAt R (P x) x)
    (pos : ∀ x, 0 < R x) (h : ∀ x, P x / R x = 0) (x : ℝ) :
    R x = R 0 := by
  have hd : ∀ x, HasDerivAt R 0 x := by
    intro y
    have hp := (div_eq_zero_iff.mp (h y)).resolve_right (pos y).ne'
    simpa [hp] using hR y
  exact is_const_of_deriv_eq_zero (fun y => (hd y).differentiableAt)
    (fun y => (hd y).deriv) x 0

/-- Positivity on all two-dimensional test spaces and zero
    diagonal force a real cross term to vanish. -/
theorem eliminateCross (b c : ℝ)
    (h : ∀ t : ℝ, 0 ≤ 2*t*b + c) : b = 0 := by
  by_contra hn
  have hc := h 0
  have ht := h (-(c+1) / b)
  have he : 2 * (-(c+1)/b)*b + c = -c-2 := by
    field_simp
    ring
  linarith

/-- Integrated Young bound and the optical identity yield a local L² estimate. -/
theorem cutoffBound (localSq weightedSq mixed flux energy deficit : ℝ)
    (localized : localSq ≤ weightedSq)
    (riccati : flux = 4 * mixed - 2 * weightedSq)
    (young : 4 * mixed ≤ weightedSq + 4 * energy)
    (curvature : -deficit ≤ flux) : localSq ≤ 4 * energy + deficit := by
  linarith

/-- Uniqueness of the curvature on a branch with small Lipschitz correction. -/
theorem sameCurvature (x y corrX corrY Λ κ M : ℝ)
    (hk : 0 < κ) (reg : κ * M < 3)
    (hx : 3*x = Λ + κ*corrX) (hy : 3*y = Λ + κ*corrY)
    (hlip : |corrX-corrY| ≤ M * |x-y|) : x = y := by
  have hi : 3 * (x-y) = κ * (corrX-corrY) := by linarith
  have hab := congrArg abs hi
  rw [abs_mul, abs_mul, abs_of_pos hk, abs_of_pos (by norm_num : (0:ℝ) < 3)] at hab
  by_contra hne
  have hxy := abs_pos.mpr (sub_ne_zero.mpr hne)
  have hlt := mul_lt_mul_of_pos_right reg hxy
  have hle := mul_le_mul_of_nonneg_left hlip hk.le
  nlinarith


/-- The series numerator and derivative bounds in the explicit branch example. -/
theorem digammaNumerator (n y : ℝ) (hn : 0 ≤ n) (hlo : 4/3 ≤ y) (hhi : y ≤ 4) :
    (n+1)^2 ≤ n^2 + 3*n + y ∧ |n + 2*y - 3| ≤ 5*(n+1) ∧
    0 ≤ 2*n+3 ∧ 2*n+3 ≤ 3*(n+1) := by
  rw [abs_le]
  constructor
  · nlinarith
  · exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

/-- Exact enclosures implied by the uniform series bounds, before division by π². -/
theorem stressBounds (a b : ℝ)
    (ha : |a| ≤ 29/960*(3/2)^2 + 13/32)
    (hb : |b| ≤ 29/960*3 + 13/16 + 38/32) :
    |a| < Real.pi^2 / 16 ∧ |b| < Real.pi^2 / 4 := by
  have hp := Real.pi_gt_three
  constructor <;> nlinarith

/-- The secant slope comes from the analytic derivative estimate, with
    κ=0.01. The interval endpoints below are exact rationals. -/
theorem rootInterval (x slope : ℝ) (hl : 2.9975 ≤ slope) (hu : slope ≤ 3.0025)
    (he : (1-x)*slope = 29/(96000*Real.pi^2)) :
    0.999989788 < x ∧ x < 0.999989807 := by
  have hlo := Real.pi_gt_d4
  have hhi := Real.pi_lt_d4
  have hp : 0 < 96000*Real.pi^2 := by nlinarith
  have hr : 2.9975*(1-0.999989788) > 29/(96000*Real.pi^2) := by
    rw [gt_iff_lt, div_lt_iff₀ hp]
    nlinarith
  have hs : 3.0025*(1-0.999989807) < 29/(96000*Real.pi^2) := by
    rw [lt_div_iff₀ hp]
    nlinarith [mul_pos (sub_pos.mpr hhi) (show 0 < 3.1416 + Real.pi by linarith)]
  constructor
  · by_contra! h
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ slope by linarith)]
  · by_contra! h
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ slope by linarith)]

#print axioms digammaNumerator
#print axioms stressBounds
#print axioms rootInterval

#print axioms cutoffBound
#print axioms sameCurvature
#print axioms optical
#print axioms noExpansion
#print axioms radius
#print axioms eliminateCross
end
end Bounce
