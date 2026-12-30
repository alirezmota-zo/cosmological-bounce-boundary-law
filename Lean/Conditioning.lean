import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! The rectangular conditioning calculation in Section 6.
This file makes no assertion about dynamical passage times. -/
noncomputable section
open Real
namespace PC6472.Conditioning

def mass (f : ℝ → ℝ) (a b : ℝ) :=
  ∫ _v in -b..b, ∫ u in -a..a, f u

def flat (_ : ℝ) := (1 : ℝ) / 4
def vanishing (u : ℝ) := (3/4 : ℝ) * u^2

theorem flat_mass (a b : ℝ) : mass flat a b = a * b := by
  simp only [mass,flat,intervalIntegral.integral_const, smul_eq_mul]
  ring

theorem vanishing_mass (a b : ℝ) : mass vanishing a b = a ^ 3 * b := by
  simp only [mass,vanishing,intervalIntegral.integral_const, smul_eq_mul]
  rw [intervalIntegral.integral_const_mul,integral_pow]
  norm_num
  ring

theorem density_facts :
    Continuous vanishing ∧ (∀ u, 0 ≤ vanishing u) ∧ vanishing 0 = 0 ∧
    mass vanishing 1 1 = 1 ∧ mass flat 1 1 = 1 := by
  refine ⟨continuous_const.mul (continuous_id.pow 2),fun u => ?_,?_,?_,?_⟩
  · unfold vanishing; positivity
  · norm_num [vanishing]
  · rw [vanishing_mass]; norm_num
  · rw [flat_mass]; norm_num

def ratio (f : ℝ → ℝ) (p n m x y : ℝ) :=
  mass f (exp (-p*(n+x))) (exp (-p*(m+y))) /
  mass f (exp (-p*n)) (exp (-p*m))

theorem flat_ratio (p n m x y : ℝ) : ratio flat p n m x y = exp (-p*x-p*y) := by
  rw [ratio,flat_mass,flat_mass, ← exp_add,← exp_add, ← exp_sub]
  congr 1
  ring

theorem vanishing_ratio (p n m x y : ℝ) :
    ratio vanishing p n m x y = exp (-3*p*x-p*y) := by
  rw [ratio,vanishing_mass,vanishing_mass,← exp_natCast_mul,← exp_natCast_mul,
    ← exp_add,← exp_add,← exp_sub]
  congr 1
  push_cast
  ring

theorem different {p x : ℝ} (hp : 0 < p) (hx : 0 < x) (n m y : ℝ) :
    ratio vanishing p n m x y < ratio flat p n m x y := by
  rw [flat_ratio, vanishing_ratio, exp_lt_exp]
  linarith [mul_pos hp hx]

end PC6472.Conditioning
