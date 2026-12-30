import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The adjoint of the scalar drift

The differential of a local first integral, evaluated along a trajectory,
satisfies the adjoint equation. The argument differentiates the first
integral identity in fixed transverse directions and uses symmetry of
the second differential. The velocity is allowed to vanish.
-/

noncomputable section
open Filter Topology
open scoped ContDiff
namespace PC6472.Physics

abbrev X := ℝ × ℝ × ℝ

def drift (κ : ℝ) (V : ℝ → ℝ) (x : X) : X :=
  (x.2.1, -3 * x.2.2 * x.2.1 - deriv V x.1,
    κ * (V x.1 - x.2.1 ^ 2) / 3 - x.2.2 ^ 2)

def B (P : X → ℝ) (x : X) : ℝ := fderiv ℝ P x (1, 0, 0)
def C (P : X → ℝ) (x : X) : ℝ := fderiv ℝ P x (0, 1, 0)
def q (P : X → ℝ) (x : X) : ℝ := fderiv ℝ P x (0, 0, 1)

theorem drift_smooth (κ : ℝ) {V : ℝ → ℝ} (hv : ContDiff ℝ ∞ V) :
    ContDiff ℝ ∞ (drift κ V) := by
  have hd : ContDiff ℝ ∞ (deriv V) := ContDiff.deriv' (n := ∞) (by simpa using hv)
  have h1 : ContDiff ℝ ∞ (fun x : X => x.1) := contDiff_fst
  have h2 : ContDiff ℝ ∞ (fun x : X => x.2.1) := contDiff_fst.comp contDiff_snd
  have h3 : ContDiff ℝ ∞ (fun x : X => x.2.2) := contDiff_snd.comp contDiff_snd
  exact h2.prodMk ((((contDiff_const.mul h3).mul h2).sub (hd.comp h1)).prodMk
    (((contDiff_const.mul ((hv.comp h1).sub (h2.pow 2))).div_const 3).sub (h3.pow 2)))

theorem decompose_linear (L : X →L[ℝ] ℝ) (u : X) :
    L u = L (1,0,0) * u.1 + L (0,1,0) * u.2.1 + L (0,0,1) * u.2.2 := by
  have h : u = u.1 • ((1,0,0) : X) + u.2.1 • ((0,1,0) : X) + u.2.2 • ((0,0,1) : X) := by
    ext <;> simp
  calc
    L u = L (u.1 • ((1,0,0) : X) + u.2.1 • ((0,1,0) : X) + u.2.2 • ((0,0,1) : X)) :=
      congrArg L h
    _ = _ := by simp only [map_add, map_smul, smul_eq_mul]; ring

theorem decompose (P : X → ℝ) (x u : X) :
    fderiv ℝ P x u = B P x * u.1 + C P x * u.2.1 + q P x * u.2.2 :=
  decompose_linear (fderiv ℝ P x) u

variable {κ : ℝ} {V : ℝ → ℝ} {P : X → ℝ} {x : ℝ → X} {t : ℝ}

theorem B_smooth (hP : ContDiff ℝ ∞ P) : ContDiff ℝ ∞ (B P) :=
  (hP.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem C_smooth (hP : ContDiff ℝ ∞ P) : ContDiff ℝ ∞ (C P) :=
  (hP.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem q_smooth (hP : ContDiff ℝ ∞ P) : ContDiff ℝ ∞ (q P) :=
  (hP.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

/-- A directional version of the adjoint identity. -/
theorem adjoint_direction {F : X → X} {y : ℝ → X} {u d : X}
    (hx : HasDerivAt x (F (x t)) t) (hP : ContDiff ℝ ∞ P)
    (hkill : ∀ᶠ z in 𝓝 (x t), fderiv ℝ P z (F z) = 0)
    (hy : y 0 = x t) (hu : HasDerivAt y u 0) (hd : HasDerivAt (F ∘ y) d 0) :
    HasDerivAt (fun s => fderiv ℝ P (x s) u) (-(fderiv ℝ P (x t) d)) t := by
  have hD : Differentiable ℝ (fderiv ℝ P) :=
    (hP.fderiv_right (m := ∞) (by simp)).differentiable (by simp)
  have hs : IsSymmSndFDerivAt ℝ P (x t) :=
    hP.contDiffAt.isSymmSndFDerivAt (by simp)
  have hy' := ((hD (y 0)).hasFDerivAt.comp_hasDerivAt 0 hu).clm_apply hd
  have heq : (fun s => fderiv ℝ P (y s) (F (y s))) =ᶠ[𝓝 0] (fun _ => (0 : ℝ)) := by
    rw [← hy] at hkill
    exact hu.continuousAt.tendsto.eventually hkill
  have hsum := hy'.unique ((hasDerivAt_const 0 (0 : ℝ)).congr_of_eventuallyEq heq)
  simp only [Function.comp_apply,hy] at hsum
  apply (((hD (x t)).hasFDerivAt.comp_hasDerivAt t hx).clm_apply
    (hasDerivAt_const t u)).congr_deriv
  simp only [Function.comp_apply, map_zero, add_zero]
  rw [hs.eq]
  exact eq_neg_of_add_eq_zero_left hsum

/-- Jacobian action on a fixed perturbation. -/
def linearised (κ : ℝ) (V : ℝ → ℝ) (z u : X) : X :=
  (u.2.1, -3 * (u.2.2 * z.2.1 + z.2.2 * u.2.1) - deriv (deriv V) z.1 * u.1,
    κ * (deriv V z.1 * u.1 - 2 * z.2.1 * u.2.1) / 3 - 2 * z.2.2 * u.2.2)

theorem drift_deriv {y : ℝ → X} {u : X} (hV : ContDiff ℝ ∞ V) (hy : HasDerivAt y u t) :
    HasDerivAt (drift κ V ∘ y) (linearised κ V (y t) u) t := by
  have h1 : HasDerivAt (Prod.fst ∘ y) u.1 t := hasFDerivAt_fst.comp_hasDerivAt t hy
  have h2 : HasDerivAt (Prod.fst ∘ Prod.snd ∘ y) u.2.1 t :=
    hasFDerivAt_fst.comp_hasDerivAt t (hasFDerivAt_snd.comp_hasDerivAt t hy)
  have h3 : HasDerivAt (Prod.snd ∘ Prod.snd ∘ y) u.2.2 t :=
    hasFDerivAt_snd.comp_hasDerivAt t (hasFDerivAt_snd.comp_hasDerivAt t hy)
  have hG : ContDiff ℝ ∞ (deriv V) := ContDiff.deriv' (n := ∞) (by simpa using hV)
  have dG := ((hG.differentiable (by simp) (y t).1).hasDerivAt.comp t h1)
  have dV := ((hV.differentiable (by simp) (y t).1).hasDerivAt.comp t h1)
  have dv := ((h3.const_mul (-3)).fun_mul h2).fun_sub dG
  have dH := (((dV.fun_sub (h2.fun_pow 2)).const_mul κ).div_const 3).fun_sub (h3.fun_pow 2)
  apply (h2.prodMk (dv.prodMk dH)).congr_deriv
  simp only [linearised, Function.comp_apply, Prod.mk.injEq, true_and, and_true,
    Nat.cast_ofNat, Nat.reduceSub, pow_one]
  ring

/-- Along an orbit the covector evaluated on u differentiates to its
negative action on the drift Jacobian applied to u. -/
theorem adjoint_apply (hx : HasDerivAt x (drift κ V (x t)) t)
    (hV : ContDiff ℝ ∞ V) (hP : ContDiff ℝ ∞ P)
    (hkill : ∀ᶠ y in 𝓝 (x t), fderiv ℝ P y (drift κ V y) = 0) (u : X) :
    HasDerivAt (fun s => fderiv ℝ P (x s) u)
      (-(fderiv ℝ P (x t) (linearised κ V (x t) u))) t := by
  let y := fun s : ℝ => ((x t).1 + s * u.1, (x t).2.1 + s * u.2.1,
    (x t).2.2 + s * u.2.2)
  have hy : y 0 = x t := by simp [y]
  have hd : ∀ a b : ℝ, HasDerivAt (fun s => a + s * b) b 0 := fun a b =>
    (((hasDerivAt_id' (0 : ℝ)).mul_const b).const_add a).congr_deriv (one_mul _)
  have hu : HasDerivAt y u 0 := (hd _ _).prodMk ((hd _ _).prodMk (hd _ _))
  have d := drift_deriv (κ := κ) hV hu
  rw [hy] at d
  exact adjoint_direction hx hP hkill hy hu d

theorem adjoint (hx : HasDerivAt x (drift κ V (x t)) t)
    (hV : ContDiff ℝ ∞ V) (hP : ContDiff ℝ ∞ P)
    (hkill : ∀ᶠ y in 𝓝 (x t), fderiv ℝ P y (drift κ V y) = 0) :
    HasDerivAt (C P ∘ x)
      (-B P (x t) + 3 * (x t).2.2 * C P (x t) + 2 * κ * q P (x t) * (x t).2.1 / 3) t ∧
    HasDerivAt (q P ∘ x) (3 * C P (x t) * (x t).2.1 + 2 * (x t).2.2 * q P (x t)) t ∧
    B P (x t) * (x t).2.1 + C P (x t) * (drift κ V (x t)).2.1 +
      q P (x t) * (drift κ V (x t)).2.2 = 0 := by
  refine ⟨?_,?_,?_⟩
  · apply (adjoint_apply hx hV hP hkill (0,1,0)).congr_deriv
    rw [decompose]
    simp only [linearised]
    ring
  · apply (adjoint_apply hx hV hP hkill (0,0,1)).congr_deriv
    rw [decompose]
    simp only [linearised]
    ring
  · exact (decompose P (x t) (drift κ V (x t))).symm.trans hkill.self_of_nhds

end PC6472.Physics
