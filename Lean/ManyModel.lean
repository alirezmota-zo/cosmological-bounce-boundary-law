import Momentum
import Adjoint
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Module

/-! Orthonormal moving-frame coordinates on a field chart. The three
coefficient fields are smooth extensions. Only on the coordinate patch
do we use the duality, invertibility and orthogonality laws. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ContDiff RealInnerProductSpace
namespace PC6472.Multi
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

abbrev Cov (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] := E →L[ℝ] ℝ
abbrev Phase (E : Type) := E × E × ℝ
abbrev Mark (E : Type) := E × E

structure Chart (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  U : Set E
  op : IsOpen U
  B : E → E →L[ℝ] E
  J : E → Cov E →L[ℝ] E
  K : E → E →L[ℝ] E →L[ℝ] E
  dB : ContDiff ℝ ∞ B
  dJ : ContDiff ℝ ∞ J
  dK : ContDiff ℝ ∞ K
  basis : ∀ x ∈ U, Function.Bijective (B x)
  dual : ∀ x ∈ U, ∀ b v, ⟪J x b, v⟫ = b (B x v)
  orth : ∀ x ∈ U, ∀ v, ⟪K x v v, v⟫ = 0

variable (d : Chart E) (κ : ℝ) (V : E → ℝ)

def drift (y : Phase E) : Phase E :=
  (d.B y.1 y.2.1, (-3*y.2.2) • y.2.1 - d.K y.1 y.2.1 y.2.1 -
    d.J y.1 (fderiv ℝ V y.1), κ * (V y.1 - ‖y.2.1‖ ^ 2) / 3 - y.2.2 ^ 2)

def force (δ : E → ℝ) (y : Phase E) : Phase E :=
  (0, -d.J y.1 (fderiv ℝ δ y.1), κ * δ y.1 / 3)

def mark (y : Phase E) : Mark E := (y.1, Momentum.momentumVec κ (V y.1) y.2.1)

def bounce (z : Mark E) : Phase E := (z.1,Momentum.velocityVec κ (V z.1) z.2,0)

def inside (z : Mark E) := z.1 ∈ d.U ∧ ‖z.2‖ < Momentum.radius κ (V z.1)

omit [FiniteDimensional ℝ E] in
theorem drift_smooth (hV : ContDiff ℝ ∞ V) : ContDiff ℝ ∞ (drift d κ V) := by
  have hφ : ContDiff ℝ ∞ (fun x : Phase E => x.1) := contDiff_fst
  have hv : ContDiff ℝ ∞ (fun x : Phase E => x.2.1) := contDiff_fst.comp contDiff_snd
  have hh : ContDiff ℝ ∞ (fun x : Phase E => x.2.2) := contDiff_snd.comp contDiff_snd
  have hd := (contDiff_infty_iff_fderiv.mp hV).2
  exact ((d.dB.comp hφ).clm_apply hv).prodMk
    (((((contDiff_const.mul hh).smul hv).sub (((d.dK.comp hφ).clm_apply hv).clm_apply hv)).sub
      ((d.dJ.comp hφ).clm_apply (hd.comp hφ))).prodMk
      (((contDiff_const.mul ((hV.comp hφ).sub (hv.norm_sq ℝ))).div_const 3).sub (hh.pow 2)))

omit [FiniteDimensional ℝ E] in
theorem force_smooth {δ : E → ℝ} (hδ : ContDiff ℝ ∞ δ) : ContDiff ℝ ∞ (force d κ δ) := by
  have hd := (contDiff_infty_iff_fderiv.mp hδ).2
  exact contDiff_const.prodMk (((d.dJ.comp contDiff_fst).clm_apply
    (hd.comp contDiff_fst)).neg.prodMk ((contDiff_const.mul (hδ.comp contDiff_fst)).div_const 3))

omit [FiniteDimensional ℝ E] in
theorem changed {δ : E → ℝ} (hV : ContDiff ℝ ∞ V) (hδ : ContDiff ℝ ∞ δ)
    (ε : ℝ) (y : Phase E) :
    drift d κ (V + ε • δ) y = drift d κ V y + ε • force d κ δ y := by
  have he := ((hV.differentiable (by simp) y.1).hasFDerivAt.add
    ((hδ.differentiable (by simp) y.1).hasFDerivAt.const_smul ε)).fderiv
  simp only [drift,force,he,map_add,map_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    Prod.smul_mk,Prod.mk_add_mk,smul_zero,add_zero,Prod.mk.injEq,true_and]
  constructor
  · module
  · ring

theorem Chart.j_onto {q : E} (hq : q ∈ d.U) : Function.Surjective (d.J q) := by
  let e := (LinearEquiv.ofBijective (d.B q).toLinearMap (d.basis q hq)).toContinuousLinearEquiv
  intro v
  refine ⟨(innerSL ℝ v).comp e.symm.toContinuousLinearMap, ?_⟩
  apply ext_inner_right ℝ
  intro w
  rw [d.dual q hq]
  change ⟪v, e.symm (e w)⟫ = _
  rw [e.symm_apply_apply]

end PC6472.Multi
