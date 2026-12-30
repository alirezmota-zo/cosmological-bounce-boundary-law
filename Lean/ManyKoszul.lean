import ManyConnection
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Constructing the moving-frame coefficients

The bracket is a continuous bilinear map in the two frame components.
For C(u,v) the bracket and Cᵤ the operator v ↦ C(u,v), the Koszul formula
is realised by (C(u,v) − Cᵥ* u − Cᵤ* v)/2. Smoothness holds wherever
the frame is smooth and invertible.
-/

noncomputable section
open Set Filter Topology
open scoped ContDiff RealInnerProductSpace
namespace PC6472.Multi

section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Continuous bilinear form of the structure coefficients. -/
def bracketMap (B : E → E →L[ℝ] E) (x : E) : E →L[ℝ] E →L[ℝ] E :=
  let F := (fderiv ℝ B x).comp (B x)
  (ContinuousLinearMap.compL ℝ E E E (B x).inverse).comp (F - F.flip)

theorem bracketMap_apply (B : E → E →L[ℝ] E) (x u v : E) :
    bracketMap B x u v = frameBracket B x u v := rfl

variable [CompleteSpace E]

private def transposeOp : (E →L[ℝ] E) →L[ℝ] E →L[ℝ] E :=
  (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := E) (F := E)).toContinuousLinearEquiv.toContinuousLinearMap

private theorem transposeOp_inner (A : E →L[ℝ] E) (u v : E) :
    ⟪transposeOp A u,v⟫ = ⟪A v,u⟫ :=
  (ContinuousLinearMap.adjoint_inner_left A v u).trans (real_inner_comm _ _)

def koszulCoefficients (B : E → E →L[ℝ] E) (x : E) : E →L[ℝ] E →L[ℝ] E :=
  let C := bracketMap B x
  let D := transposeOp.comp C
  (1/2 : ℝ) • (C - D.flip - D)

theorem koszulCoefficients_eq (B : E → E →L[ℝ] E) (x u v w : E) :
    2 * ⟪koszulCoefficients B x u v,w⟫ = ⟪frameBracket B x u v,w⟫ -
      ⟪frameBracket B x v w,u⟫ + ⟪frameBracket B x w u,v⟫ := by
  change 2 * ⟪(1/2 : ℝ) • (bracketMap B x u v - transposeOp (bracketMap B x v) u -
    transposeOp (bracketMap B x u) v),w⟫ = _
  rw [real_inner_smul_left, inner_sub_left, inner_sub_left,
    transposeOp_inner, transposeOp_inner, bracketMap_apply, bracketMap_apply,
    bracketMap_apply, frameBracket_swap B x w u, inner_neg_left]
  ring

variable [FiniteDimensional ℝ E] {B : E → E →L[ℝ] E} {q : E}

omit [CompleteSpace E] in
private theorem smooth_bilinear {F : E → E →L[ℝ] E →L[ℝ] E}
    (h : ∀ u v, ContDiffAt ℝ ∞ (fun x => F x u v) q) :
    ContDiffAt ℝ ∞ F q := by
  rw [← contDiffWithinAt_univ, contDiffWithinAt_clm_apply]
  intro u
  rw [contDiffWithinAt_clm_apply]
  exact fun v => contDiffWithinAt_univ.mpr (h u v)

theorem bracketMap_smooth (hs : ContDiffAt ℝ ∞ B q) (hi : (B q).IsInvertible) :
    ContDiffAt ℝ ∞ (bracketMap B) q := by
  have ha : ContDiffAt ℝ ∞ (fun x => (B x).inverse) q :=
    hi.contDiffAt_map_inverse.comp q hs
  have hd := hs.fderiv_right (m := ∞) (by simp)
  have hj (u v : E) : ContDiffAt ℝ ∞ (fun x => fderiv ℝ B x (B x u) v) q :=
    (hd.clm_apply (hs.clm_apply contDiffAt_const)).clm_apply contDiffAt_const
  exact smooth_bilinear fun u v => ha.clm_apply ((hj u v).sub (hj v u))

theorem koszulCoefficients_smooth (hs : ContDiffAt ℝ ∞ B q)
    (hi : (B q).IsInvertible) : ContDiffAt ℝ ∞ (koszulCoefficients B) q := by
  have hc := bracketMap_smooth hs hi
  have hd (u v : E) : ContDiffAt ℝ ∞ (fun x => transposeOp (bracketMap B x u) v) q :=
    ((contDiffAt_const (c := transposeOp (E := E))).clm_apply
      (hc.clm_apply (contDiffAt_const (c := u)))).clm_apply
      (contDiffAt_const (c := v))
  apply smooth_bilinear
  intro u v
  have huv := (hc.clm_apply (contDiffAt_const (c := u))).clm_apply (contDiffAt_const (c := v))
  exact (contDiffAt_const (c := (1/2 : ℝ))).smul ((huv.sub (hd v u)).sub (hd u v))

end

/-- A local orthonormal frame determines a smooth connection coefficient
field satisfying the moving-frame Koszul identity in a neighbourhood. -/
theorem exists_koszul {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {B : E → E →L[ℝ] E} {q : E}
    (hs : ∀ᶠ r in 𝓝 q, ContDiffAt ℝ ∞ B r) (hi : Function.Bijective (B q)) :
    ∃ K : E → E →L[ℝ] E →L[ℝ] E, (∀ᶠ r in 𝓝 q, ContDiffAt ℝ ∞ K r) ∧
      ∀ᶠ r in 𝓝 q, ∀ u v w : E, 2 * ⟪K r u v,w⟫ = ⟪frameBracket B r u v,w⟫ -
        ⟪frameBracket B r v w,u⟫ + ⟪frameBracket B r w u,v⟫ := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have hi' : (B q).IsInvertible :=
    ⟨(LinearEquiv.ofBijective (B q).toLinearMap hi).toContinuousLinearEquiv, rfl⟩
  refine ⟨koszulCoefficients B, ?_, Eventually.of_forall (koszulCoefficients_eq B)⟩
  filter_upwards [hs, hs.self_of_nhds.continuousAt.tendsto.eventually hi'.eventually_nhds]
    with r hr hi' using koszulCoefficients_smooth hr hi'

end PC6472.Multi
