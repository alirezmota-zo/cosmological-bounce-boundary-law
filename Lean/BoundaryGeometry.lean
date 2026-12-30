import Einstein
import GeodesicExpansion
import GeodesicVariation

/-! Explicit incoming directions and geometry of the marked slice. -/
noncomputable section
open scoped RealInnerProductSpace
namespace PC6472.Geodesics
variable {a H : ℝ → ℝ} {p : Ambient} {k : ℝ}

/-- Every event has a representative of either causal kind at every
strictly positive spatial momentum. -/
theorem incoming (ha : 0 < a p.1) (hp : ‖p.2‖ = 1) (g : BGV.Kind) (hk : 0 < k) :
    ∃ b : State, event b = p ∧ Tangent b ∧ PastDirected a g k b := by
  obtain ⟨B⟩ := axes_exist hp
  let u₀ := BGV.timeRate g k (a p.1)
  let c := k / a p.1 ^ 2
  have hc : 0 < c := div_pos hk (pow_pos ha _)
  have hn : ‖c • B.axis 0‖ = c := by
    rw [norm_smul,B.axis_norm,Real.norm_eq_abs,abs_of_pos hc,mul_one]
  have he := B.basis.orthonormal.inner_eq_zero (Fin.succ_ne_zero (0:Fin 3)).symm
  rw [B.radial] at he
  refine ⟨(p.1,-u₀,p.2,c • B.axis 0),rfl,⟨hp,?_⟩,hk,
    neg_neg_of_pos (BGV.timeRate_pos g hk ha),?_,?_⟩
  · change ⟪p.2,c • B.axis 0⟫ = 0
    rw [real_inner_smul_right,show ⟪p.2,B.axis 0⟫ = 0 from he,mul_zero]
  · change a p.1 ^ 4 * ‖c • B.axis 0‖ ^ 2 = k ^ 2
    rw [hn]; unfold c; field_simp
  · change a p.1 ^ 2 * ‖c • B.axis 0‖ ^ 2 - (-u₀) ^ 2 = _
    rw [hn,neg_sq,BGV.timeRate_sq]
    unfold c
    field_simp
    ring

def spatial (v : Space) : Ambient := (0,v)

theorem mark_forms (a H : ℝ → ℝ) (h : H 0 = 0) (x v w : Space) :
    metric a (0,x) (spatial v) (spatial w) = a 0 ^ 2 * ⟪v,w⟫ ∧
    metric a (0,x) (christoffel a H (0,x) (spatial v) comoving) (spatial w) = 0 := by
  simp [metric,christoffel,spatial,comoving,h]

end PC6472.Geodesics
