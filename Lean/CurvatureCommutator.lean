import Curvature

/-!
# Commutator interpretation of the curvature formula

Along a coordinate variation of a curve, let P be the event, Y the
velocity in the transverse coordinate, Z the vector field and W its
ordinary partial derivative in that transverse coordinate. The argument
uses equality of mixed coordinate derivatives of P and Z at the event.
It works with their first-order data along the two coordinate curves.
-/

noncomputable section
namespace PC6472.Geodesics
open scoped RealInnerProductSpace

variable {a H : ℝ → ℝ} {p v y z dy dz dw : Ambient}
  {P Y Z W : ℝ → Ambient}

theorem correction_product (hc : MetricJet a H p.1)
    (hp : P 0 = p) (hy : Y 0 = y) (hz : Z 0 = z)
    (dp : HasDerivAt P v 0) (dY : HasDerivAt Y dy 0) (dZ : HasDerivAt Z dz 0) :
    HasDerivAt (fun r => christoffel a H (P r) (Y r) (Z r))
      (correctionDerivative (christoffel a H) p v y z +
        christoffel a H p dy z + christoffel a H p y dz) 0 := by
  have pt : HasDerivAt (Prod.fst ∘ P) v.1 0 :=
    hasFDerivAt_fst.comp_hasDerivAt _ dp
  have ps : HasDerivAt (Prod.snd ∘ P) v.2 0 :=
    hasFDerivAt_snd.comp_hasDerivAt _ dp
  have yt : HasDerivAt (Prod.fst ∘ Y) dy.1 0 :=
    hasFDerivAt_fst.comp_hasDerivAt _ dY
  have ys : HasDerivAt (Prod.snd ∘ Y) dy.2 0 :=
    hasFDerivAt_snd.comp_hasDerivAt _ dY
  have zt : HasDerivAt (Prod.fst ∘ Z) dz.1 0 :=
    hasFDerivAt_fst.comp_hasDerivAt _ dZ
  have zs : HasDerivAt (Prod.snd ∘ Z) dz.2 0 :=
    hasFDerivAt_snd.comp_hasDerivAt _ dZ
  have da := hc.rate.comp_of_eq 0 pt (by simp [hp])
  have dh := hc.rateH.hasDerivAt.comp_of_eq 0 pt (by simp [hp])
  have di := ys.inner ℝ zs
  have d₀ := ((da.fun_pow 2).fun_mul dh).fun_mul di
  have d₁ := ((di.fun_smul ps).fun_add ((dh.fun_mul yt).fun_smul zs)).fun_add
    ((dh.fun_mul zt).fun_smul ys)
  apply (d₀.prodMk d₁).congr_deriv
  rw [correction_deriv p hc]
  simp only [Function.comp_apply, hp, hy, hz, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  apply Prod.ext
  · simp only [Prod.fst_add, christoffel]
    ring
  · simp only [Prod.snd_add, christoffel]
    module

/-- Outer covariant derivative of the transverse covariant derivative
W + Γ(P)(Y,Z), evaluated at parameter zero. -/
def iterated (Γ : Correction) (P Y Z W : ℝ → Ambient) :=
  let U := fun r => W r + Γ (P r) (Y r) (Z r)
  deriv U 0 + Γ (P 0) (deriv P 0) (U 0)

theorem correction_add_right (a H : ℝ → ℝ) (p v y z : Ambient) :
    christoffel a H p v (y + z) = christoffel a H p v y + christoffel a H p v z := by
  rw [christoffel_symmetric a H p v, christoffel_symmetric a H p v y,
    christoffel_symmetric a H p v z]
  simpa using christoffel_linear a H p y z v 1

theorem iterated_formula (hc : MetricJet a H p.1)
    (hp : P 0 = p) (hy : Y 0 = y) (hz : Z 0 = z)
    (dp : HasDerivAt P v 0) (dY : HasDerivAt Y dy 0) (dZ : HasDerivAt Z dz 0)
    (dW : HasDerivAt W dw 0) :
    iterated (christoffel a H) P Y Z W =
      dw + (correctionDerivative (christoffel a H) p v y z +
        christoffel a H p dy z + christoffel a H p y dz) +
      (christoffel a H p v (W 0) + christoffel a H p v (christoffel a H p y z)) := by
  have h := dW.fun_add (correction_product hc hp hy hz dp dY dZ)
  unfold iterated
  dsimp only
  rw [h.deriv, dp.deriv, hp, hy, hz, correction_add_right]

/-- For commuting coordinate directions the antisymmetric difference is
independent of all derivatives of the test field. The common value dy
is the mixed event derivative, and dw the mixed field derivative. -/
theorem riemann_commutator {Q X Z' W' : ℝ → Ambient} (hc : MetricJet a H p.1)
    (hp : P 0 = p) (hq : Q 0 = p) (hy : Y 0 = y) (hx : X 0 = v)
    (hz : Z 0 = z) (hz' : Z' 0 = z)
    (dp : HasDerivAt P v 0) (dq : HasDerivAt Q y 0)
    (dY : HasDerivAt Y dy 0) (dX : HasDerivAt X dy 0)
    (dZ : HasDerivAt Z (W' 0) 0) (dZ' : HasDerivAt Z' (W 0) 0)
    (dW : HasDerivAt W dw 0) (dW' : HasDerivAt W' dw 0) :
    iterated (christoffel a H) P Y Z W - iterated (christoffel a H) Q X Z' W' =
      riemann (christoffel a H) p v y z := by
  rw [iterated_formula hc hp hy hz dp dY dZ dW, iterated_formula hc hq hx hz' dq dX dZ' dW']
  unfold riemann
  abel

end PC6472.Geodesics
