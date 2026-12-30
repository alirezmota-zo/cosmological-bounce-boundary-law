import Selection
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Annihilation of the one-field adjoint

The input is the response tested on a single passage, before integration by
parts. No value or limit of C/v is prescribed at either end. Multiplication by
the test function or its derivative localises every integral to the open arc.
-/

open MeasureTheory Filter Set PC6472.Selection
open scoped Topology ContDiff

namespace PC6472.Adjoint

variable {T κ : ℝ}

theorem integrable_test_product {F g : ℝ → ℝ} (hF : ContinuousOn F (Ioo 0 T))
    (hg : Continuous g) (hk : HasCompactSupport g) (hs : tsupport g ⊆ Ioo 0 T) :
    Integrable (F * g) := by
  refine Continuous.integrable_of_hasCompactSupport ?_ hk.mul_left
  apply continuous_of_tsupport
  intro x hx
  have hx' : x ∈ tsupport g := tsupport_mul_subset_right (f := F) hx
  exact (hF.continuousAt (isOpen_Ioo.mem_nhds (hs hx'))).mul hg.continuousAt

/-- Integration by parts on a compactly supported test. The coefficient l only
needs to be continuously differentiable in the interior of the passage. -/
theorem tangential_parts {l r g : ℝ → ℝ} (hl : ContDiffOn ℝ 1 l (Ioo 0 T))
    (hr : ContinuousOn r (Ioo 0 T)) (hg : ContDiff ℝ ∞ g)
    (hk : HasCompactSupport g) (hs : tsupport g ⊆ Ioo 0 T) :
    (∫ t, -l t * deriv g t + r t * g t) = ∫ t, g t * (deriv l t + r t) := by
  have hld := hl.continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl
  have hl_g := integrable_test_product hl.continuousOn hg.continuous hk hs
  have hd_g := integrable_test_product hld hg.continuous hk hs
  have hr_g := integrable_test_product hr hg.continuous hk hs
  have hl_d := integrable_test_product hl.continuousOn (hg.continuous_deriv (by simp))
    hk.deriv (tsupport_deriv_subset.trans hs)
  have hparts := integral_mul_deriv_eq_deriv_mul_of_integrable
    (fun x hx => ((hl.differentiableOn one_ne_zero).differentiableAt
      (isOpen_Ioo.mem_nhds (hs hx))).hasDerivAt)
    (fun x _ => (hg.differentiable (by simp) x).hasDerivAt) hl_d hd_g hl_g
  calc
    _ = (∫ t, -(l t * deriv g t)) + ∫ t, r t * g t := by
      simp_rw [neg_mul]
      exact integral_add hl_d.neg hr_g
    _ = ∫ t, deriv l t * g t + r t * g t := by
      rw [integral_neg, hparts, neg_neg]
      exact (integral_add hd_g hr_g).symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with t
      ring

/-- The scalar adjoint equations, the flow constraint and the unintegrated
test identity force all three components to vanish on the punctured arc.
The sign gap is needed only on this short expanding interval. -/
theorem scalar_annihilation {H v G B C q : ℝ → ℝ} (hT : 0 < T)
    (cH : ContDiff ℝ 1 H) (cv : ContDiff ℝ 1 v) (cC : ContDiff ℝ 1 C) (cq : Continuous q)
    (h0 : H 0 = 0) (hA : 0 < κ * v 0 ^ 2 + deriv H 0)
    (pos : ∀ t ∈ Ioo 0 T, 0 < H t)
    (gap : ∀ t ∈ Ioo 0 T, 2 * H t ^ 2 ≤ κ * v t ^ 2 + deriv H t)
    (hn : ∀ t ∈ Ioo 0 T, v t ≠ 0)
    (hv : ∀ t ∈ Ioo 0 T, HasDerivAt v (-3 * H t * v t - G t) t)
    (hC : ∀ t ∈ Ioo 0 T, HasDerivAt C (-B t + 3 * H t * C t + 2 * κ * q t * v t / 3) t)
    (hq : ∀ t ∈ Ioo 0 T, HasDerivAt q (3 * C t * v t + 2 * H t * q t) t)
    (flow : ∀ t ∈ Ioo 0 T, B t * v t + C t * (-3 * H t * v t - G t) + q t * deriv H t = 0)
    (test : ∀ g : ℝ → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g → tsupport g ⊆ Ioo 0 T →
      ∫ t, -C t / v t * deriv g t + κ * q t / 3 * g t = 0) :
    ∀ t ∈ Ioo 0 T, B t = 0 ∧ C t = 0 ∧ q t = 0 := by
  let l := C / v
  let w : ℝ → ℝ := fun t => v t ^ 2
  let u := C * v
  let r : ℝ → ℝ := fun t => κ * q t / 3
  have hl : ContDiffOn ℝ 1 l (Ioo 0 T) := cC.contDiffOn.div cv.contDiffOn hn
  have hr : ContinuousOn r (Ioo 0 T) := ((continuous_const.mul cq).div_const 3).continuousOn
  have ht : ∀ g : ℝ → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g → tsupport g ⊆ Ioo 0 T →
      ∫ t, g t * (deriv l t + κ * q t / 3) = 0 := by
    intro g hg hk hs
    rw [← tangential_parts hl hr hg hk hs]
    simpa only [l, r, Pi.div_apply, neg_div] using test g hg hk hs
  have hw : ∀ t ∈ Ioo 0 T, HasDerivAt w (-6 * H t * w t - 2 * (v t * G t)) t := by
    intro t h
    apply ((hv t h).pow 2).congr_deriv
    unfold w
    ring
  have hu : ∀ t ∈ Ioo 0 T, u t = l t * w t := by
    intro t h
    change C t * v t = C t / v t * v t ^ 2
    rw [sq, ← mul_assoc, div_mul_cancel₀ _ (hn t h)]
  have hdu : ∀ t ∈ Ioo 0 T, HasDerivAt u
      (-3 * H t * u t - 2 * l t * (v t * G t) + (2 * κ * w t / 3 + deriv H t) * q t) t := by
    intro t h
    apply ((hC t h).mul (hv t h)).congr_deriv
    have he : l t * v t = C t := div_mul_cancel₀ _ (hn t h)
    simp only [u, w, Pi.mul_apply]
    linear_combination -(flow t h) + 2 * G t * he
  have rel := adjoint_relation (D := deriv H) (G := fun t => v t * G t)
    hw (hl.differentiableOn one_ne_zero)
    ((hl.continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl).add hr) ht hu hdu
  have cA : Continuous (fun t => κ * v t ^ 2 + deriv H t) :=
    (continuous_const.mul (cv.continuous.pow 2)).add (cH.continuous_deriv le_rfl)
  obtain ⟨qz, uz⟩ := contraction hT cH.continuous cA cq (cC.continuous.mul cv.continuous)
    h0 hA pos gap rel (fun t h => by simpa only [mul_assoc, Pi.mul_apply] using hq t h)
  intro t h
  have hvn := hn t h
  have hqz := qz t (Ioo_subset_Icc_self h)
  have hcz : C t = 0 := (mul_eq_zero.mp (uz t h)).resolve_right hvn
  have hb := flow t h
  simp only [hcz, hqz, zero_mul, add_zero] at hb
  exact ⟨(mul_eq_zero.mp hb).resolve_right hvn, hcz, hqz⟩

/-- A continuous adjoint vanishing on the open passage also vanishes at the
bounce. No continuity of the quotient multiplier is involved. -/
theorem zero_at_bounce {B C q : ℝ → ℝ} (hT : 0 < T)
    (cB : Continuous B) (cC : Continuous C) (cq : Continuous q)
    (hz : ∀ t ∈ Ioo 0 T, B t = 0 ∧ C t = 0 ∧ q t = 0) :
    B 0 = 0 ∧ C 0 = 0 ∧ q 0 = 0 := by
  have hz0 : (0 : ℝ) ∈ closure (Ioo 0 T) := by
    rw [closure_Ioo hT.ne]
    exact left_mem_Icc.mpr hT.le
  have hb : EqOn B (fun _ => 0) (Ioo 0 T) := fun _ h => (hz _ h).1
  have hc : EqOn C (fun _ => 0) (Ioo 0 T) := fun _ h => (hz _ h).2.1
  have hq : EqOn q (fun _ => 0) (Ioo 0 T) := fun _ h => (hz _ h).2.2
  exact ⟨hb.closure cB continuous_const hz0, hc.closure cC continuous_const hz0,
    hq.closure cq continuous_const hz0⟩

end PC6472.Adjoint
