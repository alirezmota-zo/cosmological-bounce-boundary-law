import Lift

/-!
# Propagation of the positive Friedmann domain

Only the trajectory on the closed interval joining the endpoints is used.
We extend the coefficient continuously by its endpoint values to apply
the two-sided fundamental theorem of calculus at both endpoints.
-/

noncomputable section
open Set MeasureTheory
namespace PC6472.Physics

variable {κ τ t : ℝ} {V : ℝ → ℝ} {x : ℝ → X}

theorem propagate (hV : Differentiable ℝ V) (h0 : 0 < denominator κ V (x 0))
    (h : ∀ s ∈ uIcc 0 t, HasDerivAt x (τ • drift κ V (x s)) s) :
    0 < denominator κ V (x t) := by
  let c (s : ℝ) := min (max s (min 0 t)) (max 0 t)
  have hc : Continuous c := by unfold c; fun_prop
  have hm : ∀ s, c s ∈ uIcc 0 t := by
    intro s
    exact ⟨le_min (le_max_right _ _) ((min_le_left _ _).trans (le_max_left _ _)),
      min_le_right _ _⟩
  let f (s : ℝ) := 2 * τ * (x (c s)).2.2
  have hx : Continuous (x ∘ c) := continuous_iff_continuousAt.mpr fun s =>
    (h _ (hm s)).continuousAt.comp hc.continuousAt
  have hf : Continuous f := continuous_const.mul hx.snd.snd
  let W (s : ℝ) := denominator κ V (x s) * Real.exp (∫ u in (0:ℝ)..s, f u)
  have hw : ∀ s ∈ uIcc 0 t, HasDerivAt W 0 s := by
    intro s hs
    have he : c s = s := by
      change min 0 t ≤ s ∧ s ≤ max 0 t at hs
      unfold c
      rw [max_eq_left hs.1, min_eq_left hs.2]
    have hi := intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable 0 s)
      hf.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt
    apply ((denominator_deriv hV (h s hs)).fun_mul hi.exp).congr_deriv
    rw [show f s = 2 * τ * (x s).2.2 by unfold f; rw [he]]
    simp only [Function.comp_apply]
    ring
  have hconst := intervalIntegral.integral_eq_sub_of_hasDerivAt (f' := fun _ => (0:ℝ))
    hw (continuous_const.intervalIntegrable 0 t)
  have he : W t = W 0 := sub_eq_zero.mp (by simpa using hconst.symm)
  have hp : 0 < W t := by rw [he]; exact mul_pos h0 (Real.exp_pos _)
  exact pos_of_mul_pos_left hp (Real.exp_pos _).le

open PC6472.Matching

/-- The single initial sign condition suffices for a constrained lift
throughout a trajectory in either time direction. -/
theorem lift_passage (hV : Differentiable ℝ V) (h0 : 0 < denominator κ V (x 0))
    (h : ∀ s ∈ uIcc 0 t, HasDerivAt x (τ • drift κ V (x s)) s) :
    ∀ s ∈ uIcc 0 t, HasDerivAt (liftState κ V ∘ x)
        (τ • field κ V (liftState κ V (x s))) s ∧
      0 < a (liftState κ V (x s)) ∧ curvature κ V (liftState κ V (x s)) = 1 := by
  intro s hs
  have hp := propagate (τ := τ) (t := s) hV h0 (fun u hu => h u (uIcc_subset_uIcc_left hs hu))
  exact lift_scaled hV hp (h s hs)

end PC6472.Physics
