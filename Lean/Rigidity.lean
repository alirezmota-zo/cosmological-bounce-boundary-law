import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith

/-! Constancy from distributional derivatives. The density can be extended
by zero outside a chart of finite mass. The test identity is local. -/
open MeasureTheory Filter Set Metric ContinuousLinearMap MeasureTheory.Measure
open scoped Topology ContDiff Convolution
namespace PC6472.Rigidity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {f : E → ℝ} {U : Set E}

/-- The weak derivative vanishes on U. -/
def WeakZero (μ : Measure E) (f : E → ℝ) (U : Set E) : Prop :=
  ∀ g : E → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g → tsupport g ⊆ U →
    ∫ t, f t • fderiv ℝ g t ∂μ = 0

theorem smoothed (hf : LocallyIntegrable f μ) (h : WeakZero μ f U)
    (b : ContDiffBump (0 : E)) {x : E} (hx : closedBall x b.rOut ⊆ U) :
    HasFDerivAt (b.normed μ ⋆[lsmul ℝ ℝ, μ] f) (0 : E →L[ℝ] ℝ) x := by
  let g := b.normed μ
  have hg : ContDiff ℝ ∞ g := b.contDiff_normed
  let j : E → E := fun y => x - y
  have hj : ContDiff ℝ ∞ j := contDiff_const.sub contDiff_id
  have hs : tsupport (g ∘ j) ⊆ closedBall x b.rOut := by
    intro y hy
    have hm : x - y ∈ tsupport (b.normed μ) := tsupport_comp_subset_preimage g hj.continuous hy
    rw [b.tsupport_normed_eq, mem_closedBall, dist_zero_right] at hm
    rwa [mem_closedBall, dist_eq_norm_sub']
  have hw := h (g ∘ j) (hg.comp hj)
    (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x b.rOut)
      ((subset_tsupport _).trans hs)) (hs.trans hx)
  have hd := b.hasCompactSupport_normed.hasFDerivAt_convolution_left
    (lsmul ℝ ℝ) (hg.of_le (by simp)) hf x
  suffices he : (fderiv ℝ g ⋆[(lsmul ℝ ℝ).precompL E, μ] f) x = 0 by
    rw [← he]
    exact hd
  rw [convolution_eq_swap, ← neg_zero, ← hw, ← integral_neg]
  apply integral_congr_ae
  filter_upwards with y
  have hjd : HasFDerivAt j (-(ContinuousLinearMap.id ℝ E)) y := by
    simpa using! (hasFDerivAt_const x y (𝕜 := ℝ)).sub (hasFDerivAt_id (𝕜 := ℝ) y)
  rw [fderiv_comp y ((hg.differentiable (by simp)).differentiableAt)
    hjd.differentiableAt, hjd.fderiv]
  ext v
  simp [j, mul_comm]

/-- No differentiability of the density is assumed. -/
theorem weak_const (hf : LocallyIntegrable f μ) (ho : IsOpen U) (hc : IsConnected U)
    (h : WeakZero μ f U) : ∃ c : ℝ, ∀ᵐ x ∂μ, x ∈ U → f x = c := by
  obtain ⟨r, -, hr, hr0⟩ := exists_seq_strictAnti_tendsto' (show (0 : ℝ) < 1 by exact zero_lt_one)
  let b : ℕ → ContDiffBump (0 : E) := fun n =>
    ⟨r n / 2, r n, half_pos (hr n).1, half_lt_self (hr n).1⟩
  let F : ℕ → E → ℝ := fun n => (b n).normed μ ⋆[lsmul ℝ ℝ, μ] f
  have ht : ∀ᵐ x ∂μ, Tendsto (fun n => F n x) atTop (𝓝 (f x)) := by
    apply ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
      (φ := b) (K := 2) hr0 _ hf
    filter_upwards with n
    change r n ≤ 2 * (r n / 2)
    linarith
  have key : ∀ x ∈ U, ∀ y ∈ U, ∀ᶠ n in atTop, F n x = F n y := by
    intro x hx y hy
    apply hc.isPreconnected.induction₂ (fun p q => ∀ᶠ n in atTop, F n p = F n q) _ _ _ hx hy
    · intro p hp
      obtain ⟨ε, he, hs⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds hp)
      filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds p (half_pos he))] with q hq
      filter_upwards [(tendsto_order.mp hr0).2 _ (half_pos he)] with n hn
      have hd : ∀ z ∈ ball p (ε/2), HasFDerivAt (F n) (0 : E →L[ℝ] ℝ) z := by
        intro z hz
        apply smoothed hf h
        intro w hw
        apply hs
        have h1 : dist w z ≤ r n := hw
        have h2 : dist z p < ε/2 := hz
        exact mem_ball.mpr ((dist_triangle w z p).trans_lt (by linarith))
      exact isOpen_ball.is_const_of_fderiv_eq_zero (convex_ball p (ε/2)).isPreconnected
        (fun z hz => (hd z hz).differentiableAt.differentiableWithinAt)
        (fun z hz => (hd z hz).fderiv) (mem_ball_self (half_pos he)) hq
    · intro p q z _ _ _ hp hq
      filter_upwards [hp, hq] with n h1 h2 using h1.trans h2
    · intro p q _ _ hp
      filter_upwards [hp] with n hn using hn.symm
  obtain ⟨x, hx, hx'⟩ := dense_iff_inter_open.mp (Measure.dense_of_ae ht) U ho hc.nonempty
  refine ⟨f x, ?_⟩
  filter_upwards [ht] with y hty
  intro hy
  exact tendsto_nhds_unique_of_eventuallyEq hty hx' (key y hy x hx)

end PC6472.Rigidity
