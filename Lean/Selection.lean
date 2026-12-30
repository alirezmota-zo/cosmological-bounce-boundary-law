import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The local adjoint argument. The interval starts at the marked bounce.
Only H, A, q and u need continuous extensions beyond the interval.
There is no endpoint hypothesis on the multiplier l. -/
open MeasureTheory Filter Set
open scoped Topology ContDiff

namespace PC6472.Selection

/-- Test a continuous component of the adjoint against smooth local changes. -/
theorem tested_zero {T : ℝ} {F : ℝ → ℝ} (hc : ContinuousOn F (Ioo 0 T))
    (ht : ∀ g : ℝ → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g →
      tsupport g ⊆ Ioo 0 T → ∫ t, g t * F t = 0) :
    EqOn F (fun _ => 0) (Ioo 0 T) := by
  apply Measure.eqOn_open_of_ae_eq (μ := volume) _ isOpen_Ioo hc continuousOn_const
  exact (ae_restrict_iff' measurableSet_Ioo).mpr
    (isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (hc.locallyIntegrableOn measurableSet_Ioo) ht)

/-- u is the pairing of the velocity component of the adjoint with v.
The weak test is the tangential variation after integration by parts.
D stands for the value of the derivative of H. -/
theorem adjoint_relation {κ T : ℝ} {H D q u l w G : ℝ → ℝ}
    (hw : ∀ t ∈ Ioo 0 T, HasDerivAt w (-6 * H t * w t - 2 * G t) t)
    (hl : DifferentiableOn ℝ l (Ioo 0 T))
    (hc : ContinuousOn (fun t => deriv l t + κ * q t / 3) (Ioo 0 T))
    (ht : ∀ g : ℝ → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g →
      tsupport g ⊆ Ioo 0 T → ∫ t, g t * (deriv l t + κ * q t / 3) = 0)
    (hu : ∀ t ∈ Ioo 0 T, u t = l t * w t)
    (hdu : ∀ t ∈ Ioo 0 T, HasDerivAt u
      (-3 * H t * u t - 2 * l t * G t + (2 * κ * w t / 3 + D t) * q t) t) :
    ∀ t ∈ Ioo 0 T, (κ * w t + D t) * q t + 3 * H t * u t = 0 := by
  intro t h
  have he : u =ᶠ[𝓝 t] l * w := by
    filter_upwards [isOpen_Ioo.mem_nhds h] with s hs using hu s hs
  have hd := ((hl.differentiableAt (isOpen_Ioo.mem_nhds h)).hasDerivAt.mul
    (hw t h)).congr_of_eventuallyEq he
  have h1 := (hdu t h).unique hd
  have h2 : deriv l t + κ * q t / 3 = 0 := tested_zero hc ht h
  rw [hu t h] at h1 ⊢
  linear_combination h1 + w t * h2

/-- The sign of the derivative of q² forces q to vanish. -/
theorem contraction {T : ℝ} (hT : 0 < T) {H A q u : ℝ → ℝ}
    (cH : Continuous H) (cA : Continuous A) (cq : Continuous q) (cu : Continuous u)
    (hH : H 0 = 0) (hA : 0 < A 0)
    (pos : ∀ t ∈ Ioo 0 T, 0 < H t)
    (gap : ∀ t ∈ Ioo 0 T, 2 * H t ^ 2 ≤ A t)
    (rel : ∀ t ∈ Ioo 0 T, A t * q t + 3 * H t * u t = 0)
    (hq : ∀ t ∈ Ioo 0 T, HasDerivAt q (3 * u t + 2 * H t * q t) t) :
    (∀ t ∈ Icc 0 T, q t = 0) ∧ ∀ t ∈ Ioo 0 T, u t = 0 := by
  have h0 : q 0 = 0 := by
    have he : EqOn (fun t => A t * q t + 3 * H t * u t) (fun _ => 0) (Ioo 0 T) := rel
    have hz := he.closure ((cA.mul cq).add ((continuous_const.mul cH).mul cu)) continuous_const
    rw [closure_Ioo hT.ne] at hz
    have hm : A 0 * q 0 + 3 * H 0 * u 0 = 0 := hz (left_mem_Icc.mpr hT.le)
    simpa [hH, hA.ne'] using hm
  have hm : AntitoneOn (fun t => q t ^ 2) (Icc 0 T) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun t =>
      2 * q t * (3 * u t + 2 * H t * q t)) (convex_Icc 0 T) (cq.pow 2).continuousOn
    · rw [interior_Icc]
      intro t ht
      simpa using ((hq t ht).pow 2).hasDerivWithinAt (s := Ioo 0 T)
    · rw [interior_Icc]
      intro t ht
      apply nonpos_of_mul_nonpos_left _ (pos t ht)
      have hn := mul_nonneg (sub_nonneg.mpr (gap t ht)) (sq_nonneg (q t))
      linear_combination 2 * q t * (rel t ht) + 2 * hn
  have vanish : ∀ t ∈ Icc 0 T, q t = 0 := by
    intro t ht
    have h := hm (left_mem_Icc.mpr hT.le) ht ht.1
    change q t ^ 2 ≤ q 0 ^ 2 at h
    rw [h0] at h
    nlinarith
  refine ⟨vanish, fun t ht => ?_⟩
  have hr := rel t ht
  simpa [vanish t (Ioo_subset_Icc_self ht), (pos t ht).ne'] using hr

/-- Recover the tangential multiplier on the punctured arc. -/
theorem multiplier_zero {T : ℝ} {u l w : ℝ → ℝ}
    (h : ∀ t ∈ Ioo 0 T, u t = 0) (hu : ∀ t ∈ Ioo 0 T, u t = l t * w t)
    (hw : ∀ t ∈ Ioo 0 T, 0 < w t) : ∀ t ∈ Ioo 0 T, l t = 0 := by
  intro t ht
  exact (mul_eq_zero.mp ((hu t ht).symm.trans (h t ht))).resolve_right (hw t ht).ne'

end PC6472.Selection
