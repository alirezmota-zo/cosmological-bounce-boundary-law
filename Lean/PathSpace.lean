import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Tactic.Linarith

/-! Smooth inverse germs and the integration operator on a fixed time window. -/
noncomputable section
open Set Filter MeasureTheory Topology
open scoped ContDiff

namespace PC6472.Flow
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem invert [CompleteSpace E] {f : E → F} {x : E} {e : E ≃L[ℝ] F}
    (hs : ∀ᶠ u in 𝓝 x, ContDiffAt ℝ ∞ f u)
    (hd : HasFDerivAt f (e : E →L[ℝ] F) x) :
    ∃ g : F → E, g (f x) = x ∧ (∀ᶠ u in 𝓝 x, g (f u) = u) ∧
      ∀ᶠ v in 𝓝 (f x), ContDiffAt ℝ ∞ g v ∧ f (g v) = v := by
  have hc := hs.self_of_nhds
  let p := hc.toOpenPartialHomeomorph f hd (by simp)
  have hx : x ∈ p.source := hc.mem_toOpenPartialHomeomorph_source hd (by simp)
  have hy : f x ∈ p.target := p.map_source hx
  have hi : ∀ᶠ u in 𝓝 x, ∃ a : E ≃L[ℝ] F, HasFDerivAt f (a : E →L[ℝ] F) u := by
    have hc' : ContinuousAt (fderiv ℝ f) x := (hc.fderiv_right (m := 1) (by simp)).continuousAt
    have hn := e.nhds
    rw [← hd.fderiv] at hn
    filter_upwards [hc'.preimage_mem_nhds hn,hs] with u he hu
    obtain ⟨a, ha⟩ := he
    exact ⟨a,ha.symm ▸ (hu.differentiableAt (by simp)).hasFDerivAt⟩
  refine ⟨p.symm, p.left_inv hx, ?_, ?_⟩
  · filter_upwards [p.open_source.mem_nhds hx] with u hu using p.left_inv hu
  have hgc : Tendsto p.symm (𝓝 (f x)) (𝓝 x) := by
    simpa only [show p.symm (f x) = x from p.left_inv hx] using (p.symm.continuousAt hy).tendsto
  filter_upwards [p.open_target.mem_nhds hy, hgc.eventually hi, hgc.eventually hs] with v hv hi' hs'
  obtain ⟨a,ha⟩ := hi'
  exact ⟨p.contDiffAt_symm (f₀' := a) hv ha hs', p.right_inv hv⟩

abbrev Window := Icc (-2 : ℝ) 2
def clip : ℝ → Window := projIcc _ _ (by norm_num)
theorem clip_cont : Continuous clip := continuous_projIcc
def atTime (x : C(Window,E)) (t : ℝ) : E := x (clip t)
omit [NormedSpace ℝ E] in
theorem atTime_cont (x : C(Window,E)) : Continuous (atTime x) := x.continuous.comp clip_cont
def fixed : E →L[ℝ] C(Window,E) :=
  LinearMap.mkContinuous
    (⟨⟨ContinuousMap.const Window,by intros; ext; rfl⟩, by intros; ext; rfl⟩ :
      E →ₗ[ℝ] C(Window,E)) 1 (by
        intro x; rw [one_mul]
        exact (ContinuousMap.norm_le _ (norm_nonneg x)).mpr fun _ => le_rfl)
variable [CompleteSpace E]

def primitive (x : C(Window,E)) (t : ℝ) := ∫ s in (0:ℝ)..t, atTime x s
theorem primitive_deriv (x : C(Window,E)) (t : ℝ) :
    HasDerivAt (primitive x) (atTime x t) t :=
  intervalIntegral.integral_hasDerivAt_right ((atTime_cont x).intervalIntegrable 0 t)
    ((atTime_cont x).stronglyMeasurableAtFilter _ _) (atTime_cont x).continuousAt

def integrate : C(Window,E) →L[ℝ] C(Window,E) :=
  LinearMap.mkContinuous
    (⟨⟨fun x => ⟨fun s => primitive x s,
        (continuous_iff_continuousAt.mpr (fun t => (primitive_deriv x t).continuousAt)).comp
          continuous_subtypeVal⟩,
      by
        intro x y
        ext t
        exact intervalIntegral.integral_add ((atTime_cont x).intervalIntegrable 0 (t:ℝ))
          ((atTime_cont y).intervalIntegrable 0 (t:ℝ))⟩,
      by
        intro r x
        ext t
        exact intervalIntegral.integral_smul r (atTime x)⟩ :
    C(Window,E) →ₗ[ℝ] C(Window,E)) 2 (by
      intro x
      refine (ContinuousMap.norm_le _ (by positivity)).mpr fun t => ?_
      change ‖∫ s in (0:ℝ)..(t:ℝ), atTime x s‖ ≤ 2 * ‖x‖
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ‖x‖)
        (fun s _ => x.norm_coe_le_norm (clip s))).trans ?_
      rw [sub_zero,mul_comm]
      exact mul_le_mul_of_nonneg_right (abs_le.mpr t.property) (norm_nonneg _))

theorem integrate_deriv (x : C(Window,E)) {t : ℝ} (ht : t ∈ Ioo (-2:ℝ) 2) :
    HasDerivAt (atTime (integrate x)) (atTime x t) t := by
  apply (primitive_deriv x t).congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
  change primitive x (clip s) = _
  rw [clip,projIcc_of_mem _ (Ioo_subset_Icc_self hs)]
end PC6472.Flow
