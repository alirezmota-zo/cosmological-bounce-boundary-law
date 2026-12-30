import Variation

/-! Read an altered passage with a smooth first integral. The exact integral
identity has a factor ε. Differentiation at zero therefore uses the unaltered
orbit only, even for a perturbation chosen after the passage duration. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace PC6472.Flow
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {P : E → F} {f g : E → E} {x : C(Window,E)} {b : E} {τ ε : ℝ}

def effect (P : E → F) (g : E → E) (y : E) := fderiv ℝ P y (g y)
omit [CompleteSpace F] in
theorem effect_smooth (hP : ContDiff ℝ ∞ P) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (effect P g) :=
  (contDiff_infty_iff_fderiv.mp hP).2.clm_apply hg

def action (P : E → F) (g : E → E) (τ : ℝ) (x : C(Window,E)) :=
  τ • ∫ s in (0:ℝ)..1, effect P g (atTime x s)

theorem action_smooth (hP : ContDiff ℝ ∞ P) (hg : ContDiff ℝ ∞ g) (τ : ℝ) :
    ContDiff ℝ ∞ (action P g τ) := by
  let ev : C(Window,F) →L[ℝ] F := ContinuousMap.evalCLM ℝ (clip 1)
  have hc := Superposition.contDiff_postcomp Window (effect_smooth hP hg)
  have he := (contDiff_const (c:=τ)).smul
    (ev.contDiff.comp ((integrate (E:=F)).contDiff.comp hc))
  have ht : (clip 1 : ℝ) = 1 := by norm_num [clip,coe_projIcc]
  have hi : action P g τ = fun y : C(Window,E) =>
      τ • ∫ s in (0:ℝ)..(clip 1:ℝ), effect P g (atTime y s) := by
    rw [ht]; rfl
  rw [hi]
  exact he

theorem read (hP : ContDiff ℝ ∞ P) (hg : ContDiff ℝ ∞ g)
    (hr : Runs (fun y => f y + ε • g y) τ b x)
    (hkill : ∀ t, fderiv ℝ P (atTime x t) (f (atTime x t)) = 0) :
    P (atTime x 1) = P b + ε • action P g τ x := by
  have hd : ∀ s ∈ uIcc (0:ℝ) 1, HasDerivAt (P ∘ atTime x)
      (ε • τ • effect P g (atTime x s)) s := by
    intro s hs
    rw [uIcc_of_le zero_le_one] at hs
    have hs' : s ∈ Ioo (-2:ℝ) 2 := ⟨by linarith [hs.1],by linarith [hs.2]⟩
    have h := ((hP.differentiable (by simp)) (atTime x s)).hasFDerivAt.comp_hasDerivAt
      s (hr.2 s hs')
    rw [map_smul,map_add,hkill,zero_add,map_smul,smul_comm] at h
    exact h
  have hc : Continuous (fun s => ε • τ • effect P g (atTime x s)) :=
    continuous_const.smul (continuous_const.smul
      ((effect_smooth hP hg).continuous.comp (atTime_cont x)))
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable 0 1)
  rw [intervalIntegral.integral_smul,intervalIntegral.integral_smul,
    Function.comp_apply,Function.comp_apply,hr.1] at he
  exact (sub_eq_iff_eq_add'.mp he.symm)

omit [CompleteSpace F] in
theorem action_reference (hf : ContDiff ℝ ∞ f) (h : Runs (fun y => f y + (0:ℝ) • g y) τ b x)
    {y : ℝ → E} {d : ℝ} (hy : ∀ t, |t| < d → HasDerivAt y (f (y t)) t)
    (he : y 0 = b) (hd : |τ| < d) :
    action P g τ x = ∫ t in (0:ℝ)..τ, effect P g (y t) := by
  have h0 : Runs f τ b x := by simpa using h
  have h1 : (∫ s in (0:ℝ)..1, effect P g (atTime x s)) =
      ∫ s in (0:ℝ)..1, effect P g (y (τ*s)) := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le zero_le_one] at hs
    exact congrArg (effect P g) (h0.agrees hf hy he hd hs)
  rw [action,h1,intervalIntegral.smul_integral_comp_mul_left (fun t => effect P g (y t))]
  simp
end PC6472.Flow
