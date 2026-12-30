import Assemble
import Matching

/-!
# Recovering the positive scale factor

On the positive Friedmann domain the reduced drift is equivalent to the
full constrained system. All calculations allow a constant rescaling of
the time parameter, including negative rescalings. A potential comparison
agrees with the original lift away from the support of the change.
-/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace PC6472.Physics
open PC6472.Matching

def denominator (κ : ℝ) (V : ℝ → ℝ) (y : X) : ℝ :=
  κ * (V y.1 + y.2.1 ^ 2 / 2) - 3 * y.2.2 ^ 2

def liftState (κ : ℝ) (V : ℝ → ℝ) (y : X) : State :=
  (Real.sqrt (3 / denominator κ V y), y)

variable {κ τ t : ℝ} {V : ℝ → ℝ} {x : ℝ → X} {y : X} {w : ℝ → State}

theorem lift_constraint (h : 0 < denominator κ V y) :
    0 < a (liftState κ V y) ∧ curvature κ V (liftState κ V y) = 1 := by
  have hp : 0 < 3 / denominator κ V y := div_pos (by norm_num) h
  refine ⟨Real.sqrt_pos.mpr hp, ?_⟩
  change Real.sqrt (3 / denominator κ V y) ^ 2 *
    (κ * (V y.1 + y.2.1 ^ 2 / 2) / 3 - y.2.2 ^ 2) = 1
  rw [Real.sq_sqrt hp.le, show κ * (V y.1 + y.2.1 ^ 2 / 2) / 3 - y.2.2 ^ 2 =
    denominator κ V y / 3 from by unfold denominator; ring]
  field_simp

theorem lift_unique {b : State} (ha : 0 < a b) (hc : curvature κ V b = 1) :
    0 < denominator κ V b.2 ∧ liftState κ V b.2 = b := by
  have hd : a b ^ 2 * denominator κ V b.2 = 3 := by
    unfold denominator
    unfold curvature rho φ v H at hc
    linarith only [hc]
  have hp : 0 < denominator κ V b.2 :=
    pos_of_mul_pos_right (by rw [hd]; norm_num) (sq_nonneg (a b))
  refine ⟨hp, Prod.ext ?_ rfl⟩
  change Real.sqrt (3 / denominator κ V b.2) = a b
  rw [← (eq_div_iff hp.ne').mpr hd, Real.sqrt_sq ha.le]

theorem denominator_continuous (κ : ℝ) (hV : Continuous V) :
    Continuous (denominator κ V) := by
  unfold denominator
  fun_prop

theorem lift_smooth (hV : ContDiff ℝ ∞ V) (h : 0 < denominator κ V y) :
    ContDiffAt ℝ ∞ (liftState κ V) y := by
  have hd : ContDiff ℝ ∞ (denominator κ V) := by
    unfold denominator
    fun_prop
  have hr : ContDiffAt ℝ ∞ (fun z => 3 / denominator κ V z) y :=
    contDiffAt_const.div hd.contDiffAt h.ne'
  exact (hr.sqrt (div_pos (by norm_num : (0 : ℝ) < 3) h).ne').prodMk contDiffAt_id

/-- No additional restriction on the chosen momentum is needed for this
local domain statement. Regularity of the bounce is a separate condition. -/
theorem bounce_domain (hk : 0 < κ) (hV : Continuous V) (hp : ∀ s, 0 < V s)
    (z : Frame.Plane) :
    ∀ᶠ y in 𝓝 (bounce κ V z), 0 < denominator κ V y := by
  have hd : 0 < denominator κ V (bounce κ V z) := by
    simp only [denominator,bounce, zero_pow (by decide : 2 ≠ 0), mul_zero, sub_zero]
    exact mul_pos hk ((hp _).trans_le (le_add_of_nonneg_right (by positivity)))
  exact (denominator_continuous κ hV).continuousAt.tendsto.eventually (eventually_gt_nhds hd)

theorem project_solution (h : Solves κ V w t) :
    HasDerivAt (Prod.snd ∘ w) (drift κ V (w t).2) t :=
  hasFDerivAt_snd.comp_hasDerivAt t h

theorem denominator_deriv (hV : Differentiable ℝ V)
    (h : HasDerivAt x (τ • drift κ V (x t)) t) :
    HasDerivAt (denominator κ V ∘ x)
      (-2 * τ * (x t).2.2 * denominator κ V (x t)) t := by
  have hu : HasDerivAt (Prod.fst ∘ x) (τ * (x t).2.1) t :=
    hasFDerivAt_fst.comp_hasDerivAt t h
  have hv : HasDerivAt (Prod.fst ∘ Prod.snd ∘ x)
      (τ * (-3 * (x t).2.2 * (x t).2.1 - deriv V (x t).1)) t :=
    hasFDerivAt_fst.comp_hasDerivAt t (hasFDerivAt_snd.comp_hasDerivAt t h)
  have hH : HasDerivAt (Prod.snd ∘ Prod.snd ∘ x)
      (τ * (κ * (V (x t).1 - (x t).2.1 ^ 2) / 3 - (x t).2.2 ^ 2)) t :=
    hasFDerivAt_snd.comp_hasDerivAt t (hasFDerivAt_snd.comp_hasDerivAt t h)
  have he := ((hV ((Prod.fst ∘ x) t)).hasDerivAt.comp t hu).fun_add
    ((hv.fun_pow 2).div_const 2)
  apply ((he.const_mul κ).fun_sub ((hH.fun_pow 2).const_mul 3)).congr_deriv
  simp only [Function.comp_apply, denominator, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  ring

private theorem sqrt_normalisation {D h : ℝ} (hp : 0 < D) :
    ((0 * D - 3 * (-2 * τ * h * D)) / D ^ 2) / (2 * Real.sqrt (3 / D)) =
      τ * (Real.sqrt (3 / D) * h) := by
  have hp' : 0 < 3 / D := by positivity
  have hr := Real.sqrt_pos.mpr hp'
  rw [div_eq_iff (by positivity)]
  calc
    _ = τ * h * 2 * (3 / D) := by field_simp; ring
    _ = _ := by
      have hs := Real.sq_sqrt hp'.le
      linarith only [congrArg (fun a => τ * h * 2 * a) hs]

theorem lift_scaled (hV : Differentiable ℝ V) (hp : 0 < denominator κ V (x t))
    (h : HasDerivAt x (τ • drift κ V (x t)) t) :
    HasDerivAt (liftState κ V ∘ x) (τ • field κ V (liftState κ V (x t))) t ∧
      0 < a (liftState κ V (x t)) ∧ curvature κ V (liftState κ V (x t)) = 1 := by
  have hd := denominator_deriv hV h
  have ha := ((hasDerivAt_const t (3 : ℝ)).fun_div hd hp.ne').sqrt
    (div_pos (by norm_num : (0 : ℝ) < 3) hp).ne'
  have hs := ha.congr_deriv (sqrt_normalisation (τ := τ) (h := (x t).2.2) hp)
  exact ⟨hs.prodMk h,lift_constraint hp⟩

theorem lift_solution (hV : Differentiable ℝ V) (hp : 0 < denominator κ V (x t))
    (h : HasDerivAt x (drift κ V (x t)) t) :
    Solves κ V (liftState κ V ∘ x) t ∧ 0 < a (liftState κ V (x t)) ∧
      curvature κ V (liftState κ V (x t)) = 1 := by
  have hd := lift_scaled (τ := 1) hV hp (by rw [one_smul]; exact h)
  rw [one_smul] at hd
  exact hd

theorem solution_iff (hV : Differentiable ℝ V) (hp : 0 < denominator κ V (x t)) :
    Solves κ V (liftState κ V ∘ x) t ↔ HasDerivAt x (drift κ V (x t)) t :=
  ⟨fun h => project_solution h, fun h => (lift_solution hV hp h).1⟩

/-- Rescale a cosmic-time trajectory to s ↦ τs, including τ = 0. -/
theorem rescaled_solution (hV : Differentiable ℝ V)
    (hp : 0 < denominator κ V (x (τ * t))) (h : HasDerivAt x (drift κ V (x (τ * t))) (τ * t)) :
    HasDerivAt (fun s => liftState κ V (x (τ * s)))
      (τ • field κ V (liftState κ V (x (τ * t)))) t := by
  have hd := ((hasDerivAt_id' t).const_mul τ).congr_deriv (mul_one τ)
  exact (lift_scaled hV (x := fun s => x (τ * s)) hp (h.scomp t hd)).1

/-- The change of potential is exactly affine in the reduced drift. -/
theorem perturbed_drift {δ : ℝ → ℝ} (hV : Differentiable ℝ V) (hδ : Differentiable ℝ δ)
    (κ ε : ℝ) (y : X) :
    drift κ (fun q => V q + ε * δ q) y = drift κ V y + ε • force κ δ y := by
  have hd := ((hV y.1).hasDerivAt.fun_add ((hδ y.1).hasDerivAt.const_mul ε)).deriv
  unfold drift force
  rw [hd]
  ext <;> simp <;> ring

/-- Off the support, the lift and the full vector field agree, including
the potential derivative in the scalar acceleration. -/
theorem unchanged_off_support {δ : ℝ → ℝ} (κ ε : ℝ) (hy : y.1 ∉ tsupport δ) :
    let W := fun q => V q + ε * δ q
    liftState κ W y = liftState κ V y ∧
      field κ W (liftState κ W y) = field κ V (liftState κ V y) := by
  intro W
  have hW : W =ᶠ[𝓝 y.1] V := by
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hy] with q hq
    simp [W,hq]
  have he := hW.eq_of_nhds
  have hl : liftState κ W y = liftState κ V y := by simp [liftState,denominator,he]
  refine ⟨hl,?_⟩
  rw [hl]
  simp only [field,φ,liftState,he,hW.deriv_eq]

end PC6472.Physics
