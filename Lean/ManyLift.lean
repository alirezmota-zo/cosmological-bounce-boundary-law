import ManyModel
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Restoring the scale in a moving orthonormal frame

Duality of the gradient and orthogonality of the frame term suffice for
the energy identity. The positive Friedmann domain propagates along any
closed path segment solving the equations in the chart. All path
derivatives allow a constant rescaling of time of either sign.
-/

noncomputable section
open MeasureTheory Set Filter Topology
open scoped ContDiff RealInnerProductSpace
namespace PC6472.Multi
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def rho (V : E → ℝ) (p : Phase E) : ℝ := V p.1 + ‖p.2.1‖ ^ 2 / 2

def denominator (κ : ℝ) (V : E → ℝ) (p : Phase E) : ℝ :=
  κ * rho V p - 3 * p.2.2 ^ 2

def scale (κ : ℝ) (V : E → ℝ) (p : Phase E) : ℝ :=
  Real.sqrt (3 / denominator κ V p)

def liftState (κ : ℝ) (V : E → ℝ) (p : Phase E) : ℝ × Phase E := (scale κ V p,p)

def field (d : Chart E) (κ : ℝ) (V : E → ℝ) (w : ℝ × Phase E) : ℝ × Phase E :=
  (w.1 * w.2.2.2,drift d κ V w.2)

variable {d : Chart E} {κ τ s t : ℝ} {V δ : E → ℝ} {y : ℝ → Phase E} {p : Phase E}

omit [InnerProductSpace ℝ E] in
theorem lift_constraint (hp : 0 < denominator κ V p) :
    0 < scale κ V p ∧ scale κ V p ^ 2 * (κ * rho V p / 3 - p.2.2 ^ 2) = 1 := by
  have hd : 0 < 3 / denominator κ V p := div_pos (by norm_num) hp
  refine ⟨Real.sqrt_pos.mpr hd,?_⟩
  rw [scale,Real.sq_sqrt hd.le,show κ * rho V p / 3 - p.2.2 ^ 2 =
    denominator κ V p / 3 by unfold denominator; ring]
  field_simp

omit [InnerProductSpace ℝ E] in
theorem lift_unique {r : ℝ} (hr : 0 < r) (hc : r ^ 2 * (κ * rho V p / 3 - p.2.2 ^ 2) = 1) :
    0 < denominator κ V p ∧ liftState κ V p = (r,p) := by
  have hd : r ^ 2 * denominator κ V p = 3 := by
    unfold denominator
    linarith only [hc]
  have hp : 0 < denominator κ V p :=
    pos_of_mul_pos_right (by rw [hd]; norm_num) (sq_nonneg r)
  refine ⟨hp,Prod.ext ?_ rfl⟩
  change Real.sqrt (3 / denominator κ V p) = r
  rw [← (eq_div_iff hp.ne').mpr hd,Real.sqrt_sq hr.le]

omit [InnerProductSpace ℝ E] in
theorem denominator_continuous (κ : ℝ) (hV : Continuous V) :
    Continuous (denominator κ V) := by
  unfold denominator rho
  fun_prop

theorem lift_smooth (hV : ContDiff ℝ ∞ V) (hp : 0 < denominator κ V p) :
    ContDiffAt ℝ ∞ (liftState κ V) p := by
  have hv : ContDiff ℝ ∞ (fun z : Phase E => z.2.1) := contDiff_fst.comp contDiff_snd
  have hh : ContDiff ℝ ∞ (fun z : Phase E => z.2.2) := contDiff_snd.comp contDiff_snd
  have hd : ContDiff ℝ ∞ (denominator κ V) :=
    (contDiff_const.mul ((hV.comp contDiff_fst).add ((hv.norm_sq ℝ).div_const 2))).sub
      (contDiff_const.mul (hh.pow 2))
  have hr : ContDiffAt ℝ ∞ (fun z => 3 / denominator κ V z) p :=
    contDiffAt_const.div hd.contDiffAt hp.ne'
  exact (hr.sqrt (div_pos (by norm_num : (0:ℝ) < 3) hp).ne').prodMk contDiffAt_id

theorem bounce_domain (hk : 0 < κ) (hV : Continuous V) {z : Mark E} (hp : 0 < V z.1) :
    ∀ᶠ p in 𝓝 (bounce κ V z), 0 < denominator κ V p := by
  have hd : 0 < denominator κ V (bounce κ V z) := by
    simp only [denominator,rho,bounce,zero_pow (by decide : 2 ≠ 0),mul_zero,sub_zero]
    exact mul_pos hk (hp.trans_le (le_add_of_nonneg_right (by positivity)))
  exact (denominator_continuous κ hV).continuousAt.tendsto.eventually (eventually_gt_nhds hd)

/-- The frame term drops out of the derivative of the kinetic energy. -/
private theorem kinetic (d : Chart E) (κ τ : ℝ) (V : E → ℝ) (hp : p.1 ∈ d.U) :
    ⟪p.2.1, τ • (drift d κ V p).2.1⟫ =
      τ * (-3 * p.2.2 * ‖p.2.1‖ ^ 2 - fderiv ℝ V p.1 (d.B p.1 p.2.1)) := by
  rw [real_inner_comm,real_inner_smul_left]
  simp only [drift,inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,
    d.orth _ hp,d.dual _ hp,sub_zero]

theorem energy_deriv (hV : Differentiable ℝ V)
    (h : HasDerivAt y (τ • drift d κ V (y t)) t) (hu : (y t).1 ∈ d.U) :
    HasDerivAt (rho V ∘ y) (-3 * τ * (y t).2.2 * ‖(y t).2.1‖ ^ 2) t := by
  have hq : HasDerivAt (Prod.fst ∘ y) (τ • d.B (y t).1 (y t).2.1) t :=
    hasFDerivAt_fst.comp_hasDerivAt t h
  have hv : HasDerivAt (Prod.fst ∘ Prod.snd ∘ y) (τ • (drift d κ V (y t)).2.1) t :=
    hasFDerivAt_fst.comp_hasDerivAt t (hasFDerivAt_snd.comp_hasDerivAt t h)
  have he := ((hV ((Prod.fst ∘ y) t)).hasFDerivAt.comp_hasDerivAt t hq).fun_add
    (hv.norm_sq.div_const 2)
  apply he.congr_deriv
  simp only [Function.comp_apply,map_smul,smul_eq_mul,kinetic d κ τ V hu]
  ring

theorem denominator_deriv (hV : Differentiable ℝ V)
    (h : HasDerivAt y (τ • drift d κ V (y t)) t) (hu : (y t).1 ∈ d.U) :
    HasDerivAt (denominator κ V ∘ y) (-2 * τ * (y t).2.2 * denominator κ V (y t)) t := by
  have hh : HasDerivAt (Prod.snd ∘ Prod.snd ∘ y)
      (τ * (κ * (V (y t).1 - ‖(y t).2.1‖ ^ 2) / 3 - (y t).2.2 ^ 2)) t :=
    hasFDerivAt_snd.comp_hasDerivAt t (hasFDerivAt_snd.comp_hasDerivAt t h)
  have he := energy_deriv hV h hu
  apply ((he.const_mul κ).fun_sub ((hh.fun_pow 2).const_mul 3)).congr_deriv
  simp only [Function.comp_apply,denominator,rho,Nat.cast_ofNat,Nat.reduceSub,pow_one]
  ring

private theorem sqrt_deriv_value {D H : ℝ} (hp : 0 < D) :
    ((0 * D - 3 * (-2 * τ * H * D)) / D ^ 2) / (2 * Real.sqrt (3 / D)) =
      τ * (Real.sqrt (3 / D) * H) := by
  have hd : 0 < 3 / D := by positivity
  have hr := Real.sqrt_pos.mpr hd
  rw [div_eq_iff (by positivity)]
  calc
    _ = τ * H * 2 * (3 / D) := by field_simp; ring
    _ = _ := by
      have hs := Real.sq_sqrt hd.le
      linarith only [congrArg (fun a => τ * H * 2 * a) hs]

theorem scale_deriv (hV : Differentiable ℝ V)
    (h : HasDerivAt y (τ • drift d κ V (y t)) t) (hu : (y t).1 ∈ d.U)
    (hp : 0 < denominator κ V (y t)) :
    HasDerivAt (scale κ V ∘ y) (τ * (scale κ V (y t) * (y t).2.2)) t := by
  have hd := denominator_deriv hV h hu
  have ha := ((hasDerivAt_const t (3 : ℝ)).fun_div hd hp.ne').sqrt
    (div_pos (by norm_num : (0 : ℝ) < 3) hp).ne'
  exact ha.congr_deriv (sqrt_deriv_value (τ := τ) (H := (y t).2.2) hp)

theorem project_solution {w : ℝ → ℝ × Phase E}
    (h : HasDerivAt w (τ • field d κ V (w t)) t) :
    HasDerivAt (Prod.snd ∘ w) (τ • drift d κ V (w t).2) t :=
  hasFDerivAt_snd.comp_hasDerivAt t h

theorem solution_iff (hV : Differentiable ℝ V) (hu : (y t).1 ∈ d.U)
    (hp : 0 < denominator κ V (y t)) :
    HasDerivAt (liftState κ V ∘ y) (τ • field d κ V (liftState κ V (y t))) t ↔
      HasDerivAt y (τ • drift d κ V (y t)) t :=
  ⟨fun h => project_solution h,fun h => (scale_deriv hV h hu hp).prodMk h⟩

/-- The integrating factor uses only the Hubble rate on the closed
segment. For differentiation at the endpoints the coefficient is
extended continuously by its endpoint values. -/
theorem denominator_transport (hV : Differentiable ℝ V)
    (h : ∀ r ∈ uIcc s t, HasDerivAt y (τ • drift d κ V (y r)) r ∧ (y r).1 ∈ d.U) :
    denominator κ V (y t) * Real.exp (∫ r in s..t, 2 * τ * (y r).2.2) =
      denominator κ V (y s) := by
  let c (r : ℝ) := min (max r (min s t)) (max s t)
  have hc : Continuous c := by unfold c; fun_prop
  have hm : ∀ r, c r ∈ uIcc s t := by
    intro r
    exact ⟨le_min (le_max_right _ _) ((min_le_left _ _).trans (le_max_left _ _)),
      min_le_right _ _⟩
  let f (r : ℝ) := 2 * τ * (y (c r)).2.2
  have hy : Continuous (y ∘ c) := continuous_iff_continuousAt.mpr fun r =>
    (h _ (hm r)).1.continuousAt.comp hc.continuousAt
  have hf : Continuous f := continuous_const.mul hy.snd.snd
  have he : EqOn f (fun r => 2 * τ * (y r).2.2) (uIcc s t) := by
    intro r hr
    change min s t ≤ r ∧ r ≤ max s t at hr
    unfold f c
    rw [max_eq_left hr.1,min_eq_left hr.2]
  let W (r : ℝ) := denominator κ V (y r) * Real.exp (∫ u in s..r, f u)
  have hw : ∀ r ∈ uIcc s t, HasDerivAt W 0 r := by
    intro r hr
    have hi := intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable s r)
      hf.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt
    apply ((denominator_deriv hV (h r hr).1 (h r hr).2).fun_mul hi.exp).congr_deriv
    rw [he hr]
    simp only [Function.comp_apply]
    ring
  have hconst := intervalIntegral.integral_eq_sub_of_hasDerivAt (f' := fun _ => (0:ℝ))
    hw (continuous_const.intervalIntegrable s t)
  have hwt : W t = W s := sub_eq_zero.mp (by simpa using hconst.symm)
  rw [← intervalIntegral.integral_congr he]
  simpa [W] using hwt

theorem propagate (hV : Differentiable ℝ V) (hs : 0 < denominator κ V (y s))
    (h : ∀ r ∈ uIcc s t, HasDerivAt y (τ • drift d κ V (y r)) r ∧ (y r).1 ∈ d.U) :
    0 < denominator κ V (y t) := by
  rw [← denominator_transport hV h] at hs
  exact pos_of_mul_pos_left hs (Real.exp_pos _).le

/-- The equations and the positive constraint on the lifted segment. -/
def LiftedAt (d : Chart E) (κ τ : ℝ) (V : E → ℝ) (y : ℝ → Phase E) (s : ℝ) : Prop :=
  0 < denominator κ V (y s) ∧ 0 < scale κ V (y s) ∧
  HasDerivAt (scale κ V ∘ y) (τ * (scale κ V (y s) * (y s).2.2)) s ∧
  scale κ V (y s) ^ 2 * (κ * rho V (y s) / 3 - (y s).2.2 ^ 2) = 1 ∧
  HasDerivAt (rho V ∘ y) (-3 * τ * (y s).2.2 * ‖(y s).2.1‖ ^ 2) s ∧
  HasDerivAt (liftState κ V ∘ y) (τ • field d κ V (liftState κ V (y s))) s

theorem lift_segment (hV : ContDiff ℝ ∞ V) (h0 : 0 < denominator κ V (y 0))
    (h : ∀ s ∈ uIcc 0 t, HasDerivAt y (τ • drift d κ V (y s)) s ∧ (y s).1 ∈ d.U) :
    ∀ s ∈ uIcc 0 t, LiftedAt d κ τ V y s := by
  intro s hs
  have hv := hV.differentiable (by simp)
  have hp := propagate (t := s) (d := d) (τ := τ) hv h0
    (fun u hu => h u (uIcc_subset_uIcc_left hs hu))
  obtain ⟨hy,hu⟩ := h s hs
  obtain ⟨ha,hc⟩ := lift_constraint hp
  have hda := scale_deriv hv hy hu hp
  exact ⟨hp,ha,hda,hc,energy_deriv hv hy hu,hda.prodMk hy⟩

/-- A regular momentum mark lifts to the prescribed positive scale
and velocity, with positive Hubble derivative at the mark. -/
theorem bounce_lift (hk : 0 < κ) {z : Mark E} (hv : 0 < V z.1) (hz : inside d κ V z) :
    let b := bounce κ V z
    0 < denominator κ V b ∧ 0 < scale κ V b ∧
    scale κ V b ^ 2 * (κ * rho V b / 3 - b.2.2 ^ 2) = 1 ∧
    b.1 = z.1 ∧ b.2.2 = 0 ∧ ‖b.2.1‖ ^ 2 < V b.1 ∧
    scale κ V b ^ 3 • b.2.1 = z.2 ∧ 0 < (drift d κ V b).2.2 := by
  intro b
  have hp : 0 < denominator κ V b := by
    simp only [denominator,rho,b,bounce,zero_pow (by decide : 2 ≠ 0),mul_zero,sub_zero]
    exact mul_pos hk (hv.trans_le (le_add_of_nonneg_right (by positivity)))
  obtain ⟨ha,hc⟩ := lift_constraint hp
  have hm := Momentum.velocityVec_mem hk hv hz.2
  refine ⟨hp,ha,hc,rfl,rfl,hm,?_,?_⟩
  · have he := Momentum.momentumVec_velocityVec hk hv hz.2
    rw [Momentum.momentumVec_eq hk hv] at he
    simpa [scale,denominator,rho,b,bounce,Momentum.scale,Momentum.rho] using he
  · simp only [drift,b,bounce,zero_pow (by decide : 2 ≠ 0),sub_zero]
    exact div_pos (mul_pos hk (sub_pos.mpr hm)) (by norm_num)

/-- At a field point outside the support, both the scale and the full
vector field agree with those before the potential change. -/
theorem unchanged_off_support (d : Chart E) (κ ε : ℝ) (V : E → ℝ) (hp : p.1 ∉ tsupport δ) :
    let W := V + ε • δ
    denominator κ W p = denominator κ V p ∧ scale κ W p = scale κ V p ∧
    liftState κ W p = liftState κ V p ∧
    field d κ W (liftState κ W p) = field d κ V (liftState κ V p) := by
  intro W
  have hW : W =ᶠ[𝓝 p.1] V := by
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hp] with q hq
    simp [W,hq]
  simp [field,liftState,scale,denominator,rho,drift,hW.eq_of_nhds,hW.fderiv_eq (𝕜 := ℝ)]

/-- A perturbed path beginning and ending outside the support has the
same lifted endpoint data there as are read with the original potential.
No sign condition on the changed potential is needed inside the path. -/
theorem lift_changed_segment (hV : ContDiff ℝ ∞ V) (hδ : ContDiff ℝ ∞ δ) {ε : ℝ}
    (h0 : 0 < denominator κ V (y 0)) (hb : (y 0).1 ∉ tsupport δ) (he : (y t).1 ∉ tsupport δ)
    (h : ∀ s ∈ uIcc 0 t, HasDerivAt y (τ • (drift d κ V (y s) + ε • force d κ δ (y s))) s ∧
      (y s).1 ∈ d.U) :
    let W := V + ε • δ
    (∀ s ∈ uIcc 0 t, LiftedAt d κ τ W y s) ∧
    liftState κ W (y 0) = liftState κ V (y 0) ∧
    liftState κ W (y t) = liftState κ V (y t) ∧ 0 < denominator κ V (y t) := by
  intro W
  have hW : ContDiff ℝ ∞ W := hV.add (contDiff_const.smul hδ)
  have hstart := unchanged_off_support d κ ε V hb
  have hend := unchanged_off_support d κ ε V he
  have hp : 0 < denominator κ W (y 0) := by rw [hstart.1]; exact h0
  have hall := lift_segment (t := t) (d := d) (τ := τ) hW hp (by
    intro s hs
    rw [show drift d κ W (y s) = _ from changed d κ V hV hδ ε (y s)]
    exact h s hs)
  refine ⟨hall,hstart.2.2.1,hend.2.2.1,?_⟩
  rw [← hend.1]
  exact (hall t right_mem_uIcc).1

end PC6472.Multi
