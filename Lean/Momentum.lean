import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.MonotoneContinuity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Momentum at a marked regular bounce

The potential value V is fixed in this fibre. The signed real coordinate v
can represent a single scalar velocity, or distance along an oriented line
through the origin in a field tangent space. The second part works in
arbitrary real normed spaces, with the inner product assumption used
for joint smoothness in the coupling, potential value and vector.
-/

noncomputable section
namespace PC6472.Momentum

open Set Real
open scoped ContDiff

def rho (V v : ℝ) := V + v ^ 2 / 2
def scale (κ V v : ℝ) := √(3 / (κ * rho V v))
def momentum (κ V v : ℝ) := (scale κ V v) ^ 3 * v
def radius (κ V : ℝ) := (√(2 / κ)) ^ 3 / V
def jacobian (κ V v : ℝ) := (scale κ V v) ^ 3 * (V - v ^ 2) / rho V v

variable {κ V v p : ℝ}

theorem rho_pos (hV : 0 < V) (v : ℝ) : 0 < rho V v := by
  unfold rho
  positivity

theorem scale_pos (hk : 0 < κ) (hV : 0 < V) (v : ℝ) : 0 < scale κ V v := by
  have hr := rho_pos hV v
  unfold scale
  positivity

theorem radius_pos (hk : 0 < κ) (hV : 0 < V) : 0 < radius κ V := by
  unfold radius
  positivity

theorem scale_constraint (hk : 0 < κ) (hV : 0 < V) (v : ℝ) :
    scale κ V v ^ 2 * (κ * rho V v) = 3 := by
  have hr := rho_pos hV v
  unfold scale
  rw [sq_sqrt (by positivity), div_mul_cancel₀ _ (by positivity)]

theorem mem_velocity_iff (V v : ℝ) : v ∈ Ioo (-√V) (√V) ↔ v ^ 2 < V := by
  rw [mem_Ioo, ← abs_lt, Real.lt_sqrt (abs_nonneg v), sq_abs]

theorem scale_deriv (hk : 0 < κ) (hV : 0 < V) (v : ℝ) :
    HasDerivAt (scale κ V) (-(scale κ V v * v) / (2 * rho V v)) v := by
  have hr := rho_pos hV v
  have hs := scale_pos hk hV v
  have dr : HasDerivAt (rho V) v v := by
    convert (((hasDerivAt_pow 2 v).div_const 2).const_add V) using 1
    · rfl
    norm_num
  have dq := (hasDerivAt_const v (3 : ℝ)).div (dr.const_mul κ) (by dsimp; positivity)
  have ds := dq.sqrt (by dsimp; positivity)
  convert ds using 1
  · rfl
  change -(scale κ V v * v) / (2 * rho V v) =
    ((0 * (κ * rho V v) - 3 * (κ * v)) / (κ * rho V v) ^ 2) / (2 * scale κ V v)
  field_simp
  linear_combination -v * scale_constraint hk hV v

theorem momentum_deriv (hk : 0 < κ) (hV : 0 < V) (v : ℝ) :
    HasDerivAt (momentum κ V) (jacobian κ V v) v := by
  have hr := rho_pos hV v
  convert ((scale_deriv hk hV v).pow 3).mul (hasDerivAt_id' v) using 1
  · rfl
  unfold jacobian
  simp only [Pi.pow_apply]
  norm_num
  field_simp
  unfold rho
  ring

theorem jacobian_pos (hk : 0 < κ) (hV : 0 < V)
    (hv : v ∈ Ioo (-√V) (√V)) : 0 < jacobian κ V v := by
  exact div_pos (mul_pos (pow_pos (scale_pos hk hV v) _)
    (sub_pos.mpr ((mem_velocity_iff V v).mp hv))) (rho_pos hV v)

theorem momentum_smooth (hk : 0 < κ) (hV : 0 < V) :
    ContDiff ℝ ∞ (momentum κ V) := by
  have hr : ContDiff ℝ ∞ (rho V) := by unfold rho; fun_prop
  have hq : ContDiff ℝ ∞ (fun v => 3 / (κ * rho V v)) :=
    contDiff_const.div (contDiff_const.mul hr) (fun v => (mul_pos hk (rho_pos hV v)).ne')
  have hs : ContDiff ℝ ∞ (scale κ V) :=
    hq.sqrt (fun v => (div_pos (by norm_num) (mul_pos hk (rho_pos hV v))).ne')
  exact (hs.pow 3).mul contDiff_id

theorem momentum_strictMono (hk : 0 < κ) (hV : 0 < V) :
    StrictMonoOn (momentum κ V) (Icc (-√V) (√V)) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (momentum_smooth hk hV).continuous.continuousOn ?_
  rw [interior_Icc]
  intro v hv
  rw [(momentum_deriv hk hV v).deriv]
  exact jacobian_pos hk hV hv

theorem momentum_odd (κ V v : ℝ) : momentum κ V (-v) = -momentum κ V v := by
  simp [momentum, scale, rho]

theorem right_endpoint (hk : 0 < κ) (hV : 0 < V) :
    momentum κ V (√V) = radius κ V := by
  have he : 3 / (κ * rho V (√V)) = (2 / κ) / V := by
    unfold rho
    rw [sq_sqrt hV.le]
    field_simp
    ring
  have hs := Real.sqrt_pos.mpr hV
  unfold momentum scale radius
  rw [he, Real.sqrt_div' _ hV.le, div_pow]
  field_simp
  rw [sq_sqrt hV.le]

theorem momentum_image (hk : 0 < κ) (hV : 0 < V) :
    momentum κ V '' Ioo (-√V) (√V) = Ioo (-(radius κ V)) (radius κ V) := by
  have h := (momentum_smooth hk hV).continuous.continuousOn.image_Ioo_of_strictMonoOn
    (neg_le_self (Real.sqrt_nonneg V)) (momentum_strictMono hk hV)
  rwa [momentum_odd, right_endpoint hk hV] at h

theorem momentum_bijOn (hk : 0 < κ) (hV : 0 < V) :
    BijOn (momentum κ V) (Ioo (-√V) (√V)) (Ioo (-(radius κ V)) (radius κ V)) := by
  refine ⟨?_, ((momentum_strictMono hk hV).mono Ioo_subset_Icc_self).injOn, ?_⟩
  · intro v hv
    rw [← momentum_image hk hV]
    exact mem_image_of_mem _ hv
  · exact (momentum_image hk hV).symm.subset

theorem existsUnique_velocity (hk : 0 < κ) (hV : 0 < V) (hp : |p| < radius κ V) :
    ∃! v, v ^ 2 < V ∧ momentum κ V v = p := by
  obtain ⟨v, hv, hvp⟩ := (momentum_bijOn hk hV).surjOn (abs_lt.mp hp)
  refine ⟨v, ⟨(mem_velocity_iff V v).mp hv, hvp⟩, ?_⟩
  rintro u ⟨hu, hup⟩
  exact (momentum_bijOn hk hV).injOn ((mem_velocity_iff V u).mpr hu) hv (hup.trans hvp.symm)

def intervalChart {f : ℝ → ℝ} {a b c d : ℝ}
    (hb : BijOn f (Ioo a b) (Ioo c d)) (hm : StrictMonoOn f (Ioo a b))
    (hc : ContinuousOn f (Ioo a b)) : OpenPartialHomeomorph ℝ ℝ := by
  let e := hb.toPartialEquiv _ _ _
  have ho : IsOpen e.source := isOpen_Ioo
  have ht : IsOpen e.target := isOpen_Ioo
  have hi : StrictMonoOn e.symm e.target := by
    intro p hp q hq hpq
    have hm' : StrictMonoOn e e.source := hm
    apply (hm'.lt_iff_lt (e.map_target hp) (e.map_target hq)).mp
    rwa [e.right_inv hp, e.right_inv hq]
  refine { toPartialEquiv := e
           open_source := ho
           open_target := ht
           continuousOn_toFun := hc
           continuousOn_invFun := ?_ }
  intro p hp
  have he := ho.mem_nhds (e.map_target hp)
  rw [← e.symm_image_target_eq_source] at he
  exact (hi.continuousAt_of_image_mem_nhds (ht.mem_nhds hp) he).continuousWithinAt

/-- The momentum chart on the open regular fibre. -/
def chart (hk : 0 < κ) (hV : 0 < V) : OpenPartialHomeomorph ℝ ℝ :=
  intervalChart (momentum_bijOn hk hV) ((momentum_strictMono hk hV).mono Ioo_subset_Icc_self)
    (momentum_smooth hk hV).continuous.continuousOn

/-- The chosen inverse is used only on its open momentum interval. -/
def velocity (hk : 0 < κ) (hV : 0 < V) : ℝ → ℝ := (chart hk hV).symm

theorem velocity_spec (hk : 0 < κ) (hV : 0 < V) (hp : |p| < radius κ V) :
    (velocity hk hV p) ^ 2 < V ∧ momentum κ V (velocity hk hV p) = p := by
  have hp' : p ∈ (chart hk hV).target := abs_lt.mp hp
  exact ⟨(mem_velocity_iff _ _).mp ((chart hk hV).map_target hp'),
    (chart hk hV).right_inv hp'⟩

theorem velocity_momentum (hk : 0 < κ) (hV : 0 < V) (hv : v ^ 2 < V) :
    velocity hk hV (momentum κ V v) = v :=
  (chart hk hV).left_inv ((mem_velocity_iff _ _).mpr hv)

theorem velocity_deriv (hk : 0 < κ) (hV : 0 < V) (hp : |p| < radius κ V) :
    HasDerivAt (velocity hk hV) (jacobian κ V (velocity hk hV p))⁻¹ p := by
  have hp' : p ∈ (chart hk hV).target := abs_lt.mp hp
  exact (chart hk hV).hasDerivAt_symm hp'
    (jacobian_pos hk hV ((chart hk hV).map_target hp')).ne' (momentum_deriv hk hV _)

theorem velocity_smooth (hk : 0 < κ) (hV : 0 < V) (hp : |p| < radius κ V) :
    ContDiffAt ℝ ∞ (velocity hk hV) p := by
  have hp' : p ∈ (chart hk hV).target := abs_lt.mp hp
  exact (chart hk hV).contDiffAt_symm_deriv
    (jacobian_pos hk hV ((chart hk hV).map_target hp')).ne' hp'
    (momentum_deriv hk hV _) (momentum_smooth hk hV).contDiffAt

/-! ## Dependence on V and vector-valued fields

To cover zero velocity without differentiating the norm at zero, work
with the dimensionless squared speed s = ‖v‖²/V. On its physical interval
[0,1), the squared fraction of the allowed momentum is 27s/(2+s)³.
Extending this formula a little to the left makes 0 an interior point.
-/

def ratio (s : ℝ) := 27 * s / (2 + s) ^ 3

theorem ratio_smooth {s : ℝ} (hs : -1 ≤ s) : ContDiffAt ℝ ∞ ratio s := by
  unfold ratio
  have hn : 0 < 2 + s := by linarith
  fun_prop (disch := positivity)

theorem ratio_deriv {s : ℝ} (hs : -1 < s) :
    HasDerivAt ratio (54 * (1 - s) / (2 + s) ^ 4) s := by
  have hn : 0 < 2 + s := by linarith
  have hd := ((hasDerivAt_id' s).const_mul (27 : ℝ)).div
    (((hasDerivAt_id' s).const_add (2 : ℝ)).pow 3) (by simp; positivity)
  convert hd using 1
  · rfl
  norm_num
  field_simp
  ring

theorem ratio_strictMono : StrictMonoOn ratio (Icc (-1) 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (fun _ hs => (ratio_smooth hs.1).continuousAt.continuousWithinAt) ?_
  rw [interior_Icc]
  intro s hs
  rw [(ratio_deriv hs.1).deriv]
  have hn : 0 < 2 + s := by linarith [hs.1]
  have hp := sub_pos.mpr hs.2
  positivity

theorem ratio_image : ratio '' Ioo (-1) 1 = Ioo (-27) 1 := by
  have hc : ContinuousOn ratio (Icc (-1) 1) :=
    fun _ hs => (ratio_smooth hs.1).continuousAt.continuousWithinAt
  rw [hc.image_Ioo_of_strictMonoOn (by norm_num) ratio_strictMono]
  norm_num [ratio]

theorem ratio_bijOn : BijOn ratio (Ioo (-1) 1) (Ioo (-27) 1) := by
  refine ⟨?_, (ratio_strictMono.mono Ioo_subset_Icc_self).injOn, ratio_image.symm.subset⟩
  intro s hs
  rw [← ratio_image]
  exact mem_image_of_mem _ hs

def ratioChart : OpenPartialHomeomorph ℝ ℝ :=
  intervalChart ratio_bijOn (ratio_strictMono.mono Ioo_subset_Icc_self)
    (fun _ hs => (ratio_smooth hs.1.le).continuousAt.continuousWithinAt)

theorem ratio_inverse_smooth {q : ℝ} (hq : q ∈ Ioo (-27 : ℝ) 1) :
    ContDiffAt ℝ ∞ ratioChart.symm q := by
  have hs : ratioChart.symm q ∈ Ioo (-1 : ℝ) 1 := ratioChart.map_target hq
  have hn : 0 < 2 + ratioChart.symm q := by linarith [hs.1]
  have hp := sub_pos.mpr hs.2
  have hd : 0 < 54 * (1 - ratioChart.symm q) / (2 + ratioChart.symm q) ^ 4 := by positivity
  exact ratioChart.contDiffAt_symm_deriv hd.ne' hq (ratio_deriv hs.1) (ratio_smooth hs.1.le)

def factor (κ V s : ℝ) := (√(6 / (κ * V * (2 + s)))) ^ 3

theorem factor_pos (hk : 0 < κ) (hV : 0 < V) {s : ℝ} (hs : -1 < s) :
    0 < factor κ V s := by
  have hn : 0 < 2 + s := by linarith
  unfold factor
  positivity

theorem factor_relation (hk : 0 < κ) (hV : 0 < V) {s : ℝ} (hs : -1 < s) :
    factor κ V s ^ 2 * (V * s) = radius κ V ^ 2 * ratio s := by
  have hn : 0 < 2 + s := by linarith
  unfold factor radius ratio
  rw [← pow_mul, show 3 * 2 = 2 * 3 by decide, pow_mul, sq_sqrt (by positivity),
      div_pow _ V 2, ← pow_mul, show 3 * 2 = 2 * 3 by decide, pow_mul, sq_sqrt (by positivity)]
  field_simp
  ring

section Vector

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def speed (V : ℝ) (v : E) := ‖v‖ ^ 2 / V
def fraction (κ V : ℝ) (p : E) := ‖p‖ ^ 2 / (radius κ V) ^ 2
def momentumVec (κ V : ℝ) (v : E) := factor κ V (speed V v) • v
def velocityVec (κ V : ℝ) (p : E) :=
  (factor κ V (ratioChart.symm (fraction κ V p)))⁻¹ • p

theorem momentumVec_eq (hk : 0 < κ) (hV : 0 < V) (v : E) :
    momentumVec κ V v = scale κ V ‖v‖ ^ 3 • v := by
  have he : 6 / (κ * V * (2 + ‖v‖ ^ 2 / V)) = 3 / (κ * (V + ‖v‖ ^ 2 / 2)) := by
    field_simp
    ring
  unfold momentumVec factor speed scale rho
  rw [he]

omit [NormedSpace ℝ E] in
theorem speed_mem (hV : 0 < V) {v : E} (hv : ‖v‖ ^ 2 < V) :
    speed V v ∈ Ioo (-1 : ℝ) 1 := by
  unfold speed
  exact ⟨lt_of_lt_of_le (by norm_num) (by positivity : 0 ≤ ‖v‖ ^ 2 / V),
    (div_lt_one hV).mpr hv⟩

omit [NormedSpace ℝ E] in
theorem fraction_mem (hk : 0 < κ) (hV : 0 < V) {p : E} (hp : ‖p‖ < radius κ V) :
    fraction κ V p ∈ Ioo (-27 : ℝ) 1 := by
  have hr := radius_pos hk hV
  unfold fraction
  exact ⟨lt_of_lt_of_le (by norm_num) (by positivity : 0 ≤ ‖p‖ ^ 2 / radius κ V ^ 2),
    (div_lt_one (pow_pos hr _)).mpr (sq_lt_sq' (by linarith [norm_nonneg p]) hp)⟩

theorem fraction_momentumVec (hk : 0 < κ) (hV : 0 < V) {v : E} (hv : ‖v‖ ^ 2 < V) :
    fraction κ V (momentumVec κ V v) = ratio (speed V v) := by
  have hs := speed_mem hV hv
  have hd : V * speed V v = ‖v‖ ^ 2 := mul_div_cancel₀ _ hV.ne'
  have he := factor_relation hk hV hs.1
  rw [hd, mul_comm (radius κ V ^ 2)] at he
  unfold fraction momentumVec
  rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  exact (div_eq_iff (pow_pos (radius_pos hk hV) _).ne').mpr he

theorem momentumVec_mem (hk : 0 < κ) (hV : 0 < V) {v : E} (hv : ‖v‖ ^ 2 < V) :
    ‖momentumVec κ V v‖ < radius κ V := by
  have hr := radius_pos hk hV
  have hq : fraction κ V (momentumVec κ V v) < 1 := by
    rw [fraction_momentumVec hk hV hv]
    exact (ratio_bijOn.mapsTo (speed_mem hV hv)).2
  have h := (div_lt_one (pow_pos hr 2)).mp hq
  nlinarith

theorem velocityVec_momentumVec (hk : 0 < κ) (hV : 0 < V) {v : E} (hv : ‖v‖ ^ 2 < V) :
    velocityVec κ V (momentumVec κ V v) = v := by
  have he : ratioChart.symm (ratio (speed V v)) = speed V v :=
    ratioChart.left_inv (speed_mem hV hv)
  unfold velocityVec
  rw [fraction_momentumVec hk hV hv, he]
  exact inv_smul_smul₀ (factor_pos hk hV (speed_mem hV hv).1).ne' _

theorem speed_velocityVec (hk : 0 < κ) (hV : 0 < V) {p : E} (hp : ‖p‖ < radius κ V) :
    speed V (velocityVec κ V p) = ratioChart.symm (fraction κ V p) := by
  let s := ratioChart.symm (fraction κ V p)
  have hs : s ∈ Ioo (-1 : ℝ) 1 := ratioChart.map_target (fraction_mem hk hV hp)
  have he : ratio s = fraction κ V p := ratioChart.right_inv (fraction_mem hk hV hp)
  have h := factor_relation hk hV hs.1
  rw [he, fraction, mul_div_cancel₀ _ (pow_pos (radius_pos hk hV) _).ne'] at h
  have hf := factor_pos hk hV hs.1
  change ‖(factor κ V s)⁻¹ • p‖ ^ 2 / V = s
  rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, ← h]
  field_simp

theorem velocityVec_mem (hk : 0 < κ) (hV : 0 < V) {p : E} (hp : ‖p‖ < radius κ V) :
    ‖velocityVec κ V p‖ ^ 2 < V := by
  apply (div_lt_one hV).mp
  change speed V (velocityVec κ V p) < 1
  rw [speed_velocityVec hk hV hp]
  exact (ratioChart.map_target (fraction_mem hk hV hp)).2

theorem momentumVec_velocityVec (hk : 0 < κ) (hV : 0 < V) {p : E} (hp : ‖p‖ < radius κ V) :
    momentumVec κ V (velocityVec κ V p) = p := by
  have hs : ratioChart.symm (fraction κ V p) ∈ Ioo (-1 : ℝ) 1 :=
    ratioChart.map_target (fraction_mem hk hV hp)
  unfold momentumVec
  rw [speed_velocityVec hk hV hp]
  exact smul_inv_smul₀ (factor_pos hk hV hs.1).ne' _

theorem momentumVec_bijOn (hk : 0 < κ) (hV : 0 < V) :
    BijOn (momentumVec κ V) {v : E | ‖v‖ ^ 2 < V} {p | ‖p‖ < radius κ V} := by
  refine ⟨fun _ hv => momentumVec_mem hk hV hv, ?_, ?_⟩
  · intro u hu v hv he
    have h := congrArg (velocityVec κ V) he
    rwa [velocityVec_momentumVec hk hV hu, velocityVec_momentumVec hk hV hv] at h
  · intro p hp
    exact ⟨velocityVec κ V p, velocityVec_mem hk hV hp, momentumVec_velocityVec hk hV hp⟩

/-- The momentum ball is exactly the set giving a unique regular pair
of positive scale factor and field velocity on the H = 0 constraint. -/
theorem bounce_iff (hk : 0 < κ) (hV : 0 < V) (p : E) :
    ‖p‖ < radius κ V ↔
    ∃! z : ℝ × E, 0 < z.1 ∧ ‖z.2‖ ^ 2 < V ∧
      z.1 ^ 2 * (κ * (V + ‖z.2‖ ^ 2 / 2)) = 3 ∧ z.1 ^ 3 • z.2 = p := by
  have recover : ∀ {a : ℝ} {v : E}, 0 < a →
      a ^ 2 * (κ * (V + ‖v‖ ^ 2 / 2)) = 3 → a ^ 3 • v = p →
      a = scale κ V ‖v‖ ∧ momentumVec κ V v = p := by
    intro a v ha hc hp
    have he : a ^ 2 = 3 / (κ * rho V ‖v‖) :=
      (eq_div_iff (mul_pos hk (rho_pos hV _)).ne').mpr hc
    have hs : a = scale κ V ‖v‖ := by
      unfold scale
      rw [← he, Real.sqrt_sq ha.le]
    exact ⟨hs, by rw [momentumVec_eq hk hV, ← hs, hp]⟩
  constructor
  · intro hp
    have hv := velocityVec_mem hk hV hp
    have hm := momentumVec_velocityVec hk hV hp
    refine ⟨(scale κ V ‖velocityVec κ V p‖, velocityVec κ V p),
      ⟨scale_pos hk hV _, hv, scale_constraint hk hV _, ?_⟩, ?_⟩
    · exact (momentumVec_eq hk hV _).symm.trans hm
    · rintro ⟨a,v⟩ ⟨ha, hv', hc, hp'⟩
      obtain ⟨hs, he⟩ := recover ha hc hp'
      have hu : v = velocityVec κ V p := (momentumVec_bijOn hk hV).injOn hv' hv (he.trans hm.symm)
      change a = scale κ V ‖v‖ at hs
      rw [hs, hu]
  · rintro ⟨⟨a,v⟩, ⟨ha, hv, hc, hp'⟩, _⟩
    rw [← (recover ha hc hp').2]
    exact momentumVec_mem hk hV hv

end Vector

section Smooth

variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {k U s : X → ℝ} {u : X → E} {x : X}

theorem factor_smooth (hk : 0 < k x) (hV : 0 < U x) (hs : -1 < s x)
    (dk : ContDiffAt ℝ ∞ k x) (dU : ContDiffAt ℝ ∞ U x) (ds : ContDiffAt ℝ ∞ s x) :
    ContDiffAt ℝ ∞ (fun y => factor (k y) (U y) (s y)) x := by
  have hn : 0 < 2 + s x := by linarith
  unfold factor
  fun_prop (disch := positivity)

theorem radius_smooth (hk : 0 < k x) (hV : 0 < U x)
    (dk : ContDiffAt ℝ ∞ k x) (dU : ContDiffAt ℝ ∞ U x) :
    ContDiffAt ℝ ∞ (fun y => radius (k y) (U y)) x := by
  unfold radius
  fun_prop (disch := positivity)

/-- Joint smoothness in the coupling, potential value and vector, including u = 0. -/
theorem momentumVec_smooth (hk : 0 < k x) (hV : 0 < U x)
    (dk : ContDiffAt ℝ ∞ k x) (dU : ContDiffAt ℝ ∞ U x) (du : ContDiffAt ℝ ∞ u x) :
    ContDiffAt ℝ ∞ (fun y => momentumVec (k y) (U y) (u y)) x := by
  have ds : ContDiffAt ℝ ∞ (fun y => speed (U y) (u y)) x :=
    (du.norm_sq ℝ).div dU hV.ne'
  have hs : -1 < speed (U x) (u x) :=
    lt_of_lt_of_le (by norm_num) (by unfold speed; positivity : 0 ≤ speed (U x) (u x))
  exact (factor_smooth hk hV hs dk dU ds).smul du

/-- The inverse is jointly smooth on the regular domain, including zero momentum. -/
theorem velocityVec_smooth (hk : 0 < k x) (hV : 0 < U x) (hp : ‖u x‖ < radius (k x) (U x))
    (dk : ContDiffAt ℝ ∞ k x) (dU : ContDiffAt ℝ ∞ U x) (du : ContDiffAt ℝ ∞ u x) :
    ContDiffAt ℝ ∞ (fun y => velocityVec (k y) (U y) (u y)) x := by
  have dq : ContDiffAt ℝ ∞ (fun y => fraction (k y) (U y) (u y)) x :=
    (du.norm_sq ℝ).div ((radius_smooth hk hV dk dU).pow 2) (pow_pos (radius_pos hk hV) _).ne'
  have hq := fraction_mem hk hV hp
  have hs : ratioChart.symm (fraction (k x) (U x) (u x)) ∈ Ioo (-1 : ℝ) 1 :=
    ratioChart.map_target hq
  have ds := (ratio_inverse_smooth hq).comp x dq
  exact ((factor_smooth hk hV hs.1 dk dU ds).inv (factor_pos hk hV hs.1).ne').smul du

end Smooth

end PC6472.Momentum
