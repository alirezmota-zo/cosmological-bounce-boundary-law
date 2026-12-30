import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.SeriesBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Closed Einstein–scalar matching

A field on the circle is represented by a real lift. None of the local arguments
need periodicity. The state is ordered as scale factor, field, velocity, Hubble
rate. The vector field is smooth through H = 0. The constraint is imposed once.
-/
noncomputable section

namespace PC6472.Matching

open Set Filter Topology

abbrev State := ℝ × ℝ × ℝ × ℝ
abbrev a (x : State) := x.1
abbrev φ (x : State) := x.2.1
abbrev v (x : State) := x.2.2.1
abbrev H (x : State) := x.2.2.2

def rho (V : ℝ → ℝ) (x : State) := V (φ x) + v x ^ 2 / 2

def curvature (κ : ℝ) (V : ℝ → ℝ) (x : State) :=
  a x ^ 2 * (κ * rho V x / 3 - H x ^ 2)

def field (κ : ℝ) (V : ℝ → ℝ) (x : State) : State :=
  (a x * H x, v x, -3 * H x * v x - deriv V (φ x),
   κ * (V (φ x) - v x ^ 2) / 3 - H x ^ 2)

def Solves (κ : ℝ) (V : ℝ → ℝ) (x : ℝ → State) (t : ℝ) : Prop :=
  HasDerivAt x (field κ V (x t)) t

variable {κ : ℝ} {V : ℝ → ℝ} {x y : ℝ → State} {s : Set ℝ} {t u : ℝ}

theorem field_C1 (κ : ℝ) (hV : ContDiff ℝ 2 V) : ContDiff ℝ 1 (field κ V) := by
  have ha : ContDiff ℝ 1 a := contDiff_fst
  have hp : ContDiff ℝ 1 φ := contDiff_fst.comp contDiff_snd
  have hv : ContDiff ℝ 1 v := contDiff_fst.comp (contDiff_snd.comp contDiff_snd)
  have hH : ContDiff ℝ 1 H := contDiff_snd.comp (contDiff_snd.comp contDiff_snd)
  have hG : ContDiff ℝ 1 (deriv V) := ContDiff.deriv' (n := 1) hV
  have hP : ContDiff ℝ 1 V := hV.of_le (by norm_num)
  exact (ha.mul hH).prodMk (hv.prodMk
    ((((contDiff_const.mul hH).mul hv).sub (hG.comp hp)).prodMk
     (((contDiff_const.mul ((hP.comp hp).sub (hv.pow 2))).div_const 3).sub (hH.pow 2))))

/-- Two-sided existence in cosmic time for arbitrary lifted initial data. -/
theorem local_existence (κ : ℝ) (hV : ContDiff ℝ 2 V) (b : State) (t : ℝ) :
    ∃ x : ℝ → State, x t = b ∧ ∃ ε > (0 : ℝ),
      ∀ u ∈ Ioo (t - ε) (t + ε), Solves κ V x u :=
  ((field_C1 κ hV).contDiffAt (x := b)).exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ t

/-- Equality of germs, including when the specified time is a zero of H. -/
theorem local_uniqueness (hV : ContDiff ℝ 2 V)
    (hx : ∀ᶠ u in 𝓝 t, Solves κ V x u) (hy : ∀ᶠ u in 𝓝 t, Solves κ V y u)
    (he : x t = y t) : x =ᶠ[𝓝 t] y := by
  obtain ⟨K, D, hD, hL⟩ := (field_C1 κ hV).locallyLipschitz (x t)
  have hxt : HasDerivAt x (field κ V (x t)) t := hx.self_of_nhds
  have hyt : HasDerivAt y (field κ V (y t)) t := hy.self_of_nhds
  exact ODE_solution_unique_of_eventually (v := fun _ => field κ V) (s := fun _ => D)
    (Eventually.of_forall fun _ => hL)
    (hx.and (hxt.continuousAt.preimage_mem_nhds hD))
    (hy.and (hyt.continuousAt.preimage_mem_nhds (he ▸ hD))) he

theorem Solves.scale (h : Solves κ V x t) :
    HasDerivAt (a ∘ x) (a (x t) * H (x t)) t :=
  hasFDerivAt_fst.comp_hasDerivAt t h

theorem Solves.angle (h : Solves κ V x t) :
    HasDerivAt (φ ∘ x) (v (x t)) t :=
  hasFDerivAt_fst.comp_hasDerivAt t (hasFDerivAt_snd.comp_hasDerivAt t h)

theorem Solves.velocity (h : Solves κ V x t) :
    HasDerivAt (v ∘ x) (-3 * H (x t) * v (x t) - deriv V (φ (x t))) t :=
  hasFDerivAt_fst.comp_hasDerivAt t
    (hasFDerivAt_snd.comp_hasDerivAt t (hasFDerivAt_snd.comp_hasDerivAt t h))

theorem Solves.hubble (h : Solves κ V x t) :
    HasDerivAt (H ∘ x) (κ * (V (φ (x t)) - v (x t) ^ 2) / 3 - H (x t) ^ 2) t :=
  hasFDerivAt_snd.comp_hasDerivAt t
    (hasFDerivAt_snd.comp_hasDerivAt t (hasFDerivAt_snd.comp_hasDerivAt t h))

theorem Solves.energy (h : Solves κ V x t) (hV : Differentiable ℝ V) :
    HasDerivAt (rho V ∘ x) (-3 * H (x t) * v (x t) ^ 2) t := by
  have hd := ((hV ((φ ∘ x) t)).hasDerivAt.comp t h.angle).fun_add
    ((h.velocity.fun_pow 2).div_const 2)
  apply hd.congr_deriv
  simp only [Function.comp_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  ring

theorem Solves.curvature_deriv (h : Solves κ V x t) (hV : Differentiable ℝ V) :
    HasDerivAt (curvature κ V ∘ x) 0 t := by
  have hd := (h.scale.fun_pow 2).fun_mul
    ((((h.energy hV).const_mul κ).div_const 3).fun_sub (h.hubble.fun_pow 2))
  apply hd.congr_deriv
  simp only [Function.comp_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one, rho]
  ring

/-- Propagation works in both time directions on any convex time set. -/
theorem constraint (hs : Convex ℝ s) (hV : Differentiable ℝ V)
    (hx : ∀ z ∈ s, Solves κ V x z) (ht : t ∈ s) (hu : u ∈ s)
    (hc : curvature κ V (x t) = 1) : curvature κ V (x u) = 1 := by
  have hd : ∀ z ∈ s, HasDerivAt (curvature κ V ∘ x) 0 z :=
    fun z hz => (hx z hz).curvature_deriv hV
  have hdiff : DifferentiableOn ℝ (curvature κ V ∘ x) s :=
    fun z hz => (hd z hz).differentiableAt.differentiableWithinAt
  have hc' : ∀ z ∈ s, fderivWithin ℝ (curvature κ V ∘ x) s z = 0 := by
    intro z hz
    by_cases hun : UniqueDiffWithinAt ℝ s z
    · rw [(hd z hz).hasFDerivAt.hasFDerivWithinAt.fderivWithin hun]
      simp
    · exact fderivWithin_zero_of_not_uniqueDiffWithinAt hun
  exact (hs.is_const_of_fderivWithin_eq_zero hdiff hc' hu ht).trans hc

/-- The signs follow from the derivative limit without solving for H as a root. -/
theorem Solves.bounce_signs (h : Solves κ V x t) (hk : 0 < κ)
    (hz : H (x t) = 0) (hb : v (x t) ^ 2 < V (φ (x t))) :
    (∀ᶠ z in 𝓝[<] t, H (x z) < 0) ∧ (∀ᶠ z in 𝓝[>] t, 0 < H (x z)) := by
  have hp : 0 < κ * (V (φ (x t)) - v (x t) ^ 2) / 3 - H (x t) ^ 2 := by
    rw [hz, zero_pow (by decide : 2 ≠ 0), sub_zero]
    exact div_pos (mul_pos hk (sub_pos.mpr hb)) (by norm_num)
  have hs := h.hubble.tendsto_slope.eventually (eventually_gt_nhds hp)
  constructor
  · filter_upwards [hs.filter_mono (nhdsLT_le_nhdsNE t), self_mem_nhdsWithin] with z hs hz'
    rw [slope_def_field, Function.comp_apply, Function.comp_apply, hz, sub_zero] at hs
    have hm := (lt_div_iff_of_neg (sub_neg.mpr (show z < t from hz'))).mp hs
    simpa using hm
  · filter_upwards [hs.filter_mono (nhdsGT_le_nhdsNE t), self_mem_nhdsWithin] with z hs hz'
    rw [slope_def_field, Function.comp_apply, Function.comp_apply, hz, sub_zero] at hs
    exact (div_pos_iff_of_pos_right (sub_pos.mpr (show t < z from hz'))).mp hs

theorem Solves.reflected (h : Solves κ V x (-t)) :
    Solves κ V (fun z => (a (x (-z)), φ (x (-z)), -v (x (-z)), -H (x (-z)))) t := by
  have hn := (hasDerivAt_id' t).fun_neg
  have ha := (h.scale.comp t hn).congr_deriv
    (show a (x (-t)) * H (x (-t)) * -1 = a (x (-t)) * -H (x (-t)) by ring)
  have hp := (h.angle.comp t hn).congr_deriv (show v (x (-t)) * -1 = -v (x (-t)) by ring)
  have hv := (h.velocity.comp t hn).fun_neg.congr_deriv
    (show -((-3 * H (x (-t)) * v (x (-t)) - deriv V (φ (x (-t)))) * -1) =
      -3 * -H (x (-t)) * -v (x (-t)) - deriv V (φ (x (-t))) by ring)
  have hH := (h.hubble.comp t hn).fun_neg.congr_deriv
    (show -((κ * (V (φ (x (-t))) - v (x (-t)) ^ 2) / 3 - H (x (-t)) ^ 2) * -1) =
      κ * (V (φ (x (-t))) - (-v (x (-t))) ^ 2) / 3 - (-H (x (-t))) ^ 2 by ring)
  exact ha.prodMk (hp.prodMk (hv.prodMk hH))

/-- A regular datum gives a unique local solution germ on the constraint
surface, with positive scale and the indicated change of sign. -/
theorem marked_matching (hV : ContDiff ℝ 2 V) (hk : 0 < κ)
    (b : State) (ha : 0 < a b) (hc : curvature κ V b = 1)
    (hz : H b = 0) (hb : v b ^ 2 < V (φ b)) :
    ∃ x : ℝ → State, x 0 = b ∧
      (∀ᶠ t in 𝓝 0, Solves κ V x t ∧ curvature κ V (x t) = 1 ∧ 0 < a (x t)) ∧
      (∀ᶠ t in 𝓝[<] 0, H (x t) < 0) ∧ (∀ᶠ t in 𝓝[>] 0, 0 < H (x t)) ∧
      ∀ y : ℝ → State, y 0 = b → (∀ᶠ t in 𝓝 0, Solves κ V y t) → x =ᶠ[𝓝 0] y := by
  obtain ⟨x, hx, ε, hε, hd⟩ := local_existence κ hV b 0
  have hl : (0 : ℝ) - ε < 0 := by linarith
  have hr : (0 : ℝ) < 0 + ε := by linarith
  have hm : (0 : ℝ) ∈ Ioo (0 - ε) (0 + ε) := ⟨hl, hr⟩
  have h0 := hd 0 hm
  have he : ∀ᶠ t in 𝓝 0, Solves κ V x t :=
    mem_of_superset (Ioo_mem_nhds hl hr) (fun _ ht => hd _ ht)
  have hsign := h0.bounce_signs hk (by rwa [hx]) (by rwa [hx])
  refine ⟨x, hx, ?_, hsign.1, hsign.2, fun y hy hy' =>
    local_uniqueness hV he hy' (hx.trans hy.symm)⟩
  have hp : ∀ᶠ t in 𝓝 0, 0 < a (x t) :=
    h0.scale.continuousAt.tendsto.eventually (eventually_gt_nhds (show 0 < (a ∘ x) 0 by
      simpa only [Function.comp_apply, hx] using ha))
  filter_upwards [Ioo_mem_nhds hl hr, hp] with t ht hat
  exact ⟨hd t ht, constraint (convex_Ioo _ _) (hV.differentiable (by norm_num))
    hd hm ht (by rwa [hx]), hat⟩

/-- Dissipation along a non-contracting segment. -/
theorem energy_antitone (hs : Convex ℝ s) (hV : Differentiable ℝ V)
    (hx : ∀ z ∈ s, Solves κ V x z) (he : ∀ z ∈ s, 0 ≤ H (x z)) :
    AntitoneOn (rho V ∘ x) s := by
  apply antitoneOn_of_deriv_nonpos hs
  · exact fun z hz => ((hx z hz).energy hV).continuousAt.continuousWithinAt
  · exact fun z hz =>
      ((hx z (interior_subset hz)).energy hV).differentiableAt.differentiableWithinAt
  · intro z hz
    rw [((hx z (interior_subset hz)).energy hV).deriv]
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (he z (interior_subset hz))) (sq_nonneg _)

def weighted (V : ℝ → ℝ) (x : State) := a x ^ 6 * rho V x

theorem Solves.weighted_deriv (h : Solves κ V x t) (hV : Differentiable ℝ V) :
    HasDerivAt (weighted V ∘ x) (6 * a (x t) ^ 6 * H (x t) * V (φ (x t))) t := by
  apply ((h.scale.fun_pow 6).fun_mul (h.energy hV)).congr_deriv
  simp only [Function.comp_apply, Nat.cast_ofNat, Nat.reduceSub, rho]
  ring

theorem weighted_monotone (hs : Convex ℝ s) (hV : Differentiable ℝ V)
    (hx : ∀ z ∈ s, Solves κ V x z) (he : ∀ z ∈ s, 0 ≤ H (x z))
    (hP : ∀ z ∈ s, 0 ≤ V (φ (x z))) :
    MonotoneOn (weighted V ∘ x) s := by
  apply monotoneOn_of_deriv_nonneg hs
  · exact fun z hz => ((hx z hz).weighted_deriv hV).continuousAt.continuousWithinAt
  · exact fun z hz =>
      ((hx z (interior_subset hz)).weighted_deriv hV).differentiableAt.differentiableWithinAt
  · intro z hz
    rw [((hx z (interior_subset hz)).weighted_deriv hV).deriv]
    exact mul_nonneg (mul_nonneg (by positivity) (he z (interior_subset hz)))
      (hP z (interior_subset hz))

/-- Cubing avoids all fractional powers. -/
theorem threshold_bound (b : State) {m : ℝ} (hm : 0 < m)
    (hk : 0 < κ) (hP : m ≤ V (φ b)) :
    κ ^ 3 * m ^ 2 * weighted V b ≤ (κ * rho V b * a b ^ 2) ^ 3 := by
  have hr : m ≤ rho V b := hP.trans (le_add_of_nonneg_right (by positivity))
  have hp := hm.trans_le hr
  calc
    _ = m ^ 2 * (κ ^ 3 * a b ^ 6 * rho V b) := by unfold weighted; ring
    _ ≤ rho V b ^ 2 * (κ ^ 3 * a b ^ 6 * rho V b) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hm.le hr 2) (by positivity)
    _ = _ := by ring

/-- Any classical solution above the strict threshold stays expanding for
its entire future interval of definition. No assumption of future expansion. -/
theorem survival {m : ℝ} (hV : Differentiable ℝ V) (hk : 0 < κ) (hm : 0 < m)
    (hP : ∀ q, m ≤ V q) (htu : t ≤ u) (hx : ∀ z ∈ Icc t u, Solves κ V x z)
    (hc : curvature κ V (x t) = 1) (he : 0 < H (x t))
    (hb : 27 < κ ^ 3 * m ^ 2 * weighted V (x t)) : 0 < H (x u) := by
  have hcont : ContinuousOn (H ∘ x) (Icc t u) :=
    fun z hz => (hx z hz).hubble.continuousAt.continuousWithinAt
  by_contra! hbad
  let Z := Icc t u ∩ (H ∘ x) ⁻¹' {0}
  have hcompact : IsCompact Z := isCompact_Icc.of_isClosed_subset
    (hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  obtain ⟨z, hz, heq⟩ := intermediate_value_Icc' htu hcont
    (show (0 : ℝ) ∈ Icc ((H ∘ x) u) ((H ∘ x) t) from ⟨hbad, he.le⟩)
  obtain ⟨r, hr, hfirst⟩ := hcompact.exists_isLeast ⟨z, hz, heq⟩
  have hsub : Icc t r ⊆ Icc t u := Icc_subset_Icc le_rfl hr.1.2
  have hpos : ∀ z ∈ Icc t r, 0 ≤ H (x z) := by
    intro w hw
    by_contra! hneg
    have hsub' : Icc t w ⊆ Icc t u := Icc_subset_Icc le_rfl (hsub hw).2
    obtain ⟨z', hz', heq'⟩ := intermediate_value_Icc' hw.1 (hcont.mono hsub')
      (show (0 : ℝ) ∈ Icc ((H ∘ x) w) ((H ∘ x) t) from ⟨hneg.le, he.le⟩)
    have hrz := hfirst (show z' ∈ Z from ⟨hsub' hz', heq'⟩)
    have hzw := le_antisymm hz'.2 (hw.2.trans hrz)
    exact hneg.ne (hzw ▸ (show H (x z') = 0 from heq'))
  have hmon := weighted_monotone (convex_Icc t r) hV (fun z h => hx z (hsub h)) hpos
    (fun _ _ => hm.le.trans (hP _))
  have hincr := hmon (left_mem_Icc.mpr hr.1.1) (right_mem_Icc.mpr hr.1.1) hr.1.1
  have hlt := hb.trans_le (mul_le_mul_of_nonneg_left hincr (by positivity))
  have hsup := hlt.trans_le (threshold_bound (x r) hm hk (hP _))
  have hc' := constraint (convex_Icc _ _) hV hx (left_mem_Icc.mpr htu) hr.1 hc
  unfold curvature at hc'
  rw [show H (x r) = 0 from hr.2, zero_pow (by decide : 2 ≠ 0), sub_zero] at hc'
  have hh : κ * rho V (x r) * a (x r) ^ 2 = 3 := by linarith only [hc']
  rw [hh] at hsup
  norm_num at hsup

theorem scale_positive (hV : Differentiable ℝ V) (htu : t ≤ u)
    (hx : ∀ z ∈ Icc t u, Solves κ V x z) (hc : curvature κ V (x t) = 1)
    (ha : 0 < a (x t)) : 0 < a (x u) := by
  have hcont : ContinuousOn (a ∘ x) (Icc t u) :=
    fun z hz => (hx z hz).scale.continuousAt.continuousWithinAt
  by_contra! hbad
  obtain ⟨z, hz, heq⟩ := intermediate_value_Icc' htu hcont
    (show (0 : ℝ) ∈ Icc ((a ∘ x) u) ((a ∘ x) t) from ⟨hbad, ha.le⟩)
  have hcz := constraint (convex_Icc _ _) hV hx (left_mem_Icc.mpr htu) hz hc
  simp [curvature, show a (x z) = 0 from heq] at hcz

theorem growth_margin {m d : ℝ} (hV : Differentiable ℝ V) (hk : 0 < κ) (hm : 0 < m)
    (hP : ∀ q, m ≤ V q) (htu : t ≤ u) (hx : ∀ z ∈ Icc t u, Solves κ V x z)
    (hc : curvature κ V (x t) = 1) (ha : 0 < a (x t)) (he : 0 < H (x t))
    (hd : 0 < d) (hb : (3 * (1 + d ^ 2)) ^ 3 < κ ^ 3 * m ^ 2 * weighted V (x t)) :
    d < a (x u) * H (x u) := by
  have hb' : 27 < κ ^ 3 * m ^ 2 * weighted V (x t) := by
    refine lt_trans ?_ hb
    calc
      (27 : ℝ) = 3 ^ 3 := by norm_num
      _ < (3 * (1 + d ^ 2)) ^ 3 :=
        (pow_lt_pow_iff_left₀ (by norm_num) (by positivity) (by decide : 3 ≠ 0)).mpr
          (by nlinarith [sq_pos_of_pos hd])
  have hpos : ∀ z ∈ Icc t u, 0 < H (x z) := fun z hz =>
    survival hV hk hm hP hz.1 (fun w hw => hx w ⟨hw.1, hw.2.trans hz.2⟩) hc he hb'
  have hmon := weighted_monotone (convex_Icc _ _) hV hx
    (fun z hz => (hpos z hz).le) (fun _ _ => hm.le.trans (hP _))
  have hincr := hmon (left_mem_Icc.mpr htu) (right_mem_Icc.mpr htu) htu
  have hlt := hb.trans_le (mul_le_mul_of_nonneg_left hincr (by positivity))
  have hsup := hlt.trans_le (threshold_bound (x u) hm hk (hP _))
  have hc' := constraint (convex_Icc _ _) hV hx (left_mem_Icc.mpr htu) (right_mem_Icc.mpr htu) hc
  have ha' := scale_positive hV htu hx hc ha
  have hH' := hpos u (right_mem_Icc.mpr htu)
  have hr : 0 < rho V (x u) := (hm.trans_le (hP _)).trans_le
    (le_add_of_nonneg_right (by positivity))
  have hu := (pow_lt_pow_iff_left₀ (by positivity) (by positivity)
    (by decide : 3 ≠ 0)).mp hsup
  apply (pow_lt_pow_iff_left₀ hd.le (mul_pos ha' hH').le (by decide : 2 ≠ 0)).mp
  unfold curvature at hc'
  linarith only [hc', hu]

/-- If the solution exists on the future ray, the survival condition forces
a to diverge. Future existence itself is not a hypothesis of 'survival'. -/
theorem scale_tendsto {m : ℝ} (hV : Differentiable ℝ V) (hk : 0 < κ) (hm : 0 < m)
    (hP : ∀ q, m ≤ V q) (hx : ∀ z ∈ Ici t, Solves κ V x z)
    (hc : curvature κ V (x t) = 1) (ha : 0 < a (x t)) (he : 0 < H (x t))
    (hb : 27 < κ ^ 3 * m ^ 2 * weighted V (x t)) : Tendsto (a ∘ x) atTop atTop := by
  have hcont : ContinuousAt (fun d : ℝ => (3 * (1 + d ^ 2)) ^ 3) 0 := by fun_prop
  have hsmall : ∀ᶠ d in 𝓝 (0 : ℝ), (3 * (1 + d ^ 2)) ^ 3 < κ ^ 3 * m ^ 2 * weighted V (x t) :=
    hcont.eventually_lt continuousAt_const (by norm_num; exact hb)
  obtain ⟨d, hd, hd'⟩ := ((hsmall.filter_mono (nhdsWithin_le_nhds (s := Ioi 0))).and
    eventually_mem_nhdsWithin).exists
  have hdp : 0 < d := hd'
  have low : ∀ z ∈ interior (Ici t), d ≤ deriv (a ∘ x) z := by
    intro z hz
    have ht : t ≤ z := interior_subset hz
    rw [(hx z ht).scale.deriv]
    exact (growth_margin hV hk hm hP ht (fun w hw => hx w hw.1) hc ha he hdp hd).le
  have hbound := (convex_Ici t).mul_sub_le_image_sub_of_le_deriv
    (fun z hz => (hx z hz).scale.continuousAt.continuousWithinAt)
    (fun z hz => (hx z (interior_subset hz)).scale.differentiableAt.differentiableWithinAt)
    low t (mem_Ici.mpr le_rfl)
  refine tendsto_atTop_mono' atTop (f₁ := fun z => a (x t) + d * (z + -t)) ?_ ?_
  · filter_upwards [eventually_ge_atTop t] with z hz
    change a (x t) + d * (z + -t) ≤ a (x z)
    have hu : d * (z - t) ≤ a (x z) - a (x t) := hbound z hz hz
    linarith only [hu]
  · exact tendsto_atTop_add_const_left atTop _
      ((tendsto_atTop_add_const_right atTop _ tendsto_id).const_mul_atTop hdp)

/-- Squared Friedmann estimate used in the rolling bound. -/
theorem expansion_le (b : State) (hc : curvature κ V b = 1) :
    3 * H b ^ 2 ≤ κ * rho V b := by
  by_contra! hneg
  have hle := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (a b))
    (show κ * rho V b / 3 - H b ^ 2 ≤ 0 by linarith)
  exact one_pos.not_ge (hc ▸ (show curvature κ V b ≤ 0 from hle))

theorem dissipation_bound (b : State) (hk : 0 < κ) (hP : 0 ≤ V (φ b))
    (hc : curvature κ V b = 1) :
    3 * H b * v b ≤ Real.sqrt (6 * κ) * rho V b := by
  have hr : 0 ≤ rho V b := by unfold rho; positivity
  have hv : v b ^ 2 ≤ 2 * rho V b := by unfold rho; linarith
  have hsq : (3 * H b * v b) ^ 2 ≤ (Real.sqrt (6 * κ) * rho V b) ^ 2 := by
    calc
      _ = 3 * ((3 * H b ^ 2) * v b ^ 2) := by ring
      _ ≤ 3 * ((κ * rho V b) * (2 * rho V b)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul (expansion_le b hc) hv
          (sq_nonneg _) (by positivity)) (by norm_num)
      _ = _ := by rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
  by_contra! h
  have h0 : 0 ≤ Real.sqrt (6 * κ) * rho V b := by positivity
  exact hsq.not_gt ((pow_lt_pow_iff_left₀ h0 (h0.trans h.le) (by decide : 2 ≠ 0)).mpr h)

/-- Integrated lower bound along a right-moving scalar segment. -/
theorem rolling_bound (hV : Differentiable ℝ V) (hk : 0 < κ) (hP : ∀ q, 0 ≤ V q)
    (htu : t ≤ u) (hx : ∀ z ∈ Icc t u, Solves κ V x z)
    (hc : curvature κ V (x t) = 1) (hv : ∀ z ∈ Icc t u, 0 ≤ v (x z)) :
    V (φ (x t)) ≤ rho V (x u) * Real.exp (Real.sqrt (6 * κ) * (φ (x u) - φ (x t))) := by
  let C := Real.sqrt (6 * κ)
  let w := fun z => rho V (x z) * Real.exp (C * (φ (x z) - φ (x t)))
  have hd : ∀ z ∈ Icc t u, HasDerivAt w
      (Real.exp (C * (φ (x z) - φ (x t))) * v (x z) *
        (C * rho V (x z) - 3 * H (x z) * v (x z))) z := by
    intro z hz
    have h := hx z hz
    apply ((h.energy hV).fun_mul ((h.angle.sub_const (φ (x t))).const_mul C).exp).congr_deriv
    simp only [Function.comp_apply]
    ring
  have hmon : MonotoneOn w (Icc t u) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact fun z hz => (hd z hz).continuousAt.continuousWithinAt
    · exact fun z hz => (hd z (interior_subset hz)).differentiableAt.differentiableWithinAt
    · intro z hz
      have hhz := interior_subset hz
      rw [(hd z hhz).deriv]
      exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (hv z hhz)) (sub_nonneg.mpr
        (dissipation_bound (x z) hk (hP _) (constraint (convex_Icc _ _) hV hx
          (left_mem_Icc.mpr htu) hhz hc)))
  have hwu := hmon (left_mem_Icc.mpr htu) (right_mem_Icc.mpr htu) htu
  have hwt : w t = rho V (x t) := by simp [w]
  rw [hwt] at hwu
  exact (le_add_of_nonneg_right (show 0 ≤ v (x t) ^ 2 / 2 by positivity)).trans hwu

/-- The first zero of a positive continuous function occurs after a wholly
positive interval, whenever a non-positive value is attained. -/
private theorem first_zero {f : ℝ → ℝ} (htu : t ≤ u) (hf : ContinuousOn f (Icc t u))
    (ht : 0 < f t) (hu : f u ≤ 0) :
    ∃ r ∈ Ioc t u, f r = 0 ∧ ∀ z ∈ Ico t r, 0 < f z := by
  let Z := Icc t u ∩ f ⁻¹' {0}
  have hcompact : IsCompact Z := isCompact_Icc.of_isClosed_subset
    (hf.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  obtain ⟨z, hz, heq⟩ := intermediate_value_Icc' htu hf (show (0 : ℝ) ∈ Icc (f u) (f t)
    from ⟨hu, ht.le⟩)
  obtain ⟨r, hr, hfirst⟩ := hcompact.exists_isLeast ⟨z, hz, heq⟩
  have he : f r = 0 := hr.2
  refine ⟨r, ⟨lt_of_le_of_ne hr.1.1 (fun h => ht.ne' (h.symm ▸ he)), hr.1.2⟩, he, ?_⟩
  intro w hw
  by_contra! hneg
  have hsub : Icc t w ⊆ Icc t u := Icc_subset_Icc le_rfl (hw.2.le.trans hr.1.2)
  obtain ⟨z', hz', heq'⟩ := intermediate_value_Icc' hw.1 (hf.mono hsub)
    (show (0 : ℝ) ∈ Icc (f w) (f t) from ⟨hneg, ht.le⟩)
  have hrz := hfirst (show z' ∈ Z from ⟨hsub hz', heq'⟩)
  exact hw.2.not_ge (hrz.trans hz'.2)

theorem angle_monotone (hs : Convex ℝ s) (hx : ∀ z ∈ s, Solves κ V x z)
    (hv : ∀ z ∈ s, 0 ≤ v (x z)) : MonotoneOn (φ ∘ x) s := by
  apply monotoneOn_of_deriv_nonneg hs
  · exact fun z hz => (hx z hz).angle.continuousAt.continuousWithinAt
  · exact fun z hz => (hx z (interior_subset hz)).angle.differentiableAt.differentiableWithinAt
  · intro z hz
    rw [(hx z (interior_subset hz)).angle.deriv]
    exact hv _ (interior_subset hz)

/-- A positive velocity cannot turn before the end of a downhill arc. -/
theorem no_turn {q : ℝ} (htu : t ≤ u) (hx : ∀ z ∈ Icc t u, Solves κ V x z)
    (hv : 0 < v (x t)) (hg : ∀ p ∈ Ico (φ (x t)) q, deriv V p < 0)
    (hq : ∀ z ∈ Icc t u, φ (x z) < q) : 0 < v (x u) := by
  by_contra! hbad
  have hcont : ContinuousOn (v ∘ x) (Icc t u) :=
    fun z hz => (hx z hz).velocity.continuousAt.continuousWithinAt
  obtain ⟨r, hr, heq, hpos⟩ := first_zero htu hcont hv hbad
  have hsub : Icc t r ⊆ Icc t u := Icc_subset_Icc le_rfl hr.2
  have hvz : ∀ z ∈ Icc t r, 0 ≤ v (x z) := by
    intro z hz
    rcases hz.2.eq_or_lt with h | h
    · subst z
      exact ge_of_eq heq
    · exact (hpos z ⟨hz.1, h⟩).le
  have hmon := angle_monotone (convex_Icc t r) (fun z hz => hx z (hsub hz)) hvz
  have htr : φ (x t) ≤ φ (x r) :=
    hmon (left_mem_Icc.mpr hr.1.le) (right_mem_Icc.mpr hr.1.le) hr.1.le
  have hi : r ∈ Icc t u := ⟨hr.1.le, hr.2⟩
  have hneg := hg _ ⟨htr, hq r hi⟩
  have hp : 0 < -3 * H (x r) * v (x r) - deriv V (φ (x r)) := by
    rw [show v (x r) = 0 from heq, mul_zero]
    linarith
  have hs := (hx r hi).velocity.tendsto_slope.eventually (eventually_gt_nhds hp)
  obtain ⟨z, hz, ht, hzr⟩ := ((hs.filter_mono (nhdsLT_le_nhdsNE r)).and
    (((eventually_gt_nhds hr.1).filter_mono nhdsWithin_le_nhds).and
      eventually_mem_nhdsWithin)).exists
  rw [slope_def_field, heq, sub_zero] at hz
  have hn := (lt_div_iff_of_neg (sub_neg.mpr (show z < r from hzr))).mp hz
  rw [zero_mul] at hn
  exact (hpos z ⟨ht.le, hzr⟩).not_ge hn.le

/-- A compact downhill arc. The constant e is a lower energy bound from
'rolling_bound'. At a critical right endpoint it must exceed the potential. -/
theorem reaches {q e : ℝ} (hV : ContDiff ℝ 2 V) (hk : 0 < κ) (hP : ∀ p, 0 ≤ V p)
    (hx : ∀ z ∈ Ici t, Solves κ V x z) (hc : curvature κ V (x t) = 1)
    (hH : ∀ z ∈ Ici t, 0 ≤ H (x z)) (hv : 0 < v (x t)) (hq : φ (x t) < q)
    (hg : ∀ p ∈ Ico (φ (x t)) q, deriv V p < 0)
    (hend : deriv V q < 0 ∨ (deriv V q = 0 ∧ V q < e))
    (he : 0 ≤ e) (hdrop : e * Real.exp (Real.sqrt (6 * κ) * (q - φ (x t))) ≤ V (φ (x t))) :
    ∃ r > t, φ (x r) = q ∧ (∀ z ∈ Ico t r, 0 < v (x z)) ∧ 0 < v (x r) ∧ e ≤ rho V (x r) := by
  have hd : Differentiable ℝ V := hV.differentiable (by norm_num)
  have hct : Continuous (deriv V) := (ContDiff.deriv' (n := 1) hV).continuous
  have hbound : ∀ z ≥ t, φ (x z) ≤ q → (∀ w ∈ Icc t z, 0 ≤ v (x w)) → e ≤ rho V (x z) := by
    intro z hz hφ hvz
    have hb := rolling_bound hd hk hP hz (fun w hw => hx w hw.1) hc hvz
    have hr := (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (sub_le_sub hφ (le_refl (φ (x t)))) (Real.sqrt_nonneg (6*κ)))) he)
    exact le_of_mul_le_mul_right ((hr.trans hdrop).trans hb) (Real.exp_pos _)
  have hreach : ∃ u ≥ t, q ≤ φ (x u) := by
    by_contra! hmiss
    have hvz : ∀ z ∈ Ici t, 0 < v (x z) := fun z hz =>
      no_turn (mem_Ici.mp hz) (fun w hw => hx w hw.1) hv hg (fun w hw => hmiss w hw.1)
    have hti : t ∈ Ici t := mem_Ici.mpr le_rfl
    have hmon := angle_monotone (convex_Ici t) hx (fun z hz => (hvz z hz).le)
    have henergy := energy_antitone (convex_Ici t) hd hx hH
    let G := fun p => -deriv V p + Real.sqrt (2 * (e - V p))
    have hG : Continuous G :=
      hct.neg.add (Real.continuous_sqrt.comp
        (continuous_const.mul (continuous_const.sub hV.continuous)))
    obtain ⟨p, hp, hpmin⟩ := isCompact_Icc.exists_isMinOn
      (nonempty_Icc.mpr hq.le) hG.continuousOn
    have hδ : 0 < G p := by
      rcases hp.2.eq_or_lt with hpq | hpq
      · subst p
        rcases hend with ht' | ⟨ht', hq'⟩
        · exact add_pos_of_pos_of_nonneg (neg_pos.mpr ht') (Real.sqrt_nonneg _)
        · exact add_pos_of_nonneg_of_pos (neg_nonneg.mpr ht'.le)
            (Real.sqrt_pos.mpr (mul_pos (by norm_num) (sub_pos.mpr hq')))
      · exact add_pos_of_pos_of_nonneg (neg_pos.mpr (hg p ⟨hp.1, hpq⟩)) (Real.sqrt_nonneg _)
    let B := 1 + 3 * Real.sqrt (κ * rho V (x t))
    let W := fun z => v (x z) + B * φ (x z)
    have hW : ∀ z ∈ Ici t, HasDerivAt W
        (-3 * H (x z) * v (x z) - deriv V (φ (x z)) + B * v (x z)) z :=
      fun z hz => (hx z hz).velocity.fun_add ((hx z hz).angle.const_mul B)
    have hupper : ∀ z ∈ Ici t, rho V (x z) ≤ rho V (x t) :=
      fun z hz => henergy hti hz hz
    have hlow : ∀ z ∈ interior (Ici t), G p ≤ deriv W z := by
      intro z hz
      have hi := interior_subset hz
      have htz : t ≤ z := hi
      have hez := hbound z htz (hmiss z htz).le (fun w hw => (hvz w hw.1).le)
      have hforce : G p ≤ G (φ (x z)) :=
        hpmin ⟨hmon hti hi htz, (hmiss z htz).le⟩
      have hke : Real.sqrt (2 * (e - V (φ (x z)))) ≤ v (x z) := by
        apply Real.sqrt_le_iff.mpr
        refine ⟨(hvz z hi).le, ?_⟩
        unfold rho at hez
        linarith
      have hf := expansion_le (x z) (constraint (convex_Ici _) hd hx hti hi hc)
      have hr : 0 ≤ rho V (x t) := add_nonneg (hP _) (by positivity)
      have hcap : H (x z) ≤ Real.sqrt (κ * rho V (x t)) := by
        apply (Real.le_sqrt (hH z hi) (by positivity)).mpr
        linarith only [hf, sq_nonneg (H (x z)), mul_le_mul_of_nonneg_left (hupper z hi) hk.le]
      rw [(hW z hi).deriv]
      unfold G at hforce ⊢
      unfold B
      linarith only [hforce, hke, mul_le_mul_of_nonneg_right hcap (hvz z hi).le]
    have hlinear := (convex_Ici t).mul_sub_le_image_sub_of_le_deriv
      (fun z hz => (hW z hz).continuousAt.continuousWithinAt)
      (fun z hz => (hW z (interior_subset hz)).differentiableAt.differentiableWithinAt)
      hlow t hti
    have htop : Tendsto (fun z => W t + G p * (z + -t)) atTop atTop :=
      tendsto_atTop_add_const_left atTop _
        ((tendsto_atTop_add_const_right atTop _ tendsto_id).const_mul_atTop hδ)
    obtain ⟨z, hz, hlarge⟩ := ((eventually_ge_atTop t).and (htop.eventually
      (eventually_gt_atTop (Real.sqrt (2 * rho V (x t)) + B * q)))).exists
    have hvcap : v (x z) ≤ Real.sqrt (2 * rho V (x t)) := by
      have hr : 0 ≤ rho V (x t) := add_nonneg (hP _) (by positivity)
      apply (Real.le_sqrt (hvz z hz).le (by positivity)).mpr
      have hu := hupper z hz
      unfold rho at *
      linarith only [hu, hP (φ (x z))]
    have hWcap : W z ≤ Real.sqrt (2 * rho V (x t)) + B * q :=
      add_le_add hvcap (mul_le_mul_of_nonneg_left (hmiss z hz).le
        (show 0 ≤ B by unfold B; positivity))
    linarith only [hlinear z hz hz, hWcap, hlarge]
  obtain ⟨u, hu, huq⟩ := hreach
  have hcont : ContinuousOn (fun z => q - φ (x z)) (Icc t u) :=
    fun z hz => ((hx z hz.1).angle.const_sub q).continuousAt.continuousWithinAt
  obtain ⟨r, hr, hqr, hfront⟩ := first_zero hu hcont (sub_pos.mpr hq) (sub_nonpos.mpr huq)
  have hvr : ∀ z ∈ Ico t r, 0 < v (x z) := by
    intro z hz
    exact no_turn hz.1 (fun w hw => hx w hw.1) hv hg
      (fun w hw => sub_pos.mp (hfront w ⟨hw.1, hw.2.trans_lt hz.2⟩))
  have hver : 0 ≤ v (x r) := by
    by_contra! hbad
    have hvneg := (hx r hr.1.le).velocity.continuousAt.tendsto.eventually
      (eventually_lt_nhds hbad)
    obtain ⟨z, hz, ht, hzr⟩ := ((hvneg.filter_mono (nhdsWithin_le_nhds (s := Iio r))).and
      (((eventually_gt_nhds hr.1).filter_mono nhdsWithin_le_nhds).and
        eventually_mem_nhdsWithin)).exists
    exact hz.not_ge (hvr z ⟨ht.le, hzr⟩).le
  have heq : φ (x r) = q := (sub_eq_zero.mp hqr).symm
  have hrho : e ≤ rho V (x r) := by
    apply hbound r hr.1.le heq.le
    intro z hz
    rcases hz.2.eq_or_lt with hrz | hrz
    · exact hrz.symm ▸ hver
    · exact (hvr z ⟨hz.1, hrz⟩).le
  refine ⟨r, hr.1, heq, hvr, ?_, hrho⟩
  by_contra! hbad
  have hv0 := le_antisymm hbad hver
  rcases hend with hgq | ⟨_, hqe⟩
  · have hp : 0 < -3 * H (x r) * v (x r) - deriv V (φ (x r)) := by
      rw [hv0, mul_zero, heq]
      linarith
    have hs := (hx r hr.1.le).velocity.tendsto_slope.eventually (eventually_gt_nhds hp)
    obtain ⟨z, hz, ht, hzr⟩ := ((hs.filter_mono (nhdsLT_le_nhdsNE r)).and
      (((eventually_gt_nhds hr.1).filter_mono nhdsWithin_le_nhds).and
        eventually_mem_nhdsWithin)).exists
    rw [slope_def_field, show (v ∘ x) r = 0 from hv0, sub_zero] at hz
    have hn := (lt_div_iff_of_neg (sub_neg.mpr (show z < r from hzr))).mp hz
    rw [zero_mul] at hn
    exact (hvr z ⟨ht.le, hzr⟩).not_ge hn.le
  · simp only [rho, heq, hv0, zero_pow (by decide : 2 ≠ 0), zero_div, add_zero] at hrho
    exact hqe.not_ge hrho

/-! ## The cosine potential -/

def potential (m A F p : ℝ) := m + A / 2 * (1 + Real.cos (p / F))

def lastPoint (κ F : ℝ) := Real.pi * F - 2 / Real.sqrt (6 * κ)

theorem potential_C2 (m A F : ℝ) : ContDiff ℝ 2 (potential m A F) := by
  unfold potential
  fun_prop

theorem potential_floor {m A : ℝ} (hA : 0 ≤ A) (F p : ℝ) :
    m ≤ potential m A F p := by
  have hc := Real.neg_one_le_cos (p / F)
  exact le_add_of_nonneg_right (mul_nonneg (by positivity) (by linarith))

theorem potential_deriv (m A F p : ℝ) :
    deriv (potential m A F) p = A / 2 * (-Real.sin (p / F) * (1 / F)) :=
  (((((hasDerivAt_id' p).div_const F).cos.const_add 1).const_mul (A / 2)).const_add m).deriv

theorem potential_downhill {m A F p : ℝ} (hA : 0 < A) (hF : 0 < F)
    (hp : 0 < p) (hu : p < Real.pi * F) : deriv (potential m A F) p < 0 := by
  rw [potential_deriv]
  have hs := Real.sin_pos_of_pos_of_lt_pi (div_pos hp hF) ((div_lt_iff₀ hF).mpr hu)
  exact mul_neg_of_pos_of_neg (by positivity) (mul_neg_of_neg_of_pos (neg_neg_of_pos hs)
    (by positivity))

theorem last_displacement {m A F : ℝ} (hk : 0 < κ) (hF : 0 < F) (hm : 0 < m)
    (hA : 0 < A) (hwide : 12 ≤ κ * F ^ 2) (hsmall : m ≤ A / (80 * κ * F ^ 2)) :
    0 < lastPoint κ F ∧ lastPoint κ F < Real.pi * F ∧
    8 * m / 5 * Real.exp (Real.sqrt (6 * κ) * (Real.pi * F - lastPoint κ F)) <
      potential m A F (lastPoint κ F) := by
  let s := 2 / Real.sqrt (6 * κ) / F
  have hrt : 0 < Real.sqrt (6 * κ) := Real.sqrt_pos.mpr (by positivity)
  have hs : 0 < s := by unfold s; positivity
  have heq : κ * F ^ 2 * s ^ 2 = 2 / 3 := by
    unfold s
    rw [div_pow, div_pow, Real.sq_sqrt (by positivity)]
    field_simp
    ring
  have hsq : s ^ 2 ≤ 1 := by
    linarith only [heq, mul_le_mul_of_nonneg_right hwide (sq_nonneg s)]
  have hsπ : s < Real.pi := by nlinarith [Real.pi_gt_three]
  have hφ : lastPoint κ F / F = Real.pi - s := by
    unfold lastPoint
    rw [sub_div, mul_div_cancel_right₀ _ hF.ne']
  refine ⟨?_, ?_, ?_⟩
  · have hφpos : 0 < lastPoint κ F / F := hφ.symm ▸ sub_pos.mpr hsπ
    exact (div_pos_iff_of_pos_right hF).mp hφpos
  · exact sub_lt_self _ (by positivity)
  · have hcos : 11 / 24 * s ^ 2 ≤ 1 - Real.cos s := by
      have h4 : s ^ 4 ≤ s ^ 2 := by nlinarith only [mul_le_mul_of_nonneg_left hsq (sq_nonneg s)]
      linarith only [Real.cos_le_one_sub_sq_div_two_add_pow_four s, h4]
    have hscale : m * (80 * κ * F ^ 2) ≤ A := (le_div_iff₀ (by positivity)).mp hsmall
    have hmain : 160 / 3 * m ≤ A * s ^ 2 := by
      linarith only [mul_le_mul_of_nonneg_right hscale (sq_nonneg s), congrArg (m * ·) heq]
    have hx : Real.exp 2 < 8 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      have h1 : Real.exp 1 < 11 / 4 := by linarith [Real.exp_one_lt_d9]
      nlinarith only [h1, Real.exp_pos 1]
    have hd : Real.sqrt (6 * κ) * (Real.pi * F - lastPoint κ F) = 2 := by
      rw [lastPoint, sub_sub_cancel, mul_div_cancel₀ _ hrt.ne']
    rw [hd, potential, hφ, Real.cos_pi_sub]
    linarith only [hm, hmain, mul_le_mul_of_nonneg_left hcos hA.le,
      mul_lt_mul_of_pos_left hx hm]

/-- A future non-contracting solution rolling downhill before the last
point reaches the first minimum with strict negative acceleration. -/
theorem cosine_exit {m A F : ℝ} (hk : 0 < κ) (hF : 0 < F) (hm : 0 < m)
    (hA : 0 < A) (hwide : 12 ≤ κ * F ^ 2) (hsmall : m ≤ A / (80 * κ * F ^ 2))
    (hx : ∀ z ∈ Ici t, Solves κ (potential m A F) x z)
    (hc : curvature κ (potential m A F) (x t) = 1)
    (hH : ∀ z ∈ Ici t, 0 ≤ H (x z)) (hv : 0 < v (x t)) (hp : 0 < φ (x t))
    (hq : φ (x t) < lastPoint κ F) :
    ∃ r > t, φ (x r) = Real.pi * F ∧ 8 * m / 5 ≤ rho (potential m A F) (x r) ∧
      potential m A F (φ (x r)) < v (x r) ^ 2 := by
  obtain ⟨hlo, hhi, hdrop⟩ := last_displacement hk hF hm hA hwide hsmall
  have hV := potential_C2 m A F
  have hP : ∀ p, 0 ≤ potential m A F p :=
    fun p => hm.le.trans (potential_floor hA.le F p)
  obtain ⟨u, hu, huq, _, hvu, _⟩ := reaches (e := 0) hV hk hP hx hc hH hv hq
    (fun p h => potential_downhill hA hF (hp.trans_le h.1) (h.2.trans hhi))
    (.inl (potential_downhill hA hF hlo hhi)) le_rfl (by rw [zero_mul]; exact hP _)
  have hcu := constraint (convex_Ici _) (hV.differentiable (by norm_num)) hx
    (mem_Ici.mpr le_rfl) hu.le hc
  have hmin : potential m A F (Real.pi * F) = m := by
    rw [potential, mul_div_cancel_right₀ _ hF.ne', Real.cos_pi]
    ring
  have hgrad : deriv (potential m A F) (Real.pi * F) = 0 := by
    rw [potential_deriv, mul_div_cancel_right₀ _ hF.ne', Real.sin_pi]
    ring
  have hlt : φ (x u) < Real.pi * F := huq.symm ▸ hhi
  obtain ⟨r, hr, heq, _, _, her⟩ := reaches (e := 8 * m / 5) hV hk hP
    (fun z hz => hx z (hu.le.trans hz)) hcu (fun z hz => hH z (hu.le.trans hz)) hvu hlt
    (fun p h => potential_downhill hA hF ((show 0 < φ (x u) by rwa [huq]).trans_le h.1) h.2)
    (.inr ⟨hgrad, by rw [hmin]; linarith⟩) (by positivity) (by rw [huq]; exact hdrop.le)
  refine ⟨r, hu.trans hr, heq, her, ?_⟩
  unfold rho at her
  rw [heq, hmin] at her ⊢
  linarith

end PC6472.Matching
