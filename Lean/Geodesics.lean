import GlobalFlow
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Geodesics of the closed metric in ambient coordinates

Use the unit sphere in real Euclidean four-space. The state consists of
cosmic time, its affine derivative, the spatial point and its ambient
derivative. The spatial acceleration includes the normal curvature of
the unit sphere. No sign is prescribed for the metric norm and no
division by the derivative of cosmic time is used.

Two first integrals of the ambient system imply preservation of the sphere
and tangency constraints. The angular momentum and the metric norm then
bound both velocities on any background with a strictly positive floor.
-/

noncomputable section
namespace PC6472.Geodesics
open Set Filter Topology Metric
open scoped RealInnerProductSpace

abbrev Space := EuclideanSpace ℝ (Fin 4)
abbrev State := ℝ × ℝ × Space × Space
abbrev time (b : State) := b.1
abbrev u (b : State) := b.2.1
abbrev point (b : State) := b.2.2.1
abbrev w (b : State) := b.2.2.2

structure Background (a H : ℝ → ℝ) (m : ℝ) : Prop where
  positive : 0 < m
  floor : ∀ t, m ≤ a t
  rate : ∀ t, HasDerivAt a (a t * H t) t
  smooth_a : ContDiff ℝ 1 a
  smooth_H : ContDiff ℝ 1 H

def Tangent (b : State) : Prop :=
  ‖point b‖ = 1 ∧ ⟪point b, w b⟫ = 0

def field (a H : ℝ → ℝ) (b : State) : State :=
  (u b, -(a (time b) ^ 2 * H (time b) * ‖w b‖ ^ 2), w b,
    (-(‖w b‖ ^ 2)) • point b - (2 * H (time b) * u b) • w b)

abbrev Step (a H : ℝ → ℝ) (x : ℝ → State) (s : ℝ) :=
  Autonomous.Solves (field a H) x s

def momentumSq (a : ℝ → ℝ) (b : State) := a (time b) ^ 4 * ‖w b‖ ^ 2
def metricNorm (a : ℝ → ℝ) (b : State) := a (time b) ^ 2 * ‖w b‖ ^ 2 - u b ^ 2
def radialSq (b : State) := ‖point b‖ ^ 2
def pairing (b : State) := ⟪point b, w b⟫

def exponentialIntegral (a : ℝ → ℝ) (b : State) :=
  momentumSq a b * Real.exp (radialSq b - 1)

def areaIntegral (a : ℝ → ℝ) (b : State) :=
  momentumSq a b * radialSq b - a (time b) ^ 4 * pairing b ^ 2

variable {a H : ℝ → ℝ} {m s t r : ℝ} {b : State} {x y : ℝ → State} {D : Set ℝ}

theorem Background.field_C1 (h : Background a H m) : ContDiff ℝ 1 (field a H) := by
  have ht : ContDiff ℝ 1 time := contDiff_fst
  have hu : ContDiff ℝ 1 u := contDiff_fst.comp contDiff_snd
  have hp : ContDiff ℝ 1 point := contDiff_fst.comp (contDiff_snd.comp contDiff_snd)
  have hw : ContDiff ℝ 1 w := contDiff_snd.comp (contDiff_snd.comp contDiff_snd)
  have ha := h.smooth_a.comp ht
  have hh := h.smooth_H.comp ht
  have hn := hw.norm_sq ℝ
  exact hu.prodMk (((((ha.pow 2).mul hh).mul hn).neg).prodMk
    (hw.prodMk ((hn.neg.smul hp).sub (((contDiff_const.mul hh).mul hu).smul hw))))

theorem Step.time_deriv (h : Step a H x s) :
    HasDerivAt (time ∘ x) (u (x s)) s :=
  hasFDerivAt_fst.comp_hasDerivAt s h

theorem Step.u_deriv (h : Step a H x s) :
    HasDerivAt (u ∘ x) (-(a (time (x s)) ^ 2 * H (time (x s)) * ‖w (x s)‖ ^ 2)) s :=
  hasFDerivAt_fst.comp_hasDerivAt s (hasFDerivAt_snd.comp_hasDerivAt s h)

theorem Step.point_deriv (h : Step a H x s) :
    HasDerivAt (point ∘ x) (w (x s)) s :=
  hasFDerivAt_fst.comp_hasDerivAt s
    (hasFDerivAt_snd.comp_hasDerivAt s (hasFDerivAt_snd.comp_hasDerivAt s h))

theorem Step.w_deriv (h : Step a H x s) :
    HasDerivAt (w ∘ x)
      ((-(‖w (x s)‖ ^ 2)) • point (x s) - (2 * H (time (x s)) * u (x s)) • w (x s)) s :=
  hasFDerivAt_snd.comp_hasDerivAt s
    (hasFDerivAt_snd.comp_hasDerivAt s (hasFDerivAt_snd.comp_hasDerivAt s h))

theorem Step.scale_deriv (h : Step a H x s) (hc : Background a H m) :
    HasDerivAt (a ∘ time ∘ x)
      (a (time (x s)) * H (time (x s)) * u (x s)) s :=
  (hc.rate _).comp s h.time_deriv

theorem Step.radial_deriv (h : Step a H x s) :
    HasDerivAt (radialSq ∘ x) (2 * pairing (x s)) s :=
  h.point_deriv.norm_sq

theorem Step.pairing_deriv (h : Step a H x s) :
    HasDerivAt (pairing ∘ x)
      (‖w (x s)‖ ^ 2 * (1 - radialSq (x s))
        - 2 * H (time (x s)) * u (x s) * pairing (x s)) s := by
  apply (h.point_deriv.inner ℝ h.w_deriv).congr_deriv
  simp only [Function.comp_apply, inner_sub_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, pairing, radialSq]
  ring

theorem Step.speed_deriv (h : Step a H x s) :
    HasDerivAt (fun r => ‖w (x r)‖ ^ 2)
      (-2 * ‖w (x s)‖ ^ 2 * (pairing (x s) + 2 * H (time (x s)) * u (x s))) s := by
  apply h.w_deriv.norm_sq.congr_deriv
  simp only [Function.comp_apply, inner_sub_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, pairing, real_inner_comm (point (x s)) (w (x s))]
  ring

theorem Step.momentum_deriv (h : Step a H x s) (hc : Background a H m) :
    HasDerivAt (momentumSq a ∘ x) (-2 * momentumSq a (x s) * pairing (x s)) s := by
  apply (((h.scale_deriv hc).fun_pow 4).fun_mul h.speed_deriv).congr_deriv
  simp only [Function.comp_apply, Nat.cast_ofNat, Nat.reduceSub, momentumSq]
  ring

theorem Step.norm_deriv (h : Step a H x s) (hc : Background a H m) :
    HasDerivAt (metricNorm a ∘ x)
      (-2 * a (time (x s)) ^ 2 * ‖w (x s)‖ ^ 2 * pairing (x s)) s := by
  apply ((((h.scale_deriv hc).fun_pow 2).fun_mul h.speed_deriv).fun_sub
    (h.u_deriv.fun_pow 2)).congr_deriv
  simp only [Function.comp_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  ring

theorem Step.exponential_deriv (h : Step a H x s) (hc : Background a H m) :
    HasDerivAt (exponentialIntegral a ∘ x) 0 s := by
  apply ((h.momentum_deriv hc).fun_mul (h.radial_deriv.sub_const 1).exp).congr_deriv
  simp only [Function.comp_apply]
  ring

theorem Step.area_deriv (h : Step a H x s) (hc : Background a H m) :
    HasDerivAt (areaIntegral a ∘ x) 0 s := by
  apply (((h.momentum_deriv hc).fun_mul h.radial_deriv).fun_sub
    (((h.scale_deriv hc).fun_pow 4).fun_mul (h.pairing_deriv.fun_pow 2))).congr_deriv
  simp only [Function.comp_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one, momentumSq]
  ring

theorem constant_on {f : ℝ → ℝ} (hD : Convex ℝ D) (hs : s ∈ D) (ht : t ∈ D)
    (hd : ∀ z ∈ D, HasDerivAt f 0 z) : f t = f s := by
  have hd' : DifferentiableOn ℝ f D :=
    fun z hz => (hd z hz).differentiableAt.differentiableWithinAt
  have hz : ∀ z ∈ D, fderivWithin ℝ f D z = 0 := by
    intro z hz
    by_cases h : UniqueDiffWithinAt ℝ D z
    · rw [(hd z hz).hasFDerivAt.hasFDerivWithinAt.fderivWithin h]
      simp
    · exact fderivWithin_zero_of_not_uniqueDiffWithinAt h
  exact hD.is_const_of_fderivWithin_eq_zero hd' hz ht hs

/-- On the regular scale-factor domain equality of the two ambient
integrals forces tangency. This also covers zero spatial velocity. -/
theorem pairing_zero (hc : Background a H m) (he : exponentialIntegral a b = areaIntegral a b) :
    pairing b = 0 := by
  have hl : radialSq b ≤ Real.exp (radialSq b - 1) := by
    linarith only [Real.add_one_le_exp (radialSq b - 1)]
  have hn : 0 ≤ momentumSq a b := by unfold momentumSq; positivity
  have hpos := hc.positive.trans_le (hc.floor (time b))
  unfold exponentialIntegral areaIntegral at he
  have hle : a (time b) ^ 4 * pairing b ^ 2 ≤ 0 := by
    linarith only [he, mul_le_mul_of_nonneg_left hl hn]
  have hsq := nonpos_of_mul_nonpos_right hle (pow_pos hpos 4)
  nlinarith only [hsq]

/-- The sphere constraint, tangency, squared momentum and signed norm
propagate from any starting time to every point of the interval. -/
theorem propagation (hc : Background a H m) (hD : Convex ℝ D)
    (hx : ∀ r ∈ D, Step a H x r) (hs : s ∈ D) (hb : Tangent (x s)) (ht : t ∈ D) :
    Tangent (x t) ∧ momentumSq a (x t) = momentumSq a (x s) ∧
      metricNorm a (x t) = metricNorm a (x s) := by
  have he : exponentialIntegral a (x s) = areaIntegral a (x s) := by
    simp [exponentialIntegral, areaIntegral, radialSq, pairing, hb.1, hb.2]
  have hp : ∀ r ∈ D, pairing (x r) = 0 := by
    intro r hr
    apply pairing_zero hc
    exact (constant_on hD hs hr (fun z hz => (hx z hz).exponential_deriv hc)).trans
      (he.trans (constant_on hD hs hr (fun z hz => (hx z hz).area_deriv hc)).symm)
  have hrad : radialSq (x t) = radialSq (x s) := by
    exact constant_on hD hs ht (fun z hz => by simpa [hp z hz] using (hx z hz).radial_deriv)
  have hnorm : ‖point (x t)‖ = 1 := by
    unfold radialSq at hrad
    rw [hb.1, one_pow] at hrad
    nlinarith only [norm_nonneg (point (x t)), hrad]
  refine ⟨⟨hnorm, hp t ht⟩, ?_, ?_⟩
  · exact constant_on hD hs ht
      (fun z hz => by simpa [hp z hz] using (hx z hz).momentum_deriv hc)
  · exact constant_on hD hs ht
      (fun z hz => by simpa [hp z hz] using (hx z hz).norm_deriv hc)

def timeBound (a : ℝ → ℝ) (m : ℝ) (b : State) :=
  Real.sqrt (momentumSq a b / m ^ 2 + |metricNorm a b|)

def spaceBound (a : ℝ → ℝ) (m : ℝ) (b : State) :=
  Real.sqrt (momentumSq a b / m ^ 4)

theorem velocity_bounds (hc : Background a H m) {c : State}
    (hp : momentumSq a c = momentumSq a b) (hn : metricNorm a c = metricNorm a b) :
    |u c| ≤ timeBound a m b ∧ ‖w c‖ ≤ spaceBound a m b := by
  have hm := hc.positive
  have hscale := hc.floor (time c)
  have hp0 : 0 ≤ momentumSq a b := by unfold momentumSq; positivity
  constructor
  · have hs : a (time c) ^ 2 * ‖w c‖ ^ 2 ≤ momentumSq a b / m ^ 2 := by
      rw [le_div_iff₀ (by positivity), ← hp]
      unfold momentumSq
      linarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hm.le hscale 2)
        (show 0 ≤ a (time c) ^ 2 * ‖w c‖ ^ 2 by positivity)]
    apply (Real.le_sqrt (abs_nonneg _) (by positivity)).mpr
    rw [sq_abs, ← hn]
    unfold metricNorm
    linarith only [hs, neg_abs_le (a (time c) ^ 2 * ‖w c‖ ^ 2 - u c ^ 2)]
  · apply (Real.le_sqrt (norm_nonneg _) (by positivity)).mpr
    rw [le_div_iff₀ (by positivity), ← hp, mul_comm]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hm.le hscale 4) (sq_nonneg _)

theorem time_bounds {C : ℝ} (hst : s ≤ t) (hx : ∀ r ∈ Icc s t, Step a H x r)
    (hu : ∀ r ∈ Icc s t, |u (x r)| ≤ C) :
    time (x s) - C * (t - s) ≤ time (x t) ∧ time (x t) ≤ time (x s) + C * (t - s) := by
  have hcon : ContinuousOn (time ∘ x) (Icc s t) :=
    fun z hz => (hx z hz).time_deriv.continuousAt.continuousWithinAt
  have hd : DifferentiableOn ℝ (time ∘ x) (interior (Icc s t)) :=
    fun z hz => (hx z (interior_subset hz)).time_deriv.differentiableAt.differentiableWithinAt
  have hboth : ∀ z ∈ interior (Icc s t), -C ≤ deriv (time ∘ x) z ∧ deriv (time ∘ x) z ≤ C := by
    intro z hz
    rw [(hx z (interior_subset hz)).time_deriv.deriv]
    exact abs_le.mp (hu z (interior_subset hz))
  have hl := (convex_Icc _ _).mul_sub_le_image_sub_of_le_deriv hcon hd
    (fun z hz => (hboth z hz).1) s (left_mem_Icc.mpr hst) t (right_mem_Icc.mpr hst) hst
  have hh := (convex_Icc _ _).image_sub_le_mul_sub_of_deriv_le hcon hd
    (fun z hz => (hboth z hz).2) s (left_mem_Icc.mpr hst) t (right_mem_Icc.mpr hst) hst
  simp only [Function.comp_apply] at hl hh
  constructor <;> linarith only [hl, hh]

/-- A compact box for every solution on a bounded parameter interval.
H need not be bounded on the full cosmic-time axis. -/
theorem compact_bound (hc : Background a H m) (hb : Tangent b) (s : ℝ) :
    ∀ T ≥ s, ∃ D : Set State, IsCompact D ∧
      ∀ t ∈ Icc s T, ∀ x : ℝ → State, x s = b →
        (∀ z ∈ Icc s t, Step a H x z) → x t ∈ D := by
  intro T _
  let B := timeBound a m b
  let C := spaceBound a m b
  let D := Icc (time b - B * (T - s)) (time b + B * (T - s)) ×ˢ
    (Icc (-B) B ×ˢ (closedBall (0 : Space) 1 ×ˢ closedBall (0 : Space) C))
  refine ⟨D, isCompact_Icc.prod (isCompact_Icc.prod
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))), ?_⟩
  intro t ht x he hx
  have hi := left_mem_Icc.mpr ht.1
  have hj := right_mem_Icc.mpr ht.1
  have hp := fun {r} (hr : r ∈ Icc s t) => propagation hc (convex_Icc s t) hx hi (by rwa [he] : Tangent (x s)) hr
  have hv : ∀ r ∈ Icc s t, |u (x r)| ≤ B ∧ ‖w (x r)‖ ≤ C := by
    intro r hr
    obtain ⟨_, h1, h2⟩ := hp hr
    rw [he] at h1 h2
    exact velocity_bounds hc h1 h2
  have hbnd := time_bounds ht.1 hx (fun r hr => (hv r hr).1)
  rw [he] at hbnd
  have hb0 : 0 ≤ B := Real.sqrt_nonneg _
  have hle := mul_le_mul_of_nonneg_left (sub_le_sub ht.2 (le_refl s)) hb0
  refine ⟨⟨?_, ?_⟩, abs_le.mp (hv t hj).1, ?_, ?_⟩
  · change time b - B * (T - s) ≤ time (x t)
    linarith only [hbnd.1, hle]
  · change time (x t) ≤ time b + B * (T - s)
    linarith only [hbnd.2, hle]
  · rw [mem_closedBall, dist_zero_right]
    exact (hp hj).1.1.le
  · rw [mem_closedBall, dist_zero_right]
    exact (hv t hj).2

theorem future (hc : Background a H m) (hb : Tangent b) (s : ℝ) :
    ∃ x : ℝ → State, x s = b ∧ ∀ r ∈ Ici s, Autonomous.Germ (field a H) x r :=
  Autonomous.continuation hc.field_C1 b s (compact_bound hc hb s)

/-- Reversal changes both velocities and preserves the spatial point. -/
def reverse (b : State) : State := (time b, -u b, point b, -w b)

theorem reverse_reverse (b : State) : reverse (reverse b) = b := by
  simp [reverse, time, u, point, w]

theorem Tangent.reverse {b : State} (hb : Tangent b) : Tangent (Geodesics.reverse b) := by
  refine ⟨hb.1, ?_⟩
  change ⟪point b, -w b⟫ = 0
  rw [inner_neg_right, hb.2, neg_zero]

theorem Step.reversed (hx : Step a H x (2 * s - t)) :
    Step a H (fun z => reverse (x (2 * s - z))) t := by
  have hd := (hasDerivAt_id' t).const_sub (2 * s)
  have h₁ := hx.time_deriv.comp t hd
  have h₂ := (hx.u_deriv.comp t hd).fun_neg
  have h₃ := hx.point_deriv.scomp t hd
  have h₄ := (hx.w_deriv.scomp t hd).fun_neg
  apply (h₁.prodMk (h₂.prodMk (h₃.prodMk h₄))).congr_deriv
  simp [field, reverse, time, u, point, w, sub_eq_add_neg]
  exact add_comm _ _

theorem past (hc : Background a H m) (hb : Tangent b) (s : ℝ) :
    ∃ x : ℝ → State, x s = b ∧ ∀ r ∈ Iic s, Autonomous.Germ (field a H) x r := by
  obtain ⟨y, he, hy⟩ := future hc hb.reverse s
  refine ⟨fun z => reverse (y (2 * s - z)), ?_, ?_⟩
  · change reverse (y (2 * s - s)) = b
    rw [show 2 * s - s = s by ring, he, reverse_reverse]
  · intro r hr
    have hn : 2 * s - r ∈ Ici s := mem_Ici.mpr (by linarith only [mem_Iic.mp hr])
    have hcon : ContinuousAt (fun z => 2 * s - z) r := continuousAt_const.sub continuousAt_id
    exact (hcon.tendsto.eventually (hy _ hn)).mono fun _ hz => Step.reversed hz

theorem global_solution (hc : Background a H m) (hb : Tangent b) (s : ℝ) :
    ∃ x : ℝ → State, x s = b ∧ ∀ r, Step a H x r := by
  obtain ⟨y, he, hy⟩ := past hc hb s
  obtain ⟨z, he', hz⟩ := future hc hb s
  let x := fun r => if r ≤ s then y r else z r
  refine ⟨x, (ite_eq_left le_rfl).trans he, ?_⟩
  intro r
  apply Autonomous.Germ.at_point
  rcases lt_trichotomy r s with h | h | h
  · apply (hy r h.le).congr
    filter_upwards [eventually_lt_nhds h] with t ht using ite_eq_left ht.le
  · subst r
    have hy' := hy s (mem_Iic.mpr le_rfl)
    have hz' := hz s (mem_Ici.mpr le_rfl)
    apply hy'.congr
    filter_upwards [Autonomous.local_uniqueness hc.field_C1 hy' hz' (he.trans he'.symm)] with t ht
    simp [x, ht]
  · apply (hz r h.le).congr
    filter_upwards [eventually_gt_nhds h] with t ht using ite_eq_right ht.not_ge

/-- Ambient affine geodesic equations of the closed FLRW metric. -/
def Geodesic (a H : ℝ → ℝ) (x : ℝ → State) (D : Set ℝ) : Prop :=
  ∀ r ∈ D, Tangent (x r) ∧ Step a H x r

theorem unique_on (hc : Background a H m) (ho : IsOpen D) (hd : IsPreconnected D)
    (hx : ∀ t ∈ D, Step a H x t) (hy : ∀ t ∈ D, Step a H y t)
    (hs : s ∈ D) (he : x s = y s) : EqOn x y D := by
  intro t ht
  exact Autonomous.interval_unique hc.field_C1 hd
    (fun r hr => mem_of_superset (ho.mem_nhds hr) (fun z hz => hx z hz))
    (fun r hr => mem_of_superset (ho.mem_nhds hr) (fun z hz => hy z hz))
    hs ht he

theorem global_unique (hc : Background a H m) (hb : Tangent b) (s : ℝ) :
    ∃! x : ℝ → State, x s = b ∧ Geodesic a H x univ := by
  obtain ⟨x, hx, hd⟩ := global_solution hc hb s
  have ht : Tangent (x s) := by rwa [hx]
  refine ⟨x, ⟨hx, fun t h =>
    ⟨(propagation hc convex_univ (fun r _ => hd r) (mem_univ s) ht h).1, hd t⟩⟩, ?_⟩
  rintro y ⟨he, hy⟩
  exact funext fun t => unique_on hc isOpen_univ isPreconnected_univ
    (fun r h => (hy r h).2) (fun r _ => hd r) (mem_univ s) (he.trans hx.symm) (mem_univ t)

/-- Every local solution on an open interval is the restriction of exactly
one global solution. All causal types and either affine orientation occur. -/
theorem extend (hc : Background a H m) (ho : IsOpen D) (hd : IsPreconnected D)
    (hne : D.Nonempty) (hx : Geodesic a H x D) :
    ∃! y : ℝ → State, Geodesic a H y univ ∧ EqOn y x D := by
  obtain ⟨s, hs⟩ := hne
  obtain ⟨y, ⟨he, hy⟩, hu⟩ := global_unique hc (hx s hs).1 s
  refine ⟨y, ⟨hy, unique_on hc ho hd (fun t _ => (hy t (mem_univ t)).2)
    (fun t h => (hx t h).2) hs he⟩, ?_⟩
  rintro z ⟨hz, he'⟩
  exact hu z ⟨he' hs, hz⟩

/-- Completeness in the ambient equations includes arbitrary spatial
directions and turning points of cosmic time. -/
def Complete (a H : ℝ → ℝ) : Prop :=
  (∀ b, Tangent b → ∀ s, ∃! x : ℝ → State, x s = b ∧ Geodesic a H x univ) ∧
  (∀ D, IsOpen D → IsPreconnected D → D.Nonempty → ∀ x, Geodesic a H x D →
    ∃! y : ℝ → State, Geodesic a H y univ ∧ EqOn y x D)

theorem Background.complete (hc : Background a H m) : Complete a H :=
  ⟨fun _ hb => global_unique hc hb, fun _ ho hd hn _ hx => extend hc ho hd hn hx⟩

end PC6472.Geodesics
