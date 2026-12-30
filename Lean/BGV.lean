import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Expansion averages in cosmic time

The starting point is the reduced FLRW geodesic equation for the physical
spatial speed. For a future-directed parametrisation let k > 0 be a times
that speed. The affine or proper parameter increment per unit cosmic time
is called the weight. The same positive length is obtained by integrating
from the earlier endpoint to the later one on a past-directed segment.
-/

noncomputable section
namespace PC6472.BGV

open Set Real Filter MeasureTheory

inductive Kind where
  | null
  | timelike

def weight (g : Kind) (k x : ℝ) : ℝ :=
  match g with
  | .null => x / k
  | .timelike => (x / k) / √(1 + (x / k) ^ 2)

def slowness (g : Kind) (k x : ℝ) : ℝ :=
  match g with
  | .null => x / k
  | .timelike => arsinh (x / k)

def elapsed (g : Kind) (k : ℝ) (a : ℝ → ℝ) (s t : ℝ) :=
  ∫ r in s..t, weight g k (a r)

def average (g : Kind) (k : ℝ) (a H : ℝ → ℝ) (s t : ℝ) :=
  (∫ r in s..t, H r * weight g k (a r)) / elapsed g k a s t

variable {a H : ℝ → ℝ} {k s t x y m : ℝ}

/-- Conservation of k from the cosmic-time redshift equation for the
physical spatial speed w. -/
theorem conserved {w : ℝ → ℝ} (hst : s ≤ t)
    (ha : ∀ r ∈ Icc s t, HasDerivAt a (H r * a r) r)
    (hw : ∀ r ∈ Icc s t, HasDerivAt w (-(H r * w r)) r) :
    a t * w t = a s * w s := by
  have hd : ∀ r ∈ uIcc s t, HasDerivAt (fun u => a u * w u) (0 : ℝ) r := by
    rw [uIcc_of_le hst]
    intro r hr
    convert (ha r hr).mul (hw r hr) using 1
    ring
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (f' := fun _ => (0 : ℝ))
    hd intervalIntegrable_const
  simpa [sub_eq_zero, eq_comm] using hi

theorem weight_pos (g : Kind) (hk : 0 < k) (hx : 0 < x) :
    0 < weight g k x := by cases g <;> simp only [weight] <;> positivity

theorem slowness_pos (g : Kind) (hk : 0 < k) (hx : 0 < x) :
    0 < slowness g k x := by
  cases g
  · exact div_pos hx hk
  · exact arsinh_pos_iff.mpr (div_pos hx hk)

theorem slowness_strictMono (g : Kind) (hk : 0 < k) :
    StrictMono (slowness g k) := by
  intro x y h
  cases g
  · exact div_lt_div_of_pos_right h hk
  · exact arsinh_strictMono (div_lt_div_of_pos_right h hk)

theorem sqrt_factor (hk : 0 < k) (hx : 0 < x) :
    √(1 + (x / k) ^ 2) = (x / k) * √(1 + (k / x) ^ 2) := by
  have he : 1 + (x / k) ^ 2 = (x / k) ^ 2 * (1 + (k / x) ^ 2) := by
    field_simp
    ring
  rw [he, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (div_pos hx hk).le]

theorem timelike_weight (hk : 0 < k) (hx : 0 < x) :
    weight .timelike k x = (√(1 + (k / x) ^ 2))⁻¹ := by
  rw [weight, sqrt_factor hk hx]
  field_simp

/-- u is the positive cosmic-time component of the normalised tangent. -/
theorem null_parameter {u : ℝ} (hk : 0 < k) (hx : 0 < x) (hu : 0 < u)
    (hn : u ^ 2 = (k / x) ^ 2) :
    weight .null k x = u⁻¹ ∧ slowness .null k x = u⁻¹ := by
  have he : u = k / x := by nlinarith [div_pos hk hx]
  simp [he, weight, slowness]

theorem timelike_parameter {u : ℝ} (hk : 0 < k) (hx : 0 < x) (hu : 0 < u)
    (hn : u ^ 2 = 1 + (k / x) ^ 2) :
    weight .timelike k x = u⁻¹ ∧
    slowness .timelike k x = log ((u + 1) / (u - 1)) / 2 := by
  have he : √(1 + (k / x) ^ 2) = u := by rw [← hn, Real.sqrt_sq hu.le]
  have hu1 : 1 < u := by nlinarith [sq_pos_of_pos (div_pos hk hx)]
  have hprod : (u - 1) * (u + 1) = (k / x) ^ 2 := by nlinarith
  have hsq : (u + 1) / (u - 1) = (x / k + x / k * u) ^ 2 := by
    rw [div_eq_iff (sub_pos.mpr hu1).ne', show x / k + x / k * u = x / k * (u + 1) by ring,
      mul_pow, sq (u + 1)]
    calc
      _ = (x / k) ^ 2 * ((k / x) ^ 2) * (u + 1) := by field_simp
      _ = _ := by rw [← hprod]; ring
  constructor
  · rw [timelike_weight hk hx, he]
  · rw [slowness, arsinh, sqrt_factor hk hx, he, hsq, Real.log_pow]
    norm_num

theorem weight_mono (g : Kind) (hk : 0 < k) (hx : 0 < x) (hxy : x ≤ y) :
    weight g k x ≤ weight g k y := by
  cases g
  · exact div_le_div_of_nonneg_right hxy hk.le
  · have hy := hx.trans_le hxy
    rw [timelike_weight hk hx, timelike_weight hk hy]
    apply inv_anti₀ (by positivity)
    exact Real.sqrt_le_sqrt (add_le_add (le_refl _) ((sq_le_sq₀ (by positivity)
      (by positivity)).mpr (div_le_div_of_nonneg_left hk.le hx hxy)))

theorem weight_continuous (g : Kind) (k : ℝ) : Continuous (weight g k) := by
  cases g <;> unfold weight <;> fun_prop (disch := intro x; positivity)

theorem slowness_deriv (g : Kind) (k : ℝ) (ha : HasDerivAt a (H t * a t) t) :
    HasDerivAt (fun r => slowness g k (a r)) (H t * weight g k (a t)) t := by
  cases g
  · simp only [slowness, weight, ← mul_div_assoc]
    exact ha.div_const k
  · simp only [slowness, weight]
    convert (ha.div_const k).arsinh using 1
    rw [smul_eq_mul]
    ring

/-- Compact segments are required to have positive scale factor. H may
change sign in the interior or vanish at either endpoint. -/
structure Segment (a H : ℝ → ℝ) (s t : ℝ) : Prop where
  ordered : s < t
  positive : ∀ r ∈ Icc s t, 0 < a r
  expansion : ∀ r ∈ Icc s t, HasDerivAt a (H r * a r) r
  hubble : ContinuousOn H (Icc s t)

namespace Segment

variable (h : Segment a H s t) (g : Kind)

include h

theorem scale_continuous : ContinuousOn a (Icc s t) :=
  fun r hr => (h.expansion r hr).continuousAt.continuousWithinAt

theorem elapsed_pos (hk : 0 < k) : 0 < elapsed g k a s t := by
  have hi := (weight_continuous g k).comp_continuousOn h.scale_continuous
  have hs : s ∈ Icc s t := left_mem_Icc.mpr h.ordered.le
  exact intervalIntegral.integral_pos h.ordered hi
    (fun r hr => (weight_pos g hk (h.positive r (Ioc_subset_Icc_self hr))).le)
    ⟨s, hs, weight_pos g hk (h.positive s hs)⟩

theorem parameter_span (k : ℝ) {param : ℝ → ℝ}
    (hd : ∀ r ∈ Icc s t, HasDerivAt param (weight g k (a r)) r) :
    elapsed g k a s t = param t - param s := by
  have hi := (weight_continuous g k).comp_continuousOn h.scale_continuous
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (by rwa [uIcc_of_le h.ordered.le])
    (hi.intervalIntegrable_of_Icc h.ordered.le)

theorem endpoint_identity (k : ℝ) :
    (∫ r in s..t, H r * weight g k (a r)) = slowness g k (a t) - slowness g k (a s) := by
  have hi := h.hubble.mul ((weight_continuous g k).comp_continuousOn h.scale_continuous)
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun r => slowness g k (a r)) _ (hi.intervalIntegrable_of_Icc h.ordered.le)
  rw [uIcc_of_le h.ordered.le]
  exact fun r hr => slowness_deriv g k (h.expansion r hr)

theorem average_pos_iff (hk : 0 < k) :
    0 < average g k a H s t ↔ a s < a t := by
  rw [average, h.endpoint_identity g k, div_pos_iff_of_pos_right (h.elapsed_pos g hk),
    sub_pos, (slowness_strictMono g hk).lt_iff_lt]

theorem average_pos (hk : 0 < k) (hexp : ∀ r ∈ Ioo s t, 0 < H r) :
    0 < average g k a H s t := by
  have hm : StrictMonoOn a (Icc s t) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) h.scale_continuous ?_
    rw [interior_Icc]
    intro r hr
    have hc := Ioo_subset_Icc_self hr
    rw [(h.expansion r hc).deriv]
    exact mul_pos (hexp r hr) (h.positive r hc)
  exact (h.average_pos_iff g hk).mpr
    (hm (left_mem_Icc.mpr h.ordered.le) (right_mem_Icc.mpr h.ordered.le) h.ordered)

theorem slowness_bound (hk : 0 < k) :
    elapsed g k a s t * average g k a H s t < slowness g k (a t) := by
  rw [average, mul_div_cancel₀ _ (h.elapsed_pos g hk).ne', h.endpoint_identity g k]
  exact sub_lt_self _ (slowness_pos g hk (h.positive s (left_mem_Icc.mpr h.ordered.le)))

theorem length_bound (hk : 0 < k) (havg : 0 < average g k a H s t) :
    elapsed g k a s t < slowness g k (a t) / average g k a H s t :=
  (lt_div_iff₀ havg).mpr (h.slowness_bound g hk)

end Segment

/-- Uniform BGV bound up to a fixed event. The set of earlier cosmic times
may be open at its lower end and need not itself be bounded below. -/
theorem bounded_past_length (g : Kind) (hk : 0 < k) {D : Set ℝ} (hD : D.Nonempty)
    (hseg : ∀ s ∈ D, Segment a H s t) {ε : ℝ} (hε : 0 < ε)
    (havg : ∀ s ∈ D, ε ≤ average g k a H s t) :
    BddAbove ((fun s => elapsed g k a s t) '' D) ∧
    sSup ((fun s => elapsed g k a s t) '' D) ≤ slowness g k (a t) / ε := by
  have hu : slowness g k (a t) / ε ∈ upperBounds ((fun s => elapsed g k a s t) '' D) := by
    rintro _ ⟨s, hs, rfl⟩
    apply (le_div_iff₀ hε).mpr
    exact (mul_le_mul_of_nonneg_left (havg s hs) ((hseg s hs).elapsed_pos g hk).le).trans
      ((hseg s hs).slowness_bound g hk).le
  exact ⟨⟨_, hu⟩, csSup_le (hD.image _) hu⟩

/-- A floor on a yields a linear lower bound on the parameter length. -/
theorem length_lower (g : Kind) (hk : 0 < k) (hm : 0 < m) (hst : s ≤ t)
    (hc : ContinuousOn a (Icc s t)) (ha : ∀ r ∈ Icc s t, m ≤ a r) :
    (t - s) * weight g k m ≤ elapsed g k a s t := by
  have hi := (weight_continuous g k).comp_continuousOn hc
  have hb := intervalIntegral.integral_mono_on hst
    (intervalIntegrable_const (c := weight g k m)) (hi.intervalIntegrable_of_Icc (μ := volume) hst)
    (fun r hr => weight_mono g hk hm (ha r hr))
  rwa [intervalIntegral.integral_const, smul_eq_mul] at hb

theorem future_length (g : Kind) (hk : 0 < k) (hm : 0 < m) (hc : Continuous a)
    (ha : ∀ r, m ≤ a r) (s : ℝ) :
    Tendsto (fun t => elapsed g k a s t) atTop atTop := by
  refine tendsto_atTop.mpr fun b => ?_
  filter_upwards [eventually_ge_atTop s, eventually_ge_atTop (s + b / weight g k m)] with t hst ht
  refine le_trans ?_ (length_lower g hk hm hst hc.continuousOn (fun r _ => ha r))
  exact (div_le_iff₀ (weight_pos g hk hm)).mp (by linarith)

theorem past_length (g : Kind) (hk : 0 < k) (hm : 0 < m) (hc : Continuous a)
    (ha : ∀ r, m ≤ a r) (t : ℝ) :
    Tendsto (fun s => elapsed g k a s t) atBot atTop := by
  refine tendsto_atTop.mpr fun b => ?_
  filter_upwards [eventually_le_atBot t, eventually_le_atBot (t - b / weight g k m)] with s hst hs
  refine le_trans ?_ (length_lower g hk hm hst hc.continuousOn (fun r _ => ha r))
  exact (div_le_iff₀ (weight_pos g hk hm)).mp (by linarith)

/-- No strictly positive lower bound on the expansion average persists
on all sufficiently long past intervals of such an extension. -/
theorem past_average_upper (g : Kind) (hk : 0 < k) (hm : 0 < m)
    (ha : ∀ r, m ≤ a r) (hd : ∀ r, HasDerivAt a (H r * a r) r)
    (hc : Continuous H) (t : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in atBot, average g k a H s t < ε := by
  have hca : Continuous a := continuous_iff_continuousAt.mpr fun r => (hd r).continuousAt
  have ht := (past_length g hk hm hca ha t).eventually
    (eventually_ge_atTop (slowness g k (a t) / ε))
  filter_upwards [ht, eventually_lt_atBot t] with s hs hst
  have seg : Segment a H s t := ⟨hst, fun r _ => hm.trans_le (ha r), fun r _ => hd r,
    hc.continuousOn⟩
  apply lt_of_mul_lt_mul_left _ (seg.elapsed_pos g hk).le
  exact (seg.slowness_bound g hk).trans_le ((div_le_iff₀ hε).mp hs)

/-- When the scale diverges in the contracting past, the average to a
fixed final time is eventually strictly negative. -/
theorem past_average_negative (g : Kind) (hk : 0 < k)
    (ha : ∀ r, 0 < a r) (hd : ∀ r, HasDerivAt a (H r * a r) r)
    (hc : Continuous H) (hp : Tendsto a atBot atTop) (t : ℝ) :
    ∀ᶠ s in atBot, average g k a H s t < 0 := by
  filter_upwards [hp.eventually (eventually_gt_atTop (a t)), eventually_lt_atBot t] with s hs hst
  have seg : Segment a H s t := ⟨hst, fun r _ => ha r, fun r _ => hd r, hc.continuousOn⟩
  rw [average, seg.endpoint_identity g k]
  exact div_neg_of_neg_of_pos (sub_neg.mpr (slowness_strictMono g hk hs)) (seg.elapsed_pos g hk)

/-! ## The global radial system

With a positive floor, the parameter primitive is an order isomorphism of
the real line. Its inverse gives the cosmic time of a global solution of
the radial geodesic equations, with angle measured along a great circle.
The spacetime reduction to this system is a separate geometric step.
-/

/-- The squared magnitude of the Lorentzian norm of the tangent. -/
def massSq (g : Kind) : ℝ := match g with
  | .null => 0
  | .timelike => 1

def timeRate (g : Kind) (k x : ℝ) := √(massSq g + (k / x) ^ 2)

theorem timeRate_pos (g : Kind) (hk : 0 < k) (hx : 0 < x) :
    0 < timeRate g k x := by
  cases g <;> simp only [timeRate, massSq] <;> positivity

theorem timeRate_sq (g : Kind) (k x : ℝ) :
    timeRate g k x ^ 2 = massSq g + (k / x) ^ 2 := by
  cases g <;> simp only [timeRate, massSq] <;> exact sq_sqrt (by positivity)

theorem timeRate_eq (g : Kind) (hk : 0 < k) (hx : 0 < x) :
    (weight g k x)⁻¹ = timeRate g k x := by
  cases g
  · simp [weight, timeRate, massSq, sqrt_sq (div_pos hk hx).le]
  · rw [timelike_weight hk hx, inv_inv]; rfl

theorem Segment.redshift_span (h : Segment a H s t) (g : Kind)
    {w u param : ℝ → ℝ} (hw : ∀ r ∈ Icc s t, HasDerivAt w (-(H r * w r)) r)
    (hu : ∀ r ∈ Icc s t, 0 < u r)
    (hn : ∀ r ∈ Icc s t, u r ^ 2 = massSq g + w r ^ 2)
    (hd : ∀ r ∈ Icc s t, HasDerivAt param (u r)⁻¹ r)
    (hk : 0 < a s * w s) :
    elapsed g (a s * w s) a s t = param t - param s := by
  apply h.parameter_span g
  intro r hr
  have hsub : Icc s r ⊆ Icc s t := Icc_subset_Icc le_rfl hr.2
  have he := conserved hr.1 (fun b hb => h.expansion b (hsub hb)) (fun b hb => hw b (hsub hb))
  have hrate : timeRate g (a s * w s) (a r) = u r := by
    rw [timeRate, ← he, mul_div_cancel_left₀ _ (h.positive r hr).ne', ← hn r hr,
      sqrt_sq (hu r hr).le]
  rw [← timeRate_eq g hk (h.positive r hr)] at hrate
  have hp := hd r hr
  rw [← hrate, inv_inv] at hp
  exact hp

theorem primitive_deriv (g : Kind) (k : ℝ) (hc : Continuous a) (r : ℝ) :
    HasDerivAt (elapsed g k a 0) (weight g k (a r)) r := by
  have hf := (weight_continuous g k).comp hc
  exact intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable 0 r)
    (hf.stronglyMeasurableAtFilter _ _) hf.continuousAt

theorem parameter_bijective (g : Kind) (hk : 0 < k) (hm : 0 < m) (hc : Continuous a)
    (ha : ∀ r, m ≤ a r) : StrictMono (elapsed g k a 0) ∧ Function.Surjective (elapsed g k a 0) := by
  have hd := primitive_deriv g k hc
  have hm' : StrictMono (elapsed g k a 0) :=
    strictMono_of_hasDerivAt_pos hd (fun r => weight_pos g hk (hm.trans_le (ha r)))
  have hf : Continuous (elapsed g k a 0) :=
    continuous_iff_continuousAt.mpr fun r => (hd r).continuousAt
  refine ⟨hm', hf.surjective (future_length g hk hm hc ha 0) (tendsto_atBot.mpr fun b => ?_)⟩
  filter_upwards [(past_length g hk hm hc ha 0).eventually (eventually_ge_atTop (-b))] with r hr
  change -b ≤ elapsed g k a r 0 at hr
  rw [elapsed, intervalIntegral.integral_symm] at hr
  exact neg_le_neg_iff.mp hr

/-- The cosmic-time map exists for every real parameter value. -/
theorem global_time (g : Kind) (hk : 0 < k) (hm : 0 < m) (hc : Continuous a)
    (ha : ∀ r, m ≤ a r) :
    ∃ T : ℝ ≃o ℝ, (∀ l, elapsed g k a 0 (T l) = l) ∧
      ∀ l, HasDerivAt T (timeRate g k (a (T l))) l := by
  obtain ⟨hf, hsurj⟩ := parameter_bijective g hk hm hc ha
  let e := hf.orderIsoOfSurjective _ hsurj
  refine ⟨e.symm, e.apply_symm_apply, fun l => ?_⟩
  have hp := hm.trans_le (ha (e.symm l))
  rw [← timeRate_eq g hk hp]
  exact HasDerivAt.of_local_left_inverse e.symm.continuous.continuousAt
    (primitive_deriv g k hc _) (weight_pos g hk hp).ne' (Eventually.of_forall e.apply_symm_apply)

theorem radial_acceleration (g : Kind) (hk : 0 < k) {l : ℝ} {T : ℝ → ℝ}
    (hT : HasDerivAt T (timeRate g k (a (T l))) l)
    (ha : HasDerivAt a (H (T l) * a (T l)) (T l)) (hx : 0 < a (T l)) :
    HasDerivAt (fun b => timeRate g k (a (T b))) (-(H (T l) * (k / a (T l)) ^ 2)) l ∧
    HasDerivAt (fun b => k / (a (T b)) ^ 2)
      (-2 * H (T l) * timeRate g k (a (T l)) * (k / (a (T l)) ^ 2)) l := by
  have hd := ha.comp l hT
  have hr := timeRate_pos g hk hx
  have hq : HasDerivAt (fun b => k / a (T b))
      (-(H (T l) * timeRate g k (a (T l)) * (k / a (T l)))) l := by
    convert (hasDerivAt_const l k).div hd hx.ne' using 1
    · rfl
    simp only [Function.comp_apply]
    field_simp
    ring
  constructor
  · have hn : massSq g + (k / a (T l)) ^ 2 ≠ 0 := by
      rw [← timeRate_sq]
      exact (pow_pos hr 2).ne'
    convert (((hq.pow 2).const_add (massSq g)).sqrt hn) using 1
    · rfl
    simp only [Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
    change _ = (2 * (k / a (T l)) * (-(H (T l) * timeRate g k (a (T l)) * (k / a (T l))))) /
      (2 * timeRate g k (a (T l)))
    field_simp
  · convert (hasDerivAt_const l k).div (hd.pow 2) (pow_pos hx 2).ne' using 1
    · rfl
    simp only [Function.comp_apply, Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
    field_simp
    ring

/-- Full real parameter range for both null and non-comoving timelike
radial geodesics. T is cosmic time, R is an unwrapped angle, U and W are
their respective parameter derivatives. -/
theorem global_radial (g : Kind) (hk : 0 < k) (hm : 0 < m) (ha : ∀ r, m ≤ a r)
    (hd : ∀ r, HasDerivAt a (H r * a r) r) :
    ∃ (T : ℝ ≃o ℝ) (R U W : ℝ → ℝ), ∀ l : ℝ,
      elapsed g k a 0 (T l) = l ∧
      HasDerivAt T (U l) l ∧ HasDerivAt R (W l) l ∧
      HasDerivAt U (-(H (T l) * (a (T l) * W l) ^ 2)) l ∧
      HasDerivAt W (-2 * H (T l) * U l * W l) l ∧
      0 < U l ∧ a (T l) ^ 2 * W l = k ∧
      U l ^ 2 - (a (T l) * W l) ^ 2 = massSq g := by
  have hc : Continuous a := continuous_iff_continuousAt.mpr fun r => (hd r).continuousAt
  obtain ⟨T, he, hT⟩ := global_time g hk hm hc ha
  let W (l : ℝ) := k / (a (T l)) ^ 2
  have hw : Continuous W := continuous_const.div ((hc.comp T.continuous).pow 2)
    (fun l => (pow_pos (hm.trans_le (ha (T l))) 2).ne')
  refine ⟨T, fun l => ∫ r in (0 : ℝ)..l, W r, fun l => timeRate g k (a (T l)), W,
    fun l => ?_⟩
  have hx := hm.trans_le (ha (T l))
  have hw' : a (T l) * W l = k / a (T l) := by unfold W; field_simp
  have hacc := radial_acceleration g hk (hT l) (hd (T l)) hx
  refine ⟨he l, hT l, intervalIntegral.integral_hasDerivAt_right (hw.intervalIntegrable 0 l)
    (hw.stronglyMeasurableAtFilter _ _) hw.continuousAt, ?_, hacc.2, timeRate_pos g hk hx,
    mul_div_cancel₀ k (pow_pos hx 2).ne', ?_⟩
  · rw [hw']
    exact hacc.1
  · rw [hw', timeRate_sq, add_sub_cancel_right]

end PC6472.BGV
