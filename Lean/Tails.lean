import Conditioning
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.ConditionalProbability

/-!
# Conditioning logarithmic times in the open square

The axes are excluded from the time events and have zero measure.
The two measures below describe the model calculation only.
-/

noncomputable section
open Real Set MeasureTheory ProbabilityTheory
namespace PC6472.Tails
open Conditioning

def time (p u : ℝ) := -log |u| / p

def exceeds (p n : ℝ) := {u : ℝ | u ≠ 0 ∧ n < time p u}

def event (p n m : ℝ) : Set (ℝ × ℝ) := exceeds p n ×ˢ exceeds p m

def law (f : ℝ → ℝ) : Measure (ℝ × ℝ) :=
  ((volume.withDensity (fun u => ENNReal.ofReal (f u))).prod volume).restrict
    (Ioo (-1) 1 ×ˢ Ioo (-1) 1)

variable {p n m x y u : ℝ} {f : ℝ → ℝ}

theorem time_gt (hp : 0 < p) (hu : u ≠ 0) (n : ℝ) :
    n < time p u ↔ |u| < exp (-p * n) := by
  rw [time, lt_div_iff₀ hp, ← log_lt_iff_lt_exp (abs_pos.mpr hu)]
  constructor <;> intro h <;> linarith

theorem exceeds_eq (hp : 0 < p) (n : ℝ) :
    exceeds p n = Ioo (-exp (-p*n)) (exp (-p*n)) \ {0} := by
  ext u
  by_cases hu : u = 0
  · simp [exceeds, hu]
  simp [exceeds, hu, time_gt hp hu, abs_lt]

theorem exceeds_ae (hp : 0 < p) (n : ℝ) :
    exceeds p n =ᵐ[volume] Ioc (-exp (-p*n)) (exp (-p*n)) := by
  rw [exceeds_eq hp]
  have h0 : ∀ᵐ u : ℝ ∂volume, u ≠ 0 := by
    rw [ae_iff]
    simp
  have he : Ioo (-exp (-p*n)) (exp (-p*n)) =ᵐ[volume] Ioc (-exp (-p*n)) (exp (-p*n)) :=
    Ioo_ae_eq_Ioc
  filter_upwards [h0, he] with u hu h
  simp only [mem_sdiff, mem_singleton_iff, hu, not_false_eq_true, and_true]
  exact h

theorem event_measurable (hp : 0 < p) (n m : ℝ) : MeasurableSet (event p n m) := by
  rw [event, exceeds_eq hp, exceeds_eq hp]
  exact (measurableSet_Ioo.diff (measurableSet_singleton _)).prod
    (measurableSet_Ioo.diff (measurableSet_singleton _))

theorem event_subset (hp : 0 < p) (hn : 0 ≤ n) (hm : 0 ≤ m) :
    event p n m ⊆ Ioo (-1) 1 ×ˢ Ioo (-1) 1 := by
  have hs {t : ℝ} (ht : 0 ≤ t) : exceeds p t ⊆ Ioo (-1) 1 := by
    have h : exp (-p*t) ≤ 1 := exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr hp.le) ht)
    rw [exceeds_eq hp]
    exact sdiff_subset.trans (Ioo_subset_Ioo (neg_le_neg h) h)
  exact prod_mono (hs hn) (hs hm)

private theorem rectangle (hf : Continuous f) (hf0 : ∀ u, 0 ≤ f u)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {S T : Set ℝ} (hS : MeasurableSet S) (hs : S =ᵐ[volume] Ioc (-a) a)
    (ht : T =ᵐ[volume] Ioc (-b) b) :
    ((volume.withDensity (fun u => ENNReal.ofReal (f u))).prod volume) (S ×ˢ T) =
      ENNReal.ofReal (mass f a b) := by
  have hi : IntegrableOn f (Ioc (-a) a) volume := hf.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  rw [Measure.prod_prod, withDensity_apply _ hS, Measure.restrict_congr_set hs,
    measure_congr ht, Real.volume_Ioc, mass, intervalIntegral.integral_const,
    smul_eq_mul, intervalIntegral.integral_of_le (neg_le_self ha.le), mul_comm,
    ENNReal.ofReal_mul (by linarith : 0 ≤ b - -b),
    ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall hf0)]

theorem law_probability (hf : Continuous f) (hf0 : ∀ u, 0 ≤ f u)
    (h : mass f 1 1 = 1) : IsProbabilityMeasure (law f) := by
  constructor
  rw [law, Measure.restrict_apply_univ,
    rectangle hf hf0 zero_lt_one zero_lt_one measurableSet_Ioo Ioo_ae_eq_Ioc Ioo_ae_eq_Ioc,
    h, ENNReal.ofReal_one]

theorem event_mass (hf : Continuous f) (hf0 : ∀ u, 0 ≤ f u)
    (hp : 0 < p) (hn : 0 ≤ n) (hm : 0 ≤ m) :
    law f (event p n m) = ENNReal.ofReal (mass f (exp (-p*n)) (exp (-p*m))) := by
  rw [law, Measure.restrict_eq_self _ (event_subset hp hn hm)]
  exact rectangle hf hf0 (exp_pos _) (exp_pos _)
    (by rw [exceeds_eq hp]; exact measurableSet_Ioo.diff (measurableSet_singleton _))
    (exceeds_ae hp n) (exceeds_ae hp m)

theorem conditional_ratio (hf : Continuous f) (hf0 : ∀ u, 0 ≤ f u)
    (hp : 0 < p) (hn : 0 ≤ n) (hm : 0 ≤ m) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : 0 < mass f (exp (-p*n)) (exp (-p*m))) :
    cond (law f) (event p n m) (event p (n+x) (m+y)) = ENNReal.ofReal (ratio f p n m x y) := by
  have sub : event p (n+x) (m+y) ⊆ event p n m := by
    rintro ⟨u,v⟩ ⟨⟨hu,h₁⟩,hv,h₂⟩
    exact ⟨⟨hu, lt_of_le_of_lt (le_add_of_nonneg_right hx) h₁⟩,
      hv,lt_of_le_of_lt (le_add_of_nonneg_right hy) h₂⟩
  rw [cond_apply (event_measurable hp n m), inter_eq_right.mpr sub,
    event_mass hf hf0 hp hn hm, event_mass hf hf0 hp (add_nonneg hn hx) (add_nonneg hm hy),
    ratio, ENNReal.ofReal_div_of_pos h, ENNReal.div_eq_inv_mul]

theorem counterexample (hp : 0 < p) (hn : 0 ≤ n) (hm : 0 ≤ m) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    IsProbabilityMeasure (law flat) ∧ IsProbabilityMeasure (law vanishing) ∧
    0 < law flat (event p n m) ∧ 0 < law vanishing (event p n m) ∧
    cond (law flat) (event p n m) (event p (n+x) (m+y)) = ENNReal.ofReal (exp (-p*x-p*y)) ∧
    cond (law vanishing) (event p n m) (event p (n+x) (m+y)) =
      ENNReal.ofReal (exp (-3*p*x-p*y)) := by
  obtain ⟨hc, h0, -, hv, hu⟩ := density_facts
  have hfl : Continuous flat := continuous_const
  have hf0 : ∀ u, 0 ≤ flat u := fun _ => by norm_num [flat]
  have ha : 0 < mass flat (exp (-p*n)) (exp (-p*m)) := by
    rw [flat_mass]; positivity
  have hb : 0 < mass vanishing (exp (-p*n)) (exp (-p*m)) := by
    rw [vanishing_mass]; positivity
  refine ⟨law_probability hfl hf0 hu, law_probability hc h0 hv, ?_, ?_, ?_, ?_⟩
  · rw [event_mass hfl hf0 hp hn hm]; exact ENNReal.ofReal_pos.mpr ha
  · rw [event_mass hc h0 hp hn hm]; exact ENNReal.ofReal_pos.mpr hb
  · rw [conditional_ratio hfl hf0 hp hn hm hx hy ha, flat_ratio]
  · rw [conditional_ratio hc h0 hp hn hm hx hy hb, vanishing_ratio]

theorem strict_difference (hp : 0 < p) (hn : 0 ≤ n) (hm : 0 ≤ m) (hx : 0 < x) (hy : 0 ≤ y) :
    cond (law vanishing) (event p n m) (event p (n+x) (m+y)) <
    cond (law flat) (event p n m) (event p (n+x) (m+y)) := by
  obtain ⟨-, -, -, -, h₁, h₂⟩ := counterexample hp hn hm hx.le hy
  rw [h₂, h₁, ENNReal.ofReal_lt_ofReal_iff (exp_pos _), exp_lt_exp]
  linarith [mul_pos hp hx]

end PC6472.Tails
