import GeodesicPatch

/-!
# Expansion along arbitrary spatial directions

For a future-oriented affine parameter the time component u is positive.
The two normalisations are null and unit timelike. Positive spatial
momentum excludes the comoving timelike case. Reversing the parameter
gives the same scalar expansion and the same average over the segment.
-/

noncomputable section
namespace PC6472.Geodesics
open Set Filter Topology
variable {a H : ℝ → ℝ} {m k s t r : ℝ} {g : BGV.Kind} {x : ℝ → State}

def measured (g : BGV.Kind) (x : ℝ → State) (s : ℝ) :=
  -deriv (u ∘ x) s / (u (x s) ^ 2 - BGV.massSq g)

def meanExpansion (g : BGV.Kind) (x : ℝ → State) (s t : ℝ) :=
  (∫ r in s..t, measured g x r) / (t - s)

/-- One orientation and normalisation, fixed at the initial datum. -/
structure Normalised (a : ℝ → ℝ) (g : BGV.Kind) (k : ℝ) (b : State) : Prop where
  moving : 0 < k
  forward : 0 < u b
  momentum : momentumSq a b = k ^ 2
  norm : metricNorm a b = -BGV.massSq g

theorem speed_identity {b : State} (hc : Background a H m)
    (hp : momentumSq a b = k ^ 2) (hn : metricNorm a b = -BGV.massSq g) :
    u b ^ 2 = BGV.massSq g + (k / a (time b)) ^ 2 := by
  have ha := hc.positive.trans_le (hc.floor (time b))
  have hs : (k / a (time b)) ^ 2 = a (time b) ^ 2 * ‖w b‖ ^ 2 := by
    rw [div_pow, ← hp, momentumSq]
    field_simp
  rw [hs]
  unfold metricNorm at hn
  linarith only [hn]

theorem Normalised.propagate (h : Normalised a g k (x s)) (hc : Background a H m)
    (hx : Geodesic a H x univ) (t : ℝ) : Normalised a g k (x t) := by
  have hp : ∀ r, momentumSq a (x r) = k ^ 2 ∧ metricNorm a (x r) = -BGV.massSq g := by
    intro r
    obtain ⟨_, hr, he⟩ := propagation hc convex_univ (fun z hz => (hx z hz).2)
      (mem_univ s) (hx s (mem_univ s)).1 (mem_univ r)
    exact ⟨hr.trans h.momentum, he.trans h.norm⟩
  refine ⟨h.moving, ?_, (hp t).1, (hp t).2⟩
  by_contra! hbad
  have hu : ContinuousOn (u ∘ x) univ :=
    fun z hz => (hx z hz).2.u_deriv.continuousAt.continuousWithinAt
  obtain ⟨r, _, hr⟩ := isPreconnected_univ.intermediate_value (mem_univ t) (mem_univ s)
    hu (show (0 : ℝ) ∈ Icc ((u ∘ x) t) ((u ∘ x) s) from ⟨hbad,h.forward.le⟩)
  change u (x r) = 0 at hr
  have hs := speed_identity hc (hp r).1 (hp r).2
  have hpos := BGV.timeRate_pos g h.moving (hc.positive.trans_le (hc.floor (time (x r))))
  rw [← BGV.timeRate_sq, hr] at hs
  exact (sq_pos_of_pos hpos).ne' (by simpa using hs.symm)

theorem Normalised.weight_cancel {b : State} (h : Normalised a g k b)
    (hc : Background a H m) : BGV.weight g k (a (time b)) * u b = 1 := by
  have ha := hc.positive.trans_le (hc.floor (time b))
  have he : BGV.timeRate g k (a (time b)) = u b := by
    rw [BGV.timeRate, ← speed_identity hc h.momentum h.norm, Real.sqrt_sq h.forward.le]
  rw [← he, ← BGV.timeRate_eq g h.moving ha, mul_inv_cancel₀ (BGV.weight_pos g h.moving ha).ne']

theorem Normalised.measured_eq (h : Normalised a g k (x s)) (hc : Background a H m)
    (hx : Step a H x s) : measured g x s = H (time (x s)) := by
  have ha := hc.positive.trans_le (hc.floor (time (x s)))
  have hd : 0 < u (x s) ^ 2 - BGV.massSq g := by
    rw [speed_identity hc h.momentum h.norm, add_sub_cancel_left]
    exact pow_pos (div_pos h.moving ha) 2
  have hn := h.norm
  unfold metricNorm at hn
  rw [measured, hx.u_deriv.deriv, neg_neg, div_eq_iff hd.ne']
  linarith only [congrArg (fun v => H (time (x s)) * v) hn]

theorem Normalised.integral (h : Normalised a g k (x r)) (hc : Background a H m)
    (hx : Geodesic a H x univ) (f : ℝ → ℝ) (hf : Continuous f) (s t : ℝ) :
    (∫ z in s..t, f (time (x z))) =
      ∫ τ in time (x s)..time (x t), f τ * BGV.weight g k (a τ) := by
  have hi : Continuous (fun τ => f τ * BGV.weight g k (a τ)) :=
    hf.mul ((BGV.weight_continuous g k).comp hc.smooth_a.continuous)
  have hh := intervalIntegral.integral_comp_mul_deriv (a := s) (b := t)
    (f := time ∘ x) (f' := u ∘ x) (fun z _ => (hx z (mem_univ z)).2.time_deriv)
    (fun z _ => (hx z (mem_univ z)).2.u_deriv.continuousAt.continuousWithinAt) hi
  have he : ∀ z, f (time (x z)) * BGV.weight g k (a (time (x z))) * u (x z) =
      f (time (x z)) := by
    intro z
    rw [mul_assoc, (h.propagate hc hx z).weight_cancel hc, mul_one]
  simpa only [Function.comp_apply, he] using hh

theorem Normalised.elapsed (h : Normalised a g k (x r)) (hc : Background a H m)
    (hx : Geodesic a H x univ) (s t : ℝ) :
    BGV.elapsed g k a (time (x s)) (time (x t)) = t - s := by
  simpa [BGV.elapsed] using (h.integral hc hx (fun _ => 1) continuous_const s t).symm

theorem Normalised.average_eq (h : Normalised a g k (x r)) (hc : Background a H m)
    (hx : Geodesic a H x univ) (s t : ℝ) :
    meanExpansion g x s t = BGV.average g k a H (time (x s)) (time (x t)) := by
  have he : measured g x = fun z => H (time (x z)) :=
    funext fun z => (h.propagate hc hx z).measured_eq hc (hx z (mem_univ z)).2
  rw [meanExpansion, BGV.average, he, h.elapsed hc hx, h.integral hc hx H hc.smooth_H.continuous]

theorem Normalised.time_bijective (h : Normalised a g k (x r)) (hc : Background a H m)
    (hx : Geodesic a H x univ) :
    StrictMono (time ∘ x) ∧ Function.Surjective (time ∘ x) := by
  refine ⟨strictMono_of_hasDerivAt_pos (fun z => (hx z (mem_univ z)).2.time_deriv)
    (fun z => (h.propagate hc hx z).forward), ?_⟩
  intro τ
  let t := BGV.elapsed g k a (time (x r)) τ + r
  refine ⟨t, ?_⟩
  obtain ⟨hmono, _⟩ := BGV.parameter_bijective g h.moving hc.positive hc.smooth_a.continuous hc.floor
  apply hmono.injective
  have hw := (BGV.weight_continuous g k).comp hc.smooth_a.continuous
  have hcat : ∀ y, BGV.elapsed g k a 0 (time (x r)) +
      BGV.elapsed g k a (time (x r)) y = BGV.elapsed g k a 0 y :=
    fun y => intervalIntegral.integral_add_adjacent_intervals (hw.intervalIntegrable _ _)
      (hw.intervalIntegrable _ _)
  rw [← hcat, ← hcat τ, Function.comp_apply, h.elapsed hc hx r t]
  exact congrArg _ (add_sub_cancel_right _ _)

theorem Normalised.crossing (h : Normalised a g k (x r)) (hc : Background a H m)
    (hx : Geodesic a H x univ) (hH : ∀ τ > 0, 0 < H τ) (hp : Tendsto a atBot atTop)
    (ht : 0 < time (x t)) :
    ∃! s, time (x s) = 0 ∧ s < t ∧ 0 < meanExpansion g x s t ∧
      t - s < BGV.slowness g k (a (time (x t))) / meanExpansion g x s t ∧
      ∀ᶠ q in atBot, meanExpansion g x q t < 0 := by
  obtain ⟨hmono, hsurj⟩ := h.time_bijective hc hx
  obtain ⟨s, hs⟩ := hsurj 0
  change time (x s) = 0 at hs
  have hst : time (x s) < time (x t) := by rwa [hs]
  have ha' : ∀ τ, HasDerivAt a (H τ * a τ) τ := fun τ => by rw [mul_comm]; exact hc.rate τ
  have ha : ∀ τ, 0 < a τ := fun τ => hc.positive.trans_le (hc.floor _)
  have hseg : BGV.Segment a H (time (x s)) (time (x t)) :=
    ⟨hst, fun τ _ => ha τ, fun τ _ => ha' τ, hc.smooth_H.continuous.continuousOn⟩
  have hpos := hseg.average_pos g h.moving (fun τ hτ => hH τ (hs ▸ hτ.1))
  refine ⟨s, ⟨hs, hmono.lt_iff_lt.mp hst, ?_, ?_, ?_⟩, fun q hq =>
    hmono.injective (hq.1.trans hs.symm)⟩
  · rwa [h.average_eq hc hx]
  · have hb := hseg.length_bound g h.moving hpos
    rwa [h.elapsed hc hx, ← h.average_eq hc hx] at hb
  · have hl : Tendsto (time ∘ x) atBot atBot :=
      (hmono.orderIsoOfSurjective _ hsurj).tendsto_atBot
    filter_upwards [hl.eventually (BGV.past_average_negative g h.moving ha ha'
      hc.smooth_H.continuous hp (time (x t)))] with q hq
    rw [h.average_eq hc hx]
    exact hq

def reversedPath (x : ℝ → State) := fun s => reverse (x (-s))

theorem Geodesic.reversed (hx : Geodesic a H x univ) :
    Geodesic a H (reversedPath x) univ := by
  intro s _
  have he : Step a H x (2 * 0 - s) := (hx _ (mem_univ _)).2
  refine ⟨(hx (-s) (mem_univ _)).1.reverse, ?_⟩
  change Step a H (fun z => reverse (x (-z))) s
  simpa only [mul_zero, zero_sub] using Step.reversed (s := 0) (t := s) he

theorem Geodesic.measured_reverse (hx : Geodesic a H x univ) (g : BGV.Kind) (s : ℝ) :
    measured g (reversedPath x) s = measured g x (-s) := by
  rw [measured, measured, (hx.reversed s (mem_univ _)).2.u_deriv.deriv,
    (hx (-s) (mem_univ _)).2.u_deriv.deriv]
  simp [reversedPath, reverse, time, w, u]

theorem Geodesic.mean_reverse (hx : Geodesic a H x univ) (g : BGV.Kind) (s t : ℝ) :
    meanExpansion g (reversedPath x) s t = meanExpansion g x (-t) (-s) := by
  rw [meanExpansion, meanExpansion]
  simp_rw [hx.measured_reverse g]
  rw [intervalIntegral.integral_comp_neg, neg_sub_neg]

/-- A past-directed null or unit timelike observer, with positive spatial
momentum magnitude. -/
def PastDirected (a : ℝ → ℝ) (g : BGV.Kind) (k : ℝ) (b : State) :=
  0 < k ∧ u b < 0 ∧ momentumSq a b = k ^ 2 ∧ metricNorm a b = -BGV.massSq g

theorem PastDirected.reverse_normalised (h : PastDirected a g k (x t)) :
    Normalised a g k (reversedPath x (-t)) := by
  unfold reversedPath
  rw [neg_neg]
  refine ⟨h.1, neg_pos.mpr h.2.1, ?_, ?_⟩
  · simpa [reverse, momentumSq, time, w] using h.2.2.1
  · simpa [reverse, metricNorm, time, w, u] using h.2.2.2

theorem PastDirected.time_strictAnti (h : PastDirected a g k (x t))
    (hc : Background a H m) (hx : Geodesic a H x univ) : StrictAnti (time ∘ x) := by
  intro r s hrs
  have hm := (h.reverse_normalised.time_bijective hc hx.reversed).1 (neg_lt_neg hrs)
  simpa [reversedPath, reverse, time] using hm

theorem PastDirected.measured_eq (h : PastDirected a g k (x t))
    (hc : Background a H m) (hx : Geodesic a H x univ) (s : ℝ) :
    measured g x s = H (time (x s)) := by
  have he := (h.reverse_normalised.propagate hc hx.reversed (-s)).measured_eq hc
    (hx.reversed (-s) (mem_univ _)).2
  rw [hx.measured_reverse, neg_neg] at he
  simpa [reversedPath, reverse, time] using he

/-- At the unique past end of an expanding phase the clock reads zero.
The global extension continues to negative cosmic times. -/
def PastLimit (a : ℝ → ℝ) (g : BGV.Kind) (k : ℝ) (x : ℝ → State) (t s : ℝ) : Prop :=
  time (x s) = 0 ∧ t < s ∧
  (∀ r < s, 0 < time (x r) ∧ 0 < measured g x r) ∧
  (∀ r > s, time (x r) < 0 ∧ measured g x r < 0) ∧
  0 < meanExpansion g x t s ∧
  s - t < BGV.slowness g k (a (time (x t))) / meanExpansion g x t s ∧
  ∀ᶠ q in atTop, meanExpansion g x t q < 0

theorem PastDirected.crossing (h : PastDirected a g k (x t)) (hc : Background a H m)
    (hx : Geodesic a H x univ) (hH : ∀ τ > 0, 0 < H τ ∧ H (-τ) < 0)
    (hp : Tendsto a atBot atTop) (ht : 0 < time (x t)) :
    ∃! s, PastLimit a g k x t s := by
  have hr : 0 < time (reversedPath x (-t)) := by simpa [reversedPath, reverse, time] using ht
  obtain ⟨s, ⟨hs, hst, hpos, hlen, hneg⟩, _⟩ := h.reverse_normalised.crossing hc
    hx.reversed (fun τ hτ => (hH τ hτ).1) hp hr
  have hs' : time (x (-s)) = 0 := hs
  have hm := h.time_strictAnti hc hx
  refine ⟨-s, ⟨hs', by linarith only [hst], ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro r hlt
    have hτ : 0 < time (x r) := hs' ▸ hm hlt
    exact ⟨hτ, by rw [h.measured_eq hc hx]; exact (hH _ hτ).1⟩
  · intro r hgt
    have hτ : time (x r) < 0 := hs' ▸ hm hgt
    refine ⟨hτ, ?_⟩
    rw [h.measured_eq hc hx]
    simpa using (hH _ (neg_pos.mpr hτ)).2
  · rwa [hx.mean_reverse, neg_neg] at hpos
  · rw [hx.mean_reverse, neg_neg, show -t - s = -s - t by ring] at hlen
    simpa [reversedPath, reverse, time] using hlen
  · filter_upwards [tendsto_neg_atTop_atBot.eventually hneg] with q hq
    simpa only [hx.mean_reverse, neg_neg] using hq
  · intro r h
    exact hm.injective (h.1.trans hs'.symm)

end PC6472.Geodesics

namespace PC6472.Matching
open Geodesics Set

/-- The expanding phase on any of the two-sided histories has the claimed
past limit in every moving causal direction. The solution is unique and
defined on the entire affine line, also beyond that limit. -/
theorem LongHistory.past_limit {κ m A F T k : ℝ} {b : Matching.State} {z : ℝ → Matching.State}
    (hz : LongHistory κ m A F T b z) (ha : 0 < a b) (g : BGV.Kind)
    (c : Geodesics.State) (htan : Tangent c) (hdir : PastDirected (a ∘ z) g k c)
    (ht : 0 < time c) (r : ℝ) :
    ∃! x : ℝ → Geodesics.State, x r = c ∧ Geodesic (a ∘ z) (H ∘ z) x univ ∧
      ∃! s, PastLimit (a ∘ z) g k x r s := by
  have hc := hz.geodesic_background ha
  obtain ⟨x, ⟨he, hx⟩, hu⟩ := global_unique hc htan r
  have h : PastDirected (a ∘ z) g k (x r) := by rwa [he]
  exact ⟨x, ⟨he, hx, h.crossing hc hx hz.2.2.2.1 hz.2.2.2.2.2.1 (by rwa [he])⟩,
    fun _ hy => hu _ ⟨hy.1, hy.2.1⟩⟩

end PC6472.Matching
