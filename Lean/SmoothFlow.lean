import ImplicitPath
import GlobalFlow

/-! Joint smoothness in time and initial data. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace PC6472.Flow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f g : E → E} {x : C(Window,E)} {b : E} {τ d : ℝ}

omit [CompleteSpace E] in
theorem Runs.physical (h : Runs f d b x) (hd : 0 < d) {t : ℝ} (ht : |t| < d) :
    HasDerivAt (fun s => atTime x (s/d)) (f (atTime x (t/d))) t := by
  have hm : t/d ∈ Ioo (-2:ℝ) 2 := by
    rw [mem_Ioo,lt_div_iff₀ hd, div_lt_iff₀ hd]
    constructor <;> linarith [abs_lt.mp ht]
  have hh := (h.2 _ hm).scomp t ((hasDerivAt_id' t).div_const d)
  rw [smul_smul,one_div,inv_mul_cancel₀ hd.ne',one_smul] at hh
  exact hh

omit [CompleteSpace E] in
theorem Runs.agrees (hf : ContDiff ℝ ∞ f) (h : Runs f τ b x)
    {y : ℝ → E} (hy : ∀ t, |t| < d → HasDerivAt y (f (y t)) t)
    (he : y 0 = b) (hd : |τ| < d) {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) :
    atTime x u = y (τ*u) := by
  have hsv : ContDiff ℝ 1 (fun w => τ • f w) :=
    contDiff_const.smul (hf.of_le (by simp))
  refine Autonomous.interval_unique (x := atTime x) (y := fun s => y (τ*s))
    hsv isPreconnected_Icc ?_ ?_ (left_mem_Icc.mpr zero_le_one) hu ?_
  · intro z hz
    filter_upwards [Ioo_mem_nhds (show -2 < z by linarith [hz.1])
      (show z < 2 by linarith [hz.2])] with t ht using h.2 t ht
  · intro z hz
    have hlt : |τ*z| < d := by
      rw [abs_mul,abs_of_nonneg hz.1]
      exact (mul_le_of_le_one_right (abs_nonneg _) hz.2).trans_lt hd
    filter_upwards [((continuous_const.mul continuous_id).abs.tendsto z).eventually
      (gt_mem_nhds hlt)] with t ht
    have hh := (hy (τ*t) ht).scomp t ((hasDerivAt_id' t).const_mul τ)
    rw [mul_one] at hh
    exact hh
  · simp [h.1,he]

variable [FiniteDimensional ℝ E]
theorem local_flow (hf : ContDiff ℝ ∞ f) (b : E) :
    ∃ Φ : ℝ × E → E, ContDiff ℝ ∞ Φ ∧ ∀ᶠ z in 𝓝 ((0:ℝ),b),
      Φ (0,z.2) = z.2 ∧ HasDerivAt (fun t => Φ (t,z.2)) (f (Φ z)) z.1 := by
  obtain ⟨Y,hY⟩ := paths hf b
  let ev : C(Window,E) →L[ℝ] E := ContinuousMap.evalCLM ℝ (clip 1)
  obtain ⟨Φ,hΦ,heq⟩ := extend (f := ev ∘ Y)
    (hY.mono (fun z hz => ev.contDiff.contDiffAt.comp z hz.1))
  obtain ⟨u,hu,v,hv,hsub⟩ := mem_nhds_prod_iff.mp (hY.and heq)
  obtain ⟨d,hd,hd'⟩ := Metric.mem_nhds_iff.mp hu
  obtain ⟨c,hc,hc'⟩ := exists_between hd
  have hc0 : c ∈ u := hd' (by simpa [Metric.mem_ball,Real.dist_eq,abs_of_pos hc])
  have hball : ∀ s : ℝ, |s| < c → s ∈ u := fun s hs => hd' (by
    simpa [Metric.mem_ball,Real.dist_eq] using hs.trans hc')
  have hi : ∀ y ∈ v, Runs f c y (Y (c,y)) := fun y hy =>
    (hsub (show (c,y) ∈ u ×ˢ v from ⟨hc0,hy⟩)).1.2
  have ha : ∀ y ∈ v, ∀ t : ℝ, |t| < c → Φ (t,y) = atTime (Y (c,y)) (t/c) := by
    intro y hy t ht
    obtain ⟨⟨_,hr⟩,hf'⟩ := hsub (show (t,y) ∈ u ×ˢ v from ⟨hball _ ht,hy⟩)
    rw [hf']
    have h0 := hi y hy
    have he := Runs.agrees hf hr (y := fun s => atTime (Y (c,y)) (s/c))
      (fun _ hs => h0.physical hc hs) (by simpa using h0.1) ht
      (right_mem_Icc.mpr zero_le_one)
    rw [mul_one] at he
    exact he
  refine ⟨Φ,hΦ,?_⟩
  have hlt : ∀ᶠ t in 𝓝 (0:ℝ), |t| < c :=
    continuous_abs.continuousAt.eventually (gt_mem_nhds (by simpa using hc))
  filter_upwards [hlt.prod_nhds (eventually_mem_set.mpr hv)] with z hz
  rcases z with ⟨t,y⟩
  obtain ⟨ht,hy⟩ := hz
  have h0 := hi y hy
  constructor
  · rw [ha y hy 0 (by simpa using hc), zero_div, h0.1]
  · rw [ha y hy t ht]
    apply (h0.physical hc ht).congr_of_eventuallyEq
    filter_upwards [continuous_abs.continuousAt.eventually (gt_mem_nhds ht)] with s hs
    exact ha y hy s hs

end PC6472.Flow
