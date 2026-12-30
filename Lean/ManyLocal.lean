import ManyTrial
import ManyAnnihilation

/-! No assumption about response rank, test realisability, or the
adjoint representation is made in the local selection theorem. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ContDiff RealInnerProductSpace
namespace PC6472.Multi
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {κ : ℝ} {V w : E → ℝ} {d : Chart E} {z : Mark E} {x : ℝ → Phase E}
    {P : Phase E → Mark E} {ℓ : Mark E →L[ℝ] ℝ}

omit [FiniteDimensional ℝ E] in
theorem faithful (hk : 0 < κ) (hV : ContDiff ℝ ∞ V) (hp : ∀ q, 0 < V q)
    (hz : inside d κ V z) (hP : ContDiff ℝ ∞ P)
    (hread : ∀ᶠ y in 𝓝 (bounce κ V z), P (y.1,y.2.1,0) = mark κ V y)
    (hzero : fderiv ℝ (ℓ ∘ P) (bounce κ V z) = 0) : ℓ = 0 := by
  have hb := near_inside hk hV hp hz
  have hd := hb.self_of_nhds.2.1.differentiableAt (by simp)
  have he : (ℓ ∘ P) ∘ bounce κ V =ᶠ[𝓝 z] ℓ := by
    filter_upwards [hb,hd.continuousAt.tendsto.eventually hread] with p hn hm
    have h : P (bounce κ V p) = mark κ V (bounce κ V p) := hm
    simp only [Function.comp_apply,h,hn.2.2]
  have hj := he.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp _ ((ℓ.contDiff.comp hP).differentiable (by simp) _) hd,hzero,
    ℓ.hasFDerivAt.fderiv] at hj
  exact hj.symm.trans (by simp)

variable [MeasurableSpace E] [BorelSpace E] {μ : Measure (Mark E)} [μ.IsAddHaarMeasure]
    {f : Mark E → ℝ}

omit [μ.IsAddHaarMeasure] [BorelSpace E] in
theorem pairing (hx : ContDiff ℝ ∞ x) (hP : ContDiff ℝ ∞ P)
    (hcomp : Comparisons μ d κ f z P x)
    (hℓ : ∀ U X, IsOpen U → z ∈ U → ContDiff ℝ ∞ X →
      Invariant μ f U X → ℓ (X z) = 0) :
    ∀ᶠ T in 𝓝[>] (0:ℝ), annihilates d κ T x (ℓ ∘ P) := by
  filter_upwards [hcomp,self_mem_nhdsWithin] with T ht hT
  intro δ hδ hk hs h₀ h₁
  obtain ⟨U,X,ho,hu,hX,hi,he⟩ := ht δ hδ hk hs h₀ h₁
  let Y := fun t => fderiv ℝ P (x t) (force d κ δ (x t))
  have hc : Continuous Y := ((hP.continuous_fderiv (by simp)).comp hx.continuous).clm_apply
    ((force_smooth d κ hδ).continuous.comp hx.continuous)
  have hz := hℓ U X ho hu hX hi
  rw [he,← ℓ.intervalIntegral_comp_comm (hc.intervalIntegrable (μ := volume) 0 T),
    intervalIntegral.integral_of_le (show 0 < T from hT).le,integral_Ioc_eq_integral_Ioo] at hz
  refine Eq.trans ?_ hz
  apply setIntegral_congr_fun measurableSet_Ioo
  intro t _
  dsimp only [theta]
  rw [(ℓ.hasFDerivAt.comp (x t) ((hP.differentiable (by simp)) (x t)).hasFDerivAt).fderiv]
  rfl


omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem moving (hz : inside d κ V z) (hk : 0 < κ) (hp : ∀ q, 0 < V q)
    (hn : z.2 ≠ 0 ∨ fderiv ℝ V z.1 ≠ 0)
    (hx : ContDiff ℝ ∞ x) (h0 : x 0 = bounce κ V z)
    (ho : HasDerivAt x (drift d κ V (x 0)) 0) :
    ∃ a : Cov E, ∀ᶠ t in 𝓝[>] (0:ℝ), a (travel d x t) ≠ 0 := by
  have he : pos x 0 = z.1 := by rw [pos,Function.comp_apply,h0]; rfl
  have hu : pos x 0 ∈ d.U := he.symm ▸ hz.1
  have inj := (d.basis _ hu).1
  by_cases h : vel x 0 = 0
  · have hp0 : z.2 = 0 := by
      have hm := Momentum.momentumVec_velocityVec hk (hp _) hz.2
      change (x 0).2.1 = 0 at h
      rw [h0] at h
      change Momentum.velocityVec κ (V z.1) z.2 = 0 at h
      rw [h,Momentum.momentumVec_eq hk (hp _),smul_zero] at hm
      exact hm.symm
    have hgrad : d.J (pos x 0) (fderiv ℝ V (pos x 0)) ≠ 0 := by
      intro hJ
      apply hn.resolve_left (not_not.mpr hp0)
      rw [← he]
      apply ContinuousLinearMap.ext
      intro b
      obtain ⟨u,rfl⟩ := (d.basis _ hu).2 b
      rw [← d.dual _ hu,hJ,inner_zero_left]
      rfl
    let g := -d.J (pos x 0) (fderiv ℝ V (pos x 0))
    have hg : d.B (pos x 0) g ≠ 0 :=
      fun h' => (neg_ne_zero.mpr hgrad) (inj (h'.trans (map_zero _).symm))
    let a := innerSL ℝ (d.B (pos x 0) g)
    have ha : a (d.B (pos x 0) g) ≠ 0 := by
      change ⟪d.B (pos x 0) g,d.B (pos x 0) g⟫ ≠ 0
      rw [real_inner_self_eq_norm_sq]
      exact (pow_pos (norm_pos_iff.mpr hg) 2).ne'
    have hv : HasDerivAt (vel x) g 0 := by
      apply (components ho).2.1.congr_deriv
      change (-3 * rate x 0) • vel x 0 - d.K (pos x 0) (vel x 0) (vel x 0) -
        d.J (pos x 0) (fderiv ℝ V (pos x 0)) = _
      simp [h,g]
    have hb := (d.dB.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt 0 (components ho).1
    have ht : HasDerivAt (travel d x) (d.B (pos x 0) g) 0 := by
      apply (hb.clm_apply hv).congr_deriv
      rw [h,map_zero,zero_add]; rfl
    have hd := a.hasFDerivAt.comp_hasDerivAt 0 ht
    refine ⟨a,?_⟩
    filter_upwards [(hd.eventually_ne ha).filter_mono (nhdsGT_le_nhdsNE _)] with t ht'
    simpa only [Function.comp_apply,travel,h,map_zero] using ht'
  · have hg : travel d x 0 ≠ 0 :=
      fun h' => h (inj (h'.trans (map_zero _).symm))
    let a := innerSL ℝ (travel d x 0)
    have ha : a (travel d x 0) ≠ 0 := by
      change ⟪travel d x 0,travel d x 0⟫ ≠ 0
      rw [real_inner_self_eq_norm_sq]
      exact (pow_pos (norm_pos_iff.mpr hg) 2).ne'
    exact ⟨a,((a.continuous.comp (travel_regular d hx).continuous).continuousAt.eventually_ne
      ha).filter_mono nhdsWithin_le_nhds⟩


omit [μ.IsAddHaarMeasure] [BorelSpace E] in
theorem span (hz : inside d κ V z) (hk : 0 < κ)
    (hV : ContDiff ℝ ∞ V) (hp : ∀ q, 0 < V q)
    (hn : z.2 ≠ 0 ∨ fderiv ℝ V z.1 ≠ 0)
    (hx : ContDiff ℝ ∞ x) (h0 : x 0 = bounce κ V z)
    (ho : ∀ᶠ t in 𝓝 (0:ℝ), HasDerivAt x (drift d κ V (x t)) t)
    (hP : ContDiff ℝ ∞ P)
    (hread : ∀ᶠ y in 𝓝 (bounce κ V z), P (y.1,y.2.1,0) = mark κ V y ∧
      fderiv ℝ P y (drift d κ V y) = 0)
    (hcomp : Comparisons μ d κ f z P x)
    (hℓ : ∀ U X, IsOpen U → z ∈ U → ContDiff ℝ ∞ X →
      Invariant μ f U X → ℓ (X z) = 0) : ℓ = 0 := by
  obtain ⟨a,ha⟩ := moving hz hk hp hn hx h0 ho.self_of_nhds
  have hφ : ContDiff ℝ ∞ (pos x) := contDiff_fst.comp hx
  have hv : ContDiff ℝ ∞ (vel x) := contDiff_fst.comp (contDiff_snd.comp hx)
  have hH : ContDiff ℝ ∞ (rate x) := contDiff_snd.comp (contDiff_snd.comp hx)
  have he : pos x 0 = z.1 := by rw [pos,Function.comp_apply,h0]; rfl
  have hu : pos x 0 ∈ d.U := he.symm ▸ hz.1
  have hdom : ∀ᶠ t in 𝓝 (0 : ℝ), pos x t ∈ d.U :=
    hφ.continuous.continuousAt.preimage_mem_nhds (d.op.mem_nhds hu)
  have hzero : rate x 0 = 0 := by simp [rate,h0,bounce]
  have hd := (components ho.self_of_nhds).2.2
  have hb : 0 < (drift d κ V (x 0)).2.2 := by
    rw [h0]; exact bounce_transverse hk hp hz.2
  have hm : 0 < κ * ‖vel x 0‖^2 + deriv (rate x) 0 := by
    rw [hd.deriv]; exact add_pos_of_nonneg_of_pos (by positivity) hb
  have hexp : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < rate x t := by
    have hs := hd.tendsto_slope.eventually (eventually_gt_nhds hb)
    filter_upwards [hs.filter_mono (nhdsGT_le_nhdsNE _), self_mem_nhdsWithin] with t hs ht
    rw [slope_def_field,hzero,sub_zero,sub_zero] at hs
    exact (div_pos_iff_of_pos_right (show 0 < t from ht)).mp hs
  have hgap : ∀ᶠ t in 𝓝 (0 : ℝ),
      2 * rate x t ^ 2 ≤ κ * ‖vel x t‖ ^ 2 + deriv (rate x) t := by
    have hc : Continuous (fun t => 2 * rate x t ^ 2) :=
      continuous_const.mul (hH.continuous.pow 2)
    have hc' : Continuous (fun t => κ * ‖vel x t‖ ^ 2 + deriv (rate x) t) :=
      (continuous_const.mul (hv.continuous.norm.pow 2)).add (hH.continuous_deriv (by simp))
    have hlt : 2 * rate x 0 ^ 2 < κ * ‖vel x 0‖ ^ 2 + deriv (rate x) 0 := by
      rw [hzero,zero_pow (by decide : 2 ≠ 0),mul_zero]; exact hm
    exact (hc.continuousAt.eventually_lt hc'.continuousAt hlt).mono (fun _ h => h.le)
  have hkill : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ᶠ y in 𝓝 (x t), fderiv ℝ (ℓ ∘ P) y (drift d κ V y) = 0 := by
    have ht : Tendsto x (𝓝 0) (𝓝 (bounce κ V z)) := h0 ▸ hx.continuous.continuousAt.tendsto
    suffices hg : ∀ᶠ y in 𝓝 (bounce κ V z), fderiv ℝ (ℓ ∘ P) y (drift d κ V y) = 0 from
      ht.eventually (eventually_eventually_nhds.mpr hg)
    filter_upwards [hread] with y hr
    rw [(ℓ.hasFDerivAt.comp y ((hP.differentiable (by simp)) y).hasFDerivAt).fderiv,
      ContinuousLinearMap.comp_apply,hr.2,map_zero]
  have hnear := (hexp.and ha).and
    ((hdom.and (hgap.and (ho.and hkill))).filter_mono nhdsWithin_le_nhds)
  obtain ⟨S,hS,hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hnear
  have hS' : 0 < S := hS
  obtain ⟨T,hT,hTS,hr⟩ := (eventually_mem_nhdsWithin.and
    (((eventually_lt_nhds hS').filter_mono nhdsWithin_le_nhds).and (pairing hx hP hcomp hℓ))).exists
  have ht : 0 < T := hT
  have hh := fun t (h : t ∈ Ioo 0 T) => hs (show t ∈ Ioo 0 S from ⟨h.1,h.2.trans hTS⟩)
  have hU : MapsTo (pos x) (Icc 0 T) d.U := by
    intro t h
    rcases h.1.eq_or_lt with he' | h'
    · rwa [← he']
    · exact (hs (show t ∈ Ioo 0 S from ⟨h',h.2.trans_lt hTS⟩)).2.1
  have hz' := annihilation hV ht hx (ℓ.contDiff.comp hP) hU
    (fun t h => (hh t h).2.2.2.1) (a := a) (fun t h => (hh t h).1.2)
    (fun t h => (hh t h).2.2.2.2) hzero hm (fun t h => (hh t h).1.1)
    (fun t h => (hh t h).2.2.1) hr
  rw [theta,h0] at hz'
  exact faithful hk hV hp hz hP (hread.mono fun _ h => h.1) hz'

theorem local_selection (hk : 0 < κ) (hV : ContDiff ℝ ∞ V) (hp : ∀ q, 0 < V q)
    (hw : ContDiff ℝ ∞ w) (hwp : ∀ q ∈ d.U, 0 < w q)
    (hf : LocallyIntegrable f μ) (hblind : Blind μ d κ V w f)
    (hz : inside d κ V z) (hn : z.2 ≠ 0 ∨ fderiv ℝ V z.1 ≠ 0) :
    ∃ U, IsOpen U ∧ z ∈ U ∧ ∃ c : ℝ, ∀ᵐ y ∂μ, y ∈ U → f y = c := by
  obtain ⟨Φ,hΦ,hflow⟩ := Flow.local_flow (drift_smooth d κ V hV) (bounce κ V z)
  obtain ⟨P,hP,hread,_,hret⟩ := make_chart_full hz.1 hk hV hp hz.2 hΦ hflow
  have hr := near_reading hk hV hp hz hP hread hret
  let x := fun t : ℝ => Φ (t,bounce κ V z)
  have hx : ContDiff ℝ ∞ x := hΦ.comp (contDiff_id.prodMk contDiff_const)
  have h0 : x 0 = bounce κ V z := hflow.self_of_nhds.1
  have ho : ∀ᶠ t in 𝓝 (0:ℝ), HasDerivAt x (drift d κ V (x t)) t :=
    ((tendsto_id.prodMk_nhds tendsto_const_nhds).eventually hflow).mono fun _ h => h.2
  exact local_rigidity hf fun _ => span hz hk hV hp hn hx h0 ho hP hread
    (readings hk hV hp hz hP hr ho h0 hf hw hwp hblind)

end PC6472.Multi
