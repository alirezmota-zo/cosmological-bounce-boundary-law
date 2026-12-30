import FullPassage
import CanonicalForm
import Mathlib.Algebra.Order.ToIntervalMod

/-! Passage tests on a fundamental interval are genuine smooth potential
variations on the circle. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace PC6472.Physics
variable {L κ : ℝ} {V δ : ℝ → ℝ}

theorem periodise (hL : 0 < L) (hδ : ContDiff ℝ ∞ δ) (hs : tsupport δ ⊆ Ioo 0 L) :
    ∃ D : ℝ → ℝ, Function.Periodic D L ∧ ContDiff ℝ ∞ D ∧
      ∀ t ∈ Icc 0 L, D =ᶠ[𝓝 t] δ := by
  let D := δ ∘ toIcoMod hL 0
  have hp : Function.Periodic D L := fun y => congrArg δ (toIcoMod_periodic hL 0 y)
  have hi : ∀ y ∈ Ico (0:ℝ) L, D y = δ y := by
    intro y hy
    have he := (toIcoMod_eq_self hL (a:=0) (b:=y)).mpr (by simpa using hy)
    exact congrArg δ he
  have h0 : δ =ᶠ[𝓝 0] 0 := notMem_tsupport_iff_eventuallyEq.mp fun h => lt_irrefl _ (hs h).1
  have h1 : δ =ᶠ[𝓝 L] 0 := notMem_tsupport_iff_eventuallyEq.mp fun h => lt_irrefl _ (hs h).2
  have hd0 : D =ᶠ[𝓝 0] 0 := by
    have ht : Tendsto (fun y => y+L) (𝓝 0) (𝓝 L) := by
      simpa [Pi.add_def] using (continuous_id.add (continuous_const (y:=L))).tendsto (0:ℝ)
    filter_upwards [h0,ht.eventually h1, Ioo_mem_nhds (neg_neg_of_pos hL) hL] with y hy hy' h
    rcases le_or_gt 0 y with hle|hlt
    · exact (hi y ⟨hle,h.2⟩).trans hy
    · rw [← hp y,hi (y+L) ⟨by linarith [h.1],by linarith⟩]; exact hy'
  have hd : ∀ t ∈ Icc 0 L, D =ᶠ[𝓝 t] δ := by
    intro t ht
    rcases ht.1.eq_or_lt with h|h
    · subst t; exact hd0.trans h0.symm
    rcases ht.2.eq_or_lt with e|e
    · subst t
      have ht' : Tendsto (fun y => y-L) (𝓝 L) (𝓝 0) := by
        simpa [Pi.sub_def] using (continuous_id.sub (continuous_const (y:=L))).tendsto L
      filter_upwards [ht'.eventually hd0,h1] with y he hy
      rw [← hp.sub_eq y]; exact he.trans hy.symm
    · filter_upwards [Ioo_mem_nhds h e] with y hy using hi _ ⟨hy.1.le,hy.2⟩
  refine ⟨D,hp,contDiff_iff_contDiffAt.mpr ?_,hd⟩
  intro y
  let k := toIcoDiv hL 0 y
  have hy : y - k • L ∈ Icc 0 L :=
    Ico_subset_Icc_self (by simpa [k] using sub_toIcoDiv_zsmul_mem_Ico hL 0 y)
  have hd' : ContDiffAt ℝ ∞ D (y - k • L) :=
    hδ.contDiffAt.congr_of_eventuallyEq (hd _ hy)
  exact (hd'.comp y (contDiffAt_id.sub (contDiffAt_const (c:=k • L)))).congr_of_eventuallyEq
    (Eventually.of_forall fun x => (hp.sub_zsmul_eq (x:=x) k).symm)

theorem cosine_periodic (m A : ℝ) {F : ℝ} (hF : 0 < F) :
    Function.Periodic (Matching.potential m A F) (2 * Real.pi * F) := by
  intro t
  simp only [Matching.potential,add_div,mul_div_cancel_right₀ _ hF.ne',Real.cos_add_two_pi]


theorem smooth_alteration (hL : 0 < L) (hper : Function.Periodic V L)
    (hV : ContDiff ℝ ∞ V) (hδ : ContDiff ℝ ∞ δ) (hs : tsupport δ ⊆ Ioo 0 L) (ε : ℝ) :
    ∃ W : ℝ → ℝ, Function.Periodic W L ∧ ContDiff ℝ ∞ W ∧
      ∀ t ∈ Icc 0 L, W =ᶠ[𝓝 t] altered V δ ε := by
  obtain ⟨D,hp,hd,he⟩ := periodise hL hδ hs
  refine ⟨altered V D ε,fun y => ?_,altered_smooth hV hd ε,?_⟩
  · simp only [altered,hper y,hp y]
  · intro t ht
    filter_upwards [he t ht] with y hy
    simp only [altered,hy]

theorem derivative_in_period (hL : 0 < L) (hp : Function.Periodic V L)
    (hV : ContDiff ℝ ∞ V) (hn : ∃ x y, V x ≠ V y) :
    ∃ q ∈ Ioo 0 L, deriv V q ≠ 0 := by
  have hn' : ∃ x, V x ≠ V 0 := by
    obtain ⟨x,y,hne⟩ := hn
    by_cases h : V x = V 0
    · exact ⟨y,fun h' => hne (h.trans h'.symm)⟩
    · exact ⟨x,h⟩
  obtain ⟨x,hx⟩ := hn'
  let t := x - toIcoDiv hL 0 x • L
  have he : V t = V x := hp.sub_zsmul_eq _
  have ht : t ∈ Ico 0 L := by simpa [t] using sub_toIcoDiv_zsmul_mem_Ico hL 0 x
  have hne : V t ≠ V 0 := by rwa [he]
  have ha := lt_of_le_of_ne ht.1 (fun h => hne (congrArg V h.symm))
  obtain ⟨c,hc,heq⟩ := exists_deriv_eq_slope V ha hV.continuous.continuousOn
    (hV.differentiable (by simp)).differentiableOn
  exact ⟨c,⟨hc.1,hc.2.trans ht.2⟩,by rw [heq]; exact div_ne_zero (sub_ne_zero.mpr hne) (sub_ne_zero.mpr ha.ne')⟩

/-- A one-field theorem valid for every smooth, positive, nonconstant
periodic potential. It includes every admissible interior draw. -/
theorem periodic_selection (hk : 0 < κ) (hL : 0 < L) (hp : Function.Periodic V L)
    (hV : ContDiff ℝ ∞ V) (hv : ∀ t, 0 < V t) (hn : ∃ x y, V x ≠ V y) :
    (∀ ν, Admissible κ L V ν ↔ ν = probability κ L V) ∧
    (∀ p ∈ Law.strip (fun q => Momentum.radius κ (V q)), Boundary.Enters κ V p) := by
  refine ⟨fun ν => ⟨selected hk hV hv (derivative_in_period hL hp hV hn),?_⟩,?_⟩
  · intro e; rw [e]; exact admissible hk hL hV.continuous hv
  · exact fun _ h => Boundary.matching_from_draw hk hv (hV.of_le (by simp)) h



/-- A passage on the cut admits a smooth periodic potential giving the
same full trajectory. The two constrained lifts meet at the endpoint. -/
theorem Trial.periodic {P : X → Frame.Plane} {T ε : ℝ} {p r : Frame.Plane}
    (hk : 0 < κ) (hL : 0 < L) (hp : ∀ q, 0 < V q) (hper : Function.Periodic V L)
    (hV : ContDiff ℝ ∞ V) (hδ : ContDiff ℝ ∞ δ) (hs : tsupport δ ⊆ Ioo 0 L)
    (h : Trial κ L V δ P T ε p r) :
    ∃ W : ℝ → ℝ, Function.Periodic W L ∧ ContDiff ℝ ∞ W ∧
      (∀ t ∈ Icc 0 L, W =ᶠ[𝓝 t] altered V δ ε) ∧
      ∃ (u w : ℝ → Matching.State) (t : ℝ), Boundary.Datum κ V p (u 0) ∧
        Segment κ W T u 1 ∧ w t = u 1 ∧ Boundary.Datum κ V r (w 0) ∧ Segment κ V 1 w t := by
  obtain ⟨W,hpW,hdW,hW⟩ := smooth_alteration hL hper hV hδ hs ε
  obtain ⟨hi,hout,y,he,hend,hr,hy⟩ := h
  have heq : ∀ s ∈ Icc (0:ℝ) 1, W =ᶠ[𝓝 (y s).1] altered V δ ε :=
    fun s h => hW _ (Ioo_subset_Icc_self (hy s h).1.1)
  have he0 : liftState κ W (y 0) = liftState κ V (bounce κ V p) := by
    have h0 := (heq 0 (left_mem_Icc.mpr zero_le_one)).eq_of_nhds
    rw [he] at h0 ⊢
    exact (show liftState κ W (bounce κ V p) = liftState κ (altered V δ ε) (bounce κ V p)
      from by simp only [liftState,denominator,h0]).trans
        (unchanged_off_support (δ:=δ) κ ε (y:=bounce κ V p) hout).1
  have he1 : liftState κ W (y 1) = liftState κ V (y 1) := by
    have h1 := (heq 1 (right_mem_Icc.mpr zero_le_one)).eq_of_nhds
    exact (show liftState κ W (y 1) = liftState κ (altered V δ ε) (y 1)
      from by simp only [liftState,denominator,h1]).trans (unchanged_off_support κ ε hend).1
  obtain ⟨w,t,hw,hb,hw'⟩ := return_path hk hp (hV.differentiable (by simp))
    (hy 1 (right_mem_Icc.mpr zero_le_one)).1.2.2.1
  have hd : 0 < denominator κ W (y 0) := by
    have h0 := (heq 0 (left_mem_Icc.mpr zero_le_one)).eq_of_nhds
    rw [he] at h0 ⊢
    have hq : W p.1 = V p.1 := by
      have hz := (notMem_tsupport_iff_eventuallyEq.mp hout).eq_of_nhds
      simpa [altered,bounce,show δ p.1 = 0 from hz] using h0
    simp only [bounce,denominator,hq,zero_pow (by decide : 2 ≠ 0),mul_zero,sub_zero]
    exact mul_pos hk (Momentum.rho_pos (hp _) _)
  refine ⟨W,hpW,hdW,hW,liftState κ W ∘ y,w,t,?_,?_,hw.trans he1.symm,hr.symm ▸ hb,hw'⟩
  · rw [Function.comp_apply,he0]
    have ht : ‖p.2‖ < Momentum.radius κ (V p.1) := by rw [Real.norm_eq_abs]; exact hi.2
    have hv := Momentum.velocityVec_mem hk (hp p.1) ht
    rw [Real.norm_eq_abs,sq_abs] at hv
    have hb' := datum_lift (y:=bounce κ V p) hk hp rfl hv
    rwa [mark_bounce hk hp hi.2] at hb'
  · refine lift_passage (hdW.differentiable (by simp)) hd ?_
    rw [uIcc_of_le zero_le_one]
    intro s h
    have hh := heq s h
    have he' : drift κ W (y s) = drift κ (altered V δ ε) (y s) := by
      simp only [drift,hh.deriv_eq,hh.eq_of_nhds]
    rw [he']; exact (hy s h).2

end PC6472.Physics
