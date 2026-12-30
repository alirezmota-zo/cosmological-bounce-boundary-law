import ManyComparison
import ManyChart
import ManyLift
import ManyEndpoint

/-! Physical local comparisons. All changed and reference paths use the
same coupling. The input to the probability postulate contains neither
a response field nor an adjoint equation. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace PC6472.Multi
open PC6472.Flow
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
variable {κ : ℝ} {V δ : E → ℝ} {f : Mark E → ℝ} {z : Mark E} {d : Chart E}
    {μ : Measure (Mark E)} [μ.IsAddHaarMeasure] {w : E → ℝ}

def Comparisons (μ : Measure (Mark E)) (d : Chart E) (κ : ℝ)
    (f : Mark E → ℝ) (z : Mark E) (P : Phase E → Mark E) (x : ℝ → Phase E) :=
  ∀ᶠ T in 𝓝[>] (0:ℝ), ∀ δ : E → ℝ, ContDiff ℝ ∞ δ → HasCompactSupport δ →
    tsupport δ ⊆ d.U → (x 0).1 ∉ tsupport δ → (x T).1 ∉ tsupport δ →
    ∃ (U : Set (Mark E)) (X : Mark E → Mark E), IsOpen U ∧ z ∈ U ∧ ContDiff ℝ ∞ X ∧
      Invariant μ f U X ∧ X z = ∫ t in (0:ℝ)..T, fderiv ℝ P (x t) (force d κ δ (x t))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem near_inside (hk : 0 < κ) (hV : ContDiff ℝ ∞ V) (hp : ∀ t, 0 < V t)
    (hz : inside d κ V z) :
    ∀ᶠ w in 𝓝 z, inside d κ V w ∧ ContDiffAt ℝ ∞ (bounce κ V) w ∧
      mark κ V (bounce κ V w) = w := by
  have hr : Continuous (fun p : (Mark E) => Momentum.radius κ (V p.1)) :=
    continuous_const.div (hV.continuous.comp continuous_fst) (fun p => (hp _).ne')
  have hlt := continuous_snd.norm.continuousAt.eventually_lt hr.continuousAt hz.2
  filter_upwards [hlt,(continuous_fst.tendsto z).eventually
    (eventually_mem_set.mpr (d.op.mem_nhds hz.1))] with w hw hw'
  exact ⟨⟨hw',hw⟩,bounce_smooth_at hk hV hp hw,mark_bounce hk hp hw⟩

/-- A section reading on a reference neighbourhood. It must be attained
by an actual reference orbit, and agree with the momentum at the section. -/
def Reading (d : Chart E) (κ : ℝ) (V : E → ℝ) (P : (Phase E) → (Mark E)) (y : (Phase E)) : Prop :=
  y.1 ∈ d.U ∧ inside d κ V (P y) ∧ Returns d κ V P y ∧
    P (y.1,y.2.1,0) = mark κ V y ∧ fderiv ℝ P y (drift d κ V y) = 0

/-- A perturbed trajectory in a single field chart. Parameter s runs
from 0 to 1 in time T. The original theory is read at both endpoints. -/
def Trial (d : Chart E) (κ : ℝ) (V δ : E → ℝ) (P : (Phase E) → (Mark E)) (T ε : ℝ)
    (a c : (Mark E)) : Prop :=
  inside d κ V a ∧ a.1 ∉ tsupport δ ∧
  ∃ y : ℝ → (Phase E), y 0 = bounce κ V a ∧ (y 1).1 ∉ tsupport δ ∧ c = P (y 1) ∧
    ∀ s ∈ Icc (0:ℝ) 1, Reading d κ V P (y s) ∧
      HasDerivAt y (T • drift d κ (V + ε • δ) (y s)) s

/-- The stationarity postulate, quantified over actual changes to the
scalar potential. Global smooth functions represent local germs. -/
def Blind (μ : Measure (Mark E)) (d : Chart E) (κ : ℝ) (V w : E → ℝ) (f : Mark E → ℝ) : Prop :=
  ∀ (δ : E → ℝ) (T : ℝ) (P : (Phase E) → (Mark E)) (U : Set (Mark E)) (S : ℝ × Mark E → (Mark E)),
    ContDiff ℝ ∞ δ → HasCompactSupport δ → tsupport δ ⊆ d.U → 0 < T →
    ContDiff ℝ ∞ P → IsOpen U → ContDiff ℝ ∞ S → (∀ p ∈ U, S (0,p) = p) →
    (∀ᶠ ε in 𝓝 (0:ℝ), ∀ p ∈ U, Trial d κ V δ P T ε p (S (ε,p))) →
    Stable μ f U (w ∘ Prod.fst) S

theorem blind_constant (d : Chart E) (κ : ℝ) (V : E → ℝ) (hw : ContDiff ℝ ∞ w) (c : ℝ) :
    Blind μ d κ V w (fun _ => c) := by
  intro _ _ _ _ _ _ _ _ _ _ ho hs hi _
  exact stable_const μ c ho hs hi (hw.comp contDiff_fst)

variable {P : (Phase E) → (Mark E)} {x : ℝ → (Phase E)}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem near_reading (hk : 0 < κ) (hV : ContDiff ℝ ∞ V) (hp : ∀ t, 0 < V t)
    (hz : inside d κ V z) (hP : ContDiff ℝ ∞ P)
    (hread : ∀ᶠ y in 𝓝 (bounce κ V z), P (y.1,y.2.1,0) = mark κ V y ∧
      fderiv ℝ P y (drift d κ V y) = 0)
    (hret : ∀ᶠ y in 𝓝 (bounce κ V z), Returns d κ V P y) :
    ∀ᶠ y in 𝓝 (bounce κ V z), Reading d κ V P y := by
  have he : P (bounce κ V z) = z :=
    hread.self_of_nhds.1.trans (mark_bounce hk hp hz.2)
  have ht : Tendsto P (𝓝 (bounce κ V z)) (𝓝 z) := by simpa only [he] using hP.continuous.tendsto (bounce κ V z)
  have h1 : (bounce κ V z).1 ∈ d.U := hz.1
  filter_upwards [hread,hret,ht.eventually (near_inside hk hV hp hz),
    (continuous_fst.tendsto (bounce κ V z)).eventually
      (eventually_mem_set.mpr (d.op.mem_nhds h1))] with y h r i a
  exact ⟨a,i.1,r,h⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem trial_chart {T : ℝ} {S : ℝ × Mark E → (Mark E)}
    (h : ∀ᶠ w in 𝓝 ((0:ℝ),z), Trial d κ V δ P T w.1 w.2 (S w) ∧
      (w.1 = 0 → S w = w.2)) :
    ∃ U : Set (Mark E), IsOpen U ∧ z ∈ U ∧ (∀ p ∈ U, S (0,p) = p) ∧
      ∀ᶠ ε in 𝓝 (0:ℝ), ∀ p ∈ U, Trial d κ V δ P T ε p (S (ε,p)) := by
  obtain ⟨I,hI,W,hW,hs⟩ := mem_nhds_prod_iff.mp h
  obtain ⟨U,hu,ho,hz⟩ := mem_nhds_iff.mp hW
  refine ⟨U,ho,hz,fun p hp => ?_,?_⟩
  · exact (hs (show ((0:ℝ),p) ∈ I ×ˢ W from ⟨mem_of_mem_nhds hI,hu hp⟩)).2 rfl
  · filter_upwards [hI] with ε he
    exact fun p hp => (hs (show (ε,p) ∈ I ×ˢ W from ⟨he,hu hp⟩)).1

omit [μ.IsAddHaarMeasure] in
theorem readings (hk : 0 < κ) (hV : ContDiff ℝ ∞ V) (hp : ∀ t, 0 < V t)
    (hz : inside d κ V z) (hP : ContDiff ℝ ∞ P)
    (hr : ∀ᶠ y in 𝓝 (bounce κ V z), Reading d κ V P y)
    (hx : ∀ᶠ t in 𝓝 (0:ℝ), HasDerivAt x (drift d κ V (x t)) t) (hx0 : x 0 = bounce κ V z)
    (hf : LocallyIntegrable f μ) (hw : ContDiff ℝ ∞ w) (hwp : ∀ q ∈ d.U, 0 < w q)
    (hblind : Blind μ d κ V w f) :
    Comparisons μ d κ f z P x := by
  have hn := near_inside hk hV hp hz
  have hb : ∀ᶠ p in 𝓝 z, ContDiffAt ℝ ∞ (bounce κ V) p ∧ P (bounce κ V p) = p := by
    filter_upwards [hn,hn.self_of_nhds.2.1.continuousAt.tendsto.eventually hr] with p hi hy
    exact ⟨hi.2.1,hy.2.2.2.1.trans hi.2.2⟩
  have he := endpoint (drift_smooth d κ V hV) hP hb (U := {u | Reading d κ V P u})
    hr (fun _ h => h.2.2.2.2) hx hx0
  filter_upwards [he.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with T ht hT
  intro δ hδ hc hs hi ho
  obtain ⟨S,Y,hS,hY,heq,hd⟩ := ht _ (force_smooth d κ hδ)
  have hπ : z.1 ∉ tsupport δ := by rw [hx0] at hi; exact hi
  have hn' : ∀ᶠ p in 𝓝 z, p.1 ∉ tsupport δ :=
    (continuous_fst.tendsto z).eventually (eventually_mem_set.mpr
      ((isClosed_tsupport δ).isOpen_compl.mem_nhds hπ))
  let ev : C(Window,(Phase E)) →L[ℝ] (Phase E) := ContinuousMap.evalCLM ℝ (clip 1)
  have hend : ∀ᶠ w in 𝓝 ((0:ℝ),z), (atTime (Y w) 1).1 ∉ tsupport δ := by
    have hne : (ev (Y (0,z))).1 ∈ (tsupport δ)ᶜ :=
      (show (atTime (Y (0,z)) 1).1 ∉ tsupport δ by rwa [heq])
    exact ((ev.continuous.continuousAt.comp hY.self_of_nhds.1.continuousAt).fst.tendsto).eventually
      (eventually_mem_set.mpr ((isClosed_tsupport δ).isOpen_compl.mem_nhds hne))
  have htrial : ∀ᶠ w in 𝓝 ((0:ℝ),z), Trial d κ V δ P T w.1 w.2 (S w) ∧
      (w.1 = 0 → S w = w.2) := by
    filter_upwards [hY,hend,(continuous_snd.tendsto ((0:ℝ),z)).eventually (hn.and hn')]
      with w hw hy hp'
    obtain ⟨_,hsol,ha,hb',hc'⟩ := hw
    refine ⟨⟨hp'.1.1,hp'.2,atTime (Y w),hsol.1,hy,hb',?_⟩,?_⟩
    · intro s hu
      refine ⟨ha s,?_⟩
      rw [changed d κ V hV hδ]
      exact hsol.2 s ⟨by linarith [hu.1],by linarith [hu.2]⟩
    · intro h0
      rw [hc',h0,zero_smul,add_zero]
  obtain ⟨U,hU,hu,hid,htr⟩ := trial_chart htrial
  have hst := hblind δ T P U S hδ hc hs hT hP hU hS hid htr
  exact ⟨U,response S,hU,hu,response_smooth hS,hst.invariant hf hU hS hid
    (hw.comp contDiff_fst) (fun q hq => hwp _ ((htr.self_of_nhds q hq).1.1)),hd⟩



omit [μ.IsAddHaarMeasure] in
theorem blind_congr {g : Mark E → ℝ}
    (he : ∀ p, inside d κ V p → g p = f p) (hb : Blind μ d κ V w f) :
    Blind μ d κ V w g := by
  intro δ T P U S hδ hc hs ht hP ho hS hi htr ψ hψ hkp hsp K hK hKU hψK
  have hd := hb δ T P U S hδ hc hs ht hP ho hS hi htr ψ hψ hkp hsp K hK hKU hψK
  apply hd.congr_of_eventuallyEq
  refine Eventually.of_forall fun ε => ?_
  apply setIntegral_congr_fun hK.measurableSet
  intro p h
  dsimp only
  rw [he p (htr.self_of_nhds p (hKU h)).1]

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem Trial.lifted {T ε : ℝ} {r : Mark E} (hk : 0 < κ)
    (hV : ContDiff ℝ ∞ V) (hp : ∀ q, 0 < V q) (hδ : ContDiff ℝ ∞ δ)
    (h : Trial d κ V δ P T ε z r) :
    let W := V + ε • δ
    ∃ (y b : ℝ → Phase E) (t : ℝ), y 0 = bounce κ V z ∧
      (∀ s ∈ Icc (0:ℝ) 1, LiftedAt d κ T W y s) ∧
      liftState κ W (y 0) = liftState κ V (y 0) ∧
      liftState κ W (y 1) = liftState κ V (b t) ∧
      (b 0).2.2 = 0 ∧ ‖(b 0).2.1‖ ^ 2 < V (b 0).1 ∧ r = mark κ V (b 0) ∧
      ∀ s ∈ uIcc 0 t, LiftedAt d κ 1 V b s := by
  intro W
  obtain ⟨hz,hi,y,h0,h1,hr,hy⟩ := h
  have hd : 0 < denominator κ V (y 0) := by rw [h0]; exact (bounce_lift hk (hp _) hz).1
  have he : (y 0).1 ∉ tsupport δ := by rw [h0]; exact hi
  have hrun := lift_changed_segment (d := d) (τ := T) (ε := ε) hV hδ hd he h1 (by
    rw [uIcc_of_le zero_le_one]
    intro s hs
    rw [← changed d κ V hV hδ]
    exact ⟨(hy s hs).2,(hy s hs).1.1⟩)
  obtain ⟨b,t,hb,hh,hv,hm,ho⟩ := (hy 1 (right_mem_Icc.mpr zero_le_one)).1.2.2.1
  have hpos : 0 < denominator κ V (b 0) := by
    simp only [denominator,rho,hh,zero_pow (by decide : 2 ≠ 0),mul_zero,sub_zero]
    exact mul_pos hk ((hp _).trans_le (le_add_of_nonneg_right (by positivity)))
  refine ⟨y,b,t,h0,by rw [← uIcc_of_le zero_le_one]; exact hrun.1,hrun.2.1,
    by rw [hb]; exact hrun.2.2.1,hh,hv,hr.trans hm,?_⟩
  apply lift_segment hV hpos
  intro s hs
  rw [one_smul]
  exact ⟨(ho s hs).2,(ho s hs).1⟩

end PC6472.Multi
