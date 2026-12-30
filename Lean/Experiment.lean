import Endpoint
import MarkChart
import Lift

/-! Physical local comparisons. All changed and reference paths use the
same coupling. The input to the probability postulate contains neither
a response field nor an adjoint equation. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace PC6472.Physics
open PC6472.Frame PC6472.Flow
variable {κ L : ℝ} {V δ : ℝ → ℝ} {f : Fn} {z : Plane}

def altered (V δ : ℝ → ℝ) (ε : ℝ) (q : ℝ) := V q + ε * δ q

theorem altered_smooth (hV : ContDiff ℝ ∞ V) (hδ : ContDiff ℝ ∞ δ) (ε : ℝ) :
    ContDiff ℝ ∞ (altered V δ ε) := hV.add (contDiff_const.mul hδ)

theorem force_smooth (κ : ℝ) (hδ : ContDiff ℝ ∞ δ) : ContDiff ℝ ∞ (force κ δ) := by
  have hd : ContDiff ℝ ∞ (deriv δ) := ContDiff.deriv' (n:=∞) (by simpa using hδ)
  exact contDiff_const.prodMk ((hd.comp contDiff_fst).neg.prodMk
    ((contDiff_const.mul (hδ.comp contDiff_fst)).div_const 3))

def inside (κ L : ℝ) (V : ℝ → ℝ) (z : Plane) : Prop :=
  z.1 ∈ Ioo 0 L ∧ |z.2| < Momentum.radius κ (V z.1)

theorem near_inside (hk : 0 < κ) (hV : ContDiff ℝ ∞ V) (hp : ∀ t, 0 < V t)
    (hz : inside κ L V z) :
    ∀ᶠ w in 𝓝 z, inside κ L V w ∧ ContDiffAt ℝ ∞ (bounce κ V) w ∧
      mark κ V (bounce κ V w) = w := by
  have hr : Continuous (fun p : Plane => Momentum.radius κ (V p.1)) :=
    continuous_const.div (hV.continuous.comp continuous_fst) (fun p => (hp _).ne')
  have hlt := continuous_snd.abs.continuousAt.eventually_lt hr.continuousAt hz.2
  filter_upwards [hlt,(continuous_fst.tendsto z).eventually
    (eventually_mem_set.mpr (isOpen_Ioo.mem_nhds hz.1))] with w hw hw'
  exact ⟨⟨hw',hw⟩,bounce_smooth_at hk hV hp hw,mark_bounce hk hp hw⟩

/-- A section reading on a reference neighbourhood. It must be attained
by an actual reference orbit, and agree with the momentum at the section. -/
def Reading (κ L : ℝ) (V : ℝ → ℝ) (P : X → Plane) (y : X) : Prop :=
  y.1 ∈ Ioo 0 L ∧ inside κ L V (P y) ∧ Returns κ V P y ∧
    P (y.1,y.2.1,0) = mark κ V y ∧ fderiv ℝ P y (drift κ V y) = 0

/-- A perturbed trajectory in a single field chart. Parameter s runs
from 0 to 1 in time T. The original theory is read at both endpoints. -/
def Trial (κ L : ℝ) (V δ : ℝ → ℝ) (P : X → Plane) (T ε : ℝ)
    (a c : Plane) : Prop :=
  inside κ L V a ∧ a.1 ∉ tsupport δ ∧
  ∃ y : ℝ → X, y 0 = bounce κ V a ∧ (y 1).1 ∉ tsupport δ ∧ c = P (y 1) ∧
    ∀ s ∈ Icc (0:ℝ) 1, Reading κ L V P (y s) ∧
      HasDerivAt y (T • drift κ (altered V δ ε) (y s)) s

/-- The stationarity postulate, quantified over actual changes to the
scalar potential. Global smooth functions represent local germs. -/
def Blind (κ L : ℝ) (V : ℝ → ℝ) (f : Fn) : Prop :=
  ∀ (δ : ℝ → ℝ) (T : ℝ) (P : X → Plane) (U : Set Plane) (S : ℝ × Plane → Plane),
    ContDiff ℝ ∞ δ → HasCompactSupport δ → tsupport δ ⊆ Ioo 0 L → 0 < T →
    ContDiff ℝ ∞ P → IsOpen U → ContDiff ℝ ∞ S → (∀ p ∈ U, S (0,p) = p) →
    (∀ᶠ ε in 𝓝 (0:ℝ), ∀ p ∈ U, Trial κ L V δ P T ε p (S (ε,p))) →
    Stable f U S

theorem blind_constant (κ L : ℝ) (V : ℝ → ℝ) (c : ℝ) :
    Blind κ L V (fun _ => c) := by
  intro _ _ _ _ _ _ _ _ _ _ ho hs hi _
  exact stable_constant c ho hs hi

variable {P : X → Plane} {x : ℝ → X}

theorem near_reading (hk : 0 < κ) (hV : ContDiff ℝ ∞ V) (hp : ∀ t, 0 < V t)
    (hz : inside κ L V z) (hP : ContDiff ℝ ∞ P)
    (hread : ∀ᶠ y in 𝓝 (bounce κ V z), P (y.1,y.2.1,0) = mark κ V y ∧
      fderiv ℝ P y (drift κ V y) = 0)
    (hret : ∀ᶠ y in 𝓝 (bounce κ V z), Returns κ V P y) :
    ∀ᶠ y in 𝓝 (bounce κ V z), Reading κ L V P y := by
  have he : P (bounce κ V z) = z :=
    hread.self_of_nhds.1.trans (mark_bounce hk hp hz.2)
  have ht : Tendsto P (𝓝 (bounce κ V z)) (𝓝 z) := by simpa only [he] using hP.continuous.tendsto (bounce κ V z)
  have h1 : (bounce κ V z).1 ∈ Ioo 0 L := hz.1
  filter_upwards [hread,hret,ht.eventually (near_inside hk hV hp hz),
    (continuous_fst.tendsto (bounce κ V z)).eventually
      (eventually_mem_set.mpr (isOpen_Ioo.mem_nhds h1))] with y h r i a
  exact ⟨a,i.1,r,h⟩

theorem trial_chart {T : ℝ} {S : ℝ × Plane → Plane}
    (h : ∀ᶠ w in 𝓝 ((0:ℝ),z), Trial κ L V δ P T w.1 w.2 (S w) ∧
      (w.1 = 0 → S w = w.2)) :
    ∃ U : Set Plane, IsOpen U ∧ z ∈ U ∧ (∀ p ∈ U, S (0,p) = p) ∧
      ∀ᶠ ε in 𝓝 (0:ℝ), ∀ p ∈ U, Trial κ L V δ P T ε p (S (ε,p)) := by
  obtain ⟨I,hI,W,hW,hs⟩ := mem_nhds_prod_iff.mp h
  obtain ⟨U,hu,ho,hz⟩ := mem_nhds_iff.mp hW
  refine ⟨U,ho,hz,fun p hp => ?_,?_⟩
  · exact (hs (show ((0:ℝ),p) ∈ I ×ˢ W from ⟨mem_of_mem_nhds hI,hu hp⟩)).2 rfl
  · filter_upwards [hI] with ε he
    exact fun p hp => (hs (show (ε,p) ∈ I ×ˢ W from ⟨he,hu hp⟩)).1

theorem readings (hk : 0 < κ) (hV : ContDiff ℝ ∞ V) (hp : ∀ t, 0 < V t)
    (hz : inside κ L V z) (hP : ContDiff ℝ ∞ P)
    (hr : ∀ᶠ y in 𝓝 (bounce κ V z), Reading κ L V P y)
    (hx : ∀ᶠ t in 𝓝 (0:ℝ), HasDerivAt x (drift κ V (x t)) t) (hx0 : x 0 = bounce κ V z)
    (hf : LocallyIntegrable f volume) (hblind : Blind κ L V f) :
    Comparisons κ L f z P x := by
  have hn := near_inside hk hV hp hz
  have hb : ∀ᶠ p in 𝓝 z, ContDiffAt ℝ ∞ (bounce κ V) p ∧ P (bounce κ V p) = p := by
    filter_upwards [hn,hn.self_of_nhds.2.1.continuousAt.tendsto.eventually hr] with p hi hy
    exact ⟨hi.2.1,hy.2.2.2.1.trans hi.2.2⟩
  have he := endpoint (drift_smooth κ hV) hP hb (U := {u | Reading κ L V P u})
    hr (fun _ h => h.2.2.2.2) hx hx0
  filter_upwards [he.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with T ht hT
  intro δ hδ hc hs hi ho
  obtain ⟨S,Y,hS,hY,heq,hd⟩ := ht _ (force_smooth κ hδ)
  have hπ : z.1 ∉ tsupport δ := by rw [hx0] at hi; exact hi
  have hn' : ∀ᶠ p in 𝓝 z, p.1 ∉ tsupport δ :=
    (continuous_fst.tendsto z).eventually (eventually_mem_set.mpr
      ((isClosed_tsupport δ).isOpen_compl.mem_nhds hπ))
  let ev : C(Window,X) →L[ℝ] X := ContinuousMap.evalCLM ℝ (clip 1)
  have hend : ∀ᶠ w in 𝓝 ((0:ℝ),z), (atTime (Y w) 1).1 ∉ tsupport δ := by
    have hne : (ev (Y (0,z))).1 ∈ (tsupport δ)ᶜ :=
      (show (atTime (Y (0,z)) 1).1 ∉ tsupport δ by rwa [heq])
    exact ((ev.continuous.continuousAt.comp hY.self_of_nhds.1.continuousAt).fst.tendsto).eventually
      (eventually_mem_set.mpr ((isClosed_tsupport δ).isOpen_compl.mem_nhds hne))
  have htrial : ∀ᶠ w in 𝓝 ((0:ℝ),z), Trial κ L V δ P T w.1 w.2 (S w) ∧
      (w.1 = 0 → S w = w.2) := by
    filter_upwards [hY,hend,(continuous_snd.tendsto ((0:ℝ),z)).eventually (hn.and hn')]
      with w hw hy hp'
    obtain ⟨_,hsol,ha,hb',hc'⟩ := hw
    refine ⟨⟨hp'.1.1,hp'.2,atTime (Y w),hsol.1,hy,hb',?_⟩,?_⟩
    · intro s hu
      refine ⟨ha s,?_⟩
      unfold altered
      rw [perturbed_drift (hV.differentiable (by simp)) (hδ.differentiable (by simp))]
      exact hsol.2 s ⟨by linarith [hu.1],by linarith [hu.2]⟩
    · intro h0
      rw [hc',h0,zero_smul,add_zero]
  obtain ⟨U,hU,hu,hid,htr⟩ := trial_chart htrial
  have hst := hblind δ T P U S hδ hc hs hT hP hU hS hid htr
  exact ⟨U,response S,hU,hu,response_smooth hS,hst.invariant hf hU hS hid,hd⟩

end PC6472.Physics
