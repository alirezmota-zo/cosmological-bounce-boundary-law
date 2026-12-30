import Duhamel
import ManyModel

/-! A smooth response map built from initial data and a genuine perturbed path. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace PC6472.Multi
open PC6472.Flow
variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
def response (S : ℝ × A → A) (z : A) := fderiv ℝ S (0,z) (1,0)

omit [FiniteDimensional ℝ A] in
theorem response_smooth {S : ℝ × A → A} (hs : ContDiff ℝ ∞ S) : ContDiff ℝ ∞ (response S) :=
  ((contDiff_infty_iff_fderiv.mp hs).2.comp
    (contDiff_const.prodMk contDiff_id)).clm_apply contDiff_const

omit [FiniteDimensional ℝ A] in
theorem parameter_derivative {H : ℝ × A → A} (hd : Differentiable ℝ H) (ε : ℝ) (z : A) :
    HasDerivAt (fun t => H (t,z)) (fderiv ℝ H (ε,z) (1,0)) ε :=
  (hd (ε,z)).hasFDerivAt.comp_hasDerivAt ε
    ((hasDerivAt_id' ε).prodMk (hasDerivAt_const ε z))

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f g : E → E} {P : E → A} {B : A → E} {x : ℝ → E} {z : A}
    {U : Set E} {τ : ℝ}

theorem endpoint (hf : ContDiff ℝ ∞ f) (hP : ContDiff ℝ ∞ P)
    (hB : ∀ᶠ p in 𝓝 z, ContDiffAt ℝ ∞ B p ∧ P (B p) = p)
    (hu : U ∈ 𝓝 (B z)) (hk : ∀ y ∈ U, fderiv ℝ P y (f y) = 0)
    (hx : ∀ᶠ t in 𝓝 (0:ℝ), HasDerivAt x (f (x t)) t) (hx0 : x 0 = B z) :
    ∀ᶠ τ in 𝓝 (0:ℝ), ∀ g : E → E, ContDiff ℝ ∞ g →
      ∃ (S : ℝ × A → A) (Y : ℝ × A → C(Window,E)),
        ContDiff ℝ ∞ S ∧
        (∀ᶠ w in 𝓝 ((0:ℝ),z), ContDiffAt ℝ ∞ Y w ∧
          Runs (fun y => f y + w.1 • g y) τ (B w.2) (Y w) ∧
          (∀ t, atTime (Y w) t ∈ U) ∧
          S w = P (atTime (Y w) 1) ∧ S w = w.2 + w.1 • action P g τ (Y w)) ∧
        atTime (Y (0,z)) 1 = x τ ∧
        response S z = ∫ t in (0:ℝ)..τ, fderiv ℝ P (x t) (g (x t)) := by
  obtain ⟨d,hd,hd'⟩ := Metric.eventually_nhds_iff.mp hx
  have hy : ∀ t, |t| < d → HasDerivAt x (f (x t)) t :=
    fun t ht => hd' (by simpa [Real.dist_eq] using ht)
  have hshort : ∀ᶠ t in 𝓝 (0:ℝ), |t| < d :=
    continuous_abs.continuousAt.eventually (gt_mem_nhds (by simpa using hd))
  filter_upwards [variations hf hu,hshort] with T hT ht
  intro G hG
  obtain ⟨Z,hZ⟩ := hT G hG
  let b := fun w : ℝ × A => (w.1,B w.2)
  have hbc : ContinuousAt b (0,z) :=
    continuousAt_fst.prodMk (hB.self_of_nhds.1.continuousAt.comp continuousAt_snd)
  let Y := Z ∘ b
  let ev : C(Window,E) →L[ℝ] E := ContinuousMap.evalCLM ℝ (clip 1)
  have hY : ∀ᶠ w in 𝓝 ((0:ℝ),z), ContDiffAt ℝ ∞ Y w ∧
      Runs (fun y => f y + w.1 • G y) T (B w.2) (Y w) ∧
      (∀ t, atTime (Y w) t ∈ U) ∧ P (ev (Y w)) = w.2 + w.1 • action P G T (Y w) := by
    filter_upwards [hbc.tendsto.eventually hZ,(continuous_snd.tendsto ((0:ℝ),z)).eventually hB]
      with w hw hp
    have hb : ContDiffAt ℝ ∞ b w := contDiffAt_fst.prodMk (hp.1.comp w contDiffAt_snd)
    refine ⟨hw.1.comp w hb,hw.2.1,hw.2.2,?_⟩
    have he := read hP hG hw.2.1 (fun t => hk _ (hw.2.2 t))
    exact he.trans (congrArg (fun c => c + w.1 • action P G T (Y w)) hp.2)
  obtain ⟨S,hS,hs⟩ := extend (f := P ∘ ev ∘ Y)
    (hY.mono (fun w hw => hP.contDiffAt.comp w (ev.contDiff.contDiffAt.comp w hw.1)))
  refine ⟨S,Y,hS,?_,?_,?_⟩
  · filter_upwards [hY,hs] with w hw he
    exact ⟨hw.1,hw.2.1,hw.2.2.1,he,he.trans hw.2.2.2⟩
  · have hr : Runs f T (B z) (Y (0,z)) := by simpa using hY.self_of_nhds.2.1
    simpa using hr.agrees hf hy hx0 ht (right_mem_Icc.mpr zero_le_one)
  · have hdv := parameter_derivative (hS.differentiable (by simp)) 0 z
    let k := fun ε : ℝ => (ε,z)
    have hK : ContDiff ℝ ∞ k := contDiff_id.prodMk contDiff_const
    have hact := (action_smooth hP hG T).contDiffAt.comp (0:ℝ)
      (hY.self_of_nhds.1.comp (0:ℝ) hK.contDiffAt)
    have hdA := ((hasDerivAt_id' (0:ℝ)).smul
      (hact.differentiableAt (by simp)).hasDerivAt).const_add z
    rw [zero_smul,one_smul,zero_add] at hdA
    have hdS : HasDerivAt (fun ε : ℝ => S (ε,z)) (action P G T (Y (0,z))) 0 := by
      apply hdA.congr_of_eventuallyEq
      filter_upwards [(hK.continuous.tendsto 0).eventually (hY.and hs)] with ε he
      exact he.2.trans he.1.2.2.2
    exact (hdv.unique hdS).trans (action_reference hf hY.self_of_nhds.2.1 hy hx0 ht)

end PC6472.Multi
