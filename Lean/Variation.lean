import SmoothFlow

/-! Perturbations may be chosen after the passage length. This order is
important for field tests supported on arbitrarily short subarcs. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace PC6472.Flow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f g : E → E} {x : C(Window,E)} {b : E} {τ : ℝ}

theorem variation_run (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    {ε : ℝ} (he : x = (fixed b + ε • τ • J hg x) + τ • J hf x) :
    Runs (fun y => f y + ε • g y) τ b x := by
  have eq : atTime x = fun t => (b + ε • τ • atTime (J hg x) t) + τ • atTime (J hf x) t := by
    funext t; exact congrArg (fun u : C(Window,E) => atTime u t) he
  refine ⟨by rw [eq]; simp [J_zero],fun s hs => ?_⟩
  have hd := ((((J_deriv hg x hs).const_smul τ).const_smul ε).const_add b).add
    ((J_deriv hf x hs).const_smul τ)
  rw [smul_add,smul_comm τ ε,add_comm]
  exact hd.congr_of_eventuallyEq (Filter.EventuallyEq.of_eq eq)

omit [CompleteSpace E] in
theorem near_constant {U : Set E} (hu : U ∈ 𝓝 b) :
    ∀ᶠ p : C(Window,E) in 𝓝 (fixed b), ∀ t, atTime p t ∈ U := by
  obtain ⟨d,hd,hs⟩ := Metric.mem_nhds_iff.mp hu
  filter_upwards [Metric.ball_mem_nhds (fixed b) hd] with p hp
  intro t
  apply hs
  rw [Metric.mem_ball,dist_eq_norm] at hp ⊢
  exact ((p-fixed b).norm_coe_le_norm (clip t)).trans_lt hp

theorem variations (hf : ContDiff ℝ ∞ f) {U : Set E} (hu : U ∈ 𝓝 b) :
    ∀ᶠ τ in 𝓝 (0:ℝ), ∀ g : E → E, ContDiff ℝ ∞ g →
      ∃ Y : ℝ × E → C(Window,E), ∀ᶠ z in 𝓝 ((0:ℝ),b), ContDiffAt ℝ ∞ Y z ∧
        Runs (fun y => f y + z.1 • g y) τ z.2 (Y z) ∧ ∀ t, atTime (Y z) t ∈ U := by
  obtain ⟨S,hS⟩ := implicit (x := fixed b)
    (Eventually.of_forall fun _ => (J_smooth hf).contDiffAt)
  have hs0 : S (0,fixed b) = fixed b := by simpa using hS.self_of_nhds.2
  have hnear := hS.self_of_nhds.1.continuousAt.tendsto.eventually
    (show ∀ᶠ p in 𝓝 (S (0,fixed b)), ∀ t, atTime p t ∈ U by rw [hs0]; exact near_constant hu)
  obtain ⟨I,hI,W,hW,hsub⟩ := mem_nhds_prod_iff.mp (hS.and hnear)
  filter_upwards [hI] with τ hτ
  intro g hg
  let R := fun u : C(Window,E) => S (τ,u)
  have hR : ∀ᶠ u in 𝓝 (fixed b), ContDiffAt ℝ ∞ R u ∧ R u = u + τ • J hf (R u) ∧
      ∀ t, atTime (R u) t ∈ U := by
    filter_upwards [hW] with u hu'
    obtain ⟨⟨hd,he⟩,hn⟩ := hsub (show (τ,u) ∈ I ×ˢ W from ⟨hτ,hu'⟩)
    exact ⟨hd.comp u (contDiffAt_const.prodMk contDiffAt_id),he,hn⟩
  let A := fun u => τ • J hg (R u)
  have hA : ∀ᶠ u in 𝓝 (fixed b), ContDiffAt ℝ ∞ A u :=
    hR.mono fun u h => (contDiffAt_const (c:=τ)).smul ((J_smooth hg).contDiffAt.comp u h.1)
  obtain ⟨Z,hZ⟩ := implicit hA
  have hz0 : Z (0,fixed b) = fixed b := by simpa using hZ.self_of_nhds.2
  have ht : Tendsto Z (𝓝 (0,fixed b)) (𝓝 (fixed b)) := by
    simpa only [hz0] using hZ.self_of_nhds.1.continuousAt.tendsto
  let k := fun z : ℝ × E => (z.1,fixed z.2)
  have hk : ContDiff ℝ ∞ k := contDiff_fst.prodMk ((fixed (E:=E)).contDiff.comp contDiff_snd)
  refine ⟨R ∘ Z ∘ k,?_⟩
  filter_upwards [(hk.continuous.tendsto (0,b)).eventually (hZ.and (ht.eventually hR))]
    with z hz
  obtain ⟨⟨h1,h2⟩,h3,h4,h5⟩ := hz
  refine ⟨h3.comp z (h1.comp z hk.contDiffAt),variation_run hf hg ?_,h5⟩
  exact h4.trans (congrArg (fun y => y + τ • J hf (R (Z (k z)))) h2)
end PC6472.Flow
