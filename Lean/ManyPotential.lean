import ManyGeometry

/-!
# Extending a supported change of potential

The image of the compact support under the inverse chart is closed and
contained in the chart source. Extension by zero is therefore locally
zero even at boundary points of the source. On overlaps, smoothness
follows from the transition maps of the field geometry. Compactness of
the whole field space makes the positivity bound uniform.
-/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace PC6472.Multi.Geometry
open BallLaw

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    {m : ℕ} {V : M → ℝ} (G : Geometry M m V)

theorem global_variation (i : M) {δ : Fibre m → ℝ} (hδ : ContDiff ℝ ∞ δ)
    (hk : HasCompactSupport δ) (hs : tsupport δ ⊆ (G.d i).U) :
    ∃ D : M → ℝ, Continuous D ∧
      (∀ q ∈ (G.c i).target, D ((G.c i).symm q) = δ q) ∧
      (∀ x ∉ (G.c i).source, D x = 0) ∧
      (∀ j q, q ∈ (G.c j).target → ContDiffAt ℝ ∞ (D ∘ (G.c j).symm) q) ∧
      (∀ᶠ ε in 𝓝 (0 : ℝ), ∀ x, 0 < V x + ε * D x) := by
  classical
  rw [G.dom] at hs
  let D := (G.c i).source.indicator (δ ∘ G.c i)
  let K := (G.c i).symm '' tsupport δ
  have hK : IsCompact K := hk.isCompact.image_of_continuousOn
    ((G.c i).symm.continuousOn.mono hs)
  have hsub : K ⊆ (G.c i).source := by
    rintro _ ⟨q,hq,rfl⟩
    exact (G.c i).map_target (hs hq)
  have hin (x : M) (hx : x ∈ (G.c i).source) : D x = δ (G.c i x) :=
    indicator_of_mem hx _
  have hout (x : M) (hx : x ∉ (G.c i).source) : D x = 0 := indicator_of_notMem hx _
  have hz (x : M) (hx : x ∉ (G.c i).source) : D =ᶠ[𝓝 x] (fun _ => 0) := by
    have hcx : x ∈ Kᶜ := fun h => hx (hsub h)
    filter_upwards [hK.isClosed.isOpen_compl.eventually_mem hcx] with y hy
    by_cases h : y ∈ (G.c i).source
    · rw [hin y h]
      apply Function.notMem_support.mp
      exact fun h' => hy ⟨G.c i y,subset_tsupport δ h',(G.c i).left_inv h⟩
    · exact hout y h
  have hc : Continuous D := by
    apply continuous_iff_continuousAt.mpr
    intro x
    by_cases hx : x ∈ (G.c i).source
    · apply (hδ.continuous.continuousAt.comp ((G.c i).continuousAt hx)).congr
      filter_upwards [(G.c i).open_source.eventually_mem hx] with y hy using (hin y hy).symm
    · exact continuousAt_const.congr (hz x hx).symm
  refine ⟨D,hc,?_,hout,?_,?_⟩
  · intro q hq
    rw [hin _ ((G.c i).map_target hq), (G.c i).right_inv hq]
  · intro j q hq
    by_cases hx : (G.c j).symm q ∈ (G.c i).source
    · have h : G.common j i q := ⟨hq,hx⟩
      apply (hδ.contDiffAt.comp q (G.dT h)).congr_of_eventuallyEq
      filter_upwards [G.near h] with r hr using hin _ hr.2
    · apply (contDiff_const (c := (0 : ℝ))).contDiffAt.congr_of_eventuallyEq
      exact ((G.c j).continuousAt_symm hq).tendsto.eventually (hz _ hx)
  · have h : Continuous (fun y : ℝ × M => V y.2 + y.1 * D y.2) :=
      (G.continuous.comp continuous_snd).add (continuous_fst.mul (hc.comp continuous_snd))
    suffices he : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ x ∈ (univ : Set M), 0 < V x + ε * D x by
      exact he.mono fun ε hε x => hε x (mem_univ _)
    apply isCompact_univ.eventually_forall_of_forall_eventually
    intro x _
    apply h.continuousAt.eventually
    exact eventually_gt_nhds (by simpa using G.pos x)

end PC6472.Multi.Geometry
