import ManyLiouville
import ManyKoszul

/-!
# Smooth local presentations of field data

Smoothness of each original coefficient is required throughout some
neighbourhood of the base point. The chart is then shrunk to an open
ball on which global smooth extensions give the original geometry.
-/
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff RealInnerProductSpace
namespace PC6472.Multi

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {B : E → E →L[ℝ] E} {K : E → E →L[ℝ] E →L[ℝ] E}
    {V : E → ℝ} {q : E} {S : Set E}

/-- Represent a scalar differential by its vector of frame components. -/
private theorem dual_map (hB : ContDiff ℝ ∞ B) :
    ∃ J : E → Cov E →L[ℝ] E, ContDiff ℝ ∞ J ∧
      ∀ x b v, ⟪J x b,v⟫ = b (B x v) := by
  let L : Cov E →L[ℝ] E :=
    (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.toContinuousLinearMap
  let T : (E →L[ℝ] E) →L[ℝ] (E →L[ℝ] E) :=
    (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := E) (F := E)).toContinuousLinearEquiv.toContinuousLinearMap
  refine ⟨fun x => (T (B x)).comp L,(T.contDiff.comp hB).clm_comp contDiff_const,?_⟩
  intro x b v
  change ⟪ContinuousLinearMap.adjoint (B x) (L b),v⟫ = b (B x v)
  rw [ContinuousLinearMap.adjoint_inner_left]
  exact InnerProductSpace.toDual_symm_apply (x := B x v) (y := b)

private theorem positive_extension (hv : ∀ᶠ r in 𝓝 q, ContDiffAt ℝ ∞ V r) (hp : 0 < V q) :
    ∃ U : E → ℝ, ContDiff ℝ ∞ U ∧ (∀ r, 0 < U r) ∧ U =ᶠ[𝓝 q] V := by
  have hpos : ∀ᶠ r in 𝓝 q, 0 < V r :=
    hv.self_of_nhds.continuousAt.tendsto.eventually (eventually_gt_nhds hp)
  have hl : ∀ᶠ r in 𝓝 q, ContDiffAt ℝ ∞ (fun x => Real.log (V x)) r := by
    filter_upwards [hv,hpos] with r hr hp' using hr.log hp'.ne'
  obtain ⟨g,hg,he⟩ := Flow.extend hl
  refine ⟨fun r => Real.exp (g r),hg.exp,fun _ => Real.exp_pos _,?_⟩
  filter_upwards [he,hpos] with r hr hr'
  rw [hr,Real.exp_log hr']

private theorem frame_extension (hs : ∀ᶠ r in 𝓝 q, ContDiffAt ℝ ∞ B r)
    (hi : Function.Bijective (B q)) (hK : ∀ᶠ r in 𝓝 q, ContDiffAt ℝ ∞ K r)
    (hk : ∀ᶠ r in 𝓝 q, ∀ u v w : E, 2 * ⟪K r u v,w⟫ =
      ⟪frameBracket B r u v,w⟫ - ⟪frameBracket B r v w,u⟫ + ⟪frameBracket B r w u,v⟫) :
    ∃ d : Chart E, q ∈ d.U ∧ EqOn d.B B d.U ∧ EqOn d.K K d.U ∧ d.Koszul := by
  obtain ⟨A,hA,he⟩ := Flow.extend hs
  obtain ⟨C,hC,hc⟩ := Flow.extend hK
  obtain ⟨J,hJ,hj⟩ := dual_map hA
  have hi' : (B q).IsInvertible :=
    ⟨(LinearEquiv.ofBijective (B q).toLinearMap hi).toContinuousLinearEquiv,rfl⟩
  have hinv : ∀ᶠ r in 𝓝 q, Function.Bijective (B r) := by
    filter_upwards [hs.self_of_nhds.continuousAt.tendsto.eventually hi'.eventually_nhds]
      with r hr using hr.bijective
  have hal : ∀ᶠ r in 𝓝 q, A r = B r ∧ C r = K r ∧ Function.Bijective (A r) ∧
      ∀ u v w : E, 2 * ⟪C r u v,w⟫ =
        ⟪frameBracket A r u v,w⟫ - ⟪frameBracket A r v w,u⟫ + ⟪frameBracket A r w u,v⟫ := by
    filter_upwards [he,hc,hinv,he.fderiv (𝕜 := ℝ),hk] with r hr hr' hi' hd hh
    refine ⟨hr,hr',hr.symm ▸ hi',?_⟩
    simpa only [frameBracket,hr,hr',hd] using hh
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp hal
  have hkos : KoszulOn (ball q r) A C := fun _ h => (hsub h).2.2.2
  let d := Chart.ofKoszul isOpen_ball J hA hJ hC (fun _ h => (hsub h).2.2.1)
    (fun x _ => hj x) hkos
  exact ⟨d,mem_ball_self hr,fun _ h => (hsub h).1,fun _ h => (hsub h).2.1,hkos⟩

/-- It suffices to work on a small ball. Smoothness holds locally in a
common neighbourhood for all orders, as for smooth maps on an open set. -/
theorem local_presentation (hS : S ∈ 𝓝 q)
    (hs : ∀ᶠ r in 𝓝 q, ContDiffAt ℝ ∞ B r) (hi : Function.Bijective (B q))
    (hv : ∀ᶠ r in 𝓝 q, ContDiffAt ℝ ∞ V r) (hp : 0 < V q)
    (hK : ∀ᶠ r in 𝓝 q, ContDiffAt ℝ ∞ K r)
    (hk : ∀ᶠ r in 𝓝 q, ∀ u v w : E, 2 * ⟪K r u v,w⟫ =
      ⟪frameBracket B r u v,w⟫ - ⟪frameBracket B r v w,u⟫ + ⟪frameBracket B r w u,v⟫) :
    ∃ (d : Chart E) (U w : E → ℝ), q ∈ d.U ∧ d.U ⊆ S ∧ IsConnected d.U ∧
      EqOn d.B B d.U ∧ d.Koszul ∧ ContDiff ℝ ∞ U ∧ (∀ r, 0 < U r) ∧ EqOn U V d.U ∧
      ContDiff ℝ ∞ w ∧ EqOn w d.volumeWeight d.U ∧ (∃ b : ℝ, 0 < b ∧ ∀ r ∈ d.U, b ≤ w r) := by
  obtain ⟨D,hq,hB,_,hD⟩ := frame_extension hs hi hK hk
  obtain ⟨U,hU,hpos,he⟩ := positive_extension hv hp
  have hreg : ∀ᶠ r in 𝓝 q, ContDiffAt ℝ ∞ D.volumeWeight r :=
    (D.op.eventually_mem hq).mono fun _ h => D.weight_smooth h
  obtain ⟨w,hw,hw'⟩ := Flow.extend hreg
  have hwq : 0 < w q := by rw [hw'.eq_of_nhds]; exact D.weight_pos hq
  have hlo : ∀ᶠ r in 𝓝 q, w q / 2 < w r :=
    (hw.continuous.tendsto q).eventually (eventually_gt_nhds (half_lt_self hwq))
  have hall : ∀ᶠ r in 𝓝 q, r ∈ S ∧ r ∈ D.U ∧ U r = V r ∧
      w r = D.volumeWeight r ∧ w q / 2 < w r :=
    (eventually_mem_set.mpr hS).and ((D.op.eventually_mem hq).and (he.and (hw'.and hlo)))
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp hall
  have hsmall : ball q r ⊆ D.U := fun _ h => (hsub h).2.1
  have hkos : KoszulOn (ball q r) D.B D.K := fun p h => hD p (hsmall h)
  let d := Chart.ofKoszul isOpen_ball D.J D.dB D.dJ D.dK
    (fun p h => D.basis p (hsmall h)) (fun p h => D.dual p (hsmall h)) hkos
  have hcon : IsConnected (ball q r) :=
    (convex_ball q r).isConnected ⟨q,mem_ball_self hr⟩
  exact ⟨d,U,w,mem_ball_self hr,fun _ h => (hsub h).1,hcon,hB.mono hsmall,hkos,
    hU,hpos,fun _ h => (hsub h).2.2.1,hw,fun _ h => (hsub h).2.2.2.1,
    w q / 2,half_pos hwq,fun _ h => (hsub h).2.2.2.2.le⟩

/-- The independent data are the frame and the positive potential.
The connection coefficients are obtained from the frame. -/
theorem local_presentation_of_frame (hS : S ∈ 𝓝 q)
    (hs : ∀ᶠ r in 𝓝 q, ContDiffAt ℝ ∞ B r) (hi : Function.Bijective (B q))
    (hv : ∀ᶠ r in 𝓝 q, ContDiffAt ℝ ∞ V r) (hp : 0 < V q) :
    ∃ (d : Chart E) (U w : E → ℝ), q ∈ d.U ∧ d.U ⊆ S ∧ IsConnected d.U ∧
      EqOn d.B B d.U ∧ d.Koszul ∧ ContDiff ℝ ∞ U ∧ (∀ r, 0 < U r) ∧ EqOn U V d.U ∧
      ContDiff ℝ ∞ w ∧ EqOn w d.volumeWeight d.U ∧ (∃ b : ℝ, 0 < b ∧ ∀ r ∈ d.U, b ≤ w r) := by
  obtain ⟨K,hK,hk⟩ := exists_koszul hs hi
  exact local_presentation hS hs hi hv hp hK hk

end PC6472.Multi
