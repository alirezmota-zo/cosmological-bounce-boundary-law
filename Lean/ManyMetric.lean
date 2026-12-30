import ManyGeometry
import ManyPresentation
import ManyOrthonormal

/-! A Riemannian metric and a potential given by their smooth local
coefficients. The same charts restricted to smaller open sets provide
the field geometry used in the probability argument. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff RealInnerProductSpace
namespace PC6472.Multi
open BallLaw

structure Riemannian (M : Type) [TopologicalSpace M] (m : ℕ) (V : M → ℝ) where
  c : M → OpenPartialHomeomorph M (Fibre m)
  covers : ∀ i, i ∈ (c i).source
  g : M → Fibre m → Fibre m →L[ℝ] Fibre m →L[ℝ] ℝ
  smooth : ∀ i q, q ∈ (c i).target → ContDiffAt ℝ ∞ (g i) q
  metric : ∀ i q, q ∈ (c i).target →
    (∀ u v, g i q u v = g i q v u) ∧ (∀ u, u ≠ 0 → 0 < g i q u u)
  potential : ∀ i q, q ∈ (c i).target → ContDiffAt ℝ ∞ (V ∘ (c i).symm) q
  pos : ∀ x, 0 < V x
  transition : ∀ i j q, q ∈ (c i).target → (c i).symm q ∈ (c j).source →
    let T := c j ∘ (c i).symm
    ContDiffAt ℝ ∞ T q ∧ ∀ u v, g j (T q) (fderiv ℝ T q u) (fderiv ℝ T q v) = g i q u v

namespace Riemannian
variable {M : Type} [TopologicalSpace M] {m : ℕ} {V : M → ℝ} (D : Riemannian M m V)

def Presents (G : Geometry M m V) : Prop :=
  ∀ i, (G.c i).source ⊆ (D.c i).source ∧ (G.c i).target ⊆ (D.c i).target ∧
    (⇑(G.c i)) = (D.c i) ∧ (⇑(G.c i).symm) = (D.c i).symm ∧
    ∀ q ∈ (G.c i).target, ∀ a b, (G.d i).metric q a b = D.g i q a b

private theorem rotation {d e : Chart (Fibre m)} {q r : Fibre m}
    (hu : q ∈ d.U) (hv : r ∈ e.U) (L : Fibre m →L[ℝ] Fibre m)
    (h : ∀ u v, e.metric r (L u) (L v) = d.metric q u v) :
    ∃ O : Fibre m ≃ₗᵢ[ℝ] Fibre m, ∀ v, L (d.B q v) = e.B r (O v) := by
  let A := (e.coframe r).comp (L.comp (d.B q))
  have ha : ∀ u v, ⟪A u,A v⟫ = ⟪u,v⟫ :=
    fun u v => (h (d.B q u) (d.B q v)).trans (d.metric_frame hu u v)
  let O := (A.toLinearMap.isometryOfInner ha).toLinearIsometryEquiv rfl
  exact ⟨O,fun v => (e.frame_coframe hv (L (d.B q v))).symm⟩

private theorem restrict_connected (e : OpenPartialHomeomorph M (Fibre m))
    (d : Chart (Fibre m)) (hs : d.U ⊆ e.target) (hc : IsConnected d.U) :
    IsConnected (e.symm.restrOpen d.U d.op).symm.source := by
  have he : (e.symm.restrOpen d.U d.op).symm.source = e.symm '' d.U := by
    change e.source ∩ e ⁻¹' d.U = _
    ext x
    constructor
    · intro h
      exact ⟨e x,h.2,e.left_inv h.1⟩
    · rintro ⟨y,hy,rfl⟩
      exact ⟨e.map_target (hs hy),show e (e.symm y) ∈ d.U by rwa [e.right_inv (hs hy)]⟩
  rw [he]
  exact hc.image e.symm (e.symm.continuousOn.mono hs)


theorem local_metric (i : M) :
    ∃ (d : Chart (Fibre m)) (U w : Fibre m → ℝ),
      D.c i i ∈ d.U ∧ d.U ⊆ (D.c i).target ∧ IsConnected d.U ∧
      (∀ q ∈ d.U, ∀ a b, d.metric q a b = D.g i q a b) ∧ d.Koszul ∧
      ContDiff ℝ ∞ U ∧ (∀ r, 0 < U r) ∧ EqOn U (V ∘ (D.c i).symm) d.U ∧
      ContDiff ℝ ∞ w ∧ EqOn w d.volumeWeight d.U ∧ (∃ b : ℝ, 0 < b ∧ ∀ r ∈ d.U, b ≤ w r) := by
  have ht := (D.c i).open_target.eventually_mem ((D.c i).map_source (D.covers i))
  obtain ⟨B,hB⟩ := local_orthonormal (ht.mono (D.smooth i)) (ht.mono (D.metric i))
  let S := {r | r ∈ (D.c i).target ∧ ∀ u v, D.g i r (B r u) (B r v) = ⟪u,v⟫}
  have hs : S ∈ 𝓝 (D.c i i) := (ht.and (hB.mono fun _ h => h.2.2))
  obtain ⟨d,U,w,h₀,h₁,h₂,h₃,hr⟩ := local_presentation_of_frame hs
    (hB.mono fun _ h => h.1) (hB.self_of_nhds.2.1) (ht.mono (D.potential i)) (D.pos _)
  refine ⟨d,U,w,h₀,fun _ h => (h₁ h).1,h₂,?_,hr⟩
  intro q hq a b
  obtain ⟨u,rfl⟩ := (d.basis q hq).2 a
  obtain ⟨v,rfl⟩ := (d.basis q hq).2 b
  rw [d.metric_frame hq,h₃ hq]
  exact ((h₁ hq).2 u v).symm

/-- No frame, connection, extension, reference frame or volume is
supplied by the caller. The chart index is the point to be covered. -/
theorem geometry_exists : ∃ G : Geometry M m V, D.Presents G := by
  choose d U w h₀ h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ using D.local_metric
  let c := fun i => ((D.c i).symm.restrOpen (d i).U (d i).op).symm
  have hd : ∀ i, (d i).U = (c i).target :=
    fun i => (inter_eq_self_of_subset_right (h₁ i)).symm
  have hs : ∀ i, (c i).source ⊆ (D.c i).source := fun _ _ h => h.1
  have ht : ∀ i, (c i).target ⊆ (D.c i).target := fun i => by rw [← hd]; exact h₁ i
  refine ⟨⟨c,fun i => ⟨D.covers i,h₀ i⟩,fun i => restrict_connected _ _ (h₁ i) (h₂ i),
    d,hd,h₄,U,h₅,h₆,fun i q h => h₇ i (by rwa [hd]),w,h₈,
    fun i q h => h₉ i (by rwa [hd]),fun i => by rw [← hd]; exact h₁₀ i,?_⟩,?_⟩
  · intro i j q hq hx
    obtain ⟨hc,hm⟩ := D.transition i j q (ht i hq) (hs j hx)
    have hq' : q ∈ (d i).U := by rwa [hd]
    have hr' : c j ((c i).symm q) ∈ (d j).U := by rw [hd]; exact (c j).map_source hx
    refine ⟨hc,rotation hq' hr' _ ?_⟩
    intro a b
    rw [h₃ j _ hr',h₃ i _ hq']
    exact hm a b
  · intro i
    exact ⟨hs i,ht i,rfl,rfl,fun q hq => h₃ i q (by rwa [hd])⟩

end Riemannian
end PC6472.Multi
