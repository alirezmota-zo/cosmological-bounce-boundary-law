import ManyLiouville
import ManyDensity

/-! A coordinate presentation of a compact Riemannian field space.
The potential and the frame coefficients are extended smoothly outside
small chart targets. The transition condition concerns the metric only.
No dynamics, measure or comparison rule is part of this structure. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ContDiff RealInnerProductSpace
namespace PC6472.Multi
open BallLaw

structure Geometry (M : Type) [TopologicalSpace M] (m : ℕ) (V : M → ℝ) where
  c : M → OpenPartialHomeomorph M (Fibre m)
  covers : ∀ i, i ∈ (c i).source
  connected : ∀ i, IsConnected (c i).source
  d : M → Chart (Fibre m)
  dom : ∀ i, (d i).U = (c i).target
  lc : ∀ i, (d i).Koszul
  U : M → Fibre m → ℝ
  smooth : ∀ i, ContDiff ℝ ∞ (U i)
  positive : ∀ i q, 0 < U i q
  agrees : ∀ i q, q ∈ (c i).target → U i q = V ((c i).symm q)
  w : M → Fibre m → ℝ
  dw : ∀ i, ContDiff ℝ ∞ (w i)
  weight : ∀ i q, q ∈ (c i).target → w i q = (d i).volumeWeight q
  lower : ∀ i, ∃ b : ℝ, 0 < b ∧ ∀ q ∈ (c i).target, b ≤ w i q
  transition : ∀ i j q, q ∈ (c i).target → (c i).symm q ∈ (c j).source →
    ContDiffAt ℝ ∞ (c j ∘ (c i).symm) q ∧
      ∃ O : Fibre m ≃ₗᵢ[ℝ] Fibre m, ∀ v,
        fderiv ℝ (c j ∘ (c i).symm) q ((d i).B q v) = (d j).B ((c j) ((c i).symm q)) (O v)

namespace Geometry
variable {M : Type} [TopologicalSpace M] {m : ℕ} {V : M → ℝ}
    (G : Geometry M m V) {i j k x : M} {q : Fibre m} {κ W : ℝ}

theorem value (hi : x ∈ (G.c i).source) : G.U i (G.c i x) = V x := by
  rw [G.agrees i _ ((G.c i).map_source hi), (G.c i).left_inv hi]

include G in
theorem pos (x : M) : 0 < V x := by
  rw [← G.value (G.covers x)]
  exact G.positive _ _

include G in
theorem continuous : Continuous V := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  have h := ((G.smooth x).continuous.continuousAt.comp ((G.c x).continuousAt (G.covers x)))
  apply h.congr
  filter_upwards [(G.c x).open_source.eventually_mem (G.covers x)] with y hy using G.value hy

theorem weight_pos (i : M) (q : Fibre m) (h : q ∈ (G.c i).target) : 0 < G.w i q := by
  rw [G.weight i q h]
  exact (G.d i).weight_pos (by rwa [G.dom])

def T (i j : M) := G.c j ∘ (G.c i).symm

def common (i j : M) (q : Fibre m) := q ∈ (G.c i).target ∧ (G.c i).symm q ∈ (G.c j).source

theorem near (h : G.common i j q) : ∀ᶠ r in 𝓝 q, G.common i j r :=
  ((G.c i).open_target.eventually_mem h.1).and
    (((G.c i).continuousAt_symm h.1).tendsto.eventually ((G.c j).open_source.eventually_mem h.2))

theorem target (h : G.common i j q) : G.T i j q ∈ (G.c j).target :=
  (G.c j).map_source h.2

theorem change_value (h : G.common i j q) : G.U j (G.T i j q) = G.U i q :=
  (G.value h.2).trans (G.agrees _ _ h.1).symm

theorem dT (h : G.common i j q) : ContDiffAt ℝ ∞ (G.T i j) q :=
  (G.transition i j q h.1 h.2).1

open Classical in
def R (i j : M) (q : Fibre m) : Fibre m ≃ₗᵢ[ℝ] Fibre m :=
  if h : G.common i j q then (G.transition i j q h.1 h.2).2.choose
  else LinearIsometryEquiv.refl ℝ _

def O (i j : M) (q : Fibre m) : Fibre m →L[ℝ] Fibre m :=
  (G.R i j q).toContinuousLinearEquiv.toContinuousLinearMap

theorem frame (h : G.common i j q) (v : Fibre m) :
    fderiv ℝ (G.T i j) q ((G.d i).B q v) = (G.d j).B (G.T i j q) (G.R i j q v) := by
  rw [R,dite_eq_left h]
  exact (G.transition i j q h.1 h.2).2.choose_spec v

theorem dO (h : G.common i j q) : ContDiffAt ℝ ∞ (G.O i j) q := by
  have ha := (G.d j).coframe_smooth (show G.T i j q ∈ (G.d j).U by rw [G.dom]; exact G.target h)
  have ht := G.dT h
  have ht' : ContDiffAt ℝ ∞ (fderiv ℝ (G.T i j)) q := ht.fderiv_right (by simp)
  apply ((ha.comp q ht).clm_comp (ht'.clm_comp (G.d i).dB.contDiffAt)).congr_of_eventuallyEq
  filter_upwards [G.near h] with r hr
  apply ContinuousLinearMap.ext
  intro v
  simp only [Function.comp_apply,ContinuousLinearMap.comp_apply,G.frame hr]
  exact ((G.d j).coframe_frame (by rw [G.dom]; exact G.target hr) _).symm

theorem chart_mark {z : Mark (Fibre m)} :
    inside (G.d i) κ (G.U i) z ↔
      z.1 ∈ (G.c i).target ∧ ‖z.2‖ < radius κ V ((G.c i).symm z.1) := by
  rw [inside,G.dom]
  exact and_congr_right fun h => by rw [G.agrees i _ h]; rfl


/-- The cocycle of orthonormal components follows by differentiating
the cocycle of position charts. -/
theorem cocycle (hi : x ∈ (G.c i).source) (hj : x ∈ (G.c j).source)
    (hk : x ∈ (G.c k).source) (p : Fibre m) :
    G.R j k (G.c j x) (G.R i j (G.c i x) p) = G.R i k (G.c i x) p := by
  have h₁ : G.common i j (G.c i x) := ⟨(G.c i).map_source hi, by rwa [(G.c i).left_inv hi]⟩
  have h₂ : G.common j k (G.c j x) := ⟨(G.c j).map_source hj, by rwa [(G.c j).left_inv hj]⟩
  have h₃ : G.common i k (G.c i x) := ⟨h₁.1, by rwa [(G.c i).left_inv hi]⟩
  have tij : G.T i j (G.c i x) = G.c j x := by simp [T,(G.c i).left_inv hi]
  have tjk : G.T j k (G.c j x) = G.c k x := by simp [T,(G.c j).left_inv hj]
  have tik : G.T i k (G.c i x) = G.c k x := by simp [T,(G.c i).left_inv hi]
  have he : G.T j k ∘ G.T i j =ᶠ[𝓝 (G.c i x)] G.T i k := by
    filter_upwards [G.near h₁] with y hy
    simp [T,(G.c j).left_inv hy.2]
  have hD : DifferentiableAt ℝ (G.T j k) (G.T i j (G.c i x)) := by
    rw [tij]; exact (G.dT h₂).differentiableAt (by simp)
  have h := he.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp _ hD ((G.dT h₁).differentiableAt (by simp))] at h
  have ha := DFunLike.congr_fun h ((G.d i).B (G.c i x) p)
  rw [ContinuousLinearMap.comp_apply,G.frame h₁,tij,G.frame h₂,tjk,G.frame h₃,tik] at ha
  exact ((G.d k).basis _ (by rw [G.dom]; exact (G.c k).map_source hk)).1 ha

end Geometry
end PC6472.Multi
