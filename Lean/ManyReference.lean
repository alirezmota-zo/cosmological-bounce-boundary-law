import ManyGeometry
import ManyChange
import ManyOverlap

/-! The reference frame can be chosen measurably on a finite subcover. -/
noncomputable section
open Set Filter MeasureTheory Topology
open scoped ContDiff RealInnerProductSpace
namespace PC6472.Multi
open BallLaw
namespace Geometry
variable {M : Type} [TopologicalSpace M] {m : ℕ} {V : M → ℝ}
    (G : Geometry M m V) {i j k x : M} {q : Fibre m} {κ : ℝ}

theorem compatible (h : G.common i j q) :
    CompatibleAt (G.d i) (G.d j) (G.T i j) (G.O i j) (G.U i) (G.U j) q := by
  have h₁ : q ∈ (G.d i).U := by rw [G.dom]; exact h.1
  have h₂ : G.T i j q ∈ (G.d j).U := by rw [G.dom]; exact G.target h
  have hs : Function.Surjective (G.O i j q) := (G.R i j q).surjective
  have hi : ∀ r u v, ⟪G.O i j r u,G.O i j r v⟫ = ⟪u,v⟫ :=
    fun r u v => (G.R i j r).inner_map_map u v
  exact ⟨h₁,h₂,G.dT h,G.dO h,hi q,hs,G.frame h,(G.near h).mono fun _ => G.change_value,
    connection_transition (G.lc i) (G.lc j) h₁ h₂ (G.dT h) (G.dO h)
      (Eventually.of_forall hi) hs ((G.near h).mono fun _ => G.frame)⟩

variable [MeasurableSpace M] [BorelSpace M]

open Classical in
def step (i k x : M) : Fibre m ≃ₗᵢ[ℝ] Fibre m :=
  if x ∈ (G.c i).source ∩ (G.c k).source then G.R i k (G.c i x)
  else LinearIsometryEquiv.refl ℝ _

theorem step_measurable (i k : M) : Measurable (reframe (G.step i k)) := by
  classical
  let S : Set (M × Fibre m) := Prod.fst ⁻¹' ((G.c i).source ∩ (G.c k).source)
  let f : M × Fibre m → M × Fibre m := fun z => (z.1,G.O i k (G.c i z.1) z.2)
  have hc : ContinuousOn f S := by
    intro z hz
    have hm : G.common i k (G.c i z.1) :=
      ⟨(G.c i).map_source hz.1,by rw [(G.c i).left_inv hz.1]; exact hz.2⟩
    exact (continuousAt_fst.prodMk ((((G.dO hm).continuousAt.comp
      ((G.c i).continuousAt hz.1)).comp continuousAt_fst).clm_apply
        continuousAt_snd)).continuousWithinAt
  have he : reframe (G.step i k) = S.piecewise f id := by
    ext1 z
    by_cases h : z.1 ∈ (G.c i).source ∩ (G.c k).source <;>
      simp only [S, Set.piecewise, mem_preimage,reframe,step,h,ite_true,ite_false] <;> rfl
  rw [he]
  exact hc.measurable_piecewise continuous_id.continuousOn
    (((G.c i).open_source.inter (G.c k).open_source).measurableSet.preimage measurable_fst)


def Consistent (e : M → M → Fibre m ≃ₗᵢ[ℝ] Fibre m) (x : M) : Prop :=
  ∀ i j, x ∈ (G.c i).source → x ∈ (G.c j).source → ∀ p,
    e j x (G.R i j (G.c i x) p) = e i x p

theorem partial_reference (s : Finset M) :
    ∃ e : M → M → Fibre m ≃ₗᵢ[ℝ] Fibre m, (∀ i, Measurable (reframe (e i))) ∧
      ∀ x ∈ ⋃ k ∈ s, (G.c k).source, G.Consistent e x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨fun _ _ => LinearIsometryEquiv.refl ℝ _, fun _ => measurable_id, by simp⟩
  | @insert k s _ ih =>
    obtain ⟨e,he,hc⟩ := ih
    let e' := fun i => (G.c k).source.piecewise (G.step i k) (e i)
    refine ⟨e',?_,?_⟩
    · intro i
      have heq : reframe (e' i) =
          (Prod.fst ⁻¹' (G.c k).source : Set (M × Fibre m)).piecewise
            (reframe (G.step i k)) (reframe (e i)) := by
        ext1 z
        by_cases h : z.1 ∈ (G.c k).source <;> simp [e', reframe,piecewise,h]
      rw [heq]
      exact Measurable.piecewise ((G.c k).open_source.measurableSet.preimage measurable_fst)
        (G.step_measurable i k) (he i)
    · intro x hx i j hi hj p
      by_cases h : x ∈ (G.c k).source
      · simp only [e',piecewise,ite_true,h,step,mem_inter_iff,hi,hj,and_self]
        exact G.cocycle hi hj h p
      · simp only [e',piecewise,ite_false,h]
        exact hc x (by simpa [h] using hx) i j hi hj p

structure Reference where
  e : M → M → Fibre m ≃ₗᵢ[ℝ] Fibre m
  measurable : ∀ i, Measurable (reframe (e i))
  consistent : ∀ x, G.Consistent e x

theorem reference_exists [CompactSpace M] : Nonempty G.Reference := by
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover (fun i => (G.c i).source)
    (fun i => (G.c i).open_source) (fun x _ => mem_iUnion.mpr ⟨x,G.covers x⟩)
  obtain ⟨e,he,hc⟩ := G.partial_reference s
  exact ⟨e,he,fun x => hc x (hs (mem_univ x))⟩


namespace Reference
variable {G} (A : G.Reference) {p : Fibre m}

def coordinates (i x : M) (p : Fibre m) : Mark (Fibre m) :=
  (G.c i x, (A.e i x).symm p)

omit [BorelSpace M] in
theorem inside_coordinates (hi : x ∈ (G.c i).source) (hm : ‖p‖ < radius κ V x) :
    inside (G.d i) κ (G.U i) (A.coordinates i x p) := by
  rw [G.chart_mark]
  exact ⟨(G.c i).map_source hi,by simpa [coordinates,(G.c i).left_inv hi] using hm⟩

omit [BorelSpace M] in
theorem coordinates_change (hi : x ∈ (G.c i).source) (hj : x ∈ (G.c j).source) :
    changeMark (G.T i j) (G.O i j) (A.coordinates i x p) = A.coordinates j x p := by
  refine Prod.ext (by simp [changeMark,coordinates,T,(G.c i).left_inv hi]) ?_
  apply (A.e j x).injective
  change A.e j x (G.R i j (G.c i x) ((A.e i x).symm p)) = A.e j x ((A.e j x).symm p)
  rw [A.consistent x i j hi hj,LinearIsometryEquiv.apply_symm_apply,
    LinearIsometryEquiv.apply_symm_apply]

omit [BorelSpace M] in
theorem enters (hk : 0 < κ) (hi : x ∈ (G.c i).source) (hm : ‖p‖ < radius κ V x) :
    Enters (G.d i) κ (G.U i) (A.coordinates i x p) :=
  matching hk (G.smooth i) (G.positive i) (A.inside_coordinates hi hm)


omit [BorelSpace M] in
theorem same_germ (hk : 0 < κ) (hi : x ∈ (G.c i).source) (hj : x ∈ (G.c j).source)
    (hm : ‖p‖ < radius κ V x) {b a : ℝ → State (Fibre m)}
    (hx : Datum κ (G.U i) (A.coordinates i x p) (b 0))
    (hy : Datum κ (G.U j) (A.coordinates j x p) (a 0))
    (hs : ∀ᶠ t in 𝓝 0, Solves (G.d i) κ (G.U i) b t)
    (hr : ∀ᶠ t in 𝓝 0, Solves (G.d j) κ (G.U j) a t) :
    changeState (G.T i j) (G.O i j) ∘ b =ᶠ[𝓝 0] a := by
  have hu : G.common i j (G.c i x) :=
    ⟨(G.c i).map_source hi, by rwa [(G.c i).left_inv hi]⟩
  rw [← A.coordinates_change hi hj] at hy
  exact matching_change hk (G.smooth j) (G.positive j) (A.inside_coordinates hi hm)
    ((G.near hu).mono fun _ => G.compatible) hx hy hs hr

end Reference
end Geometry
end PC6472.Multi
