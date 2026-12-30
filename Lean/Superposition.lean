import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Differentiating postcomposition in the uniform norm

For a compact parameter space K and a smooth map f between real normed
spaces the substitution x ↦ f ∘ x is smooth on continuous K-indexed paths.
Continuity of Df is used uniformly near the compact image of each path.
Neither global derivative bounds nor finite dimensionality are needed.
-/

noncomputable section
open Set Filter Metric Asymptotics
open scoped ContDiff Topology

namespace PC6472.Superposition

universe u v

variable {K : Type v} [TopologicalSpace K] [CompactSpace K]
  {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Pointwise application of a continuous family of bounded operators,
bundled as a bounded bilinear map. -/
def applyFamily : C(K, E →L[ℝ] F) →L[ℝ] C(K, E) →L[ℝ] C(K, F) := by
  let B : C(K, E →L[ℝ] F) →ₗ[ℝ] C(K, E) →ₗ[ℝ] C(K, F) :=
    LinearMap.mk₂ ℝ
      (fun L h => ⟨fun t => L t (h t), L.continuous.clm_apply h.continuous⟩)
      (fun _ _ _ => by ext t; rfl)
      (fun _ _ _ => by ext t; rfl)
      (fun L h k => by ext t; exact map_add (L t) (h t) (k t))
      (fun c L h => by ext t; exact map_smul (L t) c (h t))
  have hB : ∀ L h, ‖B L h‖ ≤ 1 * ‖L‖ * ‖h‖ := by
    intro L h
    rw [one_mul]
    refine (ContinuousMap.norm_le (B L h) (mul_nonneg (norm_nonneg L) (norm_nonneg h))).mpr ?_
    intro t
    exact ((L t).le_opNorm (h t)).trans
      (mul_le_mul (L.norm_coe_le_norm t) (h.norm_coe_le_norm t)
        (norm_nonneg _) (norm_nonneg _))
  exact LinearMap.mkContinuous₂ (σ₁₃ := RingHom.id ℝ) (σ₂₃ := RingHom.id ℝ)
    (E := C(K, E →L[ℝ] F)) (F := C(K, E)) (G := C(K, F)) B 1 hB

@[simp] theorem applyFamily_apply (L : C(K, E →L[ℝ] F)) (h : C(K, E)) (t : K) :
    applyFamily L h t = L t (h t) := rfl

/-- The derivative estimate holds in the supremum norm, including at a
constant path or when the compact parameter space is empty. -/
theorem hasFDerivAt_postcomp {f : E → F} (hd : Differentiable ℝ f)
    (hc : Continuous (fderiv ℝ f)) (x : C(K, E)) :
    HasFDerivAt (fun y : C(K, E) => (⟨f, hd.continuous⟩ : C(E, F)).comp y)
      (applyFamily ((⟨fderiv ℝ f, hc⟩ : C(E, E →L[ℝ] F)).comp x)) x := by
  rw [hasFDerivAt_iff_isLittleO, isLittleO_iff]
  intro ε hε
  have hu := (isCompact_range x.continuous).uniformContinuousAt_of_continuousAt
    (fderiv ℝ f) (fun _ _ => hc.continuousAt) (dist_mem_uniformity hε)
  obtain ⟨δ, hδ, hs⟩ := mem_uniformity_dist.mp hu
  filter_upwards [ball_mem_nhds x hδ] with y hy
  refine (ContinuousMap.norm_le _ (mul_nonneg hε.le (norm_nonneg _))).mpr ?_
  intro t
  have ht : y t ∈ ball (x t) δ :=
    lt_of_le_of_lt (ContinuousMap.dist_apply_le_dist t) hy
  have hb : ∀ z ∈ ball (x t) δ, ‖fderiv ℝ f z - fderiv ℝ f (x t)‖ ≤ ε := by
    intro z hz
    have he : dist (fderiv ℝ f (x t)) (fderiv ℝ f z) < ε :=
      hs ((dist_comm (x t) z).trans_lt hz) (mem_range_self t)
    rw [dist_comm, dist_eq_norm] at he
    exact he.le
  exact ((convex_ball (x t) δ).norm_image_sub_le_of_norm_fderiv_le'
    (fun z _ => hd z) hb (mem_ball_self hδ) ht).trans
    (mul_le_mul_of_nonneg_left ((y - x).norm_coe_le_norm t) hε.le)

/-- Pointwise derivative for any positive order of regularity. -/
theorem fderiv_postcomp_apply_of_ne_zero {f : E → F} {n : ℕ∞ω} (hf : ContDiff ℝ n f)
    (hn : n ≠ 0) (x h : C(K, E)) (t : K) :
    (fderiv ℝ (fun y : C(K, E) => (⟨f, hf.continuous⟩ : C(E, F)).comp y) x h) t =
      fderiv ℝ f (x t) (h t) := by
  rw [(hasFDerivAt_postcomp (hf.differentiable hn) (hf.continuous_fderiv hn) x).fderiv]
  rfl

theorem fderiv_postcomp_apply {f : E → F} (hf : ContDiff ℝ ∞ f)
    (x h : C(K, E)) (t : K) :
    (fderiv ℝ (fun y : C(K, E) => (⟨f, hf.continuous⟩ : C(E, F)).comp y) x h) t =
      fderiv ℝ f (x t) (h t) :=
  fderiv_postcomp_apply_of_ne_zero hf (by simp) x h t

/-- Smoothness through any prescribed finite order. -/
theorem contDiff_postcomp_nat (K : Type v) [TopologicalSpace K] [CompactSpace K]
    (n : ℕ) {f : E → F} (hf : ContDiff ℝ n f) :
    ContDiff ℝ n (fun x : C(K, E) => (⟨f, hf.continuous⟩ : C(E, F)).comp x) := by
  induction n generalizing F with
  | zero =>
    rw (occs := .pos [1]) [Nat.cast_zero, contDiff_zero]
    exact (⟨f, hf.continuous⟩ : C(E, F)).continuous_postcomp
  | succ n ih =>
    rw (occs := .pos [1]) [Nat.cast_succ, contDiff_succ_iff_fderiv]
    have h₁ : ContDiff ℝ ((n : ℕ∞ω) + 1) f := by simpa only [Nat.cast_succ] using hf
    obtain ⟨hd, -, hdf⟩ := contDiff_succ_iff_fderiv.mp h₁
    refine ⟨fun x => (hasFDerivAt_postcomp hd hdf.continuous x).differentiableAt,
      by simp, ?_⟩
    have he : fderiv ℝ (fun x : C(K, E) => (⟨f, hf.continuous⟩ : C(E, F)).comp x) =
        applyFamily ∘ (fun x : C(K, E) =>
          (⟨fderiv ℝ f, hdf.continuous⟩ : C(E, E →L[ℝ] F)).comp x) := by
      funext x
      exact (hasFDerivAt_postcomp hd hdf.continuous x).fderiv
    rw [he]
    exact applyFamily.contDiff.comp (ih hdf)

/-- Smoothness of the substitution operator on the path space. -/
theorem contDiff_postcomp (K : Type v) [TopologicalSpace K] [CompactSpace K]
    {f : E → F} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun x : C(K, E) => (⟨f, hf.continuous⟩ : C(E, F)).comp x) :=
  contDiff_infty.mpr fun n => contDiff_postcomp_nat K n (contDiff_infty.mp hf n)

end PC6472.Superposition
