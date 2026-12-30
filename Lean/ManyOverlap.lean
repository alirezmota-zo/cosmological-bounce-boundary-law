import ManyConnection

/-!
# Change of the moving-frame connection on an overlap

Differentiation of the frame comparison produces a Hessian of the
coordinate transition. Its symmetry and the absence of torsion make the
difference of the two expressions for covariant differentiation symmetric.
The derivative of the orthogonality equation makes it skew in the other
pair of slots after lowering an index. The two symmetries force agreement.
-/

noncomputable section
open Set Filter Topology
open scoped ContDiff RealInnerProductSpace
namespace PC6472.Multi

section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {d e : Chart E} {T : E → E} {O : E → E →L[ℝ] E} {q : E}

private theorem frame_differential (hT : ContDiffAt ℝ ∞ T q) (hO : ContDiffAt ℝ ∞ O q)
    (hb : ∀ᶠ x in 𝓝 q, ∀ v : E, fderiv ℝ T x (d.B x v) = e.B (T x) (O x v))
    (v w : E) :
    fderiv ℝ T q (fderiv ℝ d.B q (d.B q v) w) +
      fderiv ℝ (fderiv ℝ T) q (d.B q v) (d.B q w) =
    e.B (T q) (fderiv ℝ O q (d.B q v) w) +
      fderiv ℝ e.B (T q) (e.B (T q) (O q v)) (O q w) := by
  have hleft := ((hT.fderiv_right (m := ∞) (by simp)).differentiableAt
    (by simp)).hasFDerivAt.clm_apply
      ((d.dB.differentiable (by simp) q).hasFDerivAt.clm_apply (hasFDerivAt_const w q))
  have hright := ((e.dB.differentiable (by simp) (T q)).hasFDerivAt.comp q
    (hT.differentiableAt (by simp)).hasFDerivAt).clm_apply
      ((hO.differentiableAt (by simp)).hasFDerivAt.clm_apply (hasFDerivAt_const w q))
  have hf : (fun x => fderiv ℝ T x (d.B x w)) =ᶠ[𝓝 q] fun x => e.B (T x) (O x w) :=
    hb.mono fun _ hx => hx w
  have h := hleft.unique (hright.congr_of_eventuallyEq hf)
  have he := DFunLike.congr_fun h (d.B q v)
  simpa [hb.self_of_nhds v] using he

private theorem orthogonal_differential (hO : ContDiffAt ℝ ∞ O q)
    (hi : ∀ᶠ x in 𝓝 q, ∀ u v : E, ⟪O x u,O x v⟫ = ⟪u,v⟫) (a u v : E) :
    ⟪O q u, fderiv ℝ O q a v⟫ + ⟪fderiv ℝ O q a u,O q v⟫ = 0 := by
  have h (b : E) := (hO.differentiableAt (by simp)).hasFDerivAt.clm_apply (hasFDerivAt_const b q)
  have hx : (fun x => ⟪O x u,O x v⟫) =ᶠ[𝓝 q] fun _ => ⟪u,v⟫ :=
    hi.mono fun _ he => he u v
  have hd := ((h u).inner ℝ (h v)).unique
    ((hasFDerivAt_const ⟪u,v⟫ q).congr_of_eventuallyEq hx)
  simpa using DFunLike.congr_fun hd a

private def discrepancy (d e : Chart E) (T : E → E) (O : E → E →L[ℝ] E) (q v w : E) : E :=
  e.K (T q) (O q v) (O q w) + fderiv ℝ O q (d.B q v) w - O q (d.K q v w)

private theorem discrepancy_skew (hd : d.Koszul) (he : e.Koszul)
    (hu : q ∈ d.U) (hv : T q ∈ e.U) (hO : ContDiffAt ℝ ∞ O q)
    (hi : ∀ᶠ x in 𝓝 q, ∀ u v : E, ⟪O x u,O x v⟫ = ⟪u,v⟫) (a u v : E) :
    ⟪discrepancy d e T O q a u,O q v⟫ + ⟪O q u,discrepancy d e T O q a v⟫ = 0 := by
  simp only [discrepancy, inner_sub_left, inner_sub_right, inner_add_left, inner_add_right,
    hi.self_of_nhds]
  linarith only [orthogonal_differential hO hi (d.B q a) u v, KoszulOn.skew hd hu a u v,
    KoszulOn.skew he hv (O q a) (O q u) (O q v)]

omit [InnerProductSpace ℝ E] in
private theorem regroup (a b c x y h : E) (eq : x + h = b + y) :
    a + b - c = a - y + h - (c - x) := by
  rw [show b = x + h - y from by rw [eq,add_sub_cancel_right]]
  abel

variable [FiniteDimensional ℝ E]

private theorem discrepancy_image (hu : q ∈ d.U) (hv : T q ∈ e.U)
    (hT : ContDiffAt ℝ ∞ T q) (hO : ContDiffAt ℝ ∞ O q)
    (hb : ∀ᶠ x in 𝓝 q, ∀ v : E, fderiv ℝ T x (d.B x v) = e.B (T x) (O x v))
    (v w : E) :
    e.B (T q) (discrepancy d e T O q v w) =
      e.gamma (T q) (e.B (T q) (O q v)) (e.B (T q) (O q w)) +
      fderiv ℝ (fderiv ℝ T) q (d.B q v) (d.B q w) -
      fderiv ℝ T q (d.gamma q (d.B q v) (d.B q w)) := by
  rw [discrepancy, map_sub, map_add, ← hb.self_of_nhds (d.K q v w),
    e.gamma_frame hv, d.gamma_frame hu, map_sub]
  exact regroup _ _ _ _ _ _ (frame_differential hT hO hb v w)

private theorem discrepancy_symm (hd : d.Koszul) (he : e.Koszul)
    (hu : q ∈ d.U) (hv : T q ∈ e.U) (hT : ContDiffAt ℝ ∞ T q)
    (hO : ContDiffAt ℝ ∞ O q)
    (hb : ∀ᶠ x in 𝓝 q, ∀ v : E, fderiv ℝ T x (d.B x v) = e.B (T x) (O x v))
    (v w : E) :
    discrepancy d e T O q v w = discrepancy d e T O q w v := by
  apply (e.basis _ hv).1
  rw [discrepancy_image hu hv hT hO hb, discrepancy_image hu hv hT hO hb,
    e.gamma_symm he hv, d.gamma_symm hd hu, (hT.isSymmSndFDerivAt (by simp)).eq]

end

/-- Overlap law for the connection coefficients in moving frames. The
inhomogeneous term accounts for variation of the frame change along Bv. -/
theorem connection_transition {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {d e : Chart E} {T : E → E} {O : E → E →L[ℝ] E} {q : E}
    (hd : d.Koszul) (he : e.Koszul) (hu : q ∈ d.U)
    (hv : T q ∈ e.U) (hT : ContDiffAt ℝ ∞ T q) (hO : ContDiffAt ℝ ∞ O q)
    (hi : ∀ᶠ x in 𝓝 q, ∀ u v : E, ⟪O x u,O x v⟫ = ⟪u,v⟫)
    (hs : Function.Surjective (O q))
    (hb : ∀ᶠ x in 𝓝 q, ∀ v : E, fderiv ℝ T x (d.B x v) = e.B (T x) (O x v))
    (v w : E) :
    e.K (T q) (O q v) (O q w) + fderiv ℝ O q (d.B q v) w = O q (d.K q v w) := by
  let D := discrepancy d e T O q
  have hcyc (a b c : E) : ⟪D a b,O q c⟫ + ⟪D c a,O q b⟫ = 0 := by
    have h := discrepancy_skew hd he hu hv hO hi a b c
    rw [discrepancy_symm hd he hu hv hT hO hb a c, ← real_inner_comm (O q b)] at h
    exact h
  apply sub_eq_zero.mp
  change D v w = 0
  apply ext_inner_right ℝ
  intro y
  obtain ⟨u,rfl⟩ := hs y
  rw [inner_zero_left]
  linarith only [hcyc v w u,hcyc u v w,hcyc w u v]

end PC6472.Multi
