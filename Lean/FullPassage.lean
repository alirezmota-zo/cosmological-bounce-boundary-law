import PhysicalLaw

/-! The comparison is an actual pair of constrained Einstein–scalar evolutions.
The Friedmann scale reconstructed at the join is independent of the potential
change supported in the interior. -/
noncomputable section
open Set
open scoped ContDiff
namespace PC6472.Physics
open PC6472.Frame PC6472.Matching
variable {κ L T ε : ℝ} {V δ : ℝ → ℝ} {P : X → Plane} {p r : Plane}

def Segment (κ : ℝ) (V : ℝ → ℝ) (τ : ℝ) (x : ℝ → Matching.State)
    (t : ℝ) : Prop :=
  ∀ s ∈ uIcc (0:ℝ) t, HasDerivAt x (τ • field κ V (x s)) s ∧
    0 < a (x s) ∧ curvature κ V (x s) = 1

theorem datum_lift {y : X} (hk : 0 < κ) (hp : ∀ q, 0 < V q) (hh : y.2.2 = 0)
    (hm : y.2.1 ^ 2 < V y.1) :
    Boundary.Datum κ V (mark κ V y) (liftState κ V y) := by
  have hd : denominator κ V y = κ * Momentum.rho (V y.1) y.2.1 := by
    simp [denominator,hh,Momentum.rho]
  have hpos : 0 < denominator κ V y := hd ▸ mul_pos hk (Momentum.rho_pos (hp _) _)
  obtain ⟨ha,hc⟩ := lift_constraint hpos
  refine ⟨rfl,hh,ha,hm,hc,?_⟩
  change Real.sqrt (3 / denominator κ V y) ^ 3 * y.2.1 = _
  rw [hd]; rfl

theorem return_path {y : X} (hk : 0 < κ) (hp : ∀ q, 0 < V q)
    (hV : Differentiable ℝ V) (h : Returns κ V P y) :
    ∃ (w : ℝ → Matching.State) (t : ℝ), w t = liftState κ V y ∧
      Boundary.Datum κ V (P y) (w 0) ∧ Segment κ V 1 w t := by
  obtain ⟨x,t,he,hh,hm,hp',hs⟩ := h
  have hd : 0 < denominator κ V (x 0) := by
    simpa only [Momentum.rho,denominator,hh,zero_pow (by decide : 2 ≠ 0),mul_zero,sub_zero] using
      mul_pos hk (Momentum.rho_pos (hp (x 0).1) (x 0).2.1)
  refine ⟨liftState κ V ∘ x,t,congrArg (liftState κ V) he,?_,?_⟩
  · rw [hp']; exact datum_lift hk hp hh hm
  · exact lift_passage (τ:=1) hV hd fun s h => by rw [one_smul]; exact hs s h

theorem Trial.full (hk : 0 < κ) (hp : ∀ q, 0 < V q)
    (hV : ContDiff ℝ ∞ V) (hδ : ContDiff ℝ ∞ δ)
    (h : Trial κ L V δ P T ε p r) :
    ∃ (u w : ℝ → Matching.State) (t : ℝ),
      Boundary.Datum κ V p (u 0) ∧ Segment κ (altered V δ ε) T u 1 ∧
      w t = u 1 ∧ Boundary.Datum κ V r (w 0) ∧ Segment κ V 1 w t := by
  obtain ⟨hi,hout,y,he,hend,hr,hs⟩ := h
  let W := altered V δ ε
  have he0 : liftState κ W (y 0) = liftState κ V (bounce κ V p) := by
    rw [he]
    exact (unchanged_off_support (δ:=δ) κ ε (y:=bounce κ V p) hout).1
  have he1 : liftState κ W (y 1) = liftState κ V (y 1) :=
    (unchanged_off_support κ ε hend).1
  have hr' := (hs 1 (right_mem_Icc.mpr zero_le_one)).1.2.2.1
  obtain ⟨w,t,hw,hb,hw'⟩ := return_path hk hp (hV.differentiable (by simp)) hr'
  have hd : 0 < denominator κ W (y 0) := by
    rw [he]
    have hq : W p.1 = V p.1 := by
      have hz := (notMem_tsupport_iff_eventuallyEq.mp hout).eq_of_nhds
      simp [W,altered,show δ p.1 = 0 from hz]
    simp only [bounce,denominator,hq,zero_pow (by decide : 2 ≠ 0),mul_zero,sub_zero]
    exact mul_pos hk (Momentum.rho_pos (hp _) _)
  refine ⟨liftState κ W ∘ y,w,t,?_,?_,hw.trans he1.symm,hr.symm ▸ hb,hw'⟩
  · rw [Function.comp_apply,he0]
    have ht : ‖p.2‖ < Momentum.radius κ (V p.1) := by rw [Real.norm_eq_abs]; exact hi.2
    have hv := Momentum.velocityVec_mem hk (hp p.1) ht
    rw [Real.norm_eq_abs,sq_abs] at hv
    have hb' := datum_lift (y:=bounce κ V p) hk hp rfl hv
    rwa [mark_bounce hk hp hi.2] at hb'
  · refine lift_passage ((altered_smooth hV hδ ε).differentiable (by simp)) hd ?_
    rw [uIcc_of_le zero_le_one]
    exact fun s h => (hs s h).2

end PC6472.Physics
