import ManyDual
import ManyTests

/-! The normal and tangential tests are realised on the same trajectory.
The quotient multiplier is used on the moving interval only. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ContDiff RealInnerProductSpace
namespace PC6472.Multi
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {V : E → ℝ} {d : Chart E} {κ T : ℝ} {x : ℝ → Phase E}
  {Q : Phase E → ℝ} {a : Cov E}

def annihilates (d : Chart E) (κ T : ℝ) (x : ℝ → Phase E) (Q : Phase E → ℝ) :=
  ∀ δ : E → ℝ, ContDiff ℝ ∞ δ → HasCompactSupport δ → tsupport δ ⊆ d.U →
    pos x 0 ∉ tsupport δ → pos x T ∉ tsupport δ →
    ∫ t in Ioo 0 T, theta Q x t (force d κ δ (x t)) = 0

def liftCov (d : Chart E) (Q : Phase E → ℝ) (x : ℝ → Phase E) (t : ℝ) (b : Cov E) :=
  vertical Q x t (d.J (pos x t) b)
def multiplier (d : Chart E) (Q : Phase E → ℝ) (x : ℝ → Phase E) (a : Cov E) (t : ℝ) :=
  liftCov d Q x t a / a (travel d x t)

omit [FiniteDimensional ℝ E] in
theorem force_pair (d : Chart E) (κ : ℝ) (Q : Phase E → ℝ) (x : ℝ → Phase E)
    (δ : E → ℝ) (t : ℝ) :
    theta Q x t (force d κ δ (x t)) =
      -liftCov d Q x t (fderiv ℝ δ (pos x t)) + κ * δ (pos x t) / 3 * qH Q x t := by
  let v := d.J (pos x t) (fderiv ℝ δ (pos x t))
  have hh : ((0,-v,0) : Phase E) = -((0,v,0) : Phase E) := by simp
  change theta Q x t (0,-v,κ * δ (pos x t)/3) = _
  rw [vertical_sum,hh,map_neg]
  rfl

omit [FiniteDimensional ℝ E] in
theorem lift_smul (d : Chart E) (Q : Phase E → ℝ) (x : ℝ → Phase E)
    (t : ℝ) (r : ℝ) (b : Cov E) :
    liftCov d Q x t (r • b) = r * liftCov d Q x t b := by
  unfold liftCov vertical
  have he : ∀ v : E, ((0,r • v,0) : Phase E) = r • ((0,v,0) : Phase E) := by
    intro v; simp
  rw [map_smul,he,map_smul,smul_eq_mul]

omit [FiniteDimensional ℝ E] in
theorem lift_sub (d : Chart E) (Q : Phase E → ℝ) (x : ℝ → Phase E)
    (t : ℝ) (a b : Cov E) :
    liftCov d Q x t (a - b) = liftCov d Q x t a - liftCov d Q x t b := by
  unfold liftCov vertical
  have he : ∀ v w : E, ((0,v - w,0) : Phase E) = ((0,v,0) : Phase E) - (0,w,0) := by
    intro v w; simp
  rw [map_sub,he,map_sub]

omit [FiniteDimensional ℝ E] in
theorem lift_regular (d : Chart E) (hx : ContDiff ℝ ∞ x) (hQ : ContDiff ℝ ∞ Q)
    (b : Cov E) : ContDiff ℝ ∞ (fun t => liftCov d Q x t b) := by
  have h := (contDiff_infty_iff_fderiv.mp hQ).2.comp hx
  exact h.clm_apply (contDiff_const.prodMk
    (((d.dJ.comp (contDiff_fst.comp hx)).clm_apply contDiff_const).prodMk contDiff_const))

omit [FiniteDimensional ℝ E] in
theorem travel_regular (d : Chart E) (hx : ContDiff ℝ ∞ x) :
    ContDiff ℝ ∞ (travel d x) :=
  (d.dB.comp (contDiff_fst.comp hx)).clm_apply (contDiff_fst.comp (contDiff_snd.comp hx))

theorem normal_pair (hT : 0 < T) (hx : ContDiff ℝ ∞ x) (hQ : ContDiff ℝ ∞ Q)
    (hu : MapsTo (pos x) (Icc 0 T) d.U)
    (hv : ∀ t ∈ Ioo 0 T, HasDerivAt (pos x) (travel d x t) t)
    (ha : ∀ t ∈ Ioo 0 T, a (travel d x t) ≠ 0)
    (htest : annihilates d κ T x Q) :
    ∀ t ∈ Ioo 0 T, ∀ b : Cov E,
      liftCov d Q x t b = multiplier d Q x a t * b (travel d x t) := by
  intro t ht b
  let F := fun s => multiplier d Q x a s * b (travel d x s) - liftCov d Q x s b
  have hc : ContinuousOn F (Ioo 0 T) :=
    ((((lift_regular d hx hQ a).continuous.continuousOn.div
      (a.continuous.comp (travel_regular d hx).continuous).continuousOn ha).mul
      (b.continuous.comp (travel_regular d hx).continuous).continuousOn).sub
      (lift_regular d hx hQ b).continuous.continuousOn)
  suffices F t = 0 from (sub_eq_zero.mp this).symm
  refine Selection.tested_zero hc ?_ ht
  intro g hg hk hs
  obtain ⟨δ,hδ,hkδ,hsδ,h0,h1,hval⟩ :=
    realise_normal hT (show ContDiff ℝ ∞ (pos x) from contDiff_fst.comp hx) hv ha d.op hu hg hk hs b
  rw [← htest δ hδ hkδ hsδ h0 h1]
  have he : (∫ s in Ioo 0 T, g s * F s) = ∫ s, g s * F s :=
    setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun r hr => by rw [image_eq_zero_of_notMem_tsupport (mt (@hs r) hr),zero_mul])
  rw [← he]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro s h
  obtain ⟨h₀,h₁⟩ := hval s h
  change g s * F s = theta Q x s (force d κ δ (x s))
  rw [force_pair,h₀,h₁,lift_smul,lift_sub,lift_smul]
  unfold F multiplier
  ring


theorem tangent_pair (hT : 0 < T) (hx : ContDiff ℝ ∞ x)
    (hu : MapsTo (pos x) (Icc 0 T) d.U)
    (hv : ∀ t ∈ Ioo 0 T, HasDerivAt (pos x) (travel d x t) t)
    (ha : ∀ t ∈ Ioo 0 T, a (travel d x t) ≠ 0)
    (htest : annihilates d κ T x Q) {g : ℝ → ℝ}
    (hg : ContDiff ℝ ∞ g) (hk : HasCompactSupport g) (hs : tsupport g ⊆ Ioo 0 T) :
    ∫ t, -multiplier d Q x a t * deriv g t + κ * qH Q x t / 3 * g t = 0 := by
  obtain ⟨δ,hδ,hkδ,hsδ,h0,h1,hval⟩ :=
    realise_tangent hT (show ContDiff ℝ ∞ (pos x) from contDiff_fst.comp hx) hv ha d.op hu hg hk hs
  let F := fun s => -multiplier d Q x a s * deriv g s + κ * qH Q x s / 3 * g s
  have he : (∫ s in Ioo 0 T, F s) = ∫ s, F s := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro t ht
    have h : t ∉ tsupport g := mt (@hs t) ht
    have h' : t ∉ tsupport (deriv g) := fun h' => h (tsupport_deriv_subset h')
    simp [F,image_eq_zero_of_notMem_tsupport h,image_eq_zero_of_notMem_tsupport h']
  change (∫ s, F s) = 0
  rw [← htest δ hδ hkδ hsδ h0 h1,← he]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro s h
  obtain ⟨h₀,h₁⟩ := hval s h
  change F s = theta Q x s (force d κ δ (x s))
  rw [force_pair,h₀,h₁,lift_smul]
  unfold F multiplier
  ring

theorem parallel_pair (hT : 0 < T) (hx : ContDiff ℝ ∞ x) (hQ : ContDiff ℝ ∞ Q)
    (hu : MapsTo (pos x) (Icc 0 T) d.U)
    (hv : ∀ t ∈ Ioo 0 T, HasDerivAt (pos x) (travel d x t) t)
    (ha : ∀ t ∈ Ioo 0 T, a (travel d x t) ≠ 0)
    (htest : annihilates d κ T x Q) :
    ∀ t ∈ Ioo 0 T, ∀ v, vertical Q x t v = multiplier d Q x a t * ⟪v,vel x t⟫ := by
  intro t ht v
  have hi := hu (Ioo_subset_Icc_self ht)
  obtain ⟨b,rfl⟩ := d.j_onto hi v
  rw [d.dual _ hi]
  exact normal_pair hT hx hQ hu hv ha htest t ht b


theorem annihilation (hV : ContDiff ℝ ∞ V) (hT : 0 < T)
    (hx : ContDiff ℝ ∞ x) (hQ : ContDiff ℝ ∞ Q)
    (hu : MapsTo (pos x) (Icc 0 T) d.U)
    (ho : ∀ t ∈ Ioo 0 T, HasDerivAt x (drift d κ V (x t)) t)
    (ha : ∀ t ∈ Ioo 0 T, a (travel d x t) ≠ 0)
    (hkill : ∀ t ∈ Ioo 0 T, ∀ᶠ z in 𝓝 (x t), fderiv ℝ Q z (drift d κ V z) = 0)
    (h0 : rate x 0 = 0) (hA : 0 < κ * ‖vel x 0‖ ^ 2 + deriv (rate x) 0)
    (hH : ∀ t ∈ Ioo 0 T, 0 < rate x t)
    (hgap : ∀ t ∈ Ioo 0 T, 2 * rate x t ^ 2 ≤ κ * ‖vel x t‖ ^ 2 + deriv (rate x) t)
    (htest : annihilates d κ T x Q) : theta Q x 0 = 0 := by
  let w := fun s => ‖vel x s‖ ^ 2
  let l := multiplier d Q x a
  have hv := fun t ht => (components (ho t ht)).1
  have hi : ∀ t ∈ Ioo 0 T, pos x t ∈ d.U := fun _ h => hu (Ioo_subset_Icc_self h)
  have hp := parallel_pair hT hx hQ hu hv ha htest
  have hrad : ∀ t ∈ Ioo 0 T, radial Q x t = l t * w t := by
    intro t ht
    simpa only [radial,l,w,real_inner_self_eq_norm_sq] using hp t ht (vel x t)
  have hl : ContDiffOn ℝ 1 l (Ioo 0 T) :=
    ((lift_regular d hx hQ a).contDiffOn.div (a.contDiff.comp
      (travel_regular d hx)).contDiffOn ha).of_le (by simp)
  have hc : Continuous (theta Q x) := (hQ.continuous_fderiv (by simp)).comp hx.continuous
  have cq : Continuous (qH Q x) := hc.clm_apply continuous_const
  have cr : Continuous (radial Q x) := hc.clm_apply
    (continuous_const.prodMk ((hx.continuous.snd.fst).prodMk continuous_const))
  have cH : ContDiff ℝ ∞ (rate x) := contDiff_snd.comp (contDiff_snd.comp hx)
  have cw : Continuous w := hx.continuous.snd.fst.norm.pow 2
  have hr : Continuous (fun s => κ * qH Q x s / 3) :=
    (continuous_const.mul cq).div_const 3
  have ht : ∀ g : ℝ → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g →
      tsupport g ⊆ Ioo 0 T → ∫ t, g t * (deriv l t + κ * qH Q x t / 3) = 0 := by
    intro g hg hk hs
    rw [← Adjoint.tangential_parts hl hr.continuousOn hg hk hs]
    exact tangent_pair hT hx hu hv ha htest hg hk hs
  have hdu : ∀ t ∈ Ioo 0 T, HasDerivAt (radial Q x)
      (-3 * rate x t * radial Q x t - 2 * l t * power V d x t +
        (2 * κ * w t / 3 + deriv (rate x) t) * qH Q x t) t := by
    intro t h
    apply (radial_rule (ho t h) hQ (hkill t h)).congr_deriv
    rw [hp t h,d.dual _ (hi t h)]
    simp only [w,l,power,travel,mul_assoc]
  have hrel := Selection.adjoint_relation (D := deriv (rate x))
    (fun t h => norm_rule (ho t h) (hi t h)) (hl.differentiableOn one_ne_zero)
    ((hl.continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl).add hr.continuousOn)
    ht hrad hdu
  have cA : Continuous (fun s => κ * w s + deriv (rate x) s) :=
    (continuous_const.mul cw).add (cH.continuous_deriv (by simp))
  obtain ⟨hq,hrz⟩ := Selection.contraction hT cH.continuous cA cq cr h0 hA hH hgap
    hrel (fun t h => H_rule (ho t h) hQ (hkill t h))
  have hw : ∀ t ∈ Ioo 0 T, 0 < w t := by
    intro t h
    have hn : vel x t ≠ 0 := by
      intro hz
      exact ha t h (by rw [travel,hz,map_zero,map_zero])
    exact pow_pos (norm_pos_iff.mpr hn) _
  have hlz := Selection.multiplier_zero hrz hrad hw
  have he : EqOn (theta Q x) (fun _ => 0) (Ioo 0 T) := by
    intro t ht
    refine horizontal_zero hV (ho t ht) hQ (hi t ht) (hkill t ht) ?_
      (hq t (Ioo_subset_Icc_self ht))
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    intro v
    rw [hp s hs, show multiplier d Q x a s = 0 from hlz s hs,zero_mul]
  exact he.closure hc continuous_const
    (by rw [closure_Ioo hT.ne]; exact left_mem_Icc.mpr hT.le)

end PC6472.Multi
