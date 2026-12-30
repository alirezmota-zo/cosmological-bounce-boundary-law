import Passage
import FirstIntegral
import Realise
import Momentum

/-!
# From a smooth marking map to the local responses

The scalar equations are in field, velocity and Hubble coordinates. The
marking map is constant under the reference flow. The comparison fields
are read at one mark via the pushed-forward change of drift.
-/

noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace PC6472.Physics
open PC6472.Frame

def mark (κ : ℝ) (V : ℝ → ℝ) (y : X) : Plane :=
  (y.1, Momentum.momentum κ (V y.1) y.2.1)

def force (κ : ℝ) (δ : ℝ → ℝ) (y : X) : X :=
  (0, -deriv δ y.1, κ * δ y.1 / 3)

def bounce (κ : ℝ) (V : ℝ → ℝ) (z : Plane) : X :=
  (z.1, Momentum.velocityVec κ (V z.1) z.2, 0)

def Comparisons (κ L : ℝ) (f : Fn) (z : Plane) (πm : X → Plane) (x : ℝ → X) : Prop :=
  ∀ᶠ T in 𝓝[>] (0 : ℝ), ∀ δ : ℝ → ℝ,
    ContDiff ℝ ∞ δ → HasCompactSupport δ → tsupport δ ⊆ Ioo 0 L →
    (x 0).1 ∉ tsupport δ → (x T).1 ∉ tsupport δ →
    ∃ (U : Set Plane) (w : Plane → Plane), IsOpen U ∧ z ∈ U ∧ ContDiff ℝ ∞ w ∧
      Invariant f U (fun a => (w a).1) (fun a => (w a).2) ∧
      w z = ∫ t in (0 : ℝ)..T, fderiv ℝ πm (x t) (force κ δ (x t))

variable {κ L : ℝ} {V : ℝ → ℝ} {f : Fn} {z : Plane} {πm : X → Plane} {x : ℝ → X}

private def pair (p r : ℝ) : Plane →L[ℝ] ℝ :=
  p • ContinuousLinearMap.fst ℝ ℝ ℝ + r • ContinuousLinearMap.snd ℝ ℝ ℝ

private theorem pair_eval (p r : ℝ) (z : Plane) : pair p r z = p * z.1 + r * z.2 := rfl

private theorem pair_deriv (p r : ℝ) (hπm : ContDiff ℝ ∞ πm) (y u : X) :
    fderiv ℝ (pair p r ∘ πm) y u = pair p r (fderiv ℝ πm y u) := by
  rw [((pair p r).hasFDerivAt.comp y ((hπm.differentiable (by simp) y).hasFDerivAt)).fderiv]
  rfl

private theorem regular_data (hk : 0 < κ) (hp : ∀ s, 0 < V s)
    (hz : z ∈ Strip.domain L (fun s => Momentum.radius κ (V s)) (deriv V)) :
    (bounce κ V z).2.1 ^ 2 < V (bounce κ V z).1 ∧
      ((bounce κ V z).2.1 ≠ 0 ∨ deriv V (bounce κ V z).1 ≠ 0) := by
  have hr : ‖z.2‖ < Momentum.radius κ (V z.1) := by
    rw [Real.norm_eq_abs]; exact hz.2.1
  have hu := Momentum.velocityVec_mem hk (hp z.1) hr
  rw [Real.norm_eq_abs, sq_abs] at hu
  refine ⟨hu,?_⟩
  rcases hz.2.2 with h | h
  · left
    intro he
    have hm := Momentum.momentumVec_velocityVec hk (hp z.1) hr
    rw [Momentum.momentumVec_eq hk (hp z.1)] at hm
    change Momentum.velocityVec κ (V z.1) z.2 = 0 at he
    rw [he,smul_zero] at hm
    exact h hm.symm
  · exact Or.inr h

/-- At H = 0 the velocity derivative of the marked momentum is positive.
Once the momentum coefficient vanishes, only the field coordinate remains. -/
private theorem faithful {b : X} {p r : ℝ} (hk : 0 < κ) (hp : 0 < V b.1)
    (hu : b.2.1 ^ 2 < V b.1) (hb : b.2.2 = 0)
    (hπm : ContDiff ℝ ∞ πm)
    (hread : ∀ᶠ y in 𝓝 b, πm (y.1,y.2.1,0) = mark κ V y)
    (hB : B (pair p r ∘ πm) b = 0) (hC : C (pair p r ∘ πm) b = 0) :
    p = 0 ∧ r = 0 := by
  let P := pair p r ∘ πm
  have hP : ContDiff ℝ ∞ P := (pair p r).contDiff.comp hπm
  have hv : 0 < Momentum.jacobian κ (V b.1) b.2.1 :=
    Momentum.jacobian_pos hk hp ((Momentum.mem_velocity_iff _ _).mpr hu)
  have hr : r = 0 := by
    let y := fun v : ℝ => (b.1, v, (0 : ℝ))
    have hy : y b.2.1 = b := by simp [y,← hb]
    have hy' : HasDerivAt y (0,1,0) b.2.1 :=
      (hasDerivAt_const _ _).prodMk ((hasDerivAt_id' _).prodMk (hasDerivAt_const _ _))
    have hd := ((hP.differentiable (by simp) (y b.2.1)).hasFDerivAt.comp_hasDerivAt _ hy')
    rw [hy] at hd
    have hg := (((Momentum.momentum_deriv hk hp b.2.1).const_mul r).const_add (p * b.1))
    have he : P ∘ y =ᶠ[𝓝 b.2.1] (fun v => p * b.1 + r * Momentum.momentum κ (V b.1) v) := by
      have hm : Tendsto y (𝓝 b.2.1) (𝓝 b) := hy ▸ hy'.continuousAt.tendsto
      filter_upwards [hm.eventually hread] with v he
      change pair p r (πm ((y v).1,(y v).2.1,0)) = _
      rw [he]
      rfl
    have hzero := hd.unique (hg.congr_of_eventuallyEq he)
    exact (mul_eq_zero.mp (hzero.symm.trans hC)).resolve_right hv.ne'
  refine ⟨?_,hr⟩
  let y := fun s : ℝ => (s,b.2.1,(0 : ℝ))
  have hy : y b.1 = b := by simp [y,← hb]
  have hy' : HasDerivAt y (1,0,0) b.1 :=
    (hasDerivAt_id' _).prodMk ((hasDerivAt_const _ _).prodMk (hasDerivAt_const _ _))
  have hd := ((hP.differentiable (by simp) (y b.1)).hasFDerivAt.comp_hasDerivAt _ hy')
  rw [hy] at hd
  have he : P ∘ y =ᶠ[𝓝 b.1] (fun s => p * s) := by
    have hm : Tendsto y (𝓝 b.1) (𝓝 b) := hy ▸ hy'.continuousAt.tendsto
    filter_upwards [hm.eventually hread] with s he
    change pair p r (πm ((y s).1,(y s).2.1,0)) = _
    rw [he,pair_eval,hr,zero_mul,add_zero]
    rfl
  have hzero := hd.unique (((hasDerivAt_id' b.1).const_mul p).congr_of_eventuallyEq he)
  simpa using hzero.symm.trans hB

private abbrev φ (x : ℝ → X) := Prod.fst ∘ x
private abbrev v (x : ℝ → X) := Prod.fst ∘ Prod.snd ∘ x
private abbrev H (x : ℝ → X) := Prod.snd ∘ Prod.snd ∘ x

private theorem derivatives {t : ℝ} (hd : HasDerivAt x (drift κ V (x t)) t) :
    HasDerivAt (φ x) (v x t) t ∧
    HasDerivAt (v x) (-3 * H x t * v x t - deriv V (φ x t)) t ∧
    HasDerivAt (H x) (κ * (V (φ x t) - v x t ^ 2) / 3 - H x t ^ 2) t :=
  ⟨hasFDerivAt_fst.comp_hasDerivAt _ hd,
    hasFDerivAt_fst.comp_hasDerivAt _ (hasFDerivAt_snd.comp_hasDerivAt _ hd),
    hasFDerivAt_snd.comp_hasDerivAt _ (hasFDerivAt_snd.comp_hasDerivAt _ hd)⟩

private theorem initial {b : X} (hk : 0 < κ) (hu : b.2.1 ^ 2 < V b.1)
    (hn : b.2.1 ≠ 0 ∨ deriv V b.1 ≠ 0) (hb : b.2.2 = 0)
    (h0 : x 0 = b) (hd : HasDerivAt x (drift κ V (x 0)) 0) :
    H x 0 = 0 ∧ 0 < κ * v x 0 ^ 2 + deriv (H x) 0 ∧
      ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < H x t ∧ v x t ≠ 0 := by
  obtain ⟨_,hv,hH⟩ := derivatives hd
  have hz : H x 0 = 0 := by simp only [H,Function.comp_apply,h0,hb]
  have hh : 0 < κ * (V (φ x 0) - v x 0 ^ 2) / 3 - H x 0 ^ 2 := by
    rw [hz,zero_pow (by decide : 2 ≠ 0),sub_zero]
    exact div_pos (mul_pos hk (sub_pos.mpr (by
      simp only [φ,v,Function.comp_apply,h0]; exact hu))) (by norm_num)
  refine ⟨hz,by rw [hH.deriv]; exact add_pos_of_nonneg_of_pos (by positivity) hh,?_⟩
  have he : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < H x t := by
    have hs := hH.tendsto_slope.eventually (eventually_gt_nhds hh)
    filter_upwards [hs.filter_mono (nhdsGT_le_nhdsNE _), self_mem_nhdsWithin] with t hs ht
    rw [slope_def_field,hz,sub_zero,sub_zero] at hs
    exact (div_pos_iff_of_pos_right (show 0 < t from ht)).mp hs
  apply he.and
  rcases hn with hn | hn
  · have hn' : v x 0 ≠ 0 := by simp only [v,Function.comp_apply,h0]; exact hn
    exact (hv.continuousAt.eventually_ne hn').filter_mono nhdsWithin_le_nhds
  · have hn' : -3 * H x 0 * v x 0 - deriv V (φ x 0) ≠ 0 := by
      simp only [hz,mul_zero,zero_mul,zero_sub,neg_ne_zero,φ,Function.comp_apply,h0]; exact hn
    exact (hv.eventually_ne hn').filter_mono (nhdsGT_le_nhdsNE _)

/-- The index set is independent of the covector. -/
private structure Witness (f : Fn) (z : Plane) where
  U : Set Plane
  w : Plane → Plane
  openU : IsOpen U
  memU : z ∈ U
  smooth : ContDiff ℝ ∞ w
  invariant : Invariant f U (fun s => (w s).1) (fun s => (w s).2)

private def family (f : Fn) (z : Plane) : Passage.Family f z where
  ι := Witness f z
  a i s := (i.w s).1
  b i s := (i.w s).2
  U i := i.U
  smooth_a i := contDiff_fst.comp i.smooth
  smooth_b i := contDiff_snd.comp i.smooth
  patch i := i.openU
  contains i := i.memU
  invariant i := i.invariant

private def reads (κ L : ℝ) (f : Fn) (z : Plane) (πm : X → Plane)
    (x : ℝ → X) (T : ℝ) : Prop :=
  ∀ δ : ℝ → ℝ, ContDiff ℝ ∞ δ → HasCompactSupport δ → tsupport δ ⊆ Ioo 0 L →
    (x 0).1 ∉ tsupport δ → (x T).1 ∉ tsupport δ →
    ∃ (U : Set Plane) (w : Plane → Plane), IsOpen U ∧ z ∈ U ∧ ContDiff ℝ ∞ w ∧
      Invariant f U (fun a => (w a).1) (fun a => (w a).2) ∧
      w z = ∫ t in (0 : ℝ)..T, fderiv ℝ πm (x t) (force κ δ (x t))

/-- Rewriting the comparison as a time integral. The velocity denominator
is used only on the open interval. Both g and its derivative vanish outside. -/
private theorem time_identity {T : ℝ} (hT : 0 < T) (hπm : ContDiff ℝ ∞ πm)
    (hx : ContDiff ℝ ∞ x) (hrange : ∀ t ∈ Ioo 0 T, φ x t ∈ Ioo 0 L)
    (hmove : ∀ t ∈ Ioo 0 T, v x t ≠ 0)
    (hvel : ∀ t ∈ Ioo 0 T, deriv (φ x) t = v x t)
    (hr : reads κ L f z πm x T) (p r : ℝ)
    (g : ℝ → ℝ) (hg : ContDiff ℝ ∞ g) (hk : HasCompactSupport g) (hs : tsupport g ⊆ Ioo 0 T) :
    ∃ i : (family f z).ι, p * (family f z).a i z + r * (family f z).b i z =
      ∫ t, -C (pair p r ∘ πm) (x t) / v x t * deriv g t +
        κ * q (pair p r ∘ πm) (x t) / 3 * g t := by
  have hφ : ContDiff ℝ ∞ (φ x) := contDiff_fst.comp hx
  have hn : ∀ t ∈ Ioo 0 T, deriv (φ x) t ≠ 0 :=
    fun t ht => (hvel t ht).symm ▸ hmove t ht
  obtain ⟨δ,hδ,hkδ,hsδ,h0δ,hTδ,heδ⟩ := Passage.realise hT
    hφ.continuous.continuousOn hφ.contDiffOn hn hg hk hs
  have hs' : tsupport δ ⊆ Ioo 0 L := by
    intro u hu
    obtain ⟨t,ht,rfl⟩ := hsδ hu
    exact hrange t ht
  obtain ⟨U,w,ho,hz,hw,hi,he⟩ := hr δ hδ hkδ hs' h0δ hTδ
  let i : Witness f z := ⟨U,w,ho,hz,hw,hi⟩
  refine ⟨i,?_⟩
  change pair p r (w z) = _
  let Y := fun t => fderiv ℝ πm (x t) (force κ δ (x t))
  let G := fun t => -C (pair p r ∘ πm) (x t) / v x t * deriv g t +
    κ * q (pair p r ∘ πm) (x t) / 3 * g t
  have hc : Continuous Y := by
    have hd : Continuous (deriv δ) := hδ.continuous_deriv (by simp)
    have hf : Continuous (fun t => force κ δ (x t)) := by
      have hc' := hδ.continuous
      unfold force
      have hcx := hx.continuous
      fun_prop
    exact ((hπm.continuous_fderiv (by simp)).comp hx.continuous).clm_apply hf
  calc
    pair p r (w z) = ∫ t in (0 : ℝ)..T, pair p r (Y t) := by
      rw [he,(pair p r).intervalIntegral_comp_comm (hc.intervalIntegrable 0 T)]
    _ = ∫ t in Ioo 0 T, pair p r (Y t) := by
      rw [intervalIntegral.integral_of_le hT.le,integral_Ioc_eq_integral_Ioo]
    _ = ∫ t in Ioo 0 T, G t := by
      apply setIntegral_congr_fun measurableSet_Ioo
      intro t ht
      have hnv := hmove t ht
      obtain ⟨h₁,h₂⟩ := heδ t ht
      rw [hvel t ht] at h₂
      unfold Y G
      change pair p r (fderiv ℝ πm (x t) (force κ δ (x t))) = _
      rw [← pair_deriv p r hπm,decompose]
      change B (pair p r ∘ πm) (x t) * 0 +
        C (pair p r ∘ πm) (x t) * -deriv δ (φ x t) +
        q (pair p r ∘ πm) (x t) * (κ * δ (φ x t) / 3) = _
      rw [h₁,← h₂]
      field_simp
      ring
    _ = ∫ t, G t := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro t ht
      have hn' : t ∉ tsupport g := fun h => ht (hs h)
      have hn'' : t ∉ tsupport (deriv g) := fun h => hn' (tsupport_deriv_subset h)
      simp [G,image_eq_zero_of_notMem_tsupport hn',image_eq_zero_of_notMem_tsupport hn'']

/-- Assemble the response for every covector. All of them use the same
smooth reference orbit, marking map, positive time and comparison family. -/
theorem assemble (hk : 0 < κ) (hV : ContDiff ℝ ∞ V) (hp : ∀ s, 0 < V s)
    (hz : z ∈ Strip.domain L (fun s => Momentum.radius κ (V s)) (deriv V))
    (hπm : ContDiff ℝ ∞ πm)
    (hread : ∀ᶠ y in 𝓝 (bounce κ V z),
      πm (y.1,y.2.1,0) = mark κ V y ∧ fderiv ℝ πm y (drift κ V y) = 0)
    (hx : ContDiff ℝ ∞ x) (h0 : x 0 = bounce κ V z)
    (hode : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt x (drift κ V (x t)) t)
    (hcomp : Comparisons κ L f z πm x) :
    ∃ A : Passage.Family f z, ∀ p r : ℝ, Nonempty (Passage.Response A p r) := by
  obtain ⟨hu,hn⟩ := regular_data hk hp hz
  obtain ⟨hb,hm,he⟩ := initial hk hu hn rfl h0 hode.self_of_nhds
  have hφ : ContDiff ℝ ∞ (φ x) := contDiff_fst.comp hx
  have hv : ContDiff ℝ ∞ (v x) := contDiff_fst.comp (contDiff_snd.comp hx)
  have hH : ContDiff ℝ ∞ (H x) := contDiff_snd.comp (contDiff_snd.comp hx)
  have heq : φ x 0 = z.1 := by rw [φ,Function.comp_apply,h0]; rfl
  have hdom : ∀ᶠ t in 𝓝 (0 : ℝ), φ x t ∈ Ioo 0 L :=
    hφ.continuous.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds (heq.symm ▸ hz.1))
  have hgap : ∀ᶠ t in 𝓝 (0 : ℝ),
      2 * H x t ^ 2 ≤ κ * v x t ^ 2 + deriv (H x) t := by
    have hc : Continuous (fun t => 2 * H x t ^ 2) :=
      continuous_const.mul (hH.continuous.pow 2)
    have hc' : Continuous (fun t => κ * v x t ^ 2 + deriv (H x) t) :=
      (continuous_const.mul (hv.continuous.pow 2)).add (hH.continuous_deriv (by simp))
    have hlt : 2 * H x 0 ^ 2 < κ * v x 0 ^ 2 + deriv (H x) 0 := by
      rw [hb,zero_pow (by decide : 2 ≠ 0),mul_zero]
      exact hm
    exact (hc.continuousAt.eventually_lt hc'.continuousAt hlt).mono (fun _ h => h.le)
  have hkill : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ᶠ y in 𝓝 (x t), fderiv ℝ πm y (drift κ V y) = 0 := by
    have ht : Tendsto x (𝓝 0) (𝓝 (bounce κ V z)) := h0 ▸ hx.continuous.continuousAt.tendsto
    exact ht.eventually (eventually_eventually_nhds.mpr (hread.mono (fun _ h => h.2)))
  have hnear := he.and ((hdom.and (hgap.and (hode.and hkill))).filter_mono nhdsWithin_le_nhds)
  obtain ⟨S,hS,hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hnear
  have hS' : 0 < S := hS
  have hc : ∀ᶠ T in 𝓝[>] (0 : ℝ), reads κ L f z πm x T := hcomp
  obtain ⟨T,hT,hTS,hr⟩ := (eventually_mem_nhdsWithin.and
    (((eventually_lt_nhds hS').filter_mono nhdsWithin_le_nhds).and hc)).exists
  have ht : 0 < T := hT
  have hgood := fun t (h : t ∈ Ioo 0 T) => hs (show t ∈ Ioo 0 S from ⟨h.1,h.2.trans hTS⟩)
  have hd : ∀ t ∈ Ioo 0 T, HasDerivAt x (drift κ V (x t)) t :=
    fun t h => (hgood t h).2.2.2.1
  refine ⟨family f z, ?_⟩
  intro p r
  let P := pair p r ∘ πm
  have hP : ContDiff ℝ ∞ P := (pair p r).contDiff.comp hπm
  have hzero : ∀ t ∈ Ioo 0 T, ∀ᶠ y in 𝓝 (x t), fderiv ℝ P y (drift κ V y) = 0 := by
    intro t h
    filter_upwards [(hgood t h).2.2.2.2] with y hy
    unfold P
    rw [pair_deriv p r hπm,hy,map_zero]
  have had := fun t (h : t ∈ Ioo 0 T) => adjoint (hd t h) hV hP (hzero t h)
  have hmove : ∀ t ∈ Ioo 0 T, v x t ≠ 0 := fun t h => (hgood t h).1.2
  refine ⟨{
    κ := κ
    T := T
    H := H x
    v := v x
    G := deriv V ∘ φ x
    B := B P ∘ x
    C := C P ∘ x
    q := q P ∘ x
    duration := ht
    regH := hH.of_le (by simp)
    regv := hv.of_le (by simp)
    regB := ((B_smooth hP).comp hx).continuous
    regC := ((C_smooth hP).comp hx).of_le (by simp)
    regq := ((q_smooth hP).comp hx).continuous
    bounce := hb
    margin := hm
    expansion := fun t h => (hgood t h).1.1
    gap := fun t h => (hgood t h).2.2.1
    moving := hmove
    velocity := fun t h => (derivatives (hd t h)).2.1
    adjointC := fun t h => (had t h).1
    adjointq := fun t h => (had t h).2.1
    flow := ?_
    faithful := ?_
    duhamel := time_identity ht hπm hx (fun t h => (hgood t h).2.1) hmove
      (fun t h => (derivatives (hd t h)).1.deriv) hr p r
  }⟩
  · intro t h
    rw [(derivatives (hd t h)).2.2.deriv]
    exact (had t h).2.2
  · intro hB hC _
    simp only [Function.comp_apply,h0] at hB hC
    exact faithful hk (hp _) hu rfl hπm (hread.mono fun _ h => h.1) hB hC

end PC6472.Physics
