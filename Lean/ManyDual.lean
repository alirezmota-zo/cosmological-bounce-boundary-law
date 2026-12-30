import ManyModel
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! The derivative of the mark read along the flow. The scalar radial
pairing is differentiated without introducing local coordinates for the
second derivative of the metric. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ContDiff RealInnerProductSpace
namespace PC6472.Multi
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable {κ : ℝ} {d : Chart E} {V : E → ℝ} {Q : Phase E → ℝ}
    {x : ℝ → Phase E} {t : ℝ}
def pos (x : ℝ → Phase E) := Prod.fst ∘ x
def vel (x : ℝ → Phase E) := Prod.fst ∘ Prod.snd ∘ x
def rate (x : ℝ → Phase E) := Prod.snd ∘ Prod.snd ∘ x
def travel (d : Chart E) (x : ℝ → Phase E) (t : ℝ) := d.B (pos x t) (vel x t)
def theta (Q : Phase E → ℝ) (x : ℝ → Phase E) (t : ℝ) := fderiv ℝ Q (x t)
def vertical (Q : Phase E → ℝ) (x : ℝ → Phase E) (t : ℝ) (v : E) := theta Q x t (0,v,0)
def qH (Q : Phase E → ℝ) (x : ℝ → Phase E) (t : ℝ) := theta Q x t (0,0,1)
def radial (Q : Phase E → ℝ) (x : ℝ → Phase E) (t : ℝ) := vertical Q x t (vel x t)
def power (V : E → ℝ) (d : Chart E) (x : ℝ → Phase E) (t : ℝ) :=
  fderiv ℝ V (pos x t) (travel d x t)

theorem components (hd : HasDerivAt x (drift d κ V (x t)) t) :
    HasDerivAt (pos x) (travel d x t) t ∧
    HasDerivAt (vel x) ((drift d κ V (x t)).2.1) t ∧
    HasDerivAt (rate x) ((drift d κ V (x t)).2.2) t :=
by
  have h₁ := (hasFDerivAt_fst (𝕜 := ℝ) (p := x t)).comp_hasDerivAt t hd
  have h₂ := (hasFDerivAt_snd (𝕜 := ℝ) (p := x t)).comp_hasDerivAt t hd
  have hv := (hasFDerivAt_fst (𝕜 := ℝ) (p := (x t).2)).comp_hasDerivAt t h₂
  have hh := (hasFDerivAt_snd (𝕜 := ℝ) (p := (x t).2)).comp_hasDerivAt t h₂
  exact ⟨h₁,hv,hh⟩

theorem dual_rule {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {Q : Y → ℝ} {x : ℝ → Y} {F : Y → Y} (hx : HasDerivAt x (F (x t)) t)
    (hQ : ContDiff ℝ ∞ Q)
    (hkill : ∀ᶠ z in 𝓝 (x t), fderiv ℝ Q z (F z) = 0)
    {y : ℝ → Y} {u w : Y}
    (hy : y 0 = x t) (hu : HasDerivAt y u 0) (hd : HasDerivAt (F ∘ y) w 0) :
    ∃ D : Y →L[ℝ] ℝ, HasDerivAt (fderiv ℝ Q ∘ x) D t ∧
      D u = -fderiv ℝ Q (x t) w := by
  have hD : Differentiable ℝ (fderiv ℝ Q) :=
    (hQ.fderiv_right (m := ∞) (by simp)).differentiable (by simp)
  have hs : IsSymmSndFDerivAt ℝ Q (x t) := hQ.contDiffAt.isSymmSndFDerivAt (by simp)
  have hy' := ((hD (y 0)).hasFDerivAt.comp_hasDerivAt 0 hu).clm_apply hd
  have heq : (fun s => fderiv ℝ Q (y s) (F (y s))) =ᶠ[𝓝 0] (fun _ => (0:ℝ)) := by
    rw [← hy] at hkill
    exact hu.continuousAt.tendsto.eventually hkill
  have hsum := hy'.unique ((hasDerivAt_const 0 (0:ℝ)).congr_of_eventuallyEq heq)
  simp only [Function.comp_apply,hy] at hsum
  have hd' := (hD (x t)).hasFDerivAt.comp_hasDerivAt t hx
  refine ⟨_,show HasDerivAt (fderiv ℝ Q ∘ x) _ t from hd',?_⟩
  rw [hs.eq]
  exact eq_neg_of_add_eq_zero_left hsum

theorem vertical_sum (L : Phase E →L[ℝ] ℝ) (v : E) (h : ℝ) :
    L (0,v,h) = L (0,v,0) + h * L (0,0,1) := by
  have e : ((0,v,h) : Phase E) = (0,v,0) + h • ((0,0,1) : Phase E) := by simp
  rw [e,map_add,map_smul,smul_eq_mul]

theorem H_rule (hx : HasDerivAt x (drift d κ V (x t)) t)
    (hQ : ContDiff ℝ ∞ Q)
    (hkill : ∀ᶠ z in 𝓝 (x t), fderiv ℝ Q z (drift d κ V z) = 0) :
    HasDerivAt (qH Q x) (3 * radial Q x t + 2 * rate x t * qH Q x t) t := by
  let b := x t
  let y := fun s : ℝ => (b.1,b.2.1,b.2.2+s)
  have h := (hasDerivAt_id' (0:ℝ)).const_add b.2.2
  have hu : HasDerivAt y ((0,0,1) : Phase E) 0 :=
    (hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk h)
  have hv := (((h.const_mul (-3)).smul_const b.2.1).sub_const (d.K b.1 b.2.1 b.2.1)).sub_const
    (d.J b.1 (fderiv ℝ V b.1))
  have hh := (h.pow 2).const_sub (κ * (V b.1 - ‖b.2.1‖^2) / 3)
  have hd : HasDerivAt (drift d κ V ∘ y) ((0, (-3:ℝ) • b.2.1,-(2*b.2.2)) : Phase E) 0 := by
    apply ((hasDerivAt_const _ (d.B b.1 b.2.1)).prodMk (hv.prodMk hh)).congr_deriv
    simp
  obtain ⟨D,hr,he⟩ := dual_rule hx hQ hkill (show y 0 = x t by simp [y,b]) hu hd
  change HasDerivAt (theta Q x) D t at hr
  change D _ = -theta Q x t _ at he
  apply (hr.clm_apply (hasDerivAt_const _ ((0,0,1) : Phase E))).congr_deriv
  have hu' : ((0,(-3:ℝ) • b.2.1,0) : Phase E) = (-3:ℝ) • ((0,b.2.1,0) : Phase E) := by simp
  rw [map_zero,add_zero,he,vertical_sum,hu',map_smul,smul_eq_mul]
  unfold radial vertical qH rate vel
  dsimp [b]
  ring


theorem scale_direction (d : Chart E) (κ : ℝ) (V : E → ℝ) (y : Phase E) :
    HasDerivAt (fun s : ℝ => drift d κ V (y.1, (1+s) • y.2.1, y.2.2))
      (d.B y.1 y.2.1, (-3*y.2.2) • y.2.1 - (2:ℝ) • d.K y.1 y.2.1 y.2.1,
        -(2*κ*‖y.2.1‖^2/3)) 0 := by
  have h := (hasDerivAt_id' (0:ℝ)).const_add 1
  have hv : HasDerivAt (fun s : ℝ => (1+s) • y.2.1) y.2.1 0 :=
    (h.smul_const y.2.1).congr_deriv (one_smul ℝ _)
  have hB := (d.B y.1).hasFDerivAt.comp_hasDerivAt 0 hv
  have hK := ((d.K y.1).hasFDerivAt.comp_hasDerivAt 0 hv).clm_apply hv
  have ha := (((hv.const_smul (-3*y.2.2)).sub hK).sub_const (d.J y.1 (fderiv ℝ V y.1)))
  have hn := ((((hv.norm_sq).const_sub (V y.1)).const_mul κ).div_const 3).sub_const (y.2.2^2)
  apply (hB.prodMk (ha.prodMk hn)).congr_deriv
  simp [two_smul]
  ring

theorem norm_rule (hx : HasDerivAt x (drift d κ V (x t)) t) (hu : pos x t ∈ d.U) :
    HasDerivAt (fun s => ‖vel x s‖ ^ 2)
      (-6 * rate x t * ‖vel x t‖ ^ 2 - 2 * power V d x t) t := by
  apply (components hx).2.1.norm_sq.congr_deriv
  simp only [drift,rate,vel,power,pos,travel,Function.comp_apply]
  have hk := d.orth _ hu (x t).2.1
  have hj := d.dual _ hu (fderiv ℝ V (x t).1) (x t).2.1
  simp only [pos,Function.comp_apply] at hk hj
  rw [real_inner_comm] at hk hj
  simp only [real_inner_self_eq_norm_sq,hk,hj,inner_sub_right,real_inner_smul_right]
  ring


theorem radial_rule (hx : HasDerivAt x (drift d κ V (x t)) t)
    (hQ : ContDiff ℝ ∞ Q)
    (hkill : ∀ᶠ z in 𝓝 (x t), fderiv ℝ Q z (drift d κ V z) = 0) :
    HasDerivAt (radial Q x)
      (-3 * rate x t * radial Q x t - 2 * vertical Q x t
        (d.J (pos x t) (fderiv ℝ V (pos x t))) +
        (2 * κ * ‖vel x t‖ ^ 2 / 3 + deriv (rate x) t) * qH Q x t) t := by
  let b := x t
  let y := fun s : ℝ => (b.1, (1+s) • b.2.1,b.2.2)
  have hv : HasDerivAt (fun s : ℝ => (1+s) • b.2.1) b.2.1 0 :=
    (((hasDerivAt_id' (0:ℝ)).const_add 1).smul_const b.2.1).congr_deriv (one_smul ℝ _)
  have hu : HasDerivAt y ((0,b.2.1,0) : Phase E) 0 :=
    (hasDerivAt_const _ _).prodMk (hv.prodMk (hasDerivAt_const _ _))
  let W : Phase E := (d.B b.1 b.2.1, (-3*b.2.2) • b.2.1 - (2:ℝ) • d.K b.1 b.2.1 b.2.1,
        -(2*κ*‖b.2.1‖^2/3))
  have hd : HasDerivAt (drift d κ V ∘ y) W 0 := scale_direction _ _ _ b
  obtain ⟨D,hr,he⟩ := dual_rule hx hQ hkill (show y 0 = x t by simp [y,b]) hu hd
  change HasDerivAt (theta Q x) D t at hr
  change D _ = -theta Q x t W at he
  let F := drift d κ V b
  have hvel : HasDerivAt (fun s => ((0,vel x s,0) : Phase E)) ((0,F.2.1,0) : Phase E) t :=
    (hasDerivAt_const _ _).prodMk ((components hx).2.1.prodMk (hasDerivAt_const _ _))
  have hr' := hr.clm_apply hvel
  apply hr'.congr_deriv
  have hF : theta Q x t F = 0 := hkill.self_of_nhds
  have heq : ((0,F.2.1,0) : Phase E) - W + F =
      (-3*b.2.2) • ((0,b.2.1,0) : Phase E) -
      (2:ℝ) • ((0,d.J b.1 (fderiv ℝ V b.1),0) : Phase E) +
      (2*κ*‖b.2.1‖^2/3 + F.2.2) • ((0,0,1) : Phase E) := by
    simp only [F,W,drift,Prod.mk_sub_mk,Prod.mk_add_mk,Prod.smul_mk,Prod.mk.injEq,smul_zero,
      smul_eq_mul]
    exact ⟨by module, by module, by ring⟩
  have hsum := congrArg (theta Q x t) heq
  simp only [map_add,map_sub,map_smul,smul_eq_mul,hF,add_zero] at hsum
  rw [(components hx).2.2.deriv]
  rw [add_comm]
  change theta Q x t (0,F.2.1,0) + D (0,b.2.1,0) = _
  rw [he,← sub_eq_add_neg,hsum]
  rfl


theorem horizontal_zero (hV : ContDiff ℝ ∞ V) (hx : HasDerivAt x (drift d κ V (x t)) t)
    (hQ : ContDiff ℝ ∞ Q) (hU : pos x t ∈ d.U)
    (hkill : ∀ᶠ z in 𝓝 (x t), fderiv ℝ Q z (drift d κ V z) = 0)
    (hver : ∀ᶠ s in 𝓝 t, ∀ v, vertical Q x s v = 0) (hq : qH Q x t = 0) :
    theta Q x t = 0 := by
  have hz : ∀ v r, theta Q x t (0,v,r) = 0 := by
    intro v r
    rw [vertical_sum]
    change vertical Q x t v + r * qH Q x t = 0
    rw [hver.self_of_nhds,hq,mul_zero,add_zero]
  apply ContinuousLinearMap.ext
  intro a
  obtain ⟨v,hv⟩ := (d.basis _ hU).2 a.1
  let b := x t
  let y := fun s : ℝ => (b.1, b.2.1+s • v,b.2.2)
  have hy : HasDerivAt (fun s : ℝ => b.2.1+s • v) v 0 :=
    (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add b.2.1).congr_deriv (one_smul ℝ _)
  have hu : HasDerivAt y ((0,v,0) : Phase E) 0 :=
    (hasDerivAt_const _ _).prodMk (hy.prodMk (hasDerivAt_const _ _))
  have hd := ((drift_smooth d κ V hV).differentiable (by simp) (y 0)).hasFDerivAt.comp_hasDerivAt 0 hu
  let w := fderiv ℝ (drift d κ V) (y 0) (0,v,0)
  have hw : w.1 = a.1 := by
    have h := (hasFDerivAt_fst (𝕜 := ℝ) (p := drift d κ V (y 0))).comp_hasDerivAt 0 hd
    have he := (d.B b.1).hasFDerivAt.comp_hasDerivAt 0 hy
    exact (h.unique he).trans hv
  obtain ⟨D,hr,he⟩ := dual_rule hx hQ hkill (show y 0 = x t by simp [y,b]) hu hd
  change D _ = -theta Q x t w at he
  have hc : HasDerivAt (fun s => vertical Q x s v) (D (0,v,0)) t := by
    apply (hr.clm_apply (hasDerivAt_const _ ((0,v,0) : Phase E))).congr_deriv
    simp
  have hD := hc.unique ((hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq
    (hver.mono (fun _ h => h v)))
  have he' : theta Q x t w = 0 := neg_eq_zero.mp (he.symm.trans hD)
  have hsub : a - w = ((0,a.2.1-w.2.1,a.2.2-w.2.2) : Phase E) := by
    exact Prod.ext (show a.1-w.1 = 0 by rw [hw,sub_self]) rfl
  have hzero : theta Q x t (a-w) = 0 := by rw [hsub,hz]
  rwa [map_sub,he',sub_zero] at hzero

end PC6472.Multi
