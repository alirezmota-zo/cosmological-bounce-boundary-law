import ManyModel
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Linarith

/-!
# Levi-Civita transport in an orthonormal moving frame

The frame B sends orthonormal components to coordinate vectors. Differentiating
the frame determines its structure coefficients. We characterise the Koszul
equation by vanishing torsion and skewness, and recover both the coordinate
metric derivative and the acceleration of a solution of the phase equation.
-/

noncomputable section
open Set Filter Topology
open scoped ContDiff RealInnerProductSpace
namespace PC6472.Multi

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {U : Set E} {B : E → E →L[ℝ] E} {K L : E → E →L[ℝ] E →L[ℝ] E}
    {q : E}

/-- Bracket of the frame fields with constant components u and v, expressed
in the frame at q. -/
def frameBracket (B : E → E →L[ℝ] E) (q u v : E) : E :=
  (B q).inverse (fderiv ℝ B q (B q u) v - fderiv ℝ B q (B q v) u)

theorem frameBracket_swap (B : E → E →L[ℝ] E) (q u v : E) :
    frameBracket B q u v = -frameBracket B q v u := by
  unfold frameBracket
  rw [← map_neg, neg_sub]

def KoszulOn (U : Set E) (B : E → E →L[ℝ] E) (K : E → E →L[ℝ] E →L[ℝ] E) : Prop :=
  ∀ q ∈ U, ∀ u v w : E, 2 * ⟪K q u v,w⟫ = ⟪frameBracket B q u v,w⟫ -
    ⟪frameBracket B q v w,u⟫ + ⟪frameBracket B q w u,v⟫

theorem KoszulOn.skew (h : KoszulOn U B K) (hq : q ∈ U) (u v w : E) :
    ⟪K q u v,w⟫ + ⟪v,K q u w⟫ = 0 := by
  have hs := h q hq u w v
  rw [frameBracket_swap B q u w, frameBracket_swap B q w v, frameBracket_swap B q v u,
    inner_neg_left, inner_neg_left, inner_neg_left] at hs
  rw [← real_inner_comm v]
  linarith only [hs, h q hq u v w]

theorem KoszulOn.orth (h : KoszulOn U B K) (q : E) (hq : q ∈ U) (v : E) :
    ⟪K q v v,v⟫ = 0 := by
  have hs := h.skew hq v v v
  rw [← real_inner_comm v] at hs
  linarith only [hs]

theorem KoszulOn.torsion (h : KoszulOn U B K) (hq : q ∈ U) (u v : E) :
    K q u v - K q v u = frameBracket B q u v := by
  apply ext_inner_right ℝ
  intro w
  have hs := h q hq v u w
  rw [frameBracket_swap B q v u, frameBracket_swap B q u w, frameBracket_swap B q w v,
    inner_neg_left, inner_neg_left, inner_neg_left] at hs
  rw [inner_sub_left]
  linarith only [hs, h q hq u v w]

theorem koszul_iff :
    KoszulOn U B K ↔
      (∀ q ∈ U, ∀ u v, K q u v - K q v u = frameBracket B q u v) ∧
      (∀ q ∈ U, ∀ u v w, ⟪K q u v,w⟫ + ⟪v,K q u w⟫ = 0) := by
  refine ⟨fun h => ⟨fun _ hq => h.torsion hq, fun _ hq => h.skew hq⟩, ?_⟩
  rintro ⟨ht,hs⟩ q hq u v w
  have e (a b c : E) : ⟪K q a b,c⟫ + ⟪K q a c,b⟫ = 0 := by
    rw [← real_inner_comm (K q a c)]
    exact hs q hq a b c
  simp only [← ht q hq, inner_sub_left]
  linarith only [e u v w, e v w u, e w u v]

theorem KoszulOn.unique (h : KoszulOn U B K) (h' : KoszulOn U B L) :
    EqOn K L U := by
  intro q hq
  apply ContinuousLinearMap.ext
  intro u
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_right ℝ
  intro w
  linarith only [h q hq u v w, h' q hq u v w]

namespace Chart

/-- Smooth coefficient fields need only satisfy the geometric identities on U.
The orthogonality used in the energy law follows from the Koszul relation. -/
def ofKoszul (ho : IsOpen U) (J : E → Cov E →L[ℝ] E)
    (dB : ContDiff ℝ ∞ B) (dJ : ContDiff ℝ ∞ J) (dK : ContDiff ℝ ∞ K)
    (hb : ∀ x ∈ U, Function.Bijective (B x))
    (hj : ∀ x ∈ U, ∀ b v, ⟪J x b,v⟫ = b (B x v))
    (hk : KoszulOn U B K) : Chart E :=
  ⟨U,ho,B,J,K,dB,dJ,dK,hb,hj,hk.orth⟩

variable (d : Chart E)

def Koszul : Prop := KoszulOn d.U d.B d.K

def coframe (q : E) : E →L[ℝ] E := (d.B q).inverse

def metric (q a b : E) : ℝ := ⟪d.coframe q a,d.coframe q b⟫

/-- Coordinate Christoffel term obtained by differentiating the frame. -/
def gamma (q a b : E) : E :=
  d.B q (d.K q (d.coframe q a) (d.coframe q b)) - fderiv ℝ d.B q a (d.coframe q b)

def gradient (V : E → ℝ) (q : E) : E := d.B q (d.J q (fderiv ℝ V q))

/-- Bundled forms exhibit bilinearity in coordinate vectors. -/
def metricMap (q : E) : E →L[ℝ] E →L[ℝ] ℝ :=
  ((ContinuousLinearMap.compL ℝ E E ℝ).flip (d.coframe q)).comp
    ((innerSL ℝ).comp (d.coframe q))

def gammaMap (q : E) : E →L[ℝ] E →L[ℝ] E :=
  ((ContinuousLinearMap.compL ℝ E E E).flip (d.coframe q)).comp
    (((ContinuousLinearMap.compL ℝ E E E (d.B q)).comp ((d.K q).comp (d.coframe q))) -
      fderiv ℝ d.B q)

theorem metricMap_apply (q a b : E) : d.metricMap q a b = d.metric q a b := rfl

theorem gammaMap_apply (q a b : E) : d.gammaMap q a b = d.gamma q a b := rfl

variable [FiniteDimensional ℝ E]

theorem invertible (hq : q ∈ d.U) : (d.B q).IsInvertible :=
  ⟨(LinearEquiv.ofBijective (d.B q).toLinearMap (d.basis q hq)).toContinuousLinearEquiv, rfl⟩

theorem frame_coframe (hq : q ∈ d.U) (a : E) : d.B q (d.coframe q a) = a :=
  (d.invertible hq).self_apply_inverse a

theorem coframe_frame (hq : q ∈ d.U) (u : E) : d.coframe q (d.B q u) = u :=
  (d.invertible hq).inverse_apply_self u

theorem coframe_smooth (hq : q ∈ d.U) : ContDiffAt ℝ ∞ d.coframe q := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  exact (d.invertible hq).contDiffAt_map_inverse.comp q d.dB.contDiffAt

theorem metric_smooth (hq : q ∈ d.U) : ContDiffAt ℝ ∞ d.metricMap q := by
  have h := d.coframe_smooth hq
  exact ((ContinuousLinearMap.compL ℝ E E ℝ).flip.contDiff.contDiffAt.comp q h).clm_comp
    ((contDiffAt_const (c := innerSL ℝ (E := E))).clm_comp h)

theorem gamma_smooth (hq : q ∈ d.U) (a b : E) :
    ContDiffAt ℝ ∞ (fun x => d.gamma x a b) q := by
  have h := d.coframe_smooth hq
  have ha := h.clm_apply (contDiffAt_const (c := a))
  have hb := h.clm_apply (contDiffAt_const (c := b))
  have hf : ContDiffAt ℝ ∞ (fderiv ℝ d.B) q := (contDiff_infty_iff_fderiv.mp d.dB).2.contDiffAt
  exact (d.dB.contDiffAt.clm_apply ((d.dK.contDiffAt.clm_apply ha).clm_apply hb)).sub
    ((hf.clm_apply (contDiffAt_const (c := a))).clm_apply hb)

theorem metric_frame (hq : q ∈ d.U) (u v : E) :
    d.metric q (d.B q u) (d.B q v) = ⟪u,v⟫ := by
  rw [metric,d.coframe_frame hq,d.coframe_frame hq]

theorem metric_pos (hq : q ∈ d.U) {a : E} (ha : a ≠ 0) : 0 < d.metric q a a := by
  have hn : d.coframe q a ≠ 0 := by
    intro he
    exact ha ((d.frame_coframe hq a).symm.trans (by rw [he,map_zero]))
  rw [metric,real_inner_self_eq_norm_sq]
  exact sq_pos_of_pos (norm_pos_iff.mpr hn)

theorem gradient_dual (V : E → ℝ) (hq : q ∈ d.U) (a : E) :
    d.metric q (d.gradient V q) a = fderiv ℝ V q a := by
  rw [metric,gradient,d.coframe_frame hq,d.dual q hq,d.frame_coframe hq]

theorem gamma_frame (hq : q ∈ d.U) (u v : E) :
    d.gamma q (d.B q u) (d.B q v) =
      d.B q (d.K q u v) - fderiv ℝ d.B q (d.B q u) v := by
  rw [gamma,d.coframe_frame hq,d.coframe_frame hq]

theorem gamma_symm (hk : d.Koszul) (hq : q ∈ d.U) (a b : E) :
    d.gamma q a b = d.gamma q b a := by
  obtain ⟨u,rfl⟩ := (d.basis q hq).2 a
  obtain ⟨v,rfl⟩ := (d.basis q hq).2 b
  have he := congrArg (d.B q) (KoszulOn.torsion hk hq u v)
  rw [map_sub, frameBracket, (d.invertible hq).self_apply_inverse] at he
  rw [d.gamma_frame hq, d.gamma_frame hq]
  apply sub_eq_zero.mp
  rw [show ∀ a b c d : E, a - b - (c - d) = a - c - (b - d) from by intros; abel, he, sub_self]

variable {y : ℝ → E} {t : ℝ} {a : E}

/-- Differentiating B A = id along any curve gives the inverse-frame rule. -/
theorem coframe_derivative (hu : y t ∈ d.U) (hy : HasDerivAt y a t) (b : E) :
    HasDerivAt (fun s => d.coframe (y s) b)
      (-d.coframe (y t) (fderiv ℝ d.B (y t) a (d.coframe (y t) b))) t := by
  have hA := (((d.coframe_smooth hu).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
    t hy).clm_apply (hasDerivAt_const t b)
  have hB := ((d.dB.differentiable (by simp) (y t)).hasFDerivAt.comp_hasDerivAt t hy).clm_apply hA
  have he : (fun s => d.B (y s) (d.coframe (y s) b)) =ᶠ[𝓝 t] fun _ => b := by
    filter_upwards [hy.continuousAt.tendsto.eventually
      (eventually_mem_set.mpr (d.op.mem_nhds hu))] with s hs using d.frame_coframe hs b
  have hz := hB.unique ((hasDerivAt_const t b).congr_of_eventuallyEq he)
  apply hA.congr_deriv
  apply (d.basis _ hu).1
  rw [map_neg, d.frame_coframe hu]
  exact eq_neg_of_add_eq_zero_right hz

/-- Coordinate metric compatibility along any differentiable field path. -/
theorem metric_compatible (hk : d.Koszul) (hu : y t ∈ d.U)
    (hy : HasDerivAt y a t) (b c : E) :
    HasDerivAt (fun s => d.metric (y s) b c)
      (d.metric (y t) (d.gamma (y t) a b) c +
       d.metric (y t) b (d.gamma (y t) a c)) t := by
  have hs := KoszulOn.skew hk hu (d.coframe (y t) a) (d.coframe (y t) b) (d.coframe (y t) c)
  apply ((d.coframe_derivative hu hy b).inner ℝ (d.coframe_derivative hu hy c)).congr_deriv
  simp only [metric, gamma, map_sub, d.coframe_frame hu,
    inner_sub_left,inner_sub_right,inner_neg_left,inner_neg_right]
  linarith only [hs]

/-- The symmetric coordinate connection differentiates the metric correctly
at the point, including along curves whose velocities vanish. -/
def LeviCivitaAt (q : E) : Prop :=
  (∀ a b, d.gamma q a b = d.gamma q b a) ∧
  ∀ (y : ℝ → E) (t : ℝ) (a b c : E), y t = q → HasDerivAt y a t →
    HasDerivAt (fun s => d.metric (y s) b c)
      (d.metric q (d.gamma q a b) c + d.metric q b (d.gamma q a c)) t

theorem leviCivita (hk : d.Koszul) (hu : q ∈ d.U) : d.LeviCivitaAt q := by
  refine ⟨d.gamma_symm hk hu, ?_⟩
  rintro y t a b c rfl hy
  exact d.metric_compatible hk hu hy b c

def coordinateSpeed (x : ℝ → Phase E) (t : ℝ) : E :=
  d.B (x t).1 (x t).2.1

/-- Differentiate the physical coordinate velocity B(q)v. Its derivative
plus the Christoffel term is the Hubble damping force minus the metric
gradient. The phase equation determines both derivatives displayed here. -/
theorem acceleration (hk : d.Koszul) (V : E → ℝ) {κ : ℝ} {x : ℝ → Phase E} {t : ℝ}
    (hu : (x t).1 ∈ d.U) (hx : HasDerivAt x (drift d κ V (x t)) t) :
    d.LeviCivitaAt (x t).1 ∧
    HasDerivAt (Prod.fst ∘ x) (d.coordinateSpeed x t) t ∧
    HasDerivAt (d.coordinateSpeed x)
      ((-3 * (x t).2.2) • d.coordinateSpeed x t - d.gradient V (x t).1 -
        d.gamma (x t).1 (d.coordinateSpeed x t) (d.coordinateSpeed x t)) t := by
  have hq : HasDerivAt (Prod.fst ∘ x) (d.coordinateSpeed x t) t :=
    hasFDerivAt_fst.comp_hasDerivAt t hx
  have hv : HasDerivAt (Prod.fst ∘ Prod.snd ∘ x) (drift d κ V (x t)).2.1 t :=
    hasFDerivAt_fst.comp_hasDerivAt t (hasFDerivAt_snd.comp_hasDerivAt t hx)
  refine ⟨d.leviCivita hk hu,hq,?_⟩
  have hB := (d.dB.differentiable (by simp) ((Prod.fst ∘ x) t)).hasFDerivAt.comp_hasDerivAt t hq
  refine (hB.clm_apply hv).congr_deriv ?_
  simp only [coordinateSpeed,Function.comp_apply,gradient,d.gamma_frame hu,
    drift,map_sub,map_smul]
  exact (show ∀ a b c d : E, a + (b - c - d) = b - d - (c - a) from by intros; abel) _ _ _ _

/-- Along an actual local solution this is a second-order equation for the
field position itself. -/
theorem field_equation (hk : d.Koszul) (V : E → ℝ) {κ : ℝ} {x : ℝ → Phase E} {t : ℝ}
    (hu : (x t).1 ∈ d.U)
    (hx : ∀ᶠ s in 𝓝 t, HasDerivAt x (drift d κ V (x s)) s) :
    HasDerivAt (deriv (Prod.fst ∘ x))
      ((-3 * (x t).2.2) • deriv (Prod.fst ∘ x) t - d.gradient V (x t).1 -
        d.gamma (x t).1 (deriv (Prod.fst ∘ x) t) (deriv (Prod.fst ∘ x) t)) t := by
  have he : deriv (Prod.fst ∘ x) =ᶠ[𝓝 t] d.coordinateSpeed x := by
    filter_upwards [hx] with s hs
    have hq : HasDerivAt (Prod.fst ∘ x) (d.coordinateSpeed x s) s :=
      hasFDerivAt_fst.comp_hasDerivAt s hs
    exact hq.deriv
  rw [he.eq_of_nhds]
  exact (d.acceleration hk V hu hx.self_of_nhds).2.2.congr_of_eventuallyEq he

end Chart
end PC6472.Multi
