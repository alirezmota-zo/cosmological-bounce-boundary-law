import Geodesics
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Constrained Euler–Lagrange equations on the round sphere

The kinetic Lagrangian is half the signed metric norm. The spatial
momentum derivative has zero tangential projection. This formulation
and the explicit ambient acceleration equations are equivalent on
every open parameter domain.
-/

noncomputable section
namespace PC6472.Geodesics
open Set Filter Topology
open scoped RealInnerProductSpace

variable {a H : ℝ → ℝ} {m s : ℝ} {b : State} {x : ℝ → State} {D : Set ℝ}

def lagrangian (a : ℝ → ℝ) (b : State) := metricNorm a b / 2

def spatialMomentum (a : ℝ → ℝ) (b : State) := a (time b) ^ 2 • w b

/-- The ambient directional derivative, in the order cosmic time, time
velocity, position and spatial velocity. The position does not appear in
the ambient Lagrangian. Its sphere constraint enters the spatial equation. -/
theorem lagrangian_deriv (hc : Background a H m) (b : State) (δt δu : ℝ) (δp δw : Space) :
    HasDerivAt (fun ε : ℝ => lagrangian a
      (time b + ε * δt, u b + ε * δu, point b + ε • δp, w b + ε • δw))
      (a (time b) ^ 2 * H (time b) * ‖w b‖ ^ 2 * δt - u b * δu +
        ⟪spatialMomentum a b, δw⟫) 0 := by
  have ht := (((hasDerivAt_id' (0 : ℝ)).mul_const δt).const_add (time b))
  have hu := (((hasDerivAt_id' (0 : ℝ)).mul_const δu).const_add (u b))
  have hw := (((hasDerivAt_id' (0 : ℝ)).smul_const δw).const_add (w b))
  have ha := (hc.rate _).comp 0 ht
  apply ((((ha.fun_pow 2).fun_mul hw.norm_sq).fun_sub (hu.fun_pow 2)).div_const 2).congr_deriv
  simp only [Function.comp_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one, zero_mul,
    zero_smul, add_zero, one_mul, one_smul, spatialMomentum, real_inner_smul_left]
  ring

/-- The derivative of spatial momentum is orthogonal to every allowed
spatial displacement. Time momentum is minus the time velocity. -/
def EulerLagrange (a H : ℝ → ℝ) (x : ℝ → State) (D : Set ℝ) : Prop :=
  ∀ s ∈ D, Tangent (x s) ∧
    HasDerivAt (time ∘ x) (u (x s)) s ∧
    HasDerivAt (u ∘ x) (-(a (time (x s)) ^ 2 * H (time (x s)) * ‖w (x s)‖ ^ 2)) s ∧
    HasDerivAt (point ∘ x) (w (x s)) s ∧
    ∃ Q : Space, HasDerivAt (spatialMomentum a ∘ x) Q s ∧
      ∀ Y : Space, ⟪point (x s), Y⟫ = 0 → ⟪Q, Y⟫ = 0

theorem Step.spatial_deriv (hx : Step a H x s) (hc : Background a H m) :
    HasDerivAt (spatialMomentum a ∘ x)
      (-(a (time (x s)) ^ 2 * ‖w (x s)‖ ^ 2) • point (x s)) s := by
  apply (((hx.scale_deriv hc).fun_pow 2).fun_smul hx.w_deriv).congr_deriv
  simp only [Function.comp_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one, smul_sub, smul_smul]
  rw [show 2 * a (time (x s)) * (a (time (x s)) * H (time (x s)) * u (x s)) =
    a (time (x s)) ^ 2 * (2 * H (time (x s)) * u (x s)) by ring, sub_add_cancel, mul_neg]

theorem Geodesic.euler_lagrange (hx : Geodesic a H x D) (hc : Background a H m) :
    EulerLagrange a H x D := by
  intro s hs
  obtain ⟨hb, hd⟩ := hx s hs
  refine ⟨hb, hd.time_deriv, hd.u_deriv, hd.point_deriv, _, hd.spatial_deriv hc, ?_⟩
  intro Y hY
  rw [real_inner_smul_left, hY, mul_zero]

theorem normal_projection {p Q : Space} (hp : ‖p‖ = 1)
    (hQ : ∀ Y : Space, ⟪p, Y⟫ = 0 → ⟪Q, Y⟫ = 0) :
    Q = ⟪p, Q⟫ • p := by
  have he : ⟪p, Q - ⟪p, Q⟫ • p⟫ = 0 := by
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hp]
    ring
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  rw [inner_sub_left, hQ _ he, real_inner_smul_left, he, mul_zero, sub_zero]

/-- Differentiating tangency fixes the normal component of the momentum
derivative, including at a zero of the spatial velocity. -/
theorem normal_force (ho : IsOpen D) (hs : s ∈ D) (hb : ∀ t ∈ D, Tangent (x t))
    (hp : HasDerivAt (point ∘ x) (w (x s)) s)
    {Q : Space} (hd : HasDerivAt (spatialMomentum a ∘ x) Q s)
    (hQ : ∀ Y : Space, ⟪point (x s), Y⟫ = 0 → ⟪Q, Y⟫ = 0) :
    Q = -(a (time (x s)) ^ 2 * ‖w (x s)‖ ^ 2) • point (x s) := by
  have he : HasDerivAt (fun t => ⟪point (x t), spatialMomentum a (x t)⟫) 0 s := by
    apply (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq
    filter_upwards [ho.mem_nhds hs] with t ht
    rw [spatialMomentum, real_inner_smul_right, (hb t ht).2, mul_zero]
  have hz := (hp.inner ℝ hd).unique he
  simp only [Function.comp_apply, spatialMomentum, real_inner_smul_right,
    real_inner_self_eq_norm_sq] at hz
  rw [← eq_neg_of_add_eq_zero_left hz]
  exact normal_projection (hb s hs).1 hQ

theorem recover_acceleration (hc : Background a H m)
    (ht : HasDerivAt (time ∘ x) (u (x s)) s)
    (hd : HasDerivAt (spatialMomentum a ∘ x)
      (-(a (time (x s)) ^ 2 * ‖w (x s)‖ ^ 2) • point (x s)) s) :
    HasDerivAt (w ∘ x)
      ((-(‖w (x s)‖ ^ 2)) • point (x s) - (2 * H (time (x s)) * u (x s)) • w (x s)) s := by
  have ha := (hc.rate _).comp s ht
  have hn : ∀ t, 0 < a (time (x t)) := fun t => hc.positive.trans_le (hc.floor _)
  have hp := hn s
  have hi := (((ha.fun_pow 2).fun_inv (pow_pos hp 2).ne').fun_smul hd)
  have he : (w ∘ x) = fun t => (a (time (x t)) ^ 2)⁻¹ • spatialMomentum a (x t) := by
    funext t
    exact (inv_smul_smul₀ (pow_pos (hn t) 2).ne' (w (x t))).symm
  rw [he]
  apply hi.congr_deriv
  simp only [Function.comp_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one, spatialMomentum,
    smul_smul]
  rw [show (a (time (x s)) ^ 2)⁻¹ * -(a (time (x s)) ^ 2 * ‖w (x s)‖ ^ 2) =
        -(‖w (x s)‖ ^ 2) by field_simp,
    show -(2 * a (time (x s)) * (a (time (x s)) * H (time (x s)) * u (x s))) /
      (a (time (x s)) ^ 2) ^ 2 * a (time (x s)) ^ 2 =
      -(2 * H (time (x s)) * u (x s)) by field_simp,
    neg_smul, neg_smul, sub_eq_add_neg]

theorem EulerLagrange.geodesic (hx : EulerLagrange a H x D)
    (hc : Background a H m) (ho : IsOpen D) : Geodesic a H x D := by
  intro s hs
  obtain ⟨hb, ht, hu, hp, Q, hd, hQ⟩ := hx s hs
  have hforce := normal_force ho hs (fun t ht => (hx t ht).1) hp hd hQ
  rw [hforce] at hd
  exact ⟨hb, ht.prodMk (hu.prodMk (hp.prodMk (recover_acceleration hc ht hd)))⟩

theorem geodesic_iff (hc : Background a H m) (ho : IsOpen D) :
    Geodesic a H x D ↔ EulerLagrange a H x D :=
  ⟨fun h => h.euler_lagrange hc, fun h => h.geodesic hc ho⟩

theorem extend_euler_lagrange (hc : Background a H m) (ho : IsOpen D) (hd : IsPreconnected D)
    (hne : D.Nonempty) (hx : EulerLagrange a H x D) :
    ∃! y : ℝ → State, EulerLagrange a H y univ ∧ EqOn y x D := by
  obtain ⟨y, ⟨hy, he⟩, hu⟩ := extend hc ho hd hne (hx.geodesic hc ho)
  exact ⟨y, ⟨hy.euler_lagrange hc, he⟩, fun z hz => hu z ⟨hz.1.geodesic hc isOpen_univ, hz.2⟩⟩

end PC6472.Geodesics
