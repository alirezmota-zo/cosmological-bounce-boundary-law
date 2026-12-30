import PC6472
import ManyAC

/-!
# The comparison postulate in canonical plane coordinates

The signed two-column expression is the spatial determinant. On every
compact test window its sign stays positive for all sufficiently small
parameters. Thus the two formulations agree before taking the derivative,
with the same trial orbits, test functions and windows.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff Topology

namespace PC6472.Unified
open PC6472.Frame

variable {U K : Set Plane} {S : ℝ × Plane → Plane} {f : Fn}

private theorem det_plane (A : Plane →ₗ[ℝ] Plane) :
    LinearMap.det A = (A (1,0)).1 * (A (0,1)).2 - (A (1,0)).2 * (A (0,1)).1 := by
  rw [← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ), Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, mul_comm]

/-- Identification of the two signed spatial Jacobians at every parameter. -/
theorem jac_eq (S : ℝ × Plane → Plane) (t : ℝ) (z : Plane) :
    Multi.jac S t z = Frame.jac S t z :=
  det_plane (Multi.spatial S t z).toLinearMap

/-- The parameter neighbourhood can be chosen uniformly over a compact window. -/
theorem window_positive (ho : IsOpen U) (hs : ContDiff ℝ ∞ S) (hi : ∀ p ∈ U, S (0,p) = p)
    (hK : IsCompact K) (hku : K ⊆ U) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ∀ z ∈ K, 0 < Multi.jac S t z := by
  apply hK.eventually_forall_of_forall_eventually
  intro z hz
  have hpos : 0 < Multi.jac S 0 z := by
    rw [Multi.jac_identity ho hs hi (hku hz)]
    exact zero_lt_one
  exact (Multi.jac_smooth hs).continuous.continuousAt.eventually (eventually_gt_nhds hpos)

theorem window_eq (f g : Fn) (ho : IsOpen U) (hs : ContDiff ℝ ∞ S)
    (hi : ∀ p ∈ U, S (0,p) = p) (hK : IsCompact K) (hku : K ⊆ U) :
    (fun ε : ℝ => ∫ z in K, f z * (g (S (ε,z)) * Frame.jac S ε z)) =ᶠ[𝓝 0]
      (fun ε : ℝ => ∫ z in K, f z * ((g * (fun _ : Plane => (1 : ℝ))) (S (ε,z)) * |Multi.jac S ε z|)) := by
  filter_upwards [window_positive ho hs hi hK hku] with t ht
  apply setIntegral_congr_fun hK.measurableSet
  intro z hz
  dsimp only
  rw [abs_of_pos (ht z hz), jac_eq, Pi.mul_apply, mul_one]

/-- In a canonical plane chart the reference weight is one. -/
theorem stable_iff (ho : IsOpen U) (hs : ContDiff ℝ ∞ S) (hi : ∀ p ∈ U, S (0,p) = p) :
    Frame.Stable f U S ↔ Multi.Stable volume f U (fun _ => 1) S := by
  constructor
  · intro h g hg hk hu K hK hku hsk
    exact (h g ⟨hg,hk,hu⟩ K hK hku hsk).congr_of_eventuallyEq (window_eq f g ho hs hi hK hku).symm
  · intro h g hg K hK hku hsk
    exact (h g hg.1 hg.2.1 hg.2.2 K hK hku hsk).congr_of_eventuallyEq (window_eq f g ho hs hi hK hku)

/-- The one-field trial class with the general weighted comparison equation. -/
def Blind (κ L : ℝ) (V : ℝ → ℝ) (f : Fn) : Prop :=
  ∀ (δ : ℝ → ℝ) (T : ℝ) (P : Physics.X → Plane) (U : Set Plane) (S : ℝ × Plane → Plane),
    ContDiff ℝ ∞ δ → HasCompactSupport δ → tsupport δ ⊆ Ioo 0 L → 0 < T →
    ContDiff ℝ ∞ P → IsOpen U → ContDiff ℝ ∞ S → (∀ p ∈ U, S (0,p) = p) →
    (∀ᶠ ε in 𝓝 (0:ℝ), ∀ p ∈ U, Physics.Trial κ L V δ P T ε p (S (ε,p))) →
    Multi.Stable volume f U (fun _ => 1) S

theorem blind_iff (κ L : ℝ) (V : ℝ → ℝ) (f : Fn) :
    Physics.Blind κ L V f ↔ Blind κ L V f := by
  constructor
  · intro h δ T P U S hd hc ht hT hP ho hs hi htrial
    exact (stable_iff ho hs hi).mp (h δ T P U S hd hc ht hT hP ho hs hi htrial)
  · intro h δ T P U S hd hc ht hT hP ho hs hi htrial
    exact (stable_iff ho hs hi).mpr (h δ T P U S hd hc ht hT hP ho hs hi htrial)

end PC6472.Unified
