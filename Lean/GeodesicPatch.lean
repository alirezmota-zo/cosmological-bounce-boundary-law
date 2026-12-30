import Geodesics
import Complete

/-!
# Application to the marked two-sided histories

Regularity of the two coefficient functions follows directly from the
equations. In particular the proof does not assume extra regularity of a
curve obtained by joining the outward branches.
-/

noncomputable section
namespace PC6472.Matching

variable {κ m A F T : ℝ} {V : ℝ → ℝ} {b : State} {z : ℝ → State}

theorem solution_C1 (hV : ContDiff ℝ 2 V) (hz : ∀ t, Solves κ V z t) : ContDiff ℝ 1 z := by
  have hd : ∀ t, HasDerivAt z (field κ V (z t)) t := hz
  have hs : Differentiable ℝ z := fun t => (hd t).differentiableAt
  rw [contDiff_one_iff_deriv]
  refine ⟨hs, ?_⟩
  rw [show deriv z = field κ V ∘ z from funext fun t => (hd t).deriv]
  exact (field_C1 κ hV).continuous.comp hs.continuous

theorem geodesic_background (hV : ContDiff ℝ 2 V) (hz : ∀ t, Solves κ V z t)
    (hm : 0 < m) (ha : ∀ t, m ≤ a (z t)) : Geodesics.Background (a ∘ z) (H ∘ z) m := by
  have hs := solution_C1 hV hz
  have hc : ContDiff ℝ 1 H := contDiff_snd.comp (contDiff_snd.comp contDiff_snd)
  exact ⟨hm, ha, fun t => (hz t).scale, contDiff_fst.comp hs, hc.comp hs⟩

theorem LongHistory.geodesic_background (hz : LongHistory κ m A F T b z) (ha : 0 < a b) :
    Geodesics.Background (a ∘ z) (H ∘ z) (a b) :=
  Matching.geodesic_background (potential_C2 m A F) hz.2.1 ha (fun t => (hz.2.2.1 t).1)

/-- Every spatial direction and every sign of the tangent norm are allowed. -/
theorem LongHistory.geodesically_complete (hz : LongHistory κ m A F T b z) (ha : 0 < a b) :
    Geodesics.Complete (a ∘ z) (H ∘ z) :=
  (hz.geodesic_background ha).complete

end PC6472.Matching
