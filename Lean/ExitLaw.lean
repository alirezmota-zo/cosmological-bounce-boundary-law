import Events
import Periodic

/-! Conditioning on the complete exit class, with its actual Borel probability. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped ContDiff
namespace PC6472.Events
open Matching

theorem conditional {κ m A F : ℝ} (hk : 0 < κ) (hm : 0 < m) (hA : 0 < A) (hF : 0 < F)
    (hwide : 12 ≤ κ * F ^ 2) (hsmall : m ≤ A / (80 * κ * F ^ 2)) (N : ℝ) :
    let L := 2 * Real.pi * F
    let V := potential m A F
    let μ := CanonicalForm.area (Law.period L) κ V
    let P := Physics.probability κ L V
    let D := event κ m A F N
    MeasurableSet D ∧ 0 < P D ∧ IsProbabilityMeasure (cond P D) ∧
      ∀ E, cond P D E = μ (D ∩ E) / μ D := by
  intro L V μ P D
  have hv : ContDiff ℝ ∞ V := by unfold V potential; fun_prop
  have hp : ∀ q, 0 < V q := fun q => hm.trans_le (potential_floor hA.le F q)
  let R := fun q => Momentum.radius κ (V q)
  let W := 2 * Real.pi ^ 2
  have hr : Continuous R := continuous_const.div hv.continuous (fun q => (hp q).ne')
  have hD := event_borel hk hm hA F N
  have hd := event_positive hk hm hA hF hwide hsmall N
  have hpos : 0 < Law.canonical (Law.period L) R W D := by
    by_contra! h
    have he := nonpos_iff_eq_zero.mp h
    change 0 < Law.law (Law.period L) R W D at hd
    rw [Law.law,smul_apply,he,smul_zero] at hd
    exact lt_irrefl _ hd
  refine ⟨hD,hd,?_⟩
  have he : μ = Law.canonical (Law.period L) R W :=
    CanonicalForm.area_eq_canonical _ hk hv hp
  rw [he]
  exact Law.conditional_law hr.measurable (fun q => Momentum.radius_pos hk (hp q))
    (Law.period_integrable L hr) (by positivity) hD hpos

end PC6472.Events
