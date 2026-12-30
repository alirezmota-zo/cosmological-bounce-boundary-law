import Main
import ExitLaw
import Intervals
import CurvatureCommutator
import Tails
import BallLaw

/-!
# PC-6472. Selection followed by conditioning

The postulate concerns the unconditioned marked ensemble. Restriction to
complete exits occurs only afterwards. The resulting probability is a
ratio of areas computed from the Lagrangian. All marked states in this
event have a unique global solution, with the Einstein and scalar equations
in every adapted orthonormal frame and geodesic completeness.
-/
noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace PC6472
open Matching Boundary Events

def ExitSpacetime (κ : ℝ) (V : ℝ → ℝ) (N : ℝ) (p : Frame.Plane) (y : ℝ → State) : Prop :=
  Datum κ V p (y 0) ∧ (∀ t, Solves κ V y t) ∧
  (∀ t, a (y 0) ≤ a (y t) ∧ curvature κ V (y t) = 1) ∧
  (∀ t > 0, 0 < H (y t) ∧ H (y (-t)) < 0) ∧
  ExitInterval V N 1 y ∧ ExitInterval V N (-1) y ∧
  Geodesics.Complete (a ∘ y) (H ∘ y) ∧
  ∀ x : Geodesics.Ambient, ‖x.2‖ = 1 → Nonempty (Geodesics.Axes x) ∧
    ∀ B : Geodesics.Axes x,
      Geodesics.EinsteinScalarAt (a ∘ y) (H ∘ y) (φ ∘ y) (v ∘ y) V κ B

theorem selected_exits {κ m A F : ℝ} (hk : 0 < κ) (hm : 0 < m) (hA : 0 < A) (hF : 0 < F)
    (hwide : 12 ≤ κ * F ^ 2) (hsmall : m ≤ A / (80 * κ * F ^ 2)) (N : ℝ) :
    let L := 2 * Real.pi * F
    let V := potential m A F
    let μ := CanonicalForm.area (Law.period L) κ V
    let D := event κ m A F N
    (∃! ν, Physics.Admissible κ L V ν) ∧
    ∀ ν, Physics.Admissible κ L V ν →
      ν = Physics.probability κ L V ∧ MeasurableSet D ∧ 0 < ν D ∧
      IsProbabilityMeasure (cond ν D) ∧
      (∀ E, cond ν D E = μ (D ∩ E) / μ D) ∧
      ∀ p ∈ D, ∃! y, ExitSpacetime κ V N p y := by
  intro L V μ D
  have h : ∀ ν, Physics.Admissible κ L V ν ↔ ν = Physics.probability κ L V :=
    (main hk hm hA hF hwide hsmall N).2.2.2.2.2.2.1
  refine ⟨⟨_, (h _).mpr rfl, fun ν hv => (h ν).mp hv⟩, ?_⟩
  intro ν hv
  rw [(h ν).mp hv]
  obtain ⟨hd, hp, hc, hratio⟩ := conditional hk hm hA hF hwide hsmall N
  refine ⟨rfl,hd,hp,hc,hratio,?_⟩
  intro p hmem
  obtain ⟨y, ⟨hb,hs,hr,hh,he,hg,hcpl⟩, hu⟩ := event_intervals hk hm hA hmem
  refine ⟨y, ⟨hb,hs,hr,hh,he,hg,hcpl,?_⟩,?_⟩
  · intro x hx
    exact ⟨Geodesics.axes_exist hx, fun B =>
      (hs x.1).einstein_scalar (hb.2.2.1.trans_le (hr x.1).1) (hr x.1).2 B⟩
  · rintro w ⟨b,s,r,i,e,g,c,_⟩
    exact hu w ⟨b,s,r,i,e,g,c⟩

end PC6472
