import Rigidity
import Strip
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Weak invariance under local frames of two smooth vector fields.
Coordinates of a local field may be extended smoothly after shrinking the patch. -/
open MeasureTheory Filter Set Metric ContinuousLinearMap
open scoped Topology ContDiff
noncomputable section
namespace PC6472.Frame

abbrev Plane := ℝ × ℝ
abbrev Fn := Plane → ℝ

def Test (U : Set Plane) (g : Fn) : Prop :=
  ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ tsupport g ⊆ U

def J (f g : Fn) : Plane →L[ℝ] ℝ := ∫ t, f t • fderiv ℝ g t

/-- The distributional equation (a,b)·Df = 0 in a canonical chart. -/
def Invariant (f : Fn) (U : Set Plane) (a b : Fn) : Prop :=
  ∀ g : Fn, Test U g → J f (g * a) (1,0) + J f (g * b) (0,1) = 0

variable {U : Set Plane} {g h f a b c d : Fn}

theorem Test.mul (hg : Test U g) (ha : ContDiff ℝ ∞ a) : Test U (g * a) := by
  have hs : tsupport (g * a) ⊆ tsupport g := tsupport_mul_subset_left
  exact ⟨hg.1.mul ha, HasCompactSupport.of_support_subset_isCompact hg.2.1.isCompact
    ((subset_tsupport _).trans hs), hs.trans hg.2.2⟩

theorem Test.div (hg : Test U g) (ha : ContDiff ℝ ∞ a) (hn : ∀ x ∈ U, a x ≠ 0) :
    Test U (g / a) := by
  have hs : tsupport (g / a) ⊆ tsupport g := by
    rw [div_eq_mul_inv]
    exact tsupport_mul_subset_left
  refine ⟨contDiff_iff_contDiffAt.mpr ?_, HasCompactSupport.of_support_subset_isCompact
    hg.2.1.isCompact ((subset_tsupport _).trans hs), hs.trans hg.2.2⟩
  intro x
  by_cases hx : x ∈ tsupport g
  · exact hg.1.contDiffAt.div ha.contDiffAt (hn x (hg.2.2 hx))
  · exact (contDiff_const (c := (0 : ℝ))).contDiffAt.congr_of_eventuallyEq
      (notMem_tsupport_iff_eventuallyEq.mp (mt (@hs x) hx))

theorem J_add (hf : LocallyIntegrable f volume) (hg : Test U g) (hh : Test U h) :
    J f (g + h) = J f g + J f h := by
  unfold J
  rw [← integral_add (hf.integrable_smul_right_of_hasCompactSupport
    (hg.1.continuous_fderiv (by simp)) (hg.2.1.fderiv ℝ))
    (hf.integrable_smul_right_of_hasCompactSupport
    (hh.1.continuous_fderiv (by simp)) (hh.2.1.fderiv ℝ))]
  apply integral_congr_ae
  filter_upwards with x
  rw [fderiv_add (hg.1.differentiable (by simp) x) (hh.1.differentiable (by simp) x), smul_add]

theorem frame_zero (hf : LocallyIntegrable f volume)
    (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (hc : ContDiff ℝ ∞ c) (hd : ContDiff ℝ ∞ d)
    (hn : ∀ x ∈ U, a x * d x - b x * c x ≠ 0)
    (h1 : Invariant f U a b) (h2 : Invariant f U c d) :
    Rigidity.WeakZero volume f U := by
  intro g hg hk hs
  have ht : Test U g := ⟨hg,hk,hs⟩
  let Δ := a * d - b * c
  have hΔ : ContDiff ℝ ∞ Δ := (ha.mul hd).sub (hb.mul hc)
  have lin : ∀ u v : Fn, Test U u → Test U v →
      J f (u * a + v * c) (1,0) + J f (u * b + v * d) (0,1) = 0 := by
    intro u v hu hv
    rw [J_add hf (hu.mul ha) (hv.mul hc), J_add hf (hu.mul hb) (hv.mul hd)]
    change (J f (u*a) (1,0) + J f (v*c) (1,0)) + (J f (u*b) (0,1) + J f (v*d) (0,1)) = 0
    linarith only [h1 u hu,h2 v hv]
  have aux : ∀ x, g x / Δ x * (a x * d x - b x * c x) = g x := by
    intro x
    by_cases hx : x ∈ U
    · exact div_mul_cancel₀ (g x) (hn x hx)
    · have hz : g x = 0 := Function.notMem_support.mp (fun hx' => hx (hs (subset_tsupport g hx')))
      simp [hz]
  let r := g / Δ
  have hr : Test U r := ht.div hΔ hn
  have j0 : J f 0 = 0 := by simp [J]
  have he : J f g (1,0) = 0 := by
    have h := lin (r*d) (r*(-b)) (hr.mul hd) (hr.mul hb.neg)
    have e1 : r*d*a + r*(-b)*c = g := by
      funext x
      simp only [Pi.add_apply, Pi.mul_apply, Pi.neg_apply, r, Pi.div_apply]
      linear_combination aux x
    have e2 : r*d*b + r*(-b)*d = 0 := by ring
    rw [e1,e2,j0] at h
    simpa using h
  have he' : J f g (0,1) = 0 := by
    have h := lin (r*(-c)) (r*a) (hr.mul hc.neg) (hr.mul ha)
    have e1 : r*(-c)*a + r*a*c = 0 := by ring
    have e2 : r*(-c)*b + r*a*d = g := by
      funext x
      simp only [Pi.add_apply, Pi.mul_apply, Pi.neg_apply, r, Pi.div_apply]
      linear_combination aux x
    rw [e1,e2,j0] at h
    simpa using h
  change J f g = 0
  apply ContinuousLinearMap.ext
  rintro ⟨x,y⟩
  have e : (x,y) = x • ((1,0) : Plane) + y • ((0,1) : Plane) := by simp
  rw [e, map_add, map_smul, map_smul, he, he']
  simp

/-- Local frame hypotheses, without imposing any differentiability on f. -/
def Frames (f : Fn) (D : Set Plane) : Prop :=
  ∀ z ∈ D, ∃ (U : Set Plane) (a b c d : Fn),
    IsOpen U ∧ IsConnected U ∧ z ∈ U ∧ U ⊆ D ∧
    ContDiff ℝ ∞ a ∧ ContDiff ℝ ∞ b ∧ ContDiff ℝ ∞ c ∧ ContDiff ℝ ∞ d ∧
    (∀ x ∈ U, a x * d x - b x * c x ≠ 0) ∧ Invariant f U a b ∧ Invariant f U c d

/-- From the two local weak equations to uniqueness of the marked probability. -/
theorem selected {L W : ℝ} {R G : ℝ → ℝ}
    (hr : Continuous R) (hp : ∀ x, 0 < R x) (hg : Continuous G)
    (hnc : ∃ x ∈ Ioo 0 L, G x ≠ 0) (hW : 0 < W)
    {ν : Measure Plane} [IsProbabilityMeasure ν] (hf : LocallyIntegrable f volume)
    (hn : ν = (Law.canonical (Law.period L) R W).withDensity (fun z => ENNReal.ofReal (f z)))
    (h : Frames f (Strip.domain L R G)) :
    ν = Law.law (Law.period L) R W := by
  apply Strip.unique_of_ae_constant (G := G) hr hp hW hn
  let : Measure.IsAddHaarMeasure (volume : Measure Plane) := by
    rw [Measure.volume_eq_prod ℝ ℝ]
    infer_instance
  have ho := Strip.domain_open L hr hg
  simp only [← ae_restrict_iff' ho.measurableSet]
  apply Law.connected_constant (Strip.domain_connected hr hp hnc)
    (fun _ hu hne _ => hu.measure_pos volume hne)
  intro z hz
  obtain ⟨U, a, b, c, d, hu, huc, hzu, hs, ha,hb,hc,hd,hΔ,h1,h2⟩ := h z hz
  obtain ⟨k, hk⟩ := Rigidity.weak_const hf hu huc (frame_zero hf ha hb hc hd hΔ h1 h2)
  exact ⟨U,k,hu,hzu,hs,(ae_restrict_iff' hu.measurableSet).mpr hk⟩

end PC6472.Frame
