import Frame
import Adjoint

/-!
# From a scalar passage response to local frames and the marked law

The inputs here are local vector fields, their weak invariance, and a
Duhamel representation of the response against each covector. In particular
the geometric construction of these fields, the realisation of time tests
by potential changes, and the derivation of the adjoint equations from
the flow are hypotheses. Non-degeneracy of a pair of fields is proved here.
-/

open MeasureTheory Set Metric
open scoped ContDiff

noncomputable section
namespace PC6472.Passage

open _root_.PC6472.Frame

variable {f : Fn} {z : Plane} {D : Set Plane}

/-- A local family at z. Only the components are extended globally. The
weak equation for each member is imposed on its own open patch. -/
structure Family (f : Fn) (z : Plane) where
  ι : Type
  a : ι → Fn
  b : ι → Fn
  U : ι → Set Plane
  smooth_a : ∀ i, ContDiff ℝ ∞ (a i)
  smooth_b : ∀ i, ContDiff ℝ ∞ (b i)
  patch : ∀ i, IsOpen (U i)
  contains : ∀ i, z ∈ U i
  invariant : ∀ i, Invariant f (U i) (a i) (b i)

/-- Sufficient condition for the covector pullback to be faithful at the
bounce. Here d and Jv are the two partial derivatives of the momentum in
the field and velocity coordinates, respectively. -/
theorem faithful_of_triangular {p r B C d Jv : ℝ} (hj : Jv ≠ 0)
    (hB : B = p + r * d) (hC : C = r * Jv) (hb : B = 0) (hc : C = 0) :
    p = 0 ∧ r = 0 := by
  have hr := (mul_eq_zero.mp (hC.symm.trans hc)).resolve_right hj
  exact ⟨by simpa [hB, hr] using hb, hr⟩

/-- Data for a single covector p dφ + r dP at z. The same adjoint must
represent all time tests for this covector. No spanning hypothesis is made. -/
structure Response (A : Family f z) (p r : ℝ) where
  κ : ℝ
  T : ℝ
  H : ℝ → ℝ
  v : ℝ → ℝ
  G : ℝ → ℝ
  B : ℝ → ℝ
  C : ℝ → ℝ
  q : ℝ → ℝ
  duration : 0 < T
  regH : ContDiff ℝ 1 H
  regv : ContDiff ℝ 1 v
  regB : Continuous B
  regC : ContDiff ℝ 1 C
  regq : Continuous q
  bounce : H 0 = 0
  margin : 0 < κ * v 0 ^ 2 + deriv H 0
  expansion : ∀ t ∈ Ioo 0 T, 0 < H t
  gap : ∀ t ∈ Ioo 0 T, 2 * H t ^ 2 ≤ κ * v t ^ 2 + deriv H t
  moving : ∀ t ∈ Ioo 0 T, v t ≠ 0
  velocity : ∀ t ∈ Ioo 0 T, HasDerivAt v (-3 * H t * v t - G t) t
  adjointC : ∀ t ∈ Ioo 0 T,
    HasDerivAt C (-B t + 3 * H t * C t + 2 * κ * q t * v t / 3) t
  adjointq : ∀ t ∈ Ioo 0 T, HasDerivAt q (3 * C t * v t + 2 * H t * q t) t
  flow : ∀ t ∈ Ioo 0 T, B t * v t + C t * (-3 * H t * v t - G t) + q t * deriv H t = 0
  faithful : B 0 = 0 → C 0 = 0 → q 0 = 0 → p = 0 ∧ r = 0
  duhamel : ∀ g : ℝ → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g → tsupport g ⊆ Ioo 0 T →
    ∃ i : A.ι, p * A.a i z + r * A.b i z =
      ∫ t, -C t / v t * deriv g t + κ * q t / 3 * g t

/-- The family at a point is common to all covectors. -/
def Available (f : Fn) (D : Set Plane) : Prop :=
  ∀ z ∈ D, ∃ A : Family f z, ∀ p r : ℝ, Nonempty (Response A p r)

theorem Response.annihilator_zero {A : Family f z} {p r : ℝ} (R : Response A p r)
    (ha : ∀ i, p * A.a i z + r * A.b i z = 0) : p = 0 ∧ r = 0 := by
  have hz := Adjoint.scalar_annihilation R.duration R.regH R.regv R.regC R.regq
    R.bounce R.margin R.expansion R.gap R.moving R.velocity R.adjointC R.adjointq R.flow
    (fun g hg hk hs => by
      obtain ⟨i, hi⟩ := R.duhamel g hg hk hs
      exact hi.symm.trans (ha i))
  obtain ⟨hb, hc, hq⟩ := Adjoint.zero_at_bounce R.duration R.regB R.regC.continuous R.regq hz
  exact R.faithful hb hc hq

/-- In dimension two the vanishing of the common annihilator produces a
nonzero minor even when the family has an arbitrary index set. -/
theorem independent_pair {ι : Type*} (a b : ι → ℝ)
    (h : ∀ p r : ℝ, (∀ i, p * a i + r * b i = 0) → p = 0 ∧ r = 0) :
    ∃ i j, a i * b j - b i * a j ≠ 0 := by
  have ha : ∃ i, a i ≠ 0 := by
    by_contra! hn
    exact one_ne_zero (h 1 0 (fun i => by simp [hn i])).1
  obtain ⟨i, hi⟩ := ha
  refine ⟨i, ?_⟩
  by_contra! hn
  exact hi (h (-(b i)) (a i) (fun j => by linarith only [hn j])).2

theorem restrict_invariant {U V : Set Plane} {a b : Fn} (hs : U ⊆ V)
    (h : Invariant f V a b) : Invariant f U a b := by
  intro g hg
  exact h g ⟨hg.1, hg.2.1, hg.2.2.trans hs⟩

/-- Shrink both patches to one connected ball on which the chosen
determinant stays nonzero. -/
theorem frames (ho : IsOpen D) (h : Available f D) : Frames f D := by
  intro z hz
  obtain ⟨A, hA⟩ := h z hz
  obtain ⟨i, j, hΔ⟩ := independent_pair (fun i => A.a i z) (fun i => A.b i z)
    (fun p r ha => by
      obtain ⟨R⟩ := hA p r
      exact R.annihilator_zero ha)
  let Δ := fun x => A.a i x * A.b j x - A.b i x * A.a j x
  have hc : Continuous Δ :=
    ((A.smooth_a i).continuous.mul (A.smooth_b j).continuous).sub
      ((A.smooth_b i).continuous.mul (A.smooth_a j).continuous)
  have hs : IsOpen (D ∩ A.U i ∩ A.U j ∩ {x | Δ x ≠ 0}) :=
    ((ho.inter (A.patch i)).inter (A.patch j)).inter (isOpen_ne_fun hc continuous_const)
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp hs z
    ⟨⟨⟨hz, A.contains i⟩, A.contains j⟩, hΔ⟩
  have hz' : z ∈ ball z ε := mem_ball_self hε
  exact ⟨ball z ε, A.a i, A.b i, A.a j, A.b j, isOpen_ball,
    (convex_ball z ε).isConnected ⟨z, hz'⟩, hz', fun _ hx => (hb hx).1.1.1,
    A.smooth_a i, A.smooth_b i, A.smooth_a j, A.smooth_b j,
    fun _ hx => (hb hx).2,
    restrict_invariant (fun _ hx => (hb hx).1.1.2) (A.invariant i),
    restrict_invariant (fun _ hx => (hb hx).1.2) (A.invariant j)⟩

/-- The marked law follows from the local response and weak invariance
hypotheses without an additional assumption that the fields span. -/
theorem selected {L W : ℝ} {R G : ℝ → ℝ}
    (hr : Continuous R) (hp : ∀ x, 0 < R x) (hg : Continuous G)
    (hnc : ∃ x ∈ Ioo 0 L, G x ≠ 0) (hW : 0 < W)
    {ν : Measure Plane} [IsProbabilityMeasure ν] (hf : LocallyIntegrable f volume)
    (hn : ν = (Law.canonical (Law.period L) R W).withDensity (fun z => ENNReal.ofReal (f z)))
    (h : Available f (Strip.domain L R G)) :
    ν = Law.law (Law.period L) R W :=
  Frame.selected hr hp hg hnc hW hf hn (frames (Strip.domain_open L hr hg) h)

end PC6472.Passage
