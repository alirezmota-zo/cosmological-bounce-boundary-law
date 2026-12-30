import BallLaw
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Local orthonormal frames of a positive smooth metric

We perform a finite Gram-Schmidt construction using rank-one corrections.
Each correction normalises one direction and removes its metric projection
from the others. The untouched Euclidean coordinate functionals continue
to agree with their initial values. This ensures that the next direction
is nonzero and hence has positive squared length.
-/

noncomputable section
open Set Filter Topology
open scoped ContDiff RealInnerProductSpace
namespace PC6472.Multi
open BallLaw

namespace Gram

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {G : E →L[ℝ] E →L[ℝ] ℝ} {A : E →L[ℝ] E} {u : E}

/-- One normalisation in the coordinate direction u. -/
def step (G : E →L[ℝ] E →L[ℝ] ℝ) (A : E →L[ℝ] E) (u : E) : E →L[ℝ] E :=
  let a := G (A u) (A u)
  A + ((Real.sqrt a)⁻¹ • innerSL ℝ u - a⁻¹ • (G (A u)).comp A).smulRight (A u)

theorem step_apply (v : E) :
    step G A u v = A v + ((Real.sqrt (G (A u) (A u)))⁻¹ * ⟪u,v⟫ -
      (G (A u) (A u))⁻¹ * G (A u) (A v)) • A u := rfl

theorem step_self (hu : ⟪u,u⟫ = 1) (ha : 0 < G (A u) (A u)) :
    step G A u u = (Real.sqrt (G (A u) (A u)))⁻¹ • A u := by
  rw [step_apply,hu,mul_one,inv_mul_cancel₀ ha.ne',sub_smul,one_smul]
  abel

theorem normalised (hu : ⟪u,u⟫ = 1) (ha : 0 < G (A u) (A u)) (v : E) :
    G (step G A u u) (step G A u v) = ⟪u,v⟫ := by
  rw [step_self hu ha,step_apply]
  simp
  have h := Real.sqrt_pos.mpr ha
  field_simp
  rw [Real.sq_sqrt ha.le]
  ring

theorem retained (hs : ∀ a b, G a b = G b a) {z : E} (hz : ⟪z,u⟫ = 0)
    (h : ∀ v, G (A z) (A v) = ⟪z,v⟫) (v : E) :
    G (step G A u z) (step G A u v) = ⟪z,v⟫ := by
  have he : step G A u z = A z := by
    rw [step_apply,real_inner_comm z,hs (A u) (A z),h,hz]
    simp
  rw [he,step_apply,map_add,map_smul,h,h,hz]
  simp

theorem untouched {z : E} (hz : ⟪z,u⟫ = 0)
    (h : ∀ v, ⟪z,A v⟫ = ⟪z,v⟫) (v : E) : ⟪z,step G A u v⟫ = ⟪z,v⟫ := by
  rw [step_apply,inner_add_right,real_inner_smul_right,h,h,hz]
  simp

variable [FiniteDimensional ℝ E] {g : E → E →L[ℝ] E →L[ℝ] ℝ} {q : E}

theorem smooth {B : E → E →L[ℝ] E} (hg : ContDiffAt ℝ ∞ g q) (hb : ContDiffAt ℝ ∞ B q)
    (hp : 0 < g q (B q u) (B q u)) : ContDiffAt ℝ ∞ (fun r => step (g r) (B r) u) q := by
  have h (v : E) := hb.clm_apply (contDiffAt_const (c := v))
  have l (v : E) := (hg.clm_apply (h u)).clm_apply (h v)
  have hs := ((l u).sqrt hp.ne').inv (Real.sqrt_pos.mpr hp).ne'
  have hi := (l u).inv hp.ne'
  rw [← contDiffWithinAt_univ,contDiffWithinAt_clm_apply]
  intro v
  rw [contDiffWithinAt_univ]
  exact (h v).add (((hs.mul (contDiffAt_const (c := ⟪u,v⟫))).sub (hi.mul (l v))).smul (h u))

/-- Directions in S are already normalised. Outside S the original
coordinate functionals are unchanged by B. -/
theorem partial_frame {ι : Type} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    (hs : ∀ᶠ r in 𝓝 q, ContDiffAt ℝ ∞ g r)
    (hp : ∀ᶠ r in 𝓝 q, (∀ u v, g r u v = g r v u) ∧ (∀ u, u ≠ 0 → 0 < g r u u))
    (S : Finset ι) :
    ∃ B : E → E →L[ℝ] E, ∀ᶠ r in 𝓝 q, ContDiffAt ℝ ∞ B r ∧
      (∀ i ∈ S, ∀ v, g r (B r (b i)) (B r v) = ⟪b i,v⟫) ∧
      (∀ i ∉ S, ∀ v, ⟪b i,B r v⟫ = ⟪b i,v⟫) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => ContinuousLinearMap.id ℝ E, Eventually.of_forall fun _ =>
      ⟨contDiffAt_const, ?_, fun _ _ _ => rfl⟩⟩
    simp
  | @insert i S hi ih =>
    obtain ⟨B,hB⟩ := ih
    refine ⟨fun r => step (g r) (B r) (b i), ?_⟩
    filter_upwards [hB, hs, hp] with r hr hg hpos
    have hunit : ⟪b i,b i⟫ = 1 := by simp
    have hne : B r (b i) ≠ 0 := by
      intro hz
      have he := hr.2.2 i hi (b i)
      rw [hz, inner_zero_right,hunit] at he
      exact zero_ne_one he
    have hpositive := hpos.2 _ hne
    have hzero (j : ι) (hne : j ≠ i) : ⟪b j,b i⟫ = 0 := by
      rw [orthonormal_iff_ite.mp b.orthonormal, ite_eq_right hne]
    refine ⟨smooth hg hr.1 hpositive, ?_, ?_⟩
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact normalised hunit hpositive
      · exact retained hpos.1 (hzero j (fun h => hi (h ▸ hj))) (hr.2.1 j hj)
    · intro j hj
      have hj' := not_or.mp (mt Finset.mem_insert.mpr hj)
      exact untouched (hzero j hj'.1) (hr.2.2 j hj'.2)

omit [FiniteDimensional ℝ E] in
/-- Linearity in the first slot extends the basis identities to all vectors. -/
theorem all_pairs {ι : Type} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    (h : ∀ i, ∀ v, G (A (b i)) (A v) = ⟪b i,v⟫) (u v : E) :
    G (A u) (A v) = ⟪u,v⟫ := by
  rw [← b.sum_repr' u]
  simp [map_sum, sum_inner,real_inner_smul_left,h]

end Gram

theorem local_orthonormal {m : ℕ}
    {g : Fibre m → Fibre m →L[ℝ] Fibre m →L[ℝ] ℝ} {q : Fibre m}
    (hs : ∀ᶠ r in 𝓝 q, ContDiffAt ℝ ∞ g r)
    (hp : ∀ᶠ r in 𝓝 q, (∀ u v, g r u v = g r v u) ∧ (∀ u, u ≠ 0 → 0 < g r u u)) :
    ∃ B : Fibre m → Fibre m →L[ℝ] Fibre m, ∀ᶠ r in 𝓝 q,
      ContDiffAt ℝ ∞ B r ∧ Function.Bijective (B r) ∧
      ∀ u v, g r (B r u) (B r v) = ⟪u,v⟫ := by
  let b := stdOrthonormalBasis ℝ (Fibre m)
  obtain ⟨B,hB⟩ := Gram.partial_frame b hs hp Finset.univ
  refine ⟨B, ?_⟩
  filter_upwards [hB] with r h
  have hg := Gram.all_pairs (G := g r) (A := B r) b (fun i => h.2.1 i (Finset.mem_univ _))
  have hi : Function.Injective (B r) := by
    rw [injective_iff_map_eq_zero]
    intro u hu
    have he := hg u u
    rw [hu,map_zero] at he
    exact inner_self_eq_zero.mp he.symm
  exact ⟨h.1,⟨hi,(LinearMap.injective_iff_surjective (f := (B r).toLinearMap)).mp hi⟩,hg⟩

end PC6472.Multi
