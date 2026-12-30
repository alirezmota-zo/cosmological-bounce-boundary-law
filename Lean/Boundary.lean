import Passage
import Momentum
import Matching

/-! From a draw in the momentum strip to the unique Einstein–scalar germ.
The cosine specialisation also joins normalisation to the weak frame theorem. -/
noncomputable section
open Set MeasureTheory Filter Real
open scoped Topology ContDiff
namespace PC6472.Boundary
open Matching

def Datum (κ : ℝ) (V : ℝ → ℝ) (z : ℝ × ℝ) (b : State) : Prop :=
  φ b = z.1 ∧ H b = 0 ∧ 0 < a b ∧ v b ^ 2 < V (φ b) ∧ curvature κ V b = 1 ∧
  a b ^ 3 * v b = z.2

def Enters (κ : ℝ) (V : ℝ → ℝ) (z : ℝ × ℝ) : Prop :=
  ∃ x : ℝ → State, Datum κ V z (x 0) ∧
    (∀ᶠ t in 𝓝 0, Solves κ V x t ∧ curvature κ V (x t) = 1 ∧ 0 < a (x t)) ∧
    (∀ᶠ t in 𝓝[<] 0, H (x t) < 0) ∧ (∀ᶠ t in 𝓝[>] 0, 0 < H (x t)) ∧
    ∀ y : ℝ → State, Datum κ V z (y 0) → (∀ᶠ t in 𝓝 0, Solves κ V y t) → x =ᶠ[𝓝 0] y

theorem recover {κ : ℝ} {V : ℝ → ℝ} (hk : 0 < κ) (hV : ∀ q, 0 < V q)
    {z : ℝ × ℝ} (hz : z ∈ Law.strip (fun q => Momentum.radius κ (V q))) :
    ∃! b, Datum κ V z b := by
  have hr : ‖z.2‖ < Momentum.radius κ (V z.1) := by
    rw [Real.norm_eq_abs]
    exact Law.mem_strip.mp hz
  obtain ⟨⟨s,u⟩, h, hu⟩ := (Momentum.bounce_iff hk (hV z.1) z.2).mp hr
  simp only [Real.norm_eq_abs, sq_abs, smul_eq_mul] at h hu
  refine ⟨(s,z.1,u,0), ⟨rfl,rfl,h.1,h.2.1,?_,h.2.2.2⟩, ?_⟩
  · change s ^ 2 * (κ * (V z.1 + u ^ 2 / 2) / 3 - (0:ℝ) ^ 2) = 1
    linear_combination h.2.2.1 / 3
  · rintro ⟨r,p,w,D⟩ ⟨hp,hD,hr,hw,hC,hP⟩
    change p = z.1 at hp
    change D = 0 at hD
    subst p D
    have he : (r,w) = (s,u) := by
      apply hu
      refine ⟨hr,hw,?_,hP⟩
      change r ^ 2 * (κ * (V z.1 + w ^ 2 / 2) / 3 - (0:ℝ) ^ 2) = 1 at hC
      change r ^ 2 * (κ * (V z.1 + w ^ 2 / 2)) = 3
      linear_combination 3 * hC
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    rfl

theorem matching_from_draw {κ : ℝ} {V : ℝ → ℝ} (hk : 0 < κ) (hv : ∀ q, 0 < V q)
    (hV : ContDiff ℝ 2 V) {z : ℝ × ℝ}
    (hz : z ∈ Law.strip (fun q => Momentum.radius κ (V q))) : Enters κ V z := by
  obtain ⟨b,hb,huniq⟩ := recover hk hv hz
  have ⟨_,h0,ha,hv',hc,_⟩ := hb
  obtain ⟨x,hx,hs,hl,hr,hu⟩ := marked_matching hV hk b ha hc h0 hv'
  exact ⟨x, hx.symm ▸ hb, hs, hl, hr, fun y hy h => hu y (huniq _ hy) h⟩

/-- The probability and almost-sure matching are unconditional within this model.
Only the last clause on an arbitrary competing probability uses the passage response hypotheses. -/
theorem cosine_boundary {m A F κ : ℝ} (hm : 0 < m) (hA : 0 < A) (hF : 0 < F) (hk : 0 < κ) :
    let V := potential m A F
    let L := 2 * π * F
    let μ := Law.period L
    let R := fun q => Momentum.radius κ (V q)
    let W := 2 * π ^ 2
    0 < Law.Z μ R W ∧
    Law.Z μ R W = W * 2 * (√(2 / κ)) ^ 3 * (L / √(m * (m + A))) ∧
    IsProbabilityMeasure (Law.law μ R W) ∧
    (∀ᵐ z ∂Law.law μ R W, Enters κ V z) ∧
    (∀ (ν : Measure Frame.Plane) [IsProbabilityMeasure ν] (f : Frame.Fn),
      LocallyIntegrable f volume →
      ν = (Law.canonical μ R W).withDensity (fun z => ENNReal.ofReal (f z)) →
      Passage.Available f (Strip.domain L R (deriv V)) → ν = Law.law μ R W) := by
  intro V L μ R W
  have hv : ∀ q, 0 < V q := fun q => hm.trans_le (potential_floor hA.le F q)
  have hV : ContDiff ℝ 2 V := potential_C2 m A F
  have hr : Continuous R := continuous_const.div hV.continuous (fun q => (hv q).ne')
  have hp : ∀ x, 0 < R x := fun x => div_pos (by positivity) (hv x)
  obtain ⟨hZ,heq,-,hprob⟩ := Law.cosine_law hm hA.le hF hk
  refine ⟨hZ,heq,hprob,?_,?_⟩
  · have h := Strip.ae_domain L W (deriv V) hr.measurable
    apply Measure.ae_smul_measure _ _
    filter_upwards [h] with z hz
    exact matching_from_draw hk hv hV (Law.mem_strip.mpr hz.2.1)
  · intro ν hν f hf hn hfr
    have hg : Continuous (deriv V) := (ContDiff.deriv' (n := 1) hV).continuous
    have hmid : 0 < π * F := by positivity
    have hnc : ∃ q ∈ Ioo 0 L, deriv V q ≠ 0 :=
      ⟨π * F / 2, ⟨half_pos hmid, by unfold L; linarith⟩,
        (potential_downhill hA hF (half_pos hmid) (half_lt_self hmid)).ne⟩
    exact Passage.selected hr hp hg hnc (by unfold W; positivity) hf hn hfr

end PC6472.Boundary
