import PathSpace
import Superposition

/-! A short-time solver with an arbitrary additive path as input. -/
noncomputable section
open Set Filter MeasureTheory Topology
open scoped ContDiff

namespace PC6472.Flow
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem implicit {A : E → E} {x : E} (hA : ∀ᶠ u in 𝓝 x, ContDiffAt ℝ ∞ A u) :
    ∃ Y : ℝ × E → E, ∀ᶠ z in 𝓝 ((0 : ℝ),x), ContDiffAt ℝ ∞ Y z ∧
      Y z = z.2 + z.1 • A (Y z) := by
  let f := fun z : ℝ × E => (z.1,z.2 - z.1 • (A z.2 - A x))
  have hf : ∀ᶠ z in 𝓝 ((0:ℝ),x), ContDiffAt ℝ ∞ f z := by
    filter_upwards [(continuous_snd.tendsto ((0:ℝ),x)).eventually hA] with z hz
    exact contDiffAt_fst.prodMk (contDiffAt_snd.sub
      (contDiffAt_fst.smul ((hz.comp z contDiffAt_snd).sub contDiffAt_const)))
  have hd : HasFDerivAt f ((ContinuousLinearEquiv.refl ℝ (ℝ × E)) : (ℝ × E) →L[ℝ] (ℝ × E))
      ((0:ℝ),x) := by
    have ha := (hA.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
    have h := (hasFDerivAt_fst (𝕜 := ℝ) (p := ((0:ℝ),x))).prodMk
      (hasFDerivAt_snd.sub (hasFDerivAt_fst.smul
        ((ha.comp ((0:ℝ),x) hasFDerivAt_snd).sub_const (A x))))
    convert! h using 1
    ext u <;> simp
  obtain ⟨g,_,_,hg⟩ := invert hf hd
  let b := fun z : ℝ × E => (z.1,z.2 + z.1 • A x)
  have hb : ContDiff ℝ ∞ b :=
    contDiff_fst.prodMk (contDiff_snd.add (contDiff_fst.smul contDiff_const))
  have ht : Tendsto b (𝓝 ((0:ℝ),x)) (𝓝 (f (0,x))) := by
    rw [show f (0,x) = b (0,x) by simp [f,b]]
    exact hb.continuous.continuousAt
  refine ⟨fun z => (g (b z)).2, ?_⟩
  filter_upwards [ht.eventually hg] with z hz
  refine ⟨(hz.1.comp z hb.contDiffAt).snd, ?_⟩
  have h1 : (g (b z)).1 = z.1 := by exact (congrArg Prod.fst hz.2 : (f (g (b z))).1 = (b z).1)
  have h2 : (g (b z)).2 - (g (b z)).1 • (A (g (b z)).2 - A x) = z.2 + z.1 • A x :=
    congrArg Prod.snd hz.2
  rw [h1,smul_sub,← sub_add] at h2
  exact sub_eq_iff_eq_add.mp (add_right_cancel h2)

def J {f : E → E} (hf : ContDiff ℝ ∞ f) (x : C(Window,E)) :=
  integrate ((⟨f,hf.continuous⟩ : C(E,E)).comp x)
theorem J_smooth {f : E → E} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (J hf) :=
  (integrate (E := E)).contDiff.comp (Superposition.contDiff_postcomp Window hf)
theorem J_deriv {f : E → E} (hf : ContDiff ℝ ∞ f) (x : C(Window,E))
    {t : ℝ} (ht : t ∈ Ioo (-2:ℝ) 2) :
    HasDerivAt (atTime (J hf x)) (f (atTime x t)) t := integrate_deriv _ ht
theorem J_zero {f : E → E} (hf : ContDiff ℝ ∞ f) (x : C(Window,E)) :
    atTime (J hf x) 0 = 0 := by
  change primitive ((⟨f,hf.continuous⟩ : C(E,E)).comp x) (clip 0) = 0
  simp [primitive,clip,coe_projIcc]


omit [CompleteSpace E] in
theorem extend [FiniteDimensional ℝ E] {x : E} {f : E → F}
    (h : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y) :
    ∃ g : E → F, ContDiff ℝ ∞ g ∧ g =ᶠ[𝓝 x] f := by
  obtain ⟨r,hr,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp h
  let b : ContDiffBump x := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  refine ⟨fun y => b y • f y,contDiff_iff_contDiffAt.mpr ?_,?_⟩
  · intro y
    by_cases hy : y ∈ tsupport b
    · rw [b.tsupport_eq] at hy
      exact b.contDiffAt.smul (show ContDiffAt ℝ ∞ f y from hs hy)
    · apply (contDiffAt_const (c := (0 : F))).congr_of_eventuallyEq
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hy] with z hz
      simp [show b z = 0 from hz]
  · filter_upwards [b.eventuallyEq_one] with z hz
    simp [show b z = 1 from hz]

/-- Normalised time s ranges over (-2,2). Actual elapsed time is τ s. -/
def Runs (f : E → E) (τ : ℝ) (b : E) (x : C(Window,E)) : Prop :=
  atTime x 0 = b ∧ ∀ s ∈ Ioo (-2:ℝ) 2,
    HasDerivAt (atTime x) (τ • f (atTime x s)) s

theorem run {f : E → E} (hf : ContDiff ℝ ∞ f) {τ : ℝ} {b : E} {x : C(Window,E)}
    (he : x = fixed b + τ • J hf x) : Runs f τ b x := by
  have eq : atTime x = fun t => b + τ • atTime (J hf x) t := by
    funext t; exact congrArg (fun u : C(Window,E) => atTime u t) he
  refine ⟨by rw [eq]; simp [J_zero],fun s hs => ?_⟩
  exact ((J_deriv hf x hs).const_smul τ |>.const_add b).congr_of_eventuallyEq
    (Filter.EventuallyEq.of_eq eq)

theorem paths {f : E → E} (hf : ContDiff ℝ ∞ f) (b : E) :
    ∃ Y : ℝ × E → C(Window,E), ∀ᶠ z in 𝓝 ((0:ℝ),b),
      ContDiffAt ℝ ∞ Y z ∧ Runs f z.1 z.2 (Y z) := by
  obtain ⟨S,hS⟩ := implicit (x := fixed b)
    (Eventually.of_forall fun _ => (J_smooth hf).contDiffAt)
  let g := fun z : ℝ × E => (z.1,fixed z.2)
  have hg : ContDiff ℝ ∞ g := contDiff_fst.prodMk ((fixed (E:=E)).contDiff.comp contDiff_snd)
  refine ⟨S ∘ g,?_⟩
  filter_upwards [(hg.continuous.tendsto (0,b)).eventually hS] with z hz
  exact ⟨hz.1.comp z hg.contDiffAt,run hf hz.2⟩
end PC6472.Flow
