import ManyLift
import ManyChart
import SmoothFlow

/-!
# Matching at a regular mark in a field chart

A draw determines the positive scale and the frame velocity uniquely.
The reduced local flow lifts to a two-sided solution with the prescribed
mark. All dynamical assertions are local to the given field chart.
-/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace PC6472.Multi

abbrev State (E : Type) := ℝ × Phase E

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def curvature (κ : ℝ) (V : E → ℝ) (b : State E) : ℝ :=
  b.1 ^ 2 * (κ * rho V b.2 / 3 - b.2.2.2 ^ 2)

def Datum (κ : ℝ) (V : E → ℝ) (z : Mark E) (b : State E) : Prop :=
  b.2.1 = z.1 ∧ b.2.2.2 = 0 ∧ 0 < b.1 ∧ ‖b.2.2.1‖ ^ 2 < V b.2.1 ∧
  curvature κ V b = 1 ∧ b.1 ^ 3 • b.2.2.1 = z.2

def Solves (d : Chart E) (κ : ℝ) (V : E → ℝ) (x : ℝ → State E) (t : ℝ) : Prop :=
  HasDerivAt x (field d κ V (x t)) t

def Enters (d : Chart E) (κ : ℝ) (V : E → ℝ) (z : Mark E) : Prop :=
  ∃ x : ℝ → State E, Datum κ V z (x 0) ∧
    (∀ᶠ t in 𝓝 0, Solves d κ V x t ∧ (x t).2.1 ∈ d.U ∧
      curvature κ V (x t) = 1 ∧ 0 < (x t).1 ∧ ‖(x t).2.2.1‖ ^ 2 < V (x t).2.1) ∧
    (∀ᶠ t in 𝓝[<] 0, (x t).2.2.2 < 0) ∧ (∀ᶠ t in 𝓝[>] 0, 0 < (x t).2.2.2) ∧
    ∀ y : ℝ → State E, Datum κ V z (y 0) → (∀ᶠ t in 𝓝 0, Solves d κ V y t) →
      x =ᶠ[𝓝 0] y

variable {d : Chart E} {κ t : ℝ} {V : E → ℝ} {z : Mark E} {x y : ℝ → State E}

theorem datum_lift (hk : 0 < κ) (hp : ∀ q, 0 < V q) (hz : inside d κ V z) :
    Datum κ V z (liftState κ V (bounce κ V z)) := by
  obtain ⟨_,ha,hc,hq,hh,hv,hm,_⟩ := bounce_lift hk (hp z.1) hz
  exact ⟨hq,hh,ha,hv,hc,hm⟩

private theorem datum_pair {b : State E} (h : Datum κ V z b) :
    0 < b.1 ∧ ‖b.2.2.1‖ ^ 2 < V z.1 ∧
      b.1 ^ 2 * (κ * (V z.1 + ‖b.2.2.1‖ ^ 2 / 2)) = 3 ∧ b.1 ^ 3 • b.2.2.1 = z.2 := by
  obtain ⟨hq,hh,ha,hv,hc,hm⟩ := h
  rw [hq] at hv
  unfold curvature rho at hc
  rw [hq,hh] at hc
  exact ⟨ha,hv,by linear_combination 3 * hc,hm⟩

theorem recover (hk : 0 < κ) (hp : ∀ q, 0 < V q) (hz : inside d κ V z) :
    ∃! b, Datum κ V z b := by
  have hd := datum_lift hk hp hz
  have hu := (Momentum.bounce_iff hk (hp z.1) z.2).mp hz.2
  refine ⟨_,hd,?_⟩
  intro b hb
  let c := liftState κ V (bounce κ V z)
  have he : (b.1,b.2.2.1) = (c.1,c.2.2.1) := hu.unique (datum_pair hb) (datum_pair hd)
  have hea := congrArg Prod.fst he
  have hev := congrArg Prod.snd he
  exact Prod.ext hea (Prod.ext (hb.1.trans hd.1.symm)
    (Prod.ext hev (hb.2.1.trans hd.2.1.symm)))

theorem field_smooth (d : Chart E) (κ : ℝ) (hV : ContDiff ℝ ∞ V) :
    ContDiff ℝ ∞ (field d κ V) :=
  (contDiff_fst.mul (contDiff_snd.comp (contDiff_snd.comp contDiff_snd))).prodMk
    ((drift_smooth d κ V hV).comp contDiff_snd)

theorem local_uniqueness (hV : ContDiff ℝ ∞ V)
    (hx : ∀ᶠ s in 𝓝 t, Solves d κ V x s) (hy : ∀ᶠ s in 𝓝 t, Solves d κ V y s)
    (he : x t = y t) : x =ᶠ[𝓝 t] y :=
  Autonomous.local_uniqueness ((field_smooth d κ hV).of_le (by simp)) hx hy he

/-- Derivative transversality at the mark gives the two strict signs
without selecting a branch of a square root for H. -/
theorem Solves.bounce_signs (h : Solves d κ V x t) (hk : 0 < κ)
    (hz : (x t).2.2.2 = 0) (hv : ‖(x t).2.2.1‖ ^ 2 < V (x t).2.1) :
    (∀ᶠ r in 𝓝[<] t, (x r).2.2.2 < 0) ∧ (∀ᶠ r in 𝓝[>] t, 0 < (x r).2.2.2) := by
  have hh : HasDerivAt (Prod.snd ∘ Prod.snd ∘ Prod.snd ∘ x)
      (κ * (V (x t).2.1 - ‖(x t).2.2.1‖ ^ 2) / 3 - (x t).2.2.2 ^ 2) t :=
    hasFDerivAt_snd.comp_hasDerivAt t
      (hasFDerivAt_snd.comp_hasDerivAt t (hasFDerivAt_snd.comp_hasDerivAt t h))
  change HasDerivAt (fun r => (x r).2.2.2) _ t at hh
  rw [hz,zero_pow (by decide : 2 ≠ 0),sub_zero] at hh
  have hs := hh.tendsto_slope.eventually
    (eventually_gt_nhds (div_pos (mul_pos hk (sub_pos.mpr hv)) (by norm_num : (0:ℝ) < 3)))
  constructor
  · filter_upwards [hs.filter_mono (nhdsLT_le_nhdsNE t),self_mem_nhdsWithin] with r hr hr'
    rw [slope_def_field,hz,sub_zero] at hr
    simpa using (lt_div_iff_of_neg (sub_neg.mpr (show r < t from hr'))).mp hr
  · filter_upwards [hs.filter_mono (nhdsGT_le_nhdsNE t),self_mem_nhdsWithin] with r hr hr'
    rw [slope_def_field,hz,sub_zero] at hr
    exact (div_pos_iff_of_pos_right (sub_pos.mpr (show t < r from hr'))).mp hr

def reverseDatum (b : State E) : State E := (b.1,b.2.1,-b.2.2.1,-b.2.2.2)

def reverseMark (z : Mark E) : Mark E := (z.1,-z.2)

theorem Datum.reflected {b : State E} (h : Datum κ V z b) :
    Datum κ V (reverseMark z) (reverseDatum b) := by
  obtain ⟨hq,hh,ha,hv,hc,hm⟩ := h
  refine ⟨hq,neg_eq_zero.mpr hh,ha,by simpa [reverseDatum] using hv,?_,?_⟩
  · simpa [curvature,rho,reverseDatum] using hc
  · simp [reverseDatum,reverseMark,hm]

/-- Velocity and H change sign. Bilinearity leaves the frame term
unchanged under the simultaneous reversal. -/
theorem Solves.reflected (h : Solves d κ V x (-t)) :
    Solves d κ V (fun s => reverseDatum (x (-s))) t := by
  have he := (show HasDerivAt x (field d κ V (x (-t))) (-t) from h).scomp t
    (hasDerivAt_id' t).fun_neg
  have ha := hasFDerivAt_fst.comp_hasDerivAt t he
  have hp := hasFDerivAt_snd.comp_hasDerivAt t he
  have hq := hasFDerivAt_fst.comp_hasDerivAt t hp
  have hk := hasFDerivAt_snd.comp_hasDerivAt t hp
  have hv := hasFDerivAt_fst.comp_hasDerivAt t hk
  have hh := hasFDerivAt_snd.comp_hasDerivAt t hk
  apply (ha.prodMk (hq.prodMk (hv.fun_neg.prodMk hh.fun_neg))).congr_deriv
  simp [field,drift,reverseDatum]

/-- Matching the opposite momentum returns exactly the reversed germ. -/
theorem matching_reversal (hk : 0 < κ) (hV : ContDiff ℝ ∞ V) (hp : ∀ q, 0 < V q)
    (hz : inside d κ V z)
    (hx : Datum κ V z (x 0)) (hy : Datum κ V (reverseMark z) (y 0))
    (hs : ∀ᶠ t in 𝓝 0, Solves d κ V x t) (hr : ∀ᶠ t in 𝓝 0, Solves d κ V y t) :
    (fun s => reverseDatum (x (-s))) =ᶠ[𝓝 0] y := by
  have hz' : inside d κ V (reverseMark z) := by
    simpa [inside,reverseMark] using hz
  have ht : Tendsto (fun s : ℝ => -s) (𝓝 0) (𝓝 0) := by
    simpa using continuous_neg.tendsto (0:ℝ)
  apply local_uniqueness hV _ hr
  · simpa using (recover hk hp hz').unique hx.reflected hy
  · filter_upwards [ht.eventually hs] with r h using h.reflected

variable [FiniteDimensional ℝ E]

/-- Lift the local reduced flow through a prescribed positive constrained
state, keeping the field point inside the open chart. -/
theorem local_solution (hV : ContDiff ℝ ∞ V) {b : State E} (hu : b.2.1 ∈ d.U)
    (ha : 0 < b.1) (hc : curvature κ V b = 1) :
    ∃ x : ℝ → State E, x 0 = b ∧
      ∀ᶠ t in 𝓝 0, Solves d κ V x t ∧ (x t).2.1 ∈ d.U ∧
        curvature κ V (x t) = 1 ∧ 0 < (x t).1 := by
  obtain ⟨hd,he⟩ := lift_unique (p := b.2) ha hc
  obtain ⟨Φ,hΦ,hs⟩ := Flow.local_flow (drift_smooth d κ V hV) b.2
  let u : ℝ → Phase E := fun t => Φ (t,b.2)
  have hu0 : u 0 = b.2 := hs.self_of_nhds.1
  have hsol : ∀ᶠ t in 𝓝 0, HasDerivAt u (drift d κ V (u t)) t := by
    have ht : Tendsto (fun t : ℝ => (t,b.2)) (𝓝 0) (𝓝 (0,b.2)) :=
      tendsto_id.prodMk_nhds tendsto_const_nhds
    filter_upwards [ht.eventually hs] with t h using h.2
  have huc : Continuous u := hΦ.continuous.comp (continuous_id.prodMk continuous_const)
  have hloc : ∀ᶠ t in 𝓝 0, (u t).1 ∈ d.U :=
    (huc.fst.tendsto 0).eventually (eventually_mem_set.mpr (d.op.mem_nhds (by rwa [hu0])))
  have hpos : ∀ᶠ t in 𝓝 0, 0 < denominator κ V (u t) :=
    ((denominator_continuous κ hV.continuous).comp huc).continuousAt.tendsto.eventually
      (eventually_gt_nhds (by rwa [Function.comp_apply,hu0]))
  refine ⟨liftState κ V ∘ u,by rw [Function.comp_apply,hu0]; exact he,?_⟩
  filter_upwards [hsol,hloc,hpos] with t ht htu htp
  obtain ⟨ha',hc'⟩ := lift_constraint htp
  refine ⟨?_,htu,hc',ha'⟩
  have hiff := solution_iff (τ := 1) (d := d) (y := u) (t := t)
    (hV.differentiable (by simp)) htu htp
  rw [one_smul,one_smul] at hiff
  exact hiff.mpr ht

/-- Every interior mark gives a unique two-sided solution germ. The
velocity inequality stays strict on a neighbourhood of the mark. -/
theorem matching (hk : 0 < κ) (hV : ContDiff ℝ ∞ V) (hp : ∀ q, 0 < V q)
    {z : Mark E} (hz : inside d κ V z) : Enters d κ V z := by
  obtain ⟨b,hb,huniq⟩ := recover hk hp hz
  have hu : b.2.1 ∈ d.U := by rw [hb.1]; exact hz.1
  obtain ⟨x,hx,hs⟩ := local_solution hV hu hb.2.2.1 hb.2.2.2.2.1
  have hd : Datum κ V z (x 0) := by rwa [hx]
  have h0 := hs.self_of_nhds.1
  have he : ContinuousAt x 0 := (show HasDerivAt x _ 0 from h0).continuousAt
  have hreg : ∀ᶠ t in 𝓝 0, ‖(x t).2.2.1‖ ^ 2 < V (x t).2.1 :=
    (he.snd.snd.fst.norm.pow 2).eventually_lt
      (hV.continuous.continuousAt.comp he.snd.fst) hd.2.2.2.1
  obtain ⟨hl,hr⟩ := h0.bounce_signs hk hd.2.1 hd.2.2.2.1
  refine ⟨x,hd,?_,hl,hr,?_⟩
  · filter_upwards [hs,hreg] with t ht h using
      ⟨ht.1,ht.2.1,ht.2.2.1,ht.2.2.2,h⟩
  · intro y hy hy'
    exact local_uniqueness hV (hs.mono fun _ h => h.1) hy' (hx.trans (huniq _ hy).symm)

end PC6472.Multi
