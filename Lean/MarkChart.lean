import Assemble
import ImplicitPath

/-!
# A physical marking chart near a transverse bounce

The local flow takes a point on H = 0 and an elapsed time to a state.
Its differential fixes both tangential directions there and sends the
time direction to the drift. The H component of the drift is positive.
Inverting this map and reading the first two coordinates gives the local
first integral. The extension away from the chart carries no physical claim.
-/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace PC6472.Physics
open PC6472.Frame

variable {κ : ℝ} {V : ℝ → ℝ} {z : Plane} {Φ : ℝ × X → X}

theorem bounce_smooth_at (hk : 0 < κ) (hV : ContDiff ℝ ∞ V) (hp : ∀ q, 0 < V q)
    (hz : |z.2| < Momentum.radius κ (V z.1)) :
    ContDiffAt ℝ ∞ (bounce κ V) z := by
  have ht : ‖z.2‖ < Momentum.radius κ (V z.1) := by rwa [Real.norm_eq_abs]
  have hv := Momentum.velocityVec_smooth (k := fun _ : Plane => κ)
    (U := fun w : Plane => V w.1) (u := fun w => w.2) (x := z)
    hk (hp z.1) ht contDiffAt_const (hV.comp contDiff_fst).contDiffAt contDiffAt_snd
  exact contDiffAt_fst.prodMk (hv.prodMk contDiffAt_const)

theorem mark_bounce (hk : 0 < κ) (hp : ∀ q, 0 < V q)
    (hz : |z.2| < Momentum.radius κ (V z.1)) :
    mark κ V (bounce κ V z) = z := by
  have ht : ‖z.2‖ < Momentum.radius κ (V z.1) := by rwa [Real.norm_eq_abs]
  have he := Momentum.momentumVec_velocityVec hk (hp z.1) ht
  rw [Momentum.momentumVec_eq hk (hp z.1), smul_eq_mul, Real.norm_eq_abs,
    Momentum.scale, Momentum.rho, sq_abs] at he
  exact Prod.ext rfl he

theorem mark_smooth (hk : 0 < κ) (hV : ContDiff ℝ ∞ V) (hp : ∀ q, 0 < V q) :
    ContDiff ℝ ∞ (mark κ V) := by
  have hs : ContDiff ℝ ∞ (fun w : X => Momentum.rho (V w.1) w.2.1) :=
    (hV.comp contDiff_fst).add (((contDiff_fst.comp contDiff_snd).pow 2).div_const 2)
  have hd : ContDiff ℝ ∞ (fun w : X => 3 / (κ * Momentum.rho (V w.1) w.2.1)) :=
    contDiff_const.div (contDiff_const.mul hs)
      (fun w => (mul_pos hk (Momentum.rho_pos (hp w.1) w.2.1)).ne')
  have hr := hd.sqrt (fun w =>
    (div_pos (by norm_num) (mul_pos hk (Momentum.rho_pos (hp w.1) w.2.1))).ne')
  exact contDiff_fst.prodMk ((hr.pow 3).mul (contDiff_fst.comp contDiff_snd))

theorem bounce_transverse (hk : 0 < κ) (hp : ∀ q, 0 < V q)
    (hz : |z.2| < Momentum.radius κ (V z.1)) :
    0 < (drift κ V (bounce κ V z)).2.2 := by
  have ht : ‖z.2‖ < Momentum.radius κ (V z.1) := by rwa [Real.norm_eq_abs]
  have hv := Momentum.velocityVec_mem hk (hp z.1) ht
  rw [Real.norm_eq_abs, sq_abs] at hv
  simpa [drift,bounce] using div_pos (mul_pos hk (sub_pos.mpr hv)) (by norm_num : (0:ℝ) < 3)

/-- The third coordinate now represents elapsed time. -/
def sweep (Φ : ℝ × X → X) (u : X) : X := Φ (u.2.2, u.1, u.2.1, 0)

theorem sweep_smooth (hΦ : ContDiff ℝ ∞ Φ) : ContDiff ℝ ∞ (sweep Φ) :=
  hΦ.comp ((contDiff_snd.comp contDiff_snd).prodMk
    (contDiff_fst.prodMk ((contDiff_fst.comp contDiff_snd).prodMk contDiff_const)))

private theorem sweep_invertible {a d : ℝ} {W : X → X} (hΦ : ContDiff ℝ ∞ Φ)
    (hr : ∀ᶠ s in 𝓝 ((0:ℝ),a,d,(0:ℝ)), Φ (0,s.2) = s.2 ∧
      HasDerivAt (fun t => Φ (t,s.2)) (W (Φ s)) s.1)
    (hpos : 0 < (W (a,d,0)).2.2) :
    ∃ e : X ≃L[ℝ] X, HasFDerivAt (sweep Φ) (e : X →L[ℝ] X) (a,d,0) := by
  let b : X := (a,d,0)
  let L := fderiv ℝ (sweep Φ) b
  have hd : HasFDerivAt (sweep Φ) L b :=
    ((sweep_smooth hΦ).differentiable (by simp) b).hasFDerivAt
  have he : Φ (0,b) = b := hr.self_of_nhds.1
  have hfix (q v : ℝ) : L (q,v,0) = (q,v,0) := by
    let y : ℝ → X := fun t => (a + t*q, d + t*v, 0)
    have y0 : y 0 = b := by simp [y,b]
    have dy : HasDerivAt y (q,v,0) 0 := by
      have ht (x c : ℝ) : HasDerivAt (fun t => x + t*c) c 0 :=
        (((hasDerivAt_id' 0).mul_const c).const_add x).congr_deriv (one_mul _)
      exact (ht _ _).prodMk ((ht _ _).prodMk (hasDerivAt_const _ _))
    have ht : Tendsto (fun t => ((0:ℝ),y t)) (𝓝 0) (𝓝 ((0:ℝ),b)) := by
      rw [← y0]
      exact tendsto_const_nhds.prodMk_nhds dy.continuousAt
    have hf : sweep Φ ∘ y =ᶠ[𝓝 0] y := by
      filter_upwards [ht.eventually hr] with t h using h.1
    rw [← y0] at hd
    exact (hd.comp_hasDerivAt 0 dy).unique (dy.congr_of_eventuallyEq hf)
  have htime : L (0,0,1) = W b := by
    have dy : HasDerivAt (fun t : ℝ => (a,d,t)) ((0,0,1) : X) 0 :=
      (hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk (hasDerivAt_id' _))
    have hh : HasDerivAt (fun t => Φ (t,b)) (W (Φ (0,b))) 0 := hr.self_of_nhds.2
    rw [he] at hh
    have ht : HasDerivAt (fun t => Φ (t,b)) (L (0,0,1)) 0 :=
      hd.comp_hasDerivAt (l := sweep Φ) (f := fun t => (a,d,t)) 0 dy
    exact ht.unique hh
  have hinj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨q,v,t⟩ h
    have hx : (q,v,t) = ((q,v,0) : X) + t • ((0,0,1) : X) := by ext <;> simp
    rw [hx, map_add, map_smul, hfix, htime] at h
    have hz : 0 + t * (W b).2.2 = 0 := congrArg (fun u : X => u.2.2) h
    have ht := (mul_eq_zero.mp ((zero_add _).symm.trans hz)).resolve_right hpos.ne'
    simpa [ht] using h
  have hs : Function.Surjective L.toLinearMap :=
    (LinearMap.injective_iff_surjective (f := L.toLinearMap)).mp hinj
  exact ⟨(LinearEquiv.ofBijective L.toLinearMap ⟨hinj,hs⟩).toContinuousLinearEquiv,hd⟩


/-- A state is physically connected to a regular unperturbed marked section
by an actual solution over the entire elapsed time interval. -/
def Returns (κ : ℝ) (V : ℝ → ℝ) (πm : X → Plane) (y : X) : Prop :=
  ∃ (x : ℝ → X) (t : ℝ), x t = y ∧ (x 0).2.2 = 0 ∧
    (x 0).2.1 ^ 2 < V (x 0).1 ∧ πm y = mark κ V (x 0) ∧
    ∀ s ∈ Set.uIcc 0 t, HasDerivAt x (drift κ V (x s)) s

private theorem sweep_returns {πm : X → Plane} (hk : 0 < κ)
    (hV : ContDiff ℝ ∞ V) (hp : ∀ q, 0 < V q)
    (hz : |z.2| < Momentum.radius κ (V z.1))
    (hr : ∀ᶠ s in 𝓝 ((0:ℝ),bounce κ V z), Φ (0,s.2) = s.2 ∧
      HasDerivAt (fun t => Φ (t,s.2)) (drift κ V (Φ s)) s.1)
    (hread : ∀ᶠ u in 𝓝 (bounce κ V z), πm (sweep Φ u) = mark κ V u) :
    ∀ᶠ u in 𝓝 (bounce κ V z), Returns κ V πm (sweep Φ u) := by
  let b := bounce κ V z
  have ht : ‖z.2‖ < Momentum.radius κ (V z.1) := by rwa [Real.norm_eq_abs]
  have hv := Momentum.velocityVec_mem hk (hp z.1) ht
  rw [Real.norm_eq_abs,sq_abs] at hv
  have hreg : ∀ᶠ u in 𝓝 b, u.2.1 ^ 2 < V u.1 :=
    (continuousAt_snd.fst.pow 2).eventually_lt (hV.continuous.continuousAt.comp continuousAt_fst) hv
  obtain ⟨I,hI,U,hU,hprod⟩ := mem_nhds_prod_iff.mp hr
  obtain ⟨l,r,hzero,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hI
  have htime : Tendsto (fun u : X => u.2.2) (𝓝 b) (𝓝 (0:ℝ)) :=
    (continuous_snd.comp continuous_snd).tendsto b
  have hsection : Tendsto (fun u : X => (u.1,u.2.1,(0:ℝ))) (𝓝 b) (𝓝 b) := by
    have hc : Continuous (fun u : X => (u.1,u.2.1,(0:ℝ))) := by fun_prop
    exact hc.tendsto b
  filter_upwards [hreg,hread,htime.eventually (eventually_mem_set.mpr
    (isOpen_Ioo.mem_nhds hzero)),hsection.eventually (eventually_mem_set.mpr hU)]
    with u hu he ht' hu'
  let x := fun t : ℝ => Φ (t,u.1,u.2.1,0)
  have hx : x 0 = (u.1,u.2.1,0) :=
    (hprod (show ((0:ℝ),u.1,u.2.1,(0:ℝ)) ∈ I ×ˢ U from ⟨hsub hzero,hu'⟩)).1
  refine ⟨x,u.2.2,rfl,by rw [hx],by rw [hx]; exact hu,by rw [hx]; exact he,?_⟩
  intro s hs
  have hs' := hsub (ordConnected_Ioo.uIcc_subset hzero ht' hs)
  exact (hprod (show (s,u.1,u.2.1,(0:ℝ)) ∈ I ×ˢ U from ⟨hs',hu'⟩)).2

/-- The chart reads the mark from any sufficiently short reference trajectory
issued from the section. Its differential annihilates the drift on a full
neighbourhood, including states away from the section. -/
theorem make_chart_full (hk : 0 < κ) (hV : ContDiff ℝ ∞ V) (hp : ∀ q, 0 < V q)
    (hz : |z.2| < Momentum.radius κ (V z.1)) (hΦ : ContDiff ℝ ∞ Φ)
    (hr : ∀ᶠ s in 𝓝 ((0:ℝ),bounce κ V z), Φ (0,s.2) = s.2 ∧
      HasDerivAt (fun t => Φ (t,s.2)) (drift κ V (Φ s)) s.1) :
    ∃ πm : X → Plane, ContDiff ℝ ∞ πm ∧
      (∀ᶠ y in 𝓝 (bounce κ V z), πm (y.1,y.2.1,0) = mark κ V y ∧
        fderiv ℝ πm y (drift κ V y) = 0) ∧
      (∀ᶠ s in 𝓝 ((0:ℝ),bounce κ V z),
        πm (Φ (s.1,s.2.1,s.2.2.1,0)) = mark κ V s.2) ∧
      (∀ᶠ y in 𝓝 (bounce κ V z), Returns κ V πm y) := by
  let b := bounce κ V z
  have hb : sweep Φ b = b := hr.self_of_nhds.1
  obtain ⟨e,hd⟩ := sweep_invertible hΦ hr (bounce_transverse hk hp hz)
  obtain ⟨g,hg0,hl,hright⟩ := Flow.invert (x := b) (e := e)
    (Eventually.of_forall fun _ => (sweep_smooth hΦ).contDiffAt) hd
  rw [hb] at hg0 hright
  have hm := mark_smooth hk hV hp
  have hlocal : ∀ᶠ y in 𝓝 b, ContDiffAt ℝ ∞ (mark κ V ∘ g) y := by
    filter_upwards [hright] with y hy using hm.contDiffAt.comp y hy.1
  obtain ⟨πm,hπ,hπg⟩ := Flow.extend hlocal
  have ht : Tendsto (sweep Φ) (𝓝 b) (𝓝 b) := by
    simpa only [hb] using (sweep_smooth hΦ).continuous.tendsto b
  have hread : ∀ᶠ u in 𝓝 b, πm (sweep Φ u) = mark κ V u := by
    filter_upwards [hl,ht.eventually hπg] with u hu he
    rw [he,Function.comp_apply,hu]
  have hpath : ∀ᶠ s in 𝓝 ((0:ℝ),b),
      πm (Φ (s.1,s.2.1,s.2.2.1,0)) = mark κ V s.2 := by
    have ht' : Tendsto (fun s : ℝ × X => (s.2.1,s.2.2.1,s.1))
        (𝓝 ((0:ℝ),b)) (𝓝 b) := by
      have hc : Continuous (fun s : ℝ × X => (s.2.1,s.2.2.1,s.1)) := by fun_prop
      exact hc.tendsto (0,b)
    exact ht'.eventually hread
  have hg : Tendsto g (𝓝 b) (𝓝 b) := by
    simpa only [hg0] using hright.self_of_nhds.1.continuousAt.tendsto
  have hret : ∀ᶠ y in 𝓝 b, Returns κ V πm y := by
    filter_upwards [hright,hg.eventually (sweep_returns hk hV hp hz hr hread)] with y hy hy'
    rwa [hy.2] at hy'
  refine ⟨πm,hπ,?_,hpath,hret⟩
  have hzero : ∀ᶠ y in 𝓝 b, πm (y.1,y.2.1,0) = mark κ V y := by
    have ht' : Tendsto (fun y : X => ((0:ℝ),y.1,y.2.1,(0:ℝ))) (𝓝 b) (𝓝 ((0:ℝ),b)) := by
      have hc : Continuous (fun y : X => ((0:ℝ),y.1,y.2.1,(0:ℝ))) := by fun_prop
      exact hc.tendsto b
    filter_upwards [ht'.eventually hr,ht'.eventually hpath] with y hy he
    have hinit : Φ (0,y.1,y.2.1,0) = (y.1,y.2.1,0) := hy.1
    exact (congrArg πm hinit.symm).trans he
  have hkill : ∀ᶠ u in 𝓝 b,
      fderiv ℝ πm (sweep Φ u) (drift κ V (sweep Φ u)) = 0 := by
    have ht' : Tendsto (fun u : X => (u.2.2,u.1,u.2.1,(0:ℝ))) (𝓝 b) (𝓝 ((0:ℝ),b)) := by
      have hc : Continuous (fun u : X => (u.2.2,u.1,u.2.1,(0:ℝ))) := by fun_prop
      exact hc.tendsto b
    filter_upwards [ht'.eventually hr,ht'.eventually hpath.eventually_nhds] with u hu hnear
    let y : X := (u.1,u.2.1,0)
    have he : (fun t => πm (Φ (t,y))) =ᶠ[𝓝 u.2.2] (fun _ => mark κ V y) :=
      (tendsto_id.prodMk_nhds (tendsto_const_nhds (x := y))).eventually hnear
    have htraj : HasDerivAt (fun t => Φ (t,y)) (drift κ V (sweep Φ u)) u.2.2 := hu.2
    have hD := ((hπ.differentiable (by simp) (Φ (u.2.2,y))).hasFDerivAt.comp_hasDerivAt
      u.2.2 htraj)
    exact hD.unique ((hasDerivAt_const u.2.2 (mark κ V y)).congr_of_eventuallyEq he)
  filter_upwards [hzero,hright,hg.eventually hkill] with y hy hr' hz'
  exact ⟨hy, by rwa [hr'.2] at hz'⟩

theorem make_chart_returns (hk : 0 < κ) (hV : ContDiff ℝ ∞ V) (hp : ∀ q, 0 < V q)
    (hz : |z.2| < Momentum.radius κ (V z.1)) (hΦ : ContDiff ℝ ∞ Φ)
    (hr : ∀ᶠ s in 𝓝 ((0:ℝ),bounce κ V z), Φ (0,s.2) = s.2 ∧
      HasDerivAt (fun t => Φ (t,s.2)) (drift κ V (Φ s)) s.1) :
    ∃ πm : X → Plane, ContDiff ℝ ∞ πm ∧
      (∀ᶠ y in 𝓝 (bounce κ V z), πm (y.1,y.2.1,0) = mark κ V y ∧
        fderiv ℝ πm y (drift κ V y) = 0) ∧
      ∀ᶠ y in 𝓝 (bounce κ V z), Returns κ V πm y := by
  obtain ⟨πm,hπ,hy,-,hret⟩ := make_chart_full hk hV hp hz hΦ hr
  exact ⟨πm,hπ,hy,hret⟩

theorem make_chart (hk : 0 < κ) (hV : ContDiff ℝ ∞ V) (hp : ∀ q, 0 < V q)
    (hz : |z.2| < Momentum.radius κ (V z.1)) (hΦ : ContDiff ℝ ∞ Φ)
    (hr : ∀ᶠ s in 𝓝 ((0:ℝ),bounce κ V z), Φ (0,s.2) = s.2 ∧
      HasDerivAt (fun t => Φ (t,s.2)) (drift κ V (Φ s)) s.1) :
    ∃ πm : X → Plane, ContDiff ℝ ∞ πm ∧
      (∀ᶠ y in 𝓝 (bounce κ V z), πm (y.1,y.2.1,0) = mark κ V y ∧
        fderiv ℝ πm y (drift κ V y) = 0) := by
  obtain ⟨πm,hπ,hy,-,-⟩ := make_chart_full hk hV hp hz hΦ hr
  exact ⟨πm,hπ,hy⟩

end PC6472.Physics
