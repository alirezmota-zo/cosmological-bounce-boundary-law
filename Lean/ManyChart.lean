import ManyModel
import ImplicitPath

/-!
# A physical marking chart near a transverse bounce

The local flow takes a point on H = 0 and an elapsed time to a state.
Its differential fixes all tangential directions there and sends the
time direction to the drift. The H component of the drift is positive.
Inverting this map and reading the first two coordinates gives the local
first integral. The extension away from the chart carries no physical claim.
-/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace PC6472.Multi
open Set
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {d : Chart E}

variable {κ : ℝ} {V : E → ℝ} {z : (Mark E)} {Φ : ℝ × (Phase E) → (Phase E)}

omit [FiniteDimensional ℝ E] in
theorem bounce_smooth_at (hk : 0 < κ) (hV : ContDiff ℝ ∞ V) (hp : ∀ q, 0 < V q)
    (hz : ‖z.2‖ < Momentum.radius κ (V z.1)) :
    ContDiffAt ℝ ∞ (bounce κ V) z := by
  have ht : ‖z.2‖ < Momentum.radius κ (V z.1) := hz
  have hv := Momentum.velocityVec_smooth (k := fun _ : (Mark E) => κ)
    (U := fun w : (Mark E) => V w.1) (u := fun w => w.2) (x := z)
    hk (hp z.1) ht contDiffAt_const (hV.comp contDiff_fst).contDiffAt contDiffAt_snd
  exact contDiffAt_fst.prodMk (hv.prodMk contDiffAt_const)

omit [FiniteDimensional ℝ E] in
theorem mark_bounce (hk : 0 < κ) (hp : ∀ q, 0 < V q)
    (hz : ‖z.2‖ < Momentum.radius κ (V z.1)) :
    mark κ V (bounce κ V z) = z := Prod.ext rfl (Momentum.momentumVec_velocityVec hk (hp _) hz)

omit [FiniteDimensional ℝ E] in
theorem mark_smooth (hk : 0 < κ) (hV : ContDiff ℝ ∞ V) (hp : ∀ q, 0 < V q) :
    ContDiff ℝ ∞ (mark κ V) := by
  refine contDiff_iff_contDiffAt.mpr fun x => contDiffAt_fst.prodMk ?_
  exact Momentum.momentumVec_smooth (k := fun _ : Phase E => κ)
    (U := fun w : Phase E => V w.1) (u := fun w => w.2.1) (x := x)
    hk (hp _) contDiffAt_const (hV.comp contDiff_fst).contDiffAt
    (contDiff_fst.comp contDiff_snd).contDiffAt

omit [FiniteDimensional ℝ E] in
theorem bounce_transverse (hk : 0 < κ) (hp : ∀ q, 0 < V q)
    (hz : ‖z.2‖ < Momentum.radius κ (V z.1)) :
    0 < (drift d κ V (bounce κ V z)).2.2 := by
  have ht : ‖z.2‖ < Momentum.radius κ (V z.1) := hz
  have hv := Momentum.velocityVec_mem hk (hp z.1) ht
  simpa [drift,bounce] using div_pos (mul_pos hk (sub_pos.mpr hv)) (by norm_num : (0:ℝ) < 3)

/-- The third coordinate now represents elapsed time. -/
def sweep (Φ : ℝ × (Phase E) → (Phase E)) (u : (Phase E)) : (Phase E) := Φ (u.2.2, u.1, u.2.1, 0)

omit [FiniteDimensional ℝ E] in
theorem sweep_smooth (hΦ : ContDiff ℝ ∞ Φ) : ContDiff ℝ ∞ (sweep Φ) :=
  hΦ.comp ((contDiff_snd.comp contDiff_snd).prodMk
    (contDiff_fst.prodMk ((contDiff_fst.comp contDiff_snd).prodMk contDiff_const)))

private theorem sweep_invertible {a d : E} {W : (Phase E) → (Phase E)} (hΦ : ContDiff ℝ ∞ Φ)
    (hr : ∀ᶠ s in 𝓝 ((0:ℝ),a,d,(0:ℝ)), Φ (0,s.2) = s.2 ∧
      HasDerivAt (fun t => Φ (t,s.2)) (W (Φ s)) s.1)
    (hpos : 0 < (W (a,d,0)).2.2) :
    ∃ e : (Phase E) ≃L[ℝ] (Phase E), HasFDerivAt (sweep Φ) (e : (Phase E) →L[ℝ] (Phase E)) (a,d,0) := by
  let b : (Phase E) := (a,d,0)
  let L := fderiv ℝ (sweep Φ) b
  have hd : HasFDerivAt (sweep Φ) L b :=
    ((sweep_smooth hΦ).differentiable (by simp) b).hasFDerivAt
  have he : Φ (0,b) = b := hr.self_of_nhds.1
  have hfix (q v : E) : L (q,v,0) = (q,v,0) := by
    let y : ℝ → (Phase E) := fun t => (a + t • q, d + t • v, 0)
    have y0 : y 0 = b := by simp [y,b]
    have dy : HasDerivAt y (q,v,0) 0 := by
      have ht (x c : E) : HasDerivAt (fun t : ℝ => x + t • c) c 0 :=
        (((hasDerivAt_id' (0:ℝ)).smul_const c).const_add x).congr_deriv (one_smul ℝ _)
      exact (ht _ _).prodMk ((ht _ _).prodMk (hasDerivAt_const _ _))
    have ht : Tendsto (fun t => ((0:ℝ),y t)) (𝓝 0) (𝓝 ((0:ℝ),b)) := by
      rw [← y0]
      exact tendsto_const_nhds.prodMk_nhds dy.continuousAt
    have hf : sweep Φ ∘ y =ᶠ[𝓝 0] y := by
      filter_upwards [ht.eventually hr] with t h using h.1
    rw [← y0] at hd
    exact (hd.comp_hasDerivAt 0 dy).unique (dy.congr_of_eventuallyEq hf)
  have htime : L (0,0,1) = W b := by
    have dy : HasDerivAt (fun t : ℝ => (a,d,t)) ((0,0,1) : (Phase E)) 0 :=
      (hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk (hasDerivAt_id' _))
    have hh : HasDerivAt (fun t => Φ (t,b)) (W (Φ (0,b))) 0 := hr.self_of_nhds.2
    rw [he] at hh
    have ht : HasDerivAt (fun t => Φ (t,b)) (L (0,0,1)) 0 :=
      hd.comp_hasDerivAt (l := sweep Φ) (f := fun t => (a,d,t)) 0 dy
    exact ht.unique hh
  have hinj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨q,v,t⟩ h
    have hx : (q,v,t) = ((q,v,0) : (Phase E)) + t • ((0,0,1) : (Phase E)) := by simp
    rw [hx, map_add, map_smul, hfix, htime] at h
    have hz : 0 + t * (W b).2.2 = 0 := congrArg (fun u : (Phase E) => u.2.2) h
    have ht := (mul_eq_zero.mp ((zero_add _).symm.trans hz)).resolve_right hpos.ne'
    simpa [ht] using h
  have hs : Function.Surjective L.toLinearMap :=
    (LinearMap.injective_iff_surjective (f := L.toLinearMap)).mp hinj
  exact ⟨(LinearEquiv.ofBijective L.toLinearMap ⟨hinj,hs⟩).toContinuousLinearEquiv,hd⟩


/-- A state is physically connected to a regular unperturbed marked section
by an actual solution over the entire elapsed time interval. -/
def Returns (d : Chart E) (κ : ℝ) (V : E → ℝ) (πm : (Phase E) → (Mark E)) (y : (Phase E)) : Prop :=
  ∃ (x : ℝ → (Phase E)) (t : ℝ), x t = y ∧ (x 0).2.2 = 0 ∧
    ‖(x 0).2.1‖ ^ 2 < V (x 0).1 ∧ πm y = mark κ V (x 0) ∧
    ∀ s ∈ Set.uIcc 0 t, (x s).1 ∈ d.U ∧ HasDerivAt x (drift d κ V (x s)) s

omit [FiniteDimensional ℝ E] in
private theorem sweep_returns (hΦ : ContDiff ℝ ∞ Φ) (hin : z.1 ∈ d.U) {πm : (Phase E) → (Mark E)} (hk : 0 < κ)
    (hV : ContDiff ℝ ∞ V) (hp : ∀ q, 0 < V q)
    (hz : ‖z.2‖ < Momentum.radius κ (V z.1))
    (hr : ∀ᶠ s in 𝓝 ((0:ℝ),bounce κ V z), Φ (0,s.2) = s.2 ∧
      HasDerivAt (fun t => Φ (t,s.2)) (drift d κ V (Φ s)) s.1)
    (hread : ∀ᶠ u in 𝓝 (bounce κ V z), πm (sweep Φ u) = mark κ V u) :
    ∀ᶠ u in 𝓝 (bounce κ V z), Returns d κ V πm (sweep Φ u) := by
  let b := bounce κ V z
  have ht : ‖z.2‖ < Momentum.radius κ (V z.1) := hz
  have hv := Momentum.velocityVec_mem hk (hp z.1) ht
  have hreg : ∀ᶠ u in 𝓝 b, ‖u.2.1‖ ^ 2 < V u.1 :=
    (continuousAt_snd.fst.norm.pow 2).eventually_lt (hV.continuous.continuousAt.comp continuousAt_fst) hv
  have hu : ∀ᶠ s in 𝓝 ((0:ℝ),b), (Φ s).1 ∈ d.U := by
    have he : Φ (0,b) = b := hr.self_of_nhds.1
    exact hΦ.continuous.continuousAt.fst.tendsto.eventually
      (eventually_mem_set.mpr (d.op.mem_nhds (by rw [he]; exact hin)))
  obtain ⟨I,hI,U,hU,hprod⟩ := mem_nhds_prod_iff.mp (hr.and hu)
  obtain ⟨l,r,hzero,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hI
  have htime : Tendsto (fun u : (Phase E) => u.2.2) (𝓝 b) (𝓝 (0:ℝ)) :=
    (continuous_snd.comp continuous_snd).tendsto b
  have hsection : Tendsto (fun u : (Phase E) => (u.1,u.2.1,(0:ℝ))) (𝓝 b) (𝓝 b) := by
    have hc : Continuous (fun u : (Phase E) => (u.1,u.2.1,(0:ℝ))) := by fun_prop
    exact hc.tendsto b
  filter_upwards [hreg,hread,htime.eventually (eventually_mem_set.mpr
    (isOpen_Ioo.mem_nhds hzero)),hsection.eventually (eventually_mem_set.mpr hU)]
    with u hu he ht' hu'
  let x := fun t : ℝ => Φ (t,u.1,u.2.1,0)
  have hx : x 0 = (u.1,u.2.1,0) :=
    (hprod (show ((0:ℝ),u.1,u.2.1,(0:ℝ)) ∈ I ×ˢ U from ⟨hsub hzero,hu'⟩)).1.1
  refine ⟨x,u.2.2,rfl,by rw [hx],by rw [hx]; exact hu,by rw [hx]; exact he,?_⟩
  intro s hs
  have hs' := hsub (ordConnected_Ioo.uIcc_subset hzero ht' hs)
  have hh := hprod (show (s,u.1,u.2.1,(0:ℝ)) ∈ I ×ˢ U from ⟨hs',hu'⟩)
  exact ⟨hh.2,hh.1.2⟩

/-- The chart reads the mark from any sufficiently short reference trajectory
issued from the section. Its differential annihilates the drift on a full
neighbourhood, including states away from the section. -/
theorem make_chart_full (hin : z.1 ∈ d.U) (hk : 0 < κ) (hV : ContDiff ℝ ∞ V) (hp : ∀ q, 0 < V q)
    (hz : ‖z.2‖ < Momentum.radius κ (V z.1)) (hΦ : ContDiff ℝ ∞ Φ)
    (hr : ∀ᶠ s in 𝓝 ((0:ℝ),bounce κ V z), Φ (0,s.2) = s.2 ∧
      HasDerivAt (fun t => Φ (t,s.2)) (drift d κ V (Φ s)) s.1) :
    ∃ πm : (Phase E) → (Mark E), ContDiff ℝ ∞ πm ∧
      (∀ᶠ y in 𝓝 (bounce κ V z), πm (y.1,y.2.1,0) = mark κ V y ∧
        fderiv ℝ πm y (drift d κ V y) = 0) ∧
      (∀ᶠ s in 𝓝 ((0:ℝ),bounce κ V z),
        πm (Φ (s.1,s.2.1,s.2.2.1,0)) = mark κ V s.2) ∧
      (∀ᶠ y in 𝓝 (bounce κ V z), Returns d κ V πm y) := by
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
    have ht' : Tendsto (fun s : ℝ × (Phase E) => (s.2.1,s.2.2.1,s.1))
        (𝓝 ((0:ℝ),b)) (𝓝 b) := by
      have hc : Continuous (fun s : ℝ × (Phase E) => (s.2.1,s.2.2.1,s.1)) := by fun_prop
      exact hc.tendsto (0,b)
    exact ht'.eventually hread
  have hg : Tendsto g (𝓝 b) (𝓝 b) := by
    simpa only [hg0] using hright.self_of_nhds.1.continuousAt.tendsto
  have hret : ∀ᶠ y in 𝓝 b, Returns d κ V πm y := by
    filter_upwards [hright,hg.eventually (sweep_returns hΦ hin hk hV hp hz hr hread)] with y hy hy'
    rwa [hy.2] at hy'
  refine ⟨πm,hπ,?_,hpath,hret⟩
  have hzero : ∀ᶠ y in 𝓝 b, πm (y.1,y.2.1,0) = mark κ V y := by
    have ht' : Tendsto (fun y : (Phase E) => ((0:ℝ),y.1,y.2.1,(0:ℝ))) (𝓝 b) (𝓝 ((0:ℝ),b)) := by
      have hc : Continuous (fun y : (Phase E) => ((0:ℝ),y.1,y.2.1,(0:ℝ))) := by fun_prop
      exact hc.tendsto b
    filter_upwards [ht'.eventually hr,ht'.eventually hpath] with y hy he
    have hinit : Φ (0,y.1,y.2.1,0) = (y.1,y.2.1,0) := hy.1
    exact (congrArg πm hinit.symm).trans he
  have hkill : ∀ᶠ u in 𝓝 b,
      fderiv ℝ πm (sweep Φ u) (drift d κ V (sweep Φ u)) = 0 := by
    have ht' : Tendsto (fun u : (Phase E) => (u.2.2,u.1,u.2.1,(0:ℝ))) (𝓝 b) (𝓝 ((0:ℝ),b)) := by
      have hc : Continuous (fun u : (Phase E) => (u.2.2,u.1,u.2.1,(0:ℝ))) := by fun_prop
      exact hc.tendsto b
    filter_upwards [ht'.eventually hr,ht'.eventually hpath.eventually_nhds] with u hu hnear
    let y : (Phase E) := (u.1,u.2.1,0)
    have he : (fun t => πm (Φ (t,y))) =ᶠ[𝓝 u.2.2] (fun _ => mark κ V y) :=
      (tendsto_id.prodMk_nhds (tendsto_const_nhds (x := y))).eventually hnear
    have htraj : HasDerivAt (fun t => Φ (t,y)) (drift d κ V (sweep Φ u)) u.2.2 := hu.2
    have hD := ((hπ.differentiable (by simp) (Φ (u.2.2,y))).hasFDerivAt.comp_hasDerivAt
      u.2.2 htraj)
    exact hD.unique ((hasDerivAt_const u.2.2 (mark κ V y)).congr_of_eventuallyEq he)
  filter_upwards [hzero,hright,hg.eventually hkill] with y hy hr' hz'
  exact ⟨hy, by rwa [hr'.2] at hz'⟩

end PC6472.Multi
