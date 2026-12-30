import ManyMatching

/-!
# Matching on overlapping field charts

A change of coordinates T acts on frame components through an orthogonal
map O that may vary with position. Its derivative cancels the change in
the connection term. Both scale and Hubble rate are independent of this
choice of chart, and the corresponding marked solution germs agree.
-/

noncomputable section
open Set Filter Topology
open scoped ContDiff RealInnerProductSpace
namespace PC6472.Multi

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

structure CompatibleAt (d e : Chart E) (T : E → E) (O : E → E →L[ℝ] E)
    (V W : E → ℝ) (q : E) : Prop where
  hu : q ∈ d.U
  hv : T q ∈ e.U
  hT : ContDiffAt ℝ ∞ T q
  hO : ContDiffAt ℝ ∞ O q
  hi : ∀ u v : E, ⟪O q u,O q v⟫ = ⟪u,v⟫
  hs : Function.Surjective (O q)
  hb : ∀ v : E, fderiv ℝ T q (d.B q v) = e.B (T q) (O q v)
  ha : ∀ᶠ x in 𝓝 q, W (T x) = V x
  hk : ∀ v w : E, e.K (T q) (O q v) (O q w) + fderiv ℝ O q (d.B q v) w = O q (d.K q v w)

def changeMark (T : E → E) (O : E → E →L[ℝ] E) (z : Mark E) : Mark E :=
  (T z.1,O z.1 z.2)

def changeState (T : E → E) (O : E → E →L[ℝ] E) (b : State E) : State E :=
  (b.1,T b.2.1,O b.2.1 b.2.2.1,b.2.2.2)

variable {d e : Chart E} {T : E → E} {O : E → E →L[ℝ] E} {V W : E → ℝ}
    {q : E} {κ t : ℝ} {z : Mark E} {b : State E} {x y : ℝ → State E}

theorem CompatibleAt.norm (h : CompatibleAt d e T O V W q) (v : E) :
    ‖O q v‖ = ‖v‖ := by
  have he := h.hi v v
  rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at he
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp he

theorem CompatibleAt.inside (h : CompatibleAt d e T O V W z.1)
    (hz : Multi.inside d κ V z) : Multi.inside e κ W (changeMark T O z) := by
  refine ⟨h.hv,?_⟩
  change ‖O z.1 z.2‖ < Momentum.radius κ (W (T z.1))
  rw [h.norm,h.ha.self_of_nhds]
  exact hz.2

/-- The transformation rule for the potential gradient follows from
duality and the ordinary chain rule for W composed with T. -/
theorem CompatibleAt.gradient (h : CompatibleAt d e T O V W q) (hW : ContDiff ℝ ∞ W) :
    O q (d.J q (fderiv ℝ V q)) = e.J (T q) (fderiv ℝ W (T q)) := by
  have he : W ∘ T =ᶠ[𝓝 q] V := h.ha
  have hd := ((hW.differentiable (by simp) (T q)).hasFDerivAt.comp q
    (h.hT.differentiableAt (by simp)).hasFDerivAt).fderiv
  apply ext_inner_right ℝ
  intro w
  obtain ⟨v,rfl⟩ := h.hs w
  rw [h.hi,d.dual _ h.hu,e.dual _ h.hv,← h.hb,← he.fderiv_eq,hd]
  rfl

theorem CompatibleAt.curvature (h : CompatibleAt d e T O V W b.2.1) (κ : ℝ) :
    Multi.curvature κ W (changeState T O b) = Multi.curvature κ V b := by
  simp only [Multi.curvature,changeState,rho,h.norm,h.ha.self_of_nhds]

theorem Datum.change_chart (h : Datum κ V z b) (hc : CompatibleAt d e T O V W z.1) :
    Datum κ W (changeMark T O z) (changeState T O b) := by
  obtain ⟨hq,hh,ha,hv,hr,hp⟩ := h
  have hc' : CompatibleAt d e T O V W b.2.1 := by rwa [hq]
  refine ⟨congrArg T hq,hh,ha,?_,(hc'.curvature κ).trans hr,?_⟩
  · simpa only [changeState,hc'.norm,hc'.ha.self_of_nhds] using hv
  · change b.1 ^ 3 • O b.2.1 b.2.2.1 = O z.1 z.2
    rw [← map_smul,hp,hq]

set_option maxHeartbeats 600000 in
/-- The derivative of the moving orthogonal comparison is essential
in transforming the frame velocity equation. -/
theorem Solves.change_chart (h : Solves d κ V x t) (hW : ContDiff ℝ ∞ W)
    (hc : CompatibleAt d e T O V W (x t).2.1) :
    Solves e κ W (changeState T O ∘ x) t := by
  let p := (x t).2
  have ha : HasDerivAt (Prod.fst ∘ x) ((x t).1 * p.2.2) t :=
    hasFDerivAt_fst.comp_hasDerivAt t h
  have hd := hasFDerivAt_snd.comp_hasDerivAt t h
  have hq : HasDerivAt (Prod.fst ∘ Prod.snd ∘ x) (d.B p.1 p.2.1) t :=
    hasFDerivAt_fst.comp_hasDerivAt t hd
  have hv : HasDerivAt (Prod.fst ∘ Prod.snd ∘ Prod.snd ∘ x) (drift d κ V p).2.1 t :=
    hasFDerivAt_fst.comp_hasDerivAt t (hasFDerivAt_snd.comp_hasDerivAt t hd)
  have hh : HasDerivAt (Prod.snd ∘ Prod.snd ∘ Prod.snd ∘ x) (drift d κ V p).2.2 t :=
    hasFDerivAt_snd.comp_hasDerivAt t (hasFDerivAt_snd.comp_hasDerivAt t hd)
  have hq' := (hc.hT.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t hq
  have hv' := ((hc.hO.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t hq).clm_apply hv
  apply (ha.prodMk (hq'.prodMk (hv'.prodMk hh))).congr_deriv
  simp only [p,field,drift,changeState,Function.comp_apply,hc.hb,hc.ha.self_of_nhds,
    hc.norm,map_sub,map_smul,← hc.hk,hc.gradient hW,Prod.mk.injEq,true_and,and_true]
  module

theorem solves_change_germ (hW : ContDiff ℝ ∞ W)
    (hc : ∀ᶠ r in 𝓝 z.1, CompatibleAt d e T O V W r)
    (hx : Datum κ V z (x 0)) (hs : ∀ᶠ t in 𝓝 0, Solves d κ V x t) :
    ∀ᶠ t in 𝓝 0, Solves e κ W (changeState T O ∘ x) t := by
  have ht : ContinuousAt x 0 := (show HasDerivAt x _ 0 from hs.self_of_nhds).continuousAt
  have hq : Tendsto (fun t => (x t).2.1) (𝓝 0) (𝓝 z.1) := by
    rw [← hx.1]
    exact ht.snd.fst.tendsto
  filter_upwards [hs,hq.eventually hc] with t h ht' using h.change_chart hW ht'

/-- Any choice of matching germs in the two charts gives the same
solution under the indicated change of state variables. -/
theorem matching_change (hk : 0 < κ) (hW : ContDiff ℝ ∞ W) (hp : ∀ q, 0 < W q)
    (hz : inside d κ V z) (hc : ∀ᶠ r in 𝓝 z.1, CompatibleAt d e T O V W r)
    (hx : Datum κ V z (x 0)) (hy : Datum κ W (changeMark T O z) (y 0))
    (hs : ∀ᶠ t in 𝓝 0, Solves d κ V x t) (hr : ∀ᶠ t in 𝓝 0, Solves e κ W y t) :
    changeState T O ∘ x =ᶠ[𝓝 0] y := by
  have h := hc.self_of_nhds
  exact local_uniqueness hW (solves_change_germ hW hc hx hs) hr
    ((recover hk hp (h.inside hz)).unique (hx.change_chart h) hy)

/-- Transport the full matching assertion, using the transformed curve
itself as the witness in the second chart. -/
theorem Enters.change_chart (h : Enters d κ V z) (hk : 0 < κ)
    (hW : ContDiff ℝ ∞ W) (hp : ∀ q, 0 < W q) (hz : inside d κ V z)
    (hc : ∀ᶠ r in 𝓝 z.1, CompatibleAt d e T O V W r) :
    Enters e κ W (changeMark T O z) := by
  obtain ⟨x,hx,hs,hl,hr,_⟩ := h
  have hsol : ∀ᶠ t in 𝓝 0, Solves d κ V x t := hs.mono fun _ ht => ht.1
  have ht : ContinuousAt x 0 := (show HasDerivAt x _ 0 from hsol.self_of_nhds).continuousAt
  have hq : Tendsto (fun t => (x t).2.1) (𝓝 0) (𝓝 z.1) := by
    rw [← hx.1]
    exact ht.snd.fst.tendsto
  refine ⟨changeState T O ∘ x,hx.change_chart hc.self_of_nhds,?_,hl,hr,?_⟩
  · filter_upwards [hs,hq.eventually hc] with t ht' h'
    obtain ⟨hd,_,hk',ha,hv⟩ := ht'
    refine ⟨hd.change_chart hW h',h'.hv,(h'.curvature κ).trans hk',ha,?_⟩
    simpa only [changeState,Function.comp_apply,h'.norm,h'.ha.self_of_nhds] using hv
  · intro y hy hy'
    exact matching_change hk hW hp hz hc hx hy hsol hy'

end PC6472.Multi
