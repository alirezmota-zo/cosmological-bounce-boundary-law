import SmoothFlow
import GeodesicPatch

/-!
# Borel tests for global expansion and exit

The finite-time domain of a smooth autonomous equation is open, with
continuous endpoint evaluation. We prove this by composing local flows
along an existing arc. Compact time tests then follow by the tube lemma.
-/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace PC6472.Events
open Autonomous

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : E → E} {s t u : ℝ} {b c d : E} {x : ℝ → E}

/-- A solution on a neighbourhood of the whole closed time interval. -/
def Arc (f : E → E) (s t : ℝ) (b c : E) : Prop :=
  ∃ y : ℝ → E, y s = b ∧ y t = c ∧ ∀ r ∈ uIcc s t, Germ f y r

theorem Arc.symm (h : Arc f s t b c) : Arc f t s c b := by
  obtain ⟨y,hs,ht,hy⟩ := h
  exact ⟨y,ht,hs,by rwa [uIcc_comm]⟩

theorem Arc.unique (hf : ContDiff ℝ 1 f) (h : Arc f s t b c) (k : Arc f s t b d) : c = d := by
  obtain ⟨y,hs,rfl,hy⟩ := h
  obtain ⟨z,hs',rfl,hz⟩ := k
  exact interval_unique hf isPreconnected_uIcc hy hz left_mem_uIcc right_mem_uIcc
    (hs.trans hs'.symm)

private theorem Arc.ordered (hf : ContDiff ℝ 1 f) (h : Arc f s t b c) (k : Arc f t u c d)
    (hst : s ≤ t) (htu : t ≤ u) : Arc f s u b d := by
  obtain ⟨y,hs,ht,hy⟩ := h
  obtain ⟨z,ht',hu,hz⟩ := k
  let w := fun r => if r ≤ t then y r else z r
  have he := ht.trans ht'.symm
  refine ⟨w,by simp [w,hst,hs],?_,?_⟩
  · rcases htu.eq_or_lt with e|e
    · subst u; simp [w,he,hu]
    · simp [w,e.not_ge,hu]
  intro r hr
  rw [uIcc_of_le (hst.trans htu)] at hr
  rcases lt_trichotomy r t with e|e|e
  · apply (hy r (mem_uIcc_of_le hr.1 e.le)).congr
    filter_upwards [eventually_lt_nhds e] with q hq using ite_eq_left hq.le
  · subst r
    have ht₁ := hy t right_mem_uIcc
    have ht₂ := hz t left_mem_uIcc
    apply ht₁.congr
    filter_upwards [local_uniqueness hf ht₁ ht₂ he] with q hq
    simp [w,hq]
  · apply (hz r (mem_uIcc_of_le e.le hr.2)).congr
    filter_upwards [eventually_gt_nhds e] with q hq using ite_eq_right hq.not_ge

private theorem Arc.retrace (hf : ContDiff ℝ 1 f) (h : Arc f s t b c) (k : Arc f t u c d)
    (hu : u ∈ uIcc s t) : Arc f s u b d := by
  obtain ⟨y,hs,ht,hy⟩ := h
  have he : Arc f t u c (y u) :=
    ⟨y,ht,rfl,fun r hr => hy r (uIcc_subset_uIcc right_mem_uIcc hu hr)⟩
  exact ⟨y,hs,he.unique hf k,fun r hr => hy r (uIcc_subset_uIcc_left hu hr)⟩

theorem Arc.join (hf : ContDiff ℝ 1 f) (h : Arc f s t b c) (k : Arc f t u c d) :
    Arc f s u b d := by
  rcases le_total s t with h₁|h₁
  · rcases le_total t u with h₂|h₂
    · exact h.ordered hf k h₁ h₂
    rcases le_total s u with h₃|h₃
    · exact h.retrace hf k (mem_uIcc_of_le h₃ h₂)
    · exact (k.symm.retrace hf h.symm (mem_uIcc_of_le h₃ h₁)).symm
  · rcases le_total u t with h₂|h₂
    · exact (k.symm.ordered hf h.symm h₂ h₁).symm
    rcases le_total u s with h₃|h₃
    · exact h.retrace hf k (mem_uIcc_of_ge h₂ h₃)
    · exact (k.symm.retrace hf h.symm (mem_uIcc_of_ge h₁ h₃)).symm

/-- Continuous endpoint dependence, with initial and terminal time fixed. -/
private def Step (f : E → E) (x : ℝ → E) (s t : ℝ) : Prop :=
  ∃ g : E → E, Continuous g ∧ g (x s) = x t ∧ ∀ᶠ y in 𝓝 (x s), Arc f s t y (g y)

private theorem Step.trans (hf : ContDiff ℝ 1 f) (h : Step f x s t) (k : Step f x t u) :
    Step f x s u := by
  obtain ⟨g,hg,he,ha⟩ := h
  obtain ⟨j,hj,he',ha'⟩ := k
  refine ⟨j ∘ g,hj.comp hg,by simp [he,he'],?_⟩
  rw [← he] at ha'
  filter_upwards [ha,(hg.tendsto _).eventually ha'] with y hy hy' using hy.join hf hy'

variable [CompleteSpace E] [FiniteDimensional ℝ E]

private theorem small_arc (hf : ContDiff ℝ ∞ f) (b : E) :
    ∃ Φ : ℝ × E → E, Continuous Φ ∧ Φ (0,b) = b ∧
      ∀ᶠ z in 𝓝 ((0:ℝ),b), ∀ r : ℝ, Arc f r (r+z.1) z.2 (Φ z) := by
  obtain ⟨Φ,hΦ,h⟩ := Flow.local_flow hf b
  refine ⟨Φ,hΦ.continuous,h.self_of_nhds.1,?_⟩
  obtain ⟨U,hU,D,hD,hs⟩ := mem_nhds_prod_iff.mp h
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp hU
  have hz : (0:ℝ) ∈ U := mem_of_mem_nhds hU
  filter_upwards [(eventually_mem_set.mpr (Ioo_mem_nhds (neg_lt_zero.mpr hε) hε)).prod_nhds
    (eventually_mem_set.mpr hD)] with z hm
  intro r
  refine ⟨fun u => Φ (u-r,z.2),?_,by simp,?_⟩
  · simpa using (hs (show ((0:ℝ),z.2) ∈ U ×ˢ D from ⟨hz,hm.2⟩)).1
  intro u hu
  have hh : u-r ∈ Ioo (-ε) ε := by
    rcases mem_uIcc.mp hu with h'|h' <;> constructor <;>
      linarith [h'.1,h'.2,hm.1.1,hm.1.2]
  unfold Autonomous.Germ
  filter_upwards [(continuousAt_id.sub_const r).eventually (isOpen_Ioo.mem_nhds hh)] with q hq
  have hq' : q-r ∈ U := he (by simpa [Metric.mem_ball,Real.dist_eq,abs_lt] using hq)
  have hd := (hs (show (q-r,z.2) ∈ U ×ˢ D from ⟨hq',hm.2⟩)).2
  exact (hd.scomp q ((hasDerivAt_id' q).sub_const r)).congr_deriv (one_smul ℝ _)

private theorem along (hf : ContDiff ℝ ∞ f) (hx : ∀ r ∈ uIcc s t, Germ f x r) :
    Step f x s t := by
  have hf' : ContDiff ℝ 1 f := hf.of_le (by simp)
  apply isPreconnected_uIcc.induction₂' (Step f x) ?_
    (fun _ _ _ _ _ _ h k => h.trans hf' k)
    (left_mem_uIcc (a := s) (b := t)) right_mem_uIcc
  intro r hr
  obtain ⟨Φ,hΦ,_,ha⟩ := small_arc hf (x r)
  have hx' : ContinuousAt x r := (hx r hr).at_point.continuousAt
  obtain ⟨U,hU,D,hD,hs⟩ := mem_nhds_prod_iff.mp ha
  have h₁ : ∀ᶠ q in 𝓝 r, q-r ∈ U :=
    (continuousAt_id.sub_const r).eventually (by simpa using hU)
  have h₂ : ∀ᶠ q in 𝓝 r, r-q ∈ U :=
    (continuousAt_const.sub continuousAt_id).eventually (by simpa using hU)
  filter_upwards [h₁.filter_mono nhdsWithin_le_nhds,h₂.filter_mono nhdsWithin_le_nhds,
    (eventually_eventually_nhds.mpr hD).filter_mono (hx'.tendsto.mono_left nhdsWithin_le_nhds),
    self_mem_nhdsWithin] with q hq hq' hd hmem
  have key : ∀ i j, i ∈ uIcc s t → j ∈ uIcc s t → j-i ∈ U → D ∈ 𝓝 (x i) → Step f x i j := by
    intro i j hi hj hji hdi
    have hh : ∀ᶠ y in 𝓝 (x i), Arc f i j y (Φ (j-i,y)) := by
      filter_upwards [hdi] with y hy
      simpa using (hs (show (j-i,y) ∈ U ×ˢ D from ⟨hji,hy⟩) i)
    exact ⟨fun y => Φ (j-i,y),hΦ.comp (continuous_const.prodMk continuous_id),
      hh.self_of_nhds.unique hf' ⟨x,rfl,rfl,fun w hw => hx w (uIcc_subset_uIcc hi hj hw)⟩,hh⟩
  exact ⟨key r q hr hmem hq hD,key q r hmem hr hq' hd⟩



/-- Test an open condition on the initial and terminal states, including
existence up to the indicated time. -/
def Hit (f : E → E) (R : Set (E × E)) (p : E × ℝ) : Prop :=
  ∃ w, Arc f 0 p.2 p.1 w ∧ (p.1,w) ∈ R

theorem open_hit (hf : ContDiff ℝ ∞ f) {R : Set (E × E)} (hr : IsOpen R) :
    IsOpen {p | Hit f R p} := by
  apply isOpen_iff_mem_nhds.mpr
  rintro ⟨b,t⟩ ⟨w,⟨y,rfl,rfl,hy⟩,hw⟩
  obtain ⟨g,hg,he,hg'⟩ := along hf hy
  obtain ⟨Φ,hΦ,hΦ0,hΦ'⟩ := small_arc hf (y t)
  let G := fun p : E × ℝ => (p.2-t,g p.1)
  have hc : Continuous G := by unfold G; fun_prop
  have h0 : G (y 0,t) = (0,y t) := by simp [G,he]
  have hh : Continuous (fun p : E × ℝ => (p.1,Φ (G p))) := by fun_prop
  have hR : (y 0,Φ (G (y 0,t))) ∈ R := by rwa [h0,hΦ0]
  rw [← h0] at hΦ'
  filter_upwards [(continuous_fst.tendsto (y 0,t)).eventually hg',
    (hc.tendsto _).eventually hΦ', (hh.tendsto _).eventually (hr.mem_nhds hR)] with p hp hp' hr'
  have ha : Arc f t p.2 (g p.1) (Φ (G p)) := by simpa [G] using hp' t
  exact ⟨_,hp.join (hf.of_le (by simp)) ha,hr'⟩

def Test (f : E → E) (K : Set ℝ) (R : Set (E × E)) : Set E :=
  {b | ∀ t ∈ K, Hit f R (b,t)}

theorem open_test (hf : ContDiff ℝ ∞ f) {K : Set ℝ} (hk : IsCompact K)
    {R : Set (E × E)} (hr : IsOpen R) : IsOpen (Test f K R) := by
  apply isOpen_iff_mem_nhds.mpr
  intro b hb
  have hs : {b} ×ˢ K ⊆ {p | Hit f R p} := by
    rintro ⟨a,t⟩ ⟨ha,ht⟩
    change a = b at ha
    subst a
    exact hb t ht
  obtain ⟨U,W,ho,_,hu,hw,h⟩ := generalized_tube_lemma isCompact_singleton hk (open_hit hf hr) hs
  exact mem_of_superset (ho.mem_nhds (singleton_subset_iff.mp hu))
    (fun c hc t ht => h (show (c,t) ∈ U ×ˢ W from ⟨hc,hw ht⟩))

theorem global_arc (hf : ContDiff ℝ ∞ f) (h : ∀ t, ∃ w, Arc f 0 t b w) :
    ∃ y : ℝ → E, y 0 = b ∧ ∀ t, Autonomous.Solves f y t := by
  choose y hy using h
  have hf' : ContDiff ℝ 1 f := hf.of_le (by simp)
  obtain ⟨z,hz,hz',_⟩ := hy 0
  refine ⟨y,hz'.symm.trans hz,?_⟩
  intro t
  obtain ⟨Φ,_,hp⟩ := Flow.local_flow hf (y t)
  let w := fun q => Φ (q-t,y t)
  have he : w t = y t := by simpa [w] using hp.self_of_nhds.1
  have hw : Autonomous.Germ f w t := by
    have hg : Tendsto (fun q => (q-t,y t)) (𝓝 t) (𝓝 (0,y t)) := by
      simpa using ((continuous_id.sub (continuous_const (y := t))).prodMk (continuous_const (y := y t))).tendsto t
    filter_upwards [hg.eventually hp] with q hq
    exact (hq.2.scomp q ((hasDerivAt_id' q).sub_const t)).congr_deriv (one_smul ℝ _)
  apply Autonomous.Germ.at_point
  apply hw.congr
  obtain ⟨l,r,⟨hl,hr⟩,hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp (eventually_eventually_nhds.mpr hw)
  filter_upwards [Ioo_mem_nhds hl hr] with q hq
  have ha : Arc f t q (y t) (w q) :=
    ⟨w,he,rfl,fun s h' => hs (ordConnected_Ioo.uIcc_subset ⟨hl,hr⟩ hq h')⟩
  exact (hy q).unique hf' ((hy t).join hf' ha)

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
theorem test_iff (hf : ContDiff ℝ 1 f) (hx : ∀ t, Autonomous.Solves f x t)
    (hb : x 0 = b) (K : Set ℝ) (R : Set (E × E)) :
    b ∈ Test f K R ↔ ∀ t ∈ K, (b,x t) ∈ R := by
  have ha : ∀ t, Arc f 0 t b (x t) :=
    fun t => ⟨x,hb,rfl,fun _ _ => Eventually.of_forall hx⟩
  constructor
  · intro h t ht
    obtain ⟨w,hw,hr⟩ := h t ht
    rwa [← (hw.unique hf (ha t))]
  · exact fun h t ht => ⟨_,ha t,h t ht⟩

open Matching Boundary

variable {κ m A F N σ T : ℝ} {V : ℝ → ℝ} {B : State}

def signs (κ : ℝ) (V : ℝ → ℝ) (j : ℕ) : Set State :=
  let r := (j:ℝ)+1
  Test (field κ V) (Icc r⁻¹ r) {p | 0 < H p.2} ∩
    Test (field κ V) (Icc (-r) (-r⁻¹)) {p | H p.2 < 0}

def exitSide (κ : ℝ) (V : ℝ → ℝ) (N σ : ℝ) : Set State :=
  {b | ∃ t > (0:ℝ), ∃ u > t,
    b ∈ Test (field κ V) (uIcc 0 (σ*t)) {p | v p.2 ^ 2 < V (φ p.2)} ∧
    b ∈ Test (field κ V) {σ*t} {p | a p.1 * Real.exp N < a p.2} ∧
    b ∈ Test (field κ V) {σ*u} {p | V (φ p.2) < v p.2 ^ 2}}

theorem open_signs (hf : ContDiff ℝ ∞ (field κ V)) (j : ℕ) :
    IsOpen (signs κ V j) := by
  unfold signs
  exact (open_test hf isCompact_Icc (isOpen_lt continuous_const (by unfold H; fun_prop))).inter
    (open_test hf isCompact_Icc (isOpen_lt (by unfold H; fun_prop) continuous_const))

/-- Real times suffice. The existential tests are arbitrary unions of
open sets, so no discretisation of the two witnesses is needed. -/
theorem open_exitSide (hf : ContDiff ℝ ∞ (field κ V)) (hc : Continuous V) (N σ : ℝ) :
    IsOpen (exitSide κ V N σ) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro b ⟨t,ht,u,hu,h₁,h₂,h₃⟩
  have h₁' : IsOpen {p : State × State | v p.2 ^ 2 < V (φ p.2)} :=
    isOpen_lt (by unfold v; fun_prop) (by unfold φ; fun_prop)
  have h₂' : IsOpen {p : State × State | a p.1 * Real.exp N < a p.2} :=
    isOpen_lt (by unfold a; fun_prop) (by unfold a; fun_prop)
  have h₃' : IsOpen {p : State × State | V (φ p.2) < v p.2 ^ 2} :=
    isOpen_lt (by unfold φ; fun_prop) (by unfold v; fun_prop)
  filter_upwards [(open_test hf isCompact_uIcc h₁').mem_nhds h₁,
    (open_test hf isCompact_singleton h₂').mem_nhds h₂,
    (open_test hf isCompact_singleton h₃').mem_nhds h₃] with c h k l
  exact ⟨t,ht,u,hu,h,k,l⟩

def ExitAt (V : ℝ → ℝ) (N σ : ℝ) (y : ℝ → State) : Prop :=
  ∃ t > (0:ℝ), ∃ u > t,
    (∀ r ∈ uIcc 0 (σ*t), v (y r) ^ 2 < V (φ (y r))) ∧
    a (y 0) * Real.exp N < a (y (σ*t)) ∧ V (φ (y (σ*u))) < v (y (σ*u)) ^ 2

theorem exit_iff (hf : ContDiff ℝ ∞ (field κ V)) {y : ℝ → State}
    (hy : ∀ t, Matching.Solves κ V y t) (hb : y 0 = B) :
    B ∈ exitSide κ V N σ ↔ ExitAt V N σ y := by
  subst B
  have h := test_iff (hf.of_le (by simp)) (x := y) hy rfl
  simp only [exitSide,mem_ofPred_eq,h,forall_mem_singleton,ExitAt]

private theorem window {t : ℝ} (ht : 0 < t) :
    ∃ j : ℕ, t ∈ Icc ((j:ℝ)+1)⁻¹ (j+1) ∧ -t ∈ Icc (-((j:ℝ)+1)) (-((j:ℝ)+1)⁻¹) := by
  obtain ⟨j,hj⟩ := exists_nat_gt (max t t⁻¹)
  have h : t ≤ j+1 := by linarith [le_max_left t t⁻¹]
  have h' : ((j:ℝ)+1)⁻¹ ≤ t := (inv_le_comm₀ (by positivity) ht).mpr
    (by linarith [le_max_right t t⁻¹])
  exact ⟨j,⟨h',h⟩,neg_le_neg h,neg_le_neg h'⟩

def Global (κ : ℝ) (V : ℝ → ℝ) (N : ℝ) (b : State) : Prop :=
  ∃ y : ℝ → State, y 0 = b ∧ (∀ t, Matching.Solves κ V y t) ∧
    (∀ t > 0, 0 < H (y t) ∧ H (y (-t)) < 0) ∧ ExitAt V N 1 y ∧ ExitAt V N (-1) y

theorem global_iff (hf : ContDiff ℝ ∞ (field κ V)) :
    Global κ V N B ↔ (∀ j, B ∈ signs κ V j) ∧
      B ∈ exitSide κ V N 1 ∧ B ∈ exitSide κ V N (-1) := by
  have h1 : ContDiff ℝ 1 (field κ V) := hf.of_le (by simp)
  constructor
  · rintro ⟨y,hb,hy,hh,hp,hm⟩
    refine ⟨?_,(exit_iff hf hy hb).mpr hp,(exit_iff hf hy hb).mpr hm⟩
    intro j
    constructor
    · apply (test_iff h1 (x := y) hy hb _ _).mpr
      exact fun t ht => (hh t (lt_of_lt_of_le (by positivity) ht.1)).1
    · apply (test_iff h1 (x := y) hy hb _ _).mpr
      intro t ht
      have h := (hh (-t) (neg_pos.mpr (ht.2.trans_lt (neg_lt_zero.mpr (by positivity))))).2
      simpa using h
  · rintro ⟨h,hp,hm⟩
    have ha : ∀ t, ∃ w, Arc (field κ V) 0 t B w := by
      intro t
      rcases lt_trichotomy t 0 with e|e|e
      · obtain ⟨j,_,hj⟩ := window (neg_pos.mpr e)
        rw [neg_neg] at hj
        obtain ⟨w,hw,_⟩ := (h j).2 t hj
        exact ⟨w,hw⟩
      · subst t
        obtain ⟨r,_,_,_,hh,_⟩ := hp
        obtain ⟨w,hw,_⟩ := hh 0 left_mem_uIcc
        exact ⟨w,hw⟩
      · obtain ⟨j,hj,_⟩ := window e
        obtain ⟨w,hw,_⟩ := (h j).1 t hj
        exact ⟨w,hw⟩
    obtain ⟨y,hb,hy⟩ := global_arc hf ha
    refine ⟨y,hb,hy,?_,(exit_iff hf hy hb).mp hp,(exit_iff hf hy hb).mp hm⟩
    intro t ht
    obtain ⟨j,hj,hj'⟩ := window ht
    exact ⟨(test_iff h1 hy hb _ _).mp (h j).1 t hj,
      (test_iff h1 hy hb _ _).mp (h j).2 (-t) hj'⟩

/-- The full half-open period is retained, including its left endpoint. -/
def event (κ m A F N : ℝ) : Set (ℝ × ℝ) :=
  {z | z.1 ∈ Ico 0 (2 * Real.pi * F) ∧
    |z.2| < Momentum.radius κ (potential m A F z.1) ∧
    Global κ (potential m A F) N (liftMark κ m A F z)}

private def marks (κ m A F : ℝ) (S : Set State) : Set (ℝ × ℝ) :=
  {z | |z.2| < Momentum.radius κ (potential m A F z.1) ∧ liftMark κ m A F z ∈ S}

private theorem open_marks (hk : 0 < κ) (hm : 0 < m) (hA : 0 < A)
    {S : Set State} (hs : IsOpen S) : IsOpen (marks κ m A F S) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro z ⟨hp,hz⟩
  have hV := hm.trans_le (potential_floor hA.le F z.1)
  have hp' : ‖z.2‖ < Momentum.radius κ (potential m A F z.1) := by rwa [Real.norm_eq_abs]
  have dU : ContDiffAt ℝ ∞ (fun w : ℝ × ℝ => potential m A F w.1) z := by
    unfold potential
    fun_prop
  have ds : ContinuousAt (speedAt κ m A F) z :=
    (Momentum.velocityVec_smooth (k := fun _ => κ) (U := fun w : ℝ × ℝ => potential m A F w.1)
      (u := fun w => w.2) (x := z) hk hV hp' contDiffAt_const dU contDiff_snd.contDiffAt).continuousAt
  have dr : ContinuousAt (fun w : ℝ × ℝ => Momentum.radius κ (potential m A F w.1)) z :=
    (Momentum.radius_smooth (k := fun _ => κ) (U := fun w : ℝ × ℝ => potential m A F w.1)
      (x := z) hk hV contDiffAt_const dU).continuousAt
  have dl : ContinuousAt (liftMark κ m A F) z := by
    have he := dU.continuousAt.add ((ds.norm.pow 2).div_const 2)
    have hden : 0 < κ * (potential m A F z.1 + ‖speedAt κ m A F z‖ ^ 2 / 2) :=
      mul_pos hk (hV.trans_le (le_add_of_nonneg_right (by positivity)))
    exact (ContinuousAt.sqrt (continuousAt_const.div (he.const_mul κ) hden.ne')).prodMk
      (continuousAt_fst.prodMk (ds.prodMk continuousAt_const))
  exact inter_mem (continuousAt_snd.abs.eventually_lt dr hp) (dl.preimage_mem_nhds (hs.mem_nhds hz))

theorem cosine_smooth (κ m A F : ℝ) :
    ContDiff ℝ ∞ (field κ (potential m A F)) := by
  have hc : ContDiff ℝ ∞ (potential m A F) := by unfold potential; fun_prop
  have hd : ContDiff ℝ ∞ (deriv (potential m A F)) := ContDiff.deriv' (n := ∞) hc
  unfold field a H v φ
  fun_prop

theorem event_borel (hk : 0 < κ) (hm : 0 < m) (hA : 0 < A) (F N : ℝ) :
    MeasurableSet (event κ m A F N) := by
  have hf := cosine_smooth κ m A F
  have hc := (potential_C2 m A F).continuous
  have he : event κ m A F N =
      (Prod.fst ⁻¹' Ico 0 (2 * Real.pi * F)) ∩
      (⋂ j, marks κ m A F (signs κ (potential m A F) j)) ∩
      marks κ m A F (exitSide κ (potential m A F) N 1) ∩
      marks κ m A F (exitSide κ (potential m A F) N (-1)) := by
    ext z
    simp only [event,mem_ofPred_eq,global_iff hf,marks,mem_inter_iff,mem_preimage,mem_iInter]
    constructor
    · rintro ⟨hz,hp,hj,hx,hy⟩
      exact ⟨⟨⟨hz,fun j => ⟨hp,hj j⟩⟩,hp,hx⟩,hp,hy⟩
    · rintro ⟨⟨⟨hz,hj⟩,hp,hx⟩,_,hy⟩
      exact ⟨hz,hp,fun j => (hj j).2,hx,hy⟩
  rw [he]
  exact (((measurableSet_Ico.preimage measurable_fst).inter
    (MeasurableSet.iInter fun j => (open_marks hk hm hA (open_signs hf j)).measurableSet)).inter
    (open_marks hk hm hA (open_exitSide hf hc _ _)).measurableSet).inter
    (open_marks hk hm hA (open_exitSide hf hc _ _)).measurableSet

set_option maxHeartbeats 450000 in
theorem patch_subset (hk : 0 < κ) (hm : 0 < m) (hA : 0 < A) (hF : 0 < F)
    (hwide : 12 ≤ κ * F ^ 2) (hsmall : m ≤ A / (80 * κ * F ^ 2)) (hT : GoodTime κ m A T)
    (hN : Real.exp N < 1 + κ * A * T ^ 2 / 12) : patch κ m A F T ⊆ event κ m A F N := by
  intro p hp
  have hb := patch_datum hk hm hA hp
  obtain ⟨hx,hy⟩ := both_exits hk hm hA hF hwide hsmall hT hb.2.2.1 hb.2.1 hb.2.2.2.2.1 hp.2.2
  obtain ⟨y,h0,hsol,_,hs,_,_,ha,hg,hg',⟨r,hr,he⟩,⟨s,hs',he'⟩⟩ := global_of_outward hT.1 hx hy
  have hgain := mul_lt_mul_of_pos_left hN hb.2.2.1
  refine ⟨⟨(show 0 < p.1 from hp.2.2.1).le,hp.1⟩,hp.2.1,y,h0,hsol,hs,
    ⟨T,hT.1,r,hr,?_,?_,?_⟩,⟨T,hT.1,s,hs',?_,?_,?_⟩⟩
  · intro q hq
    rw [one_mul] at hq
    exact ha q (uIcc_subset_Icc ⟨neg_nonpos.mpr hT.1.le,hT.1.le⟩
      ⟨(neg_nonpos.mpr hT.1.le).trans hT.1.le,le_rfl⟩ hq)
  · rw [h0,one_mul]; exact hgain.trans_le hg
  · rw [one_mul]; exact he
  · intro q hq
    rw [neg_one_mul] at hq
    exact ha q (uIcc_subset_Icc ⟨neg_nonpos.mpr hT.1.le,hT.1.le⟩
      ⟨le_rfl,(neg_nonpos.mpr hT.1.le).trans hT.1.le⟩ hq)
  · rw [h0,neg_one_mul]; exact hgain.trans_le hg'
  · rw [neg_one_mul]; exact he'


theorem event_positive (hk : 0 < κ) (hm : 0 < m) (hA : 0 < A) (hF : 0 < F)
    (hwide : 12 ≤ κ * F ^ 2) (hsmall : m ≤ A / (80 * κ * F ^ 2)) (N : ℝ) :
    0 < Law.law (Law.period (2 * Real.pi * F))
      (fun q => Momentum.radius κ (potential m A F q)) (2 * Real.pi ^ 2)
      (event κ m A F N) := by
  obtain ⟨T,_,ht,hN⟩ := choose_time hk hm hA N
  exact (patch_positive hk hm hA hF ht.1).trans_le
    (MeasureTheory.measure_mono (patch_subset hk hm hA hF hwide hsmall ht hN))

theorem event_datum (hk : 0 < κ) (hm : 0 < m) (hA : 0 < A)
    {z : ℝ × ℝ} (hz : z ∈ event κ m A F N) :
    Datum κ (potential m A F) z (liftMark κ m A F z) := by
  have hV := hm.trans_le (potential_floor hA.le F z.1)
  have hp : ‖z.2‖ < Momentum.radius κ (potential m A F z.1) := by
    rw [Real.norm_eq_abs]
    exact hz.2.1
  have hv := Momentum.velocityVec_mem hk hV hp
  have hP := Momentum.momentumVec_velocityVec hk hV hp
  rw [Momentum.momentumVec_eq hk hV, smul_eq_mul] at hP
  have hc := Momentum.scale_constraint hk hV ‖speedAt κ m A F z‖
  refine ⟨rfl,rfl,Momentum.scale_pos hk hV _,?_,?_,hP⟩
  · rw [Real.norm_eq_abs, sq_abs] at hv
    exact hv
  · change (Momentum.scale κ (potential m A F z.1) ‖speedAt κ m A F z‖) ^ 2 *
      (κ * (potential m A F z.1 + speedAt κ m A F z ^ 2 / 2) / 3 - (0 : ℝ) ^ 2) = 1
    unfold Momentum.rho at hc
    rw [Real.norm_eq_abs, sq_abs] at hc
    rw [Real.norm_eq_abs]
    linarith only [hc]

private theorem ray_lower (hV : Differentiable ℝ V) {y : ℝ → State}
    (hy : ∀ t, Matching.Solves κ V y t)
    (hc : curvature κ V (y 0) = 1) (ha : 0 < a (y 0)) (hh : ∀ t > 0, 0 < H (y t)) :
    ∀ t ≥ 0, a (y 0) ≤ a (y t) :=
  outward_lower (fun _ _ => Eventually.of_forall hy)
    (fun _ ht => scale_positive hV ht (fun r _ => hy r) hc ha) hh

theorem event_complete (hk : 0 < κ) (hm : 0 < m) (hA : 0 < A)
    {z : ℝ × ℝ} (hz : z ∈ event κ m A F N) :
    ∃ y : ℝ → State, Datum κ (potential m A F) z (y 0) ∧
      (∀ t, Matching.Solves κ (potential m A F) y t) ∧
      (∀ t, a (y 0) ≤ a (y t) ∧ curvature κ (potential m A F) (y t) = 1) ∧
      (∀ t > 0, 0 < H (y t) ∧ H (y (-t)) < 0) ∧
      ExitAt (potential m A F) N 1 y ∧ ExitAt (potential m A F) N (-1) y ∧
      Geodesics.Complete (a ∘ y) (H ∘ y) := by
  obtain ⟨y,hb,hy,hh,hp,hn⟩ := hz.2.2
  have hd : Datum κ (potential m A F) z (y 0) := by rw [hb]; exact event_datum hk hm hA hz
  have ha := hd.2.2.1
  have hc := hd.2.2.2.2.1
  have hV := (potential_C2 m A F).differentiable (by norm_num)
  have hlo : ∀ t, a (y 0) ≤ a (y t) := by
    intro t
    rcases le_total 0 t with ht|ht
    · exact ray_lower hV hy hc ha (fun r hr => (hh r hr).1) t ht
    let w := fun s => reverseDatum (y (-s))
    have hw : ∀ s, Matching.Solves κ (potential m A F) w s := fun s => (hy (-s)).reflected
    have hc' : curvature κ (potential m A F) (w 0) = 1 := by
      simpa [w,reverseDatum,curvature,rho,a,φ,v,H] using hc
    have ha' : 0 < a (w 0) := by simpa [w,reverseDatum,a] using ha
    have hl := ray_lower hV hw hc' ha' (fun r hr => neg_pos.mpr (hh r hr).2) (-t)
      (neg_nonneg.mpr ht)
    simpa [w,reverseDatum,a] using hl
  refine ⟨y,hd,hy,?_,hh,hp,hn,(geodesic_background (potential_C2 m A F) hy ha hlo).complete⟩
  exact fun t => ⟨hlo t,constraint convex_univ hV (fun r _ => hy r) (mem_univ 0) (mem_univ t) hc⟩

end PC6472.Events
