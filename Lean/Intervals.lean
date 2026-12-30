import Events

/-!
# Strict deceleration on a later interval

Times on either side are measured outwards from the mark. With direction
σ equal to 1 or −1, the outward scale derivative is σ times its cosmic
time derivative. The second derivative has the same sign on both clocks.
-/

noncomputable section
open Set Filter Topology
namespace PC6472.Events
open Matching Boundary

variable {κ m A F N σ : ℝ} {V : ℝ → ℝ} {y : ℝ → State}

def ExitInterval (V : ℝ → ℝ) (N σ : ℝ) (y : ℝ → State) : Prop :=
  (∀ s > 0, 0 < σ * deriv (a ∘ y) (σ*s)) ∧
  ∃ t > (0:ℝ),
    (∀ q ∈ uIcc 0 (σ*t), v (y q) ^ 2 < V (φ (y q)) ∧ 0 < deriv (deriv (a ∘ y)) q) ∧
    a (y 0) * Real.exp N < a (y (σ*t)) ∧
    ∃ l > t, ∃ r > l, ∀ s ∈ Ioo l r,
      V (φ (y (σ*s))) < v (y (σ*s)) ^ 2 ∧ deriv (deriv (a ∘ y)) (σ*s) < 0

theorem ExitAt.interval (h : ExitAt V N σ y) (hk : 0 < κ) (hc : Continuous V)
    (hy : ∀ t, Solves κ V y t) (ha : ∀ t, 0 < a (y t))
    (hh : ∀ s > 0, 0 < σ * H (y (σ*s))) : ExitInterval V N σ y := by
  obtain ⟨t,ht,u,hu,hi,hg,hd⟩ := h
  have hd₂ : ∀ q, deriv (deriv (a ∘ y)) q =
      a (y q) * κ * (V (φ (y q)) - v (y q) ^ 2) / 3 := by
    rw [show deriv (a ∘ y) = fun q => a (y q) * H (y q) from
      funext fun q => (hy q).scale.deriv]
    exact fun q => (accel (hy q)).deriv
  refine ⟨?_,t,ht,?_,hg,?_⟩
  · intro s hs
    rw [(hy (σ*s)).scale.deriv,mul_left_comm]
    exact mul_pos (ha _) (hh s hs)
  · intro q hq
    refine ⟨hi q hq,?_⟩
    rw [hd₂]
    exact div_pos (mul_pos (mul_pos (ha q) hk) (sub_pos.mpr (hi q hq))) (by norm_num)
  · have hy' : Continuous y := continuous_iff_continuousAt.mpr fun q =>
      (show HasDerivAt y _ q from hy q).continuousAt
    have h₁ : Continuous (fun s => V (φ (y (σ*s)))) := by unfold φ; fun_prop
    have h₂ : Continuous (fun s => v (y (σ*s)) ^ 2) := by unfold v; fun_prop
    have hn : ∀ᶠ s in 𝓝 u, V (φ (y (σ*s))) < v (y (σ*s)) ^ 2 :=
      h₁.continuousAt.eventually_lt h₂.continuousAt hd
    obtain ⟨b,r,⟨hb,hr⟩,hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp hn
    obtain ⟨l,hl,hl'⟩ := exists_between (max_lt hu hb)
    refine ⟨l,(le_max_left _ _).trans_lt hl,r,hl'.trans hr,?_⟩
    intro s hsr
    have hs' : V (φ (y (σ*s))) < v (y (σ*s)) ^ 2 :=
      hs ⟨((le_max_right _ _).trans_lt hl).trans hsr.1,hsr.2⟩
    refine ⟨hs',?_⟩
    rw [hd₂]
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (mul_pos (ha _) hk)
      (sub_neg.mpr hs')) (by norm_num)

/-- The unique full history belonging to a mark in the event has a
nonempty open interval of deceleration on each outward branch. -/
theorem event_intervals (hk : 0 < κ) (hm : 0 < m) (hA : 0 < A)
    {z : ℝ × ℝ} (hz : z ∈ event κ m A F N) :
    ∃! y : ℝ → State, Datum κ (potential m A F) z (y 0) ∧
      (∀ t, Solves κ (potential m A F) y t) ∧
      (∀ t, a (y 0) ≤ a (y t) ∧ curvature κ (potential m A F) (y t) = 1) ∧
      (∀ t > 0, 0 < H (y t) ∧ H (y (-t)) < 0) ∧
      ExitInterval (potential m A F) N 1 y ∧ ExitInterval (potential m A F) N (-1) y ∧
      Geodesics.Complete (a ∘ y) (H ∘ y) := by
  obtain ⟨y,hd,hy,hc,hh,hp,hn,hg⟩ := event_complete hk hm hA hz
  have ha : ∀ t, 0 < a (y t) := fun t => hd.2.2.1.trans_le (hc t).1
  have hv := potential_C2 m A F
  refine ⟨y,⟨hd,hy,hc,hh,hp.interval hk hv.continuous hy ha ?_,
    hn.interval hk hv.continuous hy ha ?_,hg⟩,?_⟩
  · intro s hs
    simpa using (hh s hs).1
  · intro s hs
    simpa using (hh s hs).2
  · rintro w ⟨hw,hs,_⟩
    have hV : ∀ q, 0 < potential m A F q := fun q => hm.trans_le (potential_floor hA.le F q)
    have he := (recover hk hV (z := z) (Law.mem_strip.mpr hz.2.1)).unique hw hd
    funext t
    exact Autonomous.interval_unique (field_C1 κ hv) isPreconnected_univ
      (fun _ _ => Eventually.of_forall hs) (fun _ _ => Eventually.of_forall hy)
      (mem_univ 0) (mem_univ t) he

end PC6472.Events
