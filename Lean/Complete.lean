import Positive
import BGV

/-! # A single two-sided solution on the positive-probability patch -/
noncomputable section
namespace PC6472.Matching
open Set Filter Topology

variable {κ m A F T : ℝ} {V : ℝ → ℝ} {x y : ℝ → State}

theorem reflected_germ {t : ℝ} (h : Germ κ V y (-t)) :
    Germ κ V (fun z => reverseDatum (y (-z))) t := by
  have hc : ContinuousAt (fun z : ℝ => -z) t := continuousAt_id.neg
  exact (hc.tendsto.eventually h).mono (fun _ h' => h'.reflected)

theorem join_rays (hV : ContDiff ℝ 2 V)
    (hx : ∀ t ∈ Ici 0, Germ κ V x t) (hy : ∀ t ∈ Ici 0, Germ κ V y t)
    (he : x 0 = reverseDatum (y 0)) :
    ∃ z : ℝ → State, (∀ t, Solves κ V z t) ∧
      (∀ t ≥ 0, z t = x t) ∧ (∀ t ≥ 0, z (-t) = reverseDatum (y t)) := by
  let r := fun t => reverseDatum (y (-t))
  let z := fun t => if 0 ≤ t then x t else r t
  have hr : ∀ t ≤ 0, Germ κ V r t := fun t ht => reflected_germ (hy _ (neg_nonneg.mpr ht))
  have h0 : x 0 = r 0 := by simpa [r] using he
  refine ⟨z, ?_, fun t ht => ite_eq_left ht, ?_⟩
  · intro t
    rcases lt_trichotomy t 0 with h | h | h
    · apply Germ.at_point
      apply (hr t h.le).congr
      filter_upwards [eventually_lt_nhds h] with u hu using ite_eq_right hu.not_ge
    · subst t
      apply Germ.at_point
      have hg := hx 0 (mem_Ici.mpr le_rfl)
      apply hg.congr
      filter_upwards [local_uniqueness hV hg (hr 0 le_rfl) h0] with u hu
      simp [z,hu]
    · apply Germ.at_point
      apply (hx t h.le).congr
      filter_upwards [eventually_gt_nhds h] with u hu using ite_eq_left hu.le
  · intro t ht
    rcases ht.eq_or_lt with h | h
    · subst t; simp [z,he]
    · simp [z,r,h.not_ge]

theorem outward_lower {z : ℝ → State}
    (hg : ∀ t ∈ Ici 0, Germ κ V z t) (ha : ∀ t ∈ Ici 0, 0 < a (z t))
    (hH : ∀ t > 0, 0 < H (z t)) (t : ℝ) (ht : 0 ≤ t) : a (z 0) ≤ a (z t) := by
  have hmon : MonotoneOn (a ∘ z) (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
    · exact fun w h => (hg w h).at_point.scale.continuousAt.continuousWithinAt
    · exact fun w h =>
        (hg w (interior_subset h)).at_point.scale.differentiableAt.differentiableWithinAt
    · intro w h
      have h' := interior_subset h
      rw [(hg w h').at_point.scale.deriv]
      rw [interior_Ici] at h
      exact (mul_pos (ha w h') (hH w h)).le
  exact hmon (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) ht

def LongHistory (κ m A F T : ℝ) (b : State) (z : ℝ → State) : Prop :=
  z 0 = b ∧ (∀ t, Solves κ (potential m A F) z t) ∧
  (∀ t, a b ≤ a (z t) ∧ curvature κ (potential m A F) (z t) = 1) ∧
  (∀ t > 0, 0 < H (z t) ∧ H (z (-t)) < 0) ∧
  Tendsto (a ∘ z) atTop atTop ∧ Tendsto (a ∘ z) atBot atTop ∧
  (∀ t ∈ Icc (-T) T, v (z t) ^ 2 < potential m A F (φ (z t))) ∧
  (a b * (1 + κ * A * T ^ 2 / 12) ≤ a (z T)) ∧
  (a b * (1 + κ * A * T ^ 2 / 12) ≤ a (z (-T))) ∧
  (∃ r > T, potential m A F (φ (z r)) < v (z r) ^ 2) ∧
  (∃ r > T, potential m A F (φ (z (-r))) < v (z (-r)) ^ 2)

theorem global_of_outward {b : State} (ht : 0 < T) (h : Outward κ m A F T b)
    (h' : Outward κ m A F T (reverseDatum b)) :
    ∃ z : ℝ → State, LongHistory κ m A F T b z := by
  obtain ⟨x,hx,hgx,hcx,hHx,hlx,hax,htx,rx,hrx,_,_,hex⟩ := h
  obtain ⟨y,hy,hgy,hcy,hHy,hly,hay,hty,ry,hry,_,_,hey⟩ := h'
  have he : x 0 = reverseDatum (y 0) := by
    rw [hx,hy]; simp [reverseDatum,a,H,v,φ]
  obtain ⟨z,hz,hf,hb⟩ := join_rays (potential_C2 m A F) hgx hgy he
  refine ⟨z,(hf 0 le_rfl).trans hx,hz,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro t
    rcases le_total 0 t with h | h
    · rw [hf t h]
      have hlo := outward_lower hgx (fun u hu => (hcx u hu).1) hHx t h
      rw [hx] at hlo
      exact ⟨hlo,(hcx t h).2⟩
    · have hb' := hb (-t) (neg_nonneg.mpr h)
      rw [neg_neg] at hb'
      rw [hb']
      have hlo := outward_lower hgy (fun u hu => (hcy u hu).1) hHy (-t) (neg_nonneg.mpr h)
      rw [hy] at hlo
      refine ⟨hlo,?_⟩
      simpa [reverseDatum,curvature,rho,a,φ,v,H] using (hcy (-t) (neg_nonneg.mpr h)).2
  · intro t h
    rw [hf t h.le,hb t h.le]
    exact ⟨hHx t h,neg_neg_of_pos (hHy t h)⟩
  · apply hlx.congr'
    filter_upwards [eventually_ge_atTop 0] with t h using congrArg a (hf t h).symm
  · apply (hly.comp tendsto_neg_atBot_atTop).congr'
    filter_upwards [eventually_le_atBot (0 : ℝ)] with t h
    have hb' := hb (-t) (neg_nonneg.mpr h)
    rw [neg_neg] at hb'
    change a (y (-t)) = a (z t)
    rw [hb']
    rfl
  · intro t h
    rcases le_total 0 t with ht' | ht'
    · rw [hf t ht']; exact hax t ⟨ht',h.2⟩
    · have hb' := hb (-t) (neg_nonneg.mpr ht')
      rw [neg_neg] at hb'
      rw [hb']
      simpa [reverseDatum,v,φ] using hay (-t) ⟨neg_nonneg.mpr ht',neg_le.mp h.1⟩
  · rw [hf T ht.le]; exact htx
  · rw [hb T ht.le]; exact hty
  · exact ⟨rx,hrx,by rw [hf rx (ht.trans hrx).le]; exact hex⟩
  · refine ⟨ry,hry,?_⟩
    rw [hb ry (ht.trans hry).le]
    simpa [reverseDatum,v,φ] using hey

end PC6472.Matching

namespace PC6472.Boundary
open Matching Set Filter

/-- The parameter lengths here are precisely those of the reduced
null and non-comoving timelike equations in BGV. -/
theorem complete_patch {κ m A F : ℝ} (hk : 0 < κ) (hm : 0 < m) (hA : 0 < A) (hF : 0 < F)
    (hwide : 12 ≤ κ * F ^ 2) (hsmall : m ≤ A / (80 * κ * F ^ 2)) (N : ℝ) :
    ∃ T > (1 : ℝ), Real.exp N < 1 + κ * A * T ^ 2 / 12 ∧
      IsOpen (patch κ m A F T) ∧
      0 < Law.law (Law.period (2 * Real.pi * F))
        (fun q => Momentum.radius κ (potential m A F q)) (2 * Real.pi ^ 2)
        (patch κ m A F T) ∧
      ∀ p ∈ patch κ m A F T, ∃ (b : State) (z : ℝ → State),
        Datum κ (potential m A F) p b ∧ LongHistory κ m A F T b z ∧
        ∀ (g : BGV.Kind) (k : ℝ), 0 < k → ∀ t : ℝ,
          Tendsto (fun u => BGV.elapsed g k (a ∘ z) u t) atBot atTop ∧
          Tendsto (fun u => BGV.elapsed g k (a ∘ z) t u) atTop atTop := by
  obtain ⟨T,ht,hN,ho,hp,hsol⟩ := positive_exits hk hm hA hF hwide hsmall N
  refine ⟨T,ht,hN,ho,hp,?_⟩
  intro p h
  obtain ⟨b,hb,hx,hy⟩ := hsol p h
  obtain ⟨z,hz⟩ := global_of_outward (zero_lt_one.trans ht) hx hy
  refine ⟨b,z,hb,hz,?_⟩
  intro g k hk' t
  have ha : Continuous (a ∘ z) :=
    continuous_iff_continuousAt.mpr (fun w => (hz.2.1 w).scale.continuousAt)
  have hlo : ∀ u, a b ≤ (a ∘ z) u := fun u => (hz.2.2.1 u).1
  exact ⟨BGV.past_length g hk' hb.2.2.1 ha hlo t,
    BGV.future_length g hk' hb.2.2.1 ha hlo t⟩

end PC6472.Boundary
