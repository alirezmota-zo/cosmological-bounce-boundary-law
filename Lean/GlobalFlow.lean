import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Continuation for a continuously differentiable autonomous system

This generalises the finite-step construction of Continuation to a real
Banach space. The application is the ambient geodesic system. Only the
states attained by solutions from a given initial point must stay in a
common compact set on each finite horizon.
-/

noncomputable section
namespace PC6472.Autonomous
open Set Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {V : E → E} {x y : ℝ → E} {s : Set ℝ} {t u : ℝ}

def Solves (V : E → E) (x : ℝ → E) (t : ℝ) : Prop := HasDerivAt x (V (x t)) t

def Germ (V : E → E) (x : ℝ → E) (t : ℝ) : Prop :=
  ∀ᶠ z in 𝓝 t, Solves V x z

theorem Germ.at_point (h : Germ V x t) : Solves V x t :=
  Filter.Eventually.self_of_nhds h

theorem Germ.congr (h : Germ V x t) (he : y =ᶠ[𝓝 t] x) : Germ V y t := by
  unfold Germ at *
  filter_upwards [h, eventually_eventually_nhds.mpr he] with z hz hez
  have he' : y =ᶠ[𝓝 z] x := hez
  unfold Solves at *
  rw [he'.eq_of_nhds]
  exact hz.congr_of_eventuallyEq he'

/-- Equality of germs, for the prescribed vector field. -/
theorem local_uniqueness (hV : ContDiff ℝ 1 V)
    (hx : ∀ᶠ u in 𝓝 t, Solves V x u) (hy : ∀ᶠ u in 𝓝 t, Solves V y u)
    (he : x t = y t) : x =ᶠ[𝓝 t] y := by
  obtain ⟨K, D, hD, hL⟩ := hV.locallyLipschitz (x t)
  have hxt : HasDerivAt x (V (x t)) t := hx.self_of_nhds
  have hyt : HasDerivAt y (V (y t)) t := hy.self_of_nhds
  exact ODE_solution_unique_of_eventually (v := fun _ => V) (s := fun _ => D)
    (Eventually.of_forall fun _ => hL)
    (hx.and (hxt.continuousAt.preimage_mem_nhds hD))
    (hy.and (hyt.continuousAt.preimage_mem_nhds (he ▸ hD))) he

variable [CompleteSpace E]

/-- On a compact set of initial data one can take the same positive step. -/
theorem common_step (hV : ContDiff ℝ 1 V) {D : Set E} (hD : IsCompact D) :
    ∃ d > (0 : ℝ), ∀ b ∈ D, ∀ t : ℝ, ∃ x : ℝ → E, x t = b ∧
      ∀ z ∈ Icc t (t + d), Germ V x z := by
  refine hD.induction_on ?_ ?_ ?_ ?_
  · exact ⟨1, one_pos, fun b hb => False.elim (notMem_empty b hb)⟩
  · rintro S T hST ⟨d, hd, h⟩
    exact ⟨d, hd, fun b hb => h b (hST hb)⟩
  · rintro S T ⟨d, hd, h⟩ ⟨e, he, k⟩
    refine ⟨min d e, lt_min hd he, ?_⟩
    intro b hb t
    rcases hb with hb | hb
    · obtain ⟨x, hxt, hx⟩ := h b hb t
      exact ⟨x, hxt, fun z hz => hx z ⟨hz.1,
        hz.2.trans (add_le_add_right (min_le_left d e) t)⟩⟩
    · obtain ⟨x, hxt, hx⟩ := k b hb t
      exact ⟨x, hxt, fun z hz => hx z ⟨hz.1,
        hz.2.trans (add_le_add_right (min_le_right d e) t)⟩⟩
  · intro b _
    obtain ⟨r, hr, ε, hε, hloc⟩ := (hV.contDiffAt (x := b)).exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt 0
    refine ⟨Metric.closedBall b r, mem_nhdsWithin_of_mem_nhds
      (Metric.closedBall_mem_nhds _ hr), ε / 2, by positivity, ?_⟩
    intro b' hb' t
    obtain ⟨x, hx, hd⟩ := hloc b' hb'
    refine ⟨fun z => x (z - t), by simpa using hx, ?_⟩
    intro z hz
    have hint : z ∈ Ioo (t - ε) (t + ε) := by
      constructor <;> linarith [hz.1, hz.2]
    unfold Germ
    filter_upwards [isOpen_Ioo.mem_nhds hint] with w hw
    have hu : w - t ∈ Ioo (0 - ε) (0 + ε) := by
      constructor <;> linarith [hw.1, hw.2]
    have h := (hd (w - t) hu).scomp w ((hasDerivAt_id' w).sub_const t)
    exact h.congr_deriv (one_smul ℝ _)

omit [CompleteSpace E] in
/-- On a connected interval propagate equality of solution germs. -/
theorem interval_unique (hV : ContDiff ℝ 1 V) (hs : IsPreconnected s)
    (hx : ∀ z ∈ s, Germ V x z) (hy : ∀ z ∈ s, Germ V y z)
    (ht : t ∈ s) (hu : u ∈ s) (he : x t = y t) : x u = y u := by
  refine (hs.induction₂ (fun w z => (x w = y w ↔ x z = y z)) ?_
    (fun _ _ _ _ _ _ h₁ h₂ => h₁.trans h₂) (fun _ _ _ _ h => h.symm) ht hu).mp he
  intro z hz
  by_cases h : x z = y z
  · filter_upwards [(local_uniqueness hV (hx z hz) (hy z hz) h).filter_mono
      nhdsWithin_le_nhds] with w hw using iff_of_true h hw
  · have hcx : HasDerivAt x (V (x z)) z := (hx z hz).at_point
    have hcy : HasDerivAt y (V (y z)) z := (hy z hz).at_point
    have hne := (hcx.continuousAt.sub hcy.continuousAt).eventually_ne
      (show x z - y z ≠ 0 from sub_ne_zero.mpr h)
    filter_upwards [hne.filter_mono nhdsWithin_le_nhds] with w hw
    exact iff_of_false h (sub_ne_zero.mp hw)

private def ExtendsTo (V : E → E) (b : E) (t u : ℝ) : Prop :=
  ∃ x : ℝ → E, x t = b ∧ ∀ z ∈ Icc t u, Germ V x z

omit [CompleteSpace E] in
private theorem paste {r : ℝ} (hV : ContDiff ℝ 1 V) (htu : t ≤ u) (hur : u ≤ r)
    (hx : ∀ z ∈ Icc t u, Germ V x z) (hy : ∀ z ∈ Icc u r, Germ V y z)
    (he : x u = y u) : ExtendsTo V (x t) t r := by
  let f := fun z => if z ≤ u then x z else y z
  refine ⟨f, ite_eq_left htu, ?_⟩
  intro z hz
  rcases lt_trichotomy z u with h | h | h
  · apply (hx z ⟨hz.1, h.le⟩).congr
    filter_upwards [eventually_lt_nhds h] with w hw using ite_eq_left hw.le
  · subst z
    have hx' := hx u (right_mem_Icc.mpr htu)
    have hy' := hy u (left_mem_Icc.mpr hur)
    apply hx'.congr
    filter_upwards [local_uniqueness hV hx' hy' he] with w hw
    simp [f, hw]
  · apply (hy z ⟨h.le, hz.2⟩).congr
    filter_upwards [eventually_gt_nhds h] with w hw using ite_eq_right hw.not_ge

/-- A priori compactness on every bounded time horizon gives a future solution. -/
theorem continuation (hV : ContDiff ℝ 1 V) (b : E) (t : ℝ)
    (hap : ∀ T ≥ t, ∃ D : Set E, IsCompact D ∧
      ∀ u ∈ Icc t T, ∀ x : ℝ → E, x t = b →
        (∀ z ∈ Icc t u, Solves V x z) → x u ∈ D) :
    ∃ x : ℝ → E, x t = b ∧ ∀ z ∈ Ici t, Germ V x z := by
  have hfinite : ∀ T ≥ t, ExtendsTo V b t T := by
    intro T hT
    obtain ⟨D, hD, hb⟩ := hap T hT
    obtain ⟨d, hd, hstep⟩ := common_step hV hD
    have hi : ∀ n : ℕ, ExtendsTo V b t (min (t + n * d) T) := by
      intro n
      induction n with
      | zero =>
        obtain ⟨x, hx, ε, hε, hsol⟩ := (hV.contDiffAt (x := b)).exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ t
        refine ⟨x, hx, ?_⟩
        simp only [Nat.cast_zero, zero_mul, add_zero, min_eq_left hT, Icc_self, mem_singleton_iff]
        intro z hz
        subst z
        exact mem_of_superset (Ioo_mem_nhds (by linarith : t - ε < t)
          (by linarith : t < t + ε)) (fun w hw => hsol w hw)
      | succ n ih =>
        obtain ⟨x, hx, hxg⟩ := ih
        let u := min (t + n * d) T
        let r := min (t + (n.succ : ℝ) * d) T
        have htu : t ≤ u := le_min (le_add_of_nonneg_right (by positivity)) hT
        have hut : u ≤ T := min_le_right _ _
        have hur : u ≤ r := by
          unfold u r
          rw [Nat.cast_succ]
          exact min_le_min (by nlinarith) le_rfl
        have hru : r ≤ u + d := by
          unfold u r
          rw [Nat.cast_succ]
          rcases le_total (t + n * d) T with h | h
          · rw [min_eq_left h]
            exact min_le_of_left_le (by linarith)
          · rw [min_eq_right h]
            exact (min_le_right _ _).trans (le_add_of_nonneg_right hd.le)
        have hmem := hb u ⟨htu, hut⟩ x hx (fun z hz => (hxg z hz).at_point)
        obtain ⟨y, hy, hyg⟩ := hstep _ hmem u
        rw [← hx]
        exact paste hV htu hur hxg (fun z hz => hyg z ⟨hz.1, hz.2.trans hru⟩) hy.symm
    obtain ⟨n, hn⟩ := exists_nat_ge ((T - t) / d)
    have ht : T ≤ t + n * d := by linarith [(div_le_iff₀ hd).mp hn]
    simpa only [min_eq_right ht] using hi n
  have hall : ∀ r : ℝ, ∃ x : ℝ → E, x t = b ∧
      ∀ z ∈ Icc t (max t r + 1), Germ V x z := fun r =>
    hfinite _ ((le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one))
  choose y hy hgy using hall
  let f := fun z => if z < t then y t z else y z z
  refine ⟨f, by simpa [f] using hy t, ?_⟩
  intro z hz
  have hz' : t ≤ z := hz
  have hzt : z < max t z + 1 := by linarith [le_max_right t z]
  apply (hgy z z ⟨hz', hzt.le⟩).congr
  have hside : ∀ᶠ w in 𝓝 z, w < t → z = t := by
    rcases hz'.eq_or_lt with h | h
    · exact Eventually.of_forall fun _ _ => h.symm
    · filter_upwards [eventually_gt_nhds h] with w hw h' using False.elim (h'.not_ge hw.le)
  filter_upwards [eventually_lt_nhds hzt, hside] with w hw hside'
  by_cases h : w < t
  · simp [f, h, hside' h]
  · have htw := le_of_not_gt h
    have hw' : w ≤ max t w + 1 := by linarith [le_max_right t w]
    rw [show f w = y w w from ite_eq_right h]
    exact interval_unique hV isPreconnected_Icc
      (fun r hr => hgy w r ⟨hr.1, hr.2.trans hw'⟩)
      (fun r hr => hgy z r ⟨hr.1, hr.2.trans hw.le⟩)
      (left_mem_Icc.mpr htw) (right_mem_Icc.mpr htw) ((hy w).trans (hy z).symm)

end PC6472.Autonomous
