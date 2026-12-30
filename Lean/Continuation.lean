import Matching

/-!
# Future continuation for one real scalar

Uniform local existence on a compact set, a finite-step construction and
compatibility on overlaps give a solution on the whole future ray.
-/

noncomputable section
namespace PC6472.Matching
open Set Filter Topology
variable {κ : ℝ} {V : ℝ → ℝ} {x y : ℝ → State} {s : Set ℝ} {t u : ℝ}

def Germ (κ : ℝ) (V : ℝ → ℝ) (x : ℝ → State) (t : ℝ) : Prop :=
  ∀ᶠ z in 𝓝 t, Solves κ V x z

theorem Germ.at_point (h : Germ κ V x t) : Solves κ V x t :=
  Filter.Eventually.self_of_nhds h

theorem Germ.congr (h : Germ κ V x t) (he : y =ᶠ[𝓝 t] x) : Germ κ V y t := by
  unfold Germ at *
  filter_upwards [h, eventually_eventually_nhds.mpr he] with z hz hez
  have he' : y =ᶠ[𝓝 z] x := hez
  unfold Solves at *
  rw [he'.eq_of_nhds]
  exact hz.congr_of_eventuallyEq he'

/-- On a compact set of initial data one can take the same positive step. -/
theorem common_step (κ : ℝ) (hV : ContDiff ℝ 2 V) {D : Set State} (hD : IsCompact D) :
    ∃ d > (0 : ℝ), ∀ b ∈ D, ∀ t : ℝ, ∃ x : ℝ → State, x t = b ∧
      ∀ z ∈ Icc t (t + d), Germ κ V x z := by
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
    obtain ⟨r, hr, ε, hε, hloc⟩ := ((field_C1 κ hV).contDiffAt (x := b)).exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt 0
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

/-- On a connected interval propagate equality of solution germs. -/
theorem interval_unique (hV : ContDiff ℝ 2 V) (hs : IsPreconnected s)
    (hx : ∀ z ∈ s, Germ κ V x z) (hy : ∀ z ∈ s, Germ κ V y z)
    (ht : t ∈ s) (hu : u ∈ s) (he : x t = y t) : x u = y u := by
  refine (hs.induction₂ (fun w z => (x w = y w ↔ x z = y z)) ?_
    (fun _ _ _ _ _ _ h₁ h₂ => h₁.trans h₂) (fun _ _ _ _ h => h.symm) ht hu).mp he
  intro z hz
  by_cases h : x z = y z
  · filter_upwards [(local_uniqueness hV (hx z hz) (hy z hz) h).filter_mono
      nhdsWithin_le_nhds] with w hw using iff_of_true h hw
  · have hcx : HasDerivAt x (field κ V (x z)) z := (hx z hz).at_point
    have hcy : HasDerivAt y (field κ V (y z)) z := (hy z hz).at_point
    have hne := (hcx.continuousAt.sub hcy.continuousAt).eventually_ne
      (show x z - y z ≠ 0 from sub_ne_zero.mpr h)
    filter_upwards [hne.filter_mono nhdsWithin_le_nhds] with w hw
    exact iff_of_false h (sub_ne_zero.mp hw)

private def ExtendsTo (κ : ℝ) (V : ℝ → ℝ) (b : State) (t u : ℝ) : Prop :=
  ∃ x : ℝ → State, x t = b ∧ ∀ z ∈ Icc t u, Germ κ V x z

private theorem paste {r : ℝ} (hV : ContDiff ℝ 2 V) (htu : t ≤ u) (hur : u ≤ r)
    (hx : ∀ z ∈ Icc t u, Germ κ V x z) (hy : ∀ z ∈ Icc u r, Germ κ V y z)
    (he : x u = y u) : ExtendsTo κ V (x t) t r := by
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
theorem continuation (hV : ContDiff ℝ 2 V) (b : State) (t : ℝ)
    (hap : ∀ T ≥ t, ∃ D : Set State, IsCompact D ∧
      ∀ u ∈ Icc t T, ∀ x : ℝ → State, x t = b →
        (∀ z ∈ Icc t u, Solves κ V x z) → x u ∈ D) :
    ∃ x : ℝ → State, x t = b ∧ ∀ z ∈ Ici t, Germ κ V x z := by
  have hfinite : ∀ T ≥ t, ExtendsTo κ V b t T := by
    intro T hT
    obtain ⟨D, hD, hb⟩ := hap T hT
    obtain ⟨d, hd, hstep⟩ := common_step κ hV hD
    have hi : ∀ n : ℕ, ExtendsTo κ V b t (min (t + n * d) T) := by
      intro n
      induction n with
      | zero =>
        obtain ⟨x, hx, ε, hε, hsol⟩ := local_existence κ hV b t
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
  have hall : ∀ r : ℝ, ∃ x : ℝ → State, x t = b ∧
      ∀ z ∈ Icc t (max t r + 1), Germ κ V x z := fun r =>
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

/-- An upper bound on H controls a over a finite time interval. -/
theorem scale_upper {B : ℝ} (htu : t ≤ u) (hx : ∀ z ∈ Icc t u, Solves κ V x z)
    (ha : ∀ z ∈ Icc t u, 0 ≤ a (x z)) (hB : ∀ z ∈ Icc t u, H (x z) ≤ B) :
    a (x u) ≤ a (x t) * Real.exp (B * (u - t)) := by
  let W := fun z => a (x z) * Real.exp (-(B * (z - t)))
  have hd : ∀ z ∈ Icc t u, HasDerivAt W
      (a (x z) * Real.exp (-(B * (z - t))) * (H (x z) - B)) z := by
    intro z hz
    apply ((hx z hz).scale.fun_mul
      ((((hasDerivAt_id' z).sub_const t).const_mul B).fun_neg.exp)).congr_deriv
    simp only [Function.comp_apply]
    ring
  have hanti : AntitoneOn W (Icc t u) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    · exact fun z hz => (hd z hz).continuousAt.continuousWithinAt
    · exact fun z hz => (hd z (interior_subset hz)).differentiableAt.differentiableWithinAt
    · intro z hz
      have hi := interior_subset hz
      rw [(hd z hi).deriv]
      exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (ha _ hi) (Real.exp_pos _).le)
        (sub_nonpos.mpr (hB _ hi))
  have h := hanti (left_mem_Icc.mpr htu) (right_mem_Icc.mpr htu) htu
  simpa [W, Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _)] using h

/-- Bounds for the lifted coordinate depend on elapsed time. -/
theorem angle_bounds {C : ℝ} (htu : t ≤ u) (hx : ∀ z ∈ Icc t u, Solves κ V x z)
    (hv : ∀ z ∈ Icc t u, |v (x z)| ≤ C) :
    φ (x t) - C * (u - t) ≤ φ (x u) ∧ φ (x u) ≤ φ (x t) + C * (u - t) := by
  have hcon : ContinuousOn (φ ∘ x) (Icc t u) :=
    fun z hz => (hx z hz).angle.continuousAt.continuousWithinAt
  have hd : DifferentiableOn ℝ (φ ∘ x) (interior (Icc t u)) :=
    fun z hz => (hx z (interior_subset hz)).angle.differentiableAt.differentiableWithinAt
  have hbounds : ∀ z ∈ interior (Icc t u), -C ≤ deriv (φ ∘ x) z ∧ deriv (φ ∘ x) z ≤ C := by
    intro z hz
    rw [(hx z (interior_subset hz)).angle.deriv]
    exact abs_le.mp (hv z (interior_subset hz))
  have hlo := (convex_Icc _ _).mul_sub_le_image_sub_of_le_deriv hcon hd
    (fun z hz => (hbounds z hz).1) t (left_mem_Icc.mpr htu) u (right_mem_Icc.mpr htu) htu
  have hhi := (convex_Icc _ _).image_sub_le_mul_sub_of_deriv_le hcon hd
    (fun z hz => (hbounds z hz).2) t (left_mem_Icc.mpr htu) u (right_mem_Icc.mpr htu) htu
  simp only [Function.comp_apply] at hlo hhi
  constructor <;> linarith only [hlo, hhi]

theorem survival_box {m : ℝ} (hV : Differentiable ℝ V) (hk : 0 < κ) (hm : 0 < m)
    (hP : ∀ q, m ≤ V q) (b : State) (hc : curvature κ V b = 1) (ha : 0 < a b)
    (he : 0 < H b) (hb : 27 < κ ^ 3 * m ^ 2 * weighted V b)
    (t : ℝ) : ∀ T ≥ t, ∃ D : Set State, IsCompact D ∧
      ∀ u ∈ Icc t T, ∀ x : ℝ → State, x t = b →
        (∀ z ∈ Icc t u, Solves κ V x z) → x u ∈ D := by
  intro T _
  let B := Real.sqrt (κ * rho V b)
  let C := Real.sqrt (2 * rho V b)
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  have hC : 0 ≤ C := Real.sqrt_nonneg _
  let D := Icc 0 (a b * Real.exp (B * (T - t))) ×ˢ
    (Icc (φ b - C * (T - t)) (φ b + C * (T - t)) ×ˢ (Icc (-C) C ×ˢ Icc 0 B))
  refine ⟨D, isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)), ?_⟩
  intro u hu x hxt hx
  have htc : curvature κ V (x t) = 1 := by rwa [hxt]
  have hstart : t ∈ Icc t u := left_mem_Icc.mpr hu.1
  have hend : u ∈ Icc t u := right_mem_Icc.mpr hu.1
  have hpiece : ∀ z ∈ Icc t u, ∀ w ∈ Icc t z, Solves κ V x w :=
    fun z hz w hw => hx w ⟨hw.1, hw.2.trans hz.2⟩
  have hpos : ∀ z ∈ Icc t u, 0 ≤ H (x z) := fun z hz =>
    (survival hV hk hm hP hz.1 (hpiece z hz) htc (by rwa [hxt]) (by rwa [hxt])).le
  have hscale : ∀ z ∈ Icc t u, 0 ≤ a (x z) := fun z hz =>
    (scale_positive hV hz.1 (hpiece z hz) htc (by rwa [hxt])).le
  have hmon := energy_antitone (convex_Icc t u) hV hx hpos
  have hcap : ∀ z ∈ Icc t u, rho V (x z) ≤ rho V b := by
    intro z hz
    rw [← hxt]
    exact hmon hstart hz hz.1
  have hr : 0 ≤ rho V b := add_nonneg (hm.le.trans (hP _)) (by positivity)
  have hv : ∀ z ∈ Icc t u, |v (x z)| ≤ C := by
    intro z hz
    apply (Real.le_sqrt (abs_nonneg _) (by positivity)).mpr
    rw [sq_abs]
    have h := hcap z hz
    unfold rho at h
    unfold rho
    linarith only [h, hP (φ (x z)), hm]
  have hH : ∀ z ∈ Icc t u, H (x z) ≤ B := by
    intro z hz
    apply (Real.le_sqrt (hpos z hz) (by positivity)).mpr
    have hf := expansion_le (x z) (constraint (convex_Icc _ _) hV hx hstart hz htc)
    linarith only [hf, sq_nonneg (H (x z)), mul_le_mul_of_nonneg_left (hcap z hz) hk.le]
  have hup := scale_upper hu.1 hx hscale hH
  rw [hxt] at hup
  have hφ := angle_bounds hu.1 hx hv
  rw [hxt] at hφ
  have htime : C * (u - t) ≤ C * (T - t) :=
    mul_le_mul_of_nonneg_left (sub_le_sub hu.2 le_rfl) hC
  refine ⟨⟨hscale u hend, hup.trans ?_⟩, ⟨?_, ?_⟩, abs_le.mp (hv u hend), hpos u hend, hH u hend⟩
  · exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub hu.2 le_rfl) hB)) ha.le
  · change φ b - C * (T - t) ≤ φ (x u)
    linarith only [hφ.1, htime]
  · change φ (x u) ≤ φ b + C * (T - t)
    linarith only [hφ.2, htime]

/-- Global future solution, with positive scale and expansion, divergence
of the scale factor, propagation of the constraint, and uniqueness. -/
theorem future {m : ℝ} (hV : ContDiff ℝ 2 V) (hk : 0 < κ) (hm : 0 < m)
    (hP : ∀ q, m ≤ V q) (b : State) (hc : curvature κ V b = 1) (ha : 0 < a b)
    (he : 0 < H b) (hb : 27 < κ ^ 3 * m ^ 2 * weighted V b)
    (t : ℝ) : ∃ x : ℝ → State, x t = b ∧
      (∀ u ∈ Ici t, Germ κ V x u ∧ curvature κ V (x u) = 1 ∧ 0 < a (x u) ∧ 0 < H (x u)) ∧
      Tendsto (a ∘ x) atTop atTop ∧
      ∀ y : ℝ → State, y t = b → (∀ u ∈ Ici t, Germ κ V y u) → EqOn x y (Ici t) := by
  have hd := hV.differentiable (by norm_num)
  obtain ⟨x, hxt, hx⟩ := continuation hV b t (survival_box hd hk hm hP b hc ha he hb t)
  have hs : ∀ z ∈ Ici t, Solves κ V x z := fun z hz => (hx z hz).at_point
  have ht : t ∈ Ici t := mem_Ici.mpr le_rfl
  have htc : curvature κ V (x t) = 1 := by rwa [hxt]
  have hta : 0 < a (x t) := by rwa [hxt]
  have hte : 0 < H (x t) := by rwa [hxt]
  have htb : 27 < κ ^ 3 * m ^ 2 * weighted V (x t) := by rwa [hxt]
  refine ⟨x, hxt, ?_, scale_tendsto hd hk hm hP hs htc hta hte htb, ?_⟩
  · intro u hu
    have hpiece : ∀ z ∈ Icc t u, Solves κ V x z := fun z hz => hs z hz.1
    exact ⟨hx u hu, constraint (convex_Ici _) hd hs ht hu htc,
      scale_positive hd hu hpiece htc hta,
      survival hd hk hm hP hu hpiece htc hte htb⟩
  · intro y hyt hy z hz
    exact interval_unique hV isPreconnected_Ici hx hy ht hz (hxt.trans hyt.symm)

end PC6472.Matching
