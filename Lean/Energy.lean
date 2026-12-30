import Exit

/-!
# Energy on an outward cosine branch
A mixed Lyapunov function rules out any limiting energy strictly above
the floor once the initial energy is below the maximum.
-/

noncomputable section
namespace PC6472.Matching
open Set Filter Topology
variable {κ m A F t T K : ℝ} {x : ℝ → State} {b : State}

theorem cone_energy_lt (hA : 0 < A) (hF : 0 < F) (hT : 0 < T)
    (hb : Cone A F T b) : rho (potential m A F) b < m + A := by
  obtain ⟨hp, hs, hl, hr⟩ := hb
  have he := Real.one_le_exp (mul_nonneg (show 0 ≤ rate A F by unfold rate; positivity) hT.le)
  have hsmall := (le_min_iff.mp ((le_mul_of_one_le_right
    (show 0 ≤ size b by unfold size; positivity) he).trans hs.le)).1
  unfold size at hsmall
  have hp' := div_pos hp hF
  have hs' : (φ b / F) ^ 2 ≤ 1 / 4 := by
    rw [div_pow, div_le_iff₀ (by positivity)]
    linarith [sq_nonneg (v b)]
  have hsin : 3 / 4 * (φ b / F) ≤ Real.sin (φ b / F) := by
    linarith only [hp', Real.sin_gt_sub_cube hp', mul_le_mul_of_nonneg_right hs' hp'.le]
  have hcos : (φ b / F) ^ 2 / 4 ≤ 1 - Real.cos (φ b / F) := by
    linarith only [pow_le_pow_left₀ (by positivity) hsin 2,
      Real.sin_sq_add_cos_sq (φ b / F), sq_nonneg (1 - Real.cos (φ b / F)),
      sq_nonneg (φ b / F)]
  have hv : v b ^ 2 < A * (φ b / F) ^ 2 / 16 := by
    apply lt_of_mul_lt_mul_right _ hT.le
    have heq : A * (φ b / F) ^ 2 / 16 * T = φ b / 2 * (A / (8 * F ^ 2) * φ b * T) := by
      field_simp
      norm_num
    rw [heq, ← sq_abs, sq, mul_assoc, mul_comm |v b|]
    exact mul_lt_mul_of_le_of_lt_of_nonneg_of_pos hl.le hr (abs_nonneg _) (half_pos hp)
  unfold rho potential
  linarith only [hv, mul_le_mul_of_nonneg_left hcos hA.le, mul_nonneg hA.le (sq_nonneg (φ b / F))]

theorem force_identity (m A p : ℝ) (hF : 0 < F) :
    F ^ 2 * deriv (potential m A F) p ^ 2 =
      (potential m A F p - m) * (m + A - potential m A F p) := by
  rw [potential_deriv]
  unfold potential
  field_simp
  ring_nf
  rw [Real.sin_sq]
  ring

def mixed (m A F K : ℝ) (b : State) :=
  K * rho (potential m A F) b + v b * deriv (potential m A F) (φ b)

theorem mixed_lower (hm : 0 < m) (hA : 0 < A) (hF : 0 < F) (hK : 0 < K)
    (hb : rho (potential m A F) b ≤ m + A) :
    -(2 * A + (A / (2 * F)) ^ 2) ≤ mixed m A F K b := by
  have hp := potential_floor (m := m) hA.le F (φ b)
  have hv : v b ^ 2 ≤ 2 * A := by unfold rho at hb; linarith only [hp, hb]
  have hg : deriv (potential m A F) (φ b) ^ 2 ≤ (A / (2 * F)) ^ 2 := by
    rw [potential_deriv]
    field_simp
    nlinarith only [Real.sin_sq_add_cos_sq (φ b / F), sq_nonneg (Real.cos (φ b / F))]
  have hr : 0 ≤ rho (potential m A F) b :=
    add_nonneg (hm.le.trans hp) (by positivity)
  unfold mixed
  linarith only [mul_nonneg hK.le hr, hv, hg, sq_nonneg (v b + deriv (potential m A F) (φ b)),
    hA, sq_nonneg (A / (2 * F))]

theorem mixed_deriv (hA : 0 < A) (hF : 0 < F)
    (hKH : A / (2 * F ^ 2) + 9 * H (x t) ^ 2 / 2 + 1 ≤ 3 * K * H (x t))
    (hx : Solves κ (potential m A F) x t) :
    ∃ d ≤ -(v (x t) ^ 2 + deriv (potential m A F) (φ (x t)) ^ 2 / 2),
      HasDerivAt (mixed m A F K ∘ x) d t := by
  have hd := (potential_C2 m A F).differentiable (by norm_num)
  have hg : HasDerivAt (fun z => deriv (potential m A F) (φ (x z)))
      (-(A / (2 * F ^ 2)) * Real.cos (φ (x t) / F) * v (x t)) t := by
    simp_rw [potential_deriv]
    apply (((((hx.angle.div_const F).sin.fun_neg).mul_const (1 / F)).const_mul (A / 2))).congr_deriv
    simp only [Function.comp_apply]
    field_simp
  refine ⟨_, ?_, ((hx.energy hd).const_mul K).fun_add (hx.velocity.fun_mul hg)⟩
  have hc := Real.neg_one_le_cos (φ (x t) / F)
  have hbb := mul_le_mul_of_nonneg_right hc
    (show 0 ≤ A / (2 * F ^ 2) * v (x t) ^ 2 by positivity)
  simp only [Function.comp_apply]
  linarith only [hbb, mul_le_mul_of_nonneg_right hKH (sq_nonneg (v (x t))),
    sq_nonneg (3 * H (x t) * v (x t) + deriv (potential m A F) (φ (x t)))]

theorem bounded_descent {J : ℝ → ℝ} {L d : ℝ} (hd : 0 < d)
    (hl : ∀ t ≥ T, L ≤ J t)
    (he : ∀ t ≥ T, ∃ r ≤ -d, HasDerivAt J r t) : False := by
  have hf : ∀ t ∈ Ici T, DifferentiableAt ℝ J t := by
    intro t ht
    obtain ⟨r, _, h⟩ := he t ht
    exact h.differentiableAt
  have hu : ∀ t ∈ interior (Ici T), deriv J t ≤ -d := by
    intro t ht
    obtain ⟨r, hr, h⟩ := he t (interior_subset ht)
    rwa [h.deriv]
  let t := T + (J T - L + 1) / d
  have ht : T ≤ t := le_add_of_nonneg_right
    (div_nonneg (by linarith only [hl T le_rfl]) hd.le)
  have h := (convex_Ici T).image_sub_le_mul_sub_of_deriv_le
    (fun u h => (hf u h).continuousAt.continuousWithinAt)
    (fun u h => (hf u (interior_subset h)).differentiableWithinAt)
    hu T (mem_Ici.mpr le_rfl) t ht ht
  have h' : -d * (t - T) = -(J T - L + 1) := by
    unfold t
    rw [add_sub_cancel_left, neg_mul, mul_div_cancel₀ _ hd.ne']
  linarith only [h, h', hl t ht]

theorem late_hubble (hk : 0 < κ) (hm : 0 < m) (hA : 0 < A)
    (hc : ∀ t ∈ Ici 0, curvature κ (potential m A F) (x t) = 1)
    (hH : ∀ t > 0, 0 < H (x t)) (ha : Tendsto (a ∘ x) atTop atTop) :
    ∃ h > 0, ∀ᶠ t in atTop, h ≤ H (x t) := by
  let h := Real.sqrt (κ * m / 6)
  have hh : 0 < h := by unfold h; positivity
  have he : h ^ 2 = κ * m / 6 := Real.sq_sqrt (by positivity)
  refine ⟨h, hh, ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ), ha.eventually (eventually_ge_atTop (1 / h))]
    with t ht hb
  have hs : 1 ≤ a (x t) * h := (div_le_iff₀ hh).mp hb
  have hs' := pow_le_pow_left₀ (by norm_num) hs 2
  rw [mul_pow,he,one_pow] at hs'
  have hcur := hc t ht.le
  unfold curvature at hcur
  have hl : m ≤ rho (potential m A F) (x t) :=
    (potential_floor hA.le F _).trans (le_add_of_nonneg_right (by positivity))
  apply (sq_le_sq₀ hh.le (hH t ht).le).mp
  rw [he]
  have hap : 0 < a (x t) := (div_pos one_pos hh).trans_le hb
  apply le_of_mul_le_mul_left _ (pow_pos hap 2)
  linarith only [hs', hcur, mul_le_mul_of_nonneg_left hl (show 0 ≤ κ * a (x t) ^ 2 by positivity)]

theorem energy_tendsto (hk : 0 < κ) (hm : 0 < m) (hA : 0 < A) (hF : 0 < F)
    (hx : ∀ t ∈ Ici 0, Solves κ (potential m A F) x t)
    (hc : ∀ t ∈ Ici 0, curvature κ (potential m A F) (x t) = 1)
    (hz : H (x 0) = 0) (hH : ∀ t > 0, 0 < H (x t)) (ha : Tendsto (a ∘ x) atTop atTop)
    (hb : rho (potential m A F) (x 0) < m + A) :
    Tendsto (rho (potential m A F) ∘ x) atTop (𝓝 m) := by
  let V := potential m A F
  let R := rho V ∘ x
  have hd := (potential_C2 m A F).differentiable (by norm_num)
  have hnon : ∀ t ∈ Ici 0, 0 ≤ H (x t) := by
    intro t ht
    rcases (mem_Ici.mp ht).eq_or_lt with ht | ht
    · rw [← ht, hz]
    · exact (hH t ht).le
  have hmon : AntitoneOn R (Ici 0) := energy_antitone (convex_Ici _) hd hx hnon
  have hcap : ∀ t ≥ 0, R t ≤ R 0 := fun t ht => hmon (mem_Ici.mpr le_rfl) ht ht
  refine tendsto_order.mpr ⟨fun b hmb => Eventually.of_forall fun t =>
    hmb.trans_le ((potential_floor hA.le F _).trans (le_add_of_nonneg_right (by positivity))), ?_⟩
  intro b hmb
  suffices ∃ t ≥ 0, R t < b by
    obtain ⟨t, ht, he⟩ := this
    filter_upwards [eventually_ge_atTop t] with u hu
    exact (hmon ht (ht.trans hu) hu).trans_lt he
  by_contra! hbad
  obtain ⟨h, hh, hlate⟩ := late_hubble hk hm hA hc hH ha
  obtain ⟨T, hT⟩ := eventually_atTop.1 (hlate.and (eventually_ge_atTop (0 : ℝ)))
  let K := (A / (2 * F ^ 2) + 9 * (κ * (m + A)) / 2 + 1) / (3 * h)
  have hK : 0 < K := by unfold K; positivity
  have heK : 3 * K * h = A / (2 * F ^ 2) + 9 * (κ * (m + A)) / 2 + 1 := by
    unfold K
    field_simp
  let d := min 1 ((m + A - R 0) / (2 * F ^ 2))
  have hdpos : 0 < d := lt_min one_pos (div_pos (sub_pos.mpr hb) (by positivity))
  have hd1 : d ≤ 1 := min_le_left _ _
  have hd2 : d * (2 * F ^ 2) ≤ m + A - R 0 :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  apply bounded_descent (T := T) (J := mixed m A F K ∘ x) (mul_pos hdpos (sub_pos.mpr hmb))
    (fun t ht => mixed_lower hm hA hF hK ((hcap t (hT t ht).2).trans hb.le))
  intro t ht
  obtain ⟨hl, ht0⟩ := hT t ht
  have hu : rho (potential m A F) (x t) ≤ R 0 := hcap t ht0
  have hKH : A / (2 * F ^ 2) + 9 * H (x t) ^ 2 / 2 + 1 ≤ 3 * K * H (x t) := by
    linarith only [heK, mul_le_mul_of_nonneg_left hl (show 0 ≤ 3 * K by positivity),
      expansion_le _ (hc t ht0), sq_nonneg (H (x t)),
      mul_le_mul_of_nonneg_left (hu.trans hb.le) hk.le]
  obtain ⟨r, hr, hder⟩ := mixed_deriv hA hF hKH (hx t ht0)
  refine ⟨r, hr.trans ?_, hder⟩
  have hmV := potential_floor (m := m) hA.le F (φ (x t))
  have htop : d * (2 * F ^ 2) ≤ m + A - potential m A F (φ (x t)) := by
    unfold rho at hu
    linarith only [hd2, hu, sq_nonneg (v (x t))]
  have hg : d * (potential m A F (φ (x t)) - m) ≤ deriv (potential m A F) (φ (x t)) ^ 2 / 2 := by
    apply le_of_mul_le_mul_left _ (show 0 < 2 * F ^ 2 by positivity)
    linarith only [force_identity m A (φ (x t)) hF,
      mul_le_mul_of_nonneg_left htop (sub_nonneg.mpr hmV)]
  have he : b ≤ potential m A F (φ (x t)) + v (x t) ^ 2 / 2 := hbad t ht0
  linarith only [hg, mul_le_mul_of_nonneg_left he hdpos.le,
    mul_le_mul_of_nonneg_right hd1 (sq_nonneg (v (x t))), sq_nonneg (v (x t))]

/-- The same witness as in Outward attains the floor asymptotically. -/
theorem Outward.energy_limit (ho : Outward κ m A F T b)
    (hk : 0 < κ) (hm : 0 < m) (hA : 0 < A) (hF : 0 < F)
    (hT : 0 < T) (hz : H b = 0) (hb : Cone A F T b) :
    ∃ x : ℝ → State, x 0 = b ∧ (∀ t ∈ Ici 0, Germ κ (potential m A F) x t) ∧
      (∀ t ∈ Ici 0, 0 < a (x t) ∧ curvature κ (potential m A F) (x t) = 1) ∧
      (∀ t > 0, 0 < H (x t)) ∧ Tendsto (a ∘ x) atTop atTop ∧
      (∀ t ∈ Icc 0 T, v (x t) ^ 2 < potential m A F (φ (x t))) ∧
      a b * (1 + κ * A * T ^ 2 / 12) ≤ a (x T) ∧
      Tendsto (rho (potential m A F) ∘ x) atTop (𝓝 m) ∧
      ∃ r > T, φ (x r) = Real.pi * F ∧ 8 * m / 5 ≤ rho (potential m A F) (x r) ∧
        potential m A F (φ (x r)) < v (x r) ^ 2 := by
  obtain ⟨x, hx, hg, hc, hH, ha, hp, he, hr⟩ := ho
  refine ⟨x, hx, hg, hc, hH, ha, hp, he, ?_, hr⟩
  exact energy_tendsto hk hm hA hF (fun t h => (hg t h).at_point)
    (fun t h => (hc t h).2) (by rwa [hx]) hH ha (by rw [hx]; exact cone_energy_lt hA hF hT hb)

/-- Apply to a single matched solution with an expanding ray in each time
orientation. The past argument uses the velocity-reversing involution. -/
theorem both_energy_limits (hk : 0 < κ) (hm : 0 < m) (hA : 0 < A) (hF : 0 < F)
    (hT : 0 < T) (hb : Cone A F T (x 0)) (hz : H (x 0) = 0)
    (hx : ∀ t, Solves κ (potential m A F) x t)
    (hc : ∀ t, curvature κ (potential m A F) (x t) = 1)
    (hH : ∀ t > 0, 0 < H (x t) ∧ H (x (-t)) < 0)
    (ha : Tendsto (a ∘ x) atTop atTop) (ha' : Tendsto (a ∘ x) atBot atTop) :
    Tendsto (rho (potential m A F) ∘ x) atTop (𝓝 m) ∧
    Tendsto (rho (potential m A F) ∘ x) atBot (𝓝 m) := by
  have h0 := cone_energy_lt (m := m) hA hF hT hb
  refine ⟨energy_tendsto hk hm hA hF (fun t _ => hx t) (fun t _ => hc t)
    hz (fun t h => (hH t h).1) ha h0, ?_⟩
  let y := fun t => reverseDatum (x (-t))
  have hy : ∀ t ∈ Ici 0, Solves κ (potential m A F) y t := fun t _ => (hx (-t)).reflected
  have hcy : ∀ t ∈ Ici 0, curvature κ (potential m A F) (y t) = 1 := by
    intro t _
    simpa [y, reverseDatum, curvature, rho, a, H, φ, v] using hc (-t)
  have hly := energy_tendsto hk hm hA hF hy hcy
    (by simp [y, reverseDatum, H, show (x 0).2.2.2 = 0 from hz])
    (fun t h => neg_pos.mpr (hH t h).2) (ha'.comp tendsto_neg_atTop_atBot)
    (by simpa [y, reverseDatum, rho, φ, v] using h0)
  apply (hly.comp tendsto_neg_atBot_atTop).congr'
  filter_upwards with t
  simp [y, reverseDatum, rho, φ, v]

theorem scalar_limits {l : Filter ℝ} (hA : 0 < A) (hF : 0 < F)
    (hr : Tendsto (rho (potential m A F) ∘ x) l (𝓝 m)) :
    Tendsto (v ∘ x) l (𝓝 0) ∧
    Tendsto (fun t => potential m A F (φ (x t))) l (𝓝 m) ∧
    Tendsto (fun t => deriv (potential m A F) (φ (x t))) l (𝓝 0) := by
  have hp : Tendsto (fun t => potential m A F (φ (x t))) l (𝓝 m) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hr
      (fun t => potential_floor hA.le F _) (fun t => le_add_of_nonneg_right (by positivity))
  have hv : Tendsto (fun t => v (x t) ^ 2) l (𝓝 0) := by
    have h := (hr.sub hp).const_mul 2
    convert h using 1
    · ext t
      simp only [Function.comp_apply, rho]
      ring
    · simp
  have hg : Tendsto (fun t => deriv (potential m A F) (φ (x t)) ^ 2) l (𝓝 0) := by
    have h := ((hp.sub_const m).mul (hp.const_sub (m+A))).div_const (F ^ 2)
    convert h using 1
    · ext t
      rw [← force_identity m A _ hF, mul_div_cancel_left₀ _ (pow_pos hF 2).ne']
    · simp
  refine ⟨?_, hp, ?_⟩
  · apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simpa [Real.norm_eq_abs, Real.sqrt_sq_eq_abs, Function.comp_def] using hv.sqrt
  · apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simpa [Real.norm_eq_abs, Real.sqrt_sq_eq_abs] using hg.sqrt

theorem late_limits {l : Filter ℝ} (hA : 0 < A) (hF : 0 < F)
    (hr : Tendsto (rho (potential m A F) ∘ x) l (𝓝 m))
    (ha : Tendsto (a ∘ x) l atTop) (hH : ∀ᶠ t in l, 0 ≤ H (x t))
    (hx : ∀ᶠ t in l, Solves κ (potential m A F) x t)
    (hc : ∀ᶠ t in l, curvature κ (potential m A F) (x t) = 1) :
    Tendsto (H ∘ x) l (𝓝 (Real.sqrt (κ * m / 3))) ∧
    Tendsto (deriv (v ∘ x)) l (𝓝 0) := by
  have hlim := ((hr.const_mul κ).div_const 3).sub (ha.inv_tendsto_atTop.pow 2)
  have hl : Tendsto (H ∘ x) l (𝓝 (Real.sqrt (κ * m / 3))) := by
    have h := hlim.sqrt
    simp only [zero_pow (by decide : 2 ≠ 0), sub_zero] at h
    apply h.congr'
    filter_upwards [hH, hc, ha.eventually (eventually_gt_atTop 0)] with t hpos hcur has
    have hsq : κ * rho (potential m A F) (x t) / 3 - (a (x t))⁻¹ ^ 2 = H (x t) ^ 2 := by
      unfold curvature at hcur
      rw [inv_pow]
      apply le_antisymm
      all_goals
        apply le_of_mul_le_mul_left _ (pow_pos (show 0 < a (x t) from has) 2)
        rw [mul_sub, mul_inv_cancel₀ (pow_pos (show 0 < a (x t) from has) 2).ne']
        linarith only [hcur]
    simp only [Pi.inv_apply, Function.comp_apply, hsq, Real.sqrt_sq hpos]
  obtain ⟨hv, _, hg⟩ := scalar_limits hA hF hr
  have h := (((hl.const_mul (-3)).mul hv).sub hg)
  rw [mul_zero, sub_zero] at h
  refine ⟨hl, h.congr' ?_⟩
  filter_upwards [hx] with t hs
  exact hs.velocity.deriv.symm

end PC6472.Matching
