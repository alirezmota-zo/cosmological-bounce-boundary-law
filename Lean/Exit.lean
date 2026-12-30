import Continuation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# An explicit open cone of long, exiting solutions

The proof uses a small phase-space ball and a finite-time exponential
estimate, without an invariant-manifold theorem or an asymptotic tail law.
-/

noncomputable section
namespace PC6472.Matching
open Set Filter Topology
variable {κ m A F t T : ℝ} {x : ℝ → State}

def size (b : State) := φ b ^ 2 + v b ^ 2

def rate (A F : ℝ) := 1 + A / (2 * F ^ 2)

def cutoff (A F : ℝ) := min (F ^ 2 / 4) (A / 4)

theorem size_deriv (hA : 0 < A) (hF : 0 < F)
    (h : Solves κ (potential m A F) x t) (hH : 0 ≤ H (x t)) :
    ∃ d ≤ rate A F * size (x t), HasDerivAt (size ∘ x) d t := by
  have hd := (h.angle.fun_pow 2).fun_add (h.velocity.fun_pow 2)
  refine ⟨_, ?_, hd⟩
  have hg : |deriv (potential m A F) (φ (x t))| ≤ A / (2 * F ^ 2) * |φ (x t)| := by
    rw [potential_deriv, abs_mul, abs_mul, abs_neg, abs_of_pos (by positivity : 0 < A / 2),
      abs_of_pos (by positivity : 0 < 1 / F)]
    calc
      _ ≤ A / 2 * (|φ (x t) / F| * (1 / F)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right Real.abs_sin_le_abs
          (by positivity)) (by positivity)
      _ = _ := by rw [abs_div, abs_of_pos hF]; field_simp
  have hmix := le_abs_self (-(v (x t) * deriv (potential m A F) (φ (x t))))
  rw [abs_neg, abs_mul] at hmix
  have hmix2 := hmix.trans (mul_le_mul_of_nonneg_left hg (abs_nonneg _))
  have hmix' := sq_nonneg (|v (x t)| - |φ (x t)|)
  rw [sub_sq, sq_abs, sq_abs] at hmix'
  simp only [Function.comp_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  unfold rate size
  linarith only [sq_nonneg (φ (x t) - v (x t)), hmix2,
    mul_nonneg (show 0 ≤ A / (2 * F ^ 2) by positivity) hmix',
    mul_nonneg hH (sq_nonneg (v (x t)))]

theorem size_bound (hA : 0 < A) (hF : 0 < F)
    (ht : 0 ≤ t) (hx : ∀ z ∈ Icc 0 t, Solves κ (potential m A F) x z)
    (hH : ∀ z ∈ Icc 0 t, 0 ≤ H (x z)) :
    size (x t) ≤ size (x 0) * Real.exp (rate A F * t) := by
  let W := fun z => size (x z) * Real.exp (-(rate A F * z))
  have hd : ∀ z ∈ Icc 0 t, ∃ d ≤ 0, HasDerivAt W d z := by
    intro z hz
    obtain ⟨d, hle, hs⟩ := size_deriv hA hF (hx z hz) (hH z hz)
    refine ⟨(d - rate A F * size (x z)) * Real.exp (-(rate A F * z)),
      mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) (Real.exp_pos _).le, ?_⟩
    apply (hs.fun_mul (((hasDerivAt_id' z).const_mul (rate A F)).fun_neg.exp)).congr_deriv
    simp only [Function.comp_apply]
    ring
  have hanti : AntitoneOn W (Icc 0 t) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    · intro z hz
      obtain ⟨_, _, h⟩ := hd z hz
      exact h.continuousAt.continuousWithinAt
    · intro z hz
      obtain ⟨_, _, h⟩ := hd z (interior_subset hz)
      exact h.differentiableAt.differentiableWithinAt
    · intro z hz
      obtain ⟨_, hle, h⟩ := hd z (interior_subset hz)
      rwa [h.deriv]
  have h := hanti (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht) ht
  simpa [W, Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _)] using h

theorem small_accel {b : State} (hm : 0 < m) (hA : 0 < A) (hF : 0 < F)
    (hb : size b ≤ cutoff A F) : A / 2 ≤ potential m A F (φ b) - v b ^ 2 := by
  obtain ⟨hp, hv⟩ := le_min_iff.mp hb
  unfold size at hp hv
  have hs : (φ b / F) ^ 2 ≤ 1 / 4 := by
    rw [div_pow, div_le_iff₀ (by positivity)]
    linarith [sq_nonneg (v b)]
  have hc := Real.one_sub_sq_div_two_le_cos (x := φ b / F)
  have hcos : 7 / 8 ≤ Real.cos (φ b / F) := by linarith
  unfold potential
  linarith only [mul_le_mul_of_nonneg_left hcos hA.le, hv, sq_nonneg (φ b), hm, hA]

theorem accel {V : ℝ → ℝ} (h : Solves κ V x t) :
    HasDerivAt (fun z => a (x z) * H (x z))
      (a (x t) * κ * (V (φ (x t)) - v (x t) ^ 2) / 3) t := by
  apply (h.scale.fun_mul h.hubble).congr_deriv
  simp only [Function.comp_apply]
  ring

theorem expanding_small (hk : 0 < κ) (hm : 0 < m) (hA : 0 < A) (hF : 0 < F)
    (hx : ∀ z ∈ Icc 0 t, Solves κ (potential m A F) x z)
    (ha : ∀ z ∈ Icc 0 t, 0 < a (x z))
    (hs : ∀ z ∈ Icc 0 t, size (x z) ≤ cutoff A F) :
    StrictMonoOn (fun z => a (x z) * H (x z)) (Icc 0 t) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
  · exact fun z h => (accel (hx z h)).continuousAt.continuousWithinAt
  · intro z h
    have hi := interior_subset h
    rw [(accel (hx z hi)).deriv]
    exact div_pos (mul_pos (mul_pos (ha z hi) hk)
      ((half_pos hA).trans_le (small_accel hm hA hF (hs z hi)))) (by norm_num)

theorem stays_small (hk : 0 < κ) (hm : 0 < m) (hA : 0 < A) (hF : 0 < F)
    (ht : 0 ≤ t) (hx : ∀ z ∈ Icc 0 t, Solves κ (potential m A F) x z)
    (ha : ∀ z ∈ Icc 0 t, 0 < a (x z)) (hz : H (x 0) = 0)
    (hb : size (x 0) * Real.exp (rate A F * t) < cutoff A F) :
    ∀ z ∈ Icc 0 t, size (x z) < cutoff A F := by
  have hrate : 0 ≤ rate A F := by unfold rate; positivity
  have hs0 : 0 ≤ size (x 0) := by unfold size; positivity
  have h₀ : size (x 0) < cutoff A F := by
    have h := Real.one_le_exp (mul_nonneg hrate ht)
    exact (le_mul_of_one_le_right hs0 h).trans_lt hb
  intro z hzi
  by_contra! hbad
  have hsub : Icc 0 z ⊆ Icc 0 t := Icc_subset_Icc le_rfl hzi.2
  have hcon : ContinuousOn (size ∘ x) (Icc 0 z) :=
    fun w hw => (((hx w (hsub hw)).angle.fun_pow 2).fun_add
      ((hx w (hsub hw)).velocity.fun_pow 2)).continuousAt.continuousWithinAt
  let D := Icc 0 z ∩ (size ∘ x) ⁻¹' Ici (cutoff A F)
  have hcompact : IsCompact D := isCompact_Icc.of_isClosed_subset
    (hcon.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici) inter_subset_left
  obtain ⟨r, hr, hfirst⟩ := hcompact.exists_isLeast ⟨z, right_mem_Icc.mpr hzi.1, hbad⟩
  have hr' : r ∈ Icc 0 t := hsub hr.1
  have hh : ∀ w ∈ Icc 0 r, size (x w) ≤ cutoff A F := by
    intro w hw
    by_contra! h
    have hwr : Icc 0 w ⊆ Icc 0 z := Icc_subset_Icc le_rfl (hw.2.trans hr.1.2)
    obtain ⟨u, hu, heq⟩ := intermediate_value_Icc hw.1 (hcon.mono hwr)
      (show cutoff A F ∈ Icc ((size ∘ x) 0) ((size ∘ x) w) from ⟨h₀.le,h.le⟩)
    have hru := hfirst (show u ∈ D from ⟨hwr hu,heq.ge⟩)
    have huw := le_antisymm hu.2 (hw.2.trans hru)
    subst u
    exact h.ne heq.symm
  have hxs : ∀ w ∈ Icc 0 r, Solves κ (potential m A F) x w :=
    fun w hw => hx w ⟨hw.1,hw.2.trans hr'.2⟩
  have has : ∀ w ∈ Icc 0 r, 0 < a (x w) := fun w hw => ha w ⟨hw.1,hw.2.trans hr'.2⟩
  have hmon := expanding_small hk hm hA hF hxs has hh
  have hH : ∀ w ∈ Icc 0 r, 0 ≤ H (x w) := by
    intro w hw
    have h := hmon.monotoneOn (left_mem_Icc.mpr hr'.1) hw hw.1
    rw [hz, mul_zero] at h
    exact nonneg_of_mul_nonneg_right h (has w hw)
  have hsmall := size_bound hA hF hr'.1 hxs hH
  have hle := Real.exp_monotone (mul_le_mul_of_nonneg_left hr'.2 hrate)
  exact (show cutoff A F ≤ size (x r) from hr.2).not_gt
    ((hsmall.trans (mul_le_mul_of_nonneg_left hle hs0)).trans_lt hb)

theorem expanding_gain (hk : 0 < κ) (hm : 0 < m) (hA : 0 < A) (hF : 0 < F)
    (ht : 0 ≤ t) (hx : ∀ z ∈ Icc 0 t, Solves κ (potential m A F) x z)
    (ha : ∀ z ∈ Icc 0 t, 0 < a (x z)) (hz : H (x 0) = 0)
    (hs : ∀ z ∈ Icc 0 t, size (x z) ≤ cutoff A F) :
    (∀ z ∈ Ioc 0 t, 0 < H (x z)) ∧ MonotoneOn (a ∘ x) (Icc 0 t) ∧
    a (x 0) * (1 + κ * A * t ^ 2 / 12) ≤ a (x t) := by
  have hmon := expanding_small hk hm hA hF hx ha hs
  have h0 := left_mem_Icc.mpr ht
  have h1 := right_mem_Icc.mpr ht
  have ha0 := ha 0 h0
  have hapos : ∀ z ∈ Icc 0 t, 0 ≤ a (x z) * H (x z) := by
    intro z h
    have he := hmon.monotoneOn h0 h h.1
    rwa [hz, mul_zero] at he
  have ham : MonotoneOn (a ∘ x) (Icc 0 t) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact fun z h => (hx z h).scale.continuousAt.continuousWithinAt
    · exact fun z h => (hx z (interior_subset h)).scale.differentiableAt.differentiableWithinAt
    · intro z h
      rw [(hx z (interior_subset h)).scale.deriv]
      exact hapos z (interior_subset h)
  refine ⟨?_, ham, ?_⟩
  · intro z h
    have hi : z ∈ Icc 0 t := ⟨h.1.le, h.2⟩
    have he : a (x 0) * H (x 0) < a (x z) * H (x z) := hmon h0 hi h.1
    rw [hz, mul_zero] at he
    exact pos_of_mul_pos_right he (ha z hi).le
  · let C := a (x 0) * κ * A / 6
    have hd : ∀ z ∈ interior (Icc 0 t), C ≤ deriv (fun w => a (x w) * H (x w)) z := by
      intro z h
      have hi := interior_subset h
      have hay : a (x 0) ≤ a (x z) := ham h0 hi hi.1
      have hacc := small_accel hm hA hF (hs z hi)
      rw [(accel (hx z hi)).deriv]
      unfold C
      linarith only [mul_le_mul_of_nonneg_right hay (mul_pos hk hA).le,
        mul_le_mul_of_nonneg_left hacc (mul_pos (ha z hi) hk).le]
    have hder := (convex_Icc _ _).mul_sub_le_image_sub_of_le_deriv
      (fun z h => (accel (hx z h)).continuousAt.continuousWithinAt)
      (fun z h => (accel (hx z (interior_subset h))).differentiableAt.differentiableWithinAt)
      hd 0 h0
    let W := fun z => a (x z) - C * z ^ 2 / 2
    have hw : ∀ z ∈ Icc 0 t, HasDerivAt W (a (x z) * H (x z) - C * z) z := by
      intro z h
      apply ((hx z h).scale.fun_sub
        ((((hasDerivAt_id' z).fun_pow 2).const_mul C).div_const 2)).congr_deriv
      simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
      ring
    have hmW : MonotoneOn W (Icc 0 t) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      · exact fun z h => (hw z h).continuousAt.continuousWithinAt
      · exact fun z h => (hw z (interior_subset h)).differentiableAt.differentiableWithinAt
      · intro z h
        have hi := interior_subset h
        have he := hder z hi hi.1
        rw [hz, mul_zero, sub_zero, sub_zero] at he
        rw [(hw z hi).deriv]
        exact sub_nonneg.mpr he
    have h := hmW h0 h1 ht
    unfold W C at h
    linarith only [h]

theorem safe_scale {b : State} (hk : 0 < κ) (hm : 0 < m) (hA : 0 < A)
    (hb : size b ≤ cutoff A F) (hz : H b = 0)
    (hc : curvature κ (potential m A F) b = 1) (ha : 0 < a b)
    {r : State} {L : ℝ} (hL : 0 < L) (hbig : 2 * (m + A) < m * L ^ 2)
    (hr : a b * L ≤ a r) :
    27 < κ ^ 3 * m ^ 2 * weighted (potential m A F) r := by
  have hv := (le_min_iff.mp hb).2
  unfold size at hv
  have hrho : rho (potential m A F) b < 2 * (m + A) := by
    unfold rho potential
    linarith only [hm,hA,hv,sq_nonneg (φ b),
      mul_le_mul_of_nonneg_left (Real.cos_le_one (φ b / F)) hA.le]
  unfold curvature at hc
  rw [hz, zero_pow (by decide : 2 ≠ 0), sub_zero] at hc
  have h3 : 3 < κ * m * a r ^ 2 := by
    linarith only [hc, mul_lt_mul_of_pos_left (hrho.trans hbig) (show 0 < κ * a b ^ 2 by positivity),
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_pos ha hL).le hr 2) (mul_pos hk hm).le]
  have hrr : m ≤ rho (potential m A F) r := (potential_floor hA.le F _).trans
    (le_add_of_nonneg_right (by positivity))
  calc
    (27 : ℝ) = 3 ^ 3 := by norm_num
    _ < (κ * m * a r ^ 2) ^ 3 :=
      (pow_lt_pow_iff_left₀ (by norm_num) (by positivity) (by decide : 3 ≠ 0)).mpr h3
    _ = κ ^ 3 * m ^ 2 * (a r ^ 6 * m) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrr (by positivity))
      (by positivity)

theorem momentum_deriv {V : ℝ → ℝ} (h : Solves κ V x t) :
    HasDerivAt (fun z => a (x z) ^ 3 * v (x z))
      (a (x t) ^ 3 * -deriv V (φ (x t))) t := by
  apply ((h.scale.fun_pow 3).fun_mul h.velocity).congr_deriv
  simp only [Function.comp_apply, Nat.cast_ofNat, Nat.reduceSub]
  ring

theorem force_bound {p : ℝ} (hA : 0 < A) (hF : 0 < F)
    (hp : 0 < p) (hsmall : p ^ 2 ≤ F ^ 2 / 4) :
    A / (4 * F ^ 2) * p ≤ -deriv (potential m A F) p := by
  have hs : 0 < p / F := div_pos hp hF
  have hsq : (p / F) ^ 2 ≤ 1 / 4 := by
    rw [div_pow, div_le_iff₀ (by positivity)]
    linarith only [hsmall]
  have hsin : p / F / 2 ≤ Real.sin (p / F) := by
    linarith only [hs, Real.sin_gt_sub_cube hs, mul_le_mul_of_nonneg_right hsq hs.le]
  rw [potential_deriv]
  calc
    _ = A / 2 * ((p / F / 2) * (1 / F)) := by field_simp; norm_num
    _ ≤ A / 2 * (Real.sin (p / F) * (1 / F)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsin (by positivity)) (by positivity)
    _ = _ := by ring

theorem momentum_gain (hA : 0 < A) (hF : 0 < F) (ht : 0 ≤ t)
    (hx : ∀ z ∈ Icc 0 t, Solves κ (potential m A F) x z)
    (ha : 0 < a (x 0)) (hp : 0 < φ (x 0))
    (ham : MonotoneOn (a ∘ x) (Icc 0 t))
    (hs : ∀ z ∈ Icc 0 t, size (x z) ≤ cutoff A F)
    (hφ : ∀ z ∈ Icc 0 t, φ (x 0) / 2 ≤ φ (x z)) :
    a (x 0) ^ 3 * A / (8 * F ^ 2) * φ (x 0) * t ≤
      a (x t) ^ 3 * v (x t) - a (x 0) ^ 3 * v (x 0) := by
  let P := fun z => a (x z) ^ 3 * v (x z)
  have h0 := left_mem_Icc.mpr ht
  have hlow : ∀ z ∈ interior (Icc 0 t),
      a (x 0) ^ 3 * A / (8 * F ^ 2) * φ (x 0) ≤ deriv P z := by
    intro z h
    have hi := interior_subset h
    have ha' : a (x 0) ≤ a (x z) := ham h0 hi hi.1
    have hs' := (le_min_iff.mp (hs z hi)).1
    unfold size at hs'
    have hpos := (half_pos hp).trans_le (hφ z hi)
    have hg := force_bound (m := m) hA hF hpos (by linarith [sq_nonneg (v (x z))])
    unfold P
    rw [(momentum_deriv (hx z hi)).deriv]
    calc
      _ = a (x 0) ^ 3 * (A / (4 * F ^ 2) * (φ (x 0) / 2)) := by ring
      _ ≤ _ := mul_le_mul (pow_le_pow_left₀ ha.le ha' 3)
        ((mul_le_mul_of_nonneg_left (hφ z hi) (by positivity)).trans hg)
        (by positivity) (pow_nonneg (ha.le.trans ha') _)
  have h := (convex_Icc _ _).mul_sub_le_image_sub_of_le_deriv
    (fun z h => (momentum_deriv (hx z h)).continuousAt.continuousWithinAt)
    (fun z h => (momentum_deriv (hx z (interior_subset h))).differentiableAt.differentiableWithinAt)
    hlow 0 h0 t (right_mem_Icc.mpr ht) ht
  rwa [sub_zero] at h

theorem rolls (hA : 0 < A) (hF : 0 < F) (ht : 0 < t)
    (hx : ∀ z ∈ Icc 0 t, Solves κ (potential m A F) x z)
    (ha : 0 < a (x 0)) (hp : 0 < φ (x 0))
    (ham : MonotoneOn (a ∘ x) (Icc 0 t))
    (hs : ∀ z ∈ Icc 0 t, size (x z) ≤ cutoff A F)
    (hv : |v (x 0)| * t < φ (x 0) / 2)
    (hv' : |v (x 0)| < A / (8 * F ^ 2) * φ (x 0) * t) :
    0 < φ (x t) ∧ 0 < v (x t) := by
  have h0 := left_mem_Icc.mpr ht.le
  have h1 := right_mem_Icc.mpr ht.le
  have hlo : ∀ z ∈ Icc 0 t, φ (x 0) / 2 ≤ φ (x z) := by
    intro w hw
    by_contra! hbad
    have hcon : ContinuousOn (φ ∘ x) (Icc 0 w) :=
      fun z hz => (hx z ⟨hz.1,hz.2.trans hw.2⟩).angle.continuousAt.continuousWithinAt
    let D := Icc 0 w ∩ (φ ∘ x) ⁻¹' Iic (φ (x 0) / 2)
    have hcompact : IsCompact D := isCompact_Icc.of_isClosed_subset
      (hcon.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic) inter_subset_left
    obtain ⟨r, hr, hfirst⟩ := hcompact.exists_isLeast ⟨w, right_mem_Icc.mpr hw.1, hbad.le⟩
    have hh : ∀ z ∈ Icc 0 r, φ (x 0) / 2 ≤ φ (x z) := by
      intro z hz
      by_contra! h
      have hsub : Icc 0 z ⊆ Icc 0 w := Icc_subset_Icc le_rfl (hz.2.trans hr.1.2)
      obtain ⟨u, hu, he⟩ := intermediate_value_Icc' hz.1 (hcon.mono hsub)
        (show φ (x 0) / 2 ∈ Icc ((φ ∘ x) z) ((φ ∘ x) 0) from ⟨h.le,(half_lt_self hp).le⟩)
      have hru := hfirst (show u ∈ D from ⟨hsub hu,he.le⟩)
      have huz := le_antisymm hu.2 (hz.2.trans hru)
      subst u
      exact h.ne he
    have hsub : Icc 0 r ⊆ Icc 0 t := Icc_subset_Icc le_rfl (hr.1.2.trans hw.2)
    have hrx : ∀ z ∈ Icc 0 r, Solves κ (potential m A F) x z := fun z hz => hx z (hsub hz)
    have hvmin : ∀ z ∈ interior (Icc 0 r), -|v (x 0)| ≤ deriv (φ ∘ x) z := by
      intro z hz
      have hi := interior_subset hz
      have hsub' : Icc 0 z ⊆ Icc 0 r := Icc_subset_Icc le_rfl hi.2
      have hgain := momentum_gain hA hF hi.1 (fun p h => hrx p (hsub' h)) ha hp
        (ham.mono (hsub'.trans hsub)) (fun p h => hs p (hsub (hsub' h)))
        (fun p h => hh p (hsub' h))
      have ha' : a (x 0) ≤ a (x z) := ham h0 (hsub hi) hi.1
      have hle : 0 ≤ a (x 0) ^ 3 * A / (8 * F ^ 2) * φ (x 0) * z :=
        mul_nonneg (by positivity) hi.1
      rw [(hrx z hi).angle.deriv]
      apply le_of_mul_le_mul_left _ (pow_pos (ha.trans_le ha') 3)
      exact (mul_le_mul_of_nonpos_right (pow_le_pow_left₀ ha.le ha' 3)
        (neg_nonpos.mpr (abs_nonneg _))).trans
        ((mul_le_mul_of_nonneg_left (neg_abs_le _) (pow_nonneg ha.le 3)).trans
          (sub_nonneg.mp (hle.trans hgain)))
    have hlin := (convex_Icc _ _).mul_sub_le_image_sub_of_le_deriv
      (fun z h => (hrx z h).angle.continuousAt.continuousWithinAt)
      (fun z h => (hrx z (interior_subset h)).angle.differentiableAt.differentiableWithinAt)
      hvmin 0 (left_mem_Icc.mpr hr.1.1) r (right_mem_Icc.mpr hr.1.1) hr.1.1
    simp only [Function.comp_apply] at hlin
    linarith only [hlin,hv,show φ (x r) ≤ φ (x 0)/2 from hr.2,
      mul_le_mul_of_nonneg_left (hr.1.2.trans hw.2) (abs_nonneg (v (x 0)))]
  refine ⟨(half_pos hp).trans_le (hlo t h1), ?_⟩
  have hgain := momentum_gain hA hF ht.le hx ha hp ham hs hlo
  have hvneg := (neg_lt_neg hv').trans_le (neg_abs_le (v (x 0)))
  have hlt := mul_lt_mul_of_pos_left hvneg (pow_pos ha 3)
  have ha' : a (x 0) ≤ a (x t) := ham h0 h1 ht.le
  apply pos_of_mul_pos_right _ (pow_nonneg (ha.le.trans ha') 3)
  rw [mul_div_assoc] at hgain
  linarith only [hgain, hlt]

private theorem expanding_box {V : ℝ → ℝ} {m : ℝ} (hV : Differentiable ℝ V) (hk : 0 < κ) (hm : 0 < m)
    (hP : ∀ q, m ≤ V q) (b : State) (hc : curvature κ V b = 1) (ha : 0 < a b)
    (t : ℝ)
    (hposall : ∀ u ≥ t, ∀ x : ℝ → State, x t = b →
      (∀ z ∈ Icc t u, Solves κ V x z) → 0 ≤ H (x u)) : ∀ T ≥ t, ∃ D : Set State, IsCompact D ∧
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
    hposall z hz.1 x hxt (hpiece z hz)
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

def GoodTime (κ m A T : ℝ) :=
  0 < T ∧ 2 * (m + A) < m * (1 + κ * A * T ^ 2 / 12) ^ 2

def Cone (A F T : ℝ) (b : State) :=
  0 < φ b ∧ size b * Real.exp (rate A F * T) < cutoff A F ∧
  |v b| * T < φ b / 2 ∧ |v b| < A / (8 * F ^ 2) * φ b * T

theorem long_expansion (hk : 0 < κ) (hm : 0 < m) (hA : 0 < A) (hF : 0 < F)
    (hT : GoodTime κ m A T) (ht : 0 < t)
    (hx : ∀ z ∈ Icc 0 t, Solves κ (potential m A F) x z)
    (ha : 0 < a (x 0)) (hz : H (x 0) = 0) (hc : curvature κ (potential m A F) (x 0) = 1)
    (hb : Cone A F T (x 0)) : 0 < H (x t) := by
  have hd := (potential_C2 m A F).differentiable (by norm_num)
  have has : ∀ z ∈ Icc 0 t, 0 < a (x z) := fun z hz' =>
    scale_positive hd hz'.1 (fun w hw => hx w ⟨hw.1, hw.2.trans hz'.2⟩) hc ha
  let u := min t T
  have hu : 0 < u := lt_min ht hT.1
  have hsub : Icc 0 u ⊆ Icc 0 t := Icc_subset_Icc le_rfl (min_le_left _ _)
  have hxs : ∀ z ∈ Icc 0 u, Solves κ (potential m A F) x z := fun z h => hx z (hsub h)
  have ha' := fun z h => has z (hsub h)
  have hr : 0 ≤ rate A F := by unfold rate; positivity
  have hs₀ : 0 ≤ size (x 0) := by unfold size; positivity
  have hsize := stays_small hk hm hA hF hu.le hxs ha' hz
    ((mul_le_mul_of_nonneg_left (Real.exp_monotone
      (mul_le_mul_of_nonneg_left (min_le_right t T) hr)) hs₀).trans_lt hb.2.1)
  obtain ⟨hexp, _, hgain⟩ := expanding_gain hk hm hA hF hu.le hxs ha' hz
    (fun z h => (hsize z h).le)
  have hpos := hexp u ⟨hu,le_rfl⟩
  rcases le_total t T with h | h
  · simpa only [u, min_eq_left h] using hpos
  · have hbig : 2 * (m + A) < m * (1 + κ * A * u ^ 2 / 12) ^ 2 := by
      rw [show u = T from min_eq_right h]; exact hT.2
    have hsafe := safe_scale hk hm hA (hsize _ (left_mem_Icc.mpr hu.le)).le hz hc ha
      (by positivity) hbig hgain
    have hcu := constraint (convex_Icc _ _) hd hxs
      (left_mem_Icc.mpr hu.le) (right_mem_Icc.mpr hu.le) hc
    exact survival hd hk hm (potential_floor hA.le F) (min_le_left _ _)
      (fun z h => hx z ⟨hu.le.trans h.1,h.2⟩) hcu hpos hsafe

theorem cone_future (hk : 0 < κ) (hm : 0 < m) (hA : 0 < A) (hF : 0 < F)
    (hT : GoodTime κ m A T) {b : State}
    (ha : 0 < a b) (hz : H b = 0) (hc : curvature κ (potential m A F) b = 1)
    (hb : Cone A F T b) :
    ∃ x : ℝ → State, x 0 = b ∧ (∀ t ∈ Ici 0, Germ κ (potential m A F) x t) ∧
      (∀ t > 0, 0 < H (x t)) := by
  have hV := potential_C2 m A F
  have hd := hV.differentiable (by norm_num)
  have hpos : ∀ u ≥ (0 : ℝ), ∀ x : ℝ → State, x 0 = b →
      (∀ z ∈ Icc 0 u, Solves κ (potential m A F) x z) → 0 ≤ H (x u) := by
    intro u hu x hx hsol
    rcases hu.eq_or_lt with hu | hu
    · rw [← hu, hx, hz]
    · exact (long_expansion hk hm hA hF hT hu hsol (by rwa [hx]) (by rwa [hx])
        (by rwa [hx]) (by rwa [hx])).le
  obtain ⟨x, hx, hg⟩ := continuation hV b 0
    (expanding_box hd hk hm (potential_floor hA.le F) b hc ha 0 hpos)
  refine ⟨x,hx,hg,fun t ht => ?_⟩
  exact long_expansion hk hm hA hF hT ht (fun z h => (hg z h.1).at_point)
    (by rwa [hx]) (by rwa [hx]) (by rwa [hx]) (by rwa [hx])

/-- Set an arbitrarily large minimum expansion factor. -/
theorem choose_time (hk : 0 < κ) (hm : 0 < m) (hA : 0 < A) (N : ℝ) :
    ∃ T > (1 : ℝ), GoodTime κ m A T ∧ Real.exp N < 1 + κ * A * T ^ 2 / 12 := by
  let K := max (Real.exp N) (2 * (m + A) / m)
  let T := max 2 (12 * K / (κ * A))
  have ht : 2 ≤ T := le_max_left _ _
  have hT : 1 < T := by linarith
  have hl : 12 * K ≤ T * (κ * A) := (div_le_iff₀ (mul_pos hk hA)).mp (le_max_right _ _)
  have hgain : K < 1 + κ * A * T ^ 2 / 12 := by
    linarith only [hl, mul_le_mul_of_nonneg_right (show T ≤ T ^ 2 by nlinarith)
      (mul_pos hk hA).le]
  have hb := (div_lt_iff₀ hm).mp ((le_max_right _ _).trans_lt hgain)
  have hsq : 1 + κ * A * T ^ 2 / 12 ≤ (1 + κ * A * T ^ 2 / 12) ^ 2 := by
    have h1 : 0 ≤ κ * A * T ^ 2 / 12 := by positivity
    nlinarith [sq_nonneg (κ * A * T ^ 2 / 12)]
  refine ⟨T, hT, ⟨by linarith, ?_⟩, (le_max_left _ _).trans_lt hgain⟩
  linarith only [hb, mul_le_mul_of_nonneg_left hsq hm.le]

/-- One outward branch. The inequalities use increasing time away from the
mark, so replacing v by -v gives the same result for the opposite branch. -/
def Outward (κ m A F T : ℝ) (b : State) :=
  ∃ x : ℝ → State, x 0 = b ∧ (∀ t ∈ Ici 0, Germ κ (potential m A F) x t) ∧
    (∀ t ∈ Ici 0, 0 < a (x t) ∧ curvature κ (potential m A F) (x t) = 1) ∧
    (∀ t > 0, 0 < H (x t)) ∧ Tendsto (a ∘ x) atTop atTop ∧
    (∀ t ∈ Icc 0 T, v (x t) ^ 2 < potential m A F (φ (x t))) ∧
    a b * (1 + κ * A * T ^ 2 / 12) ≤ a (x T) ∧
    ∃ r > T, φ (x r) = Real.pi * F ∧ 8 * m / 5 ≤ rho (potential m A F) (x r) ∧
      potential m A F (φ (x r)) < v (x r) ^ 2

theorem cone_exit (hk : 0 < κ) (hm : 0 < m) (hA : 0 < A) (hF : 0 < F)
    (hwide : 12 ≤ κ * F ^ 2) (hsmall : m ≤ A / (80 * κ * F ^ 2))
    (hT : GoodTime κ m A T) {b : State}
    (ha : 0 < a b) (hz : H b = 0) (hc : curvature κ (potential m A F) b = 1)
    (hb : Cone A F T b) : Outward κ m A F T b := by
  obtain ⟨x, hx, hg, hH⟩ := cone_future hk hm hA hF hT ha hz hc hb
  have hd := (potential_C2 m A F).differentiable (by norm_num)
  have h0 : (0 : ℝ) ∈ Ici 0 := mem_Ici.mpr le_rfl
  have hxs : ∀ t ∈ Ici 0, Solves κ (potential m A F) x t := fun z h => (hg z h).at_point
  have hcs : ∀ t ∈ Ici 0, curvature κ (potential m A F) (x t) = 1 :=
    fun t ht => constraint (convex_Ici _) hd hxs h0 ht (by rwa [hx])
  have has : ∀ t ∈ Ici 0, 0 < a (x t) := fun t ht =>
    scale_positive hd ht (fun z h => hxs z h.1) (hcs 0 h0) (by rwa [hx])
  have hpre : ∀ z ∈ Icc 0 T, Solves κ (potential m A F) x z := fun z h => hxs z h.1
  have hpa : ∀ z ∈ Icc 0 T, 0 < a (x z) := fun z h => has z h.1
  have hs := stays_small hk hm hA hF hT.1.le hpre hpa (by rwa [hx])
    (by rw [hx]; exact hb.2.1)
  have hs' := fun z h => (hs z h).le
  obtain ⟨_, ham, hgain⟩ := expanding_gain hk hm hA hF hT.1.le hpre hpa (by rwa [hx]) hs'
  rw [hx] at hgain
  have hsafe := safe_scale hk hm hA (show size b ≤ cutoff A F by
    rw [← hx]; exact hs' _ (left_mem_Icc.mpr hT.1.le)) hz hc ha (by positivity) hT.2 hgain
  have hfuture : ∀ z ∈ Ici T, Solves κ (potential m A F) x z :=
    fun z h => hxs z (hT.1.le.trans h)
  have hlim := scale_tendsto hd hk hm (potential_floor hA.le F) hfuture
    (hcs T hT.1.le) (has T hT.1.le) (hH T hT.1) hsafe
  obtain ⟨hpT, hvT⟩ := rolls hA hF hT.1 hpre (has 0 h0) (by rw [hx]; exact hb.1)
    ham hs' (by rw [hx]; exact hb.2.2.1) (by rw [hx]; exact hb.2.2.2)
  have hφ : φ (x T) < lastPoint κ F := by
    have hsz := (le_min_iff.mp (hs' T (right_mem_Icc.mpr hT.1.le))).1
    unfold size at hsz
    have hφ' : φ (x T) ≤ F / 2 := by
      nlinarith only [hsz, sq_nonneg (v (x T)), hpT, hF]
    have hrt : 0 < Real.sqrt (6 * κ) := by positivity
    have hg' : 2 < F * Real.sqrt (6 * κ) := by
      apply (pow_lt_pow_iff_left₀ (by norm_num) (by positivity) (by decide : 2 ≠ 0)).mp
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      linarith only [hwide]
    have hd' := (div_lt_iff₀ hrt).mpr hg'
    unfold lastPoint
    linarith only [hφ', hd', hF, mul_lt_mul_of_pos_right Real.pi_gt_three hF]
  refine ⟨x,hx,hg,fun z h => ⟨has z h,hcs z h⟩, hH,hlim,?_,hgain,?_⟩
  · intro z h
    exact sub_pos.mp ((half_pos hA).trans_le (small_accel hm hA hF (hs' z h)))
  · exact cosine_exit hk hF hm hA hwide hsmall hfuture (hcs T hT.1.le)
      (fun z h => (hH z (hT.1.trans_le h)).le) hvT hpT hφ

def reverseDatum (b : State) : State := (a b, φ b, -v b, -H b)

theorem both_exits (hk : 0 < κ) (hm : 0 < m) (hA : 0 < A) (hF : 0 < F)
    (hwide : 12 ≤ κ * F ^ 2) (hsmall : m ≤ A / (80 * κ * F ^ 2))
    (hT : GoodTime κ m A T) {b : State}
    (ha : 0 < a b) (hz : H b = 0) (hc : curvature κ (potential m A F) b = 1)
    (hb : Cone A F T b) :
    Outward κ m A F T b ∧ Outward κ m A F T (reverseDatum b) := by
  refine ⟨cone_exit hk hm hA hF hwide hsmall hT ha hz hc hb,
    cone_exit hk hm hA hF hwide hsmall hT ha ?_ ?_ ?_⟩
  · exact neg_eq_zero.mpr hz
  · simpa [curvature, rho, reverseDatum, a, H, φ, v] using hc
  · simpa [Cone, size, reverseDatum, φ, v] using hb

end PC6472.Matching
