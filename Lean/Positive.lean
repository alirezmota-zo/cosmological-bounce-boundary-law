import Exit
import Boundary

/-!
# A positive-probability class of long, exiting solutions

The event is defined directly on the canonical strip. Both outward
branches exist for all non-negative cosmic times.
-/

noncomputable section
namespace PC6472.Boundary
open Matching Set Filter Topology MeasureTheory
open scoped ContDiff ENNReal
variable {κ m A F T : ℝ}

def speedAt (κ m A F : ℝ) (z : ℝ × ℝ) :=
  Momentum.velocityVec κ (potential m A F z.1) z.2

def liftMark (κ m A F : ℝ) (z : ℝ × ℝ) : State :=
  (Momentum.scale κ (potential m A F z.1) ‖speedAt κ m A F z‖,
   z.1, speedAt κ m A F z, 0)

def patch (κ m A F T : ℝ) : Set (ℝ × ℝ) :=
  {z | z.1 < 2 * Real.pi * F ∧ |z.2| < Momentum.radius κ (potential m A F z.1) ∧
    Cone A F T (liftMark κ m A F z)}

theorem patch_datum (hk : 0 < κ) (hm : 0 < m) (hA : 0 < A)
    {z : ℝ × ℝ} (hz : z ∈ patch κ m A F T) :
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

set_option maxHeartbeats 600000 in
theorem patch_open (hk : 0 < κ) (hm : 0 < m) (hA : 0 < A) :
    IsOpen (patch κ m A F T) := by
  apply isOpen_iff_mem_nhds.mpr
  intro z hz
  obtain ⟨hL, hR, hφ, hsz, hv, hv'⟩ := hz
  have hV := hm.trans_le (potential_floor hA.le F z.1)
  have hp : ‖z.2‖ < Momentum.radius κ (potential m A F z.1) := by
    rw [Real.norm_eq_abs]
    exact hR
  have dk : ContDiffAt ℝ ∞ (fun _ : ℝ × ℝ => κ) z := contDiffAt_const
  have dU : ContDiffAt ℝ ∞ (fun w : ℝ × ℝ => potential m A F w.1) z := by
    unfold potential
    fun_prop
  have du : ContDiffAt ℝ ∞ (fun w : ℝ × ℝ => w.2) z := contDiff_snd.contDiffAt
  have ds : ContinuousAt (speedAt κ m A F) z :=
    (Momentum.velocityVec_smooth (k := fun _ => κ) (U := fun w : ℝ × ℝ => potential m A F w.1)
      (u := fun w => w.2) (x := z) hk hV hp dk dU du).continuousAt
  have dr : ContinuousAt (fun w : ℝ × ℝ => Momentum.radius κ (potential m A F w.1)) z :=
    (Momentum.radius_smooth (k := fun _ => κ) (U := fun w : ℝ × ℝ => potential m A F w.1)
      (x := z) hk hV dk dU).continuousAt
  have dp : ContinuousAt (fun w : ℝ × ℝ => w.1) z := continuousAt_fst
  have dsq := ((dp.pow 2).add (ds.pow 2)).mul_const (Real.exp (rate A F * T))
  have dP : ContinuousAt (fun w : ℝ × ℝ => |w.2|) z := continuousAt_snd.abs
  have dφ := ((dp.const_mul (A / (8 * F ^ 2))).mul_const T)
  change ∀ᶠ w in 𝓝 z, w ∈ patch κ m A F T
  filter_upwards [dp.eventually_lt continuousAt_const hL, dP.eventually_lt dr hR,
    continuousAt_const.eventually_lt dp (show 0 < z.1 from hφ),
    dsq.eventually_lt continuousAt_const (show (z.1 ^ 2 + speedAt κ m A F z ^ 2) *
      Real.exp (rate A F * T) < cutoff A F from hsz),
    (ds.abs.mul_const T).eventually_lt (dp.div_const 2) hv, ds.abs.eventually_lt dφ hv']
    with w hl hr hx hs hh hh' using ⟨hl,hr,hx,hs,hh,hh'⟩

theorem patch_nonempty (hk : 0 < κ) (hm : 0 < m) (hA : 0 < A) (hF : 0 < F)
    (hT : 0 < T) : (patch κ m A F T).Nonempty := by
  have hcut : 0 < cutoff A F := lt_min (by positivity) (by positivity)
  have hL : 0 < 2 * Real.pi * F := by positivity
  have hsmall : ∀ᶠ q in 𝓝 (0 : ℝ), q ^ 2 * Real.exp (rate A F * T) < cutoff A F := by
    have h : ContinuousAt (fun q : ℝ => q ^ 2 * Real.exp (rate A F * T)) 0 := by fun_prop
    exact h.eventually_lt continuousAt_const (by simpa using hcut)
  obtain ⟨q,hq,hu,hp⟩ := ((hsmall.filter_mono (nhdsWithin_le_nhds (s := Ioi 0))).and
    (((eventually_lt_nhds hL).filter_mono nhdsWithin_le_nhds).and
      eventually_mem_nhdsWithin)).exists
  have hp' : 0 < q := hp
  have hzero : speedAt κ m A F (q,0) = 0 := by simp [speedAt, Momentum.velocityVec]
  have hr := Momentum.radius_pos hk (hm.trans_le (potential_floor hA.le F q))
  refine ⟨(q,0),hu,by simpa using hr,hp',?_,?_,?_⟩
  · change (q ^ 2 + speedAt κ m A F (q,0) ^ 2) * Real.exp (rate A F * T) < cutoff A F
    simpa [hzero] using hq
  · change |speedAt κ m A F (q,0)| * T < q / 2
    rw [hzero, abs_zero, zero_mul]
    exact half_pos hp'
  · change |speedAt κ m A F (q,0)| < A / (8 * F ^ 2) * q * T
    rw [hzero, abs_zero]
    positivity

theorem patch_positive (hk : 0 < κ) (hm : 0 < m) (hA : 0 < A) (hF : 0 < F)
    (hT : 0 < T) :
    0 < Law.law (Law.period (2 * Real.pi * F))
      (fun q => Momentum.radius κ (potential m A F q)) (2 * Real.pi ^ 2)
      (patch κ m A F T) := by
  have hV : ∀ q, 0 < potential m A F q := fun q => hm.trans_le (potential_floor hA.le F q)
  have hr : Continuous (fun q => Momentum.radius κ (potential m A F q)) :=
    continuous_const.div (potential_C2 m A F).continuous (fun q => (hV q).ne')
  have hpos := Law.period_patch_positive (L := 2 * Real.pi * F) hr.measurable
    (show 0 < 2 * Real.pi ^ 2 by positivity) (patch_open hk hm hA) (patch_nonempty hk hm hA hF hT)
    (fun _ hz => Law.mem_strip.mpr hz.2.1)
    (fun z hz => ⟨⟨(show 0 < z.1 from hz.2.2.1).le,hz.1⟩,mem_univ _⟩)
  rw [Law.law, smul_apply, smul_eq_mul]
  exact ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top) hpos.ne'

/-- The normalized canonical measure assigns positive probability to an
open patch whose every mark has both required outward solutions. -/
theorem positive_exits (hk : 0 < κ) (hm : 0 < m) (hA : 0 < A) (hF : 0 < F)
    (hwide : 12 ≤ κ * F ^ 2) (hsmall : m ≤ A / (80 * κ * F ^ 2)) (N : ℝ) :
    ∃ T > (1 : ℝ), Real.exp N < 1 + κ * A * T ^ 2 / 12 ∧
      IsOpen (patch κ m A F T) ∧
      0 < Law.law (Law.period (2 * Real.pi * F))
        (fun q => Momentum.radius κ (potential m A F q)) (2 * Real.pi ^ 2)
        (patch κ m A F T) ∧
      ∀ z ∈ patch κ m A F T, ∃ b : State, Datum κ (potential m A F) z b ∧
        Outward κ m A F T b ∧ Outward κ m A F T (reverseDatum b) := by
  obtain ⟨T,ht,hT,hN⟩ := choose_time hk hm hA N
  refine ⟨T,ht,hN,patch_open hk hm hA,patch_positive hk hm hA hF hT.1,?_⟩
  intro z hz
  have hb := patch_datum hk hm hA hz
  exact ⟨_,hb,both_exits hk hm hA hF hwide hsmall hT hb.2.2.1 hb.2.1 hb.2.2.2.2.1 hz.2.2⟩

end PC6472.Boundary
