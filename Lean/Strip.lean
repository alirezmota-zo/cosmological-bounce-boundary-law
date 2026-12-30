import Law

/-!
# The nonfrozen part of a cut circle chart

The open field interval omits a single meridian. Normalising the momentum
makes the two half-strips rectangular. They can be joined at any noncritical
field value. The meridian and the full zero section have zero area.
-/

noncomputable section
open Set MeasureTheory PC6472.Law
open scoped ENNReal

namespace PC6472.Strip

def domain (L : ℝ) (R G : ℝ → ℝ) : Set (ℝ × ℝ) :=
  {z | z.1 ∈ Ioo 0 L ∧ |z.2| < R z.1 ∧ (z.2 ≠ 0 ∨ G z.1 ≠ 0)}

variable {L W : ℝ} {R G : ℝ → ℝ}

theorem domain_open (L : ℝ) (hr : Continuous R) (hg : Continuous G) :
    IsOpen (domain L R G) :=
  (isOpen_Ioo.preimage continuous_fst).inter
    ((isOpen_lt continuous_snd.abs (hr.comp continuous_fst)).inter
      ((isOpen_ne_fun continuous_snd continuous_const).union
        (isOpen_ne_fun (hg.comp continuous_fst) continuous_const)))

/-- A single noncritical field value suffices to join both momentum signs. -/
theorem unit_connected (h : ∃ x ∈ Ioo 0 L, G x ≠ 0) :
    IsConnected (domain L (fun _ => 1) G) := by
  obtain ⟨x, hx, hg⟩ := h
  have hL : 0 < L := hx.1.trans hx.2
  let U := Ioo 0 L ×ˢ Ioo (0 : ℝ) 1
  let V := Ioo 0 L ×ˢ Ioo (-1 : ℝ) 0
  let B := ({x} : Set ℝ) ×ˢ Ioo (-1 : ℝ) 1
  have hu : IsConnected U := (isConnected_Ioo hL).prod (isConnected_Ioo zero_lt_one)
  have hv : IsConnected V := (isConnected_Ioo hL).prod (isConnected_Ioo (by norm_num))
  have hb : IsConnected B := isConnected_singleton.prod (isConnected_Ioo (by norm_num))
  have hub : IsConnected (U ∪ B) := hu.union
    ⟨(x, 1 / 2), ⟨hx, by norm_num⟩, ⟨rfl, by norm_num⟩⟩ hb
  have hall : IsConnected ((U ∪ B) ∪ V) := hub.union
    ⟨(x, -1 / 2), Or.inr ⟨rfl, by norm_num⟩, ⟨hx, by norm_num⟩⟩ hv
  apply hall.subset_closure
  · rintro ⟨y, p⟩ ((⟨hy, hp⟩ | ⟨hy, hp⟩) | ⟨hy, hp⟩)
    · exact ⟨hy, by rw [abs_of_pos hp.1]; exact hp.2, Or.inl hp.1.ne'⟩
    · have hyx : y = x := hy
      subst y
      exact ⟨hx, abs_lt.mpr hp, Or.inr hg⟩
    · exact ⟨hy, abs_lt.mpr ⟨hp.1, hp.2.trans zero_lt_one⟩, Or.inl hp.2.ne⟩
  · rintro ⟨y, p⟩ ⟨hy, hp, _⟩
    rcases lt_trichotomy 0 p with hpos | hz | hneg
    · exact subset_closure (Or.inl (Or.inl ⟨hy, hpos, (abs_lt.mp hp).2⟩))
    · apply closure_mono (show U ⊆ (U ∪ B) ∪ V from
        fun _ hm => Or.inl (Or.inl hm))
      unfold U
      rw [closure_prod_eq, closure_Ioo hL.ne,
        closure_Ioo (zero_lt_one : (0 : ℝ) < 1).ne]
      exact ⟨Ioo_subset_Icc_self hy, hz.le, hz.symm.le.trans zero_le_one⟩
    · exact subset_closure (Or.inr ⟨hy, (abs_lt.mp hp).1, hneg⟩)

/-- Recover the physical momentum by scaling each fibre continuously. -/
theorem domain_connected (hr : Continuous R) (hp : ∀ x, 0 < R x)
    (h : ∃ x ∈ Ioo 0 L, G x ≠ 0) : IsConnected (domain L R G) := by
  let F : ℝ × ℝ → ℝ × ℝ := fun z => (z.1, z.2 * R z.1)
  have hf : Continuous F := continuous_fst.prodMk (continuous_snd.mul (hr.comp continuous_fst))
  have he : F '' domain L (fun _ => 1) G = domain L R G := by
    ext ⟨x, p⟩
    constructor
    · rintro ⟨⟨y, q⟩, ⟨hy, hq, hg⟩, eq⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
      refine ⟨hy, ?_, hg.imp_left fun hn => mul_ne_zero hn (hp y).ne'⟩
      change |q * R y| < R y
      rw [abs_mul, abs_of_pos (hp y)]
      exact mul_lt_of_lt_one_left (hp y) hq
    · rintro ⟨hx, hq, hg⟩
      refine ⟨(x, p / R x), ⟨hx, ?_, hg.imp_left fun hn => div_ne_zero hn (hp x).ne'⟩, ?_⟩
      · change |p / R x| < 1
        rw [abs_div, abs_of_pos (hp x), div_lt_one (hp x)]
        exact hq
      · exact Prod.ext rfl (div_mul_cancel₀ p (hp x).ne')
  rw [← he]
  exact (unit_connected h).image F hf.continuousOn

/-- Area in the cut chart as a single restriction of planar Lebesgue measure. -/
theorem area_restriction (L W : ℝ) (hm : Measurable R) :
    canonical (period L) R W =
      ENNReal.ofReal W • volume.restrict (strip R ∩ (Ico 0 L ×ˢ univ)) := by
  have he := Measure.prod_restrict (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
    (Ico 0 L) univ
  rw [Measure.restrict_univ] at he
  rw [canonical, period, he, Measure.restrict_restrict (strip_measurable hm),
    Measure.volume_eq_prod ℝ ℝ]

theorem area_ac (L W : ℝ) (hm : Measurable R) : canonical (period L) R W ≪ volume := by
  rw [area_restriction L W hm]
  exact Measure.smul_absolutelyContinuous.trans
    (Measure.absolutelyContinuous_of_le Measure.restrict_le_self)

/-- Removing the cut and frozen data does not change the canonical law. -/
theorem ae_domain (L W : ℝ) (G : ℝ → ℝ) (hm : Measurable R) :
    ∀ᵐ z ∂canonical (period L) R W, z ∈ domain L R G := by
  have hs : ∀ᵐ z ∂canonical (period L) R W, z ∈ strip R ∩ (Ico 0 L ×ˢ univ) := by
    rw [area_restriction L W hm]
    exact Measure.ae_smul_measure (ae_restrict_mem
      ((strip_measurable hm).inter (measurableSet_Ico.prod MeasurableSet.univ))) _
  have hcut : ∀ᵐ z ∂(volume : Measure (ℝ × ℝ)), z.1 ≠ 0 := by
    rw [ae_iff, Measure.volume_eq_prod ℝ ℝ]
    have he : {z : ℝ × ℝ | ¬ z.1 ≠ 0} = ({0} : Set ℝ) ×ˢ univ := by
      ext z
      simp
    rw [he, Measure.prod_prod, measure_singleton, zero_mul]
  have hz : ∀ᵐ z ∂canonical (period L) R W, z.2 ≠ 0 := by
    rw [ae_iff]
    exact zero_section_null _ _ _ (fun _ h => not_not.mp h)
  filter_upwards [hs, hcut.filter_mono (area_ac L W hm).ae_le, hz] with z h hx hp
  exact ⟨⟨lt_of_le_of_ne h.2.1.1 hx.symm, h.2.1.2⟩, mem_strip.mp h.1, Or.inl hp⟩

/-- The a.e. constant supplied by the weak-derivative argument determines the
whole probability, since the omitted part of the chart is null. -/
theorem unique_of_ae_constant (hr : Continuous R) (hp : ∀ x, 0 < R x) (hW : 0 < W)
    {f : ℝ × ℝ → ℝ} {ν : Measure (ℝ × ℝ)} [IsProbabilityMeasure ν]
    (hn : ν = (canonical (period L) R W).withDensity (fun z => ENNReal.ofReal (f z)))
    (hc : ∃ c : ℝ, ∀ᵐ z ∂volume, z ∈ domain L R G → f z = c) :
    ν = law (period L) R W := by
  obtain ⟨c, hc⟩ := hc
  apply unique_constant_density hr.measurable hp (period_integrable L hr) hW hn
    (c := ENNReal.ofReal c)
  filter_upwards [ae_domain L W G hr.measurable,
    hc.filter_mono (area_ac L W hr.measurable).ae_le] with z hz he
  exact congrArg ENNReal.ofReal (he hz)

end PC6472.Strip
