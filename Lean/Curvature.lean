import GeodesicConnection

/-!
# Curvature of the embedded closed FLRW metric

We use R(v,y)z = ∇ᵥ∇ᵧz − ∇ᵧ∇ᵥz − ∇_[v,y]z. The connection is the
ambient derivative plus the correction from GeodesicConnection. The
curvature formula below differentiates this correction and adds its
commutator. The trace uses the unit time direction and any three
orthonormal spatial axes, scaled by the reciprocal scale factor.
-/

noncomputable section
namespace PC6472.Geodesics
open Set Filter Topology
open scoped RealInnerProductSpace

variable {a H : ℝ → ℝ} {m : ℝ} {p v y z : Ambient}

/-- Only pointwise metric data are needed to compute curvature. -/
structure MetricJet (a H : ℝ → ℝ) (t : ℝ) : Prop where
  positive : 0 < a t
  rate : HasDerivAt a (a t * H t) t
  rateH : DifferentiableAt ℝ H t

theorem Background.jet (hc : Background a H m) (t : ℝ) : MetricJet a H t :=
  ⟨hc.positive.trans_le (hc.floor t), hc.rate t, hc.smooth_H.differentiable (by norm_num) t⟩

def correctionDerivative (Γ : Correction) (p v y z : Ambient) :=
  deriv (fun r : ℝ => Γ (p + r • v) y z) 0

def riemann (Γ : Correction) (p v y z : Ambient) :=
  correctionDerivative Γ p v y z - correctionDerivative Γ p y v z +
  Γ p v (Γ p y z) - Γ p y (Γ p v z)

def accelerationRate (H : ℝ → ℝ) (t : ℝ) := deriv H t + H t ^ 2
def spatialRate (a H : ℝ → ℝ) (t : ℝ) := H t ^ 2 + (a t ^ 2)⁻¹

theorem correction_deriv (p : Ambient) (hc : MetricJet a H p.1) (v y z : Ambient) :
    correctionDerivative (christoffel a H) p v y z =
    (a p.1 ^ 2 * (2 * H p.1 ^ 2 + deriv H p.1) * v.1 * ⟪y.2,z.2⟫,
     ⟪y.2,z.2⟫ • v.2 + (deriv H p.1 * v.1 * y.1) • z.2 +
       (deriv H p.1 * v.1 * z.1) • y.2) := by
  have ht := ((hasDerivAt_id' (0 : ℝ)).mul_const v.1).const_add p.1
  have hx := ((hasDerivAt_id' (0 : ℝ)).smul_const v.2).const_add p.2
  have ha := hc.rate.comp_of_eq 0 ht (by simp)
  have hh := hc.rateH.hasDerivAt.comp_of_eq 0 ht (by simp)
  have h1 := (((ha.fun_pow 2).fun_mul hh).mul_const ⟪y.2,z.2⟫)
  have h2 := (((hx.const_smul ⟪y.2,z.2⟫).fun_add
    ((hh.mul_const y.1).smul_const z.2)).fun_add ((hh.mul_const z.1).smul_const y.2))
  unfold correctionDerivative
  apply HasDerivAt.deriv
  apply (h1.prodMk h2).congr_deriv
  simp only [Function.comp_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one, zero_mul, one_mul,
    add_zero, one_smul]
  congr 1
  ring

/-- Local Levi-Civita conditions at the event, even when the time evolution
is given only near this slice. -/
theorem MetricJet.connection_at (hc : MetricJet a H p.1) (hp : ‖p.2‖ = 1) :
    LeviCivitaAt a (christoffel a H) p := by
  constructor
  · intro v y hv hy
    unfold AtPoint at hv hy
    simp [christoffel, inner_add_right, real_inner_smul_right, hv, hy, hp]
  · intro v y _ _
    exact christoffel_symmetric _ _ _ _ _
  · intro v y z hv hy hz
    unfold AtPoint at hv hy hz
    have ht := ((hasDerivAt_id' (0 : ℝ)).mul_const v.1).const_add p.1
    have hd := (((hc.rate.comp_of_eq 0 ht (by simp)).fun_pow 2).mul_const ⟪y.2,z.2⟫)
    apply (hd.const_add (-(y.1 * z.1))).congr_deriv
    have hy' := inner_eq_zero_symm.mp hy
    simp only [metric, christoffel, Function.comp_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one,
      zero_mul, add_zero, one_mul, inner_add_right, inner_add_left, real_inner_smul_right,
      real_inner_smul_left, hz, hy', real_inner_comm v.2 y.2]
    ring

theorem riemann_formula (hc : MetricJet a H p.1) (hv : AtPoint p v)
    (hy : AtPoint p y) (z : Ambient) :
    riemann (christoffel a H) p v y z =
    (a p.1 ^ 2 * accelerationRate H p.1 * (v.1 * ⟪y.2,z.2⟫ - y.1 * ⟪v.2,z.2⟫),
     (1 + a p.1 ^ 2 * H p.1 ^ 2) • (⟪y.2,z.2⟫ • v.2 - ⟪v.2,z.2⟫ • y.2) +
     (accelerationRate H p.1 * z.1) • (v.1 • y.2 - y.1 • v.2)) := by
  unfold AtPoint at hv hy
  have hv' := inner_eq_zero_symm.mp hv
  have hy' := inner_eq_zero_symm.mp hy
  rw [riemann, correction_deriv p hc, correction_deriv p hc]
  apply Prod.ext
  · simp only [Prod.fst_add, Prod.fst_sub, christoffel, inner_add_right,
      real_inner_smul_right, hv', hy', real_inner_comm v.2 y.2, accelerationRate]
    ring
  · simp only [Prod.snd_add, Prod.snd_sub, christoffel, inner_add_right,
      real_inner_smul_right, hv', hy', real_inner_comm v.2 y.2, accelerationRate]
    module

theorem riemann_tangent (hc : MetricJet a H p.1) (hv : AtPoint p v)
    (hy : AtPoint p y) (z : Ambient) :
    AtPoint p (riemann (christoffel a H) p v y z) := by
  rw [riemann_formula hc hv hy]
  unfold AtPoint at *
  simp [inner_add_right, inner_sub_right, real_inner_smul_right, hv, hy]

/-- An arbitrary orthonormal basis of the ambient four-space with the
unit radial vector first. Its remaining entries constitute a tangent
orthonormal frame for the unit sphere. -/
structure Axes (p : Ambient) where
  basis : OrthonormalBasis (Fin 4) ℝ Space
  radial : basis 0 = p.2

theorem axes_exist (hp : ‖p.2‖ = 1) : Nonempty (Axes p) := by
  let s : Set (Fin 4) := {0}
  let f : Fin 4 → Space := fun _ => p.2
  have ho : Orthonormal ℝ (s.domRestrict f) := by
    refine ⟨fun _ => hp, fun i j hij => ?_⟩
    exact False.elim (hij (Subtype.ext ((mem_singleton_iff.mp i.2).trans
      (mem_singleton_iff.mp j.2).symm)))
  obtain ⟨B, hB⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq
    (by simp [Space]) ho
  exact ⟨B, hB 0 (mem_singleton _)⟩

def Axes.axis (B : Axes p) (i : Fin 3) := B.basis i.succ

def Axes.unit (B : Axes p) (a : ℝ → ℝ) (i : Fin 3) : Ambient :=
  (0, (a p.1)⁻¹ • B.axis i)

theorem Axes.tangent (B : Axes p) (a : ℝ → ℝ) (i : Fin 3) :
    AtPoint p (B.unit a i) := by
  have h := B.basis.orthonormal.inner_eq_zero (Fin.succ_ne_zero i).symm
  rw [B.radial] at h
  unfold AtPoint unit axis
  rw [real_inner_smul_right, h, mul_zero]

theorem Axes.axis_norm (B : Axes p) (i : Fin 3) : ‖B.axis i‖ = 1 :=
  B.basis.orthonormal.norm_eq_one _

theorem Axes.resolve (B : Axes p) (hy : AtPoint p y) (z : Ambient) :
    (∑ i, ⟪y.2, B.axis i⟫ * ⟪B.axis i, z.2⟫) = ⟪y.2,z.2⟫ := by
  have h := B.basis.sum_inner_mul_inner y.2 z.2
  rw [Fin.sum_univ_succ, B.radial, inner_eq_zero_symm.mp hy, zero_mul, zero_add] at h
  exact h

theorem Axes.orthonormal (B : Axes p) (hc : MetricJet a H p.1) (i j : Fin 3) :
    metric a p (B.unit a i) (B.unit a j) = if i = j then 1 else 0 := by
  have ha := hc.positive
  have h := orthonormal_iff_ite.mp B.basis.orthonormal i.succ j.succ
  simp only [metric, unit, axis, real_inner_smul_left, real_inner_smul_right, h, Fin.succ_inj]
  split <;> field_simp <;> norm_num

def ricci (a H : ℝ → ℝ) (B : Axes p) (y z : Ambient) :=
  -metric a p (riemann (christoffel a H) p comoving y z) comoving +
  ∑ i, metric a p (riemann (christoffel a H) p (B.unit a i) y z) (B.unit a i)

def scalarCurvature (a H : ℝ → ℝ) (B : Axes p) :=
  -ricci a H B comoving comoving + ∑ i, ricci a H B (B.unit a i) (B.unit a i)

def einstein (a H : ℝ → ℝ) (B : Axes p) (y z : Ambient) :=
  ricci a H B y z - scalarCurvature a H B / 2 * metric a p y z

theorem ricci_time_term (hc : MetricJet a H p.1) (hy : AtPoint p y) (z : Ambient) :
    -metric a p (riemann (christoffel a H) p comoving y z) comoving =
      a p.1 ^ 2 * accelerationRate H p.1 * ⟪y.2,z.2⟫ := by
  rw [riemann_formula hc (comoving_unit a p).1 hy]
  simp [metric, comoving]

theorem ricci_space_term (hc : MetricJet a H p.1) (B : Axes p)
    (hy : AtPoint p y) (z : Ambient) (i : Fin 3) :
    metric a p (riemann (christoffel a H) p (B.unit a i) y z) (B.unit a i) =
      (1 + a p.1 ^ 2 * H p.1 ^ 2) *
        (⟪y.2,z.2⟫ - ⟪y.2, B.axis i⟫ * ⟪B.axis i, z.2⟫) -
      accelerationRate H p.1 * y.1 * z.1 := by
  have ha := hc.positive
  rw [riemann_formula hc (B.tangent a i) hy]
  simp only [metric, Axes.unit, mul_zero, neg_zero, zero_add, inner_add_left, inner_sub_left,
    real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, B.axis_norm]
  field_simp
  ring

theorem ricci_formula (hc : MetricJet a H p.1) (B : Axes p)
    (hy : AtPoint p y) (z : Ambient) :
    ricci a H B y z =
      (accelerationRate H p.1 + 2 * spatialRate a H p.1) * a p.1 ^ 2 * ⟪y.2,z.2⟫ -
        3 * accelerationRate H p.1 * y.1 * z.1 := by
  have ha := hc.positive
  rw [ricci, ricci_time_term hc hy]
  simp_rw [ricci_space_term hc B hy z]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, B.resolve hy]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat,
    spatialRate]
  field_simp
  ring

theorem Axes.unit_length (B : Axes p) (hc : MetricJet a H p.1) (i : Fin 3) :
    a p.1 ^ 2 * ⟪(B.unit a i).2, (B.unit a i).2⟫ = 1 := by
  have h := B.orthonormal hc i i
  simp only [metric, ite_true, show (B.unit a i).1 = 0 by rfl, mul_zero, neg_zero, zero_add] at h
  exact h

theorem scalar_formula (hc : MetricJet a H p.1) (B : Axes p) :
    scalarCurvature a H B = 6 * (accelerationRate H p.1 + spatialRate a H p.1) := by
  have he : ∀ i, ricci a H B (B.unit a i) (B.unit a i) =
      accelerationRate H p.1 + 2 * spatialRate a H p.1 := by
    intro i
    rw [ricci_formula hc B (B.tangent a i)]
    rw [mul_assoc (_ + _), B.unit_length hc, mul_one, show (B.unit a i).1 = 0 by rfl,
      mul_zero, sub_zero]
  rw [scalarCurvature, ricci_formula hc B (comoving_unit a p).1]
  simp_rw [he]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat,
    comoving, inner_zero_left]
  ring

theorem einstein_formula (hc : MetricJet a H p.1) (B : Axes p)
    (hy : AtPoint p y) (z : Ambient) :
    einstein a H B y z =
      3 * spatialRate a H p.1 * y.1 * z.1 -
      (2 * accelerationRate H p.1 + spatialRate a H p.1) * a p.1 ^ 2 * ⟪y.2,z.2⟫ := by
  rw [einstein, ricci_formula hc B hy, scalar_formula hc B, metric]
  ring

/-- No orientation or additional restriction is imposed on the chosen
spatial axes. Every orthonormal tangent triple occurs. -/
theorem axes_from_triple (hp : ‖p.2‖ = 1) (e : Fin 3 → Space)
    (he : Orthonormal ℝ e) (ht : ∀ i, ⟪p.2, e i⟫ = 0) :
    ∃ B : Axes p, ∀ i, B.axis i = e i := by
  let f : Fin 4 → Space := Fin.cons p.2 e
  have hf : Orthonormal ℝ f := by
    rw [orthonormal_iff_ite]
    intro i j
    cases i using Fin.cases <;> cases j using Fin.cases
    · simp [f, hp]
    · simp [f, ht, fun k : Fin 3 => (Fin.succ_ne_zero k).symm]
    · simp [f, fun k => inner_eq_zero_symm.mp (ht k)]
    · simpa [f] using orthonormal_iff_ite.mp he _ _
  have h : Orthonormal ℝ ((univ : Set (Fin 4)).domRestrict f) :=
    hf.comp _ Subtype.val_injective
  obtain ⟨B, hB⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq
    (by simp [Space]) h
  refine ⟨⟨B, by simpa [f] using hB 0 (mem_univ _)⟩, ?_⟩
  intro i
  change B i.succ = e i
  simpa [f] using hB i.succ (mem_univ _)

theorem Axes.time_orthogonal (B : Axes p) (a : ℝ → ℝ) (i : Fin 3) :
    metric a p comoving (B.unit a i) = 0 := by
  simp [metric, comoving, unit]

theorem Axes.metric_resolution (B : Axes p) (hc : MetricJet a H p.1)
    (hy : AtPoint p y) (z : Ambient) :
    -metric a p y comoving * metric a p comoving z +
      ∑ i, metric a p y (B.unit a i) * metric a p (B.unit a i) z =
      metric a p y z := by
  have ha := hc.positive
  have he : ∀ i, metric a p y (B.unit a i) * metric a p (B.unit a i) z =
      a p.1 ^ 2 * (⟪y.2,B.axis i⟫ * ⟪B.axis i,z.2⟫) := by
    intro i
    simp only [metric, unit, real_inner_smul_right, real_inner_smul_left, mul_zero, zero_mul,
      neg_zero, zero_add]
    field_simp
  simp_rw [he]
  rw [← Finset.mul_sum, B.resolve hy]
  simp [metric, comoving]

theorem frame_independence (hc : MetricJet a H p.1) (B C : Axes p)
    (hy : AtPoint p y) (z : Ambient) :
    ricci a H B y z = ricci a H C y z ∧ scalarCurvature a H B = scalarCurvature a H C ∧
      einstein a H B y z = einstein a H C y z := by
  rw [ricci_formula hc B hy, ricci_formula hc C hy, scalar_formula hc B, scalar_formula hc C,
    einstein_formula hc B hy, einstein_formula hc C hy]
  exact ⟨rfl, rfl, rfl⟩

end PC6472.Geodesics
