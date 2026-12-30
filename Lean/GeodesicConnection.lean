import Geodesics
import Mathlib.Tactic.Module

/-!
# The closed FLRW connection in the ambient model

The model is real time times the unit sphere in real four-space. An
ambient derivative along a curve is corrected by a symmetric bilinear
term. Its normal component must cancel the normal component obtained
by differentiating tangency. Metric compatibility determines the rest.

The characterisation is pointwise. All comparisons are on tangent vectors,
so no choice of an extension off the sphere enters the uniqueness result.
-/

noncomputable section
namespace PC6472.Geodesics
open Set Filter Topology
open scoped RealInnerProductSpace

abbrev Ambient := ℝ × Space
abbrev Correction := Ambient → Ambient → Ambient → Ambient
def event (b : State) : Ambient := (time b, point b)
def velocity (b : State) : Ambient := (u b, w b)
def AtPoint (p v : Ambient) := ⟪p.2, v.2⟫ = 0

def metric (a : ℝ → ℝ) (p v y : Ambient) :=
  -(v.1 * y.1) + a p.1 ^ 2 * ⟪v.2, y.2⟫

def christoffel (a H : ℝ → ℝ) (p v y : Ambient) : Ambient :=
  (a p.1 ^ 2 * H p.1 * ⟪v.2, y.2⟫,
   ⟪v.2, y.2⟫ • p.2 + (H p.1 * v.1) • y.2 + (H p.1 * y.1) • v.2)

variable {a H : ℝ → ℝ} {m s : ℝ} {p v y z : Ambient} {Γ Δ : Correction}
  {x : ℝ → State} {D : Set ℝ}

theorem metric_sq (a : ℝ → ℝ) (b : State) :
    metric a (event b) (velocity b) (velocity b) = metricNorm a b := by
  simp only [metric, event, velocity, real_inner_self_eq_norm_sq, metricNorm]
  ring

theorem metric_symmetric (a : ℝ → ℝ) (p v y : Ambient) :
    metric a p v y = metric a p y v := by
  unfold metric
  rw [mul_comm v.1, real_inner_comm]

theorem metric_sub (a : ℝ → ℝ) (p v y z : Ambient) :
    metric a p (v - y) z = metric a p v z - metric a p y z := by
  simp only [metric, Prod.fst_sub, Prod.snd_sub, inner_sub_left]
  ring

theorem metric_nondegenerate (hc : Background a H m) (hv : AtPoint p v)
    (he : ∀ y, AtPoint p y → metric a p v y = 0) : v = 0 := by
  have ha := hc.positive.trans_le (hc.floor p.1)
  have hz := he (-v.1, v.2) hv
  simp only [metric, real_inner_self_eq_norm_sq] at hz
  have hv1 : v.1 = 0 := by
    nlinarith only [hz, mul_nonneg (sq_nonneg (a p.1)) (sq_nonneg ‖v.2‖)]
  rw [hv1, zero_mul, neg_zero, zero_add] at hz
  have hv2 := (mul_eq_zero.mp hz).resolve_left (pow_pos ha 2).ne'
  exact Prod.ext hv1 (norm_eq_zero.mp (sq_eq_zero_iff.mp hv2))

theorem christoffel_symmetric (a H : ℝ → ℝ) (p v y : Ambient) :
    christoffel a H p v y = christoffel a H p y v := by
  unfold christoffel
  rw [real_inner_comm v.2 y.2, add_right_comm]

theorem christoffel_linear (a H : ℝ → ℝ) (p v y z : Ambient) (c : ℝ) :
    christoffel a H p (c • v + y) z =
      c • christoffel a H p v z + christoffel a H p y z := by
  have hf : ∀ d : Ambient, (c • d).1 = c * d.1 := fun _ => rfl
  have hs : ∀ d : Ambient, (c • d).2 = c • d.2 := fun _ => rfl
  apply Prod.ext
  · simp only [christoffel, Prod.fst_add, Prod.snd_add, hs, hf,
      inner_add_left, real_inner_smul_left]
    ring
  · simp only [christoffel, Prod.fst_add, Prod.snd_add, hs, hf,
      inner_add_left, real_inner_smul_left]
    module

/-- The normal equation expresses preservation of tangency, symmetry is
the torsion-free condition, and the last equation differentiates the
ambient metric while holding the last two arguments fixed. -/
structure LeviCivitaAt (a : ℝ → ℝ) (Γ : Correction) (p : Ambient) : Prop where
  normal : ∀ v y, AtPoint p v → AtPoint p y → ⟪p.2, (Γ p v y).2⟫ = ⟪v.2, y.2⟫
  symmetry : ∀ v y, AtPoint p v → AtPoint p y → Γ p v y = Γ p y v
  compatible : ∀ v y z, AtPoint p v → AtPoint p y → AtPoint p z →
    HasDerivAt (fun r : ℝ => metric a (p + r • v) y z)
      (metric a p (Γ p v y) z + metric a p y (Γ p v z)) 0

def LeviCivita (a : ℝ → ℝ) (Γ : Correction) :=
  ∀ p : Ambient, ‖p.2‖ = 1 → LeviCivitaAt a Γ p

theorem connection (hc : Background a H m) : LeviCivita a (christoffel a H) := by
  intro p hp
  constructor
  · intro v y hv hy
    unfold AtPoint at hv hy
    simp [christoffel, inner_add_right, real_inner_smul_right, hv, hy,
      hp]
  · intro v y _ _
    exact christoffel_symmetric _ _ _ _ _
  · intro v y z hv hy hz
    unfold AtPoint at hv hy hz
    have ht := ((hasDerivAt_id' (0 : ℝ)).mul_const v.1).const_add p.1
    have hd := (((hc.rate _).comp 0 ht).fun_pow 2).mul_const ⟪y.2,z.2⟫
    apply (hd.const_add (-(y.1 * z.1))).congr_deriv
    have hy' := inner_eq_zero_symm.mp hy
    simp only [metric, christoffel, Function.comp_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one,
      zero_mul, add_zero, one_mul, inner_add_right, inner_add_left, real_inner_smul_right,
      real_inner_smul_left, hz, hy', real_inner_comm v.2 y.2]
    ring

/-- Koszul cancellation on tangent vectors. -/
theorem LeviCivitaAt.unique (hc : Background a H m)
    (hΓ : LeviCivitaAt a Γ p) (hΔ : LeviCivitaAt a Δ p)
    (hv : AtPoint p v) (hy : AtPoint p y) : Γ p v y = Δ p v y := by
  apply sub_eq_zero.mp
  apply metric_nondegenerate hc (p := p)
  · unfold AtPoint
    rw [Prod.snd_sub, inner_sub_right, hΓ.normal v y hv hy, hΔ.normal v y hv hy, sub_self]
  intro z hz
  have h1 := (hΓ.compatible v y z hv hy hz).unique (hΔ.compatible v y z hv hy hz)
  have h2 := (hΓ.compatible y v z hy hv hz).unique (hΔ.compatible y v z hy hv hz)
  have h3 := (hΓ.compatible z v y hz hv hy).unique (hΔ.compatible z v y hz hv hy)
  rw [metric_symmetric a p y, metric_symmetric a p y (Δ p v z)] at h1
  rw [hΓ.symmetry y v hy hv, hΔ.symmetry y v hy hv, metric_symmetric a p v,
    metric_symmetric a p v (Δ p y z)] at h2
  rw [hΓ.symmetry z v hz hv, hΓ.symmetry z y hz hy, hΔ.symmetry z v hz hv,
    hΔ.symmetry z y hz hy, metric_symmetric a p v, metric_symmetric a p v (Δ p y z)] at h3
  rw [metric_sub]
  linarith only [h1, h2, h3]

/-- A tangent field has tangent covariant derivative. -/
theorem LeviCivitaAt.tangent_derivative {P Y : ℝ → Ambient} {v y' : Ambient}
    (hΓ : LeviCivitaAt a Γ (P s)) (hp : HasDerivAt P v s) (hy : HasDerivAt Y y' s)
    (hv : AtPoint (P s) v) (ht : ∀ᶠ t in 𝓝 s, AtPoint (P t) (Y t)) :
    AtPoint (P s) (y' + Γ (P s) v (Y s)) := by
  have hd := (hasFDerivAt_snd.comp_hasDerivAt s hp).inner ℝ
    (hasFDerivAt_snd.comp_hasDerivAt s hy)
  have hz : HasDerivAt (fun t => ⟪(P t).2, (Y t).2⟫) 0 s :=
    (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq ht
  unfold AtPoint
  rw [Prod.snd_add, inner_add_right, hΓ.normal _ _ hv ht.self_of_nhds]
  exact hd.unique hz

/-- A parametrised curve has vanishing covariant acceleration. -/
def Affine (Γ : Correction) (x : ℝ → State) (D : Set ℝ) : Prop :=
  ∀ s ∈ D, Tangent (x s) ∧
    HasDerivAt (event ∘ x) (velocity (x s)) s ∧
    HasDerivAt (velocity ∘ x) (-(Γ (event (x s)) (velocity (x s)) (velocity (x s)))) s

theorem acceleration (hc : Background a H m) (hΓ : LeviCivita a Γ)
    {b : State} (hb : Tangent b) :
    -(Γ (event b) (velocity b) (velocity b)) = velocity (field a H b) := by
  have hp : ‖(event b).2‖ = 1 := hb.1
  have hv : AtPoint (event b) (velocity b) := hb.2
  rw [(hΓ _ hp).unique hc (connection hc _ hp) hv hv]
  apply Prod.ext
  · simp only [Prod.fst_neg, christoffel, event, velocity, real_inner_self_eq_norm_sq,
      field, u, w]
  · simp only [Prod.snd_neg, christoffel, event, velocity, real_inner_self_eq_norm_sq,
      field, u, w]
    module

theorem affine_iff (hc : Background a H m) (hΓ : LeviCivita a Γ) :
    Affine Γ x D ↔ Geodesic a H x D := by
  constructor
  · intro hx s hs
    obtain ⟨hb, hp, hv⟩ := hx s hs
    rw [acceleration hc hΓ hb] at hv
    have ht := hasFDerivAt_fst.comp_hasDerivAt s hp
    have hu := hasFDerivAt_fst.comp_hasDerivAt s hv
    have hq := hasFDerivAt_snd.comp_hasDerivAt s hp
    have hw := hasFDerivAt_snd.comp_hasDerivAt s hv
    exact ⟨hb, ht.prodMk (hu.prodMk (hq.prodMk hw))⟩
  · intro hx s hs
    obtain ⟨hb, hd⟩ := hx s hs
    refine ⟨hb, hd.time_deriv.prodMk hd.point_deriv, ?_⟩
    rw [acceleration hc hΓ hb]
    exact hd.u_deriv.prodMk hd.w_deriv

theorem affine_complete (hc : Background a H m) (hΓ : LeviCivita a Γ)
    (ho : IsOpen D) (hd : IsPreconnected D) (hne : D.Nonempty) (hx : Affine Γ x D) :
    ∃! y : ℝ → State, Affine Γ y univ ∧ EqOn y x D := by
  obtain ⟨y, ⟨hy, he⟩, hu⟩ := extend hc ho hd hne ((affine_iff hc hΓ).mp hx)
  exact ⟨y, ⟨(affine_iff hc hΓ).mpr hy, he⟩,
    fun z hz => hu z ⟨(affine_iff hc hΓ).mp hz.1, hz.2⟩⟩

/-- Metric compatibility with both input vector fields allowed to vary.
The two corrected derivatives in the result are tangent whenever the
fields are tangent near s, by tangent_derivative. -/
theorem metric_along_curve (hc : Background a H m) (hΓ : LeviCivita a Γ)
    {P Y Z : ℝ → Ambient} {v y' z' : Ambient} (hp : ‖(P s).2‖ = 1)
    (hd : HasDerivAt P v s) (hy : HasDerivAt Y y' s) (hz : HasDerivAt Z z' s)
    (hv : AtPoint (P s) v) (ht : AtPoint (P s) (Y s)) (ht' : AtPoint (P s) (Z s)) :
    HasDerivAt (fun t => metric a (P t) (Y t) (Z t))
      (metric a (P s) (y' + Γ (P s) v (Y s)) (Z s) +
       metric a (P s) (Y s) (z' + Γ (P s) v (Z s))) s := by
  have hc' := connection hc _ hp
  rw [(hΓ _ hp).unique hc hc' hv ht, (hΓ _ hp).unique hc hc' hv ht']
  have d₁ := (hasFDerivAt_fst.comp_hasDerivAt s hy).fun_mul
    (hasFDerivAt_fst.comp_hasDerivAt s hz)
  have d₂ := (hasFDerivAt_snd.comp_hasDerivAt s hy).inner ℝ
    (hasFDerivAt_snd.comp_hasDerivAt s hz)
  have d₃ := ((hc.rate _).comp s (hasFDerivAt_fst.comp_hasDerivAt s hd)).fun_pow 2
  apply (d₁.fun_neg.fun_add (d₃.fun_mul d₂)).congr_deriv
  unfold AtPoint at ht ht'
  have ht'' := inner_eq_zero_symm.mp ht
  have cf : ∀ u : Ambient, ContinuousLinearMap.fst ℝ ℝ Space u = u.1 := fun _ => rfl
  have cs : ∀ u : Ambient, ContinuousLinearMap.snd ℝ ℝ Space u = u.2 := fun _ => rfl
  simp only [metric, christoffel, Function.comp_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one,
    Prod.fst_add, Prod.snd_add, cf, cs, inner_add_right, inner_add_left, real_inner_smul_right,
    real_inner_smul_left, ht', ht'', real_inner_comm v.2 (Y s).2]
  ring

/-- The unit time direction with constant spatial point. -/
def comoving : Ambient := (1, 0)

theorem comoving_unit (a : ℝ → ℝ) (p : Ambient) :
    AtPoint p comoving ∧ metric a p comoving comoving = -1 := by
  simp [AtPoint, comoving, metric]

/-- Since the comoving field is constant in ambient coordinates, its
covariant derivative is the connection correction alone. -/
theorem comoving_derivative (hc : Background a H m) (hΓ : LeviCivita a Γ)
    (hp : ‖p.2‖ = 1) (hv : AtPoint p v) :
    Γ p v comoving = (0, H p.1 • v.2) := by
  rw [(hΓ _ hp).unique hc (connection hc _ hp) hv (comoving_unit a p).1]
  simp [christoffel, comoving]

theorem comoving_geodesic (hc : Background a H m) (hΓ : LeviCivita a Γ)
    (hp : ‖p.2‖ = 1) : Γ p comoving comoving = 0 := by
  rw [comoving_derivative hc hΓ hp (comoving_unit a p).1]
  simp [comoving]

/-- The projected expansion of the congruence along a direction with
nonzero spatial part equals the cosmic Hubble rate. The denominator is
the squared spatial projection in the rest frame of the congruence. -/
theorem projected_expansion (hc : Background a H m) (hΓ : LeviCivita a Γ)
    (hp : ‖p.2‖ = 1) (hv : AtPoint p v) (hw : v.2 ≠ 0) :
    metric a p v (Γ p v comoving) /
      (metric a p v comoving ^ 2 + metric a p v v) = H p.1 := by
  have ha := hc.positive.trans_le (hc.floor p.1)
  have hn := norm_pos_iff.mpr hw
  rw [comoving_derivative hc hΓ hp hv]
  have hd : metric a p v comoving ^ 2 + metric a p v v = a p.1 ^ 2 * ‖v.2‖ ^ 2 := by
    simp only [metric, comoving, inner_zero_right, real_inner_self_eq_norm_sq]
    ring
  rw [hd, div_eq_iff (by positivity)]
  simp only [metric, real_inner_smul_right, real_inner_self_eq_norm_sq]
  ring

end PC6472.Geodesics
