module

public import Codimension.GreenRepresentation
public import Codimension.NewtonKernelRegularity
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.Order.Lattice
import Mathlib.Tactic

@[expose] public section

/-! The continuous Green representative off the pole and exit frontier. -/

open MeasureTheory Set Filter Harmonic
open scoped ENNReal NNReal Topology

namespace Codimension

/-- The representative obtained by subtracting the Newton potential of
harmonic measure from the free Newton kernel. -/
noncomputable def greenNewton {n : ℕ} (D : Set (Ambient n)) (pole x : Ambient n) : ℝ :=
  newtonKernel n (x - pole) - newtonPotential (harmonicMeasure D pole) x

/-- Newton potentials of finite measures carried by a closed set are
continuous at every point of the complement. -/
theorem continuousAt_newtonPotential_off_closed {n : ℕ} (hn : 3 ≤ n)
    (σ : Measure (Ambient n)) [IsFiniteMeasure σ] {K : Set (Ambient n)}
    (hK : IsClosed K) (hσ : σ Kᶜ = 0) {x : Ambient n} (hx : x ∉ K) :
    ContinuousAt (newtonPotential σ) x := by
  obtain ⟨R, hR, hball⟩ := Metric.isOpen_iff.mp hK.isOpen_compl x hx
  let r := R / 2
  have hr : 0 < r := half_pos hR
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hΓ := Real.Gamma_pos_of_pos (show 0 < (n : ℝ) / 2 by linarith)
  have hden : 0 ≤ ((n : ℝ) - 2) * unitSphereArea n := by
    unfold unitSphereArea
    exact mul_nonneg (by linarith) (by positivity)
  let M := r ^ (2 - (n : ℝ)) / (((n : ℝ) - 2) * unitSphereArea n)
  have hae : ∀ᵐ y ∂σ, y ∈ K := ae_iff.mpr hσ
  unfold newtonPotential
  refine continuousAt_of_dominated (bound := fun _ => M) ?_ ?_ (integrable_const M) ?_
  · exact Eventually.of_forall fun z =>
      ((measurable_newtonKernel n).comp (measurable_const.sub measurable_id)).aestronglyMeasurable
  · filter_upwards [Metric.ball_mem_nhds x hr] with z hz
    filter_upwards [hae] with y hy
    have hxy : R ≤ dist y x :=
      le_of_not_gt fun hlt => hball (Metric.mem_ball.mpr hlt) hy
    have hz' : dist z x < r := hz
    have htri := dist_triangle y z x
    have hzy : r ≤ ‖z - y‖ := by
      rw [← dist_eq_norm, dist_comm z y]
      dsimp [r] at hz' ⊢
      linarith
    rw [Real.norm_eq_abs, abs_of_nonneg (newtonKernel_nonneg hn _)]
    unfold newtonKernel
    exact div_le_div_of_nonneg_right (Real.rpow_le_rpow_of_nonpos hr hzy (by linarith)) hden
  · filter_upwards [hae] with y hy
    have hxy : x - y ≠ 0 := sub_ne_zero.mpr (fun he => hx (he ▸ hy))
    have hinner : ContinuousAt (fun z : Ambient n => z - y) x := by fun_prop
    exact ContinuousAt.comp' (f := fun z : Ambient n => z - y) (x := x)
      (contDiffAt_newtonKernel (k := 0) hxy).continuousAt hinner

theorem continuousOn_greenNewton_off_frontier {n : ℕ} (hn : 3 ≤ n)
    (pole : Ambient n) {D : Set (Ambient n)} (hD : IsOpen D)
    (hb : Bornology.IsBounded D) (hp : pole ∈ D) :
    ContinuousOn (greenNewton D pole) (frontier D ∪ {pole})ᶜ := by
  let := harmonicMeasure_isProbabilityMeasure (show 0 < n by omega) pole hD hb
  intro x hx
  have hnot : x ∉ frontier D := fun h => hx (Or.inl h)
  have hne : x ≠ pole := fun h => hx (Or.inr h)
  have hP := continuousAt_newtonPotential_off_closed hn (harmonicMeasure D pole)
    isClosed_frontier (harmonicMeasure_frontier_compl hD hp) hnot
  have hinner : ContinuousAt (fun z : Ambient n => z - pole) x := by fun_prop
  have hF := ContinuousAt.comp' (f := fun z : Ambient n => z - pole) (x := x)
    (contDiffAt_newtonKernel (k := 0) (sub_ne_zero.mpr hne)).continuousAt hinner
  exact (hF.sub hP).continuousWithinAt

theorem greenNewton_nonneg_ae {n : ℕ} (hn : 3 ≤ n) (pole : Ambient n)
    {D : Set (Ambient n)} (hD : IsOpen D) (hb : Bornology.IsBounded D) :
    ∀ᵐ x ∂(volume : Measure (Ambient n)), 0 ≤ greenNewton D pole x := by
  filter_upwards [occupationGreenDensity_eq_newton_ae hn pole hD hb] with x hx
  change occupationGreenDensity D pole x = greenNewton D pole x at hx
  rw [← hx]
  unfold occupationGreenDensity
  positivity

theorem occupationGreenDensity_eq_zero_ae_off {n : ℕ} (hn : 0 < n) (pole : Ambient n)
    {D : Set (Ambient n)} (hD : IsOpen D) (hb : Bornology.IsBounded D) :
    occupationGreenDensity D pole =ᵐ[(volume : Measure (Ambient n)).restrict Dᶜ] 0 := by
  let ν : Measure (Ambient n) := volume
  let κ := killedOccupation D pole
  let := killedOccupation_isFiniteMeasure hn pole hD hb
  let g := κ.rnDeriv ν
  have hg : Measurable g := Measure.measurable_rnDeriv κ ν
  have hzero : (∫⁻ x in Dᶜ, g x ∂ν) = 0 := by
    rw [← withDensity_apply _ hD.measurableSet.compl, Measure.withDensity_rnDeriv_eq _ _
      (killedOccupation_absolutelyContinuous pole hD), killedOccupation_compl_domain pole hD]
  filter_upwards [(lintegral_eq_zero_iff hg).mp hzero] with x hx
  unfold occupationGreenDensity
  change (g x).toReal / 2 = 0
  simp [hx]

theorem greenNewton_nonneg_off_frontier {n : ℕ} (hn : 3 ≤ n) (pole : Ambient n)
    {D : Set (Ambient n)} (hD : IsOpen D) (hb : Bornology.IsBounded D) (hp : pole ∈ D) :
    ∀ x ∈ (frontier D ∪ {pole})ᶜ, 0 ≤ greenNewton D pole x := by
  let U := (frontier D ∪ {pole})ᶜ
  let f := greenNewton D pole
  have hU : IsOpen U := (isClosed_frontier.union isClosed_singleton).isOpen_compl
  have hf : ContinuousOn f U := continuousOn_greenNewton_off_frontier hn pole hD hb hp
  have hae : (fun x => max (f x) 0) =ᵐ[(volume : Measure (Ambient n)).restrict U] f :=
    (ae_restrict_of_ae (greenNewton_nonneg_ae hn pole hD hb)).mono (fun _ h => max_eq_left h)
  have hmax : ContinuousOn (fun x => max (f x) 0) U := hf.sup continuousOn_const
  exact fun x hx => (le_max_right (f x) 0).trans_eq
    (Measure.eqOn_open_of_ae_eq hae hU hmax hf hx)

theorem greenNewton_eq_zero_off_closure {n : ℕ} (hn : 3 ≤ n) (pole : Ambient n)
    {D : Set (Ambient n)} (hD : IsOpen D) (hb : Bornology.IsBounded D) (hp : pole ∈ D) :
    EqOn (greenNewton D pole) 0 (closure D)ᶜ := by
  have hsub : (closure D)ᶜ ⊆ (frontier D ∪ {pole})ᶜ := by
    intro x hx hy
    rcases hy with hfront | hpole
    · exact hx (frontier_subset_closure hfront)
    · exact hx (hpole.symm ▸ subset_closure hp)
  have hae := ae_restrict_of_ae (s := (closure D)ᶜ)
    (occupationGreenDensity_eq_newton_ae hn pole hD hb)
  have hzero := ae_restrict_of_ae_restrict_of_subset
    (compl_subset_compl.mpr (subset_closure (s := D)))
    (occupationGreenDensity_eq_zero_ae_off (show 0 < n by omega) pole hD hb)
  have heq : greenNewton D pole =ᵐ[(volume : Measure (Ambient n)).restrict (closure D)ᶜ] 0 := by
    filter_upwards [hae, hzero] with x hx₁ hx₂
    exact hx₁.symm.trans hx₂
  exact Measure.eqOn_open_of_ae_eq heq isClosed_closure.isOpen_compl
    ((continuousOn_greenNewton_off_frontier hn pole hD hb hp).mono hsub) continuousOn_const

/-- The Green density in the nonnegative occupation identity, with the
Brownian normalization of equation (2.1). -/
theorem lintegral_killedOccupation_eq_twice_greenDensity {n : ℕ} (hn : 0 < n)
    (pole : Ambient n) {D : Set (Ambient n)} (hD : IsOpen D) (hb : Bornology.IsBounded D)
    (f : Ambient n → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ x, f x ∂killedOccupation D pole =
      ∫⁻ x, ENNReal.ofReal (2 * occupationGreenDensity D pole x) * f x := by
  let ν : Measure (Ambient n) := volume
  let κ := killedOccupation D pole
  let := killedOccupation_isFiniteMeasure hn pole hD hb
  change ∫⁻ x, f x ∂κ = _
  rw [← Measure.withDensity_rnDeriv_eq κ ν (killedOccupation_absolutelyContinuous pole hD),
    lintegral_withDensity_eq_lintegral_mul ν (Measure.measurable_rnDeriv _ _) hf]
  apply lintegral_congr_ae
  filter_upwards [Measure.rnDeriv_lt_top κ ν] with x hx
  unfold occupationGreenDensity
  change κ.rnDeriv ν x * f x = ENNReal.ofReal (2 * ((κ.rnDeriv ν x).toReal / 2)) * f x
  rw [show 2 * ((κ.rnDeriv ν x).toReal / 2) = (κ.rnDeriv ν x).toReal by ring,
    ENNReal.ofReal_toReal hx.ne]

/-- The potential correction is nonnegative, so the free pole term bounds
the Green representative from above. -/
theorem greenNewton_le_kernel {n : ℕ} (hn : 3 ≤ n)
    (D : Set (Ambient n)) (pole x : Ambient n) :
    greenNewton D pole x ≤ newtonKernel n (x - pole) := by
  apply sub_le_self
  exact integral_nonneg fun _ => newtonKernel_nonneg hn _

/-- The free Newtonian pole diverges along the punctured neighborhood. -/
theorem tendsto_newtonKernel_at_pole {n : ℕ} (hn : 3 ≤ n) (p : Ambient n) :
    Tendsto (fun x => newtonKernel n (x - p)) (𝓝[{p}ᶜ] p) atTop := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hnorm : Tendsto (fun x : Ambient n => ‖x - p‖) (𝓝[{p}ᶜ] p) (𝓝[>] (0 : ℝ)) := by
    rw [show 𝓝[>] (0 : ℝ) = 𝓝 (0 : ℝ) ⊓ 𝓟 (Ioi 0) from rfl, tendsto_inf]
    constructor
    · have hcont : Continuous (fun x : Ambient n => ‖x - p‖) := by fun_prop
      simpa using (hcont.tendsto p).mono_left nhdsWithin_le_nhds
    · apply tendsto_principal.mpr
      filter_upwards [self_mem_nhdsWithin] with x hx
      exact norm_pos_iff.mpr (sub_ne_zero.mpr hx)
  have hpow := (tendsto_rpow_neg_nhdsGT_zero
    (show (2 - (n : ℝ)) < 0 by linarith)).comp hnorm
  have hΓ := Real.Gamma_pos_of_pos (show 0 < (n : ℝ) / 2 by linarith)
  have hden : 0 < ((n : ℝ) - 2) * unitSphereArea n := by
    unfold unitSphereArea
    exact mul_pos (by linarith) (by positivity)
  exact hpow.atTop_div_const hden

theorem greenNewton_pos_near_pole {n : ℕ} (hn : 3 ≤ n) {p : Ambient n}
    {D : Set (Ambient n)} (hD : IsOpen D) (hb : Bornology.IsBounded D) (hp : p ∈ D) :
    ∀ᶠ x in 𝓝[{p}ᶜ] p, 0 < greenNewton D p x := by
  let σ := harmonicMeasure D p
  let : IsProbabilityMeasure σ := harmonicMeasure_isProbabilityMeasure (show 0 < n by omega) p hD hb
  have hnot : p ∉ frontier D :=
    fun hf => disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr hD) hf hp
  have h := continuousAt_newtonPotential_off_closed hn σ isClosed_frontier
    (harmonicMeasure_frontier_compl hD hp) hnot
  let M := newtonPotential σ p + 1
  have hlim : Tendsto (newtonPotential σ) (𝓝[{p}ᶜ] p) (𝓝 (newtonPotential σ p)) :=
    h.tendsto.mono_left nhdsWithin_le_nhds
  have hbound : ∀ᶠ x in 𝓝[{p}ᶜ] p, newtonPotential σ x < M :=
    hlim.eventually (Iio_mem_nhds (lt_add_one _))
  have hpole := (tendsto_atTop.mp (tendsto_newtonKernel_at_pole hn p)) M
  filter_upwards [hbound, hpole] with x hx hlarge
  exact sub_pos.mpr (hx.trans_le hlarge)

end Codimension
