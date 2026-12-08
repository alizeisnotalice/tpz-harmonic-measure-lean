module
public import Codimension.FisherTimeBands
public import Codimension.ProbabilityFixedSource
import Mathlib.Tactic

@[expose] public section
open Set MeasureTheory Filter ContinuousLinearMap
open scoped ENNReal Topology

namespace Codimension

local notation "HessianOp" n => (Ambient n →L[ℝ] Ambient n →L[ℝ] ℝ)
noncomputable local instance {n : ℕ} : NormedAddCommGroup (HessianOp n) :=
  ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance {n : ℕ} : NormedSpace ℝ (HessianOp n) :=
  ContinuousLinearMap.toNormedSpace

theorem measurable_negative_newton_direction {n : ℕ} (μ : Measure (Ambient n))
    {e : Ambient n → Ambient n} (he : Measurable e) :
    Measurable (fun x => -fderiv ℝ (fderiv ℝ (newtonPotential μ)) x (e x) (e x)) := by
  have hEval₁ : Continuous (fun q : (HessianOp n) × Ambient n => q.1 q.2) :=
    continuous_fst.clm_apply continuous_snd
  have hEval₂ : Continuous (fun q : (Ambient n →L[ℝ] ℝ) × Ambient n => q.1 q.2) :=
    continuous_fst.clm_apply continuous_snd
  have hH := measurable_fderiv ℝ (fderiv ℝ (newtonPotential μ))
  exact (hEval₂.measurable.comp ((hEval₁.measurable.comp (hH.prodMk he)).prodMk he)).neg

theorem raw_slab_integrability_and_eq {n : ℕ} (μ : Measure (Ambient n))
    [IsFiniteMeasure μ] {a : ℝ} (ha : 0 < a) {E : Set (Ambient n)} (hE : MeasurableSet E)
    (e : Ambient n → Ambient n)
    (hi : Integrable (fisherSignedHeat μ e) ((volume.restrict (Ioc a 1)).prod (volume.restrict E))) :
    Integrable (fisherRawDirection μ E e) (fisherSlabBase n a) ∧
      (∫ p, fisherRawDirection μ E e p ∂fisherSlabBase n a) =
        ∫ p, fisherSignedHeat μ e p ∂(volume.restrict (Ioc a 1)).prod (volume.restrict E) := by
  let U : Set (ℝ × Ambient n) := Prod.snd ⁻¹' E
  have hU : MeasurableSet U := hE.preimage measurable_snd
  have hrestrict : (fisherSlabBase n a).restrict U =
      (volume.restrict (Ioc a 1)).prod (volume.restrict E) := by
    change ((volume.restrict (Ioc a 1)).prod volume).restrict U = _
    have hUV : U = (univ : Set ℝ) ×ˢ E := by ext p; simp [U]
    rw [hUV,← Measure.prod_restrict,Measure.restrict_univ]
  have heq : fisherRawDirection μ E e =ᵐ[fisherSlabBase n a]
      U.indicator (fisherSignedHeat μ e) := by
    filter_upwards [ae_fisherSlabBase_mem (n := n) a] with p hp
    have ht := ha.trans hp.1
    by_cases hx : p.2 ∈ E
    · have hu : p ∈ U := hx
      simp only [fisherRawDirection,indicator_of_mem hx,indicator_of_mem hu]
      exact (fisherSignedHeat_eq μ e ht p.2).symm
    · have hu : p ∉ U := hx
      simp [fisherRawDirection,indicator_of_notMem hx,indicator_of_notMem hu]
  have hI : Integrable (U.indicator (fisherSignedHeat μ e)) (fisherSlabBase n a) := by
    rw [integrable_indicator_iff hU,IntegrableOn,hrestrict]
    exact hi
  exact ⟨hI.congr heq.symm,(integral_congr_ae heq).trans (by rw [integral_indicator hU,hrestrict])⟩

theorem fisherSlabLength_sq (r : ℝ) :
    fisherSlabLength (r^2) = 2 * Real.log (1/r) := by
  rw [fisherSlabLength,show 1/r^2 = (1/r)^2 by ring,Real.log_pow]
  norm_num

set_option maxHeartbeats 600000 in
set_option backward.isDefEq.respectTransparency false in
/-- Radius-wise estimate for the actual positive curvature of the Newton
potential, before sending the radius to zero. -/
theorem fisher_normalizedCurvature_le {n : ℕ} (hn : 3 ≤ n)
    (μ : Measure (Ambient n)) [IsProbabilityMeasure μ] (hK : IsCompact μ.support)
    {R r δ η : ℝ} (hR : 0 ≤ R) (hr : 0 < r) (hr1 : r < 1)
    (hsupp : μ (Metric.closedBall (0 : Ambient n) R)ᶜ = 0)
    {E : Set (Ambient n)} (hE : MeasurableSet E) (hvol : volume E < ∞)
    {e : Ambient n → Ambient n} (he : Measurable (fun x : E => e x))
    (hunit : ∀ x ∈ E, ‖e x‖ = 1)
    (hsep : ∀ x ∈ E, ∀ y ∈ μ.support, r ≤ dist x y)
    (hd : fisherSlabAverage μ (r^2) ≤ δ+η)
    (hq : hessianEnergySlabAverage μ (r^2) ≤ fisherSlabAverage μ (r^2)+η)
    (hη : 0 ≤ η) (hδη : δ+η ≤ 1) :
    normalizedCurvature μ E e r ≤ ENNReal.ofReal
      (fisherCoefficient n (δ+η) + Real.sqrt η +
        (10*(n:ℝ)*(2:ℝ)^((n:ℝ)/2) +
          ((6/(n:ℝ))*(2*Real.pi)^(-((n:ℝ)/2))) * (volume E).toReal) / fisherSlabLength (r^2)) := by
  obtain ⟨u,hu,huEq⟩ := (MeasurableEmbedding.subtype_coe hE).exists_measurable_extend he
    (fun _ => ⟨0⟩)
  have hue (x : Ambient n) (hx : x ∈ E) : u x = e x :=
    congrFun huEq (⟨x,hx⟩ : E)
  let N (x : Ambient n) := -fderiv ℝ (fderiv ℝ (newtonPotential μ)) x (u x) (u x)
  let P := E ∩ {x | 0 < N x}
  have hP : MeasurableSet P := hE.inter ((measurable_negative_newton_direction μ hu)
    measurableSet_Ioi)
  have hPu (x : Ambient n) (hx : x ∈ P) : ‖u x‖ = 1 := by rw [hue x hx.1]; exact hunit x hx.1
  have hPsep (x : Ambient n) (hx : x ∈ P) (y : Ambient n) := hsep x hx.1 y
  have hPv : volume P ≤ volume E := measure_mono inter_subset_left
  let a := r^2
  let C (v : ℝ≥0∞) := 10*(n:ℝ)*(2:ℝ)^((n:ℝ)/2) +
    ((6/(n:ℝ))*(2*Real.pi)^(-((n:ℝ)/2))) * v.toReal
  have hC : C (volume P) ≤ C (volume E) := by
    unfold C
    exact add_le_add_right (mul_le_mul_of_nonneg_left
      (ENNReal.toReal_mono hvol.ne hPv) (by positivity)) _
  have ha : 0 < a := sq_pos_of_pos hr
  have ha1 : a < 1 := by dsimp [a]; nlinarith
  have hL : 0 < fisherSlabLength a := Real.log_pos (one_lt_one_div ha ha1)
  have hlog : 0 < Real.log (1/r) := Real.log_pos (one_lt_one_div hr hr1)
  obtain ⟨hM,hN,hSum⟩ := fisher_newton_observer_le_main_add_error hn μ hK hP (hPv.trans_lt hvol)
    hu hPu hr hr1 hPsep
  obtain ⟨hraw,hrawEq⟩ := raw_slab_integrability_and_eq μ ha hP u hM
  have hMain := fisher_rawDirection_main_slab_bound hn μ ha ha1 hR hsupp hP
    (hu.comp measurable_subtype_coe) hPu hraw hd hq hη hδη
  rw [hrawEq] at hMain
  have hposLin : (∫⁻ x in E, positiveDirectionalCurvature μ x (e x)) =
      ∫⁻ x in P, ENNReal.ofReal (N x) := by
    let U := {x : Ambient n | 0 < N x}
    have hU : MeasurableSet U := (measurable_negative_newton_direction μ hu) measurableSet_Ioi
    rw [← show (volume.restrict E).restrict U = volume.restrict P by
      rw [Measure.restrict_restrict hU]; congr 1; exact inter_comm _ _]
    rw [← lintegral_indicator hU]
    apply setLIntegral_congr_fun hE
    intro x hx
    change positiveDirectionalCurvature μ x (e x) = _
    rw [← hue x hx]
    by_cases hp : 0 < N x
    · change ENNReal.ofReal (N x) = U.indicator (fun y => ENNReal.ofReal (N y)) x
      exact (indicator_of_mem (show x ∈ U from hp) (fun y => ENNReal.ofReal (N y))).symm
    · change ENNReal.ofReal (N x) = U.indicator (fun x => ENNReal.ofReal (N x)) x
      rw [ENNReal.ofReal_eq_zero.mpr (le_of_not_gt hp),indicator_of_notMem (show x ∉ U from hp)]
  have hNN : ∀ᵐ x ∂volume.restrict P, 0 ≤ N x :=
    (ae_restrict_mem hP).mono fun _ hx => hx.2.le
  rw [normalizedCurvature,hposLin,← ofReal_integral_eq_lintegral_ofReal hN hNN,
    ← ENNReal.ofReal_div_of_pos hlog]
  apply ENNReal.ofReal_le_ofReal
  rw [← show fisherSlabLength a / 2 = Real.log (1/r) by rw [fisherSlabLength_sq r]; ring]
  rw [div_div_eq_mul_div]
  have hSum' : (∫ x in P, N x) * 2 ≤
      (∫ p, fisherSignedHeat μ u p ∂(volume.restrict (Ioc a 1)).prod (volume.restrict P))
      + C (volume E) := by
    rw [mul_comm]
    change 2 * (∫ x in P, N x) ≤ _
    exact hSum.trans (add_le_add_right hC _)
  have hNorm := (div_le_div_of_nonneg_right hSum' hL.le)
  rw [add_div] at hNorm
  change (∫ x in P, N x) * 2 / fisherSlabLength a ≤
    fisherCoefficient n (δ+η) + Real.sqrt η + C (volume E) / fisherSlabLength a
  linarith

end Codimension
