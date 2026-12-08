module
public import Codimension.GaussianHessianTail
public import Codimension.TorusGreenImageIntegral
public import Codimension.NewtonHeatTail
import Mathlib.Tactic

@[expose] public section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped RealInnerProductSpace Topology

namespace Codimension

local notation "HessianOp" n => (Ambient n →L[ℝ] Ambient n →L[ℝ] ℝ)
noncomputable local instance euclidTailHessianNormedGroup {n : ℕ} : NormedAddCommGroup (HessianOp n) :=
  ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance euclidTailHessianNormedSpace {n : ℕ} : NormedSpace ℝ (HessianOp n) :=
  ContinuousLinearMap.toNormedSpace

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 200000 in
set_option backward.isDefEq.respectTransparency false in
theorem aestronglyMeasurable_gaussianHeatFields_restrict_positive
    (x : Ambient 3) (ν : Measure ℝ) (ht : ∀ᵐ t ∂ν, 0 < t) :
    AEStronglyMeasurable (fun t => gaussianHeatKernel 3 t x) ν ∧
    AEStronglyMeasurable (fun t => fderiv ℝ (gaussianHeatKernel 3 t) x) ν ∧
    AEStronglyMeasurable (fun t => gaussianHeatKernelHessian t x) ν := by
  have hG : Measurable (fun t => gaussianHeatKernel 3 t x) := by
    unfold gaussianHeatKernel
    fun_prop
  let L : HessianOp 3 := innerSL ℝ
  let Q : HessianOp 3 := (L x).smulRight (L x)
  have hH₁ : Measurable (fun t : ℝ => (-gaussianHeatKernel 3 t x/t) • L) :=
    (hG.neg.div measurable_id).smul measurable_const
  have hH₂ : Measurable (fun t : ℝ => (gaussianHeatKernel 3 t x/t^2) • Q) :=
    (hG.div (measurable_id.pow_const 2)).smul measurable_const
  have hH : Measurable (fun t : ℝ => gaussianHeatKernelHessian t x) := hH₁.add hH₂
  have hD : Measurable (fun t => (-gaussianHeatKernel 3 t x/t) • innerSL ℝ x) :=
    (hG.neg.div measurable_id).smul measurable_const
  exact ⟨hG.aestronglyMeasurable,hD.aestronglyMeasurable.congr (ht.mono fun t ht' =>
    (hasFDerivAt_gaussianHeatKernel ht' x).fderiv.symm),hH.aestronglyMeasurable⟩

/-- The Euclidean contribution of times ≥1 has genuine first and second
derivatives on the ball used for the local Green comparison. -/
theorem euclidean_late_heat_hasFDerivAt_twice (x : Ambient 3)
    (hx : x ∈ Metric.ball 0 (1/2:ℝ)) :
    HasFDerivAt (fun z => ∫ t in Ioi (1:ℝ), gaussianHeatKernel 3 t z)
      (∫ t in Ioi (1:ℝ), fderiv ℝ (gaussianHeatKernel 3 t) x) x ∧
    HasFDerivAt (fderiv ℝ (fun z => ∫ t in Ioi (1:ℝ), gaussianHeatKernel 3 t z))
      (∫ t in Ioi (1:ℝ), gaussianHeatKernelHessian t x) x := by
  let ν := (volume : Measure ℝ).restrict (Ioi 1)
  let C := (2*Real.pi)^(-(3:ℝ)/2)
  let B (t : ℝ) := (2*C)*t^(-(3:ℝ)/2)
  have hν : ∀ᵐ t ∂ν, 1 < t := ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi
  have htν : ∀ᵐ t ∂ν, 0 < t := hν.mono fun _ ht => zero_lt_one.trans ht
  have hB : Integrable B ν := by
    exact (integrableOn_Ioi_rpow_of_lt (by norm_num : -(3:ℝ)/2 < -1)
      (by norm_num : (0:ℝ) < 1)).const_mul _
  have hb : ∀ᵐ t ∂ν, ∀ z : Ambient 3, z ∈ Metric.ball 0 (1/2:ℝ) →
      ‖gaussianHeatKernel 3 t z‖ ≤ B t ∧ ‖fderiv ℝ (gaussianHeatKernel 3 t) z‖ ≤ B t ∧
        ‖gaussianHeatKernelHessian t z‖ ≤ B t := by
    filter_upwards [hν] with t ht
    intro z hz
    have hp : 0 < t := zero_lt_one.trans ht
    have hz' : ‖z‖ < 1/2 := by simpa [Metric.mem_ball,dist_zero_right] using hz
    have hp₀ := (gaussianHeatKernel_pos hp z).le
    have hh := gaussianHeatKernel_le_prefactor hp z
    have hP : (2*Real.pi*t)^(-(3:ℝ)/2) = (2*Real.pi)^(-(3:ℝ)/2)*t^(-(3:ℝ)/2) :=
      Real.mul_rpow (by positivity : 0 ≤ 2*Real.pi) hp.le
    norm_num only [Nat.cast_ofNat] at hh
    rw [show -((3:ℝ)/2)=-(3:ℝ)/2 by ring,hP] at hh
    have he : C * t ^ (-(3:ℝ)/2) ≤ B t := by
      have hC : 0 ≤ C := by dsimp [C]; positivity
      exact mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hp.le _)
    have h₁ : ‖z‖/t ≤ 1 := (div_le_iff₀ hp).mpr (by linarith)
    have h₂ : t⁻¹+‖z‖^2/t^2 ≤ 2 := by
      have hZ : ‖z‖^2 ≤ t^2 := by nlinarith only [hz',ht,norm_nonneg z]
      have ht₂ : 0 < t^2 := sq_pos_of_pos hp
      have hU := (div_le_iff₀ ht₂).mpr (by simpa using hZ : ‖z‖^2 ≤ 1*t^2)
      have hV : t⁻¹ ≤ 1 := by rw [← one_div]; exact (div_le_iff₀ hp).mpr (by linarith)
      linarith
    have hc : gaussianHeatKernel 3 t z ≤ C*t^(-(3:ℝ)/2) := hh
    refine ⟨?_,?_,?_⟩
    · rw [Real.norm_of_nonneg hp₀]; exact hc.trans he
    · rw [norm_gaussianHeatKernelGradient_radial hp]
      exact ((mul_le_mul_of_nonneg_left h₁ hp₀).trans_eq (mul_one _)).trans (hc.trans he)
    · refine (norm_gaussianHeatKernelHessian_radial hp z).trans ?_
      calc
        _ ≤ gaussianHeatKernel 3 t z * 2 := mul_le_mul_of_nonneg_left h₂ hp₀
        _ ≤ (C*t^(-(3:ℝ)/2))*2 := mul_le_mul_of_nonneg_right hc (by norm_num)
        _ = B t := by unfold B; ring
  exact hasFDerivAt_integral_and_fderiv_of_local_bounds Metric.isOpen_ball
    (fun z t => gaussianHeatKernel 3 t z) (fun z t => fderiv ℝ (gaussianHeatKernel 3 t) z)
    (fun z t => gaussianHeatKernelHessian t z) B hB
    (fun z _ => (aestronglyMeasurable_gaussianHeatFields_restrict_positive z ν htν).1)
    (fun z _ => (aestronglyMeasurable_gaussianHeatFields_restrict_positive z ν htν).2.1)
    (fun z _ => (aestronglyMeasurable_gaussianHeatFields_restrict_positive z ν htν).2.2)
    (htν.mono fun t ht z _ => (hasFDerivAt_gaussianHeatKernel ht z).differentiableAt.hasFDerivAt)
    (htν.mono fun t ht z _ => hasFDerivAt_fderiv_gaussianHeatKernel ht z)
    hb hx

theorem euclidean_late_heat_hessian_bounded :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ Metric.ball (0 : Ambient 3) (1/2:ℝ),
      ‖fderiv ℝ (fderiv ℝ (fun z => ∫ t in Ioi (1:ℝ), gaussianHeatKernel 3 t z)) x‖ ≤ C := by
  let ν := (volume : Measure ℝ).restrict (Ioi 1)
  let B (t : ℝ) := (3*(2*Real.pi)^(-((3:ℕ):ℝ)/2))*t^(-1-((3:ℕ):ℝ)/2)
  have ha : ∀ᵐ t ∂ν, 1 < t := ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi
  have he (x : Ambient 3) : ∀ᵐ t ∂ν, ‖gaussianHeatKernelHessian t x‖ ≤ B t := by
    filter_upwards [ha] with t ht
    have hh := norm_gaussianHeatKernelHessian_le_largeTime_power (zero_lt_one.trans ht) x
    simpa only [B,neg_div] using hh
  have hb : Integrable B ν := by
    simpa only [B,ν,IntegrableOn,neg_div] using
      integrableOn_largeTime_gaussianHeatKernelHessian_envelope (n := 3) (by norm_num)
  have hn : 0 ≤ ∫ t, B t ∂ν := integral_nonneg_of_ae
    (ha.mono fun t ht => by dsimp [B]; positivity)
  refine ⟨_,hn,?_⟩
  intro x hx
  rw [(euclidean_late_heat_hasFDerivAt_twice x hx).2.fderiv]
  have hm := (aestronglyMeasurable_gaussianHeatFields_restrict_positive x ν
    (ha.mono (fun _ ht => zero_lt_one.trans ht))).2.2
  exact (norm_integral_le_integral_norm _).trans (integral_mono_ae (hb.mono' hm (he x)).norm hb (he x))

end Codimension
