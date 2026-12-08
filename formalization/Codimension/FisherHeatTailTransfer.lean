module
public import Codimension.ShortTimeHessianTail
public import Codimension.GaussianHessianTail
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic

@[expose] public section

open Set MeasureTheory Function InnerProductSpace ContinuousLinearMap
open scoped ENNReal

namespace Codimension

local notation "HessianOp" n => (Ambient n →L[ℝ] Ambient n →L[ℝ] ℝ)

noncomputable local instance {n : ℕ} : NormedAddCommGroup (HessianOp n) :=
  ContinuousLinearMap.toNormedAddCommGroup

noncomputable local instance {n : ℕ} : NormedSpace ℝ (HessianOp n) :=
  ContinuousLinearMap.toNormedSpace

theorem measurable_gaussianHeatKernelHessian_joint (n : ℕ) :
    Measurable (fun p : ℝ × Ambient n => gaussianHeatKernelHessian p.1 p.2) := by
  let L : Ambient n →L[ℝ] Ambient n →L[ℝ] ℝ := innerSL ℝ
  have hG : Measurable (fun p : ℝ × Ambient n => gaussianHeatKernel n p.1 p.2) := by
    unfold gaussianHeatKernel
    fun_prop
  have hL : Continuous (fun z : Ambient n => (L z).smulRight (L z)) :=
    (smulRightL ℝ (Ambient n) (Ambient n →L[ℝ] ℝ)).isBoundedBilinearMap.continuous.comp
      (L.continuous.prodMk L.continuous)
  unfold gaussianHeatKernelHessian
  exact (hG.neg.div measurable_fst).smul measurable_const |>.add
    ((hG.div (measurable_fst.pow_const 2)).smul (hL.measurable.comp measurable_snd))

/-- A jointly measurable representative of the spatial Hessian. -/
noncomputable def fisherConvolutionHessian {n : ℕ} (μ : Measure (Ambient n))
    (p : ℝ × Ambient n) : Ambient n →L[ℝ] Ambient n →L[ℝ] ℝ :=
  ∫ y, gaussianHeatKernelHessian p.1 (p.2-y) ∂μ

theorem fisherConvolutionHessian_eq {n : ℕ} (μ : Measure (Ambient n))
    [IsFiniteMeasure μ] {t : ℝ} (ht : 0 < t) (x : Ambient n) :
    fisherConvolutionHessian μ (t,x) =
      fderiv ℝ (fderiv ℝ (gaussianConvolution μ t)) x :=
  (hasFDerivAt_fderiv_gaussianConvolution μ ht x).fderiv.symm

theorem ofReal_norm_gaussianConvolutionHessian_le {n : ℕ}
    (μ : Measure (Ambient n)) [IsFiniteMeasure μ] {t : ℝ} (ht : 0 < t) (x : Ambient n) :
    ENNReal.ofReal ‖fderiv ℝ (fderiv ℝ (gaussianConvolution μ t)) x‖ ≤
      ∫⁻ y, ENNReal.ofReal ‖gaussianHeatKernelHessian t (x-y)‖ ∂μ := by
  rw [(hasFDerivAt_fderiv_gaussianConvolution μ ht x).fderiv]
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_gaussianHeatKernelHessian μ ht x).norm
    (ae_of_all _ (fun _ => norm_nonneg _))]
  exact ENNReal.ofReal_le_ofReal (norm_integral_le_integral_norm _)

theorem norm_fisherConvolutionHessian_le_time_envelope {n : ℕ}
    (μ : Measure (Ambient n)) [IsProbabilityMeasure μ] {t : ℝ} (ht : 0 < t)
    (x : Ambient n) :
    ‖fisherConvolutionHessian μ (t,x)‖ ≤
      (3 * (2 * Real.pi) ^ (-((n : ℝ) / 2))) * t ^ (-1 - (n : ℝ) / 2) := by
  unfold fisherConvolutionHessian
  apply (norm_integral_le_integral_norm _).trans
  let c : ℝ := (3 * (2 * Real.pi) ^ (-((n : ℝ) / 2))) * t ^ (-1 - (n : ℝ) / 2)
  calc
    _ ≤ ∫ _y : Ambient n, c ∂μ := integral_mono (integrable_gaussianHeatKernelHessian μ ht x).norm
      (integrable_const _) (fun y => norm_gaussianHeatKernelHessian_le_largeTime_power ht (x-y))
    _ = _ := by simp [c]

set_option maxHeartbeats 350000 in
set_option backward.isDefEq.respectTransparency false in
/-- The short-time integrated error is independent of the observer's size. -/
theorem lintegral_short_fisherHeat_convolution {n : ℕ} (hn : 0 < n)
    (μ : Measure (Ambient n)) [IsProbabilityMeasure μ] {r : ℝ} (hr : 0 < r)
    {E : Set (Ambient n)} (hsep : ∀ x ∈ E, ∀ y ∈ μ.support, r ≤ dist x y) :
    (∫⁻ t in Ioo (0:ℝ) (r^2), ∫⁻ x in E,
      ENNReal.ofReal ‖fisherConvolutionHessian μ (t,x)‖) ≤
      ENNReal.ofReal (10 * (n : ℝ) * (2 : ℝ)^((n : ℝ)/2)) := by
  let C : ℝ := 10 * (n : ℝ) * (2 : ℝ)^((n : ℝ)/2)
  have hb (t : ℝ) (ht : 0 < t) :
      (∫⁻ x in E, ENNReal.ofReal ‖fisherConvolutionHessian μ (t,x)‖) ≤
        ENNReal.ofReal (C/r^2) := by
    let K (x y : Ambient n) := ENNReal.ofReal ‖gaussianHeatKernelHessian t (x-y)‖
    have hm : Measurable (fun p : Ambient n × Ambient n => (t,p.1-p.2)) :=
      measurable_const.prodMk (measurable_fst.sub measurable_snd)
    have hK : Measurable (uncurry K) := by
      change Measurable (fun p : Ambient n × Ambient n => ENNReal.ofReal
        ‖gaussianHeatKernelHessian t (p.1-p.2)‖)
      exact ((measurable_gaussianHeatKernelHessian_joint n).comp hm).norm.ennreal_ofReal
    calc
      _ ≤ ∫⁻ x in E, ∫⁻ y, K x y ∂μ := by
        apply lintegral_mono
        intro x
        change ENNReal.ofReal ‖fisherConvolutionHessian μ (t,x)‖ ≤ ∫⁻ y, K x y ∂μ
        rw [fisherConvolutionHessian_eq μ ht x]
        exact ofReal_norm_gaussianConvolutionHessian_le μ ht x
      _ = ∫⁻ y, (∫⁻ x in E, K x y) ∂μ :=
        lintegral_lintegral_swap (μ := volume.restrict E) (ν := μ) hK.aemeasurable
      _ ≤ ∫⁻ _y, ENNReal.ofReal (C/r^2) ∂μ := by
        apply lintegral_mono_ae
        have hae : ∀ᵐ y ∂μ, y ∈ μ.support :=
          ae_iff.mpr (Measure.measure_compl_support (μ := μ))
        filter_upwards [hae] with y hy
        exact lintegral_separated_norm_gaussianHeatKernelHessian_le hn ht hr y
          (fun x hx => hsep x hx y hy)
      _ = _ := by rw [lintegral_const,measure_univ,mul_one]
  calc
    _ ≤ ∫⁻ _t in Ioo (0:ℝ) (r^2), ENNReal.ofReal (C/r^2) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      exact hb t ht.1
    _ = _ := by
      rw [lintegral_const,Measure.restrict_apply_univ,Real.volume_Ioo,sub_zero,
        ← ENNReal.ofReal_mul (by dsimp [C]; positivity)]
      congr 1
      field_simp [hr.ne']
      rfl

set_option maxHeartbeats 350000 in
set_option backward.isDefEq.respectTransparency false in
/-- The long-time tail depends only on the volume of the observer. -/
theorem lintegral_long_fisherHeat_convolution {n : ℕ} (hn : 0 < n)
    (μ : Measure (Ambient n)) [IsProbabilityMeasure μ] (E : Set (Ambient n)) :
    (∫⁻ t in Ioi (1:ℝ), ∫⁻ x in E,
      ENNReal.ofReal ‖fisherConvolutionHessian μ (t,x)‖) ≤
      (volume E) * ENNReal.ofReal ((6 / (n : ℝ)) * (2 * Real.pi)^(-((n : ℝ)/2))) := by
  let G (t : ℝ) := (3 * (2 * Real.pi) ^ (-((n : ℝ) / 2))) * t ^ (-1 - (n : ℝ) / 2)
  have hG : Measurable G := by dsimp [G]; fun_prop
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hGi := integrableOn_largeTime_gaussianHeatKernelHessian_envelope hn
  have hb : (∫⁻ t in Ioi (1:ℝ), ENNReal.ofReal (G t)) =
      ENNReal.ofReal ((6 / (n : ℝ)) * (2 * Real.pi)^(-((n : ℝ)/2))) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hGi]
    · rw [integral_const_mul,integral_Ioi_rpow_of_lt (by linarith : -1-(n:ℝ)/2 < -1) one_pos,
        Real.one_rpow]
      congr 1
      field_simp [hn'.ne']
      ring_nf
      rw [mul_inv_cancel₀ hn'.ne', one_mul]
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact mul_nonneg (by positivity) (Real.rpow_nonneg (one_pos.trans ht).le _)
  calc
    _ ≤ ∫⁻ t in Ioi (1:ℝ), ENNReal.ofReal (G t) * volume E := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [← Measure.restrict_apply_univ (μ := volume) E,← lintegral_const]
      exact lintegral_mono (fun x => ENNReal.ofReal_le_ofReal
        (norm_fisherConvolutionHessian_le_time_envelope μ (one_pos.trans ht) x))
    _ = _ := by rw [lintegral_mul_const _ hG.ennreal_ofReal,hb,mul_comm]

end Codimension
