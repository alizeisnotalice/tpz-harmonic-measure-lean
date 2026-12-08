module

public import Codimension.GaussianConvolutionHeat
import Mathlib.Tactic

@[expose] public section

open MeasureTheory Filter Set

namespace Codimension

/-- Inside a radius-`R` source ball, the Gaussian kernel derivative is controlled
by the kernel itself times the radial score bound. -/
theorem norm_gaussianHeatKernelSpatialDeriv_le_mul_kernel_of_norm_le
    {n : ℕ} {v R : ℝ} (hv : 0 < v) {x y : Ambient n} (hy : ‖y‖ ≤ R) :
    ‖gaussianHeatKernelSpatialDeriv v x y‖ ≤
      ((‖x‖ + R) / v) * gaussianHeatKernel n v (x - y) := by
  have hsum : ‖x‖ + ‖y‖ ≤ ‖x‖ + R := by linarith
  have hxy : ‖x - y‖ ≤ ‖x‖ + R := (norm_sub_le x y).trans hsum
  have hp : 0 < gaussianHeatKernel n v (x - y) := gaussianHeatKernel_pos hv _
  have hfac : ‖x - y‖ / v ≤ (‖x‖ + R) / v :=
    div_le_div_of_nonneg_right hxy hv.le
  rw [gaussianHeatKernelSpatialDeriv, norm_smul, innerSL_apply_norm,
    Real.norm_eq_abs, abs_div, abs_neg, abs_of_pos hp, abs_of_pos hv]
  calc
    (gaussianHeatKernel n v (x - y) / v) * ‖x - y‖ =
        (‖x - y‖ / v) * gaussianHeatKernel n v (x - y) := by ring
    _ ≤ ((‖x‖ + R) / v) * gaussianHeatKernel n v (x - y) :=
      mul_le_mul_of_nonneg_right hfac hp.le

/-- A compactly supported finite source has gradient at most its density times
the elementary radial score `(‖x‖+R)/v`. -/
theorem norm_fderiv_gaussianConvolution_le_score_of_ae_norm_le {n : ℕ}
    (μ : Measure (Ambient n)) [IsFiniteMeasure μ] {v R : ℝ} (hv : 0 < v)
    {x : Ambient n} (hsupp : ∀ᵐ y ∂μ, ‖y‖ ≤ R) :
    ‖fderiv ℝ (gaussianConvolution μ v) x‖ ≤
      ((‖x‖ + R) / v) * gaussianConvolution μ v x := by
  rw [(hasFDerivAt_gaussianConvolution_of_finite μ hv x).fderiv]
  let c : ℝ := (‖x‖ + R) / v
  have hk : Integrable (fun y => gaussianHeatKernel n v (x - y)) μ :=
    gaussianHeatKernel_translate_integrable μ hv x
  have hc : Integrable (fun y => c * gaussianHeatKernel n v (x - y)) μ :=
    hk.const_mul c
  calc
    ‖∫ y, gaussianHeatKernelSpatialDeriv v x y ∂μ‖ ≤
        ∫ y, c * gaussianHeatKernel n v (x - y) ∂μ :=
      norm_integral_le_of_norm_le hc
        (hsupp.mono fun y hy => by simpa [c] using
          norm_gaussianHeatKernelSpatialDeriv_le_mul_kernel_of_norm_le hv hy)
    _ = c * ∫ y, gaussianHeatKernel n v (x - y) ∂μ := by
      rw [integral_const_mul]
    _ = ((‖x‖ + R) / v) * gaussianConvolution μ v x := by rfl

/-- Closed-ball support gives the score bound without an implicit tail hypothesis. -/
theorem norm_fderiv_gaussianConvolution_le_score_of_closedBall_compl_eq_zero {n : ℕ}
    (μ : Measure (Ambient n)) [IsFiniteMeasure μ] {v R : ℝ} (hv : 0 < v)
    {x : Ambient n} (hsupp : μ (Metric.closedBall (0 : Ambient n) R)ᶜ = 0) :
    ‖fderiv ℝ (gaussianConvolution μ v) x‖ ≤
      ((‖x‖ + R) / v) * gaussianConvolution μ v x := by
  apply norm_fderiv_gaussianConvolution_le_score_of_ae_norm_le μ hv
  filter_upwards [mem_ae_iff.mpr hsupp] with y hy
  simpa [Metric.mem_closedBall, dist_zero_right] using hy

/-- The normalized score, i.e. the derivative of the log density, obeys the
same compact-source radial bound. -/
theorem norm_fderiv_log_gaussianConvolution_le_score_of_closedBall_compl_eq_zero {n : ℕ}
    (μ : Measure (Ambient n)) [IsFiniteMeasure μ] (hμ : μ ≠ 0) {v R : ℝ} (hv : 0 < v)
    {x : Ambient n} (hsupp : μ (Metric.closedBall (0 : Ambient n) R)ᶜ = 0) :
    ‖fderiv ℝ (fun z => Real.log (gaussianConvolution μ v z)) x‖ ≤ (‖x‖ + R) / v := by
  have hpos : 0 < gaussianConvolution μ v x := gaussianConvolution_pos μ hμ hv x
  have hgrad := norm_fderiv_gaussianConvolution_le_score_of_closedBall_compl_eq_zero
    μ hv (x := x) hsupp
  have hc : 0 ≤ (‖x‖ + R) / v := by
    nlinarith [norm_nonneg (fderiv ℝ (gaussianConvolution μ v) x)]
  rw [(hasFDerivAt_gaussianConvolution_of_finite μ hv x).fderiv] at hgrad
  rw [((hasFDerivAt_gaussianConvolution_of_finite μ hv x).log hpos.ne').fderiv,
    norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos)]
  calc
    (gaussianConvolution μ v x)⁻¹ *
        ‖∫ y, gaussianHeatKernelSpatialDeriv v x y ∂μ‖ ≤
        (gaussianConvolution μ v x)⁻¹ * (((‖x‖ + R) / v) * gaussianConvolution μ v x) :=
      mul_le_mul_of_nonneg_left hgrad (inv_nonneg.mpr hpos.le)
    _ = (‖x‖ + R) / v := by
      field_simp [hpos.ne']

/-- The Hessian kernel is the Gaussian kernel times a quadratic radial factor
on a radius-`R` source ball. -/
theorem norm_gaussianHeatKernelHessian_le_mul_kernel_of_norm_le {n : ℕ} {v R : ℝ}
    (hv : 0 < v) {x y : Ambient n} (hy : ‖y‖ ≤ R) :
    ‖gaussianHeatKernelHessian v (x - y)‖ ≤
      (1 / v + (‖x‖ + R) ^ 2 / v ^ 2) * gaussianHeatKernel n v (x - y) := by
  let L : Ambient n →L[ℝ] Ambient n →L[ℝ] ℝ := innerSL ℝ
  let p := gaussianHeatKernel n v (x - y)
  have hp : 0 < p := gaussianHeatKernel_pos hv _
  have hL : ‖L‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by rw [innerSL_apply_norm, one_mul]
  have hsum : ‖x‖ + ‖y‖ ≤ ‖x‖ + R := by linarith
  have hxy : ‖x - y‖ ≤ ‖x‖ + R := (norm_sub_le x y).trans hsum
  have hR : 0 ≤ R := (norm_nonneg y).trans hy
  have hsq : ‖x - y‖ ^ 2 ≤ (‖x‖ + R) ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (add_nonneg (norm_nonneg _) hR)).mpr hxy
  have hquad : ‖x - y‖ ^ 2 / v ^ 2 ≤ (‖x‖ + R) ^ 2 / v ^ 2 :=
    div_le_div_of_nonneg_right hsq (sq_nonneg v)
  calc
    ‖gaussianHeatKernelHessian v (x - y)‖ ≤
        ‖(-p / v) • L‖ + ‖(p / v ^ 2) • (L (x - y)).smulRight (L (x - y))‖ := by
      change ‖(-p / v) • L + (p / v ^ 2) • (L (x - y)).smulRight (L (x - y))‖ ≤ _
      exact ContinuousLinearMap.opNorm_add_le ((-p / v) • L)
        ((p / v ^ 2) • (L (x - y)).smulRight (L (x - y)))
    _ ≤ ‖-p / v‖ * ‖L‖ + ‖p / v ^ 2‖ * ‖(L (x - y)).smulRight (L (x - y))‖ :=
      add_le_add (ContinuousLinearMap.opNorm_smul_le (-p / v) L)
        (ContinuousLinearMap.opNorm_smul_le (p / v ^ 2) ((L (x - y)).smulRight (L (x - y))))
    _ ≤ p / v + p * (‖x - y‖ ^ 2 / v ^ 2) := by
      have hLz : ‖L (x - y)‖ = ‖x - y‖ := by
        change ‖innerSL ℝ (x - y)‖ = ‖x - y‖
        rw [innerSL_apply_norm]
      rw [ContinuousLinearMap.norm_smulRight_apply, hLz,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_neg, abs_of_pos hp,
        abs_of_pos hv, abs_of_nonneg (div_nonneg hp.le (sq_nonneg _))]
      rw [show p / v ^ 2 * (‖x - y‖ * ‖x - y‖) = p * (‖x - y‖ ^ 2 / v ^ 2) by ring]
      exact add_le_add
        (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hL (div_nonneg hp.le hv.le)) le_rfl
    _ = (1 / v + ‖x - y‖ ^ 2 / v ^ 2) * p := by ring
    _ ≤ (1 / v + (‖x‖ + R) ^ 2 / v ^ 2) * p :=
      mul_le_mul_of_nonneg_right (by simpa [add_comm] using add_le_add_left hquad (1 / v)) hp.le

set_option maxHeartbeats 800000 in
/-- Compact support yields a quadratic-polynomial-times-density Fréchet Hessian bound. -/
theorem norm_fderiv_fderiv_gaussianConvolution_le_hessian_of_closedBall_compl_eq_zero {n : ℕ}
    (μ : Measure (Ambient n)) [IsFiniteMeasure μ] {v R : ℝ} (hv : 0 < v)
    {x : Ambient n} (hsupp : μ (Metric.closedBall (0 : Ambient n) R)ᶜ = 0) :
    ‖fderiv ℝ (fderiv ℝ (gaussianConvolution μ v)) x‖ ≤
      (1 / v + (‖x‖ + R) ^ 2 / v ^ 2) * gaussianConvolution μ v x := by
  rw [(hasFDerivAt_fderiv_gaussianConvolution μ hv x).fderiv]
  let c : ℝ := 1 / v + (‖x‖ + R) ^ 2 / v ^ 2
  let H := fun y : Ambient n => gaussianHeatKernelHessian v (x - y)
  have hk : Integrable (fun y => gaussianHeatKernel n v (x - y)) μ :=
    gaussianHeatKernel_translate_integrable μ hv x
  have hc : Integrable (fun y => c * gaussianHeatKernel n v (x - y)) μ := hk.const_mul c
  calc
    ‖∫ y, H y ∂μ‖ ≤ ∫ y, c * gaussianHeatKernel n v (x - y) ∂μ := by
      apply norm_integral_le_of_norm_le hc
      filter_upwards [mem_ae_iff.mpr hsupp] with y hy
      simpa [H, c, Metric.mem_closedBall, dist_zero_right] using
        norm_gaussianHeatKernelHessian_le_mul_kernel_of_norm_le hv
          (show ‖y‖ ≤ R by simpa [Metric.mem_closedBall, dist_zero_right] using hy)
    _ = c * ∫ y, gaussianHeatKernel n v (x - y) ∂μ := by rw [integral_const_mul]
    _ = (1 / v + (‖x‖ + R) ^ 2 / v ^ 2) * gaussianConvolution μ v x := by rfl

end Codimension
