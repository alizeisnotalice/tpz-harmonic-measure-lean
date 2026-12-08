module

public import Codimension.GaussianScore
public import Codimension.GaussianConvolutionDerivative
public import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic

@[expose] public section

/-! Identifying the differentiated convolution with the posterior score. -/

open MeasureTheory Set Filter
open scoped BigOperators ENNReal NNReal

namespace Codimension

theorem gaussian_convolution_log_derivative_coordinate
    {n : ℕ} (μ : Measure (Ambient n)) [IsFiniteMeasure μ] (hμ : μ ≠ 0)
    {v : ℝ} (hv : 0 < v) (x : Ambient n) (i : Fin n) :
    fderiv ℝ (fun z => Real.log (gaussianConvolution μ v z)) x
      (EuclideanSpace.basisFun (Fin n) ℝ i) =
      -gaussianScoreNumerator μ v x i / gaussianConvolution μ v x := by
  have hpos := gaussianConvolution_pos μ hμ hv x
  have hdi := integrable_gaussianHeatKernelSpatialDeriv μ hv x
  have hd := hasFDerivAt_gaussianConvolution_of_finite μ hv x
  have hw : Measurable (fun y => ENNReal.ofReal (gaussianHeatKernel n v (x - y))) :=
    ((continuous_gaussianHeatKernel n v).comp
      (continuous_const.sub continuous_id : Continuous fun y : Ambient n => x - y)).measurable.ennreal_ofReal
  have hnum : (∫ y, gaussianHeatKernelSpatialDeriv v x y ∂μ)
      (EuclideanSpace.basisFun (Fin n) ℝ i) = -gaussianScoreNumerator μ v x i := by
    rw [ContinuousLinearMap.integral_apply hdi, gaussianScoreNumerator, gaussianPosteriorWeight,
      integral_withDensity_eq_integral_toReal_smul hw (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
      ← integral_neg]
    apply integral_congr_ae
    refine ae_of_all _ fun y => ?_
    simp only [gaussianHeatKernelSpatialDeriv, smul_apply, smul_eq_mul, innerSL_apply_apply,
      EuclideanSpace.inner_basisFun_real, ENNReal.toReal_ofReal (gaussianHeatKernel_pos hv (x - y)).le]
    ring
  rw [(hd.log hpos.ne').fderiv, smul_apply, hnum, smul_eq_mul, div_eq_mul_inv, mul_comm]

/-- The Fisher information in orthonormal Euclidean coordinates. -/
noncomputable def gaussianFisherInformation {n : ℕ} (μ : Measure (Ambient n)) (v : ℝ) : ℝ≥0∞ :=
  ∫⁻ x : Ambient n, ENNReal.ofReal (gaussianConvolution μ v x *
    ∑ i, (fderiv ℝ (fun z => Real.log (gaussianConvolution μ v z)) x
      (EuclideanSpace.basisFun (Fin n) ℝ i)) ^ 2)

/-- The coordinate definition agrees with the squared norm of the gradient. -/
theorem gaussianFisherInformation_eq_gradient_lintegral {n : ℕ}
    (μ : Measure (Ambient n)) (v : ℝ) :
    gaussianFisherInformation μ v =
      ∫⁻ x : Ambient n, ENNReal.ofReal
        (gaussianConvolution μ v x *
          ‖gradient (fun z => Real.log (gaussianConvolution μ v z)) x‖ ^ 2) := by
  unfold gaussianFisherInformation
  congr 1
  funext x
  let f := fun z => Real.log (gaussianConvolution μ v z)
  have hnorm : ‖gradient f x‖ = ‖fderiv ℝ f x‖ := by
    rw [← toDual_gradient (𝕜 := ℝ), (InnerProductSpace.toDual ℝ (Ambient n)).norm_map]
  rw [show (fun z => Real.log (gaussianConvolution μ v z)) = f from rfl, hnorm]
  rw [(EuclideanSpace.basisFun (Fin n) ℝ).norm_dual (fderiv ℝ f x)]

/-- The probability-source Fisher information bound of Lemma 3.1. -/
theorem gaussianFisherInformation_le
    {n : ℕ} (μ : Measure (Ambient n)) [IsProbabilityMeasure μ]
    {v : ℝ≥0} (hv : v ≠ 0) :
    gaussianFisherInformation μ (v : ℝ) ≤ ENNReal.ofReal (n / (v : ℝ)) := by
  have hv' : (0 : ℝ) < v := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hμ : μ ≠ 0 := Measure.measure_univ_ne_zero.mp (by simp)
  have hscore := lintegral_gaussianScoreNumerator μ hμ hv
  rw [measure_univ, mul_one] at hscore
  refine le_trans ?_ hscore
  apply lintegral_mono
  intro x
  apply ENNReal.ofReal_le_ofReal
  have hpos := gaussianConvolution_pos μ hμ hv' x
  simp_rw [gaussian_convolution_log_derivative_coordinate μ hμ hv' x]
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  apply le_of_eq
  field_simp [hpos.ne']

/-- The scaled Fisher information bound, with the integral in `ℝ≥0∞`. -/
theorem mul_gaussianFisherInformation_le {n : ℕ} (μ : Measure (Ambient n))
    [IsProbabilityMeasure μ] {v : ℝ≥0} (hv : v ≠ 0) :
    (v : ℝ≥0∞) * gaussianFisherInformation μ (v : ℝ) ≤ n := by
  have hv' : (v : ℝ) ≠ 0 := by exact_mod_cast hv
  calc
    _ ≤ (v : ℝ≥0∞) * ENNReal.ofReal (n / (v : ℝ)) :=
      mul_le_mul_of_nonneg_left (gaussianFisherInformation_le μ hv) zero_le
    _ = _ := by
      rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul v.coe_nonneg,
        show (v : ℝ) * (n / (v : ℝ)) = n by field_simp, ENNReal.ofReal_natCast]

end Codimension
