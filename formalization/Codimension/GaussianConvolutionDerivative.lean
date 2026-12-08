module

public import Codimension.GaussianDerivative
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Tactic

@[expose] public section

/-! Spatial differentiation of Gaussian convolutions with finite measures. -/

open MeasureTheory Filter Set
open scoped Topology

namespace Codimension

/-- The spatial Fréchet derivative of the heat kernel translated by `y`. -/
noncomputable def gaussianHeatKernelSpatialDeriv {n : ℕ} (v : ℝ)
    (x y : Ambient n) : Ambient n →L[ℝ] ℝ :=
  (-gaussianHeatKernel n v (x - y) / v) • innerSL ℝ (x - y)

/-- A uniform elementary Gaussian tail bound used to dominate the spatial
derivative.  It avoids any compact-support approximation. -/
theorem norm_mul_exp_neg_sq_div_le_one_add_two_mul {v t : ℝ} (hv : 0 < v) :
    t * Real.exp (-(t ^ 2 / 2) / v) ≤ 1 + 2 * v := by
  let u : ℝ := t ^ 2 / (2 * v)
  have hu : 0 ≤ u := by
    dsimp [u]
    positivity
  have h_exp_nonneg : 0 ≤ Real.exp (-u) := (Real.exp_pos _).le
  have h_exp_le_one : Real.exp (-u) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu)
  have h_u_exp : u * Real.exp (-u) ≤ 1 := by
    have h_add : (u + 1) * Real.exp (-u) ≤ 1 := by
      calc
        (u + 1) * Real.exp (-u) ≤ Real.exp u * Real.exp (-u) :=
          mul_le_mul_of_nonneg_right (Real.add_one_le_exp u) h_exp_nonneg
        _ = 1 := by rw [← Real.exp_add]; ring_nf; simp
    calc
      u * Real.exp (-u) ≤ (u + 1) * Real.exp (-u) := by
        exact mul_le_mul_of_nonneg_right (by linarith) h_exp_nonneg
      _ ≤ 1 := h_add
  have ht_sq : t ≤ 1 + t ^ 2 := by
    nlinarith [sq_nonneg (t - 1 / 2)]
  have h_sq : t ^ 2 * Real.exp (-u) = (2 * v) * (u * Real.exp (-u)) := by
    dsimp [u]
    field_simp [hv.ne']
  have h_arg : -(t ^ 2 / 2) / v = -u := by
    dsimp [u]
    field_simp [hv.ne']
  rw [h_arg]
  calc
    t * Real.exp (-u) ≤ (1 + t ^ 2) * Real.exp (-u) :=
      mul_le_mul_of_nonneg_right ht_sq h_exp_nonneg
    _ = Real.exp (-u) + t ^ 2 * Real.exp (-u) := by ring
    _ = Real.exp (-u) + (2 * v) * (u * Real.exp (-u)) := by rw [h_sq]
    _ ≤ 1 + 2 * v := by
      have h_two_v : 0 ≤ 2 * v := by positivity
      have h_prod : (2 * v) * (u * Real.exp (-u)) ≤ 2 * v :=
        by simpa using mul_le_mul_of_nonneg_left h_u_exp h_two_v
      linarith

/-- The translated Gaussian derivative has a global constant majorant. -/
theorem norm_gaussianHeatKernelSpatialDeriv_le {n : ℕ} {v : ℝ} (hv : 0 < v)
    (x y : Ambient n) :
    ‖gaussianHeatKernelSpatialDeriv v x y‖ ≤
      (2 * Real.pi * v) ^ (-((n : ℝ) / 2)) * (1 + 2 * v) / v := by
  let P : ℝ := (2 * Real.pi * v) ^ (-((n : ℝ) / 2))
  have hP : 0 ≤ P := Real.rpow_nonneg (by positivity) _
  have htail := norm_mul_exp_neg_sq_div_le_one_add_two_mul (t := ‖x - y‖) hv
  rw [gaussianHeatKernelSpatialDeriv, norm_smul, innerSL_apply_norm,
    Real.norm_eq_abs, abs_div, abs_neg,
    abs_of_pos (gaussianHeatKernel_pos hv (x - y)), abs_of_pos hv]
  unfold gaussianHeatKernel at *
  change (P * Real.exp (-(‖x - y‖ ^ 2 / 2) / v) / v) * ‖x - y‖ ≤
    P * (1 + 2 * v) / v
  have hPv : 0 ≤ P / v := div_nonneg hP hv.le
  calc
    (P * Real.exp (-(‖x - y‖ ^ 2 / 2) / v) / v) * ‖x - y‖ =
        (P / v) * (‖x - y‖ * Real.exp (-(‖x - y‖ ^ 2 / 2) / v)) := by ring
    _ ≤ (P / v) * (1 + 2 * v) := mul_le_mul_of_nonneg_left htail hPv
    _ = P * (1 + 2 * v) / v := by ring

theorem continuous_gaussianHeatKernelSpatialDeriv_right {n : ℕ} (v : ℝ)
    (x : Ambient n) : Continuous (fun y ↦ gaussianHeatKernelSpatialDeriv v x y) := by
  unfold gaussianHeatKernelSpatialDeriv
  change Continuous ((fun y ↦ -gaussianHeatKernel n v (x - y) / v) •
    fun y ↦ innerSL ℝ (x - y))
  apply Continuous.smul
  · exact ((continuous_gaussianHeatKernel n v).comp (continuous_const.sub continuous_id)).neg.div_const v
  · exact (innerSL ℝ).continuous.comp (continuous_const.sub continuous_id)

/-- Finite source mass and the global Gaussian majorant make the differentiated
kernel Bochner integrable. -/
theorem integrable_gaussianHeatKernelSpatialDeriv {n : ℕ} (μ : Measure (Ambient n))
    [IsFiniteMeasure μ] {v : ℝ} (hv : 0 < v) (x : Ambient n) :
    Integrable (fun y ↦ gaussianHeatKernelSpatialDeriv v x y) μ := by
  let B : ℝ := (2 * Real.pi * v) ^ (-((n : ℝ) / 2)) * (1 + 2 * v) / v
  refine (integrable_const B).mono'
    (continuous_gaussianHeatKernelSpatialDeriv_right v x).aestronglyMeasurable ?_
  filter_upwards with y
  exact norm_gaussianHeatKernelSpatialDeriv_le hv x y

/-- The pointwise derivative supplied by `GaussianDerivative`, after translation. -/
theorem hasFDerivAt_gaussianHeatKernel_translate {n : ℕ} {v : ℝ} (hv : 0 < v)
    (x y : Ambient n) :
    HasFDerivAt (fun z : Ambient n ↦ gaussianHeatKernel n v (z - y))
      (gaussianHeatKernelSpatialDeriv v x y) x := by
  change HasFDerivAt (gaussianHeatKernel n v ∘ fun z : Ambient n ↦ z - y)
    ((-gaussianHeatKernel n v (x - y) / v) • innerSL ℝ (x - y)) x
  simpa only [id_eq, ContinuousLinearMap.map_sub, ContinuousLinearMap.comp_id] using
    (hasFDerivAt_gaussianHeatKernel hv (x - y)).comp x
      ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const y)

/-- For every finite source, the spatial derivative of the Gaussian convolution
is the integral of the translated Gaussian derivative. -/
theorem hasFDerivAt_gaussianConvolution_of_finite {n : ℕ} (μ : Measure (Ambient n))
    [IsFiniteMeasure μ] {v : ℝ} (hv : 0 < v) (x₀ : Ambient n) :
    HasFDerivAt (gaussianConvolution μ v)
      (∫ y, gaussianHeatKernelSpatialDeriv v x₀ y ∂μ) x₀ := by
  let B : ℝ := (2 * Real.pi * v) ^ (-((n : ℝ) / 2)) * (1 + 2 * v) / v
  have hmeas (x : Ambient n) :
      AEStronglyMeasurable (fun y ↦ gaussianHeatKernel n v (x - y)) μ :=
    ((continuous_gaussianHeatKernel n v).comp (continuous_const.sub continuous_id)).aestronglyMeasurable
  have hbound : ∀ᵐ y ∂μ, ∀ x ∈ (univ : Set (Ambient n)),
      ‖gaussianHeatKernelSpatialDeriv v x y‖ ≤ (fun _ : Ambient n ↦ B) y :=
    ae_of_all μ fun y x _ => norm_gaussianHeatKernelSpatialDeriv_le hv x y
  unfold gaussianConvolution
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le (s := univ)
    univ_mem (Eventually.of_forall hmeas) (gaussianHeatKernel_translate_integrable μ hv x₀)
    (continuous_gaussianHeatKernelSpatialDeriv_right v x₀).aestronglyMeasurable hbound
    (integrable_const B) (ae_of_all μ fun y x _ => hasFDerivAt_gaussianHeatKernel_translate hv x y)

end Codimension
