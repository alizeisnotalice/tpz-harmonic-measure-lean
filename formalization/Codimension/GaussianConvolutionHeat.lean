module

public import Codimension.GaussianConvolutionDerivative
public import Codimension.GaussianTimeDerivative
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic

@[expose] public section

/-! Spatial Hessians and the heat equation for finite Gaussian convolutions. -/

open MeasureTheory Filter Set
open scoped Laplacian RealInnerProductSpace Topology

namespace Codimension

local notation "HessianOp" n => (Ambient n →L[ℝ] Ambient n →L[ℝ] ℝ)

noncomputable local instance {n : ℕ} : NormedAddCommGroup (HessianOp n) :=
  ContinuousLinearMap.toNormedAddCommGroup

noncomputable local instance {n : ℕ} : NormedSpace ℝ (HessianOp n) :=
  ContinuousLinearMap.toNormedSpace

noncomputable def gaussianHeatKernelHessian {n : ℕ} (v : ℝ) (z : Ambient n) :
    Ambient n →L[ℝ] Ambient n →L[ℝ] ℝ :=
  let L : Ambient n →L[ℝ] Ambient n →L[ℝ] ℝ := innerSL ℝ
  (-gaussianHeatKernel n v z / v) • L +
    (gaussianHeatKernel n v z / v ^ 2) • (L z).smulRight (L z)

theorem hasFDerivAt_gaussianHeatKernelSpatialDeriv {n : ℕ} {v : ℝ} (hv : 0 < v)
    (x y : Ambient n) :
    HasFDerivAt (fun z => gaussianHeatKernelSpatialDeriv v z y)
      (gaussianHeatKernelHessian v (x - y)) x := by
  let L : Ambient n →L[ℝ] Ambient n →L[ℝ] ℝ := innerSL ℝ
  have hshift : HasFDerivAt (fun z => L (z - y)) L x := by
    change HasFDerivAt (L ∘ fun z : Ambient n => z - y) L x
    simpa only [id_eq, ContinuousLinearMap.comp_id] using
      L.hasFDerivAt.comp x ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const y)
  have h :=
    ((hasFDerivAt_gaussianHeatKernel_translate hv x y).neg.mul_const v⁻¹).smul hshift
  have hfun : ((fun z => (-(fun w : Ambient n => gaussianHeatKernel n v (w - y))) z * v⁻¹) •
      fun z => L (z - y)) = fun z => gaussianHeatKernelSpatialDeriv v z y := by
    funext z
    change (-gaussianHeatKernel n v (z - y) * v⁻¹) • L (z - y) = _
    rw [gaussianHeatKernelSpatialDeriv, div_eq_mul_inv]
  rw [hfun] at h
  have heq : gaussianHeatKernelHessian v (x - y) =
      (-gaussianHeatKernel n v (x - y) * v⁻¹) • L +
        (v⁻¹ • -gaussianHeatKernelSpatialDeriv v x y).smulRight (L (x - y)) := by
    ext a b
    simp only [gaussianHeatKernelHessian, gaussianHeatKernelSpatialDeriv, L,
      add_apply, neg_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul]
    field_simp [hv.ne']
  rw [heq]
  exact h

set_option maxHeartbeats 500000 in
theorem norm_gaussianHeatKernelHessian_le {n : ℕ} {v : ℝ} (hv : 0 < v) (z : Ambient n) :
    ‖gaussianHeatKernelHessian v z‖ ≤ (2 * Real.pi * v) ^ (-((n : ℝ) / 2)) * (3 / v) := by
  let P : ℝ := (2 * Real.pi * v) ^ (-((n : ℝ) / 2))
  let p := gaussianHeatKernel n v z
  let u := ‖z‖ ^ 2 / (2 * v)
  let L : Ambient n →L[ℝ] Ambient n →L[ℝ] ℝ := innerSL ℝ
  have hL : ‖L‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by rw [innerSL_apply_norm, one_mul]
  have hp : 0 < p := gaussianHeatKernel_pos hv z
  have hp_le : p ≤ P := gaussianHeatKernel_le_prefactor hv z
  have hrad : p * (‖z‖ ^ 2 / v ^ 2) ≤ P * (2 / v) := by
    have hbase : 0 ≤ P * (2 / v) := mul_nonneg (Real.rpow_nonneg (by positivity) _) (by positivity)
    calc
      p * (‖z‖ ^ 2 / v ^ 2) = (P * (2 / v)) * (u * Real.exp (-u)) := by
        dsimp [p, P, u, gaussianHeatKernel]
        rw [show -(‖z‖ ^ 2 / 2) / v = -(‖z‖ ^ 2 / (2 * v)) by ring]
        field_simp [hv.ne']
      _ ≤ P * (2 / v) := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left (gaussian_u_mul_exp_neg_le_one u) hbase
  calc
    _ ≤ ‖(-p / v) • L‖ + ‖(p / v ^ 2) • (L z).smulRight (L z)‖ := by
      change ‖(-p / v) • L + (p / v ^ 2) • (L z).smulRight (L z)‖ ≤ _
      exact ContinuousLinearMap.opNorm_add_le ((-p / v) • L)
        ((p / v ^ 2) • (L z).smulRight (L z))
    _ ≤ ‖-p / v‖ * ‖L‖ + ‖p / v ^ 2‖ * ‖(L z).smulRight (L z)‖ :=
      add_le_add (ContinuousLinearMap.opNorm_smul_le (-p / v) L)
        (ContinuousLinearMap.opNorm_smul_le (p / v ^ 2) ((L z).smulRight (L z)))
    _ ≤ p / v + p * (‖z‖ ^ 2 / v ^ 2) := by
      have hLz : ‖L z‖ = ‖z‖ := by
        change ‖innerSL ℝ z‖ = ‖z‖
        rw [innerSL_apply_norm]
      rw [ContinuousLinearMap.norm_smulRight_apply, hLz,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_neg, abs_of_pos hp, abs_of_pos hv,
        abs_of_nonneg (div_nonneg hp.le (sq_nonneg _))]
      rw [show p / v ^ 2 * (‖z‖ * ‖z‖) = p * (‖z‖ ^ 2 / v ^ 2) by ring]
      exact add_le_add
        (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hL (div_nonneg hp.le hv.le)) le_rfl
    _ ≤ P / v + P * (2 / v) := add_le_add (div_le_div_of_nonneg_right hp_le hv.le) hrad
    _ = _ := by ring

theorem continuous_gaussianHeatKernelHessian {n : ℕ} (v : ℝ) :
    Continuous (gaussianHeatKernelHessian (n := n) v) := by
  let L : Ambient n →L[ℝ] Ambient n →L[ℝ] ℝ := innerSL ℝ
  have hsmulRight : Continuous (fun z : Ambient n => (L z).smulRight (L z)) :=
    (ContinuousLinearMap.smulRightL ℝ (Ambient n) (Ambient n →L[ℝ] ℝ)).continuous₂.comp₂
      L.continuous L.continuous
  change Continuous (fun z => (-gaussianHeatKernel n v z / v) • L +
    (gaussianHeatKernel n v z / v ^ 2) • (L z).smulRight (L z))
  exact ((continuous_gaussianHeatKernel n v).neg.div_const v).smul continuous_const |>.add
    (((continuous_gaussianHeatKernel n v).div_const (v ^ 2)).smul hsmulRight)

theorem integrable_gaussianHeatKernelHessian {n : ℕ} (μ : Measure (Ambient n))
    [IsFiniteMeasure μ] {v : ℝ} (hv : 0 < v) (x : Ambient n) :
    Integrable (fun y => gaussianHeatKernelHessian v (x - y)) μ := by
  refine (integrable_const ((2 * Real.pi * v) ^ (-((n : ℝ) / 2)) * (3 / v))).mono'
    ((continuous_gaussianHeatKernelHessian v).comp
      (continuous_const.sub continuous_id)).aestronglyMeasurable ?_
  exact ae_of_all μ fun y => norm_gaussianHeatKernelHessian_le hv (x - y)

theorem hasFDerivAt_fderiv_gaussianConvolution {n : ℕ} (μ : Measure (Ambient n))
    [IsFiniteMeasure μ] {v : ℝ} (hv : 0 < v) (x : Ambient n) :
    HasFDerivAt (fderiv ℝ (gaussianConvolution μ v))
      (∫ y, gaussianHeatKernelHessian v (x - y) ∂μ) x := by
  let B := (2 * Real.pi * v) ^ (-((n : ℝ) / 2)) * (3 / v)
  rw [show fderiv ℝ (gaussianConvolution μ v) =
    (fun z => ∫ y, gaussianHeatKernelSpatialDeriv v z y ∂μ) from
    funext fun z => (hasFDerivAt_gaussianConvolution_of_finite μ hv z).fderiv]
  have hmeas (z : Ambient n) :
      AEStronglyMeasurable (fun y => gaussianHeatKernelSpatialDeriv v z y) μ :=
    (continuous_gaussianHeatKernelSpatialDeriv_right v z).aestronglyMeasurable
  have hbnd : ∀ᵐ y ∂μ, ∀ z ∈ (univ : Set (Ambient n)),
      ‖gaussianHeatKernelHessian v (z - y)‖ ≤ (fun _ : Ambient n => B) y :=
    ae_of_all μ fun y z _ => norm_gaussianHeatKernelHessian_le hv (z - y)
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le (s := univ)
    univ_mem (Eventually.of_forall hmeas) (integrable_gaussianHeatKernelSpatialDeriv μ hv x)
    ((continuous_gaussianHeatKernelHessian v).comp
      (continuous_const.sub continuous_id)).aestronglyMeasurable hbnd (integrable_const B)
    (ae_of_all μ fun y z _ => hasFDerivAt_gaussianHeatKernelSpatialDeriv hv z y)

theorem gaussianHeatKernelHessian_trace {n : ℕ} {v : ℝ} (hv : 0 < v) (z : Ambient n) :
    let b := EuclideanSpace.basisFun (Fin n) ℝ
    (∑ i, gaussianHeatKernelHessian v z (b i) (b i)) = (Δ (gaussianHeatKernel n v)) z := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  have hfirst : fderiv ℝ (gaussianHeatKernel n v) =
      fun x => gaussianHeatKernelSpatialDeriv v x 0 := by
    funext x
    rw [(hasFDerivAt_gaussianHeatKernel hv x).fderiv, gaussianHeatKernelSpatialDeriv, sub_zero]
  have hsecond := (hasFDerivAt_gaussianHeatKernelSpatialDeriv hv z 0).fderiv
  rw [sub_zero] at hsecond
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis (gaussianHeatKernel n v) b]
  simp only [iteratedFDeriv_two_apply, hfirst, hsecond, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, b]

set_option maxHeartbeats 600000 in
theorem gaussianConvolution_heat_equation {n : ℕ} (μ : Measure (Ambient n))
    [IsFiniteMeasure μ] {v : ℝ} (hv : 0 < v) (x : Ambient n) :
    HasDerivAt (fun t => gaussianConvolution μ t x) ((Δ (gaussianConvolution μ v)) x / 2) v := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  let H := fun y => gaussianHeatKernelHessian v (x - y)
  have hH : Integrable H μ := integrable_gaussianHeatKernelHessian μ hv x
  have hEval (i : Fin n) : Integrable (fun y => H y (b i)) μ :=
    (ContinuousLinearMap.apply ℝ (Ambient n →L[ℝ] ℝ) (b i)).integrable_comp hH
  have hEval₂ (i : Fin n) : Integrable (fun y => H y (b i) (b i)) μ :=
    (ContinuousLinearMap.apply ℝ ℝ (b i)).integrable_comp (hEval i)
  have hLap : (Δ (gaussianConvolution μ v)) x =
      ∫ y, (Δ (gaussianHeatKernel n v)) (x - y) ∂μ := by
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis (gaussianConvolution μ v) b]
    simp only [iteratedFDeriv_two_apply, (hasFDerivAt_fderiv_gaussianConvolution μ hv x).fderiv,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    change (∑ i, ((∫ y, H y ∂μ) (b i)) (b i)) = _
    simp_rw [ContinuousLinearMap.integral_apply hH, fun i => ContinuousLinearMap.integral_apply (hEval i)]
    rw [← integral_finsetSum Finset.univ (fun i _ => hEval₂ i)]
    exact integral_congr_ae (ae_of_all μ fun y => gaussianHeatKernelHessian_trace hv (x - y))
  have htime := (hasDerivAt_gaussianConvolution_time_of_finite μ hv x).2
  rw [hLap, ← integral_div]
  convert htime using 1
  apply integral_congr_ae
  refine ae_of_all μ fun y => ?_
  change (Δ (gaussianHeatKernel n v)) (x - y) / 2 = gaussianHeatKernelTimeDeriv v (x - y)
  rw [laplacian_gaussianHeatKernel hv, gaussianHeatKernelTimeDeriv]
  ring

end Codimension
