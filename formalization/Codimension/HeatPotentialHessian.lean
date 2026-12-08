module

public import Codimension.HeatNewtonHessian
public import Codimension.NewtonPotentialHarmonic
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

@[expose] public section

/-! Transfer of the directional Gaussian Hessian to a fixed Newton source. -/

open MeasureTheory Set InnerProductSpace
open scoped ENNReal

namespace Codimension

set_option maxHeartbeats 900000 in
set_option backward.isDefEq.respectTransparency false in
theorem integral_gaussianConvolutionHessian_apply_apply_eq_two_newtonPotentialHessian
    {n : ℕ} (hn : 3 ≤ n) (μ : Measure (Ambient n)) [IsFiniteMeasure μ]
    {K : Set (Ambient n)} (hK : IsCompact K) (hμK : μ Kᶜ = 0)
    {x : Ambient n} (hx : x ∉ K) (u : Ambient n) :
    (∫ t : ℝ in Ioi (0 : ℝ), fderiv ℝ (fderiv ℝ (gaussianConvolution μ t)) x u u) =
      2 * fderiv ℝ (fderiv ℝ (newtonPotential μ)) x u u := by
  obtain ⟨r, hr, hBr⟩ := Metric.isOpen_iff.mp hK.isClosed.isOpen_compl x hx
  obtain ⟨M₀, hM₀⟩ := hK.exists_bound_of_continuousOn (f := fun y : Ambient n => x-y)
    (continuous_const.sub continuous_id).continuousOn
  let M := max M₀ 0
  have hM : 0 ≤ M := le_max_right _ _
  have hSep (y : Ambient n) (hy : y ∈ K) : r ≤ ‖x-y‖ := by
    by_contra! h
    apply hBr _ hy
    simpa only [Metric.mem_ball, dist_eq_norm, norm_sub_rev y x] using h
  have hLarge (y : Ambient n) (hy : y ∈ K) : ‖x-y‖ ≤ M := (hM₀ y hy).trans (le_max_left _ _)
  let e := EuclideanSpace.basisFun (Fin n) ℝ ⟨0, by omega⟩
  let w := r • e
  have hwr : ‖w‖ = r := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    simp only [e, (EuclideanSpace.basisFun (Fin n) ℝ).orthonormal.norm_eq_one, mul_one]
  have hw : w ≠ 0 := norm_pos_iff.mp (hwr ▸ hr)
  let ν := volume.restrict (Ioi (0 : ℝ))
  let H (t : ℝ) (y : Ambient n) := gaussianHeatKernelHessian t (x-y) u u
  let L (t : ℝ) := ‖u‖^2 * (gaussianHeatKernel n t w / t) +
    (M*‖u‖)^2 * (gaussianHeatKernel n t w / t^2)
  have hLi : Integrable L ν :=
    ((integrableOn_gaussianHeatKernel_div_time hn w hw).const_mul _).add
      ((integrableOn_gaussianHeatKernel_div_time_sq w hw).const_mul _)
  have hHm : Measurable (Function.uncurry H) := by
    dsimp [H, Function.uncurry_def]
    simp only [gaussianHeatKernelHessian_apply_apply, gaussianHeatKernel]
    fun_prop
  have hLm : Measurable (fun p : ℝ × Ambient n => L p.1) := by
    dsimp [L, gaussianHeatKernel]
    fun_prop
  have hGauss (t : ℝ) (ht : 0 < t) (y : Ambient n) (hy : y ∈ K) :
      gaussianHeatKernel n t (x-y) ≤ gaussianHeatKernel n t w := by
    rw [gaussianHeatKernel, gaussianHeatKernel, hwr]
    have hsq := (sq_le_sq₀ hr.le (norm_nonneg (x-y))).mpr (hSep y hy)
    exact mul_le_mul_of_nonneg_left (Real.exp_monotone (div_le_div_of_nonneg_right
      (neg_le_neg (div_le_div_of_nonneg_right hsq (by norm_num))) ht.le))
      (Real.rpow_nonneg (by positivity) _)
  have hNorm (t : ℝ) (ht : 0 < t) (y : Ambient n) (hy : y ∈ K) : ‖H t y‖ ≤ L t := by
    have h₁ : 0 ≤ gaussianHeatKernel n t (x-y) := (gaussianHeatKernel_pos ht _).le
    have hi : |inner ℝ (x-y) u| ≤ M * ‖u‖ := by
      rw [← Real.norm_eq_abs]
      exact (norm_inner_le_norm (x-y) u).trans
        (mul_le_mul_of_nonneg_right (hLarge y hy) (norm_nonneg _))
    rw [show H t y = _ from gaussianHeatKernelHessian_apply_apply t (x-y) u,
      real_inner_self_eq_norm_sq]
    refine (norm_add_le _ _).trans ?_
    simp only [Real.norm_eq_abs, abs_mul, abs_neg, abs_pow, abs_of_nonneg (norm_nonneg _),
      abs_of_nonneg (div_nonneg h₁ ht.le), abs_of_nonneg (div_nonneg h₁ (sq_nonneg _))]
    exact add_le_add
      (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (hGauss t ht y hy) ht.le) (sq_nonneg _))
      (mul_le_mul ((sq_le_sq₀ (abs_nonneg _) (mul_nonneg hM (norm_nonneg _))).mpr hi)
        (div_le_div_of_nonneg_right (hGauss t ht y hy) (sq_nonneg _))
        (div_nonneg h₁ (sq_nonneg _)) (sq_nonneg _))
  have hprod : Integrable (Function.uncurry H) (ν.prod μ) := by
    refine (hLi.comp_fst μ).mono' hHm.aestronglyMeasurable ?_
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_le hHm.norm hLm)).2
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact (ae_iff.mpr hμK).mono fun y hy => hNorm t ht y hy
  let N (y : Ambient n) := fderiv ℝ (fderiv ℝ (newtonKernel n)) (x-y)
  let : NormedAddCommGroup (Ambient n →L[ℝ] ℝ) := inferInstance
  let : NormedAddCommGroup (Ambient n →L[ℝ] Ambient n →L[ℝ] ℝ) := inferInstance
  have hEvalCont : Continuous (fun F : Ambient n →L[ℝ] Ambient n →L[ℝ] ℝ => F u) :=
    (ContinuousLinearMap.apply ℝ (Ambient n →L[ℝ] ℝ) u).continuous
  have hEvalInt {F : Ambient n → Ambient n →L[ℝ] Ambient n →L[ℝ] ℝ}
      (hFi : Integrable F μ) : Integrable (fun y => F y u) μ :=
    (hFi.norm.mul_const ‖u‖).mono' (hEvalCont.comp_aestronglyMeasurable hFi.aestronglyMeasurable)
      (ae_of_all _ fun y => (F y).le_opNorm u)
  have hj : Measurable (fderiv ℝ (fderiv ℝ (newtonKernel n))) :=
    measurable_fderiv ℝ (fderiv ℝ (newtonKernel n))
  have hNm : Measurable N := hj.comp (measurable_const.sub measurable_id)
  have hNi : Integrable N μ := by
    let C := ‖(((n : ℝ)-2)*unitSphereArea n)⁻¹‖ *
      (|2-(n : ℝ)| + |(2-(n : ℝ)) * (-(n : ℝ))|)
    have hC : 0 ≤ C := by dsimp [C]; positivity
    refine (integrable_const (C * r^(-(n : ℝ)))).mono' hNm.aestronglyMeasurable ?_
    filter_upwards [ae_iff.mpr hμK] with y hy
    have hne := norm_pos_iff.mp (hr.trans_le (hSep y hy))
    exact (norm_fderiv_fderiv_newtonKernel_le (x-y) hne).trans
      (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hr (hSep y hy) (neg_nonpos.mpr (Nat.cast_nonneg n))) hC)
  have hN := fderiv_fderiv_newtonPotential_eq_integral μ hK hμK hx
  have hu₁ : Integrable (fun y => N y u) μ := hEvalInt hNi
  have hNeval : fderiv ℝ (fderiv ℝ (newtonPotential μ)) x u u = ∫ y, N y u u ∂μ := by
    rw [hN]
    change ((∫ y, N y ∂μ) u) u = _
    rw [ContinuousLinearMap.integral_apply hNi, ContinuousLinearMap.integral_apply hu₁]
  calc
    _ = ∫ t, ∫ y, H t y ∂μ ∂ν := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [(hasFDerivAt_fderiv_gaussianConvolution μ ht x).fderiv]
      have hH := integrable_gaussianHeatKernelHessian μ ht x
      have hE := hEvalInt hH
      rw [ContinuousLinearMap.integral_apply hH, ContinuousLinearMap.integral_apply hE]
    _ = ∫ y, ∫ t, H t y ∂ν ∂μ := integral_integral_swap hprod
    _ = ∫ y, 2 * N y u u ∂μ := by
      apply integral_congr_ae
      filter_upwards [ae_iff.mpr hμK] with y hy
      exact integral_gaussianHeatKernelHessian_apply_apply_eq_two_newtonHessian hn
        (x-y) u (norm_pos_iff.mp (hr.trans_le (hSep y hy)))
    _ = _ := by rw [integral_const_mul, hNeval]

end Codimension
