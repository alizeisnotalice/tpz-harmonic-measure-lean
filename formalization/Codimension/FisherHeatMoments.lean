module
public import Codimension.FisherHeatField
public import Codimension.FisherIntegratedPairing
import Mathlib.Tactic

@[expose] public section

open Set MeasureTheory InnerProductSpace
open scoped Interval Laplacian RealInnerProductSpace

namespace Codimension

theorem sq_norm_fisherHeatField {n : ℕ} (μ : Measure (Ambient n))
    [IsProbabilityMeasure μ] {t : ℝ} (ht : 0 < t) (x : Ambient n) :
    ‖fisherHeatField μ (t,x)‖^2 =
    t^2 * logHessianEnergy (gaussianConvolution μ t) x := by
  simp only [fisherHeatField,ite_eq_left ht,norm_smul,
    Real.norm_eq_abs,abs_neg,mul_pow,sq_abs]
  rw [fisherMatrix_norm_sq_eq_logHessianEnergy _ _ (contDiff_two_log_gaussianConvolution μ ht)]

theorem fisherHeatField_memLp_sq_moment {n : ℕ} (μ : Measure (Ambient n))
    [IsProbabilityMeasure μ] {a R : ℝ} (ha : 0 < a) (ha1 : a < 1) (hR : 0 ≤ R)
    (hsupp : μ (Metric.closedBall (0 : Ambient n) R)ᶜ = 0) :
    MemLp (fisherHeatField μ) 2 (fisherSlabMeasure μ a) ∧
      (∫ p, ‖fisherHeatField μ p‖^2 ∂fisherSlabMeasure μ a) = hessianEnergySlabAverage μ a := by
  let A := fisherHeatField μ
  let H (p : ℝ × Ambient n) :=
    (gaussianConvolution μ p.1 p.2 * (p.1⁻¹ * (fisherSlabLength a)⁻¹))*‖A p‖^2
  let J (t : ℝ) := ∫ x : Ambient n, gaussianConvolution μ t x *
    logHessianEnergy (gaussianConvolution μ t) x
  have hμ : μ ≠ 0 := NeZero.ne μ
  have hL : 0 < fisherSlabLength a := Real.log_pos (one_lt_one_div ha ha1)
  have hH : Measurable H := by
    exact ((measurable_gaussianConvolution_joint μ).mul (measurable_fst.inv.mul_const _)).mul
      ((measurable_fisherHeatField μ).norm.pow_const 2)
  have heq (t : ℝ) (ht : 0 < t) : (fun x : Ambient n => H (t,x)) =
      fun x => (t / fisherSlabLength a) *
        (gaussianConvolution μ t x * logHessianEnergy (gaussianConvolution μ t) x) := by
    funext x
    dsimp only [H,Prod.fst,Prod.snd,A]
    rw [sq_norm_fisherHeatField μ ht]
    field_simp [ht.ne',hL.ne']
  have heI : ∀ᵐ t ∂(volume.restrict (Ioc a 1)),
      (∫ x, H (t,x)) = (t * J t) / fisherSlabLength a := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [heq t (ha.trans ht.1),integral_const_mul]
    dsimp [J]
    ring
  have hJ : Integrable (fun t => (t * J t) / fisherSlabLength a) (volume.restrict (Ioc a 1)) :=
    (compactSource_intervalIntegrable_hessianEnergy μ hμ ha ha1.le hR hsupp).2.1.div_const _
  have hHi : Integrable H (fisherSlabBase n a) := by
    apply (integrable_prod_iff hH.aestronglyMeasurable).mpr
    constructor
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have ht0 := ha.trans ht.1
      rw [heq t ht0]
      exact (integrable_gaussian_logHessianEnergy_of_compactSource μ hμ ht0 hR hsupp).const_mul _
    · apply hJ.congr
      filter_upwards [ae_restrict_mem measurableSet_Ioc,heI] with t ht hI
      rw [← hI]
      apply integral_congr_ae
      refine ae_of_all _ fun x => ?_
      change H (t,x) = ‖H (t,x)‖
      have hp := ha.trans ht.1
      rw [Real.norm_eq_abs,abs_of_nonneg]
      exact mul_nonneg (mul_nonneg (gaussianConvolution_pos μ hμ hp x).le
        (mul_nonneg (inv_nonneg.mpr hp.le) (inv_nonneg.mpr hL.le))) (sq_nonneg _)
  have hAi := (integrable_fisherSlabMeasure_iff μ ha ha1 (fun p => ‖A p‖^2)).mpr hHi
  refine ⟨(memLp_two_iff_integrable_sq_norm (measurable_fisherHeatField μ).aestronglyMeasurable).mpr hAi,?_⟩
  rw [integral_fisherSlabMeasure μ ha ha1 _ hAi]
  change (∫ t in Ioc a 1, ∫ x, H (t,x)) = _
  rw [integral_congr_ae heI]
  simp only [hessianEnergySlabAverage,intervalIntegral.integral_of_le ha1.le,integral_div,J]

theorem inner_fisherHeatField_identity {n : ℕ} (μ : Measure (Ambient n))
    {t : ℝ} (ht : 0 < t) (x : Ambient n) :
    ⟪fisherHeatField μ (t,x),fisherIdentity n⟫_ℝ =
      -t * Δ (fun z => Real.log (gaussianConvolution μ t z)) x := by
  rw [real_inner_comm]
  simp only [fisherHeatField,ite_eq_left ht,inner_smul_right,
    inner_fisherIdentity_fisherMatrixOfHessian]
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ (fisherBasis n)]
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]

theorem integral_inner_fisherHeatField_identity {n : ℕ} (μ : Measure (Ambient n))
    [IsProbabilityMeasure μ] {a R : ℝ} (ha : 0 < a) (ha1 : a < 1) (hR : 0 ≤ R)
    (hsupp : μ (Metric.closedBall (0 : Ambient n) R)ᶜ = 0) :
    (∫ p, ⟪fisherHeatField μ p,fisherIdentity n⟫_ℝ ∂fisherSlabMeasure μ a) =
      fisherSlabAverage μ a := by
  let _ := fisherSlabMeasure_isProbabilityMeasure μ ha ha1
  have hA := (fisherHeatField_memLp_sq_moment μ ha ha1 hR hsupp).1
  have hInt := (hA.integrable (by norm_num)).inner_const (𝕜 := ℝ) (fisherIdentity n)
  rw [integral_fisherSlabMeasure μ ha ha1 _ hInt]
  have hL : 0 < fisherSlabLength a := Real.log_pos (one_lt_one_div ha ha1)
  have he : ∀ᵐ t ∂(volume.restrict (Ioc a 1)),
      (∫ x : Ambient n, (gaussianConvolution μ t x * (t⁻¹ * (fisherSlabLength a)⁻¹)) *
        ⟪fisherHeatField μ (t,x),fisherIdentity n⟫_ℝ) =
        (∫ x : Ambient n, fisherDensity (gaussianConvolution μ t) x) / fisherSlabLength a := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have ht0 := ha.trans ht.1
    have hpoint (x : Ambient n) :
        (gaussianConvolution μ t x * (t⁻¹ * (fisherSlabLength a)⁻¹)) *
          ⟪fisherHeatField μ (t,x),fisherIdentity n⟫_ℝ =
        (gaussianConvolution μ t x *
          (-(Δ (fun z => Real.log (gaussianConvolution μ t z))) x)) / fisherSlabLength a := by
      rw [inner_fisherHeatField_identity μ ht0]
      field_simp [ht0.ne',hL.ne']
    simp_rw [hpoint]
    rw [integral_div,integral_gaussianConvolution_mul_neg_laplacian_log_eq_fisher
      μ (NeZero.ne μ) ht0 hR hsupp]
    rfl
  rw [integral_congr_ae he,integral_div]
  rw [fisherSlabAverage,intervalIntegral.integral_of_le ha1.le]

end Codimension
