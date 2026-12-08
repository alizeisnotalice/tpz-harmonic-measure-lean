module
public import Codimension.TorusLatticeFundamental
public import Codimension.GaussianKernel
import Mathlib.Tactic

@[expose] public section
open MeasureTheory Set ProbabilityTheory
open scoped NNReal ENNReal

namespace Codimension

noncomputable def productGaussianDensity (d : Type*) [Fintype d]
    (t : ℝ≥0) (x : d → ℝ) : ℝ := ∏ i, gaussianPDFReal 0 t (x i)

theorem productGaussianDensity_nonneg (d : Type*) [Fintype d]
    (t : ℝ≥0) (x : d → ℝ) : 0 ≤ productGaussianDensity d t x :=
  Finset.prod_nonneg fun i _ => gaussianPDFReal_nonneg _ _ _

theorem productGaussianDensity_measurable (d : Type*) [Fintype d] (t : ℝ≥0) :
    Measurable (productGaussianDensity d t) := by
  unfold productGaussianDensity
  exact Finset.measurable_prod _ fun i _ => (measurable_gaussianPDFReal _ _).comp (measurable_pi_apply i)

theorem productGaussianDensity_integrable (d : Type*) [Fintype d] (t : ℝ≥0) :
    Integrable (productGaussianDensity d t) :=
  Integrable.fintype_prod fun _ => integrable_gaussianPDFReal 0 t

theorem pi_gaussianReal_eq_withDensity (d : Type*) [Fintype d] {t : ℝ≥0} (ht : t ≠ 0) :
    Measure.pi (fun _ : d => gaussianReal 0 t) =
      (volume : Measure (d → ℝ)).withDensity (fun x => ENNReal.ofReal (productGaussianDensity d t x)) := by
  apply Measure.pi_eq
  intro s hs
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs)]
  have hI : Integrable (productGaussianDensity d t)
     ((volume : Measure (d → ℝ)).restrict (univ.pi s)) :=
    (productGaussianDensity_integrable d t).restrict
  rw [← ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ (productGaussianDensity_nonneg d t))]
  change ENNReal.ofReal (∫ x, productGaussianDensity d t x
    ∂(Measure.pi (fun _ : d => (volume : Measure ℝ))).restrict (univ.pi s)) = _
  rw [Measure.restrict_pi_pi]
  unfold productGaussianDensity
  rw [integral_fintype_prod_eq_prod (fun _ : d => gaussianPDFReal 0 t)]
  simp_rw [gaussianReal_apply_eq_integral _ ht]
  exact ENNReal.ofReal_prod_of_nonneg fun i _ =>
    integral_nonneg (gaussianPDFReal_nonneg 0 t)

theorem productGaussianDensity_eq_gaussianHeatKernel {n : ℕ}
    {t : ℝ≥0} (ht : 0 < (t:ℝ)) (x : Fin n → ℝ) :
    productGaussianDensity (Fin n) t x = gaussianHeatKernel n t (WithLp.toLp 2 x) := by
  unfold productGaussianDensity gaussianPDFReal gaussianHeatKernel
  simp only [sub_zero]
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,← Real.exp_sum]
  have hA : 0 ≤ 2*Real.pi*(t:ℝ) := by positivity
  have he : ((Real.sqrt (2*Real.pi*(t:ℝ)))⁻¹)^n =
      (2*Real.pi*(t:ℝ))^(-((n:ℝ)/2)) := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_neg hA,← Real.rpow_mul_natCast hA]
    congr 1
    ring
  rw [he]
  congr 2
  rw [EuclideanSpace.norm_sq_eq]
  simp only [PiLp.toLp_apply,Real.norm_eq_abs,sq_abs]
  rw [← Finset.sum_div,Finset.sum_neg_distrib]
  ring

end Codimension
