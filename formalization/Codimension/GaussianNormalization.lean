module

public import Codimension.GaussianConvolution
public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic

public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

namespace Codimension

theorem gaussianHeatKernel_eq_product {n : ℕ} {v : ℝ≥0} (x : Ambient n) :
    gaussianHeatKernel n (v : ℝ) x = ∏ i : Fin n, gaussianPDFReal 0 v (x.ofLp i) := by
  unfold gaussianHeatKernel gaussianPDFReal
  simp only [sub_zero]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Real.exp_sum, PiLp.norm_sq_eq_of_L2]
  congr 1
  · have hp : 0 ≤ (2 * Real.pi * v : ℝ) := by positivity
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hp, ← Real.rpow_mul_natCast hp]
    congr 1
    ring
  · congr 1
    simp only [Real.norm_eq_abs, sq_abs, ← Finset.sum_div, Finset.sum_neg_distrib]
    ring

theorem integral_gaussianHeatKernel {n : ℕ} {v : ℝ≥0} (hv : v ≠ 0) :
    ∫ x : Ambient n, gaussianHeatKernel n (v : ℝ) x = 1 := by
  simp_rw [gaussianHeatKernel_eq_product]
  change (∫ x : Ambient n, (fun y : Fin n → ℝ => ∏ i, gaussianPDFReal 0 v (y i))
    ((MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm x)) = 1
  calc
    _ = ∫ y : Fin n → ℝ, ∏ i, gaussianPDFReal 0 v (y i) :=
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)).integral_comp' _
    _ = 1 := by
      rw [integral_fintype_prod_volume_eq_pow, integral_gaussianPDFReal_eq_one 0 hv, one_pow]

theorem integrable_gaussianHeatKernel {n : ℕ} {v : ℝ≥0} :
    Integrable (gaussianHeatKernel n (v : ℝ)) := by
  let f : (Fin n → ℝ) → ℝ := fun y => ∏ i, gaussianPDFReal 0 v (y i)
  have hfun : gaussianHeatKernel n (v : ℝ) =
      f ∘ (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm :=
    funext gaussianHeatKernel_eq_product
  rw [hfun]
  have h : Integrable f := Integrable.fintype_prod (fun _ => integrable_gaussianPDFReal 0 v)
  exact (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)).integrable_comp_emb
    (MeasurableEquiv.measurableEmbedding _) |>.mpr h

/-- The Gaussian convolution preserves the total mass of a finite measure. -/
theorem lintegral_gaussianConvolution {n : ℕ} (μ : Measure (Ambient n))
    [IsFiniteMeasure μ] {v : ℝ≥0} (hv : v ≠ 0) :
    ∫⁻ x : Ambient n, ENNReal.ofReal (gaussianConvolution μ (v : ℝ) x) = μ Set.univ := by
  have hv' : (0 : ℝ) < v := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hg (x : Ambient n) : ENNReal.ofReal (gaussianConvolution μ (v : ℝ) x) =
      ∫⁻ y, ENNReal.ofReal (gaussianHeatKernel n (v : ℝ) (x - y)) ∂μ :=
    ofReal_integral_eq_lintegral_ofReal (gaussianHeatKernel_translate_integrable μ hv' x)
      (ae_of_all _ fun y => (gaussianHeatKernel_pos hv' (x - y)).le)
  simp_rw [hg]
  rw [lintegral_lintegral_swap]
  · have hshift (y : Ambient n) :
        (∫⁻ x : Ambient n, ENNReal.ofReal (gaussianHeatKernel n (v : ℝ) (x - y))) = 1 := by
      have hi : Integrable (fun x => gaussianHeatKernel n (v : ℝ) (x - y)) :=
        (integrable_gaussianHeatKernel (n := n) (v := v)).comp_sub_right y
      rw [← ofReal_integral_eq_lintegral_ofReal hi
        (ae_of_all _ fun x => (gaussianHeatKernel_pos hv' (x - y)).le),
        integral_sub_right_eq_self, integral_gaussianHeatKernel hv, ENNReal.ofReal_one]
    simp [hshift]
  · exact ((continuous_gaussianHeatKernel n (v : ℝ)).comp
      (continuous_fst.sub continuous_snd : Continuous fun xy : Ambient n × Ambient n =>
        xy.1 - xy.2)).measurable.ennreal_ofReal.aemeasurable

private theorem integrable_pdf_mul_sq {v : ℝ≥0} (hv : v ≠ 0) :
    Integrable (fun x : ℝ => gaussianPDFReal 0 v x * x ^ 2) := by
  have hm : MemLp (id : ℝ → ℝ) 2 (gaussianReal 0 v) := memLp_id_gaussianReal 2
  have h : Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 v) := by
    simpa [Real.norm_eq_abs, sq_abs] using hm.integrable_norm_pow'
  rw [gaussianReal_of_var_ne_zero _ hv] at h
  have hi := (integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF 0 v)
    (ae_of_all _ fun x => gaussianPDF_lt_top)).mp h
  simpa [gaussianPDF, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg _ _ _), smul_eq_mul]
    using hi

private theorem integral_pdf_mul_sq {v : ℝ≥0} (hv : v ≠ 0) :
    (∫ x : ℝ, gaussianPDFReal 0 v x * x ^ 2) = v := by
  have h := variance_fun_id_gaussianReal (μ := 0) (v := v)
  change Var[id; gaussianReal 0 v] = (v : ℝ) at h
  rw [variance_eq_integral measurable_id.aemeasurable] at h
  simp only [id_eq, integral_id_gaussianReal, sub_zero] at h
  rw [integral_gaussianReal_eq_integral_smul hv] at h
  simpa [smul_eq_mul] using h

private theorem gaussian_coordinate_weight_product {n : ℕ} (v : ℝ≥0) (i : Fin n)
    (y : Fin n → ℝ) :
    (∏ j, gaussianPDFReal 0 v (y j)) * (y i) ^ 2 =
      ∏ j, (if j = i then gaussianPDFReal 0 v (y j) * (y j) ^ 2
        else gaussianPDFReal 0 v (y j)) := by
  have h (j : Fin n) :
      (if j = i then gaussianPDFReal 0 v (y j) * (y j) ^ 2 else gaussianPDFReal 0 v (y j)) =
      gaussianPDFReal 0 v (y j) * (if j = i then (y j) ^ 2 else 1) := by
    split <;> simp_all
  simp_rw [h, Finset.prod_mul_distrib]
  simp

theorem gaussianHeatKernel_coordinate_integrable {n : ℕ} {v : ℝ≥0} (hv : v ≠ 0) (i : Fin n) :
    Integrable (fun x : Ambient n => gaussianHeatKernel n (v : ℝ) x * x.ofLp i ^ 2) := by
  let f (j : Fin n) (y : ℝ) := if j = i then gaussianPDFReal 0 v y * y ^ 2
    else gaussianPDFReal 0 v y
  have hi : ∀ j, Integrable (f j) := by
    intro j
    by_cases h : j = i
    · simpa [f, h] using integrable_pdf_mul_sq hv
    · simpa [f, h] using integrable_gaussianPDFReal 0 v
  have hp : Integrable (fun y : Fin n → ℝ => ∏ j, f j (y j)) :=
    Integrable.fintype_prod hi
  have h := ((EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)).integrable_comp_emb
    (MeasurableEquiv.measurableEmbedding _)).mpr hp
  refine h.congr (ae_of_all _ fun x => ?_)
  change (∏ j, f j (x.ofLp j)) = gaussianHeatKernel n (v : ℝ) x * x.ofLp i ^ 2
  exact (gaussian_coordinate_weight_product v i x.ofLp).symm.trans
    (congrArg (fun p : ℝ => p * x.ofLp i ^ 2) (gaussianHeatKernel_eq_product (v := v) x).symm)

theorem integral_gaussianHeatKernel_coordinate_sq {n : ℕ} {v : ℝ≥0} (hv : v ≠ 0) (i : Fin n) :
    (∫ x : Ambient n, gaussianHeatKernel n (v : ℝ) x * x.ofLp i ^ 2) = v := by
  let f (j : Fin n) (y : ℝ) := if j = i then gaussianPDFReal 0 v y * y ^ 2
    else gaussianPDFReal 0 v y
  calc
    _ = ∫ x : Ambient n, ∏ j, f j (x.ofLp j) := by
      apply integral_congr_ae
      exact ae_of_all _ fun x => by
        exact (congrArg (fun p : ℝ => p * x.ofLp i ^ 2) (gaussianHeatKernel_eq_product (v := v) x)).trans
          (gaussian_coordinate_weight_product v i x.ofLp)
    _ = ∫ y : Fin n → ℝ, ∏ j, f j (y j) := by
      change (∫ x : Ambient n, (fun y : Fin n → ℝ => ∏ j, f j (y j))
        ((MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm x)) = _
      exact (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)).integral_comp'
        (fun y : Fin n → ℝ => ∏ j, f j (y j))
    _ = ∏ j, ∫ y, f j y := integral_fintype_prod_volume_eq_prod f
    _ = v := by
      have h (j : Fin n) : (∫ y, f j y) = if j = i then (v : ℝ) else 1 := by
        by_cases hj : j = i
        · simp [f, hj, integral_pdf_mul_sq hv]
        · simp [f, hj, integral_gaussianPDFReal_eq_one 0 hv]
      simp_rw [h]
      simp

theorem integral_gaussianHeatKernel_norm_sq {n : ℕ} {v : ℝ≥0} (hv : v ≠ 0) :
    (∫ x : Ambient n, gaussianHeatKernel n (v : ℝ) x * ‖x‖ ^ 2) = n * (v : ℝ) := by
  simp_rw [PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs, Finset.mul_sum]
  rw [integral_finsetSum]
  · simp [integral_gaussianHeatKernel_coordinate_sq hv, nsmul_eq_mul]
  · exact fun i _ => gaussianHeatKernel_coordinate_integrable hv i

end Codimension
