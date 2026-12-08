module

public import Codimension.GaussianNormalization
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

@[expose] public section

/-! The integrated Fisher bound for the Gaussian score numerator. -/

open MeasureTheory Filter Set
open scoped BigOperators ENNReal NNReal

namespace Codimension

private theorem displacement_mul_pdf_le {n : ℕ} {v : ℝ} (hv : 0 < v) (z : Ambient n)
    (i : Fin n) :
    gaussianHeatKernel n v z * (z.ofLp i / v) ^ 2 ≤
      (2 * Real.pi * v) ^ (-((n : ℝ) / 2)) * (2 / v) := by
  let P := (2 * Real.pi * v) ^ (-((n : ℝ) / 2))
  let u := ‖z‖ ^ 2 / (2 * v)
  have hP : 0 ≤ P := Real.rpow_nonneg (by positivity) _
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hnorm : z.ofLp i ^ 2 ≤ ‖z‖ ^ 2 := by
    have hcoord := PiLp.norm_apply_le z i
    rw [Real.norm_eq_abs] at hcoord
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).2 hcoord
  have hkernel : gaussianHeatKernel n v z = P * Real.exp (-u) := by
    unfold gaussianHeatKernel
    congr 2
    dsimp [u]
    ring
  have hratio : ‖z‖ ^ 2 / v ^ 2 = (2 / v) * u := by
    dsimp [u]
    field_simp [hv.ne']
  have hexp : u * Real.exp (-u) ≤ 1 := by
    calc
      _ ≤ Real.exp u * Real.exp (-u) :=
        mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp u]) (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [hkernel, div_pow]
  calc
    _ ≤ P * Real.exp (-u) * (‖z‖ ^ 2 / v ^ 2) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hnorm (sq_nonneg _))
        (mul_nonneg hP (Real.exp_pos _).le)
    _ = (P * (2 / v)) * (u * Real.exp (-u)) := by rw [hratio]; ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) hexp

private theorem integrable_displacement_mul_pdf {n : ℕ} (μ : Measure (Ambient n))
    [IsFiniteMeasure μ] {v : ℝ} (hv : 0 < v) (x : Ambient n) (i : Fin n) :
    Integrable (fun y => gaussianHeatKernel n v (x - y) * ((x - y).ofLp i / v) ^ 2) μ := by
  have hc : Continuous (fun y : Ambient n => gaussianHeatKernel n v (x - y) *
      ((x - y).ofLp i / v) ^ 2) := by
    have hk := (continuous_gaussianHeatKernel n v).comp
      (continuous_const.sub continuous_id : Continuous fun y : Ambient n => x - y)
    fun_prop
  refine (integrable_const ((2 * Real.pi * v) ^ (-((n : ℝ) / 2)) * (2 / v))).mono'
    hc.aestronglyMeasurable (ae_of_all _ fun y => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg
    (mul_nonneg (gaussianHeatKernel_pos hv (x - y)).le (sq_nonneg _))]
  exact displacement_mul_pdf_le hv (x - y) i

theorem gaussianPosterior_displacement_memLp {n : ℕ} (μ : Measure (Ambient n))
    [IsFiniteMeasure μ] {v : ℝ} (hv : 0 < v) (x : Ambient n) (i : Fin n) :
    MemLp (fun y => (x - y).ofLp i / v) 2 (gaussianPosteriorWeight μ v x) := by
  apply (memLp_two_iff_integrable_sq (by fun_prop)).2
  have hw : Measurable (fun y => ENNReal.ofReal (gaussianHeatKernel n v (x - y))) :=
    ((continuous_gaussianHeatKernel n v).comp
      (continuous_const.sub continuous_id : Continuous fun y : Ambient n => x - y)).measurable.ennreal_ofReal
  unfold gaussianPosteriorWeight
  apply (integrable_withDensity_iff_integrable_smul' hw (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)).2
  simpa only [ENNReal.toReal_ofReal (gaussianHeatKernel_pos hv _).le, smul_eq_mul]
    using integrable_displacement_mul_pdf μ hv x i

noncomputable def gaussianScoreNumerator {n : ℕ}
    (μ : Measure (Ambient n)) (v : ℝ) (x : Ambient n) (i : Fin n) : ℝ :=
  ∫ y, (x - y).ofLp i / v ∂gaussianPosteriorWeight μ v x

theorem gaussianScoreNumerator_ratio_le {n : ℕ} (μ : Measure (Ambient n))
    [IsFiniteMeasure μ] (hμ : μ ≠ 0) {v : ℝ} (hv : 0 < v) (x : Ambient n) (i : Fin n) :
    gaussianScoreNumerator μ v x i ^ 2 / gaussianConvolution μ v x ≤
      ∫ y, gaussianHeatKernel n v (x - y) * ((x - y).ofLp i / v) ^ 2 ∂μ := by
  let g (y : Ambient n) := (x - y).ofLp i / v
  let ν := gaussianPosteriorWeight μ v x
  let ρ := gaussianConvolution μ v x
  have hρ : 0 < ρ := gaussianConvolution_pos μ hμ hv x
  have hm := gaussianPosterior_displacement_memLp μ hv x i
  have hc := gaussianPosterior_displacement_cauchy μ hv x i hm
  have hnonneg : 0 ≤ ∫ y, ‖g y‖ ^ (2 : ℝ) ∂ν :=
    integral_nonneg (fun y => Real.rpow_nonneg (norm_nonneg _) _)
  change |∫ y, g y ∂ν| ≤ ρ ^ ((1 : ℝ) / 2) *
    (∫ y, ‖g y‖ ^ (2 : ℝ) ∂ν) ^ ((1 : ℝ) / 2) at hc
  simp_rw [← Real.sqrt_eq_rpow] at hc
  have hsq := (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).2 hc
  rw [sq_abs, mul_pow, Real.sq_sqrt hρ.le, Real.sq_sqrt hnonneg] at hsq
  have hratio : (∫ y, g y ∂ν) ^ 2 / ρ ≤ ∫ y, g y ^ 2 ∂ν := by
    apply (div_le_iff₀ hρ).2
    simpa [Real.rpow_two, Real.norm_eq_abs, sq_abs, mul_comm] using hsq
  have hw : Measurable (fun y => ENNReal.ofReal (gaussianHeatKernel n v (x - y))) :=
    ((continuous_gaussianHeatKernel n v).comp
      (continuous_const.sub continuous_id : Continuous fun y : Ambient n => x - y)).measurable.ennreal_ofReal
  have heq : (∫ y, g y ^ 2 ∂ν) =
      ∫ y, gaussianHeatKernel n v (x - y) * g y ^ 2 ∂μ := by
    dsimp only [ν, gaussianPosteriorWeight]
    rw [integral_withDensity_eq_integral_toReal_smul hw (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    apply integral_congr_ae
    exact ae_of_all _ fun y => by
      simp only [ENNReal.toReal_ofReal (gaussianHeatKernel_pos hv (x - y)).le, smul_eq_mul]
  exact hratio.trans_eq heq

private theorem integrable_norm_mul_pdf {n : ℕ} (μ : Measure (Ambient n))
    [IsFiniteMeasure μ] {v : ℝ} (hv : 0 < v) (x : Ambient n) :
    Integrable (fun y => gaussianHeatKernel n v (x - y) * (‖x - y‖ ^ 2 / v ^ 2)) μ := by
  convert integrable_finsetSum Finset.univ (fun i _ => integrable_displacement_mul_pdf μ hv x i)
    using 1
  funext y
  simp only [PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs, Finset.sum_div,
    Finset.mul_sum, div_pow]

theorem gaussianScoreNumerator_sum_ratio_le {n : ℕ} (μ : Measure (Ambient n))
    [IsFiniteMeasure μ] (hμ : μ ≠ 0) {v : ℝ} (hv : 0 < v) (x : Ambient n) :
    (∑ i, gaussianScoreNumerator μ v x i ^ 2 / gaussianConvolution μ v x) ≤
      ∫ y, gaussianHeatKernel n v (x - y) * (‖x - y‖ ^ 2 / v ^ 2) ∂μ := by
  calc
    _ ≤ ∑ i, ∫ y, gaussianHeatKernel n v (x - y) * ((x - y).ofLp i / v) ^ 2 ∂μ :=
      Finset.sum_le_sum fun i _ => gaussianScoreNumerator_ratio_le μ hμ hv x i
    _ = _ := by
      rw [← integral_finsetSum _ (fun i _ => integrable_displacement_mul_pdf μ hv x i)]
      apply integral_congr_ae
      exact ae_of_all _ fun y => by
        simp only [PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs, Finset.sum_div,
          Finset.mul_sum, div_pow]

/-- Integrating the squared score numerator divided by the heat density
costs at most the Gaussian second moment, (n/v), per unit source mass. -/
theorem lintegral_gaussianScoreNumerator {n : ℕ} (μ : Measure (Ambient n))
    [IsFiniteMeasure μ] (hμ : μ ≠ 0) {v : ℝ≥0} (hv : v ≠ 0) :
    (∫⁻ x : Ambient n, ENNReal.ofReal
      (∑ i, gaussianScoreNumerator μ (v : ℝ) x i ^ 2 / gaussianConvolution μ (v : ℝ) x)) ≤
        ENNReal.ofReal (n / (v : ℝ)) * μ univ := by
  have hv' : (0 : ℝ) < v := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  let f (z : Ambient n) := gaussianHeatKernel n (v : ℝ) z * (‖z‖ ^ 2 / (v : ℝ) ^ 2)
  have hfn (z : Ambient n) : 0 ≤ f z := by
    exact mul_nonneg (gaussianHeatKernel_pos hv' z).le (div_nonneg (sq_nonneg _) (sq_nonneg _))
  have hf (x : Ambient n) : Integrable (fun y => f (x - y)) μ :=
    integrable_norm_mul_pdf μ hv' x
  have hvol (y : Ambient n) : Integrable (fun x => f (x - y)) := by
    have hprod : Integrable (fun z : Ambient n => gaussianHeatKernel n (v : ℝ) z * ‖z‖ ^ 2) := by
      simp_rw [PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs, Finset.mul_sum]
      exact integrable_finsetSum _ fun i _ => gaussianHeatKernel_coordinate_integrable hv i
    exact (by simpa only [f, mul_div_assoc] using hprod.div_const ((v : ℝ) ^ 2) :
      Integrable f).comp_sub_right y
  have hxy : Continuous (fun p : Ambient n × Ambient n => f (p.1 - p.2)) := by
    have hk := continuous_gaussianHeatKernel n (v : ℝ)
    unfold f
    fun_prop
  calc
    _ ≤ ∫⁻ x : Ambient n, (∫⁻ y, ENNReal.ofReal (f (x - y)) ∂μ) := by
      apply lintegral_mono
      intro x
      change _ ≤ ∫⁻ y, ENNReal.ofReal (f (x - y)) ∂μ
      rw [← ofReal_integral_eq_lintegral_ofReal (hf x) (ae_of_all _ fun y => hfn (x - y))]
      exact ENNReal.ofReal_le_ofReal (gaussianScoreNumerator_sum_ratio_le μ hμ hv' x)
    _ = ∫⁻ y, (∫⁻ x : Ambient n, ENNReal.ofReal (f (x - y))) ∂μ :=
      lintegral_lintegral_swap hxy.measurable.ennreal_ofReal.aemeasurable
    _ = _ := by
      have hinner (y : Ambient n) : (∫⁻ x : Ambient n, ENNReal.ofReal (f (x - y))) =
          ENNReal.ofReal (n / (v : ℝ)) := by
        rw [← ofReal_integral_eq_lintegral_ofReal (hvol y) (ae_of_all _ fun x => hfn (x - y)),
          integral_sub_right_eq_self]
        congr 1
        simp only [f, ← mul_div_assoc]
        rw [integral_div, integral_gaussianHeatKernel_norm_sq hv]
        field_simp [hv'.ne']
      simp_rw [hinner]
      exact lintegral_const _

end Codimension
