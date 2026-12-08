module

public import Codimension.GaussianKernel
public import Codimension.WeightedCauchy
public import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

@[expose] public section

/-! The positive Gaussian convolution density and its unnormalized posterior. -/

open MeasureTheory Filter Set
open scoped ENNReal

namespace Codimension

theorem continuous_gaussianHeatKernel (n : ℕ) (v : ℝ) :
    Continuous (gaussianHeatKernel n v) := by
  unfold gaussianHeatKernel
  fun_prop

theorem gaussianHeatKernel_pos {n : ℕ} {v : ℝ} (hv : 0 < v) (z : Ambient n) :
    0 < gaussianHeatKernel n v z := by
  unfold gaussianHeatKernel
  exact mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.exp_pos _)

theorem gaussianHeatKernel_le_prefactor {n : ℕ} {v : ℝ} (hv : 0 < v) (z : Ambient n) :
    gaussianHeatKernel n v z ≤ (2 * Real.pi * v) ^ (-((n : ℝ) / 2)) := by
  have hneg : -(‖z‖ ^ 2 / 2) / v ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) hv.le
  unfold gaussianHeatKernel
  exact mul_le_of_le_one_right (Real.rpow_nonneg (by positivity) _) (Real.exp_le_one_iff.mpr hneg)

noncomputable def gaussianConvolution {n : ℕ} (μ : Measure (Ambient n)) (v : ℝ)
    (x : Ambient n) : ℝ :=
  ∫ y, gaussianHeatKernel n v (x - y) ∂μ

theorem gaussianHeatKernel_translate_integrable {n : ℕ} (μ : Measure (Ambient n))
    [IsFiniteMeasure μ] {v : ℝ} (hv : 0 < v) (x : Ambient n) :
    Integrable (fun y => gaussianHeatKernel n v (x - y)) μ := by
  refine (integrable_const ((2 * Real.pi * v) ^ (-((n : ℝ) / 2)))).mono'
    ((continuous_gaussianHeatKernel n v).comp (continuous_const.sub continuous_id)).aestronglyMeasurable ?_
  exact Eventually.of_forall fun y => by
    rw [Real.norm_eq_abs, abs_of_pos (gaussianHeatKernel_pos hv (x - y))]
    exact gaussianHeatKernel_le_prefactor hv (x - y)

theorem gaussianConvolution_measurable {n : ℕ} (μ : Measure (Ambient n)) [IsFiniteMeasure μ]
    (v : ℝ) : Measurable (gaussianConvolution μ v) := by
  have hcont : Continuous (fun xy : Ambient n × Ambient n =>
      gaussianHeatKernel n v (xy.1 - xy.2)) :=
    (continuous_gaussianHeatKernel n v).comp (continuous_fst.sub continuous_snd)
  exact (hcont.stronglyMeasurable.integral_prod_right' (ν := μ)).measurable

theorem gaussianConvolution_pos {n : ℕ} (μ : Measure (Ambient n)) [IsFiniteMeasure μ]
    (hμ : μ ≠ 0) {v : ℝ} (hv : 0 < v) (x : Ambient n) :
    0 < gaussianConvolution μ v x := by
  unfold gaussianConvolution
  rw [integral_pos_iff_support_of_nonneg_ae
    (Eventually.of_forall fun y => (gaussianHeatKernel_pos hv (x - y)).le)
    (gaussianHeatKernel_translate_integrable μ hv x)]
  have hsu : Function.support (fun y => gaussianHeatKernel n v (x - y)) = univ :=
    Set.eq_univ_of_forall fun y => (gaussianHeatKernel_pos hv (x - y)).ne'
  rwa [hsu, Measure.measure_univ_pos]

noncomputable def gaussianPosteriorWeight {n : ℕ} (μ : Measure (Ambient n)) (v : ℝ)
    (x : Ambient n) : Measure (Ambient n) :=
  μ.withDensity (fun y => ENNReal.ofReal (gaussianHeatKernel n v (x - y)))

theorem gaussianPosteriorWeight_mass {n : ℕ} (μ : Measure (Ambient n))
    {v : ℝ} (hv : 0 < v) (x : Ambient n) :
    (gaussianPosteriorWeight μ v x univ).toReal = gaussianConvolution μ v x := by
  have hmeas : AEStronglyMeasurable (fun y => gaussianHeatKernel n v (x - y)) μ :=
    ((continuous_gaussianHeatKernel n v).comp
      (continuous_const.sub continuous_id : Continuous fun y : Ambient n => x - y)).aestronglyMeasurable
  unfold gaussianPosteriorWeight gaussianConvolution
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun y => (gaussianHeatKernel_pos hv (x - y)).le) hmeas]

theorem gaussianPosteriorWeight_isFiniteMeasure {n : ℕ} (μ : Measure (Ambient n))
    [IsFiniteMeasure μ] {v : ℝ} (hv : 0 < v) (x : Ambient n) :
    IsFiniteMeasure (gaussianPosteriorWeight μ v x) := by
  constructor
  unfold gaussianPosteriorWeight
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  let c := ENNReal.ofReal ((2 * Real.pi * v) ^ (-((n : ℝ) / 2)))
  have hb : (∫⁻ y, ENNReal.ofReal (gaussianHeatKernel n v (x - y)) ∂μ) ≤ ∫⁻ _, c ∂μ :=
    lintegral_mono fun y => ENNReal.ofReal_le_ofReal (gaussianHeatKernel_le_prefactor hv (x - y))
  rw [lintegral_const] at hb
  exact hb.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top μ univ))

/-- The weighted Cauchy--Schwarz estimate for one Gaussian displacement coordinate. -/
theorem gaussianPosterior_displacement_cauchy {n : ℕ} (μ : Measure (Ambient n))
    [IsFiniteMeasure μ] {v : ℝ} (hv : 0 < v) (x : Ambient n) (i : Fin n)
    (hdisp : MemLp (fun y => (x - y).ofLp i / v) 2 (gaussianPosteriorWeight μ v x)) :
    |∫ y, (x - y).ofLp i / v ∂gaussianPosteriorWeight μ v x| ≤
      gaussianConvolution μ v x ^ ((1 : ℝ) / 2) *
        (∫ y, ‖(x - y).ofLp i / v‖ ^ (2 : ℝ) ∂gaussianPosteriorWeight μ v x) ^ ((1 : ℝ) / 2) := by
  let _ := gaussianPosteriorWeight_isFiniteMeasure μ hv x
  have h := posterior_score_mean_cauchy μ (fun y => ENNReal.ofReal (gaussianHeatKernel n v (x - y)))
    (fun y => (x - y).ofLp i / v) hdisp
    (show MemLp (fun _ : Ambient n => (1 : ℝ)) 2 (gaussianPosteriorWeight μ v x) from memLp_const 1)
  change |∫ y, (x - y).ofLp i / v ∂gaussianPosteriorWeight μ v x| ≤
      (gaussianPosteriorWeight μ v x univ).toReal ^ ((1 : ℝ) / 2) * _ at h
  rwa [gaussianPosteriorWeight_mass μ hv x] at h

end Codimension
