module
public import Codimension.ClockRadialKernel
public import Codimension.FrostmanGaussian
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Tactic

@[expose] public section
open MeasureTheory Set Filter ContinuousLinearMap
open scoped ENNReal Convolution

namespace Codimension

noncomputable def frostmanRadialDensity {n : ℕ} (μ : Measure (Ambient n)) (r : ℝ)
    (x : Ambient n) : ℝ :=
  ∫ y, clockRadialKernel n r (x-y) ∂μ

theorem clockRadialKernel_upper {n : ℕ} {r : ℝ} (hr : 0 < r) (z : Ambient n) :
    clockRadialKernel n r z ≤ (r^n*clockKernelMass n)⁻¹ := by
  unfold clockRadialKernel clockUnitKernel clockRadialProfile
  exact (mul_le_mul_of_nonneg_left (Real.smoothTransition.le_one _)
    (inv_nonneg.mpr (mul_nonneg (pow_nonneg hr.le _) (clockKernelMass_pos _).le))).trans_eq (mul_one _)

theorem frostmanRadialDensity_nonneg {n : ℕ} (μ : Measure (Ambient n)) {r : ℝ}
    (hr : 0 < r) (x : Ambient n) : 0 ≤ frostmanRadialDensity μ r x :=
  integral_nonneg fun _ => clockRadialKernel_nonneg _ hr _

theorem frostmanRadialDensity_eq_ball_integral {n : ℕ} (μ : Measure (Ambient n))
    {r : ℝ} (hr : 0 < r) (x : Ambient n) :
    frostmanRadialDensity μ r x = ∫ y in Metric.ball x r, clockRadialKernel n r (x-y) ∂μ := by
  unfold frostmanRadialDensity
  rw [← integral_indicator measurableSet_ball]
  apply integral_congr_ae
  refine ae_of_all _ fun y => ?_
  by_cases hy : y ∈ Metric.ball x r
  · simpa [indicator_of_mem hy]
  · have h : r ≤ ‖x-y‖ := by
      rw [← dist_eq_norm,dist_comm]
      exact le_of_not_gt hy
    simp [indicator_of_notMem hy,clockRadialKernel_zero_of_le_norm hr h]

theorem frostmanRadialDensity_le {n : ℕ} {μ : Measure (Ambient n)} [IsFiniteMeasure μ]
    {s : ℝ} (hμ : IsFrostman s μ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ r ∈ Ioc (0:ℝ) 1, ∀ x : Ambient n,
      frostmanRadialDensity μ r x ≤ B*r^(s-(n:ℝ)) := by
  obtain ⟨K,hK,hbound⟩ := hμ
  refine ⟨K/(clockKernelMass n),div_nonneg hK (clockKernelMass_pos _).le,?_⟩
  intro r hr x
  let ν := μ.restrict (Metric.ball x r)
  let D := (r^n*clockKernelMass n)⁻¹
  have hI : Integrable (fun y => clockRadialKernel n r (x-y)) ν := by
    refine (integrable_const D).mono' (((clockRadialKernel_contDiff n r).continuous.comp
      (continuous_const.sub continuous_id)).aestronglyMeasurable) (ae_of_all _ fun y => ?_)
    rw [Real.norm_of_nonneg (clockRadialKernel_nonneg n hr.1 _)]
    exact clockRadialKernel_upper hr.1 _
  have hb := integral_mono hI (integrable_const D) (fun y => clockRadialKernel_upper hr.1 (x-y))
  have hball : (μ (Metric.ball x r)).toReal ≤ K*r^s := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hbound x r hr.1 hr.2)
    rwa [ENNReal.toReal_ofReal (mul_nonneg hK (Real.rpow_nonneg hr.1.le _))] at h
  rw [frostmanRadialDensity_eq_ball_integral μ hr.1 x]
  refine hb.trans ?_
  rw [integral_const,Measure.real,Measure.restrict_apply_univ,smul_eq_mul]
  have hD : 0 ≤ D := inv_nonneg.mpr (mul_nonneg (pow_nonneg hr.1.le _) (clockKernelMass_pos _).le)
  refine (mul_le_mul_of_nonneg_right hball hD).trans_eq ?_
  unfold D
  rw [mul_inv,← Real.rpow_natCast,Real.rpow_sub hr.1,div_eq_mul_inv]
  ring

theorem frostmanRadialDensity_integral_mass {n : ℕ}
    (μ : Measure (Ambient n)) [IsFiniteMeasure μ] {r : ℝ} (hr : 0 < r) :
    Integrable (frostmanRadialDensity μ r) ∧
      (∫ x, frostmanRadialDensity μ r x) = (μ univ).toReal := by
  let K := clockRadialKernel n r
  let Q (p : Ambient n × Ambient n) := K (p.1-p.2)
  have hK : Integrable K := (clockRadialKernel_contDiff n r).continuous.integrable_of_hasCompactSupport
    (clockRadialKernel_hasCompactSupport hr)
  have hQm : Measurable Q := (clockRadialKernel_contDiff n r).continuous.measurable.comp
    (measurable_fst.sub measurable_snd)
  have hQ : Integrable Q ((volume : Measure (Ambient n)).prod μ) := by
    apply (integrable_prod_iff' hQm.aestronglyMeasurable).mpr
    refine ⟨ae_of_all _ fun y => hK.comp_sub_right y,?_⟩
    apply (integrable_const (1:ℝ)).congr
    refine ae_of_all _ fun y => ?_
    change 1 = ∫ x, ‖K (x-y)‖
    have hnorm (x : Ambient n) : ‖K (x-y)‖ = K (x-y) := Real.norm_of_nonneg (clockRadialKernel_nonneg n hr _)
    simp only [hnorm]
    rw [integral_sub_right_eq_self,clockRadialKernel_integral_one hr]
  refine ⟨hQ.integral_prod_left,?_⟩
  change (∫ x, ∫ y, Q (x,y) ∂μ) = _
  rw [integral_integral_swap hQ]
  have hh (y : Ambient n) : (∫ x, Q (x,y)) = 1 := by
    change (∫ x, K (x-y)) = 1
    rw [integral_sub_right_eq_self,clockRadialKernel_integral_one hr]
  simp [hh,Measure.real]

theorem contDiff_frostmanRadialDensity {n : ℕ} (μ : Measure (Ambient n)) [IsFiniteMeasure μ]
    {r : ℝ} (hr : 0 < r) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (frostmanRadialDensity μ r) := by
  have hloc : LocallyIntegrable (fun _ : Ambient n => (1 : ℝ)) μ := locallyIntegrable_const 1
  have heq : frostmanRadialDensity μ r =
      (fun _ : Ambient n => (1 : ℝ)) ⋆[lsmul ℝ ℝ, μ] clockRadialKernel n r := by
    funext x
    rw [convolution_def,frostmanRadialDensity]
    simp only [lsmul_apply,smul_eq_mul,one_mul]
  rw [heq]
  exact (clockRadialKernel_hasCompactSupport hr).contDiff_convolution_right _
    hloc (clockRadialKernel_contDiff n r)

theorem frostmanRadialDensity_zero_outside {n : ℕ} {μ : Measure (Ambient n)} {r R : ℝ}
    (hr : 0 < r) (hμ : ∀ᵐ y ∂μ, ‖y‖ ≤ R) {x : Ambient n} (hx : R+r ≤ ‖x‖) :
    frostmanRadialDensity μ r x = 0 := by
  unfold frostmanRadialDensity
  have hz : (fun y => clockRadialKernel n r (x-y)) =ᵐ[μ] (fun _ => (0 : ℝ)) := by
    filter_upwards [hμ] with y hy
    exact clockRadialKernel_zero_of_le_norm hr (by
      have h' := norm_add_le (x-y) y
      rw [sub_add_cancel] at h'
      linarith)
  rw [integral_congr_ae hz]
  simp

end Codimension
