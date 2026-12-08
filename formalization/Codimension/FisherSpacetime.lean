module
public import Codimension.FisherRawMeasurable
public import Codimension.HeatPotentialHessian
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Tactic

@[expose] public section
open Set MeasureTheory Filter ContinuousLinearMap
open scoped ENNReal

namespace Codimension

local notation "HessianOp" n => (Ambient n →L[ℝ] Ambient n →L[ℝ] ℝ)
noncomputable local instance {n : ℕ} : NormedAddCommGroup (HessianOp n) :=
  ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance {n : ℕ} : NormedSpace ℝ (HessianOp n) :=
  ContinuousLinearMap.toNormedSpace

noncomputable def fisherSignedHeat {n : ℕ} (μ : Measure (Ambient n))
    (e : Ambient n → Ambient n) (p : ℝ × Ambient n) : ℝ :=
  if 0 < p.1 then -fisherConvolutionHessian μ p (e p.2) (e p.2) else 0

theorem measurable_fisherSignedHeat {n : ℕ} (μ : Measure (Ambient n)) [IsFiniteMeasure μ]
    {e : Ambient n → Ambient n} (he : Measurable e) : Measurable (fisherSignedHeat μ e) := by
  convert (measurable_fisherConvolutionHessian_direction μ e he).neg using 1
  funext p
  by_cases h : 0 < p.1 <;> simp [fisherSignedHeat,h]

theorem fisherSignedHeat_eq {n : ℕ} (μ : Measure (Ambient n)) [IsFiniteMeasure μ]
    (e : Ambient n → Ambient n) {t : ℝ} (ht : 0 < t) (x : Ambient n) :
    fisherSignedHeat μ e (t,x) =
      -fderiv ℝ (fderiv ℝ (gaussianConvolution μ t)) x (e x) (e x) := by
  simp only [fisherSignedHeat,ite_eq_left ht,fisherConvolutionHessian_eq μ ht x]

theorem norm_fisherSignedHeat_le {n : ℕ} (μ : Measure (Ambient n))
    (e : Ambient n → Ambient n) (p : ℝ × Ambient n) (hunit : ‖e p.2‖ = 1) :
    ‖fisherSignedHeat μ e p‖ ≤ ‖fisherConvolutionHessian μ p‖ := by
  by_cases ht : 0 < p.1
  · simp only [fisherSignedHeat,ite_eq_left ht,norm_neg]
    calc
      _ ≤ ‖fisherConvolutionHessian μ p (e p.2)‖ * ‖e p.2‖ := le_opNorm _ _
      _ ≤ (‖fisherConvolutionHessian μ p‖ * ‖e p.2‖) * ‖e p.2‖ :=
        mul_le_mul_of_nonneg_right (le_opNorm _ _) (norm_nonneg _)
      _ = _ := by rw [hunit,mul_one,mul_one]
  · simp [fisherSignedHeat,ht,norm_nonneg]

set_option backward.isDefEq.respectTransparency false in
theorem fisherSignedHeat_integrable_of_bound {n : ℕ}
    (μ : Measure (Ambient n)) [IsFiniteMeasure μ]
    {e : Ambient n → Ambient n} (he : Measurable e)
    {E : Set (Ambient n)} (hE : MeasurableSet E) (heunit : ∀ x ∈ E, ‖e x‖ = 1)
    (T : Set ℝ) {B : ℝ≥0∞} (hB : B < ∞)
    (hh : (∫⁻ t in T, ∫⁻ x in E, ENNReal.ofReal ‖fisherConvolutionHessian μ (t,x)‖) ≤ B) :
    Integrable (fisherSignedHeat μ e) ((volume.restrict T).prod (volume.restrict E)) ∧
      (∫⁻ p, ENNReal.ofReal ‖fisherSignedHeat μ e p‖
        ∂(volume.restrict T).prod (volume.restrict E)) ≤ B := by
  have hm := measurable_fisherSignedHeat μ he
  have hn : Measurable (fun p => ENNReal.ofReal ‖fisherSignedHeat μ e p‖) :=
    hm.norm.ennreal_ofReal
  have hle : (∫⁻ p, ENNReal.ofReal ‖fisherSignedHeat μ e p‖
        ∂(volume.restrict T).prod (volume.restrict E)) ≤ B := by
    rw [lintegral_prod _ hn.aemeasurable]
    refine le_trans (lintegral_mono fun t => ?_) hh
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem hE] with x hx
    exact ENNReal.ofReal_le_ofReal (norm_fisherSignedHeat_le μ e (t,x) (heunit x hx))
  exact ⟨⟨hm.aestronglyMeasurable,(hasFiniteIntegral_iff_norm _).mpr (hle.trans_lt hB)⟩,hle⟩

theorem lintegral_middle_fisherHeat_convolution {n : ℕ}
    (μ : Measure (Ambient n)) [IsProbabilityMeasure μ] {a : ℝ}
    (ha : 0 < a) (E : Set (Ambient n)) :
    (∫⁻ t in Ioc a 1, ∫⁻ x in E, ENNReal.ofReal ‖fisherConvolutionHessian μ (t,x)‖) ≤
      ENNReal.ofReal ((3 * (2 * Real.pi) ^ (-((n : ℝ) / 2))) *
        a ^ (-1 - (n : ℝ) / 2)) * volume E * ENNReal.ofReal (1-a) := by
  let C := (3 * (2 * Real.pi) ^ (-((n : ℝ) / 2))) * a ^ (-1 - (n : ℝ) / 2)
  calc
    _ ≤ ∫⁻ _t in Ioc a 1, (ENNReal.ofReal C * volume E) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      rw [← Measure.restrict_apply_univ (μ := volume) E,← lintegral_const]
      apply lintegral_mono
      intro x
      apply ENNReal.ofReal_le_ofReal
      refine (norm_fisherConvolutionHessian_le_time_envelope μ (ha.trans ht.1) x).trans ?_
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos ha ht.1.le (by linarith [Nat.cast_nonneg (α := ℝ) n]))
        (by positivity)
    _ = _ := by rw [lintegral_const,Measure.restrict_apply_univ,Real.volume_Ioc]

end Codimension
