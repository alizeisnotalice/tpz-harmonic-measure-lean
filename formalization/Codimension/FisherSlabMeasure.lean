module
public import Codimension.FisherSlabLimit
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

@[expose] public section
open Set MeasureTheory Function Filter
open scoped ENNReal Interval

namespace Codimension

theorem measurable_gaussianConvolution_joint {n : ℕ}
    (μ : Measure (Ambient n)) [IsFiniteMeasure μ] :
    Measurable (fun p : ℝ × Ambient n => gaussianConvolution μ p.1 p.2) := by
  have hm : Measurable (fun p : (ℝ × Ambient n) × Ambient n =>
      gaussianHeatKernel n p.1.1 (p.1.2-p.2)) := by
    unfold gaussianHeatKernel
    fun_prop
  exact hm.stronglyMeasurable.integral_prod_right.measurable

noncomputable def fisherSlabBase (n : ℕ) (a : ℝ) : Measure (ℝ × Ambient n) :=
  (volume.restrict (Ioc a 1)).prod volume

noncomputable def fisherSlabWeight {n : ℕ} (μ : Measure (Ambient n)) (a : ℝ)
    (p : ℝ × Ambient n) : ℝ≥0∞ :=
  ENNReal.ofReal (gaussianConvolution μ p.1 p.2) *
    ENNReal.ofReal (p.1⁻¹ * (fisherSlabLength a)⁻¹)

noncomputable def fisherSlabMeasure {n : ℕ} (μ : Measure (Ambient n)) (a : ℝ) :
    Measure (ℝ × Ambient n) := (fisherSlabBase n a).withDensity (fisherSlabWeight μ a)

theorem measurable_fisherSlabWeight {n : ℕ} (μ : Measure (Ambient n)) [IsFiniteMeasure μ] (a : ℝ) :
    Measurable (fisherSlabWeight μ a) :=
  (measurable_gaussianConvolution_joint μ).ennreal_ofReal.mul
    ((measurable_fst.inv.mul_const _).ennreal_ofReal)

theorem fisherSlabMeasure_isProbabilityMeasure {n : ℕ}
    (μ : Measure (Ambient n)) [IsProbabilityMeasure μ]
    {a : ℝ} (ha : 0 < a) (ha1 : a < 1) :
    IsProbabilityMeasure (fisherSlabMeasure μ a) := by
  have hL : 0 < fisherSlabLength a := Real.log_pos ((one_lt_div ha).mpr ha1)
  constructor
  rw [fisherSlabMeasure,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,fisherSlabBase,
    lintegral_prod _ (measurable_fisherSlabWeight μ a).aemeasurable]
  have he : ∀ᵐ v ∂(volume.restrict (Ioc a 1)),
      (∫⁻ x : Ambient n, fisherSlabWeight μ a (v,x)) =
        ENNReal.ofReal (v⁻¹*(fisherSlabLength a)⁻¹) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
    have hv₀ : 0 < v := ha.trans hv.1
    have hm : Measurable (fun x : Ambient n => ENNReal.ofReal (gaussianConvolution μ v x)) :=
      (measurable_gaussianConvolution_joint μ).ennreal_ofReal.comp (measurable_const.prodMk measurable_id)
    have hw := lintegral_gaussianConvolution μ (v := NNReal.mk v hv₀.le)
      (by intro hh; exact hv₀.ne' (congrArg NNReal.toReal hh))
    change (∫⁻ x : Ambient n, ENNReal.ofReal (gaussianConvolution μ v x)) = _ at hw
    simp only [fisherSlabWeight,lintegral_mul_const _ hm,hw,measure_univ,one_mul]
  rw [lintegral_congr_ae he]
  have hi : IntervalIntegrable (fun v : ℝ => v⁻¹) volume a 1 := by
    apply (continuousOn_inv₀.mono _).intervalIntegrable
    intro v hv
    rw [uIcc_of_le ha1.le] at hv
    exact (ha.trans_le hv.1).ne'
  have hI : IntegrableOn (fun v : ℝ => v⁻¹*(fisherSlabLength a)⁻¹) (Ioc a 1) :=
    hi.1.mul_const _
  rw [← ofReal_integral_eq_lintegral_ofReal hI]
  · rw [integral_mul_const,←intervalIntegral.integral_of_le ha1.le,integral_inv_of_pos ha one_pos]
    change ENNReal.ofReal (fisherSlabLength a * (fisherSlabLength a)⁻¹) = 1
    rw [mul_inv_cancel₀ hL.ne',ENNReal.ofReal_one]
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
    exact mul_nonneg (inv_nonneg.mpr (ha.trans hv.1).le) (inv_nonneg.mpr hL.le)

theorem fisherSlabWeight_lt_top {n : ℕ} (μ : Measure (Ambient n)) (a : ℝ)
    (p : ℝ × Ambient n) : fisherSlabWeight μ a p < ∞ :=
  ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

theorem ae_fisherSlabBase_mem {n : ℕ} (a : ℝ) :
    ∀ᵐ p ∂fisherSlabBase n a, p.1 ∈ Ioc a 1 := by
  unfold fisherSlabBase
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_Ioc.preimage measurable_fst)).2
  exact (ae_restrict_mem measurableSet_Ioc).mono (fun _ hx => ae_of_all _ fun _ => hx)

theorem ae_fisherSlabWeight_toReal {n : ℕ} (μ : Measure (Ambient n)) [IsFiniteMeasure μ]
    {a : ℝ} (ha : 0 < a) (ha1 : a < 1) :
    ∀ᵐ p ∂fisherSlabBase n a,
      (fisherSlabWeight μ a p).toReal = gaussianConvolution μ p.1 p.2 *
        (p.1⁻¹ * (fisherSlabLength a)⁻¹) := by
  have hL : 0 < fisherSlabLength a := Real.log_pos ((one_lt_div ha).mpr ha1)
  filter_upwards [ae_fisherSlabBase_mem (n := n) a] with p hp
  have hv : 0 < p.1 := ha.trans hp.1
  have hρ : 0 ≤ gaussianConvolution μ p.1 p.2 :=
    integral_nonneg (fun _ => (gaussianHeatKernel_pos hv _).le)
  simp only [fisherSlabWeight,ENNReal.toReal_mul,ENNReal.toReal_ofReal hρ,
    ENNReal.toReal_ofReal (mul_nonneg (inv_nonneg.mpr hv.le) (inv_nonneg.mpr hL.le))]

theorem integrable_fisherSlabMeasure_iff {n : ℕ} (μ : Measure (Ambient n)) [IsFiniteMeasure μ]
    {a : ℝ} (ha : 0 < a) (ha1 : a < 1) (f : ℝ × Ambient n → ℝ) :
    Integrable f (fisherSlabMeasure μ a) ↔ Integrable
      (fun p => (gaussianConvolution μ p.1 p.2 * (p.1⁻¹ * (fisherSlabLength a)⁻¹))*f p)
      (fisherSlabBase n a) := by
  unfold fisherSlabMeasure
  rw [integrable_withDensity_iff_integrable_smul' (measurable_fisherSlabWeight μ a)
    (ae_of_all _ (fisherSlabWeight_lt_top μ a))]
  apply integrable_congr
  exact (ae_fisherSlabWeight_toReal μ ha ha1).mono fun p hp => by simp [smul_eq_mul,hp]

theorem integral_fisherSlabMeasure {n : ℕ} (μ : Measure (Ambient n)) [IsFiniteMeasure μ]
    {a : ℝ} (ha : 0 < a) (ha1 : a < 1) (f : ℝ × Ambient n → ℝ)
    (hf : Integrable f (fisherSlabMeasure μ a)) :
    (∫ p, f p ∂fisherSlabMeasure μ a) =
      ∫ v in Ioc a 1, ∫ x,
        (gaussianConvolution μ v x * (v⁻¹ * (fisherSlabLength a)⁻¹))*f (v,x) := by
  have hi := (integrable_fisherSlabMeasure_iff μ ha ha1 f).mp hf
  rw [fisherSlabMeasure,integral_withDensity_eq_integral_toReal_smul
    (measurable_fisherSlabWeight μ a) (ae_of_all _ (fisherSlabWeight_lt_top μ a))]
  have he : (∫ p, (fisherSlabWeight μ a p).toReal • f p ∂fisherSlabBase n a) =
      ∫ p, (gaussianConvolution μ p.1 p.2 * (p.1⁻¹ * (fisherSlabLength a)⁻¹))*f p
        ∂fisherSlabBase n a :=
    integral_congr_ae ((ae_fisherSlabWeight_toReal μ ha ha1).mono fun p hp => by
      dsimp only; rw [smul_eq_mul,hp])
  apply he.trans
  exact integral_prod _ hi

end Codimension
