module

public import Codimension.GaussianNormalization
public import Codimension.WienerDensity
public import Codimension.GridMarkov
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Harmonic
open scoped NNReal ENNReal Topology

namespace Codimension

theorem gaussianHeatKernel_local_translate_domination {n : ℕ} {t : ℝ} (ht : 0 < t)
    {x p : Ambient n} (hxp : ‖x-p‖ ≤ 1) (y : Ambient n) :
    gaussianHeatKernel n t (y-x) ≤
      (2 : ℝ) ^ ((n : ℝ)/2) * Real.exp (1 / (2*t)) *
        gaussianHeatKernel n (2*t) (y-p) := by
  have htri : ‖y-p‖ ≤ ‖y-x‖ + ‖x-p‖ := by
    simpa only [dist_eq_norm] using dist_triangle y x p
  have hsq : ‖y-p‖ ^ 2 ≤ 2 * ‖y-x‖ ^ 2 + 2 := by
    have h1 : ‖y-p‖ ≤ ‖y-x‖ + 1 := htri.trans (add_le_add_right hxp _)
    have h2 : ‖y-p‖^2 ≤ (‖y-x‖ + 1)^2 := by gcongr
    nlinarith [sq_nonneg (‖y-x‖ - 1)]
  let d : ℝ := (n : ℝ)/2
  have he : -(‖y-x‖^2/2) / t ≤ 1 / (2*t) + -(‖y-p‖^2/2) / (2*t) := by
    rw [show 1 / (2*t) + -(‖y-p‖^2/2) / (2*t) = ((1 - ‖y-p‖^2/2) / 2) / t by
      field_simp [ht.ne'] <;> ring]
    apply (div_le_div_iff_of_pos_right ht).mpr
    linarith only [hsq]
  have hcoef : (2 * Real.pi * t) ^ (-d) =
      (2 : ℝ) ^ d * (2 * Real.pi * (2*t)) ^ (-d) := by
    have hw : (2 * (2 * Real.pi * t)) ^ (-d) =
        (2 : ℝ)^(-d) * (2 * Real.pi * t)^(-d) :=
      Real.mul_rpow (by norm_num) (by positivity)
    rw [show 2 * Real.pi * (2*t) = 2 * (2 * Real.pi * t) by ring, hw, ← mul_assoc,
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    simp
  unfold gaussianHeatKernel
  change (2 * Real.pi * t)^(-d) * _ ≤ 2^d * _ * ((2 * Real.pi * (2*t))^(-d) * _)
  rw [hcoef]
  calc
    _ ≤ (2^d * (2 * Real.pi * (2*t))^(-d)) *
        Real.exp (1 / (2*t) + -(‖y-p‖^2/2) / (2*t)) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) (by positivity)
    _ = _ := by rw [Real.exp_add]; ring

/-- Gaussian smoothing is continuous even for a merely measurable bounded test. -/
theorem continuous_integral_gaussianHeatKernel_bounded {n : ℕ} {t : Time} (ht : t ≠ 0)
    {f : Ambient n → ℝ} (hf : Measurable f) (M : ℝ) (_hM : 0 ≤ M)
    (hb : ∀ x, ‖f x‖ ≤ M) :
    Continuous (fun x => ∫ y, gaussianHeatKernel n t (y-x) * f y) := by
  rw [continuous_iff_continuousAt]
  intro p
  let v : Time := 2*t
  let K : ℝ := (2 : ℝ)^((n : ℝ)/2) * Real.exp (1 / (2*(t : ℝ)))
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have htp : 0 < (t : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ht)
  refine continuousAt_of_dominated (bound := fun y =>
    (K*M) * gaussianHeatKernel n v (y-p)) ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun x => (((continuous_gaussianHeatKernel n t).comp
      (continuous_id.sub continuous_const)).measurable.mul hf).aestronglyMeasurable
  · filter_upwards [Metric.ball_mem_nhds p zero_lt_one] with x hx
    refine Eventually.of_forall fun y => ?_
    have hxp : ‖x-p‖ ≤ 1 := by rw [← dist_eq_norm]; exact (Metric.mem_ball.mp hx).le
    have hv : 0 < (v : ℝ) := by simpa [v] using (show 0 < 2 * (t : ℝ) by positivity)
    have hdom : gaussianHeatKernel n t (y-x) ≤ K * gaussianHeatKernel n v (y-p) := by
      simpa [v, K] using gaussianHeatKernel_local_translate_domination htp hxp y
    have hmul := mul_le_mul hdom (hb y) (norm_nonneg _)
      (mul_nonneg hK (gaussianHeatKernel_pos hv _).le)
    rw [norm_mul, Real.norm_eq_abs, abs_of_pos (gaussianHeatKernel_pos htp _)]
    exact hmul.trans_eq (by ring)
  · exact ((integrable_gaussianHeatKernel (n := n) (v := v)).comp_sub_right p).const_mul _
  · refine Eventually.of_forall fun y => ?_
    exact (((continuous_gaussianHeatKernel n t).comp (continuous_const.sub continuous_id)).mul
      continuous_const).continuousAt

theorem wienerTransition_eq_gaussian_integral {n : ℕ} {t : Time} (ht : t ≠ 0)
    {f : Ambient n → ℝ} (hf : Measurable f) (x : Ambient n) :
    wienerTransition t f x = ∫ y, gaussianHeatKernel n t (y-x) * f y := by
  have hs := (euclideanWiener_eval_hasLaw_scaled_stdGaussian x t).map_eq
  have hd := (euclideanWiener_eval_hasLaw_gaussianHeatKernel x ht).map_eq
  let g := fun y : Ambient n => ENNReal.ofReal (gaussianHeatKernel n t (y-x))
  have hg : Measurable g :=
    ((continuous_gaussianHeatKernel n t).comp (continuous_id.sub continuous_const)).measurable.ennreal_ofReal
  have heq : (stdGaussian (Ambient n)).map (fun z => x + Real.sqrt (t : ℝ) • z) =
      volume.withDensity g := hs.symm.trans hd
  unfold wienerTransition
  rw [← integral_map (by fun_prop : Measurable (fun z : Ambient n =>
    x + Real.sqrt (t : ℝ) • z)).aemeasurable hf.aestronglyMeasurable, heq,
    integral_withDensity_eq_integral_toReal_smul hg (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have ht' : 0 < (t : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ht)
  simp only [g, ENNReal.toReal_ofReal (gaussianHeatKernel_pos ht' _).le, smul_eq_mul]

end Codimension
