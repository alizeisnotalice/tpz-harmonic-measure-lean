module

public import Codimension.GaussianNormalization
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

@[expose] public section

/-! Gaussian smoothing at an almost-everywhere zero boundary limit. -/

open MeasureTheory Filter Set
open scoped Topology

namespace Codimension

set_option maxHeartbeats 600000 in
theorem tendsto_gaussianSmooth_zero_of_ae_locally_small {n : ℕ}
    {G : Ambient n → ℝ} (hG : Integrable G) (z : Ambient n)
    (hsmall : ∀ ε > 0, ∃ r > 0, ∀ᵐ x ∂volume.restrict (Metric.ball z r), ‖G x‖ ≤ ε) :
    Tendsto (fun t : ℝ => ∫ x : Ambient n, gaussianHeatKernel n t (x-z) * G x)
      (𝓝[>] 0) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨r, hr, hnear⟩ := hsmall (ε/2) (half_pos hε)
  let A := (2*Real.pi)^(-((n : ℝ)/2))
  let c (t : ℝ) := A * ((t⁻¹)^((n : ℝ)/2) * Real.exp (-(r^2/2) * t⁻¹))
  let V := ∫ x : Ambient n, ‖G x‖
  have hc : Tendsto c (𝓝[>] 0) (𝓝 0) := by
    have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((n : ℝ)/2) (r^2/2)
      (by positivity)).comp tendsto_inv_nhdsGT_zero
    simpa only [c, Function.comp_def, mul_zero] using tendsto_const_nhds.mul h
  have hcv : Tendsto (fun t => c t * V) (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_mul] using hc.mul (tendsto_const_nhds (x := V))
  have htail : ∀ᶠ t in 𝓝[>] (0 : ℝ), c t * V < ε/2 := hcv (Iio_mem_nhds (half_pos hε))
  have hpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  filter_upwards [htail, hpos] with t htc ht
  let K (x : Ambient n) := gaussianHeatKernel n t (x-z)
  let v : NNReal := ⟨t, ht.le⟩
  have hv : v ≠ 0 := fun h => ht.ne' (congrArg NNReal.toReal h)
  have hKi : Integrable K := (integrable_gaussianHeatKernel (n := n) (v := v)).comp_sub_right z
  have hmass : (∫ x, K x) = 1 := by
    change (∫ x, gaussianHeatKernel n (v : ℝ) (x-z)) = 1
    rw [integral_sub_right_eq_self, integral_gaussianHeatKernel hv]
  have hK (x : Ambient n) : 0 ≤ K x := (gaussianHeatKernel_pos ht _).le
  have hct : 0 ≤ c t := by dsimp [c, A]; positivity
  have hfar (x : Ambient n) (hx : x ∉ Metric.ball z r) : K x ≤ c t := by
    have hd : r ≤ ‖x-z‖ := by simpa only [Metric.mem_ball, dist_eq_norm, not_lt] using hx
    have he : -(‖x-z‖^2/2)/t ≤ -(r^2/2)*t⁻¹ := by
      rw [← div_eq_mul_inv, neg_div, neg_div]
      exact neg_le_neg (div_le_div_of_nonneg_right
        (div_le_div_of_nonneg_right ((sq_le_sq₀ hr.le (norm_nonneg _)).mpr hd) (by norm_num)) ht.le)
    unfold K gaussianHeatKernel c A
    rw [Real.mul_rpow (by positivity : 0 ≤ 2*Real.pi) ht.le, Real.inv_rpow ht.le,
      Real.rpow_neg ht.le, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.exp_monotone he)
      (inv_nonneg.mpr (Real.rpow_nonneg ht.le _))) (Real.rpow_nonneg (by positivity) _)
  have hmajor : ∀ᵐ x ∂volume, ‖K x * G x‖ ≤ (ε/2) * K x + c t * ‖G x‖ := by
    filter_upwards [(ae_restrict_iff' Metric.isOpen_ball.measurableSet).mp hnear] with x hx
    rw [norm_mul, Real.norm_eq_abs (K x), abs_of_nonneg (hK x)]
    by_cases hx' : x ∈ Metric.ball z r
    · exact ((mul_le_mul_of_nonneg_left (hx hx') (hK x)).trans_eq (mul_comm _ _)).trans
        (le_add_of_nonneg_right (mul_nonneg hct (norm_nonneg _)))
    · exact (mul_le_mul_of_nonneg_right (hfar x hx') (norm_nonneg _)).trans
        (le_add_of_nonneg_left (mul_nonneg (half_pos hε).le (hK x)))
  have hm := norm_integral_le_of_norm_le
    ((hKi.const_mul (ε/2)).add (hG.norm.const_mul (c t))) hmajor
  rw [dist_zero_right]
  refine hm.trans_lt ?_
  simp only [Pi.add_apply]
  rw [integral_add (hKi.const_mul (ε/2)) (hG.norm.const_mul (c t)), integral_const_mul,
    integral_const_mul, hmass, mul_one]
  change ε/2 + c t * V < ε
  linarith

end Codimension
