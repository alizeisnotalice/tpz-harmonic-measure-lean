module

public import Codimension.GaussianKernel
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Tactic

@[expose] public section

/-! Lebesgue-integral form of the Gaussian representation of the Newton kernel. -/

open MeasureTheory Set

namespace Codimension

/-- The reciprocal-time Gaussian scale factor is integrable on the positive half-line. -/
theorem integrableOn_gaussian_scale {m a : ℝ} (hm : 1 < m) (ha : 0 < a) :
    IntegrableOn (fun v : ℝ => v ^ (-m) * Real.exp (-a / v)) (Ioi 0) := by
  let g : ℝ → ℝ := fun t => t ^ (m - 1 - 1) * Real.exp (-(a * t))
  have hg : IntegrableOn g (Ioi 0) := by
    dsimp [g]
    simpa [Real.rpow_one, neg_mul] using
      (integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := m - 1 - 1)
        (b := a) (by linarith) zero_lt_one ha)
  have hsub := (integrableOn_Ioi_comp_rpow_iff' g (p := (-1 : ℝ)) (by norm_num)).mpr hg
  refine hsub.congr_fun (fun v hv => ?_) measurableSet_Ioi
  simp only [g, smul_eq_mul]
  rw [← Real.rpow_mul hv.le, show -(a * v ^ (-1 : ℝ)) = -a / v by
    rw [Real.rpow_neg_one]
    ring]
  rw [← mul_assoc, ← Real.rpow_add hv]
  congr 2
  ring

/-- Away from the pole, the heat kernel is integrable in positive time. -/
theorem integrableOn_gaussianHeatKernel_time {n : ℕ} (hn : 3 ≤ n) {x : Ambient n}
    (hx : x ≠ 0) : IntegrableOn (fun v : ℝ => gaussianHeatKernel n v x) (Ioi 0) := by
  let m : ℝ := (n : ℝ) / 2
  let a : ℝ := ‖x‖ ^ 2 / 2
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hm : 1 < m := by dsimp [m]; linarith
  have ha : 0 < a := by
    dsimp [a]
    exact div_pos (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hx)) (by norm_num)
  have hscale := integrableOn_gaussian_scale hm ha
  refine (integrableOn_congr_fun
    (f := fun v : ℝ => (2 * Real.pi) ^ (-m) * (v ^ (-m) * Real.exp (-a / v)))
    (g := fun v : ℝ => gaussianHeatKernel n v x) (fun v hv => ?_) measurableSet_Ioi).mp ?_
  · unfold gaussianHeatKernel
    change (2 * Real.pi) ^ (-m) * (v ^ (-m) * Real.exp (-a / v)) =
      (2 * Real.pi * v) ^ (-m) * Real.exp (-(‖x‖ ^ 2 / 2) / v)
    rw [Real.mul_rpow (by positivity) hv.le]
    dsimp [a]
    ring
  · exact hscale.const_mul ((2 * Real.pi) ^ (-m))

/-- The positive-time Gaussian density has total mass `2 Φ(x)` in the
extended nonnegative reals, where `Φ` is the Newtonian kernel. -/
theorem lintegral_gaussianHeatKernel_time_eq_ofReal_two_newton {n : ℕ} (hn : 3 ≤ n)
    {x : Ambient n} (hx : x ≠ 0) :
    (∫⁻ v : ℝ in Ioi 0, ENNReal.ofReal (gaussianHeatKernel n v x)) =
      ENNReal.ofReal (2 * newtonKernel n x) := by
  have hInt := integrableOn_gaussianHeatKernel_time hn hx
  have hnonneg : ∀ᵐ v ∂(volume.restrict (Ioi 0)), 0 ≤ gaussianHeatKernel n v x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    unfold gaussianHeatKernel
    have hv' : 0 < v := hv
    have hbase : 0 < 2 * Real.pi * v := by positivity
    exact (mul_pos (Real.rpow_pos_of_pos hbase _) (Real.exp_pos _)).le
  rw [← ofReal_integral_eq_lintegral_ofReal hInt hnonneg]
  have hhalf := newtonKernel_eq_half_integral_heat hn hx
  have : (∫ v : ℝ in Ioi 0, gaussianHeatKernel n v x) = 2 * newtonKernel n x := by
    linarith
  rw [this]

end Codimension
