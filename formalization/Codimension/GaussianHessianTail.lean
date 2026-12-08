module

public import Codimension.GaussianConvolutionHeat
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic

@[expose] public section

/-! The large-time Gaussian Hessian tail in the Newton representation. -/

open MeasureTheory Set
open scoped ENNReal

namespace Codimension

theorem norm_gaussianHeatKernelHessian_le_largeTime_power {n : ℕ} {v : ℝ}
    (hv : 0 < v) (x : Ambient n) :
    ‖gaussianHeatKernelHessian v x‖ ≤
      (3 * (2 * Real.pi) ^ (-((n : ℝ) / 2))) * v ^ (-1 - (n : ℝ) / 2) := by
  apply (norm_gaussianHeatKernelHessian_le hv x).trans_eq
  rw [Real.mul_rpow (by positivity : 0 ≤ 2 * Real.pi) hv.le, div_eq_mul_inv]
  calc
    _ = (3 * (2 * Real.pi) ^ (-((n : ℝ) / 2))) *
        (v ^ (-((n : ℝ) / 2)) * v⁻¹) := by ring
    _ = _ := by
      rw [← Real.rpow_neg_one v, ← Real.rpow_add hv]
      congr 2
      ring

theorem integrableOn_largeTime_gaussianHeatKernelHessian_envelope {n : ℕ} (hn : 0 < n) :
    IntegrableOn (fun v : ℝ =>
      (3 * (2 * Real.pi) ^ (-((n : ℝ) / 2))) * v ^ (-1 - (n : ℝ) / 2)) (Ioi 1) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  exact (integrableOn_Ioi_rpow_of_lt (by linarith : (-1 - (n : ℝ) / 2) < -1)
    (by norm_num : (0 : ℝ) < 1)).const_mul _

/-- Every fixed displacement has uniformly bounded Hessian tail over
times larger than one. -/
theorem lintegral_largeTime_norm_gaussianHeatKernelHessian_le {n : ℕ}
    (hn : 0 < n) (x : Ambient n) :
    (∫⁻ v in Ioi (1 : ℝ), ENNReal.ofReal ‖gaussianHeatKernelHessian v x‖) ≤
      ENNReal.ofReal ((6 / (n : ℝ)) * (2 * Real.pi) ^ (-((n : ℝ) / 2))) := by
  let A := 3 * (2 * Real.pi) ^ (-((n : ℝ) / 2))
  let p : ℝ := -1 - (n : ℝ) / 2
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hp : p < -1 := by dsimp [p]; linarith
  have hi : IntegrableOn (fun v : ℝ => A * v ^ p) (Ioi 1) :=
    integrableOn_largeTime_gaussianHeatKernelHessian_envelope hn
  calc
    _ ≤ ∫⁻ v in Ioi (1 : ℝ), ENNReal.ofReal (A * v ^ p) :=
      lintegral_mono_ae <| (ae_restrict_mem measurableSet_Ioi).mono fun v hv =>
        ENNReal.ofReal_le_ofReal
          (norm_gaussianHeatKernelHessian_le_largeTime_power (lt_trans one_pos hv) x)
    _ = ENNReal.ofReal (∫ v in Ioi (1 : ℝ), A * v ^ p) := by
      rw [ofReal_integral_eq_lintegral_ofReal hi]
      exact (ae_restrict_mem measurableSet_Ioi).mono fun v (hv : v ∈ Ioi (1 : ℝ)) =>
        mul_nonneg (by dsimp [A]; positivity) (Real.rpow_nonneg (lt_trans one_pos hv).le _)
    _ = _ := by
      rw [integral_const_mul, integral_Ioi_rpow_of_lt hp one_pos, Real.one_rpow]
      congr 1
      dsimp [A, p]
      field_simp [hn'.ne']
      ring_nf
      rw [mul_inv_cancel₀ hn'.ne', one_mul]

end Codimension
