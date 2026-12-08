module

public import Codimension.GaussianNormalization
import Mathlib.Tactic

@[expose] public section

open MeasureTheory
open scoped NNReal RealInnerProductSpace

namespace Codimension

/-- The Euclidean heat kernels compose with additive variance. -/
theorem integral_gaussianHeatKernel_mul_translate {n : ℕ} {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) (x : Ambient n) :
    (∫ y : Ambient n, gaussianHeatKernel n t y * gaussianHeatKernel n s (x - y)) =
      gaussianHeatKernel n (s + t) x := by
  let a := t / (s + t)
  let v := s * t / (s + t)
  have hst : 0 < s + t := by positivity
  have hv : 0 < v := by dsimp [v]; positivity
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hcomp (y : Ambient n) :
      -(‖y‖ ^ 2 / 2) / t + -(‖x - y‖ ^ 2 / 2) / s =
        -(‖y - a • x‖ ^ 2 / 2) / v + -(‖x‖ ^ 2 / 2) / (s + t) := by
    rw [norm_sub_sq_real, norm_sub_sq_real, real_inner_smul_right, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg ha, real_inner_comm y x]
    dsimp [a, v]
    field_simp [hs.ne', ht.ne', hst.ne']
    ring
  have hpoint (y : Ambient n) :
      gaussianHeatKernel n t y * gaussianHeatKernel n s (x - y) =
        gaussianHeatKernel n (s + t) x * gaussianHeatKernel n v (y - a • x) := by
    unfold gaussianHeatKernel
    have hcoef : (2 * Real.pi * t) * (2 * Real.pi * s) =
        (2 * Real.pi * (s + t)) * (2 * Real.pi * v) := by
      dsimp [v]
      field_simp [hst.ne']
    rw [mul_mul_mul_comm, mul_mul_mul_comm
      ((2 * Real.pi * (s + t)) ^ (-((n : ℝ) / 2))) _ ((2 * Real.pi * v) ^ _) _,
      ← Real.mul_rpow (by positivity) (by positivity),
      ← Real.mul_rpow (by positivity) (by positivity),
      hcoef, ← Real.exp_add, ← Real.exp_add, hcomp]
    congr 2
    ring
  simp_rw [hpoint]
  rw [integral_const_mul, integral_sub_right_eq_self]
  have hnorm : (∫ y : Ambient n, gaussianHeatKernel n v y) = 1 :=
    integral_gaussianHeatKernel (n := n) (v := ⟨v, hv.le⟩)
      (by intro h; exact hv.ne' (congrArg (fun r : ℝ≥0 => (r : ℝ)) h))
  rw [hnorm, mul_one]

end Codimension
