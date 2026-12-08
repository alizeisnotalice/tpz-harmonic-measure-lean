module

public import Codimension.GaussianKernel
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Distributions.Gaussian.Fernique

import Mathlib.Tactic

@[expose] public section

/-!
Exact Gaussian second moments used in the posterior-score estimate
`v * I(v) ≤ n` from Section 3.  The theorem is an integral identity for the
actual multivariate standard Gaussian, so it supplies the spatial moment
calculation behind the heat kernel rather than a finite approximation.
-/

open MeasureTheory ProbabilityTheory

namespace Codimension

noncomputable section

theorem standardGaussian_coordinate_product {n : ℕ} (i j : Fin n) :
    (∫ z : Ambient n, z.ofLp i * z.ofLp j ∂stdGaussian (Ambient n)) =
      if i = j then 1 else 0 := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  have hCov := covarianceBilin_apply (μ := stdGaussian (Ambient n))
    IsGaussian.memLp_two_id (b i) (b j)
  rw [covarianceBilin_stdGaussian] at hCov
  simp only [id_eq, integral_id_stdGaussian] at hCov
  calc
    (∫ z : Ambient n, z.ofLp i * z.ofLp j ∂stdGaussian (Ambient n)) =
        innerSL ℝ (b i) (b j) := by
      simpa only [sub_zero, b, EuclideanSpace.basisFun_inner] using hCov.symm
    _ = if i = j then 1 else 0 := orthonormal_iff_ite.mp b.orthonormal i j

theorem standardGaussian_integrable_coordinate_product {n : ℕ} (i j : Fin n) :
    Integrable (fun z : Ambient n ↦ z.ofLp i * z.ofLp j) (stdGaussian (Ambient n)) := by
  have h₂ : MemLp (id : Ambient n → Ambient n) 2 (stdGaussian (Ambient n)) :=
    IsGaussian.memLp_two_id
  refine h₂.integrable_norm_pow' |>.mono' (by fun_prop) (Filter.Eventually.of_forall fun z ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, ← Real.norm_eq_abs, ← Real.norm_eq_abs, pow_two]
  exact mul_le_mul (PiLp.norm_apply_le z i) (PiLp.norm_apply_le z j) (norm_nonneg _) (norm_nonneg _)

/-- The exact quadratic second-moment identity for the Gaussian heat law. -/
theorem standardGaussian_quadratic_moment {n : ℕ}
    (Q : ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ Ambient n) ℝ) :
    (∫ z : Ambient n, Q ![z, z] ∂stdGaussian (Ambient n)) =
      ∑ i : Fin n, Q ![EuclideanSpace.basisFun (Fin n) ℝ i,
        EuclideanSpace.basisFun (Fin n) ℝ i] := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  let B : Ambient n →L[ℝ] Ambient n →L[ℝ] ℝ :=
    (continuousMultilinearCurryFin1 ℝ (Ambient n) ℝ).toContinuousLinearEquiv.toContinuousLinearMap.comp
      Q.curryLeft
  have hB (u v : Ambient n) : B u v = Q ![u, v] := by
    change continuousMultilinearCurryFin1 ℝ (Ambient n) ℝ (Q.curryLeft u) v = _
    rw [continuousMultilinearCurryFin1_apply, ContinuousMultilinearMap.curryLeft_apply]
    congr 1
    ext k
    fin_cases k <;> rfl
  have hSum (z : Ambient n) :
      Q ![z, z] = ∑ i : Fin n, ∑ j : Fin n, Q ![b j, b i] * (z.ofLp i * z.ofLp j) := by
    have hz : ∑ i : Fin n, z.ofLp i • b i = z := b.sum_repr z
    rw [← hB]
    conv_lhs => rw [← hz]
    simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, hB]
    refine Finset.sum_congr rfl (fun i _ ↦ ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ ↦ ?_)
    ring
  simp_rw [hSum]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl (fun i _ ↦ ?_)
    rw [integral_finsetSum]
    · simp_rw [integral_const_mul, standardGaussian_coordinate_product, mul_ite, mul_one, mul_zero]
      simp
    · exact fun j _ ↦ (standardGaussian_integrable_coordinate_product i j).const_mul _
  · exact fun i _ ↦ integrable_finsetSum _ fun j _ ↦
      (standardGaussian_integrable_coordinate_product i j).const_mul _

end

end Codimension
