module
public import Codimension.FisherSlabMeasure
import Mathlib.Tactic

@[expose] public section

open Set MeasureTheory InnerProductSpace ContinuousLinearMap
open scoped RealInnerProductSpace BigOperators Laplacian

namespace Codimension

abbrev FisherMatrix (n : ℕ) := EuclideanSpace ℝ (Fin n × Fin n)

noncomputable def fisherBasis (n : ℕ) := EuclideanSpace.basisFun (Fin n) ℝ

noncomputable def fisherMatrixOfHessian {n : ℕ}
    (H : Ambient n →L[ℝ] Ambient n →L[ℝ] ℝ) : FisherMatrix n :=
  WithLp.toLp 2 (fun ij => H (fisherBasis n ij.1) (fisherBasis n ij.2))

noncomputable def fisherRankOne {n : ℕ} (e : Ambient n) : FisherMatrix n :=
  WithLp.toLp 2 (fun ij => (fisherBasis n).repr e ij.1 * (fisherBasis n).repr e ij.2)

noncomputable def fisherIdentity (n : ℕ) : FisherMatrix n :=
  WithLp.toLp 2 (fun ij => if ij.1 = ij.2 then 1 else 0)

theorem norm_fisherRankOne_sq {n : ℕ} (e : Ambient n) :
    ‖fisherRankOne e‖^2 = ‖e‖^2 * ‖e‖^2 := by
  have he : ‖(fisherBasis n).repr e‖ = ‖e‖ := (fisherBasis n).repr.norm_map e
  rw [←he]
  simp only [PiLp.norm_sq_eq_of_L2,Real.norm_eq_abs,sq_abs,fisherRankOne]
  rw [Fintype.sum_prod_type]
  simp only [mul_pow,←Finset.mul_sum,←Finset.sum_mul]

theorem inner_fisherIdentity_fisherMatrixOfHessian {n : ℕ}
    (H : Ambient n →L[ℝ] Ambient n →L[ℝ] ℝ) :
    ⟪fisherIdentity n,fisherMatrixOfHessian H⟫_ℝ =
      ∑ i, H (fisherBasis n i) (fisherBasis n i) := by
  simp only [PiLp.inner_apply,
    fisherIdentity,fisherMatrixOfHessian,Fintype.sum_prod_type]
  simp [mul_ite]

theorem inner_fisherIdentity_fisherRankOne {n : ℕ} (e : Ambient n) :
    ⟪fisherIdentity n,fisherRankOne e⟫_ℝ = ‖e‖^2 := by
  have he : ‖(fisherBasis n).repr e‖ = ‖e‖ := (fisherBasis n).repr.norm_map e
  rw [←he]
  simp only [PiLp.inner_apply,fisherIdentity,fisherRankOne,
    Fintype.sum_prod_type,PiLp.norm_sq_eq_of_L2,Real.norm_eq_abs,sq_abs]
  simp [mul_ite,pow_two]

theorem inner_fisherRankOne_hessian {n : ℕ} (e : Ambient n)
    (H : Ambient n →L[ℝ] Ambient n →L[ℝ] ℝ) :
    ⟪fisherRankOne e,fisherMatrixOfHessian H⟫_ℝ = H e e := by
  have he := (fisherBasis n).sum_repr e
  conv_rhs => rw [← he]
  simp only [PiLp.inner_apply,fisherRankOne,fisherMatrixOfHessian,
    Fintype.sum_prod_type,map_sum,map_smul,sum_apply,smul_apply,smul_eq_mul,Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp <;> ring

theorem norm_sq_fisherIdentity (n : ℕ) : ‖fisherIdentity n‖^2 = n := by
  simp only [PiLp.norm_sq_eq_of_L2,fisherIdentity,Real.norm_eq_abs,sq_abs,Fintype.sum_prod_type]
  simp [apply_ite]

theorem norm_fisherIdentity_normalized {n : ℕ} (hn : 0 < n) :
    ‖(Real.sqrt (n:ℝ))⁻¹ • fisherIdentity n‖ = 1 := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hs : ‖fisherIdentity n‖ = Real.sqrt (n:ℝ) := by
    rw [← norm_sq_fisherIdentity n,Real.sqrt_sq_eq_abs,abs_of_nonneg (norm_nonneg _)]
  rw [norm_smul,hs,Real.norm_eq_abs,abs_of_nonneg (by positivity),
    inv_mul_cancel₀ (Real.sqrt_pos.mpr hn').ne']

theorem fisherMatrix_norm_sq_eq_sum {n : ℕ}
    (H : Ambient n →L[ℝ] Ambient n →L[ℝ] ℝ) :
    ‖fisherMatrixOfHessian H‖^2 = ∑ i, ‖H (fisherBasis n i)‖^2 := by
  rw [PiLp.norm_sq_eq_of_L2,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  let L := H (fisherBasis n i)
  let u := (toDual ℝ (Ambient n)).symm L
  have he (j : Fin n) : ⟪u,fisherBasis n j⟫_ℝ = L (fisherBasis n j) := by
    rw [←toDual_apply_apply]
    exact congrArg (fun v : Ambient n →L[ℝ] ℝ => v (fisherBasis n j))
      ((toDual ℝ (Ambient n)).apply_symm_apply L)
  change (∑ j, ‖L (fisherBasis n j)‖^2) = ‖L‖^2
  simp_rw [←he]
  rw [(fisherBasis n).sum_sq_norm_inner_left,show ‖u‖ = ‖L‖
    from (toDual ℝ (Ambient n)).symm.norm_map L]

theorem fisherMatrix_norm_sq_eq_logHessianEnergy {n : ℕ} (ρ : Ambient n → ℝ)
    (x : Ambient n) (hρ : ContDiff ℝ 2 (fun z => Real.log (ρ z))) :
    ‖fisherMatrixOfHessian (fderiv ℝ (fderiv ℝ (fun z => Real.log (ρ z))) x)‖^2 =
      logHessianEnergy ρ x := by
  rw [fisherMatrix_norm_sq_eq_sum]
  unfold logHessianEnergy
  have he := ((contDiff_succ_iff_fderiv (n := 1)).mp hρ).2.2
  -- Transpose the two entries under the squared Hilbert--Schmidt sum.
  have hh (i : Fin n) :
      fderiv ℝ (fun z => fderiv ℝ (fun w => Real.log (ρ w)) z (fisherBasis n i)) x =
        (ContinuousLinearMap.apply ℝ ℝ (fisherBasis n i)).comp
          (fderiv ℝ (fderiv ℝ (fun w => Real.log (ρ w))) x) := by
    exact (((ContinuousLinearMap.apply ℝ ℝ (fisherBasis n i)).hasFDerivAt).comp x
      (((he.differentiable (by norm_num)) x).hasFDerivAt)).fderiv
  have hnorm (L : Ambient n →L[ℝ] ℝ) :
      ‖L‖^2 = ∑ j, ‖L (fisherBasis n j)‖^2 := by
    let u := (toDual ℝ (Ambient n)).symm L
    have he (j : Fin n) : ⟪u,fisherBasis n j⟫_ℝ = L (fisherBasis n j) := by
      rw [←toDual_apply_apply]
      exact congrArg (fun v : Ambient n →L[ℝ] ℝ => v (fisherBasis n j))
        ((toDual ℝ (Ambient n)).apply_symm_apply L)
    simp_rw [←he]
    rw [(fisherBasis n).sum_sq_norm_inner_left,show ‖u‖ = ‖L‖
      from (toDual ℝ (Ambient n)).symm.norm_map L]
  simp_rw [← show fisherBasis n = EuclideanSpace.basisFun (Fin n) ℝ from rfl,hh,hnorm]
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.apply_apply]
  exact Finset.sum_comm

end Codimension
