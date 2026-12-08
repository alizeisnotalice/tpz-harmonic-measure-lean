module

public import Codimension.ClockRadialKernel
import Mathlib.Tactic

@[expose] public section

open MeasureTheory Set Filter Function ContinuousLinearMap
open scoped Topology

namespace Codimension

theorem clockUnitKernel_gradient_domination (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : Ambient n,
      ‖fderiv ℝ (clockUnitKernel n) z‖ ≤ C * clockUnitKernel n ((1/2:ℝ) • z) := by
  have hc := clockUnitKernel_hasCompactSupport n
  have h1 : ContDiff ℝ 1 (clockUnitKernel n) := (clockUnitKernel_contDiff n).of_le (by simp)
  obtain ⟨B,hB⟩ := (hc.fderiv ℝ).exists_bound_of_continuous (h1.continuous_fderiv (by norm_num))
  let a := Real.smoothTransition (3/4)
  have ha : 0 < a := Real.smoothTransition.pos_of_pos (by norm_num)
  let C := max 0 B/a
  have hC : 0 ≤ C := div_nonneg (le_max_left _ _) ha.le
  refine ⟨C,hC,?_⟩
  intro z
  by_cases hz : ‖z‖ ≤ 1
  · have hh : a ≤ clockUnitKernel n ((1/2:ℝ) • z) := by
      change Real.smoothTransition (3/4) ≤ Real.smoothTransition (1-‖(1/2:ℝ) • z‖^2)
      apply Real.smoothTransition.monotone
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
      nlinarith [norm_nonneg z]
    calc
      _ ≤ max 0 B := (hB z).trans (le_max_right _ _)
      _ = C*a := (div_mul_cancel₀ _ ha.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hh hC
  · have hzs : z ∉ tsupport (clockUnitKernel n) := fun h => hz (by
      simpa using clockUnitKernel_tsupport n h)
    have he : clockUnitKernel n =ᶠ[𝓝 z] fun _ => 0 := by
      filter_upwards [(isClosed_tsupport (clockUnitKernel n)).isOpen_compl.mem_nhds hzs] with y hy
      exact notMem_support.mp (fun h => hy (subset_tsupport _ h))
    rw [he.fderiv_eq (𝕜 := ℝ),fderiv_const_apply,norm_zero]
    exact mul_nonneg hC (Real.smoothTransition.nonneg _)

theorem clockRadialKernel_gradient_domination (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {r : ℝ}, 0 < r → ∀ z : Ambient n,
      ‖fderiv ℝ (clockRadialKernel n r) z‖ ≤
        (C/r) * clockRadialKernel n (2*r) z := by
  obtain ⟨C,hC,hbound⟩ := clockUnitKernel_gradient_domination n
  refine ⟨C*2^n,by positivity,?_⟩
  intro r hr z
  let A := (r^n*clockKernelMass n)⁻¹
  let L : Ambient n →L[ℝ] Ambient n := r⁻¹ • ContinuousLinearMap.id ℝ _
  have hA : 0 ≤ A := inv_nonneg.mpr (mul_nonneg (pow_nonneg hr.le _) (clockKernelMass_pos n).le)
  have hunit : Differentiable ℝ (clockUnitKernel n) :=
    (clockUnitKernel_contDiff n).differentiable (by simp)
  have hder : fderiv ℝ (clockRadialKernel n r) z =
      A • ((fderiv ℝ (clockUnitKernel n) (r⁻¹ • z)).comp L) := by
    have hL : HasFDerivAt (fun y : Ambient n => r⁻¹ • y) L z := L.hasFDerivAt
    exact ((((hunit (r⁻¹ • z)).hasFDerivAt).comp z hL).const_mul A).fderiv
  have hLn : ‖L‖ ≤ r⁻¹ := by
    dsimp only [L]
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr)]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left
      (ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := Ambient n)) (inv_nonneg.mpr hr.le)
  have heq : (1/2:ℝ) • (r⁻¹ • z) = (2*r)⁻¹ • z := by
    rw [smul_smul,mul_inv_rev]
    congr 1
    ring
  rw [hder,norm_smul,Real.norm_eq_abs,abs_of_nonneg hA]
  calc
    _ ≤ A * (‖fderiv ℝ (clockUnitKernel n) (r⁻¹ • z)‖ * ‖L‖) :=
      mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) hA
    _ ≤ A * ((C*clockUnitKernel n ((2*r)⁻¹ • z))*r⁻¹) := by
      apply mul_le_mul_of_nonneg_left _ hA
      apply mul_le_mul _ hLn (norm_nonneg _)
        (mul_nonneg hC (Real.smoothTransition.nonneg _))
      rw [← heq]
      exact hbound _
    _ = _ := by
      dsimp only [A,clockRadialKernel]
      rw [mul_pow]
      field_simp [hr.ne', (clockKernelMass_pos n).ne']

end Codimension
